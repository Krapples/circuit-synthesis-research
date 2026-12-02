"""Module-resolution guard (verify/AUDIT.md, module shadowing). <repo>/.scratch-sat holds the pinned
python-sat dependency and scratch scripts; a scratch script can share a name with a repository module.
cube_search.py and verify/reference.py append .scratch-sat so repository modules take precedence.
Expected: after importing cube_search, every colliding module resolves to the repository copy, and
the loaded PySAT version matches sat-search/requirements.txt (from .scratch-sat or the active Python env).
Run: python verify/test_imports.py"""
import glob, importlib.util, os, re, sys, unittest
HERE = os.path.dirname(os.path.abspath(__file__))
SAT = os.path.dirname(HERE)
REPO = os.path.dirname(SAT)
SCRATCH = os.path.join(REPO, '.scratch-sat')
sys.path.insert(0, SAT)
sys.path.insert(0, os.path.join(SAT, 'experiments'))
import cube_search  # noqa: E402  (performs the path setup under test)


class ModuleResolution(unittest.TestCase):
    def test_repository_modules_win(self):
        scratch = {os.path.splitext(os.path.basename(p))[0] for p in glob.glob(os.path.join(SCRATCH, '*.py'))}
        importable = (SAT, os.path.join(SAT, 'experiments'), os.path.join(SAT, 'verify'), os.path.join(SAT, 'theory'))
        repo = {os.path.splitext(os.path.basename(p))[0] for d in importable for p in glob.glob(os.path.join(d, '*.py'))}
        collisions = sorted(scratch & repo)
        for name in collisions:
            spec = importlib.util.find_spec(name)
            self.assertIsNotNone(spec, name)
            self.assertFalse(os.path.abspath(spec.origin).startswith(os.path.abspath(SCRATCH)),
                             f'{name} resolves to the scratch copy {spec.origin}')
        print(f'\n  colliding names checked: {collisions}')

    def test_pysat_matches_pinned_dependency(self):
        import pysat
        requirements = os.path.join(SAT, "requirements.txt")
        with open(requirements, encoding="utf-8") as source:
            pins = [re.fullmatch(r"python-sat==([^\s#]+)", line.strip()) for line in source]
        expected = next((match.group(1) for match in pins if match), None)
        self.assertIsNotNone(expected, f"missing python-sat version pin in {requirements}")
        self.assertEqual(pysat.__version__, expected, f"loaded from {pysat.__file__}")

    def test_solver_imports_resolve_in_repository(self):
        required = ('partial_ordered', 'monotone_interface', 'port_certificates', 'provider_certificates')
        optional = ('provider_capacity',)          # imported only by newer versions of cube_search.py
        for name in required + optional:
            mod = sys.modules.get(name)
            if mod is None and name in optional:
                continue
            self.assertIsNotNone(mod, name)
            self.assertTrue(os.path.abspath(mod.__file__).startswith(os.path.abspath(SAT)), mod.__file__)


if __name__ == '__main__':
    unittest.main(verbosity=2)
