import unittest
from ask_sol import payload, extract, MAX_CALLS, MAX_MESSAGE

class Tests(unittest.TestCase):
    def test_tool_free(self):
        p = payload([], "Exact problem")
        self.assertEqual(p["tools"], [])
        self.assertFalse(p["store"])
        self.assertNotIn("previous_response_id", p)
        self.assertEqual(p["input"], [{"role":"user", "content":"Exact problem"}])
    def test_bounds(self):
        with self.assertRaises(ValueError):
            payload([], "a" * (MAX_MESSAGE + 1))
        with self.assertRaises(ValueError):
            payload([{"role":"user", "content":"x"}, {"role":"assistant", "content":"y"}] * MAX_CALLS, "x")
    def test_extract(self):
        self.assertEqual(extract({"status":"completed", "output":[{"type":"message", "content":[{"type":"output_text", "text":"OPEN"}]}]}), "OPEN")
        with self.assertRaises(ValueError):
            extract({"status":"completed", "output":[{"type":"web_search_call"}]})
        with self.assertRaises(ValueError):
            extract({"status":"incomplete"})
