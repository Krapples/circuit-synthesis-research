"""Exhaustively check the canonical-order criterion for small reader DAGs.

Each non-output region has two provider ports, each assigned to an earlier
region. A region carries one unique primary color. A valid evaluation order
processes provider regions before their readers, with the output last.
"""

from collections import Counter
from itertools import combinations_with_replacement, permutations, product
from types import SimpleNamespace

from certificate_decomposition import _add_canonical_region_order
from regional_synthesis import IDPool


def layouts(nodes, degree=2, readers=None):
    """Yield ordered port layouts for nodes 1..nodes, all targeting earlier regions."""
    readers = readers or (degree,) * nodes
    choices = tuple(tuple(combinations_with_replacement(range(source), count))
                    for source, count in enumerate(readers, 1))
    yield from product(*choices)


def edges_for(layout):
    return tuple((source, target)
                 for source, ports in enumerate(layout, 1)
                 for target in ports)


def _block_ids(readers, prefix_exclusions):
    boundaries = tuple(len(readers) + 1 - fixed.bit_count()
                       for fixed in prefix_exclusions)
    result, block, previous = {0: -1}, -1, None
    for region, degree in enumerate(readers, 1):
        key = degree, tuple(region < boundary for boundary in boundaries)
        if previous is not None and key != previous:
            block += 1
        result[region] = block
        previous = key
    return result


def valid_orders(nodes, edges, readers, prefix_exclusions=()):
    """Return non-output source-before-reader orders; region zero stays fixed last."""
    orders = []
    blocks = _block_ids(readers, prefix_exclusions)
    for order in permutations(range(1, nodes + 1)):
        position = {region: index for index, region in enumerate(order)}
        preserves_pattern = all(blocks[region] == blocks[nodes - rank]
                                for rank, region in enumerate(order))
        if preserves_pattern and all(position[source] < position[target]
                                     for source, target in edges if target):
            orders.append(order)
    return tuple(orders)


def pairwise_canonical(nodes, colors, edges, readers, prefix_exclusions=()):
    """Check that no smaller-color region was available earlier in descending order."""
    blocks = _block_ids(readers, prefix_exclusions)
    for earlier in range(nodes, 1, -1):
        for later in range(1, earlier):
            if blocks[earlier] != blocks[later]:
                continue
            if colors[earlier] > colors[later]:
                blocked = any(later < source <= earlier and target == later
                              for source, target in edges)
                if not blocked:
                    return False
    return True


def prefix_cuts_hold(nodes, colors, prefix_exclusions):
    regions = nodes + 1
    return all(any(colors[region] & fixed
                   for region in range(regions - fixed.bit_count()))
               for fixed in prefix_exclusions)


def relabel_colors(nodes, colors, order):
    result = {0: colors[0]}
    for rank, region in enumerate(order):
        result[nodes - rank] = colors[region]
    return result


def check(max_nodes=4):
    report = []
    for nodes in range(1, max_nodes + 1):
        readers = (2,) * nodes
        representatives = Counter()
        assignments = 0
        for layout in layouts(nodes, readers=readers):
            edges = edges_for(layout)
            orders = valid_orders(nodes, edges, readers)
            assert tuple(range(nodes, 0, -1)) in orders
            for color_order in permutations(range(1, nodes + 1)):
                # Color 0 belongs to the fixed output region; colors are unique.
                colors = {0: 0, **{region: color_order[region - 1]
                                   for region in range(1, nodes + 1)}}
                canonical = min(orders, key=lambda order: tuple(colors[r] for r in order))
                current = tuple(range(nodes, 0, -1))
                marked = pairwise_canonical(nodes, colors, edges, readers)
                assert marked == (current == canonical), (nodes, layout, colors, edges)
                if marked:
                    positions = {region: index for index, region in enumerate(current)}
                    key = (tuple(colors[r] for r in current),
                           tuple(sorted((positions[source], positions[target])
                                        for source, target in edges if target)))
                    representatives[key] += 1
                assignments += 1
        assert all(count == 1 for count in representatives.values())
        report.append(dict(nodes=nodes, assignments=assignments,
                           canonical_classes=len(representatives)))
    return report


def check_pattern(readers, prefix_exclusions=()):
    """Check the abstract criterion for a fixed, possibly mixed degree pattern."""
    nodes = len(readers)
    representatives = Counter()
    assignments = 0
    for layout in layouts(nodes, readers=readers):
        edges = edges_for(layout)
        orders = valid_orders(nodes, edges, readers, prefix_exclusions)
        current = tuple(range(nodes, 0, -1))
        assert current in orders
        for color_order in permutations(range(nodes + 1)):
            colors = {region: 1 << color_order[region]
                      for region in range(nodes + 1)}
            canonical = min(orders, key=lambda order: tuple(colors[r] for r in order))
            marked = pairwise_canonical(nodes, colors, edges, readers, prefix_exclusions)
            assert marked == (current == canonical), (readers, layout, colors, edges)
            if prefix_exclusions:
                before = prefix_cuts_hold(nodes, colors, prefix_exclusions)
                for order in orders:
                    after = prefix_cuts_hold(nodes, relabel_colors(nodes, colors, order),
                                             prefix_exclusions)
                    assert before == after, (readers, prefix_exclusions, colors, order)
            if marked:
                positions = {region: index for index, region in enumerate(current)}
                key = (tuple(colors[r] for r in current),
                       tuple(sorted((positions[source], positions[target])
                                    for source, target in edges if target)))
                representatives[key] += 1
            assignments += 1
    assert all(count == 1 for count in representatives.values())
    return dict(readers=readers, prefix_exclusions=prefix_exclusions, assignments=assignments,
                canonical_classes=len(representatives))


def check_encoder_clauses(nodes=3, readers=None, prefix_exclusions=()):
    """Check generated CNF clauses against every small topology/color assignment."""
    readers = readers or (2,) * nodes
    nodes = len(readers)
    atoms = tuple(1 << index for index in range(nodes + 1))
    pool = IDPool()
    port_owners = tuple(tuple(pool.id() for _ in range(source))
                        for source, degree in enumerate(readers, 1) for _ in range(degree))
    primary_owners = tuple(tuple(pool.id() for _ in range(nodes + 1)) for _ in atoms)
    topology = SimpleNamespace(owners=port_owners + primary_owners, atoms=atoms)
    clauses = []
    _add_canonical_region_order(topology, readers, clauses, prefix_exclusions)
    assignments = 0

    for layout in layouts(nodes, readers=readers):
        edges = edges_for(layout)
        for color_order in permutations(atoms):
            colors = {region: color_order[region] for region in range(nodes + 1)}
            true = set()
            port_index = 0
            for source, ports in enumerate(layout, 1):
                for target in ports:
                    true.add(port_owners[port_index][target])
                    port_index += 1
            for region, atom in enumerate(color_order):
                true.add(primary_owners[atoms.index(atom)][region])

            clauses_hold = all(any((literal in true) if literal > 0 else (-literal not in true)
                                   for literal in clause) for clause in clauses)
            assert clauses_hold == pairwise_canonical(nodes, colors, edges, readers,
                                                       prefix_exclusions), (
                readers, layout, colors, clauses_hold)
            assignments += 1
    return dict(nodes=nodes, assignments=assignments, symmetry_clauses=len(clauses))


if __name__ == "__main__":
    for row in check():
        print(row)
    print(check_pattern((3, 2, 2)))
    print(check_encoder_clauses())
    print(check_encoder_clauses(readers=(3, 2, 2)))
    prefix_cuts = (0b0011, 0b00111)
    print(check_pattern((2, 2, 2, 2), prefix_cuts))
    print(check_encoder_clauses(readers=(2, 2, 2, 2), prefix_exclusions=prefix_cuts))
