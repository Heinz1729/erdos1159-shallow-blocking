"""Enumerate true exterior lines and patched affine permutations over GF(8), GF(16)."""
from itertools import permutations


def field_tables(q, modulus):
    def mul(x, y):
        result = 0
        while y:
            if y & 1:
                result ^= x
            y >>= 1
            x <<= 1
            if x >= q:
                x ^= modulus
        return result
    return [[mul(x, y) for y in range(q)] for x in range(q)]


def linear_permutations(q):
    for basis in permutations(range(1, q), q.bit_length() - 1):
        values = [0]
        for b in basis:
            values.extend([x ^ b for x in values])
        if len(set(values)) == q:
            yield values


def examine(q, modulus):
    times = field_tables(q, modulus)
    first = [times[x][x] for x in range(q)]
    external = {(a, t) for a in range(1, q) for t in range(q)
                if all((first[x] ^ times[a][x]) != t for x in range(q))}
    assert len(external) == q * (q - 1) // 2
    count, snapshots = 0, {}

    def loads(graph):
        result = [[0] * q for _ in range(q)]
        for a in range(q):
            for x, y in enumerate(graph):
                result[a][y ^ times[a][x]] += 1
        return result

    for linear in linear_permutations(q):
        for shift in range(q):
            graph = [y ^ shift for y in linear]
            if any(y == first[x] for x, y in enumerate(graph)):
                continue
            tab = loads(graph)
            bad = {a for a in range(q) if max(tab[a]) > 1}
            d = len(bad)
            assert all(1 not in tab[a] for a in bad)
            k = max(map(max, tab))
            assert d * (k - 1) >= q - 1
            vals = [tab[a][t] for a, t in external]
            misses = vals.count(0)
            spill = sum(max(v - 1, 0) for v in vals)
            pairs = sum(v * (v - 1) // 2 for v in vals)
            assert 2 * spill == 2 * misses + q
            assert spill <= pairs and 2 * pairs <= k * spill
            assert 4 * misses >= q * (d - 1)
            count += 1
            if 1 < k < q and k not in snapshots:
                # One transposition inserts two new cells into this second layer.
                for x in range(q):
                    for y in range(x + 1, q):
                        if graph[y] == first[x] or graph[x] == first[y]:
                            continue
                        patched = graph.copy()
                        patched[x], patched[y] = patched[y], patched[x]
                        pt = loads(patched)
                        after = sum(pt[a][t] == 0 for a, t in external)
                        assert 4 * after + 8 * d >= q * (d - 1)
                        snapshots[k] = (d, misses, pairs, after)
                        break
                    if k in snapshots:
                        break
            if q == 16 and {2, 4}.issubset(snapshots):
                break
        if q == 16 and {2, 4}.issubset(snapshots):
            break
    assert 2 in snapshots and (q != 16 or 4 in snapshots)
    scope = "exhaustive fresh affine-additive permutations" if q == 8 else "fresh candidates through both examples"
    print(f"GF({q}): {len(external)} exterior lines; checked {count} {scope}")
    for k, (d, before, pairs, after) in sorted(snapshots.items()):
        print(f"  k={k}, directions={d}, holes={before}, exterior pairs={pairs}, holes after two new cells={after}")


if __name__ == "__main__":
    examine(8, 0b1011)
    examine(16, 0b10011)
