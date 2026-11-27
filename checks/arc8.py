"""Independently enumerate fresh arc layers in the affine chart of PG(2,8)."""
from collections import Counter
from itertools import combinations, permutations

Q = 8


def multiply(x, y):
    product = 0
    while y:
        if y & 1:
            product ^= x
        y >>= 1
        x <<= 1
        if x & Q:
            x ^= 0b1011  # X^3 + X + 1
    return product


def holes_if_arc(f):
    holes = 0
    multiplicities = set()
    for slope in range(1, Q):
        counts = [0] * Q
        for x, y in enumerate(f):
            counts[y ^ multiply(slope, x)] += 1
        if max(counts) > 2:
            return None
        multiplicities.update(counts)
        for b, count in enumerate(counts):
            if count == 0:
                holes |= 1 << ((slope - 1) * Q + b)
    assert multiplicities == {0, 2}
    return holes


def disjoint(f, g):
    return all(x != y for x, y in zip(f, g))


def main():
    seed = tuple(multiply(x, x) for x in range(Q))
    seed_holes = holes_if_arc(seed)
    assert seed_holes.bit_count() == 28
    choices = []
    for f in permutations(range(Q)):
        if disjoint(f, seed):
            holes = holes_if_arc(f)
            if holes is not None:
                choices.append((f, holes))
    histogram = Counter()
    for (f, u), (g, v) in combinations(choices, 2):
        if disjoint(f, g):
            assert (u & v).bit_count() == Q * (Q - 2) // 4
            histogram[(seed_holes & u & v).bit_count()] += 1
    assert len(histogram) >= 2
    print("PG(2,8), seed y=x^2, 28 empty transverse lines.")
    print("Fresh cap-two permutations:", len(choices))
    print("Unordered feasible pairs:", sum(histogram.values()))
    print("Every pair leaves 12 transverse lines empty on the whole board.")
    print("Remaining SEED holes -> number of pairs:", sorted(histogram.items()))


if __name__ == "__main__":
    main()
