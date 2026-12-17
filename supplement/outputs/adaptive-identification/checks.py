"""Finite diagnostics for Adaptive Identification with Restricted Binary Questions.

Run with Python 3.9 or later, with assertions enabled. No external packages.
The bounds for unbounded dimension rely on the written arguments.
"""
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations


def subsets(xs):
    for r in range(len(xs) + 1):
        yield from combinations(xs, r)


def bits(mask):
    return tuple(i for i in range(mask.bit_length()) if mask >> i & 1)


def rank(vectors):
    pivots = {}
    for x in vectors:
        while x:
            i = x.bit_length()
            if i not in pivots:
                pivots[i] = x
                break
            x ^= pivots[i]
    return len(pivots)


def size(x):
    return bin(x).count("1")


def evaluate(g, x):
    return size(g & x) % 2


def decision_problem(n):
    # Sets of candidates are bit masks on the entire n-dimensional cube.
    cube = range(1 << n)
    yes = [sum(evaluate(g, x) << x for x in cube) for g in cube]

    @cache
    def depth(T, B):
        if T & (T - 1) == 0:
            return 0
        # Use only splitting tests. A nonseparating family has infinite depth.
        best = float("inf")
        for g in B:
            U = T & yes[g]
            if U and U != T:
                best = min(best, 1 + max(depth(U, B), depth(T ^ U, B)))
        return best

    return yes, depth


def projections():
    n = 3
    yes, depth = decision_problem(n)
    cube = range(1 << n)
    full = (1 << len(cube)) - 1
    families = [(0,) + tail for tail in subsets(tuple(cube)[1:])]
    count = Counter()

    @cache
    def representatives(T, J):
        # One point per distinct answer pattern. Queries in J are constant
        # on each group, so this implements the pattern tree directly.
        groups = {}
        for x in bits(T):
            groups[tuple(evaluate(g, x) for g in J)] = x
        return sum(1 << x for x in groups.values())

    def minority(T, g):
        a = size(T & yes[g])
        return min(a, size(T) - a)

    for B in families:
        if rank(B) != n:
            continue
        subfamilies = [(J, rank(J)) for J in families if set(J) <= set(B)]
        lifts = []
        for f in B[1:]:
            J = tuple(g for g in B if g ^ f in B)
            for plane in (yes[f], full ^ yes[f]):
                cuts = {min(yes[g] & plane, ~yes[g] & plane) for g in B}
                assert 2 * len(cuts) == 2 * len(B) - len(J)
            groups = defaultdict(list)
            for v in bits(yes[f]):
                zeros = tuple(g for g in B if not evaluate(g, v))
                groups[tuple(evaluate(g, v) for g in J)].append((v, zeros))
            assert len(groups) == 1 << (rank(J) - 1)
            for choices in groups.values():
                best = max(len(zeros) for v, zeros in choices)
                for v, zeros in choices:
                    if len(zeros) == best:
                        assert rank(zeros) == n - 1
                        lifts.append((v, zeros))
            # The same crossing vector may maximize for different f.
        for T in range(1, full + 1):
            h = depth(T, B)
            assert h <= n
            count["systems"] += 1
            for f in B[1:]:
                U = T & yes[f]
                assert max(depth(U, B), depth(T ^ U, B)) >= h - 1
            for J, r in subfamilies:
                U = representatives(T, J)
                assert depth(U, J) >= r - (n - h)
                assert all(minority(U, g) <= minority(T, g) for g in J)
                count["patterns"] += 1
            differences = {x ^ y for x, y in combinations(bits(T), 2)}
            for v, zeros in lifts:
                if v not in differences:
                    assert representatives(T, zeros) == T
                    assert h <= depth(T, zeros) <= n - 1
                    count["missing"] += 1
        count["maximizers"] += len(lifts)
    assert count["systems"] == 92 * 255 and count["missing"] > 0
    return dict(count)


def bases(rows, n, columns):
    # Remove successive bases of the augmented rows. Test every legal r.
    t = len(rows)
    R = rank(x | (1 << n) for x in rows)
    L = 1 + (R - 1).bit_length()
    m = max(min(size(c), t - size(c)) for c in columns)
    U = set(rows)
    for r in range(1, 2 + (t - 1) // R):
        assert len(U) >= t - (r - 1) * R
        C = len({tuple(x >> i & 1 for x in sorted(U)) for i in range(n)})
        assert C ** r <= 1 << (2 * r + L * m)
        basis = []
        for x in sorted(U):
            if rank(y | (1 << n) for y in basis + [x]) > len(basis):
                basis.append(x)
        assert len(basis) == rank(x | (1 << n) for x in U)
        U.difference_update(basis)
    return r


def local_flats():
    cube = set(range(8))
    count = 0
    for j in (1, 2):
        spaces = [{0, x} for x in range(1, 8)] if j == 1 else [
            {x for x in cube if not evaluate(g, x)} for g in range(1, 8)]
        for mask in range(256):
            E = set(bits(mask))
            single = double = 0
            for center in E:
                valid = [V for V in spaces if all(center ^ x in E for x in V)]
                single += not valid
                double += not any(A & B == {0} for A, B in combinations(valid, 2))
            for times, bad in enumerate((single, double), 1):
                assert bad ** (1 << j) <= 1 << (3 * ((1 << j) - 1) + times * j)
            count += 1
    return count


def blocks():
    # Two independent directions in each three-bit block. The center
    # path is forced on full flats. Two crossing lines only force a
    # pairwise distinction for the corresponding fixed-address argument.
    pairs = [(a, b) for a in range(1, 8) for b in range(1, 8) if a != b]
    masks = [m for m in range(64) if size(m) < 4]
    count = cheaper_center = 0
    for a, b in pairs:
        for c, d in pairs:
            center = 45
            moves = (a, b, c << 3, d << 3)
            lines = {center} | {center ^ v for v in moves}
            flats = lines | {center ^ a ^ b, center ^ ((c ^ d) << 3)}
            assert all(len({x & m for x in lines}) < len(lines) for m in masks)
            assert all(any(x != center and not ((x ^ center) & m) for x in flats)
                       for m in masks)
            cheaper_center += any(all(v & m for v in moves) for m in masks)
            count += 1
    assert 0 < cheaper_center < count
    return count, cheaper_center


def punctures():
    # All spanning three-bit systems containing the coordinate basis
    # and zero, and all nonempty prescribed sets. Check all branches.
    @cache
    def hit(S):
        if not S:
            return 0
        assert 0 not in S
        return 1 + min(hit(frozenset(x for x in S if not (x >> i & 1)))
                       for i in bits(min(S)))

    counts = Counter()
    for more in subsets((3, 5, 6, 7)):
        cols = (0, 1, 2, 4) + more
        rows = tuple(sum(evaluate(x, y) << i for i, y in enumerate(cols))
                     for x in range(8))
        for choice in range(1, 128):
            S = frozenset(rows[j+1] for j in bits(choice))
            counts["systems"] += 1
            L = (len(S) + 1).bit_length()
            h = hit(S) - 1
            weights, span = [1] * len(cols), {0}
            for j in range(h, 0, -1):
                cost, v = min((sum(weights[i] for i in bits(v)), v) for v in S - span)
                assert j * cost <= L * sum(weights)
                span |= {v ^ w for w in span}
                for i in bits(v):
                    weights[i] *= 2
            todo = [(1 << len(cols)) - 1]
            seen = set()
            while todo:
                mask = todo.pop()
                if mask in seen:
                    continue
                seen.add(mask)
                V = {v & mask for v in rows}
                F = frozenset(v & mask for v in S)
                assert 0 not in F and hit(F) > h
                counts["states"] += 1
                counts["merges"] += len(F) < len(S)
                small = {x for x in V - {0}
                         if not any(y & ~x == 0 for y in V - {0, x})}
                for x in small - F:
                    assert 2 * len({y & ~x for y in V}) == len(V)
                    assert hit(frozenset(y & ~x for y in F)) >= hit(F)
                    todo.append(mask & ~x)
                    counts["deletions"] += 1
                for w in {size(x) for x in F}:
                    if any(size(x) <= L * w for x in small - F):
                        continue
                    light = tuple(v for v in F if size(v) <= w)
                    patterns = {tuple(x >> i & 1 for x in light) for i in bits(mask)}
                    assert len(patterns) <= len(S) + 1
                    counts["stops"] += 1
    assert counts["systems"] == 16 * 127 and counts["merges"] and counts["stops"]
    return dict(counts)


def lists(n):
    yes, depth = decision_problem(n)
    coordinates = tuple(1 << i for i in range(n))
    counts = Counter()
    nontrivial = repeated = forced = 0
    for T in range(1, 1 << (1 << n)):
        rows = bits(T)
        t = len(rows)
        D = rank(x ^ rows[0] for x in rows)
        columns = tuple(sum(evaluate(g, x) << i for i, x in enumerate(rows))
                        for g in coordinates)
        alphabet = frozenset(columns)
        mask = (1 << t) - 1
        classes = {min(c, c ^ mask) for c in alphabet} | {0}
        assert rank(classes) == D
        assert len(alphabet) <= 2 * len(classes)
        h = depth(T, coordinates)
        assert h <= min(t - 1, D)
        counts[t, alphabet] += 1
        fixed = min(size(m) for m in range(1 << n)
                    if len({x & m for x in rows}) == t)
        assert h <= fixed <= D
        if fixed == D and D:
            assert 2 * (len(classes) - 1) <= t * (t - 1)
            forced += 1
        repeated += bases(rows, n, columns)
        # Test all possible thresholds d-b+1 at this length. The ratio
        # bound 16/9 here is only a small-cube diagnostic.
        for d in range(max(1, D), n + 1):
            for b in range(1, d + 1):
                if h >= d - b + 1:
                    assert t >= d - b + 2
                    assert 9 * len(classes) <= 16 * t * (1 << (D - d + b - 1))
                    nontrivial += 1
        if n == 3:
            # Enumerate all choices for one linear bit and one color bit.
            a = sum((T & col) in (0, T) for col in yes)
            c = sum((T & col) in (0, T) for col in range(1 << (1 << n)))
            assert a == 1 << (n - D) and c == 1 << ((1 << n) - (t - 1))
    assert all(m <= len(A) ** n for (t, A), m in counts.items())
    return dict(lists=sum(counts.values()), alphabets=len(counts),
                bad_list_thresholds=nontrivial, fixed_full_rank=forced, bases=repeated)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    print("Projections", projections())
    for dimension in (3, 4):
        print("List count", dimension, lists(dimension))
    print("Flat cases", local_flats())
    print("Block cases and cheaper center paths", blocks())
    print("Support deletion", punctures())
