"""Small exact examples of the local test, independent of the Lean proof."""
from collections import Counter
from math import isqrt

M, U, L, m = 256, 1024, 64, 256 * 9**2
t = 3*m
N = t+L+2
q = 2**L
assert 0 < L <= M and m % (4*M) == M and 3*U+L <= t


def allowed(i):
    small = i <= U and abs(i % (4*M)-M) >= L
    large = i+2*U+L <= t and i % (4*M) == M
    return small or large


def check(name, support, expected):
    ok = m in support and all(allowed(i) for i in support)
    assert ok == expected
    # Raw ordered sums, retaining all coefficients through t+L.
    freq = Counter({0: 1})
    ordered = sorted(support)
    num = sum(1 << (N-i) for i in ordered)
    for j in (1, 2, 3):
        step = Counter()
        for x, count in freq.items():
            for i in ordered:
                if x+i > t+L:
                    break
                step[x+i] += count
        freq = step
        nearby = [i for i in range(t-L+1, t+L) if i != t and freq[i]]
        # Multiply the exact dyadic numerator, preserving all carries.
        prod = (num**j) << t
        denom = 1 << (N*j)
        residue = ((prod+denom//2)//denom) % q
        if ok:
            assert not nearby and (freq[t] > 0) == (j == 3)
            assert residue == freq[t] and 2*len(ordered)**j < q
        elif j == 3:
            assert nearby
        print(name,len(ordered),j,freq[t],len(nearby),residue,sep=',')


if __name__ == '__main__':
    squares = {i*i for i in range(1, isqrt(N)+1)}
    kept = {i for i in squares if allowed(i)}
    print('case,ones,power,ordered_hits,other_occupied_positions,rounded_residue')
    check('filtered',kept,True)
    check('with_bits',kept | {2,3,7,10,11,13,14},True)
    check('broken',kept | {m+1},False)
    check('all_squares',squares,False)
