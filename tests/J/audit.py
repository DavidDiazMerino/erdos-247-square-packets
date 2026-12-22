"""Finite local carry tests. Small windows independent of the global construction."""
from collections import Counter

m, bits, gap = 41**2, 5, 128
background = {i*i for i in range(1,17)}


def test(mask, bad=False):
    support = background | {m}
    support.update(m+r for r in range(1,bits+1) if mask & (1 << (bits-r)))
    if bad:
        support.add(m+bits+1)
    raw = Counter({0:1})
    for d in range(1,7):
        W = d*bits
        t = d*m+W
        N = t+gap+2
        # The largest exponent of a product of fewer than d terms is below the window.
        assert (d-1)*max(support) <= t-gap
        step = Counter()
        for u, count in raw.items():
            for i in support:
                step[u+i] += count
        raw = step
        clear = all(s <= t-gap or t-W <= s <= t or t+gap <= s for s in raw)
        assert clear != bad
        weight = sum(freq << (t-s) for s,freq in raw.items() if t-W <= s <= t)
        # Reconstruct the residue of the rounded scaled power by exact integer arithmetic.
        prefix = sum(1 << (N-i) for i in support)
        numer, denom = (prefix**d) << t, 1 << (N*d)
        residue = ((numer+denom//2)//denom) % (1 << gap)
        if not bad:
            assert weight == ((1 << bits)+mask)**d == residue
        else:
            # Loss of isolation does not force a carry. Check the full packet independently.
            assert residue == ((2*((1 << bits)+mask)+1)**d + (1 << (d-1))) // (1 << d)
        yield d,weight,residue


if __name__ == '__main__':
    print('case,degree,checked,exact_matches,weight_for_10101,residue_for_10101')
    for bad in (False,True):
        runs = [list(test(mask,bad)) for mask in range(1 << bits)]
        for row in zip(*runs):
            d,w,r = row[0b10101]
            print('broken' if bad else 'allowed',d,len(row),sum(a==b for _,a,b in row),w,r,sep=',')
