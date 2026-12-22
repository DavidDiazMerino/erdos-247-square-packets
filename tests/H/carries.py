"""Finite binary truncations. Python 3.10+ and standard library only."""
from collections import Counter
from math import isqrt
from random import Random


def variants(n):
    squares = {i*i for i in range(1, isqrt(n)+1)}
    words = set()
    j = 1
    while 4**j < n:
        word = bin(j)[3:]
        ones = {4**j+i for i, bit in enumerate(word, 1) if bit == '1'}
        assert not ones.intersection(squares | words)
        words.update(i for i in ones if i <= n)
        j += 1
    rng = Random(247)
    scattered = set()
    while len(scattered) < len(words):
        i = rng.randint(1, n)
        if i not in squares:
            scattered.add(i)
    yield 'squares', squares
    yield 'words', squares | words
    yield 'scattered', squares | scattered
    yield 'odd+words', {x for x in squares if x % 2} | words


def audit(n, support):
    # Compare exact integer multiplication to a convolution followed by carries.
    raw = Counter(i+j for i in support for j in support)
    assert raw.total() == len(support)**2
    z = sum(1 << (n-i) for i in support)
    product = z*z
    packed = bytearray((2*n+7)//8)
    carry = 0
    for t in range(2*n, 0, -1):
        carry, bit = divmod(raw[t]+carry, 2)
        k = 2*n-t
        packed[k//8] |= bit << (k%8)
    assert carry == 0 and int.from_bytes(packed, 'little') == product
    return len(support), len(raw), product.bit_count()


if __name__ == '__main__':
    print('N,variant,ones,distinct_sums,ones_in_squared_prefix')
    for n in (4096, 65536, 262144):
        for name, support in variants(n):
            print(n, name, *audit(n, support), sep=',')
