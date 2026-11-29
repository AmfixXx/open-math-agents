# Additional exponent exclusions for Erdős #1052 (Dzielnik)

Status: mathematical argument and exact integer tests PASS; Lean draft NOT COMPILED; no upstream PR or awarded points.

For e = v_11(n), assume every odd prime divisor of 1+11^e is 1 mod 3, as in H1/H2 of PR 91668, 92151, 92193. If e = 2^k times an odd integer, then 11^(2^k)+1 divides 11^e+1. Any odd divisor d of the former with d mod 3 = 2 has an odd prime divisor r = 2 mod 3, a contradiction. Thus these k are excluded:

| k | d | 11^(2^k) mod d | d mod 3 |
|---|---:|---:|---:|
| 16 | 149300051969 | 149300051968 | 2 |
| 31 | 184683593729 | 184683593728 | 2 |
| 35 | 19035295055873 | 19035295055872 | 2 |
| 35 | 5017758752309249 | 5017758752309248 | 2 |

The first two numbers are known in https://oeis.org/A273949 (Arkadiusz Wesolowski, 2016); the last two came from our bounded modular scan, not a claim of historical novelty. No primality certificate for d is needed. Independent checks in C++ using uint128_t multiplication and Python pow, plus explicit repeated squaring. Scan j from 1 to 2000000 for d = j*2^(k+1)+1; omit multiples of small primes 5,7,11,13,17,19,23,29,31. This is finite evidence, not an exhaustive theorem for other k. No direct hits in the scanned k=12 or k=13; no new contiguous lower bound on v2(e) beyond 12. The two k=35 witnesses represent the same exclusion. Search for the first two exact numbers in public PR titles/bodies had no matches; that does not establish priority.

Lean source is a draft using explicit small modular squarings rather than evaluating 11 to an enormous exponent. A separate exact-target proof and full kernel check are still required before submission. The candidate proof wrappers in proofs/ correspond to three different pending parents and must not be submitted together; each upstream PR should change just its own file after its parent is merged and checker accepts it.
