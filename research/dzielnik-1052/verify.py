# Independent exact-integer audit. No dependency on primality tests.
witnesses = [
    (16, 149300051969),
    (31, 184683593729),
    (35, 19035295055873),
    (35, 5017758752309249),
]
for k,d in witnesses:
    assert pow(11, 1 << k, d) == d-1
    assert d % 2 == 1 and d % 3 == 2
    x = 11 % d
    for _ in range(k):
        x = x*x % d
    assert x == d-1
    print(k, d, x, "PASS")
