checked = 0
for P in range(3,141):
    # λ=1/K; after multiplying by K³ the retained-plane energy is
    # (K-1)(K*a-b)² for a*v+b*x, relative to the energy of v.
    K = P*P
    for a in range(-4,5):
        for b in range(-4,5):
            initial = K**3*a*a + K*(K-1)*b*b
            transfer = (K*a+(K-1)*b)**2
            assert initial-transfer == (K-1)*(K*a-b)**2
            checked += 1
    assert (K+(K-1)*K)**2 == K**3 + K*(K-1)*K**2
print(f'{checked} exact modal controls and 138 complete-transfer fixtures: PASS')
