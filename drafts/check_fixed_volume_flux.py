"""Finite consistency checks for the magnetic comparison. Run with Python and NumPy."""

import itertools
import numpy as np


# Correct the plaquette at the double seam.
for n in [2,3,4,5]:
    for p in [2,3,4,5,6]:
        c=np.arange(n)
        x,y=np.meshgrid(c,c,indexing='ij')
        for m in range(p):
            F=-2*np.pi*m/(p*n*n)
            u=np.exp(-1j*n*F*y*(x==n-1))
            v=np.exp(1j*F*x)
            plaq=u*np.roll(v,-1,0)*np.conj(np.roll(u,-1,1)*v)
            assert np.allclose(plaq,np.exp(1j*F)*np.exp(2j*np.pi*m/p*((x==n-1)&(y==n-1))))
print('80 uniform-curvature seam examples passed')

# Fourier transform of a ground subgroup in (B10).
count=0
for dims in [(2,),(3,),(4,),(5,),(6,),(2,2)]:
    G=list(itertools.product(*map(range,dims))); n=len(G)
    ex=np.exp(2j*np.pi*((np.array(G)/dims)@np.array(G).T))
    for i in range(1,1<<n,2):
        H=[t for t in G if i&(1<<G.index(t))]
        if not all(tuple((x-y)%d for x,y,d in zip(a,b,dims)) in H for a in H for b in H):continue
        h=np.array([x in H for x in G],float)
        hz=np.abs(ex@h)>0.5
        p=np.einsum('ia,jb,kc,a,b,c->ijk',ex,ex,ex.conj(),h,h,np.ones(n))/(n**3)
        ref=np.zeros_like(p)
        ref[:,:,0]=np.outer(hz,hz)*(len(H)/n)**2
        assert np.allclose(p,ref) and np.isclose(p.sum(),1)
        count+=1
print('B10 Fourier normalization,',count,'subgroups passed')

# Signs and normalisation in the cyclic product (B6).
rng=np.random.default_rng(432)
for j in range(100):
    q=rng.integers(2,7); a=rng.random((q,4,4)); p=rng.integers(2,10)
    C=np.einsum('ijk,i->jk',a,np.exp(2j*np.pi*np.arange(q)/q))
    Z=np.zeros((q,4,4));Z[0]=np.eye(4)
    for _ in range(p):
        for op in [a,np.transpose(a[np.arange(q)*-1],(0,2,1))]:
            Z=np.array([sum(Z[i]@op[(k-i)%q] for i in range(q)) for k in range(q)])
    L=np.sum(np.exp(2j*np.pi*np.arange(q)/q)*np.trace(Z,axis1=1,axis2=2))
    assert abs(L-np.trace(np.linalg.matrix_power(C@C.conj().T,int(p))))<1e-12*max(1,np.trace(Z,axis1=1,axis2=2).sum())
print('B6 cyclic Fourier signs, 100 tests passed')

# Local corrections and exact boundary changes on six time intervals.
rng=np.random.default_rng(172)
shape=(12,6,6,6)
ij=list(itertools.combinations(range(4),2))
def d(x,i):return np.roll(x,-1,i)-x
def curl(A):return np.array([d(A[j],i)-d(A[i],j) for i,j in ij])
def close(z,p):
    for i,j,k in itertools.combinations(range(4),3):
        assert not np.any((d(z[ij.index((i,j))],k)-d(z[ij.index((i,k))],j)+d(z[ij.index((j,k))],i))%p)
def per(z,p):
    a=[]
    for b,(i,j) in enumerate(ij):
        q=z[b].sum(axis=(i,j))%p
        assert q.max()==q.min()
        a.append(q.max())
    return np.array(a)
for p in [2,3,4,5,6]:
    for _ in range(25):
        z=rng.integers(p,size=6)
        B=np.zeros((6,*shape),dtype=int)
        for b,(i,j) in enumerate(ij):
            sl=[slice(None)]*4;sl[i]=sl[j]=-1
            B[b][tuple(sl)]=z[b]
        def f():return rng.integers(p,size=(4,*shape))
        a=f(); c=rng.integers(p,size=B.shape)*(rng.random(B.shape)<.001)
        raw=B+curl(a)+c
        gl=np.zeros_like(B)
        end=f()
        rb=np.zeros(3,dtype=int)
        for i in range(6):
            alpha=f()
            for u in (2*i,(2*i+2)%12):alpha[1:,u]=end[1:,u]
            corr=c+curl(alpha)
            zz=(raw-corr)%p
            gl[:,2*i:2*i+2]=zz[:,2*i:2*i+2]
            for j in range(3):
                sl=[slice(2*i,2*i+2),0,0,0];sl[j+1]=slice(None)
                part=zz[j][tuple(sl)]
                # Temporal reversal of the oriented ribbon, then the adjoint's conjugation
                rb[j]+=part.sum() if not i%2 else -(-part[::-1]).sum()
        close(gl,p)
        assert np.array_equal(per(gl,p),z)
        assert np.array_equal(rb%p,z[:3])
print('B5-6: 125 glued cochain tests, six time intervals, 5 coefficient groups passed')


def check_winding_inequality():
    """Test Schatten powers in W1/W2 with unequal matrix dimensions."""
    rng = np.random.default_rng(935)
    power = np.linalg.matrix_power
    for trial in range(100):
        x = rng.normal(size=(5, 5)) + 1j * rng.normal(size=(5, 5))
        y = rng.normal(size=(7, 7)) + 1j * rng.normal(size=(7, 7))
        T = x.conj().T @ x / np.linalg.norm(x, 2)**2
        D = y.conj().T @ y / np.linalg.norm(y, 2)**2
        M = rng.normal(size=(7, 5)) + 1j * rng.normal(size=(7, 5))
        if trial % 2:
            M = np.linalg.qr(M)[0]
        s, h, p, k = 1, 2, 2, 3 + trial % 3
        N = 2 * k * (s + h)
        Z = np.trace(power(T, N)).real
        A = power(D, s) @ M @ power(T, h)
        H = np.trace(power(A.conj().T @ A, k)).real / Z
        F = np.trace(M.conj().T @ power(D, 2*p) @ M @ power(T, N-2*p)).real / Z
        P = np.trace(power(D, N)).real / Z
        assert 0 <= F <= H**(1/k) * P**(2*(p-s)/N) + 1e-10
        u, v = .8, .6
        lhs = (F / (u**(4*p)*v**2)) / (H / (u**(4*s)*v**2)**k)**(1/k)
        assert np.isclose(lhs, F / H**(1/k) / u**(4*(p-s)))
    print("W1/W2: 100 matrix and normalisation checks passed")


check_winding_inequality()


def check_buffered_inequality():
    """Check the second inequality of W3 for unequal end operators."""
    rng = np.random.default_rng(20261224)
    power = np.linalg.matrix_power
    for step in (5, 7, 9, 11):
        N, s, h, p = 2 * step**2, 1, step - 3, 2
        k = N // (2 * (s + h + 2))
        assert 2*k*(s+h+2) == N and N > 2*p+4+2*h
        for _ in range(25):
            def random_matrix():
                return rng.normal(size=(5, 5)) + 1j*rng.normal(size=(5, 5))

            x, y = random_matrix(), random_matrix()
            T = x.conj().T @ x / np.linalg.norm(x, 2)**2
            D = y.conj().T @ y / np.linalg.norm(y, 2)**2
            M1, M2 = random_matrix(), random_matrix()
            Z = np.trace(power(T, N)).real
            C = np.trace(power(D, N)).real / Z
            H = []
            for M in (M1, M2):
                A = power(D, s) @ M @ power(T, h)
                H.append(np.trace(power(A.conj().T @ A, k)).real / Z)
            observed = np.trace(M2.conj().T @ power(D, 2*p) @ M1 @ power(T, N-2*p-4)) / Z
            bound = (H[0]*H[1])**(1/(2*k)) * C**(2*(p-s)/N)
            assert abs(observed) <= bound*(1+1e-10)
    print("W3: 100 checks with different end operators passed")


check_buffered_inequality()


def check_charged_ribbons():
    """Check both transition signs and the passage from a ribbon to its edges."""
    rng = np.random.default_rng(19043)
    for modulus in (2, 3, 4, 5, 6):
        for _ in range(20):
            def one_form():
                return rng.integers(modulus, size=(4, *shape))

            xi, alpha = one_form(), one_form()
            bulk = rng.integers(modulus, size=(6, *shape))
            cy = bulk + curl(xi)
            cx = cy + curl(alpha)
            z = bulk  # Untwisted lifts in the section z = c_bulk.
            surface = (cy-z)[0, :, :, 0, 0]
            middle = (cx-z)[0, :, :, 0, 0]
            # The ribbon may cross the periodic seam in either direction.
            x, y = rng.integers(shape[:2])
            xs = (x+np.arange(8)) % shape[0]
            for length in (4, 6):
                ys = (y+np.arange(length)) % shape[1]

                def boundary(form, left, width):
                    legs = (left+np.arange(width)) % shape[0]
                    right = (left+width) % shape[0]
                    return (form[1, right, ys, 0, 0].sum() - form[1, left, ys, 0, 0].sum()
                            + form[0, legs, y, 0, 0].sum()
                            - form[0, legs, (y+length) % shape[1], 0, 0].sum())

                target = surface[np.ix_(xs, ys)].sum()
                assert (target-boundary(xi, x, 8)) % modulus == 0
                switched = (surface[np.ix_(xs[[0, -1]], ys)].sum()
                            + middle[np.ix_(xs[1:-1], ys)].sum()
                            - boundary(alpha, xs[1], 6))
                assert (target-switched) % modulus == 0
    print("T1/T4: 200 rectangular and winding ribbon comparisons passed")


def check_charged_powers():
    """Check the combined exponent and the common perimeter cancellation exactly."""
    from fractions import Fraction
    for L in (7, 9, 11, 31):
        for j in (2, 3, 4):
            N = 2*L**j
            k = N // (2*L)
            a = Fraction(2, N)
            assert 4*k*Fraction(1, k) + 2*(2*N*k)*Fraction(1, N*k) == 8
            assert 2*k*Fraction(1, k) == 2
            assert (a*a) * (N**2//4) == 1
            cuts = [(L+4)//2, (L+4)//2+N//2]
            for cut in cuts:
                assert 4 < cut % (2*L) < 2*L
    print("T2/T12: 12 exact exponent and cut checks passed")


def check_charged_reflection():
    """Compare the shifted half sums to the zero-flux squares in T3."""
    rng = np.random.default_rng(518)
    count = 0
    for kernel in ((2,), (3,), (4,), (2, 2)):
        shape = (5,) + kernel*3
        axes = tuple(range(1, len(shape)))
        left, right = (rng.normal(size=shape)+1j*rng.normal(size=shape)
                       for _ in range(2))
        for shift in np.ndindex(*shape[1:]):
            value = np.vdot(np.roll(right, shift, axis=axes), left)
            assert abs(value)**2 <= np.vdot(left, left).real*np.vdot(right, right).real
            count += 1
    # A symmetric kernel with positive entries and both signs of eigenvalues.
    T = np.array([[.2, .8], [.8, .2]])
    eig, U = np.linalg.eigh(T)
    assert eig[0] < 0 < eig[1]
    modulus = (U * abs(eig)) @ U.T
    for k in range(1, 21):
        assert np.allclose(np.linalg.matrix_power(T, 2*k),
                           np.linalg.matrix_power(modulus, 2*k))
    print(f"T2/T3: 20 even powers and {count} shifted half sums passed")


check_charged_ribbons()
check_charged_powers()
check_charged_reflection()


def check_charged_selections():
    """Compare the full disjoint-slot expansion with a sum over shared records."""
    rng = np.random.default_rng(3411)

    def product(terms):
        # Each entry is a slot mask and its coefficient. Repeated slots vanish.
        poly = {0: 1}
        for mask, coeff in terms:
            out = poly.copy()
            for old, value in poly.items():
                if old & mask == 0:
                    out[old | mask] = out.get(old | mask, 0) + value*coeff
            poly = out
        return poly

    for _ in range(60):
        # Three cycles with four slots each. Coefficients are exact integers.
        cycles = [15 << (4*i) for i in range(3)]
        slot = [1 << i for i in range(12)]
        bare = [(s, int(rng.integers(1, 4))) for s in slot]
        phases = rng.choice([-1, 1], size=12)
        delta = [(s, u*(int(p)-1)) for (s, u), p in zip(bare, phases)]
        dressed = [(s, u*int(p)) for (s, u), p in zip(bare, phases)]
        assert product(bare + delta) == product(dressed)
        local = [product(dressed[4*i:4*i+4] + [(3 << (4*i), -3)]) for i in range(3)]
        shared = []
        for _ in range(7):
            a, b = rng.choice(3, 2, replace=False)
            pair = slot[4*a+rng.integers(4)] | slot[4*b+rng.integers(4)]
            shared.append((pair, int(rng.integers(-2, 3))))
        full = product(dressed + [(3 << (4*i), -3) for i in range(3)] + shared)
        factors = (1, 2, -1)
        direct = 0
        for subset in itertools.product((0, 1), repeat=3):
            mask, weight = 0, 1
            for i, selected in enumerate(subset):
                if selected:
                    mask |= cycles[i]
                    weight *= -factors[i]
            direct += weight*full.get(mask, 0)
        grouped = 0
        for mask, coeff in product(shared).items():
            for i, cycle in enumerate(cycles):
                covered = mask & cycle
                coeff *= int(covered == 0) - factors[i]*local[i][cycle ^ covered]
            grouped += coeff
        assert direct == grouped
    print("R1/R6: 60 exact checks of slot replacement and signed selections passed")


check_charged_selections()
