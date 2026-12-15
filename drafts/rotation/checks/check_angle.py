"""Heat integrals for the line and square and an independent 3D FFT check.
All lengths in units of the longitudinal period. No gauge field sampled.
"""
from math import exp, pi, sqrt, cos, erf
import numpy as np
from scipy.integrate import quad

def kernel(x,t,b=1):
    if t<.08*b*b:
        return sum(exp(-(x-n*b)**2/(4*t)) for n in range(-7,8))/sqrt(4*pi*t)
    return (1+2*sum(exp(-4*pi*pi*t*n*n/b**2)*cos(2*pi*n*x/b) for n in range(1,9)))/b
def segment(l,t):
    # Integral of the longitudinal heat kernel over two parallel segments
    if t>.04:
        return l*l+2*sum(exp(-4*pi*pi*t*n*n)*(np.sin(pi*n*l)/(pi*n))**2 for n in range(1,16))
    def primitive(x):
        return .5*x*erf(x/(2*sqrt(t)))+sqrt(t/pi)*exp(-x*x/(4*t))
    return sum(primitive(n+l)+primitive(n-l)-2*primitive(n) for n in range(-6,7))
def heat(r,side,square):
    b=sqrt(5) if side==5 else 1.
    def integrand(logt):
        t=exp(logt)
        def pair(x,y):
            if side==5:x,y=(2*x+y)/b,(-x+2*y)/b
            return kernel(x,t,b)*kernel(y,t,b)
        w=kernel(0,t)
        if square:w=4*(w-kernel(.2,t))*segment(.2,t)
        return t*w*(pair(r,0)-pair(.6*r,.8*r))
    return quad(integrand,-24,4,epsabs=1e-14,limit=250)[0]
def discrete(n,side):
    # Exact lattice dispersion on the terminal grid at depth zero. Sum
    # momentum component 1 analytically, then Fourier transform the other two.
    delta=0.
    for i in range(side):
        a,b=((2*i/5,i/5) if side==5 else (0.,0.))
        x,y=np.ogrid[:n,:n]
        w=2*np.arcsinh(np.sqrt(np.sin(pi*(x+a)/n)**2+np.sin(pi*(y+b)/n)**2))
        if i==0:w[0,0]=1.
        coeff=n/(2*np.sinh(w)*np.tanh(n*w/2))
        if i==0:coeff[0,0]=(n*n-1)/12
        mat=np.fft.ifft2(coeff)
        def f(u,v):
            return np.real(mat[u,v]*np.exp(2j*pi*(a*u+b*v)/n))
        delta+=f(n//4,0)-f(3*n//20,n//5)
    return delta/side
for side in [1,5]:
    for r in [.1,.25,.4,.5]:
        g=heat(r,side,False);j=heat(r,side,True)
        print(f"volume {side}, R={r:.2f}, Delta G={g:.12g}, Delta I={j:.12g}")
        if side==1:assert g>0 and j>0
        else:assert abs(g)+abs(j)<1e-12
    vals=[discrete(n,side) for n in (40,80,160,320,640)]
    target=heat(.25,side,False)
    print("lattice Delta G(R=.25)",vals)
    errors=np.abs(np.array(vals)-target)
    assert np.all(errors[1:]<.30*errors[:-1])
    print("Richardson corrected error",abs((4*vals[-1]-vals[-2])/3-target))
