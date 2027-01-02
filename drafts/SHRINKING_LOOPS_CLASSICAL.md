# Why the Classical Pointwise Statement Is False

The [shrinking-loop theorem](SHRINKING_LOOPS.md) is an assertion in correlation functions. The distinction can be proved even if arbitrary Wilson characters on arbitrary contours are allowed.

## The Classical Pointwise Obstruction in Eight Dimensions of Colour Space

In four space-time dimensions take gauge group $SO(8)$ and identify its oriented Euclidean representation space $E$ with $\mathfrak{su}(3)$ equipped with $-\operatorname{Tr}(UV)$. We have $\operatorname{Ad}(SU(3))\subset SO(E)$. For skew endomorphisms $X,Y$ of $E$ put
$$
B(X,Y)=2X^3+X^2Y+YX^2\;,\qquad
P(F)=\operatorname{Pf} B(F_{12},F_{13})\;.
$$
This is an invariant polynomial of degree twelve in curvature. Conjugation by an orthogonal reflection reverses its sign, since the Pfaffian is the coefficient of the oriented volume in the fourth exterior power of the associated two-form, divided by $4!$.

With ordinary matrix units $E_{ij}$ in dimension three put
$$
X=\operatorname{ad}(i\operatorname{diag}(1,0,-1))\;,\qquad
Y=\operatorname{ad}\left(\sum_{i<j}(E_{ij}-E_{ji})\right)\;.
$$
We show directly that $B(X,Y)$ is nonsingular. In the ordered basis $R_{ij}=E_{ij}-E_{ji}$ for $ij=12,13,23$, followed by $I_{ij}=i(E_{ij}+E_{ji})$ in that order, then $i(E_{11}-E_{22}),i(E_{22}-E_{33})$, the matrix of the alternating form $\langle u,Bv\rangle$ has blocks
$$
\begin{pmatrix} A&T&0\\ -T^t&A'&C\\0&-C^t&0\end{pmatrix},
\quad A=\begin{pmatrix}0&-10&4\\10&0&-10\\-4&10&0\end{pmatrix},
\quad T=\operatorname{diag}(4,32,4),
\quad C=\begin{pmatrix}4&-2\\8&8\\-2&4\end{pmatrix}\;.
$$
Indeed $X$ takes $R_{ij}$ to $(d_i-d_j)I_{ij}$ and $I_{ij}$ to $-(d_i-d_j)R_{ij}$ with $d=(1,0,-1)$ and kills the last two basis elements. Thus $2X^3$ gives $T$. For $\{X^2,Y\}$ multiply each matrix entry of the form for $Y$ by the sum of the two eigenvalues of $X^2$, using $[E_{ij},E_{kl}]=\delta_{jk}E_{il}-\delta_{il}E_{kj}$. The middle skew block $A'$ will not be needed.

Let $(x,y,z)$ be in the kernel. The last row gives $y\in\ker C^t=\operatorname{span}(-4,1,-4)^t$, and $\ker A=\operatorname{span}(5,2,5)^t$. The two spanning vectors pair nontrivially under $T$, since $-80+64-80=-96$. Pairing the first row with the kernel of $A$ gives $y=0$, then $x\in\ker A$. Pairing the middle row with the kernel of $C^t$ now gives $x=0$. Since $C$ is injective, $z=0$. Thus the Pfaffian is nonzero.

In a neighbourhood of zero take the smooth connection $A_{\rm conn}=x_1 X\,dx_2+x_1Y\,dx_3$, multiplied by a smooth cutoff equal to one there, supported in a coordinate ball. At zero its two curvature components are $X,Y$. The whole connection takes values in the adjoint copy of $\mathfrak{su}(3)$. Let $J$ be a fixed orthogonal reflection of $E$ and take the second connection $J A_{\rm conn}J^{-1}$.

Every holonomy $U$ of the first connection belongs to $\operatorname{Ad}(SU(3))$ and has a nonzero fixed vector. Indeed a special unitary three by three matrix is diagonalisable and its adjoint action fixes the corresponding traceless diagonal subalgebra. Reflection $R_U$ in the hyperplane perpendicular to a fixed unit vector of $U$ commutes with $U$. Hence $J R_U$ has determinant one and conjugates $U$ to $J U J^{-1}$. The conjugating matrix may depend on the contour. Thus the two connections have identical Wilson characters on every loop in every representation of $SO(8)$, while $P$ at zero has opposite nonzero values.

No operation on those pointwise character values alone can recover $P$ on all smooth connections. In the quantum calculation the contractions in [L9](SHRINKING_LOOPS_GAUSSIAN.md#l9-reading-the-coefficients) sum over fluctuations in the **whole** Lie algebra of $SO(8)$. Pointwise equality on the two restricted connections imposes no such equality after integrating the other directions. This is why classical word polarisation and the quantum argument have different conclusions.

## Why the Representation Matters

For the defining representation of $SU(3)$, retaining only the real part of every character would impose complex conjugation on the observables. The real cubic $i\operatorname{Tr}(X^3)$ for a skew curvature component is odd under that conjugation and can be nonzero, for example at $X=i\operatorname{diag}(1,1,-2)$. This explains the use of both parts of a complex character. Likewise a single fixed smooth loop with only its constant removed has a classical quadratic symbol proportional to $s(C)s(C)^t$, of rank at most one. The scalar action density uses a rank-six matrix. The alternative paths and the linear mixing in the theorem are substantive.
