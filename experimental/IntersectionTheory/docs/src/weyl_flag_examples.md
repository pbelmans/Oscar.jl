# Schubert calculus from the literature

All computations on this page take place in the **ordinary** Chow ring.
When a source gives a quantum presentation, we set the quantum parameter $q$ to zero.
The Schubert indices are reduced words, with the rightmost reflection acting first in the usual left-action convention.
See [Flags from root systems](@ref) for node numbering, duality and algorithms.

## [Two solutions on the Grassmannian](@id littlewood-richardson-flags)

How many projective planes in $\mathbb{P}^5$ meet each of three general lines
and meet each corresponding three-space in at least a line?
Each given line is contained in its corresponding three-space.
The condition for one such flag is the partition $(2,1)$ on $\mathrm{Gr}(3,6)$.

The complementary partition inside the three-by-three square is $(3,2,1)$.
The Littlewood–Richardson rule [Ful97](@cite) gives coefficient two
because the three isolated boxes of $(3,2,1)/(2,1)$ admit the lattice words $112$ and $121$.
The remaining terms in the square have coefficient one.
We can compare the reduced-word and partition calculations directly.

```jldoctest
julia> X = abstract_flag_variety(root_system(:A, 5), [3]);

julia> a = schubert_class(X, [2, 4, 3]);

julia> a^2
2*sigma[1,3,2,5,4,3] + sigma[2,1,3,2,4,3] + sigma[4,3,2,5,4,3]

julia> G = abstract_grassmannian(3, 6);

julia> b = schubert_class(G, [2, 1]);

julia> integral(a^3), integral(b^3)
(2, 2)
```

## Why the parity of a quadric matters

On a smooth even quadric $Q^{2m}$ the middle Schubert classes $a,b$
represent the two rulings by maximal linear subspaces.
Their sum is the middle hyperplane power.
For even $m$ two general members of the same ruling meet in a point.
For odd $m$ this happens for opposite rulings.
On $Q^{2m-1}$ the middle step instead doubles the unique class in codimension $m$.
See [Chaput, Manivel and Perrin, Section 4.1](https://arxiv.org/pdf/math/0609796#page=6).

```jldoctest
julia> for m in 3:4
         Q = abstract_flag_variety(root_system(:D, m+1), [1])
         a, b = basis(Q, m)
         @assert polarization(Q)^m == a+b
         println((m, integral(a^2), integral(a*b)))
       end
(3, 0, 1)
(4, 1, 0)

julia> Q = abstract_flag_variety(root_system(:B, 3), [1]; base=ZZ);

julia> polarization(Q)^3 == 2*only(basis(Q, 3))
true
```

## [Lagrangian subspaces and a factor of two](@id lagrangian-giambelli)

In the classical specialization of the presentation of
[Kresch and Tamvakis, Theorem 1](https://arxiv.org/abs/math/0306337),
the special classes on $\mathrm{LG}(3,6)$ satisfy $\sigma_1^2=2\sigma_2$.
This illustrates why it is useful to have an integral Schubert basis.
Dividing by two to define the codimension-two class would hide the multiplicity.

```jldoctest
julia> X = abstract_lagrangian_grassmannian(3; base=ZZ);

julia> h = polarization(X);

julia> h^2
2*sigma[2,3]

julia> u = schubert_class(X, [2, 3]);

julia> u^2
2*sigma[1,3,2,3]

julia> integral(u^3), integral(h^6)
(2, 16)

julia> a, b = basis(X, 3);

julia> integral(a^2), integral(a*b), integral(b^2)
(0, 1, 0)
```

Compare [the same intersection in Schubert2](@ref schubert2-isotropic).

### A Pfaffian on the Lagrangian Grassmannian

On $\mathrm{LG}(4,8)$ write $a,b,c,d$ for the four special classes
of codimensions one through four.
Equations (3)–(5) of [Kresch and Tamvakis, Theorem 1](https://arxiv.org/pdf/math/0306337#page=3)
give quadratic relations, then the two-part classes and finally the Pfaffian for any strict partition.
For $(3,2,1)$ append a zero part and expand the four-by-four Pfaffian.

```jldoctest
julia> X = abstract_lagrangian_grassmannian(4; base=ZZ);

julia> a, b, c, d = (schubert_class(X, i:4) for i in 4:-1:1);

julia> b^2 == 2*a*c - 2*d && c^2 == 2*b*d && iszero(d^2)
true

julia> s21, s31, s32 = a*b - 2*c, a*c - 2*d, b*c - 2*d*a;

julia> s32*a - s31*b + c*s21
sigma[4,3,2,4,3,4]
```

## An integral generator on the complete flag of type G₂

[Anderson, Corollary 5.7](https://arxiv.org/pdf/0712.2641#page=20)
presents the integral ring using two line classes $x_1,x_2$
and the codimension-three Schubert class $\alpha=\sigma_{s_1s_2s_1}$.
The first fundamental divisor is $x_1$, and the second is $x_1+x_2$.
Over the rationals one could recover $\alpha$ by dividing $x_1^3$ by two.
Over the integers the extra generator is essential.

```jldoctest
julia> X = abstract_flag_variety(root_system(:G, 2); base=ZZ);

julia> x1, h = basis(X, 1);

julia> x2 = h - x1;

julia> alpha = schubert_class(X, [1, 2, 1]);

julia> x1^2 + x2^2 == x1*x2 && x1^3 == 2*alpha && iszero(alpha^2)
true

julia> Tuple(integral(x1^k * x2^(6-k)) for k in 0:6)
(0, -2, -2, 0, 2, 2, 0)

julia> integral(x1^2*x2*alpha)
1
```

Every top product of divisors has even degree.
If $\alpha$ were an integral polynomial in the divisors, the last integral would also be even.

## Four linear sections in Mukai's classification

The table in the introduction to
[Dedieu and Manivel](https://arxiv.org/pdf/2105.08984#page=2)
gives four homogeneous varieties whose general three-dimensional linear sections
are prime Fano threefolds of genera seven through ten.
In order, these are the spinor tenfold, $\mathrm{Gr}(2,6)$, $\mathrm{LG}(3,6)$
and the adjoint variety of $G_2$.
For each ambient variety $X$, check that $-K_X=(\dim X-2)H$.
Adjunction then gives anticanonical class $H$ on the threefold,
and its degree $2g-2$ is the degree of $X$.

```jldoctest
julia> models = [(:D, 5, 5), (:A, 5, 2), (:C, 3, 3), (:G, 2, 2)];

julia> for (family, n, i) in models
         X = abstract_flag_variety(family, n, i)
         @assert -canonical_class(X) == (dim(X)-2)*polarization(X)
         println((dim(X), degree(X), 1 + div(ZZ(degree(X)), 2)))
       end
(10, 12, 7)
(8, 14, 8)
(6, 16, 9)
(5, 18, 10)
```

In type $D_5$ this uses the half-spin polarization.
The [Plücker class is twice that generator](https://arxiv.org/pdf/2204.02020#page=18).
In type $G_2$ interchanging the nodes keeps the dimension but changes the degree from 18 to 2, as the [other fivefold is a quadric](https://arxiv.org/pdf/0904.4824#page=4).

## The Cayley plane beyond its degree

In the notation of [IM05](@cite), [Section 5](https://arxiv.org/pdf/math/0306329#page=10),
let $s,t$ denote $\sigma'_4,\sigma''_4$
and let $a,b,c$ denote $\sigma_8,\sigma'_8,\sigma''_8$.
The first middle-dimensional class represents an octonionic line.
Two general such lines meet in a point.
The three middle classes form an orthonormal basis for the intersection pairing.

```jldoctest
julia> X = abstract_flag_variety(root_system(:E, 6), [1]);

julia> H = polarization(X);

julia> s, t = basis(X, 4);

julia> a, b, c = basis(X, 8);

julia> H^4 == s+t && H^8 == 2*a + 7*b + 5*c
true

julia> s^2 == a+b+c && s*t == 2*b+c && t^2 == a+2*b+2*c
true

julia> intersection_matrix([a,b,c]) == identity_matrix(QQ, 3)
true

julia> integral(a^2), integral(s^4), integral(t^4), integral(H^8 * H^8)
(1, 3, 9, 78)

julia> degree(X) == degree(abstract_cayley_plane(; presentation=:polynomial))
true
```

The middle-dimensional calculation explains the degree as $2^2+7^2+5^2=78$.
The last line compares with the polynomial presentation obtained by changing generators.

### A hyperplane section of the Cayley plane

The smooth hyperplane section is $F_4/P_4$,
as discussed by [Belmans, Kuznetsov and Smirnov](https://arxiv.org/abs/2005.01989).
One can compare more than just the degrees.
Pair the two codimension-four classes against each other and seven hyperplanes on the section.
On the Cayley plane the corresponding calculation takes eight hyperplanes.

```jldoctest
julia> function pairings(X)
         a, b = basis(X, 4)
         z = polarization(X)^(dim(X)-8)
         return (integral(a^2*z), integral(a*b*z), integral(b^2*z))
       end;

julia> Y = abstract_flag_variety(root_system(:F, 4), [4]);

julia> X = abstract_flag_variety(root_system(:E, 6), [1]);

julia> pairings(Y), pairings(X)
((14, 19, 26), (14, 19, 26))
```

The sum $14+2\cdot19+26=78$ recovers the common degree.

## Two different fifteenfolds of type F₄

Both end nodes give dimension 15 and 24 cells. Their divisor products distinguish them.
[Chaput and Perrin, Propositions 5.2 and 5.3](https://arxiv.org/pdf/0904.4824#page=21)
describe each ring using a hyperplane class and a codimension-four generator.
On the adjoint variety the square of this generator has coefficients 6 and 8.
On the hyperplane section of the Cayley plane both coefficients are 2.

```jldoctest
julia> R = root_system(:F, 4);

julia> X = abstract_flag_variety(R, [1]);

julia> h = polarization(X);

julia> s = schubert_class(X, [2, 3, 2, 1]);

julia> a, b = basis(X, 8);

julia> s^2 == 6*a+8*b && h^8 == 12*s^2
true

julia> integral(a*h^7), integral(b*h^7), degree(X)
(16, 40, 4992)

julia> Y = abstract_flag_variety(R, [4]);

julia> k = polarization(Y);

julia> t = schubert_class(Y, [1, 2, 3, 4]);

julia> t^2 == 2*sum(basis(Y, 8)) && 2*k^8 - 6*k^4*t + 3*t^2 == 0
true
```

On the first variety the class identity gives the numerical check $12(6\cdot16+8\cdot40)=4992$.

## A relation on the adjoint variety of type E₆

The Cayley plane and the adjoint variety correspond to different nodes of the same diagram.
On the adjoint variety, take the codimension-three and codimension-four classes
from [Chaput and Perrin, Proposition 5.4](https://arxiv.org/pdf/0904.4824#page=22).
Their first relation has degree eight.
It connects the two squares, the mixed product and powers of the hyperplane class.
The expression must vanish as a class, so every Schubert coefficient must vanish.

```jldoctest
julia> X = abstract_flag_variety(root_system(:E, 6), [2]);

julia> h = polarization(X);

julia> s = schubert_class(X, [3, 4, 2]);

julia> t = schubert_class(X, [1, 3, 4, 2]);

julia> h^8 - 6*h^5*s + 3*h^4*t + 9*h^2*s^2 - 12*h*s*t + 6*t^2
0
```

## Three generators for the Freudenthal variety

[Chaput, Manivel and Perrin, Theorem 2.5](https://arxiv.org/pdf/math/0607492#page=9)
give a presentation of the integral Chow ring of $E_7/P_7$.
Their generators $h,s,t$ have codimensions 1, 5 and 9.
The following computation checks a relation in each of codimensions 10, 14 and 18.
The last calculation counts the intersection of three general translates of the Schubert variety of class $t$.

```jldoctest
julia> X = abstract_freudenthal_variety(; base=ZZ);

julia> h = polarization(X);

julia> s = schubert_class(X, [2, 4, 5, 6, 7]);

julia> t = schubert_class(X, [6, 5, 4, 2, 3, 4, 5, 6, 7]);

julia> iszero(s^2 - 10*s*h^5 + 2*t*h + 4*h^10)
true

julia> iszero(2*s*t - 12*s*h^9 + 2*t*h^5 + 5*h^14)
true

julia> iszero(t^2 + 922*s*h^13 - 198*t*h^9 - 385*h^18)
true

julia> integral(t^3)
2
```

## Graded dimensions of the Freudenthal variety

How are the 56 cells of $E_7/P_7$ distributed by codimension?
We can check the root-height computation using the degrees of the basic Weyl group invariants.
Each degree $d$ contributes a factor $[d]_t=1+t+\cdots+t^{d-1}$ to the full flag polynomial.
The length-additive parabolic decomposition gives the partial flag polynomial by dividing by the Levi polynomial.
See [Hum90](@cite), Sections 1.10 and 3.15, and
[Armstrong, Figure 2.7](https://arxiv.org/pdf/math/0611106#page=46) for the degrees.

The Levi has semisimple type $E_6$.
Cancelling the common degrees $2,6,8,12$ leaves $[10]_t[14]_t[18]_t/([5]_t[9]_t)$.
The coefficients count Schubert classes in each codimension, including over $\mathbb Z$.

```jldoctest
julia> X = abstract_freudenthal_variety(; base=ZZ);

julia> S, t = polynomial_ring(ZZ, :t);

julia> P = (1 + t^5)*(1 + t^9)*sum(t^i for i in 0:13);

julia> b = betti_numbers(X);

julia> S(b) == P && b == length.(basis(X))
true

julia> b[10], length(basis(X, 9)), sum(b)
(3, 3, 56)
```

## Checking the Freudenthal degree

Lemma 22 of [Alekseevsky, Gutt, Manno and Moreno](https://arxiv.org/pdf/1606.02633#page=21)
lists 13188 for the degree of $E_7/P_7$ in its 56-dimensional representation.
We obtain **13110** in two ways.
The first uses the Weyl dimension formula.
The second follows the saturated chains in Bruhat order by multiplying by the divisor one step at a time.
All the edge multiplicities are one because the weight is minuscule.
See the [Hasse diagram in Section 2.3.2](https://arxiv.org/pdf/math/0607492#page=8) of Chaput, Manivel and Perrin.

```jldoctest
julia> X = abstract_freudenthal_variety();

julia> dim(X), euler_number(X), degree(X)
(27, 56, 13110)

julia> h = polarization(X);

julia> integral(foldl(*, Iterators.repeated(h, dim(X))))
13110
```

Using `h^27` here would repeat the first computation.
Top powers of divisors use the dimension formula directly.

## The five exceptional adjoint varieties

Table 2 of [Matsuo and Veselov](https://arxiv.org/pdf/1602.00350#page=3)
gives the dimension and degree of the projectivized minimal nilpotent orbit.
For each exceptional simple group, the highest root is a fundamental weight.
Mark its node to obtain the closed orbit in the projectivized adjoint representation.
We also check the [index formula of Chaput and Perrin, Section 2.1](https://arxiv.org/pdf/0904.4824#page=4) $-K_X=((\dim X+1)/2)H$.

```jldoctest
julia> for (family, n) in [(:G, 2), (:F, 4), (:E, 6), (:E, 7), (:E, 8)]
         R = root_system(family, n)
         theta = WeightLatticeElem(highest_root(R))
         i = only(j for j in 1:n if !iszero(theta[j]))
         X = abstract_flag_variety(R, i)
         @assert -2*canonical_class(X) == (dim(X)+1)*polarization(X)
         println(family, n, "/P", i, "  ", (dim(X), degree(X)))
       end
G2/P2  (5, 18)
F4/P1  (15, 4992)
E6/P2  (21, 151164)
E7/P1  (33, 141430680)
E8/P8  (57, 126937516885200)
```

The last example has 240 Schubert cells, one per long root by [Chaput and Perrin, Fact 2.7](https://arxiv.org/pdf/0904.4824#page=5).
The full flag variety of $E_8$ has one cell for every element of its Weyl group.
Here the polarization corresponds to $\rho$, the sum of all fundamental weights.

```jldoctest
julia> X = abstract_flag_variety(root_system(:E, 8));

julia> dim(X), euler_number(X), length(basis(X, 119))
(120, 696729600, 8)

julia> degree(X) == factorial(ZZ(120))
true
```
