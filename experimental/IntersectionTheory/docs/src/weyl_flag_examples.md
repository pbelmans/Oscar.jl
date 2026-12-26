# Schubert calculus from the literature

We illustrate some computations in the Chow rings of flag varieties, using the conventions of [Flags from root systems](@ref).
Several of the presentations below are given in the literature for the small quantum cohomology ring.
In these cases we set the quantum parameter $q$ equal to zero.

## [Two solutions on the Grassmannian](@id littlewood-richardson-flags)

Consider three general flags $\ell_i\subset H_i\subset\mathbb P^5$,
where $\ell_i$ is a line and $H_i$ a linear subspace of dimension $3$.
How many planes meet each $\ell_i$ in at least a point and each $H_i$ in at least a line?

For each of the flags the condition on the plane is given by the Schubert class $\sigma_{2,1}$ on $\mathrm{Gr}(3,6)$.
The partition complementary to $(2,1)$ in the $3\times 3$ square is $(3,2,1)$.
By the Littlewood–Richardson rule [Ful97](@cite) the coefficient of $\sigma_{3,2,1}$ in $\sigma_{2,1}^2$ is $2$.
Indeed, the three boxes of the skew diagram $(3,2,1)/(2,1)$ admit the two lattice words $112$ and $121$.
We compute $\int_{\mathrm{Gr}(3,6)}\sigma_{2,1}^3$ using both descriptions of the Grassmannian.

```jldoctest
julia> X = abstract_flag_variety(root_system(:A, 5), [3]; presentation=:schubert);

julia> a = schubert_class(X, [2, 4, 3]);

julia> a^2
2*sigma[1,3,2,5,4,3] + sigma[2,1,3,2,4,3] + sigma[4,3,2,5,4,3]

julia> G = abstract_grassmannian(3, 6);

julia> b = schubert_class(G, [2, 1]);

julia> integral(a^3), integral(b^3)
(2, 2)
```

## The middle-dimensional classes on a quadric

On a smooth quadric $Q^{2m}$ the classes $a$ and $b$ of the two families of maximal linear subspaces
satisfy $a+b=h^m$, where $h$ denotes the hyperplane class.
If $m$ is even, two general members of the same family meet in a point.
If $m$ is odd, this holds for members of different families.

On $Q^{2m-1}$ we have $h^m=2[\mathbb P^{m-1}]$, see [CMP07](@cite), Section 4.1.

```jldoctest
julia> for m in 3:4
         Q = abstract_flag_variety(root_system(:D, m+1), [1]; presentation=:schubert)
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

Let $\sigma_i$ denote the special Schubert class of codimension $i$ on $\mathrm{LG}(3,6)$.
By [KT03](@cite), Theorem 1, we have $\sigma_1^2=2\sigma_2$.
In particular, the square of the ample generator of the Picard group generates a subgroup of index $2$
in $\mathrm{CH}^2(\mathrm{LG}(3,6))$.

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

On $\mathrm{LG}(4,8)$ we denote the four special Schubert classes by $a,b,c,d$, in order of increasing codimension.
We use the Giambelli formula of [KT03](@cite), Theorem 1, to compute the class corresponding to the strict partition $(3,2,1)$.
Appending a zero part gives a Pfaffian of order $4$.

```jldoctest
julia> X = abstract_lagrangian_grassmannian(4; base=ZZ);

julia> a, b, c, d = (schubert_class(X, i:4) for i in 4:-1:1);

julia> b^2 == 2*a*c - 2*d && c^2 == 2*b*d && iszero(d^2)
true

julia> s21, s31, s32 = a*b - 2*c, a*c - 2*d, b*c - 2*d*a;

julia> s32*a - s31*b + c*s21
sigma[4,3,2,4,3,4]
```

## The integral Chow ring of the complete flag variety of type G₂

In [And11](@cite), Corollary 5.7, the integral Chow ring is presented using two divisor classes $x_1,x_2$
and the Schubert class $\alpha=\sigma_{s_1s_2s_1}$ of codimension $3$.
The two Schubert divisors are $x_1$ and $x_1+x_2$.
We check that the divisor classes generate the Chow ring over $\mathbb Q$ and that we need the extra generator over $\mathbb Z$.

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

General linear sections of dimension $3$ of the spinor tenfold, $\mathrm{Gr}(2,6)$, $\mathrm{LG}(3,6)$
and the adjoint variety of type $G_2$ are prime Fano threefolds of genera $7$, $8$, $9$ and $10$, respectively,
see [DM22](@cite).
Indeed, in each case $-K_X=(\dim X-2)H$, where $H$ denotes the hyperplane class of the ambient homogeneous variety $X$.
By adjunction the restriction of $H$ to the threefold is its anticanonical class.
We recover the genus from the equality $\deg X=2g-2$.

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

For the spinor tenfold we use the half-spin embedding.
For $G_2$ the other maximal parabolic subgroup gives a five-dimensional quadric, see [CP11](@cite).

## The Chow ring of the Cayley plane

Following [IM05](@cite), Section 5,
let $s,t$ denote $\sigma'_4,\sigma''_4$
and let $a,b,c$ denote $\sigma_8,\sigma'_8,\sigma''_8$.
The first middle-dimensional class represents an octonionic line.
Two general such lines meet in a point.
The three middle classes form an orthonormal basis for the intersection pairing.

```jldoctest
julia> X = abstract_flag_variety(root_system(:E, 6), [1]; presentation=:schubert);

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

julia> degree(X) == degree(abstract_cayley_plane())
true
```

The middle-dimensional calculation explains the degree as $2^2+7^2+5^2=78$.
The last line compares with the polynomial presentation obtained by changing generators.

### A hyperplane section of the Cayley plane

A smooth hyperplane section of the Cayley plane is isomorphic to $F_4/P_4$, see [BKS23](@cite).
We compare the intersection numbers of the two Schubert classes of codimension $4$
with seven hyperplane classes on the section and with eight hyperplane classes on the Cayley plane.

```jldoctest
julia> function pairings(X)
         a, b = basis(X, 4)
         z = polarization(X)^(dim(X)-8)
         return (integral(a^2*z), integral(a*b*z), integral(b^2*z))
       end;

julia> Y = abstract_flag_variety(root_system(:F, 4), [4]; presentation=:schubert);

julia> X = abstract_flag_variety(root_system(:E, 6), [1]; presentation=:schubert);

julia> pairings(Y), pairings(X)
((14, 19, 26), (14, 19, 26))
```

The sum $14+2\cdot19+26=78$ recovers the common degree.

## The adjoint and coadjoint varieties of type F₄

Both $F_4/P_1$ and $F_4/P_4$ have dimension $15$ and admit a decomposition into $24$ Schubert cells.
Their Chow rings with rational coefficients are generated by the hyperplane class and a Schubert class of codimension $4$,
see [CP11](@cite), Propositions 5.2 and 5.3.
We compare the squares of the latter classes.

```jldoctest
julia> R = root_system(:F, 4);

julia> X = abstract_flag_variety(R, [1]; presentation=:schubert);

julia> h = polarization(X);

julia> s = schubert_class(X, [2, 3, 2, 1]);

julia> a, b = basis(X, 8);

julia> s^2 == 6*a+8*b && h^8 == 12*s^2
true

julia> integral(a*h^7), integral(b*h^7), degree(X)
(16, 40, 4992)

julia> Y = abstract_flag_variety(R, [4]; presentation=:schubert);

julia> k = polarization(Y);

julia> t = schubert_class(Y, [1, 2, 3, 4]);

julia> t^2 == 2*sum(basis(Y, 8)) && 2*k^8 - 6*k^4*t + 3*t^2 == 0
true
```

On the first variety the class identity gives the numerical check $12(6\cdot16+8\cdot40)=4992$.

## A relation on the adjoint variety of type E₆

The adjoint variety of type $E_6$ is $E_6/P_2$.
We check the relation in codimension $8$ between the hyperplane class and
the Schubert classes of codimensions $3$ and $4$ of [CP11](@cite), Proposition 5.4.

```jldoctest
julia> X = abstract_flag_variety(root_system(:E, 6), [2]; presentation=:schubert);

julia> h = polarization(X);

julia> s = schubert_class(X, [3, 4, 2]);

julia> t = schubert_class(X, [1, 3, 4, 2]);

julia> h^8 - 6*h^5*s + 3*h^4*t + 9*h^2*s^2 - 12*h*s*t + 6*t^2
0
```

## Three generators for the Freudenthal variety

In [CMP08](@cite), Theorem 2.5, the integral Chow ring of $E_7/P_7$
is presented in terms of generators $h,s,t$ of codimensions $1$, $5$ and $9$, respectively.
We verify the relations in codimensions $10$, $14$ and $18$,
and compute the number of points in the intersection of three general translates of the Schubert variety of class $t$.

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

We can also compute the ranks of the Chow groups of $E_7/P_7$ from the degrees of the basic invariants of the Weyl groups
of types $E_7$ and $E_6$, see [Hum90](@cite), Sections 1.10 and 3.15.
Writing $[d]_t=1+t+\cdots+t^{d-1}$, the Poincaré polynomial in the grading by codimension
is the quotient of the products of the factors $[d]_t$ for the two Weyl groups.
After cancelling the common factors for $d=2,6,8,12$ we obtain $[10]_t[14]_t[18]_t/([5]_t[9]_t)$.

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

## The degree of the Freudenthal variety

Let $h$ be the class of a hyperplane section of $E_7/P_7\subset\mathbb P^{55}$.
We compute its degree in two ways, using the Weyl dimension formula and by successive multiplication by $h$.
Since the fundamental weight is minuscule, all multiplicities in Chevalley's formula are equal to one.
The latter computation thus counts the maximal chains in the Hasse diagram of [CMP08](@cite), Section 2.3.2.

```jldoctest
julia> X = abstract_freudenthal_variety(; presentation=:schubert);

julia> dim(X), euler_number(X), degree(X)
(27, 56, 13110)

julia> h = polarization(X);

julia> integral(foldl(*, Iterators.repeated(h, dim(X))))
13110
```

Here we use `foldl` because `h^27` uses the same formula as `degree(X)`.

## The five exceptional adjoint varieties

The adjoint variety is the projectivization of the minimal nonzero nilpotent orbit.
For each exceptional simple group the highest root is a fundamental weight.
Marking the corresponding vertex gives the adjoint variety in its adjoint embedding.
We recover the dimensions and degrees given in [MV17](@cite), Table 2,
and verify the formula $-K_X=((\dim X+1)/2)H$ for the anticanonical class, see [CP11](@cite).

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

The Schubert cells of $E_8/P_8$ are indexed by the $240$ roots of $E_8$, see [CP11](@cite), Fact 2.7.
The full flag variety of $E_8$ has one cell for every element of its Weyl group.
Here the polarization corresponds to $\rho$, the sum of all fundamental weights.

```jldoctest
julia> X = abstract_flag_variety(root_system(:E, 8); presentation=:schubert);

julia> dim(X), euler_number(X), length(basis(X, 119))
(120, 696729600, 8)

julia> degree(X) == factorial(ZZ(120))
true
```
