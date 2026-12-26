# Bundles and embeddings of flags

We discuss two constructions involving flag varieties.
First we explain how to work with homogeneous vector bundles on $G/P$.
We then consider the relative version of an isotropic flag variety,
associated to a vector bundle endowed with a nondegenerate alternating or symmetric form.

## Homogeneous bundles

To keep track of the equivariant structure of a bundle we work on `schubert_model(X)`.
We can also construct the flag variety directly with `presentation=:schubert`.

### Counting lines on a cubic surface

Let $S$ be the tautological subbundle on $X=\mathrm{Gr}(2,4)$.
A cubic form in four variables defines a section of $\operatorname{Sym}^3 S^\vee$.
Its zero locus parametrizes the lines on the corresponding cubic surface in $\mathbb P^3$.
As $\operatorname{Sym}^3 S^\vee$ has rank $4=\dim X$,
we can count the lines on a general cubic surface by integrating its top Chern class, see [EH16](@cite).

```jldoctest
julia> X = abstract_flag_variety(:A, 3, 2; base=ZZ);

julia> U = homogeneous_bundle(X, [1, 0, 0]);

julia> F = symmetric_power(U, 3);

julia> rank(F), integral(top_chern_class(F))
(4, 27)

julia> det(U) == OO(X, 1)
true
```

To specify a homogeneous bundle we give the highest weight of the **dual** of its fibre at $eP$,
in the basis of fundamental weights of $G$.
Only the coefficients at the unmarked vertices have to be nonnegative.
In the example above `U` is $S^\vee$.
Changing the second coefficient amounts to twisting by a power of the Plücker line bundle.
For instance, `homogeneous_bundle(X, [1, -1, 0])` gives `U * OO(X, -1)`.

As for [abstract bundles](@ref "Abstract bundles"), we can take formal differences of bundles.
Here we work in the equivariant Grothendieck ring $\mathrm K_G^0(G/P)$.
Two homogeneous bundles define the same class if and only if their fibres have the same character.
In particular, an extension and the direct sum of its subquotients define the same class.

For instance, on $\mathbb P^1$ the tautological sequence gives $[\mathcal O(-1)]+[\mathcal O(1)]=2[\mathcal O]$ in the ordinary Grothendieck ring.
Equivariantly the middle term is the trivial bundle with fibre the standard representation of $\mathrm{SL}_2$.
We see the difference if we compare the classes before and after taking the ordinary Chern character.

```jldoctest
julia> X = abstract_flag_variety(:A, 1; presentation=:schubert);

julia> F = OO(X, -1) + OO(X, 1); G = 2*OO(X);

julia> F == G, chern_character(F) == chern_character(G)
(false, true)
```

### An exceptional collection on the Cayley plane

The semisimple part of the Levi subgroup of $P_1$ in $E_6$ is of type $D_5$.
Its vector representation gives rise to the homogeneous bundle $S$ of rank $10$ on the Cayley plane considered in [FM15](@cite).
It carries a nondegenerate quadratic form with values in $\mathcal O(1)$.
We denote the kernel of the resulting morphism $\operatorname{Sym}^2 S\to\mathcal O(1)$ by $S_2$.

```jldoctest cayley_collection
julia> X = abstract_cayley_plane(; presentation=:schubert);

julia> S = homogeneous_bundle(X, [0, 0, 0, 0, 0, 1]);

julia> S2 = homogeneous_bundle(X, [0, 0, 0, 0, 0, 2]);

julia> rank(S), rank(S2), euler_characteristic(S)
(10, 54, 27)

julia> dual(S) == S*OO(X, -1) && symmetric_power(S, 2) == S2 + OO(X, 1)
true
```

Faenzi and Manivel construct a full exceptional collection of length $27$ using these bundles.
We check that the matrix of the Euler pairing is upper triangular with diagonal entries equal to $1$.
This is a necessary condition for exceptionality.
It does not imply the vanishing of the individual Ext groups.

```jldoctest cayley_collection
julia> A = [dual(S2), dual(S), OO(X)]; C = A[2:end];

julia> E = [F*OO(X, i) for i in 0:11 for F in (i < 3 ? A : C)];

julia> length(E) == euler_number(X) == 27
true

julia> all(euler_pairing(E[i], E[j]) == (i == j) for i in eachindex(E) for j in 1:i)
true
```

## Tangent bundles and Chern numbers

The tangent space at $eP$ is the $P$-representation $\mathfrak g/\mathfrak p$.
The weights of its dual are the positive roots outside the root system of the Levi subgroup.
After pullback to $G/B$ we can use the corresponding line bundles to compute Chern classes,
see [KT09](@cite).

For example, let $S$ be the tautological subbundle on the Lagrangian Grassmannian.
The tangent bundle is $\operatorname{Sym}^2 S^\vee$.
For a connected component of the Grassmannian of maximal isotropic subspaces of a quadratic space of even dimension
we obtain $\bigwedge^2 S^\vee$ instead.

```jldoctest
julia> L = abstract_lagrangian_grassmannian(3; presentation=:schubert);

julia> U = homogeneous_bundle(L, [1, 0, 0]);

julia> tangent_bundle(L) == symmetric_power(U, 2)
true

julia> D = abstract_spinor_variety(5; presentation=:schubert);

julia> V = homogeneous_bundle(D, [1, 0, 0, 0, 0]);

julia> tangent_bundle(D) == exterior_power(V, 2) && det(V) == OO(D, 2)
true

julia> chern_number(L, 2, 1, 1, 1, 1) == integral(chern_class(L, 2)*chern_class(L, 1)^4)
true

julia> chern_number(L, [2, 1, 1, 1, 1]), length(chern_numbers(L))
(30720, 11)
```

### Choosing a computation

In Schubert coordinates, to compute a single Chern class $c_k(F)$ we only need Schubert classes of codimension at most $k$.
The lower Chern classes computed along the way are stored on `F`.
To compute a Chern number we can apply Bott's residue formula [EG98](@cite) directly.
The function `chern_numbers` computes the contributions to all the Chern numbers at a fixed point in one go.
We use the same formulas for a flag variety given in polynomial coordinates.

For $d=\dim X$, the computations of $\int_X c_d$, $\int_X c_1^d$ and $\int_X c_1c_{d-1}$ do not require a sum over the fixed points.
For the last of these we use the formula of Libgober and Wood [LW90](@cite).
Chern classes can be computed with integral coefficients.
For the Chern character and the Todd class we use rational coefficients.

If the sum of the indices is less than the dimension, we can multiply by the appropriate power of the polarization.
For example, on the Cayley plane we have $c_2(T_X)=69H^2$, where $H$ is the hyperplane class.

```jldoctest
julia> X = abstract_cayley_plane();

julia> polarized_chern_number(X, 2) == 69*degree(X) == 5382
true
```

For $\int_X c_2 H^{d-2}$ we use the coefficient of $t^{d-2}$ in the Hilbert polynomial.
By Riemann–Roch this gives us $\int_X (c_1^2+c_2)H^{d-2}$ after multiplication by $12(d-2)!$.
The coefficient of $t^2$ in $\int_X (H+tc_1)^d$ gives the contribution of $c_1^2$ after division by $\binom d2$.
Both polynomials can be computed using the Weyl dimension formula.

## The Cayley plane in projective space

Let $X$ be the Cayley plane in its minimal embedding in $\mathbb P^{26}$,
and denote the hyperplane class by $H$.
By the Euler sequence and the normal bundle sequence we have $c(N_{X/\mathbb P^{26}})=(1+H)^{27}/c(T_X)$.
We recover the Chern classes of the normal bundle in codimensions $1$, $2$ and $4$
computed in [IM05](@cite), Proposition 7.1.

```jldoctest
julia> X = abstract_cayley_plane(; presentation=:schubert); f = projective_embedding(X);

julia> ambient_dim(f), rank(normal_bundle(f))
(26, 10)

julia> H = polarization(X); s, t = basis(X, 4);

julia> c = total_chern_class(normal_bundle(f));

julia> (c[1], c[2], c[4]) == (15*H, 102*H^2, 1107*s + 1113*t)
true

julia> h = polarization(codomain(f));

julia> pullback(f, h) == H && pushforward(f, one(chow_ring(X))) == 78*h^10
true
```

The Chow ring of the ambient projective space has rational coefficients.
To obtain the ring homomorphism `pullback_morphism(f)` we therefore work with rational coefficients on $X$ as well.
Indeed, the pullback of $1/2$ is half the fundamental class of $X$.
If we work with integral coefficients on $X$ we can still pull back the hyperplane class using `pullback(f, h)`.

### The Euler number of a hyperplane section

A smooth hyperplane section $Y$ of the Cayley plane $X$ is isomorphic to $F_4/P_4$, see [BKS23](@cite).
By the normal bundle sequence its tangent bundle has class $[T_X|_Y]-[\mathcal O_Y(1)]$ in $\mathrm K^0(Y)$.
Hence we can compute the Euler number of $Y$ in the Chow ring of $X$.

```jldoctest
julia> X = abstract_cayley_plane(); Y = abstract_flag_variety(:F, 4, 4);

julia> T = tangent_bundle(X) - OO(X, 1);

julia> integral(polarization(X)*top_chern_class(T)) == euler_number(Y) == 24
true
```

### Moving to polynomial coordinates

By default we describe the Chow ring of a flag variety by generators and relations.
For the classical groups we use the tautological bundles, see [Two presentations in type A](@ref).
For the exceptional groups we can do this for any choice of marked vertices,
with rational coefficients.

By Borel's presentation the rational Chow ring of $G/P$ is the ring of $W_P$-invariants in the symmetric algebra of the weight lattice over $\mathbb Q$,
modulo the ideal generated by the homogeneous $W$-invariants of positive degree, see [CMP08](@cite).
For the larger examples in type $E$ we mark one vertex at a time.
We choose the order so that the fibres of the successive projections have few Schubert cells.
The Schubert divisors still occur in the order of the marked vertices in the standard Dynkin diagram.
We keep the generators for the intermediate flag varieties,
so that we can write down the relations without expanding them in the fundamental weights.
Computing a Gröbner basis or the total Chern class of the tangent bundle can still be expensive.

For the exceptional flag varieties with at most $1152$ Schubert cells we have precomputed presentations in terms of Schubert classes.
For example, the rational Chow ring of the adjoint variety of type $E_8$ is generated by three Schubert classes.
We can use the usual operations on abstract varieties.

```jldoctest
julia> X = abstract_flag_variety(:E, 8, 8);

julia> Tuple(degree(Int, x) for x in gens(X))
(1, 6, 10)

julia> dim(X), degree(X), euler_number(X)
(57, 126937516885200, 240)
```

For the Cayley plane the separate constructor `abstract_cayley_plane()`
retains the four generators $H,\sigma'_4,\sigma_8,p$ of [IM05](@cite).

The function `schubert_model` gives us access to the Schubert basis of such a flag variety.
For example, consider the two classes $s,t$ of codimension $4$ on the Cayley plane.
We can compute their product in either presentation.

```jldoctest
julia> Y = abstract_flag_variety(:E, 6, 1);

julia> X = schubert_model(Y); s, t = basis(X, 4);

julia> Y(s*t) == Y(s)*Y(t)
true

julia> integral(Y(s)^4), integral(Y(t)^4)
(3, 9)
```

The change of basis is computed separately in each codimension as it is needed.
In the same way, `Y(F)` gives the underlying abstract bundle of a homogeneous bundle `F` on `X`.

We can also choose our own homogeneous generators of positive degree for the Chow ring with rational coefficients.
The resulting `AbstractVariety` can be used to transport classes and bundles to this presentation.
For example, we can form the projective bundle associated to the dual of the tautological subbundle on $\mathrm{Gr}(2,4)$.

```jldoctest
julia> G = abstract_flag_variety(:A, 3, 2; presentation=:schubert);

julia> Y = abstract_variety(G, [polarization(G), first(basis(G, 2))]);

julia> V = Y(homogeneous_bundle(G, [1, 0, 0]));

julia> dim(projective_bundle(V)), integral(top_chern_class(symmetric_power(V, 3)))
(5, 27)
```

## Relative isotropic flags

Let $E$ be a vector bundle on $X$, endowed with a nondegenerate bilinear form with values in $\mathcal O_X$.
We consider the bundle of flags of isotropic subspaces in the fibres of $E$.
As in the construction of ordinary flag bundles we specify the ranks of the subbundles in the flag.
We work with rational coefficients.

| Type | Input | Isotropic dimensions |
|:--|:--|:--|
| B | `orthogonal_bundle(E)` of rank $2n+1$ | At most $n$ |
| C | `symplectic_bundle(E)` of rank $2n$ | At most $n$ |
| D | `orthogonal_bundle(E; euler_class=e)` of rank $2n$ | At most $n$, with a choice of component at $n$ |

The ambient rank is omitted.
The tautological bundles are the successive quotients in the isotropic flag.
The relative polarization is the sum of the Plücker classes.
In particular, on a spinor variety it is twice the ample generator of the Picard group.

### A Lagrangian Grassmann bundle

Let $V=\mathcal O(1)\oplus\mathcal O(2)$ on $\mathbb P^2$
and endow $E=V\oplus V^\vee$ with the hyperbolic alternating form.
The fibres of the Lagrangian Grassmann bundle $\pi\colon L\to\mathbb P^2$ are smooth three-dimensional quadrics.
For the tautological subbundle $S$ on $L$ we have $c(S)c(S^\vee)=\pi^\ast c(E)$.
Writing $H=-c_1(S)$ we obtain $H^2=2c_2(S)-\pi^\ast c_2(E)$ and $c_2(S)^2=0$.
Hence $\pi_\ast H^5=-4c_2(E)=20h^2$, where $h$ is the class of a line in $\mathbb P^2$.
Compare [DP17](@cite), Theorem 2.1.

```jldoctest
julia> X = abstract_projective_space(2); h = polarization(X);

julia> V = OO(X, 1) + OO(X, 2); E = V + dual(V);

julia> L = flag_bundle(symplectic_bundle(E), 2); p = structure_map(L);

julia> S = only(tautological_bundles(L));

julia> tangent_bundle(p) == symmetric_power(dual(S), 2)
true

julia> pushforward(p, polarization(p)^5) == 20*h^2
true

julia> F = flag_bundle(symplectic_bundle(E), 1, 2);

julia> dim(F), rank(tangent_bundle(structure_map(F))), euler_number(F)
(6, 4, 24)
```

### Orthogonal families and orientation

We now endow $E=V\oplus V^\vee$ with the hyperbolic symmetric form.
The isotropic lines in $E\oplus\mathcal O$ form a quadric bundle $\pi\colon Q\to\mathbb P^2$.
For its relative hyperplane class $H$ we have $\pi_\ast H^5=-2c_2(E)$,
see [DP17](@cite), Theorem 3.1.

For $E$ itself we choose the orientation for which the Euler class is $c_2(V)$.
On the other component of the bundle of maximal isotropic subspaces
the second Chern class of the tautological subbundle is the negative of the pullback of $c_2(V)$,
see [EG95](@cite).

```jldoctest
julia> X = abstract_projective_space(2); V = OO(X, 1) + OO(X, 2);

julia> E = V + dual(V);

julia> Q = flag_bundle(orthogonal_bundle(E + OO(X)), 1);

julia> pushforward(structure_map(Q), polarization(Q)^5) == 10*point_class(X)
true

julia> e = top_chern_class(V); D = orthogonal_bundle(E; euler_class=e);

julia> Y = flag_bundle(D, 2; component=:minus);

julia> top_chern_class(only(tautological_bundles(Y))) == -pullback(structure_map(Y), e)
true
```

More generally, if $S$ is the largest isotropic subbundle in the flag,
the bundle $S^\perp/S$ inherits a nondegenerate form.
In even orthogonal rank we also use its Euler class.
For instance, this accounts for the two middle-dimensional classes on an even-dimensional quadric.

## Reference

### Homogeneous bundles and their characteristic classes

```@docs
HomogeneousBundle
homogeneous_bundle(::WeylFlagVariety, ::WeightLatticeElem)
homogeneous_bundle(::WeylFlagVariety, ::AbstractVector{<:Oscar.IntegerUnion})
line_bundle(::WeylFlagVariety, ::Oscar.IntegerUnion)
line_bundle(::WeylFlagVariety, ::SchubertChowRingElem)
OO(::WeylFlagVariety, ::Union{Oscar.IntegerUnion,SchubertChowRingElem})
tangent_bundle(::WeylFlagVariety)
cotangent_bundle(::WeylFlagVariety)
canonical_bundle(::WeylFlagVariety)
chern_class(::HomogeneousBundle, ::Oscar.IntegerUnion)
top_chern_class(::HomogeneousBundle)
total_chern_class(::HomogeneousBundle)
chern_character(::HomogeneousBundle)
todd_class(::HomogeneousBundle)
euler_characteristic(::HomogeneousBundle)
euler_pairing(::HomogeneousBundle, ::HomogeneousBundle)
chi(::Oscar.IntegerUnion, ::WeylFlagVariety)
chern_number(::WeylFlagVariety, ::AbstractVector{<:Oscar.IntegerUnion})
chern_numbers(::WeylFlagVariety)
polarized_chern_number
```

### Projective embeddings and change of presentation

```@docs
FlagEmbedding
projective_embedding(::WeylFlagVariety, ::SchubertChowRingElem)
structure_map(::WeylFlagVariety)
ambient_dim(::FlagEmbedding)
codomain(::FlagEmbedding)
polarization(::FlagEmbedding)
normal_bundle(::FlagEmbedding)
pullback(::FlagEmbedding, ::MPolyQuoRingElem)
pullback(::FlagEmbedding, ::AbstractBundle)
pushforward(::FlagEmbedding, ::SchubertChowRingElem)
pushforward(::FlagEmbedding, ::HomogeneousBundle)
pullback_morphism(::FlagEmbedding)
pushforward_morphism(::FlagEmbedding)
abstract_variety(::WeylFlagVariety)
schubert_model(::AbstractVariety)
abstract_variety(::WeylFlagVariety, ::AbstractVector{<:SchubertChowRingElem})
```

### Isotropic flag bundles

```@docs
IsotropicBundle
symplectic_bundle(::AbstractBundle)
orthogonal_bundle(::AbstractBundle)
flag_bundle(::IsotropicBundle, ::AbstractVector{<:Oscar.IntegerUnion})
```
