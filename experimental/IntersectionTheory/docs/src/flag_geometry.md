# Bundles and embeddings of flags

Use a [flag from a root system](@ref "Flags from root systems") to calculate
with homogeneous bundles, or start with a vector bundle over an
`AbstractVariety` to construct a family of isotropic flags.
The first construction uses Schubert classes. The second uses Chern generators over the base.

## Homogeneous bundles

### Counting lines on a cubic surface

A cubic polynomial on a four-dimensional vector space restricts to a binary
cubic on each plane. It vanishes identically on the plane precisely when the
corresponding line lies on the cubic surface.
On $X=\mathrm{Gr}(2,4)$ this gives a section of $\operatorname{Sym}^3 S^\vee$,
where $S$ is the rank-two tautological bundle.
Its rank is four, the dimension of $X$. The top Chern class counts the lines
on a general cubic surface [EH16](@cite).

```jldoctest
julia> X = abstract_flag_variety(:A, 3, 2; base=ZZ);

julia> U = homogeneous_bundle(X, [1, 0, 0]);

julia> F = symmetric_power(U, 3);

julia> rank(F), integral(top_chern_class(F))
(4, 27)

julia> det(U) == OO(X, 1)
true
```

The input is the highest weight of the **dual fibre** in fundamental-weight coordinates.
Thus $U=S^\vee$ and the label at node 2 twists by the Plücker line.
Only labels on unmarked nodes must be nonnegative. For example,
`homogeneous_bundle(X, [1,-1,0])` is `U * OO(X,-1)`.
OSCAR applies the Demazure operators for a reduced word of the longest
Levi element [Dem74](@cite). Keeping the ambient weight lattice records
the central character as well as the semisimple part.

The objects represent equivariant K-classes. Equality compares characters.
This retains more information than equality of ordinary Chern characters.
It forgets extension data. A nontrivial action of the unipotent radical
can be replaced in K-theory by the associated graded representation.

### An exceptional collection on the Cayley plane

The Levi of $E_6/P_1$ has semisimple type $D_5$.
Its vector representation gives the rank-ten bundle $S$ of
[Faenzi and Manivel, main theorem](https://arxiv.org/pdf/1201.6327#page=2).
The form on $S$ takes values in $\mathcal O(1)$.
Removing this summand from the symmetric square gives $S_2$.

```jldoctest cayley_collection
julia> X = abstract_cayley_plane();

julia> S = homogeneous_bundle(X, [0, 0, 0, 0, 0, 1]);

julia> S2 = homogeneous_bundle(X, [0, 0, 0, 0, 0, 2]);

julia> rank(S), rank(S2), euler_characteristic(S)
(10, 54, 27)

julia> dual(S) == S*OO(X, -1) && symmetric_power(S, 2) == S2 + OO(X, 1)
true
```

The collection consists of three twists of a block of length three,
followed by nine twists of its last two terms.
For an exceptional collection, the Euler pairing matrix is upper triangular
with ones on the diagonal. We can check this numerical consequence for
all 27 objects. This test alone cannot establish the vanishing of individual
Ext groups or fullness of the collection.

```jldoctest cayley_collection
julia> A = [dual(S2), dual(S), OO(X)]; C = A[2:end];

julia> E = [F*OO(X, i) for i in 0:11 for F in (i < 3 ? A : C)];

julia> length(E) == euler_number(X) == 27
true

julia> all(euler_pairing(E[i], E[j]) == (i == j) for i in eachindex(E) for j in 1:i)
true
```

## Tangent bundles and Chern numbers

The tangent representation at the origin is $\mathfrak g/\mathfrak p$.
Its dual weights are the positive roots outside the Levi.
Individual roots need only define line bundles on the **full** flag.
The symmetric characteristic classes descend to the partial flag.
See [Kotschick and Terzić, Lemma 2](https://arxiv.org/pdf/0709.3026#page=5)
for the Borel–Hirzebruch formula.

For a Lagrangian subspace, a first-order deformation is a map to its dual.
Differentiating isotropy says the map is symmetric.
For a maximal subspace in an even-dimensional quadratic space the map is skew-symmetric.

```jldoctest
julia> L = abstract_lagrangian_grassmannian(3);

julia> U = homogeneous_bundle(L, [1, 0, 0]);

julia> tangent_bundle(L) == symmetric_power(U, 2)
true

julia> D = abstract_spinor_variety(5);

julia> V = homogeneous_bundle(D, [1, 0, 0, 0, 0]);

julia> tangent_bundle(D) == exterior_power(V, 2) && det(V) == OO(D, 2)
true

julia> chern_number(L, 2, 1, 1, 1, 1) == integral(chern_class(L, 2)*chern_class(L, 1)^4)
true

julia> chern_number(L, [2, 1, 1, 1, 1]), length(chern_numbers(L))
(30720, 11)
```

### Choosing a computation

| Goal | Method | Work required |
|:--|:--|:--|
| One low Chern class | `chern_class(F, k)` | Bruhat levels through $k$, with lower classes cached on $F$ |
| All Chern classes | `total_chern_class(F)` | A single triangular solve through the rank or dimension |
| One Chern number | `chern_number(X, parts)` | Usually one pass through the fixed points |
| All Chern numbers | `chern_numbers(X)` | One shared pass, with one result per partition of the dimension |
| The index of a homogeneous bundle | `euler_characteristic(F)` | Weyl dimension polynomial on its weights |

For a class, evaluate the Chern series on the fixed points and eliminate
lower terms as in [Algorithms and practical limits](@ref).
At each fixed point we need a whole column of Schubert restrictions.
Read its reduced word from right to left, accumulating the contributions
of all reduced subwords in [Billey’s formula](https://arxiv.org/abs/1309.0254).
Every suffix of a minimal representative is minimal, so we can discard
nonminimal indices immediately. Each column is discarded after use.

For a number, [Bott's residue formula](https://arxiv.org/pdf/alg-geom/9508001#page=10)
allows us to divide by the product of tangent weights and sum.
The polarization's Weyl orbit indexes the fixed points.
We evaluate at the negative sum of fundamental coweights, which pairs
nontrivially with every root. Up to sign, each tangent weight at a fixed
point then evaluates to the height of a positive root. The product of
all positive root heights is a common denominator for every summand.
We accumulate integer numerators and perform one final exact division per Chern number.
Chern classes work over `ZZ` and `QQ`. Chern characters and Todd classes require `QQ`.

For dimension $d$, the numbers $\int c_d$, $\int c_1^d$ and $\int c_1 c_{d-1}$
avoid enumeration entirely. The third uses the quadratic term of the
[Libgober–Wood expansion](https://perso.imj-prg.fr/olivier-debarre/wp-content/uploads/sites/34/2023/02/Betti.pdf#page=4)
of the $\chi_y$ genus, with $\chi(\Omega^p)=(-1)^p b_{2p}$.
A general fixed-point computation on $E_8/B$ still has 696,729,600 summands.

## The Cayley plane in projective space

For an ample divisor the projective target is determined by the corresponding
highest weight [Qureshi and Szendrői, Section 3](https://arxiv.org/pdf/1008.1947#page=4).
The embedding records operations on Chow and K-classes. It does not construct
coordinate equations. Use `ambient_dim` to avoid building a large projective space.
The projective target uses rational coefficients.
The Euler sequence gives the ordinary K-class of its tangent bundle on the flag.
The calculation treats the ambient vector space as a trivial bundle and forgets
its group action. Compare Chern classes when using another equivariant lift.

For the Cayley plane, the Euler and normal exact sequences give
$c(N)=(1+H)^{27}/c(T_X)$.
We recover the first two and the fourth of the ten classes in
[Iliev and Manivel, Proposition 7.1](https://arxiv.org/pdf/math/0306329#page=14).

```jldoctest
julia> X = abstract_cayley_plane(); f = projective_embedding(X);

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

### The Euler number of a hyperplane section

A smooth hyperplane section of the Cayley plane is $F_4/P_4$
[Belmans, Kuznetsov and Smirnov](https://arxiv.org/abs/2005.01989).
Its tangent bundle is the restriction of the virtual class $T_X-\mathcal O(1)$.
Integrating the top Chern class on the section amounts to multiplying by
the hyperplane class on $X$. Compare with the independent root-height product.

```jldoctest
julia> X = abstract_cayley_plane(); Y = abstract_flag_variety(:F, 4, 4);

julia> T = tangent_bundle(X) - OO(X, 1);

julia> integral(polarization(X)*top_chern_class(T)) == euler_number(Y) == 24
true
```

### Moving to polynomial coordinates

The default `abstract_cayley_plane()` now returns the same kind of flag as
`abstract_flag_variety(:E, 6, 1)`. Existing calculations using `gens` or
`AbstractVarietyMap` can use `abstract_cayley_plane(; presentation=:polynomial)`.
It retains the generators `H, s4p, s8, p` and the map to projective space.
The relations and tangent class are computed from the Schubert model.

For other rational flags, specify positive-degree generators.
Graded elimination turns dependencies among their products into relations and
checks the span against the Betti numbers in every degree.
Use the resulting variety as a function to transport classes and bundles
from the original flag. This also lets a homogeneous bundle serve as input
to the existing relative constructions.

```jldoctest
julia> G = abstract_flag_variety(:A, 3, 2);

julia> Y = abstract_variety(G, [polarization(G), first(basis(G, 2))]);

julia> V = Y(homogeneous_bundle(G, [1, 0, 0]));

julia> dim(projective_bundle(V)), integral(top_chern_class(symmetric_power(V, 3)))
(5, 27)
```

## Relative isotropic flags

Start with an abstract vector bundle over a rational base.
A wrapper records the supplied nondegenerate scalar-valued form.
The constructor checks necessary Chern class identities. It cannot infer or
verify existence of a form from the numerical K-class.

| Type | Input | Isotropic dimensions |
|:--|:--|:--|
| B | `orthogonal_bundle(E)` of rank $2n+1$ | At most $n$ |
| C | `symplectic_bundle(E)` of rank $2n$ | At most $n$ |
| D | `orthogonal_bundle(E; euler_class=e)` of rank $2n$ | At most $n$, with a choice of component at $n$ |

Here dimensions are the ranks in the isotropic flag. Omit the ambient rank.
The tautological bundles are the successive isotropic subquotients.
The relative polarization is the sum of the Plücker divisors.
In particular, on a spinor fibre this uses twice the half-spin class.

### A nontrivial symplectic family

Take $V=\mathcal O(1)\oplus\mathcal O(2)$ on $\mathbb P^2$ and give
$E=V\oplus V^\vee$ the hyperbolic alternating form.
The fibres of the Lagrangian Grassmann bundle are three-dimensional quadrics.
Writing $S$ for the tautological subbundle, we have
$c(S)c(S^\vee)=c(\pi^*E)$.
For $H=-c_1(S)$ this gives $H^2=2c_2(S)-\pi^*c_2(E)$ and $c_2(S)^2=0$.
Consequently $\pi_*H^5=-4c_2(E)=20h^2$, in agreement with
[Darondeau and Pragacz, Theorem 2.1](https://arxiv.org/pdf/1510.07852#page=8).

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

For the odd orthogonal bundle $E\oplus\mathcal O$ the isotropic lines
form a quadric bundle. Its degree-five pushforward is $-2c_2(E)$ by
[Darondeau and Pragacz, Theorem 3.1](https://arxiv.org/pdf/1510.07852#page=10).
For the even orthogonal bundle $E$, orient by the maximal isotropic summand $V$.
The two components can be distinguished by the top Chern class of their
tautological bundle. See [Edidin and Graham, Sections 4–6](https://arxiv.org/abs/alg-geom/9412007).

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

For a general isotropic partial flag with largest space $S$, the residual
bundle $S^\perp/S$ has total Chern class $c(E)/(c(S)c(S^\vee))$ after pullback.
Its rank supplies the relations. In type D we keep its Euler class and impose
the oriented product relation. This retains both middle classes of an even quadric.
Fibre integration extracts the coefficient of the top standard monomial in a
block order, normalized by the relative top Chern class divided by the number of cells.

## Reference

```@docs
HomogeneousBundle
homogeneous_bundle(::WeylFlagVariety, ::WeightLatticeElem)
homogeneous_bundle(::WeylFlagVariety, ::AbstractVector{<:Oscar.IntegerUnion})
tangent_bundle(::WeylFlagVariety)
chern_class(::HomogeneousBundle, ::Oscar.IntegerUnion)
total_chern_class(::HomogeneousBundle)
chern_character(::HomogeneousBundle)
euler_characteristic(::HomogeneousBundle)
chern_number(::WeylFlagVariety, ::AbstractVector{<:Oscar.IntegerUnion})
chern_numbers(::WeylFlagVariety)
FlagEmbedding
projective_embedding(::WeylFlagVariety, ::SchubertChowRingElem)
normal_bundle(::FlagEmbedding)
pullback(::FlagEmbedding, ::AbstractBundle)
pushforward(::FlagEmbedding, ::SchubertChowRingElem)
pushforward(::FlagEmbedding, ::HomogeneousBundle)
abstract_variety(::WeylFlagVariety, ::AbstractVector{<:SchubertChowRingElem})
IsotropicBundle
symplectic_bundle(::AbstractBundle)
orthogonal_bundle(::AbstractBundle)
flag_bundle(::IsotropicBundle, ::AbstractVector{<:Oscar.IntegerUnion})
```
