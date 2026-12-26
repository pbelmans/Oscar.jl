# Flags from root systems

Let $G$ be a split, simply connected semisimple algebraic group and let $P$ be a parabolic subgroup of $G$.
We explain how to compute in the Chow ring of the flag variety $X=G/P$.
To specify $X$ it suffices to give the Dynkin diagram of $G$ and to mark the vertices corresponding to $P$.

As a first example we consider the Cayley plane $E_6/P_1$.
It has two Schubert classes of codimension $4$.
We compute their fourth powers.

```jldoctest
julia> X = abstract_flag_variety(:E, 6, 1);

julia> dim(X), degree(X), euler_number(X)
(16, 78, 27)

julia> s, t = schubert_classes(X, 4);

julia> integral(s^4), integral(t^4)
(3, 9)
```

By default we obtain an `AbstractVariety` with rational coefficients.
The function `schubert_classes(X, k)` gives the Schubert classes of codimension $k$
in the Chow ring of $X$, whereas `basis(X, k)` gives a monomial basis.
To work in the Schubert basis itself we can use `schubert_model(X)`
or specify `presentation=:schubert` when constructing the flag variety.

The classes of the Schubert varieties form a basis of $\mathrm{CH}^\ast(X)$ over $\mathbb Z$.
In particular, we can work with integral coefficients by specifying `base=ZZ`.
In this case we use the Schubert basis.
Over the complex numbers the cycle class map identifies $\mathrm{CH}^k(X)$ with $\mathrm H^{2k}(X,\mathbb Z)$,
see [Ful98](@cite), Example 19.1.11.

For more examples see [Schubert calculus from the literature](@ref).
The functions discussed on this page are collected in the [Weyl flag reference](@ref).

## Choosing the parabolic

We fix a Borel subgroup $B\subseteq P$ and a maximal torus $T\subseteq B$.
We use the convention that a vertex is marked if the corresponding simple root
does not belong to the root system of the Levi subgroup of $P$ containing $T$.
Thus marking a single vertex $i$ gives the maximal parabolic subgroup $P_i$,
and marking several vertices gives the intersection of the corresponding maximal parabolic subgroups.
If we omit the argument specifying the vertices we obtain $G/B$.
The empty list `Int[]` gives a point.

We can specify the root system either by its type and rank or by an OSCAR root system `R`.
In the latter case the numbering is that of `cartan_matrix(R)`
and we can use elements of `weyl_group(R)` to specify Schubert classes.

```jldoctest
julia> R = root_system(:C, 3); w = weyl_group(R)([2, 3]);

julia> X = abstract_flag_variety(R, 3);

julia> polarization(X)^2 == 2*schubert_class(X, w)
true

julia> dim(abstract_flag_variety(:C, 3)), dim(abstract_flag_variety(:C, 3, [1, 3]))
(9, 8)
```

We list some examples in the standard numbering, see [CMP08](@cite), [CP11](@cite) and [BKS23](@cite).

| Root system | Marked vertices | Variety |
|:--|:--|:--|
| $A_{n-1}$ | $d_1,\ldots,d_s$ | Flags of subspaces of dimensions $d_1,\ldots,d_s$ in an $n$-space |
| $B_n$ | $1$ | Odd quadric $Q^{2n-1}$ |
| $C_n$ | $n$ | Lagrangian Grassmannian $\mathrm{LG}(n,2n)$ |
| $D_n$ | $1$ | Even quadric $Q^{2n-2}$ |
| $D_n$ | $n-1$ or $n$ | One of the two spinor varieties |
| $G_2$ | $1$ or $2$ | Five-dimensional quadric or adjoint fivefold |
| $F_4$ | $4$ | Smooth hyperplane section of the Cayley plane |
| $E_6$ | $1$ or $6$ | Cayley plane or dual Cayley plane |
| $E_7$ | $7$ | Freudenthal variety |
| $E_8$ | $8$ | Adjoint variety |

### Named constructors

For the following flag varieties there are also separate constructors.
In the first two cases $n$ denotes the dimension of a maximal isotropic subspace.

| Constructor | Marked diagram | Polarization |
|:--|:--|:--|
| `abstract_lagrangian_grassmannian(n)` | `abstract_flag_variety(:C, n, n)` | Plücker |
| `abstract_spinor_variety(n)` | `abstract_flag_variety(:D, n, n)` | Half-spin |
| `abstract_cayley_plane()` | `abstract_flag_variety(:E, 6, 1)` | Minimal embedding |
| `abstract_freudenthal_variety()` | `abstract_flag_variety(:E, 7, 7)` | Minimal embedding |

The Grassmannian of maximal isotropic subspaces of a nondegenerate quadratic space
of dimension $2n$ has two connected components.
The other component is obtained by marking vertex $n-1$.
On either component the restriction of the Plücker line bundle is the square of the ample generator of the Picard group.
For instance, the spinor tenfold has degree $12$ in the half-spin embedding
and degree $2^{10}\cdot 12$ in the Plücker embedding.

```jldoctest
julia> S = abstract_spinor_variety(5);

julia> h = polarization(S);

julia> degree(S), integral((2*h)^dim(S))
(12, 12288)
```

For a presentation of the Chow ring of the Cayley plane by generators and relations,
see [Moving to polynomial coordinates](@ref).

### Two presentations in type A

Consider the incidence variety of points and planes in $\mathbb P^3$.
We can construct it either by specifying the dimensions of the subspaces in a flag,
including the ambient space, or by marking vertices $1$ and $3$ of the Dynkin diagram of type $A_3$.

The incidence variety is a divisor of bidegree $(1,1)$ in $\mathbb P^3\times(\mathbb P^3)^\vee$.
If $x$ and $y$ denote the pullbacks of the hyperplane classes,
we have $\int_X x^2y^3=\int_X x^3y^2=1$.
Hence the degree in the Segre embedding is $\binom{5}{2}+\binom{5}{3}=20$.

```jldoctest
julia> F = abstract_flag_variety(1, 3, 4);

julia> X = abstract_flag_variety(root_system(:A, 3), [1, 3]; presentation=:schubert);

julia> dim(F) == dim(X) == 5 && degree(F) == degree(X) == 20
true

julia> x, y = basis(X, 1);

julia> integral(x^2*y^3), integral(x^3*y^2), integral((2*x-y)^5)
(1, 1, 40)

julia> Tuple(betti_numbers(X))
(1, 2, 3, 3, 2, 1)

julia> dims = [hilbert_function(chow_ring(F), k) for k in 0:dim(F)];

julia> betti_numbers(F) == dims == betti_numbers(X) == length.(basis(X))
true
```

In the first case the Chow ring is presented in terms of the Chern classes of the successive tautological quotients,
see [GSS22](@cite).
We obtain the same presentation with `abstract_flag_variety(:A, 3, [1, 3])`.
In the second case we have asked for the Schubert basis.
In the last computation we compare the dimensions of the graded pieces in the two presentations.
We can pass from the second presentation to the first using `abstract_variety(X)`.

In types $B$, $C$ and $D$ we use the construction of [relative isotropic flags](@ref "Relative isotropic flags") over a point.
Here we use the polarization specified by the marked vertices.
For example, on a spinor variety the determinant of the dual of the tautological subbundle is $\mathcal O(2)$.

For the construction of homogeneous bundles on $G/P$ see [Bundles and embeddings of flags](@ref).

### Reading Schubert indices

Let $W$ be the Weyl group of $G$ and let $W_P$ be the subgroup generated by the simple reflections at the unmarked vertices.
We write $W^P$ for the set of representatives of minimal length of the cosets $wW_P$.
Thus $w\in W^P$ if and only if $\ell(ws_i)>\ell(w)$ for every unmarked vertex $i$,
see [Hum90](@cite), Section 1.10.

For $w\in W^P$ we denote by $\sigma_w$ the class of the opposite Schubert variety $\overline{B^-wP/P}$.
Its **codimension** is $\ell(w)$.
In particular $\sigma_1$ is the fundamental class.
The Poincaré dual of $\sigma_w$ is $\sigma_{w_0ww_{0,P}}$,
where $w_0$ and $w_{0,P}$ are the longest elements of $W$ and $W_P$, respectively.

For example, consider the two families of planes on the Klein quadric $\mathrm{Gr}(2,4)$.
The classes of these planes are $\sigma_{s_1s_2}$ and $\sigma_{s_3s_2}$.
In Schubert coordinates we denote the former by `sigma[1,2]`.
Here the list `[1, 2]` specifies a reduced word.
In polynomial coordinates on a Grassmannian a list specifies a partition,
see [Schubert calculus](@ref).
On a flag variety given by a marked Dynkin diagram we can use a Weyl group element
in either presentation.

```jldoctest
julia> X = abstract_flag_variety(root_system(:A, 3), [2]; presentation=:schubert);

julia> W = weyl_group(X);

julia> w = W([2]);

julia> h = schubert_class(X, w);

julia> schubert_class(X, word(w)) == h
true

julia> h^2
sigma[1,2] + sigma[3,2]

julia> a, b = basis(X, 2);

julia> a^2 == b^2 == point_class(X) && iszero(a*b)
true

julia> coeff(h^2, W([1, 2])), integral(h^4)
(1, 2)
```

The word `[2, 1]` would give an error, since $s_2s_1$ is not of minimal length in its coset.
The classes in `basis(X, k)` are ordered lexicographically by their canonical reduced words.
The corresponding dual classes are returned in the same order by `dual_basis(X, k)`.

## Algorithms and practical limits

In Schubert coordinates we use Chevalley's formula [Mih07](@cite) for multiplication by a divisor.
The multiplicities are obtained by pairing the weight of the divisor with the corresponding **coroots**.
For an example where the distinction between roots and coroots matters,
see [Lagrangian subspaces and a factor of two](@ref lagrangian-giambelli).

In complementary codimensions we use Poincaré duality.
For general products we use Billey's formula [Bil99](@cite) for the restrictions of equivariant Schubert classes to the torus fixed points.
The restriction matrix is triangular in the Bruhat order.
Specializing each simple root to $1$ preserves its nonzero diagonal.
In the codimension of the product the equivariant structure constants have degree zero,
so this specialization suffices to compute the ordinary product.

The functions `degree`, `betti_numbers` and `euler_number` do not require the enumeration of the Schubert classes.
They use the Weyl dimension formula [Hum72](@cite), Section 24, and the product formula for the Poincaré polynomial [AC12](@cite).
For example, we can compute these invariants for the complete flag variety of type $E_8$,
which has $696\,729\,600$ Schubert classes.
To obtain the basis in a given codimension use `basis(X, k)`.
The call `basis(X)` constructs all the classes, and `intersection_matrix(X)` constructs a dense matrix.

## Weyl flag reference

### Construction and coefficient rings

```@docs
WeylFlagVariety
SchubertChowRing
SchubertChowRingElem
abstract_flag_variety(::Symbol, ::Oscar.IntegerUnion, ::Union{Oscar.IntegerUnion,AbstractVector{<:Oscar.IntegerUnion}})
abstract_flag_variety(::RootSystem, ::AbstractVector{<:Oscar.IntegerUnion})
abstract_flag_variety(::RootSystem, ::Oscar.IntegerUnion)
abstract_lagrangian_grassmannian
abstract_spinor_variety
abstract_freudenthal_variety
root_system(::WeylFlagVariety)
root_system(::AbstractVariety)
weyl_group(::WeylFlagVariety)
weyl_group(::AbstractVariety)
chow_ring(::WeylFlagVariety)
base(::WeylFlagVariety)
dim(::WeylFlagVariety)
```

### Coordinates and grading

```@docs
schubert_class(::WeylFlagVariety, ::WeylGroupElem)
schubert_class(::AbstractVariety, ::WeylGroupElem)
schubert_class(::WeylFlagVariety, ::AbstractVector{<:Oscar.IntegerUnion})
coeff(::SchubertChowRingElem, ::WeylGroupElem)
is_homogeneous(::SchubertChowRingElem)
degree(::SchubertChowRingElem)
degree(::Type{Int}, ::SchubertChowRingElem)
homogeneous_component(::SchubertChowRingElem, ::Oscar.IntegerUnion)
homogeneous_component(::SchubertChowRingElem, ::FinGenAbGroupElem)
homogeneous_components(::SchubertChowRingElem)
getindex(::SchubertChowRingElem, ::Oscar.IntegerUnion)
divexact(::SchubertChowRingElem, ::SchubertChowRingElem)
```

### Bases and integration

```@docs
schubert_classes(::WeylFlagVariety, ::Oscar.IntegerUnion)
schubert_classes(::WeylFlagVariety)
basis(::WeylFlagVariety, ::Oscar.IntegerUnion)
basis(::WeylFlagVariety)
dual_basis(::WeylFlagVariety, ::Oscar.IntegerUnion)
dual_basis(::WeylFlagVariety)
point_class(::WeylFlagVariety)
integral(::SchubertChowRingElem)
intersection_matrix(::WeylFlagVariety)
```

### Divisors and numerical invariants

```@docs
polarization(::WeylFlagVariety)
canonical_class(::WeylFlagVariety)
degree(::WeylFlagVariety)
betti_numbers(::WeylFlagVariety)
euler_number(::WeylFlagVariety)
```
