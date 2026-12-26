# Flags from root systems

How many points lie in a general complementary linear section of the Cayley plane?
How do two of its codimension-four Schubert varieties intersect?
Both questions can be answered from the Cartan matrix of $E_6$.

```jldoctest
julia> X = abstract_flag_variety(:E, 6, 1);

julia> dim(X), degree(X), euler_number(X)
(16, 78, 27)

julia> s, t = schubert_classes(X, 4);

julia> s*t
2*sigma[3,4,2,6,5,4,3,1] + sigma[5,4,2,6,5,4,3,1]
```

For more calculations, see [Schubert calculus from the literature](@ref).
For a list of operations, see [Weyl flag reference](@ref).

The same construction works for all finite crystallographic root systems, including products.
It models the ordinary Chow ring of a split flag variety $G/P$.
The Schubert cells give a free integral basis, so one can compute over $\mathbb{Z}$ even in exceptional types.
Over the complex numbers the cycle map identifies codimension $k$ with cohomological degree $2k$.
See [Ful98](@cite), Example 19.1.11, on cellular varieties and
[Chaput, Manivel and Perrin, Section 2.2](https://arxiv.org/abs/math/0607492) on the integral Schubert basis.

## Choosing the parabolic

Mark the simple roots **omitted from the Levi**.
For example, `[2]` gives the maximal parabolic $P_2$,
and `[1, 3]` gives $P_1\cap P_3$.
The default marks all nodes and gives $G/B$.
Use `Int[]` for $G/G$.
Node numbers follow `cartan_matrix(R)`, including for a reordered Cartan matrix.

Use the Dynkin family and rank when the standard numbering is convenient.
The third argument can be a single node or a vector of nodes.
Pass an existing root system to preserve its Weyl group, for instance when you already have an index `w`.

```jldoctest
julia> R = root_system(:C, 3); w = weyl_group(R)([2, 3]);

julia> X = abstract_flag_variety(R, 3; base=ZZ);

julia> polarization(X)^2 == 2*schubert_class(X, w)
true

julia> dim(abstract_flag_variety(:C, 3)), dim(abstract_flag_variety(:C, 3, [1, 3]))
(9, 8)
```

For the numbering and homogeneous embeddings in the table see
[Chaput, Manivel and Perrin, Section 2.1](https://arxiv.org/pdf/math/0607492#page=3)
and [Chaput and Perrin, Section 2.1](https://arxiv.org/pdf/0904.4824#page=4).
For the hyperplane section see [Belmans, Kuznetsov and Smirnov](https://arxiv.org/abs/2005.01989).

| Root system | Marked nodes | Variety |
|:--|:--|:--|
| $A_{n-1}$ | $d_1,\ldots,d_s$ | Subspaces of dimensions $d_1,\ldots,d_s$ in an $n$-space |
| $B_n$ | $1$ | Odd quadric $Q^{2n-1}$ |
| $C_n$ | $n$ | Lagrangian Grassmannian $\mathrm{LG}(n,2n)$ |
| $D_n$ | $1$ | Even quadric $Q^{2n-2}$ |
| $D_n$ | $n-1$ or $n$ | One of the two spinor varieties |
| $G_2$ | $1$ or $2$ | Five-dimensional quadric or adjoint fivefold |
| $F_4$ | $4$ | Smooth hyperplane section of the Cayley plane |
| $E_6$ | $1$ or $6$ | Cayley plane or its dual homogeneous space |
| $E_7$ | $7$ | Freudenthal variety |
| $E_8$ | $8$ | Adjoint variety |

### Named constructors

These constructors return a `WeylFlagVariety` and accept `base=QQ` or `base=ZZ`.
The argument $n$ is the dimension of a maximal isotropic subspace in a space of dimension $2n$.

| Constructor | Equivalent call | Polarization |
|:--|:--|:--|
| `abstract_lagrangian_grassmannian(n)` | `abstract_flag_variety(:C, n, n)` | Plücker |
| `abstract_spinor_variety(n)` | `abstract_flag_variety(:D, n, n)` | Half-spin |
| `abstract_cayley_plane()` | `abstract_flag_variety(:E, 6, 1)` | Minimal embedding |
| `abstract_freudenthal_variety()` | `abstract_flag_variety(:E, 7, 7)` | Minimal embedding |

The two components in type $D_n$ are exchanged by the diagram automorphism.
Use node $n-1$ for the other component.
For the spinor tenfold, [the Plücker class is twice the half-spin class](https://arxiv.org/pdf/2204.02020#page=18).
This changes the degree by a factor of $2^{10}$.

```jldoctest
julia> S = abstract_spinor_variety(5);

julia> h = polarization(S);

julia> degree(S), integral((2*h)^dim(S))
(12, 12288)
```

The constructor `abstract_quadric` returns an `AbstractVariety`.
The Cayley plane uses Schubert coordinates by default.
For its polynomial generators see [Moving to polynomial coordinates](@ref).

### Two presentations in type A

The incidence variety of points in planes in $\mathbb{P}^3$ is a divisor of bidegree $(1,1)$
in the product of projective space and its dual.
Write $x,y$ for the two hyperplane classes.
Each of $x^2y^3$ and $x^3y^2$ integrates to one.
Consequently the Segre degree is $\binom{5}{2}+\binom{5}{3}=20$.

```jldoctest
julia> F = abstract_flag_variety(1, 3, 4);

julia> X = abstract_flag_variety(root_system(:A, 3), [1, 3]);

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

The last comparison computes the same graded dimensions in four ways.
On `F`, `betti_numbers` counts basis monomials and `hilbert_function` uses the graded quotient ring.
On `X`, `betti_numbers` uses root heights and `basis` enumerates Schubert classes.
In each case entry `k+1` corresponds to Chow codimension $k$ and cohomological degree $2k$.

Both constructors support tangent bundles and Chern numbers.
Use the dimension-list constructor for tautological subquotients,
relative flag bundles and maps between `AbstractVariety` objects.
It presents the ring by Chern generators and relations [GSS22](@cite).
The root-system constructor returns a `WeylFlagVariety` with a separate `SchubertChowRing`.
For homogeneous bundles, Chern numbers and projective maps see
[Bundles and embeddings of flags](@ref).
Classes belong to their particular ring, so compare numbers across presentations.

### Reading Schubert indices

Let $W_P$ be generated by the unmarked reflections.
Indices are the shortest representatives of right cosets $wW_P$.
Equivalently, right multiplication by any unmarked simple reflection increases the length [Hum90](@cite), Section 1.10.
We take the opposite Schubert variety $\overline{B^-wP/P}$.
This makes the identity the unit and length the codimension.
Some references, including [Mihalcea, Section 2](https://arxiv.org/abs/math/0501213),
index classes using the dimension of an ordinary Schubert variety.
Translate those indices by $w\mapsto w_0ww_{0,P}$.
The symbol `sigma[1,2]` means the opposite Schubert class of $s_1s_2$.
For a Grassmannian created by `abstract_grassmannian`, the input vector instead encodes a partition.
On the root-system model of $\mathrm{Gr}(2,4)$ we can recover the two families of planes on the Klein quadric [EH16](@cite).

```jldoctest
julia> X = abstract_flag_variety(root_system(:A, 3), [2]);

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

Here `schubert_class(X, [2,1])` would fail because the final $s_1$ is a Levi descent.
The method also checks that a supplied word is reduced.
Basis elements are ordered lexicographically by OSCAR's canonical reduced words.
Use `z[k]` for the part of a class in codimension $k$ and `integral(z)` for its point coefficient.
For nonzero homogeneous classes, `degree(Int, z)` gives the codimension.
The classes in `dual_basis(X, k)` have complementary codimension and pair in order with `basis(X, k)`.

## Algorithms and practical limits

### Walking the parabolic Bruhat graph

Each basis index is a vertex. There is an edge from $w$ to $ws_\beta$ if both are minimal
and the length increases by one. Here $\beta$ is a positive root outside the Levi.
For these covers, see [Mihalcea, Proposition 10.5](https://arxiv.org/pdf/math/0501213#page=19).
The point index is $w_0w_{0,P}$, the product of the longest elements of the ambient and Levi Weyl groups.
Schubert duality reverses the graph by $w\mapsto w_0ww_{0,P}$.
Thus `basis(X, k)` needs only $\min(k,\dim X-k)$ steps from the identity.
The ring stores reflections and covers as they are needed.
To construct `basis(X)`, we walk to the middle once and obtain the remaining levels by duality.
Each level is sorted independently because duality can change the order of the words.
The matrix returned by `intersection_matrix(X)` is the permutation matrix of this duality
in the concatenated basis. Its construction requires no Schubert products.

For the divisor at node $i$, the multiplicity along the edge is the coefficient
of the simple coroot $\alpha_i^\vee$ in $\beta^\vee$.
This is the ordinary part of
[Chevalley's formula in Mihalcea, Proposition 4.1](https://arxiv.org/pdf/math/0501213#page=8).
Using the root in place of its coroot changes the answer in non-simply-laced types.
The [Lagrangian example](@ref lagrangian-giambelli) detects this error.

### Multiplication beyond divisors

The projection $G/B\to G/P$ pulls an opposite Schubert class back to the class of the same minimal index.
Indeed, the preimage of the open Schubert cell is the union of opposite cells indexed by that coset.
The cell of the shortest element is dense in this preimage.
Consequently we can evaluate restrictions on the full flag, keeping only minimal indices for the product.
See [Chaput, Manivel and Perrin, Section 2.2](https://arxiv.org/abs/math/0607492)
for the indexing and [Tymoczko, Sections 2–3](https://arxiv.org/abs/1309.0254)
for Billey's formula and its equivariant interpretation.

Let $r_u(w)$ denote the restriction of $\sigma_u$ to the fixed point $w$,
specialized by sending every simple root to one.
In a reduced word for $w$, each letter contributes the height of its inversion root.
Sum the products of these heights over the reduced subwords for $u$.
For example, for $w=s_1s_2s_1$ in type $A_2$ the heights are $1,2,1$.
Either end gives a subword for $s_1$, so $r_{s_1}(w)=2$.
The alternate word $s_2s_1s_2$ has just one such subword, with weight two.
These are Examples 1 and 5 of Tymoczko.

The following elimination argument explains why a single specialization suffices.

1. Visit common upper bounds $w$ of the two indices $u,v$ in increasing length.
   Compute $r_u(w)r_v(w)$ and subtract the previously determined contributions $c_t r_t(w)$ for $t<w$.
2. Divide the remainder by $r_w(w)$ to obtain $c_w$.
   The diagonal is a product of strictly positive heights, hence nonzero.
   Division is exact because the equivariant structure constants are integral polynomials
   [Mihalcea, Section 4](https://arxiv.org/pdf/math/0501213#page=7).
   Triangular support and positivity follow from Tymoczko, Propositions 2–6.
3. Stop at length $\ell(u)+\ell(v)$.
   Equivariant homogeneity gives coefficient degree $\ell(u)+\ell(v)-\ell(w)$.
   Only at this last level are the coefficients constants.
   These are the ordinary structure constants. Earlier coefficients were needed only to eliminate their contributions.

When multiplying sums, different pairs of terms can require the same $r_u(w)$.
For the duration of one multiplication we store these values by fixed point $w$,
together with the prefix and inversion root height used in the last step of Billey's formula.
Each pair of terms still has its own coefficients $c_t$.

An intermediate value can be nonzero even when the ordinary coefficient vanishes.
The [type A example](@ref littlewood-richardson-flags) tests the final coefficients against the Littlewood–Richardson rule.

### Numerical invariants without enumeration

Let $S$ consist of the positive roots outside the Levi and let $d=|S|$.
The anticanonical weight is $\sum_{\beta\in S}\beta$ by
[Correa and Grama, Proposition 2.6](https://arxiv.org/pdf/1709.07956#page=5).
For a divisor of weight $\lambda$, Borel–Weil and the Weyl dimension formula give
the top self-intersection $d!\prod_{\beta\in S}\langle\lambda,\beta^\vee\rangle/\langle\rho,\beta^\vee\rangle$.
Here $\rho$ is the sum of all fundamental weights.
Indeed the product is the leading coefficient of the Hilbert polynomial for ample $\lambda$.
Polynomiality in the marked coordinates extends the formula to arbitrary divisors.
See [Qureshi and Szendrői, Section 3.1](https://arxiv.org/abs/1008.1947) and [Hum72](@cite), Section 24.

The Poincaré polynomial in codimension is the quotient of the Weyl and Levi
height products of Kostant, Macdonald, Shapiro and Steinberg.
See [Akyıldız and Carrell, equation (1)](https://arxiv.org/pdf/1009.2895#page=1).
We use codimension as the exponent, so their variable squared corresponds to our variable.
Each $\beta\in S$ contributes $(1-t^{h+1})/(1-t^h)$ with $h=\operatorname{ht}(\beta)$.
We cancel equal factors before multiplying and use one exact division to obtain `betti_numbers(X)`.
For `euler_number(X)` we need only the sum of the coefficients, the value at $t=1$.
Taking the limit of each factor gives $(h+1)/h$, so this computation uses integers throughout.
For an independent check in every codimension, see [Graded dimensions of the Freudenthal variety](@ref).

!!! warning "Large flag varieties"
    Degree, Betti numbers, the Euler number and top powers of divisors avoid enumerating cells.
    Most [Chern numbers](@ref "Choosing a computation") visit one fixed point per cell.
    General multiplication can visit a large part of the Bruhat graph.
    On a full exceptional flag, request a single codimension with `basis(X, k)`.
    Both `basis(X)` and `intersection_matrix(X)` can exhaust memory.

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
weyl_group(::WeylFlagVariety)
chow_ring(::WeylFlagVariety)
base(::WeylFlagVariety)
dim(::WeylFlagVariety)
```

### Coordinates and grading

```@docs
schubert_class(::WeylFlagVariety, ::WeylGroupElem)
schubert_class(::WeylFlagVariety, ::AbstractVector{<:Oscar.IntegerUnion})
coeff(::SchubertChowRingElem, ::WeylGroupElem)
is_homogeneous(::SchubertChowRingElem)
degree(::SchubertChowRingElem)
degree(::Type{Int}, ::SchubertChowRingElem)
homogeneous_component(::SchubertChowRingElem, ::Oscar.IntegerUnion)
homogeneous_component(::SchubertChowRingElem, ::FinGenAbGroupElem)
homogeneous_components(::SchubertChowRingElem)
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
