###############################################################################
# Split flags and their Schubert bases
###############################################################################

"""Sparse Schubert coefficients of type `T`. Never mutate a Weyl element used as a key."""
const _SchubertTerms{T} = Dict{WeylGroupElem,T}

@doc raw"""
    SchubertChowRing{T} <: Ring

Parent of Schubert classes with coefficient type `T`. Obtain it with `A = chow_ring(X)`.
Call `A()` for zero, `A(c)` for a constant and `A(x)` to check that a class belongs to `A`.
Two independently constructed flags have distinct Chow rings.

The marked nodes specify the divisor basis. The remaining nodes generate the Levi Weyl
group. The entries of `outside` index both positive roots and their corresponding
coroots in OSCAR's ordering. The longest elements of the group and the Levi determine
the point index `top` and Poincaré duality. The ring caches reflections and Bruhat covers on demand.
"""
struct SchubertChowRing{T} <: Ring
  roots::RootSystem
  grading::FinGenAbGroup
  marked::Vector{Int}
  levi::Vector{Int}
  outside::Vector{Int} # indices of positive roots outside the Levi
  longest::WeylGroupElem
  levi_longest::WeylGroupElem
  top::WeylGroupElem
  # Never mutate Weyl elements used as keys.
  reflections::Dict{Int,WeylGroupElem}
  covers::Dict{WeylGroupElem,Vector{Tuple{WeylGroupElem,Int}}}
end

@doc raw"""
    SchubertChowRingElem{T} <: RingElem

A sum of opposite Schubert classes with coefficients of type `T`.
Each key is a minimal representative $w$ of the coset $wW_P$.
Its length is the **codimension** of the corresponding opposite Schubert variety.
Zero coefficients are omitted, so the empty dictionary represents zero.
Construct classes with `schubert_class` or by coercing constants into the parent.

See [Chaput, Manivel and Perrin, Section 2.2](https://arxiv.org/abs/math/0607492)
for the integral basis. Their ordinary Schubert varieties have *dimension* $\ell(w)$.
"""
struct SchubertChowRingElem{T} <: RingElem
  ring::SchubertChowRing{T}
  terms::_SchubertTerms{T}
end

@doc raw"""
    WeylFlagVariety{T} <: Variety

The split flag variety $G/P$ with a Schubert basis over `QQ` or `ZZ`.
Use `abstract_flag_variety(R, marked)` with a finite root system $R$.
For tautological bundles in type A, use the dimension-list constructor instead.
"""
struct WeylFlagVariety{T} <: Variety
  ring::SchubertChowRing{T}
  projective_target::Base.RefValue{AbstractVariety}
end

"""Keep the parent of hyperplane classes stable across calls to `structure_map`."""
WeylFlagVariety(A::SchubertChowRing) = WeylFlagVariety(A, Ref{AbstractVariety}())

@doc raw"""
    abstract_flag_variety(R::RootSystem, marked=1:rank(R); base=QQ) -> WeylFlagVariety

Return the split flag variety of finite type specified by `R` and the
**omitted** simple roots `marked` of the standard parabolic.
Mark all nodes for the full flag variety and none for a point.
In type A, the marked indices are the proper subspace dimensions.
The Chow ring has a Schubert basis over `QQ` or `ZZ`.
See [Flags from root systems](@ref) for multiplication and conventions.

# Examples
```jldoctest
julia> X = abstract_flag_variety(root_system(:C, 3), [3]);

julia> dim(X), degree(X), euler_number(X)
(6, 16, 8)
```
"""
function abstract_flag_variety(
  R::RootSystem, marked::AbstractVector{<:IntegerUnion}=1:rank(R); base::Ring=QQ
)
  W = weyl_group(R)
  @req is_finite(W) "The root system must have finite type"
  @req base === QQ || base === ZZ "Use QQ or ZZ for the coefficient ring"
  @req allunique(marked) && all(i -> 1 <= i <= rank(R), marked) "Invalid marked nodes"
  nodes = sort!(collect(Int, marked))
  levi = setdiff(1:rank(R), nodes)
  outside = findall(a -> any(i -> !iszero(a[i]), nodes), positive_roots(R))

  w0 = longest_element(W)
  top = _minimal_representative(w0, levi)
  # Since top = w0 * w0P and w0 is an involution, recover w0P in W.
  A = SchubertChowRing{elem_type(base)}(
    R, free_abelian_group(1), nodes, levi, outside, w0, w0 * top, top,
    Dict{Int,WeylGroupElem}(),
    Dict{WeylGroupElem,Vector{Tuple{WeylGroupElem,Int}}}(),
  )
  return WeylFlagVariety(A)
end

@doc raw"""
    abstract_flag_variety(R::RootSystem, i::IntegerUnion; base=QQ) -> WeylFlagVariety

Mark the single node `i` of `R`, keeping its numbering and Weyl group.
This is shorthand for `abstract_flag_variety(R, [i]; base)`.
"""
abstract_flag_variety(R::RootSystem, i::IntegerUnion; base::Ring=QQ) =
  abstract_flag_variety(R, [i]; base)

@doc raw"""
    abstract_flag_variety(family::Symbol, n::IntegerUnion, marked=1:n; base=QQ) -> WeylFlagVariety

Construct the flag of `root_system(family, n)` in OSCAR's standard numbering.
Here `n` is the Dynkin rank. Pass a single node for a maximal parabolic,
a vector for a partial flag, or omit `marked` for the full flag.
Use the root system overload to work with a chosen Weyl group or a product of types.

# Examples
```jldoctest
julia> X = abstract_flag_variety(:G, 2, 1); Y = abstract_flag_variety(:G, 2, 2);

julia> (dim(X), degree(X)), (dim(Y), degree(Y))
((5, 2), (5, 18))

julia> dim(abstract_flag_variety(:G, 2))
6
```
"""
abstract_flag_variety(
  family::Symbol,
  n::IntegerUnion,
  marked::Union{IntegerUnion,AbstractVector{<:IntegerUnion}}=1:Int(n);
  base::Ring=QQ,
) = abstract_flag_variety(root_system(family, Int(n)), marked; base)

@doc raw"""
    abstract_lagrangian_grassmannian(n::IntegerUnion; base=QQ) -> WeylFlagVariety

Return the variety of Lagrangian $n$-planes in a symplectic space of dimension $2n$.
Use type $C_n$ with node $n$ marked, so `n >= 2` and the polarization is the
Plücker class. See [Chaput, Manivel and Perrin, Section 2.1](https://arxiv.org/pdf/math/0607492#page=3).
For the rank-one case use `abstract_flag_variety(:A, 1)`.

# Examples
```jldoctest
julia> X = abstract_lagrangian_grassmannian(3; base=ZZ);

julia> dim(X), degree(X), polarization(X)^2 == 2*only(basis(X, 2))
(6, 16, true)
```
"""
abstract_lagrangian_grassmannian(n::IntegerUnion; base::Ring=QQ) =
  abstract_flag_variety(:C, n, n; base)

@doc raw"""
    abstract_spinor_variety(n::IntegerUnion; base=QQ) -> WeylFlagVariety

Return the component $D_n/P_n$ of the variety of maximal isotropic $n$-planes
in a split quadratic space of dimension $2n$, for `n >= 4`.
Use `abstract_flag_variety(:D, n, n-1)` for the other component.
The polarization is the half-spin class. The Plücker class is twice this class.
See [Chaput, Manivel and Perrin, Section 2.1](https://arxiv.org/pdf/math/0607492#page=3)
and [the comparison of the two embeddings](https://arxiv.org/pdf/2204.02020#page=18).

# Examples
```jldoctest
julia> X = abstract_spinor_variety(5);

julia> dim(X), degree(X), canonical_class(X) == -8*polarization(X)
(10, 12, true)
```
"""
abstract_spinor_variety(n::IntegerUnion; base::Ring=QQ) =
  abstract_flag_variety(:D, n, n; base)

@doc raw"""
    abstract_freudenthal_variety(; base=QQ) -> WeylFlagVariety

Return $E_7/P_7$ with the polarization of its minimal embedding in $\mathbb P^{55}$.
See [Chaput, Manivel and Perrin, Section 2.3.2](https://arxiv.org/pdf/math/0607492#page=7)
for the Schubert diagram and the integral presentation.

# Examples
```jldoctest
julia> X = abstract_freudenthal_variety();

julia> dim(X), degree(X), euler_number(X)
(27, 13110, 56)
```
"""
abstract_freudenthal_variety(; base::Ring=QQ) = abstract_flag_variety(:E, 7, 7; base)

@doc raw"""
    _is_right_descent(w, i) -> Bool

Test $\ell(ws_i)<\ell(w)$ without allocating the product.
The first component of OSCAR's `explain_rmul` is true for an insertion (ascent).
See [Hum90](@cite), Section 1.10, for the parabolic descent criterion.
"""
_is_right_descent(w::WeylGroupElem, i::Integer) = !first(Oscar.explain_rmul(w, i))

@doc raw"""
    _minimal_representative(w, levi) -> WeylGroupElem

Return the unique shortest element of $wW_P$, leaving `w` unchanged.
Each right descent in `levi` shortens the word by one. The parabolic factorization
theorem [Hum90](@cite), Section 1.10, makes the final representative independent
of the order in which descents are removed.
"""
function _minimal_representative(w::WeylGroupElem, levi::Vector{Int})
  v = deepcopy(w)
  while true
    j = findfirst(i -> _is_right_descent(v, i), levi)
    isnothing(j) && return v
    Oscar.rmul!(v, levi[j])
  end
end

@doc raw"""
    _dual_index(A, w) -> WeylGroupElem

For a minimal index `w`, return $w_0ww_{0,P}$. It is the shortest representative
of $w_0wW_P$, of complementary length. See
[Mihalcea, Section 2](https://arxiv.org/abs/math/0501213) for the duality pairing.
"""
_dual_index(A::SchubertChowRing, w::WeylGroupElem) = A.longest * w * A.levi_longest

###############################################################################
# Parent and element interface
###############################################################################

@doc raw"""
    chow_ring(X::WeylFlagVariety) -> SchubertChowRing

Return the graded Chow ring of `X`. The unit and the point are opposite
Schubert classes indexed by the identity and the longest minimal representative.

# Examples
```jldoctest
julia> X = abstract_flag_variety(root_system(:A, 2), [1]);

julia> A = chow_ring(X);

julia> A(3) + polarization(X)^2
3 + sigma[2,1]
```
"""
chow_ring(X::WeylFlagVariety) = X.ring

@doc raw"""
    base(X::WeylFlagVariety)

Return the coefficient ring (`QQ` by default, or `ZZ`) of the Chow ring of `X`.
"""
base(X::WeylFlagVariety) = base_ring(chow_ring(X))

@doc raw"""
    dim(X::WeylFlagVariety) -> Int

Return the dimension of `X`, the number of positive roots outside the Levi.
See [Correa and Grama, Section 2](https://arxiv.org/abs/1709.07956) for the tangent weights.
"""
dim(X::WeylFlagVariety) = length(chow_ring(X).outside)

@doc raw"""
    root_system(X::WeylFlagVariety) -> RootSystem

Return the original root system of `X`, preserving the input node numbering.
"""
Oscar.root_system(X::WeylFlagVariety) = chow_ring(X).roots

@doc raw"""
    weyl_group(X::WeylFlagVariety) -> WeylGroup

Return the ambient Weyl group whose elements index Schubert classes on `X`.
"""
Oscar.weyl_group(X::WeylFlagVariety) = weyl_group(root_system(X))

"""Print the root system and marked nodes of the flag variety `X`."""
function Base.show(io::IO, X::WeylFlagVariety)
  print(io, "Flag variety of ", root_system(X), " with marked nodes ", chow_ring(X).marked)
end

"""Print the coefficient ring and underlying flag variety of `A`."""
function Base.show(io::IO, A::SchubertChowRing)
  print(io, "Schubert Chow ring over ", base_ring(A), " of ", WeylFlagVariety(A))
end

"""Return the characteristic of the coefficient ring, currently zero."""
Oscar.characteristic(A::SchubertChowRing) = characteristic(base_ring(A))

"""Return `QQ` for a rational Schubert Chow ring."""
Oscar.base_ring(::SchubertChowRing{QQFieldElem}) = QQ

"""Return `ZZ` for an integral Schubert Chow ring."""
Oscar.base_ring(::SchubertChowRing{ZZRingElem}) = ZZ

Oscar.base_ring_type(::Type{SchubertChowRing{T}}) where {T} = parent_type(T)
Oscar.coefficient_ring(A::SchubertChowRing) = base_ring(A)
Oscar.coefficient_ring_type(::Type{SchubertChowRing{T}}) where {T} = parent_type(T)

"""Return the Schubert class type with the same coefficient type as the parent."""
Oscar.elem_type(::Type{SchubertChowRing{T}}) where {T} = SchubertChowRingElem{T}

"""Return the Chow ring type corresponding to a Schubert class type."""
Oscar.parent_type(::Type{SchubertChowRingElem{T}}) where {T} = SchubertChowRing{T}

"""Return the particular Chow ring containing `x`."""
parent(x::SchubertChowRingElem) = x.ring

"""Test whether the Schubert support of `x` is empty."""
Base.iszero(x::SchubertChowRingElem) = isempty(x.terms)

"""Test whether the only term of `x` is the identity class with coefficient one."""
function Base.isone(x::SchubertChowRingElem)
  length(x.terms) == 1 || return false
  w, c = only(x.terms)
  return isone(w) && isone(c)
end

"""Hash the sparse coordinates of `x` independently of insertion order."""
Base.hash(x::SchubertChowRingElem, h::UInt) = hash(x.terms, h)

Base.copy(x::SchubertChowRingElem) = SchubertChowRingElem(parent(x), copy(x.terms))

"""Copy Schubert coordinates and their mutable Weyl keys while retaining the original parent."""
function Base.deepcopy_internal(x::SchubertChowRingElem, dict::IdDict)
  return SchubertChowRingElem(parent(x), Base.deepcopy_internal(x.terms, dict))
end

"""Return a fresh zero class with its own coordinate dictionary."""
(A::SchubertChowRing{T})() where {T} = SchubertChowRingElem(A, _SchubertTerms{T}())

"""Return the empty Schubert sum in `A`."""
zero(A::SchubertChowRing) = A()

"""Return the fundamental class, indexed by the Weyl group identity."""
one(A::SchubertChowRing) = A(1)

"""Coerce a scalar into the coefficient ring and place it at the identity index."""
function (A::SchubertChowRing)(x::RationalUnion)
  c = base_ring(A)(x)
  iszero(c) && return zero(A)
  return SchubertChowRingElem(A, Dict(one(weyl_group(A.roots)) => c))
end

"""Return the input class unchanged, requiring that it belongs to this Chow ring."""
function (A::SchubertChowRing)(x::SchubertChowRingElem)
  @req parent(x) === A "Incompatible Chow rings"
  return x
end

@doc raw"""
Promote a scalar and a Schubert class to the class type. Coercion into the base ring must succeed.
"""
function AbstractAlgebra.promote_rule(
  ::Type{S}, ::Type{T}
) where {S<:SchubertChowRingElem,T<:Union{Integer,ZZRingElem,QQFieldElem}}
  return S
end

"""Print nonzero terms by increasing codimension and then by canonical reduced word."""
function Base.show(io::IO, x::SchubertChowRingElem)
  iszero(x) && return print(io, "0")
  indices = sort!(collect(keys(x.terms)); by=w -> (length(w), word(w)))
  for (i, w) in enumerate(indices)
    c = x.terms[w]
    if isone(i)
      c < 0 && print(io, "-")
    else
      print(io, c < 0 ? " - " : " + ")
    end
    magnitude = abs(c)
    if isone(w)
      print(io, magnitude)
    else
      isone(magnitude) || print(io, magnitude, "*")
      print(io, "sigma[", join(Int.(word(w)), ","), "]")
    end
  end
end

###############################################################################
# Schubert classes and grading
###############################################################################

@doc raw"""
    _is_minimal(A, w) -> Bool

Test the parabolic descent criterion for an element of the ambient Weyl group.
A minimal representative has no right descent among the Levi generators
[Hum90](@cite), Section 1.10.
"""
_is_minimal(A::SchubertChowRing, w::WeylGroupElem) =
  !any(i -> _is_right_descent(w, i), A.levi)

@doc raw"""
    schubert_class(X::WeylFlagVariety, w::WeylGroupElem)

Return the opposite Schubert class indexed by a minimal right coset
representative in `weyl_group(X)` or by a reduced word for it.
The class has codimension `length(w)`. The empty word represents the unit.
A nonreduced word or a right descent at an unmarked node raises `ArgumentError`.
A vector records simple reflections in product order, even when `X` is a Grassmannian.

# Examples
```jldoctest
julia> X = abstract_flag_variety(root_system(:A, 3), [2]);

julia> w = weyl_group(X)([1, 3, 2]);

julia> schubert_class(X, word(w)) == schubert_class(X, [3, 1, 2])
true
```
"""
function schubert_class(X::WeylFlagVariety, w::WeylGroupElem)
  A = chow_ring(X)
  @req parent(w) === weyl_group(X) "Use the Weyl group of X"
  @req _is_minimal(A, w) "Expected a minimal right coset representative"
  # Weyl group elements support rmul!. Never retain a caller-owned dictionary key.
  return SchubertChowRingElem(A, Dict(deepcopy(w) => one(base(X))))
end

@doc raw"""
    schubert_class(X::WeylFlagVariety, letters::AbstractVector{<:IntegerUnion})

Construct a Schubert class from a reduced word, including the `UInt8` vectors returned by `word`.
"""
function schubert_class(X::WeylFlagVariety, letters::AbstractVector{<:IntegerUnion})
  w = weyl_group(X)(collect(Int, letters))
  @req length(w) == length(letters) "Expected a reduced word"
  return schubert_class(X, w)
end

@doc raw"""
    point_class(X::WeylFlagVariety) -> SchubertChowRingElem

Return the class of a point in `X`, normalized to have integral one.
Its index is the longest minimal coset representative.
"""
point_class(X::WeylFlagVariety) = schubert_class(X, chow_ring(X).top)

@doc raw"""
    coeff(x::SchubertChowRingElem, w::WeylGroupElem)

Return the coefficient of $\sigma_w$ in `x`, or zero if it is absent.
The index must be minimal and belong to the Weyl group of the flag.

# Examples
```jldoctest
julia> X = abstract_flag_variety(root_system(:C, 3), [3]);

julia> coeff(polarization(X)^2, weyl_group(X)([2, 3]))
2
```
"""
function Oscar.coeff(x::SchubertChowRingElem, w::WeylGroupElem)
  A = parent(x)
  @req parent(w) === weyl_group(A.roots) && _is_minimal(A, w) "Invalid Schubert index"
  return get(() -> zero(base_ring(A)), x.terms, w)
end

function Oscar.constant_coefficient(x::SchubertChowRingElem)
  A = parent(x)
  return get(() -> zero(base_ring(A)), x.terms, one(weyl_group(A.roots)))
end

Oscar.is_constant(x::SchubertChowRingElem) = all(isone, keys(x.terms))

"""Return `true` for the codimension grading."""
Oscar.is_graded(::SchubertChowRing) = true

"""Return `true` since the grading group has one free generator."""
Oscar.is_z_graded(::SchubertChowRing) = true

"""Return the copy of the infinite cyclic group used for the grading of `A`."""
Oscar.grading_group(A::SchubertChowRing) = A.grading

@doc raw"""
    is_homogeneous(x::SchubertChowRingElem) -> Bool

Test whether all indices of `x` have equal length. Zero is homogeneous.
"""
Oscar.is_homogeneous(x::SchubertChowRingElem) = allequal(length, keys(x.terms))

@doc raw"""
    degree(::Type{Int}, x::SchubertChowRingElem; check=true) -> Int

Return the codimension as an `Int`. The class must be nonzero.
Pass `check=false` only for a known homogeneous class.
"""
function degree(::Type{Int}, x::SchubertChowRingElem; check::Bool=true)
  @req !iszero(x) "Element must be nonzero"
  check && @req is_homogeneous(x) "Element must be homogeneous"
  return length(first(keys(x.terms)))
end

@doc raw"""
    degree(x::SchubertChowRingElem; check=true) -> FinGenAbGroupElem

Return the degree of a nonzero homogeneous class in its parent grading group.
Use `degree(Int, x)` for an integer.
"""
degree(x::SchubertChowRingElem; check::Bool=true) =
  grading_group(parent(x))([degree(Int, x; check)])

@doc raw"""
    homogeneous_component(x::SchubertChowRingElem, k::IntegerUnion)

Return the sum of terms in codimension `k`. A missing component is zero.
"""
function Oscar.homogeneous_component(x::SchubertChowRingElem, k::IntegerUnion)
  return SchubertChowRingElem(parent(x), filter(p -> length(first(p)) == k, x.terms))
end

@doc raw"""
    homogeneous_component(x::SchubertChowRingElem, g::FinGenAbGroupElem)

Project onto the component of degree `g` in the grading group of the parent of `x`.
"""
function Oscar.homogeneous_component(x::SchubertChowRingElem, g::FinGenAbGroupElem)
  @req parent(g) === grading_group(parent(x)) "Incompatible grading groups"
  return homogeneous_component(x, g[1])
end

@doc raw"""
    homogeneous_components(x::SchubertChowRingElem)

Return the nonzero homogeneous components of `x`, indexed by their degrees
in the grading group of the Chow ring.
"""
function Oscar.homogeneous_components(x::SchubertChowRingElem)
  A = parent(x)
  parts = Dict{Int,typeof(x)}()
  for (w, c) in x.terms
    part = get!(parts, length(w)) do
      zero(A)
    end
    part.terms[w] = c
  end
  G = grading_group(A)
  return Dict{FinGenAbGroupElem,typeof(x)}(G([k]) => v for (k, v) in parts)
end

Base.getindex(x::SchubertChowRingElem, k::IntegerUnion) = homogeneous_component(x, k)
Base.getindex(x::SchubertChowRingElem, g::FinGenAbGroupElem) = homogeneous_component(x, g)

"""Return the components `x[k]` for `k` in the range `r`, including zero components."""
Base.getindex(x::SchubertChowRingElem, r::AbstractUnitRange) = [x[k] for k in r]

###############################################################################
# Intersection numbers and divisor classes
###############################################################################

@doc raw"""
    integral(x::SchubertChowRingElem)

Return the coefficient of the point class in `x`. Components below top degree
contribute zero. This normalization follows from Schubert duality
[Mihalcea, Section 2](https://arxiv.org/abs/math/0501213).

# Examples
```jldoctest
julia> X = abstract_flag_variety(root_system(:B, 3), [1]);

julia> integral(1 + polarization(X) + 3*point_class(X))
3
```
"""
function integral(x::SchubertChowRingElem)
  A = parent(x)
  return get(() -> zero(base_ring(A)), x.terms, A.top)
end

"""Convert the marked coefficients of a weight to a divisor in the Schubert basis."""
function _divisor_class(X::WeylFlagVariety, weight::WeightLatticeElem)
  D = zero(chow_ring(X))
  for i in chow_ring(X).marked
    if !iszero(weight[i])
      D.terms[gen(weyl_group(X), i)] = base(X)(weight[i])
    end
  end
  return D
end

"""Return the sum of the marked fundamental weights in the ambient weight lattice."""
function _polarization_weight(X::WeylFlagVariety)
  R = root_system(X)
  labels = zeros(Int, rank(R))
  labels[chow_ring(X).marked] .= 1
  return WeightLatticeElem(R, labels)
end

@doc raw"""
    polarization(X::WeylFlagVariety) -> SchubertChowRingElem

Return the divisor of the sum of the marked fundamental weights.
For one marked node this is the ample generator of the Picard group.
For a point it is zero. See [Correa and Grama, Section 2](https://arxiv.org/abs/1709.07956)
for the fundamental line bundles.
"""
polarization(X::WeylFlagVariety) = _divisor_class(X, _polarization_weight(X))

@doc raw"""
    canonical_class(X::WeylFlagVariety) -> SchubertChowRingElem

Return the first Chern class of the canonical bundle.
Its weight is the negative sum of the positive roots outside the Levi.
Convert the sum to fundamental weights *before* extracting the marked coefficients.
See [Correa and Grama, Proposition 2.6](https://arxiv.org/pdf/1709.07956#page=5).

# Examples
```jldoctest
julia> X = abstract_flag_variety(root_system(:A, 3), [1, 2]);

julia> canonical_class(X)
-2*sigma[1] - 3*sigma[2]
```
"""
function canonical_class(X::WeylFlagVariety)
  A = chow_ring(X)
  total = sum(
    a -> positive_root(A.roots, a), A.outside; init=zero(RootSpaceElem, A.roots)
  )
  return _divisor_class(X, -WeightLatticeElem(total))
end

@doc raw"""
    _divisor_degree(x::SchubertChowRingElem)

Compute the top self-intersection of a divisor, including the zero divisor.
For an ample weight $\lambda$, Borel–Weil identifies the Hilbert function with the
dimension of the representation of highest weight $m\lambda$.
See [Qureshi and Szendrői, Section 3.1](https://arxiv.org/abs/1008.1947).
In Weyl's dimension formula [Hum72](@cite), Section 24, Levi coroots give constant
factors. Multiply the leading coefficient by $d!$ in dimension $d$.
Both sides are polynomial in the marked coordinates, so the equality also holds
for non-ample divisors. Only the final result is coerced back to the base ring.
"""
function _divisor_degree(x::SchubertChowRingElem)
  A = parent(x)
  d = QQ(factorial(ZZ(length(A.top))))
  for a in A.outside
    b = positive_coroot(A.roots, a)
    d *= sum(c * b[Int(w[1])] for (w, c) in x.terms; init=QQ(0)) / height(b)
  end
  return base_ring(A)(d)
end

@doc raw"""
    degree(X::WeylFlagVariety)

Return the top self-intersection of `polarization(X)`, computed directly from
the positive coroots. This does not enumerate the Schubert basis.
See [Algorithms and practical limits](@ref) for the formula.
"""
degree(X::WeylFlagVariety) = _divisor_degree(polarization(X))

@doc raw"""
    _height_product(f, X)

Compute the product of $f(h+1)/f(h)$ over positive roots of height $h$
outside the Levi. Collect equal factors before multiplying so that only
uncancelled powers occur in the exact division.
See [Akyıldız and Carrell, equation (1)](https://arxiv.org/pdf/1009.2895#page=1).
"""
function _height_product(f, X::WeylFlagVariety)
  A = chow_ring(X)
  exponents = zeros(Int, number_of_positive_roots(A.roots) + 1)
  for a in A.outside
    h = Int(ZZ(height(positive_root(A.roots, a))))
    exponents[h + 1] += 1
    exponents[h] -= 1
  end
  numerator = denominator = one(f(1))
  for (h, e) in enumerate(exponents)
    if e > 0
      numerator *= f(h)^e
    elseif e < 0
      denominator *= f(h)^(-e)
    end
  end
  return divexact(numerator, denominator)
end

@doc raw"""
    betti_numbers(X::WeylFlagVariety) -> Vector{ZZRingElem}

Return the graded dimensions of the Chow ring over `QQ`, or its graded ranks over `ZZ`.
Entry `k+1` is `length(basis(X, k))` for `0 <= k <= dim(X)`.
It counts minimal coset representatives of length $k$ without enumerating them.
For complex flags it equals the topological Betti number $b_{2k}$.
The odd Betti numbers vanish and are omitted. See [Ful98](@cite), Example 19.1.11.

Cancel the Levi factors in the [Kostant–Macdonald height product](https://sites.math.washington.edu/~billey/japan/references/akyildiz.carrell.pdf)
and perform a single exact polynomial division. Individual factors need not be polynomials.

# Examples
```jldoctest
julia> X = abstract_flag_variety(root_system(:D, 4), [1]);

julia> Tuple(betti_numbers(X))
(1, 1, 1, 2, 1, 1, 1)

julia> betti_numbers(X)[4] == length(basis(X, 3)) == 2
true
```
"""
function betti_numbers(X::WeylFlagVariety)
  _, t = polynomial_ring(ZZ, :t)
  b = _height_product(h -> 1 - t^h, X)
  return [coeff(b, i) for i in 0:dim(X)]
end

@doc raw"""
    euler_number(X::WeylFlagVariety) -> ZZRingElem

Return the Euler characteristic. Every Schubert cell is an affine space,
so each contributes one. At $t=1$ the factor $(1-t^{h+1})/(1-t^h)$
of the Poincaré polynomial has limit $(h+1)/h$.
See [Chaput, Manivel and Perrin, Section 2.2](https://arxiv.org/abs/math/0607492).
"""
euler_number(X::WeylFlagVariety) = _height_product(ZZ, X)

###############################################################################
# Bruhat order and bases
###############################################################################

@doc raw"""
    _covers(A, w)

Return pairs `(v, a)` for the covers $v=ws_{\beta_a}$ of a minimal index $w$
in the parabolic Bruhat order. Here `a` indexes a positive root outside the Levi.
In Chevalley's formula its coroot gives the multiplicities for all divisor classes
[Mihalcea, Proposition 4.1](https://arxiv.org/pdf/math/0501213#page=8).
Treat the returned vector and its Weyl elements as read-only. They are cached in `A`.
"""
function _covers(A::SchubertChowRing, w::WeylGroupElem)
  return get!(A.covers, w) do
    edges = Tuple{WeylGroupElem,Int}[]
    for a in A.outside
      s = get!(A.reflections, a) do
        reflection(positive_root(A.roots, a))
      end
      v = w * s
      if length(v) == length(w) + 1 && _is_minimal(A, v)
        push!(edges, (v, a))
      end
    end
    edges
  end
end

@doc raw"""
    _next_level(A, level) -> Set{WeylGroupElem}

Advance one step from a set of minimal indices of equal length.
Different saturated chains can end at the same vertex. Keep that vertex once,
irrespective of the Chevalley multiplicities.
"""
_next_level(A::SchubertChowRing, level) =
  Set{WeylGroupElem}(v for w in level for (v, _) in _covers(A, w))

# Every suffix of a reduced word for a minimal representative is again
# minimal. For enumeration it therefore suffices to prepend simple reflections.
# Chevalley's formula and the upper interval of a given index need all covers.
function _next_weak_level(A::SchubertChowRing, level)
  next = Set{WeylGroupElem}()
  simple = gens(weyl_group(A.roots))
  for u in level, s in simple
    v = s * u
    length(v) > length(u) && _is_minimal(A, v) && push!(next, v)
  end
  return next
end

@doc raw"""
    _schubert_indices(X, k) -> Vector{WeylGroupElem}

List the minimal representatives of length `k` in canonical word order.
Use the graded parabolic Bruhat order to reach the nearer end of the interval
and `_dual_index` to exchange complementary lengths. See
[Mihalcea, Sections 2, 7 and 10](https://arxiv.org/abs/math/0501213).
"""
function _schubert_indices(X::WeylFlagVariety, k::IntegerUnion)
  @req 0 <= k <= dim(X) "Codimension out of range"
  k = Int(k)
  A = chow_ring(X)
  level = Set([one(weyl_group(X))])
  for _ in 1:min(k, dim(X) - k)
    level = _next_weak_level(A, level)
  end
  indices = 2k > dim(X) ? [_dual_index(A, w) for w in level] : collect(level)
  return sort!(indices; by=word)
end

@doc raw"""
    _schubert_indices(X) -> Vector{Vector{WeylGroupElem}}

Enumerate the lower half of the Bruhat order once and obtain the upper half
by Poincaré duality. Sort each level independently, since duality need not
preserve canonical word order. See [Mihalcea, Section 2](https://arxiv.org/abs/math/0501213).
"""
function _schubert_indices(X::WeylFlagVariety)
  A = chow_ring(X)
  d = dim(X)
  levels = [[one(weyl_group(X))]]
  for _ in 1:div(d, 2)
    level = _next_weak_level(A, last(levels))
    push!(levels, sort!(collect(level); by=word))
  end
  for k in cld(d, 2):-1:1
    duals = [_dual_index(A, w) for w in levels[k]]
    push!(levels, sort!(duals; by=word))
  end
  return levels
end

@doc raw"""
    schubert_classes(X::WeylFlagVariety, k::IntegerUnion)

Return the Schubert basis in codimension `k`, ordered lexicographically by
canonical reduced word. Require `0 <= k <= dim(X)`. For high codimensions,
enumerate in complementary codimension and take duals.
"""
schubert_classes(X::WeylFlagVariety, k::IntegerUnion) =
  [schubert_class(X, w) for w in _schubert_indices(X, k)]

@doc raw"""
    schubert_classes(X::WeylFlagVariety)

Return all Schubert bases ordered by increasing codimension, beginning with the unit.
"""
schubert_classes(X::WeylFlagVariety) =
  [[schubert_class(X, w) for w in level] for level in _schubert_indices(X)]

@doc raw"""
    basis(X::WeylFlagVariety, k::IntegerUnion)

Return `schubert_classes(X, k)` in canonical word order.
"""
basis(X::WeylFlagVariety, k::IntegerUnion) = schubert_classes(X, k)

@doc raw"""
    basis(X::WeylFlagVariety)

Return `schubert_classes(X)` grouped by codimension. This materializes the entire basis.
"""
basis(X::WeylFlagVariety) = schubert_classes(X)

@doc raw"""
    dual_basis(X::WeylFlagVariety, k::IntegerUnion)

Return the classes in codimension `dim(X)-k` dual to `basis(X, k)`, in matching order.
The dual index of $w$ is $w_0ww_{0,P}$ by
[Mihalcea, Section 2](https://arxiv.org/abs/math/0501213).

# Examples
```jldoctest
julia> X = abstract_flag_variety(root_system(:D, 4), [1]);

julia> dual_basis(X, 3) == reverse(basis(X, 3))
true
```
"""
function dual_basis(X::WeylFlagVariety, k::IntegerUnion)
  return [schubert_class(X, _dual_index(chow_ring(X), w)) for w in _schubert_indices(X, k)]
end

@doc raw"""
    dual_basis(X::WeylFlagVariety)

Return the duals of all groups in `basis(X)`, starting with the point class.
"""
function dual_basis(X::WeylFlagVariety)
  A = chow_ring(X)
  return [
    [schubert_class(X, _dual_index(A, w)) for w in level] for level in _schubert_indices(X)
  ]
end

@doc raw"""
    intersection_matrix(X::WeylFlagVariety)

Return the matrix of the integration pairing in the concatenated Schubert basis.
Each row has a single one in the column of its [Poincaré dual](https://arxiv.org/abs/math/0501213).
The dense matrix requires quadratic storage in the number of cells.
"""
function intersection_matrix(X::WeylFlagVariety)
  indices = reduce(vcat, _schubert_indices(X))
  positions = Dict(w => i for (i, w) in enumerate(indices))
  M = zero_matrix(base(X), length(indices), length(indices))
  for (i, w) in enumerate(indices)
    M[i, positions[_dual_index(chow_ring(X), w)]] = 1
  end
  return M
end

###############################################################################
# Arithmetic in the Schubert basis
###############################################################################

"""Compare the parents by identity and the nonzero Schubert coefficients by value."""
==(x::SchubertChowRingElem, y::SchubertChowRingElem) =
  parent(x) === parent(y) && x.terms == y.terms

@doc raw"""
    _add_term!(terms, w, c)

Accumulate `c` at `w` in the sparse dictionary `terms` and return it.
Delete the entry on cancellation. The caller must supply a minimal index
which will not subsequently be mutated, and a coefficient in the base ring.
"""
function _add_term!(terms::_SchubertTerms{T}, w::WeylGroupElem, c::T) where {T}
  old = get(terms, w, nothing)
  s = isnothing(old) ? c : old + c
  if iszero(s)
    delete!(terms, w)
  else
    terms[w] = s
  end
  return terms
end

"""Add two classes of the same flag, removing terms that cancel."""
function +(x::SchubertChowRingElem, y::SchubertChowRingElem)
  @req parent(x) === parent(y) "Incompatible Chow rings"
  terms = copy(x.terms)
  for (w, c) in y.terms
    _add_term!(terms, w, c)
  end
  return SchubertChowRingElem(parent(x), terms)
end

"""Negate the coefficients of `x` in a fresh dictionary."""
function -(x::SchubertChowRingElem)
  terms = copy(x.terms)
  map!(-, values(terms))
  return SchubertChowRingElem(parent(x), terms)
end

"""Subtract classes belonging to the same parent."""
-(x::SchubertChowRingElem, y::SchubertChowRingElem) = x + (-y)

###############################################################################
# Units and exact division
###############################################################################

# The positive-degree ideal is nilpotent and the coefficient ring is a domain.
Oscar.is_unit(x::SchubertChowRingElem) = is_unit(constant_coefficient(x))
Oscar.is_nilpotent(x::SchubertChowRingElem) = iszero(constant_coefficient(x))
Oscar.is_zero_divisor(x::SchubertChowRingElem) = is_nilpotent(x)

function Oscar.is_zero_divisor_with_annihilator(x::SchubertChowRingElem)
  is_zero_divisor(x) && return true, point_class(WeylFlagVariety(parent(x)))
  return false, zero(parent(x))
end

function Oscar.is_invertible_with_inverse(x::SchubertChowRingElem)
  is_unit(x) || return false, zero(parent(x))
  return true, inv(x)
end

# If y has nonzero constant term c, multiplication by y is triangular
# with diagonal c. Over ZZ each step must be exact, even when c is not a unit.
function _divide_regular(x::SchubertChowRingElem, y::SchubertChowRingElem, c)
  A = parent(x)
  q = zero(A)
  scalar = is_constant(y)
  cache = _RestrictionCache()
  while !iszero(x)
    part = scalar ? copy(x) : x[minimum(length, keys(x.terms))]
    for (w, a) in part.terms
      ok, b = divides(a, c)
      ok || return false, zero(A)
      part.terms[w] = b
    end
    scalar && return true, part
    merge!(q.terms, part.terms)
    x -= _schubert_product(part, y, cache)
  end
  return true, q
end

# For a zero divisor the quotient need not be unique. Solve in the Schubert
# basis over the original coefficient ring, omitting columns killed by degree.
function _divide_nilpotent(x::SchubertChowRingElem, y::SchubertChowRingElem)
  A = parent(x)
  X = WeylFlagVariety(A)
  k = minimum(length, keys(y.terms))
  minimum(length, keys(x.terms)) < k && return false, zero(A)
  degrees = if is_homogeneous(y)
    sort!(unique(length(w) - k for w in keys(x.terms)))
  else
    0:(dim(X) - k)
  end
  indices = [w for i in degrees for w in _schubert_indices(X, i)]
  cache = _RestrictionCache()
  images = [_schubert_product(schubert_class(X, w), y, cache) for w in indices]
  rows = Dict(w => i for (i, w) in enumerate(keys(x.terms)))
  for z in images, w in keys(z.terms)
    get!(rows, w, length(rows) + 1)
  end
  M = zero_matrix(base(X), length(rows), length(indices))
  rhs = zero_matrix(base(X), length(rows), 1)
  for (j, z) in enumerate(images), (w, a) in z.terms
    M[rows[w], j] = a
  end
  for (w, a) in x.terms
    rhs[rows[w], 1] = a
  end
  ok, v = can_solve_with_solution(M, rhs; side=:right)
  ok || return false, zero(A)
  q = zero(A)
  for (j, w) in enumerate(indices)
    a = v[j, 1]
    iszero(a) || _add_term!(q.terms, w, a)
  end
  return true, q
end

function Oscar.divides(x::SchubertChowRingElem, y::SchubertChowRingElem)
  @req parent(x) === parent(y) "Incompatible Chow rings"
  iszero(x) && return true, zero(parent(x))
  iszero(y) && return false, zero(parent(x))
  x == y && return true, one(parent(x))
  c = constant_coefficient(y)
  iszero(c) && return _divide_nilpotent(x, y)
  return _divide_regular(x, y, c)
end

@doc raw"""
    divexact(x::SchubertChowRingElem, y::SchubertChowRingElem; check=true)

Return a class `q` such that `q*y == x`, or throw an error if no such class
exists or `y` is zero. Division by a scalar is coefficientwise.
If `y` has zero constant coefficient, the quotient need not be unique.
In this case solving for a quotient can require a dense matrix on the
Schubert basis and is only practical for small flags.
"""
function Oscar.divexact(x::SchubertChowRingElem, y::SchubertChowRingElem; check::Bool=true)
  iszero(y) && throw(DivideError())
  ok, q = divides(x, y)
  ok || error("Division is not exact in divexact")
  return q
end

@doc raw"""
    _fixed_point(C, w)

Return the simple roots evaluated at the translate by $w$ of minus the sum of
fundamental coweights, and the inversion heights in word order.
The minus sign converts dual fibre weights to fibre weights.
For each letter $i$, apply $s_i(\alpha_j)=\alpha_j-C_{ij}\alpha_i$.
Just before this reflection, $-q_i$ is the height of the next inversion root.
These evaluations fit in machine integers since they are signed root heights.
See [Tymoczko, Definition 2.1](https://arxiv.org/abs/1309.0254).
"""
function _fixed_point(C, w::WeylGroupElem)
  q = fill(-1, size(C, 1))
  heights = sizehint!(Int[], length(w))
  for i in word(w)
    h = -q[i]
    push!(heights, h)
    for j in eachindex(q)
      q[j] += h * C[i, j]
    end
  end
  return q, heights
end

@doc raw"""
    _left_ascents(X, k)

Enumerate minimal indices through length $k$ in breadth-first order.
For each letter $i$, record the pairs of positions for $u\to s_i u$
where the length increases by one. Every suffix of a reduced word for a
minimal index is minimal, so these edges reach the entire parabolic quotient
through this level [Hum90](@cite), Section 1.10.
"""
function _left_ascents(X::WeylFlagVariety, k::Int)
  W = weyl_group(X)
  indices = [one(W)]
  positions = Dict{WeylGroupElem,Int}()
  edges = [Tuple{Int,Int}[] for _ in 1:rank(root_system(X))]
  simple = gens(W)
  for (j, u) in enumerate(indices)
    length(u) == k && break
    for (i, s) in enumerate(simple)
      v = s * u
      length(v) > length(u) && _is_minimal(chow_ring(X), v) || continue
      l = get!(positions, v) do
        push!(indices, v)
        length(indices)
      end
      push!(edges[i], (j, l))
    end
  end
  return indices, edges
end

@doc raw"""
    _restriction_column(w, heights, edges, n)

Compute all $n$ Schubert restrictions at $w$ together by Billey's formula
[Tymoczko, Section 2](https://arxiv.org/abs/1309.0254).
Read the word backwards so only minimal suffixes are needed. Each letter
can be omitted or prepended along a left ascent, multiplying by its inversion
height. For a fixed letter no target is a source, so updates are independent.
"""
function _restriction_column(w, heights, edges, n)
  r = [ZZ(0) for _ in 1:n]
  r[1] = 1
  for j in length(w):-1:1
    for (a, b) in edges[w[j]]
      if !iszero(r[a])
        r[b] = addmul!(r[b], r[a], heights[j])
      end
    end
  end
  return r
end

@doc raw"""
    _RestrictionColumn

Data shared by all restrictions at one nonidentity fixed point $w$.
Store the prefix obtained by removing the last letter, its corresponding
inversion root height and the values computed so far, indexed by $u$.
See `_restriction!` for the recurrence.
"""
struct _RestrictionColumn
  prefix::WeylGroupElem
  height::ZZRingElem
  values::_SchubertTerms{ZZRingElem}
end

"""Restriction columns shared by the products in one multiplication or change of generators."""
const _RestrictionCache = Dict{WeylGroupElem,_RestrictionColumn}

@doc raw"""
    _restriction!(cache, u, w) -> ZZRingElem

Evaluate the equivariant restriction of $\sigma_u$ at $w$ with every simple
root set to one. Memoize only pairs in the support $u\leq w$.
For $w=w's_i$, subwords omitting the final letter contribute $r_u(w')$.
If $i$ is a right descent of $u$, the others contribute $\operatorname{ht}(w'\alpha_i)r_{us_i}(w')$ in left-action notation.
OSCAR uses a right action, so the code applies the inverse prefix.
Prefixes need not be minimal in their parabolic cosets.

See [Tymoczko, Definition 2.1 and Propositions 2–6](https://arxiv.org/abs/1309.0254)
for Billey's formula, triangular support and reduced-word independence.
"""
function _restriction!(cache, u::WeylGroupElem, w::WeylGroupElem)::ZZRingElem
  isone(u) && return ZZ(1)
  length(u) >= length(w) && u != w && return ZZ(0)
  i = Int(last(word(w)))
  column = get!(cache, w) do
    prefix = Oscar.rmul(w, i)
    beta = simple_root(root_system(parent(w)), i) * inv(prefix)
    _RestrictionColumn(prefix, ZZ(height(beta)), _SchubertTerms{ZZRingElem}())
  end
  cached = get(column.values, u, nothing)
  isnothing(cached) || return cached
  # The Bruhat comparison itself walks a reduced word. Only do it on a miss.
  u == w || u < w || return ZZ(0)
  r = _restriction!(cache, u, column.prefix)
  if _is_right_descent(u, i)
    v = Oscar.rmul(u, i)
    r += column.height * _restriction!(cache, v, column.prefix)
  end
  column.values[u] = r
  return r
end

@doc raw"""
    _multiply_basis!(z, u, v, c, cache) -> Nothing

Add $c\sigma_u\sigma_v$ to the fresh accumulator `z`.
Order the factors by length to identify scalars and divisors first.
Use Chevalley for divisors, duality in complementary degree and triangular
elimination otherwise. Both indices must be minimal for `parent(z)`.
See [Mihalcea, Section 2 and Proposition 4.1](https://arxiv.org/abs/math/0501213).
"""
function _multiply_basis!(
  z::SchubertChowRingElem, u::WeylGroupElem, v::WeylGroupElem, c, cache
)
  A = parent(z)
  if length(u) > length(v)
    u, v = v, u
  end
  d = length(u) + length(v)
  if d > length(A.top)
    return nothing
  elseif isone(u)
    _add_term!(z.terms, v, c)
  elseif d == length(A.top)
    v == _dual_index(A, u) && _add_term!(z.terms, A.top, c)
  elseif length(u) == 1
    for (w, a) in _covers(A, v)
      m = positive_coroot(A.roots, a)[Int(u[1])]
      iszero(m) || _add_term!(z.terms, w, c * ZZ(m))
    end
  else
    _localization_product!(z, u, v, c, cache)
  end
  return nothing
end

@doc raw"""
    _localization_product!(z, u, v, c, cache) -> Nothing

Accumulate $c\sigma_u\sigma_v$ for minimal indices with $\ell(u)\leq\ell(v)$.
Walk upward from $v$ and solve the restriction equations in increasing length.
The diagonal is a product of positive heights, so it remains nonzero.
Division is exact because each quotient is the evaluation of an integral
equivariant structure polynomial [Mihalcea, Section 4](https://arxiv.org/pdf/math/0501213#page=7).
Keep all lower-length coefficients until the last level.
Only at length $\ell(u)+\ell(v)$ are the coefficients constant and thus
unchanged by specialization. Only these enter `z`.

This is triangular elimination applied to the restrictions in
[Tymoczko, Sections 2–3](https://arxiv.org/abs/1309.0254).
Only restrictions are shared across pairs of terms in one multiplication.
The lower coefficients depend on the pair $(u,v)$.
"""
function _localization_product!(
  z::SchubertChowRingElem, u::WeylGroupElem, v::WeylGroupElem, c, cache
)
  A = parent(z)
  d = length(u) + length(v)
  lower = _SchubertTerms{ZZRingElem}()
  level = Set([v])
  for k in length(v):d
    for w in level
      # Only common upper bounds occur in the equivariant product.
      r = _restriction!(cache, u, w)
      iszero(r) && continue
      r *= _restriction!(cache, v, w)
      for (t, b) in lower
        r -= b * _restriction!(cache, t, w)
      end
      iszero(r) && continue
      b = divexact(r, _restriction!(cache, w, w))
      if k == d
        _add_term!(z.terms, w, c * b)
      else
        lower[w] = b
      end
    end
    if k < d
      level = _next_level(A, level)
    end
  end
  return nothing
end

@doc raw"""
Multiply by bilinear extension of the Schubert products described in [Algorithms and practical limits](@ref).
"""
*(x::SchubertChowRingElem, y::SchubertChowRingElem) =
  _schubert_product(x, y, _RestrictionCache())

# In complementary codimensions the intersection matrix is a permutation
# matrix. Look up only the Poincare duals of the smaller support.
function _intersection_product(x::SchubertChowRingElem, y::SchubertChowRingElem)
  A = parent(x)
  if length(x.terms) > length(y.terms)
    x, y = y, x
  end
  c = zero(base_ring(A))
  for (u, a) in x.terms
    b = get(y.terms, _dual_index(A, u), nothing)
    if !isnothing(b)
      c += a * b
    end
  end
  result = zero(A)
  if !iszero(c)
    result.terms[A.top] = c
  end
  return result
end

# Restriction is a ring homomorphism. For two homogeneous sums we can
# multiply their restrictions first and perform just one triangular solve.
# After specialization only coefficients in degree p + q are ordinary ones.
function _dense_schubert_product(X, x, y, p, q)
  A = chow_ring(X)
  K = base_ring(A)
  indices, edges = _left_ascents(X, p + q)
  positions = Dict(u => j for (j, u) in enumerate(indices))
  xs = [(positions[u], a) for (u, a) in x.terms]
  ys = [(positions[v], b) for (v, b) in y.terms]
  C = Int.(Matrix(cartan_matrix(root_system(X))))
  lower = Tuple{Int,elem_type(K)}[]
  result = zero(A)
  for (i, w) in enumerate(indices)
    length(w) < max(p, q) && continue
    _, heights = _fixed_point(C, w)
    r = _restriction_column(w, heights, edges, length(indices))
    a = sum(c * r[j] for (j, c) in xs)
    b = sum(c * r[j] for (j, c) in ys)
    value = a * b
    for (j, c) in lower
      if !iszero(r[j])
        value -= c * r[j]
      end
    end
    iszero(value) && continue
    c = divexact(value, K(r[i]))
    if length(w) == p + q
      result.terms[w] = c
    else
      push!(lower, (i, c))
    end
  end
  return result
end

function _schubert_product(x::SchubertChowRingElem, y::SchubertChowRingElem, cache)
  A = parent(x)
  @req A === parent(y) "Incompatible Chow rings"
  (iszero(x) || iszero(y)) && return zero(A)
  if is_homogeneous(x) && is_homogeneous(y)
    p = degree(Int, x; check=false)
    q = degree(Int, y; check=false)
    d = length(A.top)
    p + q > d && return zero(A)
    p + q == d && return _intersection_product(x, y)
    # A column for every index through degree p + q can be much larger
    # than the relevant Bruhat intervals. Count indices before building them.
    pairs = length(x.terms) * length(y.terms)
    if min(p, q) > 1 && pairs >= 16
      X = WeylFlagVariety(A)
      b = betti_numbers(X)
      if sum(@view b[1:(p + q + 1)]) <= pairs
        return _dense_schubert_product(X, x, y, p, q)
      end
    end
  end
  return _sparse_schubert_product(x, y, cache)
end

function _sparse_schubert_product(x, y, cache)
  z = zero(parent(x))
  for (u, a) in x.terms, (v, b) in y.terms
    _multiply_basis!(z, u, v, a * b, cache)
  end
  return z
end

@doc raw"""
Compute an integral power in the Chow ring. Negative powers require a unit.
For divisors use Chevalley steps below the top and the Weyl dimension formula at the top.
For general classes use binary powering. See [Algorithms and practical limits](@ref).
"""
function ^(x::SchubertChowRingElem, n::Integer)
  n < 0 && return inv(x)^(-ZZ(n))
  iszero(n) && return one(parent(x))
  isone(n) && return copy(x)
  if all(w -> length(w) == 1, keys(x.terms))
    n > length(parent(x).top) && return zero(parent(x))
    if n == length(parent(x).top)
      return _divisor_degree(x) * point_class(WeylFlagVariety(parent(x)))
    end
    return foldl(*, Iterators.repeated(x, Int(n)))
  end
  return Base.power_by_squaring(x, n)
end
