###############################################################################
# Split flags and their Schubert bases
###############################################################################

# Only nonzero coefficients are stored. Never mutate a Weyl element used as a key.
const _SchubertTerms{T} = Dict{WeylGroupElem,T}

@doc raw"""
    SchubertChowRing{T} <: Ring

The Chow ring of a flag variety $G/P$, graded by codimension.
Its coefficient ring is `QQ` or `ZZ`.
If `A = chow_ring(X)`, then `A(c)` is the multiple of the fundamental class of `X` by $c$.
Classes on independently constructed varieties belong to different rings.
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

An element of the Chow ring of $G/P$, written as a linear combination of opposite Schubert classes.
The coefficient of $\sigma_w$ in `x` is obtained using `coeff(x, w)`.
The component of `x` in codimension $k$ is `x[k]`.
"""
struct SchubertChowRingElem{T} <: RingElem
  ring::SchubertChowRing{T}
  terms::_SchubertTerms{T}
end

@doc raw"""
    WeylFlagVariety{T} <: Variety

A flag variety $G/P$ specified by a root system and a set of marked vertices of its Dynkin diagram.
Use `schubert_model(X)` or specify `presentation=:schubert` in `abstract_flag_variety`.
"""
struct WeylFlagVariety{T} <: Variety
  ring::SchubertChowRing{T}
  projective_target::Base.RefValue{AbstractVariety}
end

# Repeated calls to structure_map must give the same parent for target classes.
WeylFlagVariety(A::SchubertChowRing) = WeylFlagVariety(A, Ref{AbstractVariety}())

@doc raw"""
    abstract_flag_variety(R::RootSystem, marked=1:rank(R); base=QQ, presentation=:polynomial)

Return the flag variety $G/P$ associated to the finite root system `R`.
The entries of `marked` index the simple roots outside the root system of the Levi subgroup of $P$.
By default all vertices are marked, giving the complete flag variety.
For the empty list `Int[]` we obtain a point.

By default we obtain an `AbstractVariety` with rational coefficients.
Use `schubert_model(X)` to work in the Schubert basis, or specify
`presentation=:schubert` to construct this presentation directly.
With `base=ZZ` we always use the Schubert basis.
For the numbering of the vertices see [Flags from root systems](@ref).

# Examples
```jldoctest
julia> X = abstract_flag_variety(root_system(:C, 3), [3]);

julia> dim(X), degree(X), euler_number(X)
(6, 16, 8)
```
"""
function abstract_flag_variety(
  R::RootSystem, marked::AbstractVector{<:IntegerUnion}=1:rank(R);
  base::Ring=QQ, presentation::Symbol=base === ZZ ? :schubert : :polynomial,
)
  W = weyl_group(R)
  @req is_finite(W) "The root system must have finite type"
  @req presentation in (:schubert, :polynomial) "Unknown presentation"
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
  X = WeylFlagVariety(A)
  return presentation === :schubert ? X : abstract_variety(X)
end

@doc raw"""
    abstract_flag_variety(R::RootSystem, i::IntegerUnion; base=QQ, presentation=:polynomial)

Return the flag variety associated to the maximal parabolic subgroup $P_i$.
"""
abstract_flag_variety(R::RootSystem, i::IntegerUnion; kwargs...) =
  abstract_flag_variety(R, [i]; kwargs...)

@doc raw"""
    abstract_flag_variety(family::Symbol, n::IntegerUnion, marked=1:n;
                          base=QQ, presentation=:polynomial)

Return the flag variety associated to `root_system(family, n)` and the given marked vertices.
One can specify a single vertex by its index.
In type $A_n$ the marked vertices give the dimensions of the proper subspaces in a flag in an $(n+1)$-dimensional vector space.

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
  kwargs...,
) = abstract_flag_variety(root_system(family, Int(n)), marked; kwargs...)

@doc raw"""
    abstract_lagrangian_grassmannian(n::IntegerUnion; base=QQ, presentation=:polynomial)

Return the Lagrangian Grassmannian $\mathrm{LG}(n,2n)$ with its Plücker polarization.
This is the flag variety $C_n/P_n$ for $n\geq 2$.
For $n=1$ use `abstract_flag_variety(:A, 1)`.

# Examples
```jldoctest
julia> X = abstract_lagrangian_grassmannian(3; base=ZZ);

julia> dim(X), degree(X), polarization(X)^2 == 2*only(basis(X, 2))
(6, 16, true)
```
"""
abstract_lagrangian_grassmannian(n::IntegerUnion; kwargs...) =
  abstract_flag_variety(:C, n, n; kwargs...)

@doc raw"""
    abstract_spinor_variety(n::IntegerUnion; base=QQ, presentation=:polynomial)

Return the component $D_n/P_n$ of the Grassmannian of maximal isotropic subspaces of a quadratic space of dimension $2n$, for $n\geq 4$.
The polarization is the half-spin polarization.
The Plücker class is twice this class.
For the other component use `abstract_flag_variety(:D, n, n-1)`.

# Examples
```jldoctest
julia> X = abstract_spinor_variety(5);

julia> dim(X), degree(X), canonical_class(X) == -8*polarization(X)
(10, 12, true)
```
"""
abstract_spinor_variety(n::IntegerUnion; kwargs...) =
  abstract_flag_variety(:D, n, n; kwargs...)

@doc raw"""
    abstract_freudenthal_variety(; base=QQ, presentation=:polynomial)

Return the Freudenthal variety $E_7/P_7$ with the polarization given by its minimal embedding in $\mathbb P^{55}$, see [CMP08](@cite).

# Examples
```jldoctest
julia> X = abstract_freudenthal_variety();

julia> dim(X), degree(X), euler_number(X)
(27, 13110, 56)
```
"""
abstract_freudenthal_variety(; kwargs...) = abstract_flag_variety(:E, 7, 7; kwargs...)

_is_right_descent(w::WeylGroupElem, i::Integer) = !first(Oscar.explain_rmul(w, i))

# Removing right descents in the Levi gives the unique shortest element of
# the coset, independently of the order (Humphreys, Section 1.10).
function _minimal_representative(w::WeylGroupElem, levi::Vector{Int})
  v = deepcopy(w)
  while true
    j = findfirst(i -> _is_right_descent(v, i), levi)
    isnothing(j) && return v
    Oscar.rmul!(v, levi[j])
  end
end

# For w minimal, w_0 w w_{0,P} is the shortest representative of w_0 w W_P.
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
julia> X = abstract_flag_variety(root_system(:A, 2), [1]; presentation=:schubert);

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

Return the dimension of `X`, i.e. the number of positive roots outside the root system of the Levi subgroup.
"""
dim(X::WeylFlagVariety) = length(chow_ring(X).outside)

@doc raw"""
    root_system(X::WeylFlagVariety) -> RootSystem

Return the root system of `X`, with its original numbering of the vertices.
"""
Oscar.root_system(X::WeylFlagVariety) = chow_ring(X).roots

@doc raw"""
    weyl_group(X::WeylFlagVariety) -> WeylGroup

Return the ambient Weyl group whose elements index Schubert classes on `X`.
"""
Oscar.weyl_group(X::WeylFlagVariety) = weyl_group(root_system(X))

function Base.show(io::IO, X::WeylFlagVariety)
  print(io, "Flag variety of ", root_system(X), " with marked nodes ", chow_ring(X).marked)
end

function Base.show(io::IO, A::SchubertChowRing)
  print(io, "Schubert Chow ring over ", base_ring(A), " of ", WeylFlagVariety(A))
end

Oscar.characteristic(A::SchubertChowRing) = characteristic(base_ring(A))

Oscar.base_ring(::SchubertChowRing{QQFieldElem}) = QQ

Oscar.base_ring(::SchubertChowRing{ZZRingElem}) = ZZ

Oscar.base_ring_type(::Type{SchubertChowRing{T}}) where {T} = parent_type(T)
Oscar.coefficient_ring(A::SchubertChowRing) = base_ring(A)
Oscar.coefficient_ring_type(::Type{SchubertChowRing{T}}) where {T} = parent_type(T)

Oscar.elem_type(::Type{SchubertChowRing{T}}) where {T} = SchubertChowRingElem{T}

Oscar.parent_type(::Type{SchubertChowRingElem{T}}) where {T} = SchubertChowRing{T}

parent(x::SchubertChowRingElem) = x.ring

Base.iszero(x::SchubertChowRingElem) = isempty(x.terms)

function Base.isone(x::SchubertChowRingElem)
  length(x.terms) == 1 || return false
  w, c = only(x.terms)
  return isone(w) && isone(c)
end

Base.copy(x::SchubertChowRingElem) = SchubertChowRingElem(parent(x), copy(x.terms))

function Base.deepcopy_internal(x::SchubertChowRingElem, dict::IdDict)
  return get!(dict, x) do
    SchubertChowRingElem(parent(x), Base.deepcopy_internal(x.terms, dict))
  end
end

(A::SchubertChowRing{T})() where {T} = SchubertChowRingElem(A, _SchubertTerms{T}())

zero(A::SchubertChowRing) = A()

one(A::SchubertChowRing) = A(1)

function (A::SchubertChowRing)(x::RationalUnion)
  c = base_ring(A)(x)
  iszero(c) && return zero(A)
  return SchubertChowRingElem(A, Dict(one(weyl_group(A.roots)) => c))
end

function (A::SchubertChowRing)(x::SchubertChowRingElem)
  @req parent(x) === A "Incompatible Chow rings"
  return x
end

function AbstractAlgebra.promote_rule(
  ::Type{S}, ::Type{T}
) where {S<:SchubertChowRingElem,T<:Union{Integer,ZZRingElem,QQFieldElem}}
  return S
end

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

_is_minimal(A::SchubertChowRing, w::WeylGroupElem) =
  !any(i -> _is_right_descent(w, i), A.levi)

@doc raw"""
    schubert_class(X::WeylFlagVariety, w::WeylGroupElem)

Return the class $\sigma_w$ of the opposite Schubert variety $\overline{B^-wP/P}$.
The element $w$ of `weyl_group(X)` must have minimal length in its coset $wW_P$.
Its length is the codimension of the Schubert variety.
One can also specify $w$ by a reduced word.

# Examples
```jldoctest
julia> X = abstract_flag_variety(root_system(:A, 3), [2]; presentation=:schubert);

julia> w = weyl_group(X)([1, 3, 2]);

julia> schubert_class(X, word(w)) == schubert_class(X, [3, 1, 2])
true
```
"""
function schubert_class(X::WeylFlagVariety, w::WeylGroupElem)
  A = chow_ring(X)
  @req parent(w) === weyl_group(X) "Use the Weyl group of X"
  @req _is_minimal(A, w) "Expected a representative of minimal length in its coset"
  # Weyl group elements support rmul!. Never retain a caller-owned dictionary key.
  return SchubertChowRingElem(A, Dict(deepcopy(w) => one(base(X))))
end

@doc raw"""
    schubert_class(X::WeylFlagVariety, letters::AbstractVector{<:IntegerUnion})

Return the Schubert class indexed by the reduced word `letters`.
For instance, `[1, 2]` stands for $s_1s_2$.
The empty word gives the fundamental class.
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
julia> X = abstract_flag_variety(root_system(:C, 3), [3]; presentation=:schubert);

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

Oscar.is_graded(::SchubertChowRing) = true

Oscar.is_z_graded(::SchubertChowRing) = true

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

@doc raw"""
    getindex(x::SchubertChowRingElem, k::IntegerUnion)

Return the component of `x` in codimension $k$.
Thus `x[k]` is short for `homogeneous_component(x, k)`.
A range of codimensions gives a vector of components, including zero components.
"""
Base.getindex(x::SchubertChowRingElem, k::IntegerUnion) = homogeneous_component(x, k)
Base.getindex(x::SchubertChowRingElem, g::FinGenAbGroupElem) = homogeneous_component(x, g)

Base.getindex(x::SchubertChowRingElem, r::AbstractUnitRange) = [x[k] for k in r]

###############################################################################
# Intersection numbers and divisor classes
###############################################################################

@doc raw"""
    integral(x::SchubertChowRingElem)

Return the integral of `x`, i.e. the coefficient of the class of a point in `x`.

# Examples
```jldoctest
julia> X = abstract_flag_variety(root_system(:B, 3), [1]; presentation=:schubert);

julia> integral(1 + polarization(X) + 3*point_class(X))
3
```
"""
function integral(x::SchubertChowRingElem)
  A = parent(x)
  return get(() -> zero(base_ring(A)), x.terms, A.top)
end

function _divisor_class(X::WeylFlagVariety, weight::WeightLatticeElem)
  D = zero(chow_ring(X))
  for i in chow_ring(X).marked
    if !iszero(weight[i])
      D.terms[gen(weyl_group(X), i)] = base(X)(weight[i])
    end
  end
  return D
end

function _polarization_weight(X::WeylFlagVariety)
  R = root_system(X)
  labels = zeros(Int, rank(R))
  labels[chow_ring(X).marked] .= 1
  return WeightLatticeElem(R, labels)
end

@doc raw"""
    polarization(X::WeylFlagVariety) -> SchubertChowRingElem

Return the sum of the Schubert divisors corresponding to the marked vertices.
If there is just one marked vertex this is the ample generator of the Picard group.
"""
polarization(X::WeylFlagVariety) = _divisor_class(X, _polarization_weight(X))

@doc raw"""
    canonical_class(X::WeylFlagVariety) -> SchubertChowRingElem

Return the first Chern class of the canonical bundle of `X`.
The corresponding weight is minus the sum of the positive roots outside the root system of the Levi subgroup.

# Examples
```jldoctest
julia> X = abstract_flag_variety(root_system(:A, 3), [1, 2]; presentation=:schubert);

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

function _divisor_factor(x::SchubertChowRingElem, b)
  return sum(c * b[Int(w[1])] for (w, c) in x.terms; init=QQ(0)) / height(b)
end

# For an ample weight, multiply the leading coefficient of the Weyl dimension
# polynomial by d! to get the degree. The Levi factors are constant. Both sides
# are polynomial in the marked coordinates, so the formula holds for all divisors.
function _divisor_degree(x::SchubertChowRingElem)
  A = parent(x)
  d = QQ(factorial(ZZ(length(A.top))))
  for a in A.outside
    b = positive_coroot(A.roots, a)
    d *= _divisor_factor(x, b)
  end
  return base_ring(A)(d)
end

@doc raw"""
    degree(X::WeylFlagVariety)

Return the degree of `X` with respect to `polarization(X)`.
This is computed using the Weyl dimension formula [Hum72](@cite), Section 24.
"""
degree(X::WeylFlagVariety) = _divisor_degree(polarization(X))

# Cancel equal factors in the product of f(h+1)/f(h) before dividing.
# Only the roots outside the Levi occur in the quotient of Poincaré polynomials.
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

Return the ranks of the Chow groups of `X`, in order of increasing codimension.
The entry at position $k+1$ is the Betti number $b_{2k}(X)$.
All odd Betti numbers vanish.
We use the product formula for the Poincaré polynomial [AC12](@cite).

# Examples
```jldoctest
julia> X = abstract_flag_variety(root_system(:D, 4), [1]; presentation=:schubert);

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

Return the topological Euler characteristic of `X`.
It is equal to the number of Schubert cells, i.e. the index of $W_P$ in $W$.
"""
euler_number(X::WeylFlagVariety) = _height_product(ZZ, X)

###############################################################################
# Bruhat order and bases
###############################################################################

# For the cover w < w*s_a, Chevalley multiplicities are the coefficients of
# the coroot indexed by a. The cached Weyl elements must never be mutated.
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

Return the Schubert classes of codimension $k$, for $0\leq k\leq\dim X$.
They are ordered lexicographically by their canonical reduced words.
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

Return the basis in codimension $\dim X-k$ dual to `basis(X, k)` with respect to the intersection pairing.
The class dual to $\sigma_w$ is $\sigma_{w_0ww_{0,P}}$, see [Mih07](@cite).

# Examples
```jldoctest
julia> X = abstract_flag_variety(root_system(:D, 4), [1]; presentation=:schubert);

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

Return the matrix of the intersection pairing with respect to the concatenation of the bases in `basis(X)`.
It is the permutation matrix of Poincaré duality.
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

==(x::SchubertChowRingElem, y::SchubertChowRingElem) =
  parent(x) === parent(y) && x.terms == y.terms

# As for AbstractAlgebra's isequal on ring elements, dictionary keys must
# have the same parent. A Julia scalar can compare equal via == in many rings.
Base.isequal(::SchubertChowRingElem, ::Number) = false
Base.isequal(::Number, ::SchubertChowRingElem) = false

Base.hash(x::SchubertChowRingElem, h::UInt) = hash(x.terms, h)

# Only insert Weyl elements that will no longer be mutated.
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

function +(x::SchubertChowRingElem, y::SchubertChowRingElem)
  @req parent(x) === parent(y) "Incompatible Chow rings"
  terms = copy(x.terms)
  for (w, c) in y.terms
    _add_term!(terms, w, c)
  end
  return SchubertChowRingElem(parent(x), terms)
end

function -(x::SchubertChowRingElem)
  terms = copy(x.terms)
  map!(-, values(terms))
  return SchubertChowRingElem(parent(x), terms)
end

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

Return a class `q` such that `q*y == x`.
An error is raised if `y` is zero or no such class exists.
For a zero divisor the quotient need not be unique.
In this case finding a quotient can require solving a dense linear system in the Schubert basis.

# Examples
```jldoctest
julia> X = abstract_lagrangian_grassmannian(3; base=ZZ);

julia> h = polarization(X);

julia> divexact(h^2, 2) == only(basis(X, 2))
true
```
"""
function Oscar.divexact(x::SchubertChowRingElem, y::SchubertChowRingElem; check::Bool=true)
  iszero(y) && throw(DivideError())
  ok, q = divides(x, y)
  ok || error("Division is not exact in divexact")
  return q
end

# Start at minus the sum of the fundamental coweights to pass from the dual
# fibre to the fibre. Just before reflecting in i, -q[i] is the height of
# the next inversion root. All entries of q are signed root heights.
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

# Record the edges u -> s_i*u by letter, in order of increasing length.
# Every suffix of a reduced word for a minimal representative is minimal.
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

# Read the word backwards in Billey’s formula (Bil99). A letter is either
# omitted or prepended along a left ascent. For a fixed letter no target is
# a source, so we can update the vector in place.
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

# Cache restrictions only for the duration of a computation.
struct _RestrictionColumn
  prefix::WeylGroupElem
  height::ZZRingElem
  values::_SchubertTerms{ZZRingElem}
end

const _RestrictionCache = Dict{WeylGroupElem,_RestrictionColumn}

# Billey’s formula (Bil99), separating subwords according to whether they
# use the last letter. The weight of that letter is the height of the next
# inversion root. OSCAR uses a right action, hence the inverse prefix.
# Prefixes need not be minimal representatives.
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

# Use Chevalley for divisors and Poincaré duality in complementary degree.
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

# Eliminate along common upper bounds in Bruhat order. The diagonal is a
# product of positive root heights. At length d the equivariant coefficients
# have degree zero and give the ordinary product. Keep lower coefficients
# for this pair only, and share the restrictions across pairs.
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

*(x::SchubertChowRingElem, y::SchubertChowRingElem) =
  _schubert_product(x, y, _RestrictionCache())

# In complementary codimensions the intersection matrix is a permutation
# matrix. Look up only the Poincaré duals of the smaller support.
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
