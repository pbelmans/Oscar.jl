###############################################################################
# Characters of homogeneous bundles
###############################################################################

const _WeightMultiset = Dict{WeightLatticeElem,ZZRingElem}

@doc raw"""
    HomogeneousBundle <: Bundle

A class in the equivariant Grothendieck ring $\mathrm K_G^0(G/P)$.
It is determined by the character of the dual of the fibre at $eP$.
Addition and multiplication correspond to direct sum and tensor product, respectively.
In particular, one can work with virtual bundles.
"""
struct HomogeneousBundle{T} <: Bundle
  parent::WeylFlagVariety{T}
  rank::ZZRingElem
  weights::_WeightMultiset
  chern::Vector{SchubertChowRingElem{T}}
end

function _weight_bundle(X::WeylFlagVariety{T}, weights::_WeightMultiset) where {T}
  filter!(p -> !iszero(last(p)), weights)
  return HomogeneousBundle(
    X, sum(values(weights); init=ZZ(0)), weights, SchubertChowRingElem{T}[]
  )
end

Base.show(io::IO, F::HomogeneousBundle) =
  print(io, "Homogeneous bundle of rank ", rank(F), " on ", parent(F))

@doc raw"""
    homogeneous_bundle(X::WeylFlagVariety, lambda) -> HomogeneousBundle

Return the homogeneous vector bundle on $X=G/P$ for which the dual of the fibre at $eP$
is the irreducible representation of the Levi subgroup of highest weight `lambda`.
The unipotent radical acts trivially.
The weight must be dominant for the Levi subgroup.
One can specify it as an element of the weight lattice of `root_system(X)`
or by its coefficients in the basis of fundamental weights.
We compute the character using the Demazure character formula [Dem74](@cite).

For instance, on the Grassmannian of lines in $\mathbb P^3$ the first fundamental weight
gives the dual of the tautological subbundle.
We use its third symmetric power to count the lines on a general cubic surface [EH16](@cite).

# Examples
```jldoctest
julia> X = abstract_flag_variety(:A, 3, 2; presentation=:schubert);

julia> F = homogeneous_bundle(X, [1, 0, 0]);

julia> rank(F), det(F) == OO(X, 1)
(2, true)

julia> integral(top_chern_class(symmetric_power(F, 3)))
27
```
"""
function homogeneous_bundle(X::WeylFlagVariety, lambda::WeightLatticeElem)
  A = chow_ring(X)
  @req root_system(lambda) === A.roots "Use a weight of the given root system"
  @req all(i -> lambda[i] >= 0, A.levi) "Expected a Levi-dominant weight"
  # A caller may subsequently change the input with reflect!.
  weights = _WeightMultiset(deepcopy(lambda) => 1)
  for i in word(A.levi_longest)
    weights = Oscar.demazure_operator(simple_root(A.roots, Int(i)), weights)
  end
  return _weight_bundle(X, weights)
end

@doc raw"""
    homogeneous_bundle(X::WeylFlagVariety, labels::AbstractVector)

Return the homogeneous bundle specified by the fundamental weight coordinates `labels`.
Give one integer for each vertex of the Dynkin diagram.
The entries at unmarked vertices must be nonnegative.
"""
function homogeneous_bundle(X::WeylFlagVariety, labels::AbstractVector{<:IntegerUnion})
  @req length(labels) == rank(root_system(X)) "Expected one coordinate per node"
  return homogeneous_bundle(X, WeightLatticeElem(root_system(X), collect(labels)))
end

@doc raw"""
    tangent_bundle(X::WeylFlagVariety) -> HomogeneousBundle

Return the tangent bundle of $X=G/P$.
Its fibre at $eP$ is the $P$-representation $\mathfrak g/\mathfrak p$.
The weights of the dual representation are the positive roots outside the root system of the Levi subgroup, see [KT09](@cite).
"""
function tangent_bundle(X::WeylFlagVariety)
  A = chow_ring(X)
  weights = _WeightMultiset(
    WeightLatticeElem(positive_root(A.roots, a)) => 1 for a in A.outside
  )
  return _weight_bundle(X, weights)
end

@doc raw"""
    cotangent_bundle(X::WeylFlagVariety)

Return the cotangent bundle of `X`.
"""
cotangent_bundle(X::WeylFlagVariety) = dual(tangent_bundle(X))

@doc raw"""
    canonical_bundle(X::WeylFlagVariety)

Return the canonical line bundle of `X`.
"""
canonical_bundle(X::WeylFlagVariety) = det(cotangent_bundle(X))

@doc raw"""
    trivial_line_bundle(X::WeylFlagVariety)

Return the trivial line bundle on `X`.
"""
trivial_line_bundle(X::WeylFlagVariety) =
  _weight_bundle(X, _WeightMultiset(zero(weight_lattice(root_system(X))) => 1))

@doc raw"""
    line_bundle(X::WeylFlagVariety, n::IntegerUnion)

Return the line bundle $\mathcal O_X(n)$ with respect to `polarization(X)`.
"""
line_bundle(X::WeylFlagVariety, n::IntegerUnion) =
  _weight_bundle(X, _WeightMultiset(n * _polarization_weight(X) => 1))

function _divisor_weight(X::WeylFlagVariety, D::SchubertChowRingElem)
  @req parent(D) === chow_ring(X) && D == D[1] "Expected a divisor on X"
  w = zero(weight_lattice(root_system(X)))
  for (v, c) in D.terms
    @req isone(denominator(c)) "Expected an integral divisor"
    w += ZZ(c) * fundamental_weight(root_system(X), Int(v[1]))
  end
  return w
end

@doc raw"""
    line_bundle(X::WeylFlagVariety, D::SchubertChowRingElem)

Return the line bundle $\mathcal O_X(D)$.
The coefficients of the divisor class `D` in the Schubert basis must be integral.
"""
line_bundle(X::WeylFlagVariety, D::SchubertChowRingElem) =
  _weight_bundle(X, _WeightMultiset(_divisor_weight(X, D) => 1))

@doc raw"""
    OO(X::WeylFlagVariety, n=0)

Return `line_bundle(X, n)`, where `n` is an integer or an integral divisor class.
By default this gives the structure sheaf of `X`.
"""
OO(X::WeylFlagVariety, n::Union{IntegerUnion,SchubertChowRingElem}=0) = line_bundle(X, n)

==(F::HomogeneousBundle, G::HomogeneousBundle) =
  parent(F) === parent(G) && F.weights == G.weights

Base.hash(F::HomogeneousBundle, h::UInt) = hash(F.weights, h)

function +(F::HomogeneousBundle, G::HomogeneousBundle)
  @req parent(F) === parent(G) "Bundles must have the same base"
  return _weight_bundle(parent(F), mergewith(+, F.weights, G.weights))
end

*(n::IntegerUnion, F::HomogeneousBundle) =
  _weight_bundle(parent(F), _WeightMultiset(w => n * m for (w, m) in F.weights))

*(F::HomogeneousBundle, n::IntegerUnion) = n * F

@doc raw"""
    hom(F::HomogeneousBundle, G::HomogeneousBundle)

Return the bundle $F^\vee\otimes G$ of homomorphisms from `F` to `G`.
"""
hom(F::HomogeneousBundle, G::HomogeneousBundle) = dual(F) * G

-(F::HomogeneousBundle) = (-1) * F

-(F::HomogeneousBundle, G::HomogeneousBundle) = F + (-G)

function *(F::HomogeneousBundle, G::HomogeneousBundle)
  @req parent(F) === parent(G) "Bundles must have the same base"
  weights = _WeightMultiset()
  for (u, m) in F.weights, (v, n) in G.weights
    w = u + v
    weights[w] = get(weights, w, 0) + m * n
  end
  return _weight_bundle(parent(F), weights)
end

@doc raw"""
    dual(F::HomogeneousBundle)

Return the dual of `F`.
"""
dual(F::HomogeneousBundle) =
  _weight_bundle(parent(F), _WeightMultiset(-w => m for (w, m) in F.weights))

@doc raw"""
    det(F::HomogeneousBundle)

Return the determinant line bundle of `F`.
"""
function det(F::HomogeneousBundle)
  X = parent(F)
  w = sum((m * u for (u, m) in F.weights); init=zero(weight_lattice(root_system(X))))
  return _weight_bundle(X, _WeightMultiset(w => 1))
end

Base.copy(F::HomogeneousBundle) = _weight_bundle(parent(F), copy(F.weights))

function Base.deepcopy_internal(F::HomogeneousBundle, dict::IdDict)
  return get!(dict, F) do
    HomogeneousBundle(
      parent(F),
      Base.deepcopy_internal(rank(F), dict),
      Base.deepcopy_internal(F.weights, dict),
      Base.deepcopy_internal(F.chern, dict),
    )
  end
end

one(F::HomogeneousBundle) = trivial_line_bundle(parent(F))

function ^(F::HomogeneousBundle, k::IntegerUnion)
  @req k >= 0 "Expected a nonnegative tensor exponent"
  iszero(k) && return one(F)
  isone(k) && return copy(F)
  return AbstractAlgebra.internal_power(F, k)
end

# A weight of multiplicity m contributes (1+t*e^w)^m to exterior powers
# and (1-t*e^w)^(-m) to symmetric powers, also for signed multiplicities.
function _character_power(F::HomogeneousBundle, k::IntegerUnion, alternating::Bool)
  @req k >= 0 "Expected a nonnegative degree"
  if alternating && k > rank(F) && all(>(0), values(F.weights))
    return 0 * F
  end
  k = Int(k)
  terms = [_WeightMultiset() for _ in 0:k]
  terms[1][zero(weight_lattice(root_system(parent(F))))] = 1
  for (w, m) in F.weights
    for i in k:-1:1, j in 1:i
      c = alternating ? binomial(m, ZZ(j)) : binomial(m + j - 1, ZZ(j))
      iszero(c) && continue
      for (v, b) in terms[i - j + 1]
        u = v + j * w
        terms[i + 1][u] = get(terms[i + 1], u, 0) + c * b
      end
    end
  end
  return _weight_bundle(parent(F), last(terms))
end

@doc raw"""
    symmetric_power(F::HomogeneousBundle, k::IntegerUnion)

Return the $k$-th symmetric power of `F`, for $k\geq 0$.
"""
symmetric_power(F::HomogeneousBundle, k::IntegerUnion) = _character_power(F, k, false)

@doc raw"""
    exterior_power(F::HomogeneousBundle, k::IntegerUnion)

Return the $k$-th exterior power of `F`, for $k\geq 0$.
"""
exterior_power(F::HomogeneousBundle, k::IntegerUnion) = _character_power(F, k, true)

###############################################################################
# Characteristic classes in Schubert coordinates
###############################################################################

function _characteristic_series(weights, q, z, kind::Symbol)
  s = kind === :character ? zero(parent(z)) : one(parent(z))
  for (w, m) in weights
    a = sum((w[i] * q[i] for i in eachindex(q)); init=QQ(0))
    if kind === :character
      s += m * exp(a * z)
    else
      iszero(a) && continue
      factor = kind === :todd ? divexact(a * z, 1 - exp(-a * z)) : 1 + a * z
      # Formal powers in the truncated series ring, also for virtual bundles.
      if abs(m) > typemax(Int)
        s *= exp(m * log(factor))
      else
        s *= m > 0 ? factor^Int(m) : inv(factor)^Int(-m)
      end
    end
  end
  return s
end

# Triangular elimination of the fixed-point restrictions needs the entire
# truncated series at earlier indices. At w only the coefficient of degree
# length(w) contributes to the ordinary characteristic class.
function _schubert_characteristic(F::HomogeneousBundle, k::Int; kind::Symbol=:chern)
  X = parent(F)
  A = chow_ring(X)
  C = Int.(Matrix(cartan_matrix(A.roots)))
  weights = [(RootSpaceElem(w), m) for (w, m) in F.weights]
  _, z = power_series_ring(QQ, k + 1 + (kind === :todd), :z; model=:capped_absolute)
  indices, edges = _left_ascents(X, k)
  lower = typeof(z)[]
  result = zero(A)
  for (i, w) in enumerate(indices)
    q, heights = _fixed_point(C, w)
    r = _restriction_column(w, heights, edges, length(indices))
    s = _characteristic_series(weights, q, z, kind)
    for (j, b) in enumerate(lower)
      if !iszero(r[j])
        s -= r[j] * b
      end
    end
    s *= inv(QQ(r[i]))
    a = coeff(s, length(w))
    if !iszero(a)
      result.terms[w] = base(X)(a)
    end
    length(w) < k && push!(lower, s)
  end
  return result
end

@doc raw"""
    chern_character(F::HomogeneousBundle)

Return the Chern character of `F` in the Schubert basis.
The coefficient ring must be `QQ`.
"""
function chern_character(F::HomogeneousBundle)
  @req base(parent(F)) === QQ "Chern characters require rational coefficients"
  return _schubert_characteristic(F, dim(parent(F)); kind=:character)
end

@doc raw"""
    chern_class(F::HomogeneousBundle, k::IntegerUnion)

Return the $k$-th Chern class of `F` in the Schubert basis.
It suffices to compute the Chern classes up to codimension $k$.

# Examples
```jldoctest
julia> X = abstract_flag_variety(:A, 3, 2; base=ZZ);

julia> F = homogeneous_bundle(X, [1, 0, 0]);

julia> chern_class(F, 1) == polarization(X)
true

julia> integral(chern_class(F, 2)^2)
1
```
"""
function chern_class(F::HomogeneousBundle, k::IntegerUnion)
  X = parent(F)
  A = chow_ring(X)
  k == 0 && return one(A)
  (k < 0 || k > dim(X) || (k > rank(F) && all(>(0), values(F.weights)))) && return zero(A)
  k = Int(k)
  k <= length(F.chern) && return F.chern[k]
  if k == 1
    return _divisor_class(X, only(keys(det(F).weights)))
  end
  k == dim(X) && F == tangent_bundle(X) && return euler_number(X) * point_class(X)
  _cache_chern!(F, k)
  return F.chern[k]
end

function _cache_chern!(F::HomogeneousBundle, k::Int)
  k <= length(F.chern) && return nothing
  c = _schubert_characteristic(F, k)
  append!(F.chern, c[(length(F.chern) + 1):k])
  return nothing
end

@doc raw"""
    top_chern_class(F::HomogeneousBundle)

Return $c_r(F)$, where $r$ is the rank of `F`.
The rank must be nonnegative.
"""
function top_chern_class(F::HomogeneousBundle)
  @req rank(F) >= 0 "Expected a nonnegative rank"
  return chern_class(F, rank(F))
end

@doc raw"""
    total_chern_class(F::HomogeneousBundle)

Return the total Chern class of `F`.
For a virtual bundle $E-G$ this is $c(E)c(G)^{-1}$.
The computation also works with integral coefficients.
"""
function total_chern_class(F::HomogeneousBundle)
  X = parent(F)
  k = all(>(0), values(F.weights)) ? min(rank(F), dim(X)) : dim(X)
  _cache_chern!(F, Int(k))
  return sum(F.chern; init=one(chow_ring(X)))
end

@doc raw"""
    total_chern_class(X::WeylFlagVariety)

Return the total Chern class of the tangent bundle of `X`.
"""
total_chern_class(X::WeylFlagVariety) = total_chern_class(tangent_bundle(X))

@doc raw"""
    chern_class(X::WeylFlagVariety, k::IntegerUnion)

Return the $k$-th Chern class of the tangent bundle of `X`.
"""
function chern_class(X::WeylFlagVariety, k::IntegerUnion)
  k == 1 && return -canonical_class(X)
  k == dim(X) && return euler_number(X) * point_class(X)
  return chern_class(tangent_bundle(X), k)
end

###############################################################################
# Fixed point integration
###############################################################################

# Up to sign, the tangent weights at each fixed point evaluate to heights
# of distinct positive roots. Their product therefore divides the product
# of all positive root heights. Accumulate over that common denominator.
function _localized_chern_numbers(X::WeylFlagVariety, parts, power::Int=0)
  A = chow_ring(X)
  R = root_system(X)
  C = Int.(Matrix(cartan_matrix(R)))
  roots = [Int(ZZ(positive_root(R, i)[j])) for i in A.outside, j in 1:rank(R)]
  D = prod(b -> ZZ(height(b)), positive_roots(R))
  _, t = polynomial_ring(ZZ, :t)
  totals = [ZZ(0) for _ in parts]
  weight = _polarization_weight(X)
  h = RootSpaceElem(weight)
  # The stabilizer of the polarization is W_P. OSCAR reuses the iterator's
  # Weyl element, so consume it immediately without keeping a reference.
  for (_, w) in Oscar.WeylIteratorNoCopy(weight)
    q, _ = _fixed_point(C, w)
    s = prod(1 + a * t for a in roots * q)
    c = [coeff(s, i) for i in 1:dim(X)]
    scale = divexact(D, last(c))
    if power > 0
      # Shift the linearization by its value at the identity. Differences
      # of conjugate weights lie in the root lattice, so this is integral.
      value = sum(h[i] * (q[i] + 1) for i in eachindex(q))
      scale *= ZZ(value)^power
    end
    for (j, lambda) in enumerate(parts)
      totals[j] = addmul!(totals[j], scale, prod(c[i] for i in lambda))
    end
  end
  return base(X).(divexact.(totals, D))
end

@doc raw"""
    chern_number(X::WeylFlagVariety, lambda)
    chern_number(X::WeylFlagVariety, parts::IntegerUnion...)

Return the Chern number $\int_X c_{\lambda_1}(T_X)\cdots c_{\lambda_r}(T_X)$,
where `lambda` is a partition of the dimension of `X`.
One can also specify the parts as separate arguments.
We use Bott's residue formula [EG98](@cite).
For $d=\dim X$ we can compute $\int_X c_1c_{d-1}$ directly from the Betti numbers [LW90](@cite).

# Examples
```jldoctest
julia> X = abstract_flag_variety(:A, 2, 1; presentation=:schubert);

julia> chern_number(X, 2), chern_number(X, 1, 1)
(3, 9)
```
"""
function chern_number(X::WeylFlagVariety, lambda::AbstractVector{<:IntegerUnion})
  valid = all(>(0), lambda) && sum(ZZ, lambda; init=ZZ(0)) == dim(X)
  @req valid "Expected a partition of the dimension"
  isempty(lambda) && return one(base(X))
  length(lambda) == 1 && return base(X)(euler_number(X))
  all(isone, lambda) && return _divisor_degree(-canonical_class(X))
  if length(lambda) == 2 && 1 in lambda
    d = dim(X)
    b = betti_numbers(X)
    # Twice the quadratic Taylor coefficient of the chi-y genus at -1.
    moment = sum(k * (k - 1) * b[k + 1] for k in 0:d)
    return base(X)(6 * moment - div(d * (3d - 5), 2) * sum(b))
  end
  return only(_localized_chern_numbers(X, (collect(Int, lambda),)))
end

chern_number(X::WeylFlagVariety, parts::IntegerUnion...) =
  chern_number(X, IntegerUnion[parts...])

@doc raw"""
    chern_numbers(X::WeylFlagVariety)

Return the Chern numbers of `X`, indexed by the partitions of $\dim X$.
The contributions to all Chern numbers are computed in a single pass over the fixed points.
"""
function chern_numbers(X::WeylFlagVariety)
  iszero(dim(X)) && return [partition(Int[]) => one(base(X))]
  parts = collect(partitions(dim(X)))
  return Pair.(parts, _localized_chern_numbers(X, parts))
end

@doc raw"""
    polarized_chern_number(X, lambda)
    polarized_chern_number(X, parts::IntegerUnion...)

Return $\int_X c_{\lambda_1}(T_X)\cdots c_{\lambda_r}(T_X)H^{d-|\lambda|}$,
where $d=\dim X$ and $H$ is the polarization of `X`.
Here $\lambda$ is a partition of an integer between $0$ and $d$.
For the empty partition we obtain the degree of `X`.
For a partition of $d$ we obtain the corresponding Chern number.

# Examples
```jldoctest
julia> X = abstract_projective_space(4);

julia> polarized_chern_number(X, 2), polarized_chern_number(X, 1, 1)
(10, 25)
```
"""
function polarized_chern_number(
  X::Union{AbstractVariety,WeylFlagVariety}, lambda::AbstractVector{<:IntegerUnion}
)
  k = sum(ZZ, lambda; init=ZZ(0))
  @req all(>(0), lambda) && k <= dim(X) "Expected positive parts with sum at most dim(X)"
  isempty(lambda) && return degree(X)
  k == dim(X) && return chern_number(X, lambda)
  return _polarized_chern_number(X, collect(Int, lambda), dim(X) - Int(k))
end

polarized_chern_number(X::Union{AbstractVariety,WeylFlagVariety}, parts::IntegerUnion...) =
  polarized_chern_number(X, IntegerUnion[parts...])

function _polarized_chern_number(X::AbstractVariety, lambda, power)
  flag = get_attribute(X, :schubert_model)
  isnothing(flag) || return base(X)(_polarized_chern_number(flag, lambda, power))
  return integral(prod(i -> chern_class(X, i), lambda) * polarization(X)^power)
end

function _polarized_chern_number(X::WeylFlagVariety, lambda, power)
  second_chern = length(lambda) == 1 && only(lambda) == 2
  if all(isone, lambda) || second_chern
    return _polarized_divisor_number(X, power, second_chern)
  end
  return only(_localized_chern_numbers(X, (lambda,), power))
end

# The coefficient of t^k in (H + t*c1)^d gives the number with k copies
# of c1 after division by binomial(d, k). For c2, Riemann-Roch gives the
# sum of the numbers for c1^2 and c2 from the Weyl dimension polynomial.
function _polarized_divisor_number(X, power, second_chern)
  d = dim(X)
  A = chow_ring(X)
  H = polarization(X)
  C = -canonical_class(X)
  R, t = polynomial_ring(QQ, :t)
  volume = one(R)
  hilbert = one(R)
  for i in A.outside
    b = positive_coroot(A.roots, i)
    h = _divisor_factor(H, b)
    volume *= h + _divisor_factor(C, b) * t
    second_chern && (hilbert *= 1 + h * t)
  end
  k = d - power
  value = factorial(ZZ(k)) * coeff(volume, k)
  if second_chern
    value = 12 * coeff(hilbert, power) - value
  end
  return base(X)(factorial(ZZ(power)) * value)
end

# The Weyl dimension polynomial gives the Euler characteristic of a line
# bundle on G/B, first for dominant weights by Borel-Weil, then for all
# integral weights by Riemann-Roch.
function _weyl_index(lambda::WeightLatticeElem)
  R = root_system(lambda)
  index = QQ(1)
  for i in 1:number_of_positive_roots(R)
    b = positive_coroot(R, i)
    index *= 1 + sum(lambda[j] * b[j] for j in 1:rank(R)) / height(b)
    iszero(index) && break
  end
  return ZZ(index)
end

@doc raw"""
    euler_characteristic(F::HomogeneousBundle)

Return the Euler characteristic $\chi(X,F)$ of `F` on $X=G/P$.
After pullback to $G/B$ this is a sum of Euler characteristics of line bundles,
which we compute using the Weyl dimension formula [Hum72](@cite), Section 24.
"""
function Oscar.euler_characteristic(F::HomogeneousBundle)
  return sum((m * _weyl_index(w) for (w, m) in F.weights); init=ZZ(0))
end

@doc raw"""
    euler_pairing(F::HomogeneousBundle, G::HomogeneousBundle)

Return the Euler pairing $\chi(X,F^\vee\otimes G)$ of `F` and `G` on the same flag variety $X$.

# Examples
```jldoctest
julia> X = abstract_flag_variety(:A, 2, 1; presentation=:schubert);

julia> euler_pairing(OO(X), OO(X, 1)), euler_pairing(OO(X, 1), OO(X))
(3, 0)
```
"""
euler_pairing(F::HomogeneousBundle, G::HomogeneousBundle) = euler_characteristic(hom(F, G))

@doc raw"""
    chi(p::IntegerUnion, X::WeylFlagVariety)

Return $\chi(X,\Omega_X^p)$.
Since the Hodge numbers off the diagonal vanish, this is $(-1)^p b_{2p}(X)$.
"""
function chi(p::IntegerUnion, X::WeylFlagVariety)
  0 <= p <= dim(X) || return ZZ(0)
  p = Int(p)
  return (-1)^p * betti_numbers(X)[p + 1]
end

@doc raw"""
    todd_class(F::HomogeneousBundle)

Return the Todd class of `F`. The coefficient ring must be `QQ`.
"""
function todd_class(F::HomogeneousBundle)
  @req base(parent(F)) === QQ "Todd classes require rational coefficients"
  return _schubert_characteristic(F, dim(parent(F)); kind=:todd)
end

@doc raw"""
    todd_class(X::WeylFlagVariety)

Return the Todd class of the tangent bundle of `X`. The coefficient ring must be `QQ`.
"""
todd_class(X::WeylFlagVariety) = todd_class(tangent_bundle(X))
