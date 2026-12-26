###############################################################################
# Characters of homogeneous bundles
###############################################################################

"""Formal Chern roots in the weight lattice, counted with signed multiplicities."""
const _WeightMultiset = Dict{WeightLatticeElem,ZZRingElem}

@doc raw"""
    HomogeneousBundle <: Bundle

A homogeneous bundle on a split flag, represented in equivariant K-theory
by the character of the **dual** fibre. Thus a dominant character gives a
positive line bundle. Extensions with the same graded pieces are identified.
Use `homogeneous_bundle` or `tangent_bundle` to construct a bundle.

Addition, subtraction, tensor product, duals, determinants and powers act on
characters. Negative multiplicities describe virtual bundles. Chern classes
are computed in the Schubert basis only when requested.
"""
struct HomogeneousBundle{T} <: Bundle
  parent::WeylFlagVariety{T}
  rank::ZZRingElem
  weights::_WeightMultiset
  chern::Vector{SchubertChowRingElem{T}}
end

"""Build a character with zero multiplicities removed and an empty Chern cache."""
function _weight_bundle(X::WeylFlagVariety{T}, weights::_WeightMultiset) where {T}
  filter!(!iszero ∘ last, weights)
  return HomogeneousBundle(
    X, sum(values(weights); init=ZZ(0)), weights, SchubertChowRingElem{T}[]
  )
end

"""Display the virtual rank and base without expanding a weight diagram."""
Base.show(io::IO, F::HomogeneousBundle) =
  print(io, "Homogeneous bundle of rank ", rank(F), " on ", parent(F))

@doc raw"""
    homogeneous_bundle(X::WeylFlagVariety, lambda) -> HomogeneousBundle

Return the bundle whose dual fibre has Levi highest weight `lambda`.
Supply fundamental-weight coordinates in the ambient node order or an
OSCAR weight of `root_system(X)`. Entries on unmarked nodes must be
nonnegative. Marked entries may be negative (line bundle twists).
The longest Levi element gives its character by the Demazure formula
[Dem74](@cite). The unipotent radical acts trivially.

On the Grassmannian of lines in projective three-space the first fundamental
weight gives the dual tautological bundle. The top Chern class below counts
lines on a general cubic surface [EH16](@cite).

# Examples
```jldoctest
julia> X = abstract_flag_variety(:A, 3, 2);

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

"""Interpret a vector of Dynkin labels as an ambient weight for `homogeneous_bundle`."""
function homogeneous_bundle(X::WeylFlagVariety, labels::AbstractVector{<:IntegerUnion})
  @req length(labels) == rank(root_system(X)) "Expected one coordinate per node"
  return homogeneous_bundle(X, WeightLatticeElem(root_system(X), collect(labels)))
end

@doc raw"""
    tangent_bundle(X::WeylFlagVariety) -> HomogeneousBundle

Return the class of the homogeneous tangent bundle with fibre $\mathfrak g/\mathfrak p$.
The dual fibre weights are exactly the positive roots outside the Levi.
See [Kotschick and Terzić, Lemma 2](https://arxiv.org/pdf/0709.3026#page=5)
for the Borel–Hirzebruch formula for its Chern roots.
"""
function tangent_bundle(X::WeylFlagVariety)
  A = chow_ring(X)
  weights = _WeightMultiset(
    WeightLatticeElem(positive_root(A.roots, a)) => 1 for a in A.outside
  )
  return _weight_bundle(X, weights)
end

"""Return the homogeneous cotangent bundle."""
cotangent_bundle(X::WeylFlagVariety) = dual(tangent_bundle(X))

"""Return the top exterior power of the cotangent bundle."""
canonical_bundle(X::WeylFlagVariety) = det(cotangent_bundle(X))

"""Return the trivial homogeneous line bundle."""
trivial_line_bundle(X::WeylFlagVariety) =
  _weight_bundle(X, _WeightMultiset(zero(weight_lattice(root_system(X))) => 1))

"""Return the line bundle of weight `n` times the sum of the marked fundamental weights."""
line_bundle(X::WeylFlagVariety, n::IntegerUnion) =
  _weight_bundle(X, _WeightMultiset(n*_polarization_weight(X) => 1))

"""Read the fundamental-weight coordinates of an integral divisor on `X`."""
function _divisor_weight(X::WeylFlagVariety, D::SchubertChowRingElem)
  @req parent(D) === chow_ring(X) && D == D[1] "Expected a divisor on X"
  w = zero(weight_lattice(root_system(X)))
  for (v, c) in D.terms
    @req isone(denominator(c)) "Expected an integral divisor"
    w += ZZ(c)*fundamental_weight(root_system(X), Int(v[1]))
  end
  return w
end

"""Recover the integral line bundle with divisor class `D` on `X`."""
line_bundle(X::WeylFlagVariety, D::SchubertChowRingElem) =
  _weight_bundle(X, _WeightMultiset(_divisor_weight(X, D) => 1))

"""Return the structure sheaf or its twist by an integer or an integral divisor."""
OO(X::WeylFlagVariety, n::Union{IntegerUnion,SchubertChowRingElem}=0) = line_bundle(X, n)

"""Compare equivariant K-classes by their characters on the same flag."""
==(F::HomogeneousBundle, G::HomogeneousBundle) =
  parent(F) === parent(G) && F.weights == G.weights

"""Hash the character independently of cached characteristic classes."""
Base.hash(F::HomogeneousBundle, h::UInt) = hash(F.weights, h)

"""Direct sum adds weight multiplicities."""
function +(F::HomogeneousBundle, G::HomogeneousBundle)
  @req parent(F) === parent(G) "Bundles must have the same base"
  return _weight_bundle(parent(F), mergewith(+, F.weights, G.weights))
end

"""Multiply a virtual character by an integer."""
*(n::IntegerUnion, F::HomogeneousBundle) =
  _weight_bundle(parent(F), _WeightMultiset(w => n*m for (w, m) in F.weights))

"""Scale weight multiplicities on the right."""
*(F::HomogeneousBundle, n::IntegerUnion) = n*F

"""Return the homogeneous bundle of linear maps."""
hom(F::HomogeneousBundle, G::HomogeneousBundle) = dual(F)*G

"""Return the additive inverse in equivariant K-theory."""
-(F::HomogeneousBundle) = (-1)*F

"""Subtract two virtual characters."""
-(F::HomogeneousBundle, G::HomogeneousBundle) = F + (-G)

"""Tensor product is convolution in the group ring of the weight lattice."""
function *(F::HomogeneousBundle, G::HomogeneousBundle)
  @req parent(F) === parent(G) "Bundles must have the same base"
  weights = _WeightMultiset()
  for (u, m) in F.weights, (v, n) in G.weights
    w = u + v
    weights[w] = get(weights, w, 0) + m*n
  end
  return _weight_bundle(parent(F), weights)
end

"""Return the dual by negating every weight."""
dual(F::HomogeneousBundle) =
  _weight_bundle(parent(F), _WeightMultiset(-w => m for (w, m) in F.weights))

"""Return the line of weight equal to the sum of the weights with multiplicity."""
function det(F::HomogeneousBundle)
  X = parent(F)
  w = sum((m*u for (u, m) in F.weights); init=zero(weight_lattice(root_system(X))))
  return _weight_bundle(X, _WeightMultiset(w => 1))
end

"""Copy the character while allowing the result to build its own Chern cache."""
Base.copy(F::HomogeneousBundle) = _weight_bundle(parent(F), copy(F.weights))

"""The multiplicative unit for tensor product is the trivial line."""
one(F::HomogeneousBundle) = trivial_line_bundle(parent(F))

"""Return a nonnegative tensor power."""
function ^(F::HomogeneousBundle, k::IntegerUnion)
  @req k >= 0 "Expected a nonnegative tensor exponent"
  iszero(k) && return one(F)
  isone(k) && return copy(F)
  return AbstractAlgebra.internal_power(F, k)
end

@doc raw"""
    _character_power(F, k, alternating)

Extract degree $k$ from the product of $(1+te^w)^m$ for exterior powers,
or $(1-te^w)^{-m}$ for symmetric powers. Generalized binomial coefficients
also apply to signed multiplicities. See [Ful98](@cite), Section 3.2,
for the splitting principle.
"""
function _character_power(F::HomogeneousBundle, k::IntegerUnion, alternating::Bool)
  @req k >= 0 "Expected a nonnegative degree"
  if alternating && k > rank(F) && all(>(0), values(F.weights))
    return 0*F
  end
  k = Int(k)
  terms = [_WeightMultiset() for _ in 0:k]
  terms[1][zero(weight_lattice(root_system(parent(F))))] = 1
  for (w, m) in F.weights
    for i in k:-1:1, j in 1:i
      c = alternating ? binomial(m, ZZ(j)) : binomial(m+j-1, ZZ(j))
      iszero(c) && continue
      for (v, b) in terms[i - j + 1]
        u = v + j*w
        terms[i + 1][u] = get(terms[i + 1], u, 0) + c*b
      end
    end
  end
  return _weight_bundle(parent(F), last(terms))
end

"""Return the degree-`k` symmetric power of a homogeneous bundle."""
symmetric_power(F::HomogeneousBundle, k::IntegerUnion) = _character_power(F, k, false)

"""Return the degree-`k` exterior power of a homogeneous bundle."""
exterior_power(F::HomogeneousBundle, k::IntegerUnion) = _character_power(F, k, true)

###############################################################################
# Characteristic classes in Schubert coordinates
###############################################################################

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
      q[j] += h*C[i, j]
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
      v = s*u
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
      iszero(r[a]) || (r[b] = addmul!(r[b], r[a], heights[j]))
    end
  end
  return r
end

"""Evaluate the total Chern, Chern character or Todd series at one fixed point."""
function _characteristic_series(weights, q, z, kind::Symbol)
  s = kind === :character ? zero(parent(z)) : one(parent(z))
  for (w, m) in weights
    a = sum((w[i]*q[i] for i in eachindex(q)); init=QQ(0))
    if kind === :character
      s += m * exp(a*z)
    else
      iszero(a) && continue
      factor = kind === :todd ? divexact(a*z, 1-exp(-a*z)) : 1 + a*z
      # Formal powers in the truncated series ring, also for virtual bundles.
      if abs(m) > typemax(Int)
        s *= exp(m*log(factor))
      else
        s *= m > 0 ? factor^Int(m) : inv(factor)^Int(-m)
      end
    end
  end
  return s
end

@doc raw"""
    _schubert_characteristic(F, k; kind=:chern)

Convert a characteristic series through codimension `k`. At each fixed point
subtract the contributions from smaller Schubert indices and divide by the
diagonal restriction, as in `_localization_product!`. A term at index $w$
has ordinary coefficient equal to the coefficient of $z^{\ell(w)}$.
Retain the entire truncated series for later eliminations.
See [Tymoczko, Sections 2–3](https://arxiv.org/abs/1309.0254).
"""
function _schubert_characteristic(F::HomogeneousBundle, k::Int; kind::Symbol=:chern)
  X = parent(F)
  A = chow_ring(X)
  C = Int.(Matrix(cartan_matrix(A.roots)))
  weights = [(RootSpaceElem(w), m) for (w, m) in F.weights]
  _, z = power_series_ring(QQ, k+1+(kind === :todd), :z; model=:capped_absolute)
  indices, edges = _left_ascents(X, k)
  lower = typeof(z)[]
  result = zero(A)
  for (i, w) in enumerate(indices)
    q, heights = _fixed_point(C, w)
    r = _restriction_column(w, heights, edges, length(indices))
    s = _characteristic_series(weights, q, z, kind)
    for (j, b) in enumerate(lower)
      iszero(r[j]) || (s -= r[j]*b)
    end
    s *= inv(QQ(r[i]))
    a = coeff(s, length(w))
    iszero(a) || (result.terms[w] = base(X)(a))
    length(w) < k && push!(lower, s)
  end
  return result
end

"""Return the Chern character in the rational Schubert ring."""
function chern_character(F::HomogeneousBundle)
  @req base(parent(F)) === QQ "Chern characters require rational coefficients"
  return _schubert_characteristic(F, dim(parent(F)); kind=:character)
end

@doc raw"""
    chern_class(F::HomogeneousBundle, k::IntegerUnion)

Return the `k`-th Chern class of `F` in the Schubert basis.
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
  k == dim(X) && F == tangent_bundle(X) && return euler_number(X)*point_class(X)
  _cache_chern!(F, k)
  return F.chern[k]
end

"""Cache every ordinary component from one truncated triangular solve."""
function _cache_chern!(F::HomogeneousBundle, k::Int)
  k <= length(F.chern) && return nothing
  c = _schubert_characteristic(F, k)
  append!(F.chern, c[(length(F.chern) + 1):k])
  return nothing
end

"""Return the Chern class in codimension equal to the rank."""
function top_chern_class(F::HomogeneousBundle)
  @req rank(F) >= 0 "Expected a nonnegative rank"
  return chern_class(F, rank(F))
end

"""Return the total Chern class in the original coefficient ring, including over `ZZ`."""
function total_chern_class(F::HomogeneousBundle)
  X = parent(F)
  k = all(>(0), values(F.weights)) ? min(rank(F), dim(X)) : dim(X)
  _cache_chern!(F, Int(k))
  return sum(F.chern; init=one(chow_ring(X)))
end

"""Return the total Chern class of the homogeneous tangent bundle."""
total_chern_class(X::WeylFlagVariety) = total_chern_class(tangent_bundle(X))

"""Use the canonical divisor and Euler characteristic directly at the two ends."""
function chern_class(X::WeylFlagVariety, k::IntegerUnion)
  k == 1 && return -canonical_class(X)
  k == dim(X) && return euler_number(X)*point_class(X)
  return chern_class(tangent_bundle(X), k)
end

###############################################################################
# Fixed point integration
###############################################################################

@doc raw"""
    _localized_chern_numbers(X, parts)

Evaluate all requested Chern monomials in one traversal of the fixed points.
At a fixed point use the elementary symmetric functions of the tangent
weights and divide by their product. The evaluation point is regular since
no root has height zero. Each tangent product divides the product of all
positive root heights, since the Weyl group permutes roots up to sign.
Use this common denominator to accumulate integers until the final division.
See [Edidin and Graham, Theorem 3](https://arxiv.org/abs/alg-geom/9508001).
"""
function _localized_chern_numbers(X::WeylFlagVariety, parts)
  A = chow_ring(X)
  R = root_system(X)
  C = Int.(Matrix(cartan_matrix(R)))
  roots = [Int(ZZ(positive_root(R, i)[j])) for i in A.outside, j in 1:rank(R)]
  D = prod(b -> ZZ(height(b)), positive_roots(R))
  _, t = polynomial_ring(ZZ, :t)
  totals = [ZZ(0) for _ in parts]
  # The stabilizer of the polarization is W_P. OSCAR reuses the iterator's
  # Weyl element, so consume it immediately without keeping a reference.
  for (_, w) in Oscar.WeylIteratorNoCopy(_polarization_weight(X))
    q, _ = _fixed_point(C, w)
    s = prod(1 + a*t for a in roots*q)
    c = [coeff(s, i) for i in 1:dim(X)]
    scale = divexact(D, last(c))
    for (j, lambda) in enumerate(parts)
      totals[j] = addmul!(totals[j], scale, prod(c[i] for i in lambda))
    end
  end
  return base(X).(divexact.(totals, D))
end

@doc raw"""
    chern_number(X::WeylFlagVariety, lambda)
    chern_number(X::WeylFlagVariety, parts::IntegerUnion...)

Integrate a product of tangent Chern classes. The indices must partition
`dim(X)`. The Euler number and the top power of the anticanonical divisor
use root products. For $c_1 c_{d-1}$ we use the Betti numbers via
[Libgober–Wood, Lemma 2.2](https://perso.imj-prg.fr/olivier-debarre/wp-content/uploads/sites/34/2023/02/Betti.pdf#page=4).
Other numbers use torus localization with one summand
per Schubert cell. No Schubert multiplication table is constructed.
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
    moment = sum(k*(k-1)*b[k + 1] for k in 0:d)
    return base(X)(6*moment - div(d*(3d-5), 2)*sum(b))
  end
  return only(_localized_chern_numbers(X, (collect(Int, lambda),)))
end

"""Accept the parts of a Chern number as separate integers."""
chern_number(X::WeylFlagVariety, parts::IntegerUnion...) =
  chern_number(X, IntegerUnion[parts...])

@doc raw"""
    chern_numbers(X::WeylFlagVariety)

Return pairs of partitions and Chern numbers. Share fixed-point evaluations
across partitions. For large dimensions request individual numbers instead.
"""
function chern_numbers(X::WeylFlagVariety)
  iszero(dim(X)) && return [partition(Int[]) => one(base(X))]
  parts = collect(partitions(dim(X)))
  return Pair.(parts, _localized_chern_numbers(X, parts))
end

@doc raw"""
    _weyl_index(lambda)

Evaluate Weyl's dimension polynomial at an arbitrary integral weight.
For dominant weights this computes the representation dimension. For any
weight it gives the Euler characteristic of the corresponding line on the
full flag by polynomiality (Borel–Weil and Riemann–Roch). See [Hum72](@cite),
Section 24, and [Qureshi and Szendrői, Section 3](https://arxiv.org/abs/1008.1947).
"""
function _weyl_index(lambda::WeightLatticeElem)
  R = root_system(lambda)
  index = QQ(1)
  for i in 1:number_of_positive_roots(R)
    b = positive_coroot(R, i)
    index *= 1 + sum(lambda[j]*b[j] for j in 1:rank(R))/height(b)
    iszero(index) && break
  end
  return ZZ(index)
end

@doc raw"""
    euler_characteristic(F::HomogeneousBundle)

Pull back to the full flag and add the Euler characteristics of the weight
lines. The flag fibre has trivial higher structure-sheaf cohomology.
See `_weyl_index` for the index polynomial.
"""
function Oscar.euler_characteristic(F::HomogeneousBundle)
  return sum((m*_weyl_index(w) for (w, m) in F.weights); init=ZZ(0))
end

"""Return the index of the bundle of homomorphisms from `F` to `G`."""
euler_pairing(F::HomogeneousBundle, G::HomogeneousBundle) = euler_characteristic(hom(F, G))

"""Compute the generalized Todd genus from the diagonal Hodge numbers of a cellular flag."""
function chi(p::IntegerUnion, X::WeylFlagVariety)
  0 <= p <= dim(X) || return ZZ(0)
  p = Int(p)
  return (-1)^p*betti_numbers(X)[p + 1]
end

"""Apply the Todd series to the Chern roots in the rational Schubert ring [Ful98](@cite), Section 3.2."""
function todd_class(F::HomogeneousBundle)
  @req base(parent(F)) === QQ "Todd classes require rational coefficients"
  return _schubert_characteristic(F, dim(parent(F)); kind=:todd)
end

"""Return the Todd class of the tangent bundle."""
todd_class(X::WeylFlagVariety) = todd_class(tangent_bundle(X))
