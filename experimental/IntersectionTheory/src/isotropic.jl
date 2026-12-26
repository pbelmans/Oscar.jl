###############################################################################
# Rational isotropic flag bundles
###############################################################################

@doc raw"""
    IsotropicBundle

An abstract bundle endowed with a nondegenerate alternating or symmetric form with values in the trivial line bundle.
It is assumed that such a form exists.
The Chern classes of the bundle alone do not determine this.
"""
struct IsotropicBundle{B<:AbstractBundle}
  bundle::B
  alternating::Bool
  euler::Union{Nothing,MPolyDecRingOrQuoElem}
end

parent(E::IsotropicBundle) = parent(E.bundle)

rank(E::IsotropicBundle) = rank(E.bundle)

function _check_form(F::AbstractBundle)
  @req base(parent(F)) === QQ "Isotropic flag bundles require a rational base"
  r = rank(F)
  @req r isa IntegerUnion && 0 < r <= typemax(Int) "Expected a positive rank fitting in Int"
  d = min(Int(r), dim(parent(F)))
  @req all(i -> iszero(chern_class(F, i)), 1:2:d) "Odd Chern classes must vanish"
end

@doc raw"""
    symplectic_bundle(F::AbstractBundle) -> IsotropicBundle

Regard `F` as endowed with a nondegenerate alternating form.
The rank of `F` must be even and its odd Chern classes must vanish.
The coefficient ring of the base must be `QQ`.
"""
function symplectic_bundle(F::AbstractBundle)
  _check_form(F)
  @req iseven(rank(F)) "A symplectic bundle has even rank"
  return IsotropicBundle(F, true, nothing)
end

@doc raw"""
    orthogonal_bundle(F::AbstractBundle; euler_class=nothing) -> IsotropicBundle

Regard `F` as endowed with a nondegenerate symmetric form.
The odd Chern classes of `F` must vanish and the coefficient ring of the base must be `QQ`.
If `F` has rank $2n$, specify the Euler class $e$ of the oriented orthogonal bundle.
It satisfies $e^2=(-1)^n c_{2n}(F)$, see [EG95](@cite).

For the hyperbolic bundle $V\oplus V^\vee$ one can take $e=c_n(V)$.
With this convention $V$ belongs to the component specified by `component=:plus`.

# Examples
```jldoctest
julia> X = abstract_projective_space(2); V = OO(X, 1) + OO(X, 2);

julia> E = orthogonal_bundle(V + dual(V); euler_class=top_chern_class(V));

julia> Y = flag_bundle(E, 2; component=:minus);

julia> S = only(tautological_bundles(Y));

julia> top_chern_class(S) == -pullback(structure_map(Y), top_chern_class(V))
true
```
"""
function orthogonal_bundle(F::AbstractBundle; euler_class=nothing)
  _check_form(F)
  if isodd(rank(F))
    @req isnothing(euler_class) "Only type D takes an Euler class"
    return IsotropicBundle(F, false, nothing)
  end
  @req !isnothing(euler_class) "Specify the Euler class of the oriented quadratic bundle"
  n = div(Int(rank(F)), 2)
  e = chow_ring(parent(F))(euler_class)
  @req e == e[n] && e^2 == (-1)^n * top_chern_class(F) "Incompatible Euler class"
  return IsotropicBundle(F, false, e)
end

_lift_class(f, x::MPolyDecRingElem) = f(x)

_lift_class(f, x::MPolyQuoRingElem) = f(lift(x))

# Divide c(E) by c(S)c(S^*) recursively. The coefficients above the rank
# of the residual bundle vanish. In type D replace the highest relation by
# the product of the Euler classes (Edidin and Graham, Theorems 8 and 9).
function _isotropic_ring(E::IsotropicBundle, dims, component, symbol)
  A = chow_ring(parent(E))
  P = A isa MPolyQuoRing ? base_ring(A) : A
  ranks = diff([0; dims])
  n = div(Int(rank(E)), 2)
  m = n - last(dims)
  oriented = !isnothing(E.euler)
  names = reduce(vcat, [_parse_symbol(symbol, i, 1:r) for (i, r) in enumerate(ranks)])
  weights = reduce(vcat, [collect(1:r) for r in ranks])
  if oriented && m > 0
    push!(names, string(symbol, "_e"))
    push!(weights, m)
  end
  R, x, y = graded_polynomial_ring(QQ, names, symbols(P); weights=[weights; gradings(A)])
  incl = hom(P, R, y)
  rels = A isa MPolyQuoRing ? incl.(gens(modulus(A))) : elem_type(R)[]
  blocks = [x[(d - r + 1):d] for (d, r) in zip(dims, ranks)]
  classes = [1 + sum(block) for block in blocks]
  paired =
    prod(classes) *
    prod(1 + sum((-1)^i * v for (i, v) in enumerate(block)) for block in blocks)
  ambient = _lift_class(incl, total_chern_class(E.bundle))
  residual = [one(R)]
  for i in 1:(n - oriented)
    a = ambient[2i] - sum(paired[2j] * residual[i - j + 1] for j in 1:i)
    push!(residual, a)
    i > m && push!(rels, a)
  end
  if oriented
    e = m > 0 ? last(x) : R(component === :plus ? 1 : -1)
    m > 0 && push!(rels, e^2 - (-1)^m * residual[m + 1])
    push!(rels, prod(last, blocks) * e - _lift_class(incl, E.euler))
  end
  B, _ = quo(R, ideal(R, rels))
  return B, B.(classes), B(ambient), B.(y), x, y
end

# Choose the largest isotropic space S first, then an ordinary flag inside S.
# The derivative of the isotropy condition gives the symmetric square of
# the dual for alternating forms and the exterior square for symmetric forms.
function _isotropic_tangent(E::IsotropicBundle, blocks, ambient)
  S = sum(blocks)
  D = dual(S)
  T = D * (ambient - S - D) + (E.alternating ? symmetric_power(D, 2) : exterior_power(D, 2))
  for j in eachindex(blocks), i in 1:(j - 1)
    T += dual(blocks[i]) * blocks[j]
  end
  return T
end

# With the fibre variables first in the block order, the standard monomials
# lift a basis on the fibre. Only the top one integrates nontrivially. Its
# coefficient in a class of fibre integral one determines the normalization.
function _fiber_integral(B, A, x, y, section)
  order = isempty(y) ? degrevlex(x) : degrevlex(x) * degrevlex(y)
  I = modulus(B)
  nf = normal_form(lift(section), I; ordering=order)
  r = length(x)
  exponent, scale = only(
    (v[1:r], a) for (a, v) in coefficients_and_exponents(nf) if
    all(iszero, v[(r + 1):end])
  )
  P = A isa MPolyQuoRing ? base_ring(A) : A
  integrate = b -> begin
    f = normal_form(lift(b), I; ordering=order)
    result = zero(P)
    for (a, v) in coefficients_and_exponents(f)
      if v[1:r] == exponent
        result += a * monomial(P, v[(r + 1):end])
      end
    end
    A(inv(scale) * result)
  end
  return MapFromFunc(B, A, integrate)
end

@doc raw"""
    flag_bundle(E::IsotropicBundle, dims; component=:plus, symbol=:c)

Return the bundle of flags of isotropic subspaces of `E` of dimensions `dims`.
Specify the dimensions in strictly increasing order, either as a vector or as separate arguments.
The largest dimension is at most half the rank of `E`.
If `E` is orthogonal of rank $2n$ and the largest dimension is $n$,
choose one of the two connected components by specifying `component=:plus` or `component=:minus`.

The tautological bundles are the successive quotients in the flag.
The argument `symbol` specifies the name used for their Chern classes.
The relative polarization is the sum of the Plücker classes, see [DP17](@cite).

# Examples
```jldoctest
julia> X = abstract_projective_space(1); V = OO(X, 1) + OO(X);

julia> Y = flag_bundle(symplectic_bundle(V + dual(V)), 2);

julia> p = structure_map(Y);

julia> dim(Y), dim(p), rank(tangent_bundle(p))
(4, 3, 3)

julia> pushforward(p, polarization(p)^3)
2
```
"""
function flag_bundle(
  E::IsotropicBundle,
  dims::AbstractVector{<:IntegerUnion};
  component::Symbol=:plus,
  symbol::VarName=:c,
)
  return _isotropic_flag_bundle(E, dims, component, symbol)
end

function _isotropic_flag_bundle(E, dims, component, symbol; spinor=false)
  r = Int(rank(E))
  n = div(r, 2)
  @req !isempty(dims) && issorted(dims) && allunique(dims) &&
    1 <= first(dims) <= last(dims) <= n "Expected strictly increasing isotropic dimensions"
  maximal = !isnothing(E.euler) && last(dims) == n
  @req component === :plus || (maximal && component === :minus) "Invalid orthogonal component"
  ds = collect(Int, dims)
  ranks = diff([0; ds])
  B, classes, c, images, x, y = _isotropic_ring(E, ds, component, string(symbol))
  X = parent(E)
  d = last(ds)
  equations = div(d * (E.alternating ? d - 1 : d + 1), 2)
  relative_dim = sum(s * (r - i) for (s, i) in zip(ranks, ds)) - equations
  Y = AbstractVariety(dim(X) + relative_dim, B)
  bundles = [AbstractBundle(Y, s, a) for (s, a) in zip(ranks, classes)]
  set_tautological_bundles(Y, bundles)
  T = _isotropic_tangent(E, bundles, AbstractBundle(Y, r, c))
  # The integral of the top relative Chern class is the Weyl group index.
  cells = divexact(
    ZZ(2)^(d - maximal) * factorial(ZZ(n)),
    factorial(ZZ(n - d)) * prod(factorial(ZZ(r)) for r in ranks),
  )
  section = inv(QQ(cells)) * top_chern_class(T)
  push = _fiber_integral(B, chow_ring(X), x, y, section)
  p = AbstractVarietyMap(Y, X, images, push)
  set_structure_map(Y, p)
  p.T = T
  p.O1 = -sum((length(ds) - i + 1) * chern_class(F, 1) for (i, F) in enumerate(bundles))
  if spinor
    # The last Plücker class is twice the spinor class.
    p.O1 += QQ(1, 2) * chern_class(sum(bundles), 1)
  end
  set_polarization(Y, polarization(p))
  if isdefined(X, :point)
    set_point_class(Y, section * pullback(p, point_class(X)))
  end
  if isdefined(X, :T)
    set_tangent_bundle(Y, T + pullback(p, tangent_bundle(X)))
  end
  set_attribute!(Y, :section, section)
  get_attribute(X, :alg) == true && set_attribute!(Y, :alg, true)
  return Y
end

flag_bundle(E::IsotropicBundle, d::IntegerUnion, ds::IntegerUnion...; kwargs...) =
  flag_bundle(E, IntegerUnion[d, ds...]; kwargs...)
