###############################################################################
# Rational isotropic flag bundles
###############################################################################

@doc raw"""
    IsotropicBundle

An abstract vector bundle with a specified nondegenerate, scalar-valued form.
Use `symplectic_bundle` or `orthogonal_bundle`. The form is part of the input
data. Chern classes alone cannot certify that it exists. In even orthogonal
rank the orientation fixes the sign of the Euler class.
"""
struct IsotropicBundle{B<:AbstractBundle}
  bundle::B
  alternating::Bool
  euler::Union{Nothing,MPolyDecRingOrQuoElem}
end

"""Return the base of the underlying vector bundle."""
parent(E::IsotropicBundle) = parent(E.bundle)

"""Return the rank of the underlying vector bundle."""
rank(E::IsotropicBundle) = rank(E.bundle)

"""Check the rank, coefficients and necessary self-duality condition for a form."""
function _check_form(F::AbstractBundle)
  @req base(parent(F)) === QQ "Isotropic flag bundles require a rational base"
  r = rank(F)
  @req r isa IntegerUnion && 0 < r <= typemax(Int) "Expected a positive rank fitting in Int"
  d = min(Int(r), dim(parent(F)))
  @req all(i -> iszero(chern_class(F, i)), 1:2:d) "Odd Chern classes must vanish"
end

@doc raw"""
    symplectic_bundle(F::AbstractBundle) -> IsotropicBundle

Specify a nondegenerate alternating form on the even-rank bundle `F`.
For example, the hyperbolic bundle `V + dual(V)` has such a form.
The resulting object is an input to `flag_bundle` in type C.
"""
function symplectic_bundle(F::AbstractBundle)
  _check_form(F)
  @req iseven(rank(F)) "A symplectic bundle has even rank"
  return IsotropicBundle(F, true, nothing)
end

@doc raw"""
    orthogonal_bundle(F::AbstractBundle; euler_class=nothing) -> IsotropicBundle

Specify a nondegenerate symmetric form. Odd rank gives type B.
In rank $2n$ (type D), supply the Euler class $e$ of an oriented quadratic
bundle with $e^2=(-1)^n c_{2n}(F)$. For the hyperbolic bundle
`V + dual(V)` orient by `euler_class=top_chern_class(V)`. Then `V` belongs
to the plus component. See [Edidin and Graham, Sections 4–6](https://arxiv.org/abs/alg-geom/9412007).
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

"""Lift a class from a polynomial ring or its quotient into a larger presentation."""
_lift_class(f, x::MPolyDecRingElem) = f(x)

"""Lift a representative of a quotient class along the polynomial inclusion `f`."""
_lift_class(f, x::MPolyQuoRingElem) = f(lift(x))

@doc raw"""
    _isotropic_ring(E, dims, component, symbol)

Present the relative invariant ring over the base using the Chern classes of
the isotropic subquotients. Divide $c(E)$ by $c(S)c(S^\vee)$ recursively to
obtain the classes of $S^\perp/S$. Impose its rank bound. In type D replace
the highest even relation by the product of the two Euler classes and
keep the Euler class of the residual bundle when it has positive rank.
This is the rational parabolic invariant presentation, see [Edidin and Graham,
Theorems 8–9](https://arxiv.org/pdf/alg-geom/9412007#page=26) for full isotropic flags.
"""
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

@doc raw"""
    _isotropic_tangent(E, blocks, ambient)

Return the relative tangent class. First choose the largest isotropic space $S$,
then an ordinary flag inside it with successive quotients `blocks`.
The former contributes
$S^\vee\otimes(S^\perp/S)$ and either the symmetric square (alternating
form) or the exterior square (symmetric form) of $S^\vee$.
This follows by differentiating the isotropy equation, as in the
isotropic Grassmannian description in [Darondeau and Pragacz, Sections 2–3](https://arxiv.org/abs/1510.07852).
"""
function _isotropic_tangent(E::IsotropicBundle, blocks, ambient)
  S = sum(blocks)
  D = dual(S)
  T = D * (ambient - S - D) + (E.alternating ? symmetric_power(D, 2) : exterior_power(D, 2))
  for j in eachindex(blocks), i in 1:(j - 1)
    T += dual(blocks[i]) * blocks[j]
  end
  return T
end

@doc raw"""
    _fiber_integral(B, A, x, y, section)

Construct integration along the fibres of a graded free extension $A\to B$.
A block order puts fibre variables first. The standard monomials therefore
give lifts of a basis on the fibre. Only the unique top fibre monomial
integrates nontrivially. Normalize its coefficient using the given class of
fibre integral one. This also works when the base lacks a point class.
"""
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

Return the relative flag of isotropic subspaces of the indicated increasing
dimensions, at most half the ambient rank. Pass the dimensions as a vector
or as separate integers. For a maximal space in type D select `:plus` or
`:minus` with respect to the supplied orientation.

The tautological bundles are the successive isotropic subquotients.
The relative polarization is the sum of the Plücker divisors, including
the Plücker class on a maximal orthogonal Grassmannian. Use
`tangent_bundle(structure_map(Y))` for the relative tangent class.
See [Darondeau and Pragacz, Sections 2–3](https://arxiv.org/abs/1510.07852).

# Examples
```jldoctest
julia> X = abstract_projective_space(1); V = OO(X,1) + OO(X);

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

"""Pass the dimensions of an isotropic flag as separate integers."""
flag_bundle(E::IsotropicBundle, d::IntegerUnion, ds::IntegerUnion...; kwargs...) =
  flag_bundle(E, IntegerUnion[d, ds...]; kwargs...)
