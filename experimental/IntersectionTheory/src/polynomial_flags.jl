###############################################################################
# Polynomial presentations of split flags
###############################################################################

function _classical_flag(family, n, marked)
  if family === :A
    length(marked) == 1 && return abstract_grassmannian(only(marked), n + 1)
    return abstract_flag_variety([marked; n + 1])
  end
  P = abstract_point()
  component = :plus
  spinor = false
  dims = copy(marked)
  if family === :C
    E = symplectic_bundle(2n * OO(P))
  elseif family === :B
    E = orthogonal_bundle((2n + 1) * OO(P))
    spinor = last(dims) == n
  else
    E = orthogonal_bundle(2n * OO(P); euler_class=0)
    # An isotropic (n-1)-plane determines its two maximal extensions.
    # A single end vertex specifies one component of the maximal Grassmannian.
    if n - 1 in dims && n in dims
      pop!(dims)
    elseif last(dims) >= n - 1
      spinor = true
      component = last(dims) == n ? :plus : :minus
      dims[end] = n
    end
  end
  Y = _isotropic_flag_bundle(E, dims, component, :c; spinor)
  set_attribute!(Y, :alg, true)
  return Y
end

# Each stored term consists of the numerator and denominator of its
# coefficient, followed by the exponents in the given order of generators.
function _flag_polynomial(R, terms)
  return sum(
    QQ(parse(BigInt, a), parse(BigInt, b)) * monomial(R, Int.(exps)) for
    (a, b, exps) in terms
  )
end

function _exceptional_flag(X, family, n, marked; base=QQ, cayley=false)
  file = string(family, n, "_", join(marked), ".json")
  path = joinpath(@__DIR__, "..", "data", "flag_presentations", file)
  @req isfile(path) "No stored presentation for this flag. Use presentation=:schubert"
  data = Oscar.JSON.parsefile(path)
  words = [Int.(w) for w in data["words"]]
  degrees = length.(words)
  R, x = graded_polynomial_ring(QQ, :s => 1:length(degrees); weights=degrees)
  rels = [_flag_polynomial(R, r) for r in data["relations"]]
  chern = _flag_polynomial(R, data["chern"])
  if cayley
    # Keep the four generators of abstract_cayley_plane. In the notation
    # of IM05, Section 5, sigma_8 = 2(sigma'_4)^2 - (sigma''_4)^2.
    S, y = graded_polynomial_ring(base, [:H, :s4p, :s8, :p]; weights=[1, 4, 8, 16])
    H, s, a, p = y
    extend = hom(R, S, [H, s])
    rels = extend.(rels)
    push!(rels, a - 2 * s^2 + (H^4 - s)^2, 78 * p - H^16)
    chern = extend(chern)
    R, x = S, y
  end
  B, _ = quo(R, ideal(R, rels))
  Y = AbstractVariety(dim(X), B)
  H = B(sum(x[i] for i in eachindex(degrees) if degrees[i] == 1))
  set_polarization(Y, H)
  c = B(chern)
  T = AbstractBundle(Y, dim(X), c)
  set_attribute!(Y, :alg, true)
  if cayley
    set_point_class(Y, B(last(x)))
    set_tangent_bundle(Y, T)
    set_structure_map(Y, map(Y, abstract_projective_space(26; base), [H]))
  else
    # The integral of the top Chern class is the number of Schubert cells.
    set_point_class(Y, inv(QQ(euler_number(X))) * c[dim(X)])
    # The relative tangent bundle over a point is T itself. Avoid computing
    # its full Chern character in the constructor for AbstractVarietyMap.
    projection = map(Y, abstract_point(), [Y(0)])
    projection.T = T
    set_structure_map(Y, projection)
    set_tangent_bundle(Y, T)
  end
  return Y
end

@doc raw"""
    abstract_variety(X::WeylFlagVariety)

Return the flag variety `X` as an `AbstractVariety` with rational coefficients.
In the classical types the generators are the Chern classes of the successive
tautological quotients and, in type $D$, possibly an Euler class.
For the exceptional types we use precomputed presentations for the flags with at most $1152$ Schubert cells.
The polarization is the sum of the Schubert divisors, as for `X`.
In particular, for a spinor variety we use the half-spin embedding.

# Examples
```jldoctest
julia> X = abstract_lagrangian_grassmannian(3; presentation=:polynomial);

julia> S = only(tautological_bundles(X));

julia> tangent_bundle(X) == symmetric_power(dual(S), 2)
true

julia> dim(projective_bundle(S)), degree(X)
(8, 16)
```
"""
function abstract_variety(X::WeylFlagVariety)
  @req base(X) === QQ "Use rational coefficients for a polynomial presentation"
  A = chow_ring(X)
  isempty(A.marked) && return abstract_point()
  types, order = root_system_type_with_ordering(root_system(X))
  @req length(types) == 1 "Expected an irreducible root system"
  family, n = only(types)
  marked = findall(in(A.marked), order)
  if family in (:A, :B, :C, :D)
    return _classical_flag(family, n, marked)
  end
  return _exceptional_flag(X, family, n, marked)
end
