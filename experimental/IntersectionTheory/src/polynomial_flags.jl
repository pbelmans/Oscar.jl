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

@doc raw"""
    abstract_variety(X::WeylFlagVariety)

Return the flag variety `X` as an `AbstractVariety` with rational coefficients.
In the classical types the generators are the Chern classes of the successive
tautological quotients and, in type $D$, possibly an Euler class.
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
  @req family in (:A, :B, :C, :D) "No polynomial presentation for this flag variety"
  return _classical_flag(family, n, marked)
end
