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

function _set_flag_projection!(Y, T)
  B = chow_ring(Y)
  # The relative tangent bundle over a point is T itself. Avoid computing
  # its full Chern character in the constructor for AbstractVarietyMap.
  P = abstract_point()
  projection = AbstractVarietyMap(Y, P, hom(chow_ring(P), B, [zero(B)]; check=false))
  projection.T = T
  set_structure_map(Y, projection)
  set_tangent_bundle(Y, T)
  return Y
end

function _exceptional_flag(X, family, n, marked; base=QQ, cayley=false)
  file = string(family, n, "_", join(marked), ".json.gz")
  path = joinpath(@__DIR__, "..", "data", "flag_presentations", file)
  @req isfile(path) "No stored presentation for this flag. Use presentation=:schubert"
  data = open(CodecZlib.GzipDecompressorStream, path) do io
    Oscar.JSON.parse(io)
  end
  words = [Int.(w) for w in data["words"]]
  degrees = length.(words)
  R, x = graded_polynomial_ring(QQ, :s => 1:length(degrees); weights=degrees)
  rels = [_flag_polynomial(R, r) for r in data["relations"]]
  factors = [_flag_polynomial(R, c) for c in data["chern"]]
  if cayley
    # Keep the four generators of abstract_cayley_plane. In the notation
    # of IM05, Section 5, sigma_8 = 2(sigma'_4)^2 - (sigma''_4)^2.
    S, y = graded_polynomial_ring(base, [:H, :s4p, :s8, :p]; weights=[1, 4, 8, 16])
    H, s, a, p = y
    extend = hom(R, S, [H, s])
    rels = extend.(rels)
    push!(rels, a - 2 * s^2 + (H^4 - s)^2, 78 * p - H^16)
    factors = extend.(factors)
    R, x = S, y
  end
  B, _ = quo(R, ideal(R, rels))
  Y = AbstractVariety(dim(X), B)
  H = B(sum(x[i] for i in eachindex(degrees) if degrees[i] == 1))
  set_polarization(Y, H)
  # Multiplying the Chern classes of the Levi summands can require a
  # large Groebner basis. Keep them factored until they are needed.
  function tangent(k)
    isnothing(k) && return prod(B.(factors))
    iszero(k) && return one(B)
    isone(k) && return B(sum(c[1] for c in factors))
    return nothing
  end
  T = AbstractBundle(Y, dim(X), _LazyChernClasses(tangent))
  set_attribute!(Y, :alg, true)
  if cayley
    set_point_class(Y, B(last(x)))
    set_tangent_bundle(Y, T)
    set_structure_map(Y, map(Y, abstract_projective_space(26; base), [H]))
  else
    # Normalize the point using the degree from the Weyl dimension formula.
    set_point_class(Y, B(inv(QQ(degree(X))) * lift(H)^dim(X)))
    _set_flag_projection!(Y, T)
  end
  return _attach_schubert_model!(Y, X) do
    _, order = root_system_type_with_ordering(root_system(X))
    classes = [schubert_class(X, order[w]) for w in words]
    if cayley
      push!(classes, first(basis(X, 8)), point_class(X))
    end
    classes
  end
end

@doc raw"""
    abstract_variety(X::WeylFlagVariety)

Return the flag variety `X` as an `AbstractVariety` with rational coefficients.
In the classical types the generators are the Chern classes of the successive
tautological quotients and, in type $D$, possibly an Euler class.
For the exceptional types we use Schubert classes for the smaller examples
and Borel's presentation otherwise.
In the latter case the first generators are the Schubert divisors,
in the order of the marked vertices of the standard Dynkin diagram.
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
  if isempty(A.marked)
    return _attach_schubert_model!(() -> [zero(A)], abstract_point(), X)
  end
  types, order = root_system_type_with_ordering(root_system(X))
  marked = findall(in(A.marked), order)
  length(types) > 1 && return _product_flag(X, types, order, marked)
  family, n = only(types)
  if family in (:A, :B, :C, :D)
    Y = _classical_flag(family, n, marked)
    return _attach_schubert_model!(Y, X) do
      _tautological_classes(X, Y, family, order)
    end
  end
  if family === :E && euler_number(X) > 1152
    return _borel_flag(X, n, marked, order)
  end
  return _exceptional_flag(X, family, n, marked)
end

# A Schubert variety for a product of root systems is the product of the
# Schubert varieties obtained by restricting a reduced word to each factor.
function _product_flag(X, types, order, marked)
  n = last(first(types))
  Y = abstract_flag_variety(
    root_system(first(types)), filter(<=(n), marked); presentation=:polynomial
  )
  Z = abstract_flag_variety(
    root_system(types[2:end]), [i - n for i in marked if i > n]; presentation=:polynomial
  )
  P = Y * Z
  p, q = get_attribute(P, :projections)
  indices = invperm(order)
  function convert_class(a)
    @req parent(a) === chow_ring(X) "Expected a class on the original flag"
    result = zero(chow_ring(P))
    for (w, c) in a.terms
      letters = indices[word(w)]
      u = weyl_group(Y)(filter(<=(n), letters))
      v = weyl_group(Z)([i - n for i in letters if i > n])
      result += c * pullback(p, schubert_class(Y, u)) * pullback(q, schubert_class(Z, v))
    end
    return result
  end
  set_attribute!(P, :schubert_model, X)
  set_attribute!(P, :schubert_coordinates, convert_class)
  return P
end

###############################################################################
# Change of coordinates from the Schubert basis
###############################################################################

@doc raw"""
    schubert_model(Y::AbstractVariety) -> WeylFlagVariety

Return the flag variety in Schubert coordinates associated to the polynomial
presentation `Y` obtained from a marked Dynkin diagram or by `abstract_variety(X)`.
For a Schubert class `a` or a homogeneous bundle `F` on this flag,
use `Y(a)` or `Y(F)` to work with its image on `Y`.
In the latter case we forget the equivariant structure.

# Examples
```jldoctest
julia> Y = abstract_flag_variety(:A, 3, 2; presentation=:polynomial);

julia> X = schubert_model(Y);

julia> Y(schubert_class(X, [2])) == schubert_class(Y, [1])
true

julia> F = Y(homogeneous_bundle(X, [1, 0, 0]));

julia> F == dual(first(tautological_bundles(Y)))
true
```
"""
function schubert_model(Y::AbstractVariety)
  X = get_attribute(Y, :schubert_model)
  @req !isnothing(X) "Expected a polynomial presentation of a Weyl flag"
  return X
end

@doc raw"""
    root_system(X::AbstractVariety)

Return the root system used to construct the flag variety `X`.
"""
Oscar.root_system(X::AbstractVariety) = root_system(schubert_model(X))

@doc raw"""
    weyl_group(X::AbstractVariety)

Return the Weyl group of `root_system(X)`.
"""
Oscar.weyl_group(X::AbstractVariety) = weyl_group(schubert_model(X))

@doc raw"""
    schubert_class(X::AbstractVariety, w::WeylGroupElem)

Return the Schubert class $\sigma_w$ in `chow_ring(X)`.
Here `X` is a flag variety given by a marked Dynkin diagram and
`w` is the shortest representative of its coset in $W/W_P$.

# Examples
On $\mathrm{LG}(3,6)$ the square of the hyperplane class is twice
the Schubert class of codimension $2$.

```jldoctest
julia> X = abstract_lagrangian_grassmannian(3; presentation=:polynomial);

julia> w = weyl_group(X)([2, 3]);

julia> polarization(X)^2 == 2*schubert_class(X, w)
true
```
"""
schubert_class(X::AbstractVariety, w::WeylGroupElem) = X(schubert_class(schubert_model(X), w))

# The successive quotients have weights epsilon_i in consecutive blocks.
# HomogeneousBundle records the weights of the dual fibre. In type D the
# other maximal component interchanges the two end vertices.
function _tautological_classes(X, Y, family, order)
  R = root_system(X)
  n = length(order)
  if family === :D && order[n - 1] in chow_ring(X).marked &&
    !(order[n] in chow_ring(X).marked)
    order = [order[1:(n - 2)]; order[n]; order[n - 1]]
  end
  weights = [-fundamental_weight(R, first(order))]
  count = family === :A ? n + 1 : n
  for j in 1:(count - 1)
    push!(weights, last(weights) + WeightLatticeElem(simple_root(R, order[j])))
  end
  block(I) = _weight_bundle(X, _WeightMultiset(weights[i] => 1 for i in I))
  classes = elem_type(chow_ring(X))[]
  d = 0
  for S in tautological_bundles(Y)
    # The Grassmannian presentation only uses the subbundle.
    length(classes) == length(gens(Y)) && break
    r = Int(rank(S))
    F = block((d + 1):(d + r))
    append!(classes, total_chern_class(F)[1:r])
    d += r
  end
  if family === :D && d < n
    # The product of the remaining negative epsilon_i descends as the
    # Euler class, although the individual weights need not descend.
    F = block((d + 1):n)
    push!(classes, _schubert_characteristic(F, n - d)[n - d])
  end
  # The presentation over a point may include its zero generator.
  if family !== :A
    push!(classes, zero(chow_ring(X)))
  end
  return classes
end

# Write the standard monomials in the Schubert basis. Keep the echelon
# rows only in the codimensions requested by the caller.
function _flag_rows(X, Y, images, k)
  B = chow_ring(Y)
  rows = Tuple{WeylGroupElem,elem_type(chow_ring(X)),elem_type(B)}[]
  for b in basis(Y, k)
    v = exponent_vector(lift(b), 1)
    x = one(chow_ring(X))
    for j in eachindex(v)
      iszero(v[j]) && continue
      x *= images[j]^v[j]
    end
    z, p = _reduce_schubert(x, rows, B)
    @assert !iszero(z)
    w = argmin(word, keys(z.terms))
    a = inv(z.terms[w])
    push!(rows, (w, a * z, a * (b - p)))
  end
  return rows
end

function _attach_schubert_model!(images, Y, X)
  set_attribute!(Y, :schubert_model, X)
  B = chow_ring(Y)
  cache = Dict{Int,Vector{Tuple{WeylGroupElem,elem_type(chow_ring(X)),elem_type(B)}}}()
  function convert_class(x)
    @req parent(x) === chow_ring(X) "Expected a class on the original flag"
    result = zero(B)
    for k in unique(length.(keys(x.terms)))
      if k == 0
        result += B(constant_coefficient(x))
      elseif k == dim(X)
        result += integral(x) * point_class(Y)
      else
        rows = get!(cache, k) do
          classes = get_attribute!(images, Y, :schubert_generators)
          _flag_rows(X, Y, classes, k)
        end
        z, p = _reduce_schubert(x[k], rows, B)
        @assert iszero(z)
        result += p
      end
    end
    return result
  end
  set_attribute!(Y, :schubert_coordinates, convert_class)
  return Y
end
