###############################################################################
# The rational Borel presentation
###############################################################################

# The entries of a character are the coefficients of sum exp(lambda*t)
# for the weights lambda in a Weyl orbit. Tensor products are convolutions.
function _borel_tensor(a, b)
  return [sum(a[i + 1] * b[k - i + 1] for i in 0:k) for k in 0:(length(a) - 1)]
end

# Newton's identities, in both directions. The elementary symmetric
# functions start with e_0 = 1, the power sums with p_1.
function _borel_powers(e, d)
  p = typeof(first(e))[]
  for k in 1:d
    v = k < length(e) ? k * e[k + 1] : zero(first(e))
    for j in 1:min(k - 1, length(e) - 1)
      v -= (-1)^(k - j - 1) * p[k - j] * e[j + 1]
    end
    push!(p, (-1)^(k - 1) * v)
  end
  return p
end

function _borel_elementary(p)
  e = [one(first(p))]
  for k in eachindex(p)
    push!(e, inv(QQ(k)) * sum((-1)^(j - 1) * p[j] * e[k - j + 1] for j in 1:k))
  end
  return e
end

# Newton's identities for the exterior powers of the standard representation.
function _borel_exterior(a, r)
  d = length(a) - 1
  wedge = [[one(first(a)); [zero(first(a)) for i in 1:d]]]
  for k in 1:r
    b = zero.(a)
    for i in 1:k
      adams = [QQ(ZZ(i)^j) * a[j + 1] for j in 0:d]
      b += (-1)^(i - 1) * _borel_tensor(wedge[k - i + 1], adams)
    end
    push!(wedge, [inv(QQ(k)) * v for v in b])
  end
  return last(wedge)
end

# The half-spin characters are 2^(n-1) times the sum or difference
# of the products of cosh(x_i*t/2) and sinh(x_i*t/2). Compute a product
# of g(x_i^2*t^2) from the power sums of the squares via log(g).
function _borel_spin(p, pf, n, sign, d)
  A = parent(pf)
  function part(offset)
    m = div(d - offset * n, 2)
    m <= 0 && return [one(A)]
    g = [inv(QQ(factorial(ZZ(2i + offset)))) for i in 0:m]
    q = _borel_powers(g, m)
    return _borel_elementary([q[i] * p[i] for i in 1:m])
  end
  a = part(0)
  b = part(1)
  return [
    QQ(ZZ(2)^(n - 1), ZZ(2)^i) * (
      (iseven(i) ? a[div(i, 2) + 1] : zero(A)) +
      (i >= n && iseven(i - n) ? sign * pf * b[div(i - n, 2) + 1] : zero(A))
    ) for i in 0:d
  ]
end

# For E6 we use the power sums of the 27 weights in the minuscule
# orbit. The second orbit in the table consists of the 72 roots.
function _borel_e6(x, i, d)
  A = parent(first(x))
  data = open(
    CodecZlib.GzipDecompressorStream,
    joinpath(@__DIR__, "..", "data", "e6_moments.json.gz"),
  ) do io
    Oscar.JSON.parse(io)
  end
  p = [zero(A)]
  for k in 2:min(d, 30)
    terms = data[k - 1][i == 2 ? 2 : 1]
    f = zero(A)
    for (a, b, v) in terms
      c = QQ(parse(BigInt, a), parse(BigInt, b))
      f += c * prod(x[j]^Int(v[j]) for j in eachindex(x) if !iszero(v[j]))
    end
    push!(p, f)
  end
  if d > 30
    # Only the minuscule orbits occur among the relative tangent weights.
    @assert i != 2
    p = _borel_powers(_borel_elementary(p[1:27]), d)
  end
  return [
    A(i == 2 ? 72 : 27);
    [QQ(i == 6 ? (-1)^k : 1, factorial(ZZ(k))) * p[k] for k in 1:d]
  ]
end

# The only nontrivial orbits that occur here are minuscule or the roots.
# In type A we use elementary symmetric functions of the standard weights.
# In type D we use those of their squares and the product of the weights.
function _borel_character(family, x, labels, d)
  A = parent(first(x))
  n = length(x)
  i = findfirst(!iszero, labels)
  if family === :A
    p = _borel_powers([one(A); zero(A); x], d)
    a = [A(n + 1); [inv(QQ(factorial(ZZ(k)))) * p[k] for k in 1:d]]
    dual_a = [(-1)^j * a[j + 1] for j in 0:d]
    if sum(labels) == 2
      # The roots are the nonzero weights of End(V).
      c = _borel_tensor(a, dual_a)
      c[1] -= n + 1
      return c
    end
    return 2i <= n + 1 ? _borel_exterior(a, i) : _borel_exterior(dual_a, n + 1 - i)
  elseif family === :D
    p = _borel_powers([one(A); x[1:(end - 1)]; last(x)^2], div(d, 2))
    if i > 2
      return _borel_spin(p, last(x), n, i == n ? 1 : -1, d)
    end
    a = [A(2n); [iseven(k) ? QQ(2, factorial(ZZ(k))) * p[div(k, 2)] : zero(A) for k in 1:d]]
    i == 1 && return a
    c = _borel_exterior(a, 2)
    c[1] -= n
    return c
  end
  @assert family === :E && n == 6 && i in (1, 2, 6)
  return _borel_e6(x, i, d)
end

###############################################################################
# Restriction of invariants along a tower of maximal parabolics
###############################################################################

struct _BorelFactor
  family::Symbol
  nodes::Vector{Int}
  vars::UnitRange{Int}
end

struct _BorelStep
  F::_BorelFactor
  children::Vector{_BorelFactor}
  m::Int
  divisor::Int
  X::WeylFlagVariety{QQFieldElem}
  center::Vector{QQFieldElem}
end

function _borel_degrees(family, n)
  family === :A && return collect(2:(n + 1))
  family === :D && return [2:2:(2n - 2); n]
  n == 6 && return [2, 5, 6, 8, 9, 12]
  n == 7 && return [2, 6, 8, 10, 12, 14, 18]
  return [2, 8, 12, 14, 18, 20, 24, 30]
end

# Removing a vertex gives a fibre with |W_L| / |W_{L'}| Schubert cells.
# Minimize this index by maximizing the order of the new Levi Weyl group,
# the product of its invariant degrees. Break ties in Dynkin diagram order.
function _borel_order(C, marked)
  levi = collect(1:nrows(C))
  remaining = collect(eachindex(marked))
  permutation = Int[]
  while length(remaining) > 1
    i = argmax(remaining) do j
      # Removing vertex 8 of E8 first would require orbit sums for E7.
      # E8/P8 itself has a precomputed presentation.
      length(levi) == 8 && marked[j] == 8 && return 0
      L = filter(!=(marked[j]), levi)
      types = cartan_type(C[L, L]; check=false)
      return prod(prod(_borel_degrees(family, r)) for (family, r) in types)
    end
    push!(permutation, i)
    filter!(!=(i), remaining)
    filter!(!=(marked[i]), levi)
  end
  return append!(permutation, remaining)
end

# Keep the intermediate generators, but index the divisor variables by
# the original markings independently of the order of the projections.
function _borel_steps(n, marked)
  C = cartan_matrix(:E, n)
  degrees = ones(Int, length(marked))
  factors = [_BorelFactor(:E, collect(1:n), 1:0)]
  steps = _BorelStep[]
  for i in _borel_order(C, marked)
    node = marked[i]
    a = findfirst(F -> node in F.nodes, factors)
    F = popat!(factors, a)
    m = findfirst(==(node), F.nodes)
    L = setdiff(1:length(F.nodes), [m])
    children = _BorelFactor[]
    if !isempty(L)
      J = F.nodes[L]
      types, order = Oscar.cartan_type_with_ordering(C[J, J])
      offset = 0
      for (family, r) in types
        nodes = J[order[(offset + 1):(offset + r)]]
        vars = (length(degrees) + 1):(length(degrees) + r)
        push!(children, _BorelFactor(family, nodes, vars))
        append!(degrees, _borel_degrees(family, r))
        offset += r
      end
    end
    append!(factors, children)
    R = root_system(F.family, length(F.nodes))
    X = abstract_flag_variety(R, m; presentation=:schubert)
    # The fundamental weight in the current irreducible component
    # differs from the original one by a linear combination of earlier ones.
    coefs =
      inv(change_base_ring(QQ, C[F.nodes, F.nodes])) *
      change_base_ring(QQ, C[F.nodes, marked])
    push!(steps, _BorelStep(F, children, m, i, X, coefs[m, :]))
  end
  return degrees, steps
end

# Each orbit of the new Levi has one dominant weight. Its component on
# the central line is the projection onto the m-th fundamental weight.
function _borel_restrict(step, weights, x, d)
  F, children, m = step.F, step.children, step.m
  R = root_system(step.X)
  A = parent(first(x))
  h = sum(a * x[j] for (j, a) in enumerate(step.center))
  denom = RootSpaceElem(fundamental_weight(R, m))[m]
  hp = [h^k for k in 0:d]
  result = [zero(A) for _ in 0:d]
  cache = Dict{Tuple{Int,Vector{Int}},typeof(result)}()
  for w in weights
    all(i -> w[i] >= 0, chow_ring(step.X).levi) || continue
    c = RootSpaceElem(w)[m] / denom
    term = [(c^k / factorial(ZZ(k))) * hp[k + 1] for k in 0:d]
    for (j, G) in enumerate(children)
      labels = [Int(w[findfirst(==(i), F.nodes)]) for i in G.nodes]
      all(iszero, labels) && continue
      a = get!(cache, (j, labels)) do
        _borel_character(G.family, x[G.vars], labels, d)
      end
      term = _borel_tensor(term, a)
    end
    result += term
  end
  return result
end

function _borel_invariants(step, x)
  F = step.F
  R = root_system(step.X)
  n = rank(R)
  degrees = _borel_degrees(F.family, n)
  orbit(i) = weyl_orbit(fundamental_weight(R, i))
  char(i, d) = _borel_restrict(step, orbit(i), x, d)
  if F.family === :E
    # The orbits have 27, 56 and 240 elements, respectively. Their
    # power sums in the fundamental degrees have nonzero Jacobian.
    a = char(n == 6 ? 1 : n, maximum(degrees))
    return [QQ(factorial(ZZ(k))) * a[k + 1] for k in degrees]
  elseif F.family === :D
    a = char(1, 2n - 2)
    p = [QQ(factorial(ZZ(2k)), 2) * a[2k + 1] for k in 1:(n - 1)]
    # The first nonzero term in the difference of the two half-spin
    # characters is the product of the n coordinates.
    pf = last(char(n, n)) - last(char(n - 1, n))
    return [_borel_elementary(p)[2:end]; pf]
  end
  a = char(1, n + 1)
  p = [QQ(factorial(ZZ(k))) * a[k + 1] for k in 1:(n + 1)]
  return _borel_elementary(p)[3:end]
end

function _borel_relations(steps, x)
  rels = eltype(x)[]
  for step in steps
    polys = _borel_invariants(step, x)
    if isempty(step.F.vars)
      append!(rels, polys)
    else
      append!(rels, x[step.F.vars] - polys)
    end
  end
  return rels
end

# Evaluate a Levi invariant at the given values of the simple roots.
function _borel_elementary_values(a)
  e = [one(QQ); [zero(QQ) for i in eachindex(a)]]
  for (i, u) in enumerate(a)
    for k in i:-1:1
      e[k + 1] += u * e[k]
    end
  end
  return e
end

function _borel_values(F, roots)
  n = length(F.nodes)
  R = root_system(F.family, n)
  w = inv(change_base_ring(QQ, cartan_matrix(R))) * matrix(QQ, n, 1, roots[F.nodes])
  if F.family === :E
    @assert n == 6
    v = [sum(w[i, 1] * a[i] for i in 1:n) for a in weyl_orbit(fundamental_weight(R, 1))]
    return [sum(t -> t^d, v) for d in _borel_degrees(:E, 6)]
  end
  x = [w[1, 1]]
  for i in 1:(n - 1)
    push!(x, last(x) - roots[F.nodes[i]])
  end
  if F.family === :A
    push!(x, last(x) - roots[F.nodes[end]])
    return _borel_elementary_values(x)[3:end]
  end
  return [_borel_elementary_values(x .^ 2)[2:(end - 1)]; prod(x)]
end

function _borel_evaluate(steps, marked, roots)
  R = root_system(first(steps).X)
  w = inv(change_base_ring(QQ, cartan_matrix(R))) * matrix(QQ, length(roots), 1, roots)
  z = QQFieldElem[w[i, 1] for i in marked]
  for step in steps, G in step.children
    append!(z, _borel_values(G, roots))
  end
  return z
end

# The relative tangent weights are the positive roots outside the Levi.
function _borel_tangent(steps, x, d)
  a = [zero(first(x)) for i in 0:d]
  for step in steps
    R = root_system(step.X)
    roots = (WeightLatticeElem(positive_root(R, i)) for i in chow_ring(step.X).outside)
    a += _borel_restrict(step, roots, x, d)
  end
  return _borel_elementary([QQ(factorial(ZZ(k))) * a[k + 1] for k in 1:d])
end

# Compute the characteristic map on polynomials of degree k by triangular
# elimination of their fixed-point values. Only the indices of length k
# contribute to the ordinary class.
function _borel_rows(X, R, steps, marked, order, k)
  C = Int.(Matrix(cartan_matrix(root_system(X))))
  indices, edges = _left_ascents(X, k)
  n = length(indices)
  points = Vector{QQFieldElem}[]
  columns = Vector{Tuple{Int,ZZRingElem}}[]
  diagonal = ZZRingElem[]
  for (i, w) in enumerate(indices)
    q, h = _fixed_point(C, w)
    push!(points, _borel_evaluate(steps, marked, q[order]))
    column = _restriction_column(w, h, edges, n)
    push!(diagonal, column[i])
    push!(columns, [(j, column[j]) for j in 1:(i - 1) if !iszero(column[j])])
  end
  rows = Tuple{WeylGroupElem,elem_type(chow_ring(X)),elem_type(R)}[]
  target = count(w -> length(w) == k, indices)
  for m in monomial_basis(R, k)
    v = exponent_vector(m, 1)
    x = zero(chow_ring(X))
    a = QQFieldElem[]
    for (i, w) in enumerate(indices)
      b = prod(points[i][j]^v[j] for j in eachindex(v) if !iszero(v[j]))
      for (j, c) in columns[i]
        b -= c * a[j]
      end
      b /= diagonal[i]
      if length(w) < k
        push!(a, b)
      elseif !iszero(b)
        x.terms[w] = b
      end
    end
    z, p = _reduce_schubert(x, rows, R)
    iszero(z) && continue
    w = argmin(word, keys(z.terms))
    t = inv(z.terms[w])
    push!(rows, (w, t * z, t * (m - p)))
    length(rows) == target && break
  end
  return rows
end

function _borel_flag(X, n, marked, order)
  degrees, steps = _borel_steps(n, marked)
  R, x = graded_polynomial_ring(QQ, :u => 1:length(degrees); weights=degrees, cached=false)
  rels = _borel_relations(steps, x)
  # Put each fibre before its base. Decreasing degrees within a block
  # put the marked weight last, so linear terms in the higher degree
  # generators take precedence over its powers.
  blocks = map(steps) do step
    indices = [step.divisor]
    for G in step.children
      append!(indices, G.vars)
    end
    sort!(indices; by=i -> degrees[i], rev=true)
    wdegrevlex(x[indices], degrees[indices])
  end
  # A basis computation can ask for the dimension of the defining ideal
  # before the first product in the quotient. Use the same order for both.
  Oscar.set_default_ordering!(R, prod(reverse(blocks)))
  B, _ = quo(R, ideal(R, rels))
  Y = AbstractVariety(dim(X), B)
  set_polarization(Y, B(sum(x[1:length(marked)])))
  # Each original divisor restricts to the ample generator of the
  # corresponding fibre. Integrating down the tower gives a point.
  pt = prod(inv(QQ(degree(s.X))) * x[s.divisor]^dim(s.X) for s in steps)
  set_point_class(Y, B(pt))
  function tangent(k)
    if isnothing(k)
      factors = (B(sum(_borel_tangent((s,), x, dim(s.X)))) for s in steps)
      # A relative Chern class can have many terms which disappear modulo
      # the relations of the base. Reduce before multiplying the factors.
      isone(length(steps)) && return only(factors)
      return prod(simplify, factors)
    end
    iszero(k) && return one(B)
    k == dim(X) && return B(QQ(euler_number(X)) * pt)
    return B(last(_borel_tangent(steps, x, k)))
  end
  T = AbstractBundle(Y, dim(X), _LazyChernClasses(tangent))
  _set_flag_projection!(Y, T)
  set_attribute!(Y, :alg, true)
  set_attribute!(Y, :schubert_model, X)
  rows = Dict{Int,Vector{Tuple{WeylGroupElem,elem_type(chow_ring(X)),elem_type(R)}}}()
  function convert_class(a)
    @req parent(a) === chow_ring(X) "Expected a class on the original flag"
    y = R(constant_coefficient(a))
    for k in unique(length.(keys(a.terms)))
      iszero(k) && continue
      if k == dim(X)
        y += integral(a) * pt
      elseif k == 1
        for (i, node) in enumerate(marked)
          y += coeff(a, weyl_group(X)([order[node]])) * x[i]
        end
      else
        pivots = get!(rows, k) do
          _borel_rows(X, R, steps, marked, order, k)
        end
        z, p = _reduce_schubert(a[k], pivots, R)
        @assert iszero(z)
        y += p
      end
    end
    return B(y)
  end
  set_attribute!(Y, :schubert_coordinates, convert_class)
  return Y
end
