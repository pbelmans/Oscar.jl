# Regenerate with julia --project=. experimental/IntersectionTheory/data/generate_flags.jl
# The full restriction matrix has one row and column per Schubert class.
# Supply names such as E7_3 and E8_1 to regenerate individual presentations.
using Oscar
using Oscar.IntersectionTheory
import CodecZlib
import JSON

const IT = Oscar.IntersectionTheory
const output_dir = joinpath(@__DIR__, "flag_presentations")

# Evaluate the restrictions at the cocharacter used by the Weyl code. The
# product of all positive root heights clears the localization denominators.
function flag_restrictions(X)
  R = root_system(X)
  A = chow_ring(X)
  C = Int.(Matrix(cartan_matrix(R)))
  roots = [Int(ZZ(positive_root(R, i)[j])) for i in A.outside, j in 1:rank(R)]
  indices, edges = IT._left_ascents(X, dim(X))
  n = length(indices)
  positions = Dict(w => i for (i, w) in enumerate(indices))
  duals = [positions[IT._dual_index(A, w)] for w in indices]
  levels = [findall(w -> length(w) == k, indices) for k in 0:dim(X)]
  for level in levels
    sort!(level; by=i -> word(indices[i]))
  end
  D = prod(b -> ZZ(height(b)), positive_roots(R))
  scales = ZZRingElem[]
  res = zero_matrix(ZZ, n, n)
  # A Levi reflection preserves the coefficients at the marked nodes.
  # Each block gives a factor of the total Chern class of the tangent
  # bundle. We only need the degrees through the rank of that block.
  blocks = unique([roots[i, A.marked] for i in axes(roots, 1)])
  slices = [findall(i -> roots[i, A.marked] == b, axes(roots, 1)) for b in blocks]
  c = [zero_matrix(ZZ, n, length(I) + 1) for I in slices]
  _, t = polynomial_ring(ZZ, :t)
  for (j, w) in enumerate(indices)
    q, heights = IT._fixed_point(C, w)
    r = IT._restriction_column(w, heights, edges, n)
    for i in 1:j
      res[i, j] = r[i]
    end
    values = roots * q
    push!(scales, divexact(D, prod(ZZ, values)))
    for (l, I) in enumerate(slices)
      s = prod(1 + values[i] * t for i in I)
      for k in 0:length(I)
        c[l][j, k + 1] = coeff(s, k)
      end
    end
  end
  return (; indices, duals, levels, res, c, scales, D)
end

# Pair with the dual Schubert classes. All integrands are of top degree,
# so specializing the roots to their heights leaves the integral unchanged.
function coordinates(data, k, exps, generators)
  level = data.levels[k + 1]
  n = length(data.indices)
  # The last columns give the Chern classes of the blocks of rank at least k.
  components = filter(m -> ncols(m) > k, data.c)
  values = zero_matrix(ZZ, n, length(exps) + length(components))
  for j in 1:n
    for (i, v) in enumerate(exps)
      a = data.scales[j]
      for (t, g) in enumerate(generators)
        iszero(v[t]) || (a *= data.res[g, j]^v[t])
      end
      values[j, i] = a
    end
    for (t, c) in enumerate(components)
      values[j, length(exps) + t] = data.scales[j] * c[j, k + 1]
    end
  end
  rows = data.duals[level]
  cols = minimum(rows):n
  pairing = data.res[rows, cols] * values[cols, :]
  return divexact(pairing, data.D)
end

# Select the new relations in each degree modulo multiples of those of
# lower degree. This avoids computing a full Groebner basis just to remove
# redundant relations. The monomials in the matrices all have degree <= h.
function minimal_relations(R, relations)
  result = elem_type(R)[]
  for k in sort!(unique(degree(Int, f) for f in relations))
    columns = elem_type(R)[
      f * m for f in result for m in Oscar.monomial_basis(R, k - degree(Int, f))
    ]
    old = length(columns)
    append!(columns, filter(f -> degree(Int, f) == k, relations))
    if iszero(old)
      append!(result, columns)
      continue
    end
    rows = Dict{Vector{Int},Int}()
    for f in columns, (_, v) in coefficients_and_exponents(f)
      get!(rows, v, length(rows) + 1)
    end
    A = zero_matrix(QQ, length(rows), length(columns))
    for (j, f) in enumerate(columns), (a, v) in coefficients_and_exponents(f)
      A[rows[v], j] = a
    end
    r, E = rref(A)
    j = 0
    for i in 1:r
      j += 1
      while iszero(E[i, j])
        j += 1
      end
      j > old && push!(result, columns[j])
    end
  end
  return result
end

# Use the same weighted degree reverse lexicographic order as the quotient.
# Reduce one integer matrix in each degree. The first independent columns
# are the standard monomials. Complete these by Schubert classes if needed.
function flag_data(X)
  data = flag_restrictions(X)
  # In Borel's presentation the relations are basic Weyl invariants.
  # Their largest degree is the Coxeter number h. Passing to minimal
  # generators just eliminates generator-relation pairs of the same degree.
  h = 1 + maximum(Int(height(a)) for a in positive_roots(root_system(X)))
  R, vars = polynomial_ring(QQ, :x => 1:rank(root_system(X)))
  polys = [[one(R)]]
  generators = Int[]
  degrees = Int[]
  leading = Vector{Int}[]
  relations = elem_type(R)[]
  chern = [one(R) for c in data.c]
  for k in 1:max(h, maximum(ncols, data.c) - 1)
    candidates = Set{elem_type(R)}()
    for (j, d) in enumerate(degrees)
      for m in polys[k - d + 1]
        push!(candidates, m * vars[j])
      end
    end
    exps = [exponent_vector(m, 1) for m in candidates]
    filter!(v -> !any(u -> all(i -> u[i] <= v[i], eachindex(v)), leading), exps)
    sort!(exps; by=reverse, rev=true)
    push!(polys, elem_type(R)[])
    if k > dim(X)
      append!(relations, [monomial(R, v) for v in exps])
      append!(leading, exps)
      continue
    end
    C = coordinates(data, k, exps, generators)
    level = data.levels[k + 1]
    b = length(level)
    m = length(exps)
    # The identity columns index Schubert classes, in word order.
    mat = hcat(C[:, 1:m], identity_matrix(ZZ, b), C[:, (m + 1):end])
    r, reduced, den = rref(mat)
    @assert r == b
    basis = polys[end]
    for j in 1:(m + b)
      i = length(basis) + 1
      if i <= b && !iszero(reduced[i, j])
        if j <= m
          push!(basis, monomial(R, exps[j]))
        else
          push!(generators, level[j - m])
          push!(degrees, k)
          push!(basis, vars[length(generators)])
        end
      elseif j <= m
        push!(leading, exps[j])
        if k <= h
          p = monomial(R, exps[j])
          for (s, a) in enumerate(basis)
            p -= QQ(reduced[s, j], den) * a
          end
          push!(relations, p)
        end
      end
    end
    j = m + b
    for (t, c) in enumerate(data.c)
      k >= ncols(c) && continue
      j += 1
      for (s, a) in enumerate(basis)
        chern[t] += QQ(reduced[s, j], den) * a
      end
    end
  end
  words = [Int.(word(data.indices[i])) for i in generators]
  # Keep a minimal homogeneous generating set for the ideal. Coefficients
  # are pairs of decimal strings, so JSON readers never round large integers.
  encode(f) = [
    (string(numerator(a)), string(denominator(a)), v[1:length(words)]) for
    (a, v) in coefficients_and_exponents(f)
  ]
  S, y = graded_polynomial_ring(QQ, :s => 1:length(degrees); weights=degrees)
  project = hom(R, S, [y; fill(zero(S), length(vars) - length(y))])
  rels = minimal_relations(S, project.(relations))
  @assert length(rels) == length(words)
  return (; words, relations=encode.(rels), chern=encode.(chern))
end

function generate_flags(names)
  mkpath(output_dir)
  for (family, n) in ((:G, 2), (:F, 4), (:E, 6), (:E, 7), (:E, 8))
    R = root_system(family, n)
    for k in 1:(2^n - 1)
      nodes = findall(i -> !iszero(k & (1 << (i - 1))), 1:n)
      name = string(family, n, "_", join(nodes))
      X = abstract_flag_variety(R, nodes)
      if isempty(names)
        euler_number(X) > 4032 && !(name in ("E7_4", "E8_7")) && continue
      else
        name in names || continue
      end
      @info "Computing $name" cells = euler_number(X)
      data = flag_data(X)
      path = joinpath(output_dir, name * ".json.gz")
      open(CodecZlib.GzipCompressorStream, path, "w") do io
        JSON.json(io, data)
      end
    end
  end
end

generate_flags(ARGS)
