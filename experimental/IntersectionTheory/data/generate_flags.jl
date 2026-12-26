# Regenerate with julia --project=. experimental/IntersectionTheory/data/generate_flags.jl
# The full restriction matrix has one row and column per Schubert class.
# Include all exceptional flags up to the size of the complete F4 flag.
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
  c = zero_matrix(ZZ, n, dim(X) + 1)
  _, t = polynomial_ring(ZZ, :t)
  for (j, w) in enumerate(indices)
    q, heights = IT._fixed_point(C, w)
    r = IT._restriction_column(w, heights, edges, n)
    for i in 1:j
      res[i, j] = r[i]
    end
    s = prod(1 + a * t for a in roots * q)
    push!(scales, divexact(D, leading_coefficient(s)))
    for k in 0:dim(X)
      c[j, k + 1] = coeff(s, k)
    end
  end
  return (; indices, duals, levels, res, c, scales, D)
end

# Pair a homogeneous expression with the dual Schubert classes. The total
# codimension is dim(X), so the equivariant integrals are constant.
function schubert_coordinates(X, data, k, values)
  x = zero(chow_ring(X))
  weighted = [v * a for (v, a) in zip(values, data.scales)]
  for i in data.levels[k + 1]
    row = data.duals[i]
    a = ZZ(0)
    for j in row:length(weighted)
      a = addmul!(a, weighted[j], data.res[row, j])
    end
    if !iszero(a)
      x.terms[data.indices[i]] = QQ(divexact(a, data.D))
    end
  end
  return x
end

# Traverse the monomials by weighted degree, breaking ties by lexicographic
# order starting with the last variable. A dependent monomial is the leading
# term of a relation. Its multiples need not be considered again.
function flag_data(X)
  data = flag_restrictions(X)
  # The rational Borel presentation has at most rank(G) generators.
  R, vars = polynomial_ring(QQ, :x => 1:rank(root_system(X)))
  polys = [[one(R)]]
  generators = Int[]
  degrees = Int[]
  leading = Vector{Int}[]
  relations = elem_type(R)[]
  chern = one(R)
  for k in 1:(2 * dim(X))
    candidates = Set{elem_type(R)}()
    for (j, d) in enumerate(degrees)
      for m in polys[k - d + 1]
        push!(candidates, m * vars[j])
      end
    end
    push!(polys, elem_type(R)[])
    rows = Tuple{WeylGroupElem,elem_type(chow_ring(X)),elem_type(R)}[]
    for v in sort!([exponent_vector(m, 1) for m in candidates]; by=reverse)
      any(u -> all(u .<= v), leading) && continue
      m = monomial(R, v)
      x = zero(chow_ring(X))
      if k <= dim(X)
        values = [ZZ(1) for _ in data.indices]
        for (i, g) in enumerate(generators)
          iszero(v[i]) && continue
          for j in eachindex(values)
            values[j] *= data.res[g, j]^v[i]
          end
        end
        x = schubert_coordinates(X, data, k, values)
      end
      z, p = IT._reduce_schubert(x, rows, R)
      if iszero(z)
        push!(relations, m - p)
        push!(leading, v)
      else
        push!(polys[end], m)
        w = argmin(word, keys(z.terms))
        a = inv(z.terms[w])
        push!(rows, (w, a * z, a * (m - p)))
      end
    end
    k > dim(X) && continue
    # Complete the span of products in this degree by Schubert classes.
    for i in data.levels[k + 1]
      length(rows) == length(data.levels[k + 1]) && break
      w = data.indices[i]
      z, p = IT._reduce_schubert(schubert_class(X, w), rows, R)
      iszero(z) && continue
      push!(generators, i)
      push!(degrees, k)
      m = vars[length(generators)]
      push!(polys[end], m)
      pivot = argmin(word, keys(z.terms))
      a = inv(z.terms[pivot])
      push!(rows, (pivot, a * z, a * (m - p)))
    end
    c = schubert_coordinates(
      X, data, k, [data.c[j, k + 1] for j in eachindex(data.indices)]
    )
    z, p = IT._reduce_schubert(c, rows, R)
    @assert iszero(z)
    chern += p
  end
  words = [Int.(word(data.indices[i])) for i in generators]
  # Keep a minimal homogeneous generating set for the ideal. Coefficients
  # are pairs of decimal strings, so JSON readers never round large integers.
  encode(f) = [
    (string(numerator(a)), string(denominator(a)), v[1:length(words)]) for
    (a, v) in coefficients_and_exponents(f)
  ]
  S, _ = grade(R, [degrees; ones(Int, length(vars) - length(degrees))])
  rels = minimal_generating_set(ideal(S, S.(relations)))
  @assert length(rels) == length(words)
  return (; words, relations=encode.(rels), chern=encode(chern))
end

function generate_flags()
  mkpath(output_dir)
  for (family, n) in ((:G, 2), (:F, 4), (:E, 6), (:E, 7), (:E, 8))
    R = root_system(family, n)
    for k in 1:(2^n - 1)
      nodes = findall(i -> !iszero(k & (1 << (i - 1))), 1:n)
      X = abstract_flag_variety(R, nodes)
      euler_number(X) > 1152 && continue
      name = string(family, n, "_", join(nodes))
      @info "Computing $name" cells = euler_number(X)
      data = flag_data(X)
      path = joinpath(output_dir, name * ".json.gz")
      open(CodecZlib.GzipCompressorStream, path, "w") do io
        println(io, "{")
        println(io, "  \"words\": ", JSON.json(data.words), ",")
        for (field, values) in (("relations", data.relations), ("chern", data.chern))
          println(io, "  \"$field\": [")
          println(io, "    ", join(JSON.json.(values), ",\n    "))
          println(io, field == "chern" ? "  ]" : "  ],")
        end
        println(io, "}")
      end
    end
  end
end

generate_flags()
