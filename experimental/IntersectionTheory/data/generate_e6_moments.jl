# Regenerate with julia --project=. experimental/IntersectionTheory/data/generate_e6_moments.jl
# Express the power sums of the 27 weights and the 72 roots of E6 in
# the basic invariants. The restrictions from E8 use degrees up to 30.
using Oscar
import JSON
import CodecZlib
using Random

function invariant_exponents(degrees, d)
  isempty(degrees) && return iszero(d) ? [Int[]] : Vector{Int}[]
  return [
    [k; v] for k in 0:div(d, first(degrees)) for
    v in invariant_exponents(degrees[2:end], d - k * first(degrees))
  ]
end

function e6_moments()
  R = root_system(:E, 6)
  orbits = [collect(weyl_orbit(fundamental_weight(R, i))) for i in 1:2]
  degrees = [2, 5, 6, 8, 9, 12]
  rng = MersenneTwister(100)
  points = [rand(rng, 1:30, 6) for i in 1:60]
  values = [[sum(ZZ(w[i]) * t[i] for i in 1:6) for w in orb] for t in points, orb in orbits]
  moments = [sum(x -> x^k, values[i, j]) for i in axes(values, 1), j in 1:2, k in 1:30]
  function coordinates(k)
    exps = invariant_exponents(degrees, k)
    if isempty(exps)
      @assert all(iszero, moments[:, :, k])
      return [[], []]
    end
    # The monomials span this graded piece. Full column rank makes
    # evaluation injective, so these exact coordinates are unique.
    M = matrix(
      QQ,
      [
        prod(moments[i, 1, d]^a for (a, d) in zip(v, degrees)) for
        i in eachindex(points), v in exps
      ],
    )
    b = matrix(QQ, moments[:, :, k])
    @assert rank(M) == length(exps)
    A = solve(M, b; side=:right)
    @assert M * A == b
    return [
      [
        (string(numerator(A[i, j])), string(denominator(A[i, j])), v) for
        (i, v) in enumerate(exps) if !iszero(A[i, j])
      ] for j in 1:2
    ]
  end
  data = [coordinates(k) for k in 2:30]
  open(
    CodecZlib.GzipCompressorStream,
    joinpath(@__DIR__, "e6_moments.json.gz"),
    "w",
  ) do io
    JSON.json(io, data)
  end
end

e6_moments()
