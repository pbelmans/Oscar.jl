###############################################################################
# Projective embeddings
###############################################################################

@doc raw"""
    FlagEmbedding <: VarietyHom

A projective embedding of a flag variety defined by the complete linear system of an ample line bundle.
The target is constructed when `codomain` is called.
Its dimension is available directly via `ambient_dim`.
"""
struct FlagEmbedding{T} <: VarietyHom
  domain::WeylFlagVariety{T}
  divisor::SchubertChowRingElem{T}
  dimension::ZZRingElem
  target::Base.RefValue{AbstractVariety}
end

function Base.deepcopy_internal(f::FlagEmbedding, dict::IdDict)
  return get!(dict, f) do
    # Keep both parents, even if the projective space is still to be constructed.
    FlagEmbedding(
      domain(f),
      Base.deepcopy_internal(polarization(f), dict),
      Base.deepcopy_internal(ambient_dim(f), dict),
      f.target,
    )
  end
end

@doc raw"""
    ambient_dim(f::FlagEmbedding) -> ZZRingElem

Return the dimension of the ambient projective space of `f` without constructing it.
"""
Oscar.ambient_dim(f::FlagEmbedding) = f.dimension

@doc raw"""
    dim(f::FlagEmbedding)

Return the relative dimension of `f`, i.e. minus the codimension of the image.
"""
dim(f::FlagEmbedding) = dim(domain(f)) - ambient_dim(f)

@doc raw"""
    polarization(f::FlagEmbedding)

Return the pullback of the hyperplane class along `f`.
"""
polarization(f::FlagEmbedding) = f.divisor

@doc raw"""
    codomain(f::FlagEmbedding)

Return the ambient projective space of `f` as an `AbstractVariety` with rational coefficients.
"""
function codomain(f::FlagEmbedding)
  if !isassigned(f.target)
    f.target[] = abstract_projective_space(Int(ambient_dim(f)))
  end
  return f.target[]
end

Base.show(io::IO, f::FlagEmbedding) =
  print(io, "Embedding of ", domain(f), " in P^", ambient_dim(f))

@doc raw"""
    projective_embedding(X::WeylFlagVariety, H=polarization(X)) -> FlagEmbedding

Return the projective embedding of `X` defined by the complete linear system of `H`.
The divisor class `H` must be integral and ample.
By default we use the sum of the Schubert divisors.
The dimension of the ambient projective space is computed using the Weyl dimension formula [Hum72](@cite), Section 24.

The embedding determines pullback and pushforward of classes.
No equations for the image are computed.
The Chow ring of the target has rational coefficients.
If `base(X) == ZZ`, use integral classes on the target for pullback.

# Examples
```jldoctest
julia> X = abstract_spinor_variety(5; presentation=:schubert);

julia> ambient_dim(projective_embedding(X)), ambient_dim(projective_embedding(X, 2*polarization(X)))
(15, 125)
```
"""
function projective_embedding(X::WeylFlagVariety, H::SchubertChowRingElem=polarization(X))
  A = chow_ring(X)
  lambda = _divisor_weight(X, H)
  @req all(i -> lambda[i] > 0, A.marked) "The divisor must be ample"
  target = H == polarization(X) ? X.projective_target : Ref{AbstractVariety}()
  return FlagEmbedding(X, H, _weyl_index(lambda) - 1, target)
end

@doc raw"""
    structure_map(X::WeylFlagVariety)

Return `projective_embedding(X)`, the embedding defined by `polarization(X)`.
"""
structure_map(X::WeylFlagVariety) = projective_embedding(X)

@doc raw"""
    pullback(f::FlagEmbedding, y::MPolyQuoRingElem)

Return the pullback of the Chow class `y` along `f`.
The hyperplane class pulls back to `polarization(f)`.
For an integral Chow ring on the source, the coefficients of `y` must be integral.

# Examples
```jldoctest
julia> X = abstract_flag_variety(:A, 1; presentation=:schubert); H = polarization(X);

julia> f = projective_embedding(X, 2*H); h = polarization(codomain(f));

julia> pullback(f, h) == 2*H && pushforward(f, one(chow_ring(X))) == 2*h
true
```
"""
function pullback(f::FlagEmbedding, y::MPolyQuoRingElem)
  @req parent(y) === chow_ring(codomain(f)) "Expected a class on the projective target"
  X = domain(f)
  p = lift(y)
  result = zero(chow_ring(X))
  for (c, v) in coefficients_and_exponents(p)
    k = only(v)
    if k <= dim(X)
      result += base(X)(c) * polarization(f)^k
    end
  end
  return result
end

@doc raw"""
    pushforward(f::FlagEmbedding, x::SchubertChowRingElem)

Return the pushforward of `x` along `f`.
For $f\colon X\to\mathbb P^N$ and $x$ of codimension $k$ this is $(\int_X xH^{d-k})h^{N-d+k}$,
where $d=\dim X$, $h$ is the hyperplane class and $H=f^\ast h$.
This follows from the projection formula [Ful98](@cite), Section 2.5.
"""
function pushforward(f::FlagEmbedding, x::SchubertChowRingElem)
  X = domain(f)
  @req parent(x) === chow_ring(X) "Expected a class on the source"
  P = codomain(f)
  h = polarization(P)
  result = zero(chow_ring(P))
  for k in unique(length.(keys(x.terms)))
    j = dim(X) - k
    result += integral(x[k] * polarization(f)^j) * h^(dim(P) - j)
  end
  return result
end

@doc raw"""
    pullback_morphism(f::FlagEmbedding)

Return the pullback along $f\colon X\to\mathbb P^N$ as a homomorphism of Chow rings with rational coefficients.

The Chow ring of the ambient projective space has coefficients in `QQ`.
In particular, the pullback of $1/2$ must be half the fundamental class of $X$.
Hence we require `base(X) == QQ`.
For `base(X) == ZZ` one can still use `pullback(f, y)` for individual integral classes $y$.
"""
function pullback_morphism(f::FlagEmbedding)
  @req base(domain(f)) === QQ "The pullback morphism requires rational coefficients on the flag variety"
  return MapFromFunc(chow_ring(codomain(f)), chow_ring(domain(f)), y -> pullback(f, y))
end

@doc raw"""
    pushforward_morphism(f::FlagEmbedding)

Return pushforward along `f` as a map of Chow groups.
"""
pushforward_morphism(f::FlagEmbedding) =
  MapFromFunc(chow_ring(domain(f)), chow_ring(codomain(f)), x -> pushforward(f, x))

@doc raw"""
    normal_bundle(f::FlagEmbedding)

Return the class of the normal bundle of `f` in the ordinary Grothendieck ring of the source.
For $f\colon X\to\mathbb P^N$ this is $(N+1)[\mathcal O_X(H)]-[\mathcal O_X]-[T_X]$,
where $H$ is the pullback of a hyperplane, see [Ful98](@cite), Example 3.2.11.

The result is represented by a `HomogeneousBundle`.
In the Euler sequence the ambient vector space is given the trivial action.
Thus the character need not be that of the natural equivariant normal bundle.
"""
function normal_bundle(f::FlagEmbedding)
  X = domain(f)
  return (ambient_dim(f) + 1) * line_bundle(X, polarization(f)) - OO(X) - tangent_bundle(X)
end

@doc raw"""
    tangent_bundle(f::FlagEmbedding)

Return the relative tangent class of `f`, i.e. the negative of its normal bundle in the Grothendieck ring.
"""
tangent_bundle(f::FlagEmbedding) = -normal_bundle(f)

@doc raw"""
    cotangent_bundle(f::FlagEmbedding)

Return the dual of the relative tangent class of `f`.
"""
cotangent_bundle(f::FlagEmbedding) = dual(tangent_bundle(f))

@doc raw"""
    pullback(f::FlagEmbedding, F::AbstractBundle)

Return a homogeneous representative of the pullback of the class of `F` in the ordinary Grothendieck ring.
The class of `F` must be an integral linear combination of classes of line bundles.
Only the ordinary class of the result is specified by `F`.
"""
function pullback(f::FlagEmbedding, F::AbstractBundle)
  P = codomain(f)
  @req parent(F) === P "Expected a bundle on the projective target"
  X = domain(f)
  L = line_bundle(X, polarization(f))
  F === tangent_bundle(P) && return (dim(P) + 1) * L - OO(X)
  if rank(F) == 1 && total_chern_class(F) == 1 + chern_class(F, 1)
    return OO(X, pullback(f, chern_class(F, 1)))
  end
  d = dim(X)
  c = lift(chern_character(F))
  # The first d+1 moments of the Chern character determine the coefficients
  # of the powers 1, L, ..., L^d after restriction to a d-dimensional variety.
  M = matrix(QQ, [ZZ(i)^j for j in 0:d, i in 0:d])
  moments = matrix(QQ, d + 1, 1, [factorial(ZZ(j)) * coeff(c, [j]) for j in 0:d])
  a = solve(M, moments; side=:right)
  return sum((ZZ(a[i + 1, 1]) * L^i for i in 0:d if !iszero(a[i + 1, 1])); init=0 * L)
end

@doc raw"""
    todd_class(f::FlagEmbedding)

Return the Todd class of the relative tangent class of `f`.
"""
todd_class(f::FlagEmbedding) = todd_class(tangent_bundle(f))

@doc raw"""
    pushforward(f::FlagEmbedding, F::HomogeneousBundle)

Return the class of the direct image of `F` in the rational Grothendieck ring of the target.
We compute its Chern character by the Grothendieck–Riemann–Roch theorem [Ful98](@cite), Theorem 15.2.
The coefficient ring of the source must be `QQ`.
"""
function pushforward(f::FlagEmbedding, F::HomogeneousBundle)
  @req parent(F) === domain(f) "Expected a bundle on the source"
  return AbstractBundle(codomain(f), pushforward(f, chern_character(F) * todd_class(f)))
end

###############################################################################
# Conversion to a polynomial presentation
###############################################################################

# Alongside each Schubert row store a polynomial mapping to that row.
function _reduce_schubert(x, rows, R)
  p = zero(R)
  for (w, y, f) in rows
    a = get(x.terms, w, nothing)
    isnothing(a) && continue
    x -= a * y
    p += a * f
  end
  return x, p
end

# Every monomial of positive degree is a generator times a monomial of
# smaller degree. Thus multiplying each independent row by all generators
# suffices to find the relations, including those above the dimension bound.
function _flag_presentation(X, classes, R, degrees)
  d = dim(X)
  unit = one(chow_ring(X))
  rows = [Tuple{WeylGroupElem,typeof(unit),elem_type(R)}[] for _ in 0:d]
  push!(rows[1], (one(weyl_group(X)), unit, one(R)))
  rels = elem_type(R)[]
  cache = _RestrictionCache()
  multipliers = collect(zip(classes, gens(R), degrees))
  b = betti_numbers(X)
  for k in 0:d
    @req length(rows[k + 1]) == b[k + 1] "The given classes do not generate in codimension $k"
    for (_, x, p) in rows[k + 1], (y, v, l) in multipliers
      if k + l > d
        push!(rels, p * v)
        continue
      end
      target = rows[k + l + 1]
      z, f = _reduce_schubert(_schubert_product(x, y, cache), target, R)
      g = p * v - f
      if iszero(z)
        iszero(g) || push!(rels, g)
      else
        w = argmin(word, keys(z.terms))
        a = inv(z.terms[w])
        push!(target, (w, a * z, a * g))
      end
    end
  end
  coordinates =
    x -> begin
      @req parent(x) === chow_ring(X) "Expected a class on the original flag"
      sum((last(_reduce_schubert(x[k], rows[k + 1], R)) for k in 0:d); init=zero(R))
    end
  return ideal(R, rels), coordinates
end

@doc raw"""
    abstract_variety(X::WeylFlagVariety, classes; symbols, base=QQ)

Return an `AbstractVariety` whose Chow ring is presented using the classes in `classes` as generators.
These must be homogeneous of positive codimension and generate the rational Chow ring of `X`.
One can specify the names of the generators using `symbols` and extend scalars to a field of characteristic zero using `base`.

If `Y` is the resulting variety, `Y(x)` and `Y(F)` give the images of a Schubert class `x`
and a homogeneous bundle `F` on `X` in this presentation.
The computation uses a basis in every codimension.

# Examples
```jldoctest
julia> X = abstract_flag_variety(:A, 3, 2; presentation=:schubert);

julia> Y = abstract_variety(X, [polarization(X), first(basis(X, 2))]; symbols=[:h, :s]);

julia> Y(point_class(X)) == point_class(Y) && degree(Y) == 2
true
```
"""
function abstract_variety(X::WeylFlagVariety,
  classes::AbstractVector{<:SchubertChowRingElem};
  symbols=[Symbol("x", i) for i in eachindex(classes)], base::Ring=QQ)
  @req base_ring(chow_ring(X)) === QQ "Use a rational Schubert model for conversion"
  @req iszero(characteristic(base)) && base isa AbstractAlgebra.Field "Expected a field of characteristic zero"
  @req !isempty(classes) && all(x -> parent(x) === chow_ring(X), classes) "Expected generators on X"
  names = Symbol.(symbols)
  @req length(names) == length(classes) && allunique(names) "Expected one distinct symbol per generator"
  degrees = [degree(Int, x) for x in classes]
  @req all(>(0), degrees) "Expected positive-degree generators"
  R, _ = graded_polynomial_ring(QQ, names; weights=degrees)
  I, coordinates = _flag_presentation(X, classes, R, degrees)
  if base !== QQ
    S, v = graded_polynomial_ring(base, names; weights=degrees)
    extend = hom(R, S, v)
    I = ideal(S, extend.(gens(I)))
    coordinates = Base.ComposedFunction(extend, coordinates)
    R = S
  end
  B, _ = quo(R, I)
  Y = AbstractVariety(dim(X), B)
  set_attribute!(Y, :schubert_model, X)
  set_attribute!(Y, :schubert_coordinates, Base.ComposedFunction(B, coordinates))
  set_polarization(Y, Y(polarization(X)))
  set_point_class(Y, Y(point_class(X)))
  set_tangent_bundle(Y, Y(tangent_bundle(X)))
  set_attribute!(Y, :alg, true)
  set_structure_map(Y, map(Y, abstract_point(; base), [Y(0)]))
  return Y
end

function (Y::AbstractVariety)(a::SchubertChowRingElem)
  convert_class = get_attribute(Y, :schubert_coordinates)
  @req !isnothing(convert_class) "Expected a polynomial presentation of a Weyl flag"
  return convert_class(a)
end

function (Y::AbstractVariety)(F::HomogeneousBundle)
  r = rank(F)
  return AbstractBundle(Y, Oscar.fits(Int, r) ? Int(r) : r, Y(total_chern_class(F)))
end
