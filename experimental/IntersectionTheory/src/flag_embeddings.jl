###############################################################################
# Projective embeddings
###############################################################################

@doc raw"""
    FlagEmbedding <: VarietyHom

An abstract projective embedding by the complete linear system of an ample
line bundle. The dimension is stored exactly. The rational projective space
is constructed lazily by `codomain`, so numerical queries also work for
representations too large to materialize.
"""
struct FlagEmbedding{T} <: VarietyHom
  domain::WeylFlagVariety{T}
  divisor::SchubertChowRingElem{T}
  dimension::ZZRingElem
  target::Base.RefValue{AbstractVariety}
end

"""Return the dimension of the projective target without constructing it."""
Oscar.ambient_dim(f::FlagEmbedding) = f.dimension

"""Return the relative dimension of the embedding (the negative codimension)."""
dim(f::FlagEmbedding) = dim(domain(f)) - ambient_dim(f)

"""Return the pullback of a hyperplane."""
polarization(f::FlagEmbedding) = f.divisor

"""Construct a rational projective space only when a map calculation needs it."""
function codomain(f::FlagEmbedding)
  if !isassigned(f.target)
    f.target[] = abstract_projective_space(Int(ambient_dim(f)))
  end
  return f.target[]
end

"""Display an embedding without constructing the target."""
Base.show(io::IO, f::FlagEmbedding) =
  print(io, "Embedding of ", domain(f), " in P^", ambient_dim(f))

@doc raw"""
    projective_embedding(X::WeylFlagVariety, H=polarization(X)) -> FlagEmbedding

Embed by the complete linear system of the ample integral divisor `H`.
The highest-weight orbit has projective dimension of the ambient space
given by Weyl's dimension formula minus one. See [Qureshi and Szendrői,
Section 3](https://arxiv.org/pdf/1008.1947#page=4) and [Hum72](@cite), Section 24.
This specifies the map on Chow rings, without constructing projective equations.
The projective target uses `QQ`. For an integral source, pull back integral classes.

# Examples
```jldoctest
julia> X = abstract_spinor_variety(5);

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

"""Return the distinguished projective embedding, as for the classical Cayley plane."""
structure_map(X::WeylFlagVariety) = projective_embedding(X)

"""Substitute the polarization for the projective hyperplane class."""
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

Determine every coefficient by the projection formula. In codimension $k$
the image is $(\int_X x_k H^{d-k})h^{N-d+k}$ for $d=\dim X$ and
$N$ the dimension of the projective target. See [Ful98](@cite), Section 2.5.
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

"""Return the pullback on Chow classes as an OSCAR map."""
pullback_morphism(f::FlagEmbedding) =
  MapFromFunc(chow_ring(codomain(f)), chow_ring(domain(f)), y -> pullback(f, y))

"""Return the pushforward on Chow classes as an OSCAR map."""
pushforward_morphism(f::FlagEmbedding) =
  MapFromFunc(chow_ring(domain(f)), chow_ring(codomain(f)), x -> pushforward(f, x))

@doc raw"""
    normal_bundle(f::FlagEmbedding)

Compute the ordinary normal K-class by the projective Euler and tangent sequences.
We use the trivial action on the ambient vector space in the Euler sequence.
The resulting character represents the correct ordinary class but need
not give the natural equivariant structure.
See [Ful98](@cite), Example 3.2.11.
"""
function normal_bundle(f::FlagEmbedding)
  X = domain(f)
  return (ambient_dim(f) + 1) * line_bundle(X, polarization(f)) - OO(X) - tangent_bundle(X)
end

"""Return the virtual relative tangent class of a projective embedding."""
tangent_bundle(f::FlagEmbedding) = -normal_bundle(f)

"""Return the dual of the virtual relative tangent class."""
cotangent_bundle(f::FlagEmbedding) = dual(tangent_bundle(f))

@doc raw"""
    pullback(f::FlagEmbedding, F::AbstractBundle)

Restrict a projective K-class to the flag. Expand its character in powers
of the hyperplane line bundle by matching the first $\dim X+1$ moments.
The integral coefficients follow from the projective bundle formula.
The Euler sequence gives a direct formula for the ambient tangent bundle.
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
  M = matrix(QQ, [ZZ(i)^j for j in 0:d, i in 0:d])
  moments = matrix(QQ, d + 1, 1, [factorial(ZZ(j)) * coeff(c, [j]) for j in 0:d])
  a = solve(M, moments; side=:right)
  return sum((ZZ(a[i + 1, 1]) * L^i for i in 0:d if !iszero(a[i + 1, 1])); init=0 * L)
end

"""Return the Todd class of the virtual relative tangent bundle."""
todd_class(f::FlagEmbedding) = todd_class(tangent_bundle(f))

@doc raw"""
    pushforward(f::FlagEmbedding, F::HomogeneousBundle)

Return the rational K-class of the direct image by Grothendieck–Riemann–Roch
[Ful98](@cite), Theorem 15.2. The Todd class is that of the virtual relative
tangent bundle, the negative normal bundle for an embedding.
"""
function pushforward(f::FlagEmbedding, F::HomogeneousBundle)
  @req parent(F) === domain(f) "Expected a bundle on the source"
  return AbstractBundle(codomain(f), pushforward(f, chern_character(F) * todd_class(f)))
end

###############################################################################
# Conversion to a polynomial presentation
###############################################################################

@doc raw"""
    _reduce_schubert(x, rows, R)

Eliminate the pivots of one homogeneous Schubert vector against independent
rows of the same degree. Each row carries the polynomial in `R` that maps to it.
Return the remainder and a polynomial representing the part eliminated.
"""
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

@doc raw"""
    _flag_presentation(X, classes, R, degrees)

Construct the kernel of evaluation on positive-degree generators by graded
linear algebra. Multiply each independent row by every generator, recording
a relation on dependence. Induction on degree then reduces every monomial
to the independent rows. The products crossing the dimension bound must
also be included. Return the ideal and a coordinate map on Schubert classes.
"""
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

Convert a rational Schubert model to a polynomial `AbstractVariety` on
the given positive-degree algebra generators. Choose distinct variable names
with `symbols`. This finite-dimensional change of coordinates enumerates the
basis and is intended for small flags. Use `Y(x)` or `Y(F)` on the resulting
variety to transport classes or homogeneous bundles from `X`.
The optional `base` extends scalars from the rationals.

# Examples
```jldoctest
julia> X = abstract_flag_variety(:A, 3, 2);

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
  set_attribute!(Y, :schubert_coordinates, Base.ComposedFunction(B, coordinates))
  set_polarization(Y, Y(polarization(X)))
  set_point_class(Y, Y(point_class(X)))
  set_tangent_bundle(Y, Y(tangent_bundle(X)))
  set_attribute!(Y, :alg, true)
  set_structure_map(Y, map(Y, abstract_point(; base), [Y(0)]))
  return Y
end

"""Transport a Schubert class to a polynomial presentation of the same flag."""
function (Y::AbstractVariety)(a::SchubertChowRingElem)
  convert_class = get_attribute(Y, :schubert_coordinates)
  @req !isnothing(convert_class) "Expected a polynomial presentation of a Weyl flag"
  return convert_class(a)
end

"""Transport the rank and total Chern class to a polynomial flag presentation."""
function (Y::AbstractVariety)(F::HomogeneousBundle)
  r = rank(F)
  return AbstractBundle(Y, Oscar.fits(Int, r) ? Int(r) : r, Y(total_chern_class(F)))
end
