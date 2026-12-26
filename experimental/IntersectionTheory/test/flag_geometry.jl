# Check that the exact ranks returned by Oscar can be used as indices and exponents.
@testset "Integer arguments for homogeneous bundles" begin
  X = abstract_flag_variety(:A, ZZ(3), ZZ(2); presentation=:schubert)
  S = homogeneous_bundle(X, ZZ.([1, 0, 0]))
  for k in (Int32(2), big(2), rank(S))
    @test S^k == S^2
    @test exterior_power(S, k) == det(S)
    @test symmetric_power(S, k) == symmetric_power(S, 2)
    @test chern_class(S, k) == top_chern_class(S)
    @test chern_class(X, k) == chern_class(X, 2)
    @test chern_number(X, k, 2) == chern_number(X, [k, k]) == chern_number(X, 2, 2)
    @test chi(k, X) == chi(2, X)
  end
  @test iszero(chern_class(S, ZZ(2)^80))
  @test exterior_power(S, ZZ(2)^80) == 0 * S
  @test exterior_power(-OO(X, 1), ZZ(2)) == OO(X, 2)
  @test_throws ArgumentError chern_number(X, ZZ(2)^80)
  @test dim(abstract_flag_variety(:A, ZZ(3), ZZ.([1, 3]))) == 5
  @test dim(abstract_spinor_variety(ZZ(4))) == 6
end

@testset "Homogeneous bundles" begin
  # The zero locus of Sym^3 S^* parametrizes lines on a cubic surface (EH16).
  X = abstract_flag_variety(:A, 3, 2; presentation=:schubert)
  S = homogeneous_bundle(X, [1, 0, 0])
  @test rank(S) == 2
  @test det(S) == exterior_power(S, 2) == OO(X, 1)
  @test exterior_power(S, 0) == symmetric_power(S, 0) == OO(X)
  @test S^1 == S
  @test S^2 == symmetric_power(S, 2) + exterior_power(S, 2)
  @test S^0 == OO(X)
  @test det(dual(S)) == OO(X, -1)
  @test homogeneous_bundle(X, [1, -1, 0]) == S * OO(X, -1)
  @test homogeneous_bundle(X, fundamental_weight(root_system(X), 1)) == S
  @test euler_characteristic(S) == 4
  @test euler_pairing(S, S) == 1
  @test euler_characteristic(OO(X, -1)) == 0
  @test integral(top_chern_class(symmetric_power(S, 3))) == 27
  @test total_chern_class(S) * total_chern_class(-S) == 1
  @test chern_character(S * dual(S)) == chern_character(S) * chern_character(dual(S))
  @test chern_class(det(S), 1) == polarization(X)
  @test OO(X, polarization(X)) == OO(X, 1)
  @test_throws ArgumentError homogeneous_bundle(X, [-1, 0, 0])
  @test_throws ArgumentError homogeneous_bundle(X, [1])
  @test_throws ArgumentError homogeneous_bundle(
    X, fundamental_weight(root_system(:A, 3), 1)
  )
  @test_throws ArgumentError OO(X, QQ(1, 2) * polarization(X))
  @test_throws ArgumentError S + OO(abstract_flag_variety(:A, 3, 2; presentation=:schubert))
  @test_throws ArgumentError chern_number(X, 2, 1)
  @test_throws ArgumentError chern_number(X, 4, 0)
  @test_throws ArgumentError chern_character(
    tangent_bundle(abstract_spinor_variety(4; base=ZZ))
  )

  # Lagrangian tangent bundle Sym^2 S^* and spinor tangent bundle wedge^2 S^*.
  L = abstract_lagrangian_grassmannian(3; presentation=:schubert)
  @test tangent_bundle(L) == symmetric_power(homogeneous_bundle(L, [1, 0, 0]), 2)
  D = abstract_spinor_variety(5; presentation=:schubert)
  @test tangent_bundle(D) == exterior_power(homogeneous_bundle(D, [1, 0, 0, 0, 0]), 2)
  @test det(homogeneous_bundle(D, [1, 0, 0, 0, 0])) == OO(D, 2)

  for (X, Y) in [
    (abstract_flag_variety(:A, 3, 2; presentation=:schubert), abstract_grassmannian(2, 4)),
    (abstract_flag_variety(:A, 3, [1, 3]; presentation=:schubert), abstract_flag_variety(1, 3, 4)),
    (abstract_flag_variety(:B, 3, 1; presentation=:schubert), abstract_quadric(5)),
    (abstract_lagrangian_grassmannian(2; presentation=:schubert), abstract_quadric(3)),
    (abstract_flag_variety(:D, 4, 1; presentation=:schubert), abstract_quadric(6)),
    (abstract_flag_variety(:G, 2, 1; presentation=:schubert), abstract_quadric(5)),
  ]
    F = tangent_bundle(X)
    c = total_chern_class(F)
    @test rank(F) == dim(X)
    @test c[1] == -canonical_class(X)
    @test chern_class(canonical_bundle(X), 1) == canonical_class(X)
    @test c[dim(X)] == top_chern_class(F) == euler_number(X) * point_class(X)
    @test chern_numbers(X) == chern_numbers(Y)
    for (lambda, n) in chern_numbers(X)
      @test n == chern_number(X, lambda) == integral(prod(c[i] for i in lambda))
    end
    @test integral(todd_class(X)) == chi(0, X) == 1
    @test integral(chern_character(F) * todd_class(X)) == euler_characteristic(F)
  end
  P = abstract_flag_variety(:A, 2, Int[]; presentation=:schubert)
  @test isone(total_chern_class(P))
  @test isone(chern_number(P))
  @test length(chern_numbers(P)) == 1
  E = abstract_flag_variety(:E, 8; base=ZZ)
  @test chern_number(E, 120) == 696729600
  @test integral(top_chern_class(tangent_bundle(E))) == euler_number(E)
  @test chern_number(E, ones(Int, 120)) == ZZ(2)^120 * factorial(ZZ(120))
  @test ambient_dim(projective_embedding(E)) == ZZ(2)^120 - 1
  @test rank(normal_bundle(projective_embedding(E))) == ZZ(2)^120 - 121
  @test chern_number(E, 1, 119) == chern_number(E, 119, 1) > 0
end

# Deep copies keep their parents and copy repeated references only once.
@testset "Deep copies on a flag variety" begin
  for K in (QQ, ZZ)
    X = abstract_flag_variety(:A, 3, 2; base=K, presentation=:schubert)
    F = tangent_bundle(X)
    c = total_chern_class(F)
    G, G2, d, d2 = deepcopy((F, F, c, c))
    @test G === G2 && d === d2
    @test parent(G) === X && parent(d) === chow_ring(X)
    @test G == F && G.weights !== F.weights && G.chern !== F.chern
    @test d == c && d.terms !== c.terms
    @test total_chern_class(G) == c
    @test chern_class(G, 2) == chern_class(F, 2)

    f = projective_embedding(X, 2 * polarization(X))
    g = deepcopy(f)
    @test domain(g) === X
    @test codomain(g) === codomain(f) === codomain(deepcopy(f))
    @test pullback(g, polarization(codomain(f))) == polarization(f)
  end
end

# The pullback morphism must be defined on every rational class, including 1/2.
@testset "Coefficients of the projective pullback" begin
  X = abstract_flag_variety(:A, 1; presentation=:schubert)
  f = projective_embedding(X, 2 * polarization(X))
  p = pullback_morphism(f)
  A = chow_ring(codomain(f))
  @test domain(p) === A && codomain(p) === chow_ring(X)
  @test p(A(1//2)) == chow_ring(X)(1//2)
  @test p(QQ(1, 2) * polarization(codomain(f))) == polarization(X)

  Y = abstract_flag_variety(:A, 1; base=ZZ)
  g = projective_embedding(Y, 2 * polarization(Y))
  @test_throws ArgumentError pullback_morphism(g)
  @test pullback(g, polarization(codomain(g))) == 2 * polarization(Y)
end

@testset "Projective embeddings" begin
  for (X, N) in [
    (abstract_lagrangian_grassmannian(3; presentation=:schubert), 13),
    (abstract_spinor_variety(5; presentation=:schubert), 15),
    (abstract_flag_variety(:G, 2, 2; presentation=:schubert), 13),
    (abstract_flag_variety(:F, 4, 4; presentation=:schubert), 25),
    (abstract_cayley_plane(; presentation=:schubert), 26),
    (abstract_freudenthal_variety(; presentation=:schubert), 55),
    (abstract_flag_variety(:E, 8, 8; presentation=:schubert), 247),
  ]
    f = projective_embedding(X)
    @test ambient_dim(f) == N
    @test rank(normal_bundle(f)) == -dim(f) == N - dim(X)
    @test euler_characteristic(OO(X, 1)) == N + 1
  end
  X = abstract_flag_variety(:A, 3, 2; presentation=:schubert)
  h = polarization(X)
  @test ambient_dim(projective_embedding(X, 2 * h)) == 19
  @test_throws ArgumentError projective_embedding(X, -h)
  @test_throws ArgumentError projective_embedding(X, zero(chow_ring(X)))
  f = projective_embedding(X)
  P = codomain(f)
  H = polarization(P)
  @test pullback(f, H + H^2) == h + h^2
  @test pushforward(f, 1 + h) == 2 * H + 2 * H^2
  @test pushforward_morphism(f)(point_class(X)) == point_class(P)
  @test pullback_morphism(f)(H) == h
  @test pullback(f, OO(P, 2)) == OO(X, 2)
  @test pullback(f, OO(P, 1) + OO(P, 2)) == OO(X, 1) + OO(X, 2)
  @test pushforward(f, OO(X)) == OO(P) - OO(P, -2)
  @test codomain(structure_map(X)) === P
  @test pullback(f, tangent_bundle(P)) + tangent_bundle(f) == tangent_bundle(X)
  @test total_chern_class(normal_bundle(f)) == 1 + 2 * h
end

@testset "Cayley plane and polynomial conversion" begin
  # Iliev–Manivel, IM05, Proposition 7.1.
  X = abstract_cayley_plane(; presentation=:schubert)
  h = polarization(X)
  s, t = basis(X, 4)
  a, b, c = basis(X, 8)
  u, v = (2 * s - t) * h^2, (t - s) * h^2
  N = normal_bundle(structure_map(X))
  expected = [
    15 * h, 102 * h^2, 414 * h^3, 1107 * s + 1113 * t, (2025 * s + 2079 * t) * h,
    5292 * u + 8034 * v, (4698 * u + 7218 * v) * h, 2751 * a + 9786 * b + 7032 * c,
    (963 * a + 3438 * b + 2466 * c) * h, (153 * a + 549 * b + 387 * c) * h^2,
  ]
  @test total_chern_class(N) == 1 + sum(expected)
  @test chern_class(X, 2) == 69 * h^2
  @test integral(chern_class(X, 2) * h^14) == 5382
  @test length(chern_numbers(X)) == 231
  @test base(abstract_cayley_plane(; base=ZZ)) === ZZ
  Y = abstract_cayley_plane()
  H, S, A, p = gens(Y)
  @test integral(H^16) == 78
  @test S^2 * A == p
  @test point_class(Y) == p
  @test dim(codomain(structure_map(Y))) == 26
  @test chern_number(Y, 4, 4, 8) == chern_number(X, 4, 4, 8)
  @test_throws ArgumentError abstract_cayley_plane(; presentation=:other)
  G = abstract_flag_variety(:A, 3, 2; presentation=:schubert)
  @test_throws ArgumentError abstract_variety(G, [polarization(G)])
  @test_throws ArgumentError abstract_variety(
    G, [polarization(G), first(basis(G, 2))]; symbols=[:h, "h"]
  )
  Z = abstract_variety(G, [polarization(G), first(basis(G, 2))])
  @test Z(point_class(G)) == point_class(Z)
  @test Z(tangent_bundle(G)) == tangent_bundle(Z)
  @test chern_class(Z, ZZ(2)) == Z(chern_class(G, 2))
  F = Z(ZZ(2)^80 * OO(G))
  @test rank(F) == ZZ(2)^80
  @test iszero(top_chern_class(F))
  @test Z(polarization(G)^3) == polarization(Z)^3
  @test_throws ArgumentError Z(h)
  R, _ = polynomial_ring(QQ, :t)
  K = fraction_field(R)
  extended = abstract_cayley_plane(; base=K)
  @test base(extended) === K
  @test degree(extended) == 78
  @test euler_number(extended) == 27
  @test parent(chern_number(extended, 16)) === K
  @test parent(chi(4, extended)) === K
  @test all(p -> parent(last(p)) === K, chern_numbers(extended))
end

@testset "Cayley plane exceptional collection" begin
  # Faenzi–Manivel, FM15, main theorem.
  X = abstract_cayley_plane(; presentation=:schubert)
  S = homogeneous_bundle(X, [0, 0, 0, 0, 0, 1])
  S2 = homogeneous_bundle(X, [0, 0, 0, 0, 0, 2])
  @test rank(S) == 10 && rank(S2) == 54
  @test dual(S) == S * OO(X, -1)
  @test dual(S2) == S2 * OO(X, -2)
  @test symmetric_power(S, 2) == S2 + OO(X, 1)
  @test iszero(top_chern_class(S))
  @test euler_characteristic(S) == 27
  @test euler_characteristic(S2) == 351
  A = [dual(S2), dual(S), OO(X)]
  C = A[2:end]
  E = [F * OO(X, i) for i in 0:11 for F in (i < 3 ? A : C)]
  @test length(E) == euler_number(X)
  @test all(euler_pairing(E[i], E[j]) == (i == j) for i in eachindex(E) for j in 1:i)

  # The hyperplane section is F4/P4 (Belmans–Kuznetsov–Smirnov, BKS23).
  Y = abstract_flag_variety(:F, 4, 4)
  T = tangent_bundle(X) - OO(X, 1)
  @test integral(polarization(X) * top_chern_class(T)) == euler_number(Y) == 24
end

@testset "Schubert restrictions and Chern numbers" begin
  IT = Oscar.IntersectionTheory
  for X in (
    abstract_flag_variety(:G, 2; presentation=:schubert),
    abstract_flag_variety(:B, 3, [1, 3]; presentation=:schubert),
    abstract_flag_variety(:C, 3, 2; presentation=:schubert),
    abstract_cayley_plane(; presentation=:schubert),
  )
    # Compare both directions of the subword recurrence, including vanishing entries.
    indices, edges = IT._left_ascents(X, dim(X))
    @test length(indices) == euler_number(X)
    @test issorted(indices; by=length)
    C = Int.(Matrix(cartan_matrix(root_system(X))))
    cache = IT._RestrictionCache()
    for w in indices
      _, heights = IT._fixed_point(C, w)
      @test IT._restriction_column(w, heights, edges, length(indices)) ==
        [IT._restriction!(cache, u, w) for u in indices]
    end
  end

  X = abstract_flag_variety(:A, 2; presentation=:schubert)
  w = fundamental_weight(root_system(X), 1)
  L = homogeneous_bundle(X, w)
  Oscar.reflect!(w, 1)
  @test L == homogeneous_bundle(X, [1, 0])
  @test chern_class(L, 1) == first(basis(X, 1))

  # A high-dimensional mixed number exercises the common denominator and
  # the independent Schubert calculation without enumerating partitions.
  X = abstract_flag_variety(:E, 8, 8; base=ZZ)
  c = total_chern_class(X)
  @test integral(c) == euler_number(X) == 240
  @test chern_number(X, 28, 29) == integral(c[28] * c[29]) > 0
end

@testset "Successive truncations" begin
  X = abstract_lagrangian_grassmannian(3; base=ZZ)
  T = tangent_bundle(X)
  c = total_chern_class(X)
  for k in (2, 1, 4, 3, 5, 6)
    @test chern_class(T, k) == c[k]
  end
  @test total_chern_class(T) == c
  @test all(n == chern_number(X, lambda) for (lambda, n) in chern_numbers(X))
end

# Compare numerical formulas on polynomial flags with integration in the quotient.
@testset "Characteristic numbers of polynomial flags" begin
  for X in (
    abstract_lagrangian_grassmannian(3),
    abstract_flag_variety(:G, 2, 1),
  )
    c = total_chern_class(X)
    for (lambda, n) in chern_numbers(X)
      @test chern_number(X, lambda) == n == integral(prod(i -> c[i], lambda))
      @test chern_number(X, ZZ.(lambda)...) == n
    end
    for p in 0:dim(X)
      @test chi(ZZ(p), X) == euler_characteristic(exterior_power(cotangent_bundle(X), p))
    end
    @test iszero(chi(-1, X))
    @test iszero(chi(ZZ(2)^80, X))
    @test_throws ArgumentError chern_number(X, ZZ(2)^80)
  end
  X = abstract_flag_variety(:E, 7, [1, 2, 3, 4])
  @test chern_number(X, 57) == 120960
  @test chi(1, X) == -4
end

# Compare Weyl dimension and localization formulas with products in the Chow ring.
@testset "Polarized Chern numbers" begin
  for X in (
    abstract_projective_space(4),
    abstract_flag_variety(:A, 3, [1, 3]),
    abstract_lagrangian_grassmannian(3; base=ZZ),
    abstract_flag_variety(:G, 2, 2),
  )
    d = dim(X)
    H = polarization(X)
    c = total_chern_class(X)
    @test polarized_chern_number(X) == degree(X)
    for k in 1:d, lambda in partitions(k)
      n = integral(prod(i -> c[i], lambda) * H^(d - k))
      @test polarized_chern_number(X, lambda) == n
    end
    @test polarized_chern_number(X, ZZ(2)) == integral(c[2] * H^(d - 2))
    @test polarized_chern_number(X, 1, 2) == polarized_chern_number(X, [2, 1])
    @test_throws ArgumentError polarized_chern_number(X, 0)
    @test_throws ArgumentError polarized_chern_number(X, -1, 2)
    @test_throws ArgumentError polarized_chern_number(X, ZZ(2)^80)
  end
  X = abstract_flag_variety(:E, 7, [1, 2, 3, 4])
  # Computed independently as the product of c_2 and H^55 in both presentations.
  @test polarized_chern_number(X, 2) ==
    ZZ("3267040217539126047115570489851152858835218021371320100454400000000")
end

# The rational constructors give polynomial flags with an attached Schubert basis.
@testset "Default flag presentation" begin
  for X in (
    abstract_flag_variety(root_system(:A, 3), [1, 3]),
    abstract_flag_variety(:G, 2),
    abstract_lagrangian_grassmannian(3),
    abstract_spinor_variety(4),
    abstract_cayley_plane(),
    abstract_freudenthal_variety(),
  )
    @test X isa AbstractVariety
    @test schubert_model(X) isa WeylFlagVariety
    @test base(X) === QQ
    @test X(polarization(schubert_model(X))) == polarization(X)
  end
  @test abstract_flag_variety(:A, 2; presentation=:polynomial) isa AbstractVariety
  @test abstract_flag_variety(:A, 2; presentation=:schubert) isa WeylFlagVariety
  @test abstract_flag_variety(:A, 2; base=ZZ) isa WeylFlagVariety
end

# Compare polynomial flags with the Weyl model, including both ends of type D.
@testset "Classical flags in polynomial coordinates" begin
  for (family, n, marked) in (
    (:A, 3, [2]), (:A, 3, [1, 3]), (:B, 3, [1, 3]), (:C, 3, [2, 3]),
    (:D, 4, [1]), (:D, 4, [3]), (:D, 4, [4]), (:D, 4, [1, 3]), (:D, 4, [3, 4]),
  )
    X = abstract_flag_variety(family, n, marked; presentation=:schubert)
    Y = abstract_variety(X)
    @test Y isa AbstractVariety
    @test dim(Y) == dim(X)
    @test degree(Y) == integral(polarization(Y)^dim(Y)) == degree(X)
    @test betti_numbers(Y) == length.(basis(Y)) == betti_numbers(X)
    @test euler_number(Y) == integral(total_chern_class(Y)) == euler_number(X)
    @test integral(point_class(Y)) == 1
    @test integral(canonical_class(Y)^dim(Y)) == integral(canonical_class(X)^dim(X))
    @test pushforward(structure_map(Y), point_class(Y)) == 1
  end
  C = abstract_lagrangian_grassmannian(3)
  S = only(tautological_bundles(C))
  @test tangent_bundle(C) == symmetric_power(dual(S), 2)
  @test dim(projective_bundle(S)) == 8
  D = abstract_spinor_variety(4)
  @test -chern_class(only(tautological_bundles(D)), 1) == 2 * polarization(D)
  G = abstract_flag_variety(:A, 3, 2)
  @test integral(schubert_class(G, [2, 1]) * polarization(G)) == 1
  @test dim(abstract_flag_variety(:C, 3, Int[])) == 0
  perm = [3, 1, 2]
  R = root_system(cartan_matrix(:C, 3)[perm, perm])
  @test degree(abstract_flag_variety(R, 1)) == 16
  @test_throws ArgumentError abstract_flag_variety(:A, 2; presentation=:unknown)
  @test_throws ArgumentError abstract_flag_variety(
    :C, 3, 3; base=ZZ, presentation=:polynomial
  )
end

# Check each shipped presentation against independent computations in the Weyl group.
@testset "Exceptional flags in polynomial coordinates" begin
  for (family, n) in ((:G, 2), (:F, 4), (:E, 6), (:E, 7), (:E, 8))
    R = root_system(family, n)
    for k in 1:(2^n - 1)
      nodes = findall(i -> !iszero(k & (1 << (i - 1))), 1:n)
      X = abstract_flag_variety(R, nodes; presentation=:schubert)
      cells = euler_number(X)
      cells > 4032 &&
        !(family === :E && ((n == 7 && nodes == [4]) || (n == 8 && nodes == [7]))) &&
        continue
      Y = abstract_variety(X)
      @test Y isa AbstractVariety
      @test dim(Y) == dim(X)
      @test schubert_model(Y) === X
      @test isone(lift(chern_class(Y, 0)))
      c = -canonical_class(X)
      @test lift(chern_class(Y, 1)) == sum(
        coeff(c, weyl_group(X)([j])) * lift(s) for (j, s) in zip(nodes, gens(Y))
      )
      # Avoid computing large Groebner bases in the regular test suite.
      cells > 1152 && continue
      @test length.(basis(Y)) == betti_numbers(X)
      @test integral(polarization(Y)^dim(Y)) == degree(X)
      @test integral(total_chern_class(Y)) == euler_number(X)
      @test integral(point_class(Y)) == 1
      @test integral(canonical_class(Y)^dim(Y)) == integral(canonical_class(X)^dim(X))
      parts = [2; ones(Int, dim(X) - 2)]
      @test chern_number(Y, parts) == integral(chern_class(Y, 2) * chern_class(Y, 1)^(dim(Y) - 2))
    end
  end
  X = abstract_freudenthal_variety()
  @test degree(X) == 13110
  @test euler_characteristic(OO(X, 1)) == 56
  Y = abstract_flag_variety(:G, 2, 2)
  @test dim(projective_bundle(tangent_bundle(Y))) == 9
  @test degree(abstract_flag_variety(:E, 8, 8)) == 126937516885200
  X = abstract_flag_variety(:E, 6, [1, 2, 3]; presentation=:schubert)
  Y = abstract_variety(X)
  c = chern_class(Y, 1)
  @test c == Y(chern_class(X, 1))
  @test c == total_chern_class(Y)[1]
  @test degree(Y) == degree(X)
  @test integral(total_chern_class(Y)) == euler_number(X)
  @test integral(polarization(Y)^dim(Y)) == degree(X)
  @test length.(basis(Y)) == betti_numbers(X)
end

# Verify the basic invariants and their restriction to the Levi independently.
@testset "Borel presentations in type E" begin
  IT = Oscar.IntersectionTheory
  for (n, markings) in (
    (6, [[1, 2, 3]]),
    (7, [[3], [4]]),
    (8, [[1], [4], [7], [7, 8], collect(1:8)]),
  )
    R = root_system(:E, n)
    orbit = collect(weyl_orbit(fundamental_weight(R, n == 6 ? 1 : n)))
    degrees = IT._borel_degrees(:E, n)
    # Evaluate at a regular point by taking positive values on all simple roots.
    roots = QQ.(1:n)
    w = inv(change_base_ring(QQ, cartan_matrix(R))) * matrix(QQ, n, 1, roots)
    vals = [sum(t[j] * w[j, 1] for j in 1:n) for t in orbit]
    J = matrix(
      QQ,
      [sum(d * w[j] * a^(d - 1) for (a, w) in zip(vals, orbit)) for d in degrees, j in 1:n]
    )
    @test !iszero(det(J))
    sums = [sum(a -> a^d, vals) for d in degrees]
    for marked in markings
      X = abstract_flag_variety(R, marked; presentation=:schubert)
      Y = abstract_variety(X)
      @test dim(Y) == dim(X)
      @test degree(Y) == degree(X)
      @test euler_number(Y) == euler_number(X)
      @test betti_numbers(Y) == betti_numbers(X)
      @test lift(Y(polarization(X))) == lift(polarization(Y))
      @test lift(Y(-canonical_class(X))) == lift(chern_class(Y, 1))
      @test lift(chern_class(Y, dim(Y))) == euler_number(X) * lift(point_class(Y))
      _, steps = IT._borel_steps(n, marked)
      z = IT._borel_evaluate(steps, marked, roots)
      values = [evaluate(f, z) for f in gens(modulus(chow_ring(Y)))]
      @test values[1:n] == sums
      @test all(iszero, values[(n + 1):end])
      _, t = polynomial_ring(QQ, :t)
      c = prod(
        1 + t * sum(positive_root(R, i)[j] * roots[j] for j in 1:n) for
        i in chow_ring(X).outside
      )
      @test evaluate(lift(chern_class(Y, 5)), z) == coeff(c, 5)
    end
  end
  R = root_system(cartan_matrix(:E, 6)[6:-1:1, 6:-1:1])
  X = abstract_flag_variety(R, [4, 5, 6]; presentation=:schubert)
  Y = abstract_variety(X)
  @test Y(chern_class(X, 3)) == chern_class(Y, 3)
  @test Y(polarization(X)^2) == polarization(Y)^2
  @test integral(point_class(Y)) == 1
end

# The tower may reorder projections, but the divisor coordinates must stay in Dynkin order.
@testset "Projection order for Borel presentations" begin
  IT = Oscar.IntersectionTheory
  R = root_system(:E, 7)
  for subset in combinations(7, 4)
    marked = collect(subset)
    _, steps = IT._borel_steps(7, marked)
    @test sort([s.divisor for s in steps]) == collect(1:4)
    prefix = Int[]
    cells = ZZ(1)
    for s in steps
      cells *= euler_number(s.X)
      @test cells == minimum(
        euler_number(abstract_flag_variety(R, [prefix; j]; presentation=:schubert)) for
        j in setdiff(marked, prefix)
      )
      push!(prefix, marked[s.divisor])
      @test cells == euler_number(abstract_flag_variety(R, prefix; presentation=:schubert))
    end
  end
  R = root_system(cartan_matrix(:E, 7)[7:-1:1, 7:-1:1])
  X = abstract_flag_variety(R, [1, 2, 3, 4]; presentation=:schubert)
  Y = abstract_variety(X)
  for (i, j) in enumerate(4:-1:1)
    @test lift(Y(schubert_class(X, [j]))) == lift(gens(Y)[i])
  end
  @test Y(polarization(X)^2) == polarization(Y)^2
  @test Y(chern_class(X, 3)) == chern_class(Y, 3)
end

# Asking for the basis before any arithmetic must use the same order as the quotient.
@testset "First integral in a Borel presentation" begin
  X = abstract_flag_variety(:E, 6, [2, 5, 6]; presentation=:schubert)
  Y = abstract_variety(X)
  B = chow_ring(Y)
  @test default_ordering(base_ring(B)) == ordering(B)
  @test integral(point_class(Y)) == 1
  @test integral(polarization(Y)^dim(Y)) == degree(X)
  @test length.(basis(Y)) == betti_numbers(X)
end

# Multiplying the relative Chern classes recovers the tangent Chern classes.
@testset "Total Chern class along a Borel tower" begin
  X = abstract_flag_variety(:E, 6, [4, 6]; presentation=:schubert)
  Y = abstract_variety(X)
  c = total_chern_class(Y)
  @test c[3] == Y(chern_class(X, 3))
  @test integral(c) == euler_number(X)
end

# Restricting Schubert indices to the components commutes with relabelling.
@testset "Products of polynomial flags" begin
  R = root_system((:A, 1), (:A, 2))
  C = cartan_matrix(R)
  for (S, marks) in ((R, [1, 2]), (root_system(C[[2, 1, 3], [2, 1, 3]]), [2, 1]))
    X = abstract_flag_variety(S, marks)
    W = weyl_group(X)
    u, v = [schubert_class(X, W([i])) for i in marks]
    @test iszero(u^2) && iszero(v^3)
    @test u * v == schubert_class(X, W(marks))
    @test u * v^2 == point_class(X)
    @test degree(X) == integral(polarization(X)^3) == 3
    @test integral(total_chern_class(X)) == euler_number(X) == 6
  end
end

# Schubert classes on polynomial flags use the original Weyl group and Chow ring.
@testset "Schubert classes on polynomial flags" begin
  for X in (
    abstract_lagrangian_grassmannian(3),
    abstract_cayley_plane(),
  )
    S = schubert_model(X)
    @test root_system(X) === root_system(S)
    @test weyl_group(X) === weyl_group(S)
    classes = schubert_classes(X)
    @test length.(classes) == betti_numbers(X)
    @test only(first(classes)) == one(chow_ring(X))
    @test only(last(classes)) == point_class(X)
    for k in 0:dim(X)
      @test classes[k + 1] == schubert_classes(X, ZZ(k)) == X.(basis(S, k))
    end
    @test_throws ArgumentError schubert_classes(X, -1)
  end
  X = abstract_flag_variety(:A, 3, 2)
  @test schubert_class(X, weyl_group(X)([2])) == schubert_class(X, [1])
  @test schubert_classes(X, Int32(2)) == [schubert_class(X, 2), schubert_class(X, 1, 1)]
  @test_throws ArgumentError schubert_class(X, weyl_group(X)([1]))
  @test_throws ArgumentError schubert_class(X, weyl_group(root_system(:A, 3))([2]))
  @test length.(schubert_classes(abstract_projective_space(2))) == [1, 1, 1]
  @test_throws ArgumentError schubert_classes(abstract_point())
end

# Changing coordinates preserves products, divisor conventions and Chern classes.
@testset "Schubert coordinates on polynomial flags" begin
  for (family, n, nodes) in (
    (:A, 3, [2]), (:A, 3, [1, 3]), (:B, 3, [2, 3]), (:C, 3, [3]), (:D, 4, [1]),
    (:D, 4, [3]), (:D, 4, [4]), (:D, 4, [3, 4]),
    (:G, 2, [1, 2]), (:F, 4, [4]), (:E, 6, [1]),
  )
    X = abstract_flag_variety(family, n, nodes; presentation=:schubert)
    Y = abstract_variety(X)
    @test schubert_model(Y) === X
    @test Y(polarization(X)) == polarization(Y)
    @test Y(canonical_class(X)) == canonical_class(Y)
    @test Y(total_chern_class(X)) == total_chern_class(Y)
    @test Y(tangent_bundle(X)) == tangent_bundle(Y)
    @test Y(point_class(X)) == point_class(Y)
    @test Y(zero(chow_ring(X))) == 0
    Z = abstract_flag_variety(family, n, nodes; presentation=:schubert)
    @test_throws ArgumentError Y(polarization(Z))
    for k in 0:dim(X)
      for a in basis(X, k)
        @test Y(a * polarization(X)) == Y(a) * polarization(Y)
      end
    end
  end
  Y = abstract_flag_variety(:A, 3, 2)
  X = schubert_model(Y)
  F = Y(homogeneous_bundle(X, [1, 0, 0]))
  @test F == dual(first(tautological_bundles(Y)))
  @test integral(top_chern_class(symmetric_power(F, 3))) == 27
  @test_throws ArgumentError schubert_model(abstract_projective_space(1))
  Q = abstract_variety(X, [polarization(X), first(basis(X, 2))])
  @test schubert_model(Q) === X
  Z = abstract_cayley_plane()
  W = schubert_model(Z)
  @test Z(first(basis(W, 8))) == gens(Z)[3]
  P = abstract_flag_variety(:A, 1; presentation=:schubert)
  L = abstract_variety(P)
  V = OO(P, -1) + OO(P, 1)
  @test V != 2 * OO(P)
  @test L(V) == 2 * OO(L)
  @test L(1 + polarization(P)) == 1 + polarization(L)
  R = root_system(cartan_matrix(:E, 8)[8:-1:1, 8:-1:1])
  E = abstract_flag_variety(R, 1; presentation=:schubert)
  B = abstract_variety(E)
  @test B(chern_class(E, 6)) == chern_class(B, 6)
end
