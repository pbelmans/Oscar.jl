@testset "Homogeneous bundles" begin
  # The zero locus of Sym^3 S^* parametrizes lines on a cubic surface (EH16).
  X = abstract_flag_variety(:A, 3, 2)
  S = homogeneous_bundle(X, [1, 0, 0])
  @test rank(S) == 2
  @test det(S) == exterior_power(S, 2) == OO(X, 1)
  @test exterior_power(S, 0) == symmetric_power(S, 0) == OO(X)
  @test S^1 == S
  @test S^2 == symmetric_power(S, 2) + exterior_power(S, 2)
  @test S^0 == OO(X)
  @test det(dual(S)) == OO(X, -1)
  @test homogeneous_bundle(X, [1, -1, 0]) == S*OO(X, -1)
  @test homogeneous_bundle(X, fundamental_weight(root_system(X), 1)) == S
  @test euler_characteristic(S) == 4
  @test euler_pairing(S, S) == 1
  @test euler_characteristic(OO(X, -1)) == 0
  @test integral(top_chern_class(symmetric_power(S, 3))) == 27
  @test total_chern_class(S)*total_chern_class(-S) == 1
  @test chern_character(S*dual(S)) == chern_character(S)*chern_character(dual(S))
  @test chern_class(det(S), 1) == polarization(X)
  @test OO(X, polarization(X)) == OO(X, 1)
  @test_throws ArgumentError homogeneous_bundle(X, [-1, 0, 0])
  @test_throws ArgumentError homogeneous_bundle(X, [1])
  @test_throws ArgumentError homogeneous_bundle(
    X, fundamental_weight(root_system(:A, 3), 1)
  )
  @test_throws ArgumentError OO(X, QQ(1, 2)*polarization(X))
  @test_throws ArgumentError S+OO(abstract_flag_variety(:A, 3, 2))
  @test_throws ArgumentError chern_number(X, 2, 1)
  @test_throws ArgumentError chern_number(X, 4, 0)
  @test_throws ArgumentError chern_character(
    tangent_bundle(abstract_spinor_variety(4; base=ZZ))
  )

  # Lagrangian tangent bundle Sym^2 S^* and spinor tangent bundle wedge^2 S^*.
  L = abstract_lagrangian_grassmannian(3)
  @test tangent_bundle(L) == symmetric_power(homogeneous_bundle(L, [1, 0, 0]), 2)
  D = abstract_spinor_variety(5)
  @test tangent_bundle(D) == exterior_power(homogeneous_bundle(D, [1, 0, 0, 0, 0]), 2)
  @test det(homogeneous_bundle(D, [1, 0, 0, 0, 0])) == OO(D, 2)

  for (X, Y) in [
    (abstract_flag_variety(:A, 3, 2), abstract_grassmannian(2, 4)),
    (abstract_flag_variety(:A, 3, [1, 3]), abstract_flag_variety(1, 3, 4)),
    (abstract_flag_variety(:B, 3, 1), abstract_quadric(5)),
    (abstract_lagrangian_grassmannian(2), abstract_quadric(3)),
    (abstract_flag_variety(:D, 4, 1), abstract_quadric(6)),
    (abstract_flag_variety(:G, 2, 1), abstract_quadric(5)),
  ]
    F = tangent_bundle(X)
    c = total_chern_class(F)
    @test rank(F) == dim(X)
    @test c[1] == -canonical_class(X)
    @test chern_class(canonical_bundle(X), 1) == canonical_class(X)
    @test c[dim(X)] == top_chern_class(F) == euler_number(X)*point_class(X)
    @test chern_numbers(X) == chern_numbers(Y)
    for (lambda, n) in chern_numbers(X)
      @test n == chern_number(X, lambda) == integral(prod(c[i] for i in lambda))
    end
    @test integral(todd_class(X)) == chi(0, X) == 1
    @test integral(chern_character(F)*todd_class(X)) == euler_characteristic(F)
  end
  P = abstract_flag_variety(:A, 2, Int[])
  @test isone(total_chern_class(P))
  @test isone(chern_number(P))
  @test length(chern_numbers(P)) == 1
  E = abstract_flag_variety(:E, 8; base=ZZ)
  @test chern_number(E, 120) == 696729600
  @test integral(top_chern_class(tangent_bundle(E))) == euler_number(E)
  @test chern_number(E, ones(Int, 120)) == ZZ(2)^120*factorial(ZZ(120))
  @test chern_number(E, 1, 119) == chern_number(E, 119, 1) > 0
end

@testset "Schubert restrictions and Chern numbers" begin
  IT = Oscar.IntersectionTheory
  for X in (abstract_flag_variety(:G, 2), abstract_flag_variety(:B, 3, [1, 3]),
    abstract_flag_variety(:C, 3, 2))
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

  X = abstract_flag_variety(:A, 2)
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
  @test chern_number(X, 28, 29) == integral(c[28]*c[29]) > 0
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
