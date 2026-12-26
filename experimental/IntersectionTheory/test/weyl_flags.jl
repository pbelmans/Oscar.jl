# A first power has its own coordinates, also for classes which are not divisors.
@testset "Powers of Schubert classes" begin
  for K in (QQ, ZZ)
    X = abstract_lagrangian_grassmannian(3; base=K, presentation=:schubert)
    A = chow_ring(X)
    h = polarization(X)
    s = only(basis(X, 2))
    for x in (zero(A), one(A), h, s, 1 + h + s)
      @test x^1 == x^ZZ(1) == x^Int32(1) == copy(x) == x
      @test parent(x^1) === A
      @test x^1 !== x
    end
    @test h^big(6) == h^ZZ(6) == 16 * point_class(X)
  end
end

# Arithmetic coerces scalars, while dictionary keys distinguish their parents.
@testset "Schubert classes as keys" begin
  for K in (QQ, ZZ)
    X = abstract_flag_variety(:A, 1; base=K, presentation=:schubert)
    A = chow_ring(X)
    B = chow_ring(abstract_flag_variety(root_system(X); base=K, presentation=:schubert))
    for c in (0, 1, big(-3), 2//1, ZZ(4), QQ(5))
      a = A(c)
      @test a == c && c == a
      @test !isequal(a, c) && !isequal(c, a)
      @test !isequal(a, B(c))
      @test length(Set(Any[a, c, B(c), deepcopy(a)])) == 3
    end
    h = polarization(X)
    @test Dict(1 + h => 2)[h + 1] == 2
    @test hash(1 + h) == hash(h + 1)
  end
end

function Oscar.ConformanceTests.generate_element(A::SchubertChowRing)
  X = WeylFlagVariety(A)
  return A(rand(-2:2)) + rand(-2:2) * polarization(X) + rand(-2:2) * point_class(X)
end

# Test arithmetic and grading over both coefficient rings, including nonunits.
@testset "Schubert Chow ring interface" begin
  for K in (QQ, ZZ)
    X = abstract_lagrangian_grassmannian(ZZ(3); base=K, presentation=:schubert)
    A = chow_ring(X)
    h = polarization(X)
    s = only(basis(X, ZZ(2)))
    Oscar.ConformanceTests.test_Ring_interface(A; reps=3)
    @test coefficient_ring(A) === coefficient_ring(h) === K
    @test coefficient_ring_type(A) == coefficient_ring_type(typeof(h)) == typeof(K)
    @test h^2 / 2 == divexact(h^2, ZZ(2)) == s
    @test divexact(h^2, A(2); check=false) == s
    @test divexact(h^2, h) * h == h^2
    @test divexact(h^2 + h^3, h + h^2) * (h + h^2) == h^2 + h^3
    @test divexact((2 + h) * (1 - s), 2 + h) == 1 - s
    @test !first(divides(one(A), h))
    @test !first(divides(h, zero(A)))
    @test first(divides(zero(A), zero(A)))
    @test_throws DivideError divexact(h, 0)
    @test_throws DivideError divexact(zero(A), zero(A))
    @test_throws ArgumentError divexact(
      h, polarization(abstract_lagrangian_grassmannian(3; presentation=:schubert))
    )
    @test is_constant(A(2)) && is_constant(zero(A)) && !is_constant(1 + h)
    @test constant_coefficient(2 + h) == K(2)
    @test is_unit(1 - h) && !is_unit(h)
    @test inv(1 - h) == sum(h^i for i in 0:dim(X))
    @test (1 + h)^(-2) * (1 + h)^2 == 1
    @test is_invertible_with_inverse(1 + h) == (true, inv(1 + h))
    @test !first(is_invertible_with_inverse(h))
    @test is_nilpotent(h + s) && !is_nilpotent(2 + h)
    @test is_zero_divisor_with_annihilator(h) == (true, point_class(X))
    @test !is_zero_divisor(A(2))
    @test is_unit(A(2)) == (K === QQ)
    if K === ZZ
      @test_throws ErrorException divexact(h, 2)
      @test !first(divides(s, h))
    else
      @test h / 2 == QQ(1, 2) * h
      @test divexact(s, h) == h / 2
    end

    x = 1 + h - s
    @test isempty(homogeneous_components(zero(A)))
    @test homogeneous_components(x) == Dict(degree(a) => a for a in (one(A), h, -s))
    @test x[ZZ(2)] == x[degree(s)] == -s
    @test schubert_class(X, ZZ.([2, 3])) == s
    @test schubert_classes(X, Int32(2)) == [s]
    @test dual_basis(X, ZZ(2)) == dual_basis(X, 2)
    @test_throws ArgumentError basis(X, ZZ(2)^80)
  end
end

@testset "Schubert Chow rings of split flags" begin
  @testset "Indexing, parent and coefficients" begin
    R = root_system(:A, 3)
    X = abstract_flag_variety(R, [2]; presentation=:schubert)
    A = chow_ring(X)
    W = weyl_group(R)
    @test root_system(X) === R
    @test weyl_group(X) === W
    @test base(X) === base_ring(A) === QQ
    @test characteristic(A) == 0
    @test elem_type(A) == typeof(point_class(X))
    @test parent_type(elem_type(A)) == typeof(A)
    @test schubert_class(X, Int[]) == one(A)
    @test schubert_class(X, W([2])) == polarization(X)
    @test schubert_class(X, [1, 3, 2]) == schubert_class(X, [3, 1, 2])
    @test_throws ArgumentError schubert_class(X, [1])
    @test_throws ArgumentError schubert_class(X, [2, 1])
    @test_throws ArgumentError schubert_class(X, [2, 2])
    @test_throws ArgumentError schubert_class(X, [4])
    @test_throws ArgumentError schubert_class(X, one(weyl_group(:A, 3)))
    @test_throws ArgumentError abstract_flag_variety(R, [0])
    @test_throws ArgumentError abstract_flag_variety(R, [1, 1])
    @test_throws ArgumentError abstract_flag_variety(R, [4])
    @test_throws ArgumentError abstract_flag_variety(R; base=GF(2))
    @test_throws ArgumentError abstract_flag_variety(root_system([2 -2; -2 2]))
    @test_throws ArgumentError basis(X, 5)
    Y = abstract_flag_variety(R, [2]; presentation=:schubert)
    h = polarization(X)
    @test_throws ArgumentError h + polarization(Y)
    @test_throws ArgumentError h * polarization(Y)
    @test_throws ArgumentError A(polarization(Y))
    @test deepcopy(h) == h
    @test iszero(h - h)
    @test isone(h^0)
    @test h^5 == 0
    @test (1 + h)^3 == 1 + 3 * h + 3 * h^2 + h^3
    @test (1 - h + h^2)[1] == -h
    @test (1 - h + h^2)[0:2] == [one(A), -h, h^2]
    @test is_graded(A) && is_z_graded(A)
    @test is_homogeneous(h^2) && is_homogeneous(zero(A))
    @test !is_homogeneous(h + 1)
    @test degree(Int, h^2) == 2
    @test degree(h^2) == 2 * degree(h)
    @test homogeneous_component(h + h^2, degree(h)) == h
    @test_throws ArgumentError degree(zero(A))
    @test_throws ArgumentError degree(h + 1)
    @test coeff(h^2, W([1, 2])) == 1
    @test integral(1 + h + A(1//2) * h^4) == 1
    @test sprint(show, 1 - h) == "1 - sigma[2]"
    @test sprint(show, zero(A)) == "0"

    P = abstract_flag_variety(R, Int[]; presentation=:schubert)
    @test dim(P) == 0
    @test degree(P) == integral(point_class(P)) == euler_number(P) == 1
    @test iszero(canonical_class(P))
    @test basis(P) == [[one(chow_ring(P))]]
    @test betti_numbers(P) == [1]
    @test intersection_matrix(P) == identity_matrix(QQ, 1)
  end

  @testset "Dynkin types and named flags" begin
    R = root_system(:G, 2)
    @test root_system(abstract_flag_variety(R, 2)) === R
    @test dim(abstract_flag_variety(:G, 2)) == 6
    @test degree(abstract_flag_variety(:G, 2, 1)) == 2
    @test degree(abstract_flag_variety(:G, 2, 2)) == 18
    @test dim(abstract_flag_variety(:D, 4, Int[])) == 0
    @test degree(abstract_flag_variety(:A, 3, [1, 3])) == 20
    @test abstract_flag_variety(1, 3, 4) isa AbstractVariety
    @test_throws ArgumentError abstract_flag_variety(:G, 2, 3)
    @test_throws ArgumentError abstract_lagrangian_grassmannian(1)
    @test_throws ArgumentError abstract_spinor_variety(3)
    @test_throws ArgumentError abstract_freudenthal_variety(; base=GF(2))
    for (X, d, deg, index) in (
      (abstract_lagrangian_grassmannian(3; base=ZZ), 6, 16, 4),
      (abstract_spinor_variety(5; base=ZZ), 10, 12, 8),
      (abstract_freudenthal_variety(; base=ZZ), 27, 13110, 18),
    )
      @test X isa WeylFlagVariety
      @test base(X) === ZZ
      @test dim(X) == d
      @test degree(X) == deg
      @test canonical_class(X) == -index * polarization(X)
    end
    X = abstract_spinor_variety(5; presentation=:schubert)
    @test base(X) === QQ
    @test polarization(X) == schubert_class(X, [5])
    @test degree(X) == degree(abstract_flag_variety(:D, 5, 4))
  end

  @testset "Type A and products" begin
    X = abstract_flag_variety(root_system(:A, 3), [1, 3]; presentation=:schubert)
    F = abstract_flag_variety(1, 3, 4)
    @test dim(X) == dim(F) == 5
    @test degree(X) == degree(F) == 20
    @test betti_numbers(X) == betti_numbers(F)
    x, y = basis(X, 1)
    @test iszero(x^4) && iszero(y^4)
    @test integral(x^2 * y^3) == 1
    @test integral((2 * x - y)^5) == 40
    @test canonical_class(X) == -3 * (x + y)
    Y = abstract_flag_variety(root_system((:A, 1), (:A, 2)), [1, 2]; presentation=:schubert)
    u, v = basis(Y, 1)
    @test iszero(u^2) && iszero(v^3)
    @test u * v^2 == point_class(Y)
    @test degree(Y) == 3
    @test euler_number(Y) == sum(betti_numbers(Y)) == 6
  end

  @testset "Graded dimensions from independent Chow presentations" begin
    # Compare root heights, Schubert classes and the Hilbert function of
    # the polynomial presentation, with its original generator weights.
    for (X, Y) in (
      (abstract_flag_variety(:A, 4, 2; presentation=:schubert), abstract_grassmannian(2, 5)),
      (abstract_flag_variety(:A, 3, [1, 2]; presentation=:schubert), abstract_flag_variety(1, 2, 4)),
      (abstract_flag_variety(:A, 3; presentation=:schubert), abstract_flag_variety(1, 2, 3, 4)),
      (abstract_flag_variety(:D, 4, 1; presentation=:schubert), abstract_quadric(6)),
      (abstract_flag_variety(:E, 6, 1; presentation=:schubert), abstract_cayley_plane()),
    )
      A = chow_ring(Y)
      dims = [hilbert_function(A, k) for k in 0:dim(Y)]
      @test betti_numbers(X) == length.(basis(X)) == betti_numbers(Y) == dims
    end
  end

  @testset "Chevalley and Weyl dimension formulas" begin
    # Dimensions and indices of the Mukai models: Dedieu–Manivel, DM22, introduction.
    # Exceptional adjoint degrees: Matsuo–Veselov, MV17, Table 2.
    # Indices and root orbits: Chaput–Perrin, CP11, (1) and Fact 2.7.
    # E7/P7: count chains in the diagram of CMP08, Section 2.3.2.
    for (family, n, i, d, cells, deg, index) in [
      (:A, 5, 2, 8, 15, 14, 6),
      (:B, 3, 1, 5, 6, 2, 5),
      (:C, 3, 3, 6, 8, 16, 4),
      (:D, 5, 5, 10, 16, 12, 8),
      (:G, 2, 1, 5, 6, 2, 5),
      (:G, 2, 2, 5, 6, 18, 3),
      (:F, 4, 1, 15, 24, 4992, 8),
      (:F, 4, 4, 15, 24, 78, 11),
      (:E, 6, 1, 16, 27, 78, 12),
      (:E, 6, 2, 21, 72, 151164, 11),
      (:E, 7, 1, 33, 126, 141430680, 17),
      (:E, 7, 7, 27, 56, 13110, 18),
      (:E, 8, 8, 57, 240, 126937516885200, 29),
    ]
      X = abstract_flag_variety(root_system(family, n), [i]; base=ZZ)
      h = polarization(X)
      @test dim(X) == d
      @test betti_numbers(X) == length.(basis(X))
      @test euler_number(X) == sum(betti_numbers(X)) == cells
      @test degree(X) == deg
      @test canonical_class(X) == -index * h
      # Force successive Chevalley steps, bypassing the top-power formula.
      @test h^(d - 1) * h == deg * point_class(X)
    end
    X = abstract_flag_variety(root_system(:E, 8); presentation=:schubert)
    @test dim(X) == 120
    @test euler_number(X) == sum(betti_numbers(X)) == 696729600
    @test integral(polarization(X)^120) == factorial(ZZ(120))
    @test length(basis(X, 119)) == 8
  end

  @testset "Height products for all parabolics" begin
    # Each invariant degree d contributes 1 + t + ... + t^(d-1) to the
    # Poincaré polynomial of the full flag variety (Hum90, Section 3.15).
    S, t = polynomial_ring(ZZ, :t)
    degrees = Dict(
      (:G, 2) => [2, 6],
      (:F, 4) => [2, 6, 8, 12],
      (:E, 6) => [2, 5, 6, 8, 9, 12],
      (:E, 7) => [2, 6, 8, 10, 12, 14, 18],
      (:E, 8) => [2, 8, 12, 14, 18, 20, 24, 30],
    )
    for n in 1:8
      degrees[:A, n] = collect(2:(n + 1))
      n >= 2 && (degrees[:B, n] = degrees[:C, n] = collect(2:2:(2n)))
      n >= 4 && (degrees[:D, n] = [2:2:(2n - 2); n])
    end
    full = Dict(
      type => prod(sum(t^i for i in 0:(d - 1)) for d in ds) for (type, ds) in degrees
    )

    # Parabolic factorization is length-additive (Humphreys, §1.10).
    # Check every coefficient of P(G/P) * P(P/B) = P(G/B), even for E8.
    # Count cells independently as |W| / |W_P| using the Levi Cartan matrix.
    # See Chaput–Manivel–Perrin, CMP08, Section 2.2.
    for (family, n) in [
      (:A, 4), (:B, 4), (:C, 4), (:D, 4), (:G, 2), (:F, 4), (:E, 6), (:E, 7), (:E, 8)
    ]
      R = root_system(family, n)
      C = cartan_matrix(R)
      N = order(weyl_group(R))
      for k in 0:n, marked in combinations(n, k)
        X = abstract_flag_variety(R, marked; presentation=:schubert)
        levi = setdiff(1:n, marked)
        L = C[levi, levi]
        m = isempty(levi) ? ZZ(1) : order(weyl_group(L))
        b = betti_numbers(X)
        fiber = prod((full[type] for type in cartan_type(L)); init=one(S))
        @test S(b) * fiber == full[family, n]
        @test sum(b) == euler_number(X) == divexact(N, m)
        @test b == reverse(b) && all(>(0), b)
      end
    end
  end

  @testset "Products beyond divisors" begin
    # Chaput–Manivel–Perrin, CMP07, Section 4.1.
    for n in (4, 5)
      Q = abstract_flag_variety(root_system(:D, n), [1]; presentation=:schubert)
      a, b = basis(Q, n - 1)
      @test polarization(Q)^(n - 1) == a + b
      @test integral(a^2) == integral(b^2) == isodd(n)
      @test integral(a * b) == iseven(n)
    end
    X = abstract_flag_variety(root_system(:C, 3), [3]; base=ZZ)
    h = polarization(X)
    a = only(basis(X, 2))
    @test h^2 == 2 * a
    @test a^2 == 2 * only(basis(X, 4))
    @test a^3 == 2 * point_class(X)
    @test intersection_matrix(basis(X, 3)) == matrix(ZZ, [0 1; 1 0])
    @test intersection_matrix(X) == intersection_matrix(reduce(vcat, basis(X)))

    # Iliev–Manivel, IM05, Section 5.
    Y = abstract_flag_variety(root_system(:E, 6), [1]; presentation=:schubert)
    H = polarization(Y)
    s, t = basis(Y, 4)
    a, b, c = basis(Y, 8)
    @test H^4 == s + t
    @test s^2 == a + b + c
    @test t^2 == a + 2 * b + 2 * c
    @test s * t == 2 * b + c
    @test H^8 == 2 * a + 7 * b + 5 * c
    @test intersection_matrix(basis(Y, 8)) == identity_matrix(QQ, 3)
    @test integral(s^4) == 3
    @test integral(t^4) == 9
    # F4/P4 is a hyperplane section of E6/P1 (BKS23).
    F = abstract_flag_variety(root_system(:F, 4), [4]; presentation=:schubert)
    f, g = basis(F, 4)
    h = polarization(F)
    @test integral(f^2 * h^7) == integral(s^2 * H^8) == 14
    @test integral(f * g * h^7) == integral(s * t * H^8) == 19
    @test integral(g^2 * h^7) == integral(t^2 * H^8) == 26
    Z = abstract_cayley_plane()
    @test degree(Y) == degree(Z)
    @test betti_numbers(Y) == betti_numbers(Z)
  end

  @testset "Bruhat order, duality and associativity" begin
    for X in (
      abstract_flag_variety(root_system(:G, 2); presentation=:schubert),
      abstract_flag_variety(root_system(:B, 3), [1, 3]; presentation=:schubert),
      abstract_flag_variety(root_system(:A, 3), [1, 3]; presentation=:schubert),
      abstract_flag_variety(root_system(:A, 3); presentation=:schubert),
    )
      B = basis(X)
      @test length.(B) == betti_numbers(X)
      @test B == [basis(X, k) for k in 0:dim(X)]
      @test dual_basis(X) == [dual_basis(X, k) for k in 0:dim(X)]
      @test intersection_matrix(X) == intersection_matrix(reduce(vcat, B))
      for k in 0:dim(X)
        @test intersection_matrix(B[k + 1], dual_basis(X, k)) ==
          identity_matrix(QQ, length(B[k + 1]))
      end
      for u in B[3], v in B[3], w in B[2]
        @test (u * v) * w == u * (v * w)
      end
    end
  end
end

@testset "Schubert products from the literature" begin
  @testset "Littlewood–Richardson in a 3 by 3 box" begin
    # Fulton, Young Tableaux (Ful97). The skew shape (3,2,1)/(2,1)
    # admits the lattice words 112 and 121 of content (2,1).
    X = abstract_flag_variety(root_system(:A, 5), [3]; presentation=:schubert)
    G = abstract_grassmannian(3, 6)
    a = schubert_class(X, [2, 4, 3])
    b = schubert_class(G, [2, 1])
    @test a^2 == sum(basis(X, 6)) + first(basis(X, 6))
    @test integral(a^3) == integral(b^3) == 2
    @test integral(a * polarization(X)^6) == integral(b * polarization(G)^6) == 16
  end

  @testset "Quadrics and integral G2 flags" begin
    # Chaput–Manivel–Perrin, CMP07, Section 4.1.
    for n in 2:5
      X = abstract_flag_variety(root_system(:B, n), [1]; base=ZZ)
      h = polarization(X)
      for (k, classes) in enumerate(basis(X))
        @test h^(k - 1) == (k <= n ? 1 : 2) * only(classes)
      end
    end

    # Anderson, And11, Corollary 5.7. The two divisor classes
    # are x1 = omega_1 and x2 = omega_2 - omega_1.
    X = abstract_flag_variety(root_system(:G, 2); base=ZZ)
    x, y = basis(X, 1)
    z = y - x
    a = schubert_class(X, [1, 2, 1])
    @test x^2 + z^2 == x * z
    @test x^3 == 2 * a
    @test iszero(a^2)
    @test x^2 * z * a == point_class(X)
    @test all(iseven(ZZ(integral(x^k * z^(6 - k)))) for k in 0:6)
  end

  @testset "Lagrangian Giambelli" begin
    # Kresch–Tamvakis, KT03, Theorem 1, (3)–(5) at q=0.
    for n in 2:5
      X = abstract_flag_variety(root_system(:C, n), [n]; base=ZZ)
      special(i) = schubert_class(X, (n - i + 1):n)
      for i in 1:n
        rhs = sum(((-1)^(k + 1) * special(i + k) * special(i - k) for k in 1:min(i, n - i));
          init=zero(chow_ring(X)))
        @test special(i)^2 == 2 * rhs
      end
    end
    X = abstract_flag_variety(root_system(:C, 4), [4]; base=ZZ)
    a, b, c, d = [schubert_class(X, i:4) for i in 4:-1:1]
    s21, s31, s32 = a * b - 2 * c, a * c - 2 * d, b * c - 2 * d * a
    @test s21 == schubert_class(X, [4, 3, 4])
    @test s31 == schubert_class(X, [2, 4, 3, 4])
    @test s32 == schubert_class(X, [3, 2, 4, 3, 4])
    @test s32 * a - s31 * b + c * s21 == schubert_class(X, [4, 3, 2, 4, 3, 4])
  end

  @testset "Adjoint and coadjoint presentations" begin
    # Chaput–Perrin, CP11, Propositions 5.2–5.4 at q=0.
    R = root_system(:F, 4)
    X = abstract_flag_variety(R, [1]; presentation=:schubert)
    h = polarization(X)
    s = schubert_class(X, [2, 3, 2, 1])
    a, b = basis(X, 8)
    @test s^2 == 6 * a + 8 * b
    @test schubert_class(X, [4, 3, 2, 1])^2 == a + b
    @test h^8 == 12 * s^2
    @test iszero(3 * h^12 - 18 * h^8 * s + 24 * h^4 * s^2 + 8 * s^3)
    @test (integral(a * h^7), integral(b * h^7)) == (16, 40)

    Y = abstract_flag_variety(R, [4]; presentation=:schubert)
    h = polarization(Y)
    s = schubert_class(Y, [1, 2, 3, 4])
    @test iszero(2 * h^8 - 6 * h^4 * s + 3 * s^2)
    @test 11 * h^12 == 26 * h^8 * s

    Z = abstract_flag_variety(root_system(:E, 6), [2]; presentation=:schubert)
    h = polarization(Z)
    s = schubert_class(Z, [3, 4, 2])
    t = schubert_class(Z, [1, 3, 4, 2])
    @test iszero(h^8 - 6 * h^5 * s + 3 * h^4 * t + 9 * h^2 * s^2 - 12 * h * s * t + 6 * t^2)
    @test iszero(
      h^9 - 4 * h^6 * s + 3 * h^5 * t + 3 * h^3 * s^2 - 6 * h^2 * s * t + 2 * s^3
    )
    @test iszero(
      -97 * h^12 + 442 * h^9 * s - 247 * h^8 * t - 507 * h^6 * s^2 + 624 * h^5 * s * t -
      156 * h^2 * s^2 * t,
    )
  end

  @testset "Freudenthal presentation over ZZ" begin
    # Chaput–Manivel–Perrin, CMP08, Section 2.3.2 and Theorem 2.5.
    X = abstract_flag_variety(root_system(:E, 7), [7]; base=ZZ)
    h = polarization(X)
    s = schubert_class(X, [2, 4, 5, 6, 7])
    t = schubert_class(X, [6, 5, 4, 2, 3, 4, 5, 6, 7])
    @test s^2 == 2 * first(basis(X, 9)) * h
    @test iszero(s^2 - 10 * s * h^5 + 2 * t * h + 4 * h^10)
    @test iszero(2 * s * t - 12 * s * h^9 + 2 * t * h^5 + 5 * h^14)
    @test iszero(t^2 + 922 * s * h^13 - 198 * t * h^9 - 385 * h^18)
    @test integral(t^3) == 2
    # Compare localization on sums with successive Chevalley steps.
    @test h^9 * h^9 == h^18
    @test (h^5 + h^9) * (h^9 - h^5) == h^18 - h^10
  end
end

# Pair complementary degrees, including unequal supports and cancellation.
@testset "Poincaré pairing in Schubert coordinates" begin
  for K in (ZZ, QQ)
    X = abstract_flag_variety(:A, 4; base=K, presentation=:schubert)
    for k in 0:dim(X)
      B = basis(X, k)
      D = dual_basis(X, k)
      x = sum(i * b for (i, b) in enumerate(B))
      y = sum((-1)^i * b for (i, b) in enumerate(D))
      expected = sum((-1)^i * i for i in eachindex(B)) * point_class(X)
      @test x * y == y * x == expected
      @test last(D) * x == x * last(D) == length(B) * point_class(X)
      @test iszero(x * (y * polarization(X)))
    end
    a, b = basis(X, 5)[1:2]
    u, v = dual_basis(X, 5)[1:2]
    @test iszero((a + b) * (u - v))
    @test (1 + a) * (1 + u) == 1 + a + u + point_class(X)
    @test polarization(X)^4 * polarization(X)^6 == degree(X) * point_class(X)
  end
end

# Compare simultaneous restriction with bilinear multiplication, including
# cancellations at a fixed point and coefficients with denominators.
@testset "Products of homogeneous Schubert sums" begin
  IT = Oscar.IntersectionTheory
  for K in (ZZ, QQ)
    for X in (
      abstract_flag_variety(:A, 4; base=K, presentation=:schubert),
      abstract_flag_variety(:B, 3, [1, 3]; base=K, presentation=:schubert),
      abstract_flag_variety(:C, 3; base=K, presentation=:schubert),
      abstract_flag_variety(:G, 2; base=K, presentation=:schubert),
      abstract_cayley_plane(; base=K, presentation=:schubert),
    )
      B = basis(X)
      scale = K === QQ ? QQ(1, 3) : ZZ(1)
      for (p, q) in ((2, 2), (2, 3), (3, 3))
        p + q < dim(X) || continue
        x = sum((-1)^i * scale * b for (i, b) in enumerate(B[p + 1]))
        y = sum((2 * i - 1) * b for (i, b) in enumerate(B[q + 1]))
        expected = IT._sparse_schubert_product(x, y, IT._RestrictionCache())
        @test IT._dense_schubert_product(X, x, y, p, q) == expected
        @test x * y == y * x == expected
      end
    end
    X = abstract_flag_variety(:A, 5; base=K, presentation=:schubert)
    h = polarization(X)
    @test h^3 * h^3 == h^6
    @test h^3 * h^4 == h^7
    @test (h^3 + h^2) * (h^3 - h^2) == h^6 - h^4
  end
end

# Compare the weak-order enumeration with the minimal elements of all cosets.
@testset "Schubert bases by simple reflections" begin
  for (R, marked) in (
    (root_system(:A, 3), [1, 2, 3]),
    (root_system(:B, 3), [1, 3]),
    (root_system(:C, 3), [2]),
    (root_system(:D, 4), [4]),
    (root_system(:G, 2), [1]),
    (root_system(:A, 2), Int[]),
  )
    X = abstract_flag_variety(R, marked; presentation=:schubert)
    W = weyl_group(R)
    levi = gens(W)[setdiff(1:rank(R), marked)]
    indices = [w for w in W if all(s -> length(w * s) > length(w), levi)]
    sort!(indices; by=word)
    B = basis(X)
    @test length.(B) == betti_numbers(X)
    for k in 0:dim(X)
      expected = [schubert_class(X, w) for w in indices if length(w) == k]
      @test basis(X, k) == B[k + 1] == expected
    end
  end
end

@testset "Weyl indices and restrictions" begin
  # Billey's formula in type A2 (Bil99).
  W = weyl_group(:A, 2)
  w = longest_element(W)
  cache = Oscar.IntersectionTheory._RestrictionCache()
  value(u, v) = Oscar.IntersectionTheory._restriction!(cache, u, v)
  @test value(one(W), one(W)) == 1
  @test value(w, one(W)) == 0
  @test value(one(W), w) == 1
  @test value(w, W([1])) == 0
  @test value(W([1]), W([2, 1, 2])) == 2
  @test value(w, w) == 2
  @test value(W([1, 2]), W([1, 2])) == 2
  @test value(W([2, 1]), W([1, 2])) == 0

  # OSCAR uses mutable Weyl elements with UInt8 letters. A caller may
  # change an index after constructing a class without invalidating its key.
  X = abstract_flag_variety(root_system(:A, 3), UInt8[2]; presentation=:schubert)
  W = weyl_group(X)
  v = W([1, 2])
  a = schubert_class(X, v)
  @test a == schubert_class(X, word(v))
  @test a == schubert_class(X, 1:2)
  Oscar.rmul!(v, 2)
  @test coeff(a, W([1, 2])) == 1
  @test a^2 == point_class(X)
  @test_throws ArgumentError coeff(a, v)
  @test_throws ArgumentError coeff(a, w)
  @test_throws ArgumentError schubert_class(X, UInt8[2, 2])
  @test_throws ArgumentError abstract_flag_variety(root_system(X), UInt8[0])
  @test hash(a) == hash(deepcopy(a))
  @test all(iszero, (a - a, a + (-a), 0 * a, a^3))
  @test all(isone, (one(chow_ring(X)), a^0))
  @test integral((QQ(1, 2) * a)^2) == QQ(1, 4)
  @test all(dual_basis(X)[k + 1] == dual_basis(X, k) for k in 0:dim(X))
  @test intersection_matrix(X)^2 == identity_matrix(QQ, 6)

  # Relabeling the simple roots exchanges B2 and C2. The marked node
  # must move with the Cartan matrix, including in the coroot pairing.
  R = root_system(:B, 2)
  C = cartan_matrix(R)
  S = root_system(C[[2, 1], [2, 1]])
  for i in 1:2
    Y = abstract_flag_variety(R, [i])
    Z = abstract_flag_variety(S, [3 - i])
    @test degree(Y) == degree(Z) == (i == 1 ? 2 : 1)
    @test betti_numbers(Y) == betti_numbers(Z)
    @test integral(canonical_class(Y)^3) == integral(canonical_class(Z)^3)
  end
end
