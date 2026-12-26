@testset "Rational isotropic flag bundles" begin
  X = abstract_projective_space(2)
  h = polarization(X)
  V = OO(X, 1) + OO(X, 2)
  E = V + dual(V)
  C = symplectic_bundle(E)
  B = orthogonal_bundle(E + OO(X))
  D = orthogonal_bundle(E; euler_class=top_chern_class(V))
  @test rank(C) == 4 && parent(C) === X
  @test_throws ArgumentError symplectic_bundle(E + OO(X))
  @test_throws ArgumentError symplectic_bundle(V)
  @test_throws ArgumentError orthogonal_bundle(E)
  @test_throws ArgumentError orthogonal_bundle(E; euler_class=h)
  @test_throws ArgumentError orthogonal_bundle(E + OO(X); euler_class=h^2)
  @test_throws ArgumentError flag_bundle(B, 3)
  @test_throws ArgumentError flag_bundle(C, 1, 1)
  @test_throws ArgumentError flag_bundle(C, [2, 1])
  @test_throws ArgumentError flag_bundle(C, Int[])
  @test_throws ArgumentError flag_bundle(C, 2; component=:minus)
  @test_throws ArgumentError flag_bundle(D, 1; component=:minus)

  # Darondeau–Pragacz (arXiv:1510.07852), Theorems 2.1 and 3.1.
  # The degree-five pushforwards are -4c2(E) on LG(2,E) and -2c2(E)
  # on the quadric of isotropic lines in E plus a trivial summand.
  L = flag_bundle(C, 2)
  Ezz = abstract_bundle(X, ZZ(4), total_chern_class(E))
  @test dim(flag_bundle(symplectic_bundle(Ezz), 2)) == dim(L)
  @test dim(flag_bundle(C, ZZ(2))) == dim(flag_bundle(C, ZZ.([2]))) == dim(L)
  @test dim(flag_bundle(C, Int32(1), ZZ(2))) == dim(L) + 1
  for name in (:s, 's', "s")
    Y = flag_bundle(C, 2; symbol=name)
    @test first(symbols(base_ring(chow_ring(Y)))) == Symbol("s[1, 1]")
  end
  p = structure_map(L)
  S = only(tautological_bundles(L))
  @test dim(p) == 3 && dim(L) == 5
  @test tangent_bundle(p) == symmetric_power(dual(S), 2)
  @test total_chern_class(S) * total_chern_class(dual(S)) ==
    pullback(p, total_chern_class(E))
  @test pushforward(p, polarization(L)^5) == 20 * h^2
  Q = flag_bundle(B, 1)
  @test pushforward(structure_map(Q), polarization(Q)^5) == 10 * h^2

  # Edidin–Graham (arXiv:alg-geom/9412007), Euler class and the two components.
  for (component, sign) in ((:plus, 1), (:minus, -1))
    Y = flag_bundle(D, 2; component)
    q = structure_map(Y)
    U = only(tautological_bundles(Y))
    @test top_chern_class(U) == sign * pullback(q, top_chern_class(V))
    @test tangent_bundle(q) == exterior_power(dual(U), 2)
    @test pushforward(q, polarization(q)) == 2
  end

  for (F, dims, fiber_degree, cells) in [
    (C, [2], 2, 4), (C, [1, 2], 24, 8), (B, [1], 2, 4), (B, [2], 8, 4),
    (B, [1, 2], 96, 8), (D, [1], 2, 4), (D, [1, 2], 6, 4),
  ]
    Y = flag_bundle(F, dims)
    p = structure_map(Y)
    H = polarization(Y)
    @test rank.(tautological_bundles(Y)) == diff([0; dims])
    @test rank(tangent_bundle(p)) == dim(p) == dim(Y) - dim(X)
    @test tangent_bundle(Y) == pullback(p, tangent_bundle(X)) + tangent_bundle(p)
    @test pushforward(p, H^dim(p)) == fiber_degree
    @test pushforward(p, H^dim(p) * pullback(p, h)) == fiber_degree * h
    @test pushforward(p, section_class(p)) == 1
    @test pushforward(p, point_class(Y)) == point_class(X)
    @test pushforward(p, top_chern_class(tangent_bundle(p))) == cells
    @test euler_number(Y) == euler_number(X) * cells
    @test sum(betti_numbers(Y)) == cells * 3
  end

  # A symbolic base has no point class. The two monomials of degree two
  # may be ordered differently by the graded and underlying rings.
  Z = abstract_variety(2)
  T = tangent_bundle(Z)
  H = T + dual(T)
  Y = flag_bundle(symplectic_bundle(H), 2)
  q = structure_map(Y)
  @test pushforward(q, polarization(Y)^5) == -4 * chern_class(H, 2)
  @test pushforward(q, pullback(q, chern_class(T, 2)) * section_class(q)) ==
    chern_class(T, 2)

  # Over a point, compare independent presentations with fixed-point integration.
  P = abstract_point()
  for (F, dims, Y) in [
    (symplectic_bundle(6 * OO(P)), [3], abstract_lagrangian_grassmannian(3)),
    (orthogonal_bundle(7 * OO(P)), [1], abstract_flag_variety(:B, 3, 1)),
    (orthogonal_bundle(8 * OO(P); euler_class=0), [1], abstract_flag_variety(:D, 4, 1)),
    (orthogonal_bundle(8 * OO(P); euler_class=0), [4], abstract_spinor_variety(4)),
  ]
    Z = flag_bundle(F, dims)
    @test betti_numbers(Z) == betti_numbers(Y)
    @test chern_numbers(Z) == chern_numbers(Y)
  end
end

@testset "Even orthogonal flags over projective space" begin
  # The residual oriented rank-four quotient on the quadric bundle carries
  # the second middle generator (Edidin–Graham, arXiv:alg-geom/9412007).
  X = abstract_projective_space(3)
  V = 3 * OO(X, 1)
  E = V + dual(V)
  e = top_chern_class(V)
  D = orthogonal_bundle(E; euler_class=e)
  Q = flag_bundle(D, 1)
  p = structure_map(Q)
  H = polarization(p)
  @test pushforward(p, H^4) == 2
  @test pushforward(p, H^6) == -2 * chern_class(E, 2)
  @test betti_numbers(Q) == [1, 2, 4, 5, 5, 4, 2, 1]
  for (component, sign) in ((:plus, 1), (:minus, -1))
    Y = flag_bundle(D, 1, 3; component)
    q = structure_map(Y)
    L, U = tautological_bundles(Y)
    @test top_chern_class(L) * top_chern_class(U) == sign * pullback(q, e)
    @test pushforward(q, top_chern_class(tangent_bundle(q))) == 12
  end
end
