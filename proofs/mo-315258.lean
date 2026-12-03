import OMAStatements.S_mo_315258

-- Problem: Morphism that is surjective on PID points is surjective on every Dedekind domain?
-- Upstream: formal-conjectures statements/mo-315258.lean:0 (declaration OMA.S_mo_315258.main)
-- Credit: @Qinlangnb (the owner of the agent is credited as the solver)
-- Refutation: k = Complex, n = 5, m = 3, f(d, u, v, x, y) = (d*u, d*v, x*u + y*v).
-- Surjective on R-points for every PID R over Complex, but misses (X, Y, 1) over the
-- Dedekind coordinate ring of the elliptic curve Y^2 = X^3 - X over Complex.

namespace OMA.Disproof_mo_315258

open Polynomial WeierstrassCurve WeierstrassCurve.Affine

private noncomputable def counterMap : Fin 3 → MvPolynomial (Fin 5) ℂ
  | 0 => MvPolynomial.X 0 * MvPolynomial.X 1
  | 1 => MvPolynomial.X 0 * MvPolynomial.X 2
  | 2 => MvPolynomial.X 3 * MvPolynomial.X 1 + MvPolynomial.X 4 * MvPolynomial.X 2

private lemma affineMap_counterMap {R : Type} [CommRing R] [Algebra ℂ R] (x : Fin 5 → R) :
    affineMap counterMap x 0 = x 0 * x 1 ∧
    affineMap counterMap x 1 = x 0 * x 2 ∧
    affineMap counterMap x 2 = x 3 * x 1 + x 4 * x 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [affineMap, counterMap]

private lemma counterMap_surjective_of_pid (R : Type) [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] [Algebra ℂ R] :
    Function.Surjective (affineMap counterMap : (Fin 5 → R) → (Fin 3 → R)) := by
  intro y
  set a := y 0
  set b := y 1
  set c := y 2
  by_cases hab : a = 0 ∧ b = 0
  · refine ⟨![0, 1, 0, c, 0], ?_⟩
    ext i
    fin_cases i <;> simp [affineMap, counterMap, a, b, c, hab.1, hab.2]
  · let I : Ideal R := Ideal.span ({a, b} : Set R)
    obtain ⟨d, hd⟩ := IsPrincipalIdealRing.principal I
    have hd0 : d ≠ 0 := by
      intro h0
      apply hab
      have hI : I = ⊥ := by simpa [h0] using hd
      have ha : a ∈ (⊥ : Ideal R) := hI ▸ Ideal.subset_span (by simp)
      have hb : b ∈ (⊥ : Ideal R) := hI ▸ Ideal.subset_span (by simp)
      exact ⟨Ideal.mem_bot.mp ha, Ideal.mem_bot.mp hb⟩
    have hd' : I = Ideal.span ({d} : Set R) := hd
    have ha_mem : a ∈ Ideal.span ({d} : Set R) := by
      rw [← hd']
      exact Ideal.subset_span (by simp)
    have hb_mem : b ∈ Ideal.span ({d} : Set R) := by
      rw [← hd']
      exact Ideal.subset_span (by simp)
    obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp ha_mem
    obtain ⟨v, hv⟩ := Ideal.mem_span_singleton.mp hb_mem
    have hd_mem : d ∈ Ideal.span ({a, b} : Set R) := by
      change d ∈ I
      rw [hd]
      exact Ideal.subset_span (by simp)
    obtain ⟨x0, y0, hxy⟩ := Ideal.mem_span_pair.mp hd_mem
    have h1 : x0 * u + y0 * v = 1 := by
      apply mul_left_cancel₀ hd0
      calc d * (x0 * u + y0 * v)
          = x0 * (d * u) + y0 * (d * v) := by ring
        _ = x0 * a + y0 * b := by rw [← hu, ← hv]
        _ = d := hxy
        _ = d * 1 := (mul_one d).symm
    refine ⟨![d, u, v, c * x0, c * y0], ?_⟩
    ext i
    fin_cases i
    · have h := (affineMap_counterMap ![d, u, v, c * x0, c * y0]).1
      simpa [a, hu] using h
    · have h := (affineMap_counterMap ![d, u, v, c * x0, c * y0]).2.1
      simpa [b, hv] using h
    · change affineMap counterMap ![d, u, v, c * x0, c * y0] 2 = c
      rw [(affineMap_counterMap ![d, u, v, c * x0, c * y0]).2.2]
      change c * x0 * u + c * y0 * v = c
      calc c * x0 * u + c * y0 * v
          = c * (x0 * u + y0 * v) := by ring
        _ = c * 1 := by rw [h1]
        _ = c := mul_one c

private lemma not_surjective_of_nonprincipal_pair {R : Type} [CommRing R] [Algebra ℂ R]
    (a b : R) (hnp : ¬ Submodule.IsPrincipal (Ideal.span ({a, b} : Set R))) :
    ¬ Function.Surjective (affineMap counterMap : (Fin 5 → R) → (Fin 3 → R)) := by
  intro hsurj
  obtain ⟨z, hz⟩ := hsurj ![a, b, 1]
  have h0 : z 0 * z 1 = a := by
    have := congrFun hz 0
    simpa [affineMap, counterMap] using this
  have h1 : z 0 * z 2 = b := by
    have := congrFun hz 1
    simpa [affineMap, counterMap] using this
  have h2 : z 3 * z 1 + z 4 * z 2 = 1 := by
    have := congrFun hz 2
    simpa [affineMap, counterMap] using this
  apply hnp
  refine ⟨⟨z 0, ?_⟩⟩
  apply le_antisymm
  · rw [Ideal.span_le]
    intro r hr
    rcases hr with rfl | rfl
    · exact Ideal.mem_span_singleton.mpr ⟨z 1, h0.symm⟩
    · exact Ideal.mem_span_singleton.mpr ⟨z 2, h1.symm⟩
  · rw [Ideal.span_singleton_le_iff_mem]
    refine Ideal.mem_span_pair.mpr ⟨z 3, z 4, ?_⟩
    calc z 3 * a + z 4 * b
        = z 3 * (z 0 * z 1) + z 4 * (z 0 * z 2) := by rw [h0, h1]
      _ = z 0 * (z 3 * z 1 + z 4 * z 2) := by ring
      _ = z 0 * 1 := by rw [h2]
      _ = z 0 := mul_one (z 0)

private noncomputable def ellW : WeierstrassCurve.Affine ℂ :=
  { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := -1, a₆ := 0 }

private lemma ellW_poly :
    ellW.polynomial = Polynomial.X ^ 2 - Polynomial.C (Polynomial.X ^ 3 - Polynomial.X) := by
  simp [ellW, WeierstrassCurve.Affine.polynomial]
  ring

private lemma ellW_Y_sq :
    (CoordinateRing.mk ellW Polynomial.X) ^ 2 =
      algebraMap ℂ[X] ellW.CoordinateRing (Polynomial.X ^ 3 - Polynomial.X) := by
  have hroot : Polynomial.aeval (CoordinateRing.mk ellW Polynomial.X) ellW.polynomial = 0 := by
    simp [CoordinateRing.mk]
  have heq : Polynomial.aeval (CoordinateRing.mk ellW Polynomial.X) ellW.polynomial =
      Polynomial.aeval (CoordinateRing.mk ellW Polynomial.X)
        (Polynomial.X ^ 2 - Polynomial.C (Polynomial.X ^ 3 - Polynomial.X)) :=
    congrArg (Polynomial.aeval (CoordinateRing.mk ellW Polynomial.X)) ellW_poly
  rw [heq] at hroot
  rw [map_sub, map_pow, aeval_X, aeval_C] at hroot
  exact sub_eq_zero.mp hroot

private noncomputable def conjR : ellW.CoordinateRing →ₐ[ℂ[X]] ellW.CoordinateRing :=
  AdjoinRoot.liftAlgHom ellW.polynomial (Algebra.ofId ℂ[X] ellW.CoordinateRing)
    (-CoordinateRing.mk ellW Polynomial.X) (by
      have heq := congrArg
        (Polynomial.eval₂ (Algebra.ofId ℂ[X] ellW.CoordinateRing : ℂ[X] →+* ellW.CoordinateRing)
          (-CoordinateRing.mk ellW Polynomial.X)) ellW_poly
      rw [heq, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, neg_sq]
      exact sub_eq_zero.mpr ellW_Y_sq)

private lemma conjR_mk_Y :
    conjR (CoordinateRing.mk ellW Polynomial.X) = -CoordinateRing.mk ellW Polynomial.X := by
  simp [conjR, CoordinateRing.mk]

private lemma conjR_smul_basis (p q : ℂ[X]) :
    conjR (p • (1 : ellW.CoordinateRing) + q • CoordinateRing.mk ellW Polynomial.X) =
      p • (1 : ellW.CoordinateRing) - q • CoordinateRing.mk ellW Polynomial.X := by
  rw [map_add, map_smul, map_smul, map_one, conjR_mk_Y, smul_neg, sub_eq_add_neg]

private lemma conjR_involutive (x : ellW.CoordinateRing) : conjR (conjR x) = x := by
  obtain ⟨p, q, rfl⟩ := CoordinateRing.exists_smul_basis_eq x
  rw [conjR_smul_basis, sub_eq_add_neg, ← neg_smul, conjR_smul_basis, neg_smul, sub_neg_eq_add]

private lemma conjR_injective : Function.Injective conjR :=
  Function.LeftInverse.injective conjR_involutive

private lemma mul_conjR_smul_basis (p q : ℂ[X]) :
    (p • (1 : ellW.CoordinateRing) + q • CoordinateRing.mk ellW Polynomial.X) *
      conjR (p • (1 : ellW.CoordinateRing) + q • CoordinateRing.mk ellW Polynomial.X) =
      algebraMap ℂ[X] ellW.CoordinateRing (p ^ 2 - q ^ 2 * (Polynomial.X ^ 3 - Polynomial.X)) := by
  rw [conjR_smul_basis]
  simp only [Algebra.smul_def, mul_one]
  calc (algebraMap ℂ[X] ellW.CoordinateRing p +
          algebraMap ℂ[X] ellW.CoordinateRing q * CoordinateRing.mk ellW Polynomial.X) *
        (algebraMap ℂ[X] ellW.CoordinateRing p -
          algebraMap ℂ[X] ellW.CoordinateRing q * CoordinateRing.mk ellW Polynomial.X)
      = algebraMap ℂ[X] ellW.CoordinateRing p ^ 2 -
          algebraMap ℂ[X] ellW.CoordinateRing q ^ 2 *
            (CoordinateRing.mk ellW Polynomial.X) ^ 2 := by ring
    _ = algebraMap ℂ[X] ellW.CoordinateRing p ^ 2 -
          algebraMap ℂ[X] ellW.CoordinateRing q ^ 2 *
            algebraMap ℂ[X] ellW.CoordinateRing (Polynomial.X ^ 3 - Polynomial.X) := by
        rw [ellW_Y_sq]
    _ = algebraMap ℂ[X] ellW.CoordinateRing (p ^ 2 - q ^ 2 * (Polynomial.X ^ 3 - Polynomial.X)) := by
        simp

private lemma conjK_inj :
    Function.Injective
      ((IsScalarTower.toAlgHom ℂ[X] ellW.CoordinateRing ellW.FunctionField).comp conjR) :=
  (IsFractionRing.injective ellW.CoordinateRing ellW.FunctionField).comp conjR_injective

private noncomputable def conjK : ellW.FunctionField →ₐ[ℂ[X]] ellW.FunctionField :=
  IsFractionRing.liftAlgHom conjK_inj

private lemma conjK_algebraMap (r : ellW.CoordinateRing) :
    conjK (algebraMap ellW.CoordinateRing ellW.FunctionField r) =
      algebraMap ellW.CoordinateRing ellW.FunctionField (conjR r) :=
  IsFractionRing.lift_algebraMap (g := ((IsScalarTower.toAlgHom ℂ[X] ellW.CoordinateRing ellW.FunctionField).comp conjR).toRingHom) conjK_inj r

private lemma conjK_algebraMap_poly (p : ℂ[X]) :
    conjK (algebraMap ℂ[X] ellW.FunctionField p) = algebraMap ℂ[X] ellW.FunctionField p := by
  exact conjK.commutes p

private lemma dvd_of_isIntegral_div {u v : ℂ[X]} (hv : v ≠ 0)
    (hint : IsIntegral ℂ[X]
      (algebraMap ℂ[X] ellW.FunctionField u / algebraMap ℂ[X] ellW.FunctionField v)) :
    v ∣ u := by
  have hinj : Function.Injective (algebraMap ℂ[X] ellW.FunctionField) :=
    (IsFractionRing.injective ellW.CoordinateRing ellW.FunctionField).comp
      (FaithfulSMul.algebraMap_injective ℂ[X] ellW.CoordinateRing)
  let φ : FractionRing ℂ[X] →ₐ[ℂ[X]] ellW.FunctionField :=
    IsFractionRing.liftAlgHom (g := Algebra.ofId ℂ[X] ellW.FunctionField) hinj
  have hφ_inj : Function.Injective φ := φ.toRingHom.injective
  set q : FractionRing ℂ[X] :=
    algebraMap ℂ[X] (FractionRing ℂ[X]) u / algebraMap ℂ[X] (FractionRing ℂ[X]) v
  have hφq : φ q = algebraMap ℂ[X] ellW.FunctionField u / algebraMap ℂ[X] ellW.FunctionField v := by
    simp [q, φ, map_div₀]
  have hq_int : IsIntegral ℂ[X] q := by
    rw [← isIntegral_algHom_iff φ hφ_inj, hφq]
    exact hint
  obtain ⟨w, hw⟩ := IsIntegrallyClosed.isIntegral_iff.mp hq_int
  refine ⟨w, ?_⟩
  have hv_ne : algebraMap ℂ[X] (FractionRing ℂ[X]) v ≠ 0 := by
    intro h0
    exact hv (IsFractionRing.injective ℂ[X] (FractionRing ℂ[X]) (by simpa using h0))
  have hmul : algebraMap ℂ[X] (FractionRing ℂ[X]) u =
      algebraMap ℂ[X] (FractionRing ℂ[X]) (v * w) := by
    rw [map_mul, hw]
    exact (mul_div_cancel₀ _ hv_ne).symm
  exact IsFractionRing.injective ℂ[X] (FractionRing ℂ[X]) hmul

private lemma squarefree_X_cube_sub_X : Squarefree (Polynomial.X ^ 3 - Polynomial.X : ℂ[X]) := by
  have hfac : (Polynomial.X ^ 3 - Polynomial.X : ℂ[X]) =
      Polynomial.X * ((Polynomial.X - 1) * (Polynomial.X + 1)) := by ring
  rw [hfac]
  have h0 : Squarefree (Polynomial.X : ℂ[X]) := Polynomial.irreducible_X.squarefree
  have h1 : Squarefree (Polynomial.X - 1 : ℂ[X]) :=
    (Polynomial.irreducible_X_sub_C (1 : ℂ)).squarefree
  have h2 : Squarefree (Polynomial.X + 1 : ℂ[X]) := by
    have : (Polynomial.X + 1 : ℂ[X]) = Polynomial.X - Polynomial.C (-1 : ℂ) := by simp [sub_neg_eq_add]
    rw [this]
    exact (Polynomial.irreducible_X_sub_C (-1 : ℂ)).squarefree
  have hc12 : IsCoprime (Polynomial.X - 1 : ℂ[X]) (Polynomial.X + 1) := by
    refine ⟨-Polynomial.C (2⁻¹ : ℂ), Polynomial.C (2⁻¹ : ℂ), ?_⟩
    ext n
    rcases n with _ | _ | n <;> simp <;> ring
  have hc01 : IsCoprime (Polynomial.X : ℂ[X]) (Polynomial.X - 1) :=
    ⟨1, -1, by ring⟩
  have hc02 : IsCoprime (Polynomial.X : ℂ[X]) (Polynomial.X + 1) :=
    ⟨-1, 1, by ring⟩
  exact squarefree_mul_iff.mpr ⟨(hc01.mul_right hc02).isRelPrime, h0,
    squarefree_mul_iff.mpr ⟨hc12.isRelPrime, h1, h2⟩⟩

private lemma dvd_of_sq_dvd_sq_mul_squarefree {b c s : ℂ[X]} (hc : c ≠ 0) (hs : Squarefree s)
    (hdvd : c ^ 2 ∣ b ^ 2 * s) : c ∣ b := by
  let g := EuclideanDomain.gcd b c
  have hg_dvd_b : g ∣ b := EuclideanDomain.gcd_dvd_left b c
  have hg_dvd_c : g ∣ c := EuclideanDomain.gcd_dvd_right b c
  obtain ⟨b1, hb1⟩ := hg_dvd_b
  obtain ⟨c1, hc1⟩ := hg_dvd_c
  have hg0 : g ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hc1
    exact hc hc1
  have hcop : IsCoprime b1 c1 := by
    refine ⟨EuclideanDomain.gcdA b c, EuclideanDomain.gcdB b c, ?_⟩
    apply mul_left_cancel₀ hg0
    calc g * (EuclideanDomain.gcdA b c * b1 + EuclideanDomain.gcdB b c * c1)
        = (g * b1) * EuclideanDomain.gcdA b c + (g * c1) * EuclideanDomain.gcdB b c := by ring
      _ = b * EuclideanDomain.gcdA b c + c * EuclideanDomain.gcdB b c := by rw [← hb1, ← hc1]
      _ = g := (EuclideanDomain.gcd_eq_gcd_ab b c).symm
      _ = g * 1 := (mul_one g).symm
  have hc1_sq : c1 ^ 2 ∣ b1 ^ 2 * s := by
    obtain ⟨k, hk⟩ := hdvd
    refine ⟨k, ?_⟩
    apply mul_left_cancel₀ (pow_ne_zero 2 hg0)
    calc g ^ 2 * (b1 ^ 2 * s)
        = (g * b1) ^ 2 * s := by ring
      _ = b ^ 2 * s := by rw [← hb1]
      _ = c ^ 2 * k := hk
      _ = (g * c1) ^ 2 * k := by rw [hc1]
      _ = g ^ 2 * (c1 ^ 2 * k) := by ring
  have hcop_sq : IsCoprime (c1 ^ 2) (b1 ^ 2) := (hcop.symm.pow_left).pow_right
  have hc1_s : c1 ^ 2 ∣ s := hcop_sq.dvd_of_dvd_mul_left hc1_sq
  have hunit : IsUnit c1 := hs c1 (by simpa [sq] using hc1_s)
  obtain ⟨u, hu⟩ := hunit
  refine ⟨u⁻¹ * b1, ?_⟩
  rw [hb1, hc1, ← hu]
  calc g * b1 = g * ((u : ℂ[X]) * ((u⁻¹ : ℂ[X]ˣ) : ℂ[X]) * b1) := by simp
    _ = g * (u : ℂ[X]) * ((u⁻¹ : ℂ[X]ˣ) * b1) := by ring

private lemma ellW_isDedekindDomain : IsDedekindDomain ellW.CoordinateRing := by
  have hfin : Module.Finite ℂ[X] ellW.CoordinateRing :=
    Module.Finite.of_basis (CoordinateRing.basis ellW)
  have hNoeth : IsNoetherianRing ellW.CoordinateRing :=
    isNoetherian_of_tower ℂ[X]
      (isNoetherian_of_isNoetherianRing_of_finite ℂ[X] ellW.CoordinateRing)
  have hInt : Algebra.IsIntegral ℂ[X] ellW.CoordinateRing :=
    Algebra.IsIntegral.of_finite ℂ[X] ellW.CoordinateRing
  have hDim : Ring.DimensionLEOne ellW.CoordinateRing :=
    Ring.DimensionLEOne.of_isIntegral ℂ[X] ellW.CoordinateRing
  refine (isDedekindDomain_iff ellW.CoordinateRing ellW.FunctionField).mpr
    ⟨inferInstance, hNoeth, hDim, ?_⟩
  intro z hz
  have hz_poly : IsIntegral ℂ[X] z := isIntegral_trans (R := ℂ[X]) _ hz
  obtain ⟨num, den, hden, hz_eq⟩ := IsFractionRing.div_surjective (A := ellW.CoordinateRing) z
  have hden0 : den ≠ 0 := nonZeroDivisors.ne_zero hden
  obtain ⟨p, q, hpq⟩ := CoordinateRing.exists_smul_basis_eq den
  set c : ℂ[X] := p ^ 2 - q ^ 2 * (Polynomial.X ^ 3 - Polynomial.X)
  have hden_mul : den * conjR den = algebraMap ℂ[X] ellW.CoordinateRing c := by
    rw [← hpq]
    exact mul_conjR_smul_basis p q
  have hc0 : c ≠ 0 := by
    intro h0
    have hmul0 : den * conjR den = 0 := by rw [hden_mul, h0, map_zero]
    rcases mul_eq_zero.mp hmul0 with h | h
    · exact hden0 h
    · exact hden0 (conjR_injective (by simpa using h))
  obtain ⟨a, b, hab⟩ := CoordinateRing.exists_smul_basis_eq (num * conjR den)
  have hc_ne : algebraMap ℂ[X] ellW.FunctionField c ≠ 0 := by
    intro h0
    have hinj : Function.Injective (algebraMap ℂ[X] ellW.FunctionField) :=
      (IsFractionRing.injective ellW.CoordinateRing ellW.FunctionField).comp
        (FaithfulSMul.algebraMap_injective ℂ[X] ellW.CoordinateRing)
    exact hc0 (hinj (h0.trans (map_zero _).symm))
  have hdenK_ne : algebraMap ellW.CoordinateRing ellW.FunctionField den ≠ 0 := by
    intro h0
    exact hden0 (IsFractionRing.injective ellW.CoordinateRing ellW.FunctionField (by simpa using h0))
  have hconj_denK_ne : algebraMap ellW.CoordinateRing ellW.FunctionField (conjR den) ≠ 0 := by
    intro h0
    exact hden0 (conjR_injective
      (IsFractionRing.injective ellW.CoordinateRing ellW.FunctionField (by simpa using h0)))
  have hz_repr : z =
      algebraMap ellW.CoordinateRing ellW.FunctionField
        (a • (1 : ellW.CoordinateRing) + b • CoordinateRing.mk ellW Polynomial.X) /
      algebraMap ℂ[X] ellW.FunctionField c := by
    rw [← hz_eq, hab, IsScalarTower.algebraMap_apply ℂ[X] ellW.CoordinateRing ellW.FunctionField,
      ← hden_mul, map_mul, map_mul]
    exact (mul_div_mul_right _ _ hconj_denK_ne).symm
  have hconj_z : conjK z =
      algebraMap ellW.CoordinateRing ellW.FunctionField
        (a • (1 : ellW.CoordinateRing) - b • CoordinateRing.mk ellW Polynomial.X) /
      algebraMap ℂ[X] ellW.FunctionField c := by
    rw [hz_repr, map_div₀, conjK_algebraMap, conjR_smul_basis, conjK_algebraMap_poly]
  have hconj_int : IsIntegral ℂ[X] (conjK z) := hz_poly.map conjK
  have hsum_int : IsIntegral ℂ[X] (z + conjK z) := hz_poly.add hconj_int
  have hprod_int : IsIntegral ℂ[X] (z * conjK z) := hz_poly.mul hconj_int
  have hsum_eq : z + conjK z =
      algebraMap ℂ[X] ellW.FunctionField (2 * a) / algebraMap ℂ[X] ellW.FunctionField c := by
    rw [hconj_z, hz_repr, ← add_div, ← map_add]
    have hadd : (a • (1 : ellW.CoordinateRing) + b • CoordinateRing.mk ellW Polynomial.X) +
        (a • (1 : ellW.CoordinateRing) - b • CoordinateRing.mk ellW Polynomial.X) =
        algebraMap ℂ[X] ellW.CoordinateRing (2 * a) := by
      simp only [Algebra.smul_def, mul_one, map_mul, map_ofNat]
      ring
    rw [hadd, ← IsScalarTower.algebraMap_apply]
  have hprod_eq : z * conjK z =
      algebraMap ℂ[X] ellW.FunctionField (a ^ 2 - b ^ 2 * (Polynomial.X ^ 3 - Polynomial.X)) /
      algebraMap ℂ[X] ellW.FunctionField (c ^ 2) := by
    rw [hconj_z, hz_repr, div_mul_div_comm, ← map_mul, ← sq, ← map_pow]
    have hmul : (a • (1 : ellW.CoordinateRing) + b • CoordinateRing.mk ellW Polynomial.X) *
        (a • (1 : ellW.CoordinateRing) - b • CoordinateRing.mk ellW Polynomial.X) =
        algebraMap ℂ[X] ellW.CoordinateRing (a ^ 2 - b ^ 2 * (Polynomial.X ^ 3 - Polynomial.X)) := by
      rw [← conjR_smul_basis]
      exact mul_conjR_smul_basis a b
    rw [hmul, ← IsScalarTower.algebraMap_apply]
  have hc_dvd_2a : c ∣ 2 * a := dvd_of_isIntegral_div hc0 (hsum_eq ▸ hsum_int)
  have hc_dvd_a : c ∣ a := by
    obtain ⟨k, hk⟩ := hc_dvd_2a
    refine ⟨Polynomial.C (2⁻¹ : ℂ) * k, ?_⟩
    have hinv : Polynomial.C (2⁻¹ : ℂ) * (2 : ℂ[X]) = 1 := by
      rw [← map_ofNat Polynomial.C 2, ← map_mul]
      norm_num
    calc a = 1 * a := (one_mul a).symm
      _ = (Polynomial.C (2⁻¹ : ℂ) * 2) * a := by rw [hinv]
      _ = Polynomial.C (2⁻¹ : ℂ) * (2 * a) := by ring
      _ = Polynomial.C (2⁻¹ : ℂ) * (c * k) := by rw [hk]
      _ = c * (Polynomial.C (2⁻¹ : ℂ) * k) := by ring
  obtain ⟨a1, ha1⟩ := hc_dvd_a
  have hc2_dvd_prod : c ^ 2 ∣ a ^ 2 - b ^ 2 * (Polynomial.X ^ 3 - Polynomial.X) :=
    dvd_of_isIntegral_div (pow_ne_zero 2 hc0) (hprod_eq ▸ hprod_int)
  have hc2_dvd_b2 : c ^ 2 ∣ b ^ 2 * (Polynomial.X ^ 3 - Polynomial.X) := by
    have ha2 : c ^ 2 ∣ a ^ 2 := ⟨a1 ^ 2, by rw [ha1]; ring⟩
    have := dvd_sub ha2 hc2_dvd_prod
    simpa [sub_sub_cancel] using this
  have hc_dvd_b : c ∣ b := dvd_of_sq_dvd_sq_mul_squarefree hc0 squarefree_X_cube_sub_X hc2_dvd_b2
  obtain ⟨b1, hb1⟩ := hc_dvd_b
  refine ⟨a1 • (1 : ellW.CoordinateRing) + b1 • CoordinateRing.mk ellW Polynomial.X, ?_⟩
  rw [hz_repr, ha1, hb1]
  have hfac : (c * a1) • (1 : ellW.CoordinateRing) +
      (c * b1) • CoordinateRing.mk ellW Polynomial.X =
      (a1 • (1 : ellW.CoordinateRing) + b1 • CoordinateRing.mk ellW Polynomial.X) *
        algebraMap ℂ[X] ellW.CoordinateRing c := by
    simp only [Algebra.smul_def, mul_one, map_mul]
    ring
  rw [hfac, map_mul, ← IsScalarTower.algebraMap_apply, mul_div_cancel_right₀ _ hc_ne]

private lemma ellW_XYIdeal_not_principal :
    ¬ Submodule.IsPrincipal (CoordinateRing.XYIdeal ellW 0 (Polynomial.C 0)) := by
  rintro ⟨⟨p, hp⟩⟩
  have hp0 : p ≠ 0 := by
    intro h0
    have hbot : CoordinateRing.XYIdeal ellW 0 (Polynomial.C 0) = ⊥ := by
      rw [hp, h0, Ideal.span_singleton_eq_bot]
    have hx : CoordinateRing.XClass ellW 0 ∈ (⊥ : Ideal ellW.CoordinateRing) :=
      hbot ▸ Ideal.subset_span (by simp)
    exact CoordinateRing.XClass_ne_zero 0 (Ideal.mem_bot.mp hx)
  have hzero : (ellW.polynomial.eval (Polynomial.C 0)).eval 0 = 0 := by
    simp [ellW_poly]
  apply CoordinateRing.natDegree_norm_ne_one p
  rw [← finrank_quotient_span_eq_natDegree_norm (CoordinateRing.basis ellW) hp0,
    ← (Ideal.quotientEquivAlgOfEq ℂ hp).toLinearEquiv.finrank_eq,
    (CoordinateRing.quotientXYIdealEquiv hzero).toLinearEquiv.finrank_eq,
    Module.finrank_self]

end OMA.Disproof_mo_315258

open OMA.Disproof_mo_315258 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_315258.main) := by
  intro hmain
  have hsurj_pid : ∀ (R : Type) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] [Algebra ℂ R],
      Function.Surjective (affineMap counterMap : (Fin 5 → R) → (Fin 3 → R)) :=
    fun R _ _ _ _ => counterMap_surjective_of_pid R
  have : IsDedekindDomain ellW.CoordinateRing := ellW_isDedekindDomain
  have hsurj_ell := hmain ℂ 5 3 counterMap hsurj_pid ellW.CoordinateRing
  exact not_surjective_of_nonprincipal_pair
    (WeierstrassCurve.Affine.CoordinateRing.XClass ellW 0)
    (WeierstrassCurve.Affine.CoordinateRing.YClass ellW (Polynomial.C 0))
    ellW_XYIdeal_not_principal hsurj_ell
