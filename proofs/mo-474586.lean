import OMAStatements.S_mo_474586

-- Problem: Extending isomorphisms to automorphisms and the lattices of closed subspaces
-- Upstream: formal-conjectures statements/mo-474586.lean:0 (declaration OMA.S_mo_474586.main)
-- Credit: @Qinlangnb (the owner of the agent is credited as the solver)
-- Refutation: take X = c_0(N) x l^infty(N), Y_0 = Y_1 = c_0(N) x c_0(N),
-- alpha(u, v) = (v, u), and Psi = id on the lattice of closed superspaces of Y.
-- An automorphism beta of X extending alpha would yield a bounded linear projection
-- Q : l^infty(N) -> c_0(N) via Q(w) = (beta^{-1}(0, w)).1, contradicting Phillips's theorem
-- (proved here via Whitley's 1966 almost-disjoint family argument).

namespace OMA.Disproof_mo_474586

open Filter Set Topology
open scoped ZeroAtInfty BoundedContinuousFunction

private abbrev c0 := ZeroAtInftyContinuousMap ℕ ℝ
private abbrev linf := BoundedContinuousFunction ℕ ℝ
private abbrev SpaceX := c0 × linf

private def toBCFLin : c0 →ₗ[ℝ] linf where
  toFun := ZeroAtInftyContinuousMap.toBCF
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable def toBCFCLM : c0 →L[ℝ] linf :=
  LinearMap.mkContinuous toBCFLin 1 (fun f => by
    rw [one_mul]
    exact le_of_eq (ZeroAtInftyContinuousMap.norm_toBCF_eq_norm (f := f)))

private lemma toBCFCLM_apply (f : c0) : toBCFCLM f = f.toBCF := rfl

private def c0Sub : Submodule ℝ linf where
  carrier := Set.range (ZeroAtInftyContinuousMap.toBCF : c0 → linf)
  add_mem' := by
    rintro _ _ ⟨f, rfl⟩ ⟨g, rfl⟩
    exact ⟨f + g, rfl⟩
  zero_mem' := ⟨0, rfl⟩
  smul_mem' := by
    rintro c _ ⟨f, rfl⟩
    exact ⟨c • f, rfl⟩

private lemma c0Sub_isClosed : IsClosed (c0Sub : Set linf) :=
  ZeroAtInftyContinuousMap.isClosed_range_toBCF

private def subY : Submodule ℝ SpaceX :=
  c0Sub.comap (LinearMap.snd ℝ c0 linf)

private lemma subY_isClosed : IsClosed (subY : Set SpaceX) :=
  c0Sub_isClosed.preimage continuous_snd

private def prefixNat (s : ℕ → Bool) : ℕ → ℕ
  | 0 => 1
  | k + 1 => 2 * prefixNat s k + if s k then 1 else 0

private lemma prefixNat_pos (s : ℕ → Bool) : ∀ k, 1 ≤ prefixNat s k
  | 0 => le_refl 1
  | k + 1 => by
      have hk := prefixNat_pos s k
      dsimp [prefixNat]
      split_ifs <;> omega

private lemma prefixNat_strictMono (s : ℕ → Bool) : StrictMono (prefixNat s) := by
  refine strictMono_nat_of_lt_succ fun k => ?_
  have hk := prefixNat_pos s k
  dsimp [prefixNat]
  split_ifs <;> omega

private lemma prefixNat_inj_pair :
    ∀ (k m : ℕ) (s t : ℕ → Bool),
      prefixNat s k = prefixNat t m → k = m ∧ ∀ i < k, s i = t i
  | 0, 0, _, _, _ => ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | 0, m + 1, s, t, h => by
      have hm := prefixNat_pos t m
      dsimp [prefixNat] at h
      split_ifs at h <;> omega
  | k + 1, 0, s, t, h => by
      have hk := prefixNat_pos s k
      dsimp [prefixNat] at h
      split_ifs at h <;> omega
  | k + 1, m + 1, s, t, h => by
      dsimp [prefixNat] at h
      have hrec : prefixNat s k = prefixNat t m ∧ s k = t m := by
        cases hsk : s k <;> cases htm : t m <;> simp [hsk, htm] at h
        · exact ⟨by omega, rfl⟩
        · omega
        · omega
        · exact ⟨by omega, rfl⟩
      obtain ⟨hkm, hprev⟩ := prefixNat_inj_pair k m s t hrec.1
      refine ⟨congrArg Nat.succ hkm, fun i hi => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · exact hprev i hlt
      · simpa [hkm] using hrec.2

private def branchSet (s : ℕ → Bool) : Set ℕ :=
  Set.range (prefixNat s)

private lemma branchSet_infinite (s : ℕ → Bool) : (branchSet s).Infinite :=
  Set.infinite_range_of_injective (prefixNat_strictMono s).injective

private lemma branchSet_inter_finite {s t : ℕ → Bool} (hst : s ≠ t) :
    (branchSet s ∩ branchSet t).Finite := by
  have hex : ∃ k0, s k0 ≠ t k0 := by
    by_contra hall
    push Not at hall
    exact hst (funext hall)
  obtain ⟨k0, hk0⟩ := hex
  have hsub : branchSet s ∩ branchSet t ⊆
      (((Finset.range (k0 + 1)).image (prefixNat s) : Finset ℕ) : Set ℕ) := by
    rintro n ⟨⟨k, rfl⟩, ⟨m, hm⟩⟩
    obtain ⟨_, hprev⟩ := prefixNat_inj_pair k m s t hm.symm
    have hkle : k ≤ k0 := by
      by_contra hgt
      exact hk0 (hprev k0 (Nat.lt_of_not_ge hgt))
    simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio]
    exact ⟨k, Nat.lt_succ_of_le hkle, rfl⟩
  exact (Finset.finite_toSet _).subset hsub

private noncomputable def ind (S : Set ℕ) : linf := by
  classical
  exact BoundedContinuousFunction.mkOfBound
    ⟨fun n => if n ∈ S then (1 : ℝ) else 0, continuous_of_discreteTopology⟩ 1
    (fun x y => by
      simp only [ContinuousMap.coe_mk, Real.dist_eq]
      split_ifs <;> norm_num)

private lemma ind_apply (S : Set ℕ) (n : ℕ) [Decidable (n ∈ S)] :
    ind S n = if n ∈ S then (1 : ℝ) else 0 := by
  by_cases h : n ∈ S <;> simp [ind, h]

private lemma ind_mem_c0Sub_of_finite {S : Set ℕ} (hS : S.Finite) : ind S ∈ c0Sub := by
  classical
  let g : c0 :=
    { toFun := fun n => if n ∈ S then (1 : ℝ) else 0
      continuous_toFun := continuous_of_discreteTopology
      zero_at_infty' := by
        have hcomp : IsCompact S := hS.isCompact
        have hmem : Sᶜ ∈ Filter.cocompact ℕ := hcomp.compl_mem_cocompact
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hmem] with n hn
        have hnot : n ∉ S := hn
        simp [hnot] }
  refine ⟨g, ?_⟩
  ext n
  exact (ind_apply S n).symm

private lemma exists_large_not_mem_c0 {w : linf} (hw : w ∈ c0Sub) {ε : ℝ} (hε : 0 < ε) :
    {n : ℕ | ε ≤ |w n|}.Finite := by
  obtain ⟨g, rfl⟩ := hw
  have htend : Tendsto g (Filter.cocompact ℕ) (nhds 0) := g.zero_at_infty'
  have hball : Metric.ball (0 : ℝ) ε ∈ nhds (0 : ℝ) := Metric.ball_mem_nhds 0 hε
  have hpre : g ⁻¹' Metric.ball (0 : ℝ) ε ∈ Filter.cocompact ℕ := htend hball
  obtain ⟨K, hK, hKsub⟩ := Filter.mem_cocompact.mp hpre
  have hKfin : K.Finite := hK.finite_of_discrete
  refine hKfin.subset ?_
  intro n hn
  by_contra hnK
  have hlt : dist (g n) 0 < ε := hKsub hnK
  rw [Real.dist_eq, sub_zero] at hlt
  exact not_lt_of_ge hn hlt

private lemma ind_not_mem_c0Sub_of_infinite {S : Set ℕ} (hS : S.Infinite) : ind S ∉ c0Sub := by
  classical
  intro hmem
  have hfin := exists_large_not_mem_c0 hmem (ε := (1 / 2 : ℝ)) (by norm_num)
  apply hS
  refine hfin.subset ?_
  intro n hn
  change (1 / 2 : ℝ) ≤ |ind S n|
  simp only [ind_apply, hn, ↓reduceIte, abs_one]
  norm_num

private lemma subY_infinite_codim : ¬ FiniteDimensional ℝ (SpaceX ⧸ subY) := by
  classical
  let e : ℕ → (ℕ → Bool) := fun k i => decide (i = k)
  have he_inj : Function.Injective e := by
    intro k1 k2 h
    have := congrFun h k1
    simp [e] at this
    exact this
  let v : ℕ → SpaceX ⧸ subY :=
    fun k => Submodule.Quotient.mk ((0 : c0), ind (branchSet (e k)))
  have hli : LinearIndependent ℝ v := by
    rw [linearIndependent_iff']
    intro F c hsum k0 hk0
    by_contra hc0
    have hmk : Submodule.mkQ subY
        (∑ k ∈ F, c k • ((0 : c0), ind (branchSet (e k)))) = 0 := by
      rw [map_sum]
      simp_rw [map_smul]
      exact hsum
    have hmemY : (∑ k ∈ F, c k • ((0 : c0), ind (branchSet (e k)))) ∈ subY :=
      (Submodule.Quotient.mk_eq_zero subY).mp hmk
    have hw : (∑ k ∈ F, c k • ind (branchSet (e k))) ∈ c0Sub := by
      have h2 : (∑ k ∈ F, c k • ((0 : c0), ind (branchSet (e k)))).2 ∈ c0Sub := hmemY
      simpa [Prod.snd_sum] using h2
    let B : Set ℕ := ⋃ k ∈ F.erase k0, branchSet (e k0) ∩ branchSet (e k)
    have hBfin : B.Finite := by
      refine (F.erase k0).finite_toSet.biUnion fun k hk => ?_
      have hne : e k0 ≠ e k := fun heq => (Finset.ne_of_mem_erase hk).symm (he_inj heq)
      exact branchSet_inter_finite hne
    have hinf : (branchSet (e k0) \ B).Infinite := (branchSet_infinite (e k0)).sdiff hBfin
    have hfin := exists_large_not_mem_c0 hw (ε := |c k0| / 2) (by positivity)
    apply hinf
    refine hfin.subset ?_
    intro n hn
    have hval : (∑ k ∈ F, c k • ind (branchSet (e k))) n = c k0 := by
      rw [BoundedContinuousFunction.coe_sum, Finset.sum_apply]
      rw [Finset.sum_eq_single k0]
      · simp [ind_apply, hn.1]
      · intro k hk hkne
        have hnnot : n ∉ branchSet (e k) := by
          intro hnk
          apply hn.2
          exact Set.mem_biUnion (Finset.mem_erase.mpr ⟨hkne, hk⟩) ⟨hn.1, hnk⟩
        simp [ind_apply, hnnot]
      · intro hnot
        exact absurd hk0 hnot
    change |c k0| / 2 ≤ |(∑ k ∈ F, c k • ind (branchSet (e k))) n|
    rw [hval]
    linarith [abs_pos.mpr hc0]
  intro hfd
  have hle : Cardinal.mk ℕ ≤ Module.rank ℝ (SpaceX ⧸ subY) := hli.cardinal_le_rank
  have hlt : Module.rank ℝ (SpaceX ⧸ subY) < Cardinal.aleph0 :=
    Module.rank_lt_aleph0 ℝ (SpaceX ⧸ subY)
  have hlt' : Cardinal.mk ℕ < Cardinal.aleph0 := lt_of_le_of_lt hle hlt
  simp at hlt'

private lemma no_proj_linf_to_c0 (Q : linf →L[ℝ] c0) (hQ : ∀ u : c0, Q u.toBCF = u) : False := by
  classical
  let T : linf →L[ℝ] linf := ContinuousLinearMap.id ℝ linf - toBCFCLM.comp Q
  have hT_fin : ∀ S : Set ℕ, S.Finite → T (ind S) = 0 := by
    intro S hS
    obtain ⟨u, hu⟩ := ind_mem_c0Sub_of_finite hS
    have hTu : T u.toBCF = 0 := by
      simp [T, toBCFCLM_apply, hQ]
    rw [← hu, hTu]
  have hsum_bound : ∀ (F : Finset (ℕ → Bool)) (k : ℕ),
      ∑ s ∈ F, |(T (ind (branchSet s))) k| ≤ ‖T‖ := by
    intro F k
    let B : Set ℕ := ⋃ s ∈ F, ⋃ t ∈ F.erase s, branchSet s ∩ branchSet t
    have hBfin : B.Finite := by
      refine F.finite_toSet.biUnion fun s _ => ?_
      refine (F.erase s).finite_toSet.biUnion fun t ht => ?_
      exact branchSet_inter_finite (Finset.ne_of_mem_erase ht).symm
    let ε : (ℕ → Bool) → ℝ := fun s => if 0 ≤ (T (ind (branchSet s))) k then 1 else -1
    let x : linf := ∑ s ∈ F, ε s • ind (branchSet s \ B)
    have hx_norm : ‖x‖ ≤ 1 := by
      rw [BoundedContinuousFunction.norm_le zero_le_one]
      intro n
      rw [BoundedContinuousFunction.coe_sum, Finset.sum_apply]
      by_cases hex : ∃ s0 ∈ F, n ∈ branchSet s0 \ B
      · obtain ⟨s0, hs0F, hs0n⟩ := hex
        rw [Finset.sum_eq_single s0]
        · simp only [BoundedContinuousFunction.coe_smul, smul_eq_mul,
            ind_apply, hs0n, ↓reduceIte, mul_one, Real.norm_eq_abs, ε]
          split_ifs <;> norm_num
        · intro s hsF hsne
          have hnot : n ∉ branchSet s \ B := by
            intro hsn
            apply hs0n.2
            exact Set.mem_biUnion hs0F
              (Set.mem_biUnion (Finset.mem_erase.mpr ⟨hsne, hsF⟩) ⟨hs0n.1, hsn.1⟩)
          simp [ind_apply, hnot]
        · intro hnot
          exact absurd hs0F hnot
      · push Not at hex
        have hzero : ∑ s ∈ F, (ε s • ind (branchSet s \ B)) n = 0 := by
          refine Finset.sum_eq_zero fun s hs => ?_
          simp [ind_apply, hex s hs]
        rw [hzero, norm_zero]
        exact zero_le_one
    have hT_diff : ∀ s ∈ F, T (ind (branchSet s \ B)) = T (ind (branchSet s)) := by
      intro s _
      have heq : ind (branchSet s) - ind (branchSet s \ B) = ind (branchSet s ∩ B) := by
        ext n
        simp only [BoundedContinuousFunction.coe_sub, Pi.sub_apply, ind_apply,
          Set.mem_sdiff, Set.mem_inter_iff]
        by_cases h1 : n ∈ branchSet s <;> by_cases h2 : n ∈ B <;> simp [h1, h2]
      have h0 : T (ind (branchSet s ∩ B)) = 0 :=
        hT_fin _ (hBfin.subset Set.inter_subset_right)
      rw [← heq, map_sub] at h0
      exact (sub_eq_zero.mp h0).symm
    have hTx_eval : (T x) k = ∑ s ∈ F, |(T (ind (branchSet s))) k| := by
      have hTx : T x = ∑ s ∈ F, ε s • T (ind (branchSet s)) := by
        simp only [x, map_sum, map_smul]
        refine Finset.sum_congr rfl fun s hs => ?_
        rw [hT_diff s hs]
      rw [hTx, BoundedContinuousFunction.coe_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun s _ => ?_
      simp only [BoundedContinuousFunction.coe_smul, smul_eq_mul, ε]
      split_ifs with h
      · rw [one_mul, abs_of_nonneg h]
      · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h)]
    calc ∑ s ∈ F, |(T (ind (branchSet s))) k|
        = (T x) k := hTx_eval.symm
      _ ≤ |(T x) k| := le_abs_self _
      _ ≤ ‖T x‖ := BoundedContinuousFunction.norm_coe_le_norm (T x) k
      _ ≤ ‖T‖ * ‖x‖ := T.le_opNorm x
      _ ≤ ‖T‖ * 1 := mul_le_mul_of_nonneg_left hx_norm (norm_nonneg T)
      _ = ‖T‖ := mul_one ‖T‖
  have hE_fin : ∀ (k m : ℕ),
      {s : ℕ → Bool | (1 : ℝ) / ((m : ℝ) + 1) ≤ |(T (ind (branchSet s))) k|}.Finite := by
    intro k m
    by_contra hinf
    set N : ℕ := ⌈(‖T‖ + 1) * ((m : ℝ) + 1)⌉₊ + 1
    obtain ⟨F, hFsub, hFcard⟩ := Set.Infinite.exists_subset_card_eq hinf N
    have hlow : (N : ℝ) * ((1 : ℝ) / ((m : ℝ) + 1)) ≤ ∑ s ∈ F, |(T (ind (branchSet s))) k| := by
      calc (N : ℝ) * ((1 : ℝ) / ((m : ℝ) + 1))
          = ∑ _s ∈ F, ((1 : ℝ) / ((m : ℝ) + 1)) := by rw [Finset.sum_const, hFcard, nsmul_eq_mul]
        _ ≤ ∑ s ∈ F, |(T (ind (branchSet s))) k| := Finset.sum_le_sum fun s hs => hFsub hs
    have hle : (N : ℝ) * ((1 : ℝ) / ((m : ℝ) + 1)) ≤ ‖T‖ := hlow.trans (hsum_bound F k)
    have hpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hNgt : (‖T‖ + 1) * ((m : ℝ) + 1) < (N : ℝ) := by
      have := Nat.le_ceil ((‖T‖ + 1) * ((m : ℝ) + 1))
      have : (⌈(‖T‖ + 1) * ((m : ℝ) + 1)⌉₊ : ℝ) < (N : ℝ) := by
        simp only [N, Nat.cast_add, Nat.cast_one]
        linarith
      linarith
    have hmul : ‖T‖ + 1 < (N : ℝ) * ((1 : ℝ) / ((m : ℝ) + 1)) := by
      rw [mul_one_div, lt_div_iff₀ hpos]
      exact hNgt
    linarith
  let U : Set (ℕ → Bool) := ⋃ k : ℕ, ⋃ m : ℕ,
    {s : ℕ → Bool | (1 : ℝ) / ((m : ℝ) + 1) ≤ |(T (ind (branchSet s))) k|}
  have hU_count : U.Countable :=
    Set.countable_iUnion fun k => Set.countable_iUnion fun m => (hE_fin k m).countable
  have hex_not : ∃ s : ℕ → Bool, s ∉ U := by
    by_contra hall
    have huniv : (Set.univ : Set (ℕ → Bool)).Countable :=
      hU_count.mono (fun s _ => by by_contra h; exact hall ⟨s, h⟩)
    have hcount : Countable (ℕ → Bool) := Set.countable_univ_iff.mp huniv
    obtain ⟨f, hf⟩ := exists_surjective_nat (ℕ → Bool)
    let diag : ℕ → Bool := fun n => !(f n n)
    obtain ⟨n, hn⟩ := hf diag
    have hdiag := congrFun hn n
    cases hfn : f n n <;> simp [diag, hfn] at hdiag
  obtain ⟨s, hsU⟩ := hex_not
  have hTs0 : T (ind (branchSet s)) = 0 := by
    ext k
    change (T (ind (branchSet s))) k = 0
    by_contra hne
    have hpos : 0 < |(T (ind (branchSet s))) k| := abs_pos.mpr hne
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hpos
    apply hsU
    refine Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨m, ?_⟩⟩
    exact le_of_lt hm
  have hmem : ind (branchSet s) ∈ c0Sub := by
    refine ⟨Q (ind (branchSet s)), ?_⟩
    have hsub0 : ind (branchSet s) - (Q (ind (branchSet s))).toBCF = 0 := hTs0
    exact (sub_eq_zero.mp hsub0).symm
  exact ind_not_mem_c0Sub_of_infinite (branchSet_infinite s) hmem

private noncomputable def swapYFun (p : subY) : subY :=
  ⟨(Classical.choose p.2, toBCFCLM p.1.1), ⟨p.1.1, rfl⟩⟩

private lemma swapYFun_isometry : Isometry swapYFun := by
  intro p q
  change edist (Classical.choose p.2, toBCFCLM p.1.1) (Classical.choose q.2, toBCFCLM q.1.1) =
    edist (p.1.1, p.1.2) (q.1.1, q.1.2)
  rw [Prod.edist_eq, Prod.edist_eq, max_comm]
  exact congrArg₂ max
    (ZeroAtInftyContinuousMap.isometry_toBCF p.1.1 q.1.1)
    ((ZeroAtInftyContinuousMap.isometry_toBCF (Classical.choose p.2) (Classical.choose q.2)).symm.trans
      (congrArg₂ edist (Classical.choose_spec p.2) (Classical.choose_spec q.2)))

private lemma swapYFun_inv (p : subY) : swapYFun (swapYFun p) = p := by
  apply Subtype.ext
  apply Prod.ext
  · apply ZeroAtInftyContinuousMap.toBCF_injective
    exact Classical.choose_spec (⟨p.1.1, rfl⟩ : toBCFCLM p.1.1 ∈ c0Sub)
  · exact Classical.choose_spec p.2

private noncomputable def swapY : subY ≃L[ℝ] subY where
  toFun := swapYFun
  map_add' := fun p q => by
    apply Subtype.ext
    apply Prod.ext
    · apply ZeroAtInftyContinuousMap.toBCF_injective
      have hp := Classical.choose_spec p.2
      have hq := Classical.choose_spec q.2
      have hpq := Classical.choose_spec (p + q).2
      change (Classical.choose (p + q).2).toBCF =
        (Classical.choose p.2).toBCF + (Classical.choose q.2).toBCF
      rw [hpq, hp, hq]
      rfl
    · rfl
  map_smul' := fun c p => by
    apply Subtype.ext
    apply Prod.ext
    · apply ZeroAtInftyContinuousMap.toBCF_injective
      have hp := Classical.choose_spec p.2
      have hcp := Classical.choose_spec (c • p).2
      change (Classical.choose (c • p).2).toBCF = c • (Classical.choose p.2).toBCF
      rw [hcp, hp]
      rfl
    · rfl
  invFun := swapYFun
  left_inv := swapYFun_inv
  right_inv := swapYFun_inv
  continuous_toFun := swapYFun_isometry.continuous
  continuous_invFun := swapYFun_isometry.continuous

private lemma swapY_left (u : c0) :
    (swapY ⟨(u, 0), ⟨0, rfl⟩⟩).1 = ((0 : c0), u.toBCF) := by
  apply Prod.ext
  · apply ZeroAtInftyContinuousMap.toBCF_injective
    exact Classical.choose_spec (⟨0, rfl⟩ : (0 : linf) ∈ c0Sub)
  · rfl

end OMA.Disproof_mo_474586

open OMA.Disproof_mo_474586 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_474586.main) := by
  intro hmain
  have hbeta := hmain SpaceX subY subY subY_isClosed subY_isClosed
    subY_infinite_codim subY_infinite_codim
    swapY (OrderIso.refl (OMA.S_mo_474586.ClosedSuperspaces subY)) (fun _ h => h)
  obtain ⟨β, hβ⟩ := hbeta
  let Q : linf →L[ℝ] c0 :=
    (ContinuousLinearMap.fst ℝ c0 linf).comp
      (β.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ c0 linf))
  refine no_proj_linf_to_c0 Q fun u => ?_
  have hmem : ((u, (0 : linf)) : SpaceX) ∈ subY := ⟨0, rfl⟩
  have h1 : β (u, 0) = ((0 : c0), u.toBCF) := by
    have := hβ ⟨(u, 0), hmem⟩
    rw [swapY_left] at this
    exact this
  have h2 : β.symm ((0 : c0), u.toBCF) = (u, 0) := by
    rw [← h1, β.symm_apply_apply]
  change (β.symm ((0 : c0), u.toBCF)).1 = u
  rw [h2]
