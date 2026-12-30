module

public import CoreLean.WilsonLoop.Core.ChainWeightSum
public import CoreLean.WilsonLoop.Core.LargeFieldInductionSmall
public import CoreLean.WilsonLoop.Core.StepNumbersAdmissible

/-!
# The sum of the factors over the histories

Core (`BALABAN_CORE.tex`), `prop:summed-factors`: for every region the sum over the terms with this region of large fields of the products of the numbers `V_n(Z; t)` is at most one.

* `StepFrame.Run.isWeightSummable_chainWeight`: the sums of the weights along a sequence of densities.
* `StepFrame.Run.hasFactors`, `StepFrame.Run.hasFreshFactors`: the conclusions of `prop:large-field-factors` and `prop:summed-factors`.
* `HasSupportMovedMinimiser.exists_forSmall_isSummedSystem`: the conditions for small couplings.
-/

@[expose] public section

open Filter Topology Finset

open scoped Classical ENNReal

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Cubes CubeGrid Label CoreTerm

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

namespace StepFrame.Run

variable {C : CubeSystem} {Φ : StepFrame C G} {op : ℕ → ROperationParams} {hL : 28 ≤ C.L} {s₀ : LumpedNumbers} {K : StepConsts G} {heM₁ : Φ.c.minimiser.eM₁ ≤ C.mT + C.k} {E₁ β' : ℝ} {𝔠 : CreditData} {n : ℕ}

/-- **The sums of the weights** (Core, the proof of `prop:summed-factors`), after the operations. The density of the order `0` has one term, without a region of large fields. -/
theorem isWeightSummable_chainWeight (hΦ : Φ.IsSummedSystem op hL s₀ K heM₁ E₁ β' 𝔠) {hn : n ≤ C.k} (𝓡 : Φ.Run op hL s₀ K n hn) : ∀ (j : ℕ) (hj : j ≤ n), IsWeightSummable (𝓡.after j hj) (𝓡.chainWeight 𝔠.e j hj)
  | 0, hj => fun U ↦ by
      have hsub : Subsingleton (𝓡.after 0 hj).density.Index := ⟨fun i i' ↦ (𝓡.after 0 hj).injective_index (funext fun q ↦ Fin.elim0 q.1)⟩
      have h1 : ∀ i : {i // ((𝓡.after 0 hj).density.term i).label.Z 0 = (C.r 0 (hj.trans hn)).unionSites U}, ∏ X, 𝓡.chainWeight 𝔠.e 0 hj i.1 X = 1 := fun i ↦ prod_eq_one fun X _ ↦ rfl
      rw [tsum_congr h1]
      rcases isEmpty_or_nonempty {i // ((𝓡.after 0 hj).density.term i).label.Z 0 = (C.r 0 (hj.trans hn)).unionSites U} with h2 | ⟨⟨i⟩⟩
      · rw [tsum_empty]
        exact zero_le
      · exact (tsum_eq_single i fun i' hi' ↦ absurd (Subsingleton.elim i' i) hi').le
  | j + 1, hj => ((𝓡.isWeightSummable_chainWeight hΦ j (Nat.le_of_succ_le hj)).step (𝓡.isStepOf j hj) (𝓡.fresh_isConstructed j hj).index_eq (Real.rpow_nonneg (hΦ.logInv_nonneg j ((Nat.le_of_succ_le hj).trans hn)) _) (hΦ.count j (Nat.lt_of_lt_of_le (Nat.lt_of_succ_le hj) hn))).operation
      (𝓡.isOperationOf j hj)

/-- The sums of the numbers `V_n`, from those of the weights. -/
theorem _root_.CoreLean.WilsonLoop.StepFrame.IsWeightSummable.hasSummedFactors {hn : n ≤ C.k} {ϱ : IndexedDensity C G n hn} {clk : Clocks ϱ} {W : ∀ i : ϱ.density.Index, (ϱ.density.term i).label.largeComponents → ℝ≥0∞} (hW : IsWeightSummable ϱ W)
    (h : ∀ i X, Φ.creditWeight op K heM₁ E₁ β' 𝔠 ϱ clk i X ≤ W i X) : Φ.HasSummedFactors op K heM₁ E₁ β' 𝔠 ϱ clk := fun U ↦
  (tsum_le_tsum fun i ↦ prod_le_prod fun X _ ↦ h i.1 X).trans (hW U)

/-- **`prop:large-field-factors` and `prop:summed-factors`** (Core) for the density after the operation. -/
theorem hasFactors (hΦ : Φ.IsSummedSystem op hL s₀ K heM₁ E₁ β' 𝔠) {hn : n ≤ C.k} (𝓡 : Φ.Run op hL s₀ K n hn) : 𝓡.HasFactors heM₁ E₁ β' 𝔠 where
  bound := factorBounds hΦ.toIsCreditSystem 𝓡 n le_rfl
  clock_le _ X _ hb := 𝓡.clock_succ_le_maxClock (hΦ.clock n hn) le_rfl X.2 hb
  summed := (𝓡.isWeightSummable_chainWeight hΦ n le_rfl).hasSummedFactors (creditWeight_le_chainWeight hΦ 𝓡 n le_rfl)

/-- **The last statement of `prop:summed-factors`** (Core): the sum of the factors over the terms with one region of large fields. -/
theorem tsum_prod_factor_le (hΦ : Φ.IsSummedSystem op hL s₀ K heM₁ E₁ β' 𝔠) {hn : n ≤ C.k} (𝓡 : Φ.Run op hL s₀ K n hn) (j : ℕ) (hj : j ≤ n) {U : Finset (C.r j (hj.trans hn)).Idx} (hU : U.Nonempty) :
    ∑' l : {l // ((𝓡.after j hj).density.term l).label.Z j = (C.r j (hj.trans hn)).unionSites U}, ∏ Y : ((𝓡.after j hj).density.term l.1).label.largeComponents, Φ.factor op K heM₁ E₁ β' ((𝓡.after j hj).formed l.1) Y ≤
      ENNReal.ofReal (Real.exp (-𝔠.reserve Φ.s j)) := by
  have hjk := hj.trans hn
  have hι : 0 ≤ 𝔠.reserve Φ.s j := div_nonneg (mul_nonneg hΦ.cstar_nonneg (Real.rpow_nonneg (hΦ.logInv_nonneg j hjk) _)) zero_le_four
  have h1 := (𝓡.isWeightSummable_chainWeight hΦ j hj).hasSummedFactors (creditWeight_le_chainWeight hΦ 𝓡 j hj) U
  refine (tsum_le_tsum fun l ↦ ?_).trans ((ENNReal.tsum_mul_left (a := ENNReal.ofReal (Real.exp (-𝔠.reserve Φ.s j)))).trans_le ((mul_le_mul' le_rfl h1).trans_eq (mul_one _)))
  -- the region has a component
  obtain ⟨c, hc⟩ := hU
  have hx : (C.r j hjk).centre c ∈ ((𝓡.after j hj).density.term l.1).label.Z j := by
    rw [l.2]
    exact mem_unionSites.2 (by rwa [cubeOf_centre])
  have hcard : 1 ≤ Fintype.card ((𝓡.after j hj).density.term l.1).label.largeComponents := Fintype.card_pos_iff.2 ⟨⟨_, Label.compAt_mem_largeComponents hx⟩⟩
  have h2 : ∀ Y : ((𝓡.after j hj).density.term l.1).label.largeComponents, Φ.factor op K heM₁ E₁ β' ((𝓡.after j hj).formed l.1) Y ≤
      ENNReal.ofReal (Real.exp (-𝔠.reserve Φ.s j)) * Φ.creditWeight op K heM₁ E₁ β' 𝔠 (𝓡.after j hj) (𝓡.clocks j hj) l.1 Y := fun Y ↦ by
    unfold creditWeight
    rw [mul_left_comm, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    refine le_mul_of_one_le_right' (ENNReal.one_le_ofReal.2 (Real.one_le_exp ?_))
    have h3 := hΦ.toIsCreditSystem.reserve_le_credit hjk Y.1 (sInf {b | 𝓡.clocks j hj l.1 Y b})
    linarith only [h3]
  refine (prod_le_prod fun Y _ ↦ h2 Y).trans ?_
  rw [prod_mul_distrib, prod_const, card_univ]
  exact mul_le_mul' (pow_le_of_le_one zero_le (ENNReal.ofReal_le_one.2 (Real.exp_le_one_iff.2 (neg_nonpos.2 hι))) (Nat.one_le_iff_ne_zero.1 hcard)) le_rfl

/-- **`prop:large-field-factors` and `prop:summed-factors`** (Core) for the fresh density after a sequence of densities. -/
theorem hasFreshFactors (hΦ : Φ.IsSummedSystem op hL s₀ K heM₁ E₁ β' 𝔠) {hk : n < C.k} (𝓡 : Φ.Run op hL s₀ K n hk.le) {ϱ : IndexedDensity C G (n + 1) hk} (hϱ : 𝓡.IsNext hk ϱ) : 𝓡.HasFreshFactors heM₁ E₁ β' 𝔠 ϱ where
  bound := factorBounds_fresh hΦ.toIsCreditSystem 𝓡 hϱ
  summed := ((𝓡.isWeightSummable_chainWeight hΦ n le_rfl).step hϱ.isStepOf hϱ.isConstructed.index_eq (Real.rpow_nonneg (hΦ.logInv_nonneg n hk.le) _) (hΦ.count n hk)).hasSummedFactors
    (creditWeight_le_stepWeight hΦ 𝓡 hϱ (creditWeight_le_chainWeight hΦ 𝓡 n le_rfl))
  old i i' hi hi' X hX := by
    obtain ⟨hh, Y, hY, h1⟩ := exists_old_factor_le hΦ.toIsCreditSystem 𝓡 hi hi' hX
    refine ⟨hh, ⟨Y, hY, h1⟩, ?_⟩
    have hun := Label.isUnion_r_of_mem_largeComponents ((𝓡.after _ hh).density.term (i _ hh)).formation.confinedRelics.isUnion_r_Z_self Y.2
    have hU := hun.unionSites_inner
    rw [hY] at hU
    have hne : ((C.r _ (hh.trans hk.le)).inner ((ϱ.density.term i').label.Z ((op (n + 1)).oldOrder (n + 1)) ∩ (C.pi (n + 1) hk).unionSites X)).Nonempty := by
      obtain ⟨c, hc⟩ := nonempty_of_mem_largeComponents Y.2
      have hx : (C.pi _ (hh.trans hk.le)).centre c ∈ (C.pi _ (hh.trans hk.le)).unionSites Y.1 := mem_unionSites.2 (by rwa [cubeOf_centre])
      rw [hY, ← hU] at hx
      exact ⟨_, mem_unionSites.1 hx⟩
    have h2 := tsum_prod_factor_le hΦ 𝓡 _ hh hne
    rw [hU] at h2
    exact h2

end StepFrame.Run

/-- **The gain pays for the chain of a small and old component** (Core, the proof of `prop:summed-factors`, "An operation"): `100⁴ ∑ ℓ_j^𝖾 + 7 ≤ ½ c_n`, over the orders `h ≤ j < n`, for small couplings. -/
theorem forSmall_chain (D : ThresholdData) {L : ℕ} (hL : 1 < L) (𝔠 : CreditData) (hc : 0 < 𝔠.cstar) (he : 𝔠.e = 4 * D.r + 1) (hps : 𝔠.pstar = 2 * D.p₁ - 14 * D.r) (hp : 18 * D.r + 1 < 2 * D.p₁) : ForSmall D fun s C => C.L = L →
    ∀ op : ℕ → ROperationParams, (∀ j ≤ C.k, ∀ N₀ N, s.IsDepth D C j N₀ N → (op j).depth = N) → ∀ n < C.k, (op (n + 1)).IsActive C (n + 1) →
      100 ^ 4 * ∑ j ∈ Ico ((op (n + 1)).oldOrder (n + 1)) (n + 1), logInv (s.ĝ j) ^ 𝔠.e + 7 ≤ 1 / 2 * 𝔠.gain s (n + 1) := by
  obtain ⟨a, ha⟩ : ∃ a, a = { D with γ := 1 / 2, γ_pos := by norm_num : ThresholdData }.admissibleConstants := ⟨_, rfl⟩
  have har : a.r = D.r := by rw [ha]; rfl
  have hap : a.p₁ = D.p₁ := by rw [ha]; rfl
  have he0 : 0 < 𝔠.e := by linarith only [he, D.two_le_r]
  refine forSmall_of_eventually D ?_
  rw [← ha]
  filter_upwards [a.exists_depth_mul_le hL (e := 4 * a.r + 1) (by linarith only [a.two_le_r]) (by rw [har, hap]; linarith only [hp]) (C := 100 ^ 4 * 2 ^ 𝔠.e / 4 + 1) (c := 1 / 2 * 𝔠.cstar) (by positivity) (by positivity), a.eventually_log_ref_le_two_mul hL, a.eventually_forall_log_ref (eventually_ge_atTop 1)]
    with γ H1 H2 H3 S ĝ h hg hSL op hop n hn hact
  have hdep : (op (n + 1)).depth = S.depth a ĝ (n + 1) := hop (n + 1) hn _ _ (by
    have h1 := ParameterSystem.isDepth_stepNumbers (a := a) hact.isDepthStart (one_pos.trans_le (H3 h hg (n + 1) hn))
    rw [ha] at h1 ⊢
    exact h1)
  have H1 := H1 h hg hSL (n + 1) hn
  have hx := H3 h hg (n + 1) hn
  have H2 := H2 h hg hSL (n + 1) hn
  rw [har, hap, ← he, ← hps, ← hdep] at H1
  rw [← hdep] at H2
  simp only [CreditData.gain, logInv_eq_log_zpow]
  show 100 ^ 4 * ∑ j ∈ Ico ((op (n + 1)).oldOrder (n + 1)) (n + 1), Real.log (ĝ j ^ (-2 : ℤ)) ^ 𝔠.e + 7 ≤ 1 / 2 * (𝔠.cstar * Real.log (ĝ (n + 1) ^ (-2 : ℤ)) ^ 𝔠.pstar)
  obtain ⟨x, hxd⟩ : ∃ x, x = Real.log (ĝ (n + 1) ^ (-2 : ℤ)) := ⟨_, rfl⟩
  rw [← hxd] at H1 H2 hx ⊢
  have hx0 : 0 ≤ x := zero_le_one.trans hx
  have hxe : 1 ≤ x ^ 𝔠.e := Real.one_le_rpow hx he0.le
  have hsum : ∑ j ∈ Ico ((op (n + 1)).oldOrder (n + 1)) (n + 1), Real.log (ĝ j ^ (-2 : ℤ)) ^ 𝔠.e ≤ ((op (n + 1)).depth : ℝ) * (2 ^ 𝔠.e * x ^ 𝔠.e) := by
    refine (sum_le_card_nsmul _ _ (2 ^ 𝔠.e * x ^ 𝔠.e) fun j hj ↦ ?_).trans ?_
    · obtain ⟨h1, h2⟩ := mem_Ico.1 hj
      rw [← Real.mul_rpow zero_le_two hx0]
      exact Real.rpow_le_rpow (zero_le_one.trans (H3 h hg j (h2.le.trans hn))) (H2 j h2.le h1) he0.le
    · rw [nsmul_eq_mul, Nat.card_Ico]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by unfold OperationParams.oldOrder; omega)) (by positivity)
  have hd0 : (0 : ℝ) ≤ (op (n + 1)).depth := Nat.cast_nonneg _
  have h1 := mul_le_mul_of_nonneg_left hsum (show (0 : ℝ) ≤ 100 ^ 4 by norm_num)
  have h2 : 0 ≤ (2 : ℝ) ^ 𝔠.e * x ^ 𝔠.e := by positivity
  have h3 : 0 ≤ ((op (n + 1)).depth : ℝ) * (4 * x ^ 𝔠.e + 3) := by positivity
  calc 100 ^ 4 * ∑ j ∈ Ico ((op (n + 1)).oldOrder (n + 1)) (n + 1), Real.log (ĝ j ^ (-2 : ℤ)) ^ 𝔠.e + 7
      ≤ (((op (n + 1)).depth : ℝ) + 1) * (4 * ((100 ^ 4 * 2 ^ 𝔠.e / 4 + 1) * x ^ 𝔠.e) + 3) := by linarith only [h1, h2, h3, hxe]
    _ ≤ 1 / 2 * 𝔠.cstar * x ^ 𝔠.pstar := H1
    _ = _ := mul_assoc _ _ _

/-- **The marks of a step cost less than a cube of the component** (Core, the proof of `prop:summed-factors`, "A step"), for small couplings. -/
theorem forSmall_count (D : ThresholdData) (A : ℕ) {e : ℝ} (he : 0 < e) : ForSmall D fun s C => ∀ n ≤ C.k, 2 ^ A * Real.exp (-logInv (s.ĝ n) ^ e) ≤ 1 := by
  obtain ⟨γ₅, hγ₅, hγ1, H⟩ := exists_gamma_of_eventually ((tendsto_rpow_atTop he).eventually_ge_atTop (Real.log (2 ^ A)))
  refine ⟨γ₅, hγ₅, hγ1, fun γ hγ hγ5 {s C} hs n hn ↦ ?_⟩
  have h1 := H _ (hs.ĝ_pos n hn) ((hs.ĝ_le n hn).trans hγ5)
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
  exact (Real.log_le_iff_le_exp (by positivity)).1 h1

variable [ConnectedSpace G.carrier]

/-- **The conditions of `prop:summed-factors` for small couplings** (Core). The constants of `thm:minimiser` and of the comparison of minimal configurations are given; the numbers `c_⋆` and `C_𝖲` do not depend on `γ`. The conclusion of
`lem:second-class-factor` is the hypothesis on the components of the second class. -/
theorem HasSupportMovedMinimiser.exists_forSmall_isSummedSystem {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {Kd : BackgroundFieldNumbers} {eMc : ℕ} {c₉ B₈ c₁₀ C₁₄ : ℝ} (hL28 : 28 ≤ L)
    (hK : K.IsMinimalOrbit hr hG) (hS : HasSupportMovedMinimiser K hr hG Kd)
    (hMc : L * K.R₂ * K.M₁ ≤ L ^ eMc) (hc : K.IsFreeDataConstants hr hG eMc c₉ B₈) (hcl : K.IsCriticalClosedConstants hr hG eMc c₉) (hb : K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀ C₁₄) {Q : LocalisedBackgroundConstants}
    (hQ : K.TwoMinimisersComparison hr hG eMc Kd Q) (hsum : summationR1 L (1 / 2) (Q.δ₂ / 2) ≤ 27 * (L : ℝ) ^ eMc) {cb δb Cb : ℝ} (hcb : 0 < cb) (hδb : 0 < δb) (hCb : 0 ≤ Cb)
    (hbond : K.BondComparison hr hG eMc cb δb Cb) {cs cc ϱ : ℝ} (hcs : 0 < cs) (hcc : 0 < cc) (hcoer : K.IsStageCoerciveConstant hr hG cs cc ϱ) (hϱ : ϱ ≤ ((27 * L ^ eMc : ℕ) : ℝ))
    {s' : ℕ} {cB B : ℝ} (hB : IsPlaquetteBallConstants hG L s' cB B) (hsM : s' * L ≤ 27 * L ^ eMc)
    {cl Cα δl : ℝ} (hlp : K.IsLargePlaqDataConstants hr hG eMc cl Cα δl) {Q' : LocalisedBackgroundConstants} {c₀ Cα' δ' : ℝ} (hcomp : K.IsLayerComparisonConstants hr hG eMc c₀ Cα' δ')
    (hQ' : K.IsLocalisedBackgroundConstants hr hG eMc Q') (hCα' : 0 ≤ Cα') (hδ' : 0 < δ') (ha₁ : 0 < K.a₁v) (Kc : StepConsts G) :
    ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ aStar : ℝ, 0 < aStar → aStar ≤ a₀ → 2 * aStar ≤ c₀ → ∀ (eM : ℕ) (γ₀ C₄ : ℝ), 0 < γ₀ → 0 ≤ C₄ → K.IsDeviationActionBound hr hG Q' γ₀ C₄ aStar eM →
    ∀ (D : ThresholdData) (M : ℕ), 1 ≤ M → summationR1 L (1 / 2) Q'.δ₂ ≤ 27 * (M : ℝ) → 0 ≤ D.q₀ → D.q₁ = D.q₀ → 18 * D.r + 1 < 2 * D.p₁ →
    ∀ E₁ β' B₀ κ κ₀ E₀c cθ ch K₁ : ℝ, 0 ≤ E₁ → 0 ≤ B₀ → 0 < β' → 8 < κ₀ → 0 ≤ E₀c → 0 < K₁ → K₁ ≤ 1 →
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∃ CS₀ : ℝ, 0 ≤ CS₀ ∧ ∀ cstar CS : ℝ, 0 < cstar → cstar ≤ c₁ → CS₀ ≤ CS → ForSmall D fun s C => ∀ (hL : 28 ≤ C.L) (hCL : C.L = L), C.M = M → C.eM = eM → s.κs ≤ 1 / 4 → (∀ i ≤ C.k, 516 * C.M * C.R i * C.L ^ i ≤ C.size) →
      ∀ Φ : StepFrame C G, (⟨Φ.c.r, Φ.c.minimiser⟩ : Σ r, MinimiserConstants G r C.L) = ⟨r, hCL ▸ K⟩ → Φ.c.eMc = eMc → Φ.c.eMc ≤ C.eM₂ → Φ.c.historyTests.UsesMeanTransports → Φ.IsFor s κ κ₀ E₀c cθ ch → Φ.c.B₀ = B₀ → Φ.K₁ = K₁ →
        (∀ j ≤ C.k, Φ.δd j ≤ Φ.c.historyTests.newDataConstant (max (s.ε j) (D.admissibleConstants.cascadeThreshold C.L s.ĝ j))) →
        ∀ (op : ℕ → ROperationParams) (β M₀ : ℝ), s.κs ≤ β / 4 → Φ.IsOperationNumbers op D β M₀ aStar → ∀ (s₀ : LumpedNumbers), s₀.smallness = c₉ * (C.M : ℝ)⁻¹ ^ 10 → ∀ (heM₁ : Φ.c.minimiser.eM₁ ≤ C.mT + C.k),
        (∀ (n : ℕ) (hk : n < C.k) (𝓡 : Φ.Run op hL s₀ Kc n hk.le) (ϱ ϱ' : IndexedDensity C G (n + 1) hk) (w : ℕ), 𝓡.IsNext hk ϱ → Φ.IsOperationOf hL Kc op s₀ ϱ ϱ' → Φ.IsConstructed w ϱ' →
          (∀ j (hj : j ≤ n), Φ.HasFactorBounds op Kc heM₁ E₁ β' ⟨cstar, 2 * D.p₁ - 14 * D.r, CS, 4 * D.r + 1⟩ (𝓡.after j hj) (𝓡.clocks j hj)) → 𝓡.HasSecondClassFactors heM₁ E₁ β' cstar (2 * D.p₁ - 14 * D.r) ϱ ϱ') →
        Φ.IsSummedSystem op hL s₀ Kc heM₁ E₁ β' ⟨cstar, 2 * D.p₁ - 14 * D.r, CS, 4 * D.r + 1⟩ := by
  obtain ⟨a₀, ha₀, H⟩ := hS.exists_forSmall_isCreditSystem hL28 hK hMc hc hcl hb hQ hsum hcb hδb hCb hbond hcs hcc hcoer hϱ hB hsM hlp hcomp hQ' hCα' hδ' ha₁ Kc
  refine ⟨a₀, ha₀, fun aStar haS haa hac eM γ₀ C₄ hγ₀ hC₄ hdev D M hM hsum' hq₀ hq₁ hp E₁ β' B₀ κ κ₀ E₀c cθ ch K₁ hE₁ hB₀ hβ' hκ₀ hE₀c hK₁ hK₁1 ↦ ?_⟩
  have hr2 := D.two_le_r
  have hp₁ := D.p₁_lt
  obtain ⟨c₂, hc₂, CS₂, hCS₂, G₁⟩ := H aStar haS haa hac eM γ₀ C₄ hγ₀ hC₄ hdev D M hM hsum' hq₀ hq₁ hp E₁ β' B₀ κ κ₀ E₀c cθ ch K₁ hE₁ hB₀ hβ' hκ₀ hE₀c hK₁ hK₁1
  obtain ⟨c₁, hc₁, CS₁, hCS₁, G₂⟩ := forSmall_hasStepFactorBound hL28 hK hM hcomp hdev hQ' hCα' hδ' hγ₀ hC₄ haS hac ha₁ hsum' D (by linarith only [hr2, hp₁, hp]) hq₀ hq₁ Kc hE₁ hβ' hB₀ hκ₀ hE₀c hK₁ κ cθ ch
  refine ⟨min c₂ c₁, lt_min hc₂ hc₁, max CS₂ (CS₁ + 1), hCS₂.trans (le_max_left _ _), fun cstar CS hcs0 hcs1 hCS ↦ ?_⟩
  have G₁ := G₁ cstar CS hcs0 (hcs1.trans (min_le_left _ _)) ((le_max_left _ _).trans hCS)
  have G₂ := G₂ ⟨cstar, 2 * D.p₁ - 14 * D.r, CS - 1, 4 * D.r + 1⟩ hcs0.le (hcs1.trans (min_le_right _ _)) (show 2 * D.p₁ - 14 * D.r ≤ 2 * D.p₀ by linarith only [hr2, hp₁]) (show CS₁ ≤ CS - 1 by linarith only [(le_max_right _ _).trans hCS]) rfl
  have G₃ := forSmall_chain D (show 1 < L by omega) ⟨cstar, 2 * D.p₁ - 14 * D.r, CS, 4 * D.r + 1⟩ hcs0 rfl rfl hp
  have G₄ := forSmall_count D (L ^ 4 + 3 * M ^ 4) (show 0 < 4 * D.r + 1 by linarith only [hr2])
  refine (G₁.and (G₂.and (G₃.and G₄))).mono fun s C ⟨F₁, F₂, F₃, F₄⟩ hL hCL hCM hCeM hκs hsize Φ hΦK heMc hM₂ h𝔱 hΦ hΦB hΦK₁ hδd op β M₀ hκβ hop s₀ hs₀ heM₁ hsec ↦ ?_
  have hΦ' := F₁ hL hCL hCM hCeM hκs hsize Φ hΦK heMc hM₂ h𝔱 hΦ hΦB hΦK₁ hδd op β M₀ hκβ hop s₀ hs₀ heM₁ hsec
  exact { hΦ' with
    stepFactor_sub := fun n hk ↦ F₂ hCL hCM hCeM Φ hΦK heMc hM₂ h𝔱 hΦ hΦB hΦK₁ hδd op hop.aStar_eq heM₁ n hk
    chain := fun n hk hact ↦ by
      have h1 := F₃ hCL op (fun j hj N₀ N' h ↦ hop.depth j hj N₀ N' (by rw [hΦ.s_eq]; exact h)) n hk hact
      rw [← hΦ.s_eq] at h1
      have h2 := hΦ'.credit (n + 1) hk
      have h3 := hΦ'.stepCredit_nonneg hk
      have h4 := hΦ'.cubeCost_nonneg hk
      have h5 := mul_le_mul_of_nonneg_right (CreditData.rareFactor_le (C := C) (n + 1)) h4
      have h6 := mul_nonneg h3 (Nat.cast_nonneg (α := ℝ) (CreditData.maxClock C op (n + 1)))
      unfold CreditData.boxCredit
      linarith only [h1, h2, h3, h4, h5, h6]
    count := fun n hk ↦ by
      have h1 := F₄ n hk.le
      rw [← hCL, ← hCM, ← hΦ.s_eq] at h1
      exact h1 }

end CoreLean.WilsonLoop

end
