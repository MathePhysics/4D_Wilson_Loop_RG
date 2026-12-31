module

public import CoreLean.WilsonLoop.Core.StepTorusGeometry
public import CoreLean.WilsonLoop.Core.StepDensity
public import CoreLean.WilsonLoop.Core.OpenStepClass
public import CoreLean.WilsonLoop.Core.SmallMinimiserRoots
public import CoreLean.WilsonLoop.Core.CollectedStep
public import CoreLean.WilsonLoop.Core.StepClass

@[expose] public section

/-!
# The families of the step on the torus

Core, proof of `thm:step-density`: the regular terms of a density, over the reference sequence of a step, are the old terms of the step on the torus.

* `StepWorld.exists_regularTerms_torus`: the first family.
* `StepWorld.exists_termsOn_torus`: the second family, on the open classes.
* `StepWorld.exists_couplings_torus`: the couplings of the first family.
* `StepWorld.exists_step_torus`: the step of the first family, with `thm:small-field-step`.
* `StepWorld.exists_gain_torus`: the couplings and the step of both families, and the gain, with `thm:collected-step`.
-/

open Set Filter

open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices Blocks SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal MultiscaleAverages RetainedGauge RetainedUnit RetainedVariational RetainedSmallField PairConcrete
  WalkFamilies

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {Φ : StepFrame C G} {n : ℕ} {Rf : ∀ j (hj : j ≤ C.k), RTermFamily N (C.pi j hj)}

/-- The family `0` as regular terms with any bound. -/
def _root_.CoreLean.RetainedSmallField.zeroTermsOf {hG : G.LieInput} {S : SeqDom} (Q : PairSetting hG S) (j : ℕ) (α₀ α₁ κ : ℝ) {E₀ : ℝ} (hE₀ : 0 ≤ E₀) : RegularTerms Q j α₀ α₁ E₀ κ :=
  { zeroTerms Q j α₀ α₁ with
    bound := fun _ _ _ _ _ _ => (norm_zero).trans_le (mul_nonneg hE₀ (Real.exp_pos _).le) }

/-- **The first family over the reference sequence.** -/
theorem StepWorld.exists_regularTerms_torus (𝒲 : StepWorld Φ) (hk : n < C.k) {ϱ : Density C G n} (h : Φ.IsStepDensity Rf ϱ) :
    ∃ T : ∀ j, RegularTerms Φ.Q₀ j Φ.c.ᾱ₀ Φ.c.ᾱ₁ Φ.c.E₀ Φ.c.κ, ∀ j, 1 ≤ j → j ≤ n → (T j).E = regularTermFamily Φ.D₀ ϱ.couplings.E j := by
  have H : ∀ j, ∃ T : RegularTerms Φ.Q₀ j Φ.c.ᾱ₀ Φ.c.ᾱ₁ Φ.c.E₀ Φ.c.κ, 1 ≤ j → j ≤ n → T.E = regularTermFamily Φ.D₀ ϱ.couplings.E j := by
    intro j
    by_cases hj : 1 ≤ j ∧ j ≤ n
    · obtain ⟨hj1, hjn⟩ := hj
      obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      have hjk : i + 1 ≤ C.k := hjn.trans hk.le
      have hsp : Φ.Sp.regularPairs Φ.c (i + 1) hjk = fun F => pairSpace Φ.Pd (i + 1) ((C.pi (i + 1) hjk).unionSites F) Φ.c.ᾱ₀ Φ.c.ᾱ₁ Φ.c.ᾱ₀ := funext fun F => 𝒲.regularPairs_eq (i + 1) hjk hj1 F
      have h1 : (ϱ.couplings.E (i + 1) hjk).IsRegular G (fun F => pairSpace Φ.Pd (i + 1) ((C.pi (i + 1) hjk).unionSites F) Φ.c.ᾱ₀ Φ.c.ᾱ₁ Φ.c.ᾱ₀) Φ.c.E₀ Φ.c.κ := by
        rw [← hsp]
        exact h.isDensity.regular (i + 1) hjk hj1 hjn
      have h2 : (ϱ.couplings.E (i + 1) hjk).SumCovariant Φ.c.hG hjk Φ.Pd.setting.pair.P.aV0 (fun F => pairSpace Φ.Pd (i + 1) ((C.pi (i + 1) hjk).unionSites F) Φ.c.ᾱ₀ Φ.c.ᾱ₁ Φ.c.ᾱ₀) := by
        rw [← hsp]
        exact (h.isDensity.regular_sum (i + 1) hjk hj1 hjn).change_const (𝒲.smallMinimal_change hj1 hjk 𝒲.aV0_pos Φ.c.minimiser.a₀v_pos)
      obtain ⟨T, hT⟩ := (exists_regularTerms G Φ.c.hG G.isClosed_mats 𝒲.connected 𝒲.R₀ 𝒲.P₀ 𝒲.good 𝒲.L_half 𝒲.one_le_hL 𝒲.pairGrid).choose_spec.2 Φ.Pd Φ.D₀ 𝒲.L_eq 𝒲.numbers.P_eq
        (by have := 𝒲.block_le; rwa [← 𝒲.numbers.mc_eq] at this) 𝒲.ᾱ₀_pos.le 𝒲.ᾱ₁_pos (𝒲.pair_le₀.trans (min_le_left _ _)) (𝒲.pair_le₁.trans (min_le_left _ _)) Φ.c.hr 𝒲.pair_exp ϱ.couplings.E hjk h1 h2
      exact ⟨T, fun _ _ => hT⟩
    · exact ⟨zeroTermsOf Φ.Q₀ j _ _ _ 𝒲.E₀_pos.le, fun h1 h2 => absurd ⟨h1, h2⟩ hj⟩
  choose T hT using H
  exact ⟨T, hT⟩

/-- **The couplings of the first family** of a torus of the step. -/
theorem StepWorld.exists_couplings_torus (𝒲 : StepWorld Φ) (hk : n < C.k) {ϱ : Density C G n} (h : Φ.IsStepDensity Rf ϱ) (𝒯 : 𝒲.Torus n)
    (T : ∀ j, RegularTerms Φ.Q₀ j Φ.c.ᾱ₀ Φ.c.ᾱ₁ Φ.c.E₀ Φ.c.κ) (hT : ∀ j, 1 ≤ j → j ≤ n → (T j).E = regularTermFamily Φ.D₀ ϱ.couplings.E j) :
    ∃ 𝒞 : StepCouplings Φ.ref 𝒯.geo Φ.c.ᾱ₀ Φ.c.ᾱ₁ Φ.c.E₀, 𝒞.g = Φ.s.g n ∧ (∀ j, 𝒞.T j = (T j).toOldFamily) ∧ (∀ j, 𝒞.β j = ϱ.couplings.β j) ∧ 𝒞.ℓr = Φ.ℓr := by
  refine ⟨⟨Φ.s.g n, 𝒲.g_pos n hk.le, fun j => (T j).toOldFamily, ϱ.couplings.β, Φ.ℓr, ?_, fun j hj1 hjn hj => ?_⟩, rfl, fun _ => rfl, fun _ => rfl, rfl⟩
  · refine le_trans ?_ 𝒲.M_le_ℓr
    have h1 := Φ.D₀.toSeqDom.L_mul_sp_le_one hk
    have h2 : (49 : ℝ) ≤ C.L := by exact_mod_cast 𝒲.L_eq ▸ 𝒲.L49
    have h3 : 49 * sp C.L C.k n ≤ 1 := (mul_le_mul_of_nonneg_right h2 (Lattices.sp_pos C.L_pos n).le).trans h1
    have h4 : (0 : ℝ) ≤ ((C.L ^ C.eM : ℕ) : ℝ) := Nat.cast_nonneg _
    change 32 * (((C.L ^ C.eM : ℕ) : ℝ) * sp C.L C.k n) ≤ _
    have h6 : ((C.L ^ C.eM : ℕ) : ℝ) * (49 * sp C.L C.k n) ≤ ((C.L ^ C.eM : ℕ) : ℝ) * 1 := mul_le_mul_of_nonneg_left h3 h4
    have h7 : 0 ≤ ((C.L ^ C.eM : ℕ) : ℝ) * sp C.L C.k n := mul_nonneg h4 (Lattices.sp_pos C.L_pos n).le
    linarith only [h6, h7]
  · obtain ⟨T', hT', ch, hch⟩ := h.coefficient j hjn hj1
    exact ⟨ch, hch.1, fun P hP => hch.2 P (by rw [hT', ← hT j hj1 hjn]; exact hP)⟩

/-- **The step of the first family on the torus** (`thm:small-field-step`), with the cut-off `1[g‖A(b)‖ < ϑ_n]`. -/
theorem StepWorld.exists_step_torus (𝒲 : StepWorld Φ) (hk : n < C.k) (𝒯 : 𝒲.Torus n) (htriv : 𝒯.geo.D.U = fun _ _ => 1) (hε : 𝒯.geo.D.ε₁ = 0) (htor : 𝒯.geo.IsTorus)
    (𝒞 : StepCouplings Φ.ref 𝒯.geo Φ.c.ᾱ₀ Φ.c.ᾱ₁ Φ.c.E₀) (hg : 𝒞.g = Φ.s.g n) (T : ∀ j, RegularTerms Φ.Q₀ j Φ.c.ᾱ₀ Φ.c.ᾱ₁ Φ.c.E₀ Φ.c.κ) (hT : ∀ j, 𝒞.T j = (T j).toOldFamily)
    (hE : Φ.c.E₀ ≤ 𝒲.E₁) :
    (∀ j, ((𝒞.weaken 𝒲.E₀_pos hE).T j).IsFull) ∧ ∃ X₀ : FluctStep (𝒲.𝔫.withThreshold (5 / 3 * Φ.s.ϑ n)) 𝒯.geo (𝒞.weaken 𝒲.E₀_pos hE),
      (∀ b s, X₀.cut.χ b s = if s < Φ.s.ϑ n then 1 else 0) ∧ X₀.E₀new Φ.Q₀.Br 𝒲.Br_eq = 𝒲.E' ∧ StepTheorem X₀ (𝒲.pot hk) ∧ GainTheorem X₀ (𝒲.pot hk) ∧
        SelfReps 𝒯.geo Φ.c.ᾱ₀ Φ.c.ᾱ₁ := by
  have hϑ : 0 < Φ.s.ϑ n := by linarith only [𝒲.thr_pos n hk]
  have hfull : ∀ j, ((𝒞.weaken 𝒲.E₀_pos hE).T j).IsFull := fun j => by
    have h1 : (𝒞.T j).IsFull := by rw [hT j]; exact (T j).isFull
    exact ⟨h1.set_eq, h1.arg, h1.inv⟩
  let cut : StepCut (Bd 𝒯.geo.S n) (5 / 3 * Φ.s.ϑ n) :=
    { χ := fun _ s => if s < Φ.s.ϑ n then 1 else 0
      meas := fun _ => Measurable.ite measurableSet_Iio measurable_const measurable_const
      nonneg := fun _ s => by split_ifs <;> norm_num
      le_one := fun _ s => by split_ifs <;> norm_num
      one := fun _ s _ hs => ite_eq_left (by linarith only [hs, hϑ])
      zero := fun _ s hs => ite_eq_right (not_lt.2 (by linarith only [hs, hϑ])) }
  have hL : (𝒲.R₀.L : ℝ) = C.L := congrArg Nat.cast 𝒲.L_eq.symm
  obtain ⟨H1, H2⟩ := 𝒲.steps n (5 / 3 * Φ.s.ϑ n) (𝒲.thr_pos n hk) (𝒲.thr_le n hk)
  have hκ : 0 ≤ Φ.c.κ := 𝒲.κ_nonneg
  have h1 : c11n 𝒲.𝔫.cA 𝒲.E₁ Φ.c.κ 𝒲.R₀.L ((𝒲.R₀.L : ℝ) ^ C.eM) 𝒲.𝔫.C₁₀ 𝒲.𝔫.q * (5 / 3 * Φ.s.ϑ n) ≤ PolymerGrid.c7 * Real.exp (-3 * (11 / 10 * Φ.c.κ)) := by
    rw [hL]
    have h2 := 𝒲.thr_c11 n hk
    have hc : 0 < PolymerGrid.c7 := PolymerGrid.c7_pos
    have h3 : PolymerGrid.c7 * Real.exp (-3 * (5 / 4 * Φ.c.κ)) ≤ PolymerGrid.c7 * Real.exp (-3 * (11 / 10 * Φ.c.κ)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith only [hκ])) hc.le
    have h4 : 0 < PolymerGrid.c7 * Real.exp (-3 * (5 / 4 * Φ.c.κ)) := mul_pos hc (Real.exp_pos _)
    linarith only [h2, h3, h4]
  have h2 : Real.exp (-(5 / 3 * Φ.s.ϑ n / 𝒞.g) ^ (2 : ℕ) / c11n 𝒲.𝔫.cA 𝒲.E₁ Φ.c.κ 𝒲.R₀.L ((𝒲.R₀.L : ℝ) ^ C.eM) 𝒲.𝔫.C₁₀ 𝒲.𝔫.q) ≤ 5 / 3 * Φ.s.ϑ n := by
    rw [hL, hg]
    exact 𝒲.thr_exp n hk
  obtain ⟨X, hX⟩ := H1 𝒯.geo (𝒞.weaken 𝒲.E₀_pos hE) (bgArgs_of_isFull 𝒯.geo.OD hfull 𝒯.geo.D.U) (by rw [htor.Λ]; exact isInner_univ (htor.Ω _ le_rfl))
    (by rw [htor.Λ, bStarΛ_univ]; exact htor.bs) cut h1 h2
  have hχ : ∀ b, X.cut.χ b = fun s => if s < Φ.s.ϑ n then 1 else 0 := fun b => by rw [hX]
  obtain ⟨K1, K2, -, -, K3⟩ := H2 𝒯.geo _ X hfull htor rfl hε ⟨_, hχ⟩
  obtain ⟨K4, K5⟩ := K3 htriv fun b => by
    rw [hχ b]
    filter_upwards [MeasureTheory.compl_mem_ae_iff.2 (MeasureTheory.measure_singleton (Φ.s.ϑ n))] with t ht _
    rcases lt_or_gt_of_ne (show t ≠ Φ.s.ϑ n from ht) with h | h
    · exact continuousAt_const.congr (by filter_upwards [Iio_mem_nhds h] with s hs using (ite_eq_left hs).symm)
    · exact continuousAt_const.congr (by filter_upwards [Ioi_mem_nhds h] with s hs using (ite_eq_right (not_lt.2 (le_of_lt hs))).symm)
  exact ⟨hfull, X, fun b s => congrFun (hχ b) s, K1, K2, K4, K5⟩

/-- The family over the reference sequence of a sum of two families is the sum. -/
theorem regularTermFamily_add {R : ℕ} [NeZero R] {he : C.eM ≤ C.mT} (D : DomainSeq C.toScales C.eM he R) (E E' : (j : ℕ) → (hj : j ≤ C.k) → RegularFamily N (C.pi j hj) (C.cells j hj)) (j : ℕ) :
    regularTermFamily D (fun j hj => (E j hj + E' j hj)) j = fun X q z => regularTermFamily D E j X
        q z + regularTermFamily D E' j X q z := by
  have key : ∀ {ι : Type} {τ : Type} (f : ι → τ) (a b : ι → ℂ) (z : τ), Function.extend f (fun c => a c + b c) 0 z = Function.extend f a 0 z + Function.extend f b 0 z := by
    intro ι τ f a b z
    unfold Function.extend
    split_ifs
    · rfl
    · exact (add_zero (0 : ℂ)).symm
  funext X q z
  rcases j with _ | j
  · exact (add_zero (0 : ℂ)).symm
  by_cases hj : j + 1 ≤ C.k
  · simp only [regularTermFamily, dite_eq_left hj, CubeSystem.domainTerm]
    split_ifs with hX
    · exact key _ _ _ z
    · exact (add_zero (0 : ℂ)).symm
  · simp only [regularTermFamily, dite_eq_right hj]
    exact (add_zero (0 : ℂ)).symm

/-- **The second family over the reference sequence**, on the open classes. -/
theorem StepWorld.exists_termsOn_torus (𝒲 : StepWorld Φ) (hk : n < C.k) {ϱ : Density C G n} (h : Φ.IsStepDensity Rf ϱ) {j : ℕ} (hj : j + 1 ≤ n) :
    ∃ T : TermsOn Φ.Q₀ (j + 1) (Φ.openOver Rf (j + 1)) (Φ.c.Ec (j + 1)) Φ.c.κ, T.E = regularTermFamily Φ.D₀ ϱ.couplings.Ec (j + 1) := by
  have hjk : j + 1 ≤ C.k := hj.trans hk.le
  have h1 := h.second (j + 1) hjk (Nat.le_add_left 1 j) hj
  have h2 := h.second_sum j hjk hj
  exact ⟨termsOnOfRegularAlong (E := ϱ.couplings.Ec) (Q := Φ.Q₀) Φ.D₀ (hj := hjk) (𝔒 := Φ.openOver Rf (j + 1)) h1
    (h2.change_const (𝒲.smallMinimal_change (Nat.le_add_left 1 j) hjk 𝒲.aV0_pos Φ.c.minimiser.a₀v_pos)) fun F q U V hq hV =>
      (mem_torusOver_iff rfl (Φ.D₀.ef_preimage_toTorus ((C.pi (j + 1) hjk).unionSites F)) hV).2 hq, rfl⟩

/-- **The gain on the torus** (`thm:collected-step`): the couplings of the sum of the two families on the open classes, the step with these couplings, and the family of the gain on the open class of
the new scale. -/
theorem StepWorld.exists_gain_torus (𝒲 : StepWorld Φ) (hk : n < C.k) {ϱ : Density C G n} (h : Φ.IsStepDensity Rf ϱ) (𝒯 : 𝒲.Torus n)
    (𝒞 : StepCouplings Φ.ref 𝒯.geo Φ.c.ᾱ₀ Φ.c.ᾱ₁ Φ.c.E₀) (hℓ : 𝒞.ℓr = Φ.ℓr) (hβ : ∀ j, 𝒞.β j = ϱ.couplings.β j) (T : ∀ j, RegularTerms Φ.Q₀ j Φ.c.ᾱ₀ Φ.c.ᾱ₁ Φ.c.E₀ Φ.c.κ)
    (hT : ∀ j, 𝒞.T j = (T j).toOldFamily) (hTE : ∀ j, 1 ≤ j → j ≤ n → (T j).E = regularTermFamily Φ.D₀ ϱ.couplings.E j) (hE : Φ.c.E₀ ≤ 𝒲.E₁)
    (X₀ : FluctStep (𝒲.𝔫.withThreshold (5 / 3 * Φ.s.ϑ n)) 𝒯.geo (𝒞.weaken 𝒲.E₀_pos hE)) (hgain : GainTheorem X₀ (𝒲.pot hk)) (hself : SelfReps 𝒯.geo Φ.c.ᾱ₀ Φ.c.ᾱ₁) :
    ∃ 𝒞₁ : StepCouplings Φ.ref 𝒯.geo Φ.c.ᾱ₀ Φ.c.ᾱ₁ 𝒲.E₁, 𝒞₁.g = 𝒞.g ∧ (∀ j, 𝒞₁.β j = ϱ.couplings.β j + ϱ.couplings.βc j) ∧
      (∀ j, 1 ≤ j → j ≤ n → (𝒞₁.T j).E = regularTermFamily Φ.D₀ (fun j hj =>
          (ϱ.couplings.E j hj + ϱ.couplings.Ec j hj)) j) ∧
      (∀ j, 1 ≤ j → j ≤ n → (fun X => (𝒞₁.T j).dom.arg X) = moveArgs Φ.Q₀ j (min Φ.c.ᾱ₀ Φ.c.ᾱ₁) (pairClass Φ.Q₀ (min Φ.c.ᾱ₀ Φ.c.ᾱ₁) (Φ.collected Rf) j)) ∧
      (∀ j, 1 ≤ j → j ≤ n → (fun X => (𝒞₁.T j).dom.over X) = Φ.openOver Rf j) ∧
      (∀ j, 1 ≤ j → j ≤ n → ∀ X, ∀ p ∈ (𝒞₁.T j).dom.set X, ∃ U, (p, U) ∈ (𝒞₁.T j).dom.over X) ∧
      ∃ X₁ : FluctStep (𝒲.𝔫.withThreshold (5 / 3 * Φ.s.ϑ n)) 𝒯.geo 𝒞₁, X₁.cut = X₀.cut ∧
        ∃ Tg : TermsOn Φ.Q₀ (n + 1) (Φ.openOver Rf (n + 1)) (Φ.c.Ec (n + 1) / 2) (23 / 20 * Φ.c.κ),
          ∀ Z, IsLocDomain Φ.D₀.toSeqDom (n + 1) Z → Z.Nonempty → ∀ q U, (q, U) ∈ Φ.openOver Rf (n + 1) Z → ∀ z,
            Tg.E Z q z = gain (𝒢 := 𝒯.geo) X₀ X₁ (𝒲.pot hk) Φ.Q₀.Br 𝒲.Br_eq Z q z := by
  have hs := 𝒲.numbers.P_eq
  have hM : 2 * (27 + 𝒲.R₀.L) * 𝒲.R₀.L ^ 𝒲.ν.mc ≤ 𝒲.R₀.L ^ C.eM := 𝒲.L_eq ▸ 𝒲.block_le
  -- the open classes
  have hRf : ∀ j (hj : j ≤ C.k), 1 ≤ j → j < n + 1 → Φ.IsRFamily hj (Rf j hj) := fun j hj h1 h2 => h.rFamilies j hj h1 (Nat.lt_succ_iff.1 h2)
  have hO : OpenClassData 𝒯.geo.Q Φ.ρ Φ.r₀ Φ.r₁ Φ.cD Φ.roots Φ.roots (Φ.collected Rf) (n + 1) Φ.c.ᾱ₀ Φ.c.ᾱ₁ := 𝒲.classes.openClassData hk hRf
  obtain ⟨ε₃, hε₃, hmin⟩ : ∃ ε₃ : ℝ, 0 < ε₃ ∧ HasSmallMinimisers 𝒯.geo.Q Φ.criticalFields (n + 1) 𝒯.geo.step.lt_k ε₃ := by
    refine hasSmallMinimisers_layerRoots G Φ.c.hG G.isClosed_mats 𝒲.connected 𝒲.R₀ 𝒲.P₀ 𝒲.good Φ.D₀.toSeqDom Φ.Q₀ 𝒲.L_eq ((by norm_num : 4 ≤ 49).trans (𝒲.L49.trans 𝒲.L_eq.ge)) hs ?_ ?_ ?_
      (Nat.le_add_left 1 n) hk (fun l hl => 𝒲.αr_pos l (hl.trans hk)) (rootBases_support_univ Φ.c.minimiser Φ.c.hr Φ.c.hG Φ.nb Φ.ρ.Kreg Φ.ρ.reg Φ.D₀ hk)
    · rw [hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, 𝒲.numbers.layer_eq]
      exact 𝒲.ϱ_le
    · rw [𝒲.numbers.mc_eq]
      exact 𝒲.block_le
    · rw [hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, 𝒲.numbers.βd_eq]
      exact 𝒲.βd_le
  have h𝔠 : IsStepClass 𝒯.geo hO.termClass := hO.isStepClass G G.isClosed_mats 𝒲.connected 𝒲.good 𝒲.ϱ_le hM 𝒲.βd_le 𝒲.θr₀_pos hself hε₃
    (hmin.mono fun r hr => ⟨Φ.criticalFields_subset_roots hr, 𝒲.pn.criticalFields_regular r hr⟩)
  -- the second family
  obtain ⟨a, ha, ha1, hEa, haE⟩ := 𝒲.gain_le n hk
  have haE₀ : 0 ≤ a * Φ.c.E₀ := (mul_pos ha 𝒲.E₀_pos).le
  have H : ∀ j (hj : j ≤ n), ∃ Tc : TermsOn 𝒯.geo.Q j (hO.termClass j (Nat.le_succ_of_le hj)).over (a * Φ.c.E₀) Φ.c.κ, 1 ≤ j → Tc.E = regularTermFamily Φ.D₀ ϱ.couplings.Ec j := by
    intro j hj
    rcases j with _ | j
    · exact ⟨(zeroTermsOf Φ.Q₀ 0 Φ.c.ᾱ₀ Φ.c.ᾱ₁ _ haE₀).toTermsOn.mono fun X p hp => ((hO.termClass 0 (Nat.zero_le _)).rep X p.1 p.2 hp).elim fun A' h1 => ⟨p.2, A', h1⟩,
        fun h1 => absurd h1 (by norm_num)⟩
    · obtain ⟨Tc, hTc⟩ := 𝒲.exists_termsOn_torus hk h hj
      exact ⟨Tc.weaken (𝒲.Ec_nonneg _ (hj.trans hk.le)) (hEa _ (Nat.le_add_left 1 j) hj) le_rfl, fun _ => hTc⟩
  choose Tc hTc using H
  have href : ∀ j, 1 ≤ j → j ≤ n → ∀ hj : j ≤ 𝒯.geo.S.k, ∃ ch : ZoneChart 𝒯.geo.S 𝒯.geo.Q univ j hj,
      Cover.IsRefCoefficient Φ.ref.a₆ Φ.ref.C₂₀ Φ.ref.δ₆ Φ.ref.Ct Φ.ref.Cs 𝒯.geo.S 𝒯.geo.Q hj ch (secondFamily (𝔠 := hO.termClass) ha T Tc j) (ϱ.couplings.βc j / N) 𝒞.ℓr := by
    intro j hj1 hjn hj
    obtain ⟨T', hT', ch, hch⟩ := h.coefficientC j hjn hj1
    have h1 := IsRefCoefficient.weaken (𝒲.Ec_pos j hj hj1) hch (hEa j hj1 hjn)
    have e : (secondFamily (𝔠 := hO.termClass) ha T Tc j).E = T'.E := (congrArg OldFamily.E (secondFamily_eq hjn)).trans ((hTc j hjn hj1).trans hT'.symm)
    rw [hℓ]
    exact ⟨ch, h1.1, fun P hP => h1.2 P fun B₁ B₂ => (congrArg (fun E => polForm Φ.D₀.toSeqDom ch E B₁ B₂) e).symm.trans (hP B₁ B₂)⟩
  obtain ⟨-, H⟩ := (collected_step G Φ.c.hG G.isClosed_mats 𝒲.connected (𝒲.simple.simpleLie Φ.c.hG) 𝒲.R₀ 𝒲.P₀ 𝒲.good).choose_spec
  obtain ⟨hd, hl, h1, X₁, hX₁, K⟩ := H (𝒲.pot hk) 𝒲.ϱ_le hM 𝒲.βd_le 𝒲.ᾱ₀_pos 𝒲.ᾱ₁_pos 𝒲.ᾱ_le_collected.1 𝒲.ᾱ_le_collected.2
    (by have h2 := X₀.hκ; have h3 := Real.log_two_lt_d9; unfold kappaL at h2; linarith only [h2, h3]) 𝒞 T hT 𝒲.E₀_pos hE 𝒲.two_mul_le X₀ hgain 𝒲.κ_ge h𝔠 ha ha1 Tc ϱ.couplings.βc href
  have hκ : 0 ≤ Φ.c.κ := 𝒲.κ_nonneg
  have hκ₂ : 0 ≤ PolymerGrid.kappa2 := PolymerGrid.kappa2_nonneg
  have hsub : 23 / 20 * Φ.c.κ + PolymerGrid.kappa2 - PolymerGrid.kappa2 = 23 / 20 * Φ.c.κ := add_sub_cancel_right _ _
  have h5 : 23 / 20 * Φ.c.κ + PolymerGrid.kappa2 ≤ 5 / 4 * Φ.c.κ := by linarith only [𝒲.κ_ge]
  obtain ⟨Tg, -, hTg, -, -⟩ := K (κr := 23 / 20 * Φ.c.κ + PolymerGrid.kappa2) (by linarith only [hκ, hκ₂]) h5
    ((𝒲.thr_c11 n hk).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith only [h5])) PolymerGrid.c7_pos.le)) (e := 0) (E' := Φ.c.Ec (n + 1))
    ((zeroTermsOf Φ.Q₀ (n + 1) Φ.c.ᾱ₀ Φ.c.ᾱ₁ _ le_rfl).toTermsOn.mono fun X p hp => ((hO.termClass (n + 1) le_rfl).rep X p.1 p.2 hp).elim fun A' h1 => ⟨p.2, A', h1⟩)
    le_rfl (div_nonneg (𝒲.Ec_nonneg _ hk) zero_le_two) haE
  refine ⟨_, rfl, fun j => ?_, fun j hj1 hjn => ?_, fun j _ hjn => ?_, fun j _ hjn => ?_, fun j _ hjn X p hp => ?_, X₁, hX₁, Tg.weaken (mul_pos ha (Real.exp_pos _)).le haE hsub.ge,
    fun Z hZ hZ' q U hq z => hTg Z hZ hZ' q U hq z⟩
  · change 𝒞.β j + 1 * ϱ.couplings.βc j = _
    rw [hβ j, one_mul]
  · rw [regularTermFamily_add, ← hTE j hj1 hjn, ← hTc j hjn hj1]
    funext X q z
    have e1 : (𝒞.T j).E X q z = (T j).E X q z := congrFun (congrFun (congrFun (congrArg OldFamily.E (hT j)) X) q) z
    have e2 : (secondFamily (𝔠 := hO.termClass) ha T Tc j).E X q z = (Tc j hjn).E X q z := congrFun (congrFun (congrFun (congrArg OldFamily.E (secondFamily_eq hjn)) X) q) z
    change (𝒞.T j).E X q z + ((1 : ℝ) : ℂ) * (secondFamily (𝔠 := hO.termClass) ha T Tc j).E X q z = _
    rw [e1, e2, Complex.ofReal_one, one_mul]
  · change (stepDomain hO.termClass j).arg = _
    rw [stepDomain_eq hO.termClass hjn]
    rfl
  · change (stepDomain hO.termClass j).over = _
    rw [stepDomain_eq hO.termClass hjn]
    rfl
  · have e := stepDomain_eq hO.termClass hjn
    change p ∈ (stepDomain hO.termClass j).set X at hp
    change ∃ U, (p, U) ∈ (stepDomain hO.termClass j).over X
    rw [e] at hp ⊢
    exact hp

end CoreLean.WilsonLoop

end
