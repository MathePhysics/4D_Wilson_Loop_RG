module

public import CoreLean.WilsonLoop.Core.StepLocalisationChart
public import CoreLean.WilsonLoop.Core.StepSettingWalks

/-!
# The analytic chart on the background of a step

## Main definitions

* `LocalisationWalkConstants.threshold` controls the regularity of the step data.
* `StepLocalisationChart.AtBackground` identifies the grid, constants, quadruple and
  operator expansions of the chart.

## Main statements

* `LocalisationWalkConstants.Supplies.exists_chart` constructs the analytic chart of one step.
* `exists_analyticLocalisationChart` chooses its numbers uniformly in the step, at every walk
  exponent above a cutoff.

## Implementation notes

At positive order the support contains the whole first domain, so the background
of the step is the minimiser on the torus. Apply
the admissibility lemma after reblocking the new sequence at `M/L`
(`DomainSeq.IsStepSetting.isWalkStep_reblock`). This ensures
the strict size inequality even on the smallest allowed torus. The parameter grid
continues to use `M`, by `Label.localisationGrid_eq`.

## References

* Core `def:step-setting`, `lem:background-admissible`, `eq:background-admissible`,
  `prop:parameter-field`.
* [WL] `sec:localisation-expansion`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices WalkBridge WalkLocal WalkFamilies RetainedGauge RetainedUnit SequenceAverages

variable {N L : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  {C : CubeSystem} {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput}
  {K : MinimiserConstants G r L} {eMc n : ℕ} {H : HistoryTests C G}
  {ℓ : Label C n} {hk : n < C.k} {σ : ℓ.StepChoice hk} {κ ε₁ c : ℝ}
  {S : H.BoundaryChangeStep K.eM₁ K.R₂ σ}

namespace HistoryTests.BoundaryChangeStep.IsLocalisationSetting

/-- At positive order the step has the whole torus as support. Its minimiser is
therefore regular and critical on the new sequence, with the same bound after reblocking
(Core `def:step-setting`, `thm:minimiser`(i)–(ii)). -/
theorem regular_critical_background {D : RetainedSmallField.BlockSizeData}
    (h : S.IsLocalisationSetting K hr hG eMc D c κ ε₁) (hn : 1 ≤ n)
    {m : ℕ} (hm : m ≤ C.eM) :
    let A := (ℓ.step σ S.hLR).toDomainSeq.reblock m hm
    RegularField A.toSeqDom hG (S.background.toConfig.cast A.size_eq_N0) (K.B₃ * ε₁) ∧
    RetainedVariational.CriticalField A.toSeqDom hG (S.background.toConfig.cast A.size_eq_N0) := by
  have h1 : (ℓ.step σ S.hLR).toDomainSeq.Ω 1 = Finset.univ := by
    rw [Label.toDomainSeq_step_Ω, Function.update_of_ne (by omega), h.noLargeFields.Ω_eq_univ hn]
  have hW : S.W.sites = Finset.univ :=
    Finset.eq_univ_of_forall fun x ↦ S.W.Ω_one_subset (h1 ▸ Finset.mem_univ x)
  have hMc : C.L ≤ C.L ^ eMc := by
    have hm₁ := K.eM₁_le_of_mul_le (h.minimiserSetting.L_eq ▸ h.minimiserSetting.R₂_mul_M₁_le)
    have he : 1 ≤ eMc := by have := K.two_le_eM₁; omega
    simpa only [pow_one] using Nat.pow_le_pow_right C.L_pos he
  have hreg := h.isStepSetting.regularField_stepBackground hMc K.B₃_nonneg
    (h.isStepSetting.le_a₁v_of_one_le K.one_le_B₃) H.𝔱
  intro A
  unfold background stepMinimiser
  rw [hW]
  exact ⟨hreg, h.isStepSetting.criticalField_stepBackground hMc
    (h.isStepSetting.le_a₁v_of_one_le K.one_le_B₃) H.𝔱⟩

/-- Regularity of the new background after reblocking (Core `thm:minimiser`(i)). -/
theorem regularField_background {D : RetainedSmallField.BlockSizeData}
    (h : S.IsLocalisationSetting K hr hG eMc D c κ ε₁) (hn : 1 ≤ n)
    {m : ℕ} (hm : m ≤ C.eM) :
    let A := (ℓ.step σ S.hLR).toDomainSeq.reblock m hm
    RegularField A.toSeqDom hG (S.background.toConfig.cast A.size_eq_N0) (K.B₃ * ε₁) :=
  (h.regular_critical_background hn hm).1

end HistoryTests.BoundaryChangeStep.IsLocalisationSetting

namespace LocalisationWalkConstants

variable (W : LocalisationWalkConstants L)

/-- Regularity threshold for Core `eq:background-admissible`. The first term bounds
`α = B₃ε₁` by the cutoff for the boxes. The second, multiplied by `exp (-112κ)`,
makes `L³α` strictly smaller than the second entry radius. -/
def threshold (c : ℝ) (K : MinimiserConstants G r L) : ℝ :=
  min (c / K.B₃) (min W.γ₀ W.c₁₂ / ((L : ℝ) ^ 3 * K.B₃) / 2)

/-- The threshold in Core `eq:background-admissible` is positive for each `K`. -/
theorem threshold_pos (hc : 0 < c) (K : MinimiserConstants G r L) :
    0 < W.threshold c K := by
  have hL := W.hL
  have := K.B₃_pos
  have := W.c₁₂_pos
  have := W.γ₀_pos
  unfold threshold
  positivity

/-- The bound on `B₃ε₁` and the choice of `γ` in `𝔔_X` for the background of Core
`prop:parameter-field` and `eq:background-admissible`. -/
theorem regularity_le_and_exists_gamma (hc : 0 < c)
    (h : S.IsLocalisationSetting K hr hG eMc (W.data eMc) (W.threshold c K) κ ε₁) :
    K.B₃ * ε₁ ≤ c ∧ ∃ γ, 0 < γ ∧ γ ≤ W.γ₀ ∧ γ * Real.exp (112 * κ) ≤ W.c₁₂ ∧
      (L : ℝ) ^ 3 * (K.B₃ * ε₁) < γ := by
  have ht := W.threshold_pos hc K
  have hL := W.hL
  have hp := K.B₃_pos
  have hd : 0 < (L : ℝ) ^ 3 * K.B₃ := by positivity
  let b := min W.γ₀ W.c₁₂
  have hb : 0 < b := lt_min W.γ₀_pos W.c₁₂_pos
  have he := Real.exp_pos (-(112 * κ))
  refine ⟨?_, b * Real.exp (-(112 * κ)), mul_pos hb he, ?_, ?_, ?_⟩
  · rw [mul_comm]
    exact (le_div_iff₀ hp).mp ((h.le_threshold ht.le).trans (min_le_left _ _))
  · exact (mul_le_of_le_one_right hb.le
      (Real.exp_le_one_iff.2 (by linarith [h.one_le_κ₁]))).trans (min_le_left _ _)
  · rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    exact min_le_right _ _
  · rw [← mul_assoc]
    refine (mul_le_mul_of_nonneg_left h.le_mul_exp hd.le).trans_lt ?_
    rw [← mul_assoc]
    apply mul_lt_mul_of_pos_right _ he
    rw [mul_comm, ← lt_div_iff₀ hd]
    exact (min_le_right _ _).trans_lt (half_lt_self (div_pos hb hd))

end LocalisationWalkConstants

/-- The grid, numbers and expansions of the analytic chart needed at parameters one.
The identities for `H`, `H₀` and `G̃` are those of Core `prop:parameter-field`(i),
at precisely the quadruple of Core `lem:background-admissible`. -/
structure StepLocalisationChart.AtBackground {e R : ℕ} {S : H.BoundaryChangeStep e R σ}
    (D : StepLocalisationChart S hG κ)
    (W : LocalisationWalkConstants L) : Prop where
  /-- The grid `π_n` at the original block size `M`, with walks at `M_w`. -/
  grid : ∃ hw : W.w ≤ C.eM, D.toStepLocalisationGrid = ℓ.localisationGrid σ S.hLR le_rfl hw
  /-- The chart rate `θ = δ/4`, so `δ₅ = θ/2`. -/
  rate : D.θ = W.δ / 4
  /-- The radius coefficient `c₁₂` of Core `prop:parameter-field`. -/
  radius : D.c₁₂ = W.c₁₂
  /-- The field bound `C₁₉` of Core `eq:parameter-field`. -/
  bound : D.C₁₉ = W.C₁₉
  /-- The moved quadruple is `(U_{n+1}, 0, 0, J(U_{n+1}))`. -/
  quad : Quad.move (S := D.T) D.U D.v =
    Quad.ofPair (S.background.toConfig.cast D.size_eq)
      (current (PairConcrete.aC D.T) hG (S.background.toConfig.cast D.size_eq))
  /-- The expansions of `H`, `H₀` and `G̃` at this quadruple. -/
  expands : D.toParameterFieldData.Expands

/-- **The analytic chart of a positive-order step** ([WL] `sec:localisation-expansion`,
Core `prop:parameter-field`). Its real identification with the minimiser on the
ball of Core `prop:action-fluctuation` is a separate assertion. -/
theorem LocalisationWalkConstants.Supplies.exists_chart [ConnectedSpace G.carrier]
    {W : LocalisationWalkConstants L} (hf : W.Supplies hG) (ha : W.AdmitsBackground hG c)
    (hc : 0 < c) (hn : 1 ≤ n)
    (h : S.IsLocalisationSetting K hr hG eMc (W.data eMc) (W.threshold c K) κ ε₁) :
    ∃ D : StepLocalisationChart S hG κ, D.AtBackground W := by
  let A := (ℓ.step σ S.hLR).toDomainSeq.reblock (C.eM - 1) (Nat.sub_le C.eM 1)
  let R := A.toSeqDom
  have hL := h.minimiserSetting.L_eq
  have hblock : (W.data eMc).IsBlockSize κ (L ^ C.eM) := by
    rw [← congrArg (· ^ C.eM) hL]
    exact h.isBlockSize
  have hs : IsWalkStep L W.w 1 W.P.size.R_sf R n :=
    h.isStepSetting.isWalkStep_reblock hL hk (W.walkBlock_mul_le hblock)
  have hw : W.w ≤ C.eM - 1 := hs.mw_le_mM
  let g := ℓ.localisationGrid σ S.hLR (Nat.sub_le C.eM 1) hw
  have hprod : g.T.R * g.T.L ^ g.T.mM = 27 * L ^ C.eM := by
    rw [← hL]
    exact ℓ.localisationGrid_separation σ S.hLR (Nat.sub_le C.eM 1) hw
  have hRsf : W.P.size.R_sf ≤ g.T.R := hs.le_walkR hw (retained_base_cells hw)
  have hest := W.estimates (T := g.T) hL rfl hRsf hprod.ge h.one_le_κ₁ hblock
  have h10 : 10 * R.L ^ R.mM < R.L ^ R.mT :=
    (ℓ.step σ S.hLR).toDomainSeq.ten_mul_pow_lt_reblock (hL ▸ (by have := W.hL; omega))
      (by have := C.eM₂_add_two_le; omega)
  have hM : 12 ≤ g.T.L ^ g.T.mM := W.twelve_le_walkSeq hs hw
  have hR : 12 * g.T.L ≤ g.T.R := W.twelve_mul_le_walkSeq_R hs hw
  have hD : GridDirichlet g.T hM hR Set.univ := Or.inl rfl
  obtain ⟨hb, γ, hγ, hγ₀, hγc, hγb⟩ := W.regularity_le_and_exists_gamma hc h
  let U := S.background.toConfig.cast g.size_eq
  have hreg := h.regularField_background hn (Nat.sub_le C.eM 1)
  obtain ⟨hu, hadm⟩ := ha hs h10 hw hM hR hD U
    (mul_nonneg K.B₃_nonneg h.isStepSetting.nonneg) hb hreg hγb
  have hJ := current_lieC_of_G hG g.T G.isClosed_mats G.isConnected_carrier (U := U) hreg.1
  obtain ⟨E, hθ, hc₁₂, hC, hΦ, hexp⟩ := hf hs hw hest g.hmn
    (zero_le_one.trans h.one_le_κ₁) hγ hγ₀ hγc hM hR hD U _ hJ hu hadm
  let D : StepLocalisationChart S hG κ := {
    toStepLocalisationGrid := g, toParameterFieldData := E
    full := h.noLargeFields.isFull_oldSeq σ S.hLR (Nat.sub_le C.eM 1)
    config := congrArg Quad.U hΦ }
  have hwM := hw.trans (Nat.sub_le C.eM 1)
  have hg : g = ℓ.localisationGrid σ S.hLR le_rfl hwM :=
    ℓ.localisationGrid_eq σ S.hLR (Nat.sub_le C.eM 1) hw le_rfl hwM
  exact ⟨D, ⟨hwM, hg⟩, hθ, hc₁₂, hC, hΦ, hexp⟩

/-- Choose the numbers of the analytic chart at every sufficiently large walk
exponent, in particular at the common scale of Core `lem:nearby-critical`.
The threshold on the data may then depend on `K`, as in Core `eq:background-admissible`. -/
theorem exists_analyticLocalisationChart [ConnectedSpace G.carrier] (hr : G.IsLogRadius r)
    (hG : G.LieInput) (R₀ : SeqDom) (hL : 28 ≤ R₀.L) :
    ∃ w₀ : ℕ, ∀ w, w₀ ≤ w →
    ∃ (W : LocalisationWalkConstants R₀.L) (c : ℝ), W.w = w ∧ 0 < c ∧
      ∀ (K : MinimiserConstants G r R₀.L) (eMc : ℕ) {C : CubeSystem} {H : HistoryTests C G}
        {n : ℕ} {ℓ : Label C n} {hk : n < C.k} {σ : ℓ.StepChoice hk}
        (S : H.BoundaryChangeStep K.eM₁ K.R₂ σ) {κ ε₁ : ℝ}, 1 ≤ n →
        S.IsLocalisationSetting K hr hG eMc (W.data eMc) (W.threshold c K) κ ε₁ →
          ∃ D : StepLocalisationChart S hG κ, D.AtBackground W := by
  obtain ⟨w₁, ha⟩ := exists_admitsBackground hG R₀ hL
  obtain ⟨m, hm⟩ := exists_localisationWalkConstants_supplies hG R₀ hL
  refine ⟨max m w₁, fun w hw ↦ ?_⟩
  obtain ⟨W, rfl, hf⟩ := hm w ((le_max_left _ _).trans hw)
  obtain ⟨c, hc, hadm⟩ := ha W ((le_max_right _ _).trans hw)
  refine ⟨W, c, rfl, hc, ?_⟩
  intro K eMc C H n ℓ hk σ S κ ε₁ hn h
  exact hf.exists_chart hadm hc hn h

end CoreLean.WilsonLoop
