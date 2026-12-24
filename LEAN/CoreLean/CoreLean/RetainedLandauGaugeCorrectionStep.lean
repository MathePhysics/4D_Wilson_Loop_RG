module

public import CoreLean.RetainedLandauGaugeCorrectionAssembly

@[expose] public section

/-! The field budgets for one prefix of the Landau induction. -/

namespace CoreLean.RetainedGauge

open Lattices SeqDom SequenceAverages SequenceOperators SequenceIndex PairConcrete
  SFBounds SmallFieldBlocks WalkLocal
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N]
local notation "Fine[" S "]" => Site (SequenceAverages.N0 S)
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "Forms[" S "]" => Form1 N (SequenceAverages.N0 S)
local notation "Scalars[" S "]" => Form0 N (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ
local notation "Coarse[" S "]" => BPt S → Mat
local notation "logUnit" => fun W : GLN => LogM (W : Mat)

/-- On the last active layer the old field is bounded at the preceding scale.
The new weights therefore cost at most one factor of L for the field and two for its gradient. -/
theorem correctionPrefixInput_bounds (S : SeqDom) (m : ℕ) (U₀ : Cfg[S]) (A₁ : Forms[S])
    {β : ℝ}
    (hInput : ∀ j ≤ m, ∀ μ x, S.ef x ∈ S.Ω j →
      let a := sp S.L S.k (min j (m - 1))
      a * ‖A₁ μ x‖ ≤ β ∧ ∀ ν : Fin 4, a ^ 2 * ‖Dfw (aC S) U₀ ν (A₁ μ) x‖ ≤ β) :
    (∀ μ x, vectorBlockSpacing (S.truncate m) x * ‖A₁ μ x‖ ≤ (S.L : ℝ) * β) ∧
    (∀ μ ν x, vectorBlockSpacing (S.truncate m) x ^ 2 *
      ‖Dfw (aC S) U₀ ν (A₁ μ) x‖ ≤ (S.L : ℝ) ^ 2 * β) := by
  let T := S.truncate m
  have hBounds (μ : Fin 4) (x : Fine[S]) :
      vectorBlockSpacing T x * ‖A₁ μ x‖ ≤ (S.L : ℝ) * β ∧
      ∀ ν : Fin 4, vectorBlockSpacing T x ^ 2 *
        ‖Dfw (aC S) U₀ ν (A₁ μ) x‖ ≤ (S.L : ℝ) ^ 2 * β := by
    let j := T.toDomSeq.sc x
    let i := min j (m - 1)
    have hxT : T.ef x ∈ T.Ω j := T.ef_mem_sc x
    have hj : j ≤ m := by
      by_contra! h
      rw [show T.Ω j = ∅ from SeqDom.truncate_Ω_of_lt S h] at hxT
      exact hxT
    have hx : S.ef x ∈ S.Ω j := by
      rw [show T.Ω j = S.Ω j from SeqDom.truncate_Ω_of_le S hj] at hxT
      exact hxT
    have hj' : j ≤ i + 1 := by dsimp [i]; omega
    have hBudget := hInput j hj μ x hx
    have hSpacing : vectorBlockSpacing T x = sp S.L S.k j := by
      change a0 S * (S.L : ℝ) ^ j = _
      rw [sp, mul_comm]
    have hCompare : sp S.L S.k j ≤ (S.L : ℝ) * sp S.L S.k i := by
      rw [← SeqDom.sp_succ S.L S.k i]
      exact S.sp_mono hj'
    rw [hSpacing]
    constructor
    · calc
        _ ≤ ((S.L : ℝ) * sp S.L S.k i) * ‖A₁ μ x‖ :=
          mul_le_mul_of_nonneg_right hCompare (norm_nonneg _)
        _ = (S.L : ℝ) * (sp S.L S.k i * ‖A₁ μ x‖) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hBudget.1 (by positivity)
    · intro ν
      have hjPos : 0 < sp S.L S.k j := SeqDom.sp_pos S.Lpos j
      calc
        _ ≤ ((S.L : ℝ) * sp S.L S.k i) ^ 2 * ‖Dfw (aC S) U₀ ν (A₁ μ) x‖ :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hjPos.le hCompare 2) (norm_nonneg _)
        _ = (S.L : ℝ) ^ 2 * (sp S.L S.k i ^ 2 * ‖Dfw (aC S) U₀ ν (A₁ μ) x‖) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hBudget.2 ν) (sq_nonneg _)
  exact ⟨fun μ x => (hBounds μ x).1, fun μ ν x => (hBounds μ x).2 ν⟩

/-- The estimates required of a uniform bound on the initial amplitude. -/
def CorrectionRadiusControl (L : ℕ) (ρ B_R C_H C c : ℝ) : Prop :=
    ∀ β : ℝ, 0 ≤ β → β ≤ c →
      let r := 8 * (L : ℝ) ^ 4 * B_R * β
      0 ≤ r ∧ (L : ℝ) * β < ρ ∧ 2 * r ≤ ρ ∧
      4 * (L : ℝ) ^ 4 * B_R * β ≤ r / 2 ∧
      16 * (B_R * (32 * 2 ^ 12 * (L : ℝ) ^ 2) + (1 + B_R) * C_H * C) *
        ((L : ℝ) ^ 4 * β + 2 * r) ≤ 1

/-- A single smallness threshold works for every input field at the manuscript correction
radius. It depends only on the lattice scale and the constants of the two remainders. -/
theorem correctionRadius_choose (L : ℕ) {ρ B_R C_H C : ℝ} (hρ : 0 < ρ)
    (hBR : 0 ≤ B_R) (hCH : 0 ≤ C_H) (hC : 0 ≤ C) :
    ∃ c : ℝ, 0 < c ∧ CorrectionRadiusControl L ρ B_R C_H C c := by
  let q := 8 * (L : ℝ) ^ 4 * B_R
  let Csum := B_R * (32 * 2 ^ 12 * (L : ℝ) ^ 2) + (1 + B_R) * C_H * C
  let D := 1 + (L : ℝ) + 2 * q + 16 * Csum * ((L : ℝ) ^ 4 + 2 * q)
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hCsum : 0 ≤ Csum := by dsimp [Csum]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  let c := (min ρ 1 / 2) / D
  have hc : 0 < c := by
    apply div_pos
    · exact div_pos (lt_min hρ zero_lt_one) (by norm_num)
    · exact hD
  refine ⟨c, hc, fun β hβ hβc => ?_⟩
  have hScaled : D * β ≤ min ρ 1 / 2 := by
    have h := (le_div_iff₀ hD).mp hβc
    simpa only [mul_comm] using h
  have hρhalf : D * β ≤ ρ / 2 :=
    hScaled.trans (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
  have hOnehalf : D * β ≤ 1 / 2 :=
    hScaled.trans (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))
  have hT : 0 ≤ 16 * Csum * ((L : ℝ) ^ 4 + 2 * q) := by positivity
  have h₁ : (L : ℝ) ≤ D := by dsimp only [D]; linarith
  have h₂ : 2 * q ≤ D := by dsimp only [D]; linarith [Nat.cast_nonneg (α := ℝ) L]
  have h₃ : 16 * Csum * ((L : ℝ) ^ 4 + 2 * q) ≤ D := by
    dsimp only [D]
    linarith [Nat.cast_nonneg (α := ℝ) L]
  change 0 ≤ q * β ∧ (L : ℝ) * β < ρ ∧ 2 * (q * β) ≤ ρ ∧
    4 * (L : ℝ) ^ 4 * B_R * β ≤ (q * β) / 2 ∧
    16 * Csum * ((L : ℝ) ^ 4 * β + 2 * (q * β)) ≤ 1
  refine ⟨mul_nonneg hq hβ, ?_, ?_, ?_, ?_⟩
  · exact ((mul_le_mul_of_nonneg_right h₁ hβ).trans hρhalf).trans_lt (by linarith)
  · have h := (mul_le_mul_of_nonneg_right h₂ hβ).trans hρhalf
    linarith
  · dsimp only [q]
    exact le_of_eq (by ring)
  · calc
      _ = (16 * Csum * ((L : ℝ) ^ 4 + 2 * q)) * β := by ring
      _ ≤ D * β := mul_le_mul_of_nonneg_right h₃ hβ
      _ ≤ 1 := hOnehalf.trans (by norm_num)

/-- The quantitative correction and its residual on the same selected gauge parameter. -/
def RetainedLandauCorrectionWithResidualAt (S : SeqDom) {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (U₀ : Cfg[S]) (m : ℕ) (cₐ Cₐ : ℝ)
    (Y₂ : Forms[S] → Scalars[S] → Coarse[S.truncate m]) (Adm : (Fine[S] → GLN) → Prop) : Prop :=
  let T := S.truncate m
  ∀ (A₁ : Forms[S]) (u₁ : Site (SequenceAverages.N0 S) → GLN) (β : ℝ),
    0 ≤ β → β ≤ cₐ →
    (∀ μ x, A₁ μ x ∈ G.lie) → (∀ x, u₁ x ∈ G.carrier) →
    (∀ j ≤ m, ∀ μ x, S.ef x ∈ S.Ω j →
      let a := sp S.L S.k (min j (m - 1))
      a * ‖A₁ μ x‖ ≤ β ∧ ∀ ν : Fin 4, a ^ 2 * ‖Dfw (aC S) U₀ ν (A₁ μ) x‖ ≤ β) →
    Adm u₁ →
    InAxialGauge T .mean U₀ ((AverageHolo.moveC U₀ (aC S • A₁)).gauge u₁) →
    ∃ lam : Scalars[S],
      let A' := correctedField T U₀ A₁ lam
      let u' := fun x => expU (Complex.I • lam x)
      (∀ x, lam x ∈ G.lie) ∧ (∀ μ x, A' μ x ∈ G.lie) ∧
      Admissible T .mean U₀ (fun x => u₁ x * u' x) ∧
      (AverageHolo.moveC U₀ (aC S • A₁)).gauge (fun x => (u' x)⁻¹) =
        AverageHolo.moveC U₀ (aC S • A') ∧
      InLandauGauge T hG ΩD U₀ A' ∧
      (∀ x, ‖lam x‖ ≤ Cₐ * β) ∧
      (∀ μ x, vectorBlockSpacing T x * ‖D0 (aC S) U₀ lam μ x‖ ≤ Cₐ * β) ∧
      (∀ μ x, vectorBlockSpacing T x * ‖A' μ x‖ ≤ Cₐ * β) ∧
      ‖correctionDiamondMap T U₀ lam‖ ≤
        2 * ‖correctionDiamondMap T U₀ (correctionFixedPointMap T hG ΩD U₀ A₁ (Y₂ A₁) 0)‖

/-- The quantitative correction with the residual estimate implies the
original induction-step statement. -/
theorem RetainedLandauCorrectionWithResidualAt.toCorrection (S : SeqDom) {G : GaugeGroup N}
    (hG : G.LieInput) (ΩD : Set (Tor (ellT S.L S.mT))) (U₀ : Cfg[S]) (m : ℕ)
    (cₐ Cₐ : ℝ) (Y₂ : Forms[S] → Scalars[S] → Coarse[S.truncate m]) (Adm : (Fine[S] → GLN) → Prop)
    (hAdm : ∀ u, Admissible (S.truncate (m - 1)) .mean U₀ u → Adm u)
    (h : RetainedLandauCorrectionWithResidualAt S hG ΩD U₀ m cₐ Cₐ Y₂ Adm) :
    RetainedLandauCorrectionAt S hG ΩD U₀ m cₐ Cₐ := by
  intro A u β hβ hβc hLie hu hInput huAdm hAxial
  obtain ⟨lam, hL, hA, hAd, he, hGauge, hB₀, hB₁, hB₂, _⟩ :=
    h A u β hβ hβc hLie hu hInput (hAdm u huAdm) hAxial
  exact ⟨lam, correctedField (S.truncate m) U₀ A lam, hL, hA, hAd, he, hGauge, hB₀, hB₁, hB₂⟩
-- The fine lattice is definitionally the same on the prefix and on the original sequence.
/-- Assemble the exact retained statement of the induction step from the concrete
admissibility remainder. The smallness constant is uniform in the fields on the prefix. -/
theorem retainedLandauCorrectionAt_with_residual_of_admissibilityRemainder_at
    (S : SeqDom) (m : ℕ) {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (U₀ : Cfg[S])
    (Y₂ : Forms[S] → Scalars[S] → Coarse[S.truncate m]) (Adm : (Fine[S] → GLN) → Prop)
    {ρ B_R C_H C C_ap c_ap : ℝ}
    (hρs : ρ ≤ (2 : ℝ)⁻¹ ^ 14) (hBR : 0 ≤ B_R) (hCH : 0 ≤ C_H) (hC : 0 ≤ C)
    (hCap : 2 * (S.L : ℝ) + 16 * (S.L : ℝ) ^ 4 * B_R ≤ C_ap)
    (hRM : 8 * (S.L : ℝ) ^ 2 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hU : LatticeKappa.IsGField G U₀)
    (hW : let T := S.truncate m
      ∀ y ∈ detB T.toDomSeq, ∀ x ∈ Blk T.toDomSeq (T.toDomSeq.sc y) y,
      (Wf T U₀ y x : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hK0 : let T := S.truncate m
      SequenceSymmetry.UnitG' T hG
        (⟨fun _ => True, logUnit, U₀, 0, 1, T.ef ⁻¹' ΩD⟩ : Data T N))
    (hKD : let T := S.truncate m
      UnitMD T hG (⟨fun _ => True, logUnit, U₀, 0, 1, T.ef ⁻¹' ΩD⟩ : Data T N))
    (hOps : GaugeStepOperatorProperties (S.truncate m) hG ΩD U₀ B_R C_H)
    (hChoose : CorrectionRadiusControl S.L ρ B_R C_H C c_ap)
    (hY : let T := S.truncate m
      ∀ (A₁ : Forms[S]) (u₁ : Fine[S] → GLN) (β : ℝ),
      let K := (S.L : ℝ) * β
      let r := 8 * (S.L : ℝ) ^ 4 * B_R * β
      0 ≤ β → K < ρ → 2 * r ≤ ρ →
      (∀ μ x, A₁ μ x ∈ G.lie) → (∀ x, u₁ x ∈ G.carrier) →
      Adm u₁ →
      InAxialGauge T .mean U₀ ((AverageHolo.moveC U₀ (aC S • A₁)).gauge u₁) →
      (∀ μ x, vectorBlockSpacing T x * ‖A₁ μ x‖ ≤ K) →
      CorrectionConstraintRemainder T hG ΩD U₀ u₁ r K C (Y₂ A₁)) :
    RetainedLandauCorrectionWithResidualAt S hG ΩD U₀ m c_ap C_ap Y₂ Adm := by
  let T := S.truncate m
  intro A₁ u₁ β hβ hβc hLieA hu hInput hAdm hAxial
  let K := (S.L : ℝ) * β
  let r := 8 * (S.L : ℝ) ^ 4 * B_R * β
  obtain ⟨hr, hKρ, hrρ, hRad, hSmall⟩ := hChoose β hβ hβc
  obtain ⟨hA, hD⟩ := correctionPrefixInput_bounds S m U₀ A₁ hInput
  have hConstraint := hY A₁ u₁ β hβ hKρ hrρ hLieA hu hAdm hAxial hA
  have hAssembly := gaugeCorrectionAssembly_with_residual T hG ΩD U₀ A₁ u₁ (Y₂ A₁)
    hβ hr hC hBR hCH hRM hU hW hK0 hKD hLieA hA hD
    (le_of_lt (hKρ.trans_le hρs)) (hrρ.trans hρs) hRad hSmall hOps hConstraint
  obtain ⟨lam, ⟨hReal, hDiamond, hNewAdm, hGauge, hFieldReal, hExp, hField⟩, hResidual⟩ := hAssembly
  have hFieldCap : 2 * K + 2 * r ≤ C_ap * β := calc
    _ = (2 * (S.L : ℝ) + 16 * (S.L : ℝ) ^ 4 * B_R) * β := by dsimp [K, r]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hCap hβ
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hLamCap : r ≤ C_ap * β := by linarith
  exact ⟨lam, hReal.2, hFieldReal, hNewAdm, hExp, hGauge,
    fun x => (hDiamond.1 x).trans hLamCap,
    fun μ x => (hDiamond.2.1 μ x).trans hLamCap,
    fun μ x => (hField μ x).trans hFieldCap, hResidual⟩

/-- Assemble the original correction conclusion from the same retained proof. -/
theorem retainedLandauCorrectionAt_of_admissibilityRemainder_at
    (S : SeqDom) (m : ℕ) {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (U₀ : Cfg[S])
    (Y₂ : Forms[S] → Scalars[S] → Coarse[S.truncate m])
    {ρ B_R C_H C C_ap c_ap : ℝ}
    (hρs : ρ ≤ (2 : ℝ)⁻¹ ^ 14) (hBR : 0 ≤ B_R) (hCH : 0 ≤ C_H) (hC : 0 ≤ C)
    (hCap : 2 * (S.L : ℝ) + 16 * (S.L : ℝ) ^ 4 * B_R ≤ C_ap)
    (hRM : 8 * (S.L : ℝ) ^ 2 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hU : LatticeKappa.IsGField G U₀)
    (hW : let T := S.truncate m
      ∀ y ∈ detB T.toDomSeq, ∀ x ∈ Blk T.toDomSeq (T.toDomSeq.sc y) y,
      (Wf T U₀ y x : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hK0 : let T := S.truncate m
      SequenceSymmetry.UnitG' T hG
        (⟨fun _ => True, logUnit, U₀, 0, 1, T.ef ⁻¹' ΩD⟩ : Data T N))
    (hKD : let T := S.truncate m
      UnitMD T hG (⟨fun _ => True, logUnit, U₀, 0, 1, T.ef ⁻¹' ΩD⟩ : Data T N))
    (hOps : GaugeStepOperatorProperties (S.truncate m) hG ΩD U₀ B_R C_H)
    (hChoose : CorrectionRadiusControl S.L ρ B_R C_H C c_ap)
    (hY : let T := S.truncate m
      ∀ (A₁ : Forms[S]) (u₁ : Fine[S] → GLN) (β : ℝ),
      let K := (S.L : ℝ) * β
      let r := 8 * (S.L : ℝ) ^ 4 * B_R * β
      0 ≤ β → K < ρ → 2 * r ≤ ρ →
      (∀ μ x, A₁ μ x ∈ G.lie) → (∀ x, u₁ x ∈ G.carrier) →
      Admissible (S.truncate (m - 1)) .mean U₀ u₁ →
      InAxialGauge T .mean U₀ ((AverageHolo.moveC U₀ (aC S • A₁)).gauge u₁) →
      (∀ μ x, vectorBlockSpacing T x * ‖A₁ μ x‖ ≤ K) →
      CorrectionConstraintRemainder T hG ΩD U₀ u₁ r K C (Y₂ A₁)) :
    RetainedLandauCorrectionAt S hG ΩD U₀ m c_ap C_ap := by
  let Adm := Admissible (S.truncate (m - 1)) .mean U₀
  apply RetainedLandauCorrectionWithResidualAt.toCorrection _ _ _ _ _ _ _ Y₂ Adm (fun _ h => h)
  exact retainedLandauCorrectionAt_with_residual_of_admissibilityRemainder_at S m hG ΩD U₀ Y₂ Adm
    hρs hBR hCH hC hCap hRM hU hW hK0 hKD hOps hChoose hY

/-- Choose the common contraction radius and solve the retained induction step. -/
theorem retainedLandauCorrectionAt_of_admissibilityRemainder
    (S : SeqDom) (m : ℕ) {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (U₀ : Cfg[S])
    (Y₂ : Forms[S] → Scalars[S] → Coarse[S.truncate m])
    {ρ B_R C_H C C_ap : ℝ}
    (hρ : 0 < ρ) (hρs : ρ ≤ (2 : ℝ)⁻¹ ^ 14) (hBR : 0 ≤ B_R) (hCH : 0 ≤ C_H) (hC : 0 ≤ C)
    (hCap : 2 * (S.L : ℝ) + 16 * (S.L : ℝ) ^ 4 * B_R ≤ C_ap)
    (hRM : 8 * (S.L : ℝ) ^ 2 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hU : LatticeKappa.IsGField G U₀)
    (hW : let T := S.truncate m
      ∀ y ∈ detB T.toDomSeq, ∀ x ∈ Blk T.toDomSeq (T.toDomSeq.sc y) y,
      (Wf T U₀ y x : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hK0 : let T := S.truncate m
      SequenceSymmetry.UnitG' T hG
        (⟨fun _ => True, logUnit, U₀, 0, 1, T.ef ⁻¹' ΩD⟩ : Data T N))
    (hKD : let T := S.truncate m
      UnitMD T hG (⟨fun _ => True, logUnit, U₀, 0, 1, T.ef ⁻¹' ΩD⟩ : Data T N))
    (hOps : GaugeStepOperatorProperties (S.truncate m) hG ΩD U₀ B_R C_H)
    (hY : let T := S.truncate m
      ∀ (A₁ : Forms[S]) (u₁ : Fine[S] → GLN) (β : ℝ),
      let K := (S.L : ℝ) * β
      let r := 8 * (S.L : ℝ) ^ 4 * B_R * β
      0 ≤ β → K < ρ → 2 * r ≤ ρ →
      (∀ μ x, A₁ μ x ∈ G.lie) → (∀ x, u₁ x ∈ G.carrier) →
      Admissible (S.truncate (m - 1)) .mean U₀ u₁ →
      InAxialGauge T .mean U₀ ((AverageHolo.moveC U₀ (aC S • A₁)).gauge u₁) →
      (∀ μ x, vectorBlockSpacing T x * ‖A₁ μ x‖ ≤ K) →
      CorrectionConstraintRemainder T hG ΩD U₀ u₁ r K C (Y₂ A₁)) :
    ∃ c_ap : ℝ, 0 < c_ap ∧ RetainedLandauCorrectionAt S hG ΩD U₀ m c_ap C_ap := by
  obtain ⟨c_ap, hc, hChoose⟩ := correctionRadius_choose S.L hρ hBR hCH hC
  exact ⟨c_ap, hc, retainedLandauCorrectionAt_of_admissibilityRemainder_at S m hG ΩD U₀ Y₂
    hρs hBR hCH hC hCap hRM hU hW hK0 hKD hOps hChoose hY⟩

end

end CoreLean.RetainedGauge
