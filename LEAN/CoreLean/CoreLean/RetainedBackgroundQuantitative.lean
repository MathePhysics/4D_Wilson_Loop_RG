module

public import CoreLean.RetainedBackgroundResponseLine
public import CoreLean.RetainedBackgroundSecondDifferences
public import CoreLean.RetainedBackgroundDerivativeBounds

@[expose] public section

/-! The value and directional bounds of the physical background map. -/
namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators RetainedGauge
  WalkLocal PairConcrete SFBounds Filter Topology BlockFormDirichlet LatticeKappa
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Rows" => (LBond S → Mat)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Ω" => (Set.univ : Set (Tor (ellT S.L S.mT)))
local notation "Layer" => retainedLayerBonds S Ω
local notation "Lie[" hG "]" => lieCForms S hG
local notation "n[" U "," A "]" => landauFieldNorm U (fun _ => 1) A
local notation "n₃[" A "]" => landauValueNorm (fun _ => 1) (-3) A

private theorem background_weight_mono (w : Bp S → ℝ) {s t : ℝ}
    (h : s ≤ t) (hw : landauWeightOfRate s w) : landauWeightOfRate t w :=
  ⟨hw.1, fun y z => (hw.2 y z).trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right h (dB_nonneg S y z))) (hw.1 z).le)⟩

/-- The value and derivative constants from the common triple and current charts. -/
def retainedBackgroundNormConstants (N L : ℕ)
    (α ρ BGreen Ccur Ccf C₇ δ : ℝ) : ℝ × ℝ :=
  let H := (L : ℝ)^5 * Real.exp (6 * δ)
  let C_D := Ccur + 512 * N * (3 * ρ + 3 * α + ρ^2) * (L : ℝ)^5
  let C_Δ := C_D + BGreen * (4 * (L : ℝ)^2) + (60 * Real.sqrt N * α) * (L : ℝ)^5
  let D_D := Ccur + (512 * N * (3 * (2 * ρ) * (2 * ρ) + 3 * (2 * ρ) * α + (2 * ρ)^3) / ρ) * H
  let D_Δ := D_D + BGreen * (4 * (L : ℝ)^2 * Real.exp (6 * δ)) + (60 * Real.sqrt N * α) * H
  let P := C₇ * (2 * Ccf * Real.exp (δ * (24 * (L : ℝ) + 2)))
  (max ((1 + C_D + C_Δ) * (C₇ * Ccf)) (max (2 * P) (D_D * P + D_Δ * P)), 2 * P)

/-- All fluctuation bounds on the common physical chart, including the
second differences of the field and each single-bond derivative. -/
theorem retained_background_quantitative_fluctuation (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (U : Cfg)
    {α ρ r R δ θ χ β Ccur Ccf C₇ BGreen rg αMax : ℝ}
    (hα : 0 ≤ α) (hαMax : α ≤ αMax) (hρ : 0 < ρ) (hr : 0 < r) (hR : 0 < R)
    (hδ : 0 ≤ δ) (hδθ : δ ≤ θ) (hδχ : δ ≤ χ) (hδg : δ ≤ rg / 8)
    (hCcur : 0 ≤ Ccur) (hCcf : 0 ≤ Ccf) (hC₇ : 0 ≤ C₇) (hBg : 0 ≤ BGreen)
    (hαs : α ≤ 1 / (48 * Real.sqrt N)) (hρs : 2 * ρ ≤ 1 / (48 * Real.sqrt N))
    (hU : RegularField S hG U α) (hGreen : RetainedGlobalGreenClaims hG Ω U rg BGreen)
    (hRM : 8 * (S.L : ℝ)^2 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hRM' : 27 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (V₀ : LBond S → Matˣ) (hChart : RetainedBackgroundConstraintAt V₀ r Ccf)
    (φ : Rows → Forms) (hφ₀ : φ 0 = 0) (Ψ : (Layer → Mat) → Forms)
    (hPhase : ∀ B : Rows, ‖B‖ < r → (∀ c, B c ∈ G.lieC) →
      AnalyticAt ℂ φ B ∧ InLandauGauge S hG Ω U (φ B) ∧ ∀ i x, φ B i x ∈ G.lieC)
    (hData : ∀ B : Rows, ‖B‖ < r → (∀ c, B c ∈ G.lieC) →
      ∀ c, retainedBackgroundConstraint V₀ B c ∈ G.lieC)
    (hTriple : ∀ B : Rows, ‖B‖ < r → (∀ c, B c ∈ G.lieC) →
      let b := retainedBackgroundRestrict (retainedBackgroundConstraint V₀ B)
      φ B = Ψ b ∧ AnalyticAt ℂ Ψ b ∧
      retainedTripleResponseNorm U (fun _ => 1) β (Ψ b) ≤
        C₇ * retainedLinearisingLayerNorm Ω (fun _ => 1) b ∧
      ∀ w : Bp S → ℝ, landauWeightOfRate θ w → ∀ ν : Layer → Mat, (∀ c, ν c ∈ G.lieC) →
        retainedTripleResponseNorm U w β (fderiv ℂ Ψ b ν) ≤ C₇ * retainedLinearisingLayerNorm Ω w ν)
    (hSmall : (S.L : ℝ)^2 * (C₇ * (Ccf * r)) ≤ ρ)
    (hCurrentSmall : C₇ * (Ccf * r) < R)
    (Jhat : Lie[hG] → Forms)
    (hJ : ∀ A : Lie[hG], n[U,A.val] ≤ R → AnalyticAt ℂ Jhat A)
    (hJid : ∀ B : Rows, ‖B‖ < r → (∀ c, B c ∈ G.lieC) →
      Jhat (retainedBackgroundLieCompress hG (φ B)) =
        current (aC S) hG (AverageHolo.moveC U (aC S • φ B)))
    (hJlip : ∀ w : Bp S → ℝ, landauWeightOfRate χ w → ∀ A B : Lie[hG],
      n[U,A.val] ≤ R → n[U,B.val] ≤ R →
      landauValueNorm w (-3) (Jhat A - Jhat B) ≤ Ccur * landauFieldNorm U w (A.val - B.val)) :
    let C := retainedBackgroundNormConstants N S.L αMax ρ BGreen Ccur Ccf C₇ δ
    ∀ B : Rows, ‖B‖ ≤ r / 2 → (∀ c, B c ∈ G.lieC) →
      let A := φ B
      n[U,A] + n₃[Ds2 (aC S) U (D1 (aC S) U A)] + n₃[fun i => Lap (aC S) U (A i)] ≤ C.1 * ‖B‖ ∧
      ∀ c' : LBond S, ∀ ΔB : Rows, (∀ c, ΔB c ∈ G.lieC) → (∀ c ≠ c', ΔB c = 0) →
        RetainedBackgroundDerivativeBounds U c' δ β C.1 C.2 ‖ΔB‖ (fderiv ℂ φ B ΔB) := by
  intro C B hBn hBL
  let A := φ B
  let b := retainedBackgroundRestrict (retainedBackgroundConstraint V₀ B)
  let A' := retainedBackgroundLieCompress hG A
  have hBr : ‖B‖ < r := hBn.trans_lt (half_lt_self hr)
  obtain ⟨hφ,hGauge,hLie⟩ := hPhase B hBr hBL
  obtain ⟨hEq,hΨ,hResp₀,hResp⟩ := hTriple B hBr hBL
  have hAn : n[U,A] ≤ C₇ * (Ccf * ‖B‖) := by
    have h := (retainedTripleResponseNorm_field_le U (fun _ => 1) (fun _ => zero_lt_one) β (Ψ b)).trans hResp₀
    rw [← hEq] at h
    exact h.trans (mul_le_mul_of_nonneg_left
      (retained_background_constraint_layer_norm V₀ hCcf hChart B hBr.le) hC₇)
  have hAn' : n[U,A] ≤ C₇ * (Ccf * r) := hAn.trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hBr.le hCcf) hC₇)
  have hSmall' : (S.L : ℝ)^2 * n[U,A] ≤ ρ := (mul_le_mul_of_nonneg_left hAn' (sq_nonneg _)).trans hSmall
  have hAp : A'.val = A := retainedBackgroundLieCompress_eq hG A hLie
  have hApn : n[U,A'.val] < R := by rw [hAp]; exact hAn'.trans_lt hCurrentSmall
  have hCur0 : Jhat 0 = current (aC S) hG U := by
    have h := hJid 0 (by simpa using hr) (fun _ => G.lie_subset_lieC G.zero_mem_lie)
    rw [hφ₀, map_zero, smul_zero, RelativeAverage.moveC_zero] at h
    exact h
  have hZeroN : n[U,(0 : Forms)] ≤ R := by
    unfold landauFieldNorm
    apply max_le <;> apply landauValueNorm_le
    · intro i x
      simpa using hR.le
    · intro i x
      simpa [Dfw, Ad] using hR.le
  have hW1 : landauWeightOfRate (S := S) χ (fun _ => 1) := by
    constructor
    · exact fun _ => zero_lt_one
    · intro y z
      simpa only [mul_one] using Real.one_le_exp_iff.2
        (mul_nonneg (hδ.trans hδχ) (dB_nonneg S y z))
  have hCurrent : n₃[current (aC S) hG (AverageHolo.moveC U (aC S • A)) - current (aC S) hG U] ≤ Ccur * n[U,A] := by
    have h := hJlip (fun _ => 1) hW1 A' 0 hApn.le hZeroN
    have hAt : Jhat A' = current (aC S) hG (AverageHolo.moveC U (aC S • A)) := hJid B hBr hBL
    change n₃[Jhat A' - Jhat 0] ≤ Ccur * n[U,A'.val - (0 : Forms)] at h
    rw [hAt, hCur0, sub_zero, hAp] at h
    exact h
  have hSecond := retained_background_second_difference_values hG hGc hconn U A hLie hGauge hα hρ
    (by linarith only [hδ,hδg]) hαs hρs hU hRM hSmall' hCurrent hGreen
  refine ⟨?_,?_⟩
  · let X := Ccur + 512 * (N : ℝ) * (3 * ρ + 3 * α + ρ^2) * (S.L : ℝ)^5
    let Y := X + BGreen * (4 * (S.L : ℝ)^2) + (60 * Real.sqrt N * α) * (S.L : ℝ)^5
    let X' := Ccur + 512 * (N : ℝ) * (3 * ρ + 3 * αMax + ρ^2) * (S.L : ℝ)^5
    let Y' := X' + BGreen * (4 * (S.L : ℝ)^2) + (60 * Real.sqrt N * αMax) * (S.L : ℝ)^5
    have hx : X ≤ X' := by unfold X X'; gcongr
    have hy : Y ≤ Y' := by unfold Y Y'; gcongr
    have hXY : 0 ≤ 1 + X' + Y' := by
      have := hα.trans hαMax
      unfold X' Y'
      positivity
    have hn := landauFieldNorm_nonneg U (fun _ => 1) (fun _ => zero_le_one) A
    calc
      _ ≤ n[U,A] + X * n[U,A] + Y * n[U,A] := add_le_add (add_le_add le_rfl hSecond.1) hSecond.2
      _ ≤ (1 + X' + Y') * n[U,A] := (add_le_add (add_le_add le_rfl
        (mul_le_mul_of_nonneg_right hx hn)) (mul_le_mul_of_nonneg_right hy hn)).trans_eq (by ring)
      _ ≤ ((1 + X' + Y') * (C₇ * Ccf)) * ‖B‖ :=
        (mul_le_mul_of_nonneg_left hAn hXY).trans_eq (by ring)
      _ ≤ C.1 * ‖B‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
  · intro c' ΔB hΔLie hΔ
    let p (t : ℂ) := B + t • ΔB
    let K := fderiv ℂ φ B ΔB
    have hp : HasDerivAt p ΔB 0 := by
      simpa only [p, id_eq, one_smul] using ((hasDerivAt_id (0 : ℂ)).smul_const ΔB).const_add B
    have hp₀ : B = p 0 := by simp [p]
    have hNearby : ∀ᶠ t : ℂ in 𝓝 (0 : ℂ), ‖p t‖ < r ∧ (∀ c, p t c ∈ G.lieC) := by
      have hn : ‖p 0‖ < r := hp₀ ▸ hBr
      have h := hp.continuousAt.norm.eventually_lt continuousAt_const hn
      filter_upwards [h] with t ht
      exact ⟨ht, fun c => (G.lieCSubmodule hG).add_mem (hBL c) ((G.lieCSubmodule hG).smul_mem t (hΔLie c))⟩
    have hK : HasDerivAt (fun t => φ (p t)) K 0 := hφ.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hp hp₀
    have hNearPhase := hNearby.mono fun t ht => (hPhase (p t) ht.1 ht.2).2
    obtain ⟨hKG,hKL⟩ := retained_background_derivative_in_landau hG U (fun t => φ (p t)) K hK hNearPhase
    have hAnC := (hChart.2.1 B hBr.le).2.1
    have hLcb := retained_background_constraint_direction_lie hG V₀ B ΔB hAnC
      (hNearby.mono fun t ht => hData (p t) ht.1 ht.2)
    have hR := retained_background_response_on_line U V₀ φ Ψ hr hCcf hδ hC₇ hRM' hChart B ΔB hBn c' hΔ hφ
      (hNearby.mono fun t ht => (hTriple (p t) ht.1 ht.2).1) hΨ hLcb
      (fun w hw ν hν => hResp w (background_weight_mono w hδθ hw) ν hν)
    let w := retainedBackgroundDerivativeWeight δ c'
    let P := C₇ * (2 * Ccf * Real.exp (δ * (24 * (S.L : ℝ) + 2)))
    have hw := retained_background_derivative_weight δ hδ c'
    have hFirst : landauFieldNorm U w K ≤ P * ‖ΔB‖ :=
      (retainedTripleResponseNorm_field_le U w hw.1 β K).trans hR
    have hId : (fun t => current (aC S) hG (AverageHolo.moveC U (aC S • φ (p t)))) =ᶠ[𝓝 0]
        fun t => Jhat (retainedBackgroundLieCompress hG (φ (p t))) :=
      hNearby.mono fun t ht => (hJid (p t) ht.1 ht.2).symm
    have hpA : φ (p 0) = A := congrArg φ hp₀.symm
    have hD := retained_background_second_differences hG hGc hconn U (fun t => φ (p t)) K hK
      (by rw [hpA]; exact hLie) hKL hKG hα hρ hαs hρs hU hRM (by rw [hpA]; exact hSmall')
      (by rw [hpA]; exact hAn'.trans_lt hCurrentSmall) Jhat
      (by rw [hpA]; exact hJ A' hApn.le) hId w hδ hδg hw hCcur
      (fun X Y hx hy => hJlip w (background_weight_mono w hδχ hw) X Y hx hy) hGreen
    let E := (S.L : ℝ)^5 * Real.exp (6 * δ)
    let X := Ccur + (512 * N * (3 * (2 * ρ) * (2 * ρ) + 3 * (2 * ρ) * α + (2 * ρ)^3) / ρ) * E
    let Y := X + BGreen * (4 * (S.L : ℝ)^2 * Real.exp (6 * δ)) + (60 * Real.sqrt N * α) * E
    let X' := Ccur + (512 * N * (3 * (2 * ρ) * (2 * ρ) + 3 * (2 * ρ) * αMax + (2 * ρ)^3) / ρ) * E
    let Y' := X' + BGreen * (4 * (S.L : ℝ)^2 * Real.exp (6 * δ)) + (60 * Real.sqrt N * αMax) * E
    have hP : 0 ≤ P := by unfold P; positivity
    have hx : X ≤ X' := by unfold X X'; gcongr
    have hy : Y ≤ Y' := by unfold Y Y'; gcongr
    have hXX : 0 ≤ X' := by have := hα.trans hαMax; unfold X'; positivity
    have hYY : 0 ≤ Y' := by have := hα.trans hαMax; unfold Y'; positivity
    have hNK := landauFieldNorm_nonneg U w (fun y => (hw.1 y).le) K
    have hD2 : landauValueNorm w (-3) (Ds2 (aC S) U (D1 (aC S) U K)) ≤ (X' * P) * ‖ΔB‖ :=
      (hD.1.trans (mul_le_mul hx hFirst hNK hXX)).trans_eq (mul_assoc _ _ _).symm
    have hLap : landauValueNorm w (-3) (fun i => Lap (aC S) U (K i)) ≤ (Y' * P) * ‖ΔB‖ :=
      (hD.2.trans (mul_le_mul hy hFirst hNK hYY)).trans_eq (mul_assoc _ _ _).symm
    exact retained_background_derivative_bounds U hU.1 c' (norm_nonneg ΔB) hP
      (mul_nonneg hXX hP) (mul_nonneg hYY hP) (le_max_right _ _) le_rfl K hR hD2 hLap

end

end CoreLean.RetainedVariational
