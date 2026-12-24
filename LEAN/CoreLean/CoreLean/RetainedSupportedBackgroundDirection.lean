module

public import CoreLean.RetainedSupportedInnerBackground
public import CoreLean.RetainedBackgroundDirection

@[expose] public section

/-! Directional estimates for the supported physical background. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SmallFieldBlocks
  BlockFormDirichlet BlockFormDirichlet.LayerBump PairConcrete LatticePaths Transports RelativeAverage
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "TorS" => Tor (ellT S.L S.mT)
local instance supportedDirectionDecEq (T : SeqDom) : DecidableEq (LBond T) := Classical.decEq _
local notation "singleDirection" => Pi.single (M := fun _ : LBond S => Mat)

/-- The bond summation, weighted field estimate and transported Hölder
estimate hold for the actual supported fixed-point background map. -/
theorem retained_supported_background_direction (hG : G.LieInput) (Ω : Set TorS) (U : Cfg)
    (V₀ : LBond S → Matˣ)
    (D : Forms → retainedLayerBonds S Ω → Mat)
    (F₀ : lieForms (n := SequenceAverages.N0 S) hG → Forms)
    {r δ βb B₆ B₆' : ℝ} (hδ : 0 < δ) (hB₆ : 0 ≤ B₆) (hB₆' : 0 ≤ B₆') (hβb : βb ≤ 1)
    (hPartition : (S.L : ℝ)^2 ≤ S.toDomSeq.RM)
    (hSum : (S.toContSeq).r1 (1 / 2) δ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hInner : RetainedSupportedInnerBackgroundAt hG Ω U V₀ D F₀ r δ βb B₆ B₆')
    (B : LBond S → Mat) (hB : ∀ c, B c ∈ G.lieC) (hBr : ‖B‖ ≤ r)
    (s : Finset (LBond S)) (b : LBond S → Mat) (hb : ∀ c, b c ∈ G.lieC) (hs : ∀ c ∉ s, b c = 0) :
    let K := fderiv ℂ (retainedSupportedComparisonSolution hG Ω U V₀ D F₀) B b
    let Cζ := 2^15 * (S.L : ℝ)^2
    let C_K := 768 * (S.L : ℝ)^3 * B₆' * (Cζ + 1) * (S.toContSeq).c1 (1 / 2) δ
    (∀ y : Bp S, ∑ c ∈ s, Real.exp (-δ * S.dF y.val (initialFine S c)) ≤
      8 * (S.toContSeq).c1 (1 / 2) δ * Real.exp (-(δ / 2) * retainedDirectionDistance S s y.val)) ∧
    (∀ y : Bp S, ∀ x : Fine, bc S.toDomSeq x = y.val →
      let a := sp S.L S.k (S.toDomSeq.sc y.val)
      a * ‖fun i => K i x‖ + a^2 * ‖fun i => retainedBackgroundGradient U K i x‖ ≤
        8 * B₆ * (S.toContSeq).c1 (1 / 2) δ *
          Real.exp (-(δ / 2) * retainedDirectionDistance S s y.val) * ‖b‖) ∧
    ∀ x x' : Fine, x ≠ x' → S.toDomSeq.sc x = S.toDomSeq.sc x' →
      Blocks.d1 x x' ≤ S.L ^ S.toDomSeq.sc x → ∀ γ, IsShortest x x' γ →
      ∀ β, 0 ≤ β → β ≤ βb → ∀ i,
      let j := S.toDomSeq.sc x
      let a := sp S.L S.k j
      a^2 * ((Blocks.d1 x x' : ℝ) / (S.L : ℝ)^j)^(-β) *
        ‖Ad (U.hol γ) (retainedBackgroundGradient U K i x') - retainedBackgroundGradient U K i x‖ ≤
          C_K * Real.exp (-(δ / 2) * retainedDirectionPairDistance S s x x') * ‖b‖ := by
  intro K Cζ C_K
  let A := fderiv ℂ (retainedSupportedComparisonSolution hG Ω U V₀ D F₀) B
  have hSingle (c : LBond S) (E : Mat) (hE : E ∈ G.lieC) :
      RetainedBackgroundDerivativeBounds U c δ βb B₆ B₆' ‖singleDirection c E‖
        (A (singleDirection c E)) := by
    have hMem (b : LBond S) : singleDirection c E b ∈ G.lieC := by
      by_cases he : b = c
      · subst b
        simpa only [Pi.single_eq_same] using hE
      · simp only [Pi.single_eq_of_ne he]
        exact (G.lieCSubmodule hG).zero_mem
    exact (hInner.2 B hB hBr).2.2.2.2 c _ hMem (fun b hb => by simp only [Pi.single_eq_of_ne hb])
  have hL : 1 ≤ (S.L : ℝ) := by exact_mod_cast Nat.one_le_of_lt S.Lpos
  have hRM' : (S.L : ℝ) ≤ S.toDomSeq.RM := (le_self_pow₀ hL (by norm_num : (2 : ℕ) ≠ 0)).trans hPartition
  have hRM : S.L ≤ S.R * S.L ^ S.mM := by
    rw [toDomSeq_RM] at hRM'
    exact_mod_cast hRM'
  exact ⟨retained_background_bond_summation S hδ hRM hSum s,
    retained_background_direction_values U hδ hB₆ hRM hSum A hSingle s b hb hs,
    fun x x' hx hxx hDist γ hγ β hβ hβ' i =>
      retained_background_direction_holder U hδ hB₆' hRM hPartition hSum A hSingle s b hb hs
        hβ hβ' (hβ'.trans hβb) x x' hx hxx hDist γ hγ i⟩

end

end CoreLean.RetainedVariational
