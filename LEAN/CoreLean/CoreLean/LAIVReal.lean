module

public import CoreLean.SA2g
public import CoreLean.CubeCovGc
public import CoreLean.SS5
public import Mathlib.MeasureTheory.Integral.TorusIntegral

@[expose] public section

/-! # The moved pair of a real pair at a real form is real

BALABAN_CORE.tex, proof of `prop:localised-action`(iv), the constituents of the first kind: "for real `𝐀` the moved pair
is a real pair of `𝔘^c_j(X; α₀, α₁)`, because `𝐅(𝐔, 𝐀) = J(e^{ia₀𝐀}𝐔) − J(𝐔) − D^*_𝐔D_𝐔𝐀` by
`eq:current-expansion`". A pair is real if its configuration has its values in `G` and its second entry in `𝔤`. With
`ψ' = 0` the second entry of the moved pair is `𝐉 + D^*_𝐔D_𝐔𝐀 + 𝐅(𝐔, 𝐀) = 𝐉 + J(e^{ia₀𝐀}𝐔) − J(𝐔)` (the definition of
`Fcur`), and the current of a configuration with values in `G` has its values in `𝔤` (`current_mem_lie`): the
curvature is `a⁻²π Im U(∂p)` with `Im W` Hermitian for unitary `W` and `π` mapping the Hermitian matrices into `𝔤`
(`proj_mem_lie`), and `D^*_U` with `U` in `G` and a real spacing preserves `𝔤` (`Ad_mem_lie`).
* `curv_mem_lie`, `Dbw_mem_lie`, `current_mem_lie`, `movedPair_real`. -/

open Set

noncomputable section

namespace CoreLean

variable {N n : ℕ} [NeZero n] {G : GaugeGroup N}

/-- **The curvature of a configuration with values in `G` has its values in `𝔤`**, for a real spacing. -/
theorem curv_mem_lie (hG : G.LieInput) (r : ℝ) {U : Config N n} (hU : ∀ μ x, U μ x ∈ G.carrier) (μ ν : Fin 4)
    (x : Site n) : curv (r : ℂ) hG U μ ν x ∈ G.lie := by
  unfold curv
  have hp : plaq U μ ν x ∈ G.carrier := WalkFamilies.hol_mem_G G fun t _ => WalkFamilies.val_mem_G G hU t
  have hh := proj_mem_lie hG (imW_herm (G.unitary _ hp))
  have e : ((r : ℂ) ^ 2)⁻¹ = (((r ^ 2)⁻¹ : ℝ) : ℂ) := by push_cast; ring
  rw [e]
  exact G.smul_mem_lie hh _

/-- **`D^*_{U,μ}` with `U` in `G` and a real spacing preserves `𝔤`.** -/
theorem Dbw_mem_lie (hG : G.LieInput) (r : ℝ) {U : Config N n} (hU : ∀ μ x, U μ x ∈ G.carrier) (μ : Fin 4)
    {l : Form0 N n} (hl : ∀ x, l x ∈ G.lie) (x : Site n) : Dbw (r : ℂ) U μ l x ∈ G.lie := by
  unfold Dbw
  have h1 := G.Ad_mem_lie (WalkFamilies.val_mem_G G hU ⟨x, μ, false⟩) (hl (x - unit n μ))
  have h2 : Ad (U.val ⟨x, μ, false⟩) (l (x - unit n μ)) - l x ∈ G.lie := by
    rw [sub_eq_add_neg]; exact hG.add_mem _ h1 _ (G.neg_mem_lie (hl x))
  have e : (r : ℂ)⁻¹ = ((r⁻¹ : ℝ) : ℂ) := by push_cast; ring
  rw [e]
  exact G.smul_mem_lie h2 _

/-- **The current of a configuration with values in `G` has its values in `𝔤`**, for a real spacing. -/
theorem current_mem_lie (hG : G.LieInput) (r : ℝ) {U : Config N n} (hU : ∀ μ x, U μ x ∈ G.carrier) (μ : Fin 4)
    (x : Site n) : current (r : ℂ) hG U μ x ∈ G.lie := by
  unfold current Ds2
  refine Finset.sum_induction _ (· ∈ G.lie) (fun a b ha hb => hG.add_mem a ha b hb) G.zero_mem_lie
    fun ν _ => ?_
  split_ifs
  · exact Dbw_mem_lie hG r hU ν (fun y => curv_mem_lie hG r hU ν μ y) x
  · exact G.zero_mem_lie

namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceOperators RetainedGauge RetainedVariational PairConcrete LatticePaths


/-- **The moved pair of a real pair at a real form, with `ψ' = 0`, is real.** -/
theorem movedPair_real (S : SeqDom) (hG : G.LieInput) {X : Set (Tor (ellT S.L S.mT))}
    {q : PairOn (N := N) S X} (hq₁ : ∀ b, q.1 b ∈ G.carrier) (hq₂ : ∀ b, q.2 b ∈ G.lie)
    {A : Form1 N (SequenceAverages.N0 S)} (hA : ∀ μ x, A μ x ∈ G.lie) :
    (∀ b, (movedPair S hG q A 0).1 b ∈ G.carrier) ∧ (∀ b, (movedPair S hG q A 0).2 b ∈ G.lie) := by
  have hU : ∀ μ x, pairConfig S q μ x ∈ G.carrier := fun μ x => by
    show supportedConfigValue S (fineSet S X) q.1 μ x ∈ G.carrier
    unfold supportedConfigValue
    split_ifs
    · exact hq₁ _
    · exact G.carrier.one_mem
  have hexp : ∀ μ x, expU ((Complex.I * aC S) • A μ x) ∈ G.carrier := fun μ x => by
    rw [mul_smul]
    exact RetainedSmallField.expU_mem_of_lie (G.smul_mem_lie (hA μ x) (a0 S))
  refine ⟨fun b => ?_, fun b => ?_⟩
  · show expU (Complex.I • ((a0 S : ℂ) • A b.val.1 b.val.2)) * pairConfig S q b.val.1 b.val.2 ∈ G.carrier
    exact G.carrier.mul_mem (RetainedSmallField.expU_mem_of_lie (G.smul_mem_lie (hA _ _) (a0 S))) (hU _ _)
  · obtain ⟨⟨μ, x⟩, hb⟩ := b
    show movedSecond S hG (pairConfig S q) (formValue S X q.2) A 0 μ x ∈ G.lie
    have hD0 : D0 (aC S) (pairConfig S q) (0 : Form0 N (SequenceAverages.N0 S)) μ x = 0 := by
      simp [D0, Dfw, Ad]
    have e : movedSecond S hG (pairConfig S q) (formValue S X q.2) A 0 μ x =
        formValue S X q.2 μ x + (current (aC S) hG (expMul (aC S) A (pairConfig S q)) μ x +
          -current (aC S) hG (pairConfig S q) μ x) := by
      simp only [movedSecond, Fcur, hD0]; abel
    rw [e]
    have hJ : formValue S X q.2 μ x ∈ G.lie := by
      unfold formValue
      split_ifs <;> exact hq₂ _
    have hE : ∀ ν y, expMul (aC S) A (pairConfig S q) ν y ∈ G.carrier := fun ν y =>
      G.carrier.mul_mem (hexp ν y) (hU ν y)
    exact hG.add_mem _ hJ _ (hG.add_mem _ (current_mem_lie hG (a0 S) hE μ x) _
      (G.neg_mem_lie (current_mem_lie hG (a0 S) hU μ x)))

end RetainedSmallField
end CoreLean
