module

public import CoreLean.SS5
public import CoreLean.SS6m

@[expose] public section

/-! # `prop:space-stability`(ii), SS6n: the disc of the moved configuration

Proof of (ii), "A disc of configurations": "By the proof of (i) the moved configuration is
`e^{ia₀𝐀}𝐔 = e^{ia₀𝔷'}U` with `a‖𝔷' − A' − 𝐀‖_∞ ≤ C_Ψa₀‖A'‖_∞ a‖𝐀‖_∞ ≤ C_Ψα₁ρ`, so that `a‖𝔷' − A'‖_∞ ≤ 2ρ`, since
`2C_Ψα₁ ≤ 1`. For `τ ∈ ℂ` let `𝔷_τ ≔ A' + τ(𝔷' − A')` [...] `a‖𝔷_τ‖_∞ ≤ ½α₁ + 2|τ|ρ`." At the bonds of `X`,
`‖𝔷' − A' − 𝐀‖ ≤ 256a₀‖A'‖‖𝐀‖` (`psi_bond`, `C_Ψ = 256`), so `a_j‖𝔷' − A'‖ ≤ ρ + 256α₁ρ ≤ 2ρ` for `256α₁ ≤ 1`
(`moved_rep_difference`). The arithmetic of the last step of (ii), with `β = B₃L²α₀` and `ρ_B = C_mmKLα₁` and the
number `D = 8 + 2(13 + 3072N) + 64(1 + 2560N)(B + E)`, `ρ ≤ min{α₀, α₁}/D`, is `stability_arith`.
* `moved_rep_difference`, `stability_arith`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge MultiscaleAverages Logarithm BlockFormDirichlet BlockPaths WalkLocal

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **`a_j‖𝔷' − A'‖ ≤ 2ρ` at the bonds of `X`.** -/
theorem moved_rep_difference (hG : G.LieInput) (S : SeqDom) {X : Set (Tor (ellT S.L S.mT))} {j : ℕ}
    (A' : XBonds S X → Mat) (hA'l : ∀ b, A' b ∈ G.lieC) (A : Form1 N (SequenceAverages.N0 S))
    (hAl : ∀ μ x, A μ x ∈ G.lieC) {α₁ ρ : ℝ} (hz1 : sp S.L S.k j * sup1On S X (formValue S X A') ≤ α₁)
    (hA1 : sp S.L S.k j * sup1On S X A ≤ ρ) (hα : 256 * α₁ ≤ 1) (hρ : 32 * ρ ≤ 1) :
    ∀ μ x, x ∈ bondsOf (fineSet S X) μ →
      sp S.L S.k j * ‖formValue S X (movedRepForm S A' A) μ x - formValue S X A' μ x‖ ≤ 2 * ρ := by
  intro μ x hx
  have ha := a0_pos S
  have hsj := Lattices.sp_pos (k := S.k) S.Lpos j
  have haj : a0 S ≤ sp S.L S.k j := by
    have e : sp S.L S.k 0 = a0 S := by simp [sp, a0]
    rw [← e]; unfold sp; gcongr
    all_goals first | exact (eta_pos S.Lpos).le | exact_mod_cast S.Lpos | omega
  have pz : ‖formValue S X A' μ x‖ ≤ sup1On S X (formValue S X A') :=
    le_supOn (P := fun q : Fin 4 × Site (SequenceAverages.N0 S) => q.2 ∈ bondsOf (fineSet S X) q.1)
      (f := fun q => ‖formValue S X A' q.1 q.2‖) (a := (μ, x)) hx
  have pA : ‖A μ x‖ ≤ sup1On S X A :=
    le_supOn (P := fun q : Fin 4 × Site (SequenceAverages.N0 S) => q.2 ∈ bondsOf (fineSet S X) q.1)
      (f := fun q => ‖A q.1 q.2‖) (a := (μ, x)) hx
  have hz0 : 0 ≤ ‖formValue S X A' μ x‖ := norm_nonneg _
  have hA0 : 0 ≤ ‖A μ x‖ := norm_nonneg _
  -- `a_j‖A'‖ ≤ α₁` and `a_j‖𝐀‖ ≤ ρ` at the bond
  have hz1' : sp S.L S.k j * ‖formValue S X A' μ x‖ ≤ α₁ := (mul_le_mul_of_nonneg_left pz hsj.le).trans hz1
  have hA1' : sp S.L S.k j * ‖A μ x‖ ≤ ρ := (mul_le_mul_of_nonneg_left pA hsj.le).trans hA1
  have hρ0 : 0 ≤ ρ := (mul_nonneg hsj.le hA0).trans hA1'
  have sz : a0 S * ‖formValue S X A' μ x‖ ≤ 1 / 32 := by
    have := mul_le_mul_of_nonneg_right haj hz0
    linarith only [this, hz1', hα]
  have sA : a0 S * ‖A μ x‖ ≤ 1 / 32 := by
    have := mul_le_mul_of_nonneg_right haj hA0
    linarith only [this, hA1', hρ]
  have hzl : formValue S X A' μ x ∈ G.lieC := by rw [formValue_on S A' hx]; exact hA'l _
  have hψ := (psi_bond hG ha sA sz (hAl μ x) hzl).2.2
  have hval : formValue S X (movedRepForm S A' A) μ x = (aC S)⁻¹ • psi (aC S • A μ x) (aC S • formValue S X A' μ x) := by
    rw [formValue_on S _ hx]; rfl
  rw [hval]
  -- `‖𝔷' − A'‖ ≤ ‖𝐀‖ + 256a₀‖A'‖‖𝐀‖`
  have h2 := norm_le_insert' ((aC S)⁻¹ • psi (aC S • A μ x) (aC S • formValue S X A' μ x) - formValue S X A' μ x)
    (A μ x)
  have hprod : sp S.L S.k j * (256 * a0 S * ‖formValue S X A' μ x‖ * ‖A μ x‖) ≤ 256 * α₁ * ρ := by
    have h1 : a0 S * ‖formValue S X A' μ x‖ ≤ α₁ := (mul_le_mul_of_nonneg_right haj hz0).trans hz1'
    have h3 := mul_le_mul h1 hA1' (mul_nonneg hsj.le hA0) ((mul_nonneg ha.le hz0).trans h1)
    have e : sp S.L S.k j * (256 * a0 S * ‖formValue S X A' μ x‖ * ‖A μ x‖) =
        256 * ((a0 S * ‖formValue S X A' μ x‖) * (sp S.L S.k j * ‖A μ x‖)) := by ring
    rw [e]
    linarith only [h3]
  have h4 : sp S.L S.k j * ‖(aC S)⁻¹ • psi (aC S • A μ x) (aC S • formValue S X A' μ x) - formValue S X A' μ x‖ ≤
      sp S.L S.k j * (‖A μ x‖ + 256 * a0 S * ‖formValue S X A' μ x‖ * ‖A μ x‖) :=
    mul_le_mul_of_nonneg_left (by linarith only [h2, hψ]) hsj.le
  have h5 : 256 * α₁ * ρ ≤ ρ := by nlinarith only [hα, hρ0]
  have e2 : sp S.L S.k j * (‖A μ x‖ + 256 * a0 S * ‖formValue S X A' μ x‖ * ‖A μ x‖) =
      sp S.L S.k j * ‖A μ x‖ + sp S.L S.k j * (256 * a0 S * ‖formValue S X A' μ x‖ * ‖A μ x‖) := by ring
  linarith only [h4, e2, hA1', hprod, h5]

/-- **The arithmetic of the lemma of Schwarz in (ii).** For `ρ ≤ α₀/D` and `ρ ≤ α₁/D` with
`D = 8 + 2(13 + 3072N) + 64(1 + 2560N)(B + E)`, `B, E ≥ 0`. -/
theorem stability_arith {n B E α₀ α₁ ρ D : ℝ} (hn : 0 ≤ n) (hB : 0 ≤ B) (hE : 0 ≤ E) (hα₀ : 0 ≤ α₀)
    (hα₁ : 0 ≤ α₁) (hρ : 0 ≤ ρ) (hD : D = 8 + 2 * (13 + 3 * (1024 * n)) + 64 * (1 + 2560 * n) * (B + E))
    (hρ₀ : D * ρ ≤ α₀) (hρ₁ : D * ρ ≤ α₁) :
    16 * n * (B * α₀ + 10 * (E * α₁)) * ρ ≤ α₀ * α₁ / 2 ∧
      32 * ρ * (B * α₀ + (1 + 2560 * n) * (E * α₁)) ≤ α₀ * α₁ ∧
      8 * ρ ≤ α₁ ∧ 2 * ((13 + 3 * (1024 * n)) * ρ) ≤ α₀ := by
  -- `D(α₀ρ) ≤ α₀α₁` and `D(α₁ρ) ≤ α₀α₁`
  have p0 : D * (α₀ * ρ) ≤ α₀ * α₁ := by
    have := mul_le_mul_of_nonneg_left hρ₁ hα₀
    linarith only [this]
  have p1 : D * (α₁ * ρ) ≤ α₀ * α₁ := by
    have := mul_le_mul_of_nonneg_left hρ₀ hα₁
    linarith only [this]
  have hp0 : 0 ≤ α₀ * ρ := mul_nonneg hα₀ hρ
  have hp1 : 0 ≤ α₁ * ρ := mul_nonneg hα₁ hρ
  have hnB : 0 ≤ n * B := mul_nonneg hn hB
  have hnE : 0 ≤ n * E := mul_nonneg hn hE
  -- the parts of `D`
  have dB : 64 * (1 + 2560 * n) * B ≤ D := by
    rw [hD]; nlinarith only [hn, hB, hE, hnE]
  have dE : 64 * (1 + 2560 * n) * E ≤ D := by
    rw [hD]; nlinarith only [hn, hB, hE, hnB]
  have q0 := mul_le_mul_of_nonneg_right dB hp0
  have q1 := mul_le_mul_of_nonneg_right dE hp1
  have hnBp : 0 ≤ n * B * (α₀ * ρ) := mul_nonneg hnB hp0
  have hnEp : 0 ≤ n * E * (α₁ * ρ) := mul_nonneg hnE hp1
  have hBp : 0 ≤ B * (α₀ * ρ) := mul_nonneg hB hp0
  have hEp : 0 ≤ E * (α₁ * ρ) := mul_nonneg hE hp1
  refine ⟨?_, ?_, ?_, ?_⟩
  · have e : 16 * n * (B * α₀ + 10 * (E * α₁)) * ρ = 16 * (n * B * (α₀ * ρ)) + 160 * (n * E * (α₁ * ρ)) := by ring
    have e0 : 64 * (1 + 2560 * n) * B * (α₀ * ρ) = 64 * (B * (α₀ * ρ)) + 163840 * (n * B * (α₀ * ρ)) := by ring
    have e1 : 64 * (1 + 2560 * n) * E * (α₁ * ρ) = 64 * (E * (α₁ * ρ)) + 163840 * (n * E * (α₁ * ρ)) := by ring
    linarith only [e, e0, e1, q0, q1, p0, p1, hBp, hEp, hnBp, hnEp]
  · have e : 32 * ρ * (B * α₀ + (1 + 2560 * n) * (E * α₁)) =
        32 * (B * (α₀ * ρ)) + 32 * (E * (α₁ * ρ)) + 81920 * (n * E * (α₁ * ρ)) := by ring
    have e0 : 64 * (1 + 2560 * n) * B * (α₀ * ρ) = 64 * (B * (α₀ * ρ)) + 163840 * (n * B * (α₀ * ρ)) := by ring
    have e1 : 64 * (1 + 2560 * n) * E * (α₁ * ρ) = 64 * (E * (α₁ * ρ)) + 163840 * (n * E * (α₁ * ρ)) := by ring
    linarith only [e, e0, e1, q0, q1, p0, p1, hBp, hEp, hnBp, hnEp]
  · have h8 : 8 * ρ ≤ D * ρ := by
      apply mul_le_mul_of_nonneg_right _ hρ
      rw [hD]; nlinarith only [hn, hB, hE, hnB, hnE]
    linarith only [h8, hρ₁]
  · have h2 : 2 * ((13 + 3 * (1024 * n)) * ρ) ≤ D * ρ := by
      have : 2 * (13 + 3 * (1024 * n)) ≤ D := by rw [hD]; nlinarith only [hn, hB, hE, hnB, hnE]
      have := mul_le_mul_of_nonneg_right this hρ
      linarith only [this]
    linarith only [h2, hρ₀]

end RetainedSmallField
end CoreLean

end
