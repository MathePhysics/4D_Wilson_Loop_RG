module

public import CoreLean.UnitInverseRef1

@[expose] public section

/-! # `lem:unit-inverse-walks`(i): the extension at a given pair

BALABAN_CORE.tex, l. 10757: "`lem:block-extension`(d) with `K = K_Γ` gives `v` with values in `G` and `𝐁` with values
in `𝔤^c` with `e^{ia₀𝐁} = 𝐔^v` on `□̃^{K_Γ}` and `a_n‖𝐁‖ + a_n²‖∇𝐁‖ ≤ 36c'_Γ`." At a pair which is small on `□̃^{R_W+9}`
in the unit `a_n` with `α + α₁ < c'_Γ ≤ 1/32` (`𝔔'_Γ(□, R_W)`), the cut-off extension `cut_extension` on `□̃^{K+9}`,
`K ≤ R_W`, gives `v`, `𝐁 ∈ 𝔤^c` with `e^{ia₀𝐁} = 𝐔^v` on the bonds of `□̃^K` and the bounds `9c'_Γ`, `27c'_Γ` of the
values and the differences (`ext_at`). The statement `BlockExtensionStatement`(d) omits `𝐁 ∈ 𝔤^c`, which the lemma of
Schwarz needs (the path `t ↦ e^{ia₀t𝐁}` in the `𝔤^c` directions); `cut_extension`, by which (d) is proved, has it. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}

include hG in
/-- **The extension at a pair small on `□̃^{R_W+9}`**: `v`, `𝐁 ∈ 𝔤^c` with `e^{ia₀𝐁} = 𝐔^v` on the bonds of `□̃^K` and
`a_j‖𝐁‖ ≤ 9c`, `a_j²‖∇𝐁‖ ≤ 27c`. -/
theorem ext_at (q : Cube S hM hR) {K RW : ℕ} (hKW : K ≤ RW) {c : ℝ} (hc : c ≤ 1 / 32) (Φ : Quad S N)
    (hΦ : Φ ∈ QSmall G c (RW + 9) q) :
    ∃ (v : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ) (B : Form1 N (SequenceAverages.N0 S)),
      (∀ x, v x ∈ G.carrier) ∧ (∀ μ x, B μ x ∈ G.lieC) ∧
      (∀ μ y, y ∈ enl q K → y + unit _ μ ∈ enl q K →
        AverageHolo.moveC (1 : Config N (SequenceAverages.N0 S)) B μ y = Φ.U.gauge v μ y) ∧
      (∀ μ x, (S.L : ℝ) ^ (q.1 : ℕ) * ‖B μ x‖ ≤ 9 * c) ∧
      ∀ ν μ x, ((S.L : ℝ) ^ (q.1 : ℕ)) ^ 2 * ‖B ν (x + unit _ μ) - B ν x‖ ≤ 27 * c := by
  obtain ⟨α, α₁, hα, hα₁, hlt, U0, A'', hUeq, hSW⟩ := hΦ
  have hsub : enl q (K + 9) ⊆ enl q (RW + 9) := enl_mono q (by omega)
  have hSW' := smallWith_subset hsub hSW
  have hM4 : 4 ≤ S.L ^ S.mM := by omega
  obtain ⟨v, B, hv, hBlie, -, hagree, hval, hdiff⟩ := cut_extension (S := S) (j := (q.1 : ℕ))
    (c := cubeC hM hR (q := q)) (K := K) G hG hM4 hα hα₁ (by linarith) hSW'
  have hKsub : enl q K ⊆ enl q (RW + 9) := enl_mono q (by omega)
  refine ⟨v, B, hv, hBlie, fun μ y hy hy' => ?_, fun μ x => (hval μ x).trans (by linarith),
    fun ν μ x => (hdiff ν μ x).trans (by linarith)⟩
  rw [hagree μ y hy hy']
  show v y * AverageHolo.moveC U0 A'' μ y * (v (y + unit _ μ))⁻¹ = v y * Φ.U μ y * (v (y + unit _ μ))⁻¹
  rw [hUeq μ y (hKsub hy) (hKsub hy')]

end WalkFamilies
end CoreLean

end
