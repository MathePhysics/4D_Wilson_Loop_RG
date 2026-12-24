module

public import CoreLean.LAIVDirect
public import CoreLean.DT4c
public import CoreLean.LAIIFC4
public import CoreLean.LAKCube14
public import CoreLean.SmallFieldOperator
public import CoreLean.LatticeKappa

@[expose] public section

/-! # The real and the imaginary part of the field of a cube

BALABAN_CORE.tex, `lem:permuted-grid-maps` (used for the extension of an identity from the `𝔤`-valued to the `𝔤^c`-valued fields). For
a configuration `U` with values in `G` the operators `Ad_{U(b)}` commute with the conjugate transpose, so the norms of `FieldBounds` of
`𝓗^*` are those of `𝓗` (`FieldBounds.conjTranspose`). Hence `𝓗 = 𝓗₁ + i𝓗₂` with `𝓗₁ = ½(𝓗 + 𝓗^*)`, `𝓗₂ = (2i)⁻¹(𝓗 − 𝓗^*)` with
values in `𝔤`, and every `𝓗₁ + z𝓗₂`, `|z| ≤ 2`, has the bounds of `𝓗` times three (`CubeFieldSmall.real_line`).
* `FieldBounds.conjTranspose`, `fieldLine`, `CubeFieldSmall.real_line`. -/

open Set
open scoped Matrix Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
/-- **The hermitian parts of an element of `𝔤^c`**: `A = ½(A + A^*) + i(−i/2)(A − A^*)` with both parts in `𝔤`. -/
theorem GaugeGroup.lieC_parts {N : ℕ} {G : GaugeGroup N} (hG : G.LieInput) {A : Matrix (Fin N) (Fin N) ℂ} (hA : A ∈ G.lieC) :
    (1 / 2 : ℂ) • (A + Aᴴ) ∈ G.lie ∧ (-Complex.I / 2) • (A - Aᴴ) ∈ G.lie ∧
      A = (1 / 2 : ℂ) • (A + Aᴴ) + Complex.I • (-Complex.I / 2) • (A - Aᴴ) := by
  obtain ⟨B, hB, C, hC, rfl⟩ := hA
  have e : (B + Complex.I • C)ᴴ = B - Complex.I • C := by
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hB.1, hC.1]
    show B + (starRingEnd ℂ Complex.I) • C = _
    rw [Complex.conj_I, neg_smul, sub_eq_add_neg]
  have e1 : (1 / 2 : ℂ) • (B + Complex.I • C + (B + Complex.I • C)ᴴ) = B := by rw [e]; module
  have e2 : (-Complex.I / 2) • (B + Complex.I • C - (B + Complex.I • C)ᴴ) = C := by
    rw [e, show B + Complex.I • C - (B - Complex.I • C) = (2 * Complex.I) • C by module, smul_smul,
      show -Complex.I / 2 * (2 * Complex.I) = 1 by linear_combination -Complex.I_mul_I, one_smul]
  rw [e1, e2]
  exact ⟨hB, hC, rfl⟩

namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete StepCubes GridMaps

variable {N : ℕ} [NeZero N]

omit [NeZero N] in
/-- **The bounds of `𝓗^*` are those of `𝓗`**, at a configuration with values in `G`. -/
theorem FieldBounds.conjTranspose {G : GaugeGroup N} {S : SeqDom} {X : Set (Tor (ellT S.L S.mT))} {j : ℕ}
    {U : Config N (SequenceAverages.N0 S)} (hU : ∀ μ x, U μ x ∈ G.carrier) {βd h : ℝ} {H : Form1 N (SequenceAverages.N0 S)}
    (hF : FieldBounds S X j U βd h H) : FieldBounds S X j U βd h (fun μ x => (H μ x)ᴴ) := by
  have hg : ∀ i y, Transports.gradU (aC S) U (fun μ x => (H μ x)ᴴ) i y = (Transports.gradU (aC S) U H i y)ᴴ := fun i y => by
    show (aC S)⁻¹ • (Ad (U i.1 y) (H i.2 (y + unit _ i.1))ᴴ - (H i.2 y)ᴴ) =
      ((aC S)⁻¹ • (Ad (U i.1 y) (H i.2 (y + unit _ i.1)) - H i.2 y))ᴴ
    have ha : star (aC S)⁻¹ = (aC S)⁻¹ := by
      show star ((SequenceAverages.a0 S : ℝ) : ℂ)⁻¹ = _
      rw [← Complex.ofReal_inv]
      exact Complex.conj_ofReal _
    rw [Matrix.conjTranspose_smul, ha, Matrix.conjTranspose_sub, SmallFieldDecay.Ad_conjTranspose (G.unitary _ (hU _ _))]
  refine ⟨?_, ?_, ?_⟩
  · have e : sup1On S X (fun μ x => (H μ x)ᴴ) = sup1On S X H :=
      congrArg (supOn _) (funext fun q => Matrix.l2_opNorm_conjTranspose _)
    rw [e]; exact hF.sup
  · have e : supGradOn S X U (fun μ x => (H μ x)ᴴ) = supGradOn S X U H :=
      congrArg (supOn _) (funext fun q => by rw [hg]; exact Matrix.l2_opNorm_conjTranspose _)
    rw [e]; exact hF.grad
  · have hhol : ∀ γ : List (Bond (SequenceAverages.N0 S)), U.hol γ ∈ G.carrier := fun γ => LatticeKappa.IsGField.hol_mem (G := G) hU γ
    have key : ∀ (i : Fin 4 × Fin 4) x x' (γ : List (Bond (SequenceAverages.N0 S))),
        ‖Ad (U.hol γ) (Transports.gradU (aC S) U (fun μ x => (H μ x)ᴴ) i x') -
            Transports.gradU (aC S) U (fun μ x => (H μ x)ᴴ) i x‖ =
          ‖Ad (U.hol γ) (Transports.gradU (aC S) U H i x') - Transports.gradU (aC S) U H i x‖ := fun i x x' γ => by
      rw [hg, hg, ← SmallFieldDecay.Ad_conjTranspose (G.unitary _ (hhol γ)), ← Matrix.conjTranspose_sub, Matrix.l2_opNorm_conjTranspose]
    have e : holderGradOn S X j U βd (fun μ x => (H μ x)ᴴ) = holderGradOn S X j U βd H := by
      unfold holderGradOn holderNormOn holderTermsOn
      refine congrArg sSup (Set.ext fun t => ⟨?_, ?_⟩)
      · rintro ⟨i, x, x', γ, hP, hne, hd, hγ, rfl⟩
        exact ⟨i, x, x', γ, hP, hne, hd, hγ, by rw [key]⟩
      · rintro ⟨i, x, x', γ, hP, hne, hd, hγ, rfl⟩
        exact ⟨i, x, x', γ, hP, hne, hd, hγ, by rw [key]⟩
    rw [e]; exact hF.holder

/-- The line `𝓗₁ + z𝓗₂` through the hermitian parts `𝓗₁ = ½(𝓗 + 𝓗^*)`, `𝓗₂ = (2i)⁻¹(𝓗 − 𝓗^*)` of a form. -/
def fieldLine {n : ℕ} (H : Form1 N n) (z : ℂ) : Form1 N n :=
  (fun μ x => (1 / 2 : ℂ) • (H μ x + (H μ x)ᴴ)) + z • fun μ x => (-Complex.I / 2) • (H μ x - (H μ x)ᴴ)

omit [NeZero N] in
/-- At `z = i` the line is at `𝓗`. -/
theorem fieldLine_I {G : GaugeGroup N} (hG : G.LieInput) {n : ℕ} {H : Form1 N n} (hH : ∀ μ x, H μ x ∈ G.lieC) :
    fieldLine H Complex.I = H := funext fun μ => funext fun x => (GaugeGroup.lieC_parts hG (hH μ x)).2.2.symm

omit [NeZero N] in
/-- At real `z` the line is `𝔤`-valued. -/
theorem fieldLine_real {G : GaugeGroup N} (hG : G.LieInput) {n : ℕ} {H : Form1 N n} (hH : ∀ μ x, H μ x ∈ G.lieC) (t : ℝ)
    (μ : Fin 4) (x : Site n) : fieldLine H t μ x ∈ G.lie :=
  hG.add_mem _ (GaugeGroup.lieC_parts hG (hH μ x)).1 _ (G.smul_mem_lie (GaugeGroup.lieC_parts hG (hH μ x)).2.1 t)

omit [NeZero N] in
/-- The line at a bond is a function of the form at that bond. -/
theorem fieldLine_congr {n n' : ℕ} {H : Form1 N n} {H' : Form1 N n'} {μ μ' : Fin 4} {x : Site n} {x' : Site n'}
    (h : H' μ' x' = H μ x) (z : ℂ) : fieldLine H' z μ' x' = fieldLine H z μ x := by
  show (1 / 2 : ℂ) • (H' μ' x' + (H' μ' x')ᴴ) + z • (-Complex.I / 2) • (H' μ' x' - (H' μ' x')ᴴ) = _
  rw [h]; rfl

/-- **The real and the imaginary part of the field of a cube**: `𝓗 = 𝓗₁ + i𝓗₂` with `𝓗₁`, `𝓗₂` of values in `𝔤`, and `𝓗₁ + z𝓗₂` is small
for `|z| ≤ 2` with `3η`; the parts are the hermitian ones. -/
theorem CubeFieldSmall.real_line {G : GaugeGroup N} (hG : G.LieInput) {S : SeqDom} {n : ℕ} {k : Fin 4 → Fin (stepQ S n)}
    {U : Config N (SequenceAverages.N0 S)} (hU : ∀ μ x, U μ x ∈ G.carrier) {β η : ℝ} {H : Form1 N (SequenceAverages.N0 S)}
    (hH : CubeFieldSmall G S n k U β η H) :
    ∀ z : ℂ, ‖z‖ ≤ 2 → CubeFieldSmall G S n k U β (3 * η) (fieldLine H z) := by
  intro z hz
  have hη : 0 ≤ η := hH.2.nonneg
  have hc := hH.2.conjTranspose hU
  have h1 : FieldBounds S (cube4 S n k) n U β (1 / 2 * (η + η)) (fun μ x => (1 / 2 : ℂ) • (H μ x + (H μ x)ᴴ)) :=
    (hH.2.add hc).smul (s := (1 / 2 : ℂ)) (by norm_num)
  have h2 : FieldBounds S (cube4 S n k) n U β (1 / 2 * (η + 1 * η)) (fun μ x => (-Complex.I / 2) • (H μ x - (H μ x)ᴴ)) := by
    have h := (hH.2.add (hc.smul (s := (-1 : ℂ)) (ρ := 1) (by simp))).smul (s := -Complex.I / 2) (ρ := 1 / 2) (by simp)
    have e : (fun μ x => (-Complex.I / 2) • (H μ x - (H μ x)ᴴ)) = (-Complex.I / 2) • (H + (-1 : ℂ) • fun μ x => (H μ x)ᴴ) :=
      funext fun μ => funext fun x => by
        show _ = (-Complex.I / 2) • (H μ x + (-1 : ℂ) • (H μ x)ᴴ)
        rw [neg_one_smul, sub_eq_add_neg]
    rw [e]; exact h
  refine ⟨fun μ x => ?_, (h1.add (h2.smul hz)).mono_h (by linarith only [hη])⟩
  obtain ⟨p1, p2, -⟩ := GaugeGroup.lieC_parts hG (hH.1 μ x)
  exact (G.lieCSubmodule hG).add_mem (G.lie_subset_lieC p1) ((G.lieCSubmodule hG).smul_mem z (G.lie_subset_lieC p2))

end RetainedSmallField

end CoreLean

end
