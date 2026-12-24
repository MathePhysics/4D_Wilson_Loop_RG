module

public import CoreLean.RetainedCriticalTorusData
public import CoreLean.CriticalSequence
public import CoreLean.RetainedLandauOperatorsReal

@[expose] public section

/-! The real and complex kernel equations for the physical critical current. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators ConcretePairing
  PairConcrete RetainedVariational BlockFormDirichlet
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Ω" => (Set.univ : Set (Tor (ellT S.L S.mT)))
local notation "logM" => (fun W : Matˣ => LogM (W : Mat))
local notation "Q[" U "]" => Qseq S (fun _ => True) logM U
local notation "Qs[" U "]" => QseqStar S (fun _ => True) logM U

omit [NeZero N] in
/-- The real kernel variation identity extends to the Lie complexification
because the sequence average preserves reality. -/
theorem retained_critical_complex_kernel (U : Cfg) (f : Forms)
    (hQreal : ∀ A : Forms, (∀ i x, A i x ∈ G.lie) → ∀ c, Q[U] A c ∈ G.lie)
    (hf : ∀ A : Forms, (∀ i x, A i x ∈ G.lie) → Q[U] A = 0 → pairForm1 (aC S) A f = 0)
    (A : Forms) (hA : ∀ i x, A i x ∈ G.lieC) (hQ : Q[U] A = 0) : pairForm1 (aC S) A f = 0 := by
  classical
  have hParts : ∀ i x, ∃ X Y : Mat, X ∈ G.lie ∧ Y ∈ G.lie ∧ A i x = X + Complex.I • Y := by
    intro i x
    obtain ⟨X, hX, Y, hY, hE⟩ := hA i x
    exact ⟨X, Y, hX, hY, hE⟩
  choose X Y hX hY hXY using hParts
  have hE : A = X + Complex.I • Y := by
    funext i x
    exact hXY i x
  have hQE : Q[U] X + Complex.I • Q[U] Y = 0 := by
    rw [hE, map_add, map_smul] at hQ
    exact hQ
  have hY₀ : Q[U] Y = 0 := by
    funext c
    have he : Q[U] X c + Complex.I • Q[U] Y c = (0 : Mat) := congrFun hQE c
    exact SFBounds.herm_decomp_unique (hQreal X hX c).1 (hQreal Y hY c).1 Matrix.conjTranspose_zero he
  have hX₀ : Q[U] X = 0 := by
    rw [hY₀, smul_zero, add_zero] at hQE
    exact hQE
  rw [hE, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, hf X hX hX₀, hf Y hY hY₀]
  simp only [smul_zero, add_zero]

/-- A real kernel variation equation puts the compressed source in the range of the physical
sequence transpose on Lie-valued layer functions. -/
theorem retained_critical_source_transpose_range_on_domain (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (U : Cfg) (J : Forms)
    (hCrit : ∀ A : Forms, (∀ i x, A i x ∈ G.lie) → Q[U] A = 0 → pairForm1 (aC S) A J = 0)
    (hQreal : ∀ A : Forms, (∀ i x, A i x ∈ G.lie) → ∀ c, Q[U] A c ∈ G.lie)
    (hQpres : ∀ A : Forms, let P := piF1 hG (S.ef ⁻¹' ΩD)
      piFun hG (LBond S) (Q[U] (P A)) = Q[U] (P A)) :
    ∃ μ : LBond S → Mat, let P := piF1 hG (S.ef ⁻¹' ΩD)
      P J = P (Qs[U] (piFun hG (LBond S) μ)) := by
  let P := piF1 hG (S.ef ⁻¹' ΩD)
  let Pₗ := piFun hG (LBond S)
  let Q := Q[U]
  let Qs := Qs[U]
  let E : LinearMap.BilinForm ℂ Forms := pairForm1 (aC S)
  let L : LinearMap.BilinForm ℂ (LBond S → Mat) := pairLB S N
  have hTr (μ : LBond S → Mat) (A : Forms) :
      E ((P ∘ₗ Qs ∘ₗ Pₗ) μ) A = L μ ((Pₗ ∘ₗ Q ∘ₗ P) A) := by
    simp only [LinearMap.comp_apply]
    rw [CriticalSequence.piF1_symm, QseqStar_spec, CriticalSequence.piFun_symm]
  have hAnnih (A : Forms) (hA : (Pₗ ∘ₗ Q ∘ₗ P) A = 0) : E (P J) A = 0 := by
    change Pₗ (Q (P A)) = 0 at hA
    rw [hQpres A] at hA
    have hLie : ∀ i x, P A i x ∈ G.lieC :=
      QLieC.piF1_mem hG (S.ef ⁻¹' ΩD) A
    rw [CriticalSequence.piF1_symm, pairForm1_symm]
    exact retained_critical_complex_kernel U J hQreal hCrit (P A) hLie hA
  exact CriticalTheorem.mem_range_transpose E L (pairForm1_nondegenerate (a0_pos S))
    (pairLB_nondegenerate S N) (Pₗ ∘ₗ Q ∘ₗ P) (P ∘ₗ Qs ∘ₗ Pₗ) hTr (P J) hAnnih

/-- The transpose range characterization on the whole torus. -/
theorem retained_critical_source_transpose_range (hG : G.LieInput) (U : Cfg) (J : Forms)
    (hCrit : ∀ A : Forms, (∀ i x, A i x ∈ G.lie) → Q[U] A = 0 → pairForm1 (aC S) A J = 0)
    (hQreal : ∀ A : Forms, (∀ i x, A i x ∈ G.lie) → ∀ c, Q[U] A c ∈ G.lie)
    (hQpres : ∀ A : Forms, let P := piF1 hG (S.ef ⁻¹' Ω)
      piFun hG (LBond S) (Q[U] (P A)) = Q[U] (P A)) :
    ∃ μ : LBond S → Mat, let P := piF1 hG (S.ef ⁻¹' Ω)
      P J = P (Qs[U] (piFun hG (LBond S) μ)) :=
  retained_critical_source_transpose_range_on_domain hG Ω U J hCrit hQreal hQpres


/-- At a critical base the source in the transpose range is its actual current. -/
theorem retained_critical_current_transpose_range (hG : G.LieInput) (U : Cfg)
    (hCrit : CriticalField S hG U)
    (hQreal : ∀ A : Forms, (∀ i x, A i x ∈ G.lie) → ∀ c, Q[U] A c ∈ G.lie)
    (hQpres : ∀ A : Forms, let P := piF1 hG (S.ef ⁻¹' Ω)
      piFun hG (LBond S) (Q[U] (P A)) = Q[U] (P A)) :
    ∃ μ : LBond S → Mat, let P := piF1 hG (S.ef ⁻¹' Ω)
      P (current (aC S) hG U) = P (Qs[U] (piFun hG (LBond S) μ)) :=
  retained_critical_source_transpose_range hG U (current (aC S) hG U) hCrit hQreal hQpres

end

end CoreLean.WalkLocal
