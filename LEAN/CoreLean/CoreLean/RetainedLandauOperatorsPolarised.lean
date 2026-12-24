module

public import CoreLean.RetainedLandauOperatorsHessian

@[expose] public section

/-! The polarised Landau Hessian identity at the current. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceOperators SequenceIndex
  ConcretePairing PairConcrete SFBounds CompressedInverse SequenceSymmetry
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N n : ℕ} [NeZero N] [NeZero n] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Scalars" => Form0 N (SequenceAverages.N0 S)
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
set_option quotPrecheck false in
local notation "data[" V "," J "," ΩD "]" =>
  (⟨fun _ => True, logM, V, J, 1, S.ef ⁻¹' ΩD⟩ : Data S N)

-- The mixed Ward formula removes the terms with one differentiated gauge potential.
/-- The Landau-gauge Hessian identity on the complexified Lie forms,
in the physical pairing at the actual current of the configuration. -/
theorem retained_landau_Pcal_hessian_current {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (V : Config N (SequenceAverages.N0 S))
    (hV : ∀ i x, V i x ∈ G.complexified)
    (A E : Forms) (hA : ∀ i x, A i x ∈ G.lieC) (hE : ∀ i x, E i x ∈ G.lieC) :
    let d := data[V,current (aC S) hG V,ΩD]
    let Δ := hessLin (aC S) hG (aC_ne S) V
    let C := dirichletDeltaPi S hG d
    let P := dirichletPcal hG d
    pairForm1 (aC S) A ((Δ - C) E) = pairForm1 (aC S) (P A) (Δ (P E)) := by
  intro d Δ C P
  let a := aC S
  let J := current a hG V
  let T := pairForm1 a (N := N) (n := SequenceAverages.N0 S)
  let Λ := dirichletGaugeFunction S hG d
  let l := Λ A
  let u := Λ E
  let X := D0L a V l
  let Y := D0L a V u
  have hΛ (B : Forms) (x : Fine) : Λ B x ∈ G.lieC := by
    have h₀ : piF0 hG (S.ef ⁻¹' ΩD) (Λ B) = Λ B :=
      (Gp_supp S hG V 1 (S.ef ⁻¹' ΩD) _ _
        (RsD S hG d.inN d.log V 1 (S.ef ⁻¹' ΩD) (Ds1L a V B))).1
    have h := congrFun h₀ x
    change (S.ef ⁻¹' ΩD).indicator (fun z => piProj hG (Λ B z)) x = Λ B x at h
    by_cases hx : x ∈ S.ef ⁻¹' ΩD
    · rw [Set.indicator_of_mem hx] at h
      rw [← h]
      exact proj_mem hG _
    · rw [Set.indicator_of_notMem hx] at h
      rw [← h]
      exact (GaugeGroup.lieCSubmodule hG).zero_mem
  have hLie (f : Scalars) (hf : ∀ x, f x ∈ G.lieC) (i : Fin 4) (x : Fine) :
      D0L a V f i x ∈ G.lieC :=
    (GaugeGroup.lieCSubmodule hG).smul_mem _
      ((GaugeGroup.lieCSubmodule hG).sub_mem
        (GaugeGroup.Ad_mem_lieC hG (hV i x) (hf _)) (hf x))
  have hW (f : Scalars) (hf : ∀ x, f x ∈ G.lieC)
      (B : Forms) (hB : ∀ i x, B i x ∈ G.lieC) :
      T (D0L a V f) J = 0 ∧
      T B (Δ (D0L a V f)) = (2 : ℂ)⁻¹ * T (defect1 V f B) J := by
    simpa only [T, pairForm1_apply] using
      retainedLandauPhysicalWard a hG (aC_ne S) V hV f hf B hB
  have hSym (B B' : Forms) (hB : ∀ i x, B i x ∈ G.lieC)
      (hB' : ∀ i x, B' i x ∈ G.lieC) : T B (Δ B') = T B' (Δ B) := by
    change pairForm1 a B (hessLin a hG (aC_ne S) V B') =
      pairForm1 a B' (hessLin a hG (aC_ne S) V B)
    rw [pairForm1_apply, pairForm1_apply]
    change pair1 a B (hessOp a hG V B') = pair1 a B' (hessOp a hG V B)
    rw [pair1_hessOp_eq a hG (aC_ne S) V B' hB, pair1_hessOp_eq a hG (aC_ne S) V B hB',
      pair2_comm a (D1 a V B), hessBil_comm a B' B]
  have hX : ∀ i x, X i x ∈ G.lieC := hLie l (hΛ A)
  have hY : ∀ i x, Y i x ∈ G.lieC := hLie u (hΛ E)
  have hAY : T A (Δ Y) = (2 : ℂ)⁻¹ * T (defect1 V u A) J := (hW u (hΛ E) A hA).2
  have hXE : T X (Δ E) = (2 : ℂ)⁻¹ * T (defect1 V l E) J := by
    rw [hSym X E hX hE]
    exact (hW l (hΛ A) E hE).2
  have hXY : T X (Δ Y) = (2 : ℂ)⁻¹ * T (defect1 V l Y) J := by
    rw [hSym X Y hX hY]
    exact (hW l (hΛ A) Y hY).2
  let f : Scalars := fun x => Complex.I • brk (l x) (u x)
  have hf (x : Fine) : f x ∈ G.lieC := (GaugeGroup.lieCSubmodule hG).smul_mem _
    (GaugeGroup.commutator_mem_lieC hG (hΛ A x) (hΛ E x))
  have hAdd (A₁ A₂ : Forms) : T (A₁ + A₂) J = T A₁ J + T A₂ J := (T.flip J).map_add A₁ A₂
  have hBracket : T (defect1 V l Y) J + T (defect3 a V l u) J + T (defect3 a V u l) J = 0 := by
    rw [← hAdd, ← hAdd, retained_gauge_defect_bracket a V u l]
    exact (hW f hf A hA).1
  have hCorr : T A (C E) = T A (Δ Y) + T X (Δ E) - T X (Δ Y) := by
    change pairForm1 a A (deltaPiFor S d Λ E) = _
    rw [pairForm1_symm, deltaPiFor, symOp_spec]
    change (2 : ℂ)⁻¹ * (T (defect1 V u A + defect3 a V u l) J +
      T (defect1 V l E + defect3 a V l u) J) = _
    rw [hAdd, hAdd, hAY, hXE, hXY]
    linear_combination (2 : ℂ)⁻¹ * hBracket
  change T A ((Δ - C) E) = T (A - X) (Δ (E - Y))
  have hForm : T (A - X) (Δ (E - Y)) =
      T A (Δ E) - T A (Δ Y) - (T X (Δ E) - T X (Δ Y)) := by
    simp only [map_sub, LinearMap.sub_apply] <;> ring
  rw [hForm, LinearMap.sub_apply, map_sub, hCorr]
  ring

-- Transfer the polarised identity to the two supported fields.
/-- The corrected quadratic form at the actual current is invariant
under subtracting a supported gradient from the coarse scalar kernel. -/
theorem retained_landau_hessian_gauge_invariant {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (V : Config N (SequenceAverages.N0 S))
    (hV : ∀ i x, V i x ∈ G.complexified) (hWide : WideDom S (S.ef ⁻¹' ΩD))
    (hK0 : UnitG' S hG data[V,current (aC S) hG V,ΩD])
    (A : Forms) (hA : piF1 hG (S.ef ⁻¹' ΩD) A = A)
    (u : Scalars) (hu : piF0 hG (S.ef ⁻¹' ΩD) u = u)
    (hQu : Qpseq S (fun _ => True) logM V u = 0) :
    let d := data[V,current (aC S) hG V,ΩD]
    let Δ := hessLin (aC S) hG (aC_ne S) V - dirichletDeltaPi S hG d
    let A' := A - D0L (aC S) V u
    piF1 hG (S.ef ⁻¹' ΩD) A' = A' ∧
      pairForm1 (aC S) A' (Δ A') = pairForm1 (aC S) A (Δ A) := by
  intro d Δ A'
  -- The cited lemma states these operators without local definitions; unfold ours to match.
  dsimp (config := { zeta := false }) only [d, Δ]
  let X := D0L (aC S) V u
  have hX : retainedLandauD hG ΩD V u = X :=
    retained_landau_gradient_supported hG ΩD V hV hWide hu hQu
  have hXF : piF1 hG (S.ef ⁻¹' ΩD) X = X := by
    rw [← hX]
    exact piF1_idem hG _ _
  have hAF : piF1 hG (S.ef ⁻¹' ΩD) A' = A' := by
    change piF1 hG (S.ef ⁻¹' ΩD) (A - X) = A - X
    rw [map_sub, hA, hXF]
  have hLie (B : Forms) (hB : piF1 hG (S.ef ⁻¹' ΩD) B = B) (i : Fin 4) (x : Fine) :
      B i x ∈ G.lieC := by
    rw [← hB]
    exact QLieC.piF1_mem hG _ B i x
  have hPX : dirichletPcal hG data[V,current (aC S) hG V,ΩD] X = 0 := by
    have hl : dirichletGaugeFunction S hG data[V,current (aC S) hG V,ΩD] X = u :=
      retained_landauGaugeFunction_gradient hG ΩD V (current (aC S) hG V) hK0 u hu hQu
    change X - D0L (aC S) V (dirichletGaugeFunction S hG data[V,current (aC S) hG V,ΩD] X) = 0
    rw [hl, sub_self]
  have hPA : dirichletPcal hG data[V,current (aC S) hG V,ΩD] A' =
      dirichletPcal hG data[V,current (aC S) hG V,ΩD] A := by
    change dirichletPcal hG data[V,current (aC S) hG V,ΩD] (A - X) = _
    rw [map_sub, hPX, sub_zero]
  have h₁ := retained_landau_Pcal_hessian_current hG ΩD V hV A' A' (hLie A' hAF) (hLie A' hAF)
  have h₂ := retained_landau_Pcal_hessian_current hG ΩD V hV A A (hLie A hA) (hLie A hA)
  dsimp only at h₁ h₂
  rw [hPA] at h₁
  exact ⟨hAF, h₁.trans h₂.symm⟩

end

end CoreLean.WalkLocal
