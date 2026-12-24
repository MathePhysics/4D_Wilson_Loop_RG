module

public import CoreLean.RetainedTripleSetGradientWeighted
public import CoreLean.RetainedTripleGradientResponse
public import CoreLean.RetainedTripleFixedAnalytic

@[expose] public section

/-! Green response and the supported fixed-point selector on the enlarged set. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceIndex SequenceAverages SequenceOperators PairConcrete ConcretePairing
  SFBounds BlockFormDirichlet Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Scalars" => Form0 N (SequenceAverages.N0 S)
local notation "Tensors" => Form2 N (SequenceAverages.N0 S)
local notation "Source" => Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Forms
local notation "Rows[" Z "]" => (retainedTripleSetRows Z → Mat)
local notation "Space[" hG "," Z "]" => retainedTripleFineSpace hG Z

/-- A derivative of the physical regional source remains Lie-valued
and vanishes outside the enlargement. -/
theorem retainedTripleSet_source_fderiv_mem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (hG : G.LieInput) (Y : Set Torus) {f : E → Source} {a : E} (b : E)
    (hf : DifferentiableAt ℂ f a)
    (hLie : ∀ᶠ q in 𝓝 a, RetainedTripleSetLieSource (G := G) Y (f q)) :
    RetainedTripleSetLieSource (G := G) Y (fderiv ℂ f a b) := by
  have hzero (L : Source →L[ℂ] Mat) (hz : ∀ᶠ q in 𝓝 a, L (f q) = 0) :
      L (fderiv ℂ f a b) = 0 := by
    have hd := L.comp_hasFDerivAt hf.hasFDerivAt
    have he : (fun q => L (f q)) =ᶠ[𝓝 a] (fun _ => (0 : Mat)) := hz
    have h := hd.congr_of_eventuallyEq he.symm
    exact congrArg (fun T : E →L[ℂ] Mat => T b) (h.unique (hasFDerivAt_const (0 : Mat) a))
  refine ⟨retainedTriple_source_fderiv_mem hG b hf (hLie.mono fun _ h => h.1),?_⟩
  intro x hx
  let P : Scalars →L[ℂ] Mat := ContinuousLinearMap.proj (φ := fun _ : Fine => Mat) x
  let P₁ (i : Fin 4) : Tensors →L[ℂ] Forms := ContinuousLinearMap.proj (φ := fun _ : Fin 4 => Forms) i
  let P₂ (i : Fin 4) : Forms →L[ℂ] Scalars := ContinuousLinearMap.proj (φ := fun _ : Fin 4 => Scalars) i
  let L₁ (i j : Fin 4) : Source →L[ℂ] Mat :=
    P.comp ((P₂ j).comp ((P₁ i).comp (ContinuousLinearMap.fst ℂ Tensors (Scalars × Forms))))
  let L₂ : Source →L[ℂ] Mat := P.comp
    ((ContinuousLinearMap.fst ℂ Scalars Forms).comp (ContinuousLinearMap.snd ℂ Tensors (Scalars × Forms)))
  let L₃ (i : Fin 4) : Source →L[ℂ] Mat := P.comp ((P₂ i).comp
    ((ContinuousLinearMap.snd ℂ Scalars Forms).comp (ContinuousLinearMap.snd ℂ Tensors (Scalars × Forms))))
  exact ⟨fun i j => hzero (L₁ i j) (hLie.mono fun _ h => (h.2 x hx).1 i j),
    hzero L₂ (hLie.mono fun _ h => (h.2 x hx).2.1),
    fun i => hzero (L₃ i) (hLie.mono fun _ h => (h.2 x hx).2.2 i)⟩

/-- Differentiating the exact regional divergence identity gives the
physical Green derivative with the same (T3) constant. -/
theorem retainedTripleSet_green_derivative (hG : G.LieInput) (Z : Set Torus) (V : Cfg) (J : Forms)
    (op : RetainedTripleSetOperators hG Z) (D : Forms → Rows[Z])
    (src : Space[hG,Z] → Source) (A B : Space[hG,Z]) {β T θ : ℝ}
    (hOps : RetainedTripleSetOperatorBounds hG Z V op β T θ)
    (w : Bp S → ℝ) (hw : landauWeightOfRate θ w) (hA : AnalyticAt ℂ src A)
    (hLie : ∀ᶠ W in 𝓝 A, RetainedTripleSetLieSource (G := G) (retainedTripleSetEnlargement Z) (src W))
    (hEq : ∀ᶠ W in 𝓝 A, retainedTripleCompress hG Z (retainedTripleSource V (src W)) =
      retainedTripleSetGradient hG Z V J op D W) :
    let g := fun W => op.green (retainedTripleSetGradient hG Z V J op D W)
    let s := fderiv ℂ src A B
    AnalyticAt ℂ g A ∧ retainedTripleResponseNorm V w β (fderiv ℂ g A B).val ≤
      T*retainedTripleSetSourceNorm (retainedTripleSetEnlargement Z) V w β s := by
  intro g s
  let L := (op.green ∘ₗ retainedTripleCompress hG Z ∘ₗ landauDivergenceCurrentL V).toContinuousLinearMap
  have hEq' : (fun W => L (src W)) =ᶠ[𝓝 A] g := hEq.mono fun W hW => congrArg op.green hW
  have hg : AnalyticAt ℂ g A := ((L.analyticAt _).comp hA).congr hEq'
  have hDiff := (L.comp_hasFDerivAt hA.differentiableAt.hasFDerivAt).congr_of_eventuallyEq hEq'.symm
  have hd : fderiv ℂ g A B = L s :=
    congrArg (fun W : Space[hG,Z] →L[ℂ] Space[hG,Z] => W B) hDiff.fderiv
  rw [hd]
  exact ⟨hg,hOps.response w hw s
    (retainedTripleSet_source_fderiv_mem hG (retainedTripleSetEnlargement Z) B hA.differentiableAt hLie)⟩

end

end CoreLean.WalkLocal

