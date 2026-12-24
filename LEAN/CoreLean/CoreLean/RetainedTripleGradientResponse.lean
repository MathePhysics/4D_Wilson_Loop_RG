module

public import CoreLean.RetainedTripleGradientJoint
public import CoreLean.RetainedTripleFixedDecay

@[expose] public section

/-! The physical Green bounds transferred from the exact gradient sources. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceIndex SequenceAverages SequenceOperators PairConcrete
  SmallFieldBlocks SFBounds BlockFormDirichlet Filter Topology
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Source" => Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Forms
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Rows[" ΩD "]" => (retainedLayerBonds S ΩD → Mat)
local notation "Space[" hG "," ΩD "]" => retainedTripleFineSpace hG ΩD

omit [NeZero N] in
private def tripleLieSources (hG : G.LieInput) : Submodule ℂ Source where
  carrier := {s | RetainedTripleLieSource G s}
  zero_mem' := by
    exact ⟨fun _ _ _ => (G.lieCSubmodule hG).zero_mem,fun _ _ _ => by simp,
      fun _ => (G.lieCSubmodule hG).zero_mem,fun _ _ => (G.lieCSubmodule hG).zero_mem⟩
  add_mem' := by
    intro a b ha hb
    obtain ⟨hK,hA,hψ,hp⟩ := ha
    obtain ⟨hK',hA',hψ',hp'⟩ := hb
    exact ⟨fun i j x => (G.lieCSubmodule hG).add_mem (hK i j x) (hK' i j x),
      fun i j x => by change a.1 i j x + b.1 i j x = -(a.1 j i x + b.1 j i x)
                      rw [hA i j x,hA' i j x,neg_add],
      fun x => (G.lieCSubmodule hG).add_mem (hψ x) (hψ' x),
      fun i x => (G.lieCSubmodule hG).add_mem (hp i x) (hp' i x)⟩
  smul_mem' := by
    intro t a ha
    obtain ⟨hK,hA,hψ,hp⟩ := ha
    exact ⟨fun i j x => (G.lieCSubmodule hG).smul_mem t (hK i j x),
      fun i j x => by change t • a.1 i j x = -(t • a.1 j i x)
                      rw [hA i j x,smul_neg],
      fun x => (G.lieCSubmodule hG).smul_mem t (hψ x),
      fun i x => (G.lieCSubmodule hG).smul_mem t (hp i x)⟩

omit [NeZero N] in
/-- The derivative of a germ of physical Lie sources is again a
physical Lie source. -/
theorem retainedTriple_source_fderiv_mem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (hG : G.LieInput) {f : E → Source} {a : E} (b : E)
    (hf : DifferentiableAt ℂ f a) (hLie : ∀ᶠ x in 𝓝 a, RetainedTripleLieSource G (f x)) :
    RetainedTripleLieSource G (fderiv ℂ f a b) := by
  let M := tripleLieSources (S := S) hG
  have h₀ : f a ∈ M := hLie.self_of_nhds
  let ray (z : ℂ) := a + z • b
  have hray : HasDerivAt ray b 0 := by
    simpa only [ray,id_eq,one_smul] using ((hasDerivAt_id (0 : ℂ)).smul_const b).const_add a
  have hray₀ : ray 0 = a := by simp only [ray,zero_smul,add_zero]
  have hd := hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 hray hray₀.symm
  have hSlope := hd.tendsto_slope
  have hr : Tendsto ray (𝓝[≠] 0) (𝓝 a) := hray₀ ▸ (hray.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have hmem : ∀ᶠ z in 𝓝[≠] (0 : ℂ), slope (fun z => f (ray z)) 0 z ∈ M := by
    filter_upwards [hr.eventually hLie] with z hz
    rw [slope_def_module,hray₀]
    exact M.smul_mem _ (M.sub_mem hz h₀)
  exact (M.closed_of_finiteDimensional).mem_of_tendsto hSlope hmem

/-- Differentiate the exact divergence representation, then apply
the triple's Green estimate to the differentiated source. -/
theorem retained_triple_green_derivative_le (hG : G.LieInput) (ΩD : Set Torus) (V : Cfg)
    (J : Forms) (op : RetainedTripleOperators hG ΩD) (D : Forms → Rows[ΩD])
    (src : Space[hG,ΩD] → Source) (A B : Space[hG,ΩD]) {β T θ : ℝ}
    (hOps : RetainedTripleOperatorBounds hG ΩD V op β T θ)
    (w : Bp S → ℝ) (hw : landauWeightOfRate θ w) (hA : AnalyticAt ℂ src A)
    (hLie : ∀ᶠ Z in 𝓝 A, RetainedTripleLieSource G (src Z))
    (hEq : ∀ᶠ Z in 𝓝 A, retainedTripleCompress hG ΩD (retainedTripleSource V (src Z)) =
      retainedTripleGradient hG ΩD V J op D Z) :
    let g := fun Z => op.green (retainedTripleGradient hG ΩD V J op D Z)
    let s := fderiv ℂ src A B
    AnalyticAt ℂ g A ∧
      retainedTripleResponseNorm V w β (fderiv ℂ g A B).val ≤
        T * retainedDivergenceOperatorSourceNorm V w β s.1 s.2.1 s.2.2 := by
  intro g s
  let L := (op.green ∘ₗ retainedTripleCompress hG ΩD ∘ₗ landauDivergenceCurrentL V).toContinuousLinearMap
  have hEq' : (fun Z => L (src Z)) =ᶠ[𝓝 A] g := hEq.mono fun Z hZ => congrArg op.green hZ
  have hg : AnalyticAt ℂ g A := ((L.analyticAt _).comp hA).congr hEq'
  have hDiff := (L.comp_hasFDerivAt hA.differentiableAt.hasFDerivAt).congr_of_eventuallyEq hEq'.symm
  have hd : fderiv ℂ g A B = L s :=
    congrArg (fun W : Space[hG,ΩD] →L[ℂ] Space[hG,ΩD] => W B) hDiff.fderiv
  rw [hd]
  exact ⟨hg,hOps.response w hw s (retainedTriple_source_fderiv_mem hG B hA.differentiableAt hLie)⟩

/-- The jointly analytic source gives joint analyticity of the actual
compressed gradient wherever its physical source identity holds. -/
theorem retainedTriple_gradient_analyticAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (hG : G.LieInput) (ΩD : Set Torus) {V : E → Cfg} {J : E → Forms}
    {op : E → RetainedTripleOperators hG ΩD} {D : E → Forms → Rows[ΩD]}
    {src : E × Space[hG,ΩD] → Source} {q₀ : E} {A : Space[hG,ΩD]}
    (hV : ∀ i x, AnalyticAt ℂ (fun q => (V q i x : Mat)) q₀)
    (hs : AnalyticAt ℂ src (q₀,A))
    (hEq : ∀ᶠ z in 𝓝 (q₀,A), retainedTripleCompress hG ΩD (retainedTripleSource (V z.1) (src z)) =
      retainedTripleGradient hG ΩD (V z.1) (J z.1) (op z.1) (D z.1) z.2) :
    AnalyticAt ℂ (fun z : E × Space[hG,ΩD] =>
      retainedTripleGradient hG ΩD (V z.1) (J z.1) (op z.1) (D z.1) z.2) (q₀,A) := by
  let X := Space[hG,ΩD]
  let P := (retainedTripleCompress hG ΩD).toContinuousLinearMap
  have hf : AnalyticAt ℂ (fun z : E × X => z.1) (q₀,A) := analyticAt_fst
  have hV' (i : Fin 4) (x : Site (SequenceAverages.N0 S)) :
      AnalyticAt ℂ (fun z : E × X => (V z.1 i x : Mat)) (q₀,A) :=
    (hV i x).comp_of_eq (f := fun z : E × X => z.1) hf rfl
  let k (z : E × X) := retainedTripleSource (V z.1) (src z)
  have h : AnalyticAt ℂ k (q₀,A) := retainedTripleSource_analyticAt hV' hs
  have hP : AnalyticAt ℂ (fun z => P (k z)) (q₀,A) :=
    (P.analyticAt (k (q₀,A))).comp (f := k) h
  exact hP.congr hEq

/-- The entire forced fixed map varies analytically, including its
two independent inputs and the background parameters. -/
theorem retainedTriple_fixed_map_analyticAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (hG : G.LieInput) (ΩD : Set Torus) {V : E → Cfg} {J : E → Forms}
    {op : E → RetainedTripleOperators hG ΩD} {D : E → Forms → Rows[ΩD]}
    (q₀ : E) (Abar f A : Space[hG,ΩD])
    (hJ : AnalyticAt ℂ J q₀)
    (hH : ∀ ν : Rows[ΩD], AnalyticAt ℂ (fun q => (op q).H ν) q₀)
    (hQ : ∀ X Y : Forms, AnalyticAt ℂ (fun q => retainedConstraintQuadratic ΩD (V q) X Y) q₀)
    (hSym : ∀ᶠ q in 𝓝 q₀, ∀ X Y : Forms,
      retainedConstraintQuadratic ΩD (V q) X Y = retainedConstraintQuadratic ΩD (V q) Y X)
    (hGreen : ∀ X : Space[hG,ΩD], AnalyticAt ℂ (fun q => (op q).green X) q₀)
    (hGrad : AnalyticAt ℂ (fun z : E × Space[hG,ΩD] =>
      retainedTripleGradient hG ΩD (V z.1) (J z.1) (op z.1) (D z.1) z.2) (q₀,A + Abar)) :
    AnalyticAt ℂ (fun p : (E × Space[hG,ΩD] × Space[hG,ΩD]) × Space[hG,ΩD] =>
      retainedTripleFixedMap hG ΩD (V p.1.1) (J p.1.1) (op p.1.1) (D p.1.1) p.1.2.1 p.1.2.2 p.2)
      ((q₀,Abar,f),A) := by
  let X := Space[hG,ΩD]
  let E' := (E × X × X) × X
  let p : E' := ((q₀,Abar,f),A)
  let U (z : E') := z.2 + z.1.2.1
  let P := (retainedTripleCompress hG ΩD).toContinuousLinearMap
  have h₁ : AnalyticAt ℂ (fun z : E' => z.1) p := analyticAt_fst
  have h₁₁ : AnalyticAt ℂ (fun z : E' => z.1.1) p :=
    analyticAt_fst.comp (f := fun z : E' => z.1) h₁
  have h₁₂ : AnalyticAt ℂ (fun z : E' => z.1.2) p :=
    analyticAt_snd.comp (f := fun z : E' => z.1) h₁
  have hB : AnalyticAt ℂ (fun z : E' => z.1.2.1) p :=
    analyticAt_fst.comp (f := fun z : E' => z.1.2) h₁₂
  have hf : AnalyticAt ℂ (fun z : E' => z.1.2.2) p :=
    analyticAt_snd.comp (f := fun z : E' => z.1.2) h₁₂
  have hU : AnalyticAt ℂ U p := analyticAt_snd.add hB
  have hN := hGrad.comp (f := fun z : E' => (z.1.1,U z)) (h₁₁.prod hU)
  have hG' (Z : X) : AnalyticAt ℂ (fun z : E' => (op z.1.1).green Z) p :=
    (hGreen Z).comp_of_eq (f := fun z : E' => z.1.1) h₁₁ rfl
  have hNg := analyticAt_linearMap_apply hG' hN
  have hDv := retainedTriple_quadratic_operator_analyticAt (V := fun z : E' => V z.1.1)
    (J := fun z => J z.1.1) (A := fun z => z.1.2.1.val) (op := fun z => op z.1.1) (q₀ := p)
    hG ΩD (hJ.comp (f := fun z : E' => z.1.1) h₁₁)
    ((X.subtypeL.analyticAt Abar).comp (f := fun z : E' => z.1.2.1) hB)
    (fun ν => (hH ν).comp_of_eq (f := fun z : E' => z.1.1) h₁₁ rfl)
    (fun B C => (hQ B C).comp_of_eq (f := fun z : E' => z.1.1) h₁₁ rfl)
    (h₁₁.continuousAt.tendsto.eventually hSym)
  have hQD := analyticAt_linearMap_apply hG' ((P.analyticAt _).comp hDv)
  exact (hf.neg.add hQD).sub hNg

end

end CoreLean.WalkLocal
