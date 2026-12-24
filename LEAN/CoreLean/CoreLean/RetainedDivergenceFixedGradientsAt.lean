module

public import CoreLean.RetainedDivergenceFixedSourceFamily
public import CoreLean.RetainedDivergenceFixedSources

@[expose] public section

/-! The actual gradients have jointly holomorphic divergence representations. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceIndex SequenceAverages SequenceOperators BlockFormDirichlet
  PairConcrete SmallFieldBlocks SFBounds Filter Topology
open scoped Classical Matrix.Norms.L2Operator Topology

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Scalars" => Form0 N (SequenceAverages.N0 S)
local notation "Tensors" => Form2 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Rows[" ΩD "]" => (retainedLayerBonds S ΩD → Mat)
local notation "Lie[" hG "]" => lieForms (n := SequenceAverages.N0 S) hG
local notation "Chart" => Forms × Tensors × Scalars × Forms
local notation "Source" => Tensors × Scalars × Forms
local notation "LogU" => (fun W : Matˣ => LogM (W : Mat))

/-- The gradient and divergence identities at a physical chart point,
including the analytic source functions used on its whole small ball. -/
theorem retainedDivergence_fixed_gradients_at (hG : G.LieInput) (ΩD : Set Torus)
    (U : Cfg) (X : Forms) (K : Tensors) (ψ : Scalars) (p : Forms)
    (D : Chart × Forms → Rows[ΩD]) {δ Bg θ Bd κRef γb CT α₁ β γ CQ a' C₄ : ℝ}
    (hOps : RetainedDivergenceOperatorsAt hG ΩD U X K ψ p δ Bg θ Bd κRef γb CT α₁ β γ CQ) :
    let q₀ : Chart := (X,K,ψ,p)
    let W := S.ef ⁻¹' ΩD
    let V (q : Chart) := AverageHolo.moveC U (truncD S W q.1)
    let J (q : Chart) := landauDivergenceCurrent (V q) q.2.1 q.2.2.1 q.2.2.2
    let P := piF1 hG W
    let n := landauFieldNorm (V q₀) (fun _ => 1)
    let ns := retainedDivergenceOperatorSourceNorm (V q₀) (fun _ => 1) β
    let N₀ (z : Chart × Lie[hG]) :=
      retainedPotentialGradient hG
        (fun A => retainedPotential hG ΩD (V z.1) (J z.1) (fun W => D (z.1,W)) A.val) z.2
    let N₁ (z : Chart × Lie[hG]) :=
      retainedPotentialGradient hG
        (fun A => retainedPotentialPi hG ΩD (V z.1) (J z.1) (fun W => D (z.1,W)) A.val) z.2
    let S₀ (A : Lie[hG]) := retainedDivergenceFixedSourcesZero hG ΩD (V q₀) (J q₀) K ψ p (fun W => D (q₀,W)) A.val
    let S₁ (A : Lie[hG]) := retainedDivergenceFixedSourcesOne hG ΩD (V q₀) (J q₀) (fun W => D (q₀,W)) A.val
    (∀ i x, V q₀ i x ∈ G.complexified) →
    (∀ f : Scalars, AnalyticAt ℂ (fun q => Gp S hG (fun _ => True) LogU (V q) 1 W f) q₀) →
    (∀ f : Scalars, AnalyticAt ℂ (fun q => PsD S hG (fun _ => True) LogU (V q) 1 W f) q₀) →
    (∀ f : Scalars, AnalyticAt ℂ (fun q => RsD S hG (fun _ => True) LogU (V q) 1 W f) q₀) →
    (∀ A : Lie[hG], n A.val ≤ a' →
      AnalyticAt ℂ (fun B : Forms => D (q₀,B)) A.val ∧ AnalyticAt ℂ D (q₀,A.val) ∧
      AnalyticAt ℂ N₀ (q₀,A) ∧ AnalyticAt ℂ N₁ (q₀,A)) →
    (∀ A : Lie[hG], n A.val ≤ a' →
      ns (S₀ A).1 (S₀ A).2.1 (S₀ A).2.2 ≤ C₄ * n A.val^2 ∧
      ns (S₁ A).1 (S₁ A).2.1 (S₁ A).2.2 ≤ C₄ * n A.val^2) →
    ∃ s₀ s₁ : Chart × Lie[hG] → Source,
      ∀ A : Lie[hG], n A.val ≤ a' →
        let z := (q₀,A)
        AnalyticAt ℂ s₀ z ∧ AnalyticAt ℂ s₁ z ∧
        (∀ᶠ q in 𝓝 z, P (landauDivergenceCurrent (V q.1) (s₀ q).1 (s₀ q).2.1 (s₀ q).2.2) = P (N₀ q)) ∧
        (∀ᶠ q in 𝓝 z, P (landauDivergenceCurrent (V q.1) (s₁ q).1 (s₁ q).2.1 (s₁ q).2.2) = P (N₁ q)) ∧
        ns (s₀ z).1 (s₀ z).2.1 (s₀ z).2.2 ≤ (Real.sqrt N * C₄) * n A.val^2 ∧
        ns (s₁ z).1 (s₁ z).2.1 (s₁ z).2.2 ≤ (Real.sqrt N * C₄) * n A.val^2 := by
  intro q₀ W V J P n ns N₀ N₁ S₀ S₁ hV hG' hP hR hA hN
  let E := Chart × Lie[hG]
  let Xf (z : E) := z.1.1
  let Kf (z : E) := z.1.2.1
  let ψf (z : E) := z.1.2.2.1
  let pf (z : E) := z.1.2.2.2
  let Jf (z : E) := J z.1
  let T (z : E) := (z.1,z.2.val)
  let H (z : E) := retainedLinearisingHpi hG ΩD (V z.1) (Jf z)
  let v (z : E) := H z (D (T z))
  let d (z : E) := retainedFunctionalData ΩD (V z.1) (Jf z)
  let k₀ (z : E) := -retainedDivergenceVertexTensorL hG (d z) (Kf z) (v z)
  let ψ₁ (z : E) := retainedFunctionalGauge hG ΩD (V z.1) (v z)
  let ψ₀ (z : E) := ψ₁ z - retainedDivergenceVertexScalarL hG (d z) (Kf z) (ψf z) (pf z) (v z)
  let s₀ (z : E) : Source := (k₀ z,ψ₀ z,
    retainedDivergenceCompleteValue hG ΩD (V z.1) (N₀ z) (k₀ z) (ψ₀ z))
  let s₁ (z : E) : Source := (0,ψ₁ z,
    retainedDivergenceCompleteValue hG ΩD (V z.1) (N₁ z) 0 (ψ₁ z))
  let J₀ := landauDivergenceCurrent (V q₀) K ψ p
  let d₀ := retainedFunctionalData ΩD (V q₀) J₀
  have hVertex (v : Forms) : dirichletDeltaPi S hG d₀ v =
      landauDivergenceCurrent (V q₀) (retainedDivergenceVertexTensorL hG d₀ K v)
        (retainedDivergenceVertexScalarL hG d₀ K ψ p v)
        (retainedDivergenceVertexValueL hG d₀ K ψ p v) := by
    obtain ⟨k,s,m,hVertex,_⟩ := hOps.2.2.2.2
    have h := hVertex v
    have hk : k v = retainedDivergenceVertexTensorL hG d₀ K v := h.1
    have hs : s v = retainedDivergenceVertexScalarL hG d₀ K ψ p v :=
      h.2.1.trans (retainedDivergenceVertexScalarL_apply hG d₀ K ψ p v).symm
    have hm : m v = retainedDivergenceVertexValueL hG d₀ K ψ p v := h.2.2.1
    exact h.2.2.2.trans (congrArg₂ (fun a b => landauDivergenceCurrent (V q₀) a b (m v)) hk hs |>.trans
      (congrArg (landauDivergenceCurrent (V q₀) _ _) hm))
  refine ⟨s₀,s₁,?_⟩
  intro A hAs
  let z : E := (q₀,A)
  obtain ⟨hD,hDA,hN₀,hN₁⟩ := hA A hAs
  have hT : AnalyticAt ℂ T z := analyticAt_fst.prod
    (((lieForms hG).subtypeL.analyticAt A).fun_comp (analyticAt_snd : AnalyticAt ℂ Prod.snd z))
  have hDv : AnalyticAt ℂ (fun z => D (T z)) z := hDA.fun_comp (f := T) hT
  have hH (μ : Rows[ΩD]) : AnalyticAt ℂ (fun z => H z μ) z := by
    have h := (hOps.1.2.2 μ).1
    change AnalyticAt ℂ (fun z : E => dirichletHpi hG ΩD (V z.1) (Jf z) (retainedLayerExtendL ΩD μ)) z
    rw [retainedLayerExtendL_eq ΩD μ]
    exact h.fun_comp (f := (Prod.fst : E → Chart)) (analyticAt_fst : AnalyticAt ℂ Prod.fst z)
  have hv : AnalyticAt ℂ v z := analyticAt_linearMap_apply hH hDv
  have hXf : AnalyticAt ℂ Xf z := analyticAt_fst.comp analyticAt_fst
  have hRest : AnalyticAt ℂ (fun z : E => z.1.2) z := analyticAt_snd.comp analyticAt_fst
  have hKf : AnalyticAt ℂ Kf z := analyticAt_fst.comp hRest
  have hTail : AnalyticAt ℂ (fun z : E => z.1.2.2) z := analyticAt_snd.comp hRest
  have hψf : AnalyticAt ℂ ψf z := analyticAt_fst.comp hTail
  have hpf : AnalyticAt ℂ pf z := analyticAt_snd.comp hTail
  obtain ⟨hGrad,hHess⟩ := retained_potential_gradient_lemma hG ΩD (V q₀) hV J₀ (fun B => D (q₀,B))
    A hD hOps.1.1.1.2.1
  have hGradEq := retainedDivergence_fixed_gradient_sources hG ΩD (V q₀) K ψ p (fun B => D (q₀,B)) A
  have hEq :
      P (landauDivergenceCurrent (V q₀) (S₀ A).1 (S₀ A).2.1 (S₀ A).2.2) = P (N₀ (q₀,A)) ∧
      P (landauDivergenceCurrent (V q₀) (S₁ A).1 (S₁ A).2.1 (S₁ A).2.2) = P (N₁ (q₀,A)) := by
    with_reducible exact hGradEq hGrad hHess hVertex
  obtain ⟨hEq₀,hEq₁⟩ := hEq
  obtain ⟨hN₀b,hN₁b⟩ := hN A hAs
  have hS := retainedDivergence_fixed_source_family hG ΩD U Xf Jf v pf N₀ N₁ Kf ψf
    (fun z => S₀ z.2) (fun z => S₁ z.2) z (β := β) (M := C₄ * n A.val^2) hXf hv hKf hψf hpf hN₀ hN₁
    (fun f => (hG' f).fun_comp (f := (Prod.fst : E → Chart)) (analyticAt_fst : AnalyticAt ℂ Prod.fst z))
    (fun f => (hP f).fun_comp (f := (Prod.fst : E → Chart)) (analyticAt_fst : AnalyticAt ℂ Prod.fst z))
    (fun f => (hR f).fun_comp (f := (Prod.fst : E → Chart)) (analyticAt_fst : AnalyticAt ℂ Prod.fst z))
  have hk₀ : (S₀ A).1 = k₀ z := by
    dsimp only [S₀,retainedDivergenceFixedSourcesZero,k₀,d,Kf,v,H,T,Jf,z,q₀]
  have hψ₀ : (S₀ A).2.1 = ψ₀ z := by
    dsimp only [S₀,retainedDivergenceFixedSourcesZero,ψ₀,ψ₁,d,Kf,ψf,pf,v,H,T,Jf,z,q₀]
  have hk₁ : (S₁ A).1 = 0 := rfl
  have hψ₁ : (S₁ A).2.1 = ψ₁ z := by
    dsimp only [S₁,retainedDivergenceFixedSourcesOne,ψ₁,v,H,T,Jf,z,q₀]
  with_reducible specialize hS hk₀ hψ₀ hk₁ hψ₁
  with_reducible specialize hS hEq₀ hEq₁ hN₀b hN₁b
  have hmul : Real.sqrt N * (C₄ * n A.val^2) = (Real.sqrt N * C₄) * n A.val^2 := (mul_assoc ..).symm
  with_reducible exact (⟨hS.1,hS.2.1,Filter.Eventually.of_forall hS.2.2.1,Filter.Eventually.of_forall hS.2.2.2.1,
    hS.2.2.2.2.1.trans_eq hmul,hS.2.2.2.2.2.trans_eq hmul⟩)
end

end CoreLean.WalkLocal
