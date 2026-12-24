module

public import CoreLean.RetainedTripleWeightedSource
public import CoreLean.RetainedPotentialJoint

@[expose] public section

/-! The canonical analytic Hessian decomposition on the supported fine space. -/

namespace CoreLean.WalkLocal

open Lattices LatticePaths SeqDom SequenceIndex SequenceAverages SequenceOperators PairConcrete
  SmallFieldBlocks SFBounds SFAnalytic BlockFormDirichlet RetainedVariational Transports
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Source" => Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Forms
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)

/-- The curl and the supported curvature value give a canonical linear
choice of Hessian sources that varies analytically with the background. -/
def retainedTripleHessianSources (hG : G.LieInput) (ΩD : Set Torus) (V : Cfg) : Forms →ₗ[ℂ] Source where
  toFun A := (D1 (aC S) V A,0,piF1 hG (S.ef ⁻¹' ΩD) (hessOp' (aC S) hG V A))
  map_add' A B := by
    have hD := D1_add_smul (aC S) V A B 1
    have hΔ := hessOp'_add_smul (aC S) hG (aC_ne S) V A B 1
    simp only [one_smul] at hD hΔ
    simp only [hD,hΔ,map_add,Prod.mk_add_mk,zero_add]
  map_smul' z A := by
    have hD := D1_add_smul (aC S) V 0 A z
    have hΔ := hessOp'_add_smul (aC S) hG (aC_ne S) V 0 A z
    have hd : D1 (aC S) V (0 : Forms) = 0 := by
      funext i j x
      simp [D1, Dfw, Ad]
    have hh : hessOp' (aC S) hG V (0 : Forms) = 0 := hessOp'_zero (aC S) hG (aC_ne S) V
    simp only [zero_add,hd,hh] at hD hΔ
    simp only [hD,hΔ,map_smul,Prod.smul_mk,smul_zero,RingHom.id_apply]

/-- This choice gives the actual compressed Hessian and Lie-valued sources. -/
theorem retainedTripleHessianSources_spec (hG : G.LieInput) (ΩD : Set Torus) (V : Cfg)
    (hV : ∀ i x, V i x ∈ G.complexified) (A : Forms) (hA : ∀ i x, A i x ∈ G.lieC) :
    RetainedTripleLieSource G (retainedTripleHessianSources hG ΩD V A) ∧
      retainedTripleCompress hG ΩD (retainedTripleSource V (retainedTripleHessianSources hG ΩD V A)) =
        retainedTripleCompress hG ΩD (hessLin (aC S) hG (aC_ne S) V A) := by
  let P := retainedTripleCompress hG ΩD
  let p := hessOp' (aC S) hG V A
  refine ⟨⟨D1_mem (aC S) hG hV hA,fun i j x => congrFun (D1_antisymm (aC S) V A j i) x,
    fun _ => (G.lieCSubmodule hG).zero_mem,QLieC.piF1_mem hG (S.ef ⁻¹' ΩD) p⟩,?_⟩
  change P (Ds2 (aC S) V (D1 (aC S) V A) + D0 (aC S) V 0 + (P p).val) =
    P (Ds2 (aC S) V (D1 (aC S) V A) + p)
  rw [show D0 (aC S) V 0 = 0 from map_zero (D0L (aC S) V),add_zero,map_add,map_add,
    retainedTripleCompress_self]

private theorem triple_holder_swap (V : Cfg) (w : Bp S → ℝ) (β σ : ℝ)
    (f : Fin 4 × Fin 4 → Fine → Mat) :
    landauLocalHolderNorm V w β σ (fun i : Fin 4 × Fin 4 => f i.swap) = landauLocalHolderNorm V w β σ f := by
  unfold landauLocalHolderNorm
  apply congrArg iSup
  funext y
  have h {P : (Fine → Mat) → Prop} :
      (∃ i : Fin 4 × Fin 4, P (f i.swap)) ↔ ∃ i : Fin 4 × Fin 4, P (f i) :=
    ⟨fun ⟨i,hi⟩ => ⟨i.swap,hi⟩,fun ⟨i,hi⟩ => ⟨i.swap,by simpa only [Prod.swap_swap] using hi⟩⟩
  let j := S.toDomSeq.sc y.1
  let U : Set Fine := {x | Blocks.dinf y.1 x < S.L^j}
  have hv : {t | ∃ (i : Fin 4 × Fin 4) (x : Fine), x ∈ U ∧ t = ‖f i.swap x‖} =
      {t | ∃ (i : Fin 4 × Fin 4) (x : Fine), x ∈ U ∧ t = ‖f i x‖} :=
    Set.ext fun t => h (P := fun g => ∃ x, x ∈ U ∧ t = ‖g x‖)
  let est (t : ℝ) (g : Fine → Mat) := ∃ x x' path, x ∈ U ∧ x' ∈ U ∧ x ≠ x' ∧
      Blocks.d1 x x' ≤ S.L^j ∧ IsShortest x x' path ∧
      t = ((Blocks.d1 x x' : ℝ) / (S.L : ℝ)^j)^(-β) * ‖Ad (V.hol path) (g x') - g x‖
  have hm : {t | ∃ i : Fin 4 × Fin 4, est t (f i.swap)} = {t | ∃ i : Fin 4 × Fin 4, est t (f i)} :=
    Set.ext fun t => h (P := est t)
  change _ * (_ + sSup {t | ∃ i : Fin 4 × Fin 4, est t (f i.swap)}) =
    _ * (_ + sSup {t | ∃ i : Fin 4 × Fin 4, est t (f i)})
  rw [hm,hv]

/-- The covariant curl uses two of the covariant first differences. -/
theorem retainedTripleHessianSources_curl_bound (V : Cfg) (w : Bp S → ℝ)
    (hw : ∀ y, 0 < w y) (β : ℝ) (A : Forms) :
    landauLocalHolderNorm V w β (-2) (fun i : Fin 4 × Fin 4 => D1 (aC S) V A i.1 i.2) ≤
      2 * retainedDivergenceOperatorGradientNorm V w β A := by
  let f (i : Fin 4 × Fin 4) := Dfw (aC S) V i.1 (A i.2)
  let f' (i : Fin 4 × Fin 4) := f i.swap
  have h := retained_divergence_local_norm_sub_le V w hw β (-2) f f'
  rw [show landauLocalHolderNorm V w β (-2) f' =
      retainedDivergenceOperatorGradientNorm V w β A from triple_holder_swap V w β (-2) f] at h
  change landauLocalHolderNorm V w β (-2) (f - f') ≤
    2 * landauLocalHolderNorm V w β (-2) f
  exact h.trans_eq (two_mul _).symm

/-- The covariant curl uses two of the covariant first differences, and
the curvature value uses the same supported regional Hessian bound. -/
theorem retainedTripleHessianSources_bound (hG : G.LieInput) (ΩD : Set Torus) (V : Cfg)
    (hRM : 1 ≤ S.R * S.L ^ S.mM) {ε β σ : ℝ} (hε : 0 ≤ ε) (hεh : ε ≤ 1/2) (hσ : 0 ≤ σ)
    (hTr : ∀ i x (Z : Mat), ‖Ad (V i x) Z‖ ≤ 2 * ‖Z‖)
    (hP : ∀ j ≤ S.k, PlaqBound V (S.toDomSeq.Ω j ∩ nearD S (S.ef ⁻¹' ΩD))
      (ε * (a0 S / sp S.L S.k j)^2))
    (w : Bp S → ℝ) (hw : landauWeightOfRate σ w) (A : Forms) :
    let F := retainedTripleHessianSources hG ΩD V A
    let CΔ := (252 * (N : ℝ) * Real.sqrt N * Real.sqrt N * (S.L : ℝ)^3 * ε) *
      Real.exp (σ * (4 + 3 * (S.L : ℝ)))
    retainedDivergenceOperatorSourceNorm V w β F.1 F.2.1 F.2.2 ≤
      (2 + CΔ) * retainedTripleResponseNorm V w β A := by
  intro F CΔ
  let f (i : Fin 4 × Fin 4) := Dfw (aC S) V i.1 (A i.2)
  let n := landauFieldNorm V w A
  let k := retainedDivergenceOperatorGradientNorm V w β A
  have hK := retainedTripleHessianSources_curl_bound V w hw.1 β A
  have hP' : landauValueNorm w (-3) F.2.2 ≤ CΔ * n :=
    retained_triple_weighted_hessian_value hG (S.ef ⁻¹' ΩD) V hRM hε hεh hσ hP hTr A w hw
  have hn : 0 ≤ n := landauFieldNorm_nonneg V w (fun y => (hw.1 y).le) A
  have hk : 0 ≤ k := solution_holder_local_norm_nonneg V w hw.1 β (-2) f ⟨bc S.toDomSeq 0,bc_mem_detB S 0⟩
  have hΔ : 0 ≤ CΔ := by dsimp only [CΔ]; positivity
  change landauLocalHolderNorm V w β (-2) (fun i : Fin 4 × Fin 4 => D1 (aC S) V A i.1 i.2) +
    landauLocalHolderNorm V w β (-2) (0 : Unit → Fine → Mat) + landauValueNorm w (-3) F.2.2 ≤
      (2+CΔ) * (n+k)
  rw [retained_divergence_local_norm_zero V w hw.1 β (-2),add_zero]
  exact (add_le_add hK hP').trans (by nlinarith only [hn,hk,mul_nonneg hΔ hk])

/-- Holomorphic backgrounds and variations give a holomorphic choice of
the physical Hessian sources. -/
theorem retainedTripleHessianSources_analyticAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (hG : G.LieInput) (ΩD : Set Torus) {V : E → Cfg} {A : E → Forms} {q : E}
    (hV : ∀ i x, AnalyticAt ℂ (fun u => (V u i x : Mat)) q) (hA : AnalyticAt ℂ A q) :
    AnalyticAt ℂ (fun u => retainedTripleHessianSources hG ΩD (V u) (A u)) q := by
  let K (u : E) : Forms →ₗ[ℂ] Form2 N (SequenceAverages.N0 S) :=
    (LinearMap.fst ℂ _ _) ∘ₗ retainedTripleHessianSources hG ΩD (V u)
  let p (u : E) : Forms →ₗ[ℂ] Forms :=
    (LinearMap.snd ℂ _ _) ∘ₗ (LinearMap.snd ℂ _ _) ∘ₗ retainedTripleHessianSources hG ΩD (V u)
  have hK (Z : Forms) : AnalyticAt ℂ (fun u => K u Z) q :=
    analyticAt_pi_iff.2 fun i => analyticAt_pi_iff.2 fun j =>
      analyticAt_pi_iff.2 fun x => D1_analyticAt_of_links (aC S) hV Z i j x
  have hp (Z : Forms) : AnalyticAt ℂ (fun u => p u Z) q := by
    have h : AnalyticAt ℂ (fun u => hessOp' (aC S) hG (V u) Z) q :=
      analyticAt_pi_iff.2 fun i => analyticAt_pi_iff.2 fun x => hessOp'_analyticAt_of_links hG (aC S) hV Z i x
    exact (LinearMap.toContinuousLinearMap (piF1 hG (S.ef ⁻¹' ΩD))).analyticAt _ |>.comp h
  have hk := analyticAt_linearMap_apply hK hA
  have hv := analyticAt_linearMap_apply hp hA
  exact hk.prod (analyticAt_const.prod hv)

end

end CoreLean.WalkLocal
