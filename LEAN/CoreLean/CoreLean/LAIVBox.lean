module

public import CoreLean.CubeTerms1
public import CoreLean.CubeTerms2
public import Mathlib.Topology.UniformSpace.Ascoli

@[expose] public section

/-! # `prop:localised-action`(iv): the box integrals are continuous in the parameter

BALABAN_CORE.tex, proof of `prop:localised-action`(iv), constituents of the third kind: "The data `B^Z(𝐀'_t)` and
`DB^Z(𝐀'_t)[ζ𝓗]` are holomorphic in `𝓗` […]. Hence each term of (cube-terms) is continuous in `h` and `𝓗`."

`boxInt_continuousAt`: the box integral `∫₀¹ DF(B^Z_h(t𝐀'))[DB^Z_h(t𝐀')[δ𝐀]] dt` is continuous at a point where the
map `(h, 𝐀) ↦ B^Z_h(𝐀)` is holomorphic along the segment `t ↦ (h, t𝐀')`, `t ∈ [0, 1]`, with its data in a polydisc
`‖B‖ < r` on which `(p, B, v) ↦ DF_p(B)[v]` is continuous. The segment being compact, the set of `(h, 𝐀)` at which the
map is holomorphic with data in the polydisc, an open set, contains the segments of all nearby points; there the
integrand is jointly continuous, and so is its integral over `[0, 1]`.
* `continuous_cubeAp`, `continuous_cubeFieldA`, `continuousOn_fderiv_const`, `fderiv_boxB_eq`, `boxInt_continuousAt`. -/

open Set Filter Metric Topology
open scoped Matrix.Norms.L2Operator Interval

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete RetainedVariational StepCubes

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

omit [NeZero N] in
/-- `𝓗 ↦ 𝐀'` of a cube (`cubeAp`) is continuous. -/
theorem continuous_cubeAp (S : SeqDom) (n : ℕ) (k : Fin 4 → Fin (stepQ S n))
    (Θ : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ) : Continuous (cubeAp S n k Θ) := by
  classical
  refine continuous_pi fun μ => continuous_pi fun x => ?_
  change Continuous fun H : Form1 N (SequenceAverages.N0 S) =>
    if x ∈ bondsOf (fineSet S (cube4 S n k)) μ then Ad (Θ x) (H μ x) else 0
  split_ifs
  · change Continuous fun H : Form1 N (SequenceAverages.N0 S) =>
      ((Θ x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat) * H μ x * (((Θ x)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat)
    fun_prop
  · exact continuous_const

omit [NeZero N] in
/-- `𝓗 ↦ δ𝐀` of a cube (`cubeFieldA`) is continuous. -/
theorem continuous_cubeFieldA (S : SeqDom) (Θ : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (ζ : Site (SequenceAverages.N0 S) → ℝ) : Continuous (cubeFieldA S Θ ζ) := by
  refine continuous_pi fun ν => continuous_pi fun y => ?_
  change Continuous fun H : Form1 N (SequenceAverages.N0 S) =>
    ((Θ y : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat) * (((ζ y : ℝ) : ℂ) • H ν y) *
      (((Θ y)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat)
  fun_prop

omit [NeZero N] in
/-- The derivative of a box function holomorphic on a polydisc is continuous on it, jointly with a parameter on which
it does not depend. -/
theorem continuousOn_fderiv_const {hG : G.LieInput} {ι Y : Type*} [Fintype ι] [TopologicalSpace Y]
    {F : (ι → G.lieCSubmodule hG) → ℂ} {r : ℝ} (hF : ∀ B, ‖B‖ < r → AnalyticAt ℂ F B) :
    ContinuousOn (fun y : Y × (ι → G.lieCSubmodule hG) × (ι → G.lieCSubmodule hG) => fderiv ℂ F y.2.1 y.2.2)
      (univ ×ˢ (ball 0 r ×ˢ univ)) := fun y hy => by
  have h1 : ContinuousAt (fun y : Y × (ι → G.lieCSubmodule hG) × (ι → G.lieCSubmodule hG) => fderiv ℂ F y.2.1) y :=
    ContinuousAt.comp (g := fderiv ℂ F) (hF y.2.1 (mem_ball_zero_iff.1 hy.2.1)).fderiv.continuousAt
      (continuous_fst.comp continuous_snd).continuousAt
  exact (h1.clm_apply (continuous_snd.comp continuous_snd).continuousAt).continuousWithinAt

/-- The derivative of `B^Z_h` in the field is the partial derivative of the map `(h, 𝐀) ↦ B^Z_h(𝐀)`. -/
theorem fderiv_boxB_eq {hG : G.LieInput} {S : SeqDom} (Q : PairSetting hG S) (Z : Set (Tor (ellT S.L S.mT))) {j : ℕ}
    (hj : j ≤ S.k) {h A : Form1 N (SequenceAverages.N0 S)}
    (hd : DifferentiableAt ℂ (fun p : Form1 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) =>
      boxB Q Z j hj p.1 p.2) (h, A)) (δA : Form1 N (SequenceAverages.N0 S)) :
    fderiv ℂ (boxB Q Z j hj h) A δA =
      fderiv ℂ (fun p : Form1 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) => boxB Q Z j hj p.1 p.2)
        (h, A) (0, δA) := by
  have hc := hd.hasFDerivAt.comp A (hasFDerivAt_prodMk_right (𝕜 := ℂ) h A)
  have e : ((fun p : Form1 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) => boxB Q Z j hj p.1 p.2) ∘
      Prod.mk h) = boxB Q Z j hj h := rfl
  rw [e] at hc
  rw [hc.fderiv]
  rfl

/-- **The box integral is continuous** (see the module documentation). -/
theorem boxInt_continuousAt {hG : G.LieInput} {S : SeqDom} (Q : PairSetting hG S) (Z : Set (Tor (ellT S.L S.mT)))
    {j : ℕ} (hj : j ≤ S.k) {Y : Type*} [TopologicalSpace Y]
    {F : Y → (LBond (zoneT S Q Z j hj) → G.lieCSubmodule hG) → ℂ} {r : ℝ}
    (hF : ContinuousOn (fun y : Y × (LBond (zoneT S Q Z j hj) → G.lieCSubmodule hG) ×
        (LBond (zoneT S Q Z j hj) → G.lieCSubmodule hG) => fderiv ℂ (F y.1) y.2.1 y.2.2)
      (univ ×ˢ (ball 0 r ×ˢ univ)))
    {hf Apf δAf : Y → Form1 N (SequenceAverages.N0 S)} (hhf : Continuous hf) (hAp : Continuous Apf)
    (hδ : Continuous δAf) {y₀ : Y}
    (hpath : ∀ t ∈ Icc (0 : ℝ) 1,
      AnalyticAt ℂ (fun p : Form1 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) =>
        boxB Q Z j hj p.1 p.2) (hf y₀, (t : ℂ) • Apf y₀) ∧
      ‖projL hG (boxB Q Z j hj (hf y₀) ((t : ℂ) • Apf y₀))‖ < r) :
    ContinuousAt (fun y => boxInt Q Z hj (F y) (hf y) (Apf y) (δAf y)) y₀ := by
  classical
  let Φ : Form1 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) → LBond (zoneT S Q Z j hj) → Mat :=
    fun p => boxB Q Z j hj p.1 p.2
  -- the points of holomorphy with data in the polydisc
  let A₀ : Set (Form1 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)) := {p | AnalyticAt ℂ Φ p}
  let O := A₀ ∩ Φ ⁻¹' {B | ‖projL hG B‖ < r}
  have hA₀ : IsOpen A₀ := isOpen_analyticAt ℂ Φ
  have hΦc : ContinuousOn Φ A₀ := fun p hp => (show AnalyticAt ℂ Φ p from hp).continuousAt.continuousWithinAt
  have hOo : IsOpen O :=
    hΦc.isOpen_inter_preimage hA₀ (isOpen_lt (continuous_norm.comp (projL hG).continuous) continuous_const)
  -- the segments
  let γ : Y × ℝ → Form1 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) := fun x =>
    (hf x.1, ((x.2 : ℝ) : ℂ) • Apf x.1)
  have hγ : Continuous γ :=
    (hhf.comp continuous_fst).prodMk ((Complex.continuous_ofReal.comp continuous_snd).smul (hAp.comp continuous_fst))
  have hev : ∀ᶠ y in 𝓝 y₀, ∀ t ∈ Icc (0 : ℝ) 1, γ (y, t) ∈ O :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun t ht =>
      hγ.continuousAt.preimage_mem_nhds (hOo.mem_nhds (hpath t ht))
  obtain ⟨W, hWsub, hWo, hy₀⟩ := mem_nhds_iff.1 hev
  refine (ContinuousOn.continuousAt ?_ (hWo.mem_nhds hy₀))
  -- the integrand with the variable clamped to `[0, 1]`
  let cl : ℝ → ℝ := fun t => (projIcc (0 : ℝ) 1 zero_le_one t : ℝ)
  have hcl : Continuous cl := continuous_subtype_val.comp continuous_projIcc
  have hcl01 : ∀ t, cl t ∈ Icc (0 : ℝ) 1 := fun t => (projIcc (0 : ℝ) 1 zero_le_one t).2
  let m : W × ℝ → Form1 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) := fun x => γ (x.1.val, cl x.2)
  have hm : Continuous m := hγ.comp ((continuous_subtype_val.comp continuous_fst).prodMk (hcl.comp continuous_snd))
  have hmO : ∀ x, m x ∈ O := fun x => hWsub x.1.2 (cl x.2) (hcl01 x.2)
  have hΦm : Continuous (fun x => Φ (m x)) :=
    continuous_iff_continuousAt.2 fun x => (hmO x).1.continuousAt.comp hm.continuousAt
  have hDΦm : Continuous (fun x => fderiv ℂ Φ (m x)) :=
    continuous_iff_continuousAt.2 fun x => (hmO x).1.fderiv.continuousAt.comp hm.continuousAt
  let φ : W × ℝ → Y × (LBond (zoneT S Q Z j hj) → G.lieCSubmodule hG) × (LBond (zoneT S Q Z j hj) → G.lieCSubmodule hG) :=
    fun x => (x.1.val, projL hG (Φ (m x)), projL hG (fderiv ℂ Φ (m x) (0, δAf x.1.val)))
  have hφ : Continuous φ :=
    (continuous_subtype_val.comp continuous_fst).prodMk (((projL hG).continuous.comp hΦm).prodMk
      ((projL hG).continuous.comp (hDΦm.clm_apply (continuous_const.prodMk
        (hδ.comp (continuous_subtype_val.comp continuous_fst))))))
  have hφs : ∀ x, φ x ∈ univ ×ˢ (ball 0 r ×ˢ univ) := fun x =>
    ⟨mem_univ _, mem_ball_zero_iff.2 (hmO x).2, mem_univ _⟩
  let f : W → ℝ → ℂ := fun w t => fderiv ℂ (F w.val) (projL hG (Φ (m (w, t))))
    (projL hG (fderiv ℂ Φ (m (w, t)) (0, δAf w.val)))
  have hfc : Continuous (Function.uncurry f) := hF.comp_continuous hφ hφs
  have hint := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := MeasureTheory.volume) hfc 0 1
  rw [continuousOn_iff_continuous_domRestrict]
  refine hint.congr fun w => ?_
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le zero_le_one] at ht
  have hmt : m (w, t) = (hf w.val, (t : ℂ) • Apf w.val) := by
    simp only [m, γ, cl, projIcc_of_mem zero_le_one ht]
  have hd := (hmO (w, t)).1.differentiableAt
  rw [hmt] at hd
  simp only [f, hmt]
  rw [fderiv_boxB_eq Q Z hj hd]

end RetainedSmallField
end CoreLean
