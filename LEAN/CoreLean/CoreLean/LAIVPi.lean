module

public import CoreLean.ParameterContinuity
public import CoreLean.LADirectHolo

@[expose] public section

/-! # `lem:parameter-continuity` on the `𝔤^c`-valued data, and the constituents of the second kind

The functions of the boxes are functions of the `𝔤^c`-valued data `B : ι → 𝔤^c`, a type which `parameter_continuity`
reads as the submodule `LieField` of `ι → M_N(ℂ)`; the two are identified by a continuous linear equivalence
(`dataFieldEquiv`), under which the real points correspond. `parameter_continuity_data` is
`lem:parameter-continuity` with `m = 1` on a convex open set of data, in the applied form used by the terms
`eq:cube-terms`: `(h, B, v) ↦ DF_h(B)[v]` is continuous.

The constituents of the second kind: BALABAN_CORE.tex, proof of `prop:localised-action`(iv): "For a constituent of
the second kind, `𝖪_𝔠 = −β_j∫₀¹𝖣^a(t) dt` with a function `𝖣^a` of the configuration and of `𝓗` alone
(`lem:direct-action`), holomorphic in `𝓗`; it is continuous in `h`." (`KAction_param_continuous`).
* `dataFieldEquiv`, `parameter_continuity_data`, `KAction_eq_mul`, `KAction_param_continuous`. -/

open Set Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace ParameterContinuity

variable {N : ℕ} {ι : Type*} [Fintype ι]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The `𝔤^c`-valued data as the fields of `LieField`.** -/
def dataFieldEquiv (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats) :
    (ι → G.lieCSubmodule hG) ≃L[ℂ] LieField (ι := ι) G hGc :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun B => ⟨fun i => (B i : Mat), Submodule.mem_pi.mpr fun i _ => (B i).2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun w => fun i => ⟨w.val i, Submodule.mem_pi.mp w.property i (mem_univ i)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

lemma dataFieldEquiv_val (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats) (B : ι → G.lieCSubmodule hG)
    (i : ι) : (dataFieldEquiv G hG hGc B).val i = (B i : Mat) := rfl

lemma dataFieldEquiv_symm_val (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (w : LieField (ι := ι) G hGc) (i : ι) : (((dataFieldEquiv G hG hGc).symm w i : G.lieCSubmodule hG) : Mat) =
      w.val i := rfl

/-- **`lem:parameter-continuity` on a convex open set of `𝔤^c`-valued data**, with `m = 1` in the applied form: if `F_h`
is holomorphic on `D`, bounded uniformly in `h`, and continuous in `h` at the real data of `D ∩ V'` for an open set
`V'` with `0 ∈ D ∩ V'`, then `(h, B, v) ↦ DF_h(B)[v]` is continuous on `𝒫 × D × (ι → 𝔤^c)`. -/
theorem parameter_continuity_data {P : Type*} [TopologicalSpace P] (G : GaugeGroup N) (hG : G.LieInput)
    (hGc : IsClosed G.mats) {D : Set (ι → G.lieCSubmodule hG)} (hD : IsOpen D) (hDc : Convex ℝ D)
    {V' : Set (ι → G.lieCSubmodule hG)} (hV' : IsOpen V') (h0 : 0 ∈ D ∩ V')
    {F : P → (ι → G.lieCSubmodule hG) → ℂ} (hF : ∀ p, AnalyticOnNhd ℂ (F p) D) {K : ℝ}
    (hb : ∀ p, ∀ B ∈ D, ‖F p B‖ ≤ K)
    (hreal : ∀ B ∈ D ∩ V', (∀ i, ((B i : G.lieCSubmodule hG) : Mat) ∈ G.lie) → Continuous (F · B)) :
    ContinuousOn (fun y : P × (ι → G.lieCSubmodule hG) × (ι → G.lieCSubmodule hG) => fderiv ℂ (F y.1) y.2.1 y.2.2)
      (univ ×ˢ (D ×ˢ univ)) := by
  set e := dataFieldEquiv (ι := ι) G hG hGc with he
  set D' : Set (LieField (ι := ι) G hGc) := e.symm ⁻¹' D with hD'
  have hD'o : IsOpen D' := hD.preimage e.symm.continuous
  have hD'c : Convex ℝ D' := hDc.linear_preimage (e.symm.toContinuousLinearMap.restrictScalars ℝ).toLinearMap
  set V : Set (LieField (ι := ι) G hGc) := {w | e.symm w ∈ D ∩ V' ∧ ∀ i, w.val i ∈ G.lie} with hV
  have hVo : ∀ w ∈ V, ∃ ε > 0, ∀ v : LieField (ι := ι) G hGc, (∀ i, v.val i ∈ G.lie) → ‖v - w‖ < ε → v ∈ V := by
    rintro w ⟨hw, -⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 ((hD.inter hV').preimage e.symm.continuous) w hw
    exact ⟨ε, hε, fun v hv hn => ⟨hball (by rwa [Metric.mem_ball, dist_eq_norm]), hv⟩⟩
  have hVne : V.Nonempty := ⟨0, by rw [Set.mem_setOf_eq, map_zero]; exact h0, fun _ => G.zero_mem_lie⟩
  have hF' : ∀ p, AnalyticOnNhd ℂ (fun w => F p (e.symm w)) D' := fun p w hw =>
    (hF p _ hw).comp (e.symm.toContinuousLinearMap.analyticAt w)
  have hb' : ∀ p, ∀ w ∈ D', ‖F p (e.symm w)‖ ≤ K := fun p w hw => hb p _ hw
  have hreal' : ∀ w ∈ V, Continuous (fun p => F p (e.symm w)) := fun w hw =>
    hreal _ hw.1 fun i => by rw [dataFieldEquiv_symm_val]; exact hw.2 i
  have hcont := (parameter_continuity (D := D') (V := V) G hGc hD'o hD'c (fun w hw => hw.1.1) (fun w hw => hw.2) hVne
    hVo hF' (K := max K 0) (le_max_right K 0) (fun p w hw => (hb' p w hw).trans (le_max_left _ _)) hreal' 1).2
  -- the derivative of `F_h` through the equivalence
  have hfd : ∀ p, ∀ B ∈ D, ∀ v, fderiv ℂ (F p) B v =
      iteratedFDeriv ℂ 1 (fun w => F p (e.symm w)) (e B) (fun _ => e v) := fun p B hB v => by
    rw [iteratedFDeriv_one_apply]
    have hd : DifferentiableAt ℂ (fun w => F p (e.symm w)) (e B) :=
      (hF' p (e B) (by show e.symm (e B) ∈ D; rwa [ContinuousLinearEquiv.symm_apply_apply])).differentiableAt
    have hc := hd.hasFDerivAt.comp B e.hasFDerivAt
    have heq : ((fun w => F p (e.symm w)) ∘ e) = F p := funext fun B' => by
      simp only [Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply]
    rw [heq] at hc
    rw [hc.fderiv]
    rfl
  rw [continuousOn_iff_continuous_domRestrict]
  let φ : (univ ×ˢ (D ×ˢ univ) : Set (P × (ι → G.lieCSubmodule hG) × (ι → G.lieCSubmodule hG))) →
      (P × D') × LieField (ι := ι) G hGc := fun y =>
    ((y.1.1, ⟨e y.1.2.1, by show e.symm (e y.1.2.1) ∈ D; rw [ContinuousLinearEquiv.symm_apply_apply]; exact y.2.2.1⟩),
      e y.1.2.2)
  have hφ : Continuous φ :=
    ((continuous_fst.comp continuous_subtype_val).prodMk
      ((e.continuous.comp (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))).subtype_mk _)).prodMk
      (e.continuous.comp (continuous_snd.comp (continuous_snd.comp continuous_subtype_val)))
  have hg : Continuous (fun y : (P × D') × LieField (ι := ι) G hGc =>
      iteratedFDeriv ℂ 1 (fun w => F y.1.1 (e.symm w)) y.1.2.val (fun _ => y.2)) :=
    continuous_eval.comp ((hcont.comp continuous_fst).prodMk (continuous_pi fun _ => continuous_snd))
  refine (hg.comp hφ).congr fun y => ?_
  exact (hfd y.1.1 y.1.2.1 y.2.2.1 y.1.2.2).symm

end ParameterContinuity

namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete StepCubes

variable {N : ℕ} [NeZero N]

omit [NeZero N] in
/-- `𝖪_𝔠` of the second kind is `β_j` times its value at `β_j = 1`. -/
theorem KAction_eq_mul {S : SeqDom} {n : ℕ} (β : ℝ) (φ : Site (SequenceAverages.N0 S) → ℝ) (j : ℕ)
    (z : Site (SequenceAverages.N0 S)) (i : GIdx S n) (U : Config N (SequenceAverages.N0 S))
    (H : Form1 N (SequenceAverages.N0 S)) : KAction β φ j z i U H = (β : ℂ) * KAction 1 φ j z i U H := by
  unfold KAction
  push_cast
  ring

/-- **The constituents of the second kind are continuous in the parameter and the field**, for continuous `β`. -/
theorem KAction_param_continuous {S : SeqDom} {n : ℕ} {P : Type*} [TopologicalSpace P] {β : P → ℝ}
    (hβ : Continuous β) (φ : Site (SequenceAverages.N0 S) → ℝ) (j : ℕ) (z : Site (SequenceAverages.N0 S))
    (i : GIdx S n) (U : Config N (SequenceAverages.N0 S)) :
    Continuous (fun x : P × Form1 N (SequenceAverages.N0 S) => KAction (β x.1) φ j z i U x.2) := by
  have h1 : Continuous (fun H : Form1 N (SequenceAverages.N0 S) => KAction 1 φ j z i U H) :=
    continuous_iff_continuousAt.2 fun H => (KAction_analyticAt 1 φ j z i U H).continuousAt
  refine ((Complex.continuous_ofReal.comp (hβ.comp continuous_fst)).mul (h1.comp continuous_snd)).congr fun x => ?_
  exact (KAction_eq_mul _ φ j z i U x.2).symm

end RetainedSmallField
end CoreLean
