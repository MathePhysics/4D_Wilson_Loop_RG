module

public import CoreLean.ParamOneCritical
public import CoreLean.RemSmallRows
public import CoreLean.RetainedCriticalSupportedUniform
public import CoreLean.WalkSupportSet
public import CoreLean.WilsonLoop.Core.LocalisationFamilies

/-!
# The field with parameters at the parameters one

At the parameters `(1, …, 1)` the operators with parameters are the operators, and the function
`𝓗°(s; 𝔟)` is the critical solution of `thm:critical` with the Dirichlet domain of the families, at
a configuration which is critical on this domain (Core, `def:parameter-operators`,
`prop:parameter-field`, `thm:critical`(iii)).  `Core/StepLocalisationSolution.lean` has this for the
chart of a step on the torus.  Here it is stated for any families, so that it applies to the
sequences of the chain, whose configurations are regular on a support only.

## Main statements

* `ParameterFamilies.field_one_eq_retainedCriticalSolution`: `𝓗°(1; 𝔟)` is the critical solution at
  the rows `𝔟`, for all small data with values in `𝔤ᶜ`.
* `ParameterFamilies.field_congr_of_enl_subset`: the field reads the quadruple on every set which
  contains the sites of the walks.

## Implementation notes

The fixed points of the two sides are compared near `𝔟 = 0`, where the radius depends on the numbers
of the families, and both sides are holomorphic along the complex line through `𝔟`.

## References

* Core, `def:parameter-operators`, `prop:parameter-field`, `lem:walk-expansion-parameters`(iii),
  `thm:critical`, `thm:support`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator
open Filter Topology

noncomputable section

namespace CoreLean.WilsonLoop.ParameterFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal WalkFamilies
  RetainedVariational RetainedUnit SequenceOperators BlockFormDirichlet PairConcrete

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {T : SeqDom} {m n : ℕ} {κ : ℝ}
  {E : ParameterFamilies T hG m n κ} {Yc : Set (Tor (ellT T.L T.mT))}
  {σ : Finset (Tor (ellT T.L T.mT))} {Φ : Quad T N}
  {𝔟 : LBond T → Matrix (Fin N) (Fin N) ℂ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The function `𝓗°(s; 𝔟)` reads the quadruple on the sites of the walks** (Core,
`lem:walk-expansion-parameters`(ii), `prop:parameter-field`(iv)): it is the same for two quadruples
which agree on a set `W_p` which contains the enlarged cubes of the walks of the Dirichlet domain,
for the same parameters on `σ` and the same data at the bonds which begin in `Z(σ)`.  For a sequence
whose configuration is regular on a support only, `W_p` is a set of sites of this support
(`WalkFamilies.IsWalkSupport`). -/
theorem field_congr_of_enl_subset {s s' : Tor (ellT T.L T.mT) → ℂ} {Φ' : Quad T N}
    {𝔟' : LBond T → Matrix (Fin N) (Fin N) ℂ} {Wp : Set (Site (SequenceAverages.N0 T))}
    (hW : ∀ q : Cube T E.hM E.hR, (toDomainsDirichlet T E.hM E.hR E.hD).InD q → ∀ r ≤ E.RW,
      enl q (r + 9) ⊆ Wp)
    (h : E.IsDefinedAt Yc σ s Φ) (h' : E.IsDefinedAt Yc σ s' Φ') (hΦ : Φ.EqOn Φ' Wp)
    (hs : ∀ c ∈ σ, s c = s' c) (h𝔟 : E.IsSmallData Yc σ 1 𝔟) (h𝔟' : E.IsSmallData Yc σ 1 𝔟')
    (hbb : ∀ c : LBond T, c.val.2.1 ∈ ZSigma E.hD m n Yc σ → 𝔟 c = 𝔟' c) :
    E.field Yc σ s Φ 𝔟 = E.field Yc σ s' Φ' 𝔟' := by
  have hpre : T.ef ⁻¹' latSupport T Wp = Wp := Set.ext fun _ ↦ ef_mem_latSupport
  have hsplit : SplitBy (hD := E.hD) (RW := E.RW) (YSigma (S := T) m n Yc σ)
      (T.ef ⁻¹' latSupport T Wp) := fun q hq r hr _ ↦ Or.inl (hpre.symm ▸ hW q hq r hr)
  have hform (A : retainedTripleFineSpace hG (ZSigma E.hD m n Yc σ)) :
      formP (latSupport T Wp) A.val = A.val := by
    funext μ x
    unfold formP
    split
    · rfl
    · next hx =>
      by_contra hA
      obtain ⟨q, hq, -, y, hy, hyx⟩ := space_ne_zero_mem A (Ne.symm hA)
      exact hx (hyx ▸ ef_mem_latSupport.2 (hW q hq 0 (Nat.zero_le _) (enl_mono q (by norm_num) hy)))
  have key {𝔠 𝔠' : LBond T → Matrix (Fin N) (Fin N) ℂ} (h𝔠 : E.IsSmallData Yc σ 1 𝔠)
      (h𝔠' : E.IsSmallData Yc σ 1 𝔠')
      (hcc : ∀ c : LBond T, c.val.2.1 ∈ ZSigma E.hD m n Yc σ → 𝔠 c = 𝔠' c) :
      (E.solution Yc σ s Φ 𝔠).val = (E.solution Yc σ s' Φ' 𝔠').val := by
    have hc := E.pf Yc σ h.cells Φ.U (fun c ↦ s c) _ h.lie h.skew
    rw [Quad.move_zero_eq] at hc
    have h4 := (hc h.adm fun c ↦ h.norm_lt c c.prop).2.2.2.1 (latSupport T Wp) Φ'.U
      (fun c ↦ s' c) _ h'.lie h'.skew
    rw [Quad.move_zero_eq] at h4
    have h5 := h4 h'.adm (fun c ↦ h'.norm_lt c c.prop) hsplit (hpre.symm ▸ hΦ)
      (fun c _ _ ↦ by rw [extendParam_congr hs]) (rowsOf _ 𝔠) (rowsOf _ 𝔠')
      (fun c ↦ h𝔠.mem _ c.prop) (fun c ↦ h𝔠'.mem _ c.prop) (by simpa using h𝔠.le)
      (by simpa using h𝔠'.le)
      (congrArg (rowP _ _) (funext fun c : retainedTripleSetRows _ ↦ hcc c.val c.prop))
    rw [← hform (E.solution Yc σ s Φ 𝔠), ← hform (E.solution Yc σ s' Φ' 𝔠')]
    exact h5.symm
  rw [field, field, key h𝔟 h𝔟' hbb,
    key (h𝔟.zero zero_le_one) (h𝔟'.zero zero_le_one) fun _ _ ↦ rfl]

/-- **The field at the parameters one is the critical solution** (Core, `prop:parameter-field`,
`thm:critical`(iii)): let `σ` be the set of all cubes which carry a parameter for the centre `Y_c`,
let the families expand the operators at the quadruple `Φ`, whose second entry is the current of its
configuration, and let `d` be a critical solution with the Dirichlet domain `Ω_D` of the families
which is holomorphic and vanishes at `0`, as it does at a configuration which is critical on `Ω_D`.
Then `𝓗°(1; 𝔟)` is this solution at the rows `𝔟`, for all data `𝔟` with values in `𝔤ᶜ` in the
domains of the two functions. -/
theorem field_one_eq_retainedCriticalSolution (hκ : 0 < κ) (hmT : 2 ≤ T.mT) (hγ : 0 ≤ E.γ)
    (hσ : (σ : Set (Tor (ellT T.L T.mT))) = WalkFamilies.paramCubes (S := T) m n Yc)
    (h : E.IsDefinedAt Yc σ (fun _ ↦ 1) Φ) (hex : E.ExpandsAt Φ)
    (hJ : Φ.J = current (aC T) hG Φ.U) {α₀ a₄ B_H C₆ : ℝ}
    {d : RetainedCriticalSolutionData hG Φ.U α₀ a₄ B_H C₆ E.ΩD} (ha₄ : 0 < a₄) (hBH : 0 ≤ d.B)
    (hsol : ∀ b : retainedLayerBonds T E.ΩD → Mat, (∀ c, b c ∈ G.lieC) →
      d.B * retainedLinearisingLayerNorm E.ΩD (fun _ ↦ 1) b ≤ a₄ →
        AnalyticAt ℂ (retainedCriticalSolution d) b)
    (hproj : retainedSecondProjectedGreen hG E.ΩD Φ.U (current (aC T) hG Φ.U)
      (current (aC T) hG Φ.U) = 0) (hzero : retainedCriticalSolution d 0 = 0)
    (hb : ∀ c, 𝔟 c ∈ G.lieC) (hs : E.IsSmallData Yc σ 1 𝔟)
    (h4 : d.B * retainedTripleSetLayerNorm (ZSigma E.hD m n Yc σ) (fun _ ↦ 1) (rowsOf _ 𝔟) ≤ a₄) :
    E.field Yc σ (fun _ ↦ 1) Φ 𝔟 = retainedCriticalSolution d fun c ↦ 𝔟 c.val := by
  obtain ⟨U, v, hlie, hskew, rfl⟩ : ∃ (U : Config N (SequenceAverages.N0 T))
      (v : Form1 N (SequenceAverages.N0 T) × Form2 N (SequenceAverages.N0 T) ×
        Form0 N (SequenceAverages.N0 T) × Form1 N (SequenceAverages.N0 T)),
      LieCQuad (S := T) G v ∧ (∀ μ ν x, v.2.1 μ ν x = -v.2.1 ν μ x) ∧ Φ = Quad.move (S := T) U v :=
    ⟨Φ.U, (0, Φ.K, Φ.ψ, Φ.p), h.lie, h.skew, (Quad.move_zero_eq Φ).symm⟩
  have hone : ∀ c : σ, ‖(1 : ℂ)‖ < Real.exp κ := fun _ ↦ by
    rw [norm_one]; exact Real.one_lt_exp_iff.mpr hκ
  obtain ⟨-, -, hholo, -, -, -, -, -, ⟨_, _, _, _, _, -, h5, h3, -⟩, -⟩ :=
    E.pf Yc σ h.cells U (fun _ ↦ 1) v hlie hskew h.adm hone
  have ha₅ : 0 < E.a₅ := h5
  have ha₃ : 0 < E.a₃ := lt_of_lt_of_le (by positivity) h3
  let Zs := ZSigma E.hD m n Yc σ
  let b : retainedTripleSetRows Zs → Mat := rowsOf Zs 𝔟
  have hbl : ∀ (z : ℂ) c, (z • b) c ∈ G.lieC := fun z c ↦
    (G.lieCSubmodule hG).smul_mem z (hb c.val)
  have hnb : ∀ z : ℂ, retainedTripleSetLayerNorm Zs (fun _ ↦ 1) (z • b) ≤
      ‖z‖ * retainedTripleSetLayerNorm Zs (fun _ ↦ 1) b := fun z ↦ by
    refine (retainedTripleSetLayerNorm_le _ _ _
      (mul_nonneg (norm_nonneg z) (layerNorm_nonneg' _ _))).2 fun c ↦ ?_
    rw [Pi.smul_apply, norm_smul, mul_left_comm]
    exact mul_le_mul_of_nonneg_left ((retainedTripleSetLayerNorm_le _ _ _
      (layerNorm_nonneg' _ _)).1 le_rfl c) (norm_nonneg z)
  have hRows : ∀ c ∈ retainedLayerBonds T E.ΩD, c.1.2.1 ∈ Zs := fun c hc ↦ by
    change c.1.2.1 ∈ ZSigma E.hD m n Yc (σ : Set (Tor (ellT T.L T.mT)))
    rw [hσ]
    exact ZSigma_all_rows E.hD m n Yc c hc
  -- the two functions along the line through the data
  let f : ℂ → Form1 N (SequenceAverages.N0 T) := fun z ↦
    (paramField hG m n Yc σ E.ωH E.KH E.ω₀ E.K₀ E.ωT E.KT E.a₃ E.a₅
      (extendParam σ fun _ ↦ 1) (Quad.move U v) (z • b)).val
  let g : ℂ → Form1 N (SequenceAverages.N0 T) := fun z ↦
    retainedCriticalSolution d (rowsTo hRows (z • b))
  have hball {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) 1) : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.1 hz
  have hle {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
      retainedTripleSetLayerNorm Zs (fun _ ↦ 1) (z • b) ≤
        retainedTripleSetLayerNorm Zs (fun _ ↦ 1) b :=
    (hnb z).trans (mul_le_of_le_one_left (layerNorm_nonneg' _ _) (hball hz))
  have hf : AnalyticOnNhd ℂ f (Metric.closedBall 0 1) := fun z hz ↦ by
    have hsz : Real.exp (112 * κ) * retainedTripleSetLayerNorm Zs (fun _ ↦ 1) (z • b) ≤ E.c₁₂ :=
      (mul_le_mul_of_nonneg_left (hle hz) (Real.exp_pos _).le).trans
        (by simpa only [one_mul] using hs.le)
    have ha := hholo ℂ 0 0 (ContinuousLinearMap.toSpanSingleton ℂ b)
      (fun w ↦ by simpa only [_root_.zero_apply, add_zero] using hlie)
      (fun w ↦ by simpa only [_root_.zero_apply, add_zero] using hskew) (z • b) (hbl z) hsz
    simp only [_root_.zero_apply, add_zero, ContinuousLinearMap.toSpanSingleton_apply,
      ← add_smul] at ha
    have ht : AnalyticAt ℂ (fun w : ℂ ↦ w - z) z := analyticAt_id.sub analyticAt_const
    have hc := ((retainedTripleFineSpace hG Zs).subtypeL.analyticAt _).comp
      (ha.comp_of_eq ht (sub_self z))
    refine hc.congr (Eventually.of_forall fun w ↦ ?_)
    simp only [f, Function.comp_apply, add_sub_cancel]
    rfl
  have hg : AnalyticOnNhd ℂ g (Metric.closedBall 0 1) := fun z hz ↦ by
    have ha := hsol (rowsTo hRows (z • b)) (fun c ↦ hbl z _)
      ((mul_le_mul_of_nonneg_left ((layerNorm_rowsTo_le hRows _).trans (hle hz)) hBH).trans h4)
    let j : ℂ →L[ℂ] (retainedLayerBonds T E.ΩD → Mat) :=
      ContinuousLinearMap.toSpanSingleton ℂ (rowsTo hRows b)
    exact ha.comp (f := j) (j.analyticAt z)
  -- they agree near zero
  have hRd : 0 < retainedLinearisingRadius T.L d.c₄ d.κ d.κ' d.B :=
    lt_trans (mul_pos (by norm_num) ha₄) d.argument_small
  have hc₁₂ : 0 ≤ E.c₁₂ := (mul_nonneg (by positivity) (layerNorm_nonneg' _ _)).trans hs.le
  have hnear : f =ᶠ[𝓝 0] g := by
    obtain ⟨η, hη, hsmall⟩ := pf_small_eta (C := E.C₁₉) (E16 := Real.exp (16 * κ))
      (E112 := Real.exp (112 * κ)) (Γ := 5 * (T.L : ℝ) ^ 4 * (T.L : ℝ) ^ (2 * E.β) * E.γ)
      (zero_lt_one : (0 : ℝ) < 1) ha₃ ha₄ ha₅ hRd
    have hev : ∀ᶠ z : ℂ in 𝓝 0,
        ‖z‖ * retainedTripleSetLayerNorm Zs (fun _ ↦ 1) b < η :=
      ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simpa using hη)
    filter_upwards [hev] with z hz
    obtain ⟨-, hb₅, hb₄, hbr⟩ := hsmall _ (layerNorm_nonneg' _ _) ((hnb z).trans_lt hz)
    obtain ⟨hH, hHid, ⟨I, h₀, hid⟩, hT, hTid⟩ := hex
    have hRM : 2 * T.L ≤ T.R * T.L ^ T.mM :=
      le_trans (by have := E.hR; omega) (Nat.le_mul_of_pos_right T.R (pow_pos T.Lpos T.mM))
    exact paramField_one_eq_critical hG (E.pf Yc) hκ E.le_top hRM
      (nn_ge_of T T.three_le_L hmT) σ hσ U v hlie hskew h.adm hH hHid I h₀ hid hT hTid hJ hJ hproj
      d (z • b) (hbl z) hb₅ hb₄ hbr hγ
  have heq := hf.eqOn_of_preconnected_of_eventuallyEq hg (convex_closedBall (0 : ℂ) 1).isPreconnected
    (Metric.mem_closedBall_self zero_le_one) hnear
  have h1 : f 1 = g 1 := heq (mem_closedBall_zero_iff.2 (by rw [norm_one]))
  have h0 : f 0 = g 0 := heq (Metric.mem_closedBall_self zero_le_one)
  have hg0 : g 0 = 0 := by
    simp only [g, zero_smul]
    exact hzero
  simp only [f, g, one_smul] at h1
  simp only [hg0] at h0
  simp only [f, zero_smul] at h0
  change (paramField hG m n Yc σ E.ωH E.KH E.ω₀ E.K₀ E.ωT E.KT E.a₃ E.a₅
      (extendParam σ fun _ ↦ 1) (Quad.move U v) b).val -
    (paramField hG m n Yc σ E.ωH E.KH E.ω₀ E.K₀ E.ωT E.KT E.a₃ E.a₅
      (extendParam σ fun _ ↦ 1) (Quad.move U v) 0).val = _
  rw [h0, sub_zero, h1]
  rfl

end CoreLean.WilsonLoop.ParameterFamilies

end
