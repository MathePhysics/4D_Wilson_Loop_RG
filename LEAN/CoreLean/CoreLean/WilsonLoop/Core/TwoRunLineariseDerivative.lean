module

public import CoreLean.WilsonLoop.Core.FormMass
public import CoreLean.WilsonLoop.Core.TwoRunAdmissibleCurvature
public import CoreLean.WilsonLoop.Core.TwoRunFields
public import CoreLean.WilsonLoop.Core.TwoRunLinearisingNumbers
import CoreLean.BlockFormBumpEntries
import CoreLean.CubeRepCharts
import CoreLean.WalkConstrLocal
import CoreLean.WilsonLoop.Core.LandauLinePairDomain
import CoreLean.WilsonLoop.Core.ParameterLineariseLocal
import CoreLean.WilsonLoop.Core.ParameterRemainderRows
import CoreLean.WilsonLoop.Core.TwoRunFirstAverageRegion
import CoreLean.WilsonLoop.Core.TwoRunFirstRemainderLocal
import CoreLean.WilsonLoop.Core.TwoRunLineariseAnalytic
import CoreLean.WilsonLoop.Core.TwoRunMassBounds
import CoreLean.WilsonLoop.Core.TwoRunNeighbouringFields
import CoreLean.WilsonLoop.Core.TwoRunOperatorDefects
import CoreLean.WilsonLoop.Core.TwoRunRowRemainder
import CoreLean.WilsonLoop.Core.TwoRunShiftedConditions
import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.FDeriv.ApplyCongr

/-!
# The derivatives of the two linearising maps at corresponding fields

Supplement `eq:two-run-linearising` gives `𝖣^A(A'') = 𝖣^B(A') - Q^A r₁(T^B(A'))`.  This file
differentiates it in `A'` in a direction `W` with values in `𝔤ᶜ`, and bounds the difference of
`D𝖣^B(A')W`, read in run A, and `D𝖣^A(A'')(Q₁W)` in the sums of the norms, by `C ε_n ‖A'‖` times
that of `W`.

## Main definitions

* `averageBonds`: the fine bonds which the averages at the rows of a set read.
* `TwoRunStep.rowAverageA`: the average `Q^A` at the rows of `Z^A(σ)`, as a continuous linear map.

## Main statements

* `TwoRunStep.rowsA_fderiv_linearise_sub_eq`: the derivative of `eq:two-run-linearising`.
* `TwoRunStep.exists_differentiableAt_linearise`: the differentiability of the two maps, and the
  identity near `A'`.
* `TwoRunStep.exists_mass_fderiv_firstRemainder_unshift_le`: the derivative of `r₁(T^B(·))`.
* `TwoRunStep.exists_sum_norm_fderiv_linearise_sub_le`: the bound of the derivative of the identity.

## Implementation notes

The plaquettes of `U^B` are bounded in `Y` only, so that `A''` is controlled near `Z(σ)` only.
Since `𝖣^A` reads the form at `averageBonds`, the identity is differentiated after the cut-off to
these bonds.

## References

Supplement `prop:two-run-gradients`, `lem:two-run-linearising`, `eq:two-run-linearising`,
`eq:shifted-argument`, `lem:moved-average`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator
open Finset

noncomputable section

namespace CoreLean

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages WalkBridge WalkLocal
  WalkFamilies PairConcrete ConcretePairing RelativeAverage SequenceOperators

open SFBounds (Qat_congrB)
open BlockFormDirichlet.LayerBump (qseq_rowIndex rowIndex_mem)

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "lg" => fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ ↦ LogM (W : Matrix (Fin N) (Fin N) ℂ)

/-! ### The values of a derivative, and the bonds of the averages -/

/-- The derivative of a map with values in `𝔤ᶜ` has values in `𝔤ᶜ`. -/
theorem fderiv_apply_mem_lieC {G : GaugeGroup N} (hG : G.LieInput) {E ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [Finite ι] {f : E → ι → Mat}
    (hf : ∀ X i, f X i ∈ G.lieC) {X : E} (hd : DifferentiableAt ℂ f X) (Z : E) (i : ι) :
    fderiv ℂ f X Z i ∈ G.lieC := by
  have := Fintype.ofFinite ι
  have h := ((LinearMap.toContinuousLinearMap (piFun hG ι)).hasFDerivAt.comp X
    hd.hasFDerivAt).fderiv
  have hfg : (LinearMap.toContinuousLinearMap (piFun hG ι) : (ι → Mat) → ι → Mat) ∘ f = f :=
    funext₂ fun Y i ↦ piProj_self hG (hf Y i)
  rw [hfg] at h
  rw [h]
  exact proj_mem hG _

/-- The bonds of the fine lattice which the averages at the rows of a set `Z` read (Core
`prop:relative-average-order`(ii)). -/
def averageBonds {S : SeqDom} (Z : Set (Tor (ellT S.L S.mT))) :
    Fin 4 → Site (SequenceAverages.N0 S) → Prop :=
  fun μ x ↦ ∃ b : retainedTripleSetRows (S := S) Z, (x, μ) ∈ layerAverageSupport S b.val

theorem averageBonds_of_mem {S : SeqDom} {Z : Set (Tor (ellT S.L S.mT))}
    (b : retainedTripleSetRows (S := S) Z) {e : Site (SequenceAverages.N0 S) × Fin 4}
    (he : e ∈ layerAverageSupport S b.val) : averageBonds Z e.2 e.1 := by
  obtain ⟨x, μ⟩ := e
  exact Exists.intro b he

namespace WilsonLoop.TwoRunStep

variable [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {ν : TwoRunNumbers}
  {T : TwoRunStep hG ν} {Yc : Set (Tor (ellT T.A.L T.A.mT))}
  {σ : Finset (Tor (ellT T.A.L T.A.mT))} {s : Tor (ellT T.A.L T.A.mT) → ℂ}

/-- The bonds which the averages at the rows of `Z^A(σ)` read are bonds of `Y(σ)`. -/
theorem mem_bondsOf_of_averageBonds {μ : Fin 4} {x : Site (SequenceAverages.N0 T.A)}
    (h : averageBonds (S := T.A) (T.zA Yc σ) μ x) : x ∈ bondsOf (T.sitesA Yc σ) μ := by
  obtain ⟨b, hb⟩ := h
  exact ParameterFamilies.layerAverageSupport_subset_bondsOf (E := T.famA) (σ := σ) (Yc := Yc)
    T.termsA.three_le T.twelve_le_L b (e := (x, μ)) hb

/-- `𝖣^A` reads a form at the bonds of the averages. -/
theorem linearise_cutOffL (X : Form1 N (SequenceAverages.N0 T.A)) :
    T.famA.linearise Yc σ s T.quadA (Form1.cutOffL (averageBonds (T.zA Yc σ)) X) =
      T.famA.linearise Yc σ s T.quadA X :=
  ParameterFamilies.linearise_congr_of_support T.termsA T.twelve_le_L
    ⟨fun _ _ ↦ rfl, fun _ _ _ _ ↦ ⟨rfl, rfl⟩, fun _ _ _ _ _ _ _ ↦ rfl⟩ fun b _ he ↦
      Form1.cutOff_apply_of_mem (averageBonds_of_mem b he)

/-- The average `Q^A` at the rows of `Z^A(σ)`, as a continuous linear map. -/
def rowAverageA (T : TwoRunStep hG ν) (Yc : Set (Tor (ellT T.A.L T.A.mT)))
    (σ : Finset (Tor (ellT T.A.L T.A.mT))) :
    Form1 N (SequenceAverages.N0 T.A) →L[ℂ] (retainedTripleSetRows (S := T.A) (T.zA Yc σ) → Mat) :=
  LinearMap.toContinuousLinearMap (LinearMap.pi fun b ↦
    LinearMap.proj b.val ∘ₗ Qseq T.A (fun _ ↦ True) lg T.quadA.U)

theorem rowAverageA_apply (Y : Form1 N (SequenceAverages.N0 T.A)) :
    T.rowAverageA Yc σ Y = rowsOf (T.zA Yc σ) (Qseq T.A (fun _ ↦ True) lg T.quadA.U Y) := rfl

/-- `Q^A` at the rows of `Z^A(σ)` reads a form at the bonds of the averages. -/
theorem rowAverageA_cutOffL (Y : Form1 N (SequenceAverages.N0 T.A)) :
    T.rowAverageA Yc σ (Form1.cutOffL (averageBonds (T.zA Yc σ)) Y) = T.rowAverageA Yc σ Y := by
  funext b
  change Qseq T.A (fun _ ↦ True) lg T.quadA.U _ b.val = Qseq T.A (fun _ ↦ True) lg T.quadA.U Y b.val
  rw [qseq_rowIndex, qseq_rowIndex]
  exact Qat_congrB T.A (RetainedSmallField.level_size_all T.A (by
    have := T.A.mM_le; have := T.termsA.three_le; omega)) _ _ _ (rowIndex_mem T.A b.val)
    fun e he ↦ Form1.cutOff_apply_of_mem (averageBonds_of_mem b he)

/-- The data of run B read in run A, as a continuous linear map. -/
theorem exists_continuousLinearMap_rowsA_eq (hs : T.IsParameter Yc σ s) :
    ∃ R : (retainedTripleSetRows (S := T.shift.fine) (T.zB Yc σ) → Mat) →L[ℂ]
      (retainedTripleSetRows (S := T.A) (T.zA Yc σ) → Mat), ∀ η, R η = T.rowsA Yc σ η :=
  ⟨LinearMap.toContinuousLinearMap (LinearMap.funLeft ℂ Mat _), fun η ↦
    (congrFun (rowsA_eq_funLeft hs) η).symm⟩

/-- **The derivative of `eq:two-run-linearising`** (Supplement `prop:two-run-gradients`), in a
direction `W`.  With `d = D𝖣^B(A')W`, `ζ = W - H^B(s)d` the derivative of `T^B` and `ρ` that of
`r₁(T^B(·))` at the bonds of the averages,
`d - D𝖣^A(A'')(Q₁W) = Q^Aρ - D𝖣^A(A'')((Q₁H^B(s) - H^A(s))d - ρ + H^A(s)Q^Aρ)`.

The identity `eq:two-run-linearising` is assumed near `A'` along `W`, and the three maps are assumed
differentiable. -/
theorem rowsA_fderiv_linearise_sub_eq (hs : T.IsParameter Yc σ s)
    {A' W ζ : Form1 N (SequenceAverages.N0 T.shift.fine)} {ρ : Form1 N (SequenceAverages.N0 T.A)}
    {d : retainedTripleSetRows (S := T.shift.fine) (T.zB Yc σ) → Mat}
    (hB : DifferentiableAt ℂ (T.famB.linearise Yc σ s T.quadB) A')
    (hA : DifferentiableAt ℂ (T.famA.linearise Yc σ s T.quadA)
      (Form1.cutOffL (averageBonds (T.zA Yc σ)) (T.shiftedArgument Yc σ s A')))
    (hr : ∀ μ x, averageBonds (S := T.A) (T.zA Yc σ) μ x → DifferentiableAt ℂ
      (fun Y ↦ firstRemainder (h := hS T.A) (m := T.A.mT) (k := T.A.k) T.quadB.U
        (a0 T.shift.fine) Y μ x) (T.famB.unshift Yc σ s T.quadB A'))
    (hev : ∀ᶠ τ in nhds (0 : ℂ),
      T.famA.linearise Yc σ s T.quadA (T.shiftedArgument Yc σ s (A' + τ • W)) =
        T.shiftedLinearise Yc σ s (A' + τ • W))
    (hd : d = fderiv ℂ (T.famB.linearise Yc σ s T.quadB) A' W)
    (hζ : ζ = W - ((T.opsB Yc σ s).H d).val)
    (hρ : ρ = Form1.cutOff (averageBonds (T.zA Yc σ)) fun μ x ↦
      fderiv ℂ (fun Y ↦ firstRemainder (h := hS T.A) (m := T.A.mT) (k := T.A.k) T.quadB.U
        (a0 T.shift.fine) Y μ x) (T.famB.unshift Yc σ s T.quadB A') ζ) :
    T.rowsA Yc σ d - fderiv ℂ (T.famA.linearise Yc σ s T.quadA) (T.shiftedArgument Yc σ s A')
        (T.shift.fieldMap T.quadB.U W) =
      T.rowAverageA Yc σ ρ - fderiv ℂ (T.famA.linearise Yc σ s T.quadA)
        (Form1.cutOffL (averageBonds (T.zA Yc σ)) (T.shiftedArgument Yc σ s A'))
          (Form1.cutOffL (averageBonds (T.zA Yc σ))
            (T.shift.fieldMap T.quadB.U ((T.opsB Yc σ s).H d).val -
              ((T.opsA Yc σ s).H (T.rowsA Yc σ d)).val - ρ +
                ((T.opsA Yc σ s).H (T.rowAverageA Yc σ ρ)).val)) := by
  let P := averageBonds (S := T.A) (T.zA Yc σ)
  let cut := Form1.cutOffL (N := N) P
  obtain ⟨R, hR⟩ := exists_continuousLinearMap_rowsA_eq hs
  let HB := LinearMap.toContinuousLinearMap (Submodule.subtype _ ∘ₗ (T.opsB Yc σ s).H)
  let HA := LinearMap.toContinuousLinearMap (Submodule.subtype _ ∘ₗ (T.opsA Yc σ s).H)
  let Q := LinearMap.toContinuousLinearMap (T.shift.fieldMap T.quadB.U)
  have hline : HasDerivAt (fun τ : ℂ ↦ A' + τ • W) W 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const W).const_add A'
  have h₀ : A' + (0 : ℂ) • W = A' := by rw [zero_smul, add_zero]
  have hg : HasDerivAt (fun τ : ℂ ↦ T.famB.linearise Yc σ s T.quadB (A' + τ • W)) d 0 := by
    rw [hd]
    exact hB.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline h₀.symm
  have hT : HasDerivAt (fun τ : ℂ ↦ T.famB.unshift Yc σ s T.quadB (A' + τ • W)) ζ 0 := by
    rw [hζ]
    exact hline.sub (HB.hasFDerivAt.comp_hasDerivAt 0 hg)
  have hrem : HasDerivAt (fun τ : ℂ ↦ cut (T.firstRemainderB Yc σ s (A' + τ • W))) ρ 0 := by
    rw [hρ]
    refine hasDerivAt_pi.2 fun μ ↦ hasDerivAt_pi.2 fun x ↦ ?_
    by_cases hx : P μ x
    · simp only [cut, Form1.cutOffL_apply, Form1.cutOff_apply_of_mem (P := P) hx]
      refine HasDerivAt.congr_deriv ?_ (Form1.cutOff_apply_of_mem (P := P) hx).symm
      exact (hr μ x hx).hasFDerivAt.comp_hasDerivAt_of_eq 0 hT (by rw [h₀])
    · simp only [cut, Form1.cutOffL_apply, Form1.cutOff_apply_of_notMem (P := P) hx]
      refine HasDerivAt.congr_deriv ?_ (Form1.cutOff_apply_of_notMem (P := P) hx).symm
      exact hasDerivAt_const _ _
  have hu : HasDerivAt (fun τ : ℂ ↦ cut (T.shiftedArgument Yc σ s (A' + τ • W)))
      (cut (Q W) + (-cut (Q (HB d) - HA (R d)) + (ρ - cut (HA (T.rowAverageA Yc σ ρ))))) 0 := by
    have hf (X) : cut (T.shiftedArgument Yc σ s X) =
        cut (Q X) + (-cut (Q (HB (T.famB.linearise Yc σ s T.quadB X)) -
          HA (R (T.famB.linearise Yc σ s T.quadB X))) + (cut (T.firstRemainderB Yc σ s X) -
            cut (HA (T.rowAverageA Yc σ (cut (T.firstRemainderB Yc σ s X)))))) := by
      rw [hR, rowAverageA_cutOffL, rowAverageA_apply, ← map_neg, ← map_sub, ← map_add, ← map_add]
      rfl
    simp only [hf]
    exact ((cut.comp Q).hasFDerivAt.comp_hasDerivAt 0 hline).add
      (((cut.comp (Q.comp HB - HA.comp R)).hasFDerivAt.comp_hasDerivAt 0 hg).neg.add
        (hrem.sub ((cut.comp (HA.comp (T.rowAverageA Yc σ))).hasFDerivAt.comp_hasDerivAt 0 hrem)))
  have hleft : HasDerivAt (fun τ : ℂ ↦ T.famA.linearise Yc σ s T.quadA
      (T.shiftedArgument Yc σ s (A' + τ • W)))
      (fderiv ℂ (T.famA.linearise Yc σ s T.quadA) (cut (T.shiftedArgument Yc σ s A'))
        (cut (Q W) + (-cut (Q (HB d) - HA (R d)) + (ρ - cut (HA (T.rowAverageA Yc σ ρ)))))) 0 := by
    simp only [← linearise_cutOffL (Yc := Yc) (σ := σ) (s := s) (T.shiftedArgument Yc σ s _)]
    exact hA.hasFDerivAt.comp_hasDerivAt_of_eq 0 hu (by rw [h₀])
  have hright : HasDerivAt (fun τ : ℂ ↦ T.shiftedLinearise Yc σ s (A' + τ • W))
      (R d - T.rowAverageA Yc σ ρ) 0 := by
    have hf (X) : T.shiftedLinearise Yc σ s X = R (T.famB.linearise Yc σ s T.quadB X) -
        T.rowAverageA Yc σ (cut (T.firstRemainderB Yc σ s X)) := by
      rw [hR, rowAverageA_cutOffL]; rfl
    simp only [hf]
    exact (R.hasFDerivAt.comp_hasDerivAt 0 hg).sub
      ((T.rowAverageA Yc σ).hasFDerivAt.comp_hasDerivAt 0 hrem)
  have key := hleft.unique (hright.congr_of_eventuallyEq hev)
  rw [fderiv_apply_of_comp_eq _ linearise_cutOffL hA]
  have hρcut : cut ρ = ρ := by
    rw [hρ]
    funext μ x
    by_cases hx : P μ x
    · exact Form1.cutOff_apply_of_mem hx
    · exact (Form1.cutOff_apply_of_notMem hx).trans (Form1.cutOff_apply_of_notMem hx).symm
  have e : cut (T.shift.fieldMap T.quadB.U ((T.opsB Yc σ s).H d).val -
      ((T.opsA Yc σ s).H (T.rowsA Yc σ d)).val - ρ +
        ((T.opsA Yc σ s).H (T.rowAverageA Yc σ ρ)).val) =
      -(-cut (Q (HB d) - HA (R d)) + (ρ - cut (HA (T.rowAverageA Yc σ ρ)))) := by
    rw [map_add, map_sub, hρcut, hR]
    change cut (Q (HB d) - HA (T.rowsA Yc σ d)) - ρ + cut (HA (T.rowAverageA Yc σ ρ)) = _
    abel
  change _ = _ - fderiv ℂ _ (cut _) (cut _)
  rw [e, map_neg, sub_neg_eq_add, sub_eq_iff_eq_add, add_assoc, add_comm (fderiv ℂ _ _ _), ← hR]
  rw [map_add] at key
  exact (sub_eq_iff_eq_add'.1 key.symm)

omit [NeZero N] in
/-- The lift of data with values in `𝔤ᶜ`. -/
theorem _root_.CoreLean.retainedTripleSetLift_of_mem_lieC {S : SeqDom}
    {Z : Set (Tor (ellT S.L S.mT))} (op : RetainedTripleSetOperators hG Z)
    {η : retainedTripleSetRows (S := S) Z → Mat} (hη : ∀ c, η c ∈ G.lieC) :
    retainedTripleSetLift hG Z op η = (op.H η).val := by
  have h : piFun hG (retainedTripleSetRows (S := S) Z) η = η :=
    funext fun c ↦ piProj_self hG (hη c)
  rw [retainedTripleSetLift, LinearMap.comp_apply, LinearMap.comp_apply, h]
  rfl

variable (T Yc σ) in
/-- The cut-off of a form of run A which is controlled on the bonds of `Y(σ)`. -/
theorem cutOffL_averageBonds_mem_and_norm_le {X : Form1 N (SequenceAverages.N0 T.A)}
    (hX : ∀ μ, ∀ x ∈ bondsOf (T.sitesA Yc σ) μ, X μ x ∈ G.lieC) {r : ℝ} (hr : 0 ≤ r)
    (hle : ∀ μ, ∀ x ∈ bondsOf (T.sitesA Yc σ) μ, T.spacing * ‖X μ x‖ ≤ r) :
    (∀ μ x, Form1.cutOffL (averageBonds (T.zA Yc σ)) X μ x ∈ G.lieC) ∧
      landauValueNorm (S := T.A) (fun _ ↦ 1) (-1)
        (Form1.cutOffL (averageBonds (T.zA Yc σ)) X) ≤ r := by
  refine ⟨Form1.cutOff_apply_mem (G.lieCSubmodule hG).zero_mem fun μ x h ↦
    hX μ x (mem_bondsOf_of_averageBonds h), landauValueNorm_le _ _ _ fun μ x ↦ ?_⟩
  rw [landauSiteWeight, T.vectorBlockSpacing_A, neg_neg, Real.rpow_one, one_mul,
    Form1.cutOffL_apply]
  by_cases h : averageBonds (T.zA Yc σ) μ x
  · rw [Form1.cutOff_apply_of_mem h]
    exact hle μ x (mem_bondsOf_of_averageBonds h)
  · rwa [Form1.cutOff_apply_of_notMem h, norm_zero, mul_zero]

/-- A form of run B stays small along a line, near the initial point. -/
theorem eventually_landauValueNorm_add_smul_le {A' W : Form1 N (SequenceAverages.N0 T.shift.fine)}
    {c : ℝ} (h : landauValueNorm (S := T.shift.fine) (fun _ ↦ 1) (-1) A' < c) :
    ∀ᶠ τ in nhds (0 : ℂ),
      landauValueNorm (S := T.shift.fine) (fun _ ↦ 1) (-1) (A' + τ • W) ≤ c := by
  have hlim : Filter.Tendsto (fun τ : ℂ ↦
      landauValueNorm (S := T.shift.fine) (fun _ ↦ 1) (-1) A' + T.spacing * (‖τ‖ * ‖W‖))
      (nhds 0) (nhds (landauValueNorm (S := T.shift.fine) (fun _ ↦ 1) (-1) A')) := by
    have : Continuous fun τ : ℂ ↦
      landauValueNorm (S := T.shift.fine) (fun _ ↦ 1) (-1) A' + T.spacing * (‖τ‖ * ‖W‖) := by
      fun_prop
    simpa using this.tendsto 0
  filter_upwards [hlim.eventually (gt_mem_nhds h)] with τ hτ
  refine (landauValueNorm_add_le _ (fun _ ↦ zero_le_one) _ _ _).trans
    ((add_le_add_right ?_ _).trans hτ.le)
  refine landauValueNorm_le _ _ _ fun μ x ↦ ?_
  rw [landauSiteWeight, T.vectorBlockSpacing_B, neg_neg, Real.rpow_one, one_mul, ← norm_smul]
  exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm ((τ • W) μ) x).trans
    (norm_le_pi_norm (τ • W) μ)) T.spacing_pos.le

omit [NeZero N] in
/-- The sum of the norms of a difference of data. -/
private theorem pow_mul_sum_norm_sub_le {ι : Type*} [Fintype ι] {t : ℝ} (ht : 0 ≤ t)
    (f g : ι → Mat) : t * ∑ b, ‖(f - g) b‖ ≤ t * ∑ b, ‖f b‖ + t * ∑ b, ‖g b‖ := by
  rw [← mul_add, ← sum_add_distrib]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun b _ ↦ norm_sub_le _ _) ht

variable (hG) in
/-- **The linearising maps near corresponding fields** (Supplement `lem:two-run-linearising`): for
small plaquettes and a small `A'` with values in `𝔤ᶜ`, the map `𝖣^B` is differentiable at `A'` and
`𝖣^A` at the cut-off of `A''`, which has values in `𝔤ᶜ` and norm at most `C ‖A'‖`, and
`eq:two-run-linearising` holds near `A'` in the directions with values in `𝔤ᶜ`. -/
theorem exists_differentiableAt_linearise (hGc : IsClosed G.mats) (hν : ν.IsLinearising hG) :
    ∃ c > 0, ∃ C, 0 ≤ C ∧ ∀ (T : TwoRunStep hG ν), T.HasSmallPlaquettes hGc →
      ∀ (Yc : Set (Tor (ellT T.A.L T.A.mT))) (σ : Finset (Tor (ellT T.A.L T.A.mT)))
        (s : Tor (ellT T.A.L T.A.mT) → ℂ), T.IsParameter Yc σ s →
      ∀ A' : Form1 N (SequenceAverages.N0 T.shift.fine), (∀ μ x, A' μ x ∈ G.lieC) →
        T.normB A' ≤ c →
      DifferentiableAt ℂ (T.famB.linearise Yc σ s T.quadB) A' ∧
      DifferentiableAt ℂ (T.famA.linearise Yc σ s T.quadA)
        (Form1.cutOffL (averageBonds (T.zA Yc σ)) (T.shiftedArgument Yc σ s A')) ∧
      (∀ μ x, Form1.cutOffL (averageBonds (T.zA Yc σ)) (T.shiftedArgument Yc σ s A') μ x ∈
        G.lieC) ∧
      landauValueNorm (S := T.A) (fun _ ↦ 1) (-1) (Form1.cutOffL (averageBonds (T.zA Yc σ))
        (T.shiftedArgument Yc σ s A')) ≤ C * T.normB A' ∧
      ∀ W : Form1 N (SequenceAverages.N0 T.shift.fine), (∀ μ x, W μ x ∈ G.lieC) →
        ∀ᶠ τ in nhds (0 : ℂ),
          T.famA.linearise Yc σ s T.quadA (T.shiftedArgument Yc σ s (A' + τ • W)) =
            T.shiftedLinearise Yc σ s (A' + τ • W) := by
  rcases isEmpty_or_nonempty (TwoRunStep hG ν) with h | ⟨⟨T₀⟩⟩
  · exact ⟨1, one_pos, 0, le_rfl, fun T ↦ (h.false T).elim⟩
  have ha₃ := T₀.a₃_pos
  obtain ⟨c₁, hc₁, C₁, hC₁, H₁⟩ := exists_hasShiftedBounds hG hGc hν
  obtain ⟨c₂, hc₂, H₂⟩ := exists_linearise_unshift_shiftedArgument hG hGc hν
  obtain ⟨_, _, HB⟩ := IsLinearising.exists_analyticAt_lineariseB hν
  obtain ⟨_, _, HA⟩ := IsLinearising.exists_analyticAt_lineariseA hν
  refine ⟨min (min c₁ (c₂ / 2)) (min (ν.a₃ / 2) (ν.a₃ / 2 / (C₁ + 1))), by positivity, C₁, hC₁,
    fun T hsmall Yc σ s hs A' hA' hle ↦ ?_⟩
  obtain ⟨⟨hr₁, hr₂⟩, hr₃, hr₄⟩ : (_ ∧ _) ∧ _ ∧ _ := by simpa only [le_min_iff] using hle
  rw [le_div_iff₀' (by positivity)] at hr₄
  have hr : 0 ≤ T.normB A' := T.normB_nonneg A'
  have hrA := T.landauValueNorm_le_normB A'
  have hsb := H₁ T hsmall Yc σ s hs A' hA' (hrA.trans hr₁)
  obtain ⟨hu, hule⟩ := cutOffL_averageBonds_mem_and_norm_le T Yc σ hsb.argument_mem
    (r := C₁ * T.normB A') (by positivity) fun μ x hx ↦
      (hsb.norm_argument_le μ x hx).trans (by gcongr)
  refine ⟨(HB T Yc σ s hs A' ?_).1.differentiableAt, (HA T Yc σ s hs _ ?_).1.differentiableAt, hu,
    hule, fun W hW ↦ ?_⟩
  · rw [retainedLieProjection_self (S := T.shift.fine) hG ⟨A', hA'⟩]
    exact hrA.trans_lt (by linarith)
  · rw [retainedLieProjection_self (S := T.A) hG ⟨_, hu⟩]
    exact hule.trans_lt (by linarith)
  · filter_upwards [eventually_landauValueNorm_add_smul_le (W := W) (c := c₂)
      (hrA.trans_lt (by linarith))] with τ hτ
    exact (H₂ T hsmall Yc σ s hs _ (fun μ x ↦ (G.lieCSubmodule hG).add_mem (hA' μ x)
      ((G.lieCSubmodule hG).smul_mem τ (hW μ x))) hτ).1

variable (hG) in
/-- **The derivative of `r₁(T^B(·))`** at a small form `A'` (Supplement `lem:moved-average`(iii), as
used in `prop:two-run-gradients`), cut off to the bonds of the averages, in the sums of the norms.
The direction of the derivative of `𝖣^B` is free of conditions.  The second part is the
differentiability of `r₁` at these bonds. -/
theorem exists_mass_fderiv_firstRemainder_unshift_le (hGc : IsClosed G.mats)
    (hν : ν.IsLinearising hG) :
    ∃ c > 0, ∃ C, 0 ≤ C ∧ ∀ (T : TwoRunStep hG ν), T.HasSmallPlaquettes hGc →
      ∀ (Yc : Set (Tor (ellT T.A.L T.A.mT))) (σ : Finset (Tor (ellT T.A.L T.A.mT)))
        (s : Tor (ellT T.A.L T.A.mT) → ℂ), T.IsParameter Yc σ s →
      ∀ A' : Form1 N (SequenceAverages.N0 T.shift.fine), (∀ μ x, A' μ x ∈ G.lieC) →
        T.normB A' ≤ c →
      (∀ W : Form1 N (SequenceAverages.N0 T.shift.fine),
        ∀ d : retainedTripleSetRows (S := T.shift.fine) (T.zB Yc σ) → Mat, (∀ b, d b ∈ G.lieC) →
          T.spacing ^ 4 * ∑ b, ‖d b‖ ≤ a0 T.shift.fine ^ 4 * Form1.mass W →
        a0 T.A ^ 4 * Form1.mass (Form1.cutOff (averageBonds (T.zA Yc σ)) fun μ x ↦
          fderiv ℂ (fun Y ↦ firstRemainder (h := hS T.A) (m := T.A.mT) (k := T.A.k) T.quadB.U
            (a0 T.shift.fine) Y μ x) (T.famB.unshift Yc σ s T.quadB A')
              (W - ((T.opsB Yc σ s).H d).val)) ≤
          C * (T.ε * T.normB A' * (a0 T.shift.fine ^ 4 * Form1.mass W))) ∧
      ∀ μ x, averageBonds (S := T.A) (T.zA Yc σ) μ x → DifferentiableAt ℂ
        (fun Y ↦ firstRemainder (h := hS T.A) (m := T.A.mT) (k := T.A.k) T.quadB.U
          (a0 T.shift.fine) Y μ x) (T.famB.unshift Yc σ s T.quadB A') := by
  obtain ⟨c₃, hc₃, _, _, H₃⟩ := exists_layerNorm_lineariseB_le_and_normB_unshift_le hG hν
  obtain ⟨C₅, hC₅, H₅⟩ := exists_mass_lift_le hν
  obtain ⟨c₈, hc₈, C₈, hC₈, H₈⟩ := exists_mass_cutOff_fderiv_firstRemainder_le hG ν hGc
  refine ⟨min c₃ (c₈ / 2), by positivity, C₈ * 2 * (1 + C₅), by positivity,
    fun T hsmall Yc σ s hs A' hA' hle ↦ ?_⟩
  obtain ⟨hr₃, hr₈⟩ := le_min_iff.1 hle
  have hr : 0 ≤ T.normB A' := T.normB_nonneg A'
  have hε := T.ε_pos
  have ha := a0_pos T.shift.fine
  have hX : landauValueNorm (S := T.shift.fine) (fun _ ↦ 1) (-1)
      (T.famB.unshift Yc σ s T.quadB A') ≤ 2 * T.normB A' :=
    (T.landauValueNorm_le_normB _).trans (H₃ T Yc σ s hs A' hA' hr₃).2
  obtain ⟨hmass, hdiff⟩ := H₈ T hsmall _ (hX.trans (by linarith)) (averageBonds (T.zA Yc σ))
    fun μ y hy ↦ hs.boxR_subset_of_mem_bondsOf (mem_bondsOf_of_averageBonds hy)
  refine ⟨fun W d hd hSd ↦ (hmass _).trans ?_, hdiff⟩
  have h₁ := (H₅ T Yc σ s hs).1 d
  rw [retainedTripleSetLift_of_mem_lieC _ hd] at h₁
  have h₂ := mul_le_mul_of_nonneg_left (Form1.mass_sub_le W ((T.opsB Yc σ s).H d).val)
    (pow_nonneg ha.le 4)
  set m := a0 T.shift.fine ^ 4 * Form1.mass W
  have hm : 0 ≤ m := mul_nonneg (pow_nonneg ha.le 4) (Form1.mass_nonneg W)
  have hSζ : a0 T.shift.fine ^ 4 * Form1.mass (W - ((T.opsB Yc σ s).H d).val) ≤ (1 + C₅) * m := by
    refine h₂.trans ?_
    rw [mul_add, add_mul, one_mul]
    exact add_le_add_right (h₁.trans (by gcongr)) _
  have hM : 0 ≤ a0 T.shift.fine ^ 4 * Form1.mass (W - ((T.opsB Yc σ s).H d).val) :=
    mul_nonneg (pow_nonneg ha.le 4) (Form1.mass_nonneg _)
  have hX₀ := landauValueNorm_nonneg (S := T.shift.fine) (fun _ ↦ 1) (fun _ ↦ zero_le_one) (-1)
    (T.famB.unshift Yc σ s T.quadB A')
  refine (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left T.a0_div_spacing_le_ε hC₈) hX hX₀
    (by positivity)) hSζ hM (by positivity)).trans_eq ?_
  ring

variable (hG) in
/-- **The derivatives of the two linearising maps at corresponding fields** (Supplement
`prop:two-run-gradients`, the first bound for the transposes, in the dual form): for `α ≤ c`, a form
`A'` of run B with values in `𝔤ᶜ` and `‖A'‖^B_{1,β₀} ≤ c`, and a direction `W` with values in `𝔤ᶜ`,
`a_n⁴ Σ_b ‖(D𝖣^B(A')W - D𝖣^A(A'')(Q₁W))_b‖ ≤ C ε_n ‖A'‖^B_{1,β₀} a₋₁⁴ Σ ‖W_μ(x)‖`. -/
theorem exists_sum_norm_fderiv_linearise_sub_le (hGc : IsClosed G.mats)
    (hν : ν.IsLinearising hG) :
    ∃ c > 0, ∃ C, 0 ≤ C ∧ ∀ (T : TwoRunStep hG ν), T.α ≤ c →
      ∀ (Yc : Set (Tor (ellT T.A.L T.A.mT))) (σ : Finset (Tor (ellT T.A.L T.A.mT)))
        (s : Tor (ellT T.A.L T.A.mT) → ℂ), T.IsParameter Yc σ s →
      ∀ A' : Form1 N (SequenceAverages.N0 T.shift.fine), (∀ μ x, A' μ x ∈ G.lieC) →
        T.normB A' ≤ c →
      ∀ W : Form1 N (SequenceAverages.N0 T.shift.fine), (∀ μ x, W μ x ∈ G.lieC) →
        T.spacing ^ 4 * ∑ b, ‖(T.rowsA Yc σ (fderiv ℂ (T.famB.linearise Yc σ s T.quadB) A' W) -
          fderiv ℂ (T.famA.linearise Yc σ s T.quadA) (T.shiftedArgument Yc σ s A')
            (T.shift.fieldMap T.quadB.U W)) b‖ ≤
          C * T.ε * T.normB A' * (a0 T.shift.fine ^ 4 * Form1.mass W) := by
  obtain ⟨c₁, hc₁, C₁, hC₁, H₁⟩ := exists_differentiableAt_linearise hG hGc hν
  obtain ⟨c₂, hc₂, Cρ, hCρ, H₂⟩ := exists_mass_fderiv_firstRemainder_unshift_le hG hGc hν
  obtain ⟨c₄, hc₄, C₄, hC₄, H₄⟩ := exists_sum_norm_fderiv_linearise_le hν
  obtain ⟨C₅, hC₅, H₅⟩ := exists_mass_lift_le hν
  obtain ⟨c₆, hc₆, C₆, hC₆, H₆⟩ := exists_mass_lift_sub_le hG ν hGc
  obtain ⟨c₇, hc₇, H₇⟩ := exists_sum_norm_Qseq_quadA_le hG ν hGc
  have hc₀ := averageThreshold_pos G hGc ν.L
  refine ⟨min (min (averageThreshold G hGc ν.L) (min c₆ c₇))
    (min (min c₁ c₂) (min c₄ (min (1 / (C₄ + 1)) (c₄ / (C₁ + 1))))), by positivity,
    48 * Cρ + C₄ * c₄ * (C₆ * C₄ + Cρ + C₅ * (48 * Cρ)), by positivity,
    fun T hT Yc σ s hs A' hA' hle W hW ↦ ?_⟩
  obtain ⟨hα₀, hα₆, hα₇⟩ : _ ∧ _ ∧ _ := by
    simpa only [le_min_iff] using hT.trans (min_le_left _ _)
  obtain ⟨⟨hr₁, hr₂⟩, hr₄, hrC₄, hrC₁⟩ : (_ ∧ _) ∧ _ ∧ _ ∧ _ := by
    simpa only [le_min_iff] using hle.trans (min_le_right _ _)
  have hsmall : T.HasSmallPlaquettes hGc := T.hasSmallPlaquettes_of_α_le hα₀
  rw [le_div_iff₀' (by positivity)] at hrC₄ hrC₁
  have hε := T.ε_pos
  have haA := a0_pos T.A
  have hrA := T.landauValueNorm_le_normB A'
  obtain ⟨hdB, hdA, hu, hule, hev⟩ := H₁ T hsmall Yc σ s hs A' hA' hr₁
  obtain ⟨hmass, hdiff⟩ := H₂ T hsmall Yc σ s hs A' hA' hr₂
  have hr : 0 ≤ T.normB A' := T.normB_nonneg A'
  have hm : 0 ≤ a0 T.shift.fine ^ 4 * Form1.mass W :=
    mul_nonneg (pow_nonneg (a0_pos _).le 4) (Form1.mass_nonneg W)
  have key := rowsA_fderiv_linearise_sub_eq hs hdB hdA hdiff (hev W hW) rfl rfl rfl
  have hdC := fderiv_apply_mem_lieC hG (T.famB.linearise_mem_lieC Yc σ s T.quadB) hdB W
  have hSd := ((H₄ T Yc σ s hs).1 A' hA' (hrA.trans hr₄) W).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrA hC₄) hm)
  have hSρ := hmass W _ hdC (hSd.trans (mul_le_of_le_one_left hm (by linarith)))
  have hA := (H₄ T Yc σ s hs).2 _ hu (hule.trans (by linarith))
  have hAC := fun Z ↦ fderiv_apply_mem_lieC hG (T.famA.linearise_mem_lieC Yc σ s T.quadA) hdA Z
  have hread := fun Z ↦ fderiv_apply_of_comp_eq _
    (linearise_cutOffL (T := T) (Yc := Yc) (σ := σ) (s := s)) hdA Z
  generalize fderiv ℂ (T.famB.linearise Yc σ s T.quadB) A' W = d at key hdC hSd hSρ ⊢
  generalize (Form1.cutOff (averageBonds (T.zA Yc σ)) fun μ x ↦
    fderiv ℂ (fun Y ↦ firstRemainder (h := hS T.A) (m := T.A.mT) (k := T.A.k) T.quadB.U
      (a0 T.shift.fine) Y μ x) (T.famB.unshift Yc σ s T.quadB A')
        (W - ((T.opsB Yc σ s).H d).val)) = ρ at key hSρ
  generalize a0 T.shift.fine ^ 4 * Form1.mass W = m at hm hSd hSρ ⊢
  have hRC (b) : T.rowsA Yc σ d b ∈ G.lieC := by
    rw [T.rowsA_apply Yc σ s hs]; exact hdC _
  have hqC (b) : T.rowAverageA Yc σ ρ b ∈ G.lieC := by
    have e := congrFun (sub_eq_iff_eq_add.1 key.symm) b
    rw [hread] at e
    rw [e]
    exact (G.lieCSubmodule hG).add_mem ((G.lieCSubmodule hG).sub_mem (hRC b) (hAC _ b)) (hAC _ b)
  have hSq : T.spacing ^ 4 * ∑ b, ‖T.rowAverageA Yc σ ρ b‖ ≤
      48 * (Cρ * (T.ε * T.normB A' * m)) :=
    (H₇ T hα₇ Yc σ s hs ρ).trans (by gcongr)
  have hSH := (H₅ T Yc σ s hs).2 (T.rowAverageA Yc σ ρ)
  have hSK := H₆ T hα₆ Yc σ s hs d
  rw [retainedTripleSetLift_of_mem_lieC _ hqC] at hSH
  rw [retainedTripleSetLift_of_mem_lieC _ hdC, retainedTripleSetLift_of_mem_lieC _ hRC] at hSK
  rw [key]
  refine (pow_mul_sum_norm_sub_le (pow_nonneg T.spacing_pos.le 4) _ _).trans
    ((add_le_add hSq (hA _)).trans ?_)
  generalize T.shift.fieldMap T.quadB.U ((T.opsB Yc σ s).H d).val -
    ((T.opsA Yc σ s).H (T.rowsA Yc σ d)).val = K at hSK ⊢
  generalize ((T.opsA Yc σ s).H (T.rowAverageA Yc σ ρ)).val = Hq at hSH ⊢
  have hSv : a0 T.A ^ 4 * Form1.mass (Form1.cutOffL (averageBonds (T.zA Yc σ)) (K - ρ + Hq)) ≤
      (C₆ * C₄ + Cρ + C₅ * (48 * Cρ)) * (T.ε * T.normB A' * m) := by
    have h₁ := mul_le_mul_of_nonneg_left ((Form1.mass_cutOff_le (averageBonds (T.zA Yc σ)) _).trans
      ((Form1.mass_add_le (K - ρ) Hq).trans (add_le_add_left (Form1.mass_sub_le K ρ) _)))
      (pow_nonneg haA.le 4)
    have h₂ : C₆ * T.ε * (T.spacing ^ 4 * ∑ b, ‖d b‖) ≤ C₆ * T.ε * (C₄ * T.normB A' * m) := by
      gcongr
    have h₃ := mul_le_mul_of_nonneg_left hSq hC₅
    refine h₁.trans ?_
    rw [mul_add, mul_add]
    linarith
  calc _ ≤ 48 * (Cρ * (T.ε * T.normB A' * m)) +
        C₄ * c₄ * ((C₆ * C₄ + Cρ + C₅ * (48 * Cρ)) * (T.ε * T.normB A' * m)) := by
        refine add_le_add_right (mul_le_mul (mul_le_mul_of_nonneg_left
          (hule.trans (by linarith)) hC₄) hSv ?_ (by positivity)) _
        exact mul_nonneg (pow_nonneg haA.le 4) (Form1.mass_nonneg _)
    _ = _ := by ring

end WilsonLoop.TwoRunStep

end CoreLean
