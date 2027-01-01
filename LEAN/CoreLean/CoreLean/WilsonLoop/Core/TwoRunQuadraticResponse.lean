module

import CoreLean.KindsTriple
import CoreLean.LAFieldCongrLocal
import CoreLean.LPV1b
import CoreLean.RetainedTripleReconstruction
import CoreLean.RetainedTripleSetGradientBounds
import CoreLean.WilsonLoop.Core.FirstRemainderLocal
import CoreLean.WilsonLoop.Core.SequenceBlockOperatorOne
import CoreLean.WilsonLoop.Core.SourceMapLocality
public import CoreLean.WilsonLoop.Core.StraightLiftComplement
import CoreLean.WilsonLoop.Core.TwoRunFieldA
public import CoreLean.WilsonLoop.Core.TwoRunFields

/-!
# Quadratic contributions to the residual of two runs

## Main statements

* `TwoRunStep.HasCloseOperators.normA_quadratic_response_sub_le` separates the Green defect,
  the discrepancy of the quadratic sources and the response to the difference of the data.
* `TwoRunStep.HasCloseOperators.normA_quadratic_response_sub_le_of_small` recovers the ambient
  discrepancy in the source for small curvature.
* `MultiscaleAverages.piProj_straightLiftT` commutes projection with the transpose lift locally.
  `TwoRunStep.IsParameter.retainedTripleCompress_firstFormLiftT_lieProjection` applies this
  identity on the test bonds of run A.
* `TwoRunStep.retainedLieProjection_quadratic` identifies the compression and bounds the norm
  of the full Lie projection of the fine quadratic source.
* `WalkLocal.retainedLieProjection_spec` treats arbitrary forms, nonnegative weights and orders.
* `WalkLocal.RetainedTripleSetOperatorBounds.mono` enlarges the operator constant in (T1)
  and (T3) without a sign condition.

## Implementation notes

The quadratic operator acts on ambient forms. The Green comparison reads a Lie-valued source,
so we project on the whole fine lattice. Compression suffices to identify the response of run B.
For run A the lift comes before compression. At small curvature the projection commutes
with the transpose lift at each test bond, so the response agrees with the ambient one.

## References

* Supplement `lem:form-lift`, `lem:two-run-parameter-operators`, `eq:divergence-source-map`,
  `prop:two-run-parameter-fields`, `eq:parameter-residual`.
* Core `def:operator-triple`, `eq:remainder-transposes`.
-/

public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

open Lattices SequenceAverages SequenceIndex MultiscaleAverages WalkLocal WalkFamilies

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput}

namespace WalkLocal

variable {S : SeqDom}

/-- A pure one-form source represents itself (Supplement `eq:divergence-source-map`). -/
private theorem retainedTripleSource_one_form (U : Config N (SequenceAverages.N0 S))
    (p : Form1 N (SequenceAverages.N0 S)) :
    retainedTripleSource (S := S) U (0, 0, p) = p := by
  simp only [retainedTripleSource, landauDivergenceCurrent, WalkFamilies.Ds2_zero,
    WalkFamilies.D0_zero, zero_add]

/-- The regional source norm of a pure one-form is bounded by its ambient value norm
(Supplement `lem:two-run-parameter-operators`, Core `eq:divergence-source-norm`). -/
private theorem retainedTripleSetSourceNorm_one_form_le (Y : Set (Tor (ellT S.L S.mT)))
    (U : Config N (SequenceAverages.N0 S)) {w : Bp S → ℝ} (hw : ∀ y, 0 < w y) (β : ℝ)
    (p : Form1 N (SequenceAverages.N0 S)) :
    retainedTripleSetSourceNorm Y U w β (0, 0, p) ≤ landauValueNorm w (-3) p := by
  have h₀ {ι : Type} :
      retainedTripleSetHolder Y U w β (-2)
        (0 : ι → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) = 0 :=
    retainedTripleSetHolder_zero _ _ _ _ _
  unfold retainedTripleSetSourceNorm
  exact (add_le_add (add_le_add h₀.le h₀.le) (retainedTripleSet_value_le Y w hw (-3) p)).trans_eq
    (by rw [zero_add, zero_add])

/-- Enlarge the constant in (T1) and (T3) of Core `def:operator-triple`. Nonnegativity of
both input norms allows any initial constant, including zero. -/
theorem RetainedTripleSetOperatorBounds.mono {Z : Set (Tor (ellT S.L S.mT))}
    {U : Config N (SequenceAverages.N0 S)} {op : RetainedTripleSetOperators (S := S) hG Z}
    {β B B' θ : ℝ} (h : RetainedTripleSetOperatorBounds hG Z U op β B θ) (hB : B ≤ B') :
    RetainedTripleSetOperatorBounds hG Z U op β B' θ := by
  constructor
  · intro w hw η hη
    have hm := mul_le_mul_of_nonneg_right hB
      (retainedTripleSetLayerNorm_nonneg Z w (fun y ↦ (hw.1 y).le) η)
    obtain ⟨hH, hH₀⟩ := h.lift w hw η hη
    exact ⟨hH.trans hm, hH₀.trans hm⟩
  · intro w hw 𝔰 h𝔰
    exact (h.response w hw 𝔰 h𝔰).trans (mul_le_mul_of_nonneg_right hB
      (sourceNorm_nonneg _ U hw.1 β 𝔰))

/-- Project an ambient one-form on the whole lattice for the Green comparison of Supplement
`lem:two-run-parameter-operators`. The same representative works for every compression set,
with a value bound at every order and nonnegative weight. -/
theorem retainedLieProjection_spec (hG : G.LieInput) (F : Form1 N (SequenceAverages.N0 S)) :
    (∀ μ x, (retainedLieProjection (S := S) hG F).val μ x ∈ G.lieC) ∧
      (∀ Y, retainedTripleCompress (S := S) hG Y (retainedLieProjection (S := S) hG F).val =
        retainedTripleCompress (S := S) hG Y F) ∧
      ∀ (w : Bp S → ℝ), (∀ y, 0 ≤ w y) → ∀ a : ℝ,
        landauValueNorm w a (retainedLieProjection (S := S) hG F).val ≤
          Real.sqrt N * landauValueNorm w a F := by
  refine ⟨(retainedLieProjection (S := S) hG F).property, ?_, ?_⟩
  · exact fun Y ↦ retainedTripleCompress_lie_projection hG Y F
  · exact fun w hw a ↦ retainedTripleCompression_value_bound hG Set.univ w hw a F

end WalkLocal

namespace MultiscaleAverages

open BlockHolonomies LatticeKappa LatticePaths SequenceOperators

/-- At a gauge field with small plaquettes in the box of radius `5L` about a coarse site, the
transpose of the torus lift commutes with the Lie projection there (Supplement `lem:form-lift`
(ii), (iv)). Both the Lie subspace and its trace complement are stable under the lift. -/
theorem piProj_straightLiftT {h m k j : ℕ} (hG : G.LieInput) (hj : j < k)
    {U : Config N (nn h m k j)} (hU : IsGField G U) {y : Site (nn h m k (j + 1))} {ω : ℝ}
    (hω₀ : 0 ≤ ω) (hω : 4096 * Real.sqrt N * (2 * h + 1) ^ 2 * ω ≤ 1)
    (hP : PlaqBoundHS U (boxR (up h m k j y) (fun _ ↦ -(5 * ((2 * h + 1 : ℕ) : ℤ)))
      (fun _ ↦ 5 * ((2 * h + 1 : ℕ) : ℤ))) ω)
    (F : Form1 N (nn h m k j)) (μ : Fin 4) :
    piProj hG (straightLiftT U hj ⊤ F μ y) =
      straightLiftT U hj ⊤ (piF1 hG Set.univ F) μ y := by
  refine proj_eq hG (straightLiftT_mem_lieC hG hj hU hω₀ hω hP
    (fun κ b _ ↦ QLieC.piF1_mem hG Set.univ F κ b) μ) ((orth_iff G).2 ?_)
  intro X hX
  rw [← Pi.sub_apply, ← Pi.sub_apply, ← map_sub, ntr_mul_comm, ntr_eq_zero_iff]
  refine trace_straightLiftT_mul_eq_zero hj fun κ b _ ↦ ?_
  have hmem : straightLift U hj ⊤ (single1 μ y X) κ b ∈ G.lieC :=
    straightLift_mem_of_adStabilizer hj hU.gauge
      (fun ν z ↦ GaugeGroup.carrier_le_adStabilizer_lieC hG (hU ν z)) hω₀ hω hP μ hX κ b
  rw [Pi.sub_apply, Pi.sub_apply, piF1_univ_apply, ← ntr_eq_zero_iff, Matrix.mul_sub,
    ntr_sub, ntr_mul_proj hG hmem, sub_self]

/-- The local commutation identity in the coordinates of run A (Supplement `lem:form-lift`(iv)). -/
private theorem piProj_firstFormLiftT {h m k : ℕ} (hG : G.LieInput)
    {U : Config N (nn h m (k + 1) 0)} (hU : IsGField G U) (y : Site (nn h m (k + 1) 1))
    {ω : ℝ} (hω₀ : 0 ≤ ω) (hω : 4096 * Real.sqrt N * (2 * h + 1) ^ 2 * ω ≤ 1)
    (hP : PlaqBoundHS U (boxR (up h m (k + 1) 0 y) (fun _ ↦ -(5 * ((2 * h + 1 : ℕ) : ℤ)))
      (fun _ ↦ 5 * ((2 * h + 1 : ℕ) : ℤ))) ω)
    (F : Form1 N (nn h m (k + 1) 0)) (μ : Fin 4) :
    piProj hG (firstFormLiftT U F μ (y.cast (nn_succ_succ h m k 0))) =
      firstFormLiftT U (piF1 hG Set.univ F) μ (y.cast (nn_succ_succ h m k 0)) := by
  rw [firstFormLiftT_apply_cast, firstFormLiftT_apply_cast]
  exact piProj_straightLiftT (h := h) (m := m) (k := k + 1) (j := 0) (U := U) (y := y)
    hG (Nat.succ_pos k) hU hω₀ hω hP F μ

end MultiscaleAverages

namespace WilsonLoop.TwoRunStep
open SequenceOperators LatticePaths

variable {ν : TwoRunNumbers} {T : TwoRunStep hG ν} {Yc : Set (Tor (ellT T.A.L T.A.mT))}
  {σ : Finset (Tor (ellT T.A.L T.A.mT))} {s : Tor (ellT T.A.L T.A.mT) → ℂ} {E : ℝ}

local notation "forceA" => (T.famA.force Yc σ s T.quadA)
local notation "forceB" => (T.famB.force Yc σ s T.quadB)
local notation "Q" => (T.shift.fieldMap T.quadB.U)
local notation "ltB" => (firstFormLiftT (h := hS T.A) (m := T.A.mT) (k := T.A.k) T.quadB.U)
local notation "projB" => (retainedLieProjection (S := T.shift.fine) hG)

/-- The compression of run A kills `𝓛ᵀ(1 − π)F` for an ambient one-form `F` at small curvature
(Supplement `lem:form-lift`(iv), `eq:parameter-residual`). Only the boxes about A test bonds
need small plaquettes, and the margin of `Y(σ)` contains these boxes. -/
theorem IsParameter.retainedTripleCompress_firstFormLiftT_lieProjection
    (hs : T.IsParameter Yc σ s) (hα : 4096 * Real.sqrt N * T.α ≤ 1)
    (F : Form1 N (SequenceAverages.N0 T.shift.fine)) :
    retainedTripleCompress (S := T.A) hG (T.zA Yc σ) (ltB (projB F).val) =
      retainedTripleCompress (S := T.A) hG (T.zA Yc σ) (ltB F) := by
  rw [← retainedTripleCompress_lie_projection hG (T.zA Yc σ) (ltB F)]
  refine compress_congr hG fun μ x hx ↦ ?_
  obtain ⟨y, rfl⟩ : ∃ y : Site (nn (hS T.A) T.A.mT (T.A.k + 1) 1),
      y.cast (nn_succ_succ (hS T.A) T.A.mT T.A.k 0) = x :=
    (Site.castEquiv (nn_succ_succ (hS T.A) T.A.mT T.A.k 0)).surjective x
  have hL := SequenceAverages.L_eq T.A
  have hpow : T.A.L ≤ T.A.L ^ (T.n + 1) := Nat.le_self_pow T.n.succ_ne_zero _
  have hP := T.curvature
  rw [T.shift.curvature_eq] at hP
  have hω₀ := div_nonneg T.α_nonneg (sq_nonneg ((T.A.L : ℝ) ^ (T.n + 1)))
  have hω : 4096 * Real.sqrt N * (2 * (hS T.A : ℝ) + 1) ^ 2 *
      (T.α / ((T.A.L : ℝ) ^ (T.n + 1)) ^ 2) ≤ 1 := by
    have hL' : (2 * (hS T.A : ℝ) + 1) = T.A.L := by exact_mod_cast hL.symm
    rw [hL', ← mul_div_assoc, div_le_one (by have := T.A.Lpos; positivity), mul_right_comm]
    exact (mul_le_of_le_one_left (sq_nonneg _) hα).trans
      (by exact_mod_cast Nat.pow_le_pow_left hpow 2)
  rw [piF1_univ_apply]
  refine piProj_firstFormLiftT (h := hS T.A) (m := T.A.mT) (k := T.A.k)
    hG T.gauge y hω₀ hω (hP.mono ?_ le_rfl) F μ
  intro z hz
  have hd : Blocks.dinf z (up (hS T.A) T.A.mT (T.A.k + 1) 0 y) ≤ 5 * T.A.L :=
    dinf_le_of_mem_boxR_of_bounds hz (by intro i; rw [hL]; push_cast; exact ⟨le_rfl, le_rfl⟩)
  have hx' := retainedTripleSet_mem_enlargement (S := T.A) (Z := T.zA Yc σ) hx.1
    (by rw [dist_self]; exact (a0_pos T.A).le)
  apply hs.region_subset
  apply hs.fine_mem_region_of_dist hx'
  let c := T.A.ef (y.cast (nn_succ_succ (hS T.A) T.A.mT T.A.k 0))
  exact T.shift.ef_mem_of_dinf_up_le (n := T.n) (y := y) (x := z)
    (YA := {c}) (YB := {w | dist w c ≤ 5 * T.spacing}) (by rintro _ rfl _ h; exact h)
    (Set.mem_singleton _) (hd.trans (Nat.mul_le_mul_left 5 hpow))

/-- The Green defect for a pure one-form, using the source map of Supplement
`eq:divergence-source-map`. The comparison at `E = C εₙ` is supplied by
`exists_hasCloseOperators` (`lem:two-run-parameter-operators`). -/
private theorem HasCloseOperators.normA_green_one_form_sub_le
    (hop : T.HasCloseOperators Yc σ s E) (hE : 0 ≤ E)
    {p : Form1 N (SequenceAverages.N0 T.shift.fine)} (hp : ∀ μ x, p μ x ∈ G.lieC) :
    T.normA (Q (forceB p).val - (forceA (ltB p)).val) ≤
      E * landauValueNorm (S := T.shift.fine) (fun _ ↦ 1) (-3) p := by
  have hlie : RetainedTripleLieSource (S := T.shift.fine) G (0, 0, p) :=
    ⟨fun _ _ _ ↦ (G.lieCSubmodule hG).zero_mem, fun _ _ _ ↦ neg_zero.symm,
      fun _ ↦ (G.lieCSubmodule hG).zero_mem, hp⟩
  have h := (hop.green _ hlie).trans (mul_le_mul_of_nonneg_left
    (retainedTripleSetSourceNorm_one_form_le _ _ (fun _ ↦ one_pos) _ p) hE)
  rw [T.shift.sourceMap_one_form, retainedTripleSource_one_form, retainedTripleSource_one_form] at h
  exact h

/-- Run A applied to an ambient one-form. The projection in the Green input costs `√N`
in the value norm (Core `def:operator-triple`, (T3)). -/
private theorem IsParameter.normA_force_value_le (hs : T.IsParameter Yc σ s)
    (F : Form1 N (SequenceAverages.N0 T.A)) :
    T.normA (forceA F).val ≤
      (|ν.Bs| * Real.sqrt N) * landauValueNorm (S := T.A) (fun _ ↦ 1) (-3) F := by
  have h := (T.tripleA Yc σ s hs ν.β (Or.inl rfl)).bounds.mono (le_abs_self ν.Bs)
  exact retainedTripleSetGreen_value_bound hG _ _ _ (abs_nonneg _) h _
    (retainedLinearisingWeight_one _ ν.θ_pos.le) F

local notation "dA" => (retainedTripleSetQuadraticOperator (S := T.A) hG
  (T.zA Yc σ) T.quadA.U T.quadA.J (T.opsA Yc σ s))
local notation "dB" => (retainedTripleSetQuadraticOperator (S := T.shift.fine) hG
  (T.zB Yc σ) T.quadB.U T.quadB.J (T.opsB Yc σ s))

/-- Split the quadratic terms of `eq:parameter-residual` at an A source `F` for which the
Green discrepancy is bounded by `M`. This lets us change the representative after compression
before applying (T3) to the difference of the two sources. -/
private theorem IsParameter.normA_quadratic_response_sub_le_of_green
    (hs : T.IsParameter Yc σ s) (X : Form1 N (SequenceAverages.N0 T.shift.fine))
    (Z F : Form1 N (SequenceAverages.N0 T.A)) {M : ℝ}
    (hgreen : T.normA (Q (forceB (dB X)).val - (forceA F).val) ≤ M) :
    T.normA (Q (forceB (dB X)).val - (forceA (dA Z)).val) ≤
      M + (|ν.Bs| * Real.sqrt N) * landauValueNorm (S := T.A) (fun _ ↦ 1) (-3)
        (F - dA (Q X)) +
        T.normA (forceA (dA (Q X - Z))).val := by
  have hsub (F H : Form1 N (SequenceAverages.N0 T.A)) :
      (forceA F).val - (forceA H).val = (forceA (F - H)).val := by
    rw [← Submodule.coe_sub]
    simp only [ParameterFamilies.force, map_sub]
  -- Insert the A responses to the given source and to the averaged argument.
  rw [← sub_add_sub_cancel _ (forceA (dA (Q X))).val (forceA (dA Z)).val,
    ← sub_add_sub_cancel _ (forceA F).val (forceA (dA (Q X))).val,
    hsub F, hsub (dA (Q X)), ← map_sub dA]
  have hadd (F H : Form1 N (SequenceAverages.N0 T.A)) :
      T.normA (F + H) ≤ T.normA F + T.normA H :=
    retainedTripleResponseNorm_add_le _ _ (fun _ ↦ one_pos) _ F H
  exact (hadd _ _).trans (add_le_add
    ((hadd _ _).trans (add_le_add hgreen (hs.normA_force_value_le _))) le_rfl)

/-- The quadratic part of Supplement `eq:parameter-residual` for arbitrary inputs `X` and `Z`.
The operator comparison at `E = C εₙ` is supplied by `exists_hasCloseOperators`
(`lem:two-run-parameter-operators`). At the two lifts of the data the left side is the
quadratic term of `normA_residual_le`.

The proof of `prop:two-run-parameter-fields` uses `‖𝓛ᵀΔ^{(2)B}X − Δ^{(2)A}Q₁X‖`. Here the
middle norm is `‖𝓛ᵀp − Δ^{(2)A}Q₁X‖` for any Lie representative, in particular the full
projection `p = π(Δ^{(2)B}X)`. Agreement after B compression alone does not control this lift.
To recover the source term it suffices that A compression kills `𝓛ᵀ(1 − π)`, as proved for
small curvature below, or that `Δ^{(2)}` preserves `𝔤ᶜ`-valued forms when `X` is Lie-valued. -/
theorem HasCloseOperators.normA_quadratic_response_sub_le
    (X : Form1 N (SequenceAverages.N0 T.shift.fine)) (Z : Form1 N (SequenceAverages.N0 T.A))
    (p : Form1 N (SequenceAverages.N0 T.shift.fine)) (hs : T.IsParameter Yc σ s)
    (hE : 0 ≤ E) (hop : T.HasCloseOperators Yc σ s E) (hp : ∀ μ x, p μ x ∈ G.lieC)
    (hcomp : retainedTripleCompress (S := T.shift.fine) hG (T.zB Yc σ) p =
      retainedTripleCompress (S := T.shift.fine) hG (T.zB Yc σ) (dB X)) :
    T.normA (Q (forceB (dB X)).val - (forceA (dA Z)).val) ≤
      E * landauValueNorm (S := T.shift.fine) (fun _ ↦ 1) (-3) p +
        (|ν.Bs| * Real.sqrt N) * landauValueNorm (S := T.A) (fun _ ↦ 1) (-3)
          (ltB p - dA (Q X)) +
        T.normA (forceA (dA (Q X - Z))).val := by
  have hgreen := hop.normA_green_one_form_sub_le hE hp
  have hB : forceB p = forceB (dB X) := congrArg (T.opsB Yc σ s).green hcomp
  rw [hB] at hgreen
  exact hs.normA_quadratic_response_sub_le_of_green X Z (ltB p) hgreen

variable (T Yc σ s) in
/-- The full Lie projection of the quadratic source in Supplement `eq:parameter-residual`.
Its compression agrees with that of `Δᴮ X` and its order `-3` value norm costs at most `√N`
times that of `Δᴮ X`. No support restriction is imposed before lifting. -/
theorem retainedLieProjection_quadratic (X : Form1 N (SequenceAverages.N0 T.shift.fine)) :
    (∀ μ x, (projB (dB X)).val μ x ∈ G.lieC) ∧
      retainedTripleCompress (S := T.shift.fine) hG (T.zB Yc σ) (projB (dB X)).val =
        retainedTripleCompress (S := T.shift.fine) hG (T.zB Yc σ) (dB X) ∧
      landauValueNorm (S := T.shift.fine) (fun _ ↦ 1) (-3) (projB (dB X)).val ≤
        Real.sqrt N * landauValueNorm (S := T.shift.fine) (fun _ ↦ 1) (-3) (dB X) := by
  obtain ⟨hp, hcomp, hsize⟩ := retainedLieProjection_spec (S := T.shift.fine) hG (dB X)
  exact ⟨hp, hcomp (T.zB Yc σ), hsize _ (fun _ ↦ zero_le_one) (-3)⟩

/-- The quadratic terms of Supplement `eq:parameter-residual` with the source's ambient
discrepancy `𝓛ᵀΔ^{(2)B}X − Δ^{(2)A}Q₁X`. The projection costs `√N` in the Green defect.
It disappears after A compression, before applying (T3) to the middle term. The smallness
condition follows from `α + γ ≤ c` in `prop:two-run-parameter-fields` for `4096 √N c ≤ 1`.
The comparison at `E = C εₙ` is supplied by `exists_hasCloseOperators`
(`lem:two-run-parameter-operators`). -/
theorem HasCloseOperators.normA_quadratic_response_sub_le_of_small
    (hop : T.HasCloseOperators Yc σ s E) (hs : T.IsParameter Yc σ s) (hE : 0 ≤ E)
    (hα : 4096 * Real.sqrt N * T.α ≤ 1)
    (X : Form1 N (SequenceAverages.N0 T.shift.fine)) (Z : Form1 N (SequenceAverages.N0 T.A)) :
    T.normA (Q (forceB (dB X)).val - (forceA (dA Z)).val) ≤
      E * (Real.sqrt N * landauValueNorm (S := T.shift.fine) (fun _ ↦ 1) (-3) (dB X)) +
        (|ν.Bs| * Real.sqrt N) * landauValueNorm (S := T.A) (fun _ ↦ 1) (-3)
          (ltB (dB X) - dA (Q X)) +
        T.normA (forceA (dA (Q X - Z))).val := by
  obtain ⟨hp, hcomp, hsize⟩ := T.retainedLieProjection_quadratic Yc σ s X
  have hgreen := hop.normA_green_one_form_sub_le hE hp
  have hB : forceB (projB (dB X)).val = forceB (dB X) :=
    congrArg (T.opsB Yc σ s).green hcomp
  have hA : forceA (ltB (projB (dB X)).val) = forceA (ltB (dB X)) :=
    congrArg (T.opsA Yc σ s).green (hs.retainedTripleCompress_firstFormLiftT_lieProjection hα _)
  rw [hB, hA] at hgreen
  exact hs.normA_quadratic_response_sub_le_of_green X Z (ltB (dB X))
    (hgreen.trans (mul_le_mul_of_nonneg_left hsize hE))

end WilsonLoop.TwoRunStep

end CoreLean
