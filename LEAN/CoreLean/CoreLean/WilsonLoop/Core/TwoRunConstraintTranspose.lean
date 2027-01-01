module

public import CoreLean.WilsonLoop.Core.StraightLiftComplement
public import CoreLean.WilsonLoop.Core.TwoRunFields
public import CoreLean.WilsonLoop.Core.TwoRunLinearisingNumbers
public import CoreLean.WilsonLoop.Core.TwoRunLineariseDerivative
import CoreLean.CubeRepCharts
import CoreLean.WilsonLoop.Core.AverageSquare
import CoreLean.WilsonLoop.Core.FirstFormLiftSingle
import CoreLean.WilsonLoop.Core.ParameterLineariseLocal
import CoreLean.WilsonLoop.Core.ParameterLineariseTranspose
import CoreLean.WilsonLoop.Core.RegularAverageSource
import CoreLean.WilsonLoop.Core.SourceMapBounds
import CoreLean.WilsonLoop.Core.TwoRunFirstRemainderLocal
import CoreLean.WilsonLoop.Core.TwoRunMassBounds
import CoreLean.WilsonLoop.Core.TwoRunNeighbouringFields
import CoreLean.WilsonLoop.Core.TwoRunOperatorDefects
import CoreLean.WilsonLoop.Core.TwoRunQuadraticPairing
import CoreLean.WilsonLoop.Core.TwoRunRowRemainder
import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.FDeriv.ApplyCongr

/-!
# The transposes of the derivatives of the two linearising maps

Supplement `prop:two-run-gradients` compares, for a function `η` on the rows of `Z(σ)`, the
transpose of the derivative of `𝖣^B` at `A'`, moved to run A by `𝓛ᵀ`, with that of `𝖣^A` at the
shifted argument `A''`.  This file proves the bound for `𝖣`:
`‖𝓛ᵀ(D𝖣^B(A'))ᵀη - (D𝖣^A(A''))ᵀη‖_{∞,(-3)} ≤ C ε_n ‖A'‖^B_{1,β₀} ‖η‖_{∞,(-3)}`.

## Main definitions

* `TwoRunStep.rowsAT`: a function on the rows of `Z^A(σ)`, extended by zero to those of `Z^B(σ)`.

## Main statements

* `TwoRunStep.landauValueNorm_constraintTranspose_sub_le`: the bound of a difference of transposes
  from the forms at one bond.
* `TwoRunStep.exists_sum_norm_sub_single1_le`: the forms at one bond from the lifts with values in
  `𝔤ᶜ`, for maps which read a form near `Z(σ)` through the projection to `𝔤ᶜ`.
* `TwoRunStep.exists_constraintTranspose_linearise_sub_le`: the bound for `𝖣`.

## Implementation notes

* The function `η` lives on the rows of run A and is carried to run B by `rowsAT`.  The source has
  one set `Z(σ)` for the two runs.  In Lean each run has its own, and their rows correspond one to
  one by `layerBond`, since the cubes of the two runs do (not proved here); so every function on the
  rows of run B is of this form.
* As in the source, the identity `eq:two-run-linearising` is differentiated in the direction `𝓛δ` of
  a form `δ` of run A.  The source then transposes the factors and bounds them by the decay of their
  kernels, with Cauchy's formula for the derivative of `e_T`.  Here `δ` is carried by one bond, and
  the factors are bounded in the sums of the norms, with the chain rule for the derivative of `e_T`.

## References

Supplement `prop:two-run-gradients`, `lem:two-run-linearising`, `lem:form-lift`,
`def:two-local-sequences`; Core `eq:linearising-transposes`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator
open Finset

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages WalkBridge WalkLocal
  WalkFamilies PairConcrete ConcretePairing RelativeAverage SequenceOperators Blocks

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {ν : TwoRunNumbers}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-! ### What the derivative of a linearising map reads -/

namespace ParameterFamilies

variable {T : SeqDom} {m n : ℕ} {κ : ℝ} {E : ParameterFamilies T hG m n κ}
  {Yc : Set (Tor (ellT T.L T.mT))} {σ : Finset (Tor (ellT T.L T.mT))}
  {s : Tor (ellT T.L T.mT) → ℂ} {Φ : Quad T N} {X Z : Form1 N (SequenceAverages.N0 T)}

/-- The derivative of `𝖣` vanishes in the directions which vanish at the bonds of the averages (Core
`def:operator-triple`). -/
theorem fderiv_linearise_apply_eq_zero (hE : E.HasWalkTerms) (hL : 12 ≤ T.L)
    (hZ : ∀ μ x, averageBonds (ZSigma E.hD m n Yc σ) μ x → Z μ x = 0) :
    fderiv ℂ (E.linearise Yc σ s Φ) X Z = 0 := by
  rw [fderiv_apply_congr_of_line (w := 0) fun τ ↦ linearise_congr_of_support hE hL
    ⟨fun _ _ ↦ rfl, fun _ _ _ _ ↦ ⟨rfl, rfl⟩, fun _ _ _ _ _ _ _ ↦ rfl⟩ fun b e he ↦ ?_, map_zero]
  rw [Pi.add_apply, Pi.add_apply, Pi.add_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
    hZ _ _ (averageBonds_of_mem b he), smul_zero, smul_zero]
  rfl

/-- The derivative of `𝖣` reads the direction through the projection to `𝔤ᶜ` (Core
`def:operator-triple`). -/
theorem fderiv_linearise_apply_lieProjection :
    fderiv ℂ (E.linearise Yc σ s Φ) X (retainedLieProjection hG Z).val =
      fderiv ℂ (E.linearise Yc σ s Φ) X Z := by
  refine fderiv_apply_congr_of_line fun τ ↦ ?_
  have h : retainedLieProjection hG (X + τ • (retainedLieProjection hG Z).val) =
      retainedLieProjection hG (X + τ • Z) := by
    rw [map_add, map_add, map_smul, map_smul, retainedLieProjection_self]
  unfold linearise
  rw [h]

end ParameterFamilies

namespace TwoRunStep

/-! ### The data on the rows of run A -/

/-- A function on the rows of `Z^A(σ)`, extended by zero to those of `Z^B(σ)`: the transpose of
`rowsA` (Supplement `prop:two-run-gradients`). -/
def rowsAT (T : TwoRunStep hG ν) (Yc : Set (Tor (ellT T.A.L T.A.mT)))
    (σ : Finset (Tor (ellT T.A.L T.A.mT)))
    (η : retainedTripleSetRows (S := T.A) (T.zA Yc σ) → Mat) :
    retainedTripleSetRows (S := T.shift.fine) (T.zB Yc σ) → Mat := fun b ↦
  ∑ c : retainedTripleSetRows (S := T.A) (T.zA Yc σ),
    open scoped Classical in if T.shift.layerBond T.E_eq c.val = b.val then η c else 0

variable {T : TwoRunStep hG ν} {Yc : Set (Tor (ellT T.A.L T.A.mT))}
  {σ : Finset (Tor (ellT T.A.L T.A.mT))} {s : Tor (ellT T.A.L T.A.mT) → ℂ}

/-- `rowsAT` is the transpose of `rowsA` in the trace pairings of the data (Supplement
`prop:two-run-gradients`). -/
theorem wpair_rowsAT (hs : T.IsParameter Yc σ s)
    (η : retainedTripleSetRows (S := T.A) (T.zA Yc σ) → Mat)
    (ξ : retainedTripleSetRows (S := T.shift.fine) (T.zB Yc σ) → Mat) :
    wpair (fun b : retainedTripleSetRows (S := T.shift.fine) (T.zB Yc σ) ↦ (b.val.ac : ℂ) ^ 4)
        (T.rowsAT Yc σ η) ξ =
      wpair (fun c : retainedTripleSetRows (S := T.A) (T.zA Yc σ) ↦ (c.val.ac : ℂ) ^ 4) η
        (T.rowsA Yc σ ξ) := by
  classical
  have hB (b : retainedTripleSetRows (S := T.shift.fine) (T.zB Yc σ)) : b.val.ac = T.spacing :=
    (T.isFullB.ac_eq b.val).trans T.sp_fine_eq_spacing
  have hA (c : retainedTripleSetRows (S := T.A) (T.zA Yc σ)) : c.val.ac = T.spacing :=
    T.isFullA.ac_eq c.val
  simp only [wpair_apply, hB, hA, rowsAT, sum_mul, ntr, Matrix.trace_sum, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun c _ ↦ ?_
  rw [T.rowsA_apply Yc σ s hs, sum_eq_single ⟨T.shift.layerBond T.E_eq c.val,
    zA_subset_zB hs c.property⟩ (fun b _ hb ↦ ?_) (fun h ↦ absurd (mem_univ _) h)]
  · rw [ite_eq_left rfl]
  · rw [ite_eq_right fun h ↦ hb (Subtype.ext h.symm), zero_mul, Matrix.trace_zero, mul_zero,
      mul_zero]

/-! ### The reduction to the forms at one bond -/

/-- **A difference of transposes is bounded at the forms at one bond** (Supplement
`prop:two-run-gradients`; Core `eq:linearising-transposes`): `F_B` and `F_A` are linear maps from
the forms of the two runs to the data. -/
theorem landauValueNorm_constraintTranspose_sub_le (hs : T.IsParameter Yc σ s)
    {FB : Form1 N (SequenceAverages.N0 T.shift.fine) →ₗ[ℂ]
      (retainedTripleSetRows (S := T.shift.fine) (T.zB Yc σ) → Mat)}
    {FA : Form1 N (SequenceAverages.N0 T.A) →ₗ[ℂ]
      (retainedTripleSetRows (S := T.A) (T.zA Yc σ) → Mat)} {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ i x Z, T.spacing ^ 4 * ∑ c, ‖(T.rowsA Yc σ (FB (firstFormLift (h := hS T.A)
        (m := T.A.mT) (k := T.A.k) T.quadB.U (single1 i x Z))) - FA (single1 i x Z)) c‖ ≤
      K * (a0 T.A ^ 4 * ‖Z‖))
    (η : retainedTripleSetRows (S := T.A) (T.zA Yc σ) → Mat) :
    landauValueNorm (S := T.A) (fun _ ↦ 1) (-3)
      (firstFormLiftT (h := hS T.A) (m := T.A.mT) (k := T.A.k) T.quadB.U
          (retainedTripleSetConstraintTranspose (S := T.shift.fine) (T.zB Yc σ) FB
            (T.rowsAT Yc σ η)) -
        retainedTripleSetConstraintTranspose (S := T.A) (T.zA Yc σ) FA η) ≤
      N * K * retainedTripleSetLayerOrderThreeNorm (S := T.A) (T.zA Yc σ) (fun _ ↦ 1) η := by
  have ht := T.spacing_pos
  have haA := a0_pos T.A
  refine landauValueNorm_le_of_isFull T.isFullA fun i x ↦ ?_
  set V := firstFormLiftT (h := hS T.A) (m := T.A.mT) (k := T.A.k) T.quadB.U
    (retainedTripleSetConstraintTranspose (S := T.shift.fine) (T.zB Yc σ) FB (T.rowsAT Yc σ η)) -
      retainedTripleSetConstraintTranspose (S := T.A) (T.zA Yc σ) FA η with hV
  obtain ⟨g, hg, hle⟩ := exists_sum_norm_le_wpair (ι := Unit) zero_le_one fun _ ↦ V i x
  simp only [univ_unique, sum_singleton, one_mul, wpair_apply, Complex.ofReal_one] at hle
  have hpair : (a0 T.A : ℂ) ^ 4 * ntr (V i x * g default) =
      wpair (fun c : retainedTripleSetRows (S := T.A) (T.zA Yc σ) ↦ ((c.val.ac ^ 4 : ℝ) : ℂ))
        (T.rowsA Yc σ (FB (firstFormLift (h := hS T.A) (m := T.A.mT) (k := T.A.k) T.quadB.U
          (single1 i x (g default)))) - FA (single1 i x (g default))) η := by
    have h₁ : pairForm1 (aC T.A) (single1 i x (g default)) (firstFormLiftT (h := hS T.A)
        (m := T.A.mT) (k := T.A.k) T.quadB.U (retainedTripleSetConstraintTranspose
          (S := T.shift.fine) (T.zB Yc σ) FB (T.rowsAT Yc σ η))) =
        wpair (fun c : retainedTripleSetRows (S := T.A) (T.zA Yc σ) ↦ (c.val.ac : ℂ) ^ 4) η
          (T.rowsA Yc σ (FB (firstFormLift (h := hS T.A) (m := T.A.mT) (k := T.A.k) T.quadB.U
            (single1 i x (g default))))) := by
      refine (pairForm1_symm _ _ _).trans ((T.pairForm1_firstFormLiftT _ _).trans ?_)
      exact (ParameterFamilies.pairForm1_constraintTranspose (T := T.shift.fine) FB _ _).trans
        (wpair_rowsAT hs η _)
    have h₂ : (a0 T.A : ℂ) ^ 4 * ntr (V i x * g default) =
        pairForm1 (aC T.A) (single1 i x (g default)) V := by
      rw [pairForm1_single1, ntr, ntr, Matrix.trace_mul_comm]
    rw [h₂, hV, map_sub, h₁, pairForm1_symm _ _ (retainedTripleSetConstraintTranspose _ FA η),
      ParameterFamilies.pairForm1_constraintTranspose, ← map_sub, wpair_symm]
    simp only [Complex.ofReal_pow]
  have hηc (c : retainedTripleSetRows (S := T.A) (T.zA Yc σ)) : c.val.ac ^ 4 * ‖η c‖ ≤
      T.spacing * retainedTripleSetLayerOrderThreeNorm (S := T.A) (T.zA Yc σ) (fun _ ↦ 1) η := by
    have := mul_le_mul_of_nonneg_left (sp_pow_mul_norm_le_layerOrderThreeNorm T.isFullA η c) ht.le
    rw [T.isFullA.ac_eq]
    refine Eq.trans_le ?_ this
    rw [spacing]
    ring
  have hw := norm_wpair_le_sum (fun c ↦ pow_nonneg c.val.ac_pos.le 4)
    (T.rowsA Yc σ (FB (firstFormLift (h := hS T.A) (m := T.A.mT) (k := T.A.k) T.quadB.U
      (single1 i x (g default)))) - FA (single1 i x (g default))) hηc
  rw [← hpair, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg haA.le] at hw
  set M := retainedTripleSetLayerOrderThreeNorm (S := T.A) (T.zA Yc σ) (fun _ ↦ 1) η
  have hM : 0 ≤ M := retainedTripleSetLayerOrderThreeNorm_nonneg _ _ (fun _ ↦ zero_le_one) η
  have h₁ := (h i x (g default)).trans (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_right (pow_nonneg haA.le 4) (hg default)) hK)
  change T.spacing ^ 3 * ‖V i x‖ ≤ _
  refine le_of_mul_le_mul_left ?_ (pow_pos haA 4)
  calc a0 T.A ^ 4 * (T.spacing ^ 3 * ‖V i x‖)
      ≤ a0 T.A ^ 4 * (T.spacing ^ 3 * (N * ‖ntr (V i x * g default)‖)) := by gcongr
    _ = N * T.spacing ^ 3 * (a0 T.A ^ 4 * ‖ntr (V i x * g default)‖) := by ring
    _ ≤ N * T.spacing ^ 3 * (T.spacing * M * _) := mul_le_mul_of_nonneg_left hw (by positivity)
    _ = N * M * (T.spacing ^ 4 * _) := by ring
    _ ≤ N * M * (K * a0 T.A ^ 4) := mul_le_mul_of_nonneg_left h₁ (by positivity)
    _ = a0 T.A ^ 4 * (N * K * M) := by ring

omit [NeZero N] in
/-- The projection to `𝔤ᶜ` of a form with values in the complement of `𝔤ᶜ`. -/
theorem _root_.CoreLean.WilsonLoop.retainedLieProjection_eq_zero {S : SeqDom}
    {X : Form1 N (SequenceAverages.N0 S)} (hX : ∀ μ x, X μ x ∈ GaugeGroup.traceComplement hG) :
    (retainedLieProjection hG X).val = 0 := by
  funext μ x
  rw [retainedLieProjection_apply]
  refine proj_eq hG (G.lieCSubmodule hG).zero_mem fun Z hZ ↦ ?_
  rw [Pi.zero_apply, Pi.zero_apply, sub_zero, ntr_mul_comm, ntr_eq_zero_iff]
  exact GaugeGroup.mem_traceComplement.1 (hX μ x) _ (GaugeGroup.conjTranspose_mem_lieC hZ)

variable (hG ν) in
/-- **The lift of a form at one bond near `Z(σ)`** (Supplement `lem:form-lift`), for small `α`: for
`Z ∈ 𝔤ᶜ` the lift `𝓛δ` has values in `𝔤ᶜ`, `Q₁𝓛δ = δ`, and the sum of its norms is at most
`C ‖Z‖`; for `Z` in the complement of `𝔤ᶜ` it has values there. -/
theorem exists_firstFormLift_single1_near :
    ∃ c > 0, ∃ C, 0 ≤ C ∧ ∀ (T : TwoRunStep hG ν), T.α ≤ c →
      ∀ (Yc : Set (Tor (ellT T.A.L T.A.mT))) (σ : Finset (Tor (ellT T.A.L T.A.mT)))
        (s : Tor (ellT T.A.L T.A.mT) → ℂ), T.IsParameter Yc σ s →
      ∀ (i : Fin 4) (x : Site (SequenceAverages.N0 T.A)),
        (∃ p ∈ T.zB Yc σ, dist (T.A.ef x) p ≤ 3 * T.spacing) → ∀ Z : Mat,
        Form1.mass (firstFormLift (h := hS T.A) (m := T.A.mT) (k := T.A.k) T.quadB.U
          (single1 i x Z)) ≤ C * ‖Z‖ ∧
        T.shift.fieldMap T.quadB.U (firstFormLift (h := hS T.A) (m := T.A.mT) (k := T.A.k)
          T.quadB.U (single1 i x Z)) = single1 i x Z ∧
        (Z ∈ G.lieC → ∀ μ z, firstFormLift (h := hS T.A) (m := T.A.mT) (k := T.A.k) T.quadB.U
          (single1 i x Z) μ z ∈ G.lieC) ∧
        (Z ∈ GaugeGroup.traceComplement hG → ∀ μ z, firstFormLift (h := hS T.A) (m := T.A.mT)
          (k := T.A.k) T.quadB.U (single1 i x Z) μ z ∈ GaugeGroup.traceComplement hG) := by
  choose c₁ hc₁ H₁ using exists_firstQ_firstFormLift_single1 N
  choose c₂ hc₂ C₂ hC₂ H₂ using fun h ↦ exists_mass_firstFormLift_single1_le N h
  choose c₃ hc₃ H₃ using exists_firstFormLift_single1_mem N
  refine ⟨min (c₁ ((ν.L - 1) / 2)) (min (c₂ ((ν.L - 1) / 2)) (c₃ ((ν.L - 1) / 2))),
    lt_min (hc₁ _) (lt_min (hc₂ _) (hc₃ _)), C₂ ((ν.L - 1) / 2), hC₂ _,
    fun T hT Yc σ s hs i x ⟨p, hp, hxp⟩ Z ↦ ?_⟩
  have hh : (ν.L - 1) / 2 = hS T.A := by
    have h₁ := L_eq T.A
    have h₂ := T.L_eq
    omega
  rw [hh] at hT ⊢
  obtain ⟨hα₁, hα₂, hα₃⟩ : _ ∧ _ ∧ _ := by simpa only [le_min_iff] using hT
  obtain ⟨y, rfl⟩ := Site.cast_surjective (nn_succ_succ (hS T.A) T.A.mT T.A.k 0) x
  have hω : (a0 T.shift.fine / T.spacing) ^ 2 ≤ 1 :=
    pow_le_one₀ (div_pos (a0_pos _) T.spacing_pos).le
      ((div_le_one T.spacing_pos).2 T.a0_fine_le_spacing)
  have hP {c : ℝ} (hc : T.α ≤ c) : BlockHolonomies.PlaqBoundHS T.quadB.U
      {s | dinf s (up (hS T.A) T.A.mT (T.A.k + 1) 0 y) ≤ 9 * (2 * hS T.A + 1)} c := by
    refine T.curvature.mono (fun z hz ↦ ?_) ((mul_le_of_le_one_right T.α_nonneg hω).trans hc)
    refine hs.fine_mem_of_dist_zB hp ((dist_triangle _ (T.A.ef (y.cast
      (nn_succ_succ (hS T.A) T.A.mT T.A.k 0))) _).trans ?_)
    have h₁ : (dinf z (up (hS T.A) T.A.mT (T.A.k + 1) 0 y) : ℝ) ≤ 9 * T.A.L := by
      rw [L_eq T.A]; exact_mod_cast hz
    have h₂ := (T.shift.dist_fine_ef_ef_cast z y).trans_le
      (mul_le_mul_of_nonneg_right h₁ (a0_pos T.shift.fine).le)
    linarith [T.thirteen_mul_a0_le_spacing, T.shift.a0_eq_mul_a0_fine, a0_pos T.A, T.spacing_pos]
  have hn : 4 * hS T.A + 4 ≤ nn (hS T.A) T.A.mT (T.A.k + 1) 0 :=
    RetainedSmallField.level_size_all T.shift.fine (by
      have := T.shift.fine.mM_le; have := T.termsB.three_le; omega) 0
  have hU : T.quadB.U.IsGaugeField := LatticeKappa.IsGField.gauge T.gauge
  exact ⟨H₂ _ hn _ y hU (hP hα₂) i Z, H₁ _ hn _ y hU (hP hα₁) i Z,
    fun hZ ↦ H₃ _ (W := G.lieCSubmodule hG) _ y hU
      (fun μ z ↦ GaugeGroup.carrier_le_adStabilizer_lieC hG (T.gauge μ z)) (hP hα₃) i Z hZ,
    fun hZ ↦ H₃ _ (W := GaugeGroup.traceComplement hG) _ y hU
      (fun μ z ↦ GaugeGroup.carrier_le_adStabilizer_traceComplement hG (T.gauge μ z))
        (hP hα₃) i Z hZ⟩

/-- The averages of run B at the rows of `Z^B(σ)` do not read the lift of a form at a bond which is
farther than `3a_n` from `Z^B(σ)` (Supplement `lem:form-lift`(ii)). -/
theorem firstFormLift_single1_eq_zero_of_far {i : Fin 4} {x : Site (SequenceAverages.N0 T.A)}
    (hx : ∀ p ∈ T.zB Yc σ, 3 * T.spacing < dist (T.A.ef x) p) (Z : Mat) {μ : Fin 4}
    {z : Site (SequenceAverages.N0 T.shift.fine)}
    (hz : averageBonds (S := T.shift.fine) (T.zB Yc σ) μ z) :
    firstFormLift (h := hS T.A) (m := T.A.mT) (k := T.A.k) T.quadB.U (single1 i x Z) μ z = 0 := by
  obtain ⟨b, hb⟩ := hz
  obtain ⟨y, rfl⟩ := Site.cast_surjective (nn_succ_succ (hS T.A) T.A.mT T.A.k 0) x
  refine firstFormLift_single1_apply_eq_zero _ _ _ _ _ ?_
  by_contra! hle
  have h₁ : (dinf z (up (hS T.A) T.A.mT (T.A.k + 1) 0 y) : ℝ) ≤ 5 * T.A.L := by
    rw [L_eq T.A]; exact_mod_cast hle.trans (by omega)
  have h₂ := (T.shift.dist_fine_ef_ef_cast z y).trans_le
    (mul_le_mul_of_nonneg_right h₁ (a0_pos T.shift.fine).le)
  have h₃ := T.isFullB.dist_le_of_mem_layerAverageSupport b.val hb
  rw [T.sp_fine_eq_spacing] at h₃
  have h₄ := hx _ b.property
  rw [dist_comm] at h₂
  have h₅ := dist_triangle (T.A.ef (y.cast (nn_succ_succ (hS T.A) T.A.mT T.A.k 0)))
    (T.shift.fine.ef z) b.val.1.2.1
  linarith [T.thirteen_mul_a0_le_spacing, T.shift.a0_eq_mul_a0_fine, a0_pos T.A, T.spacing_pos]

/-- The averages of run A at the rows of `Z^A(σ)` do not read a form at a bond which is farther than
`3a_n` from `Z^B(σ)` (Core `prop:relative-average-order`(ii)). -/
theorem single1_eq_zero_of_far (hs : T.IsParameter Yc σ s) {i : Fin 4}
    {x : Site (SequenceAverages.N0 T.A)}
    (hx : ∀ p ∈ T.zB Yc σ, 3 * T.spacing < dist (T.A.ef x) p) (Z : Mat) {μ : Fin 4}
    {z : Site (SequenceAverages.N0 T.A)} (hz : averageBonds (S := T.A) (T.zA Yc σ) μ z) :
    single1 i x Z μ z = 0 := by
  obtain ⟨b, hb⟩ := hz
  refine (single1_apply ..).trans (ite_eq_right fun e ↦ ?_)
  have h₁ := T.isFullA.dist_le_of_mem_layerAverageSupport b.val hb
  have h₂ := hx _ (zA_subset_zB hs b.property)
  rw [← e.2] at h₂
  have h₃ : dist (T.A.ef z) b.val.1.2.1 ≤ 2 * T.spacing := h₁
  linarith [T.spacing_pos]

/-- The spacing of the finest lattice of run B is at most that of run A
(Supplement `def:two-local-sequences`(i)). -/
theorem a0_fine_le_a0 (T : TwoRunStep hG ν) : a0 T.shift.fine ≤ a0 T.A :=
  T.shift.a0_fine_le_a0

variable (hG ν) in
/-- **The forms at one bond from the directions with values in `𝔤ᶜ`** (Supplement
`prop:two-run-gradients`, `lem:form-lift`): two linear maps `F_B`, `F_A` from the forms of the two
runs to the data read a form at the bonds of the averages and through the projection to `𝔤ᶜ`.  If
the difference of `F_B W`, read in run A, and `F_A(Q₁W)` is at most `K a₋₁⁴ Σ ‖W_μ(x)‖` for
every `W` with values in `𝔤ᶜ`, then that of `F_B(𝓛δ)` and `F_A δ` is at most `C K a₀⁴ ‖Z‖` for the
form `δ` with the value `Z` at one bond. -/
theorem exists_sum_norm_sub_single1_le :
    ∃ c > 0, ∃ C, 0 ≤ C ∧ ∀ (T : TwoRunStep hG ν), T.α ≤ c →
      ∀ (Yc : Set (Tor (ellT T.A.L T.A.mT))) (σ : Finset (Tor (ellT T.A.L T.A.mT)))
        (s : Tor (ellT T.A.L T.A.mT) → ℂ), T.IsParameter Yc σ s →
      ∀ (FB : Form1 N (SequenceAverages.N0 T.shift.fine) →ₗ[ℂ]
          (retainedTripleSetRows (S := T.shift.fine) (T.zB Yc σ) → Mat))
        (FA : Form1 N (SequenceAverages.N0 T.A) →ₗ[ℂ]
          (retainedTripleSetRows (S := T.A) (T.zA Yc σ) → Mat)) (K : ℝ), 0 ≤ K →
        (∀ X, (∀ μ x, averageBonds (S := T.shift.fine) (T.zB Yc σ) μ x → X μ x = 0) → FB X = 0) →
        (∀ X, (∀ μ x, averageBonds (S := T.A) (T.zA Yc σ) μ x → X μ x = 0) → FA X = 0) →
        (∀ X, FB (retainedLieProjection (S := T.shift.fine) hG X).val = FB X) →
        (∀ X, FA (retainedLieProjection (S := T.A) hG X).val = FA X) →
        (∀ W : Form1 N (SequenceAverages.N0 T.shift.fine), (∀ μ x, W μ x ∈ G.lieC) →
          T.spacing ^ 4 * ∑ c, ‖(T.rowsA Yc σ (FB W) - FA (T.shift.fieldMap T.quadB.U W)) c‖ ≤
            K * (a0 T.shift.fine ^ 4 * Form1.mass W)) →
        ∀ i x Z, T.spacing ^ 4 * ∑ c, ‖(T.rowsA Yc σ (FB (firstFormLift (h := hS T.A)
            (m := T.A.mT) (k := T.A.k) T.quadB.U (single1 i x Z))) - FA (single1 i x Z)) c‖ ≤
          C * K * (a0 T.A ^ 4 * ‖Z‖) := by
  obtain ⟨c, hc, C, hC, H⟩ := exists_firstFormLift_single1_near hG ν
  refine ⟨c, hc, C * Real.sqrt N, by positivity,
    fun T hT Yc σ s hs FB FA K hK hB₀ hA₀ hBP hAP hlie i x Z ↦ ?_⟩
  have haA := a0_pos T.A
  have haB := a0_pos T.shift.fine
  by_cases hx : ∃ p ∈ T.zB Yc σ, dist (T.A.ef x) p ≤ 3 * T.spacing
  swap
  · -- Far from `Z(σ)` both maps vanish.
    push Not at hx
    have h₁ := hB₀ _ fun μ z hz ↦ firstFormLift_single1_eq_zero_of_far hx (i := i) Z hz
    have h₂ : FA (single1 i x Z) = 0 := hA₀ _ fun μ z hz ↦ single1_eq_zero_of_far hs hx Z hz
    have h₃ : T.rowsA Yc σ 0 = 0 := by rw [rowsA_eq_funLeft hs, map_zero]
    rw [h₁, h₂, h₃, sub_zero]
    simp only [Pi.zero_apply, norm_zero, sum_const_zero, mul_zero]
    positivity
  -- Near `Z(σ)` the lift commutes with the projection to `𝔤ᶜ`.
  let Z₀ := piProj hG Z
  have hZ₀ : Z₀ ∈ G.lieC := proj_mem hG Z
  have hsub : Z - Z₀ ∈ GaugeGroup.traceComplement hG := GaugeGroup.mem_traceComplement.2
    fun Y hY ↦ by
      rw [← ntr_eq_zero_iff, ntr_mul_comm]
      simpa using proj_orth hG Z (GaugeGroup.conjTranspose_mem_lieC hY)
  have hsplit : single1 i x Z = single1 i x Z₀ + single1 i x (Z - Z₀) := by
    funext μ z
    rw [Pi.add_apply, Pi.add_apply, single1_apply, single1_apply, single1_apply]
    split_ifs <;> simp
  obtain ⟨hmass, hQ, hW, -⟩ := H T hT Yc σ s hs i x hx Z₀
  have hW' := (H T hT Yc σ s hs i x hx (Z - Z₀)).2.2.2 hsub
  have e₁ : FB (firstFormLift (h := hS T.A) (m := T.A.mT) (k := T.A.k) T.quadB.U
      (single1 i x Z)) = FB (firstFormLift (h := hS T.A) (m := T.A.mT) (k := T.A.k) T.quadB.U
        (single1 i x Z₀)) := by
    rw [hsplit, map_add]
    refine (map_add FB _ _).trans (add_eq_left.2 ((hBP _).symm.trans ?_))
    exact (congrArg FB (retainedLieProjection_eq_zero (S := T.shift.fine) hW')).trans
      (map_zero FB)
  have e₂ : FA (single1 i x Z) = FA (single1 i x Z₀) := by
    rw [hsplit, map_add, add_eq_left, ← hAP, retainedLieProjection_eq_zero (S := T.A) ?_, map_zero]
    intro μ z
    rw [single1_apply]
    split_ifs
    exacts [hsub, (GaugeGroup.traceComplement hG).zero_mem]
  have h := hlie _ (hW hZ₀)
  rw [hQ] at h
  rw [e₁, e₂]
  refine h.trans ?_
  have h₁ : a0 T.shift.fine ^ 4 ≤ a0 T.A ^ 4 := pow_le_pow_left₀ haB.le T.a0_fine_le_a0 4
  have h₂ : Form1.mass (firstFormLift (h := hS T.A) (m := T.A.mT) (k := T.A.k) T.quadB.U
      (single1 i x Z₀)) ≤ C * (Real.sqrt N * ‖Z‖) :=
    hmass.trans (mul_le_mul_of_nonneg_left (opNorm_proj_le hG Z) hC)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul h₁ h₂ (Form1.mass_nonneg _) (by positivity))
    hK).trans_eq ?_
  ring

/-! ### The bound for `𝖣` -/

variable (hG) in
/-- **The transposes of the derivatives of `𝖣` in the two runs** (Supplement
`prop:two-run-gradients`): for `α ≤ c`, a form `A'` of run B with values in `𝔤ᶜ` and
`‖A'‖^B_{1,β₀} ≤ c`, and a function `η` on the rows of `Z^A(σ)`,
`‖𝓛ᵀ(D𝖣^B(A'))ᵀη - (D𝖣^A(A''))ᵀη‖_{∞,(-3)} ≤ C ε_n ‖A'‖^B_{1,β₀} ‖η‖_{∞,(-3)}`.
In run B the function is extended by zero (`rowsAT`).  It may have any values: the source takes them
in `𝔤ᶜ`. -/
theorem exists_constraintTranspose_linearise_sub_le (hGc : IsClosed G.mats)
    (hν : ν.IsLinearising hG) :
    ∃ c > 0, ∃ C, 0 ≤ C ∧ ∀ (T : TwoRunStep hG ν), T.α ≤ c →
      ∀ (Yc : Set (Tor (ellT T.A.L T.A.mT))) (σ : Finset (Tor (ellT T.A.L T.A.mT)))
        (s : Tor (ellT T.A.L T.A.mT) → ℂ), T.IsParameter Yc σ s →
      ∀ A' : Form1 N (SequenceAverages.N0 T.shift.fine), (∀ μ x, A' μ x ∈ G.lieC) →
        T.normB A' ≤ c →
      ∀ η : retainedTripleSetRows (S := T.A) (T.zA Yc σ) → Mat,
        landauValueNorm (S := T.A) (fun _ ↦ 1) (-3)
          (firstFormLiftT (h := hS T.A) (m := T.A.mT) (k := T.A.k) T.quadB.U
              (retainedTripleSetConstraintTranspose (S := T.shift.fine) (T.zB Yc σ)
                (fderiv ℂ (T.famB.linearise Yc σ s T.quadB) A').toLinearMap (T.rowsAT Yc σ η)) -
            retainedTripleSetConstraintTranspose (S := T.A) (T.zA Yc σ)
              (fderiv ℂ (T.famA.linearise Yc σ s T.quadA)
                (T.shiftedArgument Yc σ s A')).toLinearMap η) ≤
          C * T.ε * T.normB A' *
            retainedTripleSetLayerOrderThreeNorm (S := T.A) (T.zA Yc σ) (fun _ ↦ 1) η := by
  obtain ⟨c₁, hc₁, C₁, hC₁, H₁⟩ := exists_sum_norm_fderiv_linearise_sub_le hG hGc hν
  obtain ⟨c₂, hc₂, C₂, hC₂, H₂⟩ := exists_sum_norm_sub_single1_le hG ν
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂, N * (C₂ * C₁), by positivity,
    fun T hT Yc σ s hs A' hA' hle η ↦ ?_⟩
  obtain ⟨hα₁, hα₂⟩ := le_min_iff.1 hT
  have hK : 0 ≤ C₁ * T.ε * T.normB A' :=
    mul_nonneg (mul_nonneg hC₁ T.ε_pos.le) (T.normB_nonneg A')
  refine (landauValueNorm_constraintTranspose_sub_le hs (mul_nonneg hC₂ hK)
    (H₂ T hα₂ Yc σ s hs _ _ _ hK ?_ ?_ ?_ ?_
      (H₁ T hα₁ Yc σ s hs A' hA' (hle.trans (min_le_left _ _)))) η).trans_eq (by ring)
  · exact fun X hX ↦ ParameterFamilies.fderiv_linearise_apply_eq_zero T.termsB T.twelve_le_L hX
  · exact fun X hX ↦ ParameterFamilies.fderiv_linearise_apply_eq_zero T.termsA T.twelve_le_L hX
  · exact fun X ↦ ParameterFamilies.fderiv_linearise_apply_lieProjection
  · exact fun X ↦ ParameterFamilies.fderiv_linearise_apply_lieProjection

end TwoRunStep

end CoreLean.WilsonLoop
