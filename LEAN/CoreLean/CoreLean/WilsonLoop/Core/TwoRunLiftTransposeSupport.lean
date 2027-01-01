module

public import CoreLean.WilsonLoop.Core.TwoRunLinearisingNumbers
import CoreLean.WilsonLoop.Core.SourceMapNorm
import CoreLean.WilsonLoop.Core.TwoRunMassBounds
import CoreLean.WilsonLoop.Core.TwoRunNeighbouringFields
import CoreLean.WilsonLoop.Core.TwoRunOperatorDefects

/-!
# The transposed first lift on sources near the selected rows

The quadratic terms of Supplement `eq:parameter-residual` contain `𝓛ᵀp` for a source `p` of run B
which is a transpose from the rows of `Z(σ)`.  The curvature of `U^B` is bounded in `Y` only, so
the bound of `𝓛ᵀ` is proved here for the sources which vanish away from `Z(σ)`, and the transposes
of the quadratic derivative are shown to be such sources.

## Main statements

* `WalkLocal.retainedConstraintTransposeOn_apply_eq_zero`: a transpose from a set of rows vanishes
  at a bond which no row reads.
* `TwoRunStep.exists_landauValueNorm_firstFormLiftT_le_of_support`:
  `‖𝓛ᵀp‖_{∞,(-3)} ≤ C ‖p‖_{∞,(-3)}` for the sources `p` supported within `2a_n` of `Z(σ)`.
* `TwoRunStep.exists_dist_le_of_quadraticTranspose_ne`: the transpose of the quadratic derivative
  of run B has this support, at all coefficients on the rows of `Z(σ)`.

## References

* Supplement `prop:two-run-parameter-fields`, `eq:parameter-residual`, `lem:form-lift`(iv),
  `lem:two-run-parameter-operators`.
* Core `eq:remainder-transposes`, `eq:average-kernels`.
-/

public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

open Lattices SeqDom SequenceIndex SequenceAverages MultiscaleAverages WalkLocal
  ConcretePairing PairConcrete SequenceOperators SFBounds

variable {N : ℕ} [NeZero N]

/-- **A transpose from a set of rows vanishes at a bond which no row reads** (Core
`eq:remainder-transposes`): if `F` is zero at the forms carried by one bond, then so is the value of
`Fᵀμ` at this bond, for all coefficients `μ`. -/
theorem WalkLocal.retainedConstraintTransposeOn_apply_eq_zero {S : SeqDom} (C : Set (LBond S))
    [Fintype C] (F : Form1 N (SequenceAverages.N0 S) →ₗ[ℂ] (C → Matrix (Fin N) (Fin N) ℂ))
    (μ : C → Matrix (Fin N) (Fin N) ℂ) {i : Fin 4} {x : Site (SequenceAverages.N0 S)}
    (hF : ∀ M, F (sgl S i x M) = 0) : retainedConstraintTransposeOn C F μ i x = 0 := by
  have h := pairForm1_single_weighted_norm_le S (retainedConstraintTransposeOn C F μ) i x
    (w := 1) le_rfl fun M ↦ by
      have e : pairForm1 (aC S) (retainedConstraintTransposeOn C F μ) (sgl S i x M) = 0 := by
        rw [retainedConstraintTransposeOn, transpose_spec, hF, map_zero]
      rw [pairForm1_symm, one_mul, mul_zero, zero_mul]
      exact (norm_eq_zero.2 e).le
  rwa [one_mul, mul_zero, norm_le_zero_iff] at h

namespace WilsonLoop.TwoRunStep

variable {G : GaugeGroup N} (hG : G.LieInput) {ν : TwoRunNumbers}

/-- **The bound of `𝓛ᵀ` on sources near `Z(σ)`** (Supplement `lem:form-lift`(iv), for the quadratic
terms of `eq:parameter-residual`): for `α ≤ c` and a source `p` of run B which vanishes at the bonds
beginning farther than `2a_n` from `Z(σ)`, `‖𝓛ᵀp‖_{∞,(-3)} ≤ C ‖p‖_{∞,(-3)}`.  The numbers `c`
and `C` do not depend on the step or the parameter, and the curvature of `U^B` is used in `Y`
only. -/
theorem exists_landauValueNorm_firstFormLiftT_le_of_support (ν : TwoRunNumbers) :
    ∃ c > 0, ∃ C, 0 ≤ C ∧ ∀ (T : TwoRunStep hG ν), T.α ≤ c →
      ∀ (Yc : Set (Tor (ellT T.A.L T.A.mT))) (σ : Finset (Tor (ellT T.A.L T.A.mT)))
        (s : Tor (ellT T.A.L T.A.mT) → ℂ), T.IsParameter Yc σ s →
      ∀ p : Form1 N (SequenceAverages.N0 T.shift.fine),
        (∀ i x, p i x ≠ 0 → ∃ z ∈ T.zB Yc σ, dist (T.shift.fine.ef x) z ≤ 2 * T.spacing) →
        landauValueNorm (S := T.A) (fun _ ↦ 1) (-3)
          (firstFormLiftT (h := hS T.A) (m := T.A.mT) (k := T.A.k) T.quadB.U p) ≤
        C * landauValueNorm (S := T.shift.fine) (fun _ ↦ 1) (-3) p := by
  obtain ⟨c, hc, C, hC, H⟩ := IsLocalShift.exists_value_sourceMap_le N ν.L
  refine ⟨c, hc, C, hC, fun T hT Yc σ s hs p hp ↦ landauValueNorm_le _ _ _ fun μ x ↦ ?_⟩
  have hL : T.A.L = 2 * hS T.A + 1 := L_eq T.A
  have hV := landauValueNorm_nonneg (S := T.shift.fine) (fun _ ↦ 1) (fun _ ↦ zero_le_one) (-3) p
  -- Within `3a_n` of `Z(σ)` the ball of radius `5a_n` about `x` lies in `Y`.
  by_cases hx : ∃ z ∈ T.zB Yc σ, dist (T.A.ef x) z ≤ 3 * T.spacing
  · obtain ⟨z, hz, hxz⟩ := hx
    have h := H T.shift T.L_eq T.E_eq T.n (T.Ω_eq _ le_rfl) T.Ω_succ_eq T.quadB.U T.gauge.gauge
      {T.A.ef x} {w | dist w (T.A.ef x) ≤ 5 * T.spacing} (fun _ h w hw ↦ h ▸ hw) T.α T.α_nonneg hT
      (T.curvature.mono (fun w hw ↦ hs.fine_mem_of_dist_zB hz
        ((dist_triangle _ _ _).trans ((add_le_add hw hxz).trans_eq (by ring)))) le_rfl)
      (-3) (0, 0, p)
    refine (retainedTripleSet_value_site _ _ _ _ μ x rfl).trans
      (h.trans (mul_le_mul_of_nonneg_left (Real.sSup_le ?_ hV) hC))
    rintro _ ⟨κ, w, -, rfl⟩
    exact landauValue_sample_le _ _ _ κ w
  · -- Farther away `𝓛ᵀ` reads no bond of the support of `p`.
    obtain ⟨y, rfl⟩ := Site.cast_surjective (nn_succ_succ (hS T.A) T.A.mT T.A.k 0) x
    have h := firstFormLiftT_apply_congr (h := hS T.A) (m := T.A.mT) (k := T.A.k) (p' := 0)
      T.quadB.U (p := p) (y := y) (fun κ b hb ↦ by
        by_contra hpb
        obtain ⟨z, hz, hbz⟩ := hp κ b hpb
        refine hx ⟨z, hz, ?_⟩
        have h₁ : (Blocks.dinf b (up (hS T.A) T.A.mT (T.A.k + 1) 0 y) : ℝ) ≤ 5 * T.A.L := by
          exact_mod_cast hb.trans (by omega)
        have h₂ := (T.shift.dist_fine_ef_ef_cast b y).trans_le
          (mul_le_mul_of_nonneg_right h₁ (a0_pos T.shift.fine).le)
        linarith [T.thirteen_mul_a0_le_spacing, T.shift.a0_eq_mul_a0_fine, a0_pos T.A,
          dist_triangle_left (T.A.ef (y.cast (nn_succ_succ (hS T.A) T.A.mT T.A.k 0))) z
            (T.shift.fine.ef b)]) μ
    rw [map_zero] at h
    exact (mul_eq_zero_of_right _ (norm_eq_zero.2 h)).trans_le (mul_nonneg hC hV)

variable {hG} in
/-- **The transpose of the quadratic derivative is supported near `Z(σ)`** (Core
`eq:remainder-transposes`, used in Supplement `eq:parameter-residual`): for run B, every form `X`
and all coefficients `μ` on the rows of `Z(σ)`, the transpose of `2𝖢^{(2)}(X, ·)` applied to `μ`
vanishes at the bonds which begin farther than `2a_n` from `Z(σ)`. -/
theorem exists_dist_le_of_quadraticTranspose_ne (hν : ν.IsLinearising hG)
    (T : TwoRunStep hG ν) (Yc : Set (Tor (ellT T.A.L T.A.mT)))
    (σ : Finset (Tor (ellT T.A.L T.A.mT))) (s : Tor (ellT T.A.L T.A.mT) → ℂ)
    (hs : T.IsParameter Yc σ s) (X : Form1 N (SequenceAverages.N0 T.shift.fine))
    (μ : retainedTripleSetRows (S := T.shift.fine) (T.zB Yc σ) → Matrix (Fin N) (Fin N) ℂ)
    (i : Fin 4) (x : Site (SequenceAverages.N0 T.shift.fine))
    (hx : retainedTripleSetConstraintTranspose (T.zB Yc σ)
      (retainedTripleSetQuadraticDerivative _ T.quadB.U X).toLinearMap μ i x ≠ 0) :
    ∃ z ∈ T.zB Yc σ, dist (T.shift.fine.ef x) z ≤ 2 * T.spacing := by
  obtain ⟨B⟩ := hν.exists_rowBounds
  have hb := (B.linearising.rowBounds B.rows T.numB T.termsB.three_le hs.isDefinedAtB).1
  by_contra! hfar
  refine hx (WalkLocal.retainedConstraintTransposeOn_apply_eq_zero (S := T.shift.fine) _ _ μ
    fun M ↦ funext fun b ↦ ?_)
  have hsupp : (x, i) ∉ layerAverageSupport T.shift.fine b.val := fun h ↦
    (hfar b.val.1.2.1 b.property).not_ge
      ((T.isFullB.dist_le_of_mem_layerAverageSupport b.val (e := (x, i)) h).trans_eq
        (congrArg (2 * ·) T.sp_fine_eq_spacing))
  have h := (hb b).quadratic_single X (b.val.ac * ‖X‖)
    (mul_nonneg b.val.ac_pos.le (norm_nonneg X)) (fun e _ ↦ mul_le_mul_of_nonneg_left
      ((norm_le_pi_norm (X e.2) e.1).trans (norm_le_pi_norm X e.2)) b.val.ac_pos.le) i x M
  rw [ite_eq_right hsupp, norm_le_zero_iff] at h
  change (2 : ℂ) • retainedTripleSetQuadratic (S := T.shift.fine) (T.zB Yc σ) T.quadB.U X
    (sgl _ i x M) b = 0
  rw [retainedTripleSetQuadratic_symm _ _ hb]
  exact (congrArg _ h).trans (smul_zero _)

end WilsonLoop.TwoRunStep

end CoreLean
