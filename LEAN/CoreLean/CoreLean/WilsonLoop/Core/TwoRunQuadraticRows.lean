module

public import CoreLean.WilsonLoop.Core.TwoRunLinearisingNumbers
public import CoreLean.WilsonLoop.Core.TwoRunRowRemainder
import CoreLean.WilsonLoop.Core.TwoRunFirstAverageRegion
import CoreLean.WilsonLoop.Core.TwoRunFirstRemainderLocal
import CoreLean.WilsonLoop.Core.TwoRunNeighbouringFields
import CoreLean.WilsonLoop.Core.TwoRunOperatorDefects
import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.FDeriv.SecondComp
import CoreLean.WilsonLoop.ForMathlib.Analysis.Complex.HolomorphicAnalytic
import CoreLean.WilsonLoop.Lattice.Form1CutOff

/-!
# The quadratic part of the constraint on the selected rows of two runs

The second-order part of `𝖢ᴮ(X) = 𝖢ᴬ(Y(X)) + Qᴬr₁(X)` at the rows of run A in `Z(σ)`, polarised.

## Main definitions

* `TwoRunStep.nearRemainder` is the first remainder `r₁`, set to zero at the bonds which do not
  begin within `2a_n` of `Z(σ)`.

## Main statements

* `TwoRunStep.nearRemainder_apply_of_dist_le`, `TwoRunStep.nearRemainder_apply_eq_zero`: its values.
* `TwoRunStep.rowsA_retainedTripleSetRemainder_nearRemainder`: on the selected rows the remainder
  identity holds with `r₁` replaced by `nearRemainder`.
* `TwoRunStep.exists_contDiffAt_nearRemainder`: this map is of class `C²` at `0`, with zero
  derivative there.
* `TwoRunStep.exists_rowsA_quadratic_eq`: the polarised second-order identity.

## Implementation notes

The curvature of `U^B` is bounded in `Y` only, so `r₁` need not be differentiable at `0` as a map
into all forms of run A.  The cut-off is applied to the values of `r₁`, and not to its argument.
The average of a selected row does not see it.

## References

* Supplement `prop:two-run-parameter-fields`, `eq:parameter-residual`, `lem:moved-average`(ii),
  `eq:two-run-linearising`.
* Core `lem:constraint-remainder`, `def:constraint-field`.
-/

public section

open scoped Matrix.Norms.L2Operator Topology

noncomputable section

/-- The second derivative at `0` of `x ↦ f (L x + r x) + q (r x)`, when `f` and `r` have no linear
part at `0` and `r 0 = 0`. -/
private theorem fderiv_fderiv_comp_add_add_apply {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G] {f : F → G} {r : E → F} (L : E →L[𝕜] F)
    (q : F →L[𝕜] G) (hf : ContDiffAt 𝕜 2 f 0) (hf' : fderiv 𝕜 f 0 = 0) (hr : ContDiffAt 𝕜 2 r 0)
    (hr₀ : r 0 = 0) (hr' : fderiv 𝕜 r 0 = 0) (u v : E) :
    fderiv 𝕜 (fderiv 𝕜 fun x ↦ f (L x + r x) + q (r x)) 0 u v =
      fderiv 𝕜 (fderiv 𝕜 f) 0 (L u) (L v) + q (fderiv 𝕜 (fderiv 𝕜 r) 0 u v) := by
  have hg : ContDiffAt 𝕜 2 (fun x ↦ L x + r x) 0 := L.contDiff.contDiffAt.add hr
  have hg₀ : L 0 + r 0 = 0 := by rw [map_zero, hr₀, add_zero]
  have hg' : fderiv 𝕜 (fun x ↦ L x + r x) 0 = L := by
    rw [fderiv_fun_add L.differentiableAt (hr.differentiableAt (by simp)), L.fderiv, hr', add_zero]
  have hfg : ContDiffAt 𝕜 2 f (L 0 + r 0) := hg₀.symm ▸ hf
  have h := fderiv_fderiv_comp_apply (g := fun x ↦ L x + r x) hfg hg u v
  rw [hg', hg₀, hf', zero_apply, add_zero] at h
  rw [fderiv_fderiv_add (f := fun x ↦ f (L x + r x)) (g := fun x ↦ q (r x)) (hfg.comp 0 hg)
    (q.contDiff.contDiffAt.comp 0 hr), add_apply, add_apply, q.fderiv_fderiv_comp_left_apply hr]
  exact congrArg (· + _) h

namespace CoreLean

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages WalkLocal WalkFamilies
  PairConcrete
open BlockFormDirichlet.LayerBump (qseq_rowIndex rowIndex_mem)

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "lg" => fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ ↦ LogM (W : Matrix (Fin N) (Fin N) ℂ)

omit [NeZero N] in
/-- The remainder at a row has no linear part at zero (Core `lem:constraint-remainder`). -/
theorem WalkLocal.RetainedTripleSetRemainderRowBounds.fderiv_zero {S : SeqDom}
    {U : Config N (SequenceAverages.N0 S)} {c : LBond S} {ε C₂ C₃ C_Q C_K : ℝ}
    (h : RetainedTripleSetRemainderRowBounds U c ε C₂ C₃ C_Q C_K) (hε : 0 ≤ ε) :
    fderiv ℂ (constraintRemainderRow U c) 0 = 0 := by
  ext1 B
  refine norm_le_zero_iff.1 ((h.derivative 0 B 0 ‖B‖ le_rfl hε (norm_nonneg _) (fun _ _ ↦ ?_)
    fun b _ ↦ (norm_le_pi_norm (B b.2) b.1).trans (norm_le_pi_norm B b.2)).trans_eq (mul_zero _))
  simp

namespace WilsonLoop.TwoRunStep

variable {G : GaugeGroup N} {hG : G.LieInput} {ν : TwoRunNumbers}

section Near

variable (T : TwoRunStep hG ν) (Yc : Set (Tor (ellT T.A.L T.A.mT)))
  (σ : Finset (Tor (ellT T.A.L T.A.mT)))

/-- The first remainder `r₁(Z)` of Supplement `eq:moved-average-field`, set to zero at the bonds of
run A which do not begin within `2a_n` of `Z(σ)`. -/
def nearRemainder (Z : Form1 N (SequenceAverages.N0 T.shift.fine)) :
    Form1 N (SequenceAverages.N0 T.A) :=
  Form1.cutOff (fun _ x ↦ ∃ z ∈ T.zA Yc σ, dist (T.A.ef x) z ≤ 2 * T.spacing)
    (firstRemainder (h := hS T.A) (m := T.A.mT) (k := T.A.k) T.quadB.U (a0 T.shift.fine) Z)

variable {T Yc σ} in
/-- At the bonds which begin within `2a_n` of `Z(σ)` the cut-off remainder is `r₁`. -/
theorem nearRemainder_apply_of_dist_le {x : Site (SequenceAverages.N0 T.A)}
    (h : ∃ z ∈ T.zA Yc σ, dist (T.A.ef x) z ≤ 2 * T.spacing)
    (Z : Form1 N (SequenceAverages.N0 T.shift.fine)) (μ : Fin 4) :
    T.nearRemainder Yc σ Z μ x = firstRemainder (h := hS T.A) (m := T.A.mT) (k := T.A.k)
      T.quadB.U (a0 T.shift.fine) Z μ x :=
  Form1.cutOff_apply_of_mem h

variable {T Yc σ} in
/-- At the bonds which do not begin within `2a_n` of `Z(σ)` the cut-off remainder vanishes. -/
theorem nearRemainder_apply_eq_zero {x : Site (SequenceAverages.N0 T.A)}
    (h : ¬∃ z ∈ T.zA Yc σ, dist (T.A.ef x) z ≤ 2 * T.spacing)
    (Z : Form1 N (SequenceAverages.N0 T.shift.fine)) (μ : Fin 4) :
    T.nearRemainder Yc σ Z μ x = 0 :=
  Form1.cutOff_apply_of_notMem h

@[simp] theorem nearRemainder_zero : T.nearRemainder (N := N) Yc σ 0 = 0 := by
  funext μ x
  by_cases h : ∃ z ∈ T.zA Yc σ, dist (T.A.ef x) z ≤ 2 * T.spacing
  · exact (nearRemainder_apply_of_dist_le h 0 μ).trans
      (congrFun (congrFun (firstRemainder_zero _ _) μ) x)
  · exact nearRemainder_apply_eq_zero h 0 μ

/-- The average of a row of `Z(σ)` reads bonds which begin within `2a_n` of its beginning
(Core `eq:average-kernels`). -/
theorem dist_le_of_mem_layerAverageSupport (b : LBond T.A)
    {e : Site (SequenceAverages.N0 T.A) × Fin 4}
    (he : e ∈ layerAverageSupport T.A b) : dist (T.A.ef e.1) b.1.2.1 ≤ 2 * T.spacing :=
  T.isFullA.dist_le_of_mem_layerAverageSupport b he

variable {T Yc σ}

/-- On the support of the average of a row of `Z(σ)` the cut-off does nothing. -/
theorem nearRemainder_apply_of_mem_support {b : LBond T.A} (hb : b.1.2.1 ∈ T.zA Yc σ)
    {e : Site (SequenceAverages.N0 T.A) × Fin 4} (he : e ∈ layerAverageSupport T.A b)
    (Z : Form1 N (SequenceAverages.N0 T.shift.fine)) :
    T.nearRemainder Yc σ Z e.2 e.1 = firstRemainder (h := hS T.A) (m := T.A.mT) (k := T.A.k)
      T.quadB.U (a0 T.shift.fine) Z e.2 e.1 :=
  nearRemainder_apply_of_dist_le ⟨_, hb, T.dist_le_of_mem_layerAverageSupport b he⟩ Z e.2

/-- **The remainder identity on the selected rows with the cut-off remainder** (Supplement
`lem:moved-average`(ii)).  The locality of the remainder of run A at its rows is assumed here
(expected from Core `lem:constraint-remainder`). -/
theorem rowsA_retainedTripleSetRemainder_nearRemainder {s : Tor (ellT T.A.L T.A.mT) → ℂ}
    (hs : T.IsParameter Yc σ s) {ε C₂ C₃ C_Q C_K : ℝ}
    (c : retainedTripleSetRows (S := T.A) (T.zA Yc σ))
    (hb : RetainedTripleSetRemainderRowBounds T.quadA.U c.val ε C₂ C₃ C_Q C_K)
    (Z : Form1 N (SequenceAverages.N0 T.shift.fine)) :
    retainedTripleSetRemainder (S := T.shift.fine) (T.zB Yc σ) T.quadB.U Z
        ⟨T.shift.layerBond T.E_eq c.val, zA_subset_zB hs c.property⟩ =
      constraintRemainderRow T.quadA.U c.val
          (T.shift.fieldMap T.quadB.U Z + T.nearRemainder Yc σ Z) +
        Qseq T.A (fun _ ↦ True) lg T.quadA.U (T.nearRemainder Yc σ Z) c.val := by
  have ha : ((a0 T.shift.fine : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (a0_pos _).ne'
  have h := congrFun (T.rowsA_retainedTripleSetRemainder Yc σ s Z hs) c
  rw [T.rowsA_apply Yc σ s hs] at h
  have hn := fun l (hl : l < T.A.k) ↦ RetainedInteriorAveragesStep.level_size T.A hl
  refine h.trans (congrArg₂ (· + ·) (hb.local_value _ _ fun e he ↦ ?_) ?_)
  · exact (congrFun (congrFun (firstMovedField_eq _ _ _ ha) e.2) e.1).trans
      (congrArg (_ + ·) (nearRemainder_apply_of_mem_support c.property he Z).symm)
  · rw [rowsOf, qseq_rowIndex, qseq_rowIndex]
    exact SFBounds.Qat_congrB_active T.A hn _ _ _ (rowIndex_mem T.A c.val) fun e he ↦
      (nearRemainder_apply_of_mem_support c.property he Z).symm

end Near

variable (hG ν) in
/-- **The cut-off remainder has no linear part** (Supplement `lem:moved-average`(iii)): for `α ≤ c`
it is of class `C²` at `0`, and its derivative there vanishes. -/
theorem exists_contDiffAt_nearRemainder (hGc : IsClosed G.mats) :
    ∃ c > 0, ∀ (T : TwoRunStep hG ν), T.α ≤ c →
      ∀ (Yc : Set (Tor (ellT T.A.L T.A.mT))) (σ : Finset (Tor (ellT T.A.L T.A.mT)))
        (s : Tor (ellT T.A.L T.A.mT) → ℂ), T.IsParameter Yc σ s →
      ContDiffAt ℂ 2 (T.nearRemainder (N := N) Yc σ) 0 ∧
        fderiv ℂ (T.nearRemainder (N := N) Yc σ) 0 = 0 := by
  obtain ⟨r, hr, C, hC, H⟩ := exists_movedAverageAt_of_landauValueNorm_le hG ν hGc
  refine ⟨averageThreshold G hGc ν.L, averageThreshold_pos G hGc ν.L, fun T hT Yc σ s hs ↦ ?_⟩
  have hP : T.HasSmallPlaquettes hGc := T.hasSmallPlaquettes_of_α_le hT
  have h₀ : landauValueNorm (S := T.shift.fine) (fun _ ↦ 1) (-1)
      (0 : Form1 N (SequenceAverages.N0 T.shift.fine)) = 0 :=
    le_antisymm (landauValueNorm_le _ _ _ fun i x ↦ by simp)
      (landauValueNorm_nonneg _ (fun _ ↦ zero_le_one) _ _)
  have hnear : ∀ᶠ X in 𝓝 (0 : Form1 N (SequenceAverages.N0 T.shift.fine)),
      landauValueNorm (S := T.shift.fine) (fun _ ↦ 1) (-1) X ≤ r :=
    ((continuous_landauValueNorm _ _).continuousAt.eventually_lt continuousAt_const
      (h₀.trans_lt hr)).mono fun _ h ↦ h.le
  -- Each value is constant off the cut-off, and on it `r₁` is holomorphic near `0`.
  have key (μ : Fin 4) (x : Site (SequenceAverages.N0 T.A)) :
      ContDiffAt ℂ 2 (fun Z ↦ T.nearRemainder (N := N) Yc σ Z μ x) 0 ∧
        fderiv ℂ (fun Z ↦ T.nearRemainder (N := N) Yc σ Z μ x) 0 = 0 := by
    by_cases hx : ∃ z ∈ T.zA Yc σ, dist (T.A.ef x) z ≤ 2 * T.spacing
    · simp only [nearRemainder_apply_of_dist_le hx]
      obtain ⟨p, hp, hd⟩ := hx
      obtain ⟨y, rfl⟩ := Site.cast_surjective (nn_succ_succ (hS T.A) T.A.mT T.A.k 0) x
      have hbox := hs.boxR_subset_of_dist_zB (zA_subset_zB hs hp)
        (hd.trans (by linarith [T.spacing_pos])) μ
      refine ⟨(Complex.analyticAt_iff_eventually_differentiableAt_of_finiteDimensional.2
        (hnear.mono fun X hX ↦ (H T hP X hX μ y hbox).diff)).contDiffAt, ?_⟩
      ext1 Z
      have h := ((H T hP 0 (h₀.trans_le hr.le) μ y hbox).deriv_le Z).trans_eq
        (mul_eq_zero_of_left (mul_eq_zero_of_right _ (mul_eq_zero_of_right _ norm_zero)) _)
      exact norm_le_zero_iff.1 (nonpos_of_mul_nonpos_right h T.spacing_pos)
    · simp only [nearRemainder_apply_eq_zero hx]
      exact ⟨contDiffAt_const, fderiv_const_apply _⟩
  have hd : ContDiffAt ℂ 2 (T.nearRemainder (N := N) Yc σ) 0 :=
    contDiffAt_pi.2 fun μ ↦ contDiffAt_pi.2 fun x ↦ (key μ x).1
  refine ⟨hd, ?_⟩
  have hd' := (hd.differentiableAt (by simp)).hasFDerivAt
  ext1 Z
  funext μ x
  have h := (hasFDerivAt_pi'.1 (hasFDerivAt_pi'.1 hd' μ) x).fderiv
  rw [(key μ x).2] at h
  exact (DFunLike.congr_fun h Z).symm

variable (hG) in
/-- **The quadratic part of the constraint of run B on the selected rows** (Supplement
`lem:moved-average`(ii), polarised, as used for `eq:parameter-residual`): for `α ≤ c`, at the rows
of run A in `Z(σ)`, `𝖢^{(2)B}(X, W) = 𝖢^{(2)A}(Q₁X, Q₁W) + Qᴬr₁^{(2)}(X, W)`.  Here `r₁^{(2)}` is
half the second differential at `0` of `nearRemainder`, the remainder `r₁` cut off to the bonds
which begin within `2a_n` of `Z(σ)`.  The forms `X` and `W` are arbitrary.  The bounds of the rows
of the two constraint remainders are assumed here through `ν.IsLinearising hG` (expected from Core
`lem:constraint-remainder`). -/
theorem exists_rowsA_quadratic_eq (hGc : IsClosed G.mats) (hν : ν.IsLinearising hG) :
    ∃ c > 0, ∀ (T : TwoRunStep hG ν), T.α ≤ c →
      ∀ (Yc : Set (Tor (ellT T.A.L T.A.mT))) (σ : Finset (Tor (ellT T.A.L T.A.mT)))
        (s : Tor (ellT T.A.L T.A.mT) → ℂ), T.IsParameter Yc σ s →
      ∀ X W : Form1 N (SequenceAverages.N0 T.shift.fine),
        T.rowsA Yc σ (retainedTripleSetQuadratic (S := T.shift.fine) (T.zB Yc σ)
          T.quadB.U X W) =
        retainedTripleSetQuadratic (S := T.A) (T.zA Yc σ) T.quadA.U
          (T.shift.fieldMap T.quadB.U X) (T.shift.fieldMap T.quadB.U W) +
        rowsOf (T.zA Yc σ) (Qseq T.A (fun _ ↦ True)
          (fun V ↦ LogM (V : Matrix (Fin N) (Fin N) ℂ)) T.quadA.U
          ((2 : ℂ)⁻¹ • fderiv ℂ (fderiv ℂ (T.nearRemainder Yc σ)) 0 X W)) := by
  obtain ⟨B⟩ := hν.exists_rowBounds
  have hε := B.ε_pos
  obtain ⟨c, hc, H⟩ := exists_contDiffAt_nearRemainder hG ν hGc
  refine ⟨c, hc, fun T hT Yc σ s hs X W ↦ ?_⟩
  obtain ⟨hr, hr'⟩ := H T hT Yc σ s hs
  have hA := (B.linearising.rowBounds B.rows T.numA T.termsA.three_le hs.isDefinedAtA).1
  have hB := (B.linearising.rowBounds B.rows T.numB T.termsB.three_le hs.isDefinedAtB).1
  funext b
  let b' : retainedTripleSetRows (S := T.shift.fine) (T.zB Yc σ) :=
    ⟨T.shift.layerBond T.E_eq b.val, zA_subset_zB hs b.property⟩
  let L := LinearMap.toContinuousLinearMap (T.shift.fieldMap T.quadB.U)
  let q : Form1 N (SequenceAverages.N0 T.A) →L[ℂ] Mat :=
    LinearMap.toContinuousLinearMap (LinearMap.proj b.val ∘ₗ Qseq T.A (fun _ ↦ True) lg T.quadA.U)
  have hf : ContDiffAt ℂ 2 (constraintRemainderRow T.quadA.U b.val) 0 :=
    ((hA b).analytic 0 0 le_rfl hε.le fun _ _ ↦ by simp).contDiffAt
  -- Differentiate the identity of the remainders at the row twice.
  have h := fderiv_fderiv_comp_add_add_apply L q hf ((hA b).fderiv_zero hε.le) hr
    (T.nearRemainder_zero Yc σ) hr' X W
  have hfun : (fun Z ↦ constraintRemainderRow T.quadA.U b.val (L Z + T.nearRemainder Yc σ Z) +
      q (T.nearRemainder Yc σ Z)) = constraintRemainderRow T.quadB.U b'.val :=
    funext fun Z ↦ (rowsA_retainedTripleSetRemainder_nearRemainder hs b (hA b) Z).symm
  rw [hfun, constraintRemainderRow_second _ _ (hB b').analytic_zero,
    constraintRemainderRow_second _ _ (hA b).analytic_zero] at h
  have h₂ := congrArg ((2 : ℂ)⁻¹ • ·) h
  dsimp only at h₂
  rw [smul_add, inv_smul_smul₀ two_ne_zero, inv_smul_smul₀ two_ne_zero, ← q.map_smul] at h₂
  rw [T.rowsA_apply Yc σ s hs]
  exact h₂

end WilsonLoop.TwoRunStep

end CoreLean
