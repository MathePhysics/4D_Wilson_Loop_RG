module

public import CoreLean.WilsonLoop.Core.OneRunScalar
public import CoreLean.WilsonLoop.Core.ScalarGalerkin
public import CoreLean.WilsonLoop.Core.TwoRunDataGeometry
import CoreLean.GridRDtrans
import CoreLean.SBW3
import CoreLean.SFBlockEntries
import CoreLean.WalkGRemainder
import CoreLean.WilsonLoop.Core.SmallOnTransports

/-!
# Data kernels for a local shift

## Main definitions

* `HasDataKernelBounds` compares the two data inverses before summation.
* `dataGreen`, `dataError`, `dataInverse`, `dataDelta` and `dataMixed` are the numerical
  majorants on the common torus.

## Main statements

* `data_kernelBounds` verifies the numerical bounds for these kernels.
* `norm_blockSiteOp_single_le` bounds every entry of run B's compressed block operator,
  in particular its block from shared to extra data.
* `exists_dataKernelInputs` supplies this estimate with the two one-run bounds and
  unitary transports on local cubes.

## Implementation notes

Split the intermediate scalar field into the retained blocks of the Dirichlet domain.
The input and output projections each cost at most `√N` in operator norm. We absorb one
factor into each propagator bound.

## References

Supplement `prop:data-operators`(ii), (iii), `eq:delta-k-core`, `eq:data-identity-core`.
-/

@[expose] public section

noncomputable section

open scoped Matrix.Norms.L2Operator

namespace CoreLean

open Lattices SequenceAverages SequenceOperators MultiscaleAverages SFBounds
  SmallFieldBlocks WalkLocal WilsonLoop Real

variable {S : SeqDom} {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "logM" => fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ ↦ LogM (W : Mat)
local notation "Fine[" A "]" => Site (SequenceAverages.N0 A)
local notation "X" => Tor (ellT S.L S.mT)

namespace WilsonLoop

variable {hG : G.LieInput} {V : Config N (SequenceAverages.N0 S)} {D : Set Fine[S]}

omit [NeZero N] in
/-- Split a supported scalar field into the retained blocks in Supplement
`prop:data-operators`(iii). Each omitted block is a singleton outside the wide domain. -/
theorem norm_le_dataSites_sum (hD : WideDom S D) {f : Form0 N (SequenceAverages.N0 S)}
    (hf : Function.support f ⊆ D) (T : Form0 N (SequenceAverages.N0 S) →ₗ[ℂ] Mat)
    (k : X → ℝ) (h : ∀ u ∈ BD S D, ‖T (onBlk S u f)‖ ≤ k (S.ef u)) :
    ‖T f‖ ≤ ∑ u ∈ dataSites S D, k u := by
  have hsum : ∑ u ∈ BD S D, onBlk S u f = f := by
    refine (Finset.sum_subset (BD_sub S D) ?_).trans (sum_onBlk S f)
    intro u hu hnot
    have hp := WalkFamilies.point_of_not_blk_subset hD hu
      (fun h ↦ hnot ((mem_BD S).mpr ⟨hu, h⟩))
    funext x
    by_cases hx : x ∈ Blk S.toDomSeq (S.toDomSeq.sc u) u
    · rw [onBlk, ite_eq_left hx, hp.2 x hx]
      exact Function.notMem_support.mp fun h ↦ hp.1 (hf h)
    · exact ite_eq_right hx
  rw [← hsum, map_sum, dataSites, Finset.sum_image (fun _ _ _ _ he ↦ GridMaps.ef_inj he)]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum h)

/-- A transposed block average of a single datum is supported on the block of that datum
(Supplement `prop:data-operators`(iii)). -/
theorem support_Qsd_single_subset (z : Fine[S]) (Z : Mat) :
    Function.support (Qsd S V (Pi.single z Z)) ⊆ ↑(Blk S.toDomSeq (S.toDomSeq.sc z) z) := by
  refine Function.support_subset_iff'.mpr fun x hx ↦ ?_
  have hz : bc S.toDomSeq x ≠ z := by
    rintro rfl
    exact hx (mem_blk_bc S x)
  rw [GridMaps.Qsd_apply, Pi.single_eq_of_ne hz, Ad, mul_zero, zero_mul]

/-- A transposed block average of a single datum has norm at most that of the datum, for
unitary transports to its block (Supplement `prop:data-operators`(iii)). -/
theorem norm_Qsd_single_le {z : Fine[S]}
    (hW : ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc z) z,
      (Wf S V z x : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ) (Z : Mat) (x : Fine[S]) :
    ‖Qsd S V (Pi.single z Z) x‖ ≤ ‖Z‖ := by
  by_cases hx : x ∈ Blk S.toDomSeq (S.toDomSeq.sc z) z
  · rw [GridMaps.Qsd_apply, ← SupportCont.opNorm_Ad_unitary (hW x hx)]
    by_cases hz : bc S.toDomSeq x = z
    · rw [hz, Pi.single_eq_same, ← Ad_mul, mul_inv_cancel, Ad_one]
    · simp [Pi.single_eq_of_ne hz, Ad]
  · rw [Function.notMem_support.mp (mt (@support_Qsd_single_subset _ _ _ V z Z x) hx), norm_zero]
    exact norm_nonneg _

/-- Support and norm of a transposed block average of a single datum (Supplement
`prop:data-operators`(iii)). -/
@[deprecated "use `support_Qsd_single_subset` and `norm_Qsd_single_le`" (since := "2027-01-02")]
theorem Qsd_single_bound {z : Fine[S]}
    (hW : ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc z) z,
      (Wf S V z x : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ) (Z : Mat) :
    Function.support (Qsd S V (Pi.single z Z)) ⊆ ↑(Blk S.toDomSeq (S.toDomSeq.sc z) z) ∧
      ∀ x, ‖Qsd S V (Pi.single z Z) x‖ ≤ ‖Z‖ :=
  ⟨support_Qsd_single_subset z Z, norm_Qsd_single_le hW Z⟩

/-- The data projection in Supplement `prop:data-operators` acts on a retained
point input by projecting that datum onto the complexified Lie algebra. -/
theorem blockSiteCorner_single {z : Fine[S]} (hz : z ∈ BD S D) (Z : Mat) :
    blockSiteCorner hG S D (Pi.single z Z) = Pi.single z (piProj hG Z) := by
  funext x
  rw [blockSiteCorner_apply]
  by_cases he : x = z
  · subst x
    rw [ite_eq_left hz, Pi.single_eq_same, Pi.single_eq_same]
  · simp [Pi.single_eq_of_ne he, WalkFamilies.piProj_zero]

end WilsonLoop

namespace Lattices.SeqDom.IsLocalShift

variable (s : S.IsLocalShift)

/-- The two majorised products in Supplement `eq:data-identity-core`, with the constraints
of `prop:data-operators`(iii) on every factor. The endpoints are retained data of run A. -/
def HasDataKernelBounds (hG : G.LieInput) (U : Config N (SequenceAverages.N0 s.fine))
    (D : Set (Site (SequenceAverages.N0 s.fine))) (δ β B₀ F : ℝ) : Prop :=
  ∀ y ∈ BD S s.dir, ∀ z ∈ BD S s.dir,
    ∃ H E T Δ K C P : Tor (ellT S.L S.mT) → Tor (ellT S.L S.mT) → ℝ,
      DataShell.KernelBounds S.toContSeq.dd (S.dataIndex s.E) (S.dataScaleSq s.E) S.L δ β B₀ N F
        (dataSites S s.dir) (dataSites s.fine D) (dataSites s.fine D \ dataSites S s.dir)
        (S.ef y) (S.ef z) H E T Δ K C P ∧
      ∀ u v, s.fine.ef u = S.ef y → s.fine.ef v = S.ef z → ∀ Z : Mat,
        ‖blockSiteInverse hG s.fine D U (Pi.single v Z) u -
          blockSiteInverse hG S s.dir (firstAverage (fun _ ↦ True) logM U) (Pi.single z Z) y‖ ≤
        ((∑ x ∈ dataSites S s.dir, ∑ t ∈ dataSites S s.dir,
            C (S.ef y) x * Δ x t * P t (S.ef z)) +
          ∑ w ∈ dataSites s.fine D \ dataSites S s.dir, ∑ t ∈ dataSites S s.dir,
            C (S.ef y) w * K w t * P t (S.ef z)) * ‖Z‖

/-- One scalar propagator in Supplement `prop:data-operators`, in run A's distance. -/
def dataGreen (δ B₀ : ℝ) (x w : X) : ℝ :=
  B₀ * S.dataScaleSq s.E x * exp (-(δ * S.toContSeq.dd x w))

/-- The inverse kernel of one run in Supplement `prop:data-operators`, with the input
block measure included. -/
def dataInverse (δ B₀ : ℝ) (x w : X) : ℝ :=
  B₀ / S.dataScaleSq s.E x ^ 2 * exp (-(δ * S.toContSeq.dd x w))

/-- The bound in Supplement `eq:scalar-galerkin-bound` at shared output data. -/
def dataError (δ β F : ℝ) (x w : X) : ℝ :=
  F * (S.L : ℝ) ^ (-β * S.dataIndex s.E x) * S.dataScaleSq s.E x *
    exp (-(δ / 3 * S.toContSeq.dd x w))

/-- Majorant of `K₂₁` in Supplement `eq:data-identity-core`, before summation. -/
def dataMixed (b : Finset X) (δ B₀ : ℝ) (w z : X) : ℝ :=
  ∑ u ∈ b, s.dataGreen δ B₀ w u * s.dataGreen δ B₀ u z

/-- The three majorants in Supplement `eq:delta-k-core`. The transpose term carries
the ratio of the two data measures. -/
def dataDelta (b : Finset X) (N : ℕ) (δ β B₀ F : ℝ) (x z : X) : ℝ :=
  (∑ w ∈ b, s.dataError δ β F x w * s.dataGreen δ B₀ w z) +
    N * (S.dataScaleSq s.E z / S.dataScaleSq s.E x) ^ 2 *
      (∑ w ∈ b, s.dataError δ β F z w * s.dataGreen δ B₀ w x) +
    ∑ w ∈ b, s.dataError δ β F x w * (2 * s.dataGreen δ B₀ w z)

variable {s} {δ β B₀ F r C : ℝ}

/-- Numerical constraints of Supplement `prop:data-operators`(iii). All seven
majorants attain their upper bounds. -/
theorem data_kernelBounds (s : S.IsLocalShift) (N : ℕ) (a b e : Finset X) (y z : X)
    (δ β : ℝ) (hB : 0 ≤ B₀) (hF : 0 ≤ F) :
    DataShell.KernelBounds S.toContSeq.dd (S.dataIndex s.E) (S.dataScaleSq s.E) S.L δ β B₀ N F
      a b e y z (s.dataGreen δ B₀) (s.dataError δ β F) (fun w t ↦ 2 * s.dataGreen δ B₀ w t)
      (s.dataDelta b N δ β B₀ F) (s.dataMixed b δ B₀)
      (s.dataInverse δ B₀) (s.dataInverse δ B₀) := by
  have g (x w) : 0 ≤ s.dataGreen δ B₀ x w := by
    unfold dataGreen SeqDom.dataScaleSq
    positivity
  have f (x w) : 0 ≤ s.dataError δ β F x w := by
    unfold dataError SeqDom.dataScaleSq
    positivity
  have c (x w) : 0 ≤ s.dataInverse δ B₀ x w := by
    unfold dataInverse
    positivity
  constructor
  · exact fun x w ↦ ⟨g x w, le_rfl⟩
  · exact fun x _ w _ ↦ ⟨f x w, le_rfl⟩
  · intro w _ x _
    exact ⟨mul_nonneg zero_le_two (g w x), le_of_eq (by unfold dataGreen; ring)⟩
  · intro x _ z _
    refine ⟨?_, le_rfl⟩
    unfold dataDelta
    exact add_nonneg (add_nonneg
      (Finset.sum_nonneg fun w _ ↦ mul_nonneg (f x w) (g w z))
      (mul_nonneg (by positivity)
        (Finset.sum_nonneg fun w _ ↦ mul_nonneg (f z w) (g w x))))
      (Finset.sum_nonneg fun w _ ↦ mul_nonneg (f x w) (mul_nonneg zero_le_two (g w z)))
  · exact fun w _ z _ ↦
      ⟨Finset.sum_nonneg (fun u _ ↦ mul_nonneg (g w u) (g u z)), le_rfl⟩
  · exact fun w ↦ ⟨c y w, le_rfl⟩
  · exact fun u _ ↦ ⟨c u z, le_rfl⟩

private theorem exp_fine_le (hδ : 0 ≤ δ) (hr : δ ≤ r)
    {y z : Fine[s.fine]} (hy : y ∈ detB s.fine.toDomSeq) (hz : z ∈ detB s.fine.toDomSeq) :
    exp (-(r * s.fine.dF y z)) ≤ exp (-(δ * S.toContSeq.dd (s.fine.ef y) (s.fine.ef z))) := by
  exact exp_le_exp.mpr (neg_le_neg
    ((mul_le_mul_of_nonneg_left (s.formDist_le ⟨y, hy⟩ ⟨z, hz⟩) hδ).trans
      (mul_le_mul_of_nonneg_right hr (s.fine.dF_nonneg _ _))))

/-- In Supplement `prop:data-operators`, the data spacing agrees with that of run A
on the shared domain. -/
theorem dataScaleSq_coarse {y : Fine[S]} (hy : y ∈ s.dir) :
    S.dataScaleSq s.E (S.ef y) = sp S.L S.k (S.toDomSeq.sc y) ^ 2 := by
  rw [SeqDom.dataScaleSq, S.dataIndex_of_mem s.E hy, S.scale_ef, Int.cast_natCast,
    Real.rpow_natCast]
  simp only [sp, pow_zero, one_mul]

/-- The spacing of run B in Supplement `prop:data-operators`, including shell `-1`. -/
theorem dataScaleSq_fine {w : Fine[s.fine]} (hw : w ∈ detB s.fine.toDomSeq) :
    S.dataScaleSq s.E (s.fine.ef w) = sp s.fine.L s.fine.k (s.fine.toDomSeq.sc w) ^ 2 := by
  have hL : (S.L : ℝ) ≠ 0 := by exact_mod_cast S.Lpos.ne'
  rw [SeqDom.dataScaleSq, ← s.formShell_eq ⟨w, hw⟩, formShell, Int.cast_sub, Int.cast_one,
    Int.cast_natCast, Real.rpow_sub_one hL, Real.rpow_natCast]
  change (_ * sp S.L S.k 0) ^ 2 = sp S.L (S.k + 1) (s.fine.toDomSeq.sc w) ^ 2
  rw [← S.sp_shift 0]
  simp only [sp, Nat.zero_add, pow_one, ← mul_assoc, div_mul_cancel₀ _ hL]

variable {hG : G.LieInput} {U : Config N (SequenceAverages.N0 s.fine)}
  {D : Set Fine[s.fine]}

/-- The scalar error majorant at a shared output datum, in the spacing of run A
(Supplement `eq:scalar-galerkin-bound`). -/
theorem dataError_coarse {y : Fine[S]} (hy : y ∈ s.dir) (w : X) :
    s.dataError δ β F (S.ef y) w =
      F * (S.L : ℝ) ^ (-β * S.toDomSeq.sc y) * sp S.L S.k (S.toDomSeq.sc y) ^ 2 *
        exp (-(δ / 3 * S.toContSeq.dd (S.ef y) w)) := by
  rw [dataError, dataScaleSq_coarse hy, S.dataIndex_of_mem s.E hy, S.scale_ef, Int.cast_natCast]

omit [NeZero N] in
/-- The scalar error of Supplement `eq:scalar-galerkin-bound` in torus coordinates,
with the estimate of part (i) as input. -/
theorem norm_scalarGalerkinError_le (h : s.HasScalarGalerkinBound hG U D β δ F)
    {y x : Fine[S]} (hy : y ∈ BD S s.dir) (hx : x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y)
    {w : Fine[s.fine]} (hw : w ∈ detB s.fine.toDomSeq)
    {g : Form0 N (SequenceAverages.N0 s.fine)} {M : ℝ}
    (hs : Function.support g ⊆ ↑(Blk s.fine.toDomSeq (s.fine.toDomSeq.sc w) w))
    (hM : 0 ≤ M) (hg : ∀ v ∈ Blk s.fine.toDomSeq (s.fine.toDomSeq.sc w) w, ‖g v‖ ≤ M) :
    ‖s.scalarGalerkinError hG U D g x‖ ≤ s.dataError δ β F (S.ef y) (s.fine.ef w) * M := by
  rw [dataError_coarse ((GridMaps.mem_BD_iff S s.dir y).mp hy).mem]
  exact h (y := ⟨y, hy⟩) (w := ⟨w, hw⟩) hx hs hM hg

private theorem inverse_coeff_le {x z : X} {a d : ℝ} (hC : 0 ≤ C) (hB : C ≤ B₀)
    (ha : S.dataScaleSq s.E x = a ^ 2) (hd : exp (-(r * d)) ≤ exp (-(δ * S.toContSeq.dd x z))) :
    C * a⁻¹ ^ 4 * exp (-(r * d)) ≤ s.dataInverse δ B₀ x z := by
  rw [dataInverse, ha, ← pow_mul, show 2 * 2 = (4 : ℕ) from rfl, div_eq_mul_inv, inv_pow]
  exact mul_le_mul (mul_le_mul_of_nonneg_right hB (by positivity)) hd (exp_pos _).le
    (mul_nonneg (hC.trans hB) (by positivity))

/-- The inverse column of run A in Supplement `eq:data-identity-core`. -/
theorem norm_blockSiteInverse_coarse_le {V : Config N (SequenceAverages.N0 S)}
    (h : HasScalarRunBounds S hG V s.dir r C) (hC : 0 ≤ C) (hB : C ≤ B₀) (hr : δ ≤ r)
    {y z : Fine[S]} (hy : y ∈ BD S s.dir) (hz : z ∈ detB S.toDomSeq) (Z : Mat) :
    ‖blockSiteInverse hG S s.dir V (Pi.single z Z) y‖ ≤
      s.dataInverse δ B₀ (S.ef y) (S.ef z) * ‖Z‖ := by
  have hy' := BD_sub S s.dir hy
  have hm : y ∈ s.dir := ((GridMaps.mem_BD_iff S s.dir y).mp hy).mem
  refine (h.data y hy' z hz Z).trans (mul_le_mul_of_nonneg_right
    (inverse_coeff_le hC hB (dataScaleSq_coarse hm) ?_) (norm_nonneg _))
  exact exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hr (S.dF_nonneg y z)))

/-- The inverse row of run B in Supplement `eq:data-identity-core`, in run A's distance. -/
theorem norm_blockSiteInverse_fine_le (h : HasScalarRunBounds s.fine hG U D r C)
    (hC : 0 ≤ C) (hB : C ≤ B₀) (hδ : 0 ≤ δ) (hr : δ ≤ r)
    {y z : Fine[s.fine]} (hy : y ∈ detB s.fine.toDomSeq) (hz : z ∈ detB s.fine.toDomSeq)
    (Z : Mat) :
    ‖blockSiteInverse hG s.fine D U (Pi.single z Z) y‖ ≤
      s.dataInverse δ B₀ (s.fine.ef y) (s.fine.ef z) * ‖Z‖ := by
  exact (h.data y hy z hz Z).trans (mul_le_mul_of_nonneg_right
    (inverse_coeff_le hC hB (dataScaleSq_fine hy) (exp_fine_le hδ hr hy hz)) (norm_nonneg _))

/-- The one-run value estimate in the distance of run A in Supplement
`prop:data-operators`. -/
theorem norm_Gp_fine_le (h : HasScalarRunBounds s.fine hG U D r C) (hC : 0 ≤ C)
    (hδ : 0 ≤ δ) (hr : δ ≤ r)
    {y z x : Fine[s.fine]} (hy : y ∈ detB s.fine.toDomSeq) (hz : z ∈ detB s.fine.toDomSeq)
    (hx : x ∈ Blk s.fine.toDomSeq (s.fine.toDomSeq.sc y) y)
    {f : Form0 N (SequenceAverages.N0 s.fine)} {M : ℝ} (hM : 0 ≤ M)
    (hs : Function.support f ⊆ ↑(Blk s.fine.toDomSeq (s.fine.toDomSeq.sc z) z))
    (hf : ∀ v, ‖f v‖ ≤ M) :
    ‖Gp s.fine hG (fun _ ↦ True) logM U 1 D f x‖ ≤
      s.dataGreen δ C (s.fine.ef y) (s.fine.ef z) * M := by
  rw [dataGreen, dataScaleSq_fine hy]
  exact (h.value z hz f M hM hs hf y hy x hx).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (exp_fine_le hδ hr hy hz) (by positivity)) hM)

/-- Supplement `prop:data-operators`(iii), the mixed block `K₂₁`. The estimate holds
for all pairs of retained blocks, before restricting the output to the extra shell
and the input to the shared data. -/
theorem norm_blockSiteOp_single_le (h : HasScalarRunBounds s.fine hG U D r C)
    (hD : WideDom s.fine D)
    (hW : ∀ y ∈ detB s.fine.toDomSeq, ∀ x, (Wf s.fine U y x : Mat) ∈
      Matrix.unitaryGroup (Fin N) ℂ)
    (hC : 0 ≤ C) (hδ : 0 ≤ δ) (hr : δ ≤ r)
    {w z : Fine[s.fine]} (hw : w ∈ BD s.fine D) (hz : z ∈ BD s.fine D) (Z : Mat) :
    ‖blockSiteOp hG s.fine D U (Pi.single z Z) w‖ ≤
      s.dataMixed (dataSites s.fine D) δ (√N * C) (s.fine.ef w) (s.fine.ef z) * ‖Z‖ := by
  let A := Gp s.fine hG (fun _ ↦ True) logM U 1 D
  let g := Qsd s.fine U (Pi.single z (piProj hG Z))
  let f := A g
  have hw' := BD_sub s.fine D hw
  have hz' := BD_sub s.fine D hz
  have hf : Function.support f ⊆ D := by
    intro x hx
    exact by_contra fun hn ↦ hx (GridMaps.Gp_supp s.fine hG _ _ U 1 D g hn)
  have hg : Function.support g ⊆ _ := support_Qsd_single_subset z (piProj hG Z)
  have hnorm (v) : ‖g v‖ ≤ _ := norm_Qsd_single_le (fun x _ ↦ hW z hz' x) (piProj hG Z) v
  -- The second propagator, followed by the data average and output projection.
  let T := (LinearMap.proj w) ∘ₗ blockSiteCorner hG s.fine D ∘ₗ Qd s.fine U ∘ₗ A
  change ‖T (A (Qsd s.fine U (blockSiteCorner hG s.fine D (Pi.single z Z))))‖ ≤ _
  rw [blockSiteCorner_single hz, dataMixed, Finset.sum_mul]
  refine norm_le_dataSites_sum hD hf T _ fun u hu ↦ ?_
  have hu' := BD_sub s.fine D hu
  let M := s.dataGreen δ C (s.fine.ef u) (s.fine.ef z) * (√N * ‖Z‖)
  have hM : 0 ≤ M := by
    unfold M dataGreen SeqDom.dataScaleSq
    positivity
  have hsupport : Function.support (onBlk s.fine u f) ⊆ ↑(Blk s.fine.toDomSeq
      (s.fine.toDomSeq.sc u) u) := by
    intro x hx
    exact by_contra fun hn ↦ hx (ite_eq_right hn)
  have hpiece (x) : ‖onBlk s.fine u f x‖ ≤ M := by
    unfold onBlk
    split
    · exact norm_Gp_fine_le h hC hδ hr hu' hz' ‹_› (by positivity) hg
        (fun v ↦ (hnorm v).trans (WalkGSeries.norm_piProj_le hG Z))
    · exact norm_zero.trans_le hM
  change ‖blockSiteCorner hG s.fine D (Qd s.fine U (A (onBlk s.fine u f))) w‖ ≤ _
  rw [blockSiteCorner_apply, ite_eq_left hw, GridMaps.Qd_apply, ite_eq_left hw']
  refine (WalkGSeries.norm_piProj_le hG _).trans ((mul_le_mul_of_nonneg_left
    (norm_avgW_le_of_unitary s.fine U _ hw' (fun x _ ↦ hW w hw' x)
      (fun _ hx ↦ norm_Gp_fine_le h hC hδ hr hw' hu' hx hM hsupport hpiece))
    (sqrt_nonneg _)).trans_eq ?_)
  unfold M dataGreen
  ring

end Lattices.SeqDom.IsLocalShift

namespace WilsonLoop

/-- Uniform one-run bounds, unitary block transports and the mixed block estimate on
the local cubes of Supplement `prop:data-operators`(ii), (iii). The constant for each
propagator in the mixed product is `√N * C`. -/
theorem exists_dataKernelInputs [CompactSpace G.carrier] (hG : G.LieInput) (L : ℕ)
    (hodd : Odd L) (hL : 28 ≤ L) :
    ∃ (m₀ : ℕ) (α r C : ℝ), 0 < α ∧ 0 < r ∧ 0 < C ∧
      ∀ δ ∈ Set.Ioc (0 : ℝ) (min 1 r),
        OnLocalCubes G L m₀ 2 0 α δ fun {A} _ t U D ↦
          HasScalarRunBounds A hG (firstAverage (fun _ ↦ True) logM U) t.dir r C ∧
          HasScalarRunBounds t.fine hG U D r C ∧ WideDom t.fine D ∧
          (∀ y ∈ detB A.toDomSeq, ∀ x,
            (Wf A (firstAverage (fun _ ↦ True) logM U) y x : Mat) ∈
              Matrix.unitaryGroup (Fin N) ℂ) ∧
          (∀ y ∈ detB t.fine.toDomSeq, ∀ x,
            (Wf t.fine U y x : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ) ∧
          ∀ w ∈ BD t.fine D, ∀ z ∈ BD t.fine D, ∀ Z : Mat,
            ‖blockSiteOp hG t.fine D U (Pi.single z Z) w‖ ≤
              t.dataMixed (dataSites t.fine D) δ (√N * C) (t.fine.ef w) (t.fine.ef z) * ‖Z‖ := by
  obtain ⟨m₀, a, r, C, ha, hr, hC, hruns⟩ := exists_hasScalarRunBounds hG L hodd hL
  obtain ⟨c, hc, hW⟩ := exists_Wf_mem_unitary_of_smallOn N ((L - 1) / 2) (by omega)
  let α := min a c
  have hα : 0 < α := lt_min ha hc
  have run {T : SeqDom} (hL' : T.L = L) (hm : max m₀ 2 ≤ T.mM)
      {Ω V} (hs : IsSmallNear T G V Ω α) :
      HasScalarRunBounds T hG V (T.ef ⁻¹' Ω) r C ∧
      ∀ y ∈ detB T.toDomSeq, ∀ x, (Wf T V y x : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ := by
    refine ⟨hruns T hL' (le_trans (le_max_left _ _) hm) _ _ (hs.mono (min_le_left _ _)), ?_⟩
    obtain ⟨j, Q, hq, hj, hQ⟩ := hs.small
    intro y hy
    refine hW T (by rw [← hL']; rfl) (hn_of_mM T (le_trans (le_max_right _ _) hm))
      G j Q V α hα.le (min_le_right _ _) hq y hy (hj y) ?_
    intro hp z hz
    have hmem := T.Ω_anti hp (detB_facts T hy).2.2.2.1
    exact hQ y (mem_nearD_of_mem (hs.wide.hwide y hmem).1) z
      (hz.trans (mul_le_mul_of_nonneg_left (T.sp_mono (hj y)) zero_le_two))
  refine ⟨max m₀ 2, α, r, C, hα, hr, hC, ?_⟩
  intro δ hδ S hSL s e m b hme heM j hj hj₀ c U hm he hd hT hw hl hsU hsV
  obtain ⟨⟨Ω, hD, hB⟩, _, hA⟩ := onLocalCubes_isSmallNear G L (by omega) α δ S hSL s e m b
    hme heM j hj hj₀ c U (Nat.zero_le _) he hd hT hw hl hsU hsV
  obtain ⟨ha', hWA⟩ := run (T := (cubeSpec S e m b hme heM j hj c).toSeqDom) hSL hm hA
  obtain ⟨hb', hWB⟩ := run (T := (s.cubeShift b hme heM hj c hj₀).fine) hSL hm hB
  rw [hD]
  exact ⟨ha', hb', hB.wide, hWA, hWB, fun _ hw _ hz Z ↦
    SeqDom.IsLocalShift.norm_blockSiteOp_single_le hb' hB.wide hWB hC.le hδ.1.le
      (hδ.2.trans (min_le_right _ _)) hw hz Z⟩

end WilsonLoop

end CoreLean
