module

public import CoreLean.WilsonLoop.Core.TwoRunDataDefect
import CoreLean.GridRDtrans
import CoreLean.WalkBlockDirichletSeries
import CoreLean.WilsonLoop.Core.DataOperatorTranspose

/-!
# Comparison of the data inverses of two runs

## Main statements

* `HasPairRunBounds.norm_blockSiteOp_sub_le` bounds the entries of `Δ_K` by `dataDelta`.
* `blockSiteInverse_extendData_sub` is the identity for the two data inverses.
* `HasPairRunBounds.hasDataKernelBounds` gives the kernel bounds of a local shift from the bounds
  of the two runs and the scalar Galerkin bound.
* `exists_hasDataKernelBounds` is this statement on the local cubes.

## Implementation notes

The two projections onto the complexified Lie algebra in an entry of `Δ_K` cost `√N` each. Each
term of `Δ_K` has one propagator of a single run beside the Galerkin error, and its constant
takes the factor `N`. The coefficient of the Galerkin bound does not change.

The data of run A are extended by zero to those of run B (`extendData`). In this form the
identity for the inverses needs no decomposition into blocks.

## References

Supplement `prop:data-operators`(ii), (iii), `eq:delta-k-core`, `eq:data-identity-core`.
-/

@[expose] public section

noncomputable section

open scoped Matrix.Norms.L2Operator

namespace CoreLean

open Lattices SequenceAverages SequenceOperators MultiscaleAverages SFBounds
  CriticalConcrete SmallFieldBlocks WalkLocal WilsonLoop Real

variable {S : SeqDom} {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "logM" => fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ ↦ LogM (W : Mat)
local notation "Fine[" A "]" => Site (SequenceAverages.N0 A)
local notation "X" => Tor (ellT S.L S.mT)

namespace WilsonLoop

variable {hG : G.LieInput} {V : Config N (SequenceAverages.N0 S)} {D : Set Fine[S]}

/-- A field fixed by the projection onto the retained data is the sum of its values there. -/
theorem sum_single_of_blockSiteCorner {f : Form0 N (SequenceAverages.N0 S)}
    (hf : blockSiteCorner hG S D f = f) : ∑ w ∈ BD S D, Pi.single w (f w) = f := by
  refine (Finset.sum_subset (Finset.subset_univ _) fun w _ hw ↦ ?_).trans
    (Finset.univ_sum_single f)
  rw [← hf, blockSiteCorner_apply, ite_eq_right hw, Pi.single_zero]

/-- The entries of an operator between the data maps, from its values on the transposed
averages of single data. The two projections cost `√N` each (Supplement
`prop:data-operators`(iii)). -/
theorem hasBlockKernelBound_compressedDataOp
    (hW : ∀ y ∈ detB S.toDomSeq, ∀ x, (Wf S V y x : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ)
    {H : Module.End ℂ (Form0 N (SequenceAverages.N0 S))} {k : Fine[S] → Fine[S] → ℝ}
    (hk : ∀ y z, 0 ≤ k y z)
    (h : ∀ y ∈ BD S D, ∀ z ∈ BD S D, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y, ∀ W : Mat,
      ‖H (Qsd S V (Pi.single z W)) x‖ ≤ k y z * ‖W‖) :
    HasBlockKernelBound singleton singleton (compressedDataOp hG D V H)
      (fun y z ↦ N * k y z) := by
  intro y' z y hy' f hf M hM hfM
  obtain rfl : y = y' := hy'
  beta_reduce
  have hkM : 0 ≤ N * k y z * M := by have := hk y z; positivity
  have hfz : f = Pi.single z (f z) := by
    funext x
    rcases eq_or_ne x z with rfl | hx
    · rw [Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hx]
      exact Function.notMem_support.mp (mt (@hf x) hx)
  rw [compressedDataOp_apply, blockSiteCorner_apply]
  split_ifs with hy
  swap
  · exact norm_zero.trans_le hkM
  by_cases hz : z ∈ BD S D
  swap
  · have h0 : blockSiteCorner hG S D f = 0 := by
      funext x
      rw [blockSiteCorner_apply]
      split_ifs with hx
      · rw [Function.notMem_support.mp (mt (@hf x) fun he : x = z ↦ hz (he ▸ hx)),
          WalkFamilies.piProj_zero]
        rfl
      · rfl
    rw [h0, map_zero, map_zero, map_zero, Pi.zero_apply, WalkFamilies.piProj_zero, norm_zero]
    exact hkM
  have hy' := BD_sub S D hy
  rw [hfz, blockSiteCorner_single hz, GridMaps.Qd_apply, ite_eq_left hy']
  refine (WalkGSeries.norm_piProj_le hG _).trans ((mul_le_mul_of_nonneg_left
    (norm_avgW_le_of_unitary S V _ hy' (fun x _ ↦ hW y hy' x) (h y hy z hz · · _))
    (sqrt_nonneg _)).trans ?_)
  calc
    √N * (k y z * ‖piProj hG (f z)‖) ≤ √N * (k y z * (√N * M)) := by
      have := hk y z
      have := (WalkGSeries.norm_piProj_le hG (f z)).trans
        (mul_le_mul_of_nonneg_left (hfM z rfl) (sqrt_nonneg _))
      gcongr
    _ = √N * √N * k y z * M := by ring
    _ = N * k y z * M := by rw [mul_self_sqrt (Nat.cast_nonneg _)]

end WilsonLoop

namespace Lattices.SeqDom.IsLocalShift

section Majorants

variable (s : S.IsLocalShift) {δ β B B' F : ℝ}

theorem dataGreen_nonneg (hB : 0 ≤ B) (x w : X) : 0 ≤ s.dataGreen δ B x w := by
  unfold dataGreen SeqDom.dataScaleSq
  positivity

theorem dataError_nonneg (hF : 0 ≤ F) (x w : X) : 0 ≤ s.dataError δ β F x w := by
  unfold dataError SeqDom.dataScaleSq
  positivity

theorem dataInverse_nonneg (hB : 0 ≤ B) (x w : X) : 0 ≤ s.dataInverse δ B x w := by
  unfold dataInverse
  positivity

/-- The propagator majorant is monotone in its constant. -/
theorem dataGreen_mono (h : B ≤ B') (x w : X) : s.dataGreen δ B x w ≤ s.dataGreen δ B' x w := by
  have : 0 ≤ S.dataScaleSq s.E x := by unfold SeqDom.dataScaleSq; positivity
  unfold dataGreen
  gcongr

/-- The majorant of the mixed block is monotone in its constant. -/
theorem dataMixed_mono (h₀ : 0 ≤ B) (h : B ≤ B') (b : Finset X) (x w : X) :
    s.dataMixed b δ B x w ≤ s.dataMixed b δ B' x w :=
  Finset.sum_le_sum fun _ _ ↦ mul_le_mul (s.dataGreen_mono h _ _) (s.dataGreen_mono h _ _)
    (s.dataGreen_nonneg h₀ _ _) (s.dataGreen_nonneg (h₀.trans h) _ _)

theorem dataGreen_mul (c : ℝ) (x w : X) : s.dataGreen δ (c * B) x w = c * s.dataGreen δ B x w := by
  unfold dataGreen
  ring

end Majorants

/-- The estimates of the two runs on a local shift and the geometry of their Dirichlet domains,
as used for Supplement `prop:data-operators`(ii), (iii). On the local cubes they follow from
`exists_dataKernelInputs` and `onLocalCubes_isSmallNear`. -/
structure HasPairRunBounds (s : S.IsLocalShift) (hG : G.LieInput)
    (U : Config N (SequenceAverages.N0 s.fine)) (D : Set Fine[s.fine]) (r C : ℝ) : Prop where
  /-- The estimates of run A at the averaged field. -/
  coarse : HasScalarRunBounds S hG (firstAverage (fun _ ↦ True) logM U) s.dir r C
  /-- The estimates of run B. -/
  fine : HasScalarRunBounds s.fine hG U D r C
  /-- The Dirichlet domain of run A is wide. -/
  wide_dir : WideDom S s.dir
  /-- The Dirichlet domain of run B is wide. -/
  wide : WideDom s.fine D
  /-- The transports of run A to its blocks are unitary. -/
  unitary_coarse : ∀ y ∈ detB S.toDomSeq, ∀ x,
    (Wf S (firstAverage (fun _ ↦ True) logM U) y x : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ
  /-- The transports of run B to its blocks are unitary. -/
  unitary_fine : ∀ y ∈ detB s.fine.toDomSeq, ∀ x,
    (Wf s.fine U y x : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ

section Defect

variable {s : S.IsLocalShift} {hG : G.LieInput} {U : Config N (SequenceAverages.N0 s.fine)}
  {D : Set Fine[s.fine]} {δ β F r C : ℝ}

local notation "V" => firstAverage (fun _ ↦ True) logM U
local notation "GA" => Gp S hG (fun _ ↦ True) logM V 1 s.dir
local notation "GB" => Gp s.fine hG (fun _ ↦ True) logM U 1 D
local notation "L" => s.cutLift U
local notation "E" => s.scalarGalerkinError hG U D
local notation "Et" => s.scalarGalerkinErrorT U hG D

/-- The value estimate of run A on its retained blocks (Supplement `prop:data-operators`). -/
theorem norm_Gp_coarse_le (h : HasScalarRunBounds S hG V s.dir r C) (hC : 0 ≤ C) (hr : δ ≤ r)
    {y z x : Fine[S]} (hy : y ∈ BD S s.dir) (hz : z ∈ detB S.toDomSeq)
    (hx : x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y)
    {f : Form0 N (SequenceAverages.N0 S)} {M : ℝ} (hM : 0 ≤ M)
    (hs : Function.support f ⊆ ↑(Blk S.toDomSeq (S.toDomSeq.sc z) z)) (hf : ∀ v, ‖f v‖ ≤ M) :
    ‖GA f x‖ ≤ s.dataGreen δ C (S.ef y) (S.ef z) * M := by
  have hm : y ∈ s.dir := ((GridMaps.mem_BD_iff S s.dir y).mp hy).mem
  rw [dataGreen, dataScaleSq_coarse hm]
  exact (h.value z hz f M hM hs hf y (BD_sub S s.dir hy) x hx).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg
      (mul_le_mul_of_nonneg_right hr (S.dF_nonneg y z)))) (by positivity)) hM)

omit [NeZero N] in
/-- The scalar Galerkin error on a field in run B's Dirichlet domain, as a sum over the retained
blocks of run B (Supplement `prop:data-operators`(iii), first and third terms of
`eq:delta-k-core`). The bound of part (i) is assumed here on these blocks
(expected from `eq:scalar-galerkin-bound`). -/
theorem norm_scalarGalerkinError_le_sum (h : s.HasRetainedScalarGalerkinBound hG U D β δ F)
    (hD : WideDom s.fine D) {g : Form0 N (SequenceAverages.N0 s.fine)}
    (hg : Function.support g ⊆ D) {k : X → ℝ} (hk : ∀ w, 0 ≤ k w)
    (hgk : ∀ w ∈ BD s.fine D, ∀ x ∈ Blk s.fine.toDomSeq (s.fine.toDomSeq.sc w) w,
      ‖g x‖ ≤ k (s.fine.ef w))
    {y x : Fine[S]} (hy : y ∈ BD S s.dir) (hx : x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y) :
    ‖E g x‖ ≤ ∑ w ∈ dataSites s.fine D, s.dataError δ β F (S.ef y) w * k w := by
  let T : Form0 N (SequenceAverages.N0 s.fine) →ₗ[ℂ] Mat := LinearMap.proj x ∘ₗ E
  refine norm_le_dataSites_sum hD hg T (fun w ↦ s.dataError δ β F (S.ef y) w * k w) fun w hw ↦ ?_
  change ‖E (onBlk s.fine w g) x‖ ≤ _
  rw [dataError_coarse ((GridMaps.mem_BD_iff S s.dir y).mp hy).mem]
  exact h (y := ⟨y, hy⟩) (w := ⟨w, hw⟩) hx
    (fun _ hz ↦ by_contra fun hn ↦ hz (ite_eq_right hn)) (hk _) fun z hz ↦
      (congrArg norm (ite_eq_left hz)).trans_le (hgk w hw z hz)

namespace HasPairRunBounds

variable (h : HasPairRunBounds s hG U D r C)
include h

/-- The lift of run A's propagator on a shared datum is supported in run B's Dirichlet domain and
has there the bound of the propagator (Supplement `prop:data-operators`(iii), the factor of the
first term of `eq:delta-k-core`). -/
theorem cutLift_Gp_bound (hC : 0 ≤ C) (hr : δ ≤ r) {z : Fine[S]} (hz : z ∈ BD S s.dir) (W : Mat) :
    Function.support (L (GA (Qsd S V (Pi.single z W)))) ⊆ D ∧
    ∀ w ∈ detB s.fine.toDomSeq, ∀ x ∈ Blk s.fine.toDomSeq (s.fine.toDomSeq.sc w) w,
      ‖L (GA (Qsd S V (Pi.single z W))) x‖ ≤
        s.dataGreen δ C (s.fine.ef w) (S.ef z) * ‖W‖ := by
  let f := GA (Qsd S V (Pi.single z W))
  have hf : Function.support f ⊆ s.dir := fun x hx ↦
    by_contra fun hn ↦ hx (GridMaps.Gp_supp S hG _ _ _ 1 s.dir _ hn)
  have hL : L f = firstLift U f := by rw [cutLift_apply, piD_Gp]
  have hz' := BD_sub S s.dir hz
  change Function.support (L f) ⊆ D ∧ ∀ w ∈ _, ∀ x ∈ _, ‖L f x‖ ≤ _
  rw [hL]
  have key {x} (hx : firstLift U f x ≠ 0) := s.exists_block_of_firstLift_ne_zero h.wide_dir
    h.unitary_coarse h.unitary_fine hf hx
  refine ⟨fun x hx ↦ ?_, fun w hw x hxw ↦ ?_⟩
  · obtain ⟨y, hy, v, -, hv, hxv, -⟩ := key hx
    exact ((mem_BD s.fine).mp (s.mem_BD_fine h.wide hy hv)).2 x hxv
  by_cases hx : firstLift U f x = 0
  · rw [hx, norm_zero]
    exact mul_nonneg (s.dataGreen_nonneg hC _ _) (norm_nonneg _)
  obtain ⟨y, hy, v, hv', hv, hxv, p, hp, hle⟩ := key hx
  obtain rfl : v = w :=
    (bc_of_mem_blk s.fine.toDomSeq hv' hxv).symm.trans (bc_of_mem_blk s.fine.toDomSeq hw hxw)
  rw [hv]
  exact hle.trans (norm_Gp_coarse_le h.coarse hC hr hy hz' hp (norm_nonneg _)
    (support_Qsd_single_subset z W)
    (norm_Qsd_single_le (fun x _ ↦ h.unitary_coarse z hz' x) W))

/-- The transposed error on a shared datum is supported in run B's Dirichlet domain and bounded
by twice a propagator (Supplement `prop:data-operators`(iii), third term of
`eq:delta-k-core`). -/
theorem scalarGalerkinErrorT_bound (hC : 0 ≤ C) (hδ : 0 ≤ δ) (hr : δ ≤ r) {z : Fine[S]}
    (hz : z ∈ BD S s.dir) (W : Mat) :
    Function.support (Et (Qsd S V (Pi.single z W))) ⊆ D ∧
    ∀ w ∈ detB s.fine.toDomSeq, ∀ x ∈ Blk s.fine.toDomSeq (s.fine.toDomSeq.sc w) w,
      ‖Et (Qsd S V (Pi.single z W)) x‖ ≤
        2 * s.dataGreen δ C (s.fine.ef w) (S.ef z) * ‖W‖ := by
  obtain ⟨hs, hb⟩ := h.cutLift_Gp_bound hC hr hz W
  obtain ⟨v, hv, -⟩ := s.exists_fine_center ⟨z, hz⟩
  have hq : L (Qsd S V (Pi.single z W)) = Qsd s.fine U (Pi.single v.1 W) :=
    s.cutLift_Qsd_single U hz hv W
  have he : Et (Qsd S V (Pi.single z W)) =
      GB (Qsd s.fine U (Pi.single v.1 W)) - L (GA (Qsd S V (Pi.single z W))) := by
    rw [scalarGalerkinErrorT_apply, hq]
  rw [he]
  refine ⟨fun x hx ↦ by_contra fun hn ↦ hx ?_, fun w hw x hx ↦ ?_⟩
  · rw [Pi.sub_apply, GridMaps.Gp_supp s.fine hG _ _ U 1 D _ hn,
      Function.notMem_support.mp (mt (@hs x) hn), sub_zero]
  have hGB := norm_Gp_fine_le h.fine hC hδ hr hw v.2 hx (norm_nonneg W)
    (support_Qsd_single_subset v.1 W)
    (norm_Qsd_single_le (fun x _ ↦ h.unitary_fine v v.2 x) W)
  rw [hv] at hGB
  refine (norm_sub_le _ _).trans ((add_le_add hGB (hb w hw x hx)).trans_eq ?_)
  ring

/-- Supplement `prop:data-operators`(iii), the entries of `Δ_K` in `eq:delta-k-core` at the
shared data, with the Galerkin bound of part (i) as input. -/
theorem norm_blockSiteOp_sub_le (hC : 0 ≤ C) (hδ : 0 ≤ δ) (hr : δ ≤ r) (hF : 0 ≤ F)
    (hE : s.HasRetainedScalarGalerkinBound hG U D β δ F)
    {y z : Fine[S]} (hy : y ∈ BD S s.dir) (hz : z ∈ BD S s.dir) {u v : Fine[s.fine]}
    (hu : s.fine.ef u = S.ef y) (hv : s.fine.ef v = S.ef z) (Z : Mat) :
    ‖blockSiteOp hG s.fine D U (Pi.single v Z) u -
        blockSiteOp hG S s.dir V (Pi.single z Z) y‖ ≤
      s.dataDelta (dataSites s.fine D) N δ β (N * C) F (S.ef y) (S.ef z) * ‖Z‖ := by
  let b := dataSites s.fine D
  let k₁ (y z : Fine[S]) :=
    ∑ w ∈ b, s.dataError δ β F (S.ef y) w * s.dataGreen δ C w (S.ef z)
  let k₃ (y z : Fine[S]) :=
    ∑ w ∈ b, s.dataError δ β F (S.ef y) w * (2 * s.dataGreen δ C w (S.ef z))
  have hg (w z : X) := s.dataGreen_nonneg (δ := δ) hC w z
  have he (x w : X) := s.dataError_nonneg (δ := δ) (β := β) hF x w
  have hk₁ (y z) : 0 ≤ k₁ y z := Finset.sum_nonneg fun w _ ↦ mul_nonneg (he _ _) (hg _ _)
  have hk₃ (y z) : 0 ≤ k₃ y z :=
    Finset.sum_nonneg fun w _ ↦ mul_nonneg (he _ _) (mul_nonneg zero_le_two (hg _ _))
  -- The first and the third products: split the input of the Galerkin error into blocks.
  have h₁ : HasBlockKernelBound singleton singleton
      (compressedDataOp hG s.dir V (E ∘ₗ L ∘ₗ GA)) (fun y z ↦ N * k₁ y z) := by
    refine hasBlockKernelBound_compressedDataOp h.unitary_coarse hk₁ fun y hy z hz x hx W ↦ ?_
    obtain ⟨hs, hb⟩ := h.cutLift_Gp_bound hC hr hz W
    refine (norm_scalarGalerkinError_le_sum hE h.wide hs
      (k := fun w ↦ s.dataGreen δ C w (S.ef z) * ‖W‖) (fun w ↦ mul_nonneg (hg _ _) (norm_nonneg _))
      (fun w hw ↦ hb w (BD_sub s.fine D hw)) hy hx).trans_eq ?_
    simp only [k₁, b, Finset.sum_mul, mul_assoc]
  have h₃ : HasBlockKernelBound singleton singleton
      (compressedDataOp hG s.dir V (E ∘ₗ Et)) (fun y z ↦ N * k₃ y z) := by
    refine hasBlockKernelBound_compressedDataOp h.unitary_coarse hk₃ fun y hy z hz x hx W ↦ ?_
    obtain ⟨hs, hb⟩ := h.scalarGalerkinErrorT_bound hC hδ hr hz W
    refine (norm_scalarGalerkinError_le_sum hE h.wide hs
      (k := fun w ↦ 2 * s.dataGreen δ C w (S.ef z) * ‖W‖)
      (fun w ↦ mul_nonneg (mul_nonneg zero_le_two (hg _ _)) (norm_nonneg _))
      (fun w hw ↦ hb w (BD_sub s.fine D hw)) hy hx).trans_eq ?_
    simp only [k₃, b, Finset.sum_mul, mul_assoc]
  -- The second product is the transpose of the first.
  have ht (f g) : pairF (siteSpacing S) (compressedDataOp hG s.dir V (E ∘ₗ L ∘ₗ GA) f) g =
      pairF (siteSpacing S) f
        (compressedDataOp hG s.dir V (GA ∘ₗ s.restrictQpLinear U ∘ₗ Et) g) :=
    pairF_compressedDataOp (s.pairForm0_scalarGalerkinError_comp U hG D) f g
  have key := h₁.add_transpose_add siteSpacing_pos ht h₃ (y := y) (x := y) rfl
    (f := Pi.single z Z) (w := z) Pi.support_single_subset (norm_nonneg Z)
    (by rintro _ rfl; rw [Pi.single_eq_same])
  rw [← compressedDataOp_add, ← compressedDataOp_add] at key
  rw [s.blockSiteOp_sub_eq U hG D hy hz h.wide hu hv]
  refine key.trans_eq ?_
  have hm {y} (hy : y ∈ BD S s.dir) : siteSpacing S y ^ 2 = S.dataScaleSq s.E (S.ef y) :=
    (dataScaleSq_coarse ((GridMaps.mem_BD_iff S s.dir y).mp hy).mem).symm
  simp only [hm hy, hm hz, dataDelta, s.dataGreen_mul, k₁, k₃, b, Finset.mul_sum]
  congr 1
  refine congrArg₂ _ (congrArg₂ _ ?_ ?_) ?_ <;>
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

end HasPairRunBounds

end Defect

/-! ### The identity for the inverses -/

section Identity

variable (s : S.IsLocalShift) {hG : G.LieInput} {U : Config N (SequenceAverages.N0 s.fine)}
  {D : Set Fine[s.fine]}

local notation "V" => firstAverage (fun _ ↦ True) logM U

open Classical in
/-- Extension by zero of run A's data to the data of run B, at the same points of the torus
(Supplement `prop:data-operators`(ii)). -/
def extendData : Form0 N (SequenceAverages.N0 S) →ₗ[ℂ] Form0 N (SequenceAverages.N0 s.fine) where
  toFun f v := if h : ∃ y ∈ BD S s.dir, S.ef y = s.fine.ef v then f h.choose else 0
  map_add' f g := by
    funext v
    by_cases h : ∃ y ∈ BD S s.dir, S.ef y = s.fine.ef v <;> simp [h]
  map_smul' c f := by
    funext v
    by_cases h : ∃ y ∈ BD S s.dir, S.ef y = s.fine.ef v <;> simp [h]

omit [NeZero N] in
theorem extendData_apply {y : Fine[S]} (hy : y ∈ BD S s.dir) {v : Fine[s.fine]}
    (hv : s.fine.ef v = S.ef y) (f : Form0 N (SequenceAverages.N0 S)) :
    s.extendData f v = f y := by
  have h : ∃ y ∈ BD S s.dir, S.ef y = s.fine.ef v := ⟨y, hy, hv.symm⟩
  exact (dite_eq_left h).trans (congrArg f (GridMaps.ef_inj (h.choose_spec.2.trans hv)))

omit [NeZero N] in
theorem extendData_apply_of_notMem {v : Fine[s.fine]} (hv : s.fine.ef v ∉ dataSites S s.dir)
    (f : Form0 N (SequenceAverages.N0 S)) : s.extendData f v = 0 :=
  dite_eq_right fun ⟨_, hy, he⟩ ↦ hv (he ▸ Finset.mem_image_of_mem _ hy)

omit [NeZero N] in
theorem extendData_single {z : Fine[S]} (hz : z ∈ BD S s.dir) {v : Fine[s.fine]}
    (hv : s.fine.ef v = S.ef z) (Z : Mat) :
    s.extendData (Pi.single z Z) = Pi.single v Z := by
  funext w
  by_cases hw : s.fine.ef w ∈ dataSites S s.dir
  · obtain ⟨y, hy, he⟩ := Finset.mem_image.mp hw
    rw [s.extendData_apply hy he.symm]
    rcases eq_or_ne y z with rfl | hne
    · obtain rfl : w = v := GridMaps.ef_inj (he.symm.trans hv.symm)
      rw [Pi.single_eq_same, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hne, Pi.single_eq_of_ne]
      rintro rfl
      exact hne (GridMaps.ef_inj (he.trans hv))
  · rw [s.extendData_apply_of_notMem hw, Pi.single_eq_of_ne]
    rintro rfl
    exact hw (hv ▸ Finset.mem_image_of_mem _ hz)

/-- The projections onto the data of the two runs agree on the shared data. -/
theorem blockSiteCorner_extendData (hD : WideDom s.fine D)
    (f : Form0 N (SequenceAverages.N0 S)) :
    blockSiteCorner hG s.fine D (s.extendData f) =
      s.extendData (blockSiteCorner hG S s.dir f) := by
  funext v
  rw [blockSiteCorner_apply]
  by_cases hv : s.fine.ef v ∈ dataSites S s.dir
  · obtain ⟨y, hy, he⟩ := Finset.mem_image.mp hv
    rw [ite_eq_left (s.mem_BD_fine hD hy he.symm), s.extendData_apply hy he.symm,
      s.extendData_apply hy he.symm, blockSiteCorner_apply, ite_eq_left hy]
  · rw [s.extendData_apply_of_notMem hv, s.extendData_apply_of_notMem hv,
      WalkFamilies.piProj_zero, ite_self]

/-- Supplement `eq:data-identity-core`: the two inverses differ by the two inverses around the
difference of the block operators. At the shared data this difference is `Δ_K`, and on the extra
data it is the mixed block `K₂₁`. -/
theorem blockSiteInverse_extendData_sub {r C : ℝ}
    (hA : HasScalarRunBounds S hG V s.dir r C) (hB : HasScalarRunBounds s.fine hG U D r C)
    (hD : WideDom s.fine D) (f : Form0 N (SequenceAverages.N0 S)) :
    blockSiteInverse hG s.fine D U (s.extendData f) -
        s.extendData (blockSiteInverse hG S s.dir V f) =
      -blockSiteInverse hG s.fine D U
        (blockSiteOp hG s.fine D U (s.extendData (blockSiteInverse hG S s.dir V f)) -
          s.extendData (blockSiteOp hG S s.dir V (blockSiteInverse hG S s.dir V f))) := by
  have hKA := LinearMap.congr_fun (blockSiteOp_inverse hG S s.dir V hA.dataUnit)
  have hcA := LinearMap.congr_fun (blockSiteCorner_inverse hG S s.dir V)
  have hKB := LinearMap.congr_fun (blockSiteInverse_op hG s.fine D U hB.dataUnit)
  have hcB := LinearMap.congr_fun (blockSiteInverse_corner hG s.fine D U)
  simp only [mul_apply_eq_comp] at hKA hcA hKB hcB
  rw [map_sub, hKB, blockSiteCorner_extendData s hD, hcA, hKA, ← blockSiteCorner_extendData s hD,
    hcB, neg_sub]

end Identity

/-! ### The kernel bounds -/

section Kernels

variable {s : S.IsLocalShift} {hG : G.LieInput} {U : Config N (SequenceAverages.N0 s.fine)}
  {D : Set Fine[s.fine]} {δ β F r C B₀ : ℝ}

local notation "V" => firstAverage (fun _ ↦ True) logM U

/-- The inverse of run B on a field of retained data, as a sum over these data. -/
theorem norm_blockSiteInverse_le_sum (h : HasScalarRunBounds s.fine hG U D r C)
    (hC : 0 ≤ C) (hB : C ≤ B₀) (hδ : 0 ≤ δ) (hr : δ ≤ r)
    {f : Form0 N (SequenceAverages.N0 s.fine)} (hf : blockSiteCorner hG s.fine D f = f)
    {m : X → ℝ} (hm : ∀ w ∈ BD s.fine D, ‖f w‖ ≤ m (s.fine.ef w))
    {u : Fine[s.fine]} (hu : u ∈ detB s.fine.toDomSeq) :
    ‖blockSiteInverse hG s.fine D U f u‖ ≤
      ∑ w ∈ dataSites s.fine D, s.dataInverse δ B₀ (s.fine.ef u) w * m w := by
  rw [← sum_single_of_blockSiteCorner hf, map_sum, Finset.sum_apply, dataSites,
    Finset.sum_image (fun _ _ _ _ he ↦ GridMaps.ef_inj he)]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun w hw ↦
    (norm_blockSiteInverse_fine_le h hC hB hδ hr hu (BD_sub s.fine D hw) _).trans
      (mul_le_mul_of_nonneg_left (hm w hw) (s.dataInverse_nonneg (hC.trans hB) _ _)))

/-- Supplement `prop:data-operators`(ii), (iii), before summation: the kernel bounds of a local
shift at the constant `N * C`. The bound of part (i) is assumed here on the retained blocks of run B
(expected from `eq:scalar-galerkin-bound`). -/
theorem HasPairRunBounds.hasDataKernelBounds (h : HasPairRunBounds s hG U D r C) (hC : 0 ≤ C)
    (hδ : 0 ≤ δ) (hr : δ ≤ r) (hF : 0 ≤ F) (hE : s.HasRetainedScalarGalerkinBound hG U D β δ F) :
    s.HasDataKernelBounds hG U D δ β (N * C) F := by
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast NeZero.one_le
  have hCN : C ≤ N * C := le_mul_of_one_le_left hC hN
  have hB₀ : 0 ≤ N * C := hC.trans hCN
  intro y hy z hz
  refine ⟨_, _, _, _, _, _, _, data_kernelBounds s N _ _ _ _ _ δ β hB₀ hF, ?_⟩
  intro u v hu hv Z
  let a := dataSites S s.dir
  let b := dataSites s.fine D
  let KA := blockSiteOp hG S s.dir V
  let KB := blockSiteOp hG s.fine D U
  let f := blockSiteInverse hG S s.dir V (Pi.single z Z)
  let P (t : X) := s.dataInverse δ (N * C) t (S.ef z)
  have hz' := BD_sub S s.dir hz
  have hfc : blockSiteCorner hG S s.dir f = f :=
    LinearMap.congr_fun (blockSiteCorner_inverse hG S s.dir V) _
  have hfP {t} (ht : t ∈ BD S s.dir) : ‖f t‖ ≤ P (S.ef t) * ‖Z‖ :=
    norm_blockSiteInverse_coarse_le h.coarse hC hCN hr ht hz' Z
  have hsum {g : X → ℝ} : ∑ t ∈ a, g t = ∑ t ∈ BD S s.dir, g (S.ef t) :=
    Finset.sum_image fun _ _ _ _ he ↦ GridMaps.ef_inj he
  have hKB (w) : KB (s.extendData f) w =
      ∑ t ∈ BD S s.dir, KB (s.extendData (Pi.single t (f t))) w := by
    conv_lhs => rw [← sum_single_of_blockSiteCorner hfc]
    rw [map_sum, map_sum, Finset.sum_apply]
  -- The bracket of the identity, at the shared and at the extra data.
  let e := KB (s.extendData f) - s.extendData (KA f)
  let m (x : X) := if x ∈ a then
      ∑ t ∈ a, s.dataDelta b N δ β (N * C) F x t * P t * ‖Z‖
    else ∑ t ∈ a, s.dataMixed b δ (N * C) x t * P t * ‖Z‖
  have hshared {x w} (hx : x ∈ BD S s.dir) (hw : s.fine.ef w = S.ef x) :
      ‖e w‖ ≤ ∑ t ∈ a, s.dataDelta b N δ β (N * C) F (S.ef x) t * P t * ‖Z‖ := by
    have hKA : KA f x = ∑ t ∈ BD S s.dir, KA (Pi.single t (f t)) x := by
      conv_lhs => rw [← sum_single_of_blockSiteCorner hfc]
      rw [map_sum, Finset.sum_apply]
    change ‖KB (s.extendData f) w - s.extendData (KA f) w‖ ≤ _
    rw [s.extendData_apply hx hw, hKB, hKA, ← Finset.sum_sub_distrib, hsum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun t ht ↦ ?_)
    obtain ⟨v, hv, -⟩ := s.exists_fine_center ⟨t, ht⟩
    rw [s.extendData_single ht hv, mul_assoc]
    refine (h.norm_blockSiteOp_sub_le hC hδ hr hF hE hx ht hw hv _).trans
      (mul_le_mul_of_nonneg_left (hfP ht) ?_)
    exact ((data_kernelBounds s N a b (b \ a) (S.ef y) (S.ef z) δ β hB₀ hF).delta _
      (Finset.mem_image_of_mem _ hx) _ (Finset.mem_image_of_mem _ ht)).1
  have hextra {w} (hw : w ∈ BD s.fine D) (hwa : s.fine.ef w ∉ a) :
      ‖e w‖ ≤ ∑ t ∈ a, s.dataMixed b δ (N * C) (s.fine.ef w) t * P t * ‖Z‖ := by
    change ‖KB (s.extendData f) w - s.extendData (KA f) w‖ ≤ _
    rw [s.extendData_apply_of_notMem hwa, sub_zero, hKB, hsum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun t ht ↦ ?_)
    obtain ⟨v, hv, -⟩ := s.exists_fine_center ⟨t, ht⟩
    have hmix := norm_blockSiteOp_single_le h.fine h.wide h.unitary_fine hC hδ hr hw
      (s.mem_BD_fine h.wide ht hv) (f t)
    have hmono := s.dataMixed_mono (δ := δ) (B := √N * C) (B' := N * C) (by positivity)
      (mul_le_mul_of_nonneg_right (sqrt_le_self_iff.mpr (.inr hN)) hC) b (s.fine.ef w) (S.ef t)
    have hnonneg : 0 ≤ s.dataMixed b δ (N * C) (s.fine.ef w) (S.ef t) :=
      Finset.sum_nonneg fun _ _ ↦
        mul_nonneg (s.dataGreen_nonneg hB₀ _ _) (s.dataGreen_nonneg hB₀ _ _)
    rw [hv] at hmix
    rw [s.extendData_single ht hv, mul_assoc]
    exact hmix.trans (mul_le_mul hmono (hfP ht) (norm_nonneg _) hnonneg)
  have hm (w) (hw : w ∈ BD s.fine D) : ‖e w‖ ≤ m (s.fine.ef w) := by
    unfold m
    split_ifs with hwa
    · obtain ⟨x, hx, he⟩ := Finset.mem_image.mp hwa
      rw [← he]
      exact hshared hx he.symm
    · exact hextra hw hwa
  have hec : blockSiteCorner hG s.fine D e = e := by
    have hcorner {T : SeqDom} {E : Set Fine[T]} {W : Config N (SequenceAverages.N0 T)} (g) :
        blockSiteCorner hG T E (blockSiteOp hG T E W g) = blockSiteOp hG T E W g :=
      LinearMap.congr_fun (blockSiteCorner_idem hG T E) _
    rw [map_sub, hcorner, s.blockSiteCorner_extendData h.wide, hcorner]
  have hid := congrFun (s.blockSiteInverse_extendData_sub h.coarse h.fine h.wide
    (Pi.single z Z)) u
  rw [s.extendData_single hz hv, Pi.sub_apply, s.extendData_apply hy hu] at hid
  rw [hid, Pi.neg_apply, norm_neg]
  refine (norm_blockSiteInverse_le_sum h.fine hC hCN hδ hr hec hm
    (s.sc_fine_of_ef_eq hy hu).1).trans_eq ?_
  rw [hu, ← Finset.sum_sdiff (s.dataSites_subset h.wide), add_comm, add_mul]
  congr 1
  · rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    simp only [m, ite_eq_left (show x ∈ a from hx), Finset.mul_sum, Finset.sum_mul, mul_assoc]
    rfl
  · rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    simp only [m, ite_eq_right (show x ∉ a from (Finset.mem_sdiff.mp hx).2), Finset.mul_sum,
      Finset.sum_mul, mul_assoc]
    rfl

end Kernels

end Lattices.SeqDom.IsLocalShift

namespace WilsonLoop

/-- Supplement `prop:data-operators`(ii), (iii), in majorant form before summation, on the local
cubes of `def:two-local-sequences`. The constant `B₀` precedes the rate, the exponent and the
coefficient `F` of the scalar Galerkin bound, which is assumed here on the retained blocks of run B
(expected from `eq:scalar-galerkin-bound`). The enlargement of the cube is arbitrary. -/
theorem exists_hasDataKernelBounds [CompactSpace G.carrier] (hG : G.LieInput) (L : ℕ)
    (hodd : Odd L) (hL : 28 ≤ L) :
    ∃ (m₀ e₀ d₀ : ℕ) (α₁ δ₁ B₀ : ℝ), 0 < α₁ ∧ δ₁ ∈ Set.Ioc (0 : ℝ) 1 ∧ 0 < B₀ ∧
    ∀ δ ∈ Set.Ioc (0 : ℝ) δ₁, ∀ β ∈ Set.Ioo (0 : ℝ) 1, ∀ F : ℝ, 0 < F →
      OnLocalCubes G L m₀ e₀ d₀ α₁ δ fun _ t U D ↦
        t.HasRetainedScalarGalerkinBound hG U D β δ F → t.HasDataKernelBounds hG U D δ β B₀ F := by
  obtain ⟨m₀, α, r, C, hα, hr, hC, hin⟩ := exists_dataKernelInputs hG L hodd hL
  have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  refine ⟨m₀, 2, 0, α, min 1 r, N * C, hα, ⟨lt_min one_pos hr, min_le_left _ _⟩, by positivity, ?_⟩
  intro δ hδ β _ F hF S hSL s e m b hme heM j hj hj₀ c U hm he hd hT hw hl hsU hsV hE
  obtain ⟨hA, hB, hD, hWA, hWB, -⟩ := hin δ hδ S hSL s e m b hme heM j hj hj₀ c U hm he hd hT hw hl
    hsU hsV
  obtain ⟨-, -, hnear⟩ := onLocalCubes_isSmallNear G L (by omega) α δ S hSL s e m b hme heM j hj
    hj₀ c U (Nat.zero_le _) he hd hT hw hl hsU hsV
  exact SeqDom.IsLocalShift.HasPairRunBounds.hasDataKernelBounds
    ⟨hA, hB, hnear.wide, hD, hWA, hWB⟩ hC.le hδ.1.le (hδ.2.trans (min_le_right _ _)) hF.le hE

end WilsonLoop

end CoreLean
