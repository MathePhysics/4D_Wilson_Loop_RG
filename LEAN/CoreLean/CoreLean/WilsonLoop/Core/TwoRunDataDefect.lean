module

public import CoreLean.MW3
public import CoreLean.WilsonLoop.Core.DataKernelBounds
public import CoreLean.WilsonLoop.Core.PullBackPairs
import CoreLean.GridRDtrans
import CoreLean.GridSBI2
import CoreLean.WalkBlockDirichletMiddle
import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.DataOperatorDefect

/-!
# The difference of the data operators of two runs

## Main definitions

* `cutLift` is the transpose of the cut first average `restrictQpLinear`.
* `scalarGalerkinErrorT` is the transpose of the scalar Galerkin error.
* `compressedDataOp` is an operator on fields between the data maps and the projections on the
  retained data; `Δ_K` is a sum of three of them.

## Main statements

* `pairForm0_Qsd` is the adjointness of `Qd` and `Qsd` for pairings of fields on the sites.
* `Qd_fine_eq` and `firstLift_Qsd_single` compare the data averages of the two runs and their
  transposes on the shared data.
* `exists_block_of_firstLift_ne_zero` locates the lift on the blocks of run B and bounds it there.
* `blockSiteOp_sub_eq` is the identity for `Δ_K`.

## Implementation notes

All operators act on fields on the sites, with the data extended by zero. The data pairing is
then `CriticalConcrete.pairF` at the spacing of the layer of a site.
The geometry of the lift follows from its effect on a transposed average of a single datum:
the lift of this field is the transposed average of the same datum in run B.

## References

Supplement `lem:two-run-averages`, `prop:data-operators`(ii), `eq:delta-k-core`.
-/

@[expose] public section

noncomputable section

open scoped Matrix.Norms.L2Operator

namespace CoreLean

open Lattices SequenceAverages SequenceOperators MultiscaleAverages SFBounds ConcretePairing
  PairConcrete CriticalConcrete SmallFieldBlocks SmallFieldDecay WalkLocal WilsonLoop
  CompressedInverse

variable {S : SeqDom} {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "logM" => fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ ↦ LogM (W : Mat)
local notation "Fine[" A "]" => Site (SequenceAverages.N0 A)

namespace WilsonLoop

variable {hG : G.LieInput} {V : Config N (SequenceAverages.N0 S)} {D : Set Fine[S]}

/-- The spacing of the layer of a site, the weight of the data pairing of Core
`def:operators`(iii) for data extended to the sites. -/
def siteSpacing (S : SeqDom) (x : Fine[S]) : ℝ := sp S.L S.k (S.toDomSeq.sc x)

theorem siteSpacing_pos (x : Fine[S]) : 0 < siteSpacing S x := SeqDom.sp_pos S.Lpos _

/-- `⟨Q'^*f, g⟩ = (f, Q'g)` for data extended to the sites (Core `def:operators`(iii)). -/
theorem pairForm0_Qsd (f g : Form0 N (SequenceAverages.N0 S)) :
    pairForm0 (aC S) (Qsd S V f) g = pairF (siteSpacing S) f (Qd S V g) := by
  refine (QpseqStar_spec S (fun _ ↦ True) logM V (RpL S f) g).trans ?_
  simp only [SequenceIndex.pairB, pairF, wpair_apply]
  rw [sum_BPt]
  refine Finset.sum_subset_zero_on_sdiff (Finset.subset_univ _) (fun x hx ↦ ?_) fun x hx ↦ ?_
  · have hn : x ∉ detB S.toDomSeq := (Finset.mem_sdiff.mp hx).2
    rw [GridMaps.Qd_apply, ite_eq_right hn, mul_zero]
    simp [ntr]
  · rw [dite_eq_left hx]
    change _ = _ * ntr (f x * extB S (Qpseq S (fun _ ↦ True) logM V g) x)
    rw [extB, dite_eq_left hx]
    change _ * ntr (f (ptOfBP S (toBP S x hx)) * _) = _
    rw [ptOfBP_toBP S x hx]
    rfl

omit [NeZero N] in
/-- The pairing of a single datum reads one value. -/
theorem pairF_single {X : Type*} [Fintype X] [DecidableEq X] (ℓ : X → ℝ) (x : X) (Z : Mat)
    (g : X → Mat) : pairF ℓ (Pi.single x Z) g = ((ℓ x ^ 4 : ℝ) : ℂ) * ntr (Z * g x) := by
  simp only [pairF, wpair_apply]
  rw [Finset.sum_eq_single_of_mem x (Finset.mem_univ _) fun y _ hy ↦ by
    simp [Pi.single_eq_of_ne hy, ntr], Pi.single_eq_same]

/-- The projection onto the retained data is symmetric for the data pairing. -/
theorem pairF_blockSiteCorner (ℓ : Fine[S] → ℝ) (f g : Form0 N (SequenceAverages.N0 S)) :
    pairF ℓ (blockSiteCorner hG S D f) g = pairF ℓ f (blockSiteCorner hG S D g) := by
  simp only [pairF, wpair_apply, blockSiteCorner_apply]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  split_ifs
  · rw [CriticalSequence.ntr_proj_symm hG]
  · simp [ntr]

/-- The scalar propagator of Core `thm:propagators` is symmetric for the pairing of fields. -/
theorem pairForm0_Gp (f g : Form0 N (SequenceAverages.N0 S)) :
    pairForm0 (aC S) (Gp S hG (fun _ ↦ True) logM V 1 D f) g =
      pairForm0 (aC S) f (Gp S hG (fun _ ↦ True) logM V 1 D g) :=
  Gp_symm_all S hG ⟨fun _ ↦ True, logM, V, 0, 1, D⟩ f g

omit [NeZero N] in
/-- A cut by a set is symmetric for the pairing of fields. -/
theorem pairForm0_piD {n : ℕ} [NeZero n] (a : ℂ) (E : Set (Site n)) (f g : Form0 N n) :
    pairForm0 a (piD E f) g = pairForm0 a f (piD E g) := by
  simp only [pairForm0, wpair_apply, piD_apply]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  split_ifs <;> simp [ntr]

/-- The output of the scalar propagator vanishes outside the Dirichlet domain. -/
theorem piD_Gp (f : Form0 N (SequenceAverages.N0 S)) :
    piD D (Gp S hG (fun _ ↦ True) logM V 1 D f) = Gp S hG (fun _ ↦ True) logM V 1 D f :=
  Set.indicator_eq_self.mpr fun _ hx ↦
    by_contra fun hn ↦ hx (GridMaps.Gp_supp S hG _ _ V 1 D f hn)

/-- The transposed average of a retained datum is supported in the Dirichlet domain. -/
theorem piD_Qsd_single {y : Fine[S]} (hy : y ∈ BD S D) (Z : Mat) :
    piD D (Qsd S V (Pi.single y Z)) = Qsd S V (Pi.single y Z) :=
  Set.indicator_eq_self.mpr fun x hx ↦
    ((mem_BD S).mp hy).2 x (support_Qsd_single_subset y Z hx)

/-- A wide domain is a union of blocks: each of its sites lies in the block of a retained point. -/
theorem bc_mem_BD (hD : WideDom S D) {x : Fine[S]} (hx : x ∈ D) : bc S.toDomSeq x ∈ BD S D := by
  have hb := bc_mem_detB S x
  refine (mem_BD S).mpr ⟨hb, by_contra fun hn ↦ ?_⟩
  obtain ⟨h₁, h₂⟩ := WalkFamilies.point_of_not_blk_subset hD hb hn
  exact h₁ (h₂ x (mem_blk_bc S x) ▸ hx)

/-- An operator on fields between the data maps and the projections onto the retained data. At
`G'²` it is the block operator `Q'G'²Q'^*` of Supplement `prop:data-operators`(ii). -/
def compressedDataOp (hG : G.LieInput) (D : Set Fine[S]) (V : Config N (SequenceAverages.N0 S))
    (H : Module.End ℂ (Form0 N (SequenceAverages.N0 S))) :
    Module.End ℂ (Form0 N (SequenceAverages.N0 S)) :=
  blockSiteCorner hG S D ∘ₗ Qd S V ∘ₗ H ∘ₗ Qsd S V ∘ₗ blockSiteCorner hG S D

theorem compressedDataOp_apply (H : Module.End ℂ (Form0 N (SequenceAverages.N0 S)))
    (f : Form0 N (SequenceAverages.N0 S)) :
    compressedDataOp hG D V H f =
      blockSiteCorner hG S D (Qd S V (H (Qsd S V (blockSiteCorner hG S D f)))) := rfl

theorem compressedDataOp_add (H K : Module.End ℂ (Form0 N (SequenceAverages.N0 S))) :
    compressedDataOp hG D V (H + K) = compressedDataOp hG D V H + compressedDataOp hG D V K := by
  refine LinearMap.ext fun f ↦ ?_
  simp only [compressedDataOp_apply, LinearMap.add_apply, map_add]

/-- Compression to the data respects transposes (Supplement `prop:data-operators`(ii)). -/
theorem pairF_compressedDataOp {H K : Module.End ℂ (Form0 N (SequenceAverages.N0 S))}
    (h : ∀ f g, pairForm0 (aC S) (H f) g = pairForm0 (aC S) f (K g))
    (f g : Form0 N (SequenceAverages.N0 S)) :
    pairF (siteSpacing S) (compressedDataOp hG D V H f) g =
      pairF (siteSpacing S) f (compressedDataOp hG D V K g) := by
  simp only [compressedDataOp_apply]
  rw [pairF_blockSiteCorner, pairF, wpair_symm, ← pairForm0_Qsd,
    SequenceSymmetry.pairForm0_symm, h, pairForm0_Qsd, pairF_blockSiteCorner]

end WilsonLoop

namespace Lattices.SeqDom.IsLocalShift

variable (s : S.IsLocalShift) (U : Config N (SequenceAverages.N0 s.fine))

local notation "V" => firstAverage (fun _ ↦ True) logM U
local notation "A₀" => Form0 N (SequenceAverages.N0 S)
local notation "B₀" => Form0 N (SequenceAverages.N0 s.fine)

omit [NeZero N] in
/-- The layer of run B at a shared datum is the next one (Supplement
`def:two-local-sequences`(i)). -/
theorem sc_fine_of_ef_eq {y : Fine[S]} (hy : y ∈ BD S s.dir) {v : Fine[s.fine]}
    (hv : s.fine.ef v = S.ef y) :
    v ∈ detB s.fine.toDomSeq ∧ s.fine.toDomSeq.sc v = S.toDomSeq.sc y + 1 := by
  obtain ⟨w, hw, hs, -⟩ := s.exists_fine_center ⟨y, hy⟩
  obtain rfl : v = w := GridMaps.ef_inj (hv.trans hw.symm)
  refine ⟨w.2, ?_⟩
  have h : ((s.fine.toDomSeq.sc w.1 : ℕ) : ℤ) - 1 = S.toDomSeq.sc y := hs
  omega

omit [NeZero N] in
/-- The shared data are retained by run B in a wide domain (Supplement
`def:two-local-sequences`(ii)). -/
theorem mem_BD_fine {D : Set Fine[s.fine]} (hD : WideDom s.fine D) {y : Fine[S]}
    (hy : y ∈ BD S s.dir) {v : Fine[s.fine]} (hv : s.fine.ef v = S.ef y) : v ∈ BD s.fine D := by
  obtain ⟨hv', hsc⟩ := s.sc_fine_of_ef_eq hy hv
  refine (mem_BD s.fine).mpr ⟨hv', fun z hz ↦ ?_⟩
  have h₁ : s.fine.ef z ∈ s.fine.Ω 1 := (s.fine.toDomSeq.mem_iff z 1).mpr (by
    rw [sc_of_mem_blk s.fine hv' hz]
    omega)
  exact hD z z h₁ (by simp [Blocks.dinf_self])

omit [NeZero N] in
/-- Run A's retained data are retained data of run B in a wide domain. -/
theorem dataSites_subset {D : Set Fine[s.fine]} (hD : WideDom s.fine D) :
    dataSites S s.dir ⊆ dataSites s.fine D := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨v, hv, -⟩ := s.exists_fine_center ⟨y, hy⟩
  exact Finset.mem_image.mpr ⟨v, s.mem_BD_fine hD hy hv, hv⟩

omit [NeZero N] in
/-- The data of run B average the cut first average (Supplement `lem:two-run-averages`(i)). -/
theorem Qd_fine_eq {y : Fine[S]} (hy : y ∈ BD S s.dir) {v : Fine[s.fine]}
    (hv : s.fine.ef v = S.ef y) (f : B₀) :
    Qd s.fine U f v = Qd S V (s.restrictQpLinear U f) y := by
  obtain ⟨hv', hsc⟩ := s.sc_fine_of_ef_eq hy hv
  have hy' := BD_sub S s.dir hy
  have hE : (toBP S y hy').1.2 ∈ s.E := ((GridMaps.mem_BD_iff S s.dir y).mp hy).mem
  have hb : toBP s.fine v hv' = s.shift (toBP S y hy') hE :=
    Subtype.ext (Prod.ext hsc hv)
  change extB s.fine (Qpseq s.fine (fun _ ↦ True) logM U f) v =
    extB S (Qpseq S (fun _ ↦ True) logM V (s.restrictQp U f)) y
  rw [extB, dite_eq_left hv', extB, dite_eq_left hy', hb]
  exact s.Qpseq_shift U f _ hE

omit [NeZero N] in
/-- The lift is the transpose of the first average for the pairings of the two runs
(Supplement `lem:two-run-averages`(iii)). -/
theorem pairForm0_firstLift_fine (f : A₀) (g : B₀) :
    pairForm0 (aC s.fine) (firstLift U f) g = pairForm0 (aC S) f (firstQp U g) := by
  rw [s.aC_eq_mul_aC_fine, mul_comm]
  exact pairForm0_firstLift U (aC s.fine) f g

/-- The lift of a transposed average of a shared datum in run A is that of run B
(Supplement `lem:two-run-averages`(i), (iii)). -/
theorem firstLift_Qsd_single {y : Fine[S]} (hy : y ∈ BD S s.dir) {v : Fine[s.fine]}
    (hv : s.fine.ef v = S.ef y) (Z : Mat) :
    firstLift U (Qsd S V (Pi.single y Z)) = Qsd s.fine U (Pi.single v Z) := by
  obtain ⟨hv', hsc⟩ := s.sc_fine_of_ef_eq hy hv
  have hℓ : siteSpacing s.fine v = siteSpacing S y :=
    (congrArg (sp S.L (S.k + 1)) hsc).trans (S.sp_shift _)
  refine sub_eq_zero.mp ((pairForm0_nondegenerate (a0_pos s.fine)).1 _ fun g ↦ ?_)
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero]
  refine (s.pairForm0_firstLift_fine U _ g).trans ?_
  calc
    _ = pairForm0 (aC S) (piD s.dir (Qsd S V (Pi.single y Z))) (firstQp U g) := by
      rw [piD_Qsd_single hy]
    _ = pairForm0 (aC S) (Qsd S V (Pi.single y Z)) (s.restrictQpLinear U g) :=
      pairForm0_piD _ _ _ _
    _ = pairF (siteSpacing s.fine) (Pi.single v Z) (Qd s.fine U g) := by
      rw [pairForm0_Qsd, pairF_single, pairF_single, hℓ, s.Qd_fine_eq U hy hv]
    _ = _ := (pairForm0_Qsd _ _).symm

omit [NeZero N] in
/-- The block-constant lift of Supplement `def:two-local-sequences`(iv) reads one value and
transports it. -/
theorem exists_firstLift_apply (x : Fine[s.fine]) :
    ∃ (p : Fine[S]) (g : Matˣ), ∀ f : A₀, firstLift U f x = Ad g (f p) := by
  obtain ⟨⟨y, q⟩, rfl⟩ :=
    (RetainedUnit.blockDec_bijective (hS S) S.mT (S.k + 1) 0 (Nat.succ_pos _)).2 x
  exact ⟨y.cast (nn_succ_succ (hS S) S.mT S.k 0), _, fun f ↦
    blockLift_apply_ofs (Nat.succ_pos _) U _ y q⟩

variable {U} in
/-- A lift of a field supported in run A's Dirichlet domain lives on the blocks of run B at the
shared data, and there it is bounded by the field on the same block of run A, for unitary
transports to the blocks (Supplement `lem:two-run-averages`(iii)). -/
theorem exists_block_of_firstLift_ne_zero (hD : WideDom S s.dir)
    (hWA : ∀ y ∈ detB S.toDomSeq, ∀ x, (Wf S V y x : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hWB : ∀ y ∈ detB s.fine.toDomSeq, ∀ x,
      (Wf s.fine U y x : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ)
    {f : A₀} (hf : Function.support f ⊆ s.dir) {x : Fine[s.fine]} (hx : firstLift U f x ≠ 0) :
    ∃ y ∈ BD S s.dir, ∃ v ∈ detB s.fine.toDomSeq, s.fine.ef v = S.ef y ∧
      x ∈ Blk s.fine.toDomSeq (s.fine.toDomSeq.sc v) v ∧
      ∃ p ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y, ‖firstLift U f x‖ ≤ ‖f p‖ := by
  obtain ⟨p, g, hg⟩ := s.exists_firstLift_apply U x
  have hfp : f p ≠ 0 := fun h ↦ hx (by rw [hg, h, Ad, mul_zero, zero_mul])
  let y := bc S.toDomSeq p
  have hy : y ∈ BD S s.dir := bc_mem_BD hD (hf hfp)
  have hp : p ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y := mem_blk_bc S p
  obtain ⟨v, hv, -⟩ := s.exists_fine_center ⟨y, hy⟩
  -- The field of a single datum with the value of `f` at `p` has the same lift at `x`.
  let Z := Ad (Wf S V y p) (f p)
  have hZ : ‖Z‖ = ‖f p‖ := SupportCont.opNorm_Ad_unitary (hWA y (BD_sub S s.dir hy) p) _
  have he : Qsd S V (Pi.single y Z) p = f p := by
    rw [GridMaps.Qsd_apply, Pi.single_eq_same, ← Ad_mul, inv_mul_cancel, Ad_one]
  have hlift : firstLift U f x = Qsd s.fine U (Pi.single v.1 Z) x := by
    rw [← s.firstLift_Qsd_single U hy hv Z, hg, hg, he]
  rw [hlift] at hx ⊢
  exact ⟨y, hy, v, v.2, hv, support_Qsd_single_subset v.1 Z hx, p, hp,
    (norm_Qsd_single_le (fun z _ ↦ hWB v v.2 z) Z x).trans_eq hZ⟩

/-! ### The transpose of the scalar Galerkin error -/

/-- The lift after the cut to run A's Dirichlet domain, the transpose of the cut average
(Supplement `lem:two-run-averages`(iii)). -/
def cutLift : A₀ →ₗ[ℂ] B₀ := firstLift U ∘ₗ piD s.dir

omit [NeZero N] in
theorem cutLift_apply (f : A₀) : s.cutLift U f = firstLift U (piD s.dir f) := rfl

/-- The cut lift sends the transposed average of a shared datum in run A to that of run B. -/
theorem cutLift_Qsd_single {y : Fine[S]} (hy : y ∈ BD S s.dir) {v : Fine[s.fine]}
    (hv : s.fine.ef v = S.ef y) (Z : Mat) :
    s.cutLift U (Qsd S V (Pi.single y Z)) = Qsd s.fine U (Pi.single v Z) := by
  rw [cutLift_apply, piD_Qsd_single hy, s.firstLift_Qsd_single U hy hv]

omit [NeZero N] in
/-- The cut lift is a right inverse of the cut average on run A's Dirichlet domain. -/
theorem restrictQpLinear_cutLift (f : A₀) :
    s.restrictQpLinear U (s.cutLift U f) = piD s.dir f := by
  exact (congrArg (piD s.dir) (firstQp_firstLift U (piD s.dir f))).trans
    (Set.indicator_eq_self.mpr Set.support_indicator_subset)

omit [NeZero N] in
theorem pairForm0_cutLift (f : A₀) (g : B₀) :
    pairForm0 (aC s.fine) (s.cutLift U f) g = pairForm0 (aC S) f (s.restrictQpLinear U g) := by
  exact (s.pairForm0_firstLift_fine U _ g).trans (pairForm0_piD _ _ _ _)

variable (hG : G.LieInput) (D : Set Fine[s.fine])

local notation "GA" => Gp S hG (fun _ ↦ True) logM V 1 s.dir
local notation "GB" => Gp s.fine hG (fun _ ↦ True) logM U 1 D
local notation "P" => s.restrictQpLinear U
local notation "L" => s.cutLift U
local notation "E" => s.scalarGalerkinError hG U D

/-- The transpose `𝔈ᵀ` of the scalar Galerkin error in Supplement `eq:delta-k-core`. -/
def scalarGalerkinErrorT : A₀ →ₗ[ℂ] B₀ := GB ∘ₗ L - L ∘ₗ GA

local notation "Et" => s.scalarGalerkinErrorT U hG D

omit [NeZero N] in
theorem scalarGalerkinErrorT_apply (f : A₀) : Et f = GB (L f) - L (GA f) := rfl

/-- The adjointness of the two errors for the pairings of the two runs (Supplement
`prop:data-operators`(ii)). -/
theorem pairForm0_scalarGalerkinError (g : B₀) (f : A₀) :
    pairForm0 (aC S) (E g) f = pairForm0 (aC s.fine) g (Et f) := by
  have hP (g : B₀) (f : A₀) :
      pairForm0 (aC S) (P g) f = pairForm0 (aC s.fine) g (L f) := by
    rw [SequenceSymmetry.pairForm0_symm, ← s.pairForm0_cutLift, SequenceSymmetry.pairForm0_symm]
  change pairForm0 (aC S) (P (GB g) - GA (P g)) f = _
  rw [scalarGalerkinErrorT_apply, map_sub, map_sub, LinearMap.sub_apply, hP, pairForm0_Gp,
    pairForm0_Gp, hP]

/-- The second product in Supplement `eq:delta-k-core` is the transpose of the first. -/
theorem pairForm0_scalarGalerkinError_comp (f g : A₀) :
    pairForm0 (aC S) ((E ∘ₗ L ∘ₗ GA) f) g = pairForm0 (aC S) f ((GA ∘ₗ P ∘ₗ Et) g) := by
  simp only [LinearMap.comp_apply]
  rw [pairForm0_scalarGalerkinError, pairForm0_cutLift, pairForm0_Gp]

/-- The sum of the three products in Supplement `eq:delta-k-core`, between the data maps. -/
theorem restrict_comp_sq_sub_eq (f : A₀) :
    P (GB (GB (L f))) - GA (GA f) = E (L (GA f)) + GA (P (Et f)) + E (Et f) := by
  have h : P ∘ₗ L ∘ₗ GA = GA :=
    LinearMap.ext fun f ↦ (s.restrictQpLinear_cutLift U _).trans (piD_Gp f)
  exact LinearMap.congr_fun (LinearMap.proj_comp_sq_sub_eq_defect_of_comp h
    (rfl : E = P ∘ₗ GB - GA ∘ₗ P) (rfl : Et = GB ∘ₗ L - L ∘ₗ GA)) f

/-- Supplement `eq:delta-k-core` at the entries of the shared data. -/
theorem blockSiteOp_sub_eq {y z : Fine[S]} (hy : y ∈ BD S s.dir) (hz : z ∈ BD S s.dir)
    (hD : WideDom s.fine D) {u v : Fine[s.fine]}
    (hu : s.fine.ef u = S.ef y) (hv : s.fine.ef v = S.ef z) (Z : Mat) :
    blockSiteOp hG s.fine D U (Pi.single v Z) u -
        blockSiteOp hG S s.dir V (Pi.single z Z) y =
      compressedDataOp hG s.dir V (E ∘ₗ L ∘ₗ GA + GA ∘ₗ P ∘ₗ Et + E ∘ₗ Et) (Pi.single z Z) y := by
  have hu' := s.mem_BD_fine hD hy hu
  have hv' := s.mem_BD_fine hD hz hv
  have hq := (s.cutLift_Qsd_single U hz hv (piProj hG Z)).symm
  have hB : blockSiteOp hG s.fine D U (Pi.single v Z) u = blockSiteCorner hG S s.dir
      (Qd S V (P (GB (GB (L (Qsd S V (Pi.single z (piProj hG Z)))))))) y := by
    change blockSiteCorner hG s.fine D (Qd s.fine U (GB (GB (Qsd s.fine U
      (blockSiteCorner hG s.fine D (Pi.single v Z)))))) u = _
    rw [blockSiteCorner_single hv', blockSiteCorner_apply, ite_eq_left hu', hq,
      s.Qd_fine_eq U hy hu, blockSiteCorner_apply, ite_eq_left hy]
  have hA : blockSiteOp hG S s.dir V (Pi.single z Z) y = blockSiteCorner hG S s.dir
      (Qd S V (GA (GA (Qsd S V (Pi.single z (piProj hG Z)))))) y := by
    rw [← blockSiteCorner_single hz]
    rfl
  rw [hB, hA, ← Pi.sub_apply, ← map_sub, ← map_sub, s.restrict_comp_sq_sub_eq,
    compressedDataOp_apply, blockSiteCorner_single hz]
  rfl

end Lattices.SeqDom.IsLocalShift

end CoreLean
