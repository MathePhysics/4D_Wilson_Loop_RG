module

public import CoreLean.WilsonLoop.Core.DataDefectBound
public import CoreLean.WilsonLoop.Core.DataKernelComparison
public import CoreLean.WilsonLoop.Core.ResidualBounds
import CoreLean.WilsonLoop.Core.RegularAverages
import CoreLean.WilsonLoop.Core.ResidualDifference
import CoreLean.WilsonLoop.Core.SourceMapLocality

/-!
# The defect of the scalar projections of two runs

Let `P_X = G'Q'ᵀCQ'G'` be the scalar projection of run X and let `Q'₁` be the cut block average of
run B. For a field `f` of run B and a field `e` of run A this file bounds
`P_A(Q'₁f + e) - Q'₁P_B f`. Each of the four terms of its expansion is a product of three kernels
with one small factor.

## Main definitions

* `restrictData`: the data of run B at the positions of the data of run A, the transpose of
  `extendData`.
* `dataInverseDefect`: the data inverse of run B less that of run A, extended by zero.

## Main statements

* `PsD_restrictQp_add_sub_eq`: the expansion into four terms.
* `HasPairRunBounds.comp_restrictQpLinear`: the cut average keeps the kernel bounds of run A.
* `HasPairRunBounds.hasBlockKernelBound_dataInverseDefect`: the kernel of the difference of the data
  inverses, on all data of run B.
* `norm_comp_three_le`: a product of three kernels with a small factor in any one place.
* `HasPairRunBounds.norm_projectionDefect_le`: the bound of the defect at a shared block.

## Implementation notes

The source splits the data of run B into those of run A and those on the extra shell. Here the
Galerkin error `𝔈` is applied to all data of run B. The operator `C^B - C^A` acts on all of them
too, with the weight one on the extra shell. So no term with a block `[C^B]₁₂` is needed.
`PsD_restrictQp_add_sub_eq` is thus the concrete counterpart of the abstract pair
`GaugeFixing.residual_sub_map_residual_eq` and `GaugeFixing.data_sub_fst_eq`, which expands the same
defect in the source's two lines, with the data split.

## References

Supplement `prop:form-defect`, `eq:projection-defect-core`, `eq:projection-defect-core-bound`,
`prop:data-operators`, `lem:two-run-averages`, `lem:shell-composition`.
-/

@[expose] public section

noncomputable section

open scoped Matrix.Norms.L2Operator

namespace CoreLean

open Lattices SequenceAverages SequenceOperators MultiscaleAverages SFBounds CriticalConcrete
  SmallFieldBlocks SmallFieldDecay PairConcrete WalkLocal WilsonLoop CompressedInverse Real

variable {S : SeqDom} {N : ℕ} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "logM" => fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ ↦ LogM (W : Mat)
local notation "Fine[" A "]" => Site (SequenceAverages.N0 A)

/-- An operator which reads its source on `D` has the same kernel bound for input blocks enlarged by
the complement of `D` (Supplement `prop:data-operators`). -/
theorem WilsonLoop.HasBlockKernelBound.union_compl {ι κ X Y E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] {a : ι → Set X} {b : κ → Set Y} {k : ι → κ → ℝ}
    {T : (Y → F) → X → E} {D : Set Y} (h : HasBlockKernelBound a b T k)
    (hread : ∀ f, T (D.indicator f) = T f) : HasBlockKernelBound a (fun w ↦ b w ∪ Dᶜ) T k := by
  intro y w x hx f hf M hM hfM
  have hs {z} (hz : D.indicator f z ≠ 0) : z ∈ b w := by
    obtain ⟨hD, hz⟩ := Set.indicator_apply_ne_zero.mp hz
    exact (hf hz).resolve_right fun h ↦ h hD
  rw [← hread]
  exact h hx (fun _ hz ↦ hs hz) hM fun z hz ↦
    (norm_indicator_le_norm_self f z).trans (hfM z (.inl hz))

/-- The data inverse reads only the retained data (Supplement `prop:data-operators`). -/
theorem WilsonLoop.blockSiteInverse_congr_of_eqOn [NeZero N] {hG : G.LieInput} {D : Set Fine[S]}
    {V : Config N (SequenceAverages.N0 S)} {f g : Form0 N (SequenceAverages.N0 S)}
    (h : ∀ y ∈ BD S D, f y = g y) :
    blockSiteInverse hG S D V f = blockSiteInverse hG S D V g := by
  have hc : blockSiteCorner hG S D f = blockSiteCorner hG S D g := by
    funext y
    rw [blockSiteCorner_apply, blockSiteCorner_apply]
    split_ifs with hy
    · rw [h y hy]
    · rfl
  rw [← blockSiteInverse_corner, mul_apply_eq_comp, mul_apply_eq_comp, hc]

namespace Lattices.SeqDom.IsLocalShift

variable (s : S.IsLocalShift)

/-! ### The data of the two runs -/

open Classical in
/-- The data of run B at the positions of the retained data of run A (Supplement
`prop:data-operators`(ii)). -/
def restrictData : Form0 N (SequenceAverages.N0 s.fine) →ₗ[ℂ] Form0 N (SequenceAverages.N0 S) where
  toFun f y := if h : y ∈ BD S s.dir then f (s.exists_fine_center ⟨y, h⟩).choose else 0
  map_add' f g := by
    funext y
    by_cases h : y ∈ BD S s.dir <;> simp [h]
  map_smul' c f := by
    funext y
    by_cases h : y ∈ BD S s.dir <;> simp [h]

theorem restrictData_apply {y : Fine[S]} (hy : y ∈ BD S s.dir) {v : Fine[s.fine]}
    (hv : s.fine.ef v = S.ef y) (f : Form0 N (SequenceAverages.N0 s.fine)) :
    s.restrictData f y = f v :=
  (dite_eq_left hy).trans (congrArg f
    (GridMaps.ef_inj ((s.exists_fine_center ⟨y, hy⟩).choose_spec.1.trans hv.symm)))

theorem restrictData_apply_of_notMem {y : Fine[S]} (hy : y ∉ BD S s.dir)
    (f : Form0 N (SequenceAverages.N0 s.fine)) : s.restrictData f y = 0 :=
  dite_eq_right hy

theorem restrictData_single {z : Fine[S]} (hz : z ∈ BD S s.dir) {v : Fine[s.fine]}
    (hv : s.fine.ef v = S.ef z) (Z : Mat) : s.restrictData (Pi.single v Z) = Pi.single z Z := by
  funext y
  by_cases hy : y ∈ BD S s.dir
  · obtain ⟨u, hu, -⟩ := s.exists_fine_center ⟨y, hy⟩
    rw [s.restrictData_apply hy hu]
    rcases eq_or_ne y z with rfl | hne
    · rw [show (u : Fine[s.fine]) = v from GridMaps.ef_inj (hu.trans hv.symm), Pi.single_eq_same,
        Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hne, Pi.single_eq_of_ne]
      intro h
      exact hne (GridMaps.ef_inj (hu.symm.trans ((congrArg s.fine.ef h).trans hv)))
  · rw [s.restrictData_apply_of_notMem hy, Pi.single_eq_of_ne]
    rintro rfl
    exact hy hz

theorem restrictData_single_of_notMem {v : Fine[s.fine]} (hv : s.fine.ef v ∉ dataSites S s.dir)
    (Z : Mat) : s.restrictData (Pi.single v Z) = 0 := by
  funext y
  by_cases hy : y ∈ BD S s.dir
  · obtain ⟨u, hu, -⟩ := s.exists_fine_center ⟨y, hy⟩
    rw [s.restrictData_apply hy hu, Pi.single_eq_of_ne, Pi.zero_apply]
    rintro rfl
    exact hv (hu ▸ Finset.mem_image_of_mem _ hy)
  · exact s.restrictData_apply_of_notMem hy _

/-- A retained datum of run B which is none of run A lies on the extra shell (Supplement
`def:two-local-sequences`(i)). -/
theorem formShell_eq_neg_one {D : Set Fine[s.fine]} (hD : WideDom s.fine D)
    {v : detB s.fine.toDomSeq} (hv : (v : Fine[s.fine]) ∈ BD s.fine D)
    (hvA : s.fine.ef v ∉ dataSites S s.dir) : s.formShell v = -1 := by
  classical
  have hE : s.fine.ef v ∉ s.E := fun h ↦ hvA <| by
    rw [← s.dataSites_filter_eq hD]
    exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hv, h⟩
  rw [s.formShell_eq, S.dataIndex_of_notMem _ hE]

variable [NeZero N] (hG : G.LieInput) (U : Config N (SequenceAverages.N0 s.fine))
  (D : Set Fine[s.fine])

local notation "V" => firstAverage (fun _ ↦ True) logM U
local notation "GA" => Gp S hG (fun _ ↦ True) logM V 1 s.dir
local notation "GB" => Gp s.fine hG (fun _ ↦ True) logM U 1 D
local notation "P" => s.restrictQpLinear U
local notation "E" => s.scalarGalerkinError hG U D
local notation "CA" => blockSiteInverse hG S s.dir V
local notation "CB" => blockSiteInverse hG s.fine D U

/-- The difference `C^B - C^A` of the data inverses of Supplement `eq:projection-defect-core`, where
the one of run A is extended by zero to the data of run B. -/
def dataInverseDefect :
    Form0 N (SequenceAverages.N0 s.fine) →ₗ[ℂ] Form0 N (SequenceAverages.N0 s.fine) :=
  CB - s.extendData ∘ₗ CA ∘ₗ s.restrictData

theorem dataInverseDefect_apply (f : Form0 N (SequenceAverages.N0 s.fine)) :
    s.dataInverseDefect hG U D f = CB f - s.extendData (CA (s.restrictData f)) := rfl

/-- The cut average of the transposed averages of the shared data is the transposed average of run A
(Supplement `lem:two-run-averages`(i), (iii)). -/
theorem restrictQpLinear_Qsd_extendData {c : Form0 N (SequenceAverages.N0 S)}
    (hc : blockSiteCorner hG S s.dir c = c) :
    P (Qsd s.fine U (s.extendData c)) = s.dir.indicator (Qsd S V c) := by
  change _ = piD s.dir (Qsd S V c)
  rw [← s.restrictQpLinear_cutLift U]
  congr 1
  rw [← sum_single_of_blockSiteCorner hc]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  obtain ⟨v, hv, -⟩ := s.exists_fine_center ⟨z, hz⟩
  rw [s.extendData_single hz hv, s.cutLift_Qsd_single U hz hv]

/-- **The defect of the scalar projections** (Supplement `eq:projection-defect-core`): with the
Galerkin error `𝔈 = Q'₁G'^B - G'^A Q'₁`, the difference `P_A(Q'₁f + e) - Q'₁P_B f` has one term for
`e`, two for `𝔈` and one for the difference of the data inverses. -/
theorem PsD_restrictQp_add_sub_eq (f : Form0 N (SequenceAverages.N0 s.fine))
    (e : Form0 N (SequenceAverages.N0 S)) :
    PsD S hG (fun _ ↦ True) logM V 1 s.dir (P f + e) -
        P (PsD s.fine hG (fun _ ↦ True) logM U 1 D f) =
      GA (Qsd S V (CA (Qd S V (GA e)))) - GA (Qsd S V (CA (Qd S V (E f)))) -
        E (Qsd s.fine U (CB (Qd s.fine U (GB f)))) -
        GA (P (Qsd s.fine U (s.dataInverseDefect hG U D (Qd s.fine U (GB f))))) := by
  have hE (g) : P (GB g) = E g + GA (P g) := (sub_add_cancel _ _).symm
  -- The data of run A for the averaged field are the restricted data of run B.
  have hdata : CA (s.restrictData (Qd s.fine U (GB f))) =
      CA (Qd S V (E f)) + CA (Qd S V (GA (P f))) := by
    rw [← map_add, ← map_add, ← hE]
    refine blockSiteInverse_congr_of_eqOn fun y hy ↦ ?_
    obtain ⟨v, hv, -⟩ := s.exists_fine_center ⟨y, hy⟩
    rw [s.restrictData_apply hy hv, s.Qd_fine_eq U hy hv]
  have hshared (g) : GA (P (Qsd s.fine U (s.extendData (CA g)))) = GA (Qsd S V (CA g)) := by
    have hc := LinearMap.congr_fun (blockSiteCorner_inverse hG S s.dir V) g
    rw [mul_apply_eq_comp] at hc
    rw [s.restrictQpLinear_Qsd_extendData hG U hc, Gp_indicator]
  rw [PsD_apply_eq_site, PsD_apply_eq_site, hE (Qsd s.fine U _), dataInverseDefect_apply]
  simp only [map_sub, map_add, hshared, hdata]
  abel

/-! ### The kernels -/

variable {s hG U D} {δ δ' β r C C₂ F : ℝ}

omit [NeZero N] in
/-- The Galerkin error in the indices of run B, with the weight of the output shell
(Supplement `eq:scalar-galerkin-bound`). -/
theorem HasScalarGalerkinBound.hasBlockKernelBound_shared
    (h : s.HasScalarGalerkinBound hG U D β δ F) (hF : 0 ≤ F) (hδ : δ' ≤ δ / 3) :
    HasBlockKernelBound (fun i ↦ blockUnion S (s.sharedCenters i))
      (fun i : detB s.fine.toDomSeq ↦ blockUnion s.fine {(i : Fine[s.fine])}) E
      (fun i w ↦ F * shellWeight S.L β (s.formShell i) * s.formSpacing i ^ 2 *
        exp (-(δ' * s.formDist i w))) := by
  rintro i w x ⟨y, ⟨hy, hyi⟩, hx⟩ f hf M hM hfM
  simp only [← s.fineSites_eq_blockUnion] at hf hfM
  refine (h (y := ⟨y, hy⟩) (w := w) hx hf hM hfM).trans ?_
  obtain ⟨v, hv, hsc, hsp⟩ := s.exists_fine_center ⟨y, hy⟩
  obtain rfl : i = v := Subtype.ext (GridMaps.ef_inj (hyi.symm.trans hv.symm))
  have hd : s.formDist i w = S.toContSeq.dd (S.ef y) (s.fine.ef w) := by rw [formDist, hyi]
  have hd₀ := s.isShellDist_form.nonneg i w
  simp only [hsc, hsp, shellWeight_of_nonneg (Nat.cast_nonneg _), Int.cast_natCast, ← hd]
  gcongr

omit [NeZero N] in
/-- The cut average at a site of the Dirichlet domain of run A (Supplement
`def:two-local-sequences`(iv)). -/
theorem restrictQpLinear_apply_cast {y : Site (nn (hS S) S.mT (S.k + 1) 1)}
    (hy : y.cast (nn_succ_succ (hS S) S.mT S.k 0) ∈ s.dir)
    (f : Form0 N (SequenceAverages.N0 s.fine)) :
    P f (y.cast (nn_succ_succ (hS S) S.mT S.k 0)) = QpStep (hS S) S.mT (S.k + 1) 0 U f y :=
  (Set.indicator_of_mem hy _).trans
    (Form0.castₗ_apply_cast (nn_succ_succ (hS S) S.mT S.k 0) _ _)

omit [NeZero N] in
theorem restrictQpLinear_apply_of_notMem {x : Fine[S]} (hx : x ∉ s.dir)
    (f : Form0 N (SequenceAverages.N0 s.fine)) : P f x = 0 :=
  Set.indicator_of_notMem hx _

section

variable (hgeo : ∀ y : Site (nn (hS S) S.mT (S.k + 1) 1),
  y.cast (nn_succ_succ (hS S) S.mT S.k 0) ∈ s.dir →
    BlockHolonomies.RegB (up (hS S) S.mT (S.k + 1) 0 y) (hS S) ⊆ D)
include hgeo

omit [NeZero N] in
/-- The cut average reads only the Dirichlet domain of run B (Supplement
`prop:data-operators`(i)). -/
theorem restrictQpLinear_indicator (f : Form0 N (SequenceAverages.N0 s.fine)) :
    P (D.indicator f) = P f := by
  funext x
  by_cases hx : x ∈ s.dir
  swap
  · rw [restrictQpLinear_apply_of_notMem hx, restrictQpLinear_apply_of_notMem hx]
  obtain ⟨y, rfl⟩ := (Site.castEquiv (nn_succ_succ (hS S) S.mT S.k 0)).surjective x
  rw [Site.castEquiv_apply] at hx ⊢
  rw [restrictQpLinear_apply_cast hx, restrictQpLinear_apply_cast hx]
  exact QpStep_apply_congr U fun v hv ↦ Set.indicator_of_mem (hgeo y hx
    ⟨v, fun i ↦ abs_le.mp (hv i), rfl⟩) _

/-- The Galerkin error reads only the Dirichlet domain of run B (Supplement
`prop:data-operators`(i)). -/
theorem scalarGalerkinError_indicator (f : Form0 N (SequenceAverages.N0 s.fine)) :
    E (D.indicator f) = E f := by
  change P (GB _) - GA (P _) = P (GB _) - GA (P _)
  rw [Gp_indicator, restrictQpLinear_indicator hgeo]

end

namespace HasPairRunBounds

variable (h : HasPairRunBounds s hG U D r C)
include h

/-- The sites of run B over a site of a shared block lie in the same block (Supplement
`def:two-local-sequences`(i)). -/
theorem mem_fineSites_of_mem_regB {w : detB s.fine.toDomSeq}
    {y : Site (nn (hS S) S.mT (S.k + 1) 1)}
    (hy : y.cast (nn_succ_succ (hS S) S.mT S.k 0) ∈ s.sharedSites w) {z : Fine[s.fine]}
    (hz : z ∈ BlockHolonomies.RegB (up (hS S) S.mT (S.k + 1) 0 y) (hS S)) : z ∈ s.fineSites w := by
  -- Lift the field which is one at the given site and zero elsewhere.
  let f : Form0 N (SequenceAverages.N0 S) := Pi.single (y.cast (nn_succ_succ (hS S) S.mT S.k 0)) 1
  have hdir := (s.mem_dir_and_up_mem_fineSites hy).1
  have hf : Function.support f ⊆ s.dir :=
    Pi.support_single_subset.trans (Set.singleton_subset_iff.mpr hdir)
  obtain ⟨p, hp, rfl⟩ := hz
  obtain ⟨q, rfl⟩ := BlockPaths.offP_surj (hS S) hp
  have hne : firstLift U f
      (LatticePaths.ofs (up (hS S) S.mT (S.k + 1) 0 y) (BlockPaths.offP (hS S) q)) ≠ 0 := by
    have hy₁ : (Form0.castₗ (nn_succ_succ (hS S) S.mT S.k 0)).symm f y = 1 := Pi.single_eq_same _ _
    refine ne_of_eq_of_ne ((blockLift_apply_ofs (Nat.succ_pos _) U _ y q).trans
      (congrArg (Ad _) hy₁)) ?_
    rw [Ad, mul_one, ← Units.val_mul, mul_inv_cancel]
    exact one_ne_zero
  obtain ⟨y', hy', v, hv, hvy, hzv, p', hp', hle⟩ :=
    s.exists_block_of_firstLift_ne_zero h.wide_dir h.unitary_coarse h.unitary_fine hf hne
  have hp₀ : p' = y.cast (nn_succ_succ (hS S) S.mT S.k 0) := by
    by_contra hp₀
    rw [show f p' = 0 from Pi.single_eq_of_ne hp₀ _, norm_zero] at hle
    exact hne (norm_le_zero_iff.mp hle)
  obtain ⟨y'', hy'', hw, hyy⟩ := hy
  have e : y' = y'' := (bc_of_mem_blk S.toDomSeq (BD_sub S s.dir hy') (hp₀ ▸ hp')).symm.trans
    (bc_of_mem_blk S.toDomSeq (BD_sub S s.dir hy'') hyy)
  obtain rfl : v = w := GridMaps.ef_inj (hvy.trans ((congrArg S.ef e).trans hw))
  exact hzv

/-- An operator of run A after the cut average: the average maps each block of run B to the same
block of run A and does not increase the supremum (Supplement `eq:projection-defect-core`, “up to
block averages”). -/
theorem comp_restrictQpLinear
    (hgeo : ∀ y : Site (nn (hS S) S.mT (S.k + 1) 1),
      y.cast (nn_succ_succ (hS S) S.mT S.k 0) ∈ s.dir →
        BlockHolonomies.RegB (up (hS S) S.mT (S.k + 1) 0 y) (hS S) ⊆ D)
    (ht : ∀ y : Site (nn (hS S) S.mT (S.k + 1) 1),
      y.cast (nn_succ_succ (hS S) S.mT S.k 0) ∈ s.dir →
        ∀ p, RelativeAverage.trans U (up (hS S) S.mT (S.k + 1) 0 y) (hS S) p ∈ G.carrier)
    {ι : Type*} {b : ι → Set Fine[S]} {k : ι → detB s.fine.toDomSeq → ℝ}
    {T : Form0 N (SequenceAverages.N0 S) →ₗ[ℂ] Form0 N (SequenceAverages.N0 S)}
    (hT : HasBlockKernelBound b (fun i ↦ blockUnion S (s.sharedCenters i) ∪ s.dirᶜ) T k) :
    HasBlockKernelBound b
      (fun i : detB s.fine.toDomSeq ↦ blockUnion s.fine {(i : Fine[s.fine])} ∪ Dᶜ)
      (T ∘ₗ P) k := by
  intro i j x hx f hf M hM hfM
  have hval (q) (hq : q ∈ D) : ‖f q‖ ≤ M := by
    by_cases h₀ : f q = 0
    · rwa [h₀, norm_zero]
    · exact hfM q (hf h₀)
  refine hT hx (fun z hz ↦ ?_) hM fun z _ ↦ ?_
  · by_cases hzD : z ∈ s.dir
    swap
    · exact .inr hzD
    obtain ⟨y, rfl⟩ := (Site.castEquiv (nn_succ_succ (hS S) S.mT S.k 0)).surjective z
    rw [Site.castEquiv_apply] at hz hzD ⊢
    obtain ⟨w, hw⟩ := s.exists_mem_sharedSites hzD
    suffices hwj : w = j from .inl (by rwa [← s.sharedSites_eq_blockUnion, ← hwj])
    by_contra hwj
    refine hz ((restrictQpLinear_apply_cast hzD f).trans ?_)
    refine (QpStep_apply_congr (l' := 0) U fun v hv ↦ ?_).trans (congrFun (map_zero _) y)
    have hp : LatticePaths.ofs (up (hS S) S.mT (S.k + 1) 0 y) v ∈
        BlockHolonomies.RegB (up (hS S) S.mT (S.k + 1) 0 y) (hS S) :=
      ⟨v, fun i ↦ abs_le.mp (hv i), rfl⟩
    by_contra hne
    have h₁ := (hf hne).resolve_right fun hn ↦ hn (hgeo y hzD hp)
    rw [← s.fineSites_eq_blockUnion] at h₁
    exact hwj (Subtype.ext ((bc_of_mem_blk s.fine.toDomSeq w.2
      (h.mem_fineSites_of_mem_regB hw hp)).symm.trans (bc_of_mem_blk s.fine.toDomSeq j.2 h₁)))
  · by_cases hzD : z ∈ s.dir
    swap
    · rw [restrictQpLinear_apply_of_notMem hzD, norm_zero]
      exact hM
    obtain ⟨y, rfl⟩ := (Site.castEquiv (nn_succ_succ (hS S) S.mT S.k 0)).surjective z
    rw [Site.castEquiv_apply] at hzD ⊢
    rw [restrictQpLinear_apply_cast hzD]
    exact norm_QpStep_le_of_isU_trans (fun p ↦ G.unitary _ (ht y hzD p)) fun p ↦
      hval _ (hgeo y hzD ⟨_, BlockPaths.offP_inM _ p, rfl⟩)

/-- The difference of the data inverses reads only the retained data of run B (Supplement
`prop:data-operators`(ii)). -/
theorem dataInverseDefect_congr {f g : Form0 N (SequenceAverages.N0 s.fine)}
    (hfg : ∀ z ∈ BD s.fine D, f z = g z) :
    s.dataInverseDefect hG U D f = s.dataInverseDefect hG U D g := by
  rw [dataInverseDefect_apply, dataInverseDefect_apply, blockSiteInverse_congr_of_eqOn hfg]
  congr 3
  funext y
  by_cases hy : y ∈ BD S s.dir
  · obtain ⟨v, hv, -⟩ := s.exists_fine_center ⟨y, hy⟩
    rw [s.restrictData_apply hy hv, s.restrictData_apply hy hv, hfg _ (s.mem_BD_fine h.wide hy hv)]
  · rw [s.restrictData_apply_of_notMem hy, s.restrictData_apply_of_notMem hy]

/-- The entries of the difference of the data inverses at the retained data of run B (Supplement
`eq:data-defect-core`, `eq:projection-defect-core`). Two shared data have the weight of the lower
shell. If one of the data lies on the extra shell, its weight is one and the bound of `C^B` is
enough. -/
theorem norm_dataInverseDefect_single_le (hdata : s.HasDataDefectBound hG U D δ β C₂)
    (hC : 0 ≤ C) (hC₂ : 0 ≤ C₂) (hδ : 0 ≤ δ) (hr : δ / 27 ≤ r) {i j : detB s.fine.toDomSeq}
    (hi : (i : Fine[s.fine]) ∈ BD s.fine D) (hj : (j : Fine[s.fine]) ∈ BD s.fine D) (Z : Mat) :
    ‖s.dataInverseDefect hG U D (Pi.single (j : Fine[s.fine]) Z) i‖ ≤
      (C + C₂) * (shellWeight S.L β (s.formShell i) + shellWeight S.L β (s.formShell j)) /
        s.formSpacing i ^ 4 * exp (-(δ / 27 * s.formDist i j)) * ‖Z‖ := by
  have hL₁ : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hw (v : detB s.fine.toDomSeq) : 0 < shellWeight S.L β (s.formShell v) :=
    shellWeight_pos (by linarith)
  have hℓ : 0 < s.formSpacing i := SeqDom.sp_pos S.Lpos _
  have hwi := hw i
  have hwj := hw j
  by_cases hshared : s.fine.ef i ∈ dataSites S s.dir ∧ s.fine.ef j ∈ dataSites S s.dir
  · obtain ⟨⟨y, hy, hyi⟩, ⟨z, hz, hzj⟩⟩ := hshared.imp Finset.mem_image.mp Finset.mem_image.mp
    have hshell {u : detB s.fine.toDomSeq} {t} (ht : t ∈ BD S s.dir) (he : S.ef t = s.fine.ef u) :
        s.formShell u = S.toDomSeq.sc t ∧ s.formSpacing u = sp S.L S.k (S.toDomSeq.sc t) := by
      obtain ⟨v, hv, hsc, hsp⟩ := s.exists_fine_center ⟨t, ht⟩
      obtain rfl : u = v := Subtype.ext (GridMaps.ef_inj (he.symm.trans hv.symm))
      exact ⟨hsc, hsp⟩
    obtain ⟨hi₁, hi₂⟩ := hshell hy hyi
    have hj₁ := (hshell hz hzj).1
    rw [dataInverseDefect_apply, Pi.sub_apply, s.restrictData_single hz hzj.symm,
      s.extendData_apply hy hyi.symm]
    refine (hdata y hy z hz i j hyi.symm hzj.symm Z).trans ?_
    have hd : S.dF y z = s.formDist i j := by rw [formDist, ← hyi, ← hzj]; rfl
    have hmin : (S.L : ℝ) ^ (-β * (min (S.toDomSeq.sc y) (S.toDomSeq.sc z) : ℕ)) ≤
        shellWeight S.L β (s.formShell i) + shellWeight S.L β (s.formShell j) := by
      rw [hi₁, hj₁, shellWeight_of_nonneg (Nat.cast_nonneg _),
        shellWeight_of_nonneg (Nat.cast_nonneg _), Int.cast_natCast, Int.cast_natCast]
      rcases min_choice (S.toDomSeq.sc y) (S.toDomSeq.sc z) with h | h <;> rw [h]
      · exact le_add_of_nonneg_right (by positivity)
      · exact le_add_of_nonneg_left (by positivity)
    rw [hd, ← hi₂]
    gcongr
    exact le_add_of_nonneg_left hC
  · have h₀ : s.extendData (CA (s.restrictData (Pi.single (j : Fine[s.fine]) Z))) i = 0 := by
      rcases not_and_or.mp hshared with hi' | hj'
      · exact s.extendData_apply_of_notMem hi' _
      · rw [s.restrictData_single_of_notMem hj', map_zero, map_zero, Pi.zero_apply]
    have hone : 1 ≤ shellWeight S.L β (s.formShell i) + shellWeight S.L β (s.formShell j) := by
      have extra {v : detB s.fine.toDomSeq} (hv : (v : Fine[s.fine]) ∈ BD s.fine D)
          (hv' : s.fine.ef v ∉ dataSites S s.dir) : shellWeight S.L β (s.formShell v) = 1 :=
        shellWeight_of_nonpos (by rw [s.formShell_eq_neg_one h.wide hv hv']; norm_num)
      rcases not_and_or.mp hshared with hi' | hj'
      · rw [extra hi hi']; linarith
      · rw [extra hj hj']; linarith
    rw [dataInverseDefect_apply, Pi.sub_apply, h₀, sub_zero]
    refine (h.fine.data i i.2 j j.2 Z).trans ?_
    have hd := s.formDist_le i j
    have hd₁ : δ / 27 * s.formDist i j ≤ r * s.fine.dF i j :=
      mul_le_mul hr hd (s.isShellDist_form.nonneg i j) ((by positivity : 0 ≤ δ / 27).trans hr)
    rw [inv_pow, ← div_eq_mul_inv]
    have hCC : C ≤ (C + C₂) * (shellWeight S.L β (s.formShell i) +
        shellWeight S.L β (s.formShell j)) := by nlinarith
    change C / s.formSpacing i ^ 4 * _ * _ ≤ _ / s.formSpacing i ^ 4 * _ * _
    gcongr

/-- **The difference of the data inverses as a kernel on all data of run B** (Supplement
`eq:data-defect-core`, `eq:projection-defect-core`), with the weights of the two blocks. -/
theorem hasBlockKernelBound_dataInverseDefect (hdata : s.HasDataDefectBound hG U D δ β C₂)
    (hC : 0 ≤ C) (hC₂ : 0 ≤ C₂) (hδ : 0 ≤ δ) (hr : δ / 27 ≤ r) :
    HasBlockKernelBound
      (fun i : detB s.fine.toDomSeq ↦ blockUnion s.fine {(i : Fine[s.fine])} ∪ Dᶜ)
      (fun i : detB s.fine.toDomSeq ↦ blockUnion s.fine {(i : Fine[s.fine])} ∪ Dᶜ)
      (s.dataInverseDefect hG U D)
      (fun z v ↦ (C + C₂) *
        (shellWeight S.L β (s.formShell z) + shellWeight S.L β (s.formShell v)) /
          s.formSpacing z ^ 4 * exp (-(δ / 27 * s.formDist z v))) := by
  intro i j x hx f hf M hM hfM
  have hL₁ : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hw (v : detB s.fine.toDomSeq) : 0 < shellWeight S.L β (s.formShell v) :=
    shellWeight_pos (by linarith)
  have hℓ : 0 < s.formSpacing i := SeqDom.sp_pos S.Lpos _
  have hwi := hw i
  have hwj := hw j
  have hrhs : 0 ≤ (C + C₂) * (shellWeight S.L β (s.formShell i) +
      shellWeight S.L β (s.formShell j)) / s.formSpacing i ^ 4 *
        exp (-(δ / 27 * s.formDist i j)) * M := by positivity
  have mem_D {z} (hz : z ∈ BD s.fine D) : z ∈ D := ((GridMaps.mem_BD_iff s.fine D z).mp hz).mem
  by_cases hxB : x ∈ BD s.fine D
  swap
  · have h₁ : CB f x = 0 := by
      rw [← blockSiteCorner_inverse, mul_apply_eq_comp, blockSiteCorner_apply, ite_eq_right hxB]
    have h₂ : s.fine.ef x ∉ dataSites S s.dir := fun hx' ↦ by
      obtain ⟨z, hz, he⟩ := Finset.mem_image.mp (s.dataSites_subset h.wide hx')
      exact hxB (GridMaps.ef_inj he ▸ hz)
    rw [dataInverseDefect_apply, Pi.sub_apply, h₁, s.extendData_apply_of_notMem h₂, sub_zero,
      norm_zero]
    exact hrhs
  obtain rfl : x = i := (s.isBlockIndex_fine D).eq_of_mem_detB
    (hx.resolve_right fun h ↦ h (mem_D hxB)) (BD_sub s.fine D hxB) rfl
  have hj : (j : Fine[s.fine]) ∈ blockUnion s.fine {(j : Fine[s.fine])} :=
    ⟨j, rfl, by simpa only [bc_of_detB s.fine j.2] using mem_blk_bc s.fine (j : Fine[s.fine])⟩
  have hfj : s.dataInverseDefect hG U D f =
      s.dataInverseDefect hG U D (Pi.single (j : Fine[s.fine]) (f j)) := by
    refine h.dataInverseDefect_congr fun z hz ↦ ?_
    rcases eq_or_ne z j with rfl | hzj
    · rw [Pi.single_eq_same]
    rw [Pi.single_eq_of_ne hzj]
    by_contra hne
    exact hzj ((s.isBlockIndex_fine D).eq_of_mem_detB
      ((hf hne).resolve_right fun h ↦ h (mem_D hz)) (BD_sub s.fine D hz) rfl)
  rw [hfj]
  by_cases hjB : (j : Fine[s.fine]) ∈ BD s.fine D
  swap
  · rw [h.dataInverseDefect_congr (g := 0) fun z hz ↦ Pi.single_eq_of_ne
      (by rintro rfl; exact hjB hz) _, map_zero, Pi.zero_apply, norm_zero]
    exact hrhs
  exact (h.norm_dataInverseDefect_single_le hdata hC hC₂ hδ hr hxB hjB _).trans
    (mul_le_mul_of_nonneg_left (hfM j (.inl hj)) (by positivity))

end HasPairRunBounds

/-! ### The bound of the defect -/

omit [NeZero N] in
variable (s) in
/-- A product of three kernels with the powers `2, -4, 2` of the spacings, where one of the four
coefficients has the weight of its shell: the weight passes to the output block (Supplement
`lem:shell-composition`, `eq:projection-defect-core-bound`). -/
theorem norm_comp_three_le {X₀ X₁ X₂ X₃ : Type*} {b₀ : detB s.fine.toDomSeq → Set X₀}
    {b₁ : detB s.fine.toDomSeq → Set X₁} {b₂ : detB s.fine.toDomSeq → Set X₂}
    {b₃ : detB s.fine.toDomSeq → Set X₃} {T₁ : (X₀ → Mat) →ₗ[ℂ] (X₁ → Mat)}
    {T₂ : (X₁ → Mat) →ₗ[ℂ] (X₂ → Mat)} {T₃ : (X₂ → Mat) →ₗ[ℂ] (X₃ → Mat)}
    {k₀ k₁ k₃ u : detB s.fine.toDomSeq → ℝ} {k₂ : detB s.fine.toDomSeq → detB s.fine.toDomSeq → ℝ}
    {δ₀ K : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) (hδ₀ : δ₀ ∈ Set.Ioc (0 : ℝ) 1)
    (hlog : 4 * log S.L ≤ δ₀ / 81 * S.toContSeq.RM)
    (hRM : summationR1 S.L (1 / 3) (δ₀ / 27) ≤ S.toContSeq.RM)
    (h₃ : HasBlockKernelBound b₃ b₂ T₃
      (fun i z ↦ k₃ i * s.formSpacing i ^ 2 * exp (-(δ₀ / 27 * s.formDist i z))))
    (h₂ : HasBlockKernelBound b₂ b₁ T₂
      (fun z v ↦ k₂ z v / s.formSpacing z ^ 4 * exp (-(δ₀ / 27 * s.formDist z v))))
    (h₁ : HasBlockKernelBound b₁ b₀ T₁
      (fun v w ↦ k₁ v * s.formSpacing v ^ 2 * exp (-(δ₀ / 27 * s.formDist v w))))
    (hb₂ : ∀ t, ∃ z, t ∈ b₂ z) (hb₁ : ∀ t, ∃ v, t ∈ b₁ v) (hb₀ : ∀ t, ∃ w, t ∈ b₀ w)
    (hk₃ : ∀ i, 0 ≤ k₃ i) (hk₂ : ∀ z v, 0 ≤ k₂ z v) (hk₁ : ∀ v, 0 ≤ k₁ v) (hk₀ : ∀ w, 0 ≤ k₀ w)
    (hu : ∀ w, 0 ≤ u w) {f : X₀ → Mat} (hf : ∀ w, ∀ t ∈ b₀ w, ‖f t‖ ≤ k₀ w * u w) (hK : 0 ≤ K)
    {i : detB s.fine.toDomSeq} (hi : 0 ≤ s.formShell i)
    (hsmall : ∀ z v w, k₃ i * k₂ z v * k₁ v * k₀ w ≤
      K * (shellWeight S.L β (s.formShell i) + shellWeight S.L β (s.formShell z) +
        shellWeight S.L β (s.formShell v) + shellWeight S.L β (s.formShell w)))
    {x : X₃} (hx : x ∈ b₃ i) :
    ‖T₃ (T₂ (T₁ f)) x‖ ≤ 4 * K * (S.L : ℝ) ^ (3 * (3 + β)) *
      (2 * (S.L : ℝ) ^ 4 * summationC1 S.L (1 / 3) (δ₀ / 27)) ^ 3 *
        shellWeight S.L β (s.formShell i) *
          weightedShellNorm s.formDist s.formSpacing (δ₀ / 81) u i := by
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hL₀ : (0 : ℝ) < S.L := by linarith
  have hsum (v) : ∑ j, exp (-(δ₀ / 81 * s.formDist v j)) ≤
      2 * (S.L : ℝ) ^ 4 * summationC1 S.L (1 / 3) (δ₀ / 27) := by
    have := s.sum_formDist_le (r := δ₀ / 27) (by linarith [hδ₀.1]) (by linarith [hδ₀.2]) hRM v
    rwa [show 1 / 3 * (δ₀ / 27) = δ₀ / 81 by ring] at this
  refine h₃.norm_comp_three_le_weightedShellNorm (k₃ := fun i _ ↦ k₃ i) (k₁ := fun v _ ↦ k₁ v)
    (C := 4 * K) s.isShellDist_form hL (eta_pos S.Lpos) s.formSpacing_eq hβ.1 hδ₀.1.le
    le_rfl ((mul_le_mul_of_nonneg_right (by linarith [hβ.2]) (log_nonneg hL)).trans hlog) hsum
    h₂ h₁ hb₂ hb₁ hb₀ (fun _ ↦ hk₃ i) hk₂ (fun v _ ↦ hk₁ v) hk₀ hu hf (by positivity) hi
    (fun z v w ↦ (hsmall z v w).trans ?_) hx
  let m (j) : ℝ := s.formShell j
  let R := |m i - m z| + |m z - m v| + |m v - m w|
  have weight (j) (hj : |m i - m j| ≤ R) : shellWeight S.L β (s.formShell j) ≤
      (S.L : ℝ) ^ (-β * m i) * (S.L : ℝ) ^ (β * R) :=
    (shellWeight_le hL hβ.1 _ (s.formShell i)).trans (mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_exponent_le hL (mul_le_mul_of_nonneg_left hj hβ.1)) (by positivity))
  have h₁ := abs_nonneg (m i - m z)
  have h₂ := abs_nonneg (m z - m v)
  have h₃ := abs_nonneg (m v - m w)
  have h₄ := abs_sub_le (m i) (m z) (m v)
  have h₅ := abs_sub_le (m i) (m v) (m w)
  refine (mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add
    (weight i (by rw [sub_self, abs_zero]; positivity)) (weight z (by unfold R; linarith)))
    (weight v (by unfold R; linarith))) (weight w (by unfold R; linarith))) hK).trans_eq ?_
  ring

/-- The constant of the defect of the two projections (Supplement
`eq:projection-defect-core-bound`), for the constants `C` of the scalar operators, `F` of the
Galerkin error and `C₂` of the data defect, at the rate `δ₀`. -/
def projectionDefectConst (N L : ℕ) (β C F C₂ δ₀ : ℝ) : ℝ :=
  16 * (√N * C + F + C₂) ^ 3 * (L : ℝ) ^ (3 * (3 + β)) *
    (2 * (L : ℝ) ^ 4 * summationC1 L (1 / 3) (δ₀ / 27)) ^ 3

theorem projectionDefectConst_nonneg (N L : ℕ) (β δ₀ : ℝ) (hC : 0 ≤ C) (hF : 0 ≤ F)
    (hC₂ : 0 ≤ C₂) : 0 ≤ projectionDefectConst N L β C F C₂ δ₀ := by
  have := summationC1_nonneg L (1 / 3) (δ₀ / 27)
  unfold projectionDefectConst
  positivity

/-- **The defect of the scalar projections at a shared block** (Supplement
`eq:projection-defect-core-bound`): for a source `f` of run B and a source `e` of run A with the
weight `ϖ`, the difference `P_A(Q'₁f + e) - Q'₁P_B f` has the weight `ϖ` of the output shell. -/
theorem HasPairRunBounds.norm_projectionDefect_le (h : HasPairRunBounds s hG U D r C)
    {δ₀ δ₁ K : ℝ} (hC : 0 ≤ C) (hF : 0 ≤ F) (hC₂ : 0 ≤ C₂)
    (hE : s.HasScalarGalerkinBound hG U D β δ₁ F) (hdata : s.HasDataDefectBound hG U D δ₀ β C₂)
    (hgeo : ∀ y : Site (nn (hS S) S.mT (S.k + 1) 1),
      y.cast (nn_succ_succ (hS S) S.mT S.k 0) ∈ s.dir →
        BlockHolonomies.RegB (up (hS S) S.mT (S.k + 1) 0 y) (hS S) ⊆ D)
    (ht : ∀ y : Site (nn (hS S) S.mT (S.k + 1) 1),
      y.cast (nn_succ_succ (hS S) S.mT S.k 0) ∈ s.dir →
        ∀ p, RelativeAverage.trans U (up (hS S) S.mT (S.k + 1) 0 y) (hS S) p ∈ G.carrier)
    (hβ : β ∈ Set.Icc (0 : ℝ) 1) (hδ₀ : δ₀ ∈ Set.Ioc (0 : ℝ) 1) (hr : δ₀ / 27 ≤ r)
    (hδ₁ : δ₀ / 27 ≤ δ₁ / 3) (hlog : 4 * log S.L ≤ δ₀ / 81 * S.toContSeq.RM)
    (hRM : summationR1 S.L (1 / 3) (δ₀ / 27) ≤ S.toContSeq.RM)
    {u : detB s.fine.toDomSeq → ℝ} (hK : 0 ≤ K) (hu : ∀ w, 0 ≤ u w)
    {f : Form0 N (SequenceAverages.N0 s.fine)} {e : Form0 N (SequenceAverages.N0 S)}
    (hf : ∀ w, ∀ x ∈ s.fineSites w, x ∈ D → ‖f x‖ ≤ K * u w)
    (he : ∀ w, ∀ x ∈ s.sharedSites w, ‖e x‖ ≤ K * shellWeight S.L β (s.formShell w) * u w)
    {i : detB s.fine.toDomSeq} {x : Fine[S]} (hx : x ∈ s.sharedSites i) :
    ‖PsD S hG (fun _ ↦ True) logM V 1 s.dir (P f + e) x -
        P (PsD s.fine hG (fun _ ↦ True) logM U 1 D f) x‖ ≤
      K * projectionDefectConst N S.L β C F C₂ δ₀ * shellWeight S.L β (s.formShell i) *
        weightedShellNorm s.formDist s.formSpacing (δ₀ / 81) u i := by
  have hN : 1 ≤ √(N : ℝ) := one_le_sqrt.mpr (by exact_mod_cast NeZero.one_le)
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hρ : 0 ≤ δ₀ / 27 := by linarith [hδ₀.1]
  have hℓ (v) : 0 < s.formSpacing v := SeqDom.sp_pos S.Lpos _
  have hd (v w) := s.isShellDist_form.nonneg v w
  have hw (v) : 0 ≤ shellWeight S.L β (s.formShell v) := shellWeight_nonneg (by linarith)
  let B := √N * C + F + C₂
  have hNC : C ≤ √N * C := le_mul_of_one_le_left hC hN
  have hB₀ : 0 ≤ B := by positivity
  have hcoarse := s.isBlockIndex_coarse
  have hfine := s.isBlockIndex_fine D
  have : Nonempty (detB s.fine.toDomSeq) := ⟨i⟩
  have coverA := hcoarse.exists_mem_union_compl
  have coverB := hfine.exists_mem_union_compl
  -- The kernels of the operators, all at the rate `δ₀/27` and with the constant `B`.
  have hGA := (hcoarse.hasBlockKernelBound_Gp h.coarse hρ hr hC).mono
    (l := fun i z ↦ B * s.formSpacing i ^ 2 * exp (-(δ₀ / 27 * s.formDist i z)))
    fun i z ↦ by gcongr; unfold B; linarith
  have hGB := (hfine.hasBlockKernelBound_Gp h.fine hρ hr hC).mono
    (l := fun i z ↦ B * s.formSpacing i ^ 2 * exp (-(δ₀ / 27 * s.formDist i z)))
    fun i z ↦ by gcongr; unfold B; linarith
  have hCA := (hcoarse.hasBlockKernelBound_blockSiteInverse h.coarse (hρ.trans hr) hC).mono
    (l := fun i z ↦ B / s.formSpacing i ^ 4 * exp (-(δ₀ / 27 * s.formDist i z)))
    fun i z ↦ by have := hd i z; have := hℓ i; gcongr; unfold B; linarith
  have hCB := (hfine.hasBlockKernelBound_blockSiteInverse h.fine (hρ.trans hr) hC).mono
    (l := fun i z ↦ B / s.formSpacing i ^ 4 * exp (-(δ₀ / 27 * s.formDist i z)))
    fun i z ↦ by have := hd i z; have := hℓ i; gcongr; unfold B; linarith
  have hEB := (hE.hasBlockKernelBound_shared hF hδ₁).union_compl
    (scalarGalerkinError_indicator hgeo) |>.mono
    (l := fun i z ↦ B * shellWeight S.L β (s.formShell i) * s.formSpacing i ^ 2 *
      exp (-(δ₀ / 27 * s.formDist i z)))
    fun i z ↦ by have := hw i; gcongr; unfold B; linarith [mul_nonneg (sqrt_nonneg (N : ℝ)) hC]
  have hΔ := (h.hasBlockKernelBound_dataInverseDefect hdata hC hC₂ hδ₀.1.le hr).mono
    (l := fun i z ↦ B * (shellWeight S.L β (s.formShell i) + shellWeight S.L β (s.formShell z)) /
      s.formSpacing i ^ 4 * exp (-(δ₀ / 27 * s.formDist i z)))
    fun i z ↦ by have := hw i; have := hw z; have := hℓ i; gcongr; unfold B; linarith
  have hk (i j) : 0 ≤ B * s.formSpacing i ^ 2 * exp (-(δ₀ / 27 * s.formDist i j)) := by
    positivity
  have hGB₁ := hfine.comp_Qd h.wide h.unitary_fine hk
    (fun f x hx ↦ GridMaps.Gp_supp s.fine hG _ _ U 1 D f hx) hGB
  have hGA₁ := hcoarse.comp_Qd h.wide_dir h.unitary_coarse hk
    (fun f x hx ↦ GridMaps.Gp_supp S hG _ _ V 1 s.dir f hx) hGA
  have hE₁ := hcoarse.comp_Qd h.wide_dir h.unitary_coarse
    (fun i j ↦ by have := hw i; positivity) (fun f x hx ↦ by
      change P _ x - GA _ x = 0
      rw [restrictQpLinear_apply_of_notMem hx, GridMaps.Gp_supp S hG _ _ V 1 s.dir _ hx, sub_zero])
    hEB
  have hGA₃ := hcoarse.comp_Qsd h.wide_dir h.unitary_coarse
    Gp_indicator hGA
  have hE₃ := hfine.comp_Qsd h.wide h.unitary_fine (scalarGalerkinError_indicator hgeo) hEB
  have hGAP₃ := hfine.comp_Qsd h.wide h.unitary_fine
    (fun f ↦ congrArg GA (restrictQpLinear_indicator hgeo f))
    (h.comp_restrictQpLinear hgeo ht hGA)
  have hi : 0 ≤ s.formShell i := by rw [s.formShell_eq_sc hx]; exact Nat.cast_nonneg _
  have hx' : x ∈ blockUnion S (s.sharedCenters i) := s.sharedSites_eq_blockUnion i ▸ hx
  have hfD (w : detB s.fine.toDomSeq) (t) (ht : t ∈ blockUnion s.fine {(w : Fine[s.fine])} ∪ Dᶜ) :
      ‖D.indicator f t‖ ≤ K * u w := by
    by_cases htD : t ∈ D
    · rw [Set.indicator_of_mem htD]
      exact hf w t (s.fineSites_eq_blockUnion w ▸ ht.resolve_right fun h ↦ h htD) htD
    · rw [Set.indicator_of_notMem htD, norm_zero]
      exact mul_nonneg hK (hu w)
  have heD (w) (t) (ht : t ∈ blockUnion S (s.sharedCenters w) ∪ s.dirᶜ) :
      ‖s.dir.indicator e t‖ ≤ K * shellWeight S.L β (s.formShell w) * u w := by
    by_cases htD : t ∈ s.dir
    · rw [Set.indicator_of_mem htD]
      exact he w t (s.sharedSites_eq_blockUnion w ▸ ht.resolve_right fun h ↦ h htD)
    · rw [Set.indicator_of_notMem htD, norm_zero]
      exact mul_nonneg (mul_nonneg hK (hw w)) (hu w)
  have hBK : 0 ≤ B ^ 3 * K := by positivity
  have t₁ := s.norm_comp_three_le hβ hδ₀ hlog hRM hGA₃ hCA hGA₁ coverA coverA coverA
    (fun _ ↦ hB₀) (fun _ _ ↦ hB₀) (fun _ ↦ hB₀) (fun w ↦ mul_nonneg hK (hw w)) hu heD hBK hi
    (fun z v w ↦ by
      calc _ = B ^ 3 * K * shellWeight S.L β (s.formShell w) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [hw i, hw z, hw v]) hBK) hx'
  have t₂ := s.norm_comp_three_le hβ hδ₀ hlog hRM hGA₃ hCA hE₁ coverA coverA coverB
    (fun _ ↦ hB₀) (fun _ _ ↦ hB₀) (fun v ↦ mul_nonneg hB₀ (hw v)) (fun _ ↦ hK) hu hfD hBK hi
    (fun z v w ↦ by
      calc _ = B ^ 3 * K * shellWeight S.L β (s.formShell v) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [hw i, hw z, hw w]) hBK) hx'
  have t₃ := s.norm_comp_three_le hβ hδ₀ hlog hRM hE₃ hCB hGB₁ coverB coverB coverB
    (fun v ↦ mul_nonneg hB₀ (hw v)) (fun _ _ ↦ hB₀) (fun _ ↦ hB₀) (fun _ ↦ hK) hu hfD hBK hi
    (fun z v w ↦ by
      calc _ = B ^ 3 * K * shellWeight S.L β (s.formShell i) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [hw v, hw z, hw w]) hBK) hx'
  have t₄ := s.norm_comp_three_le hβ hδ₀ hlog hRM hGAP₃ hΔ hGB₁ coverB coverB coverB
    (fun _ ↦ hB₀) (fun z v ↦ mul_nonneg hB₀ (add_nonneg (hw z) (hw v))) (fun _ ↦ hB₀)
    (fun _ ↦ hK) hu hfD hBK hi (fun z v w ↦ by
      calc _ = B ^ 3 * K * (shellWeight S.L β (s.formShell z) +
            shellWeight S.L β (s.formShell v)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [hw i, hw w]) hBK) hx'
  simp only [LinearMap.comp_apply, Gp_indicator, scalarGalerkinError_indicator hgeo]
    at t₁ t₂ t₃ t₄
  have key := congrFun (s.PsD_restrictQp_add_sub_eq hG U D f e) x
  simp only [Pi.sub_apply] at key
  rw [key]
  refine (norm_sub_le_of_le (norm_sub_le_of_le (norm_sub_le_of_le t₁ t₂) t₃) t₄).trans_eq ?_
  unfold projectionDefectConst B
  ring

end Lattices.SeqDom.IsLocalShift

end CoreLean
