module

public import CoreLean.WilsonLoop.Core.OneRunScalar
public import CoreLean.WilsonLoop.Core.ThreeKernelShell
import CoreLean.GridRDtrans
import CoreLean.SBW3
import CoreLean.WalkGRemainder
import CoreLean.WilsonLoop.Core.DataKernelBounds

/-!
# The scalar projection of one run in a weighted shell norm

The projection `P = G'Q'ᵀCQ'G'` of one sequence acts on a source with a bound on each block.
The blocks are indexed by an arbitrary finite type with its own distance, so that both runs of
a local shift can be indexed by the determining points of the finer one.

## Main definitions

* `blockUnion S c` is the union of the determining blocks with centres in `c`.
* `IsBlockIndex S D c d ℓ`: the sets `c i` have at most one point, their blocks cover `D`, and
  the distance `d` and the spacings `ℓ` are compatible with those of `S`.

## Main statements

* `HasScalarRunBounds.norm_comp_PsD_le` bounds an operator with the decay of the propagator,
  followed by `Q'ᵀCQ'G'`, through the three-kernel composition.
* `HasScalarRunBounds.norm_PsD_le` and `HasScalarRunBounds.norm_D0_PsD_le` are the value and the
  gradient of the projection.

## Implementation notes

The propagator reads and writes only the Dirichlet domain `D`. Adding the complement of `D` to
each input block makes the blocks a cover of the lattice without changing any kernel.

## References

Supplement `prop:form-defect` (gauge-fixing part), `eq:projection-defect-core`,
`prop:data-operators`, `lem:shell-composition`.
-/

@[expose] public section

noncomputable section

open scoped Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop

open Lattices SequenceAverages SequenceOperators MultiscaleAverages SFBounds SmallFieldBlocks
  PairConcrete WalkLocal Real

variable {S : SeqDom} {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "logM" => fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ ↦ LogM (W : Mat)
local notation "Fine[" A "]" => Site (SequenceAverages.N0 A)

/-- The union of the determining blocks with centres in `c` (Supplement
`def:two-local-sequences`). -/
def blockUnion (S : SeqDom) (c : Set Fine[S]) : Set Fine[S] :=
  {x | ∃ y ∈ c, x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y}

/-- Determining blocks of a sequence indexed by another finite type, as for the two runs in
Supplement `prop:form-defect`. An index may carry no block. -/
structure IsBlockIndex {ι : Type*} (S : SeqDom) (D : Set Fine[S]) (c : ι → Set Fine[S])
    (d : ι → ι → ℝ) (ℓ : ι → ℝ) : Prop where
  /-- Each centre is a determining point. -/
  mem_detB : ∀ {i y}, y ∈ c i → y ∈ detB S.toDomSeq
  /-- An index has at most one centre. -/
  subsingleton : ∀ i, (c i).Subsingleton
  /-- The blocks cover the domain. -/
  cover : ∀ x ∈ D, ∃ i, x ∈ blockUnion S (c i)
  /-- The distance on the index type is at most that of the sequence. -/
  dist_le : ∀ {i j y z}, y ∈ c i → z ∈ c j → d i j ≤ S.dF y z
  /-- The spacing of an index is that of its block. -/
  spacing : ∀ {i y}, y ∈ c i → ℓ i = sp S.L S.k (S.toDomSeq.sc y)

section

variable {ι : Type*} {D : Set Fine[S]} {c : ι → Set Fine[S]} {d : ι → ι → ℝ} {ℓ : ι → ℝ}
  {hG : G.LieInput} {V : Config N (SequenceAverages.N0 S)} {r C : ℝ}

/-- The projection of Supplement `eq:projection-defect-core` as a product of operators on the
sites. -/
theorem PsD_apply_eq_site (f : Form0 N (SequenceAverages.N0 S)) :
    PsD S hG (fun _ ↦ True) logM V 1 D f =
      Gp S hG (fun _ ↦ True) logM V 1 D (Qsd S V (blockSiteInverse hG S D V
        (Qd S V (Gp S hG (fun _ ↦ True) logM V 1 D f)))) := by
  change Gp S hG (fun _ ↦ True) logM V 1 D (QpseqStar S (fun _ ↦ True) logM V
      (blockInvD S hG (fun _ ↦ True) logM V 1 D (Qpseq S (fun _ ↦ True) logM V
        (Gp S hG (fun _ ↦ True) logM V 1 D f)))) =
    Gp S hG (fun _ ↦ True) logM V 1 D (QpseqStar S (fun _ ↦ True) logM V (RpL S (extBL S
      (blockInvD S hG (fun _ ↦ True) logM V 1 D (RpL S (extBL S
        (Qpseq S (fun _ ↦ True) logM V (Gp S hG (fun _ ↦ True) logM V 1 D f))))))))
  rw [RpL_extBL, RpL_extBL]

/-- The propagator of Supplement `prop:data-operators` reads its source only on the domain. -/
theorem Gp_indicator (f : Form0 N (SequenceAverages.N0 S)) :
    Gp S hG (fun _ ↦ True) logM V 1 D (D.indicator f) =
      Gp S hG (fun _ ↦ True) logM V 1 D f := by
  rw [← (SequenceOperators.Gp_supp S hG V 1 D _ _ (D.indicator f)).2,
    ← (SequenceOperators.Gp_supp S hG V 1 D _ _ f).2]
  congr 1
  funext x
  change D.indicator (fun x ↦ piProj hG (D.indicator f x)) x =
    D.indicator (fun x ↦ piProj hG (f x)) x
  by_cases hx : x ∈ D <;> simp [hx]

namespace IsBlockIndex

variable (hb : IsBlockIndex S D c d ℓ)
include hb

omit [NeZero N] in
/-- The blocks of Supplement `prop:data-operators`, each with the complement of the domain, cover
all sites. -/
theorem exists_mem_union_compl [Nonempty ι] (x : Fine[S]) : ∃ i, x ∈ blockUnion S (c i) ∪ Dᶜ := by
  by_cases hx : x ∈ D
  · exact (hb.cover x hx).imp fun _ h ↦ .inl h
  · exact ⟨Classical.arbitrary ι, .inr hx⟩

omit [NeZero N] in
/-- A block estimate for the determining blocks of Supplement `prop:data-operators`, for an
operator `T` which reads its source on the domain, in the distance of the index type. -/
theorem hasBlockKernelBound (hr : 0 ≤ r) {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i)
    {T : Form0 N (SequenceAverages.N0 S) →ₗ[ℂ] Form0 N (SequenceAverages.N0 S)}
    (hread : ∀ f, T (D.indicator f) = T f)
    (hT : ∀ i, ∀ y ∈ c i, ∀ w ∈ detB S.toDomSeq, ∀ f : Form0 N (SequenceAverages.N0 S),
      ∀ M : ℝ, 0 ≤ M → Function.support f ⊆ ↑(Blk S.toDomSeq (S.toDomSeq.sc w) w) →
      (∀ z, ‖f z‖ ≤ M) → ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y,
        ‖T f x‖ ≤ a i * exp (-(r * S.dF y w)) * M) :
    HasBlockKernelBound (fun i ↦ blockUnion S (c i)) (fun i ↦ blockUnion S (c i) ∪ Dᶜ) T
      (fun i j ↦ a i * exp (-(r * d i j))) := by
  rintro i j x ⟨y, hy, hx⟩ f hf M hM hfM
  have hai := ha i
  rw [← hread]
  have hsupp {x} (hx : D.indicator f x ≠ 0) : x ∈ blockUnion S (c j) := by
    obtain ⟨hD, hx⟩ := Set.indicator_apply_ne_zero.mp hx
    exact (hf hx).resolve_right fun h ↦ h hD
  rcases (c j).eq_empty_or_nonempty with hj | ⟨w, hw⟩
  · have h₀ : D.indicator f = 0 := by
      funext x
      by_contra hx
      obtain ⟨w, hw, -⟩ := hsupp hx
      rw [hj] at hw
      exact hw
    rw [h₀, map_zero, Pi.zero_apply, norm_zero]
    positivity
  refine (hT i y hy w (hb.mem_detB hw) _ M hM (fun x hx ↦ ?_) (fun z ↦ ?_) x hx).trans ?_
  · obtain ⟨w', hw', hx⟩ := hsupp hx
    rwa [hb.subsingleton j hw hw']
  · by_cases hz : D.indicator f z = 0
    · rwa [hz, norm_zero]
    · exact (norm_indicator_le_norm_self f z).trans (hfM z (.inl (hsupp hz)))
  · dsimp only
    gcongr
    exact hb.dist_le hy hw

/-- The projection on the data in Supplement `prop:data-operators` keeps at most one value
in each block. -/
theorem eq_of_mem_detB {i : ι} {x y : Fine[S]} (hx : x ∈ blockUnion S (c i))
    (hx' : x ∈ detB S.toDomSeq) (hy : y ∈ c i) : x = y := by
  obtain ⟨z, hz, hx⟩ := hx
  rw [hb.subsingleton i hy hz, ← bc_of_detB S hx',
    (SmallFieldDecay.sc_mem_blk S.toDomSeq (hb.mem_detB hz) hx).2]

/-- The block average of Supplement `prop:data-operators` keeps a kernel bound when its source
vanishes off the wide domain. -/
theorem comp_Qd (hD : WideDom S D)
    (hW : ∀ y ∈ detB S.toDomSeq, ∀ x, (Wf S V y x : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ)
    {Y : Type*} {T : (Y → Mat) →ₗ[ℂ] Form0 N (SequenceAverages.N0 S)}
    {b : ι → Set Y} {k : ι → ι → ℝ} (hk : ∀ i j, 0 ≤ k i j)
    (hzero : ∀ f, ∀ x ∉ D, T f x = 0)
    (hT : HasBlockKernelBound (fun i ↦ blockUnion S (c i)) b T k) :
    HasBlockKernelBound (fun i ↦ blockUnion S (c i) ∪ Dᶜ) b (Qd S V ∘ₗ T) k := by
  intro i j x hx f hf M hM hfM
  have hkM := mul_nonneg (hk i j) hM
  rw [LinearMap.comp_apply, GridMaps.Qd_apply]
  split_ifs with hx'
  swap
  · rwa [norm_zero]
  refine norm_avgW_le_of_unitary S V _ hx' (fun z _ ↦ hW x hx' z) fun z hz ↦ ?_
  rcases hx with ⟨y, hy, hx⟩ | hx
  · obtain rfl := hb.eq_of_mem_detB ⟨y, hy, hx⟩ hx' hy
    exact hT ⟨x, hy, hz⟩ hf hM hfM
  · have h := WalkFamilies.point_of_not_blk_subset hD hx' fun h ↦ hx (h x (by
      simpa only [bc_of_detB S hx'] using mem_blk_bc S x))
    rw [h.2 z hz, hzero _ _ hx, norm_zero]
    exact hkM

/-- The transposed average of Supplement `prop:data-operators` keeps a kernel bound when the
next operator reads only the wide domain. -/
theorem comp_Qsd (hD : WideDom S D)
    (hW : ∀ y ∈ detB S.toDomSeq, ∀ x, (Wf S V y x : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ)
    {X : Type*} {T : Form0 N (SequenceAverages.N0 S) →ₗ[ℂ] (X → Mat)}
    {b : ι → Set X} {k : ι → ι → ℝ} (hread : ∀ f, T (D.indicator f) = T f)
    (hT : HasBlockKernelBound b (fun i ↦ blockUnion S (c i) ∪ Dᶜ) T k) :
    HasBlockKernelBound b (fun i ↦ blockUnion S (c i) ∪ Dᶜ) (T ∘ₗ Qsd S V) k := by
  intro i j x hx f hf M hM hfM
  rw [LinearMap.comp_apply, ← hread]
  have hnorm (z) : ‖Qsd S V f z‖ = ‖f (bc S.toDomSeq z)‖ := by
    rw [GridMaps.Qsd_apply]
    exact SupportCont.opNorm_Ad_unitary
      (show LatticePaths.IsU _ from (hW _ (bc_mem_detB S z) z)).inv _
  -- A site of the domain and the centre of its block have the same index.
  have hmem {z} (hz : z ∈ D) (hz' : f (bc S.toDomSeq z) ≠ 0) : z ∈ blockUnion S (c j) := by
    have hw := bc_mem_detB S z
    rcases hf hz' with ⟨y, hy, hy'⟩ | h
    · have he := hb.eq_of_mem_detB ⟨y, hy, hy'⟩ hw hy
      exact ⟨y, hy, he ▸ mem_blk_bc S z⟩
    · have h' := WalkFamilies.point_of_not_blk_subset hD hw fun hh ↦ h (hh _ (by
        simpa only [bc_of_detB S hw] using mem_blk_bc S (bc S.toDomSeq z)))
      exact absurd (h'.2 z (mem_blk_bc S z) ▸ hz) h
  have hne {z} (hz : D.indicator (Qsd S V f) z ≠ 0) : z ∈ D ∧ f (bc S.toDomSeq z) ≠ 0 := by
    obtain ⟨hD, hz⟩ := Set.indicator_apply_ne_zero.mp hz
    exact ⟨hD, fun h ↦ hz (norm_eq_zero.mp ((hnorm z).trans (by rw [h, norm_zero])))⟩
  refine hT hx (fun z hz ↦ .inl (hmem (hne hz).1 (hne hz).2)) hM fun z _ ↦ ?_
  by_cases hz : D.indicator (Qsd S V f) z = 0
  · rwa [hz, norm_zero]
  · exact (norm_indicator_le_norm_self _ z).trans ((hnorm z).trans_le (hfM _ (hf (hne hz).2)))

/-- The propagator of one run in Supplement `prop:data-operators` as a block kernel, at any rate
below that of the estimates. -/
theorem hasBlockKernelBound_Gp (h : HasScalarRunBounds S hG V D r C) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hr : ρ ≤ r) (hC : 0 ≤ C) :
    HasBlockKernelBound (fun i ↦ blockUnion S (c i)) (fun i ↦ blockUnion S (c i) ∪ Dᶜ)
      (Gp S hG (fun _ ↦ True) logM V 1 D) (fun i j ↦ C * ℓ i ^ 2 * exp (-(ρ * d i j))) := by
  refine hb.hasBlockKernelBound hρ (a := fun i ↦ C * ℓ i ^ 2) (fun _ ↦ by positivity)
    (Gp_indicator (hG := hG) (V := V)) fun i y hy w hw f M hM hs hf x hx ↦ ?_
  rw [hb.spacing hy]
  refine (h.value w hw f M hM hs hf y (hb.mem_detB hy) x hx).trans ?_
  have := S.dF_nonneg y w
  gcongr

/-- The data inverse of one run in Supplement `prop:data-operators` as a block kernel. The
projection of the datum costs `√N`. -/
theorem hasBlockKernelBound_blockSiteInverse (h : HasScalarRunBounds S hG V D r C)
    (hr : 0 ≤ r) (hC : 0 ≤ C) :
    HasBlockKernelBound (fun i ↦ blockUnion S (c i) ∪ Dᶜ) (fun i ↦ blockUnion S (c i) ∪ Dᶜ)
      (blockSiteInverse hG S D V) (fun i j ↦ √N * C / ℓ i ^ 4 * exp (-(r * d i j))) := by
  intro i j x hx f hf M hM hfM
  have hrhs : 0 ≤ √N * C / ℓ i ^ 4 * exp (-(r * d i j)) * M := by positivity
  by_cases hxB : x ∈ BD S D
  swap
  · rw [← blockSiteCorner_inverse, mul_apply_eq_comp, blockSiteCorner_apply, ite_eq_right hxB,
      norm_zero]
    exact hrhs
  obtain ⟨hx', hxD⟩ := (mem_BD S).mp hxB
  have mem_D {z} (hz : z ∈ BD S D) : z ∈ D := ((GridMaps.mem_BD_iff S D z).mp hz).mem
  replace hx := hx.resolve_right fun h ↦ h (mem_D hxB)
  obtain ⟨y, hy, hxy⟩ := id hx
  obtain rfl := hb.eq_of_mem_detB hx hx' hy
  rw [← blockSiteInverse_corner, mul_apply_eq_comp]
  by_cases hg : blockSiteCorner hG S D f = 0
  · rwa [hg, map_zero, Pi.zero_apply, norm_zero]
  obtain ⟨w, hw⟩ := Function.ne_iff.mp hg
  have hne {w} (hw : blockSiteCorner hG S D f w ≠ 0) : w ∈ BD S D ∧ w ∈ c j := by
    rw [blockSiteCorner_apply] at hw
    split_ifs at hw with hwB
    swap
    · exact absurd rfl hw
    have hwj := (hf fun h ↦ hw (by rw [h, WalkFamilies.piProj_zero])).resolve_right
      fun h ↦ h (mem_D hwB)
    obtain ⟨z, hz, -⟩ := id hwj
    exact ⟨hwB, hb.eq_of_mem_detB hwj (BD_sub S D hwB) hz ▸ hz⟩
  obtain ⟨hwB, hwj⟩ := hne hw
  have hs : blockSiteCorner hG S D f = Pi.single w (piProj hG (f w)) := by
    funext z
    rcases eq_or_ne z w with rfl | hzw
    · rw [Pi.single_eq_same, blockSiteCorner_apply, ite_eq_left hwB]
    · rw [Pi.single_eq_of_ne hzw]
      by_contra hz
      exact hzw (hb.subsingleton j (hne hz).2 hwj)
  rw [hs]
  have hfw : ‖piProj hG (f w)‖ ≤ √N * M := (WalkGSeries.norm_piProj_le hG _).trans
    (mul_le_mul_of_nonneg_left (hfM w (.inl ⟨w, hwj, by
      simpa only [bc_of_detB S (BD_sub S D hwB)] using mem_blk_bc S w⟩)) (sqrt_nonneg _))
  refine (h.data x hx' w (BD_sub S D hwB) _).trans ?_
  dsimp only
  rw [hb.spacing hy]
  calc _ ≤ C * (sp S.L S.k (S.toDomSeq.sc x))⁻¹ ^ 4 * exp (-(r * d i j)) * (√N * M) := by
        have := SeqDom.sp_pos (k := S.k) S.Lpos (S.toDomSeq.sc x)
        gcongr
        exact hb.dist_le hy hwj
    _ = _ := by
      rw [inv_pow]
      ring

end IsBlockIndex

namespace HasScalarRunBounds

variable [Fintype ι] {m : ι → ℤ} {W δ₀ η c₀ K : ℝ} {u : ι → ℝ}

/-- One term of Supplement `eq:projection-defect-core` for one run. Here `T` has the decay of the
propagator with coefficient `a * ℓ i ^ 2` at the output index `i`. -/
theorem norm_comp_PsD_le (h : HasScalarRunBounds S hG V D r C) (hC : 0 ≤ C) (hD : WideDom S D)
    (hW : ∀ y ∈ detB S.toDomSeq, ∀ x, (Wf S V y x : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hb : IsBlockIndex S D c d ℓ) (hd : IsShellDist d m W) (hη : 0 < η)
    (hℓ : ∀ i, ℓ i = (S.L : ℝ) ^ (m i : ℝ) * η) (hδ : 0 ≤ δ₀) (hr : δ₀ / 27 ≤ r)
    (hLW : 3 * log S.L ≤ δ₀ / 81 * W) (hsum : ∀ i, ∑ j, exp (-(δ₀ / 81 * d i j)) ≤ c₀)
    {T : Form0 N (SequenceAverages.N0 S) →ₗ[ℂ] Form0 N (SequenceAverages.N0 S)}
    {t : ι → ℝ} (hread : ∀ f, T (D.indicator f) = T f) (ht : ∀ i, 0 ≤ t i)
    (hT : ∀ i, ∀ y ∈ c i, ∀ w ∈ detB S.toDomSeq, ∀ f : Form0 N (SequenceAverages.N0 S),
      ∀ M : ℝ, 0 ≤ M → Function.support f ⊆ ↑(Blk S.toDomSeq (S.toDomSeq.sc w) w) →
      (∀ z, ‖f z‖ ≤ M) → ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y,
        ‖T f x‖ ≤ t i * ℓ i ^ 2 * exp (-(r * S.dF y w)) * M)
    {f : Form0 N (SequenceAverages.N0 S)} (hK : 0 ≤ K) (hu : ∀ i, 0 ≤ u i)
    (hf : ∀ i, ∀ x ∈ blockUnion S (c i), x ∈ D → ‖f x‖ ≤ K * u i)
    {i : ι} (hi : 0 ≤ m i) {x : Fine[S]} (hx : x ∈ blockUnion S (c i)) :
    ‖T (Qsd S V (blockSiteInverse hG S D V
        (Qd S V (Gp S hG (fun _ ↦ True) logM V 1 D f)))) x‖ ≤
      t i * (√N * C ^ 2 * K) * (S.L : ℝ) ^ (9 : ℝ) * c₀ ^ 3 *
        weightedShellNorm d ℓ (δ₀ / 81) u i := by
  have hr₀ : 0 ≤ r := by linarith
  have : Nonempty ι := ⟨i⟩
  have hcover := hb.exists_mem_union_compl
  have h₃ := hb.comp_Qsd hD hW hread
    (hb.hasBlockKernelBound hr₀ (fun i ↦ mul_nonneg (ht i) (sq_nonneg _)) hread hT)
  have h₂ := hb.hasBlockKernelBound_blockSiteInverse h hr₀ hC
  have h₁ := hb.comp_Qd hD hW (fun _ _ ↦ by positivity)
    (fun f x hx ↦ GridMaps.Gp_supp S hG _ _ V 1 D f hx)
    (hb.hasBlockKernelBound_Gp h hr₀ le_rfl hC)
  have key := h₃.norm_comp_three_le_weightedShellNorm (β := 0) (k₀ := fun _ ↦ K)
    (f := D.indicator f) (C := t i * (√N * C ^ 2 * K)) hd
    (by exact_mod_cast S.Lpos) hη hℓ le_rfl hδ hr (by rwa [add_zero]) hsum h₂ h₁
    hcover hcover hcover (fun _ ↦ ht i) (fun _ _ ↦ by positivity) (fun _ _ ↦ hC) (fun _ ↦ hK) hu
    (fun j z hz ↦ by
      by_cases hzD : z ∈ D
      · rw [Set.indicator_of_mem hzD]
        exact hf j z (hz.resolve_right fun h ↦ h hzD) hzD
      · rw [Set.indicator_of_notMem hzD, norm_zero]
        exact mul_nonneg hK (hu j))
    (by have := ht i; positivity) hi
    (fun z v w ↦ le_of_eq (by simp only [neg_zero, zero_mul, rpow_zero, mul_one]; ring)) hx
  simp only [LinearMap.comp_apply, Gp_indicator] at key
  refine key.trans_eq ?_
  rw [shellWeight_of_nonneg hi]
  norm_num

/-- The projection `φ = G'Q'ᵀCQ'G'f` of one run in Supplement `prop:form-defect` at an output
block, for a source bounded on each block of the domain. -/
theorem norm_PsD_le (h : HasScalarRunBounds S hG V D r C) (hC : 0 ≤ C) (hD : WideDom S D)
    (hW : ∀ y ∈ detB S.toDomSeq, ∀ x, (Wf S V y x : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hb : IsBlockIndex S D c d ℓ) (hd : IsShellDist d m W) (hη : 0 < η)
    (hℓ : ∀ i, ℓ i = (S.L : ℝ) ^ (m i : ℝ) * η) (hδ : 0 ≤ δ₀) (hr : δ₀ / 27 ≤ r)
    (hLW : 3 * log S.L ≤ δ₀ / 81 * W) (hsum : ∀ i, ∑ j, exp (-(δ₀ / 81 * d i j)) ≤ c₀)
    {f : Form0 N (SequenceAverages.N0 S)} (hK : 0 ≤ K) (hu : ∀ i, 0 ≤ u i)
    (hf : ∀ i, ∀ x ∈ blockUnion S (c i), x ∈ D → ‖f x‖ ≤ K * u i)
    {i : ι} (hi : 0 ≤ m i) {x : Fine[S]} (hx : x ∈ blockUnion S (c i)) :
    ‖PsD S hG (fun _ ↦ True) logM V 1 D f x‖ ≤
      √N * C ^ 3 * K * (S.L : ℝ) ^ (9 : ℝ) * c₀ ^ 3 * weightedShellNorm d ℓ (δ₀ / 81) u i := by
  rw [PsD_apply_eq_site]
  refine (h.norm_comp_PsD_le hC hD hW hb hd hη hℓ hδ hr hLW hsum (t := fun _ ↦ C)
    (Gp_indicator (hG := hG) (V := V)) (fun _ ↦ hC) (fun i y hy w hw f M hM hs hf x hx ↦ ?_)
    hK hu hf hi hx).trans_eq (by ring)
  rw [hb.spacing hy]
  exact h.value w hw f M hM hs hf y (hb.mem_detB hy) x hx

/-- The covariant gradient of the projection of one run in Supplement `prop:form-defect`. It
gains the inverse spacing of the output block. -/
theorem norm_D0_PsD_le (h : HasScalarRunBounds S hG V D r C) (hC : 0 ≤ C) (hD : WideDom S D)
    (hW : ∀ y ∈ detB S.toDomSeq, ∀ x, (Wf S V y x : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hb : IsBlockIndex S D c d ℓ) (hd : IsShellDist d m W) (hη : 0 < η)
    (hℓ : ∀ i, ℓ i = (S.L : ℝ) ^ (m i : ℝ) * η) (hδ : 0 ≤ δ₀) (hr : δ₀ / 27 ≤ r)
    (hLW : 3 * log S.L ≤ δ₀ / 81 * W) (hsum : ∀ i, ∑ j, exp (-(δ₀ / 81 * d i j)) ≤ c₀)
    {f : Form0 N (SequenceAverages.N0 S)} (hK : 0 ≤ K) (hu : ∀ i, 0 ≤ u i)
    (hf : ∀ i, ∀ x ∈ blockUnion S (c i), x ∈ D → ‖f x‖ ≤ K * u i)
    {i : ι} (hi : 0 ≤ m i) {x : Fine[S]} (hx : x ∈ blockUnion S (c i)) (μ : Fin 4) :
    ℓ i * ‖D0 (aC S) V (PsD S hG (fun _ ↦ True) logM V 1 D f) μ x‖ ≤
      √N * C ^ 3 * K * (S.L : ℝ) ^ (9 : ℝ) * c₀ ^ 3 * weightedShellNorm d ℓ (δ₀ / 81) u i := by
  have hpos (i) : 0 < ℓ i := by
    have : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
    rw [hℓ]
    positivity
  rw [PsD_apply_eq_site]
  have key := h.norm_comp_PsD_le hC hD hW hb hd hη hℓ hδ hr hLW hsum (t := fun i ↦ C / ℓ i)
    (T := LinearMap.proj μ ∘ₗ D0L (aC S) V ∘ₗ Gp S hG (fun _ ↦ True) logM V 1 D)
    (fun f ↦ by simp only [LinearMap.comp_apply, Gp_indicator])
    (fun i ↦ div_nonneg hC (hpos i).le) (fun i y hy w hw f M hM hs hf x hx ↦ ?_)
    hK hu hf hi hx
  · refine (mul_le_mul_of_nonneg_left key (hpos i).le).trans_eq ?_
    have := (hpos i).ne'
    field_simp
  · rw [show C / ℓ i * ℓ i ^ 2 = C * ℓ i by field_simp [(hpos i).ne'], hb.spacing hy]
    exact h.gradient w hw f M hM hs hf y (hb.mem_detB hy) x hx μ

end HasScalarRunBounds

end

end CoreLean.WilsonLoop
