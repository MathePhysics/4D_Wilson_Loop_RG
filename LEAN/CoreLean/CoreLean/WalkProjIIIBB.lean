/-
Block bounds of sources used in the proof of `lem:projection-difference`(iii) (BALABAN_CORE.tex): the restriction of
sources to the blocks of a set of points (`blkI`), of data to a set of points (`ptI`), the bound of `AQ'^*` from the
bound of `A` on the sources supported in one block (the transposed average `Q'^*μ` is the sum of its pieces on the
blocks of the points of the support of `μ`, each bounded by `2|μ(y')|`, as in `RC_mid_on`), and the passage of a local
block bound of sources to the given sequence ("in the local sequence, … which holds in the given sequence, its points
lying in `□̃¹` and `d_□ ≥ d`").

* `blkI`, `blkI_of_mem`, `nrmB_blkI`; `ptI`, `nrmD_ptI`;
* `BB_blk_out`, `BB_blk_in`, `BB_ptI_in`;
* `BB_Qsd_pieces`;
* `nrmB_local_eq`, `BB_given_of_local_B`.
-/
import CoreLean.WalkProjIIIAlg

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom SmallFieldBlocks SmallFieldDecay SFBounds SequenceOperators SFBox WalkBridge PartitionUnity
  CompressedInverse BlockCalc WalkIdentities WalksG

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

section Tools

variable (T : SeqDom)

open scoped Classical in
/-- **The indicator of the sites whose block centre lies in `Y`.** -/
def blkI (Y : Finset (Bp T)) (x : Site (SequenceAverages.N0 T)) : ℝ :=
  if (⟨bc T.toDomSeq x, bc_mem_detB T x⟩ : Bp T) ∈ Y then 1 else 0

open scoped Classical in
/-- **The indicator of the points of `Y`** (as sites). -/
def ptI (Y : Finset (Bp T)) (z : Site (SequenceAverages.N0 T)) : ℝ :=
  if h : z ∈ detB T.toDomSeq then (if (⟨z, h⟩ : Bp T) ∈ Y then 1 else 0) else 0

variable {T}

open scoped Classical in
lemma blkI_of_mem (Y : Finset (Bp T)) {y : Bp T} {x : Site (SequenceAverages.N0 T)}
    (hx : x ∈ Blk T.toDomSeq ((T.toDomSeq).sc y.1) y.1) : blkI T Y x = if y ∈ Y then 1 else 0 := by
  have hb : (⟨bc T.toDomSeq x, bc_mem_detB T x⟩ : Bp T) = y := Subtype.ext (bc_of_mem_blk T.toDomSeq y.2 hx)
  unfold blkI; rw [hb]

/-- A point of `𝐁` lies in its block. -/
lemma mem_blk_of_detB' (y : Bp T) : y.1 ∈ Blk T.toDomSeq ((T.toDomSeq).sc y.1) y.1 := by
  have h := mem_blk_bc T y.1
  rw [bc_of_detB T y.2] at h
  exact h

lemma blkI_abs (Y : Finset (Bp T)) (x : Site (SequenceAverages.N0 T)) : |blkI T Y x| ≤ 1 := by
  unfold blkI; split_ifs <;> norm_num

lemma ptI_abs (Y : Finset (Bp T)) (x : Site (SequenceAverages.N0 T)) : |ptI T Y x| ≤ 1 := by
  unfold ptI; split_ifs <;> norm_num

open scoped Classical in
lemma nrmB_blkI (Y : Finset (Bp T)) (f : Site (SequenceAverages.N0 T) → Mat) (y : Bp T) :
    nrmB T (hmul (blkI T Y) f) y = if y ∈ Y then nrmB T f y else 0 := by
  have hval : ∀ x ∈ Blk T.toDomSeq ((T.toDomSeq).sc y.1) y.1,
      hmul (blkI T Y) f x = ((if y ∈ Y then 1 else 0 : ℝ) : ℂ) • f x := fun x hx => by
    show ((blkI T Y x : ℝ) : ℂ) • f x = _
    rw [blkI_of_mem Y hx]
  split_ifs with hy
  · refine le_antisymm (nrmB_le_of (nrmB_nonneg _ _) fun x hx => ?_) (nrmB_le_of (nrmB_nonneg _ _) fun x hx => ?_)
    · rw [hval x hx, if_pos hy]; simp only [Complex.ofReal_one, one_smul]; exact norm_le_nrmB f y hx
    · have := norm_le_nrmB (hmul (blkI T Y) f) y hx
      rwa [hval x hx, if_pos hy, Complex.ofReal_one, one_smul] at this
  · refine le_antisymm (nrmB_le_of le_rfl fun x hx => ?_) (nrmB_nonneg _ _)
    rw [hval x hx, if_neg hy]; simp

open scoped Classical in
lemma nrmD_ptI (Y : Finset (Bp T)) (μ : Site (SequenceAverages.N0 T) → Mat) (y : Bp T) :
    nrmD T (hmul (ptI T Y) μ) y = if y ∈ Y then nrmD T μ y else 0 := by
  rw [nrmD_hmul]
  unfold ptI
  rw [dif_pos y.2]
  split_ifs <;> simp

open scoped Classical in
/-- **A restriction of the outputs to the blocks of `Xo`.** -/
theorem BB_blk_out {V : Type*} {nrm₁ : V → Bp T → ℝ} {A : V → (Site (SequenceAverages.N0 T) → Mat)}
    {Xi Xo : Finset (Bp T)} {b δ : ℝ} {p : ℤ}
    (h : BB (aB T) (dB T) A nrm₁ (nrmB T) Finset.univ Xi b p δ) :
    BB (aB T) (dB T) (fun f => hmul (blkI T Xo) (A f)) nrm₁ (nrmB T) Xo Xi b p δ := by
  intro f y
  refine ⟨fun hy => by rw [nrmB_blkI, if_neg hy], fun hy => ?_⟩
  rw [nrmB_blkI, if_pos hy]
  exact (h f y).2 (Finset.mem_univ _)

open scoped Classical in
/-- **A restriction of the inputs to the blocks of `Ys`.** -/
theorem BB_blk_in {V : Type*} {nrm₂ : V → Bp T → ℝ} {A : (Site (SequenceAverages.N0 T) → Mat) → V}
    {Xo Ys : Finset (Bp T)} {b δ : ℝ} {p : ℤ} (hb : 0 ≤ b)
    (h : BB (aB T) (dB T) A (nrmB T) nrm₂ Xo Finset.univ b p δ) :
    BB (aB T) (dB T) (fun f => A (hmul (blkI T Ys) f)) (nrmB T) nrm₂ Xo Ys b p δ := by
  intro f y
  refine ⟨(h _ y).1, fun hy => ((h _ y).2 hy).trans ?_⟩
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hb (zpow_pos (aB_pos T y) _).le)
  rw [← Finset.sum_subset (Finset.subset_univ Ys) (fun y' _ hy' => by rw [nrmB_blkI, if_neg hy', mul_zero])]
  exact Finset.sum_le_sum fun y' hy' => by rw [nrmB_blkI, if_pos hy']

open scoped Classical in
/-- **A restriction of the data to the points of `Ys`.** -/
theorem BB_ptI_in {V : Type*} {nrm₂ : V → Bp T → ℝ} {A : (Site (SequenceAverages.N0 T) → Mat) → V}
    {Xo Ys : Finset (Bp T)} {b δ : ℝ} {p : ℤ} (hb : 0 ≤ b)
    (h : BB (aB T) (dB T) A (nrmD T) nrm₂ Xo Finset.univ b p δ) :
    BB (aB T) (dB T) (fun f => A (hmul (ptI T Ys) f)) (nrmD T) nrm₂ Xo Ys b p δ := by
  intro f y
  refine ⟨(h _ y).1, fun hy => ((h _ y).2 hy).trans ?_⟩
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hb (zpow_pos (aB_pos T y) _).le)
  rw [← Finset.sum_subset (Finset.subset_univ Ys) (fun y' _ hy' => by rw [nrmD_ptI, if_neg hy', mul_zero])]
  exact Finset.sum_le_sum fun y' hy' => by rw [nrmD_ptI, if_pos hy']

open scoped Classical in
set_option maxHeartbeats 3200000 in
/-- **`AQ'^*` from the bound of `A` on the sources supported in one block**: if `[Ag]_y ≤ Ka_y^pe^{-κd(y, y'')}g_s` for
`y ∈ Xo` and the sources `g` supported in the block of a point `y'' ∈ Ys` with `|g| ≤ g_s`, then
`μ ↦ 1_{Xo}AQ'^*(1_{Ys}μ)` has the block bound `(2K, p, κ)` from `Ys` to `Xo`. -/
theorem BB_Qsd_pieces [NeZero N] (U : Config N (SequenceAverages.N0 T))
    (hWS : ∀ y ∈ detB T.toDomSeq, ∀ x ∈ Blk T.toDomSeq ((T.toDomSeq).sc y) y, ∀ Z : Mat,
      ‖Ad (Wf T U y x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf T U y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (A : Module.End ℂ (Site (SequenceAverages.N0 T) → Mat)) {K κ : ℝ} {p : ℤ} (hK : 0 ≤ K)
    (Xo Ys : Finset (Bp T))
    (hA : ∀ (g : Site (SequenceAverages.N0 T) → Mat) (y'' : Bp T), y'' ∈ Ys → ∀ {gs : ℝ}, 0 ≤ gs →
      (∀ x, x ∉ Blk T.toDomSeq ((T.toDomSeq).sc y''.1) y''.1 → g x = 0) → (∀ x, ‖g x‖ ≤ gs) →
      ∀ y ∈ Xo, nrmB T (A g) y ≤ K * aB T y ^ p * Real.exp (-(κ * dB T y y'')) * gs) :
    BB (aB T) (dB T) (fun μ => hmul (blkI T Xo) (A (Qsd T U (hmul (ptI T Ys) μ)))) (nrmD T) (nrmB T) Xo Ys
      (2 * K) p κ := by
  intro μ y
  refine ⟨fun hy => by rw [nrmB_blkI, if_neg hy], fun hy => ?_⟩
  rw [nrmB_blkI, if_pos hy]
  set w := hmul (ptI T Ys) μ with hwd
  set v0 : Site (SequenceAverages.N0 T) → Mat := QpStar T (Wf T U) (extB T (RpL T w)) with hv0
  have hQ : Qsd T U w = v0 := QpseqStar_eq T U (RpL T w)
  rw [hQ]
  -- the pieces of `Q'^*w` on the blocks
  let gp : Bp T → Site (SequenceAverages.N0 T) → Mat := fun y' x => if bc T.toDomSeq x = y'.1 then v0 x else 0
  have hsplit : v0 = ∑ y' : Bp T, gp y' := by
    funext x
    rw [Finset.sum_apply, Finset.sum_eq_single (⟨bc T.toDomSeq x, bc_mem_detB T x⟩ : Bp T)]
    · show v0 x = if bc T.toDomSeq x = bc T.toDomSeq x then v0 x else 0
      rw [if_pos rfl]
    · intro b _ hb
      show (if bc T.toDomSeq x = b.1 then v0 x else 0) = 0
      rw [if_neg]
      intro h
      exact hb (Subtype.ext h.symm)
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hsupp : ∀ y' : Bp T, ∀ x, x ∉ Blk T.toDomSeq ((T.toDomSeq).sc y'.1) y'.1 → gp y' x = 0 := by
    intro y' x hx
    show (if bc T.toDomSeq x = y'.1 then v0 x else 0) = 0
    rw [if_neg]
    intro h
    apply hx
    rw [← h]
    exact mem_blk_bc T x
  have hbound : ∀ y' : Bp T, ∀ x, ‖gp y' x‖ ≤ 2 * nrmD T w y' := by
    intro y' x
    show ‖if bc T.toDomSeq x = y'.1 then v0 x else 0‖ ≤ 2 * ‖w y'.1‖
    split_ifs with h
    · have hx : x ∈ Blk T.toDomSeq ((T.toDomSeq).sc y'.1) y'.1 := by rw [← h]; exact mem_blk_bc T x
      show ‖Ad (Wf T U (bc T.toDomSeq x) x)⁻¹ (extB T (RpL T w) (bc T.toDomSeq x))‖ ≤ 2 * ‖w y'.1‖
      rw [h, extB_RpL T w y'.1, if_pos y'.2]
      exact (hWS y'.1 y'.2 x hx (w y'.1)).2
    · rw [norm_zero]; positivity
  have hzero : ∀ y' : Bp T, y' ∉ Ys → gp y' = 0 := by
    intro y' hy'
    have hw0 : w y'.1 = 0 := by
      have := nrmD_ptI Ys μ y'
      rw [if_neg hy'] at this
      exact norm_eq_zero.1 this
    funext x
    show (if bc T.toDomSeq x = y'.1 then v0 x else 0) = 0
    split_ifs with h
    · show Ad (Wf T U (bc T.toDomSeq x) x)⁻¹ (extB T (RpL T w) (bc T.toDomSeq x)) = 0
      rw [h, extB_RpL T w y'.1, if_pos y'.2, hw0]
      simp [Ad]
    · rfl
  rw [hsplit, map_sum]
  refine (nrmB_sum_le _ _ _).trans ?_
  rw [← Finset.sum_subset (Finset.subset_univ Ys) (fun y' _ hy' => by rw [hzero y' hy', map_zero]; simp [nrmB])]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun y' hy' => ?_
  have h1 := hA (gp y') y' hy' (by unfold nrmD; positivity) (hsupp y') (hbound y') y hy
  have hw : nrmD T w y' = nrmD T μ y' := by rw [hwd, nrmD_ptI, if_pos hy']
  rw [hw] at h1
  refine h1.trans (le_of_eq ?_)
  ring

end Tools

variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {q : (WalkBridge.toScales S hM hR).Idx}
  (hq : (WalkBridge.toDomains S hM hR).InD q) {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)

/-- The local sequence of the cube (a notation, so that its terms stay syntactic). -/
local notation "TT" => cubeT hM hR hq hme heM

include hq in
/-- **The block seminorms of the two sequences agree within `3Ma_j` of the centre.** -/
lemma nrmB_local_eq {y : Site (SequenceAverages.N0 S)} (hy : dist (S.ef y) (cubeC hM hR (q := q)) ≤ 3 * sM S q.1)
    (hyS : y ∈ detB S.toDomSeq) (hyT : y ∈ detB (TT).toDomSeq) (f : Site (SequenceAverages.N0 S) → Mat) :
    nrmB TT f ⟨y, hyT⟩ = nrmB S f ⟨y, hyS⟩ := by
  unfold nrmB
  rw [sc_near_eq hM hR hq hme heM hy]
  rfl

/-- Points of `𝐁` within `2Ma_j` of the centre. -/
def NearPts (Y : Finset (Bp S)) : Prop := ∀ y ∈ Y, dist (S.ef y.1) (cubeC hM hR (q := q)) ≤ 2 * sM S q.1

open scoped Classical in
include hq in
/-- A site whose block centre is a point of `Y` within `2Ma_j` of the centre lies within `3Ma_j` of it. -/
lemma blkI_ne_near {Y : Finset (Bp S)} (hY : NearPts hM hR (q := q) Y) {x : Site (SequenceAverages.N0 S)}
    (h : blkI S Y x ≠ 0) : dist (S.ef x) (cubeC hM hR (q := q)) ≤ 3 * sM S q.1 := by
  have hs := sM_pos (S := S) q.1
  have heta := eta_pos (k := S.k) S.Lpos
  have hL3 : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
  have hm1 : 1 ≤ S.mM := by
    by_contra h0; push_neg at h0
    have : S.mM = 0 := by omega
    rw [this, pow_zero] at hM; omega
  have hmem : (⟨bc S.toDomSeq x, bc_mem_detB S x⟩ : Bp S) ∈ Y := by
    unfold blkI at h; by_contra h'; exact h (if_neg h')
  have hd := hY _ hmem
  have hsc1 : (S.toDomSeq).sc (bc S.toDomSeq x) ≤ (q.1 : ℕ) + 1 := sc_le_of_near hM hR hq (by linarith)
  have hdx := dist_blk_le (S := S) (mem_blk_bc S x)
  have hside : (S.L : ℝ) ^ (S.toDomSeq).sc (bc S.toDomSeq x) * eta S.L S.k ≤ sM S q.1 := by
    have h1 : (S.L : ℝ) ^ (S.toDomSeq).sc (bc S.toDomSeq x) ≤ (S.L : ℝ) ^ ((q.1 : ℕ) + 1) :=
      pow_le_pow_right₀ (by linarith) hsc1
    have h2 : (S.L : ℝ) ^ ((q.1 : ℕ) + 1) ≤ (S.L : ℝ) ^ S.mM * (S.L : ℝ) ^ (q.1 : ℕ) := by
      rw [pow_succ, mul_comm]
      exact mul_le_mul_of_nonneg_right (le_self_pow₀ (by linarith) (by omega)) (by positivity)
    have e : sM S q.1 = ((S.L : ℝ) ^ S.mM * (S.L : ℝ) ^ (q.1 : ℕ)) * eta S.L S.k := by
      simp only [sM, sp]; push_cast; ring
    rw [e]; exact mul_le_mul_of_nonneg_right (h1.trans h2) heta.le
  have := dist_triangle (S.ef x) (S.ef (bc S.toDomSeq x)) (cubeC hM hR (q := q))
  linarith

open scoped Classical in
set_option maxHeartbeats 3200000 in
include hq in
/-- **A local block bound of sources read in the given sequence**: if `T 1_{Ys}` has, in the local sequence, the block
bound `(b, p, δ)` from the local points whose block centre (in the given sequence) lies in `Ys`, then
`1_{Xo}T1_{Ys}` has the block bound `(b, p, δ)` in the given sequence from `Ys` to `Xo`, for sets of points within
`2Ma_j` of the centre: there the blocks, the block seminorms, and the spacings coincide, and `d ≤ d_□`. -/
theorem BB_given_of_local_B
    {Top : (Site (SequenceAverages.N0 S) → Mat) → (Site (SequenceAverages.N0 S) → Mat)}
    {Xo Ys : Finset (Bp S)} (hXo : NearPts hM hR (q := q) Xo) (hYs : NearPts hM hR (q := q) Ys)
    {b δ : ℝ} {p : ℤ} (hb : 0 ≤ b) (hδ : 0 ≤ δ)
    (hT : BB (aB TT) (dB TT) (fun f => Top (hmul (blkI S Ys) f)) (nrmB TT) (nrmB TT) Finset.univ
      (Finset.univ.filter fun y' : Bp TT => blkI S Ys y'.1 ≠ 0) b p δ) :
    BB (aB S) (dB S) (fun f => hmul (blkI S Xo) (Top (hmul (blkI S Ys) f))) (nrmB S) (nrmB S) Xo Ys b p δ := by
  have hs := sM_pos (S := S) q.1
  intro f y
  refine ⟨fun hy => by rw [nrmB_blkI, if_neg hy], fun hy => ?_⟩
  rw [nrmB_blkI, if_pos hy]
  have hyc := hXo y hy
  have hyT : y.1 ∈ detB (TT).toDomSeq := (detB_near_iff hM hR hq hme heM (y := y.1) (by linarith)).2 y.2
  have hT' := (hT f ⟨y.1, hyT⟩).2 (Finset.mem_univ _)
  have haB : aB TT ⟨y.1, hyT⟩ = aB S y := aB_local_eq hM hR hq hme heM (by linarith) y.2 hyT
  rw [haB, nrmB_local_eq hM hR hq hme heM (by linarith) y.2 hyT] at hT'
  have hba : 0 ≤ b * aB S y ^ p := mul_nonneg hb (zpow_pos (aB_pos S y) _).le
  refine hT'.trans (mul_le_mul_of_nonneg_left ?_ hba)
  -- the sum over the local points
  set F : Site (SequenceAverages.N0 S) → ℝ := fun z =>
    if h : blkI S Ys z ≠ 0 ∧ z ∈ detB S.toDomSeq then
      Real.exp (-(δ * (TT).dF y.1 z)) * nrmB S f ⟨z, h.2⟩ else 0 with hFd
  have hF0 : ∀ z, 0 ≤ F z := fun z => by
    simp only [hFd]; split_ifs
    · exact mul_nonneg (Real.exp_pos _).le (nrmB_nonneg _ _)
    · exact le_rfl
  have hFs : ∀ z, F z ≠ 0 → dist (S.ef z) (cubeC hM hR (q := q)) ≤ 3 * sM S q.1 := fun z hz0 => by
    by_cases h : blkI S Ys z ≠ 0
    · exact blkI_ne_near hM hR hq hYs h
    · exact absurd (by simp only [hFd]; rw [dif_neg (fun h' => h h'.1)]) hz0
  have hT_eq : ∀ y' ∈ Finset.univ.filter (fun y' : Bp TT => blkI S Ys y'.1 ≠ 0),
      Real.exp (-(δ * dB TT ⟨y.1, hyT⟩ y')) * nrmB TT f y' = F y'.1 := fun y' hy' => by
    have hne : blkI S Ys y'.1 ≠ 0 := (Finset.mem_filter.1 hy').2
    have hnear := blkI_ne_near hM hR hq hYs hne
    have hy'S : y'.1 ∈ detB S.toDomSeq := (detB_near_iff hM hR hq hme heM (y := y'.1) hnear).1 y'.2
    simp only [hFd]
    rw [dif_pos ⟨hne, hy'S⟩, nrmB_local_eq hM hR hq hme heM hnear hy'S y'.2]
    rfl
  calc ∑ y' ∈ Finset.univ.filter (fun y' : Bp TT => blkI S Ys y'.1 ≠ 0),
        Real.exp (-(δ * dB TT ⟨y.1, hyT⟩ y')) * nrmB TT f y'
      = ∑ y' ∈ Finset.univ.filter (fun y' : Bp TT => blkI S Ys y'.1 ≠ 0), F y'.1 := Finset.sum_congr rfl hT_eq
    _ ≤ ∑ y' : Bp TT, F y'.1 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun z _ _ => hF0 _
    _ ≤ ∑ y' : Bp S, F y'.1 := sum_BpT_le hM hR hq hme heM F hF0 hFs
    _ ≤ ∑ y' ∈ Ys, Real.exp (-(δ * dB S y y')) * nrmB S f y' := by
        rw [← Finset.sum_subset (Finset.subset_univ Ys) (fun y' _ hy' => by
          simp only [hFd]
          rw [dif_neg]
          rintro ⟨hne, -⟩
          exact hne (by rw [blkI_of_mem Ys (y := y') (mem_blk_of_detB' y'), if_neg hy']))]
        refine Finset.sum_le_sum fun y' hy' => ?_
        simp only [hFd]
        split_ifs with h
        · refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (nrmB_nonneg _ _)
          have hdd : S.dF y.1 y'.1 ≤ (TT).dF y.1 y'.1 := dF_cube_ge hM hR hme heM hq (r := 0) (by norm_num) _ _
          have := mul_le_mul_of_nonneg_left hdd hδ
          unfold dB
          linarith
        · exact mul_nonneg (Real.exp_pos _).le (nrmB_nonneg _ _)

end WalkLocal
end CoreLean

end
