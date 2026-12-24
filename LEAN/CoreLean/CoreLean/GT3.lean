module

public import CoreLean.GT2

@[expose] public section

/-! # `lem:g-walks`: reading a block bound of the local sequence at every site

BALABAN_CORE.tex, proof of `lem:g-walks`, `𝒯⁵_□`: the operator of the local part bounds a `0`-form `g` supported in a
block meeting `□_h` by `…a_{j(y)}^{-1}e^{-2^{-8}δd}‖g‖_∞` at every output site. From a block bound `(b, −1, δ)` of an
operator of the local sequence on the inputs in the blocks of `Y` (points within `2M_wa_j` of the centre of `□`): at a
site `x`, `|T f(x)| ≤ ‖Tf‖_{∞,Δ_□(y_□(x))}`; the spacing at the output is moved to the input
(`(a_{j(y)})^{-1} ≤ L(a_{j(y'')})^{-1}e^{εd}`, `aB_dn`, with `ε ≤ δ/2`); the local blocks of the inputs are those of the
given sequence (`nrmB_local_eq`, `aB_local_eq`), the sum over them is at most the sum over the points of `Y`
(`sum_BpT_le`), and the local distance dominates the given one (`dF_cube_ge`).
* `pt_given_of_local`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom SmallFieldBlocks SmallFieldDecay SFBounds SequenceOperators SFBox WalkBridge PartitionUnity
  CompressedInverse BlockCalc WalkIdentities WalksG

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {q : (WalkBridge.toScales S hM hR).Idx}
  (hq : (WalkBridge.toDomains S hM hR).InD q) {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)

/-- The local sequence of the cube (a notation, so that its terms stay syntactic). -/
local notation "TT" => cubeT hM hR hq hme heM

open scoped Classical in
include hq in
/-- **A block bound `(b, −1, δ)` of the local sequence read at a site**:
`|Tf(x)| ≤ bL Σ_{y' ∈ Y}e^{-(δ/2)d(y_□(x), y')}a_{j(y')}^{-1}‖f‖_{∞,Δ(y')}` for the inputs in the blocks of `Y`. -/
theorem pt_given_of_local
    {Top : (Site (SequenceAverages.N0 S) → Mat) → (Site (SequenceAverages.N0 S) → Mat)}
    {Ys : Finset (Bp S)} (hYs : NearPts hM hR (q := q) Ys) {b δ : ℝ} (hb : 0 ≤ b) (hδ : 0 ≤ δ)
    (hεT : Real.log (TT).L / (((TT).R * (TT).L ^ (TT).mM : ℕ) : ℝ) ≤ δ / 2)
    (hT : BB (aB TT) (dB TT) (fun f => Top (hmul (blkI S Ys) f)) (nrmB TT) (nrmB TT) Finset.univ
      (Finset.univ.filter fun y' : Bp TT => blkI S Ys y'.1 ≠ 0) b (-1) δ)
    (f : Site (SequenceAverages.N0 S) → Mat) (x : Site (SequenceAverages.N0 S)) :
    ‖Top (hmul (blkI S Ys) f) x‖ ≤ b * ((TT).L : ℝ) *
      ∑ y' ∈ Ys, Real.exp (-(δ / 2 * S.dF (bc (TT).toDomSeq x) y'.1)) * ((aB S y')⁻¹ * nrmB S f y') := by
  have hs := sM_pos (S := S) q.1
  have hL0 : (0 : ℝ) ≤ (TT).L := by positivity
  set yT : Bp TT := ⟨bc (TT).toDomSeq x, bc_mem_detB TT x⟩ with hyT
  have h0 : ‖Top (hmul (blkI S Ys) f) x‖ ≤ nrmB TT (Top (hmul (blkI S Ys) f)) yT :=
    norm_le_nrmB (S := TT) _ yT (SFBounds.mem_blk_bc TT x)
  have h1 := (hT f yT).2 (Finset.mem_univ _)
  refine h0.trans (h1.trans ?_)
  rw [zpow_neg_one]
  -- the spacing at the output moved to the input
  have hterm : ∀ y'' : Bp TT, (aB TT yT)⁻¹ * (Real.exp (-(δ * dB TT yT y'')) * nrmB TT f y'') ≤
      ((TT).L : ℝ) * (Real.exp (-(δ / 2 * (TT).dF yT.1 y''.1)) * ((aB TT y'')⁻¹ * nrmB TT f y'')) := by
    intro y''
    have hdn := aB_dn TT y'' yT
    have hd0 : 0 ≤ dB TT yT y'' := dB_nonneg _ _ _
    have hsym : dB TT y'' yT = dB TT yT y'' := (TT).dF_comm _ _
    rw [hsym] at hdn
    have hE : Real.exp (Real.log (TT).L / (((TT).R * (TT).L ^ (TT).mM : ℕ) : ℝ) * dB TT yT y'') *
        Real.exp (-(δ * dB TT yT y'')) ≤ Real.exp (-(δ / 2 * (TT).dF yT.1 y''.1)) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have : dB TT yT y'' = (TT).dF yT.1 y''.1 := rfl
      rw [this] at hd0 ⊢
      nlinarith
    have hn := nrmB_nonneg (S := TT) f y''
    have hai := inv_nonneg.2 (aB_pos TT y'').le
    calc (aB TT yT)⁻¹ * (Real.exp (-(δ * dB TT yT y'')) * nrmB TT f y'')
        ≤ (((TT).L : ℝ) * (aB TT y'')⁻¹ *
            Real.exp (Real.log (TT).L / (((TT).R * (TT).L ^ (TT).mM : ℕ) : ℝ) * dB TT yT y'')) *
          (Real.exp (-(δ * dB TT yT y'')) * nrmB TT f y'') :=
          mul_le_mul_of_nonneg_right hdn (by positivity)
      _ = ((TT).L : ℝ) * ((Real.exp (Real.log (TT).L / (((TT).R * (TT).L ^ (TT).mM : ℕ) : ℝ) * dB TT yT y'') *
          Real.exp (-(δ * dB TT yT y''))) * ((aB TT y'')⁻¹ * nrmB TT f y'')) := by ring
      _ ≤ ((TT).L : ℝ) * (Real.exp (-(δ / 2 * (TT).dF yT.1 y''.1)) * ((aB TT y'')⁻¹ * nrmB TT f y'')) := by
          gcongr
  -- the sum over the local points of `Y`
  set F : Site (SequenceAverages.N0 S) → ℝ := fun z =>
    if h : blkI S Ys z ≠ 0 ∧ z ∈ detB S.toDomSeq then
      Real.exp (-(δ / 2 * (TT).dF yT.1 z)) * ((aB S ⟨z, h.2⟩)⁻¹ * nrmB S f ⟨z, h.2⟩) else 0 with hFd
  have hF0 : ∀ z, 0 ≤ F z := fun z => by
    simp only [hFd]; split_ifs with h
    · exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (inv_nonneg.2 (aB_pos S _).le) (nrmB_nonneg _ _))
    · exact le_rfl
  have hFs : ∀ z, F z ≠ 0 → dist (S.ef z) (cubeC hM hR (q := q)) ≤ 3 * sM S q.1 := fun z hz0 => by
    by_cases h : blkI S Ys z ≠ 0
    · exact blkI_ne_near hM hR hq hYs h
    · exact absurd (by simp only [hFd]; rw [dif_neg (fun h' => h h'.1)]) hz0
  have hT_eq : ∀ y' ∈ Finset.univ.filter (fun y' : Bp TT => blkI S Ys y'.1 ≠ 0),
      Real.exp (-(δ / 2 * (TT).dF yT.1 y'.1)) * ((aB TT y')⁻¹ * nrmB TT f y') = F y'.1 := fun y' hy' => by
    have hne : blkI S Ys y'.1 ≠ 0 := (Finset.mem_filter.1 hy').2
    have hnear := blkI_ne_near hM hR hq hYs hne
    have hy'S : y'.1 ∈ detB S.toDomSeq := (detB_near_iff hM hR hq hme heM (y := y'.1) hnear).1 y'.2
    simp only [hFd]
    rw [dif_pos ⟨hne, hy'S⟩, nrmB_local_eq hM hR hq hme heM hnear hy'S y'.2,
      aB_local_eq hM hR hq hme heM hnear hy'S y'.2]
  have hS0 : 0 ≤ ∑ y' ∈ Ys, Real.exp (-(δ / 2 * S.dF (bc (TT).toDomSeq x) y'.1)) * ((aB S y')⁻¹ * nrmB S f y') :=
    Finset.sum_nonneg fun y' _ => mul_nonneg (Real.exp_pos _).le
      (mul_nonneg (inv_nonneg.2 (aB_pos S _).le) (nrmB_nonneg _ _))
  calc b * (aB TT yT)⁻¹ * ∑ y'' ∈ Finset.univ.filter (fun y' : Bp TT => blkI S Ys y'.1 ≠ 0),
        Real.exp (-(δ * dB TT yT y'')) * nrmB TT f y''
      = b * ∑ y'' ∈ Finset.univ.filter (fun y' : Bp TT => blkI S Ys y'.1 ≠ 0),
          (aB TT yT)⁻¹ * (Real.exp (-(δ * dB TT yT y'')) * nrmB TT f y'') := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ b * ∑ y'' ∈ Finset.univ.filter (fun y' : Bp TT => blkI S Ys y'.1 ≠ 0),
          ((TT).L : ℝ) * (Real.exp (-(δ / 2 * (TT).dF yT.1 y''.1)) * ((aB TT y'')⁻¹ * nrmB TT f y'')) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y'' _ => hterm y'') hb
    _ = b * ((TT).L : ℝ) * ∑ y'' ∈ Finset.univ.filter (fun y' : Bp TT => blkI S Ys y'.1 ≠ 0),
          Real.exp (-(δ / 2 * (TT).dF yT.1 y''.1)) * ((aB TT y'')⁻¹ * nrmB TT f y'') := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ => by ring
    _ = b * ((TT).L : ℝ) * ∑ y'' ∈ Finset.univ.filter (fun y' : Bp TT => blkI S Ys y'.1 ≠ 0), F y''.1 := by
        rw [Finset.sum_congr rfl hT_eq]
    _ ≤ b * ((TT).L : ℝ) * ∑ y' : Bp S, F y'.1 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun z _ _ => hF0 _).trans
          (sum_BpT_le hM hR hq hme heM F hF0 hFs)
    _ ≤ b * ((TT).L : ℝ) *
          ∑ y' ∈ Ys, Real.exp (-(δ / 2 * S.dF (bc (TT).toDomSeq x) y'.1)) * ((aB S y')⁻¹ * nrmB S f y') := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [← Finset.sum_subset (Finset.subset_univ Ys) (fun y' _ hy' => by
          simp only [hFd]
          rw [dif_neg]
          rintro ⟨hne, -⟩
          exact hne (by rw [blkI_of_mem Ys (y := y') (mem_blk_of_detB' y'), if_neg hy']))]
        refine Finset.sum_le_sum fun y' hy' => ?_
        simp only [hFd]
        split_ifs with h
        · refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_)
            (mul_nonneg (inv_nonneg.2 (aB_pos S _).le) (nrmB_nonneg _ _))
          have hdd : S.dF (bc (TT).toDomSeq x) y'.1 ≤ (TT).dF (bc (TT).toDomSeq x) y'.1 :=
            dF_cube_ge hM hR hme heM hq (r := 0) (by norm_num) _ _
          have := mul_le_mul_of_nonneg_left hdd (by linarith : (0 : ℝ) ≤ δ / 2)
          show -(δ / 2 * (TT).dF (bc (TT).toDomSeq x) y'.1) ≤ -(δ / 2 * S.dF (bc (TT).toDomSeq x) y'.1)
          linarith
        · exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (inv_nonneg.2 (aB_pos S _).le) (nrmB_nonneg _ _))

end WalkLocal
end CoreLean

end
