module

public import CoreLean.GA5
public import CoreLean.WalkProjIIIT123
public import CoreLean.WalkTA6e

@[expose] public section

/-! # `lem:g-walks`: block bounds and the calculus of `lem:composition`; the factor `χC_□χQ'` of `ℬ_□`

BALABAN_CORE.tex, proof of `lem:g-walks`, "terms of one cube" (l. 9968): "By the local block bounds and
Lemma `composition` in the local sequence: … `ℬ_□ ≔ χDG'_□Q'^*χC_□χQ'`, `(4c_Σ³L¹²B_sf², −3, ½δ)`". The block bounds of the
walk families (`HasBlockBound`, spacings `a₀L^{j(y)}`) and those of the calculus of `lem:composition` (`BB`, spacings
`L^{j(y)}`, on finite sets of points of `𝐁`) are the same statement up to the factor `a₀^p`; the norm of sources on a block
is the block maximum (`sourceKind_le_nrmB`, `nrmB_le_sourceKind`). The factor `χC_□χQ'` of `ℬ_□` has the bound
`(2√N K_c, −4, θ)` from `□` to `□`: `χC_□χ` from the kernel bound of the local block inverse (`inCq_BB`), `Q'` by
`‖(Q'g)(y)‖ ≤ 2[g]_y` (`Qd_le`, `BB_diag_right`).
* `sourceKind_blk_eq`, `ptsIn`, `BB_of_HB_pt_src`, `HB_of_BB_src_src`, `gwCQ`, `gwCQ_apply`, `gwCQ_BB`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SFBounds WalkBridge SequenceOperators WalkLocal PartitionUnity SmallFieldBlocks
  SFAnalytic CompressedInverse SequenceSymmetry SmallFieldDecay RelativeAverage Transports BlockCalc SFBox

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The norm of sources on a block is the block maximum.** -/
lemma sourceKind_blk_eq {S : SeqDom} (U : Config N (SequenceAverages.N0 S)) (k : Site (SequenceAverages.N0 S) → Mat)
    (z : Bp S) : (sourceKind (N := N) (S := S)).blk U k z = nrmB S k z :=
  le_antisymm (sourceKind_le_nrmB U k z) (nrmB_le_sourceKind U k z)

open scoped Classical in
/-- The points of `𝐁` in a set of sites, as a finite set. -/
def ptsIn {S : SeqDom} (X : Set (Site (SequenceAverages.N0 S))) : Finset (Bp S) :=
  Finset.univ.filter fun y => y.1 ∈ X

lemma vbs_zpow {S : SeqDom} (y : Bp S) (p : ℤ) :
    WalkLocal.vectorBlockSpacing S y.1 ^ p = SequenceAverages.a0 S ^ p * aB S y ^ p := by
  unfold WalkLocal.vectorBlockSpacing aB
  rw [mul_zpow]

open scoped Classical in
/-- **A block bound from data to sources is a bound of `lem:composition`.** -/
lemma BB_of_HB_pt_src {S : SeqDom} {U : Config N (SequenceAverages.N0 S)}
    {T : (Site (SequenceAverages.N0 S) → Mat) → Site (SequenceAverages.N0 S) → Mat}
    {X : Set (Site (SequenceAverages.N0 S))} {b : ℝ} {p : ℤ} {δ : ℝ}
    (h : HasBlockBound (pointDataKind (N := N) (S := S)) sourceKind U T X b p δ) :
    BB (aB S) (dB S) T (nrmD S) (nrmB S) (ptsIn X) (ptsIn X) (b * SequenceAverages.a0 S ^ p) p δ := by
  intro f y
  refine ⟨fun hy => ?_, fun hy => ?_⟩
  · have hy' : y.1 ∉ X := fun h' => hy (Finset.mem_filter.2 ⟨Finset.mem_univ _, h'⟩)
    have h0 := h.2.1 f y hy'
    rw [sourceKind_blk_eq] at h0
    exact h0
  · have hy' : y.1 ∈ X := (Finset.mem_filter.1 hy).2
    have h1 := h.2.2 f y hy'
    rw [sourceKind_blk_eq, vbs_zpow] at h1
    refine h1.trans (le_of_eq ?_)
    unfold ptsIn
    simp only [mul_assoc]
    rfl

open scoped Classical in
/-- **A bound of `lem:composition` from sources to sources is a block bound** of an operator reading its argument on
`X`, with the points of the inputs in `X`. -/
lemma HB_of_BB_src_src {S : SeqDom} {U : Config N (SequenceAverages.N0 S)}
    {T : (Site (SequenceAverages.N0 S) → Mat) → Site (SequenceAverages.N0 S) → Mat}
    {X : Set (Site (SequenceAverages.N0 S))} {Xi : Finset (Bp S)} {b : ℝ} {p : ℤ} {δ : ℝ} (hb : 0 ≤ b)
    (hXi : ∀ y ∈ Xi, y.1 ∈ X) (hrd : ∀ f, T f = T ((sourceKind (N := N) (S := S)).rest X f))
    (h : BB (aB S) (dB S) T (nrmB S) (nrmB S) (ptsIn X) Xi (b * SequenceAverages.a0 S ^ p) p δ) :
    HasBlockBound (sourceKind (N := N) (S := S)) sourceKind U T X b p δ := by
  refine ⟨hrd, fun f y hy => ?_, fun f y hy => ?_⟩
  · rw [sourceKind_blk_eq]
    exact (h f y).1 fun h' => hy (Finset.mem_filter.1 h').2
  · rw [sourceKind_blk_eq, vbs_zpow]
    have h1 := (h f y).2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hy⟩)
    refine h1.trans ?_
    have hv : 0 ≤ b * (SequenceAverages.a0 S ^ p * aB S y ^ p) :=
      mul_nonneg hb (mul_nonneg (zpow_pos (SequenceAverages.a0_pos S) _).le (zpow_pos (aB_pos S y) _).le)
    calc b * SequenceAverages.a0 S ^ p * aB S y ^ p * ∑ y' ∈ Xi, Real.exp (-(δ * dB S y y')) * nrmB S f y'
        = b * (SequenceAverages.a0 S ^ p * aB S y ^ p) *
            ∑ y' ∈ Xi, Real.exp (-(δ * S.dF y.1 y'.1)) * nrmB S f y' := by ring_nf; rfl
      _ ≤ b * (SequenceAverages.a0 S ^ p * aB S y ^ p) *
            ∑ y' ∈ Finset.univ.filter (fun y' : WalkLocal.Bp S => y'.1 ∈ X),
              Real.exp (-(δ * S.dF y.1 y'.1)) * nrmB S f y' := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
            (fun z hz => Finset.mem_filter.2 ⟨Finset.mem_univ _, hXi z hz⟩)
            fun _ _ _ => mul_nonneg (Real.exp_pos _).le (nrmB_nonneg _ _)) hv
      _ = _ := by
          refine congrArg _ (Finset.sum_congr rfl fun z _ => ?_)
          rw [sourceKind_blk_eq]

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)]

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Op" => Module.End ℂ (Fine → Mat)

/-- **`χC_□χQ'`**, from sources to data. -/
def gwCQ {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S)) (q : Cube S hM hR) : Op :=
  hmulL (inC hM hR (q := q)) * blockDirichletLocalInv hM hR hme heM hD hG U q * hmulL (inC hM hR (q := q)) *
    Qd S U

lemma gwCQ_apply {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S)) {q : Cube S hM hR}
    (hq : (toDomainsDirichlet S hM hR hD).InD q) (f : Fine → Mat) :
    gwCQ hme heM hD hG U q f = hmul (inC hM hR (q := q))
      (CqX hM hR (inD_of_inDdir S hM hR hD hq) hme heM (scalarCubeDir (S := S) hM hR hme heM hD q) hG U (hmul (inC hM hR (q := q)) (Qd S U f))) := by
  have hL : blockDirichletLocalInv hM hR hme heM hD hG U q =
      blockSiteInverse hG (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
        (scalarCubeDir (S := S) hM hR hme heM hD q) U := by
    unfold blockDirichletLocalInv; exact dite_eq_left hq
  unfold gwCQ
  rw [Module.End.mul_apply, Module.End.mul_apply, Module.End.mul_apply, hL]
  rfl

open scoped Classical in
/-- **The bound of `χC_□χQ'`** from `□` to `□`, `(2√N K_c, −4, θ)`, from sources to data. -/
theorem gwCQ_BB {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S)) {Kc θ : ℝ}
    (hKc : 0 ≤ Kc) (hθ : 0 ≤ θ) {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (hWS : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y, ∀ Z : Mat,
      ‖Ad (Wf S U y x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf S U y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hloc : ∀ (b b' : SequenceIndex.BPt (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)) (Z : Mat),
      hs (blockInvD (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) hG (fun _ => True)
          (fun W => LogM (W : Mat)) U 1 (scalarCubeDir (S := S) hM hR hme heM hD q)
          (Pi.single b' Z) b) ≤
        Kc * (((S.L : ℝ) ^ (4 * ((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq).sc
          (ptOfBP (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) b))))⁻¹ *
          (Real.exp (-(θ * (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).dF
            (ptOfBP (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) b)
            (ptOfBP (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) b'))) * hs Z)) :
    BB (aB S) (dB S) (gwCQ hme heM hD hG U q) (nrmB S) (nrmD S) (inF hM hR (q := q)) (inF hM hR (q := q))
      (Real.sqrt N * Kc * 2) (-4) θ := by
  have hq' := inD_of_inDdir S hM hR hD hq
  have h1 := inCq_BB hM hR hq' hme heM hG U hKc hθ hloc
  have h2 := BB_diag_right (fun y => S.dF_self y.1) (fun v y => nrmB_nonneg v y) (fun v y => nrmD_nonneg S v y)
    (by norm_num : (0 : ℝ) ≤ 2) h1 (fun v y => Qd_le S U hWS v y)
    (fun y _ => mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hKc) (zpow_pos (aB_pos S y) _).le)
  have e : (gwCQ hme heM hD hG U q : (Fine → Mat) → Fine → Mat) = (fun f => hmul (inC hM hR (q := q))
      (CqX hM hR hq' hme heM (scalarCubeDir (S := S) hM hR hme heM hD q) hG U (hmul (inC hM hR (q := q)) f))) ∘ (Qd S U) := by
    funext f
    exact gwCQ_apply hme heM hD hG U hq f
  exact (congrArg (fun T => BB (aB S) (dB S) T (nrmB S) (nrmD S) (inF hM hR (q := q)) (inF hM hR (q := q))
    (Real.sqrt N * Kc * 2) (-4) θ) e).mpr h2

end WalkFamilies
end CoreLean

end
