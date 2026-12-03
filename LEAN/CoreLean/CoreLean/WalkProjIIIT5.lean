/-
The fifth term of `lem:projection-difference`(iii) (BALABAN_CORE.tex: the product
`𝒟G'_□Q'^*_□((1 - χ)C_□ + χC_□(1 - χ))Q'_□G'_□u` of the second line, in which "a point of the chain … lies outside
`□`, at a distance of at least `M/(4L³)` from the inner point", with the rates "`½δ` … in the local sequence"): on the
fine model, the whole product is bounded in the local sequence, with the gain `e^{-(δ/2)D}` where the chain leaves `□`
(the local distance being at least the given one, `dF_cube_ge`, and the inner points being at the distance at least
`D` from every site outside `□`, `hinner`), and read in the given sequence on `□` (`BB_given_of_local_B`).

* `bc_local_eq`, `nrmB_blkI_local`, `BB_blk_in_local`;
* `T5a_BB`: `1_□𝒟G'_□Q'^*_□(1 - χ)C_□Q'_□G'_□1_Y`; `T5b_BB`: `1_□𝒟G'_□Q'^*_□χC_□(1 - χ)Q'_□G'_□1_Y`.
-/
import CoreLean.WalkProjIIIT4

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

include hq in
/-- The block centres of the two sequences agree within `3Ma_j` of the centre. -/
lemma bc_local_eq {x : Site (SequenceAverages.N0 S)} (hx : dist (S.ef x) (cubeC hM hR (q := q)) ≤ 3 * sM S q.1) :
    bc (TT).toDomSeq x = bc S.toDomSeq x := by
  unfold bc; rw [sc_near_eq hM hR hq hme heM hx]; rfl

open scoped Classical in
include hq in
/-- **The restriction to the blocks of `Y` in the local block seminorms**: it vanishes on the local blocks whose
centre is not the centre of a block of `Y`. -/
lemma nrmB_blkI_local {Yin : Finset (Bp S)} (hY : NearPts hM hR (q := q) Yin) (f : Site (SequenceAverages.N0 S) → Mat)
    (y' : Bp TT) :
    nrmB TT (hmul (blkI S Yin) f) y' ≤ if blkI S Yin y'.1 ≠ 0 then nrmB TT f y' else 0 := by
  split_ifs with h0
  · refine nrmB_le_of (nrmB_nonneg _ _) fun x hx => ?_
    show ‖((blkI S Yin x : ℝ) : ℂ) • f x‖ ≤ _
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (blkI_abs _ _)).trans (norm_le_nrmB (S := TT) f y' hx)
  · refine nrmB_le_of le_rfl fun x hx => ?_
    show ‖((blkI S Yin x : ℝ) : ℂ) • f x‖ ≤ 0
    have hx0 : blkI S Yin x = 0 := by
      by_contra hne
      have hnear := blkI_ne_near hM hR hq hY hne
      have hbT : bc (TT).toDomSeq x = y'.1 := bc_of_mem_blk (TT).toDomSeq y'.2 hx
      have hbS : bc S.toDomSeq x = y'.1 := (bc_local_eq hM hR hq hme heM hnear).symm.trans hbT
      apply h0
      have e : (⟨bc S.toDomSeq y'.1, bc_mem_detB S y'.1⟩ : Bp S) = ⟨bc S.toDomSeq x, bc_mem_detB S x⟩ := by
        apply Subtype.ext
        show bc S.toDomSeq y'.1 = bc S.toDomSeq x
        have hyS : y'.1 ∈ detB S.toDomSeq := hbS ▸ bc_mem_detB S x
        rw [bc_of_detB S hyS, hbS]
      unfold blkI at hne ⊢
      rw [e]
      exact hne
    rw [hx0]; simp

open scoped Classical in
include hq in
/-- **A restriction of the inputs to the blocks of `Y`** in the local sequence. -/
theorem BB_blk_in_local {Yin : Finset (Bp S)} (hY : NearPts hM hR (q := q) Yin) {V : Type*} {nrm₂ : V → Bp TT → ℝ}
    {A : (Site (SequenceAverages.N0 S) → Mat) → V} {Xo : Finset (Bp TT)} {b δ : ℝ} {p : ℤ} (hb : 0 ≤ b)
    (h : BB (aB TT) (dB TT) A (nrmB TT) nrm₂ Xo Finset.univ b p δ) :
    BB (aB TT) (dB TT) (fun f => A (hmul (blkI S Yin) f)) (nrmB TT) nrm₂ Xo
      (Finset.univ.filter fun y' : Bp TT => blkI S Yin y'.1 ≠ 0) b p δ := by
  intro f y
  refine ⟨(h _ y).1, fun hy => ((h _ y).2 hy).trans ?_⟩
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hb (zpow_pos (aB_pos TT y) _).le)
  rw [Finset.sum_filter]
  refine Finset.sum_le_sum fun y' _ => ?_
  have h1 := nrmB_blkI_local hM hR hq hme heM hY f y'
  split_ifs at h1 ⊢ with h0
  · exact mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
  · exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le h1 |>.trans le_rfl

open scoped Classical in
include hq in
lemma inF_near : NearPts hM hR (q := q) (inF hM hR (q := q)) := fun y hy => by
  have hs := sM_pos (S := S) q.1
  have := inC_ne hM hR (Finset.mem_filter.1 hy).2
  linarith

open scoped Classical in
include hq in
/-- The inner distance in the local sequence: the local points outside `□` and the local points whose block centre is
a point of `Y` are at the local distance at least `D`. -/
lemma hfar_local {Yin : Finset (Bp S)} (hY : NearPts hM hR (q := q) Yin) {D : ℝ}
    (hinner : ∀ y' ∈ Yin, ∀ z : Site (SequenceAverages.N0 S), inC hM hR (q := q) z = 0 → D ≤ S.dF z y'.1) :
    ∀ y ∈ Finset.univ.filter (fun y : Bp TT => 1 - inC (S := S) hM hR (q := q) y.1 ≠ 0),
      ∀ y' ∈ Finset.univ.filter (fun y' : Bp TT => blkI S Yin y'.1 ≠ 0), D ≤ dB TT y y' := by
  intro y hy y' hy'
  have hy0 := one_sub_inC_ne hM hR (Finset.mem_filter.1 hy).2
  have hne : blkI S Yin y'.1 ≠ 0 := (Finset.mem_filter.1 hy').2
  have hnear := blkI_ne_near hM hR hq hY hne
  have hy'S : y'.1 ∈ detB S.toDomSeq := (detB_near_iff hM hR hq hme heM (y := y'.1) hnear).1 y'.2
  have hmem : (⟨bc S.toDomSeq y'.1, bc_mem_detB S y'.1⟩ : Bp S) ∈ Yin := by
    unfold blkI at hne; by_contra h'; exact hne (if_neg h')
  have h1 : D ≤ S.dF y.1 (bc S.toDomSeq y'.1) := hinner _ hmem y.1 hy0
  rw [show bc S.toDomSeq y'.1 = y'.1 from bc_of_detB S hy'S] at h1
  have h2 : S.dF y.1 y'.1 ≤ (TT).dF y.1 y'.1 := dF_cube_ge hM hR hme heM hq (r := 0) (by norm_num) _ _
  exact h1.trans h2

open scoped Classical in
set_option maxHeartbeats 3200000 in
include hq in
/-- **The first part of the fifth term** `1_□𝒟G'_□Q'^*_□(1 - χ)C_□Q'_□G'_□1_Y`, bounded in the local sequence and
read in the given one. -/
theorem T5a_BB [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S))
    (hWST : ∀ y ∈ detB (cubeT hM hR hq hme heM).toDomSeq,
      ∀ x ∈ Blk (cubeT hM hR hq hme heM).toDomSeq (((cubeT hM hR hq hme heM).toDomSeq).sc y) y, ∀ Z : Mat,
        ‖Ad (Wf (cubeT hM hR hq hme heM) U y x) Z‖ ≤ 2 * ‖Z‖ ∧
          ‖Ad (Wf (cubeT hM hR hq hme heM) U y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (Yin : Finset (Bp S)) (hY : NearPts hM hR (q := q) Yin) (Dl : Module.End ℂ (Site (SequenceAverages.N0 S) → Mat))
    {bGT Kc θ bDT ρ cT D : ℝ} {pD : ℤ} (hbGT : 0 ≤ bGT) (hKc : 0 ≤ Kc) (hbDT : 0 ≤ bDT) (hρ : 0 ≤ ρ) (hθ : ρ ≤ θ)
    (hGT : BB (aB TT) (dB TT) (GpT hM hR hq hme heM hG U) (nrmB TT) (nrmB TT) Finset.univ Finset.univ bGT 2 ρ)
    (hDGT : BB (aB TT) (dB TT) (fun g => Dl (GpT hM hR hq hme heM hG U g)) (nrmB TT) (nrmB TT) Finset.univ
      Finset.univ bDT pD ρ)
    (hloc : ∀ (b b' : SequenceIndex.BPt (cubeT hM hR hq hme heM)) (Z : Mat),
      hs (blockInvD (cubeT hM hR hq hme heM) hG (fun _ => True) (fun W => LogM (W : Mat)) U 1
          (cubeD (S := S) hM hR hq hme heM) (Pi.single b' Z) b) ≤
        Kc * (((S.L : ℝ) ^ (4 * ((cubeT hM hR hq hme heM).toDomSeq).sc (ptOfBP (cubeT hM hR hq hme heM) b))))⁻¹ *
          (Real.exp (-(θ * (cubeT hM hR hq hme heM).dF (ptOfBP (cubeT hM hR hq hme heM) b)
            (ptOfBP (cubeT hM hR hq hme heM) b'))) * hs Z))
    (hinner : ∀ y' ∈ Yin, ∀ z : Site (SequenceAverages.N0 S), inC hM hR (q := q) z = 0 → D ≤ S.dF z y'.1)
    (hεT : 32 * (Real.log (cubeT hM hR hq hme heM).L / (((cubeT hM hR hq hme heM).R *
      (cubeT hM hR hq hme heM).L ^ (cubeT hM hR hq hme heM).mM : ℕ) : ℝ)) ≤ ρ)
    (hsumT : ∀ y : Bp (cubeT hM hR hq hme heM), ∑ z : Bp (cubeT hM hR hq hme heM),
      Real.exp (-(ρ / 16 * dB (cubeT hM hR hq hme heM) y z)) ≤ cT) :
    BB (aB S) (dB S)
      (fun f => hmul (blkI S (inF hM hR (q := q))) (Dl (GpT hM hR hq hme heM hG U (QsdT hM hR hq hme heM U
        (hmul (fun z => 1 - inC hM hR (q := q) z) (CqD hM hR hq hme heM hG U (QdT hM hR hq hme heM U
          (GpT hM hR hq hme heM hG U (hmul (blkI S Yin) f)))))))))
      (nrmB S) (nrmB S) (inF hM hR (q := q)) Yin
      (cT * ((TT).L : ℝ) ^ 2 * (bDT * 2 * (cT * ((TT).L : ℝ) ^ 2 * (Real.sqrt N * Kc * (2 * bGT)) *
        Real.exp (-(ρ / 2 / 2 * D))))) (pD + (-4 + 2)) (ρ / 2 / 2 / 2) := by
  have hL1 : (1 : ℝ) ≤ (TT).L := by exact_mod_cast (TT).Lpos
  have hε0 : 0 ≤ Real.log (TT).L / (((TT).R * (TT).L ^ (TT).mM : ℕ) : ℝ) :=
    div_nonneg (Real.log_nonneg hL1) (by positivity)
  have hnD : ∀ (v : Site (SequenceAverages.N0 (TT)) → Mat) y, 0 ≤ nrmD TT v y := fun v y => nrmD_nonneg _ v y
  have hnB : ∀ (v : Site (SequenceAverages.N0 (TT)) → Mat) y, 0 ≤ nrmB TT v y := fun v y => nrmB_nonneg v y
  have hd : ∀ y z : Bp TT, 0 ≤ dB TT y z := fun y z => dB_nonneg _ y z
  have hsN := Real.sqrt_nonneg (N : ℝ)
  have hcT : 0 ≤ cT := by
    obtain ⟨y0, hy0⟩ := (⟨⟨_, bc_mem_detB (TT) 0⟩⟩ : Nonempty (Bp (TT)))
    exact (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le).trans (hsumT ⟨y0, hy0⟩)
  have a0 := BB_blk_in_local hM hR hq hme heM hY hbGT hGT
  have a1 : BB (aB TT) (dB TT) (fun f => QdT hM hR hq hme heM U (GpT hM hR hq hme heM hG U (hmul (blkI S Yin) f)))
      (nrmB TT) (nrmD TT) Finset.univ (Finset.univ.filter fun y' : Bp TT => blkI S Yin y'.1 ≠ 0) (2 * bGT) 2 ρ :=
    BB_diag_left (T₁ := ⇑(QdT hM hR hq hme heM U))
      (T₂ := fun f => GpT hM hR hq hme heM hG U (hmul (blkI S Yin) f)) (by norm_num : (0 : ℝ) ≤ 2)
      (fun v y => Qd_le TT U hWST v y) a0 hnD
  have cq := BB_rate_mono hd hnD (fun y _ => mul_nonneg (by positivity) (zpow_pos (aB_pos TT y) _).le) hθ
    (Cq_kernel_T hM hR hq hme heM hG U hKc hloc)
  have a2 := BB_comp (aB_pos (TT)) hd (fun x y z => (TT).dF_triangle x.1 y.1 z.1) hL1 hε0 (aB_up (TT)) (aB_dn (TT))
    hnB hnD (by positivity : (0 : ℝ) ≤ Real.sqrt N * Kc) (by positivity) hρ (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) ≤ 1)
    (by rw [show ((2 : ℤ).natAbs) = 2 by norm_num, Nat.cast_ofNat]; linarith)
    (fun y => (Finset.sum_le_sum fun z _ => Real.exp_le_exp.2 (by nlinarith [hd y z])).trans (hsumT y)) cq a1
  rw [show (1 - 1 / 2 : ℝ) * ρ = ρ / 2 by ring, show ((2 : ℤ).natAbs) = 2 by norm_num] at a2
  have a3 := BB_hmul_out' TT (φ := fun z => 1 - inC (S := S) hM hR (q := q) z) (one_sub_inC_abs (S := S) hM hR) a2
  have a4 := BB_gain hnB (by positivity : (0 : ℝ) ≤ ρ / 2)
    (fun y _ => mul_nonneg (by positivity) (zpow_pos (aB_pos TT y) _).le)
    (hfar_local hM hR hq hme heM hY hinner) a3
  have l5 : BB (aB TT) (dB TT) (fun μ => Dl (GpT hM hR hq hme heM hG U (QsdT hM hR hq hme heM U μ))) (nrmD TT)
      (nrmB TT) Finset.univ Finset.univ (bDT * 2) pD ρ :=
    BB_diag_right (T₁ := fun g => Dl (GpT hM hR hq hme heM hG U g)) (T₂ := ⇑(QsdT hM hR hq hme heM U))
      (fun y => (TT).dF_self y.1) hnD hnB (by norm_num : (0 : ℝ) ≤ 2) hDGT (fun v y => Qsd_le TT U hWST v y)
      (fun y _ => mul_nonneg hbDT (zpow_pos (aB_pos TT y) _).le)
  have l5' := BB_rate_mono hd hnD (fun y _ => mul_nonneg (by positivity) (zpow_pos (aB_pos TT y) _).le)
    (by linarith : ρ / 2 / 2 ≤ ρ) l5
  have a5 := BB_comp (aB_pos (TT)) hd (fun x y z => (TT).dF_triangle x.1 y.1 z.1) hL1 hε0 (aB_up (TT)) (aB_dn (TT))
    hnB hnD (by positivity : (0 : ℝ) ≤ bDT * 2) (by positivity) (by positivity : (0 : ℝ) ≤ ρ / 2 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
    (by rw [show ((-4 + 2 : ℤ).natAbs) = 2 by norm_num, Nat.cast_ofNat]; linarith)
    (fun y => by rw [show (1 : ℝ) / 2 * (ρ / 2 / 2) / 2 = ρ / 16 by ring]; exact hsumT y) l5' a4
  rw [show (1 - 1 / 2 : ℝ) * (ρ / 2 / 2) = ρ / 2 / 2 / 2 by ring, show ((-4 + 2 : ℤ).natAbs) = 2 by norm_num] at a5
  exact BB_given_of_local_B hM hR hq hme heM
    (Top := fun g => Dl (GpT hM hR hq hme heM hG U (QsdT hM hR hq hme heM U
      (hmul (fun z => 1 - inC hM hR (q := q) z) (CqD hM hR hq hme heM hG U (QdT hM hR hq hme heM U
        (GpT hM hR hq hme heM hG U g)))))))
    (inF_near hM hR hq) hY (by positivity) (by positivity) a5

open scoped Classical in
set_option maxHeartbeats 3200000 in
include hq in
/-- **The second part of the fifth term** `1_□𝒟G'_□Q'^*_□χC_□(1 - χ)Q'_□G'_□1_Y`, bounded in the local sequence and
read in the given one. -/
theorem T5b_BB [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S))
    (hWST : ∀ y ∈ detB (cubeT hM hR hq hme heM).toDomSeq,
      ∀ x ∈ Blk (cubeT hM hR hq hme heM).toDomSeq (((cubeT hM hR hq hme heM).toDomSeq).sc y) y, ∀ Z : Mat,
        ‖Ad (Wf (cubeT hM hR hq hme heM) U y x) Z‖ ≤ 2 * ‖Z‖ ∧
          ‖Ad (Wf (cubeT hM hR hq hme heM) U y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (Yin : Finset (Bp S)) (hY : NearPts hM hR (q := q) Yin) (Dl : Module.End ℂ (Site (SequenceAverages.N0 S) → Mat))
    {bGT Kc θ bDT ρ cT D : ℝ} {pD : ℤ} (hbGT : 0 ≤ bGT) (hKc : 0 ≤ Kc) (hbDT : 0 ≤ bDT) (hρ : 0 ≤ ρ) (hθ : ρ ≤ θ)
    (hGT : BB (aB TT) (dB TT) (GpT hM hR hq hme heM hG U) (nrmB TT) (nrmB TT) Finset.univ Finset.univ bGT 2 ρ)
    (hDGT : BB (aB TT) (dB TT) (fun g => Dl (GpT hM hR hq hme heM hG U g)) (nrmB TT) (nrmB TT) Finset.univ
      Finset.univ bDT pD ρ)
    (hloc : ∀ (b b' : SequenceIndex.BPt (cubeT hM hR hq hme heM)) (Z : Mat),
      hs (blockInvD (cubeT hM hR hq hme heM) hG (fun _ => True) (fun W => LogM (W : Mat)) U 1
          (cubeD (S := S) hM hR hq hme heM) (Pi.single b' Z) b) ≤
        Kc * (((S.L : ℝ) ^ (4 * ((cubeT hM hR hq hme heM).toDomSeq).sc (ptOfBP (cubeT hM hR hq hme heM) b))))⁻¹ *
          (Real.exp (-(θ * (cubeT hM hR hq hme heM).dF (ptOfBP (cubeT hM hR hq hme heM) b)
            (ptOfBP (cubeT hM hR hq hme heM) b'))) * hs Z))
    (hinner : ∀ y' ∈ Yin, ∀ z : Site (SequenceAverages.N0 S), inC hM hR (q := q) z = 0 → D ≤ S.dF z y'.1)
    (hεT : 32 * (Real.log (cubeT hM hR hq hme heM).L / (((cubeT hM hR hq hme heM).R *
      (cubeT hM hR hq hme heM).L ^ (cubeT hM hR hq hme heM).mM : ℕ) : ℝ)) ≤ ρ)
    (hsumT : ∀ y : Bp (cubeT hM hR hq hme heM), ∑ z : Bp (cubeT hM hR hq hme heM),
      Real.exp (-(ρ / 16 * dB (cubeT hM hR hq hme heM) y z)) ≤ cT) :
    BB (aB S) (dB S)
      (fun f => hmul (blkI S (inF hM hR (q := q))) (Dl (GpT hM hR hq hme heM hG U (QsdT hM hR hq hme heM U
        (hmul (inC hM hR (q := q)) (CqD hM hR hq hme heM hG U (hmul (fun z => 1 - inC hM hR (q := q) z)
          (QdT hM hR hq hme heM U (GpT hM hR hq hme heM hG U (hmul (blkI S Yin) f))))))))))
      (nrmB S) (nrmB S) (inF hM hR (q := q)) Yin
      (cT * ((TT).L : ℝ) ^ 2 * (bDT * 2 * (cT * ((TT).L : ℝ) ^ 2 * (Real.sqrt N * Kc * (2 * bGT *
        Real.exp (-(ρ / 2 * D))))))) (pD + (-4 + 2)) (ρ / 2 / 2 / 2) := by
  have hL1 : (1 : ℝ) ≤ (TT).L := by exact_mod_cast (TT).Lpos
  have hε0 : 0 ≤ Real.log (TT).L / (((TT).R * (TT).L ^ (TT).mM : ℕ) : ℝ) :=
    div_nonneg (Real.log_nonneg hL1) (by positivity)
  have hnD : ∀ (v : Site (SequenceAverages.N0 (TT)) → Mat) y, 0 ≤ nrmD TT v y := fun v y => nrmD_nonneg _ v y
  have hnB : ∀ (v : Site (SequenceAverages.N0 (TT)) → Mat) y, 0 ≤ nrmB TT v y := fun v y => nrmB_nonneg v y
  have hd : ∀ y z : Bp TT, 0 ≤ dB TT y z := fun y z => dB_nonneg _ y z
  have hsN := Real.sqrt_nonneg (N : ℝ)
  have hcT : 0 ≤ cT := by
    obtain ⟨y0, hy0⟩ := (⟨⟨_, bc_mem_detB (TT) 0⟩⟩ : Nonempty (Bp (TT)))
    exact (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le).trans (hsumT ⟨y0, hy0⟩)
  have a0 := BB_blk_in_local hM hR hq hme heM hY hbGT hGT
  have a1 : BB (aB TT) (dB TT) (fun f => QdT hM hR hq hme heM U (GpT hM hR hq hme heM hG U (hmul (blkI S Yin) f)))
      (nrmB TT) (nrmD TT) Finset.univ (Finset.univ.filter fun y' : Bp TT => blkI S Yin y'.1 ≠ 0) (2 * bGT) 2 ρ :=
    BB_diag_left (T₁ := ⇑(QdT hM hR hq hme heM U))
      (T₂ := fun f => GpT hM hR hq hme heM hG U (hmul (blkI S Yin) f)) (by norm_num : (0 : ℝ) ≤ 2)
      (fun v y => Qd_le TT U hWST v y) a0 hnD
  have a1' := BB_hmul_out' TT (φ := fun z => 1 - inC (S := S) hM hR (q := q) z) (one_sub_inC_abs (S := S) hM hR) a1
  have a1g := BB_gain hnB hρ (fun y _ => mul_nonneg (by positivity) (zpow_pos (aB_pos TT y) _).le)
    (hfar_local hM hR hq hme heM hY hinner) a1'
  have cq := BB_rate_mono hd hnD (fun y _ => mul_nonneg (by positivity) (zpow_pos (aB_pos TT y) _).le)
    (by linarith : ρ / 2 ≤ θ) (Cq_kernel_T hM hR hq hme heM hG U hKc hloc)
  have a2 := BB_comp (aB_pos (TT)) hd (fun x y z => (TT).dF_triangle x.1 y.1 z.1) hL1 hε0 (aB_up (TT)) (aB_dn (TT))
    hnB hnD (by positivity : (0 : ℝ) ≤ Real.sqrt N * Kc) (by positivity) (by positivity : (0 : ℝ) ≤ ρ / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
    (by rw [show ((2 : ℤ).natAbs) = 2 by norm_num, Nat.cast_ofNat]; linarith)
    (fun y => (Finset.sum_le_sum fun z _ => Real.exp_le_exp.2 (by nlinarith [hd y z])).trans (hsumT y)) cq a1g
  rw [show (1 - 1 / 2 : ℝ) * (ρ / 2) = ρ / 2 / 2 by ring, show ((2 : ℤ).natAbs) = 2 by norm_num] at a2
  have a3 := BB_hmul_out' TT (φ := inC (S := S) hM hR (q := q)) (inC_abs (S := S) hM hR) a2
  have l5 : BB (aB TT) (dB TT) (fun μ => Dl (GpT hM hR hq hme heM hG U (QsdT hM hR hq hme heM U μ))) (nrmD TT)
      (nrmB TT) Finset.univ Finset.univ (bDT * 2) pD ρ :=
    BB_diag_right (T₁ := fun g => Dl (GpT hM hR hq hme heM hG U g)) (T₂ := ⇑(QsdT hM hR hq hme heM U))
      (fun y => (TT).dF_self y.1) hnD hnB (by norm_num : (0 : ℝ) ≤ 2) hDGT (fun v y => Qsd_le TT U hWST v y)
      (fun y _ => mul_nonneg hbDT (zpow_pos (aB_pos TT y) _).le)
  have l5' := BB_rate_mono hd hnD (fun y _ => mul_nonneg (by positivity) (zpow_pos (aB_pos TT y) _).le)
    (by linarith : ρ / 2 / 2 ≤ ρ) l5
  have a5 := BB_comp (aB_pos (TT)) hd (fun x y z => (TT).dF_triangle x.1 y.1 z.1) hL1 hε0 (aB_up (TT)) (aB_dn (TT))
    hnB hnD (by positivity : (0 : ℝ) ≤ bDT * 2) (by positivity) (by positivity : (0 : ℝ) ≤ ρ / 2 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
    (by rw [show ((-4 + 2 : ℤ).natAbs) = 2 by norm_num, Nat.cast_ofNat]; linarith)
    (fun y => by rw [show (1 : ℝ) / 2 * (ρ / 2 / 2) / 2 = ρ / 16 by ring]; exact hsumT y) l5' a3
  rw [show (1 - 1 / 2 : ℝ) * (ρ / 2 / 2) = ρ / 2 / 2 / 2 by ring, show ((-4 + 2 : ℤ).natAbs) = 2 by norm_num] at a5
  exact BB_given_of_local_B hM hR hq hme heM
    (Top := fun g => Dl (GpT hM hR hq hme heM hG U (QsdT hM hR hq hme heM U
      (hmul (inC hM hR (q := q)) (CqD hM hR hq hme heM hG U (hmul (fun z => 1 - inC hM hR (q := q) z)
        (QdT hM hR hq hme heM U (GpT hM hR hq hme heM hG U g))))))))
    (inF_near hM hR hq) hY (by positivity) (by positivity) a5

end WalkLocal
end CoreLean

end
