/-
The fifth term of `lem:projection-difference`(iii) for `𝒟P𝒟'` with the inner point at the output (BALABAN_CORE.tex: the
product `𝒟G'_□Q'^*_□((1 - χ)C_□ + χC_□(1 - χ))Q'_□G'_□𝒟'u` "in which a point of the chain … lies outside `□`, at a
distance of at least `M/(4L³)` from the inner point"): the whole product is bounded in the local sequence, the outputs
restricted to the local blocks whose centre is a point of `Y_o`, the gain taken on the part of the chain between the
output and the point outside `□` (the local distance being at least the given one), and read in the given sequence
(`BB_given_of_local_B`).

* `BB_blk_out_local`, `hfar_local_out`, `QsdT_ptI_out`;
* `Qsd_congr2`, `CqD_congr2`, `blkI_idem`; `T5ao_BB`, `T5bo_BB`.
-/
import CoreLean.WalkProjIIIO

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
/-- **A restriction of the local outputs to the blocks of `Y_o`.** -/
theorem BB_blk_out_local {Yout : Finset (Bp S)} (hY : NearPts hM hR (q := q) Yout) {V : Type*}
    {nrm₁ : V → Bp TT → ℝ} {A : V → (Site (SequenceAverages.N0 S) → Mat)} {Xi : Finset (Bp TT)} {b δ : ℝ} {p : ℤ}
    (h : BB (aB TT) (dB TT) A nrm₁ (nrmB TT) Finset.univ Xi b p δ) :
    BB (aB TT) (dB TT) (fun f => hmul (blkI S Yout) (A f)) nrm₁ (nrmB TT)
      (Finset.univ.filter fun y : Bp TT => blkI S Yout y.1 ≠ 0) Xi b p δ := by
  intro f y
  have h1 := nrmB_blkI_local hM hR hq hme heM hY (A f) y
  refine ⟨fun hy => ?_, fun hy => ?_⟩
  · have h0 : ¬ blkI S Yout y.1 ≠ 0 := fun h' => hy (Finset.mem_filter.2 ⟨Finset.mem_univ _, h'⟩)
    rw [if_neg h0] at h1
    exact le_antisymm h1 (nrmB_nonneg _ _)
  · have h0 : blkI S Yout y.1 ≠ 0 := (Finset.mem_filter.1 hy).2
    rw [if_pos h0] at h1
    exact h1.trans ((h f y).2 (Finset.mem_univ _))

open scoped Classical in
include hq in
/-- The local points with an output block in `Y_o` and the local points outside `□` are at the local distance at
least `D`. -/
lemma hfar_local_out {Yout : Finset (Bp S)} (hY : NearPts hM hR (q := q) Yout) {D : ℝ}
    (hinner : ∀ y ∈ Yout, ∀ z : Site (SequenceAverages.N0 S), inC hM hR (q := q) z = 0 → D ≤ S.dF y.1 z) :
    ∀ y ∈ Finset.univ.filter (fun y : Bp TT => blkI S Yout y.1 ≠ 0),
      ∀ z ∈ Finset.univ.filter (fun y : Bp TT => 1 - inC (S := S) hM hR (q := q) y.1 ≠ 0), D ≤ dB TT y z := by
  intro y hy z hz
  have hz0 := one_sub_inC_ne hM hR (Finset.mem_filter.1 hz).2
  have hne : blkI S Yout y.1 ≠ 0 := (Finset.mem_filter.1 hy).2
  have hnear := blkI_ne_near hM hR hq hY hne
  have hyS : y.1 ∈ detB S.toDomSeq := (detB_near_iff hM hR hq hme heM (y := y.1) hnear).1 y.2
  have hmem : (⟨bc S.toDomSeq y.1, bc_mem_detB S y.1⟩ : Bp S) ∈ Yout := by
    unfold blkI at hne; by_contra h'; exact hne (if_neg h')
  have h1 : D ≤ S.dF (bc S.toDomSeq y.1) z.1 := hinner _ hmem z.1 hz0
  rw [show bc S.toDomSeq y.1 = y.1 from bc_of_detB S hyS] at h1
  have h2 : S.dF y.1 z.1 ≤ (TT).dF y.1 z.1 := dF_cube_ge hM hR hme heM hq (r := 0) (by norm_num) _ _
  exact h1.trans h2

lemma Qsd_congr2 (T : SeqDom) [NeZero N] (U : Config N (SequenceAverages.N0 T))
    {ψ φ χ : Site (SequenceAverages.N0 T) → ℝ} (h : ∀ z ∈ detB T.toDomSeq, ψ z * φ z = χ z)
    (X : Site (SequenceAverages.N0 T) → Mat) : Qsd T U (hmul ψ (hmul φ X)) = Qsd T U (hmul χ X) := by
  rw [hmul_hmul]; exact Qsd_congr T U h X

open scoped Classical in
/-- `Q'^*_□` reads the data only at the local points of `𝐁`: the restriction to the local points outside `□`
disappears on `(1 - χ)μ`. -/
lemma QsdT_ptI_out [NeZero N] (U : Config N (SequenceAverages.N0 S)) (μ : Site (SequenceAverages.N0 S) → Mat) :
    QsdT hM hR hq hme heM U (hmul (ptI TT (Finset.univ.filter fun y : Bp TT => 1 - inC (S := S) hM hR (q := q) y.1 ≠ 0))
      (hmul (fun z => 1 - inC (S := S) hM hR (q := q) z) μ)) =
      QsdT hM hR hq hme heM U (hmul (fun z => 1 - inC (S := S) hM hR (q := q) z) μ) := by
  refine Qsd_congr2 TT U (fun z hz => ?_) μ
  unfold ptI
  rw [dif_pos hz]
  split_ifs with hmem
  · rw [one_mul]
  · have h0 : 1 - inC (S := S) hM hR (q := q) z = 0 := by
      by_contra h0
      exact hmem (Finset.mem_filter.2 ⟨Finset.mem_univ _, h0⟩)
    rw [h0, mul_zero]

include hq in
/-- `C_□` reads its argument at the local points of `𝐁` only. -/
lemma CqD_congr2 [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S))
    {ψ φ χ : Site (SequenceAverages.N0 S) → ℝ} (h : ∀ z ∈ detB (TT).toDomSeq, ψ z * φ z = χ z)
    (X : Site (SequenceAverages.N0 S) → Mat) :
    CqD hM hR hq hme heM hG U (hmul ψ (hmul φ X)) = CqD hM hR hq hme heM hG U (hmul χ X) := by
  have hR' : RpL TT (hmul ψ (hmul φ X)) = RpL TT (hmul χ X) := by
    funext b
    show ((ψ (ptOfBP TT b) : ℝ) : ℂ) • (((φ (ptOfBP TT b) : ℝ) : ℂ) • X (ptOfBP TT b)) =
      ((χ (ptOfBP TT b) : ℝ) : ℂ) • X (ptOfBP TT b)
    rw [smul_smul, ← Complex.ofReal_mul, h _ (ptOfBP_spec TT b).1]
  funext z
  by_cases hzT : z ∈ detB (TT).toDomSeq
  · rw [show (CqD hM hR hq hme heM hG U (hmul ψ (hmul φ X))) z = blockInvD TT hG (fun _ => True)
        (fun W => LogM (W : Mat)) U 1 (cubeD (S := S) hM hR hq hme heM) (RpL TT (hmul ψ (hmul φ X)))
          (toBP TT z hzT) from dif_pos hzT,
      show (CqD hM hR hq hme heM hG U (hmul χ X)) z = blockInvD TT hG (fun _ => True)
        (fun W => LogM (W : Mat)) U 1 (cubeD (S := S) hM hR hq hme heM) (RpL TT (hmul χ X))
          (toBP TT z hzT) from dif_pos hzT, hR']
  · rw [show (CqD hM hR hq hme heM hG U (hmul ψ (hmul φ X))) z = 0 from dif_neg hzT,
      show (CqD hM hR hq hme heM hG U (hmul χ X)) z = 0 from dif_neg hzT]

lemma blkI_idem (T : SeqDom) (Y : Finset (Bp T)) (X : Site (SequenceAverages.N0 T) → Mat) :
    hmul (blkI T Y) (hmul (blkI T Y) X) = hmul (blkI T Y) X := by
  rw [hmul_hmul]
  congr 1
  funext z
  unfold blkI; split_ifs <;> norm_num

open scoped Classical in
set_option maxHeartbeats 3200000 in
include hq in
/-- **The first part of the fifth term, the output inner**: `1_{Y_o}𝒟G'_□Q'^*_□(1 - χ)C_□Q'_□G'_□𝒟'1_Y`, the gain taken
on `1_{Y_o}𝒟G'_□Q'^*_□` in the local sequence. -/
theorem T5ao_BB [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S))
    (hWST : ∀ y ∈ detB (cubeT hM hR hq hme heM).toDomSeq,
      ∀ x ∈ Blk (cubeT hM hR hq hme heM).toDomSeq (((cubeT hM hR hq hme heM).toDomSeq).sc y) y, ∀ Z : Mat,
        ‖Ad (Wf (cubeT hM hR hq hme heM) U y x) Z‖ ≤ 2 * ‖Z‖ ∧
          ‖Ad (Wf (cubeT hM hR hq hme heM) U y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (Yin Yout : Finset (Bp S)) (hYin : NearPts hM hR (q := q) Yin) (hYout : NearPts hM hR (q := q) Yout)
    (Dl Dr : Module.End ℂ (Site (SequenceAverages.N0 S) → Mat))
    {bGrT Kc θ bDT ρ cT D : ℝ} {pD : ℤ} (hbGrT : 0 ≤ bGrT) (hKc : 0 ≤ Kc) (hbDT : 0 ≤ bDT) (hρ : 0 ≤ ρ)
    (hθ : ρ ≤ θ)
    (hGrT : BB (aB TT) (dB TT) (fun g => GpT hM hR hq hme heM hG U (Dr g)) (nrmB TT) (nrmB TT) Finset.univ
      Finset.univ bGrT 1 ρ)
    (hDGT : BB (aB TT) (dB TT) (fun g => Dl (GpT hM hR hq hme heM hG U g)) (nrmB TT) (nrmB TT) Finset.univ
      Finset.univ bDT pD ρ)
    (hloc : ∀ (b b' : SequenceIndex.BPt (cubeT hM hR hq hme heM)) (Z : Mat),
      hs (blockInvD (cubeT hM hR hq hme heM) hG (fun _ => True) (fun W => LogM (W : Mat)) U 1
          (cubeD (S := S) hM hR hq hme heM) (Pi.single b' Z) b) ≤
        Kc * (((S.L : ℝ) ^ (4 * ((cubeT hM hR hq hme heM).toDomSeq).sc (ptOfBP (cubeT hM hR hq hme heM) b))))⁻¹ *
          (Real.exp (-(θ * (cubeT hM hR hq hme heM).dF (ptOfBP (cubeT hM hR hq hme heM) b)
            (ptOfBP (cubeT hM hR hq hme heM) b'))) * hs Z))
    (hinner : ∀ y ∈ Yout, ∀ z : Site (SequenceAverages.N0 S), inC hM hR (q := q) z = 0 → D ≤ S.dF y.1 z)
    (hεT : 32 * (Real.log (cubeT hM hR hq hme heM).L / (((cubeT hM hR hq hme heM).R *
      (cubeT hM hR hq hme heM).L ^ (cubeT hM hR hq hme heM).mM : ℕ) : ℝ)) ≤ ρ)
    (hsumT : ∀ y : Bp (cubeT hM hR hq hme heM), ∑ z : Bp (cubeT hM hR hq hme heM),
      Real.exp (-(ρ / 8 * dB (cubeT hM hR hq hme heM) y z)) ≤ cT) :
    BB (aB S) (dB S)
      (fun f => hmul (blkI S Yout) (Dl (GpT hM hR hq hme heM hG U (QsdT hM hR hq hme heM U
        (hmul (fun z => 1 - inC hM hR (q := q) z) (CqD hM hR hq hme heM hG U (QdT hM hR hq hme heM U
          (GpT hM hR hq hme heM hG U (Dr (hmul (blkI S Yin) f))))))))))
      (nrmB S) (nrmB S) Yout Yin
      (cT * ((TT).L : ℝ) ^ 3 * (bDT * 2 * Real.exp (-(ρ / 2 * D)) *
        (cT * ((TT).L : ℝ) * (Real.sqrt N * Kc * (2 * bGrT))))) (pD + (-4 + 1)) (ρ / 2 / 2) := by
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
  -- the right part in the local sequence
  have a0 := BB_blk_in_local hM hR hq hme heM hYin hbGrT hGrT
  have a1 : BB (aB TT) (dB TT)
      (fun f => QdT hM hR hq hme heM U (GpT hM hR hq hme heM hG U (Dr (hmul (blkI S Yin) f))))
      (nrmB TT) (nrmD TT) Finset.univ (Finset.univ.filter fun y' : Bp TT => blkI S Yin y'.1 ≠ 0) (2 * bGrT) 1 ρ :=
    BB_diag_left (T₁ := ⇑(QdT hM hR hq hme heM U))
      (T₂ := fun f => GpT hM hR hq hme heM hG U (Dr (hmul (blkI S Yin) f))) (by norm_num : (0 : ℝ) ≤ 2)
      (fun v y => Qd_le TT U hWST v y) a0 hnD
  have cq := BB_rate_mono hd hnD (fun y _ => mul_nonneg (by positivity) (zpow_pos (aB_pos TT y) _).le) hθ
    (Cq_kernel_T hM hR hq hme heM hG U hKc hloc)
  have a2 := BB_comp (aB_pos (TT)) hd (fun x y z => (TT).dF_triangle x.1 y.1 z.1) hL1 hε0 (aB_up (TT)) (aB_dn (TT))
    hnB hnD (by positivity : (0 : ℝ) ≤ Real.sqrt N * Kc) (by positivity) hρ (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) ≤ 1)
    (by rw [show ((1 : ℤ).natAbs) = 1 by norm_num, Nat.cast_one]; linarith)
    (fun y => (Finset.sum_le_sum fun z _ => Real.exp_le_exp.2 (by nlinarith [hd y z])).trans (hsumT y)) cq a1
  rw [show (1 - 1 / 2 : ℝ) * ρ = ρ / 2 by ring, show ((1 : ℤ).natAbs) = 1 by norm_num, pow_one] at a2
  have a3 := BB_hmul_out' TT (φ := fun z => 1 - inC (S := S) hM hR (q := q) z) (one_sub_inC_abs (S := S) hM hR) a2
  -- the left part in the local sequence, with the gain
  have l0 : BB (aB TT) (dB TT) (fun μ => Dl (GpT hM hR hq hme heM hG U (QsdT hM hR hq hme heM U μ))) (nrmD TT)
      (nrmB TT) Finset.univ Finset.univ (bDT * 2) pD ρ :=
    BB_diag_right (T₁ := fun g => Dl (GpT hM hR hq hme heM hG U g)) (T₂ := ⇑(QsdT hM hR hq hme heM U))
      (fun y => (TT).dF_self y.1) hnD hnB (by norm_num : (0 : ℝ) ≤ 2) hDGT (fun v y => Qsd_le TT U hWST v y)
      (fun y _ => mul_nonneg hbDT (zpow_pos (aB_pos TT y) _).le)
  have l1 := BB_ptI_in (T := TT)
    (Ys := Finset.univ.filter fun y : Bp TT => 1 - inC (S := S) hM hR (q := q) y.1 ≠ 0) (by positivity) l0
  have l2 := BB_blk_out_local hM hR hq hme heM hYout l1
  have l3 := BB_gain hnD hρ (fun y _ => mul_nonneg (by positivity) (zpow_pos (aB_pos TT y) _).le)
    (hfar_local_out hM hR hq hme heM hYout hinner) l2
  have c1 := BB_comp (aB_pos (TT)) hd (fun x y z => (TT).dF_triangle x.1 y.1 z.1) hL1 hε0 (aB_up (TT)) (aB_dn (TT))
    hnB hnD (by positivity : (0 : ℝ) ≤ bDT * 2 * Real.exp (-(ρ / 2 * D))) (by positivity)
    (by positivity : (0 : ℝ) ≤ ρ / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
    (by rw [show ((-4 + 1 : ℤ).natAbs) = 3 by norm_num, Nat.cast_ofNat]; linarith)
    (fun y => by rw [show (1 : ℝ) / 2 * (ρ / 2) / 2 = ρ / 8 by ring]; exact hsumT y) l3 a3
  rw [show (1 - 1 / 2 : ℝ) * (ρ / 2) = ρ / 2 / 2 by ring, show ((-4 + 1 : ℤ).natAbs) = 3 by norm_num] at c1
  have c1u := BB_out_univ hnB (fun y => mul_nonneg (by positivity) (zpow_pos (aB_pos TT y) _).le) c1
  have tr := BB_given_of_local_B hM hR hq hme heM
    (Top := fun g => hmul (blkI S Yout) (Dl (GpT hM hR hq hme heM hG U (QsdT hM hR hq hme heM U
      (hmul (ptI TT (Finset.univ.filter fun y : Bp TT => 1 - inC (S := S) hM hR (q := q) y.1 ≠ 0))
        (hmul (fun z => 1 - inC (S := S) hM hR (q := q) z) (CqD hM hR hq hme heM hG U (QdT hM hR hq hme heM U
          (GpT hM hR hq hme heM hG U (Dr g))))))))))
    hYout hYin (by positivity) (by positivity) c1u
  refine BB_congr (fun f => ?_) tr
  rw [blkI_idem, QsdT_ptI_out hM hR hq hme heM U]

open scoped Classical in
set_option maxHeartbeats 3200000 in
include hq in
/-- **The second part of the fifth term, the output inner**: `1_{Y_o}𝒟G'_□Q'^*_□χC_□(1 - χ)Q'_□G'_□𝒟'1_Y`, the gain
taken on `1_{Y_o}𝒟G'_□Q'^*_□χC_□` in the local sequence. -/
theorem T5bo_BB [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S))
    (hWST : ∀ y ∈ detB (cubeT hM hR hq hme heM).toDomSeq,
      ∀ x ∈ Blk (cubeT hM hR hq hme heM).toDomSeq (((cubeT hM hR hq hme heM).toDomSeq).sc y) y, ∀ Z : Mat,
        ‖Ad (Wf (cubeT hM hR hq hme heM) U y x) Z‖ ≤ 2 * ‖Z‖ ∧
          ‖Ad (Wf (cubeT hM hR hq hme heM) U y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (Yin Yout : Finset (Bp S)) (hYin : NearPts hM hR (q := q) Yin) (hYout : NearPts hM hR (q := q) Yout)
    (Dl Dr : Module.End ℂ (Site (SequenceAverages.N0 S) → Mat))
    {bGrT Kc θ bDT ρ cT D : ℝ} {pD : ℤ} (hbGrT : 0 ≤ bGrT) (hKc : 0 ≤ Kc) (hbDT : 0 ≤ bDT) (hρ : 0 ≤ ρ)
    (hθ : ρ ≤ θ)
    (hGrT : BB (aB TT) (dB TT) (fun g => GpT hM hR hq hme heM hG U (Dr g)) (nrmB TT) (nrmB TT) Finset.univ
      Finset.univ bGrT 1 ρ)
    (hDGT : BB (aB TT) (dB TT) (fun g => Dl (GpT hM hR hq hme heM hG U g)) (nrmB TT) (nrmB TT) Finset.univ
      Finset.univ bDT pD ρ)
    (hloc : ∀ (b b' : SequenceIndex.BPt (cubeT hM hR hq hme heM)) (Z : Mat),
      hs (blockInvD (cubeT hM hR hq hme heM) hG (fun _ => True) (fun W => LogM (W : Mat)) U 1
          (cubeD (S := S) hM hR hq hme heM) (Pi.single b' Z) b) ≤
        Kc * (((S.L : ℝ) ^ (4 * ((cubeT hM hR hq hme heM).toDomSeq).sc (ptOfBP (cubeT hM hR hq hme heM) b))))⁻¹ *
          (Real.exp (-(θ * (cubeT hM hR hq hme heM).dF (ptOfBP (cubeT hM hR hq hme heM) b)
            (ptOfBP (cubeT hM hR hq hme heM) b'))) * hs Z))
    (hinner : ∀ y ∈ Yout, ∀ z : Site (SequenceAverages.N0 S), inC hM hR (q := q) z = 0 → D ≤ S.dF y.1 z)
    (hεT : 32 * (Real.log (cubeT hM hR hq hme heM).L / (((cubeT hM hR hq hme heM).R *
      (cubeT hM hR hq hme heM).L ^ (cubeT hM hR hq hme heM).mM : ℕ) : ℝ)) ≤ ρ)
    (hsumT : ∀ y : Bp (cubeT hM hR hq hme heM), ∑ z : Bp (cubeT hM hR hq hme heM),
      Real.exp (-(ρ / 16 * dB (cubeT hM hR hq hme heM) y z)) ≤ cT) :
    BB (aB S) (dB S)
      (fun f => hmul (blkI S Yout) (Dl (GpT hM hR hq hme heM hG U (QsdT hM hR hq hme heM U
        (hmul (inC hM hR (q := q)) (CqD hM hR hq hme heM hG U (hmul (fun z => 1 - inC hM hR (q := q) z)
          (QdT hM hR hq hme heM U (GpT hM hR hq hme heM hG U (Dr (hmul (blkI S Yin) f)))))))))))
      (nrmB S) (nrmB S) Yout Yin
      (cT * ((TT).L : ℝ) * (cT * ((TT).L : ℝ) ^ 4 * (bDT * 2 * (Real.sqrt N * Kc)) * Real.exp (-(ρ / 2 / 2 * D)) *
        (2 * bGrT))) (pD + -4 + 1) (ρ / 2 / 2 / 2) := by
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
  have hsum4 : ∀ y : Bp TT, ∑ z : Bp TT, Real.exp (-(1 / 2 * ρ / 2 * dB TT y z)) ≤ cT := fun y =>
    (Finset.sum_le_sum fun z _ => Real.exp_le_exp.2 (by nlinarith [hd y z])).trans (hsumT y)
  -- the left part `1_{Y_o}𝒟G'_□Q'^*_□χC_□` on the local data outside `□`, with the gain
  have l0 : BB (aB TT) (dB TT) (fun μ => Dl (GpT hM hR hq hme heM hG U (QsdT hM hR hq hme heM U μ))) (nrmD TT)
      (nrmB TT) Finset.univ Finset.univ (bDT * 2) pD ρ :=
    BB_diag_right (T₁ := fun g => Dl (GpT hM hR hq hme heM hG U g)) (T₂ := ⇑(QsdT hM hR hq hme heM U))
      (fun y => (TT).dF_self y.1) hnD hnB (by norm_num : (0 : ℝ) ≤ 2) hDGT (fun v y => Qsd_le TT U hWST v y)
      (fun y _ => mul_nonneg hbDT (zpow_pos (aB_pos TT y) _).le)
  have cq := BB_rate_mono hd hnD (fun y _ => mul_nonneg (by positivity) (zpow_pos (aB_pos TT y) _).le) hθ
    (Cq_kernel_T hM hR hq hme heM hG U hKc hloc)
  have m0 := BB_hmul_out' TT (φ := inC (S := S) hM hR (q := q)) (inC_abs (S := S) hM hR) cq
  have m0u := BB_out_univ hnD (fun y => mul_nonneg (by positivity) (zpow_pos (aB_pos TT y) _).le) m0
  have m1 := BB_comp (aB_pos (TT)) hd (fun x y z => (TT).dF_triangle x.1 y.1 z.1) hL1 hε0 (aB_up (TT)) (aB_dn (TT))
    hnD hnD (by positivity : (0 : ℝ) ≤ bDT * 2) (by positivity : (0 : ℝ) ≤ Real.sqrt N * Kc) hρ
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
    (by rw [show ((-4 : ℤ).natAbs) = 4 by norm_num, Nat.cast_ofNat]; linarith) hsum4 l0 m0u
  rw [show (1 - 1 / 2 : ℝ) * ρ = ρ / 2 by ring, show ((-4 : ℤ).natAbs) = 4 by norm_num] at m1
  have m2 := BB_ptI_in (T := TT)
    (Ys := Finset.univ.filter fun y : Bp TT => 1 - inC (S := S) hM hR (q := q) y.1 ≠ 0) (by positivity) m1
  have m3 := BB_blk_out_local hM hR hq hme heM hYout m2
  have m4 := BB_gain hnD (by positivity : (0 : ℝ) ≤ ρ / 2)
    (fun y _ => mul_nonneg (by positivity) (zpow_pos (aB_pos TT y) _).le)
    (hfar_local_out hM hR hq hme heM hYout hinner) m3
  -- the right part `(1 - χ)Q'_□G'_□𝒟'1_Y`
  have a0 := BB_blk_in_local hM hR hq hme heM hYin hbGrT hGrT
  have a1 : BB (aB TT) (dB TT)
      (fun f => QdT hM hR hq hme heM U (GpT hM hR hq hme heM hG U (Dr (hmul (blkI S Yin) f))))
      (nrmB TT) (nrmD TT) Finset.univ (Finset.univ.filter fun y' : Bp TT => blkI S Yin y'.1 ≠ 0) (2 * bGrT) 1 ρ :=
    BB_diag_left (T₁ := ⇑(QdT hM hR hq hme heM U))
      (T₂ := fun f => GpT hM hR hq hme heM hG U (Dr (hmul (blkI S Yin) f))) (by norm_num : (0 : ℝ) ≤ 2)
      (fun v y => Qd_le TT U hWST v y) a0 hnD
  have a1' := BB_hmul_out' TT (φ := fun z => 1 - inC (S := S) hM hR (q := q) z) (one_sub_inC_abs (S := S) hM hR) a1
  have a1'' := BB_rate_mono hd hnB (fun y _ => mul_nonneg (by positivity) (zpow_pos (aB_pos TT y) _).le)
    (by linarith : ρ / 2 / 2 ≤ ρ) a1'
  have c1 := BB_comp (aB_pos (TT)) hd (fun x y z => (TT).dF_triangle x.1 y.1 z.1) hL1 hε0 (aB_up (TT)) (aB_dn (TT))
    hnB hnD (by positivity) (by positivity : (0 : ℝ) ≤ 2 * bGrT) (by positivity : (0 : ℝ) ≤ ρ / 2 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
    (by rw [show ((1 : ℤ).natAbs) = 1 by norm_num, Nat.cast_one]; linarith)
    (fun y => by rw [show (1 : ℝ) / 2 * (ρ / 2 / 2) / 2 = ρ / 16 by ring]; exact hsumT y) m4 a1''
  rw [show (1 - 1 / 2 : ℝ) * (ρ / 2 / 2) = ρ / 2 / 2 / 2 by ring, show ((1 : ℤ).natAbs) = 1 by norm_num,
    pow_one] at c1
  have c1u := BB_out_univ hnB (fun y => mul_nonneg (by positivity) (zpow_pos (aB_pos TT y) _).le) c1
  have tr := BB_given_of_local_B hM hR hq hme heM
    (Top := fun g => hmul (blkI S Yout) (Dl (GpT hM hR hq hme heM hG U (QsdT hM hR hq hme heM U
      (hmul (inC (S := S) hM hR (q := q)) (CqD hM hR hq hme heM hG U
        (hmul (ptI TT (Finset.univ.filter fun y : Bp TT => 1 - inC (S := S) hM hR (q := q) y.1 ≠ 0))
          (hmul (fun z => 1 - inC (S := S) hM hR (q := q) z) (QdT hM hR hq hme heM U
            (GpT hM hR hq hme heM hG U (Dr g)))))))))))
    hYout hYin (by positivity) (by positivity) c1u
  refine BB_congr (fun f => ?_) tr
  rw [blkI_idem]
  refine congrArg (fun X => hmul (blkI S Yout) (Dl (GpT hM hR hq hme heM hG U (QsdT hM hR hq hme heM U
    (hmul (inC (S := S) hM hR (q := q)) X))))) (CqD_congr2 hM hR hq hme heM hG U
      (ψ := ptI TT (Finset.univ.filter fun y : Bp TT => 1 - inC (S := S) hM hR (q := q) y.1 ≠ 0))
      (φ := fun z => 1 - inC (S := S) hM hR (q := q) z) (χ := fun z => 1 - inC (S := S) hM hR (q := q) z)
      (fun z hz => ?_) _)
  unfold ptI
  rw [dif_pos hz]
  split_ifs with hmem
  · rw [one_mul]
  · have h0 : 1 - inC (S := S) hM hR (q := q) z = 0 := by
      by_contra h0
      exact hmem (Finset.mem_filter.2 ⟨Finset.mem_univ _, h0⟩)
    rw [h0, mul_zero]

end WalkLocal
end CoreLean

end
