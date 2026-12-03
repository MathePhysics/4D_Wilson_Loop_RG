/-
The first three terms of `lem:projection-difference`(iii) (BALABAN_CORE.tex): "In the first term the argument of
`𝒟(G' - G'_□)` is supported in the blocks of the points of `□`; by `lem:domain-difference`(iii) and `lem:composition` …
In the second, (ii) and the local block bound of `𝒟G'_□` on `□` … In the third, `lem:domain-difference`(iii) bounds
`(G' - G'_□)𝒟'g` at the points of `□`, and with the local bounds of `C_□` and `𝒟G'_□` on `□` …": on the fine model,
with a left factor `𝒟` (a linear map), the inputs restricted to the blocks of a set `Y` of points and the outputs to
the blocks of the points of `□`; the bounds of `𝒟(G' - G'_□)` and `G' - G'_□` on the sources supported in one block,
and of `𝒟G'_□` read in the given sequence on `□`, are hypotheses (`hD1`, `hD2`, `hDT`), as is the bound of (ii)
(`hCd`, the conclusion of `C_diff_parts`).

* `BB_congr`, `Qsd_congr`, `hmul_hmul`, `ptI_inF`, `inC_idem`, `inC_Qd_blkI`; `inCq_BB`;
* `T1_BB`, `T2_BB`, `T3_BB`.
-/
import CoreLean.WalkProjIIIHelp

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom SmallFieldBlocks SmallFieldDecay SFBounds SequenceOperators SFBox WalkBridge PartitionUnity
  CompressedInverse BlockCalc WalkIdentities WalksG

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- A block bound passes to a pointwise equal operator. -/
lemma BB_congr {β V₁ V₂ : Type*} [Fintype β] {a : β → ℝ} {d : β → β → ℝ} {T T' : V₁ → V₂} {nrm₁ : V₁ → β → ℝ}
    {nrm₂ : V₂ → β → ℝ} {Xo Xi : Finset β} {b δ : ℝ} {p : ℤ} (h : ∀ f, T f = T' f)
    (hT : BB a d T nrm₁ nrm₂ Xo Xi b p δ) : BB a d T' nrm₁ nrm₂ Xo Xi b p δ := by
  have : T = T' := funext h
  rwa [← this]

/-- `Q'^*` reads its argument at the points of `𝐁` only. -/
lemma Qsd_congr (T : SeqDom) [NeZero N] (U : Config N (SequenceAverages.N0 T))
    {ψ₁ ψ₂ : Site (SequenceAverages.N0 T) → ℝ} (h : ∀ z ∈ detB T.toDomSeq, ψ₁ z = ψ₂ z)
    (X : Site (SequenceAverages.N0 T) → Mat) : Qsd T U (hmul ψ₁ X) = Qsd T U (hmul ψ₂ X) := by
  show QpseqStar T (fun _ => True) (fun W => LogM (W : Mat)) U (RpL T _) =
    QpseqStar T (fun _ => True) (fun W => LogM (W : Mat)) U (RpL T _)
  congr 1
  funext b
  show ((ψ₁ (ptOfBP T b) : ℝ) : ℂ) • X (ptOfBP T b) = ((ψ₂ (ptOfBP T b) : ℝ) : ℂ) • X (ptOfBP T b)
  rw [h _ (ptOfBP_spec T b).1]

lemma hmul_hmul {n : ℕ} (ψ φ : Site n → ℝ) (X : Site n → Mat) :
    hmul ψ (hmul φ X) = hmul (fun z => ψ z * φ z) X := by
  funext z
  show ((ψ z : ℝ) : ℂ) • (((φ z : ℝ) : ℂ) • X z) = ((ψ z * φ z : ℝ) : ℂ) • X z
  rw [smul_smul]; push_cast; rfl

open scoped Classical in
/-- **A multiplication of the data outputs** by `φ` with `|φ| ≤ 1`, for any norm of the inputs. -/
theorem BB_hmul_out' (T : SeqDom) {V : Type*} {nrm₁ : V → Bp T → ℝ}
    {Top : V → (Site (SequenceAverages.N0 T) → Mat)}
    {φ : Site (SequenceAverages.N0 T) → ℝ} (hφ1 : ∀ z, |φ z| ≤ 1) {Xi : Finset (Bp T)} {b δ : ℝ} {p : ℤ}
    (h : BB (aB T) (dB T) Top nrm₁ (nrmD T) Finset.univ Xi b p δ) :
    BB (aB T) (dB T) (fun f => hmul φ (Top f)) nrm₁ (nrmD T) (Finset.univ.filter fun y => φ y.1 ≠ 0) Xi b p δ := by
  intro f y
  refine ⟨fun hy => ?_, fun _ => ?_⟩
  · have h0 : φ y.1 = 0 := by
      by_contra h0; exact hy (Finset.mem_filter.2 ⟨Finset.mem_univ _, h0⟩)
    rw [nrmD_hmul, h0, abs_zero, zero_mul]
  · rw [nrmD_hmul]
    exact (mul_le_of_le_one_left (nrmD_nonneg _ _ _) (hφ1 y.1)).trans ((h f y).2 (Finset.mem_univ _))

variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {q : (WalkBridge.toScales S hM hR).Idx}
  (hq : (WalkBridge.toDomains S hM hR).InD q) {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)

/-- The local sequence of the cube (a notation, so that its terms stay syntactic). -/
local notation "TT" => cubeT hM hR hq hme heM

open scoped Classical in
lemma ptI_inF {z : Site (SequenceAverages.N0 S)} (hz : z ∈ detB S.toDomSeq) :
    ptI S (inF hM hR (q := q)) z = inC hM hR (q := q) z := by
  unfold ptI
  rw [dif_pos hz]
  by_cases h0 : inC hM hR (q := q) z = 0
  · have hn : (⟨z, hz⟩ : Bp S) ∉ inF hM hR (q := q) := by
      unfold inF; rw [Finset.mem_filter]; exact fun h => h.2 h0
    rw [if_neg hn, h0]
  · have hm : (⟨z, hz⟩ : Bp S) ∈ inF hM hR (q := q) := by
      unfold inF; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h0⟩
    rw [if_pos hm]
    unfold inC at h0 ⊢
    split_ifs at h0 ⊢ <;> simp_all

lemma inC_idem (z : Site (SequenceAverages.N0 S)) :
    inC hM hR (q := q) z * inC hM hR (q := q) z = inC hM hR (q := q) z := by
  unfold inC; split_ifs <;> norm_num

open scoped Classical in
/-- **The averages at the points of `□` read the sources on their blocks only.** -/
lemma inC_Qd_blkI [NeZero N] (U : Config N (SequenceAverages.N0 S)) (F : Site (SequenceAverages.N0 S) → Mat) :
    hmul (inC hM hR (q := q)) (Qd S U (hmul (blkI S (inF hM hR (q := q))) F)) =
      hmul (inC hM hR (q := q)) (Qd S U F) := by
  funext z
  show ((inC hM hR (q := q) z : ℝ) : ℂ) • extB S (Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) U _) z =
    ((inC hM hR (q := q) z : ℝ) : ℂ) • extB S (Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) U F) z
  by_cases h0 : inC hM hR (q := q) z = 0
  · rw [h0]; simp
  congr 1
  by_cases hz : z ∈ detB S.toDomSeq
  · rw [show extB S (Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) U (hmul (blkI S (inF hM hR (q := q))) F)) z =
        Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) U (hmul (blkI S (inF hM hR (q := q))) F)
          (toBP S z hz) from dif_pos hz,
      show extB S (Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) U F) z =
        Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) U F (toBP S z hz) from dif_pos hz,
      Qpseq_eq S U _, Qpseq_eq S U F, ptOfBP_toBP S z hz, avgW_blk S.toDomSeq (Wf S U) hz,
      avgW_blk S.toDomSeq (Wf S U) hz]
    refine congrArg _ (Finset.sum_congr rfl fun x hx => ?_)
    have hmem : (⟨z, hz⟩ : Bp S) ∈ inF hM hR (q := q) := Finset.mem_filter.2 ⟨Finset.mem_univ _, h0⟩
    show Ad _ (((blkI S (inF hM hR (q := q)) x : ℝ) : ℂ) • F x) = Ad _ (F x)
    rw [blkI_of_mem (inF hM hR (q := q)) (y := ⟨z, hz⟩) hx, if_pos hmem]
    simp
  · rw [show extB S (Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) U (hmul (blkI S (inF hM hR (q := q))) F)) z =
        0 from dif_neg hz, show extB S (Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) U F) z = 0 from dif_neg hz]

open scoped Classical in
include hq in
/-- **`χC_□χ` from `□` to `□`**, from a kernel bound of the local block inverse. -/
theorem inCq_BB [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S))
    {Kc θ : ℝ} (hKc : 0 ≤ Kc) (hθ : 0 ≤ θ)
    (hloc : ∀ (b b' : SequenceIndex.BPt (cubeT hM hR hq hme heM)) (Z : Mat),
      hs (blockInvD (cubeT hM hR hq hme heM) hG (fun _ => True) (fun W => LogM (W : Mat)) U 1
          (cubeD (S := S) hM hR hq hme heM) (Pi.single b' Z) b) ≤
        Kc * (((S.L : ℝ) ^ (4 * ((cubeT hM hR hq hme heM).toDomSeq).sc (ptOfBP (cubeT hM hR hq hme heM) b))))⁻¹ *
          (Real.exp (-(θ * (cubeT hM hR hq hme heM).dF (ptOfBP (cubeT hM hR hq hme heM) b)
            (ptOfBP (cubeT hM hR hq hme heM) b'))) * hs Z)) :
    BB (aB S) (dB S)
      (fun f => hmul (inC hM hR (q := q)) (CqD hM hR hq hme heM hG U (hmul (inC hM hR (q := q)) f)))
      (nrmD S) (nrmD S) (inF hM hR (q := q)) (inF hM hR (q := q)) (Real.sqrt N * Kc) (-4) θ := by
  have hb : 0 ≤ Real.sqrt N * Kc := mul_nonneg (Real.sqrt_nonneg _) hKc
  have hT := Cq_kernel_T hM hR hq hme heM hG U hKc hloc
  have hT' := BB_pre_hmul TT (ψ := inC (S := S) hM hR (q := q)) (inC_abs (S := S) hM hR) hb hT
  exact BB_given_of_local hM hR hq hme heM (inC_near hM hR) (inC_near hM hR) (inC_abs hM hR) hb hθ hT'

open scoped Classical in
/-- **`χQ'G'1_Y`** from `Y` to `□`. -/
theorem R0_BB [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S))
    (hWS : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y, ∀ Z : Mat,
      ‖Ad (Wf S U y x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf S U y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (Yin : Finset (Bp S)) {bG ρ : ℝ} (hbG : 0 ≤ bG)
    (hGp : BB (aB S) (dB S) (Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 Set.univ) (nrmB S) (nrmB S)
      Finset.univ Finset.univ bG 2 ρ) :
    BB (aB S) (dB S) (fun f => hmul (inC hM hR (q := q)) (Qd S U (GpS hG U (hmul (blkI S Yin) f))))
      (nrmB S) (nrmD S) (inF hM hR (q := q)) Yin (2 * bG) 2 ρ := by
  have h1 : BB (aB S) (dB S) (fun f => GpS hG U (hmul (blkI S Yin) f)) (nrmB S) (nrmB S) Finset.univ Yin bG 2 ρ :=
    BB_blk_in hbG hGp
  have h2 : BB (aB S) (dB S) (fun f => Qd S U (GpS hG U (hmul (blkI S Yin) f))) (nrmB S) (nrmD S) Finset.univ Yin
      (2 * bG) 2 ρ :=
    BB_diag_left (by norm_num : (0 : ℝ) ≤ 2) (fun v y => Qd_le S U hWS v y) h1 (fun v y => nrmD_nonneg _ v y)
  exact BB_hmul_out' S (inC_abs hM hR) h2

open scoped Classical in
lemma Qsd_ptI_chi' [NeZero N] (U : Config N (SequenceAverages.N0 S)) (μ : Site (SequenceAverages.N0 S) → Mat) :
    Qsd S U (hmul (ptI S (inF hM hR (q := q))) (hmul (inC hM hR (q := q)) μ)) =
      Qsd S U (hmul (inC hM hR (q := q)) μ) :=
  Qsd_ptI_chi hM hR U μ

open scoped Classical in
set_option maxHeartbeats 3200000 in
include hq in
/-- **The first term** `1_□𝒟(G' - G'_□)Q'^*χCχQ'G'1_Y`, from `Y` to `□`. -/
theorem T1_BB [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S))
    (hWS : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y, ∀ Z : Mat,
      ‖Ad (Wf S U y x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf S U y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (Yin : Finset (Bp S)) (Dl : Module.End ℂ (Site (SequenceAverages.N0 S) → Mat))
    {bG bC K1 κ1 ρ c : ℝ} {p1 : ℤ} (hbG : 0 ≤ bG) (hbC : 0 ≤ bC) (hK1 : 0 ≤ K1) (hρ : 0 ≤ ρ) (hκ1 : ρ / 2 ≤ κ1)
    (hGp : BB (aB S) (dB S) (Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 Set.univ) (nrmB S) (nrmB S)
      Finset.univ Finset.univ bG 2 ρ)
    (hC : BB (aB S) (dB S) (CB hG U) (nrmD S) (nrmD S) Finset.univ Finset.univ bC (-4) ρ)
    (hD1 : ∀ (g : Site (SequenceAverages.N0 S) → Mat) (y'' : Bp S), y'' ∈ inF hM hR (q := q) → ∀ {gs : ℝ}, 0 ≤ gs →
      (∀ x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y''.1) y''.1 → g x = 0) → (∀ x, ‖g x‖ ≤ gs) →
      ∀ y ∈ inF hM hR (q := q), nrmB S ((Dl * (GpS hG U - GpT hM hR hq hme heM hG U)) g) y ≤
        K1 * aB S y ^ p1 * Real.exp (-(κ1 * dB S y y'')) * gs)
    (hε : 16 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) ≤ ρ)
    (hsum : ∀ y : Bp S, ∑ z : Bp S, Real.exp (-(ρ / 8 * dB S y z)) ≤ c) :
    BB (aB S) (dB S)
      (fun f => hmul (blkI S (inF hM hR (q := q))) (Dl ((GpS hG U - GpT hM hR hq hme heM hG U)
        (Qsd S U (hmulL (inC hM hR (q := q)) (CBL hG U (hmulL (inC hM hR (q := q))
          (Qd S U (GpS hG U (hmul (blkI S Yin) f))))))))))
      (nrmB S) (nrmB S) (inF hM hR (q := q)) Yin
      (c * (S.L : ℝ) ^ 2 * (2 * K1 * (c * (S.L : ℝ) ^ 2 * (bC * (2 * bG))))) (p1 + (-4 + 2)) (ρ / 4) := by
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hε0 : 0 ≤ Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) :=
    div_nonneg (Real.log_nonneg hL1) (by positivity)
  have hnD : ∀ (v : Site (SequenceAverages.N0 S) → Mat) y, 0 ≤ nrmD S v y := fun v y => nrmD_nonneg _ v y
  have hnB : ∀ (v : Site (SequenceAverages.N0 S) → Mat) y, 0 ≤ nrmB S v y := fun v y => nrmB_nonneg v y
  have hd : ∀ y z : Bp S, 0 ≤ dB S y z := fun y z => dB_nonneg _ y z
  have hc : 0 ≤ c := by
    obtain ⟨y0, hy0⟩ := (⟨⟨_, bc_mem_detB S 0⟩⟩ : Nonempty (Bp S))
    exact (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le).trans (hsum ⟨y0, hy0⟩)
  have hsum4 : ∀ y : Bp S, ∑ z : Bp S, Real.exp (-(1 / 2 * ρ / 2 * dB S y z)) ≤ c := fun y =>
    (Finset.sum_le_sum fun z _ => Real.exp_le_exp.2 (by nlinarith [hd y z])).trans (hsum y)
  have r0 := R0_BB hM hR (q := q) hG U hWS Yin hbG hGp
  have r1 := BB_comp (aB_pos S) hd (fun x y z => S.dF_triangle x.1 y.1 z.1) hL1 hε0 (aB_up S) (aB_dn S) hnB hnD
    hbC (by positivity) hρ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
    (by rw [show ((2 : ℤ).natAbs) = 2 by norm_num, Nat.cast_ofNat]; linarith) hsum4 hC r0
  rw [show (1 - 1 / 2 : ℝ) * ρ = ρ / 2 by ring, show ((2 : ℤ).natAbs) = 2 by norm_num] at r1
  have r2 := BB_hmul_out' S (φ := inC hM hR (q := q)) (inC_abs hM hR) r1
  have l1 := BB_Qsd_pieces U hWS (Dl * (GpS hG U - GpT hM hR hq hme heM hG U)) hK1 (inF hM hR (q := q))
    (inF hM hR (q := q)) hD1
  have l1' := BB_rate_mono hd hnD (fun y _ => mul_nonneg (by positivity) (zpow_pos (aB_pos S y) _).le) hκ1 l1
  have r3 := BB_comp (aB_pos S) hd (fun x y z => S.dF_triangle x.1 y.1 z.1) hL1 hε0 (aB_up S) (aB_dn S) hnB hnD
    (by positivity : (0 : ℝ) ≤ 2 * K1) (by positivity) (by positivity : (0 : ℝ) ≤ ρ / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
    (by rw [show ((-4 + 2 : ℤ).natAbs) = 2 by norm_num, Nat.cast_ofNat]; linarith)
    (fun y => by rw [show (1 : ℝ) / 2 * (ρ / 2) / 2 = ρ / 8 by ring]; exact hsum y) l1' r2
  rw [show (1 - 1 / 2 : ℝ) * (ρ / 2) = ρ / 4 by ring, show ((-4 + 2 : ℤ).natAbs) = 2 by norm_num] at r3
  refine BB_congr (fun f => ?_) r3
  simp only [Function.comp_apply]
  rw [Qsd_ptI_chi' hM hR U]
  rfl

open scoped Classical in
set_option maxHeartbeats 3200000 in
include hq in
/-- **The second term** `1_□𝒟G'_□Q'^*χ(C - C_□)χQ'G'1_Y`, from `Y` to `□`. -/
theorem T2_BB [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S))
    (hWS : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y, ∀ Z : Mat,
      ‖Ad (Wf S U y x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf S U y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (Yin : Finset (Bp S)) (Dl : Module.End ℂ (Site (SequenceAverages.N0 S) → Mat))
    {bG Bd δd KT κT ρ c : ℝ} {pT : ℤ} (hbG : 0 ≤ bG) (hBd : 0 ≤ Bd) (hKT : 0 ≤ KT) (hρ : 0 ≤ ρ) (hρd : ρ ≤ δd)
    (hκT : ρ / 2 ≤ κT)
    (hGp : BB (aB S) (dB S) (Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 Set.univ) (nrmB S) (nrmB S)
      Finset.univ Finset.univ bG 2 ρ)
    (hCd : ∀ ν : Site (SequenceAverages.N0 S) → Mat, EB hG ν = ν → hmul (inC hM hR (q := q)) ν = ν →
      ∀ y ∈ inF hM hR (q := q), ‖CB hG U ν y.1 - CqD hM hR hq hme heM hG U ν y.1‖ ≤
        Bd * aB S y ^ (-4 : ℤ) * ∑ y' ∈ inF hM hR (q := q), Real.exp (-(δd * dB S y y')) * nrmD S ν y')
    (hDT : ∀ (g : Site (SequenceAverages.N0 S) → Mat) (y'' : Bp S), y'' ∈ inF hM hR (q := q) → ∀ {gs : ℝ}, 0 ≤ gs →
      (∀ x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y''.1) y''.1 → g x = 0) → (∀ x, ‖g x‖ ≤ gs) →
      ∀ y ∈ inF hM hR (q := q), nrmB S ((Dl * GpT hM hR hq hme heM hG U) g) y ≤
        KT * aB S y ^ pT * Real.exp (-(κT * dB S y y'')) * gs)
    (hε : 16 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) ≤ ρ)
    (hsum : ∀ y : Bp S, ∑ z : Bp S, Real.exp (-(ρ / 8 * dB S y z)) ≤ c) :
    BB (aB S) (dB S)
      (fun f => hmul (blkI S (inF hM hR (q := q))) (Dl (GpT hM hR hq hme heM hG U
        (Qsd S U (hmulL (inC hM hR (q := q)) ((CBL hG U - CqD hM hR hq hme heM hG U) (hmulL (inC hM hR (q := q))
          (Qd S U (GpS hG U (hmul (blkI S Yin) f))))))))))
      (nrmB S) (nrmB S) (inF hM hR (q := q)) Yin
      (c * (S.L : ℝ) ^ 2 * (2 * KT * (c * (S.L : ℝ) ^ 2 * (Bd * Real.sqrt N * (2 * bG))))) (pT + (-4 + 2))
      (ρ / 4) := by
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hε0 : 0 ≤ Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) :=
    div_nonneg (Real.log_nonneg hL1) (by positivity)
  have hnD : ∀ (v : Site (SequenceAverages.N0 S) → Mat) y, 0 ≤ nrmD S v y := fun v y => nrmD_nonneg _ v y
  have hnB : ∀ (v : Site (SequenceAverages.N0 S) → Mat) y, 0 ≤ nrmB S v y := fun v y => nrmB_nonneg v y
  have hd : ∀ y z : Bp S, 0 ≤ dB S y z := fun y z => dB_nonneg _ y z
  have hsN := Real.sqrt_nonneg (N : ℝ)
  have hc : 0 ≤ c := by
    obtain ⟨y0, hy0⟩ := (⟨⟨_, bc_mem_detB S 0⟩⟩ : Nonempty (Bp S))
    exact (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le).trans (hsum ⟨y0, hy0⟩)
  have hsum4 : ∀ y : Bp S, ∑ z : Bp S, Real.exp (-(1 / 2 * ρ / 2 * dB S y z)) ≤ c := fun y =>
    (Finset.sum_le_sum fun z _ => Real.exp_le_exp.2 (by nlinarith [hd y z])).trans (hsum y)
  have e1 : ∀ X : Site (SequenceAverages.N0 S) → Mat,
      hmul (inC hM hR (q := q)) (hmul (inC hM hR (q := q)) X) = hmul (inC hM hR (q := q)) X := fun X => by
    rw [hmul_hmul]; congr 1; funext z; exact inC_idem hM hR z
  have e2 : ∀ Y : Site (SequenceAverages.N0 S) → Mat,
      Qsd S U (hmul (ptI S (inF hM hR (q := q))) (hmul (ptI S (inF hM hR (q := q))) Y)) =
        Qsd S U (hmul (inC hM hR (q := q)) Y) := fun Y => by
    rw [hmul_hmul]
    exact Qsd_congr S U (fun z hz => by rw [ptI_inF hM hR hz, inC_idem]) Y
  have r0 := R0_BB hM hR (q := q) hG U hWS Yin hbG hGp
  have cd := BB_rate_mono hd hnD (fun y _ => mul_nonneg (by positivity) (zpow_pos (aB_pos S y) _).le) hρd
    (Cdiff_BB hM hR hq hme heM hG U hBd hCd)
  have r1 := BB_comp (aB_pos S) hd (fun x y z => S.dF_triangle x.1 y.1 z.1) hL1 hε0 (aB_up S) (aB_dn S) hnB hnD
    (by positivity : (0 : ℝ) ≤ Bd * Real.sqrt N) (by positivity) hρ (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) ≤ 1)
    (by rw [show ((2 : ℤ).natAbs) = 2 by norm_num, Nat.cast_ofNat]; linarith) hsum4 cd r0
  rw [show (1 - 1 / 2 : ℝ) * ρ = ρ / 2 by ring, show ((2 : ℤ).natAbs) = 2 by norm_num] at r1
  have l2 := BB_Qsd_pieces U hWS (Dl * GpT hM hR hq hme heM hG U) hKT (inF hM hR (q := q)) (inF hM hR (q := q)) hDT
  have l2' := BB_rate_mono hd hnD (fun y _ => mul_nonneg (by positivity) (zpow_pos (aB_pos S y) _).le) hκT l2
  have r2 := BB_comp (aB_pos S) hd (fun x y z => S.dF_triangle x.1 y.1 z.1) hL1 hε0 (aB_up S) (aB_dn S) hnB hnD
    (by positivity : (0 : ℝ) ≤ 2 * KT) (by positivity) (by positivity : (0 : ℝ) ≤ ρ / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
    (by rw [show ((-4 + 2 : ℤ).natAbs) = 2 by norm_num, Nat.cast_ofNat]; linarith)
    (fun y => by rw [show (1 : ℝ) / 2 * (ρ / 2) / 2 = ρ / 8 by ring]; exact hsum y) l2' r1
  rw [show (1 - 1 / 2 : ℝ) * (ρ / 2) = ρ / 4 by ring, show ((-4 + 2 : ℤ).natAbs) = 2 by norm_num] at r2
  refine BB_congr (fun f => ?_) r2
  simp only [Function.comp_apply]
  rw [show (hmulL (inC hM hR (q := q))) (hmul (inC hM hR (q := q)) (Qd S U (GpS hG U (hmul (blkI S Yin) f)))) =
      hmul (inC hM hR (q := q)) (Qd S U (GpS hG U (hmul (blkI S Yin) f))) from e1 _, e2]
  rfl

open scoped Classical in
set_option maxHeartbeats 3200000 in
include hq in
/-- **The third term** `1_□𝒟G'_□Q'^*χC_□χQ'(G' - G'_□)1_Y`, from `Y` to `□`. -/
theorem T3_BB [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S))
    (hWS : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y, ∀ Z : Mat,
      ‖Ad (Wf S U y x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf S U y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (Yin : Finset (Bp S)) (Dl : Module.End ℂ (Site (SequenceAverages.N0 S) → Mat))
    {K2 κ2 Kc θ KT κT ρ c : ℝ} {pT : ℤ} (hK2 : 0 ≤ K2) (hKc : 0 ≤ Kc) (hKT : 0 ≤ KT) (hρ : 0 ≤ ρ)
    (hκ2 : ρ ≤ κ2) (hθ : ρ ≤ θ) (hκT : ρ / 2 ≤ κT)
    (hD2 : ∀ (g : Site (SequenceAverages.N0 S) → Mat) (y'' : Bp S), y'' ∈ Yin → ∀ {gs : ℝ}, 0 ≤ gs →
      (∀ x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y''.1) y''.1 → g x = 0) → (∀ x, ‖g x‖ ≤ gs) →
      ∀ y ∈ inF hM hR (q := q), nrmB S ((GpS hG U - GpT hM hR hq hme heM hG U) g) y ≤
        K2 * aB S y ^ (2 : ℤ) * Real.exp (-(κ2 * dB S y y'')) * gs)
    (hloc : ∀ (b b' : SequenceIndex.BPt (cubeT hM hR hq hme heM)) (Z : Mat),
      hs (blockInvD (cubeT hM hR hq hme heM) hG (fun _ => True) (fun W => LogM (W : Mat)) U 1
          (cubeD (S := S) hM hR hq hme heM) (Pi.single b' Z) b) ≤
        Kc * (((S.L : ℝ) ^ (4 * ((cubeT hM hR hq hme heM).toDomSeq).sc (ptOfBP (cubeT hM hR hq hme heM) b))))⁻¹ *
          (Real.exp (-(θ * (cubeT hM hR hq hme heM).dF (ptOfBP (cubeT hM hR hq hme heM) b)
            (ptOfBP (cubeT hM hR hq hme heM) b'))) * hs Z))
    (hDT : ∀ (g : Site (SequenceAverages.N0 S) → Mat) (y'' : Bp S), y'' ∈ inF hM hR (q := q) → ∀ {gs : ℝ}, 0 ≤ gs →
      (∀ x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y''.1) y''.1 → g x = 0) → (∀ x, ‖g x‖ ≤ gs) →
      ∀ y ∈ inF hM hR (q := q), nrmB S ((Dl * GpT hM hR hq hme heM hG U) g) y ≤
        KT * aB S y ^ pT * Real.exp (-(κT * dB S y y'')) * gs)
    (hε : 16 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) ≤ ρ)
    (hsum : ∀ y : Bp S, ∑ z : Bp S, Real.exp (-(ρ / 8 * dB S y z)) ≤ c) :
    BB (aB S) (dB S)
      (fun f => hmul (blkI S (inF hM hR (q := q))) (Dl (GpT hM hR hq hme heM hG U
        (Qsd S U (hmulL (inC hM hR (q := q)) (CqD hM hR hq hme heM hG U (hmulL (inC hM hR (q := q))
          (Qd S U ((GpS hG U - GpT hM hR hq hme heM hG U) (hmul (blkI S Yin) f))))))))))
      (nrmB S) (nrmB S) (inF hM hR (q := q)) Yin
      (c * (S.L : ℝ) ^ 2 * (2 * KT * (c * (S.L : ℝ) ^ 2 * (Real.sqrt N * Kc * (2 * K2))))) (pT + (-4 + 2))
      (ρ / 4) := by
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hε0 : 0 ≤ Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) :=
    div_nonneg (Real.log_nonneg hL1) (by positivity)
  have hnD : ∀ (v : Site (SequenceAverages.N0 S) → Mat) y, 0 ≤ nrmD S v y := fun v y => nrmD_nonneg _ v y
  have hnB : ∀ (v : Site (SequenceAverages.N0 S) → Mat) y, 0 ≤ nrmB S v y := fun v y => nrmB_nonneg v y
  have hd : ∀ y z : Bp S, 0 ≤ dB S y z := fun y z => dB_nonneg _ y z
  have hsN := Real.sqrt_nonneg (N : ℝ)
  have hc : 0 ≤ c := by
    obtain ⟨y0, hy0⟩ := (⟨⟨_, bc_mem_detB S 0⟩⟩ : Nonempty (Bp S))
    exact (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le).trans (hsum ⟨y0, hy0⟩)
  have hsum4 : ∀ y : Bp S, ∑ z : Bp S, Real.exp (-(1 / 2 * ρ / 2 * dB S y z)) ≤ c := fun y =>
    (Finset.sum_le_sum fun z _ => Real.exp_le_exp.2 (by nlinarith [hd y z])).trans (hsum y)
  have e1 : ∀ X : Site (SequenceAverages.N0 S) → Mat,
      hmul (inC hM hR (q := q)) (hmul (inC hM hR (q := q)) X) = hmul (inC hM hR (q := q)) X := fun X => by
    rw [hmul_hmul]; congr 1; funext z; exact inC_idem hM hR z
  have d2 := BB_rate_mono hd hnB (fun y _ => mul_nonneg hK2 (zpow_pos (aB_pos S y) _).le) hκ2
    (BB_src_pieces (GpS hG U - GpT hM hR hq hme heM hG U) hK2 (inF hM hR (q := q)) Yin hD2)
  have d2u := BB_out_univ hnB (fun y => mul_nonneg hK2 (zpow_pos (aB_pos S y) _).le) d2
  have r0 := BB_hmul_out' S (φ := inC hM hR (q := q)) (inC_abs hM hR)
    (BB_diag_left (by norm_num : (0 : ℝ) ≤ 2) (fun v y => Qd_le S U hWS v y) d2u (fun v y => nrmD_nonneg _ v y))
  have cq := BB_rate_mono hd hnD (fun y _ => mul_nonneg (by positivity) (zpow_pos (aB_pos S y) _).le) hθ
    (inCq_BB hM hR hq hme heM hG U hKc (hρ.trans hθ) hloc)
  have r1 := BB_comp (aB_pos S) hd (fun x y z => S.dF_triangle x.1 y.1 z.1) hL1 hε0 (aB_up S) (aB_dn S) hnB hnD
    (by positivity : (0 : ℝ) ≤ Real.sqrt N * Kc) (by positivity) hρ (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) ≤ 1)
    (by rw [show ((2 : ℤ).natAbs) = 2 by norm_num, Nat.cast_ofNat]; linarith) hsum4 cq r0
  rw [show (1 - 1 / 2 : ℝ) * ρ = ρ / 2 by ring, show ((2 : ℤ).natAbs) = 2 by norm_num] at r1
  have l2 := BB_Qsd_pieces U hWS (Dl * GpT hM hR hq hme heM hG U) hKT (inF hM hR (q := q)) (inF hM hR (q := q)) hDT
  have l2' := BB_rate_mono hd hnD (fun y _ => mul_nonneg (by positivity) (zpow_pos (aB_pos S y) _).le) hκT l2
  have r2 := BB_comp (aB_pos S) hd (fun x y z => S.dF_triangle x.1 y.1 z.1) hL1 hε0 (aB_up S) (aB_dn S) hnB hnD
    (by positivity : (0 : ℝ) ≤ 2 * KT) (by positivity) (by positivity : (0 : ℝ) ≤ ρ / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
    (by rw [show ((-4 + 2 : ℤ).natAbs) = 2 by norm_num, Nat.cast_ofNat]; linarith)
    (fun y => by rw [show (1 : ℝ) / 2 * (ρ / 2) / 2 = ρ / 8 by ring]; exact hsum y) l2' r1
  rw [show (1 - 1 / 2 : ℝ) * (ρ / 2) = ρ / 4 by ring, show ((-4 + 2 : ℤ).natAbs) = 2 by norm_num] at r2
  refine BB_congr (fun f => ?_) r2
  simp only [Function.comp_apply]
  rw [e1, inC_Qd_blkI hM hR U, Qsd_ptI_chi' hM hR U]
  rfl

end WalkLocal
end CoreLean

end
