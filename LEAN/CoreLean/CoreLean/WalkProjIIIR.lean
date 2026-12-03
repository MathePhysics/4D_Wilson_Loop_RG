/-
The first three terms of `lem:projection-difference`(iii) for `P_𝒟 = 𝒟P𝒟'` (BALABAN_CORE.tex, the five terms of the
proof with `u = 𝒟'g`): `T1_BB`, `T2_BB`, `T3_BB` with the right factor `G'𝒟'` (of the order `1`, `Gp_ker_Dsrc`) in place of
`G'`, and `(G' - G'_□)𝒟'` (`domain_diff_iii_Dsrc`) in place of `G' - G'_□`.

* `R0r_BB`; `T1r_BB`, `T2r_BB`, `T3r_BB`.
-/
import CoreLean.WalkProjIII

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

open scoped Classical in
/-- **`χQ'G'1_Y`** from `Y` to `□`. -/
theorem R0r_BB [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S))
    (hWS : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y, ∀ Z : Mat,
      ‖Ad (Wf S U y x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf S U y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (Yin : Finset (Bp S)) (Dr : Module.End ℂ (Site (SequenceAverages.N0 S) → Mat)) {bG ρ : ℝ} (hbG : 0 ≤ bG)
    (hGp : BB (aB S) (dB S) (fun g => GpS hG U (Dr g)) (nrmB S) (nrmB S) Finset.univ Finset.univ bG 1 ρ) :
    BB (aB S) (dB S) (fun f => hmul (inC hM hR (q := q)) (Qd S U (GpS hG U (Dr (hmul (blkI S Yin) f)))))
      (nrmB S) (nrmD S) (inF hM hR (q := q)) Yin (2 * bG) 1 ρ := by
  have h1 : BB (aB S) (dB S) (fun f => GpS hG U (Dr (hmul (blkI S Yin) f))) (nrmB S) (nrmB S) Finset.univ Yin bG 1 ρ :=
    BB_blk_in hbG hGp
  have h2 : BB (aB S) (dB S) (fun f => Qd S U (GpS hG U (Dr (hmul (blkI S Yin) f)))) (nrmB S) (nrmD S) Finset.univ Yin
      (2 * bG) 1 ρ :=
    BB_diag_left (by norm_num : (0 : ℝ) ≤ 2) (fun v y => Qd_le S U hWS v y) h1 (fun v y => nrmD_nonneg _ v y)
  exact BB_hmul_out' S (inC_abs hM hR) h2

open scoped Classical in
set_option maxHeartbeats 3200000 in
include hq in
/-- **The first term** `1_□𝒟(G' - G'_□)Q'^*χCχQ'G'1_Y`, from `Y` to `□`. -/
theorem T1r_BB [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S))
    (hWS : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y, ∀ Z : Mat,
      ‖Ad (Wf S U y x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf S U y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (Yin : Finset (Bp S)) (Dl Dr : Module.End ℂ (Site (SequenceAverages.N0 S) → Mat))
    {bG bC K1 κ1 ρ c : ℝ} {p1 : ℤ} (hbG : 0 ≤ bG) (hbC : 0 ≤ bC) (hK1 : 0 ≤ K1) (hρ : 0 ≤ ρ) (hκ1 : ρ / 2 ≤ κ1)
    (hGp : BB (aB S) (dB S) (fun g => GpS hG U (Dr g)) (nrmB S) (nrmB S) Finset.univ Finset.univ bG 1 ρ)
    (hC : BB (aB S) (dB S) (CB hG U) (nrmD S) (nrmD S) Finset.univ Finset.univ bC (-4) ρ)
    (hD1 : ∀ (g : Site (SequenceAverages.N0 S) → Mat) (y'' : Bp S), y'' ∈ inF hM hR (q := q) → ∀ {gs : ℝ}, 0 ≤ gs →
      (∀ x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y''.1) y''.1 → g x = 0) → (∀ x, ‖g x‖ ≤ gs) →
      ∀ y ∈ inF hM hR (q := q), nrmB S ((Dl * (GpS hG U - GpT hM hR hq hme heM hG U)) g) y ≤
        K1 * aB S y ^ p1 * Real.exp (-(κ1 * dB S y y'')) * gs)
    (hε : 32 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) ≤ ρ)
    (hsum : ∀ y : Bp S, ∑ z : Bp S, Real.exp (-(ρ / 8 * dB S y z)) ≤ c) :
    BB (aB S) (dB S)
      (fun f => hmul (blkI S (inF hM hR (q := q))) (Dl ((GpS hG U - GpT hM hR hq hme heM hG U)
        (Qsd S U (hmulL (inC hM hR (q := q)) (CBL hG U (hmulL (inC hM hR (q := q))
          (Qd S U (GpS hG U (Dr (hmul (blkI S Yin) f)))))))))))
      (nrmB S) (nrmB S) (inF hM hR (q := q)) Yin
      (c * (S.L : ℝ) ^ 3 * (2 * K1 * (c * (S.L : ℝ) * (bC * (2 * bG))))) (p1 + (-4 + 1)) (ρ / 4) := by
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
  have r0 := R0r_BB hM hR (q := q) hG U hWS Yin Dr hbG hGp
  have r1 := BB_comp (aB_pos S) hd (fun x y z => S.dF_triangle x.1 y.1 z.1) hL1 hε0 (aB_up S) (aB_dn S) hnB hnD
    hbC (by positivity) hρ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
    (by rw [show ((1 : ℤ).natAbs) = 1 by norm_num, Nat.cast_one]; linarith) hsum4 hC r0
  rw [show (1 - 1 / 2 : ℝ) * ρ = ρ / 2 by ring, show ((1 : ℤ).natAbs) = 1 by norm_num, pow_one] at r1
  have r2 := BB_hmul_out' S (φ := inC hM hR (q := q)) (inC_abs hM hR) r1
  have l1 := BB_Qsd_pieces U hWS (Dl * (GpS hG U - GpT hM hR hq hme heM hG U)) hK1 (inF hM hR (q := q))
    (inF hM hR (q := q)) hD1
  have l1' := BB_rate_mono hd hnD (fun y _ => mul_nonneg (by positivity) (zpow_pos (aB_pos S y) _).le) hκ1 l1
  have r3 := BB_comp (aB_pos S) hd (fun x y z => S.dF_triangle x.1 y.1 z.1) hL1 hε0 (aB_up S) (aB_dn S) hnB hnD
    (by positivity : (0 : ℝ) ≤ 2 * K1) (by positivity) (by positivity : (0 : ℝ) ≤ ρ / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
    (by rw [show ((-4 + 1 : ℤ).natAbs) = 3 by norm_num, Nat.cast_ofNat]; linarith)
    (fun y => by rw [show (1 : ℝ) / 2 * (ρ / 2) / 2 = ρ / 8 by ring]; exact hsum y) l1' r2
  rw [show (1 - 1 / 2 : ℝ) * (ρ / 2) = ρ / 4 by ring, show ((-4 + 1 : ℤ).natAbs) = 3 by norm_num] at r3
  refine BB_congr (fun f => ?_) r3
  simp only [Function.comp_apply]
  rw [Qsd_ptI_chi' hM hR U]
  rfl

open scoped Classical in
set_option maxHeartbeats 3200000 in
include hq in
/-- **The second term** `1_□𝒟G'_□Q'^*χ(C - C_□)χQ'G'1_Y`, from `Y` to `□`. -/
theorem T2r_BB [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S))
    (hWS : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y, ∀ Z : Mat,
      ‖Ad (Wf S U y x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf S U y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (Yin : Finset (Bp S)) (Dl Dr : Module.End ℂ (Site (SequenceAverages.N0 S) → Mat))
    {bG Bd δd KT κT ρ c : ℝ} {pT : ℤ} (hbG : 0 ≤ bG) (hBd : 0 ≤ Bd) (hKT : 0 ≤ KT) (hρ : 0 ≤ ρ) (hρd : ρ ≤ δd)
    (hκT : ρ / 2 ≤ κT)
    (hGp : BB (aB S) (dB S) (fun g => GpS hG U (Dr g)) (nrmB S) (nrmB S) Finset.univ Finset.univ bG 1 ρ)
    (hCd : ∀ ν : Site (SequenceAverages.N0 S) → Mat, EB hG ν = ν → hmul (inC hM hR (q := q)) ν = ν →
      ∀ y ∈ inF hM hR (q := q), ‖CB hG U ν y.1 - CqD hM hR hq hme heM hG U ν y.1‖ ≤
        Bd * aB S y ^ (-4 : ℤ) * ∑ y' ∈ inF hM hR (q := q), Real.exp (-(δd * dB S y y')) * nrmD S ν y')
    (hDT : ∀ (g : Site (SequenceAverages.N0 S) → Mat) (y'' : Bp S), y'' ∈ inF hM hR (q := q) → ∀ {gs : ℝ}, 0 ≤ gs →
      (∀ x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y''.1) y''.1 → g x = 0) → (∀ x, ‖g x‖ ≤ gs) →
      ∀ y ∈ inF hM hR (q := q), nrmB S ((Dl * GpT hM hR hq hme heM hG U) g) y ≤
        KT * aB S y ^ pT * Real.exp (-(κT * dB S y y'')) * gs)
    (hε : 32 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) ≤ ρ)
    (hsum : ∀ y : Bp S, ∑ z : Bp S, Real.exp (-(ρ / 8 * dB S y z)) ≤ c) :
    BB (aB S) (dB S)
      (fun f => hmul (blkI S (inF hM hR (q := q))) (Dl (GpT hM hR hq hme heM hG U
        (Qsd S U (hmulL (inC hM hR (q := q)) ((CBL hG U - CqD hM hR hq hme heM hG U) (hmulL (inC hM hR (q := q))
          (Qd S U (GpS hG U (Dr (hmul (blkI S Yin) f)))))))))))
      (nrmB S) (nrmB S) (inF hM hR (q := q)) Yin
      (c * (S.L : ℝ) ^ 3 * (2 * KT * (c * (S.L : ℝ) * (Bd * Real.sqrt N * (2 * bG))))) (pT + (-4 + 1))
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
  have r0 := R0r_BB hM hR (q := q) hG U hWS Yin Dr hbG hGp
  have cd := BB_rate_mono hd hnD (fun y _ => mul_nonneg (by positivity) (zpow_pos (aB_pos S y) _).le) hρd
    (Cdiff_BB hM hR hq hme heM hG U hBd hCd)
  have r1 := BB_comp (aB_pos S) hd (fun x y z => S.dF_triangle x.1 y.1 z.1) hL1 hε0 (aB_up S) (aB_dn S) hnB hnD
    (by positivity : (0 : ℝ) ≤ Bd * Real.sqrt N) (by positivity) hρ (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) ≤ 1)
    (by rw [show ((1 : ℤ).natAbs) = 1 by norm_num, Nat.cast_one]; linarith) hsum4 cd r0
  rw [show (1 - 1 / 2 : ℝ) * ρ = ρ / 2 by ring, show ((1 : ℤ).natAbs) = 1 by norm_num, pow_one] at r1
  have l2 := BB_Qsd_pieces U hWS (Dl * GpT hM hR hq hme heM hG U) hKT (inF hM hR (q := q)) (inF hM hR (q := q)) hDT
  have l2' := BB_rate_mono hd hnD (fun y _ => mul_nonneg (by positivity) (zpow_pos (aB_pos S y) _).le) hκT l2
  have r2 := BB_comp (aB_pos S) hd (fun x y z => S.dF_triangle x.1 y.1 z.1) hL1 hε0 (aB_up S) (aB_dn S) hnB hnD
    (by positivity : (0 : ℝ) ≤ 2 * KT) (by positivity) (by positivity : (0 : ℝ) ≤ ρ / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
    (by rw [show ((-4 + 1 : ℤ).natAbs) = 3 by norm_num, Nat.cast_ofNat]; linarith)
    (fun y => by rw [show (1 : ℝ) / 2 * (ρ / 2) / 2 = ρ / 8 by ring]; exact hsum y) l2' r1
  rw [show (1 - 1 / 2 : ℝ) * (ρ / 2) = ρ / 4 by ring, show ((-4 + 1 : ℤ).natAbs) = 3 by norm_num] at r2
  refine BB_congr (fun f => ?_) r2
  simp only [Function.comp_apply]
  rw [show (hmulL (inC hM hR (q := q))) (hmul (inC hM hR (q := q)) (Qd S U (GpS hG U (Dr (hmul (blkI S Yin) f))))) =
      hmul (inC hM hR (q := q)) (Qd S U (GpS hG U (Dr (hmul (blkI S Yin) f)))) from e1 _, e2]
  rfl

open scoped Classical in
set_option maxHeartbeats 3200000 in
include hq in
/-- **The third term** `1_□𝒟G'_□Q'^*χC_□χQ'(G' - G'_□)1_Y`, from `Y` to `□`. -/
theorem T3r_BB [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S))
    (hWS : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y, ∀ Z : Mat,
      ‖Ad (Wf S U y x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf S U y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (Yin : Finset (Bp S)) (Dl Dr : Module.End ℂ (Site (SequenceAverages.N0 S) → Mat))
    {K2 κ2 Kc θ KT κT ρ c : ℝ} {pT : ℤ} (hK2 : 0 ≤ K2) (hKc : 0 ≤ Kc) (hKT : 0 ≤ KT) (hρ : 0 ≤ ρ)
    (hκ2 : ρ ≤ κ2) (hθ : ρ ≤ θ) (hκT : ρ / 2 ≤ κT)
    (hD2 : ∀ (g : Site (SequenceAverages.N0 S) → Mat) (y'' : Bp S), y'' ∈ Yin → ∀ {gs : ℝ}, 0 ≤ gs →
      (∀ x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y''.1) y''.1 → g x = 0) → (∀ x, ‖g x‖ ≤ gs) →
      ∀ y ∈ inF hM hR (q := q), nrmB S ((GpS hG U - GpT hM hR hq hme heM hG U) (Dr g)) y ≤
        K2 * aB S y ^ (1 : ℤ) * Real.exp (-(κ2 * dB S y y'')) * gs)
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
    (hε : 32 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) ≤ ρ)
    (hsum : ∀ y : Bp S, ∑ z : Bp S, Real.exp (-(ρ / 8 * dB S y z)) ≤ c) :
    BB (aB S) (dB S)
      (fun f => hmul (blkI S (inF hM hR (q := q))) (Dl (GpT hM hR hq hme heM hG U
        (Qsd S U (hmulL (inC hM hR (q := q)) (CqD hM hR hq hme heM hG U (hmulL (inC hM hR (q := q))
          (Qd S U ((GpS hG U - GpT hM hR hq hme heM hG U) (Dr (hmul (blkI S Yin) f)))))))))))
      (nrmB S) (nrmB S) (inF hM hR (q := q)) Yin
      (c * (S.L : ℝ) ^ 3 * (2 * KT * (c * (S.L : ℝ) * (Real.sqrt N * Kc * (2 * K2))))) (pT + (-4 + 1))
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
    (BB_src_pieces ((GpS hG U - GpT hM hR hq hme heM hG U) * Dr) hK2 (inF hM hR (q := q)) Yin hD2)
  have d2u := BB_out_univ hnB (fun y => mul_nonneg hK2 (zpow_pos (aB_pos S y) _).le) d2
  have r0 := BB_hmul_out' S (φ := inC hM hR (q := q)) (inC_abs hM hR)
    (BB_diag_left (by norm_num : (0 : ℝ) ≤ 2) (fun v y => Qd_le S U hWS v y) d2u (fun v y => nrmD_nonneg _ v y))
  have cq := BB_rate_mono hd hnD (fun y _ => mul_nonneg (by positivity) (zpow_pos (aB_pos S y) _).le) hθ
    (inCq_BB hM hR hq hme heM hG U hKc (hρ.trans hθ) hloc)
  have r1 := BB_comp (aB_pos S) hd (fun x y z => S.dF_triangle x.1 y.1 z.1) hL1 hε0 (aB_up S) (aB_dn S) hnB hnD
    (by positivity : (0 : ℝ) ≤ Real.sqrt N * Kc) (by positivity) hρ (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) ≤ 1)
    (by rw [show ((1 : ℤ).natAbs) = 1 by norm_num, Nat.cast_one]; linarith) hsum4 cq r0
  rw [show (1 - 1 / 2 : ℝ) * ρ = ρ / 2 by ring, show ((1 : ℤ).natAbs) = 1 by norm_num, pow_one] at r1
  have l2 := BB_Qsd_pieces U hWS (Dl * GpT hM hR hq hme heM hG U) hKT (inF hM hR (q := q)) (inF hM hR (q := q)) hDT
  have l2' := BB_rate_mono hd hnD (fun y _ => mul_nonneg (by positivity) (zpow_pos (aB_pos S y) _).le) hκT l2
  have r2 := BB_comp (aB_pos S) hd (fun x y z => S.dF_triangle x.1 y.1 z.1) hL1 hε0 (aB_up S) (aB_dn S) hnB hnD
    (by positivity : (0 : ℝ) ≤ 2 * KT) (by positivity) (by positivity : (0 : ℝ) ≤ ρ / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
    (by rw [show ((-4 + 1 : ℤ).natAbs) = 3 by norm_num, Nat.cast_ofNat]; linarith)
    (fun y => by rw [show (1 : ℝ) / 2 * (ρ / 2) / 2 = ρ / 8 by ring]; exact hsum y) l2' r1
  rw [show (1 - 1 / 2 : ℝ) * (ρ / 2) = ρ / 4 by ring, show ((-4 + 1 : ℤ).natAbs) = 3 by norm_num] at r2
  refine BB_congr (fun f => ?_) r2
  simp only [Function.comp_apply]
  rw [e1, inC_Qd_blkI hM hR U, Qsd_ptI_chi' hM hR U]
  rfl

end WalkLocal
end CoreLean

end
