/-
`lem:projection-difference`(iii) of BALABAN_CORE.tex for `P_𝒟 = 𝒟P𝒟'`, with the inner points at the output, on the fine
model: for the outputs restricted to the blocks of a set `Y_o` of inner points of `□` (at the distance at least `D` from
every site outside `□`, `hinner`),
* both points in `□`: `1_{Y_o}(𝒟P𝒟' - 𝒟P_□𝒟')1_Y`, for the sources on the blocks of a set `Y` of points near `□`, is the
  sum of the five terms with `v = 𝒟'1_Yf` (`P_diff_terms`), the first three bounded with the outputs in `□` and restricted
  (`T1r_BB`, `T2r_BB`, `T3r_BB`), the fourth and the fifth each split in two (`T4ao_BB`, `T4bo_BB`, `T5ao_BB`,
  `T5bo_BB`), and has the sum of their block bounds at the rate `ρ/8`;
* one point outside `□`: `1_{Y_o}𝒟P𝒟'1_{𝐁∖□}` (`outPo_BB`).

* `hmul_neg'`, `blkI_sub`; `proj_diff_iii_out`.
-/
module

public import CoreLean.WalkProjIIIO5
public import CoreLean.WalkProjIIIR

@[expose] public section

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom SmallFieldBlocks SmallFieldDecay SFBounds SequenceOperators SFBox WalkBridge PartitionUnity
  CompressedInverse BlockCalc WalkIdentities WalksG

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

lemma hmul_neg' {n : ℕ} (ψ : Site n → ℝ) (a : Site n → Mat) : hmul ψ (-a) = -hmul ψ a := by
  funext z; show ((ψ z : ℝ) : ℂ) • (-a z) = -(((ψ z : ℝ) : ℂ) • a z); rw [smul_neg]

/-- **The restrictions to the blocks of `Y_o ⊆ Y` and of `Y` compose to that of `Y_o`.** -/
lemma blkI_sub (T : SeqDom) {Yo Y : Finset (Bp T)} (h : Yo ⊆ Y) (X : Site (SequenceAverages.N0 T) → Mat) :
    hmul (blkI T Yo) (hmul (blkI T Y) X) = hmul (blkI T Yo) X := by
  rw [hmul_hmul]
  congr 1
  funext z
  unfold blkI
  split_ifs with h1 h2 <;> (try exact absurd (h h1) h2) <;> norm_num

variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {q : (WalkBridge.toScales S hM hR).Idx}
  (hq : (WalkBridge.toDomains S hM hR).InD q) {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)

/-- The local sequence of the cube (a notation, so that its terms stay syntactic). -/
local notation "TT" => cubeT hM hR hq hme heM

open scoped Classical in
include hq in
/-- **`lem:projection-difference`(iii) for `𝒟P𝒟'`, the inner points at the output**: with the outputs restricted to the
blocks of the inner points `Y_o ⊆ □` and the sources to the blocks of the points `Y` near `□`,
`1_{Y_o}(𝒟P𝒟' - 𝒟P_□𝒟')1_Y` has the block bound `(B₁ + ⋯ + B₅ᵦ, p₀ - 3, ρ/8)` from `Y` to `Y_o`, and
`1_{Y_o}𝒟P𝒟'1_{𝐁∖□}` the block bound `(B_out, p₀ - 3, ρ/8)` from the points outside `□` to `Y_o`; the gains
`e^{-(ρ/2)D}`, `e^{-(ρ/4)D}`, `e^{-(ρ/8)D}` are in the constants of the fourth and fifth terms and of the second
statement. -/
theorem proj_diff_iii_out [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S))
    (hA : IsUnit (Acorner (S := S) hG U))
    (hWS : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y, ∀ Z : Mat,
      ‖Ad (Wf S U y x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf S U y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hWST : ∀ y ∈ detB (cubeT hM hR hq hme heM).toDomSeq,
      ∀ x ∈ Blk (cubeT hM hR hq hme heM).toDomSeq (((cubeT hM hR hq hme heM).toDomSeq).sc y) y, ∀ Z : Mat,
        ‖Ad (Wf (cubeT hM hR hq hme heM) U y x) Z‖ ≤ 2 * ‖Z‖ ∧
          ‖Ad (Wf (cubeT hM hR hq hme heM) U y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (Yin Yout : Finset (Bp S)) (hYin : NearPts hM hR (q := q) Yin) (hYout : NearPts hM hR (q := q) Yout)
    (hYsub : Yout ⊆ inF hM hR (q := q)) (Dl Dr : Module.End ℂ (Site (SequenceAverages.N0 S) → Mat))
    {bG bC bD K1 κ1 Bd δd KT κT K2 κ2 Kc θ bGrT bDT ρ c cT D : ℝ} {p0 : ℤ}
    (hbG : 0 ≤ bG) (hbC : 0 ≤ bC) (hbD : 0 ≤ bD) (hK1 : 0 ≤ K1) (hBd : 0 ≤ Bd) (hKT : 0 ≤ KT) (hK2 : 0 ≤ K2)
    (hKc : 0 ≤ Kc) (hbGrT : 0 ≤ bGrT) (hbDT : 0 ≤ bDT) (hρ : 0 ≤ ρ)
    (hκ1 : ρ / 2 ≤ κ1) (hρd : ρ ≤ δd) (hκT : ρ / 2 ≤ κT) (hκ2 : ρ ≤ κ2) (hθ : ρ ≤ θ)
    (hGr : BB (aB S) (dB S) (fun g => GpS hG U (Dr g)) (nrmB S) (nrmB S) Finset.univ Finset.univ bG 1 ρ)
    (hC : BB (aB S) (dB S) (CB hG U) (nrmD S) (nrmD S) Finset.univ Finset.univ bC (-4) ρ)
    (hDG : BB (aB S) (dB S) (fun g => Dl (GpS hG U g)) (nrmB S) (nrmB S) Finset.univ Finset.univ bD p0 ρ)
    (hD1 : ∀ (g : Site (SequenceAverages.N0 S) → Mat) (y'' : Bp S), y'' ∈ inF hM hR (q := q) → ∀ {gs : ℝ}, 0 ≤ gs →
      (∀ x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y''.1) y''.1 → g x = 0) → (∀ x, ‖g x‖ ≤ gs) →
      ∀ y ∈ inF hM hR (q := q), nrmB S ((Dl * (GpS hG U - GpT hM hR hq hme heM hG U)) g) y ≤
        K1 * aB S y ^ p0 * Real.exp (-(κ1 * dB S y y'')) * gs)
    (hCd : ∀ ν : Site (SequenceAverages.N0 S) → Mat, EB hG ν = ν → hmul (inC hM hR (q := q)) ν = ν →
      ∀ y ∈ inF hM hR (q := q), ‖CB hG U ν y.1 - CqD hM hR hq hme heM hG U ν y.1‖ ≤
        Bd * aB S y ^ (-4 : ℤ) * ∑ y' ∈ inF hM hR (q := q), Real.exp (-(δd * dB S y y')) * nrmD S ν y')
    (hDT : ∀ (g : Site (SequenceAverages.N0 S) → Mat) (y'' : Bp S), y'' ∈ inF hM hR (q := q) → ∀ {gs : ℝ}, 0 ≤ gs →
      (∀ x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y''.1) y''.1 → g x = 0) → (∀ x, ‖g x‖ ≤ gs) →
      ∀ y ∈ inF hM hR (q := q), nrmB S ((Dl * GpT hM hR hq hme heM hG U) g) y ≤
        KT * aB S y ^ p0 * Real.exp (-(κT * dB S y y'')) * gs)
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
    (hGrT : BB (aB TT) (dB TT) (fun g => GpT hM hR hq hme heM hG U (Dr g)) (nrmB TT) (nrmB TT) Finset.univ
      Finset.univ bGrT 1 ρ)
    (hDGT : BB (aB TT) (dB TT) (fun g => Dl (GpT hM hR hq hme heM hG U g)) (nrmB TT) (nrmB TT) Finset.univ
      Finset.univ bDT p0 ρ)
    (hinner : ∀ y ∈ Yout, ∀ z : Site (SequenceAverages.N0 S), inC hM hR (q := q) z = 0 → D ≤ S.dF y.1 z)
    (hε : 32 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) ≤ ρ)
    (hεT : 32 * (Real.log (cubeT hM hR hq hme heM).L / (((cubeT hM hR hq hme heM).R *
      (cubeT hM hR hq hme heM).L ^ (cubeT hM hR hq hme heM).mM : ℕ) : ℝ)) ≤ ρ)
    (hsum : ∀ y : Bp S, ∑ z : Bp S, Real.exp (-(ρ / 16 * dB S y z)) ≤ c)
    (hsumT : ∀ y : Bp (cubeT hM hR hq hme heM), ∑ z : Bp (cubeT hM hR hq hme heM),
      Real.exp (-(ρ / 16 * dB (cubeT hM hR hq hme heM) y z)) ≤ cT) :
    BB (aB S) (dB S)
      (fun f => hmul (blkI S Yout)
        (Dl (Ps S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 Set.univ (Dr (hmul (blkI S Yin) f))) -
          Dl (PsD TT hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 (cubeD (S := S) hM hR hq hme heM)
            (Dr (hmul (blkI S Yin) f)))))
      (nrmB S) (nrmB S) Yout Yin
      (c * (S.L : ℝ) ^ 3 * (2 * K1 * (c * (S.L : ℝ) * (bC * (2 * bG)))) +
        c * (S.L : ℝ) ^ 3 * (2 * KT * (c * (S.L : ℝ) * (Bd * Real.sqrt N * (2 * bG)))) +
        c * (S.L : ℝ) ^ 3 * (2 * KT * (c * (S.L : ℝ) * (Real.sqrt N * Kc * (2 * K2)))) +
        c * (S.L : ℝ) ^ 3 * (bD * 2 * Real.exp (-(ρ / 2 * D)) * (c * (S.L : ℝ) * (bC * (2 * bG)))) +
        c * (S.L : ℝ) * (c * (S.L : ℝ) ^ 4 * (bD * 2 * bC) * Real.exp (-(ρ / 2 / 2 * D)) * (2 * bG)) +
        cT * ((TT).L : ℝ) ^ 3 * (bDT * 2 * Real.exp (-(ρ / 2 * D)) *
          (cT * ((TT).L : ℝ) * (Real.sqrt N * Kc * (2 * bGrT)))) +
        cT * ((TT).L : ℝ) * (cT * ((TT).L : ℝ) ^ 4 * (bDT * 2 * (Real.sqrt N * Kc)) *
          Real.exp (-(ρ / 2 / 2 * D)) * (2 * bGrT)))
      (p0 + (-4 + 1)) (ρ / 8) ∧
    BB (aB S) (dB S)
      (fun f => hmul (blkI S Yout)
        (Dl (Ps S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 Set.univ
          (Dr (hmul (blkI S (outF hM hR (q := q))) f)))))
      (nrmB S) (nrmB S) Yout (outF hM hR (q := q))
      (c * (S.L : ℝ) ^ 3 * (bD * (c * (S.L : ℝ) * (2 * bC * 2 * bG))) * Real.exp (-(ρ / 4 / 2 * D)))
      (p0 + (-4 + 1)) (ρ / 8) := by
  have hnB : ∀ (v : Site (SequenceAverages.N0 S) → Mat) y, 0 ≤ nrmB S v y := fun v y => nrmB_nonneg v y
  have hd : ∀ y z : Bp S, 0 ≤ dB S y z := fun y z => dB_nonneg _ y z
  have hdT : ∀ y z : Bp TT, 0 ≤ dB TT y z := fun y z => dB_nonneg _ y z
  have hsum8 : ∀ y : Bp S, ∑ z : Bp S, Real.exp (-(ρ / 8 * dB S y z)) ≤ c := fun y =>
    (Finset.sum_le_sum fun z _ => Real.exp_le_exp.2 (by nlinarith [hd y z])).trans (hsum y)
  have hsumT8 : ∀ y : Bp TT, ∑ z : Bp TT, Real.exp (-(ρ / 8 * dB TT y z)) ≤ cT := fun y =>
    (Finset.sum_le_sum fun z _ => Real.exp_le_exp.2 (by nlinarith [hdT y z])).trans (hsumT y)
  have hc : 0 ≤ c := by
    obtain ⟨y0, hy0⟩ := (⟨⟨_, bc_mem_detB S 0⟩⟩ : Nonempty (Bp S))
    exact (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le).trans (hsum ⟨y0, hy0⟩)
  have hcT : 0 ≤ cT := by
    obtain ⟨y0, hy0⟩ := (⟨⟨_, bc_mem_detB (TT) 0⟩⟩ : Nonempty (Bp (TT)))
    exact (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le).trans (hsumT ⟨y0, hy0⟩)
  have hsN := Real.sqrt_nonneg (N : ℝ)
  have hba : ∀ {b : ℝ}, 0 ≤ b → ∀ y ∈ Yout, 0 ≤ b * aB S y ^ (p0 + (-4 + 1)) :=
    fun hb y _ => mul_nonneg hb (zpow_pos (aB_pos S y) _).le
  have hbu : ∀ {b : ℝ}, 0 ≤ b → ∀ y, 0 ≤ b * aB S y ^ (p0 + (-4 + 1)) :=
    fun hb y => mul_nonneg hb (zpow_pos (aB_pos S y) _).le
  have hp : p0 + -4 + 1 = p0 + (-4 + 1) := by ring
  -- the first three terms, the outputs in `□` restricted to `Y_o`
  have h1 := BB_rate_mono hd hnB (hba (by positivity)) (by linarith : ρ / 8 ≤ ρ / 4)
    (BB_blk_out (Xo := Yout) (BB_out_univ hnB (hbu (by positivity))
      (T1r_BB hM hR hq hme heM hG U hWS Yin Dl Dr hbG hbC hK1 hρ hκ1 hGr hC hD1 hε hsum8)))
  have h2 := BB_rate_mono hd hnB (hba (by positivity)) (by linarith : ρ / 8 ≤ ρ / 4)
    (BB_blk_out (Xo := Yout) (BB_out_univ hnB (hbu (by positivity))
      (T2r_BB hM hR hq hme heM hG U hWS Yin Dl Dr hbG hBd hKT hρ hρd hκT hGr hCd hDT hε hsum8)))
  have h3 := BB_rate_mono hd hnB (hba (by positivity)) (by linarith : ρ / 8 ≤ ρ / 4)
    (BB_blk_out (Xo := Yout) (BB_out_univ hnB (hbu (by positivity))
      (T3r_BB hM hR hq hme heM hG U hWS Yin Dl Dr hK2 hKc hKT hρ hκ2 hθ hκT hD2 hloc hDT hε hsum8)))
  -- the fourth and the fifth terms
  have h4a := BB_rate_mono hd hnB (hba (by positivity)) (by linarith : ρ / 8 ≤ ρ / 2 / 2)
    (T4ao_BB hM hR hG U hWS Yin Yout Dl Dr hbG hbC hbD hρ hGr hC hDG hinner hε hsum8)
  have h4b := T4bo_BB hM hR hG U hWS Yin Yout Dl Dr hbG hbC hbD hρ hGr hC hDG hinner hε hsum
  rw [hp, show ρ / 2 / 2 / 2 = ρ / 8 by ring] at h4b
  have h5a := BB_rate_mono hd hnB (hba (by positivity)) (by linarith : ρ / 8 ≤ ρ / 2 / 2)
    (T5ao_BB hM hR hq hme heM hG U hWST Yin Yout hYin hYout Dl Dr hbGrT hKc hbDT hρ hθ hGrT hDGT hloc hinner hεT
      hsumT8)
  have h5b := T5bo_BB hM hR hq hme heM hG U hWST Yin Yout hYin hYout Dl Dr hbGrT hKc hbDT hρ hθ hGrT hDGT hloc
    hinner hεT hsumT
  rw [hp, show ρ / 2 / 2 / 2 = ρ / 8 by ring] at h5b
  -- the sum
  have hsub : ∀ (u v : Site (SequenceAverages.N0 S) → Mat) y, nrmB S (u + v) y ≤ nrmB S u y + nrmB S v y :=
    fun u v y => nrmB_add_le u v y
  have hsum7 := BB_add hsub hnB (BB_add hsub hnB (BB_add hsub hnB (BB_add hsub hnB (BB_add hsub hnB
    (BB_add hsub hnB h1 h2) h3) h4a) h4b) (BB_neg_nrmB h5a)) (BB_neg_nrmB h5b)
  refine ⟨BB_congr (fun f => ?_) hsum7, ?_⟩
  · refine Eq.trans ?_ ((congrArg (hmul (blkI S Yout)) (P_diff_terms hM hR hq hme heM hG U hA Dl _)).symm.trans
      (blkI_sub S hYsub _))
    simp only [hmul_add', hmul_sub', hmul_neg', blkI_sub S hYsub, sub_eq_add_neg]
  · exact BB_rate_mono hd hnB (hba (by positivity)) (by linarith : ρ / 8 ≤ ρ / 4 / 2)
      (outPo_BB hM hR hG U hA hWS Yout Dl Dr hbG hbC hbD hρ hGr hC hDG hinner hε hsum8)

end WalkLocal
end CoreLean

end
