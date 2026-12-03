/-
The block bound of the projection as a map of sources (BALABAN_CORE.tex, `lem:projection-difference`(i): "The operator
`Q'^*CQ'` has the block bound `(2^8B_C, -4, δ/32)` as a map of sources. `lem:composition`, applied to the three factors
`𝒟G'` or `G'`, `Q'^*CQ'`, and `G'𝒟'` or `G'`, … gives the four bounds"), on the fine model: with
`P = G'Q'^*R(C(extB(Q'G'·)))` (`Ps_eq_CB`), the averages `Q'` (sources to data) and `Q'^*` (data to sources) are
pointwise factors with the constant `2` (`Qd_le`, `Qsd_le`, the transports at most doubling the norms), so that
`Q'^*CQ'` has the block bound `(4b_C, -4, ρ)`, and `lem:composition` with `G'` on the right and a left factor `L`
(`G'` for `P`, `𝒟G'` for `𝒟P`) gives the bound of `LQ'^*CQ'G'`.

* `Qd`, `Qsd`: the averages carried to the site functions; `Qd_le`, `Qsd_le`;
* `P_BB`; `Ps_eq_site`.
-/
import CoreLean.WalkProjBridge

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom SmallFieldBlocks SmallFieldDecay SFBounds SequenceOperators SFBox WalkBridge PartitionUnity
  CompressedInverse BlockCalc WalkIdentities WalksG

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **`Q'` carried to the site functions**: `extB ∘ Q'`, from sources to data. -/
def Qd (T : SeqDom) (U : Config N (SequenceAverages.N0 T)) :
    Module.End ℂ (Site (SequenceAverages.N0 T) → Mat) :=
  extBL T ∘ₗ Qpseq T (fun _ => True) (fun W => LogM (W : Mat)) U

/-- **`Q'^*` carried to the site functions**: `Q'^* ∘ R`, from data to sources. -/
def Qsd (T : SeqDom) (U : Config N (SequenceAverages.N0 T)) :
    Module.End ℂ (Site (SequenceAverages.N0 T) → Mat) :=
  QpseqStar T (fun _ => True) (fun W => LogM (W : Mat)) U ∘ₗ RpL T

/-- **`|(Q'f)(y)| ≤ 2[f]_y`**. -/
lemma Qd_le (T : SeqDom) [NeZero N] (U : Config N (SequenceAverages.N0 T))
    (hWS : ∀ y ∈ detB T.toDomSeq, ∀ x ∈ Blk T.toDomSeq ((T.toDomSeq).sc y) y, ∀ Z : Mat,
      ‖Ad (Wf T U y x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf T U y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (f : Site (SequenceAverages.N0 T) → Mat) (y : Bp T) : nrmD T (Qd T U f) y ≤ 2 * nrmB T f y := by
  have hval : Qd T U f y.1 = avgW T.toDomSeq (Wf T U) y.1 f := by
    show extB T (Qpseq T (fun _ => True) (fun W => LogM (W : Mat)) U f) y.1 = _
    refine (dif_pos y.2).trans ((Qpseq_eq T U f (toBP T y.1 y.2)).trans ?_)
    rw [ptOfBP_toBP T y.1 y.2]
  unfold nrmD
  rw [hval]
  exact avgW_norm_le T (Wf T U) y (fun x hx Z => (hWS y.1 y.2 x hx Z).1) f

/-- **`[Q'^*μ]_y ≤ 2|μ(y)|`**. -/
lemma Qsd_le (T : SeqDom) [NeZero N] (U : Config N (SequenceAverages.N0 T))
    (hWS : ∀ y ∈ detB T.toDomSeq, ∀ x ∈ Blk T.toDomSeq ((T.toDomSeq).sc y) y, ∀ Z : Mat,
      ‖Ad (Wf T U y x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf T U y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (μ : Site (SequenceAverages.N0 T) → Mat) (y : Bp T) : nrmB T (Qsd T U μ) y ≤ 2 * nrmD T μ y := by
  have hval : Qsd T U μ = QpStar T (Wf T U) (extB T (RpL T μ)) := QpseqStar_eq T U (RpL T μ)
  rw [hval]
  exact QpStar_nrmB_le T (Wf T U) y (fun x hx Z => (hWS y.1 y.2 x hx Z).2) μ

variable {S : SeqDom}

/-- **`P = G'Q'^*CQ'G'`** on the site functions, when `A'` is invertible. -/
theorem Ps_eq_site [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S))
    (hA : IsUnit (Acorner (S := S) hG U)) (v : Site (SequenceAverages.N0 S) → Mat) :
    Ps S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 Set.univ v =
      Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 Set.univ
        (Qsd S U (CB hG U (Qd S U (Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 Set.univ v)))) :=
  Ps_eq_CB hG U hA v

open scoped Classical in
set_option maxHeartbeats 1600000 in
-- The block composition uses two averaging maps that act within blocks.
/-- A projection chain has a block bound from its left and right scalar
factors and its data inverse. The scalar factors may include differences. -/
theorem projection_chain_BB (S : SeqDom) [NeZero N]
    (U : Config N (SequenceAverages.N0 S))
    (hWS : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y, ∀ Z : Mat,
      ‖Ad (Wf S U y x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf S U y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (Lf Rf Cf : (Site (SequenceAverages.N0 S) → Mat) → (Site (SequenceAverages.N0 S) → Mat))
    {bL bR bC ρ c : ℝ} {pL pR : ℤ}
    (hbL : 0 ≤ bL) (hbR : 0 ≤ bR) (hbC : 0 ≤ bC) (hρ : 0 ≤ ρ)
    (hL : BB (aB S) (dB S) Lf (nrmB S) (nrmB S) Finset.univ Finset.univ bL pL ρ)
    (hR : BB (aB S) (dB S) Rf (nrmB S) (nrmB S) Finset.univ Finset.univ bR pR ρ)
    (hC : BB (aB S) (dB S) Cf (nrmD S) (nrmD S) Finset.univ Finset.univ bC (-4) ρ)
    (hεR : (pR.natAbs : ℝ) * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) ≤ ρ / 4)
    (hεCR : ((-4 + pR).natAbs : ℝ) * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) ≤ ρ / 8)
    (hsum : ∀ y : Bp S, ∑ z : Bp S, Real.exp (-(ρ / 8 * dB S y z)) ≤ c) :
    BB (aB S) (dB S) (fun f => Lf (Qsd S U (Cf (Qd S U (Rf f)))))
      (nrmB S) (nrmB S) Finset.univ Finset.univ
      (c * (S.L : ℝ) ^ (-4 + pR).natAbs *
        (bL * (c * (S.L : ℝ) ^ pR.natAbs * (2 * (bC * 2) * bR)))) (pL + (-4 + pR)) (ρ / 4) := by
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hε0 : 0 ≤ Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) :=
    div_nonneg (Real.log_nonneg hL1) (by positivity)
  have hnD : ∀ (v : Site (SequenceAverages.N0 S) → Mat) y, 0 ≤ nrmD S v y := fun v y => nrmD_nonneg _ v y
  have hnB : ∀ (v : Site (SequenceAverages.N0 S) → Mat) y, 0 ≤ nrmB S v y := fun v y => nrmB_nonneg v y
  have hd : ∀ y z : Bp S, 0 ≤ dB S y z := fun y z => dB_nonneg _ y z
  have hc : 0 ≤ c := by
    obtain ⟨y0, hy0⟩ := (⟨⟨_, bc_mem_detB S 0⟩⟩ : Nonempty (Bp S))
    exact (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le).trans (hsum ⟨y0, hy0⟩)
  -- `Q'^*CQ'`, with the pointwise factors
  have h1 := BB_diag_right (fun y => S.dF_self y.1) hnB hnD (by norm_num : (0 : ℝ) ≤ 2) hC
    (fun v y => Qd_le S U hWS v y) (fun y _ => mul_nonneg hbC (zpow_pos (aB_pos S y) _).le)
  have h2 := BB_diag_left (by norm_num : (0 : ℝ) ≤ 2) (fun v y => Qsd_le S U hWS v y) h1 hnB
  -- with `G'` on the right
  have h3 := BB_comp (aB_pos S) hd (fun x y z => S.dF_triangle x.1 y.1 z.1) hL1 hε0 (aB_up S) (aB_dn S) hnB hnB
    (by positivity : (0 : ℝ) ≤ 2 * (bC * 2)) hbR hρ (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) ≤ 1)
    (by rw [show (1 / 2 : ℝ) * ρ / 2 = ρ / 4 by ring]; exact hεR)
    (fun y => (Finset.sum_le_sum fun z _ => Real.exp_le_exp.2 (by nlinarith [hd y z])).trans (hsum y)) h2 hR
  rw [show (1 - 1 / 2 : ℝ) * ρ = ρ / 2 by ring] at h3
  -- with `L` on the left
  have hL' := BB_rate_mono hd hnB (fun y _ => mul_nonneg hbL (zpow_pos (aB_pos S y) _).le)
    (by linarith : ρ / 2 ≤ ρ) hL
  have h4 := BB_comp (aB_pos S) hd (fun x y z => S.dF_triangle x.1 y.1 z.1) hL1 hε0 (aB_up S) (aB_dn S) hnB hnB
    hbL (by positivity) (by positivity : (0 : ℝ) ≤ ρ / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) ≤ 1)
    (by rw [show (1 / 2 : ℝ) * (ρ / 2) / 2 = ρ / 8 by ring]; exact hεCR)
    (fun y => by rw [show (1 : ℝ) / 2 * (ρ / 2) / 2 = ρ / 8 by ring]; exact hsum y) hL' h3
  rw [show (1 - 1 / 2 : ℝ) * (ρ / 2) = ρ / 4 by ring] at h4
  exact h4

open scoped Classical in
set_option maxHeartbeats 1600000 in
/-- **`lem:projection-difference`(i)**: `LQ'^*CQ'G'` has the block bound `(c L²(b_L·cL²(4b_C b_G)), p_L - 2, ρ/4)` as a
map of sources, from the block bounds `(b_L, p_L, ρ)` of `L`, `(b_G, 2, ρ)` of `G'`, and `(b_C, -4, ρ)` of `C`. -/
theorem P_BB [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S))
    (hWS : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y, ∀ Z : Mat,
      ‖Ad (Wf S U y x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf S U y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (Lf : (Site (SequenceAverages.N0 S) → Mat) → (Site (SequenceAverages.N0 S) → Mat)) {bL bG bC ρ c : ℝ} {pL : ℤ}
    (hbL : 0 ≤ bL) (hbG : 0 ≤ bG) (hbC : 0 ≤ bC) (hρ : 0 ≤ ρ)
    (hL : BB (aB S) (dB S) Lf (nrmB S) (nrmB S) Finset.univ Finset.univ bL pL ρ)
    (hGp : BB (aB S) (dB S) (Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 Set.univ) (nrmB S) (nrmB S)
      Finset.univ Finset.univ bG 2 ρ)
    (hC : BB (aB S) (dB S) (CB hG U) (nrmD S) (nrmD S) Finset.univ Finset.univ bC (-4) ρ)
    (hε : 16 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) ≤ ρ)
    (hsum : ∀ y : Bp S, ∑ z : Bp S, Real.exp (-(ρ / 8 * dB S y z)) ≤ c) :
    BB (aB S) (dB S)
      (fun f => Lf (Qsd S U (CB hG U (Qd S U (Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 Set.univ f)))))
      (nrmB S) (nrmB S) Finset.univ Finset.univ
      (c * (S.L : ℝ) ^ 2 * (bL * (c * (S.L : ℝ) ^ 2 * (2 * bC * 2 * bG)))) (pL + (-4 + 2)) (ρ / 4) := by
  let ε := Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)
  have hε₀ : (16 : ℝ) * ε ≤ ρ := hε
  have hεR : 2 * ε ≤ ρ / 4 := by linarith only [hε₀, hρ]
  have hεCR : 2 * ε ≤ ρ / 8 := by linarith only [hε₀]
  have hv := projection_chain_BB S U hWS Lf
    (Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 Set.univ) (CB hG U)
    hbL hbG hbC hρ hL hGp hC
    (by simpa only [show (2 : ℤ).natAbs = 2 by norm_num, Nat.cast_ofNat] using hεR)
    (by simpa only [show (-4 + 2 : ℤ).natAbs = 2 by norm_num, Nat.cast_ofNat] using hεCR) hsum
  norm_num only [show (2 : ℤ).natAbs = 2 by norm_num,
    show (-4 + 2 : ℤ).natAbs = 2 by norm_num] at hv
  exact BB_mono (fun f y => nrmB_nonneg f y) (aB_pos S) (le_of_eq (by ring)) hv

end WalkLocal
end CoreLean

end
