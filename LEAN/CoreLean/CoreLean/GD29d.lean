module

public import CoreLean.GD29c
public import CoreLean.LieLeaves
public import CoreLean.GWalksStatementT

@[expose] public section

/-! # `lem:g-walks` on a wide Dirichlet domain `Ω_D`

BALABAN_CORE.tex, `lem:g-walks` (l. 9951–9988). The families of the factors (`GD29b`, `GD29c`, `gw_global_families`,
`scalar_block_inverse_walks_unit_T`) are taken at the common rate `δ`, the minimum of their rates, and at the common
constant `c_w`, the minimum of theirs; the facts at the configurations of `thm:walks` come from `good_config`,
`gw_cube_units` and the invertibility of the global block kernel. The thresholds: `m₀`, `e₀`, `m_w` dominate those of
the inputs; `L^{e₀}` dominates the numbers of the local sequences of the cubes; `M_w = L^{m_w}` dominates
`2c₁N''K_θ` (`gw_seq`) and the numbers of the summations, all of which depend on `L` only. The family of `G` has the
constant `2B₀ ≤ 2B_w` and the rate `δ/32 = 2^{-12}δ_sf` with `δ_sf = 128δ`.
* `sum_abs_le'`, `ratio_le`, `g_walks_T`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SFBounds WalkBridge SequenceOperators WalkLocal PartitionUnity SmallFieldBlocks
  SmallFieldDecay CompressedInverse WalkIdentities
open scoped Classical

/-- `pow_unbounded_of_one_lt` on `ℝ`, with the order and the power of `ℝ` in the statement. -/
lemma pow_unb_R (x : ℝ) {y : ℝ} (hy : 1 < y) : ∃ n : ℕ, x < y ^ n := pow_unbounded_of_one_lt x hy

/-- Each entry of a list is at most the sum of the absolute values. -/
lemma sum_abs_le' (l : List ℝ) (i : ℕ) (hi : i < l.length) : l[i] ≤ (l.map abs).sum := by
  induction l generalizing i with
  | nil => simp at hi
  | cons x t ih =>
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero, List.map_cons, List.sum_cons]
      have := List.sum_nonneg (l := t.map abs) (fun y hy => by
        obtain ⟨z, -, rfl⟩ := List.mem_map.1 hy
        exact abs_nonneg z)
      linarith [le_abs_self x]
    | succ j =>
      simp only [List.getElem_cons_succ, List.map_cons, List.sum_cons]
      have := ih j (by simpa using hi)
      linarith [abs_nonneg x]

lemma ratio_le {c A t θ : ℝ} (hc : 0 ≤ c) (hA : 0 ≤ A) (hθ : 0 < θ) (ht : 0 < t) (h : c * A / θ ≤ t) :
    c * (A / t) ≤ θ := by
  have h' := (div_le_iff₀ hθ).1 h
  rw [← mul_div_assoc, div_le_iff₀ ht]
  linarith

variable {N : ℕ} [NeZero N]

/-- **The common rate** of the families of the factors. -/
def gwRate (N : ℕ) (δsf δss : ℝ) (R₀ : SeqDom) : ℝ := min (δsf / 2) (min (δss / 2 ^ 8) (min (7 / 8 * dsf0 R₀ / 2) (min (thetaC R₀ N / 4) (min (7 / 8 * dsf1 R₀ N / 2) (min (gwCrate R₀ N / 4 / 4) (min (thZU N R₀ / 2 / 2) ((rhoT N R₀ / 2 / 2 / 2 / 2 / 2))))))))

lemma thZU_pos {N : ℕ} [NeZero N] (T : SeqDom) : 0 < thZU N T :=
  lt_min (mul_pos (by norm_num) (dsf1_pos T N)) (mul_pos (by norm_num) (dsf0_pos T))

lemma rhoT_pos {N : ℕ} [NeZero N] (T : SeqDom) : 0 < rhoT N T := lt_min (thetaC_pos T N) (thZU_pos T)

lemma gwr_th {N : ℕ} [NeZero N] (T : SeqDom) : 0 < thetaC T N / 4 := div_pos (thetaC_pos T N) (by norm_num)

lemma gwr_d1 {N : ℕ} [NeZero N] (T : SeqDom) : 0 < 7 / 8 * dsf1 T N / 2 :=
  half_pos (mul_pos (by norm_num) (dsf1_pos T N))

lemma gwr_cr {N : ℕ} [NeZero N] (T : SeqDom) : 0 < gwCrate T N / 4 / 4 :=
  div_pos (div_pos (gwCrate_pos T N) (by norm_num)) (by norm_num)

lemma gwr_zu {N : ℕ} [NeZero N] (T : SeqDom) : 0 < thZU N T / 2 / 2 := half_pos (half_pos (thZU_pos T))

lemma gwr_rt {N : ℕ} [NeZero N] (T : SeqDom) : 0 < rhoT N T / 2 / 2 / 2 / 2 / 2 :=
  half_pos (half_pos (half_pos (half_pos (half_pos (rhoT_pos T)))))

lemma gwRate_pos {N : ℕ} [NeZero N] {δsf δss : ℝ} (h1 : 0 < δsf) (h2 : 0 < δss) (R₀ : SeqDom) :
    0 < gwRate N δsf δss R₀ := by
  unfold gwRate
  simp only [lt_min_iff]
  exact ⟨half_pos h1, div_pos h2 (by norm_num), CoreLean.WalkLocal.rhoG_pos R₀, gwr_th (N := N) R₀, gwr_d1 (N := N) R₀,
    gwr_cr (N := N) R₀, gwr_zu (N := N) R₀, gwr_rt (N := N) R₀⟩

lemma gwRate_le_g (N : ℕ) (δsf δss : ℝ) (R₀ : SeqDom) : gwRate N δsf δss R₀ ≤ δsf / 2 := by
  unfold gwRate
  exact (min_le_left _ _)

lemma gwRate_le_s (N : ℕ) (δsf δss : ℝ) (R₀ : SeqDom) : gwRate N δsf δss R₀ ≤ δss / 2 ^ 8 := by
  unfold gwRate
  exact ((min_le_right _ _).trans (min_le_left _ _))

lemma gwRate_le_d0 (N : ℕ) (δsf δss : ℝ) (R₀ : SeqDom) : gwRate N δsf δss R₀ ≤ 7 / 8 * dsf0 R₀ / 2 := by
  unfold gwRate
  exact (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _))

lemma gwRate_le_th (N : ℕ) (δsf δss : ℝ) (R₀ : SeqDom) : gwRate N δsf δss R₀ ≤ thetaC R₀ N / 4 := by
  unfold gwRate
  exact ((((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _))

lemma gwRate_le_d1 (N : ℕ) (δsf δss : ℝ) (R₀ : SeqDom) : gwRate N δsf δss R₀ ≤ 7 / 8 * dsf1 R₀ N / 2 := by
  unfold gwRate
  exact (((((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _))

lemma gwRate_le_cr (N : ℕ) (δsf δss : ℝ) (R₀ : SeqDom) : gwRate N δsf δss R₀ ≤ gwCrate R₀ N / 4 / 4 := by
  unfold gwRate
  exact ((((((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _))

lemma gwRate_le_zu (N : ℕ) (δsf δss : ℝ) (R₀ : SeqDom) : gwRate N δsf δss R₀ ≤ thZU N R₀ / 2 / 2 := by
  unfold gwRate
  exact (((((((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _))

lemma gwRate_le_rt (N : ℕ) (δsf δss : ℝ) (R₀ : SeqDom) : gwRate N δsf δss R₀ ≤ rhoT N R₀ / 2 / 2 / 2 / 2 / 2 := by
  unfold gwRate
  exact (((((((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _))


/-- The per-sequence part of `g_walks_T`: the hypotheses are the uniform statements of the factors (`GD14`, `SBU2`,
`SBW58`, `GD27`, `GD29b`, `GD29c`) at the constants chosen in `g_walks_T`, and the thresholds of the sequence. -/
theorem g_walks_seq
    (G : GaugeGroup N)
    (hGc : IsClosed G.mats)
    (hG : G.LieInput)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ))
    (R₀ : SeqDom)
    (h28 : 28 ≤ R₀.L)
    (β : ℝ)
    (hβ0 : 0 < β)
    (hβ1 : β < 1)
    (RW : ℕ)
    (hRW : 2 ≤ RW)
    (m₀g : ℕ)
    (e₀g : ℕ)
    (mwg : ℕ)
    (awg : ℝ)
    (cwg : ℝ)
    (Cn : ℝ)
    (Bsf : ℝ)
    (Cw : ℝ)
    (δsf : ℝ)
    (hCn : 0 < Cn)
    (hBsf : 0 < Bsf)
    (hglob : ∀ S : SeqDom, S.L = R₀.L → ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ} (hme : m' + 1 ≤ e)
      (heM : e + 1 ≤ S.mM),
      10 * S.L ^ S.mM < S.L ^ S.mT → 2 ≤ e → m₀g ≤ m' → e₀g ≤ e → mwg ≤ S.mM → 21 * R₀.L ≤ S.L ^ (e - m') →
      (∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l) →
      21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
      2 * ((5 : ℝ) ^ 4 + 3 ^ 4 + (2 * (S.L : ℝ) + 3) ^ 4) * Cw ≤ (S.L : ℝ) ^ S.mM →
      ∀ (RW : ℕ) {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)] (κ : Fin 4),
        HasFamE G sourceKind sourceKind (Qw (hM := hM) (hR := hR) (N := N) G cwg)
          (‖(((SequenceAverages.a0 S : ℝ) : ℂ))‖ * Real.sqrt N * (48 * Cn * Bsf)) 1 (δsf / 2) (GoodG hD RW G cwg awg)
          (supWalk hD RW) (fun j Φ => ((((SequenceAverages.a0 S : ℝ) : ℂ)) • piL hG S).comp (supKD hme heM hD κ false j Φ))
          (fun Φ => LinearMap.toContinuousLinearMap (DdL true Φ.U κ * (piF0 hG Set.univ * Gaop ΩD Φ.U))) ∧
        HasFamE G sourceKind sourceKind (Qw (hM := hM) (hR := hR) (N := N) G cwg) (Real.sqrt N * (2 * (48 * Cn * Bsf)))
          2 (δsf / 2) (GoodG hD RW G cwg awg) (supWalk hD RW) (fun j Φ => ((1 : ℂ) • piL hG S).comp (supKA hme heM hD j Φ))
          (fun Φ => LinearMap.toContinuousLinearMap (Qd S Φ.U * (piF0 hG Set.univ * Gaop ΩD Φ.U))) ∧
        HasFamE G sourceKind sourceKind (Qw (hM := hM) (hR := hR) (N := N) G cwg) (48 * Cn * Bsf) 2 (δsf / 2)
          (GoodG hD RW G cwg awg) (supWalk hD RW) (supKG hme heM hD)
          (fun Φ => LinearMap.toContinuousLinearMap (Gaop ΩD Φ.U)) ∧
        HasFamE G sourceKind sourceKind (Qw (hM := hM) (hR := hR) (N := N) G cwg) (Real.sqrt N * (48 * Cn * Bsf)) 2
          (δsf / 2) (GoodG hD RW G cwg awg) (supWalk hD RW) (fun j Φ => ((1 : ℂ) • piL hG S).comp (supKG hme heM hD j Φ))
          (fun Φ => LinearMap.toContinuousLinearMap (piF0 hG Set.univ * Gaop ΩD Φ.U)) ∧
        HasFamE G sourceKind sourceKind (Qw (hM := hM) (hR := hR) (N := N) G cwg)
          (‖(((SequenceAverages.a0 S : ℝ) : ℂ))‖ * Real.sqrt N * (2 * (48 * Cn * Bsf))) 1 (δsf / 2)
          (GoodG hD RW G cwg awg)
          (supWalk hD RW) (fun j Φ => ((((SequenceAverages.a0 S : ℝ) : ℂ)) • piL hG S).comp (supKD hme heM hD κ true j Φ))
          (fun Φ => LinearMap.toContinuousLinearMap (DdL true Φ.U κ * (piF0 hG Set.univ * Gaop ΩD Φ.U) * Qsd S Φ.U)))
    (m₀s : ℕ)
    (e₀s : ℕ)
    (mws : ℕ)
    (aws : ℝ)
    (cws : ℝ)
    (Bss : ℝ)
    (δss : ℝ)
    (hBss : 0 < Bss)
    (hsbi : ∀ S : SeqDom, S.L = R₀.L → ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ} (hme : m' + 1 ≤ e)
      (heM : e + 1 ≤ S.mM),
      10 * S.L ^ S.mM < S.L ^ S.mT → 2 ≤ e → m₀s ≤ m' → e₀s ≤ e → mws ≤ S.mM → 21 * R₀.L ≤ S.L ^ (e - m') →
      (∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l) →
      21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
      27 * ((20 + 2 * RW) * S.L) ≤ S.R →
      ∀ {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)],
      (∃ b : SbiIdx hD (supWalk hD RW) (supWalk hD RW) (cubeWalk hD RW 0 (Nat.zero_le _)) (cubeWalk hD RW 2 hRW)
          (cubeWalk hD RW 2 hRW) (cubeWalk hD RW 0 (Nat.zero_le _)) (cubeWalk hD RW 0 (Nat.zero_le _)) → ℝ,
        IsWalkFamily G pointDataKind pointDataKind (Qw (hM := hM) (hR := hR) (N := N) G cws) (2 * Bss) (-4)
          (δss / 2 ^ 8) (sbiWalk hD (cubeWalk hD RW 0 (Nat.zero_le _)) (cubeWalk hD RW 0 (Nat.zero_le _))) b
          (sbiOp hG hme heM hD (supKA hme heM hD) (supKG hme heM hD)) ∧
        ∀ Φ, Admissible hD RW (Qw (hM := hM) (hR := hR) (N := N) G cws) Set.univ Φ ∧
          WalkConfig G S ΩD aws Φ.U → IsWalkExpansion (sbiOp hG hme heM hD (ωA := supWalk hD RW)
            (ωG := supWalk hD RW) (ωQ := cubeWalk hD RW 0 (Nat.zero_le _)) (ωZ1 := cubeWalk hD RW 2 hRW)
            (ωZ2 := cubeWalk hD RW 2 hRW) (ωE := cubeWalk hD RW 0 (Nat.zero_le _))
            (ωI := cubeWalk hD RW 0 (Nat.zero_le _)) (supKA hme heM hD) (supKG hme heM hD)) Φ
            (LinearMap.toContinuousLinearMap (blockSiteInverse hG S (S.ef ⁻¹' ΩD)
              Φ.U))) ∧
      ∀ Φ, Admissible hD RW (Qw (hM := hM) (hR := hR) (N := N) G cws) Set.univ Φ ∧
          WalkConfig G S ΩD aws Φ.U →
        IsUnit (ckern (piB S hG (S.ef ⁻¹' ΩD))
          (Mop (Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) Φ.U 1
              (S.ef ⁻¹' ΩD))
            (Qpseq S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) Φ.U)
            (QpseqStar S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) Φ.U))))
    (m0c : ℕ)
    (mwc : ℕ)
    (awc : ℝ)
    (hgoodS : ∀ (S : SeqDom), S.L = R₀.L → hS S = (hS R₀) → ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ}
      (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM), mwc ≤ S.mM → 10 * S.L ^ S.mM < S.L ^ S.mT → 2 ≤ e →
      m0c ≤ m' → 21 * R₀.L ≤ S.L ^ (e - m') →
      21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
      (∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l) →
      ∀ {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)]
      (U : Config N (SequenceAverages.N0 S)), WalkConfig G S ΩD awc U →
      (∀ μ x, U μ x ∈ G.complexified) ∧
      (∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y, Wf S U y x ∈ G.complexified) ∧
      (∀ (q : Cube S hM hR) (hq : (toDomainsDirichlet S hM hR hD).InD q),
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      ∀ y ∈ detB T.toDomSeq, ∀ x ∈ Blk T.toDomSeq ((T.toDomSeq).sc y) y, Wf T U y x ∈ G.complexified) ∧
      IsUnit (CompressedInverse.ckern (piD (S.ef ⁻¹' ΩD)) (DeltaS S.toDomSeq U (Wf S U))))
    (m₀u : ℕ)
    (cu : ℝ)
    (hunits : ∀ S : SeqDom, S.L = R₀.L → hS S = (hS R₀) → (∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l) →
      ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM),
      2 ≤ e → m₀u ≤ m' → 21 * R₀.L ≤ S.L ^ (e - m') →
      ∀ {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)] (RW : ℕ) {cw : ℝ}, cw ≤ cu →
      ∀ Φ : Quad S N, Admissible hD RW (Qw (hM := hM) (hR := hR) (N := N) G cw) Set.univ Φ →
      ∀ (q : Cube S hM hR) (hq : (toDomainsDirichlet S hM hR hD).InD q),
      IsUnit (CompressedInverse.ckern (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
      (DeltaS (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq Φ.U
      (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) Φ.U))) ∧
      IsUnit (ckern (piB (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) hG
      (scalarCubeDir (S := S) hM hR hme heM hD q))
      (Mop (Gp (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) hG (fun _ => True)
      (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) Φ.U 1 (scalarCubeDir (S := S) hM hR hme heM hD q))
      (Qpseq (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) (fun _ => True)
      (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) Φ.U)
      (QpseqStar (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) (fun _ => True)
      (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) Φ.U))) ∧
      IsUnit (ckern (piF1 hG (scalarCubeDir hM hR hme heM hD q)) (vectorCubeOp hM hR hme heM hD hG Φ.U q)))
    (m₀A : Fin 4 → ℕ)
    (cA : Fin 4 → ℝ)
    (nA : Fin 4 → ℝ)
    (hnA : ∀ κ, 0 ≤ nA κ)
    (hA : ∀ κ : Fin 4, ∀ S : SeqDom, S.L = R₀.L → hS S = (hS R₀) → 3 ≤ S.mM →
      21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
      (∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l) →
      ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM),
      2 ≤ e → (m₀A κ) ≤ m' → 21 * S.L ≤ S.L ^ (e - m') →
      ∀ {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)] (RW : ℕ) (hRW : 2 ≤ RW),
      ∀ {cw δ : ℝ}, cw ≤ (cA κ) → δ ≤ 7 / 8 * dsf0 R₀ →
      ∃ b : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q} → ℝ,
      IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind (Qw (hM := hM) (hR := hR) (N := N) G cw)
      (SequenceAverages.a0 S * (nA κ)) 1 δ (cubeWalk hD RW 2 hRW) b
      (fun q Φ => oneCubeT (hD := hD) (fun q hq U => gwA hme heM hD hG κ U hq) q.1 Φ))
    (m₀B : Fin 4 → ℕ)
    (cB : Fin 4 → ℝ)
    (nB : Fin 4 → ℝ)
    (hnB : ∀ κ, 0 ≤ nB κ)
    (hB : ∀ κ : Fin 4, ∀ S : SeqDom, S.L = R₀.L → hS S = (hS R₀) → 3 ≤ S.mM →
      21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
      (∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l) →
      ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM),
      2 ≤ e → (m₀B κ) ≤ m' → 21 * S.L ≤ S.L ^ (e - m') →
      ∀ {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)] (RW : ℕ) (hRW : 2 ≤ RW),
      ∀ {cw δ : ℝ}, cw ≤ (cB κ) → δ ≤ thetaC R₀ N / 2 →
      (S.toContSeq).r1 (1 / 2) (thetaC R₀ N / 2) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
      4 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) ≤ 1 / 2 * thetaC R₀ N / 2 →
      ∃ b : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q} → ℝ,
      IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind (Qw (hM := hM) (hR := hR) (N := N) G cw)
      (SequenceAverages.a0 S * (nB κ)) (-3) δ (cubeWalk hD RW 2 hRW) b
      (fun q Φ => oneCubeT (hD := hD) (fun q hq U => gwB hme heM hD hG κ U hq) q.1 Φ))
    (m₀ZP : ℕ)
    (cZP : ℝ)
    (nZP : ℝ)
    (hnZP : 0 ≤ nZP)
    (hZP : ∀ S : SeqDom, S.L = R₀.L → hS S = (hS R₀) → 3 ≤ S.mM →
      21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
      (∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l) →
      ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM),
      2 ≤ e → m₀ZP ≤ m' → 21 * S.L ≤ S.L ^ (e - m') →
      ∀ {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)] (RW : ℕ) (hRW : 2 ≤ RW),
      ∀ {cw δ : ℝ}, cw ≤ cZP → δ ≤ 7 / 8 * dsf0 R₀ / 2 →
      ∃ b : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q} → ℝ,
      IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind (Qw (hM := hM) (hR := hR) (N := N) G cw)
      (nZP / (S.L : ℝ) ^ S.mM) 0 δ (cubeWalk hD RW 2 hRW) b
      (fun q Φ => oneCubeT (hD := hD) (fun q hq U => gwZP hme heM hD hq U) q.1 Φ))
    (m₀Q : ℕ)
    (cQ : ℝ)
    (nQ : ℝ)
    (hnQ : 0 ≤ nQ)
    (hQ : ∀ S : SeqDom, S.L = R₀.L → hS S = (hS R₀) → 3 ≤ S.mM →
      21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
      (∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l) →
      ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM),
      2 ≤ e → m₀Q ≤ m' → 21 * S.L ≤ S.L ^ (e - m') →
      ∀ {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)] (RW : ℕ) (hRW : 2 ≤ RW),
      ∀ {cw δ : ℝ}, cw ≤ cQ → δ ≤ thetaC R₀ N →
      ∃ b : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q} → ℝ,
      IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind (Qw (hM := hM) (hR := hR) (N := N) G cw)
      (nQ) (-4) δ (cubeWalk hD RW 0 (Nat.zero_le RW)) b
      (fun q Φ => oneCubeT (hD := hD) (fun q _ U => gwQ1E hme heM hD hG U q) q.1 Φ))
    (m₀ZR : ℕ)
    (cZR : ℝ)
    (nZR : ℝ)
    (hnZR : 0 ≤ nZR)
    (hZR : ∀ S : SeqDom, S.L = R₀.L → hS S = (hS R₀) → 3 ≤ S.mM →
      21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
      (∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l) →
      ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM),
      2 ≤ e → m₀ZR ≤ m' → 21 * S.L ≤ S.L ^ (e - m') →
      ∀ {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)] (RW : ℕ) (hRW : 2 ≤ RW),
      ∀ {cw δ : ℝ}, cw ≤ cZR → δ ≤ thetaC R₀ N / 2 / 2 →
      (R₀.toContSeq).r1 1 (dirichletBlockRate R₀ N) ≤ ((S.L ^ e : ℕ) : ℝ) →
      ∃ b : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q} → ℝ,
      IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind (Qw (hM := hM) (hR := hR) (N := N) G cw)
      (nZR / (S.L : ℝ) ^ S.mM) (-4) δ (cubeWalk hD RW 2 hRW) b
      (fun q Φ => oneCubeT (hD := hD) (fun q hq U => gwZR hme heM hD hG hq U) q.1 Φ))
    (m₀ZR2 : ℕ)
    (cZR2 : ℝ)
    (nZR2 : ℝ)
    (hnZR2 : 0 ≤ nZR2)
    (hZR2 : ∀ S : SeqDom, S.L = R₀.L → hS S = (hS R₀) → 3 ≤ S.mM →
      21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
      (∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l) →
      ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM),
      2 ≤ e → m₀ZR2 ≤ m' → 21 * S.L ≤ S.L ^ (e - m') →
      ∀ {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)] (RW : ℕ) (hRW : 2 ≤ RW),
      ∀ {cw δ : ℝ}, cw ≤ cZR2 → δ ≤ thetaC R₀ N / 2 / 2 →
      (R₀.toContSeq).r1 1 (dirichletBlockRate R₀ N) ≤ ((S.L ^ e : ℕ) : ℝ) →
      ∃ b : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q} → ℝ,
      IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind (Qw (hM := hM) (hR := hR) (N := N) G cw)
      (nZR2 / (S.L : ℝ) ^ S.mM) (-2) δ (cubeWalk hD RW 2 hRW) b
      (fun q Φ => oneCubeT (hD := hD) (fun q hq U => gwZR2 hme heM hD hG hq U) q.1 Φ))
    (m₀Rho : ℕ)
    (cRho : ℝ)
    (nRho : ℝ)
    (hnRho : 0 ≤ nRho)
    (hRho : ∀ S : SeqDom, S.L = R₀.L → hS S = (hS R₀) → 3 ≤ S.mM →
      21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
      (∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l) →
      ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM),
      2 ≤ e → m₀Rho ≤ m' → 21 * S.L ≤ S.L ^ (e - m') →
      ∀ {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)] (RW : ℕ) (hRW : 2 ≤ RW),
      ∀ {cw δ : ℝ}, cw ≤ cRho → δ ≤ thetaC R₀ N / 4 →
      (R₀.toContSeq).r1 1 (dirichletBlockRate R₀ N) ≤ ((S.L ^ e : ℕ) : ℝ) →
      4 * (Real.log S.L / ((S.L ^ e : ℕ) : ℝ)) ≤ thetaC R₀ N / 8 →
      ∃ b : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q} → ℝ,
      IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind (Qw (hM := hM) (hR := hR) (N := N) G cw)
      (nRho / (S.L : ℝ) ^ S.mM) 0 δ (cubeWalk hD RW 0 (Nat.zero_le RW)) b
      (fun q Φ => (PB S N).comp (oneCubeT (hD := hD) (fun q _ U => gwRho1 hG hM hR hme heM hD U q) q.1 Φ)))
    (m₀ZU : ℕ)
    (cZU : ℝ)
    (nZU : ℝ)
    (hnZU : 0 ≤ nZU)
    (hZU : ∀ S : SeqDom, S.L = R₀.L → hS S = (hS R₀) → 3 ≤ S.mM → 12 * S.L ^ 2 ≤ S.L ^ S.mM →
      21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
      (∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l) →
      ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM),
      2 ≤ e → m₀ZU ≤ m' → 21 * S.L ≤ S.L ^ (e - m') →
      ∀ {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)] (RW : ℕ) (hRW : 2 ≤ RW),
      ∀ {cw δ : ℝ}, cw ≤ cZU → δ ≤ thZU N R₀ / 2 / 2 →
      (S.toContSeq).r1 (1 / 2) (thZU N R₀) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
      ∃ b : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q} → ℝ,
      IsWalkFamily G (sourceKind1 (N := N) (S := S)) sourceKind (Qw (hM := hM) (hR := hR) (N := N) G cw)
      (nZU / (S.L : ℝ) ^ S.mM) 1 δ (cubeWalk hD RW 2 hRW) b
      (fun q Φ => oneCubeG hD (fun q hq U => gwZU hme heM hD hG hq U) q.1 Φ))
    (m₀T : Fin 4 → ℕ)
    (cT : Fin 4 → ℝ)
    (nT : Fin 4 → ℝ)
    (hT : ∀ κ : Fin 4, ∀ S : SeqDom, S.L = R₀.L → hS S = (hS R₀) → 3 ≤ S.mM → 12 * S.L ^ 2 ≤ S.L ^ S.mM →
      21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
      (∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l) →
      ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM),
      2 ≤ e → (m₀T κ) ≤ m' → 21 * S.L ≤ S.L ^ (e - m') →
      ∀ {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)] (RW : ℕ) (hRW : 2 ≤ RW),
      ∀ {cw δ : ℝ}, cw ≤ (cT κ) → δ ≤ rhoT N R₀ / 2 / 2 / 2 / 2 / 2 →
      (S.toContSeq).r1 (1 / 2) (rhoT N R₀ / 16) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
      (R₀.toContSeq).r1 1 (rhoT N R₀ / 16) ≤ ((S.L ^ e : ℕ) : ℝ) →
      32 * (Real.log S.L / ((S.L ^ e : ℕ) : ℝ)) ≤ rhoT N R₀ →
      ∃ b : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q} → ℝ,
      IsWalkFamily G (sourceKind1 (N := N) (S := S)) sourceKind (Qw (hM := hM) (hR := hR) (N := N) G cw)
      (SequenceAverages.a0 S * ((nT κ) / (S.L : ℝ) ^ S.mM)) 0 δ (cubeWalk hD RW 2 hRW) b
      (fun q Φ => oneCubeG hD (fun q hq U => gwT5 hme heM hD hG κ U hq) q.1 Φ))
    (m₀GG : ℕ)
    (cGG : ℝ)
    (nGG : ℝ)
    (hnGG : 0 ≤ nGG)
    (hGG : ∀ S : SeqDom, S.L = R₀.L → hS S = (hS R₀) → 3 ≤ S.mM → 12 * S.L ^ 2 ≤ S.L ^ S.mM →
      21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
      (∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l) →
      ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM),
      2 ≤ e → m₀GG ≤ m' → 21 * S.L ≤ S.L ^ (e - m') →
      ∀ {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)] (RW : ℕ) (hRW : 2 ≤ RW),
      ∀ {cw δ : ℝ}, cw ≤ cGG → δ ≤ 7 / 8 * dsf1 R₀ N →
      ∃ b : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q} → ℝ,
      IsWalkFamily G (sourceKind1 (N := N) (S := S)) sourceKind (Qw (hM := hM) (hR := hR) (N := N) G cw)
      (nGG) 1 δ (cubeWalk hD RW 0 (Nat.zero_le RW)) b
      (fun q Φ => oneCubeG hD (fun q _ U => gwG hG hM hR hme heM hD U q) q.1 Φ))
    (m₀K : ℕ)
    (cK : ℝ)
    (nK : ℝ)
    (hK : ∀ S : SeqDom, S.L = R₀.L → hS S = (hS R₀) → 3 ≤ S.mM → 12 * S.L ^ 2 ≤ S.L ^ S.mM →
      21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
      (∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l) →
      ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM),
      2 ≤ e → m₀K ≤ m' → 21 * S.L ≤ S.L ^ (e - m') →
      ∀ {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)] (RW : ℕ) (hRW : 2 ≤ RW),
      ∀ {cw δ : ℝ}, cw ≤ cK → δ ≤ 7 / 8 * dsf1 R₀ N →
      ∃ b : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q} → ℝ,
      IsWalkFamily G (sourceKind1 (N := N) (S := S)) sourceKind1 (Qw (hM := hM) (hR := hR) (N := N) G cw)
      (nK / (S.L : ℝ) ^ S.mM) 0 δ (cubeWalk hD RW 0 (Nat.zero_le RW)) b
      (fun q Φ => oneCubeG hD (fun q _ U => gwKc hme heM hD hG U q) q.1 Φ))
    (m₀Cf : ℕ)
    (cCf : ℝ)
    (nCf : ℝ)
    (hCf : ∀ S : SeqDom, S.L = R₀.L → hS S = (hS R₀) → 3 ≤ S.mM → 12 * S.L ^ 2 ≤ S.L ^ S.mM →
      21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
      (∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l) →
      ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM),
      2 ≤ e → m₀Cf ≤ m' → 21 * S.L ≤ S.L ^ (e - m') →
      ∀ {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)] (RW : ℕ) (hRW : 2 ≤ RW),
      ∀ {cw δ : ℝ}, cw ≤ cCf → δ ≤ gwCrate R₀ N / 4 / 4 →
      (R₀.toContSeq).r1 1 (gwCrate R₀ N / 64) ≤ ((S.L ^ e : ℕ) : ℝ) →
      ∃ b : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q} → ℝ,
      IsWalkFamily G (sourceKind1 (N := N) (S := S)) sourceKind1 (Qw (hM := hM) (hR := hR) (N := N) G cw)
      (nCf / (S.L : ℝ) ^ S.mM) 0 δ (cubeWalk hD RW 2 hRW) b
      (fun q Φ => oneCubeG hD (fun q _ U => gwC hG hM hR hme heM hD U q) q.1 Φ))
    (m₀F : ℕ)
    (cF : ℝ)
    (nF : ℝ)
    (hF : ∀ S : SeqDom, S.L = R₀.L → hS S = (hS R₀) → 3 ≤ S.mM → 12 * S.L ^ 2 ≤ S.L ^ S.mM →
      21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
      (∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l) →
      ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM),
      2 ≤ e → m₀F ≤ m' → 21 * S.L ≤ S.L ^ (e - m') →
      ∀ {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)] (RW : ℕ) (hRW : 2 ≤ RW),
      ∀ {cw δ : ℝ}, cw ≤ cF → δ ≤ 7 / 8 * dsf1 R₀ N / 2 →
      10 * S.L ^ S.mM < S.L ^ S.mT → S.toContSeq.r1 (3 / 8) (dsf0 R₀) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
      ∃ b : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q} → ℝ,
      (∀ q, ((cubeWalk hD RW 0 (Nat.zero_le RW)) q).first.2 = 0) ∧ (∀ q, ((cubeWalk hD RW 0 (Nat.zero_le RW)) q).first.1 = q.1) ∧
      IsWalkFamily G (sourceKind1 (N := N) (S := S)) (fieldKind1 β) (Qw (hM := hM) (hR := hR) (N := N) G cw)
      (nF) 1 δ (cubeWalk hD RW 0 (Nat.zero_le RW)) b
      (fun q Φ => oneCubeG hD (fun q _ U => gwF hM hR hme heM hD hG U q) q.1 Φ) ∧
      ∀ Φ, Admissible hD RW (Qw (hM := hM) (hR := hR) (N := N) G cw) Set.univ Φ →
      IsWalkExpansion (fun (q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q}) Φ =>
      oneCubeG hD (fun q _ U => gwF hM hR hme heM hD hG U q) q.1 Φ) Φ
      (LinearMap.toContinuousLinearMap (WalkIdentities.G0 (fun q => HL (hWDir S hM hR hD q))
      (vectorCubeGreen hM hR hme heM hD hG Φ.U))))
    (δ : ℝ)
    (hδ : 0 < δ)
    (hδ_g : δ ≤ δsf / 2)
    (hδ_s : δ ≤ δss / 2 ^ 8)
    (hδ_d0 : δ ≤ 7 / 8 * dsf0 R₀ / 2)
    (hδ_th : δ ≤ thetaC R₀ N / 4)
    (hδ_d1 : δ ≤ 7 / 8 * dsf1 R₀ N / 2)
    (hδ_cr : δ ≤ gwCrate R₀ N / 4 / 4)
    (hδ_zu : δ ≤ thZU N R₀ / 2 / 2)
    (hδ_rt : δ ≤ rhoT N R₀ / 2 / 2 / 2 / 2 / 2)
    (cAm : ℝ)
    (cBm : ℝ)
    (cTm : ℝ)
    (hcAk : ∀ κ, cAm ≤ cA κ)
    (hcBk : ∀ κ, cBm ≤ cB κ)
    (hcTk : ∀ κ, cTm ≤ cT κ)
    (cw : ℝ)
    (hcw_cwg : cw ≤ cwg)
    (hcw_cws : cw ≤ cws)
    (hcw_cu : cw ≤ cu)
    (hcw_cAm : cw ≤ cAm)
    (hcw_cBm : cw ≤ cBm)
    (hcw_cZP : cw ≤ cZP)
    (hcw_cQ : cw ≤ cQ)
    (hcw_cZR : cw ≤ cZR)
    (hcw_cZR2 : cw ≤ cZR2)
    (hcw_cRho : cw ≤ cRho)
    (hcw_cZU : cw ≤ cZU)
    (hcw_cTm : cw ≤ cTm)
    (hcw_cGG : cw ≤ cGG)
    (hcw_cK : cw ≤ cK)
    (hcw_cCf : cw ≤ cCf)
    (hcw_cF : cw ≤ cF)
    (Kθ : ℝ)
    (hKθ : Kθ = gwKθ R₀ N RW δ nK nCf (fun _ => Real.sqrt N * (48 * Cn * Bsf)) nZP (2 * Bss)
      (Real.sqrt N * (2 * (48 * Cn * Bsf))) nGG nA nRho (48 * Cn * Bsf) nZR nZR2 (Real.sqrt N * (48 * Cn * Bsf)) nQ
      nB nZU (fun _ => Real.sqrt N * (2 * (48 * Cn * Bsf))) 1 nT)
    (nX0 : ℕ)
    (hnX0 : 2 * ((5 : ℝ) ^ 4 + 3 ^ 4 + (2 * (R₀.L : ℝ) + 3) ^ 4) * Cw < (R₀.L : ℝ) ^ nX0)
    (nX1 : ℕ)
    (hnX1 : (R₀.toContSeq).r1 (3 / 8) (dsf0 R₀) < (R₀.L : ℝ) ^ nX1)
    (nX2 : ℕ)
    (hnX2 : (R₀.toContSeq).r1 (1 / 2) (thetaC R₀ N / 2) < (R₀.L : ℝ) ^ nX2)
    (nX3 : ℕ)
    (hnX3 : (R₀.toContSeq).r1 (1 / 2) (thZU N R₀) < (R₀.L : ℝ) ^ nX3)
    (nX4 : ℕ)
    (hnX4 : (R₀.toContSeq).r1 (1 / 2) (rhoT N R₀ / 16) < (R₀.L : ℝ) ^ nX4)
    (nX5 : ℕ)
    (hnX5 : (R₀.toContSeq).r1 (1 / 4) δ < (R₀.L : ℝ) ^ nX5)
    (nX6 : ℕ)
    (hnX6 : (R₀.toContSeq).r1 (1 / 4) (δ / 2) < (R₀.L : ℝ) ^ nX6)
    (nX7 : ℕ)
    (hnX7 : (R₀.toContSeq).r1 (1 / 4) (δ / 4) < (R₀.L : ℝ) ^ nX7)
    (nX8 : ℕ)
    (hnX8 : (R₀.toContSeq).r1 (1 / 4) (δ / 4 / 2 / 2) < (R₀.L : ℝ) ^ nX8)
    (nX9 : ℕ)
    (hnX9 : (R₀.toContSeq).r1 (1 / 2) (δ / 4 / 2 / 2) < (R₀.L : ℝ) ^ nX9)
    (nX10 : ℕ)
    (hnX10 : 4 * 8 * Real.log R₀.L / (δ / 4) < (R₀.L : ℝ) ^ nX10)
    (nX11 : ℕ)
    (hnX11 : 4 * Real.log R₀.L / (1 / 2 * thetaC R₀ N / 2) < (R₀.L : ℝ) ^ nX11)
    (nX12 : ℕ)
    (hnX12 : 2 * ((R₀.toContSeq).c1 (1 / 2) (δ / 4 / 2 / 2) * countN2 R₀.L RW) * Kθ < (R₀.L : ℝ) ^ nX12)
    (nX13 : ℕ)
    (hnX13 : 2 * ((R₀.toContSeq).c1 (1 / 4) (δ / 4 / 2 / 2) * countN2 R₀.L RW) * Kθ < (R₀.L : ℝ) ^ nX13)
    (ne0 : ℕ)
    (hne0 : (R₀.toContSeq).r1 1 (gwCrate R₀ N / 64) < (R₀.L : ℝ) ^ ne0)
    (ne1 : ℕ)
    (hne1 : (R₀.toContSeq).r1 1 (dirichletBlockRate R₀ N) < (R₀.L : ℝ) ^ ne1)
    (ne2 : ℕ)
    (hne2 : 4 * Real.log R₀.L / (thetaC R₀ N / 8) < (R₀.L : ℝ) ^ ne2)
    (ne3 : ℕ)
    (hne3 : (R₀.toContSeq).r1 1 (rhoT N R₀ / 16) < (R₀.L : ℝ) ^ ne3)
    (ne4 : ℕ)
    (hne4 : 32 * Real.log R₀.L / rhoT N R₀ < (R₀.L : ℝ) ^ ne4)
    (S : SeqDom)
    (hSL : S.L = R₀.L)
    (hM : 12 ≤ S.L ^ S.mM)
    (hR : 12 * S.L ≤ S.R)
    (e : ℕ)
    (m' : ℕ)
    (hme : m' + 1 ≤ e)
    (heM : e + 1 ≤ S.mM)
    (hT10 : 10 * S.L ^ S.mM < S.L ^ S.mT)
    (he : 2 ≤ e)
    (hm : m₀g + m₀s + m0c + m₀u + ∑ κ, m₀A κ + ∑ κ, m₀B κ + m₀ZP + m₀Q + m₀ZR + m₀ZR2 + m₀Rho + m₀ZU + ∑ κ, m₀T κ +
      m₀GG + m₀K + m₀Cf + m₀F ≤ m')
    (he₀ : e₀g + e₀s + (ne0 + ne1 + ne2 + ne3 + ne4) ≤ e)
    (hmw : mwg + mws + mwc + (nX0 + nX1 + nX2 + nX3 + nX4 + nX5 + nX6 + nX7 + nX8 + nX9 + nX10 + nX11 + nX12 + nX13) + 3 ≤ S.mM)
    (hRe : 21 * R₀.L ≤ S.L ^ (e - m'))
    (hnn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l)
    (hRM : 21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R)
    {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)] :
  let 𝔔 := Qw (hM := hM) (hR := hR) (N := N) G cw
  let D := S.ef ⁻¹' ΩD
  let Gv := fun U : Config N (SequenceAverages.N0 S) => LinearMap.toContinuousLinearMap
    (SFBounds.GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U 1 D (PairConcrete.aC_ne S))
  let good := fun Φ : Quad S N => Admissible hD RW 𝔔 Set.univ Φ ∧ WalkConfig G S ΩD (min awg (min aws awc)) Φ.U
  ∃ b : gwsIdx hD RW hRW → ℝ,
    (∀ ι, (gwsW hD RW hRW ι).first.2 = 0) ∧ LieValued G (gwsK hme heM hD G hG RW hRW) ∧
    (∀ i Φ f μ x, x ∉ enl (gwsW hD RW hRW i).first.1 0 → (gwsK hme heM hD G hG RW hRW) i Φ f μ x = 0) ∧
    IsWalkFamily G sourceKind1 (fieldKind1 β) 𝔔 (2 * (max nF 0 + 1)) 1 ((128 * δ) / 2 ^ 12) (gwsW hD RW hRW) b (gwsK hme heM hD G hG RW hRW) ∧
    ∀ Φ, good Φ → IsWalkExpansion (gwsK hme heM hD G hG RW hRW) Φ (Gv Φ.U) := by
  intro 𝔔 Dset Gv good
  have hL1 : (1 : ℝ) < R₀.L := by exact_mod_cast (by omega : 1 < R₀.L)
  -- facts on the sequence
  have hSh : hS S = hS R₀ := by unfold SequenceAverages.hS; rw [hSL]
  have h28' : 28 ≤ S.L := hSL ▸ h28
  have h21 : 21 * S.L ≤ S.L ^ (e - m') := by rw [hSL] at hRe ⊢; exact hRe
  have hM3 : 3 ≤ S.mM := by omega
  have hM2 : 2 ≤ S.mM := by omega
  have hL4 : 4 ≤ S.L := by omega
  have hL2 : 12 * S.L ^ 2 ≤ S.L ^ S.mM :=
    calc 12 * S.L ^ 2 ≤ S.L * S.L ^ 2 := Nat.mul_le_mul_right _ (by omega)
      _ = S.L ^ 3 := by ring
      _ ≤ S.L ^ S.mM := Nat.pow_le_pow_right S.Lpos hM3
  have hL1S : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hLpS : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have hXpos : (0 : ℝ) < (S.L : ℝ) ^ S.mM := pow_pos hLpS _
  have hLEpos : (0 : ℝ) < ((S.L ^ e : ℕ) : ℝ) := by exact_mod_cast pow_pos S.Lpos e
  have hXRM : (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) :=
    le_trans (le_mul_of_one_le_left hXpos.le (by linarith only [hL1S])) hRM
  have hX1 : (1 : ℝ) ≤ (S.L : ℝ) ^ S.mM := one_le_pow₀ hL1S
  have hRMpos : (0 : ℝ) < ((S.R * S.L ^ S.mM : ℕ) : ℝ) := hXpos.trans_le hXRM
  have hRMS : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) :=
    le_trans (le_trans (by linarith only [hL1S]) (le_mul_of_one_le_right (by positivity) hX1)) hRM
  have hx0 : 2 * ((5 : ℝ) ^ 4 + 3 ^ 4 + (2 * (R₀.L : ℝ) + 3) ^ 4) * Cw ≤ (S.L : ℝ) ^ S.mM := (hnX0).le.trans (by rw [← hSL]; exact pow_le_pow_right₀ hL1S (by omega))
  have hx1 : (R₀.toContSeq).r1 (3 / 8) (dsf0 R₀) ≤ (S.L : ℝ) ^ S.mM := (hnX1).le.trans (by rw [← hSL]; exact pow_le_pow_right₀ hL1S (by omega))
  have hx2 : (R₀.toContSeq).r1 (1 / 2) (thetaC R₀ N / 2) ≤ (S.L : ℝ) ^ S.mM := (hnX2).le.trans (by rw [← hSL]; exact pow_le_pow_right₀ hL1S (by omega))
  have hx3 : (R₀.toContSeq).r1 (1 / 2) (thZU N R₀) ≤ (S.L : ℝ) ^ S.mM := (hnX3).le.trans (by rw [← hSL]; exact pow_le_pow_right₀ hL1S (by omega))
  have hx4 : (R₀.toContSeq).r1 (1 / 2) (rhoT N R₀ / 16) ≤ (S.L : ℝ) ^ S.mM := (hnX4).le.trans (by rw [← hSL]; exact pow_le_pow_right₀ hL1S (by omega))
  have hx5 : (R₀.toContSeq).r1 (1 / 4) δ ≤ (S.L : ℝ) ^ S.mM := (hnX5).le.trans (by rw [← hSL]; exact pow_le_pow_right₀ hL1S (by omega))
  have hx6 : (R₀.toContSeq).r1 (1 / 4) (δ / 2) ≤ (S.L : ℝ) ^ S.mM := (hnX6).le.trans (by rw [← hSL]; exact pow_le_pow_right₀ hL1S (by omega))
  have hx7 : (R₀.toContSeq).r1 (1 / 4) (δ / 4) ≤ (S.L : ℝ) ^ S.mM := (hnX7).le.trans (by rw [← hSL]; exact pow_le_pow_right₀ hL1S (by omega))
  have hx8 : (R₀.toContSeq).r1 (1 / 4) (δ / 4 / 2 / 2) ≤ (S.L : ℝ) ^ S.mM := (hnX8).le.trans (by rw [← hSL]; exact pow_le_pow_right₀ hL1S (by omega))
  have hx9 : (R₀.toContSeq).r1 (1 / 2) (δ / 4 / 2 / 2) ≤ (S.L : ℝ) ^ S.mM := (hnX9).le.trans (by rw [← hSL]; exact pow_le_pow_right₀ hL1S (by omega))
  have hx10 : 4 * 8 * Real.log R₀.L / (δ / 4) ≤ (S.L : ℝ) ^ S.mM := (hnX10).le.trans (by rw [← hSL]; exact pow_le_pow_right₀ hL1S (by omega))
  have hx11 : 4 * Real.log R₀.L / (1 / 2 * thetaC R₀ N / 2) ≤ (S.L : ℝ) ^ S.mM := (hnX11).le.trans (by rw [← hSL]; exact pow_le_pow_right₀ hL1S (by omega))
  have hx12 : 2 * ((R₀.toContSeq).c1 (1 / 2) (δ / 4 / 2 / 2) * countN2 R₀.L RW) * Kθ ≤ (S.L : ℝ) ^ S.mM := (hnX12).le.trans (by rw [← hSL]; exact pow_le_pow_right₀ hL1S (by omega))
  have hx13 : 2 * ((R₀.toContSeq).c1 (1 / 4) (δ / 4 / 2 / 2) * countN2 R₀.L RW) * Kθ ≤ (S.L : ℝ) ^ S.mM := (hnX13).le.trans (by rw [← hSL]; exact pow_le_pow_right₀ hL1S (by omega))
  have he0 : (R₀.toContSeq).r1 1 (gwCrate R₀ N / 64) ≤ ((S.L ^ e : ℕ) : ℝ) := (hne0).le.trans (by push_cast; rw [← hSL]; exact pow_le_pow_right₀ hL1S (by omega))
  have he1 : (R₀.toContSeq).r1 1 (dirichletBlockRate R₀ N) ≤ ((S.L ^ e : ℕ) : ℝ) := (hne1).le.trans (by push_cast; rw [← hSL]; exact pow_le_pow_right₀ hL1S (by omega))
  have he2 : 4 * Real.log R₀.L / (thetaC R₀ N / 8) ≤ ((S.L ^ e : ℕ) : ℝ) := (hne2).le.trans (by push_cast; rw [← hSL]; exact pow_le_pow_right₀ hL1S (by omega))
  have he3 : (R₀.toContSeq).r1 1 (rhoT N R₀ / 16) ≤ ((S.L ^ e : ℕ) : ℝ) := (hne3).le.trans (by push_cast; rw [← hSL]; exact pow_le_pow_right₀ hL1S (by omega))
  have he4 : 32 * Real.log R₀.L / rhoT N R₀ ≤ ((S.L ^ e : ℕ) : ℝ) := (hne4).le.trans (by push_cast; rw [← hSL]; exact pow_le_pow_right₀ hL1S (by omega))
  have hlogS : 0 ≤ Real.log S.L := Real.log_nonneg hL1S
  have hLeq : Real.log S.L = Real.log R₀.L := by rw [hSL]
  -- the thresholds of the inputs
  have hsA : ∑ κ, m₀A κ ≤ m' := by omega
  have hsB : ∑ κ, m₀B κ ≤ m' := by omega
  have hsT : ∑ κ, m₀T κ ≤ m' := by omega
  have hmA : ∀ κ, m₀A κ ≤ m' := fun κ =>
    (Finset.single_le_sum (fun i _ => Nat.zero_le (m₀A i)) (Finset.mem_univ κ)).trans hsA
  have hmB : ∀ κ, m₀B κ ≤ m' := fun κ =>
    (Finset.single_le_sum (fun i _ => Nat.zero_le (m₀B i)) (Finset.mem_univ κ)).trans hsB
  have hmT : ∀ κ, m₀T κ ≤ m' := fun κ =>
    (Finset.single_le_sum (fun i _ => Nat.zero_le (m₀T i)) (Finset.mem_univ κ)).trans hsT
  have haw_g : min awg (min aws awc) ≤ awg := min_le_left _ _
  have haw_s : min awg (min aws awc) ≤ aws := (min_le_right _ _).trans (min_le_left _ _)
  have haw_c : min awg (min aws awc) ≤ awc := (min_le_right _ _).trans (min_le_right _ _)
  have hd0 := dsf0_pos R₀
  have hd1 := dsf1_pos R₀ N
  have hthC := thetaC_pos R₀ N
  -- the facts at the good quadruples
  have hgc : ∀ Φ : Quad S N, good Φ → _ := fun Φ hΦ =>
    hgoodS S hSL hSh hM hR hme heM (by omega) hT10 he (by omega) hRe hRM hnn hD Φ.U (walkConfig_mono haw_c hΦ.2)
  have hsbiS := hsbi S hSL hM hR hme heM hT10 he (by omega) (by omega) (by omega) hRe hnn hRM hsep hD
  have hun : ∀ Φ : Quad S N, good Φ → ∀ (q : Cube S hM hR) (hq : (toDomainsDirichlet S hM hR hD).InD q), _ :=
    fun Φ hΦ q hq => hunits S hSL hSh hnn hM hR hme heM he (by omega) hRe hD RW hcw_cu Φ hΦ.1 q hq
  have hgoodG : ∀ Φ : Quad S N, good Φ → GoodG hD RW G cwg awg Φ := fun Φ hΦ =>
    ⟨admissible_Qw_mono hcw_cwg hΦ.1, walkConfig_mono haw_g hΦ.2, (hgc Φ hΦ).1, (hgc Φ hΦ).2.1⟩
  have hglobS := hglob S hSL hM hR hme heM hT10 he (by omega) (by omega) (by omega) hRe hnn hRM
    (by have h := hx0; rw [← hSL] at h; exact h) RW hD
  have hnorm : ‖(((SequenceAverages.a0 S : ℝ) : ℂ))‖ = SequenceAverages.a0 S := by
    rw [Complex.norm_real, Real.norm_of_nonneg (SequenceAverages.a0_pos S).le]
  have sn := fun (U : Config N (SequenceAverages.N0 S)) (f : Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ)
    (y : Bp S) => sourceKind_nonneg (N := N) (S := S) U f y
  -- the global families
  have hDkF : ∀ κ : Fin 4, ∃ b : SupIdx hD → ℝ,
      IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind (Qw (hM := hM) (hR := hR) (N := N) G cw)
        (SequenceAverages.a0 S * (Real.sqrt N * (48 * Cn * Bsf))) 1 δ (supWalk hD RW) b
        (fun j Φ => ((((SequenceAverages.a0 S : ℝ) : ℂ)) • piL hG S).comp (supKD hme heM hD κ false j Φ)) ∧
      ∀ Φ, good Φ → IsWalkExpansion (fun j Φ => ((((SequenceAverages.a0 S : ℝ) : ℂ)) • piL hG S).comp (supKD hme heM hD κ false j Φ)) Φ (LinearMap.toContinuousLinearMap
        (DdL true Φ.U κ * (piF0 hG Set.univ * Gaop ΩD Φ.U))) := fun κ => by
    obtain ⟨b, hf, hx⟩ := (hglobS κ).1
    exact ⟨b, ((hf.mono (Qw_mono G hcw_cwg)).mono_rate sn hδ_g).congr_params (by rw [hnorm]; ring) rfl rfl,
      fun Φ hΦ => hx Φ (hgoodG Φ hΦ)⟩
  have hEF : ∀ κ : Fin 4, ∃ b : SupIdx hD → ℝ,
      IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind (Qw (hM := hM) (hR := hR) (N := N) G cw)
        (SequenceAverages.a0 S * (Real.sqrt N * (2 * (48 * Cn * Bsf)))) 1 δ (supWalk hD RW) b
        (fun j Φ => ((((SequenceAverages.a0 S : ℝ) : ℂ)) • piL hG S).comp (supKD hme heM hD κ true j Φ)) ∧
      ∀ Φ, good Φ → IsWalkExpansion (fun j Φ => ((((SequenceAverages.a0 S : ℝ) : ℂ)) • piL hG S).comp (supKD hme heM hD κ true j Φ)) Φ (LinearMap.toContinuousLinearMap
        (DdL true Φ.U κ * (piF0 hG Set.univ * Gaop ΩD Φ.U) * Qsd S Φ.U)) := fun κ => by
    obtain ⟨b, hf, hx⟩ := (hglobS κ).2.2.2.2
    exact ⟨b, ((hf.mono (Qw_mono G hcw_cwg)).mono_rate sn hδ_g).congr_params (by rw [hnorm]; ring) rfl rfl,
      fun Φ hΦ => hx Φ (hgoodG Φ hΦ)⟩
  obtain ⟨bW, hW0, hxW0⟩ := (hglobS 0).2.1
  obtain ⟨bGa, hGa0, hxGa0⟩ := (hglobS 0).2.2.1
  obtain ⟨bPG, hPG0, hxPG0⟩ := (hglobS 0).2.2.2.1
  -- the block inverse
  obtain ⟨bC, hC0, hxC0⟩ := hsbiS.1
  -- the local families
  have hAF := fun κ => hA κ S hSL hSh hM3 hRM hnn hM hR hme heM he (hmA κ) h21 hD RW hRW
    (hcw_cAm.trans (hcAk κ)) (hδ_d0.trans (half_le_self (mul_nonneg (by norm_num) hd0.le)))
  have hBF := fun κ => hB κ S hSL hSh hM3 hRM hnn hM hR hme heM he (hmB κ) h21 hD RW hRW
    (hcw_cBm.trans (hcBk κ)) (hδ_th.trans (by linarith only [hthC])) (by rw [r1_congrL hSL]; exact hx2.trans hXRM)
    (by rw [hLeq]; exact ratio_le (by norm_num) (Real.log_nonneg hL1.le) (div_pos (mul_pos one_half_pos hthC) two_pos) hRMpos (hx11.trans hXRM))
  have hTF := fun κ => hT κ S hSL hSh hM3 hL2 hRM hnn hM hR hme heM he (hmT κ) h21 hD RW hRW
    (hcw_cTm.trans (hcTk κ)) hδ_rt (by rw [r1_congrL hSL]; exact hx4.trans hXRM) he3
    (by rw [hLeq]; exact ratio_le (by norm_num) (Real.log_nonneg hL1.le) (rhoT_pos R₀) hLEpos he4)
  obtain ⟨bZP, hZPf⟩ := hZP S hSL hSh hM3 hRM hnn hM hR hme heM he (by omega) h21 hD RW hRW hcw_cZP hδ_d0
  obtain ⟨bQ, hQf⟩ := hQ S hSL hSh hM3 hRM hnn hM hR hme heM he (by omega) h21 hD RW hRW hcw_cQ
    (hδ_th.trans (by linarith only [hthC]))
  obtain ⟨bZR, hZRf⟩ := hZR S hSL hSh hM3 hRM hnn hM hR hme heM he (by omega) h21 hD RW hRW hcw_cZR
    (hδ_th.trans (le_of_eq (by ring))) he1
  obtain ⟨bZR2, hZR2f⟩ := hZR2 S hSL hSh hM3 hRM hnn hM hR hme heM he (by omega) h21 hD RW hRW hcw_cZR2
    (hδ_th.trans (le_of_eq (by ring))) he1
  obtain ⟨bRho, hRhof⟩ := hRho S hSL hSh hM3 hRM hnn hM hR hme heM he (by omega) h21 hD RW hRW hcw_cRho hδ_th he1
    (by rw [hLeq]; exact ratio_le (by norm_num) (Real.log_nonneg hL1.le) (div_pos hthC (by norm_num)) hLEpos he2)
  obtain ⟨bZU, hZUf⟩ := hZU S hSL hSh hM3 hL2 hRM hnn hM hR hme heM he (by omega) h21 hD RW hRW hcw_cZU hδ_zu
    (by rw [r1_congrL hSL]; exact hx3.trans hXRM)
  obtain ⟨bGG, hGGf⟩ := hGG S hSL hSh hM3 hL2 hRM hnn hM hR hme heM he (by omega) h21 hD RW hRW hcw_cGG
    (hδ_d1.trans (half_le_self (mul_nonneg (by norm_num) hd1.le)))
  obtain ⟨bK, hKf⟩ := hK S hSL hSh hM3 hL2 hRM hnn hM hR hme heM he (by omega) h21 hD RW hRW hcw_cK
    (hδ_d1.trans (half_le_self (mul_nonneg (by norm_num) hd1.le)))
  obtain ⟨bCf, hCff⟩ := hCf S hSL hSh hM3 hL2 hRM hnn hM hR hme heM he (by omega) h21 hD RW hRW hcw_cCf hδ_cr he0
  obtain ⟨b0, hF0r, hF0q, hF0, hFx⟩ := hF S hSL hSh hM3 hL2 hRM hnn hM hR hme heM he (by omega) h21 hD RW hRW hcw_cF hδ_d1
    hT10 (by rw [r1_congrL hSL]; exact hx1.trans hXRM)
  obtain ⟨ωI, hIc, hIf⟩ := ind_family (hD := hD) G 0 (Nat.zero_le RW) cw δ hδ (YhD hD) (YhD_blocks hD)
  obtain rfl : ωI = cubeWalk hD RW 0 (Nat.zero_le RW) := funext fun q => RWalk.ext_cubes (hIc q)
  -- the remaining hypotheses of `gw_seq`
  have hRMT : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      2 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) := fun q hq => by
    dsimp only
    rw [cubeT_RL hme heM hD hq]
    show 2 * (S.L : ℝ) ≤ ((S.L ^ e : ℕ) : ℝ)
    have : 2 * S.L ≤ S.L ^ e :=
      calc 2 * S.L ≤ S.L * S.L := Nat.mul_le_mul_right _ (by omega)
        _ = S.L ^ 2 := by ring
        _ ≤ S.L ^ e := Nat.pow_le_pow_right S.Lpos he
    exact_mod_cast this
  have hPg : ∀ Φ, good Φ → GwGood hme heM hD hG Φ.U := fun Φ hΦ => by
    obtain ⟨hUc, hWS, hWT, hΔ⟩ := hgc Φ hΦ
    exact ⟨hUc, hWS, hΔ, hsbiS.2 Φ ⟨admissible_Qw_mono hcw_cws hΦ.1, walkConfig_mono haw_s hΦ.2⟩,
      fun q hq => ⟨hWT q hq, (hun Φ hΦ q hq).1, (hun Φ hΦ q hq).2.1⟩⟩
  have hKu : ∀ Φ, good Φ → ∀ q, (toDomainsDirichlet S hM hR hD).InD q →
      IsUnit (ckern (piF1 hG (scalarCubeDir hM hR hme heM hD q)) (vectorCubeOp hM hR hme heM hD hG Φ.U q)) :=
    fun Φ hΦ q hq => (hun Φ hΦ q hq).2.2
  have hlog : 4 * 8 * Real.log S.L ≤ δ / 4 * ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    have h := (div_le_iff₀ (div_pos hδ (by norm_num) : (0 : ℝ) < δ / 4)).1 (hx10.trans hXRM)
    rw [hLeq, mul_comm (δ / 4)]
    exact h
  have hX1 : 2 * ((S.toContSeq).c1 (1 / 2) (δ / 4 / 2 / 2) * countN2 S.L RW) *
      gwKθ S N RW δ nK nCf (fun _ => Real.sqrt N * (48 * Cn * Bsf)) nZP (2 * Bss)
        (Real.sqrt N * (2 * (48 * Cn * Bsf))) nGG nA nRho (48 * Cn * Bsf) nZR nZR2 (Real.sqrt N * (48 * Cn * Bsf)) nQ
        nB nZU (fun _ => Real.sqrt N * (2 * (48 * Cn * Bsf))) 1 nT ≤ (S.L : ℝ) ^ S.mM := by
    rw [CoreLean.SFBounds.c1_congr hSL, show countN2 S.L RW = countN2 R₀.L RW by rw [hSL], gwKθ_congr hSL, ← hKθ]
    exact hx12
  have hX2 : 2 * ((S.toContSeq).c1 (1 / 4) (δ / 4 / 2 / 2) * countN2 S.L RW) *
      gwKθ S N RW δ nK nCf (fun _ => Real.sqrt N * (48 * Cn * Bsf)) nZP (2 * Bss)
        (Real.sqrt N * (2 * (48 * Cn * Bsf))) nGG nA nRho (48 * Cn * Bsf) nZR nZR2 (Real.sqrt N * (48 * Cn * Bsf)) nQ
        nB nZU (fun _ => Real.sqrt N * (2 * (48 * Cn * Bsf))) 1 nT ≤ (S.L : ℝ) ^ S.mM := by
    rw [CoreLean.SFBounds.c1_congr hSL, show countN2 S.L RW = countN2 R₀.L RW by rw [hSL], gwKθ_congr hSL, ← hKθ]
    exact hx13
  have hNn : 0 ≤ Real.sqrt N := Real.sqrt_nonneg _
  have hP0 : 0 ≤ 48 * Cn * Bsf := mul_nonneg (mul_nonneg (by norm_num) hCn.le) hBsf.le
  have hP1 : 0 ≤ Real.sqrt N * (48 * Cn * Bsf) := mul_nonneg hNn hP0
  have hP2 : 0 ≤ Real.sqrt N * (2 * (48 * Cn * Bsf)) := mul_nonneg hNn (mul_nonneg zero_le_two hP0)
  obtain ⟨b, hrad, hlie, hvan, hfam, hexp⟩ := gw_seq hme heM hD G hG RW cw h28' hsep hδ
    (KDk := fun κ j Φ => ((((SequenceAverages.a0 S : ℝ) : ℂ)) • piL hG S).comp (supKD hme heM hD κ false j Φ))
    (KE := fun κ j Φ => ((((SequenceAverages.a0 S : ℝ) : ℂ)) • piL hG S).comp (supKD hme heM hD κ true j Φ))
    (KW := fun j Φ => ((1 : ℂ) • piL hG S).comp (supKA hme heM hD j Φ)) (KGa := supKG hme heM hD)
    (KPG := fun j Φ => ((1 : ℂ) • piL hG S).comp (supKG hme heM hD j Φ))
    (K0 := fun (q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q}) Φ =>
      oneCubeG hD (fun q _ U => gwF hM hR hme heM hD hG U q) q.1 Φ)
    (by rw [r1_congrL hSL]; exact hx5.trans hXRM) hlog (by rw [r1_congrL hSL]; exact hx6.trans hXRM)
    (by rw [r1_congrL hSL]; exact hx7.trans hXRM) (by rw [r1_congrL hSL]; exact hx8.trans hXRM)
    (by rw [r1_congrL hSL]; exact hx9.trans hXRM) (P := good) (fun Φ h => h.1) hM3 hL4 hPg hM2
    hRMS hnn hRMT hKu hDkF hAF hBF hEF hTF hZPf
    (famC_src hC0 hcw_cws hδ_s) (fun Φ hΦ => expC_src hG (hxC0 Φ ⟨admissible_Qw_mono hcw_cws hΦ.1,
      walkConfig_mono haw_s hΦ.2⟩))
    ((hW0.mono (Qw_mono G hcw_cwg)).mono_rate sn hδ_g) (fun Φ hΦ => hxW0 Φ (hgoodG Φ hΦ)) hGGf hRhof
    ((hGa0.mono (Qw_mono G hcw_cwg)).mono_rate sn hδ_g) (fun Φ hΦ => hxGa0 Φ (hgoodG Φ hΦ)) hZRf hZR2f
    ((hPG0.mono (Qw_mono G hcw_cwg)).mono_rate sn hδ_g) (fun Φ hΦ => hxPG0 Φ (hgoodG Φ hΦ)) hQf hZUf
    (YhD hD) (YhD_eq hD) hIf hKf hCff β (hF0.mono_const (le_max_left nF 0)) (fun Φ hΦ => hFx Φ hΦ.1)
    rfl rfl rfl rfl rfl rfl rfl (fun _ => hP1) hnA hnB (fun _ => hP2) hnZP (mul_nonneg zero_le_two hBss.le)
    hP2 hnGG hnRho hP0 hnZR hnZR2 hP1 hnQ hnZU zero_le_one (le_max_right _ _)
    hX1 hX2 hF0r (oneCubeG_gwF_lieValued hG hme heM hD)
    (fun q Φ f μ x hx => oneCubeG_gwF_vanish hG hme heM hD q Φ f μ x (by rwa [hF0q q] at hx))
  refine ⟨b, hrad, ?_, ?_, ?_, ?_⟩
  · with_reducible exact hlie
  · with_reducible exact hvan
  · with_reducible refine (hfam.mono_const ?_).congr_params rfl rfl ?_
    · linarith only []
    · ring
  · with_reducible exact fun Φ hΦ => hexp Φ hΦ

/-- **`lem:g-walks`** (core l. 9951) on a wide Dirichlet domain `Ω_D`. -/
theorem g_walks_T (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) : GWalksStatementT G hG := by
  intro R₀ h28 β hβ0 hβ1 RW hRW
  have hh₀ : 1 ≤ hS R₀ := by unfold SequenceAverages.hS; omega
  have hL3 : 3 ≤ R₀.L := by omega
  have hL1 : (1 : ℝ) < R₀.L := by exact_mod_cast (by omega : 1 < R₀.L)
  -- the inputs
  obtain ⟨m₀g, e₀g, mwg, awg, cwg, Cn, Bsf, Cw, δsf, hawg, hcwg, hCn, hBsf, hCw, hδsf, hglob⟩ :=
    gw_global_families G hG (sup_walks_T G hGc hG hconn) R₀ h28
  obtain ⟨m₀s, e₀s, mws, aws, cws, Bss, δss, haws, hcws, hBss, hδss, hsbi⟩ :=
    scalar_block_inverse_walks_unit_T G hGc hG hconn R₀ h28 RW hRW
  obtain ⟨m0c, mwc, awc, hawc, hgoodS⟩ := good_config G hGc hG hconn (hS R₀) hh₀ R₀.L hL3
  obtain ⟨m₀u, -, cu, hcu, hunits⟩ := gw_cube_units G hGc hG hconn (hS R₀) hh₀ R₀.L hL3
  choose m₀A cA nA hcA hnA hA using fun κ => nfA G hGc hG hconn (hS R₀) hh₀ R₀ κ
  choose m₀B cB nB hcB hnB hB using fun κ => nfB G hGc hG hconn (hS R₀) hh₀ R₀ κ
  obtain ⟨m₀ZP, cZP, nZP, hcZP, hnZP, hZP⟩ := nfZP G hGc hG hconn (hS R₀) hh₀ R₀
  obtain ⟨m₀Q, cQ, nQ, hcQ, hnQ, hQ⟩ := nfQ1 G hGc hG hconn (hS R₀) hh₀ R₀
  obtain ⟨m₀ZR, cZR, nZR, hcZR, hnZR, hZR⟩ := nfZR G hGc hG hconn (hS R₀) hh₀ R₀
  obtain ⟨m₀ZR2, cZR2, nZR2, hcZR2, hnZR2, hZR2⟩ := nfZR2 G hGc hG hconn (hS R₀) hh₀ R₀
  obtain ⟨m₀Rho, cRho, nRho, hcRho, hnRho, hRho⟩ := nfRho G hGc hG hconn (hS R₀) hh₀ R₀
  obtain ⟨m₀ZU, cZU, nZU, hcZU, hnZU, hZU⟩ := nfZU G hGc hG hconn (hS R₀) hh₀ R₀
  choose m₀T cT nT hcT hT using fun κ => nfT5 G hGc hG hconn (hS R₀) hh₀ R₀ κ
  obtain ⟨m₀GG, cGG, nGG, hcGG, hnGG, hGG⟩ := nfGG G hGc hG hconn (hS R₀) hh₀ R₀
  obtain ⟨m₀K, cK, nK, hcK, hK⟩ := nfK G hGc hG hconn (hS R₀) hh₀ R₀
  obtain ⟨m₀Cf, cCf, nCf, hcCf, hCf⟩ := nfCf G hGc hG hconn (hS R₀) hh₀ R₀
  obtain ⟨m₀F, cF, nF, hcF, hF⟩ := nfF G hGc hG hconn (hS R₀) hh₀ R₀ hβ0 hβ1
  -- the common rate
  have hδ0 : 0 < gwRate N δsf δss R₀ := gwRate_pos hδsf hδss R₀
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = gwRate N δsf δss R₀ := ⟨_, rfl⟩
  have hδ : 0 < δ := hδ0.trans_eq hδdef.symm
  have hδ_g : δ ≤ δsf / 2 := hδdef.trans_le (gwRate_le_g N δsf δss R₀)
  have hδ_s : δ ≤ δss / 2 ^ 8 := hδdef.trans_le (gwRate_le_s N δsf δss R₀)
  have hδ_d0 : δ ≤ 7 / 8 * dsf0 R₀ / 2 := hδdef.trans_le (gwRate_le_d0 N δsf δss R₀)
  have hδ_th : δ ≤ thetaC R₀ N / 4 := hδdef.trans_le (gwRate_le_th N δsf δss R₀)
  have hδ_d1 : δ ≤ 7 / 8 * dsf1 R₀ N / 2 := hδdef.trans_le (gwRate_le_d1 N δsf δss R₀)
  have hδ_cr : δ ≤ gwCrate R₀ N / 4 / 4 := hδdef.trans_le (gwRate_le_cr N δsf δss R₀)
  have hδ_zu : δ ≤ thZU N R₀ / 2 / 2 := hδdef.trans_le (gwRate_le_zu N δsf δss R₀)
  have hδ_rt : δ ≤ rhoT N R₀ / 2 / 2 / 2 / 2 / 2 := hδdef.trans_le (gwRate_le_rt N δsf δss R₀)
  -- the common constant `c_w`
  obtain ⟨cAm, hcAm⟩ : ∃ c : ℝ, c = Finset.univ.inf' Finset.univ_nonempty cA := ⟨_, rfl⟩
  obtain ⟨cBm, hcBm⟩ : ∃ c : ℝ, c = Finset.univ.inf' Finset.univ_nonempty cB := ⟨_, rfl⟩
  obtain ⟨cTm, hcTm⟩ : ∃ c : ℝ, c = Finset.univ.inf' Finset.univ_nonempty cT := ⟨_, rfl⟩
  have hcAm' : 0 < cAm := by rw [hcAm]; exact (Finset.lt_inf'_iff _).2 fun κ _ => hcA κ
  have hcBm' : 0 < cBm := by rw [hcBm]; exact (Finset.lt_inf'_iff _).2 fun κ _ => hcB κ
  have hcTm' : 0 < cTm := by rw [hcTm]; exact (Finset.lt_inf'_iff _).2 fun κ _ => hcT κ
  have hcAk : ∀ κ, cAm ≤ cA κ := fun κ => hcAm ▸ Finset.inf'_le _ (Finset.mem_univ κ)
  have hcBk : ∀ κ, cBm ≤ cB κ := fun κ => hcBm ▸ Finset.inf'_le _ (Finset.mem_univ κ)
  have hcTk : ∀ κ, cTm ≤ cT κ := fun κ => hcTm ▸ Finset.inf'_le _ (Finset.mem_univ κ)
  obtain ⟨cw, hcwdef⟩ : ∃ c : ℝ, c = min cwg (min cws (min cu (min cAm (min cBm (min cZP (min cQ (min cZR (min cZR2 (min cRho (min cZU (min cTm (min cGG (min cK (min cCf (cF))))))))))))))) := ⟨_, rfl⟩
  have hcAm := hcAm'
  have hcBm := hcBm'
  have hcTm := hcTm'
  have hcw : 0 < cw := by rw [hcwdef]; exact (by simp only [lt_min_iff]; exact ⟨hcwg, hcws, hcu, hcAm, hcBm, hcZP, hcQ, hcZR, hcZR2, hcRho, hcZU, hcTm, hcGG, hcK, hcCf, hcF⟩)
  have hcw_cwg : cw ≤ cwg := by rw [hcwdef]; simp only [min_le_iff, le_refl, true_or, or_true]
  have hcw_cws : cw ≤ cws := by rw [hcwdef]; simp only [min_le_iff, le_refl, true_or, or_true]
  have hcw_cu : cw ≤ cu := by rw [hcwdef]; simp only [min_le_iff, le_refl, true_or, or_true]
  have hcw_cAm : cw ≤ cAm := by rw [hcwdef]; simp only [min_le_iff, le_refl, true_or, or_true]
  have hcw_cBm : cw ≤ cBm := by rw [hcwdef]; simp only [min_le_iff, le_refl, true_or, or_true]
  have hcw_cZP : cw ≤ cZP := by rw [hcwdef]; simp only [min_le_iff, le_refl, true_or, or_true]
  have hcw_cQ : cw ≤ cQ := by rw [hcwdef]; simp only [min_le_iff, le_refl, true_or, or_true]
  have hcw_cZR : cw ≤ cZR := by rw [hcwdef]; simp only [min_le_iff, le_refl, true_or, or_true]
  have hcw_cZR2 : cw ≤ cZR2 := by rw [hcwdef]; simp only [min_le_iff, le_refl, true_or, or_true]
  have hcw_cRho : cw ≤ cRho := by rw [hcwdef]; simp only [min_le_iff, le_refl, true_or, or_true]
  have hcw_cZU : cw ≤ cZU := by rw [hcwdef]; simp only [min_le_iff, le_refl, true_or, or_true]
  have hcw_cTm : cw ≤ cTm := by rw [hcwdef]; simp only [min_le_iff, le_refl, true_or, or_true]
  have hcw_cGG : cw ≤ cGG := by rw [hcwdef]; simp only [min_le_iff, le_refl, true_or, or_true]
  have hcw_cK : cw ≤ cK := by rw [hcwdef]; simp only [min_le_iff, le_refl, true_or, or_true]
  have hcw_cCf : cw ≤ cCf := by rw [hcwdef]; simp only [min_le_iff, le_refl, true_or, or_true]
  have hcw_cF : cw ≤ cF := by rw [hcwdef]; simp only [min_le_iff, le_refl, true_or, or_true]
  -- the remainder constant at `R₀`
  obtain ⟨Kθ, hKθ⟩ : ∃ K : ℝ, K = gwKθ R₀ N RW δ nK nCf (fun _ => Real.sqrt N * (48 * Cn * Bsf)) nZP (2 * Bss)
      (Real.sqrt N * (2 * (48 * Cn * Bsf))) nGG nA nRho (48 * Cn * Bsf) nZR nZR2 (Real.sqrt N * (48 * Cn * Bsf)) nQ
      nB nZU (fun _ => Real.sqrt N * (2 * (48 * Cn * Bsf))) 1 nT := ⟨_, rfl⟩
  -- the thresholds
  obtain ⟨nX0, hnX0⟩ := pow_unb_R (2 * ((5 : ℝ) ^ 4 + 3 ^ 4 + (2 * (R₀.L : ℝ) + 3) ^ 4) * Cw) hL1
  obtain ⟨nX1, hnX1⟩ := pow_unb_R ((R₀.toContSeq).r1 (3 / 8) (dsf0 R₀)) hL1
  obtain ⟨nX2, hnX2⟩ := pow_unb_R ((R₀.toContSeq).r1 (1 / 2) (thetaC R₀ N / 2)) hL1
  obtain ⟨nX3, hnX3⟩ := pow_unb_R ((R₀.toContSeq).r1 (1 / 2) (thZU N R₀)) hL1
  obtain ⟨nX4, hnX4⟩ := pow_unb_R ((R₀.toContSeq).r1 (1 / 2) (rhoT N R₀ / 16)) hL1
  obtain ⟨nX5, hnX5⟩ := pow_unb_R ((R₀.toContSeq).r1 (1 / 4) δ) hL1
  obtain ⟨nX6, hnX6⟩ := pow_unb_R ((R₀.toContSeq).r1 (1 / 4) (δ / 2)) hL1
  obtain ⟨nX7, hnX7⟩ := pow_unb_R ((R₀.toContSeq).r1 (1 / 4) (δ / 4)) hL1
  obtain ⟨nX8, hnX8⟩ := pow_unb_R ((R₀.toContSeq).r1 (1 / 4) (δ / 4 / 2 / 2)) hL1
  obtain ⟨nX9, hnX9⟩ := pow_unb_R ((R₀.toContSeq).r1 (1 / 2) (δ / 4 / 2 / 2)) hL1
  obtain ⟨nX10, hnX10⟩ := pow_unb_R (4 * 8 * Real.log R₀.L / (δ / 4)) hL1
  obtain ⟨nX11, hnX11⟩ := pow_unb_R (4 * Real.log R₀.L / (1 / 2 * thetaC R₀ N / 2)) hL1
  obtain ⟨nX12, hnX12⟩ := pow_unb_R (2 * ((R₀.toContSeq).c1 (1 / 2) (δ / 4 / 2 / 2) * countN2 R₀.L RW) * Kθ) hL1
  obtain ⟨nX13, hnX13⟩ := pow_unb_R (2 * ((R₀.toContSeq).c1 (1 / 4) (δ / 4 / 2 / 2) * countN2 R₀.L RW) * Kθ) hL1
  obtain ⟨ne0, hne0⟩ := pow_unb_R ((R₀.toContSeq).r1 1 (gwCrate R₀ N / 64)) hL1
  obtain ⟨ne1, hne1⟩ := pow_unb_R ((R₀.toContSeq).r1 1 (dirichletBlockRate R₀ N)) hL1
  obtain ⟨ne2, hne2⟩ := pow_unb_R (4 * Real.log R₀.L / (thetaC R₀ N / 8)) hL1
  obtain ⟨ne3, hne3⟩ := pow_unb_R ((R₀.toContSeq).r1 1 (rhoT N R₀ / 16)) hL1
  obtain ⟨ne4, hne4⟩ := pow_unb_R (32 * Real.log R₀.L / rhoT N R₀) hL1
  refine ⟨m₀g + m₀s + m0c + m₀u + ∑ κ, m₀A κ + ∑ κ, m₀B κ + m₀ZP + m₀Q + m₀ZR + m₀ZR2 + m₀Rho + m₀ZU + ∑ κ, m₀T κ +
      m₀GG + m₀K + m₀Cf + m₀F, e₀g + e₀s + (ne0 + ne1 + ne2 + ne3 + ne4), mwg + mws + mwc + (nX0 + nX1 + nX2 + nX3 + nX4 + nX5 + nX6 + nX7 + nX8 + nX9 + nX10 + nX11 + nX12 + nX13) + 3, min awg (min aws awc), cw,
    max nF 0 + 1, 128 * δ, (by simp only [lt_min_iff]; exact ⟨hawg, haws, hawc⟩), hcw,
    add_pos_of_nonneg_of_pos (le_max_right nF 0) one_pos, mul_pos (by norm_num) hδ, ?_⟩
  intro S hSL hM hR e m' hme heM hT10 he hm he₀ hmw hRe hnn hRM hsep ΩD hD hWD
  exact g_walks_seq G hGc hG hconn R₀ h28 β hβ0 hβ1 RW hRW m₀g e₀g mwg awg cwg Cn Bsf Cw δsf hCn hBsf hglob m₀s e₀s mws aws cws Bss δss hBss hsbi m0c mwc awc hgoodS m₀u cu hunits m₀A cA nA hnA hA m₀B cB nB hnB hB m₀ZP cZP nZP hnZP hZP m₀Q cQ nQ hnQ hQ m₀ZR cZR nZR hnZR hZR m₀ZR2 cZR2 nZR2 hnZR2 hZR2 m₀Rho cRho nRho hnRho hRho m₀ZU cZU nZU hnZU hZU m₀T cT nT hT m₀GG cGG nGG hnGG hGG m₀K cK nK hK m₀Cf cCf nCf hCf m₀F cF nF hF δ hδ hδ_g hδ_s hδ_d0 hδ_th hδ_d1 hδ_cr hδ_zu hδ_rt cAm cBm cTm hcAk hcBk hcTk cw hcw_cwg hcw_cws hcw_cu hcw_cAm hcw_cBm hcw_cZP hcw_cQ hcw_cZR hcw_cZR2 hcw_cRho hcw_cZU hcw_cTm hcw_cGG hcw_cK hcw_cCf hcw_cF Kθ hKθ nX0 hnX0 nX1 hnX1 nX2 hnX2 nX3 hnX3 nX4 hnX4 nX5 hnX5 nX6 hnX6 nX7 hnX7 nX8 hnX8 nX9 hnX9 nX10 hnX10 nX11 hnX11 nX12 hnX12 nX13 hnX13 ne0 hne0 ne1 hne1 ne2 hne2 ne3 hne3 ne4 hne4 S hSL hM hR e m' hme heM hT10 he hm he₀ hmw hRe hnn hRM hsep hD

end WalkFamilies
end CoreLean

end
