module

public import CoreLean.NearTorusIdent
public import CoreLean.NearFnSplit
public import CoreLean.NearDataMapDecomp
public import CoreLean.NearFarActions

@[expose] public section

/-! # The torus function as its near part and its far part

BALABAN_CORE.tex (`4ce7812bd99d`), proof of `lem:near-function`, "(c): the comparison": "Four differences arise between the
coefficient of `Φ_□` and `K_𝕋(x' − x)`": the terms of `Π` with `X ⊄ □^{∼2}`, the change of the sequence for the terms
with `X ⊂ □^{∼2}`, and the action terms with `z ∉ 𝒵_□` and with `z ∈ 𝒵_□`.

* `iotaD_single`: the data `ι(B1_ẽ)` of a direction on one bond `ẽ` of the layer `j` of `𝕋` which is a bond `e` of the
  layer `j` of `□₀` are the direction `B1_e`.
* `fFar`: the far part of the torus function, the terms with `X ⊄ □^{∼2}` and the action terms with `z ∉ 𝒵_□`.
* `full_split`: `Φ_𝕋(B) − β_jΦ^a(B) = F_near(B) + F_far(B)`, `Φ_𝕋 = Σ_{y,X}𝐄̃` (`polPhi_eq_sum`),
  `Φ^a(B) = A(e^{ia₀𝓗(B)}) = Σ_{z ∈ T^{(j)}}A(h_z, ·)` (`action_eq_sum`).
* `far_pair_geom`: the far condition of `far_pairs_bound` for the domains `X ⊄ □^{∼2}`.
* `iotaD_single`, `fFar`, `full_split`, `far_pair_geom`. -/

open Set Metric Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge MultiscaleAverages BlockFormDirichlet WalkLocal StepCubes RetainedNear

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {hG : G.LieInput} {S : SeqDom} {Q : PairSetting hG S} {n : ℕ} {k : Fin 4 → Fin (stepQ S n)} {j : ℕ}
  {hj : j ≤ S.k}

open Classical in
/-- **`ι(X'1_ẽ) = X'1_e`** for a bond `e` of the layer `j` of `□₀` and `ẽ` the same bond of `𝕋`. -/
lemma iotaD_single (e : LBond (zoneT S Q (cube0 S n k) j hj)) (he : e.scale = j) (X' : G.lieCSubmodule hG) :
    iotaD (k := k) (Pi.single (torusBond e he) X') = Pi.single e X' := by
  classical
  funext c
  unfold iotaD
  by_cases hc : c.scale = j
  · rw [dite_eq_left_of_eq_true (eq_true hc)]
    by_cases hce : c = e
    · subst hce; simp
    · have hne : torusBond c hc ≠ torusBond e he := fun h => hce (Subtype.ext
        (show c.val = e.val from congrArg (fun t : LBond (zoneT S Q univ j hj) => t.val) h))
      rw [Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hce]
  · rw [dite_eq_right_of_eq_false (eq_false hc)]
    have hce : c ≠ e := fun h => hc (h ▸ he)
    rw [Pi.single_eq_of_ne hce]

open Classical in
/-- **The far part of the torus function**: the terms with `X ⊄ □^{∼2}` and the action terms with `z ∉ 𝒵_□`. -/
def fFar (n : ℕ) (k : Fin 4 → Fin (stepQ S n)) (c_u : ZoneChart S Q univ j hj) (E : TermFamily (N := N) S)
    (βj : ℝ) (B : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG) : ℂ :=
  ∑ y : Site (nn (hS S) S.mT S.k j),
    ∑ X ∈ (polDomains S hj (levelPoint S j y)).filter (fun X => ¬ X ⊆ cube2 S n k),
      nearTerm c_u E X (levelPoint S j y) B +
  ∑ z ∈ Finset.univ.filter (fun z : Site (SequenceAverages.N0 S) => Blocks.InLat S.L j z ∧ z ∉ zBox S n k j),
    -(βj : ℂ) * actionW (hBase S.L j z) (zoneE c_u (dataL hG _ B))

open Classical in
/-- **`Φ_𝕋 − β_jΦ^a = F_near + F_far`.** -/
theorem full_split (c_u : ZoneChart S Q univ j hj) (E : TermFamily (N := N) S) (βj : ℝ)
    (B : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG) :
    polPhi S c_u E B - (βj : ℂ) * actPhi S Q hj c_u B = fNear n k c_u E βj B + fFar n k c_u E βj B := by
  classical
  have hN0 := N0_eq S
  have hdvd : S.L ^ j ∣ SequenceAverages.N0 S := by
    rw [hN0]
    exact Dvd.dvd.mul_left (pow_dvd_pow _ (by omega)) 2
  have h2 : 2 * S.L ^ j ≤ SequenceAverages.N0 S := by
    rw [hN0]
    exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right S.Lpos (by omega))
  have hact : actPhi S Q hj c_u B = ∑ z ∈ Finset.univ.filter (fun z : Site (SequenceAverages.N0 S) =>
      Blocks.InLat S.L j z), actionW (hBase S.L j z) (zoneE c_u (dataL hG _ B)) :=
    action_eq_sum S.Lpos hdvd h2 _
  -- the pair terms
  have hpairs : polPhi S c_u E B = ∑ y : Site (nn (hS S) S.mT S.k j),
      ∑ X ∈ (polDomains S hj (levelPoint S j y)).filter (fun X => X ⊆ cube2 S n k),
        nearTerm c_u E X (levelPoint S j y) B +
      ∑ y : Site (nn (hS S) S.mT S.k j),
        ∑ X ∈ (polDomains S hj (levelPoint S j y)).filter (fun X => ¬ X ⊆ cube2 S n k),
          nearTerm c_u E X (levelPoint S j y) B := by
    rw [polPhi_eq_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_filter_add_sum_filter_not]
  -- the action terms
  have hsub : ∀ z ∈ zBox S n k j, Blocks.InLat S.L j z := fun z hz => by
    unfold zBox at hz; rw [Finset.mem_filter] at hz; exact hz.2.1
  have hz1 : (Finset.univ.filter (fun z : Site (SequenceAverages.N0 S) => Blocks.InLat S.L j z)).filter
      (fun z => z ∈ zBox S n k j) = zBox S n k j := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨hsub z h, h⟩⟩
  have hz2 : (Finset.univ.filter (fun z : Site (SequenceAverages.N0 S) => Blocks.InLat S.L j z)).filter
      (fun z => z ∉ zBox S n k j) =
      Finset.univ.filter (fun z : Site (SequenceAverages.N0 S) => Blocks.InLat S.L j z ∧ z ∉ zBox S n k j) := by
    rw [Finset.filter_filter]
  have hasplit : actPhi S Q hj c_u B = ∑ z ∈ zBox S n k j, actionW (hBase S.L j z) (zoneE c_u (dataL hG _ B)) +
      ∑ z ∈ Finset.univ.filter (fun z : Site (SequenceAverages.N0 S) => Blocks.InLat S.L j z ∧ z ∉ zBox S n k j),
        actionW (hBase S.L j z) (zoneE c_u (dataL hG _ B)) := by
    rw [hact, ← Finset.sum_filter_add_sum_filter_not _ (fun z => z ∈ zBox S n k j), hz1, hz2]
  rw [hpairs, hasplit]
  unfold fNear fFar
  rw [mul_add, Finset.mul_sum, Finset.mul_sum]
  simp only [neg_mul]
  rw [Finset.sum_neg_distrib, Finset.sum_neg_distrib]
  ring

omit [NeZero N] in
/-- **The far condition of the pairs**: for `X ∈ 𝐃_j`, `X ⊄ □^{∼2}`, `y ∈ X`, and a point `b₋` within `s + a_j` of `y_□`,
`2(R − 1) ⩽ |y − b₋|_∞/a_j + M(d_j(X) + 2)`. -/
lemma far_pair_geom (S : SeqDom) {n : ℕ} (hnk : n ≤ S.k) (k : Fin 4 → Fin (stepQ S n)) {j : ℕ} (hjn : j ≤ n)
    (hj : j ≤ S.k) {X : Set (Tor (ellT S.L S.mT))} (hX : IsLocDomain S j X) (hX2 : ¬ X ⊆ cube2 S n k)
    {y bm : Tor (ellT S.L S.mT)} (hy : y ∈ X) (hb : ‖bm - cornerPt S n k‖ ≤ stepSide S n + sp S.L S.k j) :
    2 * (ngR S n j - 1) ≤ dist y bm / sp S.L S.k j + (S.L : ℝ) ^ S.mM * (linearSize S j X + 2) := by
  obtain ⟨p, hpX, hp2⟩ := Set.not_subset.1 hX2
  have h2 : cube2 S n k = cell (2 * (((1 + 2 : ℕ) : ℝ) * stepSide S n)) (cornerPt S n k) :=
    tildeIter_stepCube S hnk k 2
  rw [h2, mem_cell] at hp2
  push Not at hp2
  push_cast at hp2
  have hsp := sp_pos' (S := S) j
  have hs : stepSide S n = ngR S n j * sp S.L S.k j := stepSide_eq_ngR S hjn
  have hgs : gridSide S (S.L ^ S.mM) j = (S.L : ℝ) ^ S.mM * sp S.L S.k j := by
    unfold gridSide sp; push_cast; ring
  have hyp := dist_le_linearSize S hj hX hy hpX
  rw [hgs] at hyp
  have hpb : 2 * stepSide S n - sp S.L S.k j ≤ dist p bm := by
    rw [dist_eq_norm]
    have htri : ‖p - cornerPt S n k‖ ≤ ‖p - bm‖ + ‖bm - cornerPt S n k‖ := by
      have e : p - cornerPt S n k = (p - bm) + (bm - cornerPt S n k) := by abel
      rw [e]; exact norm_add_le _ _
    linarith
  have hyb : dist p bm ≤ dist p y + dist y bm := dist_triangle _ _ _
  rw [dist_comm p y] at hyb
  have hkey : 2 * (ngR S n j - 1) * sp S.L S.k j ≤ dist y bm + (S.L : ℝ) ^ S.mM * sp S.L S.k j *
      (linearSize S j X + 2) := by
    rw [hs] at hpb; nlinarith [hsp, hyp, hyb, hpb]
  have hfinal : 2 * (ngR S n j - 1) ≤ dist y bm / sp S.L S.k j + (S.L : ℝ) ^ S.mM * (linearSize S j X + 2) := by
    rw [div_add' _ _ _ hsp.ne', le_div_iff₀ hsp]
    nlinarith [hkey]
  exact hfinal

end RetainedSmallField
end CoreLean

end
