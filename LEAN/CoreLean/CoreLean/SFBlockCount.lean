/-
The number of the blocks near a block (`N_c` in the proof of `lem:walk-units` of BALABAN_CORE.tex): the blocks which
meet the cube `{z : |z - y'|_∞ ≤ 2a_{j(y')}}` have scales in `{j(y') - 1, j(y'), j(y') + 1}` (`near_scale'`), are
pairwise disjoint, have `a_j⁴` sites, and lie in a cube of side `2(L + 3)a_{j(y')}`; so there are at most
`16(L + 3)⁴L⁴` of them (`card_blocks_near`). A form supported in the cube is the sum of its restrictions to these
blocks (`sum_blk_restrict`).
-/
module

public import CoreLean.SFWfReal

@[expose] public section

open Finset Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace SFBounds

open Lattices SeqDom Blocks SmallFieldBlocks SFBox SFBox.SeqDomBox SmallFieldDecay SmallFieldCoercivity

variable (S : SeqDom) {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "NF" => SequenceAverages.N0 S
local notation "RMS" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)
set_option quotPrecheck false in
local notation "jj" => (S.toDomSeq).sc

/-- A site within `2La_j` of `z` has a scale of at least `j(z) - 1` (`SFBHyp.near_scale` without the hypotheses of
the fine model). -/
lemma near_scale' (hRM : 8 * (S.L : ℝ) ^ 2 ≤ RMS) {z z' : Site NF}
    (hz' : (dinf z' z : ℝ) ≤ 2 * (S.L : ℝ) ^ (jj z + 1)) : jj z ≤ jj z' + 1 := by
  have hL : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
  have hmem : S.ef z' ∈ S.Ω (jj z - 1) := by
    refine S.layer_bonds_i (c := 2 * S.L + 1) (by nlinarith) ((S.toDomSeq).sc_le z) (S.ef_mem_sc z) ?_
    rw [dist_eq_norm, norm_emb_sub S.Lpos (SequenceAverages.N0_eq S)]
    have he := eta_pos (k := S.k) S.Lpos
    have hp : (0 : ℝ) < (S.L : ℝ) ^ jj z := by positivity
    unfold sp
    rw [pow_succ] at hz'
    nlinarith
  have := ((S.toDomSeq).mem_iff z' _).1 (S.mem_toDomSeq_Ω.2 hmem)
  omega

/-- The scales of the sites within `2a_{j(y')}` of `y'` differ from `j(y')` by at most one. -/
lemma near_scale_two (hRM : 8 * (S.L : ℝ) ^ 2 ≤ RMS) {y' z : Site NF}
    (hz : (dinf z y' : ℝ) ≤ 2 * (S.L : ℝ) ^ jj y') : jj y' ≤ jj z + 1 ∧ jj z ≤ jj y' + 1 := by
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  constructor
  · refine near_scale' S hRM (hz.trans ?_)
    have : (S.L : ℝ) ^ jj y' ≤ (S.L : ℝ) ^ (jj y' + 1) := pow_le_pow_right₀ hL1 (Nat.le_succ _)
    linarith
  · by_contra hcon
    push_neg at hcon
    have h1 : (dinf y' z : ℝ) ≤ 2 * (S.L : ℝ) ^ (jj z + 1) := by
      rw [dinf_comm]
      refine hz.trans ?_
      have : (S.L : ℝ) ^ jj y' ≤ (S.L : ℝ) ^ (jj z + 1) := pow_le_pow_right₀ hL1 (by omega)
      linarith
    have := near_scale' S hRM h1
    omega

/-- The blocks which meet the cube `|z - y'|_∞ ≤ 2a_{j(y')}`. -/
def nearB (y' : Site NF) : Finset (Site NF) :=
  (detB S.toDomSeq).filter fun w => ∃ z ∈ Blk S.toDomSeq (jj w) w, (dinf z y' : ℝ) ≤ 2 * (S.L : ℝ) ^ jj y'
/-- **The number of the blocks near a point of `𝐁`**: at most `16(L + 3)⁴L⁴`. -/
theorem card_blocks_near (hRM : 8 * (S.L : ℝ) ^ 2 ≤ RMS) (y' : Site NF) :
    ((nearB S y').card : ℝ) ≤ 16 * ((S.L : ℝ) + 3) ^ 4 * (S.L : ℝ) ^ 4 := by
  classical
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hL0 : (0 : ℝ) < S.L := by linarith
  set j := jj y'
  -- the scales and the containment
  have hsc : ∀ w ∈ nearB S y', j ≤ jj w + 1 ∧ jj w ≤ j + 1 := fun w hw => by
    obtain ⟨hwB, z, hz, hzd⟩ := mem_filter.1 hw
    have := near_scale_two S hRM hzd
    rwa [sc_of_mem_blk S hwB hz] at this
  set c : ℕ := 2 * S.L ^ j + S.L ^ (j + 1) + 1
  have hsub : (nearB S y').biUnion (fun w => Blk S.toDomSeq (jj w) w) ⊆ univ.filter fun x => dinf x y' < c := by
    intro x hx
    obtain ⟨w, hw, hxw⟩ := mem_biUnion.1 hx
    obtain ⟨hwB, z, hz, hzd⟩ := mem_filter.1 hw
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    have h1 := dinf_le_half S hxw
    have h2 := dinf_le_half S hz
    have h3 := dinf_triangle x w z
    have h4 := dinf_triangle x z y'
    rw [dinf_comm z w] at h2
    have hh := two_half_add_one S.L_odd (jj w)
    have hpw : S.L ^ jj w ≤ S.L ^ (j + 1) := Nat.pow_le_pow_right S.Lpos (hsc w hw).2
    have hzd' : dinf z y' ≤ 2 * S.L ^ j := by exact_mod_cast hzd
    omega
  have hdisj : (↑(nearB S y') : Set (Site NF)).PairwiseDisjoint (fun w => Blk S.toDomSeq (jj w) w) := by
    intro w hw w' hw' hne
    refine Finset.disjoint_left.2 fun x hx hx' => hne ?_
    have hwB := (mem_filter.1 hw).1
    have hwB' := (mem_filter.1 hw').1
    rw [← (sc_mem_blk (S := S.toDomSeq) hwB hx).2, ← (sc_mem_blk (S := S.toDomSeq) hwB' hx').2]
  have hcard : ∑ w ∈ nearB S y', ((Blk S.toDomSeq (jj w) w).card : ℝ) ≤ (2 * c : ℝ) ^ 4 := by
    have e : ∑ w ∈ nearB S y', ((Blk S.toDomSeq (jj w) w).card : ℝ) =
        (((nearB S y').biUnion (fun w => Blk S.toDomSeq (jj w) w)).card : ℝ) := by
      rw [card_biUnion hdisj]; push_cast; rfl
    rw [e]
    exact (by exact_mod_cast card_le_card hsub : (((nearB S y').biUnion (fun w => Blk S.toDomSeq (jj w) w)).card : ℝ) ≤
      ((univ.filter fun x => dinf x y' < c).card : ℝ)).trans (card_near y' c)
  -- each block has at least `L^{4(j-1)}` sites
  have hlow : ∀ w ∈ nearB S y', (S.L : ℝ) ^ (4 * j) ≤ (S.L : ℝ) ^ 4 * ((Blk S.toDomSeq (jj w) w).card : ℝ) := by
    intro w hw
    rw [card_Blk S (mem_filter.1 hw).1, ← pow_add]
    exact pow_le_pow_right₀ hL1 (by have := (hsc w hw).1; omega)
  have hsum : ((nearB S y').card : ℝ) * (S.L : ℝ) ^ (4 * j) ≤ (S.L : ℝ) ^ 4 * (2 * c : ℝ) ^ 4 := by
    calc ((nearB S y').card : ℝ) * (S.L : ℝ) ^ (4 * j) = ∑ _w ∈ nearB S y', (S.L : ℝ) ^ (4 * j) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ w ∈ nearB S y', (S.L : ℝ) ^ 4 * ((Blk S.toDomSeq (jj w) w).card : ℝ) := sum_le_sum hlow
      _ = (S.L : ℝ) ^ 4 * ∑ w ∈ nearB S y', ((Blk S.toDomSeq (jj w) w).card : ℝ) := by rw [mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left hcard (by positivity)
  have hc : (c : ℝ) ≤ ((S.L : ℝ) + 3) * (S.L : ℝ) ^ j := by
    have h1 : (1 : ℝ) ≤ (S.L : ℝ) ^ j := one_le_pow₀ hL1
    simp only [c]; push_cast; rw [pow_succ]; nlinarith
  have hpj : (0 : ℝ) < (S.L : ℝ) ^ (4 * j) := by positivity
  have h2c : (2 * c : ℝ) ^ 4 ≤ 16 * ((S.L : ℝ) + 3) ^ 4 * (S.L : ℝ) ^ (4 * j) := by
    have : (2 * c : ℝ) ≤ 2 * (((S.L : ℝ) + 3) * (S.L : ℝ) ^ j) := by linarith
    calc (2 * c : ℝ) ^ 4 ≤ (2 * (((S.L : ℝ) + 3) * (S.L : ℝ) ^ j)) ^ 4 :=
          pow_le_pow_left₀ (by positivity) this 4
      _ = 16 * ((S.L : ℝ) + 3) ^ 4 * (S.L : ℝ) ^ (4 * j) := by rw [pow_mul]; ring
  have key : ((nearB S y').card : ℝ) * (S.L : ℝ) ^ (4 * j) ≤
      (16 * ((S.L : ℝ) + 3) ^ 4 * (S.L : ℝ) ^ 4) * (S.L : ℝ) ^ (4 * j) := by
    calc ((nearB S y').card : ℝ) * (S.L : ℝ) ^ (4 * j) ≤ (S.L : ℝ) ^ 4 * (2 * c : ℝ) ^ 4 := hsum
      _ ≤ (S.L : ℝ) ^ 4 * (16 * ((S.L : ℝ) + 3) ^ 4 * (S.L : ℝ) ^ (4 * j)) := by gcongr
      _ = _ := by ring
  exact le_of_mul_le_mul_right key hpj

/-- **A form supported in the cube about `y'` is the sum of its restrictions to the blocks near `y'`.** -/
lemma sum_blk_restrict {ι : Type*} (y' : Site NF) (f : ι → Site NF → Mat)
    (hf : ∀ i x, 2 * (S.L : ℝ) ^ jj y' < (dinf x y' : ℝ) → f i x = 0) :
    f = fun i x => ∑ w ∈ nearB S y', if x ∈ Blk S.toDomSeq (jj w) w then f i x else 0 := by
  classical
  funext i x
  by_cases hx : (dinf x y' : ℝ) ≤ 2 * (S.L : ℝ) ^ jj y'
  · have hw : bc S.toDomSeq x ∈ nearB S y' := mem_filter.2 ⟨bc_mem_detB S x, x, mem_blk_bc S x, hx⟩
    rw [Finset.sum_eq_single (bc S.toDomSeq x)]
    · rw [if_pos (mem_blk_bc S x)]
    · intro w hwn hne
      rw [if_neg]
      intro hxw
      exact hne ((sc_mem_blk (S := S.toDomSeq) (mem_filter.1 hwn).1 hxw).2.symm)
    · intro h; exact absurd hw h
  · rw [hf i x (not_le.1 hx)]
    simp

/-- A site within `2La_j` of `z` lies at a weighted distance of at most `8L²` from `z` (`SFBHyp.near_dist` without the
hypotheses of the fine model). -/
lemma near_dist' (hRM : 8 * (S.L : ℝ) ^ 2 ≤ RMS) {z z' : Site NF}
    (hz' : (dinf z' z : ℝ) ≤ 2 * (S.L : ℝ) ^ (jj z + 1)) : S.dF z z' ≤ 8 * (S.L : ℝ) ^ 2 := by
  have hL : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
  have hp : (0 : ℝ) < (S.L : ℝ) ^ jj z := by positivity
  have h1 := S.dF_le_near (c := 2 * S.L + 1) (by nlinarith) z z' (by rw [dinf_comm]; rw [pow_succ] at hz'; nlinarith)
  have hd1 : (d1 z z' : ℝ) ≤ 4 * dinf z z' := by exact_mod_cast d1_le_four_dinf S z z'
  refine h1.trans ?_
  have hp1 : (0 : ℝ) < (S.L : ℝ) ^ (jj z - 1) := by positivity
  rw [div_le_iff₀ hp1]
  have hpow : (S.L : ℝ) ^ (jj z + 1) ≤ (S.L : ℝ) ^ 2 * (S.L : ℝ) ^ (jj z - 1) := by
    rw [← pow_add]; exact pow_le_pow_right₀ (by linarith) (by omega)
  rw [dinf_comm] at hd1
  nlinarith

/-- A block near `y'` has its centre within the weighted distance `8L² + 2` of `y'`. -/
lemma dF_nearB (hRM : 8 * (S.L : ℝ) ^ 2 ≤ RMS) {y' w : Site NF} (hw : w ∈ nearB S y') :
    S.dF w y' ≤ 8 * (S.L : ℝ) ^ 2 + 2 := by
  obtain ⟨hwB, z, hz, hzd⟩ := mem_filter.1 hw
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have h1 : S.dF y' z ≤ 8 * (S.L : ℝ) ^ 2 := near_dist' S hRM (hzd.trans (by
    have : (S.L : ℝ) ^ jj y' ≤ (S.L : ℝ) ^ (jj y' + 1) := pow_le_pow_right₀ hL1 (Nat.le_succ _)
    linarith))
  have h2 : S.dF w z ≤ 2 := by
    rw [S.dF_comm, ← (sc_mem_blk (S := S.toDomSeq) hwB hz).2]; exact dF_bc_le S z
  have t := S.dF_triangle w z y'
  rw [S.dF_comm z y'] at t
  linarith

/-- **The Hölder seminorm of a finite sum** is at most the sum of the seminorms. -/
lemma holderNorm_sum_le {ι : Type*} {L k : ℕ} {U : Config N NF} {β : ℝ} (s : Finset ι)
    (f : ι → Site NF → Mat) :
    Transports.holderNorm L k U β (fun (_ : Unit) x => ∑ w ∈ s, f w x) ≤
      ∑ w ∈ s, Transports.holderNorm L k U β (fun (_ : Unit) x => f w x) := by
  refine (Transports.holderNorm_le_iff (Finset.sum_nonneg fun _ _ => Transports.holderNorm_nonneg)).2
    fun i x x' γ hne hd hγ => ?_
  have hfac : (0 : ℝ) ≤ ((Blocks.d1 x x' : ℝ) / (L : ℝ) ^ k) ^ (-β) := by positivity
  calc ((Blocks.d1 x x' : ℝ) / (L : ℝ) ^ k) ^ (-β) * ‖Ad (U.hol γ) (∑ w ∈ s, f w x') - ∑ w ∈ s, f w x‖
      ≤ ((Blocks.d1 x x' : ℝ) / (L : ℝ) ^ k) ^ (-β) * ∑ w ∈ s, ‖Ad (U.hol γ) (f w x') - f w x‖ := by
        refine mul_le_mul_of_nonneg_left ?_ hfac
        rw [Ad_sum, ← Finset.sum_sub_distrib]
        exact norm_sum_le _ _
    _ = ∑ w ∈ s, ((Blocks.d1 x x' : ℝ) / (L : ℝ) ^ k) ^ (-β) * ‖Ad (U.hol γ) (f w x') - f w x‖ := by
        rw [Finset.mul_sum]
    _ ≤ _ := Finset.sum_le_sum fun w _ => Transports.le_holderNorm (f := fun (_ : Unit) x => f w x) () hne hd hγ

end SFBounds
end CoreLean

end
