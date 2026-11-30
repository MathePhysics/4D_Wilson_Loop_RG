/-
`thm:small-field`(v), the source-side difference `∇` in the place of `∇^*` in `eq:propagator-second` and
`eq:propagator-second-holder` (FINDINGS F504).

By `eq:sf-interchange`, `Σ_μD_{𝐔,μ}λ_μ = Σ_μD^*_{𝐔,μ}λ'_μ` with `λ'_μ(z) = -Ad_{𝐔(z, z + e_μ)}λ_μ(z + e_μ)`, which is
supported in the translate of `Δ̃(y')` and so in no cube `Δ̃(·)`. It is split by the partition `ζ_w` of
`lem:block-partition`: `λ' = Σ_{w ∈ W(y')}ζ_wλ'`, where `W(y')` is the set of the points `w` of `𝐁` with a site `z`,
`|z - w|_∞ < a_{j(w)}`, `|z + e_μ - y'|_∞ < a_{j'}` for some `μ`. Each piece is supported in `Δ̃(w)`, is bounded by
`2‖λ‖_∞`, and has a modulus at the scale `j(w)`; the points of `W(y')` have `|j(w) - j'| ≤ 3`, `d(w, y') ≤ 16L² + L`,
and there are at most `N_W = 16(2L³ + 1)⁴L¹²` of them.

* `B_eq_detB`, `zeta_props`: the partition on the fine model;
* `Wset`, `Wset_scale`, `Wset_dist`, `Wset_cube`, `card_blocks_sub`, `card_Wset`;
* `shf` (`λ ↦ λ'` for one component), `shf_decomp`, `pc_supp`, `pc_bound`, `pc_mod`.
-/
import CoreLean.SFHolderSecondBw

open Finset Matrix
open scoped Matrix.Norms.L2Operator Classical

noncomputable section

namespace CoreLean
namespace SFBounds

open Lattices SeqDom Blocks SmallFieldBlocks SFBox SFBox.SeqDomBox SFLocal LocalLaplacian InteriorSchauder
  SmallFieldDecay SmallFieldCoercivity SequenceOperators CompressedInverse PartitionUnity RegularAverages
  AxialStraightLattice BoxGeometry ConcretePairing

variable (S : SeqDom) {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
set_option hygiene false in
local notation "NF" => SequenceAverages.N0 S
set_option hygiene false in
local notation "RMS" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)
set_option quotPrecheck false in
set_option hygiene false in
local notation "jj" => (S.toDomSeq).sc
set_option quotPrecheck false in
set_option hygiene false in
local notation "ζp" => (S.toDomSeq).zeta

/-- The set `𝐁` of `lem:block-partition` is the determining set. -/
lemma B_eq_detB : (S.toDomSeq).B = detB S.toDomSeq := by
  ext y
  rw [Blocks.DomSeq.B, Finset.mem_filter, mem_detB_iff_inLat]
  simp

/-- **`lem:block-partition` on the fine model**, for `RM ≥ 8L²`. -/
lemma zeta_props (hRM8 : 8 * (S.L : ℝ) ^ 2 ≤ RMS) :
    (∀ y ∈ detB S.toDomSeq, ∀ x, 0 ≤ ζp y x ∧ ζp y x ≤ 1) ∧
    (∀ y x, S.L ^ jj y ≤ dinf x y → ζp y x = 0) ∧
    (∀ x, ∑ y ∈ detB S.toDomSeq, ζp y x = 1) ∧
    (∀ y ∈ detB S.toDomSeq, ∀ x x', d1 x x' ≤ S.L ^ jj y →
      |ζp y x - ζp y x'| ≤ 2 ^ 15 * (S.L : ℝ) ^ 2 * d1 x x' / (S.L : ℝ) ^ jj y) := by
  have hRM : ((S.toDomSeq).L : ℝ) ^ 2 ≤ (S.toDomSeq).RM := by
    simp only [toDomSeq_L, toDomSeq_RM]; nlinarith [sq_nonneg (S.L : ℝ)]
  obtain ⟨h1, h2, h3, -, h5⟩ := (S.toDomSeq).block_partition hRM
  rw [B_eq_detB] at h1 h3 h5
  simp only [toDomSeq_L] at h2 h5
  exact ⟨h1, h2, h3, h5⟩

/-- The points of `𝐁` whose piece `ζ_wλ'` can be non-zero for a source supported in `Δ̃(y')`. -/
def Wset (y' : Site NF) : Finset (Site NF) :=
  (detB S.toDomSeq).filter fun w => ∃ μ : Fin 4, ∃ z : Site NF,
    dinf z w < S.L ^ jj w ∧ dinf (z + unit _ μ) y' < S.L ^ jj y'

lemma real_le_two_of_lt {a b : ℕ} (h : a < b) : (a : ℝ) ≤ 2 * (b : ℝ) := by
  have : (a : ℝ) < b := by exact_mod_cast h
  have h0 : (0 : ℝ) ≤ b := Nat.cast_nonneg _
  linarith

/-- The scales of the points of `W(y')`: `|j(w) - j'| ≤ 3`. -/
lemma Wset_scale (hRM8 : 8 * (S.L : ℝ) ^ 2 ≤ RMS) (hRM1 : 1 ≤ S.R * S.L ^ S.mM) {y' w : Site NF}
    (hw : w ∈ Wset S y') : jj w ≤ jj y' + 3 ∧ jj y' ≤ jj w + 3 := by
  obtain ⟨-, μ, z, hz, hz'⟩ := mem_filter.1 hw
  have a1 := near_scale_two S hRM8 (y' := w) (z := z) (by have := real_le_two_of_lt hz; push_cast at this; exact this)
  have a2 := near_scale_two S hRM8 (y' := y') (z := z + unit _ μ)
    (by have := real_le_two_of_lt hz'; push_cast at this; exact this)
  have a3 := S.sc_sub_le hRM1 z μ
  omega

/-- The points of `W(y')` lie at the weighted distance at most `16L² + L` from `y'`. -/
lemma Wset_dist (hRM8 : 8 * (S.L : ℝ) ^ 2 ≤ RMS) (hRM1 : 1 ≤ S.R * S.L ^ S.mM) {y' w : Site NF}
    (hw : w ∈ Wset S y') : S.dF w y' ≤ 16 * (S.L : ℝ) ^ 2 + S.L := by
  obtain ⟨-, μ, z, hz, hz'⟩ := mem_filter.1 hw
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hp : ∀ j : ℕ, (S.L : ℝ) ^ j ≤ (S.L : ℝ) ^ (j + 1) := fun j => pow_le_pow_right₀ hL1 (Nat.le_succ _)
  have h1 : S.dF w z ≤ 8 * (S.L : ℝ) ^ 2 := near_dist' S hRM8 (by
    have : (dinf z w : ℝ) < (S.L : ℝ) ^ jj w := by exact_mod_cast hz
    have := hp (jj w); have : (0 : ℝ) ≤ (S.L : ℝ) ^ jj w := by positivity
    linarith)
  have h2 : S.dF z (z + unit _ μ) ≤ S.L := (dF_unit_le S hRM1 z μ).1
  have h3 : S.dF y' (z + unit _ μ) ≤ 8 * (S.L : ℝ) ^ 2 := near_dist' S hRM8 (by
    have : (dinf (z + unit _ μ) y' : ℝ) < (S.L : ℝ) ^ jj y' := by exact_mod_cast hz'
    have := hp (jj y'); have : (0 : ℝ) ≤ (S.L : ℝ) ^ jj y' := by positivity
    linarith)
  have t1 := S.dF_triangle w z y'
  have t2 := S.dF_triangle z (z + unit _ μ) y'
  rw [S.dF_comm y' _] at h3
  linarith

/-- The blocks of the points of `W(y')` lie in the cube `|x - y'|_∞ < 2a_{j'+3} + a_{j'}`. -/
lemma Wset_cube (hRM8 : 8 * (S.L : ℝ) ^ 2 ≤ RMS) (hRM1 : 1 ≤ S.R * S.L ^ S.mM) {y' w : Site NF}
    (hw : w ∈ Wset S y') : ∀ x ∈ Blk S.toDomSeq (jj w) w, dinf x y' < 2 * S.L ^ (jj y' + 3) + S.L ^ jj y' := by
  intro x hx
  obtain ⟨-, μ, z, hz, hz'⟩ := mem_filter.1 hw
  have hsc := (Wset_scale S hRM8 hRM1 hw).1
  have h1 := dinf_le_half S hx
  have hh := two_half_add_one S.L_odd (jj w)
  have hpw : S.L ^ jj w ≤ S.L ^ (jj y' + 3) := Nat.pow_le_pow_right S.Lpos hsc
  have hu : dinf z (z + unit _ μ) ≤ 1 := by rw [dinf_comm]; exact dinf_add_unit' S z μ
  have t1 := dinf_triangle x w y'
  have t2 := dinf_triangle w z y'
  have t3 := dinf_triangle z (z + unit _ μ) y'
  rw [dinf_comm w z] at t2
  omega

/-- **The number of disjoint blocks in a cube**: blocks of the scales `≥ j₀` inside `|x - y'|_∞ < c` number at most
`(2c)⁴/L^{4j₀}`. -/
lemma card_blocks_sub (Wf : Finset (Site NF)) (hW : ∀ w ∈ Wf, w ∈ detB S.toDomSeq) {j0 c : ℕ}
    (hsc : ∀ w ∈ Wf, j0 ≤ jj w) {y' : Site NF} (hsub : ∀ w ∈ Wf, ∀ x ∈ Blk S.toDomSeq (jj w) w, dinf x y' < c) :
    (Wf.card : ℝ) * (S.L : ℝ) ^ (4 * j0) ≤ (2 * c : ℝ) ^ 4 := by
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hsub' : Wf.biUnion (fun w => Blk S.toDomSeq (jj w) w) ⊆ univ.filter fun x => dinf x y' < c := by
    intro x hx
    obtain ⟨w, hw, hxw⟩ := mem_biUnion.1 hx
    exact mem_filter.2 ⟨mem_univ _, hsub w hw x hxw⟩
  have hdisj : (↑Wf : Set (Site NF)).PairwiseDisjoint (fun w => Blk S.toDomSeq (jj w) w) := by
    intro w hw w' hw' hne
    refine Finset.disjoint_left.2 fun x hx hx' => hne ?_
    rw [← (sc_mem_blk (S := S.toDomSeq) (hW w hw) hx).2, ← (sc_mem_blk (S := S.toDomSeq) (hW w' hw') hx').2]
  have hcard : ∑ w ∈ Wf, ((Blk S.toDomSeq (jj w) w).card : ℝ) ≤ (2 * c : ℝ) ^ 4 := by
    have e : ∑ w ∈ Wf, ((Blk S.toDomSeq (jj w) w).card : ℝ) =
        ((Wf.biUnion (fun w => Blk S.toDomSeq (jj w) w)).card : ℝ) := by
      rw [card_biUnion hdisj]; push_cast; rfl
    rw [e]
    exact (by exact_mod_cast card_le_card hsub' : ((Wf.biUnion (fun w => Blk S.toDomSeq (jj w) w)).card : ℝ) ≤
      ((univ.filter fun x => dinf x y' < c).card : ℝ)).trans (card_near y' c)
  calc (Wf.card : ℝ) * (S.L : ℝ) ^ (4 * j0) = ∑ _w ∈ Wf, (S.L : ℝ) ^ (4 * j0) := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ w ∈ Wf, ((Blk S.toDomSeq (jj w) w).card : ℝ) := by
        refine sum_le_sum fun w hw => ?_
        rw [card_Blk S (hW w hw)]
        exact pow_le_pow_right₀ hL1 (by have := hsc w hw; omega)
    _ ≤ _ := hcard

/-- The bound `N_W` of the number of the points of `W(y')`. -/
def NW (S : SeqDom) : ℝ := 16 * (2 * (S.L : ℝ) ^ 3 + 1) ^ 4 * (S.L : ℝ) ^ 12

/-- **The number of the points of `W(y')`** is at most `N_W = 16(2L³ + 1)⁴L¹²`. -/
lemma card_Wset (hRM8 : 8 * (S.L : ℝ) ^ 2 ≤ RMS) (hRM1 : 1 ≤ S.R * S.L ^ S.mM) (y' : Site NF) :
    ((Wset S y').card : ℝ) ≤ NW S := by
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have h := card_blocks_sub S (Wset S y') (fun w hw => (mem_filter.1 hw).1) (j0 := jj y' - 3)
    (fun w hw => by have := (Wset_scale S hRM8 hRM1 hw).2; omega) (fun w hw => Wset_cube S hRM8 hRM1 hw)
  set j0 := jj y' - 3
  have hj : (S.L : ℝ) ^ jj y' ≤ (S.L : ℝ) ^ 3 * (S.L : ℝ) ^ j0 := by
    rw [← pow_add]; exact pow_le_pow_right₀ hL1 (by omega)
  have hc : ((2 * S.L ^ (jj y' + 3) + S.L ^ jj y' : ℕ) : ℝ) ≤ (2 * (S.L : ℝ) ^ 3 + 1) * (S.L : ℝ) ^ jj y' := by
    push_cast; rw [pow_add]; nlinarith [pow_pos (show (0 : ℝ) < S.L by linarith) (jj y')]
  have hpj : (0 : ℝ) < (S.L : ℝ) ^ (4 * j0) := by positivity
  have h2c : (2 * ((2 * S.L ^ (jj y' + 3) + S.L ^ jj y' : ℕ) : ℝ)) ^ 4 ≤ NW S * (S.L : ℝ) ^ (4 * j0) := by
    have hA : 0 ≤ ((2 * S.L ^ (jj y' + 3) + S.L ^ jj y' : ℕ) : ℝ) := Nat.cast_nonneg _
    calc (2 * ((2 * S.L ^ (jj y' + 3) + S.L ^ jj y' : ℕ) : ℝ)) ^ 4
        ≤ (2 * ((2 * (S.L : ℝ) ^ 3 + 1) * ((S.L : ℝ) ^ 3 * (S.L : ℝ) ^ j0))) ^ 4 := by
          gcongr
          exact hc.trans (mul_le_mul_of_nonneg_left hj (by positivity))
      _ = NW S * (S.L : ℝ) ^ (4 * j0) := by unfold NW; rw [pow_mul]; ring
  have key : ((Wset S y').card : ℝ) * (S.L : ℝ) ^ (4 * j0) ≤ NW S * (S.L : ℝ) ^ (4 * j0) := by
    refine h.trans ?_; push_cast at h2c ⊢; exact h2c
  exact le_of_mul_le_mul_right key hpj

/-! ### The pieces of the shifted source -/

/-- `λ'(z) = -Ad_{𝐔(z, z + e_μ)}λ(z + e_μ)` for one component. -/
def shf (X : Fin 4 → Site NF → Mat) (μ : Fin 4) (f : Site NF → Mat) : Site NF → Mat :=
  fun z => -Ad (cfgX X μ z) (f (z + unit _ μ))

/-- **The decomposition of the shifted source**: for `f` supported in `Δ̃(y')`,
`λ' = Σ_{w ∈ W(y')}ζ_wλ'`. -/
lemma shf_decomp (hRM8 : 8 * (S.L : ℝ) ^ 2 ≤ RMS) (X : Fin 4 → Site NF → Mat) (μ : Fin 4) {y' : Site NF}
    {f : Site NF → Mat} (hf : ∀ x, (S.L : ℝ) ^ jj y' ≤ (dinf x y' : ℝ) → f x = 0) (z : Site NF) :
    shf S X μ f z = ∑ w ∈ Wset S y', ((ζp w z : ℝ) : ℂ) • shf S X μ f z := by
  obtain ⟨-, hz0, hsum, -⟩ := zeta_props S hRM8
  have e1 : shf S X μ f z = ∑ w ∈ detB S.toDomSeq, ((ζp w z : ℝ) : ℂ) • shf S X μ f z := by
    rw [← Finset.sum_smul, ← Complex.ofReal_sum, hsum z, Complex.ofReal_one, one_smul]
  refine e1.trans (Finset.sum_subset (s₁ := Wset S y') (s₂ := detB S.toDomSeq)
    (f := fun w => ((ζp w z : ℝ) : ℂ) • shf S X μ f z) (fun w hw => (mem_filter.1 hw).1) ?_).symm
  intro w hwB hwW
  by_cases h1 : dinf z w < S.L ^ jj w
  · have h2 : ¬ dinf (z + unit _ μ) y' < S.L ^ jj y' := fun h2 => hwW (mem_filter.2 ⟨hwB, μ, z, h1, h2⟩)
    have : f (z + unit _ μ) = 0 := hf _ (by exact_mod_cast not_lt.1 h2)
    have h0 : Ad (cfgX X μ z) (0 : Mat) = 0 := by simpa using Ad_smul (cfgX X μ z) (0 : ℂ) (0 : Mat)
    simp only [shf, this, h0, neg_zero, smul_zero]
  · rw [hz0 w z (not_lt.1 h1)]; simp

/-- The piece `ζ_wλ'` vanishes outside `Δ̃(w)`. -/
lemma pc_supp (hRM8 : 8 * (S.L : ℝ) ^ 2 ≤ RMS) (g : Site NF → Mat) {w : Site NF} (x : Site NF)
    (hx : (S.L : ℝ) ^ jj w ≤ (dinf x w : ℝ)) : ((ζp w x : ℝ) : ℂ) • g x = 0 := by
  obtain ⟨-, hz0, -, -⟩ := zeta_props S hRM8
  rw [hz0 w x (by exact_mod_cast hx)]; simp

variable {S}

/-- The piece `ζ_wλ'` is bounded by `2‖λ‖_∞`. -/
lemma pc_bound (hRM8 : 8 * (S.L : ℝ) ^ 2 ≤ RMS) {X : Fin 4 → Site NF → Mat}
    (hX : ∀ μ x Z, hs (Ad (cfgX X μ x) Z) ≤ 2 * hs Z) (μ : Fin 4) {f : Site NF → Mat} {w : Site NF}
    (hw : w ∈ detB S.toDomSeq) (x : Site NF) :
    hs (((ζp w x : ℝ) : ℂ) • shf S X μ f x) ≤ 2 * hs (f (x + unit _ μ)) := by
  obtain ⟨h01, -, -, -⟩ := zeta_props S hRM8
  rw [hs_smul, Complex.norm_real, Real.norm_of_nonneg (h01 w hw x).1]
  have h1 : hs (shf S X μ f x) ≤ 2 * hs (f (x + unit _ μ)) := by
    unfold shf; rw [SupportCont.hs_neg]; exact hX μ x _
  have := hs_nonneg (shf S X μ f x)
  calc ζp w x * hs (shf S X μ f x) ≤ 1 * hs (shf S X μ f x) :=
        mul_le_mul_of_nonneg_right (h01 w hw x).2 this
    _ ≤ _ := by linarith

lemma d1_add_add (x x' e : Site NF) : d1 (x + e) (x' + e) = d1 x x' := by
  unfold d1; simp only [Pi.add_apply, add_sub_add_right_eq_sub]

/-- The modulus `Λ_w = 2¹⁶L²B + 2L³(Λ_m + 2B) + 16α₁L²B` of a piece. -/
def Lw (S : SeqDom) (α₁ B Λm : ℝ) : ℝ :=
  2 ^ 16 * (S.L : ℝ) ^ 2 * B + 2 * (S.L : ℝ) ^ 3 * (Λm + 2 * B) + 16 * α₁ * (S.L : ℝ) ^ 2 * B

set_option maxHeartbeats 1600000 in
/-- **The modulus of a piece at the scale `j(w)`**: for `f` with `|f| ≤ B` and the modulus `Λ_m` at the exponent
`β ≤ 1` and the scale `j'`, and `w ∈ W(y')`, `|ζ_wλ'(a) - ζ_wλ'(b)| ≤ Λ_w(|a - b|₁/a_{j(w)})^β` for
`|a - b|₁ ≤ a_{j(w)}` (`lem:block-partition` for `ζ_w`; the modulus of `f` at the translated sites, converted by
`(a_{j(w)}/a_{j'})^β ≤ L³`; the transport by `eq:regular-complex` at the scales `≥ j(w) - 1`). -/
lemma pc_mod (hRM8 : 8 * (S.L : ℝ) ^ 2 ≤ RMS) (hRM1 : 1 ≤ S.R * S.L ^ S.mM) (hRML : (S.L : ℝ) < RMS)
    {X : Fin 4 → Site NF → Mat} {α₁ : ℝ} (hXr : RegField S X α₁) (hα0 : 0 ≤ α₁)
    (hX32 : ∀ μ x, ‖X μ x‖ ≤ 1 / 32) (hX : ∀ μ x Z, hs (Ad (cfgX X μ x) Z) ≤ 2 * hs Z) (μ : Fin 4)
    {f : Site NF → Mat} {y' w : Site NF} (hw : w ∈ Wset S y') {B Λm β : ℝ} (hB : 0 ≤ B) (hΛm : 0 ≤ Λm)
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hfb : ∀ x, hs (f x) ≤ B)
    (hfm : ∀ a b, (d1 a b : ℝ) ≤ (S.L : ℝ) ^ jj y' → hs (f a - f b) ≤ Λm * ((d1 a b : ℝ) / (S.L : ℝ) ^ jj y') ^ β)
    (a b : Site NF) (hab : (d1 a b : ℝ) ≤ (S.L : ℝ) ^ jj w) :
    hs (((ζp w a : ℝ) : ℂ) • shf S X μ f a - ((ζp w b : ℝ) : ℂ) • shf S X μ f b) ≤
      Lw S α₁ B Λm * ((d1 a b : ℝ) / (S.L : ℝ) ^ jj w) ^ β := by
  obtain ⟨h01, hz0, -, hzm⟩ := zeta_props S hRM8
  have hwB : w ∈ detB S.toDomSeq := (mem_filter.1 hw).1
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hL0 : (0 : ℝ) < S.L := by linarith
  set c : ℝ := (S.L : ℝ) ^ jj w with hc_def
  have hc : 0 < c := by positivity
  have hLw0 : 0 ≤ Lw S α₁ B Λm := by unfold Lw; positivity
  by_cases hab0 : a = b
  · subst hab0; simp only [sub_self, SupportCont.hs_zero]; positivity
  have hd1 : (1 : ℝ) ≤ d1 a b := by exact_mod_cast Transports.d1_pos hab0
  set q := (d1 a b : ℝ) / c
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q ≤ 1 := by rw [div_le_one hc]; exact hab
  have hqr : q ≤ q ^ β := by
    calc q = q ^ (1 : ℝ) := (Real.rpow_one q).symm
      _ ≤ q ^ β := Real.rpow_le_rpow_of_exponent_ge (by positivity) hq1 hβ1
  have hcq : c⁻¹ ≤ q := by
    rw [show q = (d1 a b : ℝ) * c⁻¹ by simp only [q]; ring]
    exact le_mul_of_one_le_left (by positivity) hd1
  have hr0 : 0 ≤ q ^ β := by positivity
  set ga := shf S X μ f a
  set gb := shf S X μ f b
  have hga : hs ga ≤ 2 * B := by
    simp only [ga, shf]; rw [SupportCont.hs_neg]
    exact (hX μ a _).trans (by linarith [hfb (a + unit _ μ)])
  have e : ((ζp w a : ℝ) : ℂ) • ga - ((ζp w b : ℝ) : ℂ) • gb =
      (((ζp w a - ζp w b : ℝ)) : ℂ) • ga + ((ζp w b : ℝ) : ℂ) • (ga - gb) := by
    push_cast; module
  rw [e]
  refine (hs_add_le _ _).trans ?_
  rw [hs_smul, hs_smul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  -- the cut function
  have hab' : d1 a b ≤ S.L ^ jj w := by
    have h := hab; simp only [hc_def] at h; exact_mod_cast h
  have T1 : |ζp w a - ζp w b| * hs ga ≤ 2 ^ 16 * (S.L : ℝ) ^ 2 * B * q ^ β := by
    have h := hzm w hwB a b hab'
    have h' : |ζp w a - ζp w b| ≤ 2 ^ 15 * (S.L : ℝ) ^ 2 * q := by
      refine h.trans (le_of_eq ?_); simp only [q]; ring
    calc |ζp w a - ζp w b| * hs ga ≤ (2 ^ 15 * (S.L : ℝ) ^ 2 * q) * (2 * B) :=
          mul_le_mul h' hga (hs_nonneg _) (by positivity)
      _ = 2 ^ 16 * (S.L : ℝ) ^ 2 * B * q := by ring
      _ ≤ 2 ^ 16 * (S.L : ℝ) ^ 2 * B * q ^ β := by gcongr
  -- the difference
  have T2 : |ζp w b| * hs (ga - gb) ≤
      (2 * (S.L : ℝ) ^ 3 * (Λm + 2 * B) + 16 * α₁ * (S.L : ℝ) ^ 2 * B) * q ^ β := by
    by_cases hb : ζp w b = 0
    · rw [hb, abs_zero, zero_mul]; positivity
    have hbw : dinf b w < S.L ^ jj w := by
      by_contra hcon; exact hb (hz0 w b (not_lt.1 hcon))
    have haw : (dinf a w : ℝ) ≤ 2 * c := by
      have t := dinf_triangle a b w
      have h1 : dinf a b ≤ d1 a b := dinf_le_d1 a b
      have : dinf a w ≤ 2 * S.L ^ jj w := by omega
      simp only [hc_def]; exact_mod_cast this
    have hbw' : (dinf b w : ℝ) ≤ 2 * c := by
      have := real_le_two_of_lt hbw; push_cast at this; exact this
    have hsa := (near_scale_two S hRM8 (y' := w) haw).1
    have hsb := (near_scale_two S hRM8 (y' := w) hbw').1
    have hXa : ‖X μ a‖ ≤ α₁ * (S.L : ℝ) ^ 2 * c⁻¹ := by
      refine (X_le_base S hRML hXr hα0 μ a).trans ?_
      have : ((S.L : ℝ) ^ jj a)⁻¹ ≤ S.L * c⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ hc, inv_mul_le_iff₀ (by positivity), hc_def, ← pow_succ]
        exact pow_le_pow_right₀ hL1 (by omega)
      calc α₁ * S.L * ((S.L : ℝ) ^ jj a)⁻¹ ≤ α₁ * S.L * (S.L * c⁻¹) := by gcongr
        _ = _ := by ring
    have hXb : ‖X μ b‖ ≤ α₁ * (S.L : ℝ) ^ 2 * c⁻¹ := by
      refine (X_le_base S hRML hXr hα0 μ b).trans ?_
      have : ((S.L : ℝ) ^ jj b)⁻¹ ≤ S.L * c⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ hc, inv_mul_le_iff₀ (by positivity), hc_def, ← pow_succ]
        exact pow_le_pow_right₀ hL1 (by omega)
      calc α₁ * S.L * ((S.L : ℝ) ^ jj b)⁻¹ ≤ α₁ * S.L * (S.L * c⁻¹) := by gcongr
        _ = _ := by ring
    -- the difference of the source at the translated sites
    have hsc := (Wset_scale S hRM8 hRM1 hw).1
    set c' : ℝ := (S.L : ℝ) ^ jj y'
    have hc' : 0 < c' := by positivity
    have hd1' : d1 (b + unit _ μ) (a + unit _ μ) = d1 a b := by rw [d1_add_add, Transports.d1_comm]
    have hconv : ((d1 a b : ℝ) / c') ^ β ≤ (S.L : ℝ) ^ 3 * q ^ β := by
      have ht : c / c' ≤ (S.L : ℝ) ^ 3 := by
        rw [div_le_iff₀ hc', hc_def, ← pow_add]; exact pow_le_pow_right₀ hL1 (by omega)
      have e2 : (d1 a b : ℝ) / c' = q * (c / c') := by simp only [q]; field_simp
      rw [e2, Real.mul_rpow hq0 (by positivity)]
      have h3 : (c / c') ^ β ≤ (S.L : ℝ) ^ 3 := by
        calc (c / c') ^ β ≤ ((S.L : ℝ) ^ 3) ^ β := Real.rpow_le_rpow (by positivity) ht hβ0.le
          _ ≤ ((S.L : ℝ) ^ 3) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ hL1) hβ1
          _ = (S.L : ℝ) ^ 3 := Real.rpow_one _
      calc q ^ β * (c / c') ^ β ≤ q ^ β * (S.L : ℝ) ^ 3 := mul_le_mul_of_nonneg_left h3 hr0
        _ = _ := by ring
    have hfd : hs (f (b + unit _ μ) - f (a + unit _ μ)) ≤ (Λm + 2 * B) * ((d1 a b : ℝ) / c') ^ β := by
      by_cases hn : (d1 a b : ℝ) ≤ c'
      · have := hfm (b + unit _ μ) (a + unit _ μ) (by rw [hd1']; exact hn)
        rw [hd1'] at this
        have : 0 ≤ 2 * B * ((d1 a b : ℝ) / c') ^ β := by positivity
        nlinarith
      · push Not at hn
        have h1 : 1 ≤ ((d1 a b : ℝ) / c') ^ β :=
          Real.one_le_rpow (by rw [le_div_iff₀ hc', one_mul]; exact hn.le) hβ0.le
        have h2 : hs (f (b + unit _ μ) - f (a + unit _ μ)) ≤ 2 * B := by
          rw [sub_eq_add_neg]
          refine (hs_add_le _ _).trans ?_
          rw [SupportCont.hs_neg]; linarith [hfb (b + unit _ μ), hfb (a + unit _ μ)]
        nlinarith
    have edec : ga - gb = Ad (cfgX X μ b) (f (b + unit _ μ) - f (a + unit _ μ)) +
        (Ad (cfgX X μ b) (f (a + unit _ μ)) - Ad (cfgX X μ a) (f (a + unit _ μ))) := by
      simp only [ga, gb, shf, Ad_sub]; abel
    have hP : hs (Ad (cfgX X μ b) (f (a + unit _ μ)) - Ad (cfgX X μ a) (f (a + unit _ μ))) ≤
        8 * (2 * α₁ * (S.L : ℝ) ^ 2 * q ^ β) * B := by
      have h := hs_Ad_exp_sub_Ad_exp_le (hX32 μ a) (hX32 μ b) (f (a + unit _ μ))
      refine h.trans ?_
      have hXd : ‖X μ b - X μ a‖ ≤ 2 * α₁ * (S.L : ℝ) ^ 2 * q ^ β := by
        refine (norm_sub_le _ _).trans ?_
        have : α₁ * (S.L : ℝ) ^ 2 * c⁻¹ ≤ α₁ * (S.L : ℝ) ^ 2 * q ^ β :=
          mul_le_mul_of_nonneg_left (hcq.trans hqr) (by positivity)
        linarith
      exact mul_le_mul (by gcongr) (hfb _) (hs_nonneg _) (by positivity)
    have hgd : hs (ga - gb) ≤ (2 * (S.L : ℝ) ^ 3 * (Λm + 2 * B) + 16 * α₁ * (S.L : ℝ) ^ 2 * B) * q ^ β := by
      rw [edec]
      refine (hs_add_le _ _).trans ?_
      have h1 := (hX μ b (f (b + unit _ μ) - f (a + unit _ μ))).trans
        (mul_le_mul_of_nonneg_left (hfd.trans (mul_le_mul_of_nonneg_left hconv (by positivity))) (by norm_num))
      nlinarith
    have hbb : |ζp w b| ≤ 1 := by rw [abs_of_nonneg (h01 w hwB b).1]; exact (h01 w hwB b).2
    calc |ζp w b| * hs (ga - gb) ≤ 1 * hs (ga - gb) := mul_le_mul_of_nonneg_right hbb (hs_nonneg _)
      _ ≤ _ := by linarith
  calc |ζp w a - ζp w b| * hs ga + |ζp w b| * hs (ga - gb)
      ≤ 2 ^ 16 * (S.L : ℝ) ^ 2 * B * q ^ β +
        (2 * (S.L : ℝ) ^ 3 * (Λm + 2 * B) + 16 * α₁ * (S.L : ℝ) ^ 2 * B) * q ^ β := add_le_add T1 T2
    _ = Lw S α₁ B Λm * q ^ β := by unfold Lw; ring

variable (S)

/-- `D_{𝐔,μ}h = D^*_{𝐔,μ}λ'` at the spacing `a` (`eq:sf-interchange`). -/
lemma Dfw_eq_Dbw_shf (a : ℂ) (X : Fin 4 → Site NF → Mat) (μ : Fin 4) (h : Site NF → Mat) :
    Dfw a (cfgX X) μ h = Dbw a (cfgX X) μ (shf S X μ h) := by
  rw [Dfw_scale, Dbw_scale, Dfw_eq_Dbw S]; rfl

/-- The forward difference of a finite sum of `0`-forms. -/
lemma Dfw_sum (a : ℂ) (U : Config N NF) (ν : Fin 4) {ι : Type*} (s : Finset ι) (g : ι → Site NF → Mat) :
    Dfw a U ν (∑ w ∈ s, g w) = ∑ w ∈ s, Dfw a U ν (g w) := by
  funext x
  simp only [Dfw, Finset.sum_apply, Ad_sum, ← Finset.sum_sub_distrib, Finset.smul_sum]

lemma C2nd_nonneg {δ Cs CN α₁ β : ℝ} (hδ : 0 ≤ δ) (hCs : 0 ≤ Cs) (hCN : 0 ≤ CN) (hα : 0 ≤ α₁) (hβ0 : 0 < β)
    (hβ1 : β < 1) (m : ℕ) : 0 ≤ SFBHyp.C2nd S N m δ Cs CN α₁ β := by
  obtain ⟨hC2, -, -⟩ := consts_nonneg S hδ hCs hCN hα
  have hKb : 0 ≤ Ksfb CN β := by unfold Ksfb; have := KH_ge β hβ1; have := KD_ge β hβ0 hβ1; positivity
  have hCTh : 0 ≤ CTh S δ Cs := by
    unfold CTh CF; have : 0 ≤ (S.toContSeq).c1 (1 / 2) δ := by unfold Summation.ContSeq.c1; positivity
    positivity
  unfold SFBHyp.C2nd; positivity

set_option maxHeartbeats 3200000 in
/-- **`thm:small-field`(v), `eq:propagator-second` with the source-side `∇` in the place of `∇^*`, on the torus**:
for `λ = (λ_μ)` supported in `Δ̃(y')` with `|λ| ≤ G_b` and the modulus `Λ_m` at the exponent `β ≤ 1/2` and the scale
`j'`, and `x ∈ Δ(y)`, with the differences at the spacing `a₀`,
`|(D_{𝐔,ν}G'Σ_μD_{𝐔,μ}λ_μ)(x)| ≤ N_WC₂ₙe^{(7/8)δ(16L² + L)}e^{-(7/8)δd(y, y')}(Λ_w + 2G_b)` (FINDINGS F504:
`Dfw_eq_Dbw_shf`, the pieces `ζ_wλ'` of `shf_decomp`, `Gp_second_torus` for each). -/
theorem Gp_second_fw_torus (h₀ : ℕ) (hh₀ : 1 ≤ h₀) [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) :
    ∃ c : ℝ, 0 < c ∧ ∀ S : SeqDom, SequenceAverages.hS S = h₀ → ∀ (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
      (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l)
      (hGG : G.carrier ≤ G.complexified)
      {X : Fin 4 → Site NF → Matrix (Fin N) (Fin N) ℂ} {α₁ η δ : ℝ}
      (H : ScalarHyp S X α₁ (Wf S (cfgX X)) η Set.univ δ)
      (hRMb : (S.toContSeq).r1 (1 / 2) (1 / 32 * δ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
      (hRMs4 : 32 * Real.log S.L / (1 / 4 * δ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
      (hsmallT : CTd S N δ α₁ η * (S.toContSeq).c1 (1 / 2) (1 / 32 * δ) ≤ ((9 / 32) ^ 4 / (864 + 4 * N)) ^ 2 / 4)
      (hXc : ∀ μ x, X μ x ∈ G.lieC) (hαc : α₁ * S.L < c)
      {y y' x : Site NF} (hy : y ∈ detB S.toDomSeq) (hy' : y' ∈ detB S.toDomSeq)
      (hx : x ∈ Blk S.toDomSeq (jj y) y) {lam : Fin 4 → Site NF → Matrix (Fin N) (Fin N) ℂ} {Gb Λm β : ℝ}
      (hGb : 0 ≤ Gb) (hΛm : 0 ≤ Λm) (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 2)
      (hsupp : ∀ μ x', (S.L : ℝ) ^ jj y' ≤ (dinf x' y' : ℝ) → lam μ x' = 0) (hbd : ∀ μ x', hs (lam μ x') ≤ Gb)
      (hmod : ∀ μ (a b : Site NF), (d1 a b : ℝ) ≤ (S.L : ℝ) ^ jj y' →
        hs (lam μ a - lam μ b) ≤ Λm * ((d1 a b : ℝ) / (S.L : ℝ) ^ jj y') ^ β) (ν : Fin 4),
      hs (Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν (SequenceOperators.Gp S hG (fun _ => True)
          (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 Set.univ
            (fun z => ∑ μ, Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) μ (lam μ) z)) x) ≤
        NW S * (SFBHyp.C2nd S N 1 δ (Csc S N) (4 * N * (S.L : ℝ) ^ 4) α₁ β *
          (Real.exp (7 / 8 * δ * (16 * (S.L : ℝ) ^ 2 + S.L)) * Real.exp (-(7 / 8 * δ * S.dF y y'))) *
            (Lw S α₁ Gb Λm + 2 * Gb)) := by
  obtain ⟨c, hc, h⟩ := Gp_second_torus h₀ hh₀ G hGc hG
  refine ⟨c, hc, fun S hSL hRM hn hGG X α₁ η δ H hRMb hRMs4 hsmallT hXc hαc y y' x hy hy' hx lam Gb Λm β hGb hΛm hβ0 hβ1
    hsupp hbd hmod ν => ?_⟩
  subst hSL
  have hRM1 : 1 ≤ S.R * S.L ^ S.mM := by have := Nat.one_le_pow S.mM S.L S.Lpos; nlinarith [S.one_le_R]
  have hL0 : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have hRML : (S.L : ℝ) < RMS := by linarith
  have hδ := H.hδ0
  set a0c : ℂ := ((SequenceAverages.a0 S : ℝ) : ℂ)
  set P : Site NF → Fin 4 → Site NF → Mat := fun w μ z => ((ζp w z : ℝ) : ℂ) • shf S X μ (lam μ) z with hP
  have hA : (fun μ => shf S X μ (lam μ)) = ∑ w ∈ Wset S y', P w := by
    funext μ z
    rw [Finset.sum_apply, Finset.sum_apply]
    exact shf_decomp S H.hRM8 X μ (hsupp μ) z
  have hsrc : (fun z => ∑ μ, Dfw a0c (cfgX X) μ (lam μ) z) =
      SequenceOperators.Ds1L a0c (cfgX X) (fun μ => shf S X μ (lam μ)) := by
    funext z
    simp only [SequenceOperators.Ds1L_apply, Ds1, Dfw_eq_Dbw_shf S]
  rw [hsrc, hA, map_sum, map_sum, Dfw_sum, Finset.sum_apply]
  refine (RegularAverages.hs_sum_le _ _).trans ?_
  have hLw0 : 0 ≤ Lw S α₁ Gb Λm := by unfold Lw; have := H.hα0; positivity
  have hC0 : 0 ≤ SFBHyp.C2nd S N 1 δ (Csc S N) (4 * N * (S.L : ℝ) ^ 4) α₁ β :=
    C2nd_nonneg S hδ.le (by unfold Csc; positivity) (by positivity) H.hα0 hβ0 (by linarith) 1
  set T := SFBHyp.C2nd S N 1 δ (Csc S N) (4 * N * (S.L : ℝ) ^ 4) α₁ β *
    (Real.exp (7 / 8 * δ * (16 * (S.L : ℝ) ^ 2 + S.L)) * Real.exp (-(7 / 8 * δ * S.dF y y'))) *
      (Lw S α₁ Gb Λm + 2 * Gb)
  have hpiece : ∀ w ∈ Wset S y', hs (Dfw a0c (cfgX X) ν (SequenceOperators.Gp S hG (fun _ => True)
      (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 Set.univ
        (SequenceOperators.Ds1L a0c (cfgX X) (P w))) x) ≤ T := by
    intro w hw
    have hwB : w ∈ detB S.toDomSeq := (mem_filter.1 hw).1
    have hb := h S rfl hRM hn hGG H hRMb hRMs4 hsmallT hXc hαc hy hwB hx (lam := P w) (Gb := 2 * Gb)
      (Λm := Lw S α₁ Gb Λm) (by positivity) hLw0 hβ0 hβ1
      (fun μ x' hx' => pc_supp S H.hRM8 _ x' hx')
      (fun μ x' => (pc_bound H.hRM8 (fun μ x Z => H.hs_Ad_fw μ x Z) μ hwB x').trans
        (by linarith [hbd μ (x' + unit _ μ)]))
      (fun μ a b hab => pc_mod H.hRM8 hRM1 hRML H.hX H.hα0 (fun μ x => H.normX_le μ x)
        (fun μ x Z => H.hs_Ad_fw μ x Z) μ hw hGb hΛm hβ0 (by linarith) (hbd μ) (hmod μ) a b hab) ν
    refine hb.trans ?_
    have hd := Wset_dist S H.hRM8 hRM1 hw
    have t := S.dF_triangle y w y'
    have hE : Real.exp (-(7 / 8 * δ * S.dF y w)) ≤
        Real.exp (7 / 8 * δ * (16 * (S.L : ℝ) ^ 2 + S.L)) * Real.exp (-(7 / 8 * δ * S.dF y y')) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by nlinarith)
    simp only [T]
    have : 0 ≤ Lw S α₁ Gb Λm + 2 * Gb := by positivity
    gcongr
  have hT0 : 0 ≤ T := by simp only [T]; positivity
  calc ∑ w ∈ Wset S y', hs (Dfw a0c (cfgX X) ν (SequenceOperators.Gp S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 Set.univ
          (SequenceOperators.Ds1L a0c (cfgX X) (P w))) x)
      ≤ ∑ _w ∈ Wset S y', T := Finset.sum_le_sum hpiece
    _ = ((Wset S y').card : ℝ) * T := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ NW S * T := mul_le_mul_of_nonneg_right (card_Wset S H.hRM8 hRM1 y') hT0

lemma K2h_nonneg {δ α₁ β : ℝ} (hδ : 0 ≤ δ) (hα : 0 ≤ α₁) (hβ0 : 0 < β) (hβ1 : β < 1) : 0 ≤ K2h S N δ α₁ β := by
  have hcs : 0 ≤ Csc S N := by unfold Csc; positivity
  obtain ⟨hC2, -, -⟩ := consts_nonneg S hδ hcs (by positivity : (0 : ℝ) ≤ 4 * N * (S.L : ℝ) ^ 4) hα
  have hβ' : 0 < min β (1 / 2) := lt_min hβ0 (by norm_num)
  have hKb : 0 ≤ Ksfb (4 * N * (S.L : ℝ) ^ 4) β := by
    unfold Ksfb; have := KH_ge β hβ1; have := KD_ge β hβ0 hβ1; positivity
  have hKb' : 0 ≤ Ksfb (4 * N * (S.L : ℝ) ^ 4) (min β (1 / 2)) := by
    unfold Ksfb; have := KH_ge (min β (1 / 2)) (by have := min_le_right β (1 / 2); linarith)
    have := KD_ge (min β (1 / 2)) hβ' (by have := min_le_right β (1 / 2); linarith); positivity
  have hCTh : 0 ≤ CTh S δ (Csc S N) := by
    unfold CTh CF; have : 0 ≤ (S.toContSeq).c1 (1 / 2) δ := by unfold Summation.ContSeq.c1; positivity
    positivity
  unfold K2h; positivity

/-- The pieces of the source and the identity `Σ_μD_{𝐔,μ}λ_μ = Σ_{w ∈ W(y')}Σ_μD^*_{𝐔,μ}(ζ_wλ')_μ` for `G'`. -/
lemma src_fw_decomp (hRM8 : 8 * (S.L : ℝ) ^ 2 ≤ RMS) (a : ℂ) (X : Fin 4 → Site NF → Mat) {y' : Site NF}
    {lam : Fin 4 → Site NF → Mat} (hsupp : ∀ μ x', (S.L : ℝ) ^ jj y' ≤ (dinf x' y' : ℝ) → lam μ x' = 0) :
    (fun z => ∑ μ, Dfw a (cfgX X) μ (lam μ) z) = ∑ w ∈ Wset S y',
      SequenceOperators.Ds1L a (cfgX X) (fun μ z => ((ζp w z : ℝ) : ℂ) • shf S X μ (lam μ) z) := by
  have hA : (fun μ => shf S X μ (lam μ)) = ∑ w ∈ Wset S y', fun μ z => ((ζp w z : ℝ) : ℂ) • shf S X μ (lam μ) z := by
    funext μ z
    rw [Finset.sum_apply, Finset.sum_apply]
    exact shf_decomp S hRM8 X μ (hsupp μ) z
  have hsrc : (fun z => ∑ μ, Dfw a (cfgX X) μ (lam μ) z) =
      SequenceOperators.Ds1L a (cfgX X) (fun μ => shf S X μ (lam μ)) := by
    funext z
    simp only [SequenceOperators.Ds1L_apply, Ds1, Dfw_eq_Dbw_shf S]
  rw [hsrc, hA, map_sum]

set_option maxHeartbeats 3200000 in
/-- **`thm:small-field`(v), `eq:propagator-second-holder` with the source-side `∇` in the place of `∇^*`, on the
torus**: `‖ζD_{𝐔,ν}G'Σ_μD_{𝐔,μ}λ_μ‖_β ≤ N_W·N(a_k/a_j)^β(Z_β + Z_∞)K₂e^{(7/8)δ(16L² + L)}e^{-(7/8)δd(y, y')}
(Λ_w + 2G_b)` (FINDINGS F504; `src_fw_decomp`, `Gp_holder_second_torus` for each piece). -/
theorem Gp_holder_second_fw_torus (h₀ : ℕ) (hh₀ : 1 ≤ h₀) [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) :
    ∃ c : ℝ, 0 < c ∧ ∀ S : SeqDom, SequenceAverages.hS S = h₀ → ∀ (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
      (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l)
      (hGG : G.carrier ≤ G.complexified)
      {X : Fin 4 → Site NF → Matrix (Fin N) (Fin N) ℂ} {α₁ η δ : ℝ}
      (H : ScalarHyp S X α₁ (Wf S (cfgX X)) η Set.univ δ)
      (hRMb : (S.toContSeq).r1 (1 / 2) (1 / 32 * δ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
      (hRMs4 : 32 * Real.log S.L / (1 / 4 * δ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
      (hsmallT : CTd S N δ α₁ η * (S.toContSeq).c1 (1 / 2) (1 / 32 * δ) ≤ ((9 / 32) ^ 4 / (864 + 4 * N)) ^ 2 / 4)
      (hXc : ∀ μ x, X μ x ∈ G.lieC) (hαc : α₁ * S.L < c)
      {y y' : Site NF} (hy' : y' ∈ detB S.toDomSeq) {lam : Fin 4 → Site NF → Matrix (Fin N) (Fin N) ℂ}
      {Γ Λm β : ℝ} (hΓ : 0 ≤ Γ) (hΛm : 0 ≤ Λm) (hβ0 : 0 < β) (hβ1 : β < 1)
      (hsupp : ∀ μ x', (S.L : ℝ) ^ jj y' ≤ (dinf x' y' : ℝ) → lam μ x' = 0) (hbd : ∀ μ x', hs (lam μ x') ≤ Γ)
      (hmod : ∀ μ (a b : Site NF), (d1 a b : ℝ) ≤ (S.L : ℝ) ^ jj y' →
        hs (lam μ a - lam μ b) ≤ Λm * ((d1 a b : ℝ) / (S.L : ℝ) ^ jj y') ^ β)
      (ζ : Site NF → ℝ) {Zβ Zi : ℝ} (hZβ : 0 ≤ Zβ) (hZi : 0 ≤ Zi)
      (hζs : ∀ x, (S.L : ℝ) ^ jj y ≤ (dinf x y : ℝ) → ζ x = 0) (hζb : ∀ x, |ζ x| ≤ Zi)
      (hζm : ∀ x x', (d1 x x' : ℝ) ≤ (S.L : ℝ) ^ jj y → |ζ x - ζ x'| ≤ Zβ * ((d1 x x' : ℝ) / (S.L : ℝ) ^ jj y) ^ β)
      (ν : Fin 4),
      Transports.holderNorm S.L S.k SmallPlaquettes.triv β (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) •
          Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν (SequenceOperators.Gp S hG (fun _ => True)
            (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 Set.univ
              (fun z => ∑ μ, Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) μ (lam μ) z)) x) ≤
        NW S * (N * (((S.L : ℝ) ^ S.k / (S.L : ℝ) ^ jj y) ^ β * ((Zβ + Zi) *
          (K2h S N δ α₁ β * (Real.exp (7 / 8 * δ * (16 * (S.L : ℝ) ^ 2 + S.L)) *
            Real.exp (-(7 / 8 * δ * S.dF y y'))) * (Lw S α₁ Γ Λm + 2 * Γ))))) := by
  obtain ⟨c, hc, h⟩ := Gp_holder_second_torus h₀ hh₀ G hGc hG
  refine ⟨c, hc, fun S hSL hRM hn hGG X α₁ η δ H hRMb hRMs4 hsmallT hXc hαc y y' hy' lam Γ Λm β hΓ hΛm hβ0 hβ1 hsupp hbd
    hmod ζ Zβ Zi hZβ hZi hζs hζb hζm ν => ?_⟩
  subst hSL
  have hRM1 : 1 ≤ S.R * S.L ^ S.mM := by have := Nat.one_le_pow S.mM S.L S.Lpos; nlinarith [S.one_le_R]
  have hL0 : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have hRML : (S.L : ℝ) < RMS := by linarith
  have hδ := H.hδ0
  set a0c : ℂ := ((SequenceAverages.a0 S : ℝ) : ℂ)
  set P : Site NF → Fin 4 → Site NF → Mat := fun w μ z => ((ζp w z : ℝ) : ℂ) • shf S X μ (lam μ) z with hP
  rw [src_fw_decomp S H.hRM8 a0c X hsupp, map_sum, Dfw_sum]
  simp only [Finset.sum_apply, Finset.smul_sum]
  refine (holderNorm_sum_le S _ _).trans ?_
  have hLw0 : 0 ≤ Lw S α₁ Γ Λm := by unfold Lw; have := H.hα0; positivity
  have hK0 := K2h_nonneg S (N := N) hδ.le H.hα0 hβ0 hβ1
  set T := N * (((S.L : ℝ) ^ S.k / (S.L : ℝ) ^ jj y) ^ β * ((Zβ + Zi) *
    (K2h S N δ α₁ β * (Real.exp (7 / 8 * δ * (16 * (S.L : ℝ) ^ 2 + S.L)) *
      Real.exp (-(7 / 8 * δ * S.dF y y'))) * (Lw S α₁ Γ Λm + 2 * Γ))))
  have hpiece : ∀ w ∈ Wset S y', Transports.holderNorm S.L S.k SmallPlaquettes.triv β
      (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • Dfw a0c (cfgX X) ν (SequenceOperators.Gp S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 Set.univ
          (SequenceOperators.Ds1L a0c (cfgX X) (P w))) x) ≤ T := by
    intro w hw
    have hwB : w ∈ detB S.toDomSeq := (mem_filter.1 hw).1
    have hb := h S rfl hRM hn hGG H hRMb hRMs4 hsmallT hXc hαc hwB (lam := P w) (Γ := 2 * Γ)
      (Λm := Lw S α₁ Γ Λm) (by positivity) hLw0 hβ0 hβ1
      (fun μ x' hx' => pc_supp S H.hRM8 _ x' hx')
      (fun μ x' => (pc_bound H.hRM8 (fun μ x Z => H.hs_Ad_fw μ x Z) μ hwB x').trans
        (by linarith [hbd μ (x' + unit _ μ)]))
      (fun μ a b hab => pc_mod H.hRM8 hRM1 hRML H.hX H.hα0 (fun μ x => H.normX_le μ x)
        (fun μ x Z => H.hs_Ad_fw μ x Z) μ hw hΓ hΛm hβ0 hβ1.le (hbd μ) (hmod μ) a b hab) ζ hZβ hZi hζs hζb hζm ν
    refine hb.trans ?_
    have hd := Wset_dist S H.hRM8 hRM1 hw
    have t := S.dF_triangle y w y'
    have hE : Real.exp (-(7 / 8 * δ * S.dF y w)) ≤
        Real.exp (7 / 8 * δ * (16 * (S.L : ℝ) ^ 2 + S.L)) * Real.exp (-(7 / 8 * δ * S.dF y y')) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by nlinarith)
    have : 0 ≤ Lw S α₁ Γ Λm + 2 * Γ := by positivity
    simp only [T]
    gcongr
  have hT0 : 0 ≤ T := by simp only [T]; positivity
  refine (Finset.sum_le_sum hpiece).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (card_Wset S H.hRM8 hRM1 y') hT0


set_option maxHeartbeats 1600000 in
/-- **`thm:small-field`(v), `eq:propagator-second` with `∇^*` on the left and `∇` on the source, on the torus**
(`Gp_second_fw_torus` at `x - e_ν`, `bw_of_fw_hs`). -/
theorem Gp_second_bwfw_torus (h₀ : ℕ) (hh₀ : 1 ≤ h₀) [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) :
    ∃ c : ℝ, 0 < c ∧ ∀ S : SeqDom, SequenceAverages.hS S = h₀ → ∀ (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
      (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l)
      (hGG : G.carrier ≤ G.complexified)
      {X : Fin 4 → Site NF → Matrix (Fin N) (Fin N) ℂ} {α₁ η δ : ℝ}
      (H : ScalarHyp S X α₁ (Wf S (cfgX X)) η Set.univ δ)
      (hRMb : (S.toContSeq).r1 (1 / 2) (1 / 32 * δ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
      (hRMs4 : 32 * Real.log S.L / (1 / 4 * δ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
      (hsmallT : CTd S N δ α₁ η * (S.toContSeq).c1 (1 / 2) (1 / 32 * δ) ≤ ((9 / 32) ^ 4 / (864 + 4 * N)) ^ 2 / 4)
      (hXc : ∀ μ x, X μ x ∈ G.lieC) (hαc : α₁ * S.L < c)
      {y y' x : Site NF} (hy : y ∈ detB S.toDomSeq) (hy' : y' ∈ detB S.toDomSeq)
      (hx : x ∈ Blk S.toDomSeq (jj y) y) {lam : Fin 4 → Site NF → Matrix (Fin N) (Fin N) ℂ} {Gb Λm β : ℝ}
      (hGb : 0 ≤ Gb) (hΛm : 0 ≤ Λm) (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 2)
      (hsupp : ∀ μ x', (S.L : ℝ) ^ jj y' ≤ (dinf x' y' : ℝ) → lam μ x' = 0) (hbd : ∀ μ x', hs (lam μ x') ≤ Gb)
      (hmod : ∀ μ (a b : Site NF), (d1 a b : ℝ) ≤ (S.L : ℝ) ^ jj y' →
        hs (lam μ a - lam μ b) ≤ Λm * ((d1 a b : ℝ) / (S.L : ℝ) ^ jj y') ^ β) (ν : Fin 4),
      hs (Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν (SequenceOperators.Gp S hG (fun _ => True)
          (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 Set.univ
            (fun z => ∑ μ, Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) μ (lam μ) z)) x) ≤
        2 * Real.exp (7 / 8 * δ * (S.L + 4)) * (NW S * SFBHyp.C2nd S N 1 δ (Csc S N) (4 * N * (S.L : ℝ) ^ 4) α₁ β *
          Real.exp (7 / 8 * δ * (16 * (S.L : ℝ) ^ 2 + S.L)) * (Lw S α₁ Gb Λm + 2 * Gb)) *
            Real.exp (-(7 / 8 * δ * S.dF y y')) := by
  obtain ⟨c, hc, h⟩ := Gp_second_fw_torus h₀ hh₀ G hGc hG
  refine ⟨c, hc, fun S hSL hRM hn hGG X α₁ η δ H hRMb hRMs4 hsmallT hXc hαc y y' x hy hy' hx lam Gb Λm β hGb hΛm hβ0 hβ1
    hsupp hbd hmod ν => ?_⟩
  subst hSL
  have hRM1 : 1 ≤ S.R * S.L ^ S.mM := by have := Nat.one_le_pow S.mM S.L S.Lpos; nlinarith [S.one_le_R]
  exact bw_of_fw_hs S hRM1 H.hδ0.le _ (cfgX X) (fun μ x Z => H.hs_Ad_bw μ x Z) _ ν
    (fun y₁ hy₁ x₁ hx₁ => (h S rfl hRM hn hGG H hRMb hRMs4 hsmallT hXc hαc hy₁ hy' hx₁ hGb hΛm hβ0 hβ1 hsupp hbd hmod
      ν).trans (le_of_eq (by ring))) hy hx

/-- The backward difference of a finite sum of `0`-forms. -/
lemma Dbw_sum (a : ℂ) (U : Config N NF) (ν : Fin 4) {ι : Type*} (s : Finset ι) (g : ι → Site NF → Mat) :
    Dbw a U ν (∑ w ∈ s, g w) = ∑ w ∈ s, Dbw a U ν (g w) := by
  funext x
  simp only [Dbw, Finset.sum_apply, Ad_sum, ← Finset.sum_sub_distrib, Finset.smul_sum]

set_option maxHeartbeats 3200000 in
/-- **`thm:small-field`(v), `eq:propagator-second-holder` with `∇^*` on the left and `∇` on the source, on the
torus** (`(2 + 8α₁L²)` times the bound of `Gp_holder_second_fw_torus`; `Gp_holder_second_bw_torus` for each piece): `‖ζD_{𝐔,ν}G'Σ_μD_{𝐔,μ}λ_μ‖_β ≤ N_W·N(a_k/a_j)^β(Z_β + Z_∞)K₂e^{(7/8)δ(16L² + L)}e^{-(7/8)δd(y, y')}
(Λ_w + 2G_b)` (FINDINGS F504; `src_fw_decomp`, `Gp_holder_second_torus` for each piece). -/
theorem Gp_holder_second_bwfw_torus (h₀ : ℕ) (hh₀ : 1 ≤ h₀) [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) :
    ∃ c : ℝ, 0 < c ∧ ∀ S : SeqDom, SequenceAverages.hS S = h₀ → ∀ (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
      (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l)
      (hGG : G.carrier ≤ G.complexified)
      {X : Fin 4 → Site NF → Matrix (Fin N) (Fin N) ℂ} {α₁ η δ : ℝ}
      (H : ScalarHyp S X α₁ (Wf S (cfgX X)) η Set.univ δ)
      (hRMb : (S.toContSeq).r1 (1 / 2) (1 / 32 * δ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
      (hRMs4 : 32 * Real.log S.L / (1 / 4 * δ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
      (hsmallT : CTd S N δ α₁ η * (S.toContSeq).c1 (1 / 2) (1 / 32 * δ) ≤ ((9 / 32) ^ 4 / (864 + 4 * N)) ^ 2 / 4)
      (hXc : ∀ μ x, X μ x ∈ G.lieC) (hαc : α₁ * S.L < c)
      {y y' : Site NF} (hy' : y' ∈ detB S.toDomSeq) {lam : Fin 4 → Site NF → Matrix (Fin N) (Fin N) ℂ}
      {Γ Λm β : ℝ} (hΓ : 0 ≤ Γ) (hΛm : 0 ≤ Λm) (hβ0 : 0 < β) (hβ1 : β < 1)
      (hsupp : ∀ μ x', (S.L : ℝ) ^ jj y' ≤ (dinf x' y' : ℝ) → lam μ x' = 0) (hbd : ∀ μ x', hs (lam μ x') ≤ Γ)
      (hmod : ∀ μ (a b : Site NF), (d1 a b : ℝ) ≤ (S.L : ℝ) ^ jj y' →
        hs (lam μ a - lam μ b) ≤ Λm * ((d1 a b : ℝ) / (S.L : ℝ) ^ jj y') ^ β)
      (ζ : Site NF → ℝ) {Zβ Zi : ℝ} (hZβ : 0 ≤ Zβ) (hZi : 0 ≤ Zi)
      (hζs : ∀ x, (S.L : ℝ) ^ jj y ≤ (dinf x y : ℝ) → ζ x = 0) (hζb : ∀ x, |ζ x| ≤ Zi)
      (hζm : ∀ x x', (d1 x x' : ℝ) ≤ (S.L : ℝ) ^ jj y → |ζ x - ζ x'| ≤ Zβ * ((d1 x x' : ℝ) / (S.L : ℝ) ^ jj y) ^ β)
      (ν : Fin 4),
      Transports.holderNorm S.L S.k SmallPlaquettes.triv β (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) •
          Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν (SequenceOperators.Gp S hG (fun _ => True)
            (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 Set.univ
              (fun z => ∑ μ, Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) μ (lam μ) z)) x) ≤
        NW S * ((2 + 8 * α₁ * (S.L : ℝ) ^ 2) * (N * (((S.L : ℝ) ^ S.k / (S.L : ℝ) ^ jj y) ^ β * ((Zβ + Zi) *
          (K2h S N δ α₁ β * (Real.exp (7 / 8 * δ * (16 * (S.L : ℝ) ^ 2 + S.L)) *
            Real.exp (-(7 / 8 * δ * S.dF y y'))) * (Lw S α₁ Γ Λm + 2 * Γ)))))) := by
  obtain ⟨c, hc, h⟩ := Gp_holder_second_bw_torus h₀ hh₀ G hGc hG
  refine ⟨c, hc, fun S hSL hRM hn hGG X α₁ η δ H hRMb hRMs4 hsmallT hXc hαc y y' hy' lam Γ Λm β hΓ hΛm hβ0 hβ1 hsupp hbd
    hmod ζ Zβ Zi hZβ hZi hζs hζb hζm ν => ?_⟩
  subst hSL
  have hRM1 : 1 ≤ S.R * S.L ^ S.mM := by have := Nat.one_le_pow S.mM S.L S.Lpos; nlinarith [S.one_le_R]
  have hL0 : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have hRML : (S.L : ℝ) < RMS := by linarith
  have hδ := H.hδ0
  set a0c : ℂ := ((SequenceAverages.a0 S : ℝ) : ℂ)
  set P : Site NF → Fin 4 → Site NF → Mat := fun w μ z => ((ζp w z : ℝ) : ℂ) • shf S X μ (lam μ) z with hP
  rw [src_fw_decomp S H.hRM8 a0c X hsupp, map_sum, Dbw_sum]
  simp only [Finset.sum_apply, Finset.smul_sum]
  refine (holderNorm_sum_le S _ _).trans ?_
  have hLw0 : 0 ≤ Lw S α₁ Γ Λm := by unfold Lw; have := H.hα0; positivity
  have hK0 := K2h_nonneg S (N := N) hδ.le H.hα0 hβ0 hβ1
  have hα := H.hα0
  set T := (2 + 8 * α₁ * (S.L : ℝ) ^ 2) * (N * (((S.L : ℝ) ^ S.k / (S.L : ℝ) ^ jj y) ^ β * ((Zβ + Zi) *
    (K2h S N δ α₁ β * (Real.exp (7 / 8 * δ * (16 * (S.L : ℝ) ^ 2 + S.L)) *
      Real.exp (-(7 / 8 * δ * S.dF y y'))) * (Lw S α₁ Γ Λm + 2 * Γ)))))
  have hpiece : ∀ w ∈ Wset S y', Transports.holderNorm S.L S.k SmallPlaquettes.triv β
      (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • Dbw a0c (cfgX X) ν (SequenceOperators.Gp S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 Set.univ
          (SequenceOperators.Ds1L a0c (cfgX X) (P w))) x) ≤ T := by
    intro w hw
    have hwB : w ∈ detB S.toDomSeq := (mem_filter.1 hw).1
    have hb := h S rfl hRM hn hGG H hRMb hRMs4 hsmallT hXc hαc hwB (lam := P w) (Γ := 2 * Γ)
      (Λm := Lw S α₁ Γ Λm) (by positivity) hLw0 hβ0 hβ1
      (fun μ x' hx' => pc_supp S H.hRM8 _ x' hx')
      (fun μ x' => (pc_bound H.hRM8 (fun μ x Z => H.hs_Ad_fw μ x Z) μ hwB x').trans
        (by linarith [hbd μ (x' + unit _ μ)]))
      (fun μ a b hab => pc_mod H.hRM8 hRM1 hRML H.hX H.hα0 (fun μ x => H.normX_le μ x)
        (fun μ x Z => H.hs_Ad_fw μ x Z) μ hw hΓ hΛm hβ0 hβ1.le (hbd μ) (hmod μ) a b hab) ζ hZβ hZi hζs hζb hζm ν
    refine hb.trans ?_
    have hd := Wset_dist S H.hRM8 hRM1 hw
    have t := S.dF_triangle y w y'
    have hE : Real.exp (-(7 / 8 * δ * S.dF y w)) ≤
        Real.exp (7 / 8 * δ * (16 * (S.L : ℝ) ^ 2 + S.L)) * Real.exp (-(7 / 8 * δ * S.dF y y')) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by nlinarith)
    have : 0 ≤ Lw S α₁ Γ Λm + 2 * Γ := by positivity
    simp only [T]
    gcongr
  have hT0 : 0 ≤ T := by simp only [T]; positivity
  refine (Finset.sum_le_sum hpiece).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (card_Wset S H.hRM8 hRM1 y') hT0

end SFBounds
end CoreLean

end
