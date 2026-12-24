module

public import CoreLean.ParamFieldM
public import CoreLean.LocalUnitsStar
public import CoreLean.LayerBonds2

@[expose] public section

/-!
# `prop:parameter-field`(viii): the transpose of the average `Q`

The transpose `Qᵀ` of the average with respect to the pairings of `def:landau-operators`(ii) is `Q^*` (`QseqStar`). At
a fine bond `(x, i)` it reads the data at the at most `24` bonds of the layers whose boxes contain the bond
(`qseqStar_site_le_loc`, `layerAveragesThrough_card_le`), with the kernel bound `eq:average-kernels`; the sites of the
box of a bond of the layer `j` have scales at most `j + 1` (the initial point of the bond is outside `Ω_{j+1}`, and
the separation of the domain sequence), so that `a(x) ≤ La_{j(c)}` (`Xc_scale_le`). This gives
`a(x)³‖(Qᵀν)_i(x)‖ ≤ 48NL³ sup_c a_{j(c)}³‖ν(c)‖` (`QT_bound`, the core, proof of `prop:parameter-field`(viii), "The
bound of `Qᵀ` is the bound of `Q^*` of the proof of Lemma `lem:local-units`(ii)").
-/

open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity SequenceOperators Transports
  Filter Topology BlockFormDirichlet.LayerBump

variable {N : ℕ} [NeZero N] {S : SeqDom}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "QS" => SequenceAverages.QseqStar S (fun _ => True) (fun W => LogM (W : Mat))

omit [NeZero N] in
/-- **The sites of the box of a bond of the layer `j` have scales at most `j + 1`.** -/
lemma Xc_scale_le (c : SequenceIndex.LBond S) {x : Fine}
    (hx : x ∈ SFBounds.Xc S c.scale (initialFine S c) c.1.2.2) : S.toDomSeq.sc x ≤ c.scale + 1 := by
  by_contra hlt
  push Not at hlt
  set j := c.scale with hj
  have hk : S.toDomSeq.sc x ≤ S.k := S.toDomSeq.sc_le _
  -- `x` lies in `Ω_{j+2}`
  have hxΩ : S.ef x ∈ S.Ω (j + 2) := by
    have h1 : S.ef x ∈ S.Ω (S.toDomSeq.sc x) := by
      rw [← S.toContSeq_Ω]
      have hj' : S.toDomSeq.sc x = (S.toContSeq).D.scale (S.ef x) := SeqDom.sc_eq S x
      rw [hj']
      exact ((S.toContSeq).D.mem_scale _).1
    exact S.Ω_anti (by omega) h1
  -- the initial point of the bond is outside `Ω_{j+1}`
  have hyc : S.ef (initialFine S c) ∈ (S.Ω (j + 1))ᶜ := by
    rw [ef_initialFine]
    exact c.2.2.2.2.1
  have hxΩ' : S.ef x ∈ S.Ω (j + 1 + 1) := hxΩ
  have hsep := S.sep (j + 1) (by omega) (by omega) ⟨_, hyc⟩ ⟨_, hxΩ'⟩
  have hle := setDist_le hyc hxΩ'
  -- the distance is at most `2a_j`
  have hd : (Blocks.dinf x (initialFine S c) : ℝ) ≤ 2 * (S.L : ℝ) ^ j := by
    exact_mod_cast (SFBounds.dinf_Xc S hx).1
  have hdist : dist (S.ef (initialFine S c)) (S.ef x) ≤ 2 * sp S.L S.k j := by
    rw [dist_comm, dist_eq_norm, norm_emb_sub S.Lpos (SequenceAverages.N0_eq S)]
    unfold sp
    have he := (eta_pos (k := S.k) S.Lpos).le
    nlinarith only [hd, he]
  have hsp0 := (Lattices.sp_pos (k := S.k) S.Lpos j).le
  have hspj : sp S.L S.k (j + 1) = S.L * sp S.L S.k j := by unfold sp; ring
  have hL3 : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
  have hRM : (1 : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    have h1 : 1 ≤ S.R * S.L ^ S.mM :=
      Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by have := S.one_le_R; omega)
        (pow_ne_zero _ (by have := S.three_le_L; omega)))
    exact_mod_cast h1
  have h3 : 3 * sp S.L S.k j ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k (j + 1) := by
    rw [hspj]
    have h4 : (3 : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) * S.L := by nlinarith only [hRM, hL3]
    calc 3 * sp S.L S.k j ≤ (((S.R * S.L ^ S.mM : ℕ) : ℝ) * S.L) * sp S.L S.k j :=
          mul_le_mul_of_nonneg_right h4 hsp0
      _ = _ := by ring
  linarith only [hsep, hle, hdist, h3, hsp0]

/-- **`prop:parameter-field`(viii), third bound**: `a(x)³‖(Qᵀν)_i(x)‖ ≤ 48NL³ sup_c a_{j(c)}³‖ν(c)‖` over the bonds of
the layers whose boxes contain `(x, i)`, given the kernel bound `eq:average-kernels` at those of them where `ν ≠ 0`. -/
theorem QT_bound (hnn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l)
    (hRMn : 2 * S.L ≤ S.R * S.L ^ S.mM) (U : Config N (SequenceAverages.N0 S)) (ν : SequenceIndex.LBond S → Mat)
    (i : Fin 4) (x : Fine) {M : ℝ} (hM0 : 0 ≤ M)
    (hRow : ∀ c : SequenceIndex.LBond S, (x, i) ∈ SFBounds.Bq S c.scale (initialFine S c) c.1.2.2 → ν c ≠ 0 →
      ∀ A : Form1 N (SequenceAverages.N0 S), ‖SFBounds.Qat S U A (rowIndex S c)‖ ≤
        2 * (((S.L : ℝ) ^ c.scale) ^ 4)⁻¹ * ∑ b ∈ SFBounds.Bq S c.scale (initialFine S c) c.1.2.2, ‖A b.2 b.1‖)
    (hM : ∀ c : SequenceIndex.LBond S, (x, i) ∈ SFBounds.Bq S c.scale (initialFine S c) c.1.2.2 →
      c.ac ^ 3 * ‖ν c‖ ≤ M) :
    vectorBlockSpacing S x ^ 3 * ‖QS U ν i x‖ ≤ 48 * (N : ℝ) * (S.L : ℝ) ^ 3 * M := by
  have key := qseqStar_site_le_loc hnn U (K := 2) (by norm_num) ν i x hRow
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hv0 : 0 ≤ vectorBlockSpacing S x := (vectorBlockSpacing_pos S x).le
  -- each bond through `(x, i)`: `a(x)³‖ν(c)‖ ≤ L³M`
  have hterm : ∀ c ∈ Finset.univ.filter
      (fun c : SequenceIndex.LBond S => (x, i) ∈ SFBounds.Bq S c.scale (initialFine S c) c.1.2.2),
      vectorBlockSpacing S x ^ 3 * ‖ν c‖ ≤ (S.L : ℝ) ^ 3 * M := by
    intro c hc
    have hcB := (Finset.mem_filter.1 hc).2
    have hxc : x ∈ SFBounds.Xc S c.scale (initialFine S c) c.1.2.2 := (Finset.mem_filter.1 hcB).2.1
    have hsc := Xc_scale_le c hxc
    have hvx : vectorBlockSpacing S x ≤ S.L * c.ac := by
      show SequenceAverages.a0 S * (S.L : ℝ) ^ S.toDomSeq.sc x ≤ S.L * sp S.L S.k c.1.1
      have h1 : (S.L : ℝ) ^ S.toDomSeq.sc x ≤ (S.L : ℝ) ^ (c.scale + 1) := pow_le_pow_right₀ hL1 hsc
      have e : S.L * sp S.L S.k c.1.1 = SequenceAverages.a0 S * (S.L : ℝ) ^ (c.scale + 1) := by
        unfold sp; simp only [SequenceAverages.a0, LBond.scale]; ring
      rw [e]
      exact mul_le_mul_of_nonneg_left h1 (SequenceAverages.a0_pos S).le
    have h3 : vectorBlockSpacing S x ^ 3 ≤ (S.L : ℝ) ^ 3 * c.ac ^ 3 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ hv0 hvx 3
    calc vectorBlockSpacing S x ^ 3 * ‖ν c‖ ≤ (S.L : ℝ) ^ 3 * c.ac ^ 3 * ‖ν c‖ :=
          mul_le_mul_of_nonneg_right h3 (norm_nonneg _)
      _ = (S.L : ℝ) ^ 3 * (c.ac ^ 3 * ‖ν c‖) := by ring
      _ ≤ (S.L : ℝ) ^ 3 * M := mul_le_mul_of_nonneg_left (hM c hcB) (by positivity)
  have hsum := Finset.sum_le_card_nsmul _ _ _ hterm
  rw [nsmul_eq_mul] at hsum
  have hcard : ((Finset.univ.filter (fun c : SequenceIndex.LBond S =>
      (x, i) ∈ SFBounds.Bq S c.scale (initialFine S c) c.1.2.2)).card : ℝ) ≤ 24 := by
    have hsub : Finset.univ.filter (fun c : SequenceIndex.LBond S =>
        (x, i) ∈ SFBounds.Bq S c.scale (initialFine S c) c.1.2.2) ⊆ WalkLocal.layerAveragesThrough S x i :=
      fun c hc => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hc).2⟩
    exact_mod_cast (Finset.card_le_card hsub).trans (WalkLocal.layerAveragesThrough_card_le S hRMn x i)
  have hLM : 0 ≤ (S.L : ℝ) ^ 3 * M := by positivity
  calc vectorBlockSpacing S x ^ 3 * ‖QS U ν i x‖
      ≤ vectorBlockSpacing S x ^ 3 * ((N : ℝ) * (2 * ∑ c ∈ Finset.univ.filter
          (fun c : SequenceIndex.LBond S => (x, i) ∈ SFBounds.Bq S c.scale (initialFine S c) c.1.2.2), ‖ν c‖)) :=
        mul_le_mul_of_nonneg_left key (by positivity)
    _ = 2 * (N : ℝ) * ∑ c ∈ Finset.univ.filter
          (fun c : SequenceIndex.LBond S => (x, i) ∈ SFBounds.Bq S c.scale (initialFine S c) c.1.2.2),
          vectorBlockSpacing S x ^ 3 * ‖ν c‖ := by
        rw [← Finset.mul_sum]; ring
    _ ≤ 2 * (N : ℝ) * (24 * ((S.L : ℝ) ^ 3 * M)) := by
        refine mul_le_mul_of_nonneg_left (hsum.trans (mul_le_mul_of_nonneg_right hcard hLM)) (by positivity)
    _ = 48 * (N : ℝ) * (S.L : ℝ) ^ 3 * M := by ring

end WalkFamilies
end CoreLean
