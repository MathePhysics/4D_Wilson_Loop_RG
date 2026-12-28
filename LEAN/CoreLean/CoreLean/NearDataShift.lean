module

public import CoreLean.NearDataFT
public import CoreLean.NearDataG

@[expose] public section

/-! # `lem:near-data-differences`: the four points

Proof of `lem:near-data-differences`, "Translations": "`B(c + e) = F_c(τ_eA)` … the second difference is
`Φ(1) − Φ(0)`" with `Φ` along the four points `A, τ_eA, τ_{e'}A, τ_eτ_{e'}A` read on the bonds `𝖡_c`.

The point `τ_tY` read on `𝖡_c` is the cut-off translate `cutShift Y c t` (`Y(b + t)` at the bonds `b` of the region of
`c` whose translate is a bond of the support, `0` elsewhere): `F(Y)(c') = F(cutShift Y c t)(c)` for the layer bond `c'`
at `p + t` (`nearF_cutShift`, from `nearF_translate`). The norms of the points and of their differences are the
suprema over the region of `c` of the corresponding values of `Y`, read through its extension `extD Y` by `0` off the
support (`cutShift_val`, `norm_cutShift_comb_le`); with `nearF_cauchy` this gives the three bounds for the data on the
four bonds (`nearF_shift_bounds`).
* `nearSupport`, `cutShift`, `cutShift_apply`, `cutShift_out`, `nearF_cutShift`, `extD`, `cutShift_val`,
  `norm_cutShift_comb_le`, `smul_comb2`, `smul_comb4`, `norm_cutShift_le`, `norm_cutShift_sub_le`, `norm_cutShift_second_le`,
  `nearF_shift_bounds`. -/

open Set Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex RetainedVariational StepCubes WalkLocal PairConcrete
  SequenceOperators LatticePaths RetainedGauge BlockFormDirichlet

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The bonds of the support `□₀` of the minimal sequence of the order `j`. -/
abbrev nearSupport {hG : G.LieInput} {S : SeqDom} (Q : PairSetting hG S) (n : ℕ) (k : Fin 4 → Fin (stepQ S n))
    (j : ℕ) (hj : j ≤ S.k) : Set (Fin 4 × Site (SequenceAverages.N0 (nearT S Q n k j hj))) :=
  supportBondSet (nearT S Q n k j hj) (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k)

open Classical in
/-- **`τ_tY` read on `𝖡_c`**: `Y(b + t)` at the bonds `b` of the region of `c` whose translate is a bond of the
support, `0` elsewhere. -/
def cutShift {hG : G.LieInput} {S : SeqDom} {Q : PairSetting hG S} {n : ℕ} {k : Fin 4 → Fin (stepQ S n)} {j : ℕ}
    {hj : j ≤ S.k} (Y : NearData hG S Q n k j hj) (cb : LBond (nearT S Q n k j hj))
    (t : Site (SequenceAverages.N0 (nearT S Q n k j hj))) : NearData hG S Q n k j hj := fun b =>
  if h : b.val ∈ regionBonds (nearT S Q n k j hj) cb.scale cb.val.2.1 cb.val.2.2 ∧
      (b.val.1, b.val.2 + t) ∈ nearSupport Q n k j hj then Y ⟨_, h.2⟩ else 0

open Classical in
theorem cutShift_apply {hG : G.LieInput} {S : SeqDom} {Q : PairSetting hG S} {n : ℕ}
    {k : Fin 4 → Fin (stepQ S n)} {j : ℕ} {hj : j ≤ S.k} (Y : NearData hG S Q n k j hj)
    (cb : LBond (nearT S Q n k j hj)) (t : Site (SequenceAverages.N0 (nearT S Q n k j hj)))
    (b : nearSupport Q n k j hj) (hb : b.val ∈ regionBonds (nearT S Q n k j hj) cb.scale cb.val.2.1 cb.val.2.2)
    (ht : (b.val.1, b.val.2 + t) ∈ nearSupport Q n k j hj) : cutShift Y cb t b = Y ⟨_, ht⟩ := by
  unfold cutShift
  simp only [hb, ht, and_self, ↓reduceDIte]

open Classical in
theorem cutShift_out {hG : G.LieInput} {S : SeqDom} {Q : PairSetting hG S} {n : ℕ}
    {k : Fin 4 → Fin (stepQ S n)} {j : ℕ} {hj : j ≤ S.k} (Y : NearData hG S Q n k j hj)
    (cb : LBond (nearT S Q n k j hj)) (t : Site (SequenceAverages.N0 (nearT S Q n k j hj)))
    (b : nearSupport Q n k j hj) (hb : b.val ∉ regionBonds (nearT S Q n k j hj) cb.scale cb.val.2.1 cb.val.2.2) :
    cutShift Y cb t b = 0 := by
  unfold cutShift
  simp only [hb, false_and, ↓reduceDIte]

open Classical in
/-- **`F(Y)(c') = F(τ_tY|_{𝖡_c})(c)`** for the layer bond `c'` of the same scale `⩾ 1` and direction at `p + t`, if the
region of `c` and its translate by `t` consist of bonds of the support. -/
theorem nearF_cutShift {hG : G.LieInput} {S : SeqDom} (Q : PairSetting hG S) (n : ℕ)
    (k : Fin 4 → Fin (stepQ S n)) (j : ℕ) (hj : j ≤ S.k) (hmT : 2 ≤ S.mT)
    (cb cb' : LBond (nearT S Q n k j hj)) (hsc : 1 ≤ cb.scale) (hsc' : cb'.scale = cb.scale)
    (hμ : cb'.val.2.2 = cb.val.2.2) (t : Site (SequenceAverages.N0 (nearT S Q n k j hj)))
    (ht : (nearT S Q n k j hj).ef (-t) ∈ (nearT S Q n k j hj).TL cb.scale)
    (hpp : cb'.val.2.1 = cb.val.2.1 + (nearT S Q n k j hj).ef t)
    (hcb : cb ∈ retainedLayerBonds (nearT S Q n k j hj)
      (SeqDom.ef (nearT S Q n k j hj) '' (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k)))
    (hcb' : cb' ∈ retainedLayerBonds (nearT S Q n k j hj)
      (SeqDom.ef (nearT S Q n k j hj) '' (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k)))
    (hreg : ∀ ρ z, (ρ, z) ∈ regionBonds (nearT S Q n k j hj) cb.scale cb.val.2.1 cb.val.2.2 →
      (ρ, z) ∈ nearSupport Q n k j hj ∧ (ρ, z + t) ∈ nearSupport Q n k j hj)
    (Y : NearData hG S Q n k j hj) :
    nearF Q n k j hj Y cb' = nearF Q n k j hj (cutShift Y cb t) cb := by
  have hneg : (nearT S Q n k j hj).ef (-t) = -(nearT S Q n k j hj).ef t :=
    Lattices.emb_neg (nearT S Q n k j hj).Lpos (N0_eq (nearT S Q n k j hj)) t
  refine nearF_translate Q n k j hj hmT cb cb' hsc hsc' hμ (-t) ht ?_ hcb hcb' Y (cutShift Y cb t) ?_
  · rw [hneg, hpp, add_neg_cancel_right]
  · intro ρ z hz
    obtain ⟨h₁, h₂⟩ := hreg ρ z hz
    have h₂' : (ρ, z - -t) ∈ nearSupport Q n k j hj := by rw [sub_neg_eq_add]; exact h₂
    refine ⟨h₁, h₂', ?_⟩
    rw [cutShift_apply Y cb t ⟨_, h₁⟩ hz h₂]
    have e : (⟨(ρ, z + t), h₂⟩ : nearSupport Q n k j hj) = ⟨(ρ, z - -t), h₂'⟩ :=
      Subtype.ext (by simp only [sub_neg_eq_add])
    rw [e]

open Classical in
/-- The extension of data on the bonds of the support by `0`. -/
def extD {hG : G.LieInput} {S : SeqDom} {Q : PairSetting hG S} {n : ℕ} {k : Fin 4 → Fin (stepQ S n)} {j : ℕ}
    {hj : j ≤ S.k} (Y : NearData hG S Q n k j hj) (b : Fin 4 × Site (SequenceAverages.N0 (nearT S Q n k j hj))) :
    Mat :=
  if h : b ∈ nearSupport Q n k j hj then (Y ⟨b, h⟩ : Mat) else 0

open Classical in
theorem cutShift_val {hG : G.LieInput} {S : SeqDom} {Q : PairSetting hG S} {n : ℕ}
    {k : Fin 4 → Fin (stepQ S n)} {j : ℕ} {hj : j ≤ S.k} (Y : NearData hG S Q n k j hj)
    (cb : LBond (nearT S Q n k j hj)) (t : Site (SequenceAverages.N0 (nearT S Q n k j hj)))
    (b : nearSupport Q n k j hj) :
    (cutShift Y cb t b : Mat) =
      if b.val ∈ regionBonds (nearT S Q n k j hj) cb.scale cb.val.2.1 cb.val.2.2 then extD Y (b.val.1, b.val.2 + t)
      else 0 := by
  by_cases hb : b.val ∈ regionBonds (nearT S Q n k j hj) cb.scale cb.val.2.1 cb.val.2.2
  · simp only [hb, ↓reduceIte]
    by_cases ht : (b.val.1, b.val.2 + t) ∈ nearSupport Q n k j hj
    · rw [cutShift_apply Y cb t b hb ht]
      unfold extD
      simp only [ht, ↓reduceDIte]
    · unfold cutShift extD
      simp only [hb, ht, and_false, ↓reduceDIte, ZeroMemClass.coe_zero]
  · simp only [hb, ↓reduceIte]
    rw [cutShift_out Y cb t b hb, ZeroMemClass.coe_zero]

open Classical in
/-- **The norm of a combination of the points**: `‖Σᵢ cᵢ τ_{tᵢ}Y|_{𝖡_c}‖ ⩽ D` if `‖Σᵢ cᵢ Y(b + tᵢ)‖ ⩽ D` at the bonds `b`
of the support in the region of `c`. -/
theorem norm_cutShift_comb_le {hG : G.LieInput} {S : SeqDom} {Q : PairSetting hG S} {n : ℕ}
    {k : Fin 4 → Fin (stepQ S n)} {j : ℕ} {hj : j ≤ S.k} {ι : Type*} [Fintype ι] (Y : NearData hG S Q n k j hj)
    (cb : LBond (nearT S Q n k j hj)) (c : ι → ℂ) (t : ι → Site (SequenceAverages.N0 (nearT S Q n k j hj)))
    {D : ℝ} (hD : 0 ≤ D)
    (h : ∀ b : nearSupport Q n k j hj, b.val ∈ regionBonds (nearT S Q n k j hj) cb.scale cb.val.2.1 cb.val.2.2 →
      ‖∑ i, c i • extD Y (b.val.1, b.val.2 + t i)‖ ≤ D) :
    ‖∑ i, c i • cutShift Y cb (t i)‖ ≤ D := by
  refine (pi_norm_le_iff_of_nonneg hD).2 fun b => ?_
  have e : ((∑ i, c i • cutShift Y cb (t i)) b : Mat) =
      if b.val ∈ regionBonds (nearT S Q n k j hj) cb.scale cb.val.2.1 cb.val.2.2 then
        ∑ i, c i • extD Y (b.val.1, b.val.2 + t i) else 0 := by
    rw [Finset.sum_apply, Submodule.coe_sum]
    simp only [Pi.smul_apply, Submodule.coe_smul, cutShift_val]
    split_ifs <;> simp
  show ‖((∑ i, c i • cutShift Y cb (t i)) b : Mat)‖ ≤ D
  rw [e]
  split_ifs with hb
  · exact h b hb
  · rw [norm_zero]; exact hD

theorem smul_comb2 {V : Type*} [AddCommGroup V] [Module ℂ V] (x y : V) : (1 : ℂ) • x + (-1 : ℂ) • y = x - y := by
  rw [one_smul, neg_one_smul, ← sub_eq_add_neg]

theorem smul_comb4 {V : Type*} [AddCommGroup V] [Module ℂ V] (x y z w : V) :
    (1 : ℂ) • x + (-1 : ℂ) • y + (-1 : ℂ) • z + (1 : ℂ) • w = x - y - z + w := by
  rw [one_smul, one_smul, neg_one_smul, neg_one_smul, ← sub_eq_add_neg, ← sub_eq_add_neg]

section Points

open Classical

variable {hG : G.LieInput} {S : SeqDom} {Q : PairSetting hG S} {n : ℕ} {k : Fin 4 → Fin (stepQ S n)} {j : ℕ}
  {hj : j ≤ S.k} (Y : NearData hG S Q n k j hj) (cb : LBond (nearT S Q n k j hj))

theorem norm_cutShift_le (τ : Site (SequenceAverages.N0 (nearT S Q n k j hj))) {D : ℝ} (hD : 0 ≤ D)
    (h : ∀ b : nearSupport Q n k j hj, b.val ∈ regionBonds (nearT S Q n k j hj) cb.scale cb.val.2.1 cb.val.2.2 →
      ‖extD Y (b.val.1, b.val.2 + τ)‖ ≤ D) : ‖cutShift Y cb τ‖ ≤ D := by
  have := norm_cutShift_comb_le Y cb (fun _ : Fin 1 => (1 : ℂ)) (fun _ => τ) hD (fun b hb => by
    simpa using h b hb)
  simpa using this

theorem norm_cutShift_sub_le (τ₁ τ₂ : Site (SequenceAverages.N0 (nearT S Q n k j hj))) {D : ℝ} (hD : 0 ≤ D)
    (h : ∀ b : nearSupport Q n k j hj, b.val ∈ regionBonds (nearT S Q n k j hj) cb.scale cb.val.2.1 cb.val.2.2 →
      ‖extD Y (b.val.1, b.val.2 + τ₂) - extD Y (b.val.1, b.val.2 + τ₁)‖ ≤ D) :
    ‖cutShift Y cb τ₂ - cutShift Y cb τ₁‖ ≤ D := by
  have := norm_cutShift_comb_le Y cb ![(1 : ℂ), -1] ![τ₂, τ₁] hD (fun b hb => by
    rw [Fin.sum_univ_two]
    show ‖(1 : ℂ) • extD Y (b.val.1, b.val.2 + τ₂) + (-1 : ℂ) • extD Y (b.val.1, b.val.2 + τ₁)‖ ≤ D
    rw [one_smul, neg_one_smul, ← sub_eq_add_neg]
    exact h b hb)
  rw [Fin.sum_univ_two] at this
  change ‖(1 : ℂ) • cutShift Y cb τ₂ + (-1 : ℂ) • cutShift Y cb τ₁‖ ≤ D at this
  exact (congrArg norm (smul_comb2 _ _)).symm.le.trans this

theorem norm_cutShift_second_le (τ₁ τ₂ τ₃ τ₄ : Site (SequenceAverages.N0 (nearT S Q n k j hj))) {D : ℝ}
    (hD : 0 ≤ D)
    (h : ∀ b : nearSupport Q n k j hj, b.val ∈ regionBonds (nearT S Q n k j hj) cb.scale cb.val.2.1 cb.val.2.2 →
      ‖extD Y (b.val.1, b.val.2 + τ₄) - extD Y (b.val.1, b.val.2 + τ₂) - extD Y (b.val.1, b.val.2 + τ₃) +
        extD Y (b.val.1, b.val.2 + τ₁)‖ ≤ D) :
    ‖cutShift Y cb τ₄ - cutShift Y cb τ₂ - cutShift Y cb τ₃ + cutShift Y cb τ₁‖ ≤ D := by
  have := norm_cutShift_comb_le Y cb ![(1 : ℂ), -1, -1, 1] ![τ₄, τ₂, τ₃, τ₁] hD (fun b hb => by
    rw [Fin.sum_univ_four]
    show ‖(1 : ℂ) • extD Y (b.val.1, b.val.2 + τ₄) + (-1 : ℂ) • extD Y (b.val.1, b.val.2 + τ₂) +
      (-1 : ℂ) • extD Y (b.val.1, b.val.2 + τ₃) + (1 : ℂ) • extD Y (b.val.1, b.val.2 + τ₁)‖ ≤ D
    rw [one_smul, one_smul, neg_one_smul, neg_one_smul, ← sub_eq_add_neg, ← sub_eq_add_neg]
    exact h b hb)
  rw [Fin.sum_univ_four] at this
  change ‖(1 : ℂ) • cutShift Y cb τ₄ + (-1 : ℂ) • cutShift Y cb τ₂ + (-1 : ℂ) • cutShift Y cb τ₃ +
    (1 : ℂ) • cutShift Y cb τ₁‖ ≤ D at this
  exact (congrArg norm (smul_comb4 _ _ _ _)).symm.le.trans this

end Points

open Classical in
/-- **The three bounds for the data on the four bonds** `c, c + t, c + t', c + t + t'` (see the module documentation),
from bounds of `Y` on the region of `c` and its translates: with the numbers `s₀, C` of `nearF_cauchy`, if
`a_j‖Y‖ ⩽ a_jD₀ ⩽ s₀` there, the first differences in the direction `t` are at most `D₁`, those in the direction `t'` at
the translate by `t` at most `D₁'`, and the second differences at most `D₂`, then `‖F(Y)(c)‖ ⩽ Ca_jD₀`,
`‖F(Y)(c + t) − F(Y)(c)‖ ⩽ Ca_jD₁`, and the second difference of `F(Y)` is at most `Ca_j²D₁D₁' + Ca_jD₂`. -/
theorem nearF_shift_bounds (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats) (h₀ : ℕ) (hh : 1 ≤ h₀) :
    ∃ s₀ C : ℝ, 0 < s₀ ∧ 0 ≤ C ∧ ∀ (S : SeqDom) (Q : PairSetting hG S), hS S = h₀ → 2 ≤ Q.P.R₂ →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → Q.P.ϱ ≤ Q.layer.ϱb → 2 ≤ S.mT →
    ∀ (n : ℕ), n + 1 ≤ S.k → ∀ (k : Fin 4 → Fin (stepQ S n)) (j : ℕ) (hj : j ≤ S.k)
      (c₁ c₂ c₃ c₄ : LBond (nearT S Q n k j hj)) (t t' : Site (SequenceAverages.N0 (nearT S Q n k j hj))),
      1 ≤ c₁.scale → c₂.scale = c₁.scale → c₃.scale = c₁.scale → c₄.scale = c₁.scale →
      c₂.val.2.2 = c₁.val.2.2 → c₃.val.2.2 = c₁.val.2.2 → c₄.val.2.2 = c₁.val.2.2 →
      (nearT S Q n k j hj).ef (-t) ∈ (nearT S Q n k j hj).TL c₁.scale →
      (nearT S Q n k j hj).ef (-t') ∈ (nearT S Q n k j hj).TL c₁.scale →
      (nearT S Q n k j hj).ef (-(t + t')) ∈ (nearT S Q n k j hj).TL c₁.scale →
      c₂.val.2.1 = c₁.val.2.1 + (nearT S Q n k j hj).ef t →
      c₃.val.2.1 = c₁.val.2.1 + (nearT S Q n k j hj).ef t' →
      c₄.val.2.1 = c₁.val.2.1 + (nearT S Q n k j hj).ef (t + t') →
      (∀ c ∈ ({c₁, c₂, c₃, c₄} : Set (LBond (nearT S Q n k j hj))), c ∈ retainedLayerBonds (nearT S Q n k j hj)
        (SeqDom.ef (nearT S Q n k j hj) '' (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k))) →
      (∀ ρ z, (ρ, z) ∈ regionBonds (nearT S Q n k j hj) c₁.scale c₁.val.2.1 c₁.val.2.2 →
        (ρ, z) ∈ nearSupport Q n k j hj ∧ (ρ, z + t) ∈ nearSupport Q n k j hj ∧
          (ρ, z + t') ∈ nearSupport Q n k j hj ∧ (ρ, z + (t + t')) ∈ nearSupport Q n k j hj) →
    ∀ (Y : NearData hG S Q n k j hj) {D₀ D₁ D₁' D₂ : ℝ}, 0 ≤ D₀ → 0 ≤ D₁ → 0 ≤ D₁' → 0 ≤ D₂ →
      sp S.L S.k j * D₀ ≤ s₀ →
      (∀ b : nearSupport Q n k j hj, b.val ∈ regionBonds (nearT S Q n k j hj) c₁.scale c₁.val.2.1 c₁.val.2.2 →
        ‖extD Y (b.val.1, b.val.2 + 0)‖ ≤ D₀ ∧ ‖extD Y (b.val.1, b.val.2 + t)‖ ≤ D₀ ∧
        ‖extD Y (b.val.1, b.val.2 + t')‖ ≤ D₀ ∧ ‖extD Y (b.val.1, b.val.2 + (t + t'))‖ ≤ D₀ ∧
        ‖extD Y (b.val.1, b.val.2 + t) - extD Y (b.val.1, b.val.2 + 0)‖ ≤ D₁ ∧
        ‖extD Y (b.val.1, b.val.2 + (t + t')) - extD Y (b.val.1, b.val.2 + t')‖ ≤ D₁ ∧
        ‖extD Y (b.val.1, b.val.2 + (t + t')) - extD Y (b.val.1, b.val.2 + t)‖ ≤ D₁' ∧
        ‖extD Y (b.val.1, b.val.2 + (t + t')) - extD Y (b.val.1, b.val.2 + t) - extD Y (b.val.1, b.val.2 + t') +
          extD Y (b.val.1, b.val.2 + 0)‖ ≤ D₂) →
      ‖nearF Q n k j hj Y c₁‖ ≤ C * (sp S.L S.k j * D₀) ∧
      ‖nearF Q n k j hj Y c₂ - nearF Q n k j hj Y c₁‖ ≤ C * (sp S.L S.k j * D₁) ∧
      ‖nearF Q n k j hj Y c₄ - nearF Q n k j hj Y c₂ - nearF Q n k j hj Y c₃ + nearF Q n k j hj Y c₁‖ ≤
        C * (sp S.L S.k j ^ 2 * (D₁ * D₁')) + C * (sp S.L S.k j * D₂) := by
  obtain ⟨s₀, C, hs₀, hC, hcau⟩ := nearF_cauchy G hG hGc h₀ hh
  refine ⟨s₀, C, hs₀, hC, ?_⟩
  intro S Q hSh hR₂2 hM hϱ hmT n hn k j hj c₁ c₂ c₃ c₄ t t' hsc h2s h3s h4s h2μ h3μ h4μ ht ht' htt h2p h3p h4p
    hret hreg Y D₀ D₁ D₁' D₂ hD₀ hD₁ hD₁' hD₂ hDs hY
  have ha : 0 < sp S.L S.k j := Lattices.sp_pos S.Lpos j
  have hr1 := hret c₁ (by simp)
  -- the data at the four bonds are `F` at the four points, at `c₁`
  have e1 : nearF Q n k j hj Y c₁ = nearF Q n k j hj (cutShift Y c₁ 0) c₁ :=
    nearF_region_congr Q n k j hj hmT c₁ hsc Y (cutShift Y c₁ 0) fun b hb => by
      have hb0 : (b.val.1, b.val.2 + 0) ∈ nearSupport Q n k j hj := by rw [add_zero]; exact b.2
      rw [cutShift_apply Y c₁ 0 b hb hb0]
      congr 1
      exact Subtype.ext (by simp only [add_zero])
  have e2 := nearF_cutShift Q n k j hj hmT c₁ c₂ hsc h2s h2μ t ht h2p hr1 (hret c₂ (by simp))
    (fun ρ z hz => ⟨(hreg ρ z hz).1, (hreg ρ z hz).2.1⟩) Y
  have e3 := nearF_cutShift Q n k j hj hmT c₁ c₃ hsc h3s h3μ t' ht' h3p hr1 (hret c₃ (by simp))
    (fun ρ z hz => ⟨(hreg ρ z hz).1, (hreg ρ z hz).2.2.1⟩) Y
  have e4 := nearF_cutShift Q n k j hj hmT c₁ c₄ hsc h4s h4μ (t + t') htt h4p hr1 (hret c₄ (by simp))
    (fun ρ z hz => ⟨(hreg ρ z hz).1, (hreg ρ z hz).2.2.2⟩) Y
  -- the norms of the points and of their differences
  have n1 := norm_cutShift_le Y c₁ 0 hD₀ fun b hb => (hY b hb).1
  have n2 := norm_cutShift_le Y c₁ t hD₀ fun b hb => (hY b hb).2.1
  have n3 := norm_cutShift_le Y c₁ t' hD₀ fun b hb => (hY b hb).2.2.1
  have n4 := norm_cutShift_le Y c₁ (t + t') hD₀ fun b hb => (hY b hb).2.2.2.1
  have d21 := norm_cutShift_sub_le Y c₁ 0 t hD₁ fun b hb => (hY b hb).2.2.2.2.1
  have d43 := norm_cutShift_sub_le Y c₁ t' (t + t') hD₁ fun b hb => (hY b hb).2.2.2.2.2.1
  have d42 := norm_cutShift_sub_le Y c₁ t (t + t') hD₁' fun b hb => (hY b hb).2.2.2.2.2.2.1
  have d2 := norm_cutShift_second_le Y c₁ 0 t t' (t + t') hD₂ fun b hb => (hY b hb).2.2.2.2.2.2.2
  have hs : ∀ x : NearData hG S Q n k j hj, ‖x‖ ≤ D₀ → sp S.L S.k j * ‖x‖ ≤ s₀ := fun x hx =>
    (mul_le_mul_of_nonneg_left hx ha.le).trans hDs
  obtain ⟨b1, b2, b3⟩ := hcau S Q hSh hR₂2 hM hϱ hmT n hn k j hj c₁ (cutShift Y c₁ 0) (cutShift Y c₁ t)
    (cutShift Y c₁ t') (cutShift Y c₁ (t + t')) (hs _ n1) (hs _ n2) (hs _ n3) (hs _ n4)
  rw [e1, e2, e3, e4]
  refine ⟨?_, ?_, ?_⟩
  · exact b1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left n1 ha.le) hC)
  · exact b2.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left d21 ha.le) hC)
  · have hm : max ‖cutShift Y c₁ t - cutShift Y c₁ 0‖ ‖cutShift Y c₁ (t + t') - cutShift Y c₁ t'‖ *
        ‖cutShift Y c₁ (t + t') - cutShift Y c₁ t‖ ≤ D₁ * D₁' :=
      mul_le_mul (max_le d21 d43) d42 (norm_nonneg _) hD₁
    have ha2 : (0 : ℝ) ≤ sp S.L S.k j ^ 2 := sq_nonneg _
    refine b3.trans (add_le_add ?_ ?_)
    · rw [mul_assoc (sp S.L S.k j ^ 2)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm ha2) hC
    · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left d2 ha.le) hC

end RetainedSmallField
end CoreLean

end
