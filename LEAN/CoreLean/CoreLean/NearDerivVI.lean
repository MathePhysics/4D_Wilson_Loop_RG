module

public import CoreLean.NearDerivI

@[expose] public section

/-! # `prop:near-derivatives`(vi): the field at two radii

Proof of `prop:near-derivatives`, `eq:near-field-two-radii` and (vi): "Since `𝓗(0) = 0`, we have
`𝓗(B) = ∫₀¹D𝓗(tB)[B] dt`. […] with the direction split into the restriction of `B` to `N_X` and the rest, which is
supported at a distance of more than `½Ma_n` from `X`, it gives `‖𝓗(B)‖_X ⩽ C_H(‖B‖_{∞,N_X} +
e^{−¼δ₂Ma_n/a_j}‖B‖_∞)`." and "(vi) This is `eq:near-field-two-radii` for the set `X'` in the place of `X`, on the polydisc
`‖B‖_∞ < C_dε_* = 4r_o` […]; a bond which is not in `N_{X'}` has its ends at an `ℓ¹`-distance of more than `½Ma_n` from
`X'`."

The set `N_X(d)` is that of the bonds of the layers whose first end is within the distance `d` of `X` (`nearBonds`); the
core's `N_X` (an end within `½Ma_n`) contains it, so that the norm on it is at most the core's and the bound is the
stronger. A direction supported off `N_X(d)` has its first ends at a distance of more than `d` from the sites of `X`, so that
`supportDist ⩾ d/a_j` (`supportDist_ge_far`), and `eq:near-field-derivative` gives the factor `e^{−½δ d/a_j}`
(`zoneHK_deriv_far`); if no fine site lies in `X`, `‖·‖_X` vanishes (`xNormF_nonpos_of_empty`). The mean-value
inequality on the segment `[0, B]`, with the direction `B` split into `B|_{N_X(d)}` and the rest, gives (vi)
(`zoneHK_two_radii`).
* `nearBonds`, `restrictBonds`, `norm_restrictBonds_le`, `norm_sub_restrictBonds_le`, `supportDist_ge_far`,
  `xNormF_nonpos_of_empty`, `zoneHK_deriv_far`, `zoneHK_two_radii`. -/

open Set Filter Metric
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge BlockFormDirichlet.LayerBump

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **`N_X(d)`**: the bonds of the layers whose first end is within the distance `d` of `X`. -/
def nearBonds (T : SeqDom) (X : Set (Tor (ellT T.L T.mT))) (d : ℝ) : Set (LBond T) :=
  {c | ∃ x ∈ X, dist c.1.2.1 x ≤ d}

open Classical in
/-- The restriction of a function on the bonds to a set of bonds. -/
def restrictBonds {T : SeqDom} {V : Type*} [Zero V] (Nb : Set (LBond T)) (u : LBond T → V) : LBond T → V :=
  fun c => if c ∈ Nb then u c else 0

theorem norm_restrictBonds_le {T : SeqDom} {V : Type*} [NormedAddCommGroup V] (Nb : Set (LBond T))
    (u : LBond T → V) : ‖restrictBonds Nb u‖ ≤ ‖u‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun c => by
    unfold restrictBonds
    split_ifs
    · exact norm_le_pi_norm u c
    · rw [norm_zero]; exact norm_nonneg _

theorem norm_sub_restrictBonds_le {T : SeqDom} {V : Type*} [NormedAddCommGroup V] (Nb : Set (LBond T))
    (u : LBond T → V) : ‖u - restrictBonds Nb u‖ ≤ ‖u‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun c => by
    simp only [Pi.sub_apply, restrictBonds]
    split_ifs
    · rw [sub_self, norm_zero]; exact norm_nonneg _
    · rw [sub_zero]; exact norm_le_pi_norm u c

theorem sub_restrictBonds_ne {T : SeqDom} {V : Type*} [AddGroup V] (Nb : Set (LBond T)) (u : LBond T → V)
    {c : LBond T} (h : (u - restrictBonds Nb u) c ≠ 0) : c ∉ Nb := fun hc => by
  apply h
  simp only [Pi.sub_apply, restrictBonds, hc, ↓reduceIte, sub_self]

/-- **A direction off `N_X(d)` is at the distance `d/a_j` from `X`.** -/
theorem supportDist_ge_far {V : Type*} [Zero V] (T : SeqDom) (X : Set (Tor (ellT T.L T.mT))) (j : ℕ) (d : ℝ)
    (u : LBond T → V) (hu : ∀ c, u c ≠ 0 → c ∉ nearBonds T X d)
    (hP : {p : Site (SequenceAverages.N0 T) × LBond T | T.ef p.1 ∈ X ∧ u p.2 ≠ 0}.Nonempty) :
    d / sp T.L T.k j ≤ supportDist T X j u := by
  refine le_csInf (hP.image _) ?_
  rintro _ ⟨p, ⟨hx, hup⟩, rfl⟩
  have hfar : d < dist p.2.1.2.1 (T.ef p.1) := by
    by_contra h
    push Not at h
    exact hu p.2 hup ⟨_, hx, h⟩
  have hd : ‖T.ef (initialFine T p.2) - T.ef p.1‖ = Blocks.dinf (initialFine T p.2) p.1 * eta T.L T.k :=
    norm_emb_sub T.Lpos (SequenceAverages.N0_eq T) _ _
  rw [ef_initialFine, ← dist_eq_norm, Blocks.dinf_comm] at hd
  rw [hd] at hfar
  have he : 0 < eta T.L T.k := eta_pos T.Lpos
  have hLj : (0 : ℝ) < (T.L : ℝ) ^ j := by have := T.Lpos; positivity
  show d / sp T.L T.k j ≤ (Blocks.dinf p.1 (initialFine T p.2) : ℝ) / (T.L : ℝ) ^ j
  rw [show sp T.L T.k j = (T.L : ℝ) ^ j * eta T.L T.k from rfl, div_le_div_iff₀ (by positivity) hLj]
  have := mul_le_mul_of_nonneg_left hfar.le hLj.le
  linarith only [this]

omit [NeZero N] in
/-- **`‖·‖_X` vanishes if no fine site lies in `X`.** -/
theorem xNormF_nonpos_of_empty (S : SeqDom) {X : Set (Tor (ellT S.L S.mT))} (hX : ∀ x : Site (SequenceAverages.N0 S),
    S.ef x ∉ X) (j : ℕ) (β : ℝ) (A : Form1 N (SequenceAverages.N0 S)) : xNormF S X j β A ≤ 0 := by
  refine max_le (max_le ?_ ?_) ?_
  · have : sup1On S X A ≤ 0 := (supOn_le_iff le_rfl).2 fun q hq => absurd hq.1 (hX q.2)
    exact mul_nonpos_of_nonneg_of_nonpos (Lattices.sp_pos (k := S.k) S.Lpos j).le this
  · have : supGradOn S X (fun _ _ => 1) A ≤ 0 := (supOn_le_iff le_rfl).2 fun q hq => absurd hq.1 (hX q.2.2)
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) this
  · have : holderGradOn S X j (fun _ _ => 1) β A ≤ 0 := (holderNormOn_le_iff le_rfl).2 fun i x x' γ hP _ _ _ =>
      absurd (hP (left_mem_pairBox S _ (by simp [squareOffsets]) x x')) (hX x)
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) this

section
variable {S : SeqDom} {hG : G.LieInput} (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good)
  (Q : PairSetting hG S) (hSL : S.L = R₀.L) (hSame : Q.P.SameNumbers P₀)
  (hM : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM) (hβd : Q.βd ≤ Q.P.βb) {n j : ℕ} (hnk : n ≤ S.k)
  (hj1 : 1 ≤ j) (hjn : j ≤ n) {Z X : Set (Tor (ellT S.L S.mT))}
  (hfar : ∀ z ∈ X, ∀ w ∉ Z, gridSide S (S.L ^ S.mM) n / 2 ≤ dist z w) (c : ZoneChart S Q Z j (hjn.trans hnk))

include hP₀ hSL hSame hM hβd hj1 hfar in
/-- **A direction off `N_X(d)`** carries the factor `e^{−½δ d/a_j}`. -/
theorem zoneHK_deriv_far {B : LBond (zoneT S Q Z j (hjn.trans hnk)) → G.lieCSubmodule hG}
    (hB : ‖B‖ < Q.P.C_d * cubeEps S Q) (d : ℝ) (u : LBond (zoneT S Q Z j (hjn.trans hnk)) → G.lieCSubmodule hG)
    (hu : ∀ cb, u cb ≠ 0 → cb ∉ nearBonds (zoneT S Q Z j (hjn.trans hnk)) X d) :
    xNorm hG X j Q.βd (fderiv ℂ (zoneHK c) B u) ≤
      zoneCH S Q * Real.exp (-(Q.P.δ / 2) * (d / sp S.L S.k j)) * ‖u‖ := by
  classical
  have hC := zoneCH_nonneg S Q
  have hδ := Q.P.δ_pos
  by_cases hP : {p : Site (SequenceAverages.N0 (zoneT S Q Z j (hjn.trans hnk))) × LBond (zoneT S Q Z j (hjn.trans hnk)) |
      (zoneT S Q Z j (hjn.trans hnk)).ef p.1 ∈ X ∧ u p.2 ≠ 0}.Nonempty
  · have hsd := supportDist_ge_far (zoneT S Q Z j (hjn.trans hnk)) X j d u hu hP
    have eL : (zoneT S Q Z j (hjn.trans hnk)).L = S.L := rfl
    have ek : (zoneT S Q Z j (hjn.trans hnk)).k = S.k := rfl
    rw [eL, ek] at hsd
    refine (zoneHK_deriv_bound R₀ P₀ hP₀ Q hSL hSame hM hβd hnk hj1 hjn hfar c hB u).trans ?_
    have he : Real.exp (-(Q.P.δ / 2) * supportDist (zoneT S Q Z j (hjn.trans hnk)) X j u) ≤
        Real.exp (-(Q.P.δ / 2) * (d / sp S.L S.k j)) := Real.exp_le_exp.2 (by nlinarith [hsd, hδ])
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hC) (norm_nonneg _)
  · by_cases hx : ∃ x : Site (SequenceAverages.N0 S), S.ef x ∈ X
    · obtain ⟨x, hx⟩ := hx
      have hu0 : u = 0 := funext fun cb => by
        by_contra h
        exact hP ⟨(x, cb), hx, h⟩
      rw [hu0, map_zero]
      have := xNorm_le_norm S hG X j Q.βd_pos.le Q.βd_lt_one.le 0
      rw [norm_zero, mul_zero] at this
      exact this.trans (by positivity)
    · push Not at hx
      exact (xNormF_nonpos_of_empty S hx j Q.βd _).trans (by positivity)

include hP₀ hSL hSame hM hβd hj1 hfar in
/-- **(vi), `eq:near-field-two-radii`**: `‖𝓗_𝔤(B)‖_X ⩽ C_H(‖B‖_{∞,N_X(d)} + e^{−½δ d/a_j}‖B‖_∞)` on the polydisc. -/
theorem zoneHK_two_radii {B : LBond (zoneT S Q Z j (hjn.trans hnk)) → G.lieCSubmodule hG}
    (hB : ‖B‖ < Q.P.C_d * cubeEps S Q) (d : ℝ) :
    xNorm hG X j Q.βd (zoneHK c B) ≤ zoneCH S Q * (‖restrictBonds (nearBonds (zoneT S Q Z j (hjn.trans hnk)) X d) B‖ +
      Real.exp (-(Q.P.δ / 2) * (d / sp S.L S.k j)) * ‖B‖) := by
  set Nb := nearBonds (zoneT S Q Z j (hjn.trans hnk)) X d with hNb
  set BN := restrictBonds Nb B with hBN
  set BF := B - BN with hBF
  set ex := Real.exp (-(Q.P.δ / 2) * (d / sp S.L S.k j)) with hex
  have hex0 : 0 ≤ ex := (Real.exp_pos _).le
  have hC := zoneCH_nonneg S Q
  have hRHS : 0 ≤ zoneCH S Q * (‖BN‖ + ex * ‖B‖) := by positivity
  have hq := xNorm_isSupOf (S := S) hG X j Q.βd
  refine hq.2 _ _ hRHS fun k => ?_
  set Lk := (xNormL S X j Q.βd k).comp (liftFormL hG) with hLk
  have hline : ∀ t : ℝ, t ∈ Icc (0 : ℝ) 1 → ‖(t : ℂ) • B‖ < Q.P.C_d * cubeEps S Q := fun t ht => by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ht.1]
    calc t * ‖B‖ ≤ 1 * ‖B‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
      _ = ‖B‖ := one_mul _
      _ < Q.P.C_d * cubeEps S Q := hB
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun t : ℝ => Lk (zoneHK c ((t : ℂ) • B)))
      (Lk (fderiv ℂ (zoneHK c) ((t : ℂ) • B) B)) (Icc 0 1) t := fun t ht => by
    have hin : HasDerivAt (fun s : ℝ => (s : ℂ) • B) B t := by
      have h0 := (hasDerivAt_id t).ofReal_comp.smul_const B
      rw [Complex.ofReal_one, one_smul] at h0
      exact h0
    have hout := (Lk.hasFDerivAt.comp ((t : ℂ) • B)
      (zoneHK_analyticAt c (hline t ht)).differentiableAt.hasFDerivAt).restrictScalars ℝ
    exact (hout.comp_hasDerivAt t hin).hasDerivWithinAt
  have hbd : ∀ t ∈ Ico (0 : ℝ) 1, ‖Lk (fderiv ℂ (zoneHK c) ((t : ℂ) • B) B)‖ ≤
      zoneCH S Q * (‖BN‖ + ex * ‖B‖) := fun t ht => by
    have htB := hline t (Ico_subset_Icc_self ht)
    have hsplit : fderiv ℂ (zoneHK c) ((t : ℂ) • B) B =
        fderiv ℂ (zoneHK c) ((t : ℂ) • B) BN + fderiv ℂ (zoneHK c) ((t : ℂ) • B) BF := by
      rw [← map_add, hBF, add_sub_cancel]
    rw [hsplit, map_add]
    have h1 := (hq.1 (fderiv ℂ (zoneHK c) ((t : ℂ) • B) BN) k).trans
      (zoneHK_deriv_bound R₀ P₀ hP₀ Q hSL hSame hM hβd hnk hj1 hjn hfar c htB BN)
    have h2 := (hq.1 (fderiv ℂ (zoneHK c) ((t : ℂ) • B) BF) k).trans
      (zoneHK_deriv_far R₀ P₀ hP₀ Q hSL hSame hM hβd hnk hj1 hjn hfar c htB d BF
        (fun cb h => sub_restrictBonds_ne Nb B h))
    have hw : Real.exp (-(Q.P.δ / 2) * supportDist (zoneT S Q Z j (hjn.trans hnk)) X j BN) ≤ 1 :=
      Real.exp_le_one_iff.2 (by
        have := supportDist_nonneg (zoneT S Q Z j (hjn.trans hnk)) X j BN
        have := Q.P.δ_pos
        nlinarith)
    have hBFn : ‖BF‖ ≤ ‖B‖ := norm_sub_restrictBonds_le Nb B
    calc ‖Lk (fderiv ℂ (zoneHK c) ((t : ℂ) • B) BN) + Lk (fderiv ℂ (zoneHK c) ((t : ℂ) • B) BF)‖
        ≤ ‖Lk (fderiv ℂ (zoneHK c) ((t : ℂ) • B) BN)‖ + ‖Lk (fderiv ℂ (zoneHK c) ((t : ℂ) • B) BF)‖ :=
          norm_add_le _ _
      _ ≤ zoneCH S Q * Real.exp (-(Q.P.δ / 2) * supportDist (zoneT S Q Z j (hjn.trans hnk)) X j BN) * ‖BN‖ +
          zoneCH S Q * ex * ‖BF‖ := add_le_add h1 h2
      _ ≤ zoneCH S Q * 1 * ‖BN‖ + zoneCH S Q * ex * ‖B‖ := by gcongr
      _ = zoneCH S Q * (‖BN‖ + ex * ‖B‖) := by ring
  have hmv := norm_image_sub_le_of_norm_deriv_le_segment' hd hbd 1 (right_mem_Icc.2 zero_le_one)
  simp only [Complex.ofReal_one, one_smul, Complex.ofReal_zero, zero_smul, sub_zero, mul_one] at hmv
  rw [zoneHK_zero c, map_zero, sub_zero] at hmv
  exact hmv

end

end RetainedSmallField
end CoreLean

end
