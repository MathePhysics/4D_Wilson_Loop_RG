module

public import CoreLean.PolarisationDecay

@[expose] public section

/-! # The far terms of the torus function

BALABAN_CORE.tex (`4ce7812bd99d`), proof of `lem:near-function`, "(c): the comparison", first: "the terms of `Π` with
domains `X ⊄ □^{∼2}`. By the proof of Proposition `prop:polarisation`(i), such a term is at most
`K₀²E₀e^{−κd_j(X)}e^{−δ₆max{dist(X, b), dist(X, c)}}`. If `diam X < ½R`, then `dist(X, b) ⩾ R` …; if `diam X ⩾ ½R`, then
`d_j(X) ⩾ 1/(4h) − 2` … Summing as in (b) gives at most `ϑK₀²Φ⁰e^{−δ|x' − x|₁}/4`".

For a set of far domains with `2R ⩽ t_y + M(d_j(X) + 2)` at the points `y ∈ X`, `t_y = |y − b₋|_∞/a_j` (for `X ⊄ □^{∼2}`
and `b₋ ∈ □` this holds with `R` the half side of the gap, `cube2_far_gap`), each term of the proof of
`polarisation_decay`, `Kc·e^{−δ''t_y/2}e^{−(κ − ¾)d}`, is at most `Kc·e^{½}e^{−δ''R/2}·e^{−δ''t_y/4}e^{−(κ − 1)d}`, since
`δ''t_y/4 + d/4 ⩾ (δ''/4)(t_y + M(d + 2)) − ½` by `δ''M ⩽ 1`; the sums over `X ∋ y` and over `y` are those of
`polarisation_decay`, with `κ − 1` and the rate `δ''/4` (`far_pairs_bound`). This replaces the core's two cases by one
estimate with the same factor `e^{−δ''R/2}`.
* `far_split`, `far_pairs_bound`. -/

open Set Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge MultiscaleAverages

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The splitting of the factor of a far term.** -/
theorem far_split {δ'' M R t d κ : ℝ} (hδ0 : 0 ≤ δ'') (hM : δ'' * M ≤ 1) (hd : 0 ≤ d)
    (hfar : 2 * R ≤ t + M * (d + 2)) :
    Real.exp (-((δ'' / 2) * t)) * Real.exp (-(κ - 3 / 4) * d) ≤
      Real.exp (1 / 2) * Real.exp (-(δ'' / 2) * R) * (Real.exp (-((δ'' / 4) * t)) * Real.exp (-(κ - 1) * d)) := by
  simp only [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h1 : δ'' * M * (d + 2) ≤ d + 2 := mul_le_of_le_one_left (by linarith) hM
  have h2 : δ'' * (2 * R) ≤ δ'' * (t + M * (d + 2)) := mul_le_mul_of_nonneg_left hfar hδ0
  nlinarith

open Classical in
/-- **The far terms of the torus function** (see the module documentation). -/
theorem far_pairs_bound (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ a₆ C₂₀ : ℝ, 0 < a₆ ∧ 0 < C₂₀ ∧
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → Q.βd ≤ Q.P.βb →
    ∀ {j : ℕ} (_ : 1 ≤ j) (hj : j ≤ S.k) (c : ZoneChart S Q univ j hj) {α₀ α₁ E₀ κ : ℝ},
      0 < α₀ → 0 < α₁ → 0 < E₀ → 2 ^ 9 * (6 * Real.log 2 + 1) + 3 ≤ κ →
      ∀ T : RegularTerms (S := S) Q j α₀ α₁ E₀ κ,
      ∀ (Far : Set (Tor (ellT S.L S.mT)) → Prop) [DecidablePred Far] (Rr : ℝ),
      ∀ (B₁ B₂ : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG) (b b' : LBond (zoneT S Q univ j hj)),
        (∀ cb, B₁ cb ≠ 0 → cb = b) → (∀ cb, B₂ cb ≠ 0 → cb = b') →
        (∀ y : Site (nn (hS S) S.mT S.k j), ∀ X ∈ polDomains S hj (levelPoint S j y), Far X →
          2 * Rr ≤ dist (levelPoint S j y) b.val.2.1 / sp S.L S.k j + (S.L : ℝ) ^ S.mM * (linearSize S j X + 2)) →
        ‖∑ y : Site (nn (hS S) S.mT S.k j), ∑ X ∈ (polDomains S hj (levelPoint S j y)).filter Far,
            iteratedFDeriv ℂ 2 (nearTerm c T.E X (levelPoint S j y)) 0 ![B₁, B₂]‖ ≤
          (C₂₀ / min (min α₀ a₆) (min α₁ a₆)) ^ 2 * Real.exp (3 / 2) * (2 ^ 8 * (2 ^ (6 * 2 ^ 10) + 1)) *
            (2 / (1 - Real.exp (-(min (P₀.δ / 2) ((S.L : ℝ) ^ S.mM)⁻¹ / 4 / 4)))) ^ 4 * E₀ *
            Real.exp (-(min (P₀.δ / 2) ((S.L : ℝ) ^ S.mM)⁻¹ / 4) * (dist b.val.2.1 b'.val.2.1 / sp S.L S.k j)) *
            (‖B₁‖ * ‖B₂‖) * (Real.exp (1 / 2) * Real.exp (-(min (P₀.δ / 2) ((S.L : ℝ) ^ S.mM)⁻¹ / 2) * Rr)) := by
  classical
  obtain ⟨a₆, c₁₅, c₂₀, C₂₀, ha₆, hc₁₅, hc₂₀, hC₂₀, hND⟩ := near_derivatives G hG hGc hconn R₀ P₀ hP₀
  have hP₀δ : 0 < P₀.δ := P₀.δ_pos
  refine ⟨a₆, C₂₀, ha₆, hC₂₀, ?_⟩
  intro S Q hSL hSame hϱ hM hβd j hj1 hj c α₀ α₁ E₀ κ hα₀ hα₁ hE₀ hκ T Far _ Rr B₁ B₂ b b' hB₁ hB₂ hfar
  -- the constants
  have hα₀'p : 0 < min α₀ a₆ := lt_min hα₀ ha₆
  have hα₁'p : 0 < min α₁ a₆ := lt_min hα₁ ha₆
  have hmin'p : 0 < min (min α₀ a₆) (min α₁ a₆) := lt_min hα₀'p hα₁'p
  set T' := T.mono (min_le_left α₀ a₆) (min_le_left α₁ a₆) with hT'
  set K := C₂₀ / min (min α₀ a₆) (min α₁ a₆) with hK
  set δ'' := min (P₀.δ / 2) ((S.L : ℝ) ^ S.mM)⁻¹ with hδ''
  have hLM : 0 < (S.L : ℝ) ^ S.mM := by have := S.Lpos; positivity
  have hδ''0 : 0 < δ'' := lt_min (by positivity) (inv_pos.2 hLM)
  have hδ''M : δ'' * (S.L : ℝ) ^ S.mM ≤ 1 := by
    calc δ'' * (S.L : ℝ) ^ S.mM ≤ ((S.L : ℝ) ^ S.mM)⁻¹ * (S.L : ℝ) ^ S.mM :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hLM.le
      _ = 1 := inv_mul_cancel₀ hLM.ne'
  have hsp := Lattices.sp_pos (k := S.k) S.Lpos j
  have hgeo : 0 < 1 - Real.exp (-(δ'' / 4 / 4)) :=
    sub_pos.2 (Real.exp_lt_one_iff.2 (by have := hδ''0; linarith))
  set Λ := (2 / (1 - Real.exp (-(δ'' / 4 / 4)))) ^ 4 with hΛ
  have hΛ0 : 0 ≤ Λ := pow_nonneg (div_nonneg zero_le_two hgeo.le) 4
  set Fr := Real.exp (1 / 2) * Real.exp (-(δ'' / 2) * Rr) with hFr
  have hFr0 : 0 ≤ Fr := mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  set Bd : ℝ := 2 ^ 8 * (2 ^ (6 * 2 ^ 10) + 1) with hBd
  have hBd0 : 0 ≤ Bd := mul_nonneg (pow_nonneg zero_le_two 8) (add_nonneg (pow_nonneg zero_le_two _) zero_le_one)
  clear_value Bd
  set Dd := dist b.val.2.1 b'.val.2.1 / sp S.L S.k j with hDd
  set Kc := K ^ 2 * E₀ * Real.exp (3 / 2) * Real.exp (-(δ'' / 4) * Dd) * (‖B₁‖ * ‖B₂‖) with hKc
  have hKc0 : 0 ≤ Kc := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg K) hE₀.le) (Real.exp_pos _).le)
    (Real.exp_pos _).le) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hRHS : K ^ 2 * Real.exp (3 / 2) * Bd * Λ * E₀ * Real.exp (-(δ'' / 4) * Dd) * (‖B₁‖ * ‖B₂‖) * Fr =
      Kc * Fr * Bd * Λ := by rw [hKc]; ring
  rw [hRHS]
  -- the trivial cases
  by_cases h0 : B₁ = 0 ∨ B₂ = 0
  · have hz : ∀ y : Site (nn (hS S) S.mT S.k j), ∀ X : Set (Tor (ellT S.L S.mT)),
        iteratedFDeriv ℂ 2 (nearTerm c T.E X (levelPoint S j y)) 0 ![B₁, B₂] = 0 := fun y X => by
      rcases h0 with h | h
      · rw [h]; exact (iteratedFDeriv ℂ 2 (nearTerm c T.E X (levelPoint S j y)) 0).map_coord_zero (0 : Fin 2) rfl
      · rw [h]; exact (iteratedFDeriv ℂ 2 (nearTerm c T.E X (levelPoint S j y)) 0).map_coord_zero (1 : Fin 2) rfl
    simp only [hz, Finset.sum_const_zero, norm_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg hKc0 hFr0) hBd0) hΛ0
  push Not at h0
  obtain ⟨hB₁0, hB₂0⟩ := h0
  have hb : B₁ b ≠ 0 := by
    intro hb; apply hB₁0; funext cb; by_contra hcb; have e := hB₁ cb hcb; subst e; exact hcb hb
  have hb' : B₂ b' ≠ 0 := by
    intro hb; apply hB₂0; funext cb; by_contra hcb; have e := hB₂ cb hcb; subst e; exact hcb hb
  -- the bounds of the terms, `prop:near-derivatives`(ii)
  obtain ⟨-, -, hterms⟩ := hND S Q hSL hSame hϱ hM hβd (n := j) (j := j) hj hj1 (le_refl j) (Z := univ)
    (isCubeUnion_univ S S.mM (j - 1)) c
  have hfac : ∀ y : Site (nn (hS S) S.mT S.k j), ∀ X ∈ polDomains S hj (levelPoint S j y),
      AnalyticAt ℂ (nearTerm c T.E X (levelPoint S j y)) 0 ∧
      ∀ (v : Fin 2 → LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG) (i₀ : Fin 2),
        ‖iteratedFDeriv ℂ 2 (nearTerm c T.E X (levelPoint S j y)) 0 v‖ ≤ K ^ 2 *
          (E₀ * Real.exp (-κ * linearSize S j X)) *
          Real.exp (-(P₀.δ / 2) * supportDist (zoneT S Q univ j hj) X j (v i₀)) * ∏ i, ‖v i‖ := by
    intro y X hX
    obtain ⟨-, -, hAnB, hDer, -⟩ := hterms ((mem_polDomains S hj _ X).1 hX).1
      (fun _ _ w hw => absurd (mem_univ w) hw) hα₀'p hα₁'p (min_le_right _ _) (min_le_right _ _) T'
      (levelPoint S j y) ⟨RetainedGauge.levelPoint_mem_lattice S hj y, ((mem_polDomains S hj _ X).1 hX).2⟩
    refine ⟨(hAnB 0 (by rw [norm_zero]; positivity)).1, fun v i₀ => ?_⟩
    exact hDer 2 (by norm_num) (by norm_num) 0 (by rw [norm_zero]; positivity) v i₀
  have hcd : ∀ y : Site (nn (hS S) S.mT S.k j), ∀ X ∈ polDomains S hj (levelPoint S j y),
      ContDiffAt ℂ 2 (nearTerm c T.E X (levelPoint S j y)) 0 :=
    fun y X hX => (hfac y X hX).1.contDiffAt
  -- the bound of a term
  have hterm : ∀ y : Site (nn (hS S) S.mT S.k j), ∀ X ∈ polDomains S hj (levelPoint S j y),
      ‖iteratedFDeriv ℂ 2 (nearTerm c T.E X (levelPoint S j y)) 0 ![B₁, B₂]‖ ≤
        Kc * (Real.exp (-((δ'' / 2) * (dist (levelPoint S j y) b.val.2.1 / sp S.L S.k j))) *
          Real.exp (-(κ - 3 / 4) * linearSize S j X)) := by
    intro y X hX
    obtain ⟨hXd, hyX⟩ := (mem_polDomains S hj _ X).1 hX
    have hd0 : 0 ≤ linearSize S j X := by
      rw [linearSize_eq_size S hj]; exact size_nonneg (gridSide_pos S S.mM j) _
    have hD : ∀ z ∈ X, ∀ z' ∈ X, dist z z' ≤ gridSide S (S.L ^ S.mM) j * (linearSize S j X + 2) :=
      fun z hz z' hz' => dist_le_linearSize S hj hXd hz hz'
    -- a fine site of `X`
    have hy0 : levelPoint S j y ∈ (zoneT S Q univ j hj).TL 0 :=
      SFBounds.T_zero_of_mem S (RetainedGauge.levelPoint_mem_lattice S hj y)
    have hx : (zoneT S Q univ j hj).ef (crd (zoneT S Q univ j hj) 0 (levelPoint S j y)) ∈ X := by
      rw [BlockFormDirichlet.LayerBump.ef_crd0 (zoneT S Q univ j hj) hy0]; exact hyX
    have hne₁ : ∃ x : Site (SequenceAverages.N0 (zoneT S Q univ j hj)), ∃ cb : LBond (zoneT S Q univ j hj),
        (zoneT S Q univ j hj).ef x ∈ X ∧ (![B₁, B₂] : Fin 2 → _) 0 cb ≠ 0 := ⟨_, b, hx, hb⟩
    have hne₂ : ∃ x : Site (SequenceAverages.N0 (zoneT S Q univ j hj)), ∃ cb : LBond (zoneT S Q univ j hj),
        (zoneT S Q univ j hj).ef x ∈ X ∧ (![B₁, B₂] : Fin 2 → _) 1 cb ≠ 0 := ⟨_, b', hx, hb'⟩
    -- the distances of `X` from the bonds
    have hgs : gridSide S (S.L ^ S.mM) j * (linearSize S j X + 2) / sp S.L S.k j =
        (S.L : ℝ) ^ S.mM * (linearSize S j X + 2) := by
      unfold gridSide; push_cast; field_simp
    have hs₁ : (dist (levelPoint S j y) b.val.2.1 - gridSide S (S.L ^ S.mM) j * (linearSize S j X + 2)) /
        sp S.L S.k j ≤ supportDist (zoneT S Q univ j hj) X j ((![B₁, B₂] : Fin 2 → _) 0) :=
      supportDist_ge_point (zoneT S Q univ j hj) X j ((![B₁, B₂] : Fin 2 → _) 0) hD hyX hne₁ (cb₀ := b) hB₁
    have hs₁₂ : (dist b.val.2.1 b'.val.2.1 - gridSide S (S.L ^ S.mM) j * (linearSize S j X + 2)) /
        sp S.L S.k j ≤ supportDist (zoneT S Q univ j hj) X j ((![B₁, B₂] : Fin 2 → _) 0) +
          supportDist (zoneT S Q univ j hj) X j ((![B₁, B₂] : Fin 2 → _) 1) :=
      supportDist_add_ge (zoneT S Q univ j hj) X j ((![B₁, B₂] : Fin 2 → _) 0)
        ((![B₁, B₂] : Fin 2 → _) 1) hD hne₁ hne₂ hB₁ hB₂
    rw [sub_div, hgs] at hs₁ hs₁₂
    have hmin := decay_arith (δ := P₀.δ / 2) (δ'' := δ'') (M := (S.L : ℝ) ^ S.mM) hδ''0.le (min_le_left _ _)
      hδ''M hd0 hs₁ hs₁₂ (supportDist_nonneg _ _ _ _)
    -- the two bounds of `prop:near-derivatives`(ii)
    have hb0 := (hfac y X hX).2 ![B₁, B₂] 0
    have hb1 := (hfac y X hX).2 ![B₁, B₂] 1
    have hprod : ∏ i, ‖(![B₁, B₂] : Fin 2 → LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG) i‖ =
        ‖B₁‖ * ‖B₂‖ := by
      rw [Fin.prod_univ_two]; rfl
    rw [hprod] at hb0 hb1
    have hA : 0 ≤ K ^ 2 * (E₀ * Real.exp (-κ * linearSize S j X)) :=
      mul_nonneg (sq_nonneg K) (mul_nonneg hE₀.le (Real.exp_pos _).le)
    have hP : 0 ≤ ‖B₁‖ * ‖B₂‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
    have hle : ‖iteratedFDeriv ℂ 2 (nearTerm c T.E X (levelPoint S j y)) 0 ![B₁, B₂]‖ ≤
        K ^ 2 * (E₀ * Real.exp (-κ * linearSize S j X)) *
          min (Real.exp (-(P₀.δ / 2) * supportDist (zoneT S Q univ j hj) X j ((![B₁, B₂] : Fin 2 → _) 0)))
            (Real.exp (-(P₀.δ / 2) * supportDist (zoneT S Q univ j hj) X j ((![B₁, B₂] : Fin 2 → _) 1))) *
          (‖B₁‖ * ‖B₂‖) := by
      rcases le_total (Real.exp (-(P₀.δ / 2) * supportDist (zoneT S Q univ j hj) X j ((![B₁, B₂] : Fin 2 → _) 0)))
          (Real.exp (-(P₀.δ / 2) * supportDist (zoneT S Q univ j hj) X j ((![B₁, B₂] : Fin 2 → _) 1))) with h | h
      · rw [min_eq_left h]; exact hb0
      · rw [min_eq_right h]; exact hb1
    refine hle.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmin hA) hP).trans (le_of_eq ?_))
    calc K ^ 2 * (E₀ * Real.exp (-κ * linearSize S j X)) *
          Real.exp (-(δ'' / 4) * Dd - δ'' / 2 * (dist (levelPoint S j y) b.val.2.1 / sp S.L S.k j) +
            3 / 4 * (linearSize S j X + 2)) * (‖B₁‖ * ‖B₂‖) =
        K ^ 2 * E₀ * (Real.exp (-κ * linearSize S j X) *
          Real.exp (-(δ'' / 4) * Dd - δ'' / 2 * (dist (levelPoint S j y) b.val.2.1 / sp S.L S.k j) +
            3 / 4 * (linearSize S j X + 2))) * (‖B₁‖ * ‖B₂‖) := by ring
      _ = _ := by rw [exp_split, hKc]; ring
  -- the sums
  have hκ' : 2 ^ 9 * (6 * Real.log 2 + 1) ≤ κ - 1 := by linarith
  have hlat := lattice_exp_sum S hj (zone_univ_TL S Q hj b) (c := δ'' / 4) (by positivity)
  have hterm' : ∀ y : Site (nn (hS S) S.mT S.k j), ∀ X ∈ (polDomains S hj (levelPoint S j y)).filter Far,
      ‖iteratedFDeriv ℂ 2 (nearTerm c T.E X (levelPoint S j y)) 0 ![B₁, B₂]‖ ≤
        Kc * Fr * (Real.exp (-((δ'' / 4) * (dist (levelPoint S j y) b.val.2.1 / sp S.L S.k j))) *
          Real.exp (-(κ - 1) * linearSize S j X)) := by
    intro y X hX
    rw [Finset.mem_filter] at hX
    have hd0 : 0 ≤ linearSize S j X := by
      rw [linearSize_eq_size S hj]; exact size_nonneg (gridSide_pos S S.mM j) _
    have hsp' := far_split (κ := κ) hδ''0.le hδ''M hd0 (hfar y X hX.1 hX.2)
    refine (hterm y X hX.1).trans ?_
    rw [mul_assoc Kc Fr]
    exact mul_le_mul_of_nonneg_left (hsp'.trans_eq (by rw [hFr])) hKc0
  calc ‖∑ y : Site (nn (hS S) S.mT S.k j), ∑ X ∈ (polDomains S hj (levelPoint S j y)).filter Far,
        iteratedFDeriv ℂ 2 (nearTerm c T.E X (levelPoint S j y)) 0 ![B₁, B₂]‖
      ≤ ∑ y : Site (nn (hS S) S.mT S.k j), ∑ X ∈ (polDomains S hj (levelPoint S j y)).filter Far,
          ‖iteratedFDeriv ℂ 2 (nearTerm c T.E X (levelPoint S j y)) 0 ![B₁, B₂]‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => norm_sum_le _ _)
    _ ≤ ∑ y : Site (nn (hS S) S.mT S.k j), ∑ X ∈ (polDomains S hj (levelPoint S j y)).filter Far,
          Kc * Fr * (Real.exp (-((δ'' / 4) * (dist (levelPoint S j y) b.val.2.1 / sp S.L S.k j))) *
            Real.exp (-(κ - 1) * linearSize S j X)) :=
        Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun X hX => hterm' y X hX
    _ = ∑ y : Site (nn (hS S) S.mT S.k j),
          Kc * Fr * (Real.exp (-((δ'' / 4) * (dist (levelPoint S j y) b.val.2.1 / sp S.L S.k j))) *
            ∑ X ∈ (polDomains S hj (levelPoint S j y)).filter Far, Real.exp (-(κ - 1) * linearSize S j X)) := by
        simp only [Finset.mul_sum]
    _ ≤ ∑ y : Site (nn (hS S) S.mT S.k j),
          Kc * Fr * (Real.exp (-((δ'' / 4) * (dist (levelPoint S j y) b.val.2.1 / sp S.L S.k j))) * Bd) := by
        refine Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le) (mul_nonneg hKc0 hFr0)
        refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun _ _ _ => (Real.exp_pos _).le).trans ?_
        exact (domain_sum_point S hj hκ' _).trans_eq hBd.symm
    _ = Kc * Fr * Bd * ∑ y : Site (nn (hS S) S.mT S.k j),
          Real.exp (-((δ'' / 4) * (dist (levelPoint S j y) b.val.2.1 / sp S.L S.k j))) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => ?_; ring
    _ ≤ Kc * Fr * Bd * Λ := mul_le_mul_of_nonneg_left hlat (mul_nonneg (mul_nonneg hKc0 hFr0) hBd0)

end RetainedSmallField
end CoreLean

end
