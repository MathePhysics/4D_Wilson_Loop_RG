module

public import CoreLean.CoverExtend
public import CoreLean.PolarisationDecay

@[expose] public section

/-! # The domains which are not small

BALABAN_CORE.tex (`7b1bc7ee4571`), proof of `lem:polarisation-covering`, "The domains which are not small": "`e^{−κd_j(X)} ⩽
e^{−2⁷(ℓ/(2^{10}M) − 2)}e^{−κ₁d_j(X)}` by the hypothesis on `κ`. Summing over `X` and `z` as in that proof … gives
`|∂_s∂_tΦ_l| ⩽ CM⁴K²E₀e^{−ℓ/(8M)}e^{−¼δ'|b₋ − b'₋|_∞/a}`".

A set within `D` of one of its points, `2D < ½ℓ₀`, is small relative to `ℓ₀` (`smallIn_of_dist`), so a domain which is not
small relative to `ℓ₀` has `d_j(X) ⩾ ℓ₀/(4Ma_j) − 2` (`linearSize_ge_of_not_smallIn`; the core's chain of cubes gives
`ℓ₀/(2^{10}Ma_j) − 2`). The sum `Φ_l` of the terms over the domains which are not small (`polPhiLg`) then satisfies the
bound of `polarisation_decay` with the further factor `e^{256}e^{−2⁷ℓ₀/(4Ma_j)}`, for `κ ⩾ κ₁ + 2⁷`: in the bound of a
term `e^{−κd} ⩽ e^{256}e^{−2⁷ℓ₀/(4Ma_j)}e^{−(κ − 2⁷)d}`, and the sum over the domains is that of `polarisation_decay`
with `κ − 2⁷` (`decay_large`).
* `smallIn_of_dist`, `linearSize_ge_of_not_smallIn`, `polPhiLg`, `decay_large`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge MultiscaleAverages Cover

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

omit [NeZero N] in
/-- **A set within `D` of one of its points, `2D < ½ℓ₀`, is small relative to `ℓ₀`.** -/
lemma smallIn_of_dist {p ℓ₀ : ℝ} {X : Set (Tor p)} {z₀ : Tor p} {D : ℝ} (hD : ∀ z ∈ X, dist z z₀ ≤ D)
    (h : 2 * D < ℓ₀ / 2) : SmallIn p ℓ₀ X := by
  choose r₀ hr₀ using fun μ => QuotientAddGroup.mk_surjective (z₀ μ)
  refine ⟨fun μ => r₀ μ - D, 2 * D, h, fun z hz => ?_⟩
  have ht : ∀ μ, ∃ t : ℝ, z μ = ((r₀ μ + t : ℝ) : AddCircle p) ∧ |t| ≤ D := fun μ => by
    obtain ⟨t, h1, h2⟩ := exists_rep_near (r₀ μ) (z μ)
    refine ⟨t, h1, ?_⟩
    rw [h2]
    have e : ((r₀ μ : ℝ) : AddCircle p) = z₀ μ := hr₀ μ
    rw [e, ← dist_eq_norm]
    exact (dist_le_pi_dist z z₀ μ).trans (hD z hz)
  choose t ht1 ht2 using ht
  refine ⟨fun μ => r₀ μ + t μ, fun μ => ⟨?_, ?_⟩, funext fun μ => (ht1 μ).symm⟩
  · have := (abs_le.1 (ht2 μ)).1; linarith
  · have := (abs_le.1 (ht2 μ)).2; linarith

omit [NeZero N] in
/-- **A domain which is not small relative to `ℓ₀` is large**: `d_j(X) ⩾ ℓ₀/(4Ma_j) − 2`. -/
lemma linearSize_ge_of_not_smallIn (S : SeqDom) {j : ℕ} (hj : j ≤ S.k) {X : Set (Tor (ellT S.L S.mT))}
    (hX : IsLocDomain S j X) {ℓ₀ : ℝ} (hℓ₀ : 0 < ℓ₀) (hns : ¬ SmallIn (ellT S.L S.mT) ℓ₀ X) :
    ℓ₀ / (4 * gridSide S (S.L ^ S.mM) j) - 2 ≤ linearSize S j X := by
  have hs : 0 < gridSide S (S.L ^ S.mM) j := gridSide_pos S S.mM j
  obtain ⟨z₀, hz₀⟩ : X.Nonempty := by
    by_contra hne
    rw [not_nonempty_iff_eq_empty] at hne
    exact hns (hne ▸ ⟨0, 0, by linarith, empty_subset _⟩)
  by_contra hlt
  push Not at hlt
  refine hns (smallIn_of_dist (z₀ := z₀) (D := gridSide S (S.L ^ S.mM) j * (linearSize S j X + 2))
    (fun z hz => dist_le_linearSize S hj hX hz hz₀) ?_)
  have h1 : linearSize S j X + 2 < ℓ₀ / (4 * gridSide S (S.L ^ S.mM) j) := by linarith
  rw [lt_div_iff₀ (by positivity)] at h1
  nlinarith

open Classical in
/-- The sum of the terms over the domains which are not small relative to `ℓ₀`. -/
def polPhiLg (S : SeqDom) {hG : G.LieInput} {Q : PairSetting hG S} {j : ℕ} {hj : j ≤ S.k} (c : ZoneChart S Q univ j hj)
    (E : TermFamily (N := N) S) (ℓ₀ : ℝ) (B : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG) : ℂ :=
  ∑ y : Site (nn (hS S) S.mT S.k j), ∑ X ∈ (polDomains S hj (levelPoint S j y)).filter
    (fun X => ¬ SmallIn (ellT S.L S.mT) ℓ₀ X), nearTerm c E X (levelPoint S j y) B

open Classical in
/-- **The bound of the polarisation over the domains which are not small** (see the module documentation). -/
theorem decay_large (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ a₆ C₂₀ δ : ℝ, 0 < a₆ ∧ 0 < C₂₀ ∧ 0 < δ ∧
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → Q.βd ≤ Q.P.βb →
    ∀ {j : ℕ} (_ : 1 ≤ j) (hj : j ≤ S.k) (c : ZoneChart S Q univ j hj) {α₀ α₁ E₀ κ : ℝ},
      0 < α₀ → 0 < α₁ → 0 < E₀ → 2 ^ 9 * (6 * Real.log 2 + 1) + 2 + 2 ^ 7 ≤ κ →
      ∀ T : RegularTerms (S := S) Q j α₀ α₁ E₀ κ, ∀ ℓ₀ : ℝ, 0 < ℓ₀ →
      ∀ (B₁ B₂ : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG) (b b' : LBond (zoneT S Q univ j hj)),
        (∀ cb, B₁ cb ≠ 0 → cb = b) → (∀ cb, B₂ cb ≠ 0 → cb = b') →
        ‖iteratedFDeriv ℂ 2 (polPhiLg S c T.E ℓ₀) 0 ![B₁, B₂]‖ ≤
          (C₂₀ / min (min α₀ a₆) (min α₁ a₆)) ^ 2 * Real.exp (3 / 2) * (2 ^ 8 * (2 ^ (6 * 2 ^ 10) + 1)) *
            (2 / (1 - Real.exp (-(min δ ((S.L : ℝ) ^ S.mM)⁻¹ / 2 / 4)))) ^ 4 * E₀ *
            (Real.exp 256 * Real.exp (-(2 ^ 7 * (ℓ₀ / (4 * gridSide S (S.L ^ S.mM) j))))) *
            Real.exp (-(min δ ((S.L : ℝ) ^ S.mM)⁻¹ / 4) * (dist b.val.2.1 b'.val.2.1 / sp S.L S.k j)) *
            (‖B₁‖ * ‖B₂‖) := by
  classical
  obtain ⟨a₆, c₁₅, c₂₀, C₂₀, ha₆, hc₁₅, hc₂₀, hC₂₀, hND⟩ := near_derivatives G hG hGc hconn R₀ P₀ hP₀
  have hP₀δ : 0 < P₀.δ := P₀.δ_pos
  refine ⟨a₆, C₂₀, P₀.δ / 2, ha₆, hC₂₀, by positivity, ?_⟩
  intro S Q hSL hSame hϱ hM hβd j hj1 hj c α₀ α₁ E₀ κ hα₀ hα₁ hE₀ hκ T ℓ₀ hℓ₀ B₁ B₂ b b' hB₁ hB₂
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
  have hgeo : 0 < 1 - Real.exp (-(δ'' / 2 / 4)) :=
    sub_pos.2 (Real.exp_lt_one_iff.2 (by have := hδ''0; linarith))
  set Λ := (2 / (1 - Real.exp (-(δ'' / 2 / 4)))) ^ 4 with hΛ
  have hΛ0 : 0 ≤ Λ := pow_nonneg (div_nonneg zero_le_two hgeo.le) 4
  set Fac := Real.exp 256 * Real.exp (-(2 ^ 7 * (ℓ₀ / (4 * gridSide S (S.L ^ S.mM) j)))) with hFac
  have hFac0 : 0 ≤ Fac := mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  set Bd : ℝ := 2 ^ 8 * (2 ^ (6 * 2 ^ 10) + 1) with hBd
  have hBd0 : 0 ≤ Bd := mul_nonneg (pow_nonneg zero_le_two 8) (add_nonneg (pow_nonneg zero_le_two _) zero_le_one)
  clear_value Bd
  set Dd := dist b.val.2.1 b'.val.2.1 / sp S.L S.k j with hDd
  set Kc := K ^ 2 * E₀ * Real.exp (3 / 2) * Real.exp (-(δ'' / 4) * Dd) * (‖B₁‖ * ‖B₂‖) with hKc
  have hKc0 : 0 ≤ Kc := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg K) hE₀.le) (Real.exp_pos _).le)
    (Real.exp_pos _).le) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hRHS : K ^ 2 * Real.exp (3 / 2) * Bd * Λ * E₀ * Fac * Real.exp (-(δ'' / 4) * Dd) * (‖B₁‖ * ‖B₂‖) =
      Kc * Fac * Bd * Λ := by rw [hKc]; ring
  rw [hRHS]
  -- the trivial cases
  by_cases h0 : B₁ = 0 ∨ B₂ = 0
  · have hz : iteratedFDeriv ℂ 2 (polPhiLg S c T.E ℓ₀) 0 ![B₁, B₂] = 0 := by
      rcases h0 with h | h
      · rw [h]; exact (iteratedFDeriv ℂ 2 (polPhiLg S c T.E ℓ₀) 0).map_coord_zero (0 : Fin 2) rfl
      · rw [h]; exact (iteratedFDeriv ℂ 2 (polPhiLg S c T.E ℓ₀) 0).map_coord_zero (1 : Fin 2) rfl
    rw [hz, norm_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg hKc0 hFac0) hBd0) hΛ0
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
  have hexpand : iteratedFDeriv ℂ 2 (polPhiLg S c T.E ℓ₀) 0 ![B₁, B₂] = ∑ y : Site (nn (hS S) S.mT S.k j),
      ∑ X ∈ (polDomains S hj (levelPoint S j y)).filter (fun X => ¬ SmallIn (ellT S.L S.mT) ℓ₀ X),
        iteratedFDeriv ℂ 2 (nearTerm c T.E X (levelPoint S j y)) 0 ![B₁, B₂] := by
    unfold polPhiLg
    have h1 : ∀ y ∈ (Finset.univ : Finset (Site (nn (hS S) S.mT S.k j))),
        ContDiffAt ℂ 2 (fun B => ∑ X ∈ (polDomains S hj (levelPoint S j y)).filter
          (fun X => ¬ SmallIn (ellT S.L S.mT) ℓ₀ X), nearTerm c T.E X (levelPoint S j y) B) 0 :=
      fun y _ => ContDiffAt.sum fun X hX => hcd y X (Finset.mem_filter.1 hX).1
    rw [iteratedFDeriv_finsetSum_apply h1]
    simp only [sum_apply]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [iteratedFDeriv_finsetSum_apply (fun X hX => hcd y X (Finset.mem_filter.1 hX).1),
      sum_apply]
  rw [hexpand]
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
  -- the domains which are not small
  have hterm2 : ∀ y : Site (nn (hS S) S.mT S.k j), ∀ X ∈ (polDomains S hj (levelPoint S j y)).filter
      (fun X => ¬ SmallIn (ellT S.L S.mT) ℓ₀ X),
      ‖iteratedFDeriv ℂ 2 (nearTerm c T.E X (levelPoint S j y)) 0 ![B₁, B₂]‖ ≤
        Kc * Fac * (Real.exp (-((δ'' / 2) * (dist (levelPoint S j y) b.val.2.1 / sp S.L S.k j))) *
          Real.exp (-(κ - 2 ^ 7 - 3 / 4) * linearSize S j X)) := by
    intro y X hX
    obtain ⟨hXp, hns⟩ := Finset.mem_filter.1 hX
    refine (hterm y X hXp).trans ?_
    have hd := linearSize_ge_of_not_smallIn S hj ((mem_polDomains S hj _ X).1 hXp).1 hℓ₀ hns
    have hexp2 : Real.exp (-(κ - 3 / 4) * linearSize S j X) ≤
        Fac * Real.exp (-(κ - 2 ^ 7 - 3 / 4) * linearSize S j X) := by
      rw [hFac, ← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.2
      linarith
    calc Kc * (Real.exp (-((δ'' / 2) * (dist (levelPoint S j y) b.val.2.1 / sp S.L S.k j))) *
          Real.exp (-(κ - 3 / 4) * linearSize S j X))
        ≤ Kc * (Real.exp (-((δ'' / 2) * (dist (levelPoint S j y) b.val.2.1 / sp S.L S.k j))) *
          (Fac * Real.exp (-(κ - 2 ^ 7 - 3 / 4) * linearSize S j X))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp2 (Real.exp_pos _).le) hKc0
      _ = Kc * Fac * (Real.exp (-((δ'' / 2) * (dist (levelPoint S j y) b.val.2.1 / sp S.L S.k j))) *
          Real.exp (-(κ - 2 ^ 7 - 3 / 4) * linearSize S j X)) := by ring
  -- the sums
  have hκ' : 2 ^ 9 * (6 * Real.log 2 + 1) ≤ κ - 2 ^ 7 - 3 / 4 := by linarith
  have hlat := lattice_exp_sum S hj (zone_univ_TL S Q hj b) (c := δ'' / 2) (by positivity)
  have hKF : 0 ≤ Kc * Fac := mul_nonneg hKc0 hFac0
  calc ‖∑ y : Site (nn (hS S) S.mT S.k j), ∑ X ∈ (polDomains S hj (levelPoint S j y)).filter
        (fun X => ¬ SmallIn (ellT S.L S.mT) ℓ₀ X),
        iteratedFDeriv ℂ 2 (nearTerm c T.E X (levelPoint S j y)) 0 ![B₁, B₂]‖
      ≤ ∑ y : Site (nn (hS S) S.mT S.k j), ∑ X ∈ (polDomains S hj (levelPoint S j y)).filter
          (fun X => ¬ SmallIn (ellT S.L S.mT) ℓ₀ X),
          ‖iteratedFDeriv ℂ 2 (nearTerm c T.E X (levelPoint S j y)) 0 ![B₁, B₂]‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => norm_sum_le _ _)
    _ ≤ ∑ y : Site (nn (hS S) S.mT S.k j), ∑ X ∈ (polDomains S hj (levelPoint S j y)).filter
          (fun X => ¬ SmallIn (ellT S.L S.mT) ℓ₀ X),
          Kc * Fac * (Real.exp (-((δ'' / 2) * (dist (levelPoint S j y) b.val.2.1 / sp S.L S.k j))) *
            Real.exp (-(κ - 2 ^ 7 - 3 / 4) * linearSize S j X)) :=
        Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun X hX => hterm2 y X hX
    _ = ∑ y : Site (nn (hS S) S.mT S.k j),
          Kc * Fac * (Real.exp (-((δ'' / 2) * (dist (levelPoint S j y) b.val.2.1 / sp S.L S.k j))) *
            ∑ X ∈ (polDomains S hj (levelPoint S j y)).filter (fun X => ¬ SmallIn (ellT S.L S.mT) ℓ₀ X),
              Real.exp (-(κ - 2 ^ 7 - 3 / 4) * linearSize S j X)) := by
        simp only [Finset.mul_sum]
    _ ≤ ∑ y : Site (nn (hS S) S.mT S.k j),
          Kc * Fac * (Real.exp (-((δ'' / 2) * (dist (levelPoint S j y) b.val.2.1 / sp S.L S.k j))) * Bd) :=
        Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ => (Real.exp_pos _).le).trans (domain_sum_point S hj hκ' _)).trans_eq hBd.symm)
            (Real.exp_pos _).le) hKF
    _ = Kc * Fac * Bd * ∑ y : Site (nn (hS S) S.mT S.k j),
          Real.exp (-((δ'' / 2) * (dist (levelPoint S j y) b.val.2.1 / sp S.L S.k j))) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => ?_; ring
    _ ≤ Kc * Fac * Bd * Λ := mul_le_mul_of_nonneg_left hlat (mul_nonneg hKF hBd0)

end RetainedSmallField
end CoreLean

end
