module

public import CoreLean.LACubeScale2
public import CoreLean.LACubeScale3

@[expose] public section

/-! # A cube constituent at one scale: the bound

BALABAN_CORE.tex, proof of `prop:localised-action`, "The constituents of the third kind": the sum
`eq:cube-constituent-split` at one scale `j` is `N_{□,j}` plus the parts `⁽¹⁾`, `⁽²⁾`, `⁽³⁾`, and "We bound the four parts
with the numbers `S_τ ≔ |w_τ|S_𝖥` of Lemma `box-function`(iii) […] A point of `T^{(j)}` lies in at most `2⁴` cubes of
`π_j`, and by `eq:domain-sum` […] `eq:domain-sum-tail`".

`KCube_scale_bound`: for the cube `k` at scale `m` given by the data `D` of `lem:cube-terms`, a scale `j` with
`1 ≤ j ≤ m`, and the hypotheses of `lem:cube-terms` at the scale `j`, the sum over the terms of `eq:cube-constituent` at
the scale `j` is bounded by `partsRHS`: the bound of `N_{□,j}` (`cube_terms_near_function`), and for each part the
bound of its terms (`part1_*`, `part2_*`, `part3_*`) summed with `eq:domain-sum-tail` over the points `Z` of `T^{(j)}`
in `□^{∼4}` and over the sites `Zs` of the action terms in `□^{∼4}` (`scale_bound`). The constants of the lemmata are
replaced by their sums (`C`, `C₂₀`, `c₁₅`, `C_M`) and the thresholds by their minima (`c₀`, `a`). -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete MultiscaleAverages
  RetainedVariational RetainedGauge WalkLocal StepCubes BlockFormDirichlet Transports RetainedAxialRepresentative

theorem one_add_div_pow_le {x y m : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hm : 0 < m) (p : ℕ) :
    (1 + x / m) ^ p ≤ (1 + y / m) ^ p :=
  pow_le_pow_left₀ (add_nonneg zero_le_one (div_nonneg hx hm.le))
    (by linarith [div_le_div_of_nonneg_right hxy hm.le]) p

theorem coeff_le {x X y Y m : ℝ} (p : ℕ) (hx : 0 ≤ x) (hxX : x ≤ X) (hy : 0 ≤ y) (hyY : y ≤ Y) (hm : 0 < m) :
    x * (1 + y / m) ^ p ≤ X * (1 + Y / m) ^ p :=
  mul_le_mul hxX (one_add_div_pow_le hy hyY hm p) (pow_nonneg (add_nonneg zero_le_one (div_nonneg hy hm.le)) _)
    (hx.trans hxX)

theorem sq_coeff_le {c c' m : ℝ} (hc : 0 ≤ c) (hcc : c ≤ c') (hm : 0 < m) :
    1600 * (c * m) ^ 2 ≤ 1600 * (c' * m) ^ 2 :=
  mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hc hm.le) (mul_le_mul_of_nonneg_right hcc hm.le) 2)
    (by norm_num)

theorem le_of_coeff {a b x y z : ℝ} (hab : a ≤ b) (hx : 0 ≤ x) (h1 : y = a * x) (h2 : z = b * x) : y ≤ z := by
  rw [h1, h2]; exact mul_le_mul_of_nonneg_right hab hx

theorem cube2_sub_cube4 {S : SeqDom} {m : ℕ} (hm : m ≤ S.k) (k : Fin 4 → Fin (stepQ S m)) :
    cube2 S m k ⊆ cube4 S m k := fun w hw => by
  have := (mem_tilde_iff (S := S) hm k 2).1 hw
  refine (mem_tilde_iff (S := S) hm k 4).2 ?_
  have hs := stepSide_pos S m
  push_cast at this ⊢
  linarith

/-- **The bound of `scale_bound`**: `a` for `N_{□,j}`, and for the parts `A ∩ 𝒩`, `𝒩 ∖ A` (treated by the box, and
directly) and `A ∖ 𝒩` the bounds `K₁` of the terms (summed by `tailCount`) and `K₂` of the action terms. -/
def partsRHS {S : SeqDom} (Z : Finset (Tor (ellT S.L S.mT))) (Zs : Finset (Site (SequenceAverages.N0 S)))
    (κ a K₁b K₂b K₁d K₂d K₁d' K₂d' Dd' K₁e K₂e : ℝ) : ℝ :=
  a + (K₁b * tailCount Z κ 0 + K₂b * Zs.card) +
    ((K₁d * tailCount Z κ 0 + K₂d * Zs.card) + (K₁d' * tailCount Z κ Dd' + K₂d' * Zs.card)) +
    (K₁e * tailCount Z κ 0 + K₂e * Zs.card)

variable {N : ℕ} [NeZero N]

open Classical in
/-- **The cube constituent at one scale** (see the module documentation). -/
theorem KCube_scale_bound (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hN : 1 ≤ N) (R₀ : SeqDom)
    (hL11 : 11 ≤ R₀.L) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good)
    (hsimple : SimpleLie hG) {a₆p C₂₀p δp Ct Cs : ℝ} (ha₆p : 0 < a₆p) (hC₂₀p : 0 < C₂₀p) (hδp : 0 < δp)
    (hCt : 0 < Ct) (hCs : 1 ≤ Cs) (hPol : Cover.PolarisationProperty G hG R₀ P₀ a₆p C₂₀p δp Ct)
    (β : ℝ) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (cζ : ℝ) (hcζ : 0 ≤ cζ) :
    ∃ (c₀ a C C₂₀ c₁₅ CM : ℝ) (pns : ℕ), 0 < c₀ ∧ 0 < a ∧ 0 < C ∧ 0 < C₂₀ ∧ 0 < c₁₅ ∧ 0 < CM ∧
    ∀ (D : CubeTermsData hG R₀ P₀ c₀), D.Q.βd = β → D.cζ = cζ →
    ∀ {n : ℕ} (hn : n + 1 ≤ D.S.k), 27 ≤ D.S.R → D.S.Ω (n + 2) = ∅ → 15 ≤ D.S.L →
    ∀ (OD : OldTermData D.S n) (hDm : D.m < n + 1) (hgood : IsGood D.S D.m D.k),
      D.ζ = zetaSite (S := D.S) (n := n) (some ⟨⟨D.m, hDm⟩, ⟨D.k, hgood⟩⟩) →
    ∀ (E : ℕ → TermFamily (N := N) D.S) (βw : ℕ → ℝ)
      (cZ : ∀ (τ : OldTerm D.S) (hj : τ.scale ≤ D.S.k), ZoneChart D.S D.Q (box D.S n τ) τ.scale hj)
      {j : ℕ} (hj1 : 1 ≤ j) (hjm : j ≤ D.m)
      (c₀' : ZoneChart D.S D.Q (cube0 D.S D.m D.k) j (hjm.trans (Nat.le_of_succ_le D.hm)))
      (c_u : ZoneChart D.S D.Q univ j (hjm.trans (Nat.le_of_succ_le D.hm))),
      C ≤ (D.S.L : ℝ) ^ D.S.mM → 1 ≤ P₀.δ / 4 * (D.S.L : ℝ) ^ D.S.mM →
      32 * (ngR D.S D.m j * sp D.S.L D.S.k j) ≤ ellT D.S.L D.S.mT →
      3 * stepSide D.S D.m + sp D.S.L D.S.k j ≤ ellT D.S.L D.S.mT / 2 →
    ∀ {α₀ α₁ E₀ κ : ℝ}, 0 < α₀ → 0 < α₁ → α₀ ≤ a → α₁ ≤ a → 0 < E₀ →
      2 ^ 9 * (6 * Real.log 2 + 1) + 3 ≤ κ →
      CM * Real.exp (-(1 / 2) * (P₀.δ / 2) * (D.S.L : ℝ) ^ D.S.mM) ≤ min α₀ α₁ →
    ∀ (T : OldFamily (S := D.S) D.Q j α₀ α₁ E₀ κ), E j = T.E →
    ∀ (βj ℓr : ℝ), Cover.IsRefCoefficient a₆p C₂₀p δp Ct Cs D.S D.Q (hjm.trans (Nat.le_of_succ_le D.hm)) c_u T βj ℓr →
      32 * (ngR D.S D.m j * sp D.S.L D.S.k j) ≤ ℓr → βw j = (N : ℝ) * βj →
      C * (D.η + D.γ₀) ≤ 1 → C * (sp D.S.L D.S.k j / sp D.S.L D.S.k D.m) * (D.η + D.γ₀) ≤ min α₀ α₁ →
      ‖∑ τ ∈ (oldTerms_finite (by omega : n ≤ D.S.k) OD).toFinset.filter
          (fun τ => InKCube OD ⟨D.m, hDm⟩ ⟨D.k, hgood⟩ τ ∧ τ.scale = j),
        termWeight βw τ * cubeTermValue D.Q OD E ⟨D.m, hDm⟩ ⟨D.k, hgood⟩ cZ D.h D.Θ D.H τ‖ ≤
      partsRHS (cube4Points D.S j D.m D.k) (cube4Sites D.S j D.m D.k) κ
        (C * (1 + C₂₀ / min α₀ α₁) ^ 6 * ((D.S.L : ℝ) ^ D.S.mM) ^ pns * E₀ * D.η *
          (sp D.S.L D.S.k j / sp D.S.L D.S.k D.m) ^ β)
        (C * (1 + C₂₀ / min α₀ α₁) ^ 2 * E₀ *
          Real.exp (-(P₀.δ / 2) * (stepSide D.S (D.m - 1) / (8 * sp D.S.L D.S.k j))) * D.η)
        (|βw j| * (C * (1 + C₂₀ / min α₀ α₁) ^ 2 * (1600 * (c₁₅ * min α₀ α₁) ^ 2) *
          Real.exp (-(P₀.δ / 2) * (stepSide D.S (D.m - 1) / (8 * sp D.S.L D.S.k j))) * D.η))
        (C / min α₀ α₁ * E₀ * D.η *
          Real.exp (-(P₀.δ / 2) * max 0 (stepSide D.S (D.m - 1) / 2 / sp D.S.L D.S.k j - 3 / 2)))
        (|βw j| * (C / min α₀ α₁ * (1600 * (c₁₅ * min α₀ α₁) ^ 2) * D.η *
          Real.exp (-(P₀.δ / 2) * max 0 ((stepSide D.S (D.m - 1) / 2 - 3 * sp D.S.L D.S.k j) /
            sp D.S.L D.S.k j - 3 / 2))))
        (C / min α₀ α₁ * E₀ * D.η)
        (if D.m ≤ j + OD.Nt then |βw j| * (C / min α₀ α₁ * (1600 * (c₁₅ * min α₀ α₁) ^ 2) * D.η) else 0)
        (if D.m ≤ j + OD.Nt then 0 else 1 / 2 * (D.S.L : ℝ) ^ (D.m - 1 - j) - 2)
        (C / min α₀ α₁ * E₀ * (sp D.S.L D.S.k j / sp D.S.L D.S.k D.m) * D.η *
          Real.exp (-(P₀.δ / 2) * max 0 (stepSide D.S D.m / sp D.S.L D.S.k j - 3 / 2)))
        (|βw j| * (C / min α₀ α₁ * (1600 * (c₁₅ * min α₀ α₁) ^ 2) * (sp D.S.L D.S.k j / sp D.S.L D.S.k D.m) *
          D.η * Real.exp (-(P₀.δ / 2) * max 0 ((stepSide D.S D.m - 3 * sp D.S.L D.S.k j) / sp D.S.L D.S.k j -
            3 / 2)))) := by
  obtain ⟨c₀N, Cns, pns, a₆, C₂₀N, CMN, hc₀N, hCns, ha₆, hC₂₀N, hCMN, hNF⟩ :=
    cube_terms_near_function G hG hGc hconn hN R₀ hL11 P₀ hP₀ hsimple ha₆p hC₂₀p hδp hCt hCs hPol β hβ0 hβ1 cζ hcζ
  obtain ⟨c₀1, a1, Cct1, Cn1, Cd1, CM1, C₂₀1, hc₀1, ha1, hCct1, hCn1, hCd1, hCM1, hC₂₀1, hP1T⟩ :=
    part1_triple G hG hGc hconn hN R₀ hL11 P₀ hP₀ β cζ hcζ
  obtain ⟨c₀2, a2, c₁₅2, c₁₅'2, Cct2, Cn2, Cd2, CM2, C₂₀2, hc₀2, ha2, hc₁₅2, hc₁₅'2, hCct2, hCn2, hCd2, hCM2,
    hC₂₀2, hP1P⟩ := part1_pair G hG hGc hconn hN R₀ hL11 P₀ hP₀ β cζ hcζ
  obtain ⟨c₀3, a3, Cct3, Cn3, Cd3, CM3, C₂₀3, hc₀3, ha3, hCct3, hCn3, hCd3, hCM3, hC₂₀3, hP2TB⟩ :=
    part2_triple_box G hG hGc hconn hN R₀ hL11 P₀ hP₀ β cζ hcζ
  obtain ⟨c₀4, a4, c₁₅4, c₁₅'4, Cct4, Cn4, Cd4, CM4, C₂₀4, hc₀4, ha4, hc₁₅4, hc₁₅'4, hCct4, hCn4, hCd4, hCM4,
    hC₂₀4, hP2PB⟩ := part2_pair_box G hG hGc hconn hN R₀ hL11 P₀ hP₀ β cζ hcζ
  obtain ⟨c₀5, a5, Cct5, Cn5, Cd5, CM5, C₂₀5, hc₀5, ha5, hCct5, hCn5, hCd5, hCM5, hC₂₀5, hP2TD⟩ :=
    part2_triple_direct G hG hGc hconn hN R₀ hL11 P₀ hP₀ β cζ hcζ
  obtain ⟨c₀6, a6, c₁₅6, c₁₅'6, Cct6, Cn6, Cd6, CM6, C₂₀6, hc₀6, ha6, hc₁₅6, hc₁₅'6, hCct6, hCn6, hCd6, hCM6,
    hC₂₀6, hP2PD⟩ := part2_pair_direct G hG hGc hconn hN R₀ hL11 P₀ hP₀ β cζ hcζ
  obtain ⟨c₀7, a7, Cct7, hc₀7, ha7, hCct7, hP3T⟩ := part3_triple G hG hGc hconn hN R₀ hL11 P₀ hP₀
  obtain ⟨c₀8, a8, c₁₅8, Cct8, hc₀8, ha8, hc₁₅8, hCct8, hP3P⟩ := part3_pair G hG hGc hconn hN R₀ hL11 P₀ hP₀
  obtain ⟨c₀, hc₀d⟩ : ∃ x : ℝ, x = min c₀N (min c₀1 (min c₀2 (min c₀3 (min c₀4 (min c₀5 (min c₀6 (min c₀7 c₀8))))))) :=
    ⟨_, rfl⟩
  obtain ⟨a, had⟩ : ∃ x : ℝ, x = min a₆ (min a1 (min a2 (min a3 (min a4 (min a5 (min a6 (min a7 a8))))))) :=
    ⟨_, rfl⟩
  obtain ⟨C, hCd⟩ : ∃ x : ℝ, x = Cns + Cct1 + Cd1 + Cct2 + Cd2 + Cct3 + Cn3 + Cct4 + Cn4 + Cct5 + Cn5 + Cct6 + Cn6 +
    Cct7 + Cct8 := ⟨_, rfl⟩
  obtain ⟨C₂₀, hC₂₀d⟩ : ∃ x : ℝ, x = C₂₀N + C₂₀1 + C₂₀2 := ⟨_, rfl⟩
  obtain ⟨c₁₅, hc₁₅d⟩ : ∃ x : ℝ, x = c₁₅'2 + c₁₅4 + c₁₅6 + c₁₅8 := ⟨_, rfl⟩
  obtain ⟨CM, hCMd⟩ : ∃ x : ℝ, x = CMN + CM1 + CM2 + CM3 + CM4 + CM5 + CM6 := ⟨_, rfl⟩
  have hc₀ : 0 < c₀ := by
    rw [hc₀d]
    exact lt_min hc₀N (lt_min hc₀1 (lt_min hc₀2 (lt_min hc₀3 (lt_min hc₀4 (lt_min hc₀5 (lt_min hc₀6
      (lt_min hc₀7 hc₀8)))))))
  have ha : 0 < a := by
    rw [had]
    exact lt_min ha₆ (lt_min ha1 (lt_min ha2 (lt_min ha3 (lt_min ha4 (lt_min ha5 (lt_min ha6 (lt_min ha7 ha8)))))))
  have hC : 0 < C := by rw [hCd]; linarith
  have hC₂₀ : 0 < C₂₀ := by rw [hC₂₀d]; linarith
  have hc₁₅ : 0 < c₁₅ := by rw [hc₁₅d]; linarith
  have hCM : 0 < CM := by rw [hCMd]; linarith
  have hcN : c₀ ≤ c₀N := by rw [hc₀d]; simp [min_le_iff]
  have hc1 : c₀ ≤ c₀1 := by rw [hc₀d]; simp [min_le_iff]
  have hc2 : c₀ ≤ c₀2 := by rw [hc₀d]; simp [min_le_iff]
  have hc3 : c₀ ≤ c₀3 := by rw [hc₀d]; simp [min_le_iff]
  have hc4 : c₀ ≤ c₀4 := by rw [hc₀d]; simp [min_le_iff]
  have hc5 : c₀ ≤ c₀5 := by rw [hc₀d]; simp [min_le_iff]
  have hc6 : c₀ ≤ c₀6 := by rw [hc₀d]; simp [min_le_iff]
  have hc7 : c₀ ≤ c₀7 := by rw [hc₀d]; simp [min_le_iff]
  have hc8 : c₀ ≤ c₀8 := by rw [hc₀d]; simp [min_le_iff]
  have haN : a ≤ a₆ := by rw [had]; simp [min_le_iff]
  have ha1' : a ≤ a1 := by rw [had]; simp [min_le_iff]
  have ha2' : a ≤ a2 := by rw [had]; simp [min_le_iff]
  have ha3' : a ≤ a3 := by rw [had]; simp [min_le_iff]
  have ha4' : a ≤ a4 := by rw [had]; simp [min_le_iff]
  have ha5' : a ≤ a5 := by rw [had]; simp [min_le_iff]
  have ha6' : a ≤ a6 := by rw [had]; simp [min_le_iff]
  have ha7' : a ≤ a7 := by rw [had]; simp [min_le_iff]
  have ha8' : a ≤ a8 := by rw [had]; simp [min_le_iff]
  have l_Cns : Cns ≤ C := by rw [hCd]; linarith only [hCns, hCct1, hCd1, hCct2, hCd2, hCct3, hCn3, hCct4, hCn4, hCct5, hCn5, hCct6, hCn6, hCct7, hCct8]
  have l_Cct1 : Cct1 ≤ C := by rw [hCd]; linarith only [hCns, hCct1, hCd1, hCct2, hCd2, hCct3, hCn3, hCct4, hCn4, hCct5, hCn5, hCct6, hCn6, hCct7, hCct8]
  have l_Cd1 : Cd1 ≤ C := by rw [hCd]; linarith only [hCns, hCct1, hCd1, hCct2, hCd2, hCct3, hCn3, hCct4, hCn4, hCct5, hCn5, hCct6, hCn6, hCct7, hCct8]
  have l_Cct2 : Cct2 ≤ C := by rw [hCd]; linarith only [hCns, hCct1, hCd1, hCct2, hCd2, hCct3, hCn3, hCct4, hCn4, hCct5, hCn5, hCct6, hCn6, hCct7, hCct8]
  have l_Cd2 : Cd2 ≤ C := by rw [hCd]; linarith only [hCns, hCct1, hCd1, hCct2, hCd2, hCct3, hCn3, hCct4, hCn4, hCct5, hCn5, hCct6, hCn6, hCct7, hCct8]
  have l_Cct3 : Cct3 ≤ C := by rw [hCd]; linarith only [hCns, hCct1, hCd1, hCct2, hCd2, hCct3, hCn3, hCct4, hCn4, hCct5, hCn5, hCct6, hCn6, hCct7, hCct8]
  have l_Cn3 : Cn3 ≤ C := by rw [hCd]; linarith only [hCns, hCct1, hCd1, hCct2, hCd2, hCct3, hCn3, hCct4, hCn4, hCct5, hCn5, hCct6, hCn6, hCct7, hCct8]
  have l_Cct4 : Cct4 ≤ C := by rw [hCd]; linarith only [hCns, hCct1, hCd1, hCct2, hCd2, hCct3, hCn3, hCct4, hCn4, hCct5, hCn5, hCct6, hCn6, hCct7, hCct8]
  have l_Cn4 : Cn4 ≤ C := by rw [hCd]; linarith only [hCns, hCct1, hCd1, hCct2, hCd2, hCct3, hCn3, hCct4, hCn4, hCct5, hCn5, hCct6, hCn6, hCct7, hCct8]
  have l_Cct5 : Cct5 ≤ C := by rw [hCd]; linarith only [hCns, hCct1, hCd1, hCct2, hCd2, hCct3, hCn3, hCct4, hCn4, hCct5, hCn5, hCct6, hCn6, hCct7, hCct8]
  have l_Cn5 : Cn5 ≤ C := by rw [hCd]; linarith only [hCns, hCct1, hCd1, hCct2, hCd2, hCct3, hCn3, hCct4, hCn4, hCct5, hCn5, hCct6, hCn6, hCct7, hCct8]
  have l_Cct6 : Cct6 ≤ C := by rw [hCd]; linarith only [hCns, hCct1, hCd1, hCct2, hCd2, hCct3, hCn3, hCct4, hCn4, hCct5, hCn5, hCct6, hCn6, hCct7, hCct8]
  have l_Cn6 : Cn6 ≤ C := by rw [hCd]; linarith only [hCns, hCct1, hCd1, hCct2, hCd2, hCct3, hCn3, hCct4, hCn4, hCct5, hCn5, hCct6, hCn6, hCct7, hCct8]
  have l_Cct7 : Cct7 ≤ C := by rw [hCd]; linarith only [hCns, hCct1, hCd1, hCct2, hCd2, hCct3, hCn3, hCct4, hCn4, hCct5, hCn5, hCct6, hCn6, hCct7, hCct8]
  have l_Cct8 : Cct8 ≤ C := by rw [hCd]; linarith only [hCns, hCct1, hCd1, hCct2, hCd2, hCct3, hCn3, hCct4, hCn4, hCct5, hCn5, hCct6, hCn6, hCct7, hCct8]
  have l_C₂₀N : C₂₀N ≤ C₂₀ := by rw [hC₂₀d]; linarith only [hC₂₀N, hC₂₀1, hC₂₀2]
  have l_C₂₀1 : C₂₀1 ≤ C₂₀ := by rw [hC₂₀d]; linarith only [hC₂₀N, hC₂₀1, hC₂₀2]
  have l_C₂₀2 : C₂₀2 ≤ C₂₀ := by rw [hC₂₀d]; linarith only [hC₂₀N, hC₂₀1, hC₂₀2]
  have l_c₁₅'2 : c₁₅'2 ≤ c₁₅ := by rw [hc₁₅d]; linarith only [hc₁₅'2, hc₁₅4, hc₁₅6, hc₁₅8]
  have l_c₁₅4 : c₁₅4 ≤ c₁₅ := by rw [hc₁₅d]; linarith only [hc₁₅'2, hc₁₅4, hc₁₅6, hc₁₅8]
  have l_c₁₅6 : c₁₅6 ≤ c₁₅ := by rw [hc₁₅d]; linarith only [hc₁₅'2, hc₁₅4, hc₁₅6, hc₁₅8]
  have l_c₁₅8 : c₁₅8 ≤ c₁₅ := by rw [hc₁₅d]; linarith only [hc₁₅'2, hc₁₅4, hc₁₅6, hc₁₅8]
  have l_CMN : CMN ≤ CM := by rw [hCMd]; linarith only [hCMN, hCM1, hCM2, hCM3, hCM4, hCM5, hCM6]
  have l_CM1 : CM1 ≤ CM := by rw [hCMd]; linarith only [hCMN, hCM1, hCM2, hCM3, hCM4, hCM5, hCM6]
  have l_CM2 : CM2 ≤ CM := by rw [hCMd]; linarith only [hCMN, hCM1, hCM2, hCM3, hCM4, hCM5, hCM6]
  have l_CM3 : CM3 ≤ CM := by rw [hCMd]; linarith only [hCMN, hCM1, hCM2, hCM3, hCM4, hCM5, hCM6]
  have l_CM4 : CM4 ≤ CM := by rw [hCMd]; linarith only [hCMN, hCM1, hCM2, hCM3, hCM4, hCM5, hCM6]
  have l_CM5 : CM5 ≤ CM := by rw [hCMd]; linarith only [hCMN, hCM1, hCM2, hCM3, hCM4, hCM5, hCM6]
  have l_CM6 : CM6 ≤ CM := by rw [hCMd]; linarith only [hCMN, hCM1, hCM2, hCM3, hCM4, hCM5, hCM6]
  refine ⟨c₀, a, C, C₂₀, c₁₅, CM, pns, hc₀, ha, hC, hC₂₀, hc₁₅, hCM, fun D hβ hcD n hn hR hΩ hL OD hDm hgood hDζ E βw
    cZ j hj1 hjm c₀' c_u hCM_M hδM hℓ hsmall α₀ α₁ E₀ κ hα₀ hα₁ hα₀a hα₁a hE₀ hκ hCM' T hET βj ℓr hRef hℓr hβw
    hC1 hC2 => ?_⟩
  classical
  have hmk : D.m ≤ D.S.k := Nat.le_of_succ_le D.hm
  have hjk : j ≤ D.S.k := hjm.trans hmk
  have hmin : 0 < min α₀ α₁ := lt_min hα₀ hα₁
  have hη := D.hη
  have hηγ : 0 ≤ D.η + D.γ₀ := add_nonneg hη.le (mul_nonneg (mul_nonneg D.hC₁₇ (by positivity)) D.hα₀')
  have hh : 0 ≤ sp D.S.L D.S.k j / sp D.S.L D.S.k D.m :=
    div_nonneg (Lattices.sp_pos (k := D.S.k) D.S.Lpos j).le (Lattices.sp_pos (k := D.S.k) D.S.Lpos D.m).le
  have hCle : ∀ x, x ≤ C → x * (D.η + D.γ₀) ≤ 1 ∧
      x * (sp D.S.L D.S.k j / sp D.S.L D.S.k D.m) * (D.η + D.γ₀) ≤ min α₀ α₁ := fun x hx =>
    ⟨(mul_le_mul_of_nonneg_right hx hηγ).trans hC1,
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hx hh) hηγ).trans hC2⟩
  have hCMle : ∀ x, x ≤ CM → x * Real.exp (-(1 / 2) * (P₀.δ / 2) * (D.S.L : ℝ) ^ D.S.mM) ≤ min α₀ α₁ :=
    fun x hx => (mul_le_mul_of_nonneg_right hx (Real.exp_pos _).le).trans hCM'
  have hκc : 2 ^ 9 * (6 * Real.log 2 + 1) ≤ κ := by linarith
  have hC0 := hC.le
  have hC₂₀0 := hC₂₀.le
  have hc₁₅0 := hc₁₅.le
  -- the near function `N_{□,j}`
  obtain ⟨hNFeq, hNFb⟩ := hNF (D.relax hcN) hβ hcD hj1 hjm c₀' c_u
    (l_Cns.trans hCM_M) hδM hℓ hα₀ hα₁ (hα₀a.trans haN) (hα₁a.trans haN) hE₀ hκ
    (hCMle CMN l_CMN) T βj ℓr hRef hℓr (hCle Cns l_Cns).1
    (hCle Cns l_Cns).2
  dsimp only [CubeTermsData.relax] at hNFb
  obtain ⟨NB, hNeq, hNb⟩ : ∃ NB : ℂ, ∑ τ ∈ nearTerms hjk D.m D.k,
      termWeight βw τ * nearValue D.Q D.m D.k hjk c₀' (E j) D.h D.Θ D.ζ D.H τ = NB ∧
      ‖NB‖ ≤ C * (1 + C₂₀ / min α₀ α₁) ^ 6 * ((D.S.L : ℝ) ^ D.S.mM) ^ pns * E₀ * D.η *
        (sp D.S.L D.S.k j / sp D.S.L D.S.k D.m) ^ β := by
    refine ⟨_, ?_, hNFb.trans (le_of_coeff (coeff_le (X := C) (Y := C₂₀) 6 hCns.le l_Cns hC₂₀N.le
        l_C₂₀N hmin) (mul_nonneg (mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ ((D.S.L : ℝ) ^ D.S.mM) ^ pns) hE₀.le) hη.le)
          (Real.rpow_nonneg hh β)) (by ring) (by ring))⟩
    rw [hET]
    exact (sum_nearTerms_weight D.Q D.m D.k hjk c₀' T.E βw hβw D.h D.Θ D.ζ D.H).trans hNFeq.symm
  -- membership in the terms of the sum
  set A := (oldTerms_finite (by omega : n ≤ D.S.k) OD).toFinset.filter
    (fun τ => InKCube OD ⟨D.m, hDm⟩ ⟨D.k, hgood⟩ τ ∧ τ.scale = j) with hAdef
  have hmemA : ∀ τ, τ ∈ A ↔ InKCube OD ⟨D.m, hDm⟩ ⟨D.k, hgood⟩ τ ∧ τ.scale = j := fun τ => by
    rw [hAdef, Finset.mem_filter, Set.Finite.mem_toFinset]
    exact ⟨fun h => h.2, fun h => ⟨h.1.1, h⟩⟩
  have hscN : ∀ τ ∈ nearTerms hjk D.m D.k, τ.scale = j := fun τ hτ => by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hτ
    rcases i with ⟨p, _⟩ | ⟨z, _⟩ <;> rfl
  have hnotA : ∀ τ ∈ nearTerms hjk D.m D.k, τ ∉ A → ¬ InKCube OD ⟨D.m, hDm⟩ ⟨D.k, hgood⟩ τ :=
    fun τ hτ hA hK => hA ((hmemA τ).2 ⟨hK, hscN τ hτ⟩)
  have hz4 : ∀ {X : Set (Tor (ellT D.S.L D.S.mT))} {z}, z ∈ D.S.TL j → z ∈ X → X ⊆ cube2 D.S D.m D.k →
      z ∈ cube4Points D.S j D.m D.k := fun hzT hzX hX2 =>
    mem_cube4Points D.S hjk D.k hzT (cube2_sub_cube4 hmk D.k (hX2 hzX))
  have hβabs := abs_nonneg (βw j)
  have he := fun x : ℝ => (Real.exp_pos x).le
  unfold partsRHS
  refine scale_bound hjk hκc A (nearTerms hjk D.m D.k) (termWeight βw)
    (cubeTermValue D.Q OD E ⟨D.m, hDm⟩ ⟨D.k, hgood⟩ cZ D.h D.Θ D.H)
    (nearValue D.Q D.m D.k hjk c₀' (E j) D.h D.Θ D.ζ D.H) hNeq hNb _ _
    (fun τ hτ => ((hmemA τ).1 hτ).2) hscN (TreatedByBox D.S OD) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  -- the constants are nonnegative
  · exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC0 (pow_nonneg (add_nonneg zero_le_one
      (div_nonneg hC₂₀0 hmin.le)) _)) hE₀.le) (he _)) hη.le
  · exact mul_nonneg hβabs (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC0 (pow_nonneg (add_nonneg zero_le_one
      (div_nonneg hC₂₀0 hmin.le)) _)) (by positivity)) (he _)) hη.le)
  · exact mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg hC0 hmin.le) hE₀.le) hη.le) (he _)
  · exact mul_nonneg hβabs (mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg hC0 hmin.le) (by positivity)) hη.le)
      (he _))
  · exact mul_nonneg (mul_nonneg (div_nonneg hC0 hmin.le) hE₀.le) hη.le
  · split_ifs
    · exact mul_nonneg hβabs (mul_nonneg (mul_nonneg (div_nonneg hC0 hmin.le) (by positivity)) hη.le)
    · exact le_rfl
  · exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg hC0 hmin.le) hE₀.le) hh) hη.le) (he _)
  · exact mul_nonneg hβabs (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg hC0 hmin.le) (by positivity))
      hh) hη.le) (he _))
  -- `⁽¹⁾`, the terms
  · intro X z hXz
    obtain ⟨hA', hN'⟩ := Finset.mem_inter.1 hXz
    obtain ⟨hXl, hzX, hzT, hX2, hb⟩ := hP1T (D.relax hc1) hβ hcD hn hR hΩ hL OD hDm hgood hDζ E βw cZ hj1 hjm c₀'
      hα₀ hα₁ (hα₀a.trans ha1') (hα₁a.trans ha1') hE₀.le T hET (hCMle CM1 l_CM1)
      hδM (hCle Cct1 l_Cct1).1 (hCle Cct1 l_Cct1).2 ((hmemA _).1 hA').1 hN'
    dsimp only [CubeTermsData.relax] at hb
    rw [← stepSide_eq_gridSide] at hb
    refine ⟨hXl, hzX, hz4 hzT hzX hX2, linearSize_nonneg' _ _ _, hb.trans (le_of_coeff
      (coeff_le (X := C) (Y := C₂₀) 2 hCd1.le l_Cd1 hC₂₀1.le l_C₂₀1 hmin)
      (x := E₀ * Real.exp (-κ * linearSize D.S j X) * Real.exp (-(P₀.δ / 2) * (stepSide D.S (D.m - 1) / (8 * sp D.S.L D.S.k j))) * D.η)
      (mul_nonneg (mul_nonneg (mul_nonneg hE₀.le (he _)) (he _)) hη.le) (by ring) (by ring))⟩
  -- `⁽¹⁾`, the action terms
  · intro z hz
    obtain ⟨hA', hN'⟩ := Finset.mem_inter.1 hz
    obtain ⟨hzs, hb⟩ := hP1P (D.relax hc2) hβ hcD hn hR hΩ hL OD hDm hgood hDζ E βw cZ hj1 hjm c₀'
      hα₀ hα₁ (hα₀a.trans ha2') (hα₁a.trans ha2') hsmall (hCMle CM2 l_CM2)
      hδM (hCle Cct2 l_Cct2).1 (hCle Cct2 l_Cct2).2 ((hmemA _).1 hA').1 hN'
    dsimp only [CubeTermsData.relax] at hb
    rw [← stepSide_eq_gridSide] at hb
    refine ⟨hzs, hb.trans (le_of_coeff (mul_le_mul (coeff_le (X := C) (Y := C₂₀) 2 hCd2.le l_Cd2 hC₂₀2.le
      l_C₂₀2 hmin) (sq_coeff_le (c' := c₁₅) hc₁₅'2.le l_c₁₅'2 hmin) (by positivity)
      (mul_nonneg hC0 (pow_nonneg (add_nonneg zero_le_one (div_nonneg hC₂₀0 hmin.le)) _)))
      (x := |βw j| * (Real.exp (-(P₀.δ / 2) * (stepSide D.S (D.m - 1) / (8 * sp D.S.L D.S.k j))) * D.η))
      (mul_nonneg hβabs (mul_nonneg (he _) hη.le)) (by ring) (by ring))⟩
  -- `⁽²⁾`, treated by the box, the terms
  · intro X z hXz
    obtain ⟨hsd, hTB⟩ := Finset.mem_filter.1 hXz
    obtain ⟨hN', hA'⟩ := Finset.mem_sdiff.1 hsd
    obtain ⟨hXl, hzX, hzT, hX2, hb⟩ := hP2TB (D.relax hc3) hβ hcD hn hR OD hDm hgood hDζ E βw hj1 hjm c₀'
      hα₀ hα₁ (hα₀a.trans ha3') (hα₁a.trans ha3') T hET (hCMle CM3 l_CM3)
      hδM (hCle Cct3 l_Cct3).1 (hCle Cct3 l_Cct3).2 hN' (hnotA _ hN' hA') hTB
    dsimp only [CubeTermsData.relax] at hb
    refine ⟨hXl, hzX, hz4 hzT hzX hX2, linearSize_nonneg' _ _ _, hb.trans (le_of_coeff
      (div_le_div_of_nonneg_right l_Cn3 hmin.le)
      (x := E₀ * Real.exp (-κ * linearSize D.S j X) * D.η * Real.exp (-(P₀.δ / 2) * max 0 (stepSide D.S (D.m - 1) / 2 / sp D.S.L D.S.k j - 3 / 2)))
      (mul_nonneg (mul_nonneg (mul_nonneg hE₀.le (he _)) hη.le) (he _)) (by ring) (by ring))⟩
  -- `⁽²⁾`, treated by the box, the action terms
  · intro z hz
    obtain ⟨hsd, hTB⟩ := Finset.mem_filter.1 hz
    obtain ⟨hN', hA'⟩ := Finset.mem_sdiff.1 hsd
    obtain ⟨hzs, hb⟩ := hP2PB (D.relax hc4) hβ hcD hn hR OD hDm hgood hDζ E βw hj1 hjm c₀'
      hα₀ hα₁ (hα₀a.trans ha4') (hα₁a.trans ha4') hsmall (hCMle CM4 l_CM4)
      hδM (hCle Cct4 l_Cct4).1 (hCle Cct4 l_Cct4).2 hN' (hnotA _ hN' hA') hTB
    dsimp only [CubeTermsData.relax] at hb
    refine ⟨hzs, hb.trans (le_of_coeff (mul_le_mul
      (div_le_div_of_nonneg_right l_Cn4 hmin.le)
      (sq_coeff_le (c' := c₁₅) hc₁₅4.le l_c₁₅4 hmin) (by positivity) (div_nonneg hC0 hmin.le))
      (x := |βw j| * (D.η * Real.exp (-(P₀.δ / 2) * max 0 ((stepSide D.S (D.m - 1) / 2 - 3 * sp D.S.L D.S.k j) / sp D.S.L D.S.k j - 3 / 2))))
      (mul_nonneg hβabs (mul_nonneg hη.le (he _))) (by ring) (by ring))⟩
  -- `⁽²⁾`, treated directly, the terms
  · intro X z hXz
    obtain ⟨hsd, hTB⟩ := Finset.mem_filter.1 hXz
    obtain ⟨hN', -⟩ := Finset.mem_sdiff.1 hsd
    obtain ⟨hXl, hzX, hzT, hX2, hdisj, hb⟩ := hP2TD (D.relax hc5) hβ hcD hn hR OD hDm hgood E βw hj1 hjm c₀'
      hα₀ hα₁ (hα₀a.trans ha5') (hα₁a.trans ha5') T hET (hCMle CM5 l_CM5)
      hδM (hCle Cct5 l_Cct5).1 (hCle Cct5 l_Cct5).2 hN' hTB
    dsimp only [CubeTermsData.relax] at hb hdisj
    refine ⟨hXl, hzX, hz4 hzT hzX hX2, ?_, hb.trans (le_of_coeff
      (div_le_div_of_nonneg_right l_Cn5 hmin.le)
      (x := E₀ * Real.exp (-κ * linearSize D.S j X) * D.η)
      (mul_nonneg (mul_nonneg hE₀.le (he _)) hη.le) (by ring) (by ring))⟩
    split_ifs with hle
    · exact linearSize_nonneg' _ _ _
    · rcases hdisj with h | h
      · exact absurd h hle
      · exact h
  -- `⁽²⁾`, treated directly, the action terms
  · intro z hz
    obtain ⟨hsd, hTB⟩ := Finset.mem_filter.1 hz
    obtain ⟨hN', -⟩ := Finset.mem_sdiff.1 hsd
    obtain ⟨hzs, hle, hb⟩ := hP2PD (D.relax hc6) hβ hcD hn hR OD hDm hgood E βw hj1 hjm c₀'
      hα₀ hα₁ (hα₀a.trans ha6') (hα₁a.trans ha6') hsmall (hCMle CM6 l_CM6)
      hδM (hCle Cct6 l_Cct6).1 (hCle Cct6 l_Cct6).2 hN' hTB
    dsimp only [CubeTermsData.relax] at hb hle
    rw [if_pos hle]
    refine ⟨hzs, hb.trans (le_of_coeff (mul_le_mul
      (div_le_div_of_nonneg_right l_Cn6 hmin.le)
      (sq_coeff_le (c' := c₁₅) hc₁₅6.le l_c₁₅6 hmin) (by positivity) (div_nonneg hC0 hmin.le))
      (x := |βw j| * D.η)
      (mul_nonneg hβabs hη.le) (by ring) (by ring))⟩
  -- `⁽³⁾`, the terms
  · intro X z hXz
    obtain ⟨hA', hN'⟩ := Finset.mem_sdiff.1 hXz
    obtain ⟨hXl, hzX, hzT, hz4', hb⟩ := hP3T (D.relax hc7) hn hR hΩ hL OD hDm hgood hDζ E βw cZ hj1 hjm
      hα₀ hα₁ (hα₀a.trans ha7') (hα₁a.trans ha7') T hET (hCle Cct7 l_Cct7).1
      (hCle Cct7 l_Cct7).2 ((hmemA _).1 hA').1 hN'
    dsimp only [CubeTermsData.relax] at hb hz4'
    refine ⟨hXl, hzX, mem_cube4Points D.S hjk D.k hzT hz4', linearSize_nonneg' _ _ _, hb.trans (le_of_coeff
      (div_le_div_of_nonneg_right l_Cct7 hmin.le)
      (x := E₀ * Real.exp (-κ * linearSize D.S j X) * (sp D.S.L D.S.k j / sp D.S.L D.S.k D.m) * D.η * Real.exp (-(P₀.δ / 2) * max 0 (stepSide D.S D.m / sp D.S.L D.S.k j - 3 / 2)))
      (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hE₀.le (he _)) hh) hη.le) (he _)) (by ring) (by ring))⟩
  -- `⁽³⁾`, the action terms
  · intro z hz
    obtain ⟨hA', hN'⟩ := Finset.mem_sdiff.1 hz
    obtain ⟨hzs, hb⟩ := hP3P (D.relax hc8) hn hR hΩ hL OD hDm hgood hDζ E βw cZ hj1 hjm
      hα₀ hα₁ (hα₀a.trans ha8') (hα₁a.trans ha8') (hCle Cct8 l_Cct8).1
      (hCle Cct8 l_Cct8).2 ((hmemA _).1 hA').1 hN'
    dsimp only [CubeTermsData.relax] at hb
    refine ⟨hzs, hb.trans (le_of_coeff (mul_le_mul
      (div_le_div_of_nonneg_right l_Cct8 hmin.le)
      (sq_coeff_le (c' := c₁₅) hc₁₅8.le l_c₁₅8 hmin) (by positivity) (div_nonneg hC0 hmin.le))
      (x := |βw j| * ((sp D.S.L D.S.k j / sp D.S.L D.S.k D.m) * D.η * Real.exp (-(P₀.δ / 2) * max 0 ((stepSide D.S D.m - 3 * sp D.S.L D.S.k j) / sp D.S.L D.S.k j - 3 / 2))))
      (mul_nonneg hβabs (mul_nonneg (mul_nonneg hh hη.le) (he _))) (by ring) (by ring))⟩

end RetainedSmallField
end CoreLean
