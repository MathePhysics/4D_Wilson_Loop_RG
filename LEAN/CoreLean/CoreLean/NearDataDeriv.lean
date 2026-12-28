module

public import CoreLean.NearHolo
public import CoreLean.FT1
public import CoreLean.NearDataStatement

@[expose] public section

/-! # `lem:near-data-differences`: the derivative

BALABAN_CORE.tex (`7b1bc7ee4571`), `lem:near-data-differences`, last sentence: "If a `1`-form `δ𝐀` on the bonds of `□₀`
satisfies `eq:near-field` with a number `α'₂ ⩽ α₂` in the place of `α₂`, then the derivative of `B(𝐀)` in the direction
`δ𝐀` satisfies `eq:near-data-differences` with `α'₂` in the place of `α_*`."

The derivative is that of `ε ↦ B(𝐀 + εδ𝐀)` at `0`. For `|ε| < ρ = (α_* + α')/α'` the field `𝐀 + εδ𝐀` satisfies
`eq:near-field` with `α + |ε|α' ⩽ 2α + γ + α'` (`shift_domain_line` with `r = 1`), so that `near_data_differences`
bounds the three combinations of `B(𝐀 + εδ𝐀)` by `C_nd x^k(2α_* + α')`, `x = a_j/a_n`; and `ε ↦ B(𝐀 + εδ𝐀)` is
holomorphic there (`nearB_pair_analyticAt`, with `nearB_bound` for the definedness). Cauchy's estimate on the disc
(`norm_comb_fderiv_le`) bounds the derivatives by `C_nd x^k(2α_* + α')/ρ ⩽ 2C_nd x^k α'`. (The core's `2α_* ⩽ c_nd`
is the condition `2α_* ⩽ c'` here, with `c' ⩽ 2c_nd/3` and the smallness for holomorphy.)
* `zero_form_bounds`, `field_line`, `near_data_derivative`. -/

open Set Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex RetainedVariational StepCubes WalkLocal PairConcrete
  SequenceOperators LatticePaths RetainedGauge BlockFormDirichlet NearDataPsi

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

omit [NeZero N] in
/-- The zero `0`-form has the quantities `0`. -/
theorem zero_form_bounds (S : SeqDom) (X : Set (Tor (ellT S.L S.mT))) (j : ℕ) (U : Config N (SequenceAverages.N0 S))
    (β : ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    sp S.L S.k j ^ 2 * sup0On S X (0 : Form0 N (SequenceAverages.N0 S)) ≤ ρ ∧
      sp S.L S.k j ^ 2 * holder0On S X j U β (0 : Form0 N (SequenceAverages.N0 S)) ≤ ρ := by
  have h1 : sup0On S X (0 : Form0 N (SequenceAverages.N0 S)) ≤ 0 :=
    (supOn_le_iff le_rfl).2 fun _ _ => by simp
  have h2 : holder0On S X j U β (0 : Form0 N (SequenceAverages.N0 S)) ≤ 0 :=
    (holderNormOn_le_iff le_rfl).2 fun _ x x' γ _ _ _ _ => by simp [Ad]
  have hs : 0 ≤ sp S.L S.k j ^ 2 := sq_nonneg _
  exact ⟨(mul_le_mul_of_nonneg_left h1 hs).trans (by rw [mul_zero]; exact hρ),
    (mul_le_mul_of_nonneg_left h2 hs).trans (by rw [mul_zero]; exact hρ)⟩

/-- **The field along a line**: `𝐀 + tδ𝐀` satisfies `eq:near-field` with `α + |t|α'` and has values in `𝔤^c`. -/
theorem field_line (S : SeqDom) (hG : G.LieInput) (X : Set (Tor (ellT S.L S.mT))) (n : ℕ) (β : ℝ)
    (A δA : Form1 N (SequenceAverages.N0 S)) {α α' : ℝ} (hα : 0 ≤ α) (hα' : 0 ≤ α')
    (h1 : sp S.L S.k n * sup1On S X A ≤ α) (h2 : sp S.L S.k n ^ 2 * supGradOn S X (fun _ _ => 1) A ≤ α)
    (h3 : sp S.L S.k n ^ 2 * holderGradOn S X n (fun _ _ => 1) β A ≤ α)
    (k1 : sp S.L S.k n * sup1On S X δA ≤ α') (k2 : sp S.L S.k n ^ 2 * supGradOn S X (fun _ _ => 1) δA ≤ α')
    (k3 : sp S.L S.k n ^ 2 * holderGradOn S X n (fun _ _ => 1) β δA ≤ α')
    (hAl : ∀ μ x, A μ x ∈ G.lieC) (hδl : ∀ μ x, δA μ x ∈ G.lieC) (t : ℂ) :
    sp S.L S.k n * sup1On S X (A + t • δA) ≤ α + ‖t‖ * α' ∧
      sp S.L S.k n ^ 2 * supGradOn S X (fun _ _ => 1) (A + t • δA) ≤ α + ‖t‖ * α' ∧
      sp S.L S.k n ^ 2 * holderGradOn S X n (fun _ _ => 1) β (A + t • δA) ≤ α + ‖t‖ * α' ∧
      ∀ μ x, (A + t • δA) μ x ∈ G.lieC := by
  have e1 : (((1 : ℝ) : ℂ) • δA) = δA := by rw [Complex.ofReal_one, one_smul]
  obtain ⟨z1, z2⟩ := zero_form_bounds (N := N) S X n (fun _ _ => 1) β hα
  obtain ⟨w1, w2⟩ := zero_form_bounds (N := N) S X n (fun _ _ => 1) β hα'
  have k1' : sp S.L S.k n * sup1On S X (((1 : ℝ) : ℂ) • δA) ≤ α' := by rw [e1]; exact k1
  have k2' : sp S.L S.k n ^ 2 * supGradOn S X (fun _ _ => 1) (((1 : ℝ) : ℂ) • δA) ≤ α' := by rw [e1]; exact k2
  have k3' : sp S.L S.k n ^ 2 * holderGradOn S X n (fun _ _ => 1) β (((1 : ℝ) : ℂ) • δA) ≤ α' := by rw [e1]; exact k3
  have w1' : sp S.L S.k n ^ 2 * sup0On S X (((1 : ℝ) : ℂ) • (0 : Form0 N (SequenceAverages.N0 S))) ≤ α' := by
    rw [smul_zero]; exact w1
  have w2' : sp S.L S.k n ^ 2 * holder0On S X n (fun _ _ => 1) β (((1 : ℝ) : ℂ) • (0 : Form0 N (SequenceAverages.N0 S))) ≤
      α' := by rw [smul_zero]; exact w2
  obtain ⟨l1, l2, l3, -, -⟩ := shift_domain_line S (X := X) (j := n) (r := 1) (ρ₀ := α) (ρ₁ := α') (fun _ _ => 1) β A δA
    0 0 one_pos h1 h2 h3 z1 z2 k1' k2' k3' w1' w2' t
  rw [div_one] at l1 l2 l3
  exact ⟨l1, l2, l3, fun μ x => (G.lieCSubmodule hG).add_mem (hAl μ x) ((G.lieCSubmodule hG).smul_mem t (hδl μ x))⟩

open Classical in
/-- **The derivative of the data** (see the module documentation): with `δB = DB(𝐀)[δ𝐀]` and `x = a_j/a_n`,
`‖δB(c)‖ ⩽ C'xα'`, `‖δB(c + e) − δB(c)‖ ⩽ C'x²α'`, and the second difference of `δB` is at most `C'x^{2+β}α'`. -/
theorem near_data_derivative (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats) (h₀ : ℕ) (hh : 1 ≤ h₀)
    (β : ℝ) (hβ0 : 0 ≤ β) (hβ2 : β ≤ 2) :
    ∃ c' C' : ℝ, 0 < c' ∧ 0 ≤ C' ∧ ∀ (S : SeqDom) (Q : PairSetting hG S), hS S = h₀ → 2 ≤ Q.P.R₂ →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → Q.P.ϱ ≤ Q.layer.ϱb → 2 ≤ S.mT →
    ∀ (n : ℕ) (hn : n + 1 ≤ S.k) (k : Fin 4 → Fin (stepQ S n)) (j : ℕ) (hj : j ≤ S.k), 1 ≤ j → j ≤ n →
    ∀ (h A δA : Form1 N (SequenceAverages.N0 S)), (∀ μ x, A μ x ∈ G.lieC) → (∀ μ x, δA μ x ∈ G.lieC) →
      (∀ μ x, h μ x ∈ G.lieC) →
    ∀ {α γ α' : ℝ}, 0 ≤ α → 0 ≤ γ → 0 < α' → α' ≤ α → 2 * (α + γ) ≤ c' →
      sp S.L S.k n * sup1On S (cube0 S n k) A ≤ α →
      sp S.L S.k n ^ 2 * supGradOn S (cube0 S n k) (fun _ _ => 1) A ≤ α →
      sp S.L S.k n ^ 2 * holderGradOn S (cube0 S n k) n (fun _ _ => 1) β A ≤ α →
      sp S.L S.k n * sup1On S (cube0 S n k) δA ≤ α' →
      sp S.L S.k n ^ 2 * supGradOn S (cube0 S n k) (fun _ _ => 1) δA ≤ α' →
      sp S.L S.k n ^ 2 * holderGradOn S (cube0 S n k) n (fun _ _ => 1) β δA ≤ α' →
      sp S.L S.k (n + 1) * sup1On S (cube4 S n k) h ≤ γ →
      sp S.L S.k (n + 1) ^ 2 * supGradOn S (cube4 S n k) (fun _ _ => 1) h ≤ γ →
      sp S.L S.k (n + 1) ^ 2 * holderGradOn S (cube4 S n k) (n + 1) (fun _ _ => 1) β h ≤ γ →
      landauFieldNorm (S := derivedSeq S hG Q.P Q.mc (n + 1) hn Q.mc_le (cube0 S n k)) (fun _ _ => 1)
        (fun _ => 1) h ≤ γ →
    ∀ (c₁ c₂ c₃ c₄ : LBond (nearT S Q n k j hj)) (μ ν : Fin 4),
      c₁.scale = j → c₂.scale = j → c₃.scale = j → c₄.scale = j →
      c₂.val.2.2 = c₁.val.2.2 → c₃.val.2.2 = c₁.val.2.2 → c₄.val.2.2 = c₁.val.2.2 →
      c₂.val.2.1 = c₁.val.2.1 + (nearT S Q n k j hj).ef ((S.L ^ j) • unit (SequenceAverages.N0 (nearT S Q n k j hj)) μ) →
      c₃.val.2.1 = c₁.val.2.1 + (nearT S Q n k j hj).ef ((S.L ^ j) • unit (SequenceAverages.N0 (nearT S Q n k j hj)) ν) →
      c₄.val.2.1 = c₁.val.2.1 + (nearT S Q n k j hj).ef ((S.L ^ j) • unit (SequenceAverages.N0 (nearT S Q n k j hj)) μ +
        (S.L ^ j) • unit (SequenceAverages.N0 (nearT S Q n k j hj)) ν) →
      (∃ z₀ ∈ cube3 S n k, dist c₁.val.2.1 z₀ + 7 * sp S.L S.k j < gridSide S (S.L ^ S.mM) n) →
      ‖fderiv ℂ (nearB Q n k j hj h) A δA c₁‖ ≤ C' * (sp S.L S.k j / sp S.L S.k n) * α' ∧
      ‖fderiv ℂ (nearB Q n k j hj h) A δA c₂ - fderiv ℂ (nearB Q n k j hj h) A δA c₁‖ ≤
        C' * (sp S.L S.k j / sp S.L S.k n) ^ 2 * α' ∧
      ‖fderiv ℂ (nearB Q n k j hj h) A δA c₄ - fderiv ℂ (nearB Q n k j hj h) A δA c₂ -
        fderiv ℂ (nearB Q n k j hj h) A δA c₃ + fderiv ℂ (nearB Q n k j hj h) A δA c₁‖ ≤
        C' * (sp S.L S.k j / sp S.L S.k n) ^ (2 + β) * α' := by
  obtain ⟨c_nd, C_nd, hc_nd, hC_nd, hND⟩ := near_data_differences G hG hGc h₀ hh β hβ0 hβ2
  obtain ⟨c_an, hc_an, hAn⟩ := nearB_pair_analyticAt G hG hGc h₀ hh
  obtain ⟨c_b, K_b, hc_b, hK_b, hB⟩ := nearB_bound G hG hGc h₀ hh
  set L : ℝ := 2 * h₀ + 1 with hLdef
  have hL : 0 < L := by positivity
  have hlog := Real.log_pos one_lt_two
  set c' : ℝ := min (2 * c_nd / 3) (min (1 / 448) (min (c_an / (14 * L))
    (min (c_b / (14 * L)) (Real.log 2 / (28 * L * (K_b + 1)))))) with hc'
  have hc'0 : 0 < c' := lt_min (by positivity) (lt_min (by norm_num) (lt_min (by positivity)
    (lt_min (by positivity) (by positivity))))
  refine ⟨c', 2 * C_nd, hc'0, by positivity, ?_⟩
  intro S Q hSh hR₂2 hM hϱ hmT n hn k j hj hj1 hjn h A δA hAl hδl hhl α γ α' hα hγ hα' hα'α hαγ
    hA0 hA1 hA2 hd0 hd1 hd2 hh0 hh1 hh2 hland c₁ c₂ c₃ c₄ μ ν hs1 hs2 hs3 hs4 hμ2 hμ3 hμ4 hp2 hp3 hp4 hgeo
  have hSL : (S.L : ℝ) = L := by rw [hLdef, L_eq S, hSh]; push_cast; ring
  have hspn := Lattices.sp_pos (k := S.k) S.Lpos n
  -- the radius of the disc
  set ρ : ℝ := (α + γ + α') / α' with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρα : ρ * α' = α + γ + α' := by rw [hρ]; field_simp
  -- the field on the disc
  have hαε : ∀ ε ∈ ball (0 : ℂ) ρ, α + ‖ε‖ * α' ≤ 2 * α + γ + α' := fun ε hε => by
    rw [mem_ball, dist_zero_right] at hε
    nlinarith only [hε, hα', hρα]
  have hsum : ∀ ε ∈ ball (0 : ℂ) ρ, α + ‖ε‖ * α' + γ ≤ 2 * (α + γ) + α' := fun ε hε => by
    linarith only [hαε ε hε]
  have h9 : ∀ ε ∈ ball (0 : ℂ) ρ, 9 * (α + ‖ε‖ * α') + γ ≤ 14 * c' := fun ε hε => by
    have := hαε ε hε
    linarith only [this, hα'α, hαγ, hγ, hα]
  have hc'1 : c' ≤ 2 * c_nd / 3 := min_le_left _ _
  have hc'2 : c' ≤ 1 / 448 := (min_le_right _ _).trans (min_le_left _ _)
  have hc'3 : c' ≤ c_an / (14 * L) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hc'4 : c' ≤ c_b / (14 * L) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hc'5 : c' ≤ Real.log 2 / (28 * L * (K_b + 1)) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hline := fun ε : ℂ => field_line S hG (cube0 S n k) n β A δA hα hα'.le hA0 hA1 hA2 hd0 hd1 hd2 hAl hδl ε
  -- holomorphy of `𝐀' ↦ B(𝐀')` at the points of the line
  have hdiff : ∀ ε ∈ ball (0 : ℂ) ρ, DifferentiableAt ℂ (nearB Q n k j hj h) (A + ε • δA) := fun ε hε => by
    obtain ⟨l1, -, -, l4⟩ := hline ε
    have hpos : 0 < α + ‖ε‖ * α' := by
      have : 0 < α := hα'.trans_le hα'α
      positivity
    have h32 : 32 * (9 * (α + ‖ε‖ * α') + γ) ≤ 1 := by nlinarith only [h9 ε hε, hc'2]
    have hLc : (S.L : ℝ) * (9 * (α + ‖ε‖ * α') + γ) ≤ c_an := by
      rw [hSL]
      calc L * (9 * (α + ‖ε‖ * α') + γ) ≤ L * (14 * c') := mul_le_mul_of_nonneg_left (h9 ε hε) hL.le
        _ ≤ L * (14 * (c_an / (14 * L))) := by gcongr
        _ = c_an := by field_simp
    have hLb : (S.L : ℝ) * (9 * (α + ‖ε‖ * α') + γ) ≤ c_b := by
      rw [hSL]
      calc L * (9 * (α + ‖ε‖ * α') + γ) ≤ L * (14 * c') := mul_le_mul_of_nonneg_left (h9 ε hε) hL.le
        _ ≤ L * (14 * (c_b / (14 * L))) := by gcongr
        _ = c_b := by field_simp
    have hKb : K_b * ((S.L : ℝ) * (9 * (α + ‖ε‖ * α') + γ)) < Real.log 2 := by
      rw [hSL]
      have e1 : L * (9 * (α + ‖ε‖ * α') + γ) ≤ Real.log 2 / (2 * (K_b + 1)) := by
        calc L * (9 * (α + ‖ε‖ * α') + γ) ≤ L * (14 * c') := mul_le_mul_of_nonneg_left (h9 ε hε) hL.le
          _ ≤ L * (14 * (Real.log 2 / (28 * L * (K_b + 1)))) := by gcongr
          _ = Real.log 2 / (2 * (K_b + 1)) := by field_simp; ring
      have e2 : K_b * (Real.log 2 / (2 * (K_b + 1))) < Real.log 2 := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith only [hlog, hK_b]
      calc K_b * (L * (9 * (α + ‖ε‖ * α') + γ)) ≤ K_b * (Real.log 2 / (2 * (K_b + 1))) :=
            mul_le_mul_of_nonneg_left e1 hK_b
        _ < Real.log 2 := e2
    obtain ⟨hdef, -, -⟩ := hB S Q hSh hR₂2 hM hϱ hmT n hn k j hj hjn h (A + ε • δA) γ (α + ‖ε‖ * α') hγ hpos h32 hLb
      hKb l4 hhl hland l1
    have hbond : ∀ μ x, x ∈ bondsOf (fineSet S (cube0 S n k)) μ →
        sp S.L S.k n * ‖(A + ε • δA) μ x‖ ≤ α + ‖ε‖ * α' := fun μ x hx =>
      (mul_le_mul_of_nonneg_left (norm_le_sup1On S (A + ε • δA) hx) hspn.le).trans l1
    have hP := hAn S Q hSh hR₂2 hM hϱ hmT n hn k j hj hjn h (A + ε • δA) γ (α + ‖ε‖ * α') hγ hpos h32 hLc l4 hhl
      hland hbond hdef
    exact (hP.comp (analyticAt_const.prod analyticAt_id)).differentiableAt
  -- the bounds of the three combinations on the disc
  have hbd : ∀ ε ∈ ball (0 : ℂ) ρ,
      ‖nearB Q n k j hj h (A + ε • δA) c₁‖ ≤ C_nd * (sp S.L S.k j / sp S.L S.k n) * (2 * (α + γ) + α') ∧
      ‖nearB Q n k j hj h (A + ε • δA) c₂ - nearB Q n k j hj h (A + ε • δA) c₁‖ ≤
        C_nd * (sp S.L S.k j / sp S.L S.k n) ^ 2 * (2 * (α + γ) + α') ∧
      ‖nearB Q n k j hj h (A + ε • δA) c₄ - nearB Q n k j hj h (A + ε • δA) c₂ -
        nearB Q n k j hj h (A + ε • δA) c₃ + nearB Q n k j hj h (A + ε • δA) c₁‖ ≤
        C_nd * (sp S.L S.k j / sp S.L S.k n) ^ (2 + β) * (2 * (α + γ) + α') := fun ε hε => by
    obtain ⟨l1, l2, l3, l4⟩ := hline ε
    have hc : α + ‖ε‖ * α' + γ ≤ c_nd := by
      have := hsum ε hε
      linarith only [this, hα'α, hαγ, hc'1, hγ, hα]
    obtain ⟨b1, b2, b3⟩ := hND S Q hSh hR₂2 hM hϱ hmT n hn k j hj hj1 hjn h (A + ε • δA) l4 hhl
      (add_nonneg hα (mul_nonneg (norm_nonneg _) hα'.le)) hγ hc l1 l2 l3 hh0 hh1 hh2 hland c₁ c₂ c₃ c₄ μ ν hs1 hs2 hs3 hs4 hμ2 hμ3 hμ4 hp2 hp3 hp4 hgeo
    have hx0 : 0 ≤ sp S.L S.k j / sp S.L S.k n := div_nonneg (Lattices.sp_pos (k := S.k) S.Lpos j).le hspn.le
    have hs := hsum ε hε
    refine ⟨b1.trans ?_, b2.trans ?_, b3.trans ?_⟩
    · exact mul_le_mul_of_nonneg_left hs (by positivity)
    · exact mul_le_mul_of_nonneg_left hs (by positivity)
    · exact mul_le_mul_of_nonneg_left hs (mul_nonneg hC_nd (Real.rpow_nonneg hx0 _))
  -- Cauchy's estimate on the disc for `Φ ∘ B` with the three functionals `Φ`
  have hcau : ∀ (Φ : (LBond (nearT S Q n k j hj) → Mat) →L[ℂ] Mat) (K : ℝ),
      (∀ ε ∈ ball (0 : ℂ) ρ, ‖Φ (nearB Q n k j hj h (A + ε • δA))‖ ≤ K) →
      ‖Φ (fderiv ℂ (nearB Q n k j hj h) A δA)‖ ≤ K / ρ := fun Φ K hK => by
    have hU : ∀ ε ∈ ball (0 : ℂ) ρ, ∀ i : Fin 1, (fun _ => A) i + ε • (fun _ => δA) i ∈
        {A' | DifferentiableAt ℂ (nearB Q n k j hj h) A'} := fun ε hε _ => hdiff ε hε
    have key := CauchyBanach.norm_comb_fderiv_le (F := fun A' => Φ (nearB Q n k j hj h A'))
      (U := {A' | DifferentiableAt ℂ (nearB Q n k j hj h) A'})
      (fun x hx => Φ.differentiableAt.comp x hx) (fun _ : Fin 1 => (1 : ℂ)) (fun _ => A) (fun _ => δA) hρ0 hU
      (fun ε hε => by simpa using hK ε hε)
    have hA0 : DifferentiableAt ℂ (nearB Q n k j hj h) A := by
      have := hdiff 0 (mem_ball_self hρ0)
      simpa using this
    have hcomp : fderiv ℂ (fun A' => Φ (nearB Q n k j hj h A')) A = Φ.comp (fderiv ℂ (nearB Q n k j hj h) A) :=
      (Φ.hasFDerivAt.comp A hA0.hasFDerivAt).fderiv
    simpa [hcomp] using key
  -- the three functionals
  have hx0 : 0 ≤ sp S.L S.k j / sp S.L S.k n := div_nonneg (Lattices.sp_pos (k := S.k) S.Lpos j).le hspn.le
  have hfin : ∀ {e : ℝ}, 0 ≤ e → C_nd * e * (2 * (α + γ) + α') / ρ ≤ 2 * C_nd * e * α' := fun {e} he => by
    rw [div_le_iff₀ hρ0]
    have : (2 * (α + γ) + α') ≤ 2 * (α + γ + α') := by linarith only [hα']
    calc C_nd * e * (2 * (α + γ) + α') ≤ C_nd * e * (2 * (α + γ + α')) :=
          mul_le_mul_of_nonneg_left this (mul_nonneg hC_nd he)
      _ = 2 * C_nd * e * (ρ * α') := by rw [hρα]; ring
      _ = 2 * C_nd * e * α' * ρ := by ring
  refine ⟨?_, ?_, ?_⟩
  · have := hcau (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : LBond (nearT S Q n k j hj) => Mat) c₁) _
      (fun ε hε => (hbd ε hε).1)
    exact this.trans (hfin hx0)
  · have := hcau (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : LBond (nearT S Q n k j hj) => Mat) c₂ -
      ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : LBond (nearT S Q n k j hj) => Mat) c₁) _ (fun ε hε => by
        simpa using (hbd ε hε).2.1)
    simpa using this.trans (hfin (pow_nonneg hx0 2))
  · have := hcau (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : LBond (nearT S Q n k j hj) => Mat) c₄ -
      ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : LBond (nearT S Q n k j hj) => Mat) c₂ -
      ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : LBond (nearT S Q n k j hj) => Mat) c₃ +
      ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : LBond (nearT S Q n k j hj) => Mat) c₁) _ (fun ε hε => by
        simpa using (hbd ε hε).2.2)
    simpa using this.trans (hfin (Real.rpow_nonneg hx0 _))

end RetainedSmallField
end CoreLean

end
