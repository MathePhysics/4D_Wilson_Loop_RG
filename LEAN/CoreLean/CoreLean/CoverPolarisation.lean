module

public import CoreLean.CoverEps
public import CoreLean.CoverMoments
public import CoreLean.CoverConstants
public import CoreLean.CoverDecay
public import CoreLean.CoverExtend
public import CoreLean.PolarisationProp
public import CoreLean.DT1
public import CoreLean.RegularTermsMono

@[expose] public section

/-! # `lem:polarisation-covering`

BALABAN_CORE.tex (`7b1bc7ee4571`), Lemma `lem:polarisation-covering`: "There is a number `C_* ⩾ 1`, which depends on
`L` and `G` only, with the following property. … Then `|β(𝐄') − β(𝐄)| ⩽ C_*M⁶C₉E₀e^{−δ₄ℓ_𝕋/(4a_j)}`, with the
numbers `C₉` and `δ₄` of Proposition `prop:polarisation`."

The numbers of Proposition `prop:polarisation` are the constants `a₆`, `C₂₀`, `δ`, `Ct` of `prop_polarisation`:
`C₉E₀` is the coefficient `Ct·(K²e^{3/2}·2⁸(2^{6·2^{10}} + 1)·Λ·E₀)` of its bound (i), with
`K = C₂₀/min{α₀, α₁, a₆}`, and `δ₄ = ¼min{δ, M^{−1}}`. So that the numbers are the same, the statement
`polarisation_covering` asserts the conclusion of `prop_polarisation` (`PolarisationProperty`) and the bound of the
lemma with one set of constants and a number `C_* ⩾ 1`.

The hypotheses are those of the core: the torus `𝕋'` is a `SeqDom` `S'` covering `S` (`IsCover`: the same `L`, `k`,
`m_M`, and `m_{𝕋'} = m_𝕋 + d`, so `ℓ_{𝕋'} = L^dℓ_𝕋`, with the same spacings), `1 ⩽ j ⩽ k`, `32Ma_j ⩽ ℓ_𝕋`,
`κ ⩾ κ₁ + 2⁷`, two families of regular terms with the same constants, which agree on the small domains in the form
`eq:small-domain-agreement`, for the pairs `q` of `𝔘^c_j(X; α₀, α₁)` whose pull-back lies in `𝔘^c_j(X'; α₀, α₁)`. The
injectivity of `p` on the small domains `X'`, which the core assumes, is not used. The coefficients `β(𝐄)` and
`β(𝐄')` are the moments `Σ_xΠ₁₂(x)n₁(x)n₂(x)` of the kernels of the unique polarisations, with the coordinates in
`(−n/2, n/2]`, as in `prop_polarisation`(iv).

The proof: the kernel identity with its error (`eps_bound`, from `kernel_cover`, `decay_large` on both tori, the
fibre sum), the comparison of the moments (`moment_cover`, with the decay of `Π'` from `prop_polarisation`(i) on
`𝕋'`), and the constants (`covering_real`). The terms on the small domains agree through `cover_small_D2`, at the
capped constants `min{α, a₆}` as in the core.
* `PolarisationProperty`, `coverConst`, `covering_real`, `polarisation_covering`. -/

open Set
open scoped Matrix.Norms.L2Operator ComplexOrder

noncomputable section

namespace CoreLean
namespace Cover

open Lattices DomainGrid SeqDom SequenceAverages SequenceIndex RetainedGauge MultiscaleAverages RetainedVariational
  RetainedSmallField PairConcrete Polarisation Matrix Blocks

/-- The number `C_*`. -/
def coverConst (δ δd a₆ a₆d C₂₀ C₂₀d Ct ρT : ℝ) : ℝ :=
  1 + 2 * 32 ^ 2 * 130 ^ 4 / min δ 1 ^ 6 +
    (6 / 31) ^ 6 * Real.exp 256 * (C₂₀d / C₂₀ * max 1 (a₆ / a₆d)) ^ 2 * (9 / (8 * min δd 1)) ^ 4 *
      (1 + (2 / (1 - Real.exp (-min δd 1))) ^ 4) * ρT / Ct

lemma one_le_coverConst {δ δd a₆ a₆d C₂₀ C₂₀d Ct ρT : ℝ} (hδ : 0 < δ) (hδd : 0 < δd) (hC : 0 < C₂₀)
    (hCd : 0 < C₂₀d) (hCt : 0 < Ct) (hρT : 0 ≤ ρT) : 1 ≤ coverConst δ δd a₆ a₆d C₂₀ C₂₀d Ct ρT := by
  unfold coverConst
  have h1 : 0 < min δ 1 := lt_min hδ one_pos
  have h2 : 0 < min δd 1 := lt_min hδd one_pos
  have h3 : 0 < 1 - Real.exp (-min δd 1) := sub_pos.2 (Real.exp_lt_one_iff.2 (by linarith))
  have : 0 ≤ (6 / 31) ^ 6 * Real.exp 256 * (C₂₀d / C₂₀ * max 1 (a₆ / a₆d)) ^ 2 * (9 / (8 * min δd 1)) ^ 4 *
      (1 + (2 / (1 - Real.exp (-min δd 1))) ^ 4) * ρT / Ct := by positivity
  have : 0 ≤ 2 * 32 ^ 2 * 130 ^ 4 / min δ 1 ^ 6 := by positivity
  linarith

/-- **The constants of the covering bound**: the two sums of `moment_cover`, with the bound of `eps_bound`, are at
most `C_*M⁶C₉E₀e^{−δ₄n/4}`. -/
lemma covering_real {M n δ δd a₆ a₆d C₂₀ C₂₀d Ct α₀ α₁ E₀ c₀ ρT Λf : ℝ} (hM : 1 ≤ M) (hn : 32 * M ≤ n)
    (hδ : 0 < δ) (hδd : 0 < δd) (ha₆ : 0 < a₆) (ha₆d : 0 < a₆d) (hC : 0 < C₂₀) (hCd : 0 < C₂₀d) (hCt : 0 < Ct)
    (hα₀ : 0 < α₀) (hα₁ : 0 < α₁) (hE₀ : 0 < E₀) (hc₀ : 0 < c₀) (hρT : 0 ≤ ρT) (hΛf0 : 0 ≤ Λf)
    (hΛf : Λf ≤ (2 / (1 - Real.exp (-min δd 1))) ^ 4) :
    n ^ 4 * (n / 2) ^ 2 * ((C₂₀d / min (min α₀ a₆d) (min α₁ a₆d)) ^ 2 * Real.exp (3 / 2) * c₀ *
        (2 / (1 - Real.exp (-(min δd M⁻¹ / 2 / 4)))) ^ 4 * E₀ * (Real.exp 256 * Real.exp (-(32 * n / M))) * ρT *
        (1 + Λf)) +
      2 * (Ct * ((C₂₀ / min (min α₀ a₆) (min α₁ a₆)) ^ 2 * Real.exp (3 / 2) * c₀ *
        (2 / (1 - Real.exp (-(min δ M⁻¹ / 2 / 4)))) ^ 4 * E₀)) *
        ((8 / (min δ M⁻¹ / 4)) ^ 2 * Real.exp (-2)) * (2 / (1 - Real.exp (-(min δ M⁻¹ / 4 / 4 / 4)))) ^ 4 *
        Real.exp (-(min δ M⁻¹ / 4 * n / 4)) ≤
    coverConst δ δd a₆ a₆d C₂₀ C₂₀d Ct ρT * M ^ 6 *
      (Ct * ((C₂₀ / min (min α₀ a₆) (min α₁ a₆)) ^ 2 * Real.exp (3 / 2) * c₀ *
        (2 / (1 - Real.exp (-(min δ M⁻¹ / 2 / 4)))) ^ 4 * E₀)) * Real.exp (-(min δ M⁻¹ / 4 * n / 4)) := by
  have hM0 : 0 < M := by linarith
  have hn0 : 0 ≤ n := by linarith
  set Kp := C₂₀ / min (min α₀ a₆) (min α₁ a₆) with hKp
  set Kd := C₂₀d / min (min α₀ a₆d) (min α₁ a₆d) with hKd
  set Λp := (2 / (1 - Real.exp (-(min δ M⁻¹ / 2 / 4)))) ^ 4 with hΛp
  set Λd := (2 / (1 - Real.exp (-(min δd M⁻¹ / 2 / 4)))) ^ 4 with hΛd
  set Λ₁ := (2 / (1 - Real.exp (-min δd 1))) ^ 4 with hΛ₁
  set ρK := C₂₀d / C₂₀ * max 1 (a₆ / a₆d) with hρK
  set ρΛ := (9 / (8 * min δd 1)) ^ 4 with hρΛ
  set E := Real.exp (-(min δ M⁻¹ / 4 * n / 4)) with hE
  set C9 := Ct * (Kp ^ 2 * Real.exp (3 / 2) * c₀ * Λp * E₀) with hC9
  have hKd0 : 0 ≤ Kd := div_nonneg hCd.le (le_min (le_min hα₀.le ha₆d.le) (le_min hα₁.le ha₆d.le))
  have hKp0 : 0 ≤ Kp := div_nonneg hC.le (le_min (le_min hα₀.le ha₆.le) (le_min hα₁.le ha₆.le))
  have hΛd0 : 0 ≤ Λd := pow_nonneg (div_nonneg zero_le_two (sub_nonneg.2 (Real.exp_le_one_iff.2 (by
    have : 0 < min δd M⁻¹ := lt_min hδd (inv_pos.2 hM0)
    linarith)))) 4
  have hΛp0 : 0 ≤ Λp := pow_nonneg (div_nonneg zero_le_two (sub_nonneg.2 (Real.exp_le_one_iff.2 (by
    have : 0 < min δ M⁻¹ := lt_min hδ (inv_pos.2 hM0)
    linarith)))) 4
  have hC90 : 0 ≤ C9 := by positivity
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  have hK := K_ratio_le hα₀ hα₁ ha₆ ha₆d hC hCd
  have hΛ := lambda_ratio_le hδ hδd hM
  have hn6 := n6_exp_le (δ := δ) hM hn0
  have hmc := moment_const_le hδ hM
  set c₂ := (6 / 31) ^ 6 * Real.exp 256 * ρK ^ 2 * ρΛ * (1 + Λ₁) * ρT / Ct with hc₂
  -- the second sum
  have hT2 : n ^ 4 * (n / 2) ^ 2 * (Kd ^ 2 * Real.exp (3 / 2) * c₀ * Λd * E₀ *
      (Real.exp 256 * Real.exp (-(32 * n / M))) * ρT * (1 + Λf)) ≤ c₂ * M ^ 6 * C9 * E := by
    calc n ^ 4 * (n / 2) ^ 2 * (Kd ^ 2 * Real.exp (3 / 2) * c₀ * Λd * E₀ *
          (Real.exp 256 * Real.exp (-(32 * n / M))) * ρT * (1 + Λf))
        = 1 / 4 * (n ^ 6 * Real.exp (-(32 * n / M))) * (Kd ^ 2 * Λd * (1 + Λf)) *
            (Real.exp (3 / 2) * c₀ * E₀ * Real.exp 256 * ρT) := by ring
      _ ≤ 1 / 4 * ((6 / 31) ^ 6 * M ^ 6 * E) * ((ρK * Kp) ^ 2 * (ρΛ * Λp) * (1 + Λ₁)) *
            (Real.exp (3 / 2) * c₀ * E₀ * Real.exp 256 * ρT) := by
          gcongr
      _ = 1 / 4 * (c₂ * M ^ 6 * C9 * E) := by
          rw [hc₂, hC9]; field_simp
      _ ≤ c₂ * M ^ 6 * C9 * E := by
          have : 0 ≤ c₂ * M ^ 6 * C9 * E := by positivity
          linarith
  -- the first sum
  have hT1 : 2 * C9 * ((8 / (min δ M⁻¹ / 4)) ^ 2 * Real.exp (-2)) *
      (2 / (1 - Real.exp (-(min δ M⁻¹ / 4 / 4 / 4)))) ^ 4 * E ≤ 2 * 32 ^ 2 * 130 ^ 4 / min δ 1 ^ 6 * M ^ 6 * C9 * E := by
    calc 2 * C9 * ((8 / (min δ M⁻¹ / 4)) ^ 2 * Real.exp (-2)) * (2 / (1 - Real.exp (-(min δ M⁻¹ / 4 / 4 / 4)))) ^ 4 * E
        = (2 * ((8 / (min δ M⁻¹ / 4)) ^ 2 * Real.exp (-2)) * (2 / (1 - Real.exp (-(min δ M⁻¹ / 4 / 4 / 4)))) ^ 4) *
            (C9 * E) := by ring
      _ ≤ (2 * 32 ^ 2 * 130 ^ 4 / min δ 1 ^ 6 * M ^ 6) * (C9 * E) := mul_le_mul_of_nonneg_right hmc (by positivity)
      _ = _ := by ring
  have hM6 : 0 ≤ M ^ 6 * C9 * E := by positivity
  calc _ ≤ c₂ * M ^ 6 * C9 * E + 2 * 32 ^ 2 * 130 ^ 4 / min δ 1 ^ 6 * M ^ 6 * C9 * E := add_le_add hT2 hT1
    _ = (2 * 32 ^ 2 * 130 ^ 4 / min δ 1 ^ 6 + c₂) * (M ^ 6 * C9 * E) := by ring
    _ ≤ coverConst δ δd a₆ a₆d C₂₀ C₂₀d Ct ρT * (M ^ 6 * C9 * E) := by
        refine mul_le_mul_of_nonneg_right ?_ hM6
        unfold coverConst; rw [hc₂]; linarith
    _ = _ := by ring

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The conclusion of `prop_polarisation`** at given constants `a₆`, `C₂₀`, `δ`, `Ct`. -/
def PolarisationProperty (G : GaugeGroup N) (hG : G.LieInput) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L)
    (a₆ C₂₀ δ Ct : ℝ) : Prop :=
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → Q.βd ≤ Q.P.βb →
    ∀ {j : ℕ}, 1 ≤ j → ∀ (hj : j ≤ S.k) (c : ZoneChart S Q univ j hj) {α₀ α₁ E₀ κ : ℝ},
      0 < α₀ → 0 < α₁ → 0 < E₀ → 2 ^ 9 * (6 * Real.log 2 + 1) + 2 ≤ κ →
      ∀ F : RegularTerms (S := S) Q j α₀ α₁ E₀ κ,
      ∃ P : LBond (zoneT S Q univ j hj) → LBond (zoneT S Q univ j hj) → ℂ,
        -- `def:polarisation`(ii): the coefficients, unique
        (∀ B₁ B₂ : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG,
          polForm S c F.E B₁ B₂ = ∑ b, ∑ b', P b b' * trace ((B₁ b : Mat) * (B₂ b' : Mat))) ∧
        (∀ P' : LBond (zoneT S Q univ j hj) → LBond (zoneT S Q univ j hj) → ℂ,
          (∀ B₁ B₂ : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG,
            polForm S c F.E B₁ B₂ = ∑ b, ∑ b', P' b b' * trace ((B₁ b : Mat) * (B₂ b' : Mat))) → P' = P) ∧
        -- (i)
        (∀ b b', ‖P b b'‖ ≤ Ct * ((C₂₀ / min (min α₀ a₆) (min α₁ a₆)) ^ 2 * Real.exp (3 / 2) *
            (2 ^ 8 * (2 ^ (6 * 2 ^ 10) + 1)) *
            (2 / (1 - Real.exp (-(min δ ((S.L : ℝ) ^ S.mM)⁻¹ / 2 / 4)))) ^ 4 * E₀) *
            Real.exp (-(min δ ((S.L : ℝ) ^ S.mM)⁻¹ / 4) * (dist b.val.2.1 b'.val.2.1 / sp S.L S.k j))) ∧
        -- (ii)
        (∀ b b', P b b' = P b' b) ∧
        (∀ (r : SignedPerm) {t : Site (SequenceAverages.N0 (zoneT S Q univ j hj))} (ht : (zoneT S Q univ j hj).ef t ∈ (zoneT S Q univ j hj).TL j) (b b' : LBond (zoneT S Q univ j hj)),
          P (r.lbImg (zoneT S Q univ j hj) (zone_isoData S Q hj r ht) b) (r.lbImg (zoneT S Q univ j hj) (zone_isoData S Q hj r ht) b') =
            lbSign r (zoneT S Q univ j hj) b * lbSign r (zoneT S Q univ j hj) b' * P b b') ∧
        -- (iii)
        (∀ (lam : Site (SequenceAverages.N0 (zoneT S Q univ j hj)) → ℂ) (b' : LBond (zoneT S Q univ j hj)),
          ∑ b, P b b' * (lam (bondPlus (zoneT S Q univ j hj) b) - lam (bondMinus (zoneT S Q univ j hj) b)) = 0) ∧
        -- (iv)
        (let e := 51 * 5040 * (4 / (min δ ((S.L : ℝ) ^ S.mM)⁻¹ / 4)) ^ 7 *
            Real.exp (5 * (min δ ((S.L : ℝ) ^ S.mM)⁻¹ / 4) / 2) *
            (Ct * ((C₂₀ / min (min α₀ a₆) (min α₁ a₆)) ^ 2 * Real.exp (3 / 2) *
              (2 ^ 8 * (2 ^ (6 * 2 ^ 10) + 1)) *
              (2 / (1 - Real.exp (-(min δ ((S.L : ℝ) ^ S.mM)⁻¹ / 2 / 4)))) ^ 4 * E₀)) *
            Real.exp (-((min δ ((S.L : ℝ) ^ S.mM)⁻¹ / 4) * (nn (hS S) S.mT S.k j : ℕ) / 4))
        (∀ μ ν, ‖∑ x, polK S Q hj P μ ν x‖ ≤ 2 * e) ∧
        (∀ μ ν κ', ‖∑ x, polK S Q hj P μ ν x * (nc x κ' : ℂ)‖ ≤ 2 * e) ∧
        (∀ μ ν κ' l, ‖∑ x, polK S Q hj P μ ν x * ((nc x κ' : ℂ) * (nc x l : ℂ)) -
          (∑ x, polK S Q hj P 1 2 x * ((nc x 1 : ℂ) * (nc x 2 : ℂ))) * (invTensor μ ν κ' l : ℂ)‖ ≤ 6 * e))

theorem prop_polarisation_property (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good)
    (hsimple : SimpleLie hG) :
    ∃ a₆ C₂₀ δ Ct : ℝ, 0 < a₆ ∧ 0 < C₂₀ ∧ 0 < δ ∧ 0 < Ct ∧ PolarisationProperty G hG R₀ P₀ a₆ C₂₀ δ Ct :=
  prop_polarisation G hG hGc hconn R₀ P₀ hP₀ hsimple

open Classical in
/-- **`lem:polarisation-covering`** (see the module documentation). -/
theorem polarisation_covering (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good)
    (hsimple : SimpleLie hG) :
    ∃ a₆ C₂₀ δ Ct Cs : ℝ, 0 < a₆ ∧ 0 < C₂₀ ∧ 0 < δ ∧ 0 < Ct ∧ 1 ≤ Cs ∧
    PolarisationProperty G hG R₀ P₀ a₆ C₂₀ δ Ct ∧
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → Q.βd ≤ Q.P.βb →
    ∀ (S' : SeqDom) (Q' : PairSetting hG S'), Q'.P.SameNumbers P₀ → Q'.P.ϱ ≤ Q'.layer.ϱb →
      2 * (27 + S'.L) * S'.L ^ Q'.mc ≤ S'.L ^ S'.mM → Q'.βd ≤ Q'.P.βb →
    ∀ {d : ℕ} (hc : IsCover S S' d) {j : ℕ}, 1 ≤ j → ∀ (hj : j ≤ S.k) (hj' : j ≤ S'.k)
      (c : ZoneChart S Q univ j hj) (c' : ZoneChart S' Q' univ j hj') {α₀ α₁ E₀ κ : ℝ},
      0 < α₀ → 0 < α₁ → 0 < E₀ → 2 ^ 9 * (6 * Real.log 2 + 1) + 2 + 2 ^ 7 ≤ κ →
      ∀ (F : RegularTerms Q j α₀ α₁ E₀ κ) (F' : RegularTerms Q' j α₀ α₁ E₀ κ),
      32 * (S.L : ℝ) ^ S.mM * sp S.L S.k j ≤ ellT S.L S.mT →
      (∀ X' : Set (Tor (ellT S'.L S'.mT)), IsLocDomain S' j X' → SmallIn (ellT S'.L S'.mT) (ellT S.L S.mT) X' →
        IsLocDomain S j (torCovT (coverMul hc) '' X') ∧
        ∀ z' ∈ S'.TL j ∩ X', ∀ q ∈ pairSpace₂ Q j (torCovT (coverMul hc) '' X') α₀ α₁,
          pullPair hc X' q ∈ pairSpace₂ Q' j X' α₀ α₁ →
          F'.E X' (pullPair hc X' q) z' = F.E (torCovT (coverMul hc) '' X') q (torCovT (coverMul hc) z')) →
      ∀ (P : LBond (zoneT S Q univ j hj) → LBond (zoneT S Q univ j hj) → ℂ)
        (P' : LBond (zoneT S' Q' univ j hj') → LBond (zoneT S' Q' univ j hj') → ℂ),
      (∀ B₁ B₂, polForm S c F.E B₁ B₂ = ∑ b, ∑ b', P b b' * trace ((B₁ b : Mat) * (B₂ b' : Mat))) →
      (∀ B₁ B₂, polForm S' c' F'.E B₁ B₂ = ∑ b, ∑ b', P' b b' * trace ((B₁ b : Mat) * (B₂ b' : Mat))) →
      ‖∑ y', polK S' Q' hj' P' 1 2 y' * ((nc y' 1 : ℂ) * (nc y' 2 : ℂ)) -
          ∑ x, polK S Q hj P 1 2 x * ((nc x 1 : ℂ) * (nc x 2 : ℂ))‖ ≤
        Cs * ((S.L : ℝ) ^ S.mM) ^ 6 * (Ct * ((C₂₀ / min (min α₀ a₆) (min α₁ a₆)) ^ 2 * Real.exp (3 / 2) *
          (2 ^ 8 * (2 ^ (6 * 2 ^ 10) + 1)) *
          (2 / (1 - Real.exp (-(min δ ((S.L : ℝ) ^ S.mM)⁻¹ / 2 / 4)))) ^ 4 * E₀)) *
          Real.exp (-(min δ ((S.L : ℝ) ^ S.mM)⁻¹ / 4) * (ellT S.L S.mT / (4 * sp S.L S.k j))) := by
  obtain ⟨a₆, C₂₀, δ, Ct, ha₆, hC₂₀, hδ, hCt, hPP⟩ := prop_polarisation_property G hG hGc hconn R₀ P₀ hP₀ hsimple
  obtain ⟨a₆d, C₂₀d, δd, ha₆d, hC₂₀d, hδd, hDL⟩ := decay_large G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨a₆s, ha₆s, hSD⟩ := cover_small_D2 G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨a₆w, c₂₀w, ha₆w, hc₂₀w, hWD⟩ := polarisation_ward_data G hG hGc hconn R₀ P₀ hP₀
  -- a hermitian `T₀ ∈ 𝔤^c`, `T₀ ≠ 0`, so that `t₀ = tr T₀² ≠ 0`
  obtain ⟨-, X₀, hX₀, Y₀, hY₀, hXY⟩ := hsimple
  have hstar : ∀ X ∈ G.lieCSubmodule hG, Xᴴ ∈ G.lieCSubmodule hG := fun X hX =>
    GaugeGroup.conjTranspose_mem_lieC hX
  have hX₀0 : X₀ ≠ 0 := fun h => hXY (by rw [h]; simp)
  obtain ⟨T₁, hT₁, hT₁0, hT₁h⟩ := exists_herm _ hstar hX₀ hX₀0
  set T₀ : G.lieCSubmodule hG := ⟨T₁, hT₁⟩ with hT₀d
  have htr : trace ((T₀ : Mat) * (T₀ : Mat)) ≠ 0 := by
    show trace (T₁ * T₁) ≠ 0
    have h := fun h => hT₁0 (trace_mul_conjTranspose_self_eq_zero_iff.1 h)
    rwa [hT₁h] at h
  have htrn : 0 < ‖trace ((T₀ : Mat) * (T₀ : Mat))‖ := norm_pos_iff.2 htr
  set ρT := ‖T₀‖ ^ 2 / ‖trace ((T₀ : Mat) * (T₀ : Mat))‖ with hρT
  have hρT0 : 0 ≤ ρT := by positivity
  refine ⟨a₆, C₂₀, δ, Ct, coverConst δ δd a₆ a₆d C₂₀ C₂₀d Ct ρT, ha₆, hC₂₀, hδ, hCt,
    one_le_coverConst hδ hδd hC₂₀ hC₂₀d hCt hρT0, hPP, ?_⟩
  intro S Q hSL hSame hϱ hM hβd S' Q' hSame' hϱ' hM' hβd' d hc j hj1 hj hj' c c' α₀ α₁ E₀ κ hα₀ hα₁ hE₀ hκ F F'
    hℓ hagree P P' hexp hexp'
  -- the torus `𝕋'` has the same `L`, `k`, `m_M`
  have hSL' : S'.L = R₀.L := hc.hL.trans hSL
  have hMeq : ((S'.L : ℝ)) ^ S'.mM = (S.L : ℝ) ^ S.mM := by rw [hc.hL, hc.hmM]
  have hM1 : (1 : ℝ) ≤ (S.L : ℝ) ^ S.mM := one_le_pow₀ (by exact_mod_cast S.Lpos)
  have hM0 : (0 : ℝ) < (S.L : ℝ) ^ S.mM := by linarith
  have hsp := Lattices.sp_pos (k := S.k) S.Lpos j
  -- `ℓ_𝕋 = na_j` with `n` the period of `T^{(j)}`, and `32M ⩽ n`
  have hnT : ellT S.L S.mT = ((nn (hS S) S.mT S.k j : ℕ) : ℝ) * sp S.L S.k j := by
    rw [ellT_eq S.Lpos hj, MultiscaleAverages.nn, ← L_eq]
  have hℓ0 : 0 < ellT S.L S.mT := by unfold ellT; have := S.Lpos; positivity
  have h32 : 32 * (S.L : ℝ) ^ S.mM ≤ ((nn (hS S) S.mT S.k j : ℕ) : ℝ) := by
    rw [hnT] at hℓ; exact le_of_mul_le_mul_right hℓ hsp
  have hg : gridSide S (S.L ^ S.mM) j = (S.L : ℝ) ^ S.mM * sp S.L S.k j := by unfold gridSide; push_cast; ring
  have hFac : Real.exp (-(2 ^ 7 * (ellT S.L S.mT / (4 * gridSide S (S.L ^ S.mM) j)))) =
      Real.exp (-(32 * ((nn (hS S) S.mT S.k j : ℕ) : ℝ) / (S.L : ℝ) ^ S.mM)) := by
    rw [hnT, hg]; congr 1; field_simp; ring
  have hκ₁ : 2 ^ 9 * (6 * Real.log 2 + 1) + 2 ≤ κ := by linarith
  -- the polarisations of `𝐄` and `𝐄'`
  obtain ⟨P₂, -, huniq₂, hdec₂, -, hcov₂, -, -⟩ := hPP S' Q' hSL' hSame' hϱ' hM' hβd' hj1 hj' c' hα₀ hα₁ hE₀ hκ₁ F'
  have hP'e : P' = P₂ := huniq₂ P' hexp'
  rw [← hP'e] at hdec₂ hcov₂
  -- the translation invariance of `Π'`
  have hT : ∀ (k y₁ y₂ : Site (nn (hS S') S'.mT S'.k j)) (μ ν : Fin 4),
      P' (zoneBond S' Q' hj' (y₁ + k) μ) (zoneBond S' Q' hj' (y₂ + k) ν) =
        P' (zoneBond S' Q' hj' y₁ μ) (zoneBond S' Q' hj' y₂ ν) :=
    polK_translate Q' hj' P' hcov₂
  -- the capped constants `min{α, a₆}` for the small domains and the analyticity
  set a₆c := min a₆s a₆w with ha₆c
  have ha₆c0 : 0 < a₆c := lt_min ha₆s ha₆w
  have hα₀c : 0 < min α₀ a₆c := lt_min hα₀ ha₆c0
  have hα₁c : 0 < min α₁ a₆c := lt_min hα₁ ha₆c0
  let Fc := F.mono (min_le_left α₀ a₆c) (min_le_left α₁ a₆c)
  let Fc' := F'.mono (min_le_left α₀ a₆c) (min_le_left α₁ a₆c)
  have hss : gridSide S (S.L ^ S.mM) j < ellT S.L S.mT / 2 := by
    rw [hg]
    have : 0 < (S.L : ℝ) ^ S.mM * sp S.L S.k j := mul_pos hM0 hsp
    linarith
  have hagree' : ∀ X' : Set (Tor (ellT S'.L S'.mT)), IsLocDomain S' j X' →
      SmallIn (ellT S'.L S'.mT) (ellT S.L S.mT) X' →
      IsLocDomain S j (torCovT (coverMul hc) '' X') ∧
      ∀ z' ∈ S'.TL j ∩ X', ∀ q ∈ pairSpace₂ Q j (torCovT (coverMul hc) '' X') (min α₀ a₆c) (min α₁ a₆c),
        pullPair hc X' q ∈ pairSpace₂ Q' j X' (min α₀ a₆c) (min α₁ a₆c) →
        Fc'.E X' (pullPair hc X' q) z' = Fc.E (torCovT (coverMul hc) '' X') q (torCovT (coverMul hc) z') :=
    fun X' hX' hsm => ⟨(hagree X' hX' hsm).1, fun z' hz' q hq hq' =>
      (hagree X' hX' hsm).2 z' hz' q (pairSpace_mono (min_le_left _ _) (min_le_left _ _) hq)
        (pairSpace_mono (min_le_left _ _) (min_le_left _ _) hq')⟩
  have hD2 := hSD S Q hSL hSame hϱ hM hβd S' Q' hSL' hSame' hϱ' hM' hβd' hc hj1 hj hj' c c' hα₀c hα₁c
    ((min_le_right _ _).trans (min_le_left _ _)) ((min_le_right _ _).trans (min_le_left _ _)) Fc Fc' hss hagree'
  obtain ⟨hAn, -⟩ := hWD S Q hSL hSame hϱ hM hβd hj1 hj c hα₀c hα₁c
    ((min_le_right _ _).trans (min_le_right _ _)) ((min_le_right _ _).trans (min_le_right _ _)) Fc
  obtain ⟨hAn', -⟩ := hWD S' Q' hSL' hSame' hϱ' hM' hβd' hj1 hj' c' hα₀c hα₁c
    ((min_le_right _ _).trans (min_le_right _ _)) ((min_le_right _ _).trans (min_le_right _ _)) Fc'
  have hw0 : 0 < 2 * c₂₀w * min (min α₀ a₆c) (min α₁ a₆c) := by
    have := lt_min hα₀c hα₁c; positivity
  have hs : ContDiffAt ℂ 2 (polPhiSm S c F.E (ellT S.L S.mT)) 0 := by
    have : AnalyticAt ℂ (polPhiSm S c Fc.E (ellT S.L S.mT)) 0 := by
      unfold polPhiSm
      exact Finset.analyticAt_fun_sum _ fun y _ => Finset.analyticAt_fun_sum _ fun X hX =>
        hAn y X (Finset.mem_filter.1 hX).1 0 (by rw [norm_zero]; exact hw0)
    exact this.contDiffAt
  have hl : ContDiffAt ℂ 2 (polPhiLg S c F.E (ellT S.L S.mT)) 0 := by
    have : AnalyticAt ℂ (polPhiLg S c Fc.E (ellT S.L S.mT)) 0 := by
      unfold polPhiLg
      exact Finset.analyticAt_fun_sum _ fun y _ => Finset.analyticAt_fun_sum _ fun X hX =>
        hAn y X (Finset.mem_filter.1 hX).1 0 (by rw [norm_zero]; exact hw0)
    exact this.contDiffAt
  have hs' : ContDiffAt ℂ 2 (polPhiSm S' c' F'.E (ellT S.L S.mT)) 0 := by
    have : AnalyticAt ℂ (polPhiSm S' c' Fc'.E (ellT S.L S.mT)) 0 := by
      unfold polPhiSm
      exact Finset.analyticAt_fun_sum _ fun y _ => Finset.analyticAt_fun_sum _ fun X hX =>
        hAn' y X (Finset.mem_filter.1 hX).1 0 (by rw [norm_zero]; exact hw0)
    exact this.contDiffAt
  have hl' : ContDiffAt ℂ 2 (polPhiLg S' c' F'.E (ellT S.L S.mT)) 0 := by
    have : AnalyticAt ℂ (polPhiLg S' c' Fc'.E (ellT S.L S.mT)) 0 := by
      unfold polPhiLg
      exact Finset.analyticAt_fun_sum _ fun y _ => Finset.analyticAt_fun_sum _ fun X hX =>
        hAn' y X (Finset.mem_filter.1 hX).1 0 (by rw [norm_zero]; exact hw0)
    exact this.contDiffAt
  -- the bounds of the terms on the domains which are not small, on both tori
  have hδd' : 0 < min δd ((S.L : ℝ) ^ S.mM)⁻¹ := lt_min hδd (inv_pos.2 hM0)
  have hr : 0 < min δd ((S.L : ℝ) ^ S.mM)⁻¹ / 4 := by positivity
  have hΛd0 : 0 ≤ (2 / (1 - Real.exp (-(min δd ((S.L : ℝ) ^ S.mM)⁻¹ / 2 / 4)))) ^ 4 :=
    pow_nonneg (div_nonneg zero_le_two (sub_nonneg.2 (Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))))) 4
  obtain ⟨c₀, hc₀d⟩ : ∃ c₀ : ℝ, c₀ = 2 ^ 8 * (2 ^ (6 * 2 ^ 10) + 1) := ⟨_, rfl⟩
  have hc₀ : 0 < c₀ := by rw [hc₀d]; positivity
  have hA : 0 ≤ (C₂₀d / min (min α₀ a₆d) (min α₁ a₆d)) ^ 2 * Real.exp (3 / 2) * (2 ^ 8 * (2 ^ (6 * 2 ^ 10) + 1)) *
      (2 / (1 - Real.exp (-(min δd ((S.L : ℝ) ^ S.mM)⁻¹ / 2 / 4)))) ^ 4 * E₀ *
      (Real.exp 256 * Real.exp (-(32 * ((nn (hS S) S.mT S.k j : ℕ) : ℝ) / (S.L : ℝ) ^ S.mM))) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hΛd0) hE₀.le) (by positivity)
  have heps := fun x => eps_bound Q Q' hj hj' hc c c' F.E F'.E (ellT S.L S.mT) P P' hexp hexp' hT hD2 hs hl hs' hl'
    T₀ hA hr
    (fun B₁ B₂ b b' h1 h2 => by
      have h := hDL S Q hSL hSame hϱ hM hβd hj1 hj c hα₀ hα₁ hE₀ hκ F (ellT S.L S.mT) hℓ0 B₁ B₂ b b' h1 h2
      rwa [hFac] at h)
    (fun B₁ B₂ b b' h1 h2 => by
      have h := hDL S' Q' hSL' hSame' hϱ' hM' hβd' hj1 hj' c' hα₀ hα₁ hE₀ hκ F' (ellT S.L S.mT) hℓ0 B₁ B₂ b b' h1 h2
      rwa [hMeq, gridSide_cover hc j, hFac] at h)
    1 2 x
  -- the error of the kernel identity
  have hepsb : ∀ x, ‖polK S Q hj P 1 2 x - ∑ y' ∈ Finset.univ.filter
      (fun y' => criticalRegularPeriodReduction (coverDvd hc j) y' = x), polK S' Q' hj' P' 1 2 y'‖ ≤
      (C₂₀d / min (min α₀ a₆d) (min α₁ a₆d)) ^ 2 * Real.exp (3 / 2) * (2 ^ 8 * (2 ^ (6 * 2 ^ 10) + 1)) *
        (2 / (1 - Real.exp (-(min δd ((S.L : ℝ) ^ S.mM)⁻¹ / 2 / 4)))) ^ 4 * E₀ *
        (Real.exp 256 * Real.exp (-(32 * ((nn (hS S) S.mT S.k j : ℕ) : ℝ) / (S.L : ℝ) ^ S.mM))) * ρT *
        (1 + (2 / (1 - Real.exp (-(min δd ((S.L : ℝ) ^ S.mM)⁻¹ / 4 * ((nn (hS S) S.mT S.k j : ℕ) : ℝ) / 8)))) ^ 4) :=
    fun x => by
      have h := heps x
      rw [hρT, mul_div_assoc', div_mul_eq_mul_div, le_div_iff₀ htrn, mul_comm]
      exact h
  -- the decay of `Π'`
  have hδ₄ : 0 < min δ ((S.L : ℝ) ^ S.mM)⁻¹ / 4 := by have := lt_min hδ (inv_pos.2 hM0); positivity
  have hdecP' : ∀ y' : Site (nn (hS S') S'.mT S'.k j), ‖polK S' Q' hj' P' 1 2 y'‖ ≤
      Ct * ((C₂₀ / min (min α₀ a₆) (min α₁ a₆)) ^ 2 * Real.exp (3 / 2) * (2 ^ 8 * (2 ^ (6 * 2 ^ 10) + 1)) *
        (2 / (1 - Real.exp (-(min δ ((S.L : ℝ) ^ S.mM)⁻¹ / 2 / 4)))) ^ 4 * E₀) *
        Real.exp (-(min δ ((S.L : ℝ) ^ S.mM)⁻¹ / 4 * (dinf 0 y' : ℝ))) := fun y' => by
    have h := hdec₂ (zoneBond S' Q' hj' 0 1) (zoneBond S' Q' hj' y' 2)
    have hsp' := Lattices.sp_pos (k := S'.k) S'.Lpos j
    have hd : dist (zoneBond S' Q' hj' 0 1).val.2.1 (zoneBond S' Q' hj' y' 2).val.2.1 / sp S'.L S'.k j =
        (dinf 0 y' : ℝ) := by
      show dist (levelPoint S' j 0) (levelPoint S' j y') / sp S'.L S'.k j = _
      rw [RetainedUnit.dist_levelPoint S' hj', mul_div_assoc, div_self hsp'.ne', mul_one]
    rw [hd, hMeq, neg_mul] at h
    exact h
  -- the moments
  have hmom := moment_cover (coverDvd hc j) (polK S Q hj P 1 2) (polK S' Q' hj' P' 1 2)
    (fun x => polK S Q hj P 1 2 x - ∑ y' ∈ Finset.univ.filter
      (fun y' => criticalRegularPeriodReduction (coverDvd hc j) y' = x), polK S' Q' hj' P' 1 2 y')
    (fun x => (add_sub_cancel _ _).symm) hδ₄ hdecP' hepsb 1 2
  have hΛf0 : 0 ≤ (2 / (1 - Real.exp (-(min δd ((S.L : ℝ) ^ S.mM)⁻¹ / 4 * ((nn (hS S) S.mT S.k j : ℕ) : ℝ) / 8)))) ^ 4 :=
    pow_nonneg (div_nonneg zero_le_two (sub_nonneg.2 (Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))))) 4
  have hexpE : Real.exp (-(min δ ((S.L : ℝ) ^ S.mM)⁻¹ / 4) * (ellT S.L S.mT / (4 * sp S.L S.k j))) =
      Real.exp (-(min δ ((S.L : ℝ) ^ S.mM)⁻¹ / 4 * ((nn (hS S) S.mT S.k j : ℕ) : ℝ) / 4)) := by
    have hq : ellT S.L S.mT / (4 * sp S.L S.k j) = ((nn (hS S) S.mT S.k j : ℕ) : ℝ) / 4 := by
      rw [hnT]; field_simp
    rw [hq, neg_mul, mul_div_assoc]
  rw [hexpE]
  rw [← hc₀d] at hmom ⊢
  have hcr := covering_real hM1 h32 hδ hδd ha₆ ha₆d hC₂₀ hC₂₀d hCt hα₀ hα₁ hE₀ hc₀ hρT0 hΛf0
    (lambda_fibre_le hδd hM1 h32)
  have hfin := hmom.trans hcr
  exact (norm_sub_rev _ _).trans_le hfin

end Cover
end CoreLean

end
