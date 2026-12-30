module

public import CoreLean.CoverPolarisation

@[expose] public section

/-! # `def:reference-coefficient` and `cor:infinite-volume-coefficient`

BALABAN_CORE.tex (`7b1bc7ee4571`), Definition `def:reference-coefficient`: "A real number `β` is a *coefficient of
`𝐄` with the reference length `ℓ_r`* if `|β − β(𝐄)| ⩽ C_*M⁶C₉E₀e^{−δ₄ℓ_r/(4a_j)}`, with the number `C_*` of Lemma
`lem:polarisation-covering`", for `ℓ_r ⩽ ℓ_𝕋`; Corollary `cor:infinite-volume-coefficient`: "… Then the limit
`β^∞ ≔ lim_{m→∞}β(𝐄_m)` exists, and for every `m ⩾ m₀` `|β^∞ − β(𝐄_m)| ⩽ 2C_*M⁶C₉E₀e^{−δ₄ℓ_m/(4a_j)}`, so that `β^∞`
is a coefficient of `𝐄_m` with the reference length `½ℓ_m`."

The numbers `C₉`, `δ₄`, `C_*` are those of `prop_polarisation` and `polarisation_covering`, and the definition refers
to them; so the theorem `infinite_volume_coefficient` asserts, with one set of constants, the conclusion of
`prop_polarisation` (`PolarisationProperty`), that of `lem:polarisation-covering` (`CoveringProperty`), and the
corollary, with the coefficients of the definition (`IsRefCoefficient`). The number `C_*` is that of
`polarisation_covering` divided by `1 − e^{−2min{δ, 1}}`. The lemma holds with any larger number
(`CoveringProperty.mono`).

The chain of tori is a sequence `S m`, `m ∈ ℕ` (the core's `m ⩾ m₀`, shifted), each covering the one before with
`d = 1` (`IsCover (S m) (S (m + 1)) 1`: the side `ℓ_{m+1} = Lℓ_m`, the same spacings); the families agree on the small
domains of consecutive tori, which is all the proof uses. With `x_m ≔ δ₄ℓ_m/(4a_j) = L^mx_0` and `x_0 ⩾ 2min{δ, 1}`
(from `32Ma_j ⩽ ℓ_0`), `x_{m+n} ⩾ x_m + 2min{δ, 1}n`. The differences `|β(𝐄_{m+1}) − β(𝐄_m)| ⩽ C⁰_*M⁶C₉E₀e^{−x_m}`
are summable, and the tail from `m` is at most `C_*M⁶C₉E₀e^{−x_m}`. The moments are complex numbers. The last clause
of the corollary, that the limit is a coefficient in the sense of the definition, which admits real numbers, is
proved under the hypothesis that the moments are real (FINDINGS F587).
* `CoveringProperty`, `polarisation_covering_property`, `CoveringProperty.mono`, `polBeta`, `polC9`,
  `IsRefCoefficient`, `InfiniteVolumeProperty`, `infinite_volume_coefficient_of`,
  `infinite_volume_coefficient`. -/

open Set Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace Cover

open Lattices DomainGrid SeqDom SequenceAverages SequenceIndex RetainedGauge MultiscaleAverages RetainedVariational
  RetainedSmallField PairConcrete Polarisation Matrix Blocks

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The conclusion of `lem:polarisation-covering`** at given constants. -/
def CoveringProperty (G : GaugeGroup N) (hG : G.LieInput) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L)
    (a₆ C₂₀ δ Ct Cs : ℝ) : Prop :=
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → Q.βd ≤ Q.P.βb →
    ∀ (S' : SeqDom) (Q' : PairSetting hG S'), Q'.P.SameNumbers P₀ → Q'.P.ϱ ≤ Q'.layer.ϱb →
      2 * (27 + S'.L) * S'.L ^ Q'.mc ≤ S'.L ^ S'.mM → Q'.βd ≤ Q'.P.βb →
    ∀ {d : ℕ} (hc : IsCover S S' d) {j : ℕ}, 1 ≤ j → ∀ (hj : j ≤ S.k) (hj' : j ≤ S'.k)
      (c : ZoneChart S Q univ j hj) (c' : ZoneChart S' Q' univ j hj') {α₀ α₁ E₀ κ : ℝ},
      0 < α₀ → 0 < α₁ → 0 < E₀ → 2 ^ 9 * (6 * Real.log 2 + 1) + 2 + 2 ^ 7 ≤ κ →
      ∀ (F : OldFamily Q j α₀ α₁ E₀ κ) (F' : OldFamily Q' j α₀ α₁ E₀ κ),
      32 * (S.L : ℝ) ^ S.mM * sp S.L S.k j ≤ ellT S.L S.mT →
      (∀ X' : Set (Tor (ellT S'.L S'.mT)), IsLocDomain S' j X' → SmallIn (ellT S'.L S'.mT) (ellT S.L S.mT) X' →
        IsLocDomain S j (torCovT (coverMul hc) '' X') ∧
        ∀ z' ∈ S'.TL j ∩ X', ∀ q ∈ F.dom.set (torCovT (coverMul hc) '' X'),
          pullPair hc X' q ∈ F'.dom.set X' →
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
          Real.exp (-(min δ ((S.L : ℝ) ^ S.mM)⁻¹ / 4) * (ellT S.L S.mT / (4 * sp S.L S.k j)))

theorem polarisation_covering_property (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good)
    (hsimple : SimpleLie hG) :
    ∃ a₆ C₂₀ δ Ct Cs : ℝ, 0 < a₆ ∧ 0 < C₂₀ ∧ 0 < δ ∧ 0 < Ct ∧ 1 ≤ Cs ∧
      PolarisationProperty G hG R₀ P₀ a₆ C₂₀ δ Ct ∧ CoveringProperty G hG R₀ P₀ a₆ C₂₀ δ Ct Cs :=
  polarisation_covering G hG hGc hconn R₀ P₀ hP₀ hsimple

lemma le_scale {x a b c Cs₀ Cs : ℝ} (h0 : 0 < Cs₀) (hle : Cs₀ ≤ Cs) (hx0 : 0 ≤ x) (hx : x ≤ Cs₀ * a * b * c) :
    x ≤ Cs * a * b * c := by
  have h1 : 0 ≤ Cs₀ * (a * b * c) := by rw [← mul_assoc, ← mul_assoc]; exact hx0.trans hx
  have h2 : 0 ≤ a * b * c := nonneg_of_mul_nonneg_right h1 h0
  calc x ≤ Cs₀ * a * b * c := hx
    _ = Cs₀ * (a * b * c) := by ring
    _ ≤ Cs * (a * b * c) := mul_le_mul_of_nonneg_right hle h2
    _ = Cs * a * b * c := by ring

/-- The lemma holds with every larger number `C_*`. -/
lemma CoveringProperty.mono {G : GaugeGroup N} {hG : G.LieInput} {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L}
    {a₆ C₂₀ δ Ct Cs₀ Cs : ℝ} (h0 : 0 < Cs₀) (hle : Cs₀ ≤ Cs) (h : CoveringProperty G hG R₀ P₀ a₆ C₂₀ δ Ct Cs₀) :
    CoveringProperty G hG R₀ P₀ a₆ C₂₀ δ Ct Cs := by
  intro S Q h1 h2 h3 h4 h5 S' Q' h6 h7 h8 h9 d hc j hj1 hj hj' c c' α₀ α₁ E₀ κ ha0 ha1 hE hk F F' hl hag P P' he he'
  exact le_scale h0 hle (norm_nonneg _)
    (h S Q h1 h2 h3 h4 h5 S' Q' h6 h7 h8 h9 hc hj1 hj hj' c c' ha0 ha1 hE hk F F' hl hag P P' he he')

variable {G : GaugeGroup N}

/-- **The coefficient** `β(𝐄) = Σ_xΠ₁₂(x)n₁(x)n₂(x)` of the polarisation with the kernel `P` (`eq:coefficient`, the
coordinates `n(x) = x/a_j` in `(−n/2, n/2]`). -/
def polBeta (S : SeqDom) {hG : G.LieInput} (Q : PairSetting hG S) {j : ℕ} (hj : j ≤ S.k)
    (P : LBond (zoneT S Q univ j hj) → LBond (zoneT S Q univ j hj) → ℂ) : ℂ :=
  ∑ x, polK S Q hj P 1 2 x * ((nc x 1 : ℂ) * (nc x 2 : ℂ))

/-- **The number `C₉E₀`** of `prop_polarisation`(i), at `M = L^{m_M}`. -/
def polC9 (a₆ C₂₀ δ Ct α₀ α₁ E₀ M : ℝ) : ℝ :=
  Ct * ((C₂₀ / min (min α₀ a₆) (min α₁ a₆)) ^ 2 * Real.exp (3 / 2) * (2 ^ 8 * (2 ^ (6 * 2 ^ 10) + 1)) *
    (2 / (1 - Real.exp (-(min δ M⁻¹ / 2 / 4)))) ^ 4 * E₀)

/-- **`def:reference-coefficient`**: the real number `β` is a coefficient of the family `F` with the reference length
`ℓ_r ⩽ ℓ_𝕋`, for the numbers `a₆`, `C₂₀`, `δ`, `Ct` of `prop_polarisation` and the number `C_*`: for the
polarisation `P` of the family (unique by `prop_polarisation`),
`|β − β(𝐄)| ⩽ C_*M⁶C₉E₀e^{−δ₄ℓ_r/(4a_j)}`, `δ₄ = ¼min{δ, M^{−1}}`. -/
def IsRefCoefficient (a₆ C₂₀ δ Ct Cs : ℝ) (S : SeqDom) {hG : G.LieInput} (Q : PairSetting hG S) {j : ℕ}
    (hj : j ≤ S.k) (c : ZoneChart S Q univ j hj) {α₀ α₁ E₀ κ : ℝ} (F : OldFamily Q j α₀ α₁ E₀ κ)
    (β ℓr : ℝ) : Prop :=
  ℓr ≤ ellT S.L S.mT ∧
    ∀ P : LBond (zoneT S Q univ j hj) → LBond (zoneT S Q univ j hj) → ℂ,
      (∀ B₁ B₂, polForm S c F.E B₁ B₂ = ∑ b, ∑ b', P b b' * trace ((B₁ b : Mat) * (B₂ b' : Mat))) →
      ‖(β : ℂ) - polBeta S Q hj P‖ ≤ Cs * ((S.L : ℝ) ^ S.mM) ^ 6 * polC9 a₆ C₂₀ δ Ct α₀ α₁ E₀ ((S.L : ℝ) ^ S.mM) *
        Real.exp (-(min δ ((S.L : ℝ) ^ S.mM)⁻¹ / 4) * (ℓr / (4 * sp S.L S.k j)))

open Classical in
/-- **The conclusion of `cor:infinite-volume-coefficient`** at the numbers `a₆`, `C₂₀`, `δ`, `Ct` of
`prop_polarisation` and the number `C_*`: along a chain of tori, for families which agree on the small
domains, the moments converge, with the rate `eq:infinite-volume-coefficient`, and the limit of real
moments is a coefficient of every family with the reference length `½ℓ_m`. -/
def InfiniteVolumeProperty (G : GaugeGroup N) (hG : G.LieInput) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L)
    (a₆ C₂₀ δ Ct Cs : ℝ) : Prop :=
    ∀ (S : ℕ → SeqDom) (Q : ∀ m, PairSetting hG (S m)), (∀ m, (S m).L = R₀.L) → (∀ m, (Q m).P.SameNumbers P₀) →
      (∀ m, (Q m).P.ϱ ≤ (Q m).layer.ϱb) → (∀ m, 2 * (27 + (S m).L) * (S m).L ^ (Q m).mc ≤ (S m).L ^ (S m).mM) →
      (∀ m, (Q m).βd ≤ (Q m).P.βb) →
    ∀ (hc : ∀ m, IsCover (S m) (S (m + 1)) 1) {j : ℕ}, 1 ≤ j → ∀ (hj : ∀ m, j ≤ (S m).k)
      (c : ∀ m, ZoneChart (S m) (Q m) univ j (hj m)) {α₀ α₁ E₀ κ : ℝ},
      0 < α₀ → 0 < α₁ → 0 < E₀ → 2 ^ 9 * (6 * Real.log 2 + 1) + 2 + 2 ^ 7 ≤ κ →
      ∀ (F : ∀ m, OldFamily (Q m) j α₀ α₁ E₀ κ),
      32 * ((S 0).L : ℝ) ^ (S 0).mM * sp (S 0).L (S 0).k j ≤ ellT (S 0).L (S 0).mT →
      (∀ m, ∀ X' : Set (Tor (ellT (S (m + 1)).L (S (m + 1)).mT)), IsLocDomain (S (m + 1)) j X' →
        SmallIn (ellT (S (m + 1)).L (S (m + 1)).mT) (ellT (S m).L (S m).mT) X' →
        IsLocDomain (S m) j (torCovT (coverMul (hc m)) '' X') ∧
        ∀ z' ∈ (S (m + 1)).TL j ∩ X', ∀ q ∈ (F m).dom.set (torCovT (coverMul (hc m)) '' X'),
          pullPair (hc m) X' q ∈ (F (m + 1)).dom.set X' →
          (F (m + 1)).E X' (pullPair (hc m) X' q) z' =
            (F m).E (torCovT (coverMul (hc m)) '' X') q (torCovT (coverMul (hc m)) z')) →
      ∀ (P : ∀ m, LBond (zoneT (S m) (Q m) univ j (hj m)) → LBond (zoneT (S m) (Q m) univ j (hj m)) → ℂ),
      (∀ m B₁ B₂, polForm (S m) (c m) (F m).E B₁ B₂ =
        ∑ b, ∑ b', P m b b' * trace ((B₁ b : Mat) * (B₂ b' : Mat))) →
      ∃ βinf : ℂ, Tendsto (fun m => polBeta (S m) (Q m) (hj m) (P m)) atTop (𝓝 βinf) ∧
        (∀ m, ‖βinf - polBeta (S m) (Q m) (hj m) (P m)‖ ≤
          2 * Cs * (((S m).L : ℝ) ^ (S m).mM) ^ 6 * polC9 a₆ C₂₀ δ Ct α₀ α₁ E₀ (((S m).L : ℝ) ^ (S m).mM) *
            Real.exp (-(min δ (((S m).L : ℝ) ^ (S m).mM)⁻¹ / 4) *
              (ellT (S m).L (S m).mT / (4 * sp (S m).L (S m).k j)))) ∧
        ((∀ m, (polBeta (S m) (Q m) (hj m) (P m)).im = 0) → βinf.im = 0 ∧
          ∀ m, IsRefCoefficient a₆ C₂₀ δ Ct Cs (S m) (Q m) (hj m) (c m) (F m) βinf.re
            (ellT (S m).L (S m).mT / 2))

/-- **`cor:infinite-volume-coefficient` at given numbers**: if `prop:polarisation` holds at `a₆`, `C₂₀`, `δ`,
`Ct` and `lem:polarisation-covering` with the number `C⁰_*`, then the corollary holds at the same numbers
with `C_* = C⁰_*/(1 − e^{−2min{δ, 1}})`. -/
theorem infinite_volume_coefficient_of {hG : G.LieInput} {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L}
    {a₆ C₂₀ δ Ct Cs₀ : ℝ} (hδ : 0 < δ) (hPP : PolarisationProperty G hG R₀ P₀ a₆ C₂₀ δ Ct)
    (hCov : CoveringProperty G hG R₀ P₀ a₆ C₂₀ δ Ct Cs₀) :
    InfiniteVolumeProperty G hG R₀ P₀ a₆ C₂₀ δ Ct (Cs₀ / (1 - Real.exp (-(2 * min δ 1)))) := by
  set μ := min δ 1 with hμ
  have hμ0 : 0 < μ := lt_min hδ one_pos
  set q := Real.exp (-(2 * μ)) with hq
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q < 1 := Real.exp_lt_one_iff.2 (by linarith)
  intro S Q hSL hSame hϱ hM hβd hc j hj1 hj c α₀ α₁ E₀ κ hα₀ hα₁ hE₀ hκ F hℓ hag P hexp
  have hκ₁ : 2 ^ 9 * (6 * Real.log 2 + 1) + 2 ≤ κ := by linarith
  -- the constants along the chain
  have hLm : ∀ m, (S m).L = (S 0).L := fun m => by
    induction m with
    | zero => rfl
    | succ m ih => rw [(hc m).hL, ih]
  have hkm : ∀ m, (S m).k = (S 0).k := fun m => by
    induction m with
    | zero => rfl
    | succ m ih => rw [(hc m).hk, ih]
  have hmMm : ∀ m, (S m).mM = (S 0).mM := fun m => by
    induction m with
    | zero => rfl
    | succ m ih => rw [(hc m).hmM, ih]
  have hMm : ∀ m, ((S m).L : ℝ) ^ (S m).mM = ((S 0).L : ℝ) ^ (S 0).mM := fun m => by rw [hLm m, hmMm m]
  have hspm : ∀ m, sp (S m).L (S m).k j = sp (S 0).L (S 0).k j := fun m => by rw [hLm m, hkm m]
  have hℓm : ∀ m, ellT (S m).L (S m).mT = ((S 0).L : ℝ) ^ m * ellT (S 0).L (S 0).mT := fun m => by
    induction m with
    | zero => simp
    | succ m ih => rw [ellT_cover (hc m), ih, hLm m, pow_succ]; push_cast; ring
  -- the numbers `M`, `a = a_j`, `ℓ₀`, `C₉E₀`, `δ₄`
  obtain ⟨M, hMd⟩ : ∃ M : ℝ, M = ((S 0).L : ℝ) ^ (S 0).mM := ⟨_, rfl⟩
  obtain ⟨a, had⟩ : ∃ a : ℝ, a = sp (S 0).L (S 0).k j := ⟨_, rfl⟩
  obtain ⟨ℓ₀, hℓ₀d⟩ : ∃ ℓ₀ : ℝ, ℓ₀ = ellT (S 0).L (S 0).mT := ⟨_, rfl⟩
  obtain ⟨C9, hC9d⟩ : ∃ C9 : ℝ, C9 = polC9 a₆ C₂₀ δ Ct α₀ α₁ E₀ M := ⟨_, rfl⟩
  have hM1 : 1 ≤ M := by rw [hMd]; exact one_le_pow₀ (by exact_mod_cast (S 0).Lpos)
  have ha : 0 < a := by rw [had]; exact Lattices.sp_pos (S 0).Lpos j
  have hL3 : (3 : ℝ) ≤ (S 0).L := by exact_mod_cast (S 0).three_le_L
  have hℓ₀0 : 0 ≤ ℓ₀ := by rw [hℓ₀d]; unfold ellT; positivity
  set δ₄ := min δ M⁻¹ / 4 with hδ₄
  have hδ₄0 : 0 < δ₄ := by have := lt_min hδ (inv_pos.2 (by linarith : (0 : ℝ) < M)); positivity
  -- `x_m = δ₄ℓ_m/(4a) = L^mx₀`, `x₀ ⩾ 2min{δ, 1}`
  set x0 := δ₄ * (ℓ₀ / (4 * a)) with hx0
  have hx0μ : 2 * μ ≤ x0 := by
    have h32 : 32 * M * a ≤ ℓ₀ := by rw [hMd, had, hℓ₀d]; exact hℓ
    have hmin := min_inv_ge hδ hM1
    have h8 : 8 * M ≤ ℓ₀ / (4 * a) := by rw [le_div_iff₀ (by positivity)]; linarith
    calc 2 * μ = μ / M / 4 * (8 * M) := by field_simp; ring
      _ ≤ δ₄ * (ℓ₀ / (4 * a)) := mul_le_mul (by rw [hδ₄]; linarith [hmin]) h8 (by linarith) hδ₄0.le
  have hxm : ∀ m, δ₄ * (ellT (S m).L (S m).mT / (4 * a)) = ((S 0).L : ℝ) ^ m * x0 := fun m => by
    rw [hℓm m, ← hℓ₀d, hx0]; ring
  have hgrow : ∀ m n : ℕ, ((S 0).L : ℝ) ^ m * x0 + 2 * μ * n ≤ ((S 0).L : ℝ) ^ (m + n) * x0 := fun m n => by
    have hLn : (1 : ℝ) + n ≤ ((S 0).L : ℝ) ^ n := by
      have h := one_add_mul_le_pow (a := ((S 0).L : ℝ) - 1) (by linarith) n
      rw [add_sub_cancel] at h
      have hL1 : (1 : ℝ) ≤ ((S 0).L : ℝ) - 1 := by linarith
      have : (n : ℝ) * 1 ≤ n * (((S 0).L : ℝ) - 1) := mul_le_mul_of_nonneg_left hL1 (Nat.cast_nonneg n)
      linarith
    have hLm1 : (1 : ℝ) ≤ ((S 0).L : ℝ) ^ m := one_le_pow₀ (by linarith)
    have hx0' : 0 ≤ x0 := by linarith
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hx1 : x0 ≤ ((S 0).L : ℝ) ^ m * x0 := by
      have := mul_le_mul_of_nonneg_right hLm1 hx0'; rwa [one_mul] at this
    calc ((S 0).L : ℝ) ^ m * x0 + 2 * μ * n ≤ ((S 0).L : ℝ) ^ m * x0 + n * x0 := by
          have := mul_le_mul_of_nonneg_left hx0μ hn; linarith
      _ ≤ ((S 0).L : ℝ) ^ m * x0 + n * (((S 0).L : ℝ) ^ m * x0) :=
          add_le_add_right (mul_le_mul_of_nonneg_left hx1 hn) _
      _ = ((S 0).L : ℝ) ^ m * x0 * (1 + n) := by ring
      _ ≤ ((S 0).L : ℝ) ^ m * x0 * ((S 0).L : ℝ) ^ n := mul_le_mul_of_nonneg_left hLn (by positivity)
      _ = ((S 0).L : ℝ) ^ (m + n) * x0 := by rw [pow_add]; ring
  -- the differences of consecutive moments
  let b : ℕ → ℂ := fun m => polBeta (S m) (Q m) (hj m) (P m)
  obtain ⟨K, hKd⟩ : ∃ K : ℝ, K = Cs₀ * M ^ 6 * C9 := ⟨_, rfl⟩
  have hstep : ∀ m, dist (b m) (b (m + 1)) ≤ K * Real.exp (-(((S 0).L : ℝ) ^ m * x0)) := fun m => by
    have hℓ' : 32 * ((S m).L : ℝ) ^ (S m).mM * sp (S m).L (S m).k j ≤ ellT (S m).L (S m).mT := by
      rw [hMm m, hspm m, hℓm m]
      have : (1 : ℝ) ≤ ((S 0).L : ℝ) ^ m := one_le_pow₀ (by linarith)
      have h0 : 0 ≤ ellT (S 0).L (S 0).mT := by rw [← hℓ₀d]; exact hℓ₀0
      calc 32 * ((S 0).L : ℝ) ^ (S 0).mM * sp (S 0).L (S 0).k j ≤ ellT (S 0).L (S 0).mT := hℓ
        _ = 1 * ellT (S 0).L (S 0).mT := (one_mul _).symm
        _ ≤ ((S 0).L : ℝ) ^ m * ellT (S 0).L (S 0).mT := mul_le_mul_of_nonneg_right this h0
    have h := hCov (S m) (Q m) (hSL m) (hSame m) (hϱ m) (hM m) (hβd m) (S (m + 1)) (Q (m + 1)) (hSame (m + 1))
      (hϱ (m + 1)) (hM (m + 1)) (hβd (m + 1)) (hc m) hj1 (hj m) (hj (m + 1)) (c m) (c (m + 1)) hα₀ hα₁ hE₀ hκ
      (F m) (F (m + 1)) hℓ' (hag m) (P m) (P (m + 1)) (hexp m) (hexp (m + 1))
    rw [hMm m, hspm m, ← hMd, ← had] at h
    rw [dist_comm, dist_eq_norm]
    calc ‖b (m + 1) - b m‖ ≤ Cs₀ * M ^ 6 * polC9 a₆ C₂₀ δ Ct α₀ α₁ E₀ M *
          Real.exp (-(min δ M⁻¹ / 4) * (ellT (S m).L (S m).mT / (4 * a))) := h
      _ = K * Real.exp (-(((S 0).L : ℝ) ^ m * x0)) := by rw [hKd, hC9d, neg_mul, ← hδ₄, hxm m]
  have hK0 : 0 ≤ K := nonneg_of_mul_nonneg_left (dist_nonneg.trans (hstep 0)) (Real.exp_pos _)
  -- summability and the limit
  let d : ℕ → ℝ := fun m => K * Real.exp (-(((S 0).L : ℝ) ^ m * x0))
  have hdle : ∀ m, d m ≤ K * Real.exp (-x0) * q ^ m := fun m => by
    have h := hgrow 0 m
    simp only [pow_zero, one_mul, zero_add] at h
    have e : Real.exp (-x0) * q ^ m = Real.exp (-(x0 + 2 * μ * m)) := by
      rw [hq, ← Real.exp_nat_mul, ← Real.exp_add]; ring_nf
    calc d m = K * Real.exp (-(((S 0).L : ℝ) ^ m * x0)) := rfl
      _ ≤ K * Real.exp (-(x0 + 2 * μ * m)) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) hK0
      _ = K * Real.exp (-x0) * q ^ m := by rw [mul_assoc K, e]
  have hd0 : ∀ m, 0 ≤ d m := fun m => mul_nonneg hK0 (Real.exp_pos _).le
  have hsum : Summable d :=
    Summable.of_nonneg_of_le hd0 hdle ((summable_geometric_of_lt_one hq0 hq1).mul_left _)
  obtain ⟨βinf, hlim⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_dist_le_of_summable d hstep hsum)
  -- the tail from `m`
  have htail : ∀ m, ‖βinf - b m‖ ≤ Cs₀ / (1 - q) * M ^ 6 * C9 * Real.exp (-(((S 0).L : ℝ) ^ m * x0)) := fun m => by
    have h1 := dist_le_tsum_of_dist_le_of_tendsto d hstep hsum hlim m
    have hle : ∀ n, d (m + n) ≤ K * Real.exp (-(((S 0).L : ℝ) ^ m * x0)) * q ^ n := fun n => by
      have h := hgrow m n
      have e : Real.exp (-(((S 0).L : ℝ) ^ m * x0)) * q ^ n =
          Real.exp (-(((S 0).L : ℝ) ^ m * x0 + 2 * μ * n)) := by
        rw [hq, ← Real.exp_nat_mul, ← Real.exp_add]; ring_nf
      calc d (m + n) = K * Real.exp (-(((S 0).L : ℝ) ^ (m + n) * x0)) := rfl
        _ ≤ K * Real.exp (-(((S 0).L : ℝ) ^ m * x0 + 2 * μ * n)) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) hK0
        _ = K * Real.exp (-(((S 0).L : ℝ) ^ m * x0)) * q ^ n := by rw [mul_assoc K, e]
    have hs2 : Summable (fun n => d (m + n)) := hsum.comp_injective (add_right_injective m)
    have h2 : ∑' n, d (m + n) ≤ K * Real.exp (-(((S 0).L : ℝ) ^ m * x0)) / (1 - q) := by
      calc ∑' n, d (m + n) ≤ ∑' n, K * Real.exp (-(((S 0).L : ℝ) ^ m * x0)) * q ^ n :=
            Summable.tsum_le_tsum hle hs2 ((summable_geometric_of_lt_one hq0 hq1).mul_left _)
        _ = K * Real.exp (-(((S 0).L : ℝ) ^ m * x0)) / (1 - q) := by
            rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1]; ring
    rw [← dist_eq_norm, dist_comm]
    calc dist (b m) βinf ≤ ∑' n, d (m + n) := h1
      _ ≤ K * Real.exp (-(((S 0).L : ℝ) ^ m * x0)) / (1 - q) := h2
      _ = Cs₀ / (1 - q) * M ^ 6 * C9 * Real.exp (-(((S 0).L : ℝ) ^ m * x0)) := by rw [hKd]; ring
  refine ⟨βinf, hlim, fun m => ?_, fun hre => ?_⟩
  · -- `eq:infinite-volume-coefficient`
    have h := htail m
    rw [hMm m, hspm m, ← hMd, ← had, ← hC9d, neg_mul, ← hδ₄, hxm m]
    have : 0 ≤ Cs₀ / (1 - q) * M ^ 6 * C9 * Real.exp (-(((S 0).L : ℝ) ^ m * x0)) := (norm_nonneg _).trans h
    calc ‖βinf - b m‖ ≤ Cs₀ / (1 - q) * M ^ 6 * C9 * Real.exp (-(((S 0).L : ℝ) ^ m * x0)) := h
      _ ≤ 2 * (Cs₀ / (1 - q)) * M ^ 6 * C9 * Real.exp (-(((S 0).L : ℝ) ^ m * x0)) := by linarith
  · -- the limit of real moments is real, and a coefficient with the reference length `½ℓ_m`
    have him : βinf.im = 0 := by
      have h1 : Tendsto (fun m => (b m).im) atTop (𝓝 βinf.im) := (Complex.continuous_im.tendsto βinf).comp hlim
      have h2 : (fun m => (b m).im) = fun _ => (0 : ℝ) := funext hre
      rw [h2] at h1
      exact tendsto_nhds_unique h1 tendsto_const_nhds
    refine ⟨him, fun m => ?_⟩
    unfold IsRefCoefficient
    refine ⟨?_, fun P' hexp' => ?_⟩
    · have : 0 < ellT (S m).L (S m).mT := by unfold ellT; have := (S m).Lpos; positivity
      linarith
    obtain ⟨P₁, -, huniq, -⟩ := hPP (S m) (Q m) (hSL m) (hSame m) (hϱ m) (hM m) (hβd m) hj1 (hj m) (c m) hα₀ hα₁ hE₀
      hκ₁ (F m)
    have hPe : P' = P m := (huniq P' hexp').trans (huniq (P m) (hexp m)).symm
    have hβr : ((βinf.re : ℝ) : ℂ) = βinf := Complex.ext (by simp) (by simp [him])
    rw [hPe, hβr, hMm m, hspm m, ← hMd, ← had, ← hC9d, neg_mul, ← hδ₄]
    have h := htail m
    have hC0 : 0 ≤ Cs₀ / (1 - q) * M ^ 6 * C9 :=
      nonneg_of_mul_nonneg_left ((norm_nonneg _).trans h) (Real.exp_pos _)
    have hx : δ₄ * (ellT (S m).L (S m).mT / 2 / (4 * a)) ≤ ((S 0).L : ℝ) ^ m * x0 := by
      rw [← hxm m]
      have h0 : 0 ≤ δ₄ * (ellT (S m).L (S m).mT / (4 * a)) := by
        rw [hxm m]; exact mul_nonneg (by positivity) (by linarith)
      have e : δ₄ * (ellT (S m).L (S m).mT / 2 / (4 * a)) = δ₄ * (ellT (S m).L (S m).mT / (4 * a)) / 2 := by ring
      rw [e]; linarith
    calc ‖βinf - polBeta (S m) (Q m) (hj m) (P m)‖ ≤
          Cs₀ / (1 - q) * M ^ 6 * C9 * Real.exp (-(((S 0).L : ℝ) ^ m * x0)) := h
      _ ≤ Cs₀ / (1 - q) * M ^ 6 * C9 * Real.exp (-(δ₄ * (ellT (S m).L (S m).mT / 2 / (4 * a)))) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg hx)) hC0

/-- **`cor:infinite-volume-coefficient`**, with `lem:polarisation-covering` and `prop:polarisation` at the same
constants (see the module documentation). -/
theorem infinite_volume_coefficient (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good)
    (hsimple : SimpleLie hG) :
    ∃ a₆ C₂₀ δ Ct Cs : ℝ, 0 < a₆ ∧ 0 < C₂₀ ∧ 0 < δ ∧ 0 < Ct ∧ 1 ≤ Cs ∧
    PolarisationProperty G hG R₀ P₀ a₆ C₂₀ δ Ct ∧ CoveringProperty G hG R₀ P₀ a₆ C₂₀ δ Ct Cs ∧
    InfiniteVolumeProperty G hG R₀ P₀ a₆ C₂₀ δ Ct Cs := by
  obtain ⟨a₆, C₂₀, δ, Ct, Cs₀, ha₆, hC₂₀, hδ, hCt, hCs₀, hPP, hCov⟩ :=
    polarisation_covering_property G hG hGc hconn R₀ P₀ hP₀ hsimple
  have hq0 := (Real.exp_pos (-(2 * min δ 1))).le
  have hq1 : Real.exp (-(2 * min δ 1)) < 1 := Real.exp_lt_one_iff.2 (by linarith only [lt_min hδ one_pos])
  have hCs : Cs₀ ≤ Cs₀ / (1 - Real.exp (-(2 * min δ 1))) :=
    le_div_self (by linarith only [hCs₀]) (by linarith only [hq1]) (by linarith only [hq0])
  exact ⟨a₆, C₂₀, δ, Ct, _, ha₆, hC₂₀, hδ, hCt, hCs₀.trans hCs, hPP,
    CoveringProperty.mono (by linarith only [hCs₀]) hCs hCov, infinite_volume_coefficient_of hδ hPP hCov⟩

end Cover
end CoreLean

end
