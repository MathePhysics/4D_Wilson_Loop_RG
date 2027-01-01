module

public import CoreLean.LR5
public import CoreLean.WilsonLoop.Core.CurvatureIncrementLocal
public import CoreLean.WilsonLoop.Core.MovedFamilies
import CoreLean.CubeBall
import CoreLean.CurrentRemainder
import CoreLean.LR3
import CoreLean.NearDataPoint
import CoreLean.RetainedVariationalSupportedGeometry
import CoreLean.SS3
import CoreLean.SS4f
import CoreLean.WilsonLoop.Core.MovedFamilyInterface
import CoreLean.WilsonLoop.GaugeGroup.Connected
import CoreLean.WilsonLoop.Lattice.DifferenceBound
import CoreLean.XPlus

/-!
# The nonlinear curvature increment of a moved base

For a base `V` and a form `B`, the curvature of the moved base `e^{ia₀B}V` differs from that of
`V` by the linear term `D_V B` and the nonlinear increment
`Θ = F(e^{ia₀B}V) - F(V) - D_V B` (`curvIncrement`). In the proof of Supplement
`lem:moved-families` the forms `(Θ, 0, -D*_U Θ)` enter the second entry of the moved pairs; their
five numbers are of the order of `√N ρ` for the fields `B` of size `ρ`.

## Main statements

* `sq_mul_norm_curvIncrement_sub_commutatorForm_le`: the remainder `Θ' = Θ - i[B, B]` of
  `eq:curvature-product` at a plaquette of the domain is at most `√N(a₀/a_j)ρ a_j⁻²`.
* `sq_mul_sup2On_curvIncrement_le`, `sq_mul_holder2On_curvIncrement_le`,
  `cube_mul_norm_Ds2_curvIncrement_le`: the three numbers of `(Θ, 0, -D*_UΘ)`.
* `curvatureIncrement_bound`: the five numbers of `(Θ, 0, -D*_U Θ)` are at most `2⁹√N ρ`.

## Implementation notes

`eq:curvature-product` asks `|a|m₀ ≤ 1/48` of the field `B` of size `m₀ = ρ/a_j`; with
`a = a₀ ≤ a_j` this is `48ρ ≤ 1`. The Hölder quotients and the backward differences over the
distance `a₀` lose the factor `a_j/a₀`, which the factor `a₀/a_j` of the remainder `Θ'` absorbs.

## References

Supplement `lem:moved-families` (the five numbers of `(Θ, 0, -D*_UΘ)`).
Core `eq:curvature-product`, `def:local-divergence-form`, `def:pair-space`.
-/

@[expose] public section

noncomputable section

open Set
open scoped Matrix.Norms.L2Operator

namespace CoreLean

variable {N : ℕ} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ

/-! ### The five numbers of `(Θ, 0, -D*_U Θ)` -/

namespace WilsonLoop

open Lattices SeqDom SequenceAverages SequenceOperators RetainedSmallField RetainedVariational
  PairConcrete LatticePaths

variable [NeZero N] {S : SeqDom} {hG : G.LieInput} {Q : PairSetting hG S} {j : ℕ}
  {Y : Set (Tor (ellT S.L S.mT))} {α₀ α₁ γ₀ : ℝ} {q : RetainedSmallField.PairOn (N := N) S Y}
  {U : SupportedConfig S (fineSet S Y) N} {A' : XBonds S Y → Matrix (Fin N) (Fin N) ℂ}
  {B : Form1 N (SequenceAverages.N0 S)} {ρ : ℝ}

/-- The scalar estimate of the remainder of `eq:curvature-product` for `m₀ = ρ/s`,
`m₁ = 2ρ/s²` and `ω = c(b/s)²`, in the unit `s ≥ b`. -/
private theorem sq_mul_curvature_remainder_le {s b ρ r c : ℝ} (hs : 0 < s) (hb : 0 < b)
    (hbs : b ≤ s) (hρ0 : 0 ≤ ρ) (hρ : 48 * ρ ≤ 1) (hr : 0 ≤ r) (hc : c ≤ 1 / 512) :
    s ^ 2 * (r * b * (6 * (ρ / s) * (2 * ρ / s ^ 2) + b * (2 * ρ / s ^ 2) ^ 2 +
      44 * (ρ / s) ^ 3 + 24 * (ρ / s) * (b⁻¹ ^ 2 * (c * (b / s) ^ 2)))) ≤ r * (b / s) * ρ := by
  have e : s ^ 2 * (r * b * (6 * (ρ / s) * (2 * ρ / s ^ 2) + b * (2 * ρ / s ^ 2) ^ 2 +
      44 * (ρ / s) ^ 3 + 24 * (ρ / s) * (b⁻¹ ^ 2 * (c * (b / s) ^ 2)))) =
      r * (b / s) * ρ * (12 * ρ + 4 * (b / s) * ρ + 44 * ρ ^ 2 + 24 * c) := by
    field_simp
    ring
  have ht0 : 0 ≤ b / s := by positivity
  have ht : b / s ≤ 1 := (div_le_one hs).2 hbs
  have hle : 12 * ρ + 4 * (b / s) * ρ + 44 * ρ ^ 2 + 24 * c ≤ 1 := by nlinarith
  rw [e]
  calc r * (b / s) * ρ * (12 * ρ + 4 * (b / s) * ρ + 44 * ρ ^ 2 + 24 * c)
      ≤ r * (b / s) * ρ * 1 := mul_le_mul_of_nonneg_left hle (by positivity)
    _ = r * (b / s) * ρ := mul_one _

/-- **The remainder of `eq:curvature-product`** at a plaquette of `Y`:
`a_j²‖Θ_{μν}(x) - i[B_μ(x), B_ν(x)]‖ ≤ √N (a₀/a_j) ρ` for the base `V = e^{ia₀A'}U` of a pair
with the conditions (i)–(iii) and a form `B` of the two numbers `ρ ≤ 1/48` (Supplement
`lem:moved-families`, the bound of `Θ'`). -/
theorem sq_mul_norm_curvIncrement_sub_commutatorForm_le (hComplex : G.carrier ≤ G.complexified)
    (hq : PairConditions Q j Y α₀ α₁ γ₀ q U A') (hsm : Real.sqrt N * α₀ ≤ 1 / 512)
    (hα₁ : 512 * α₁ ≤ 1) (hρ : 48 * ρ ≤ 1)
    (hBm : ∀ μ, ∀ x ∈ bondsOf (fineSet S Y) μ, B μ x ∈ G.lieC)
    (hB1 : sp S.L S.k j * sup1On S Y B ≤ ρ)
    (hB2 : sp S.L S.k j ^ 2 * supGradOn S Y (supportedConfigValue S (fineSet S Y) U) B ≤ ρ)
    {μ ν : Fin 4} {x : Site (SequenceAverages.N0 S)} (hμν : μ ≠ ν)
    (hx : PlaqIn (fineSet S Y) μ ν x) :
    sp S.L S.k j ^ 2 *
        ‖curvIncrement (aC S) hG (pairConfig S q) B μ ν x - commutatorForm B μ ν x‖ ≤
      Real.sqrt N * (a0 S / sp S.L S.k j) * ρ := by
  set s := sp S.L S.k j with hs_def
  set Uc := supportedConfigValue S (fineSet S Y) U
  set z := formValue S Y A'
  have ha := a0_pos S
  have hs : 0 < s := Lattices.sp_pos S.Lpos j
  have has : a0 S ≤ s := WalkFamilies.a0_le_sp j
  have hnorm : ‖aC S‖ = a0 S := by rw [Complex.norm_real, Real.norm_of_nonneg ha.le]
  have haC : aC S ≠ 0 := by rw [← norm_ne_zero_iff, hnorm]; exact ha.ne'
  have hρ0 : 0 ≤ ρ := (mul_nonneg hs.le (supOn_nonneg fun _ => norm_nonneg _)).trans hB1
  -- the four bonds of the plaquette
  obtain ⟨b₁, b₂, b₃, b₄⟩ := bondsOf_of_plaqIn hx
  -- the bounds of `B` and of the transports of `V = e^{ia₀A'}U`
  have pB : ∀ κ y, y ∈ bondsOf (fineSet S Y) κ → ‖B κ y‖ ≤ ρ / s := fun _ _ hy =>
    norm_le_div_of_sp_mul_sup1On_le hB1 hy
  have hrep : ∀ κ y, y ∈ bondsOf (fineSet S Y) κ →
      pairConfig S q κ y = expU ((Complex.I * aC S) • z κ y) * Uc κ y := fun κ y hy => by
    have hb : (κ, y) ∈ supportBondSet S (fineSet S Y) := hy
    change supportedConfigValue S (fineSet S Y) q.1 κ y = _
    rw [configValue_on S q.1 hb, show Uc κ y = U ⟨(κ, y), hb⟩ from configValue_on S U hb,
      show z κ y = A' ⟨(κ, y), hb⟩ from formValue_on S A' hb]
    exact hq.rep _
  have sz : ∀ κ y, y ∈ bondsOf (fineSet S Y) κ → a0 S * ‖z κ y‖ ≤ 1 / 32 := fun κ y hy => by
    have h1 := mul_le_mul has (norm_le_sup1On S z hy) (norm_nonneg _) hs.le
    linarith only [h1, hq.form_sup, hα₁]
  have hAd : ∀ κ y, y ∈ bondsOf (fineSet S Y) κ → ∀ W : Mat,
      ‖Ad (pairConfig S q κ y) W‖ ≤ 2 * ‖W‖ := fun κ y hy W => by
    rw [hrep κ y hy]
    exact Ad_moved_le ha (sz κ y hy) (supportedConfigValue_isGField S G _ U hq.real_mem κ y) W
  have hgrad := grad_moved_le S hG hq B hB1 hB2 hα₁
  have hD : ∀ κ la, PlaqIn (fineSet S Y) κ la x →
      ‖Dfw (aC S) (pairConfig S q) κ (B la) x‖ ≤ 2 * ρ / s ^ 2 := fun κ la h => by
    rw [le_div_iff₀' (by positivity)]
    exact hgrad κ la x h
  -- the plaquette of the base, in the operator norm
  have hP := hq.plaq_bound μ ν x hμν hx
  have hα₀ : 0 ≤ α₀ := by
    by_contra h
    have := mul_neg_of_neg_of_pos (not_le.1 h) (by positivity : 0 < (a0 S / s) ^ 2)
    linarith [(hs_nonneg _).trans hP]
  have hω : ‖((plaq (pairConfig S q) μ ν x : GLN) : Mat) - 1‖ ≤
      Real.sqrt N * α₀ * (a0 S / s) ^ 2 := by
    refine (opNorm_le_sqrt_mul_hs _).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hP (Real.sqrt_nonneg _)
  have ht1 : a0 S / s ≤ 1 := (div_le_one hs).2 has
  have hω1 : Real.sqrt N * α₀ * (a0 S / s) ^ 2 ≤ 1 / 48 := by
    have h1 := mul_le_mul_of_nonneg_left (pow_le_one₀ (by positivity) ht1 : (a0 S / s) ^ 2 ≤ 1)
      (mul_nonneg (Real.sqrt_nonneg (N : ℝ)) hα₀)
    linarith
  have hηm : ‖aC S‖ * (ρ / s) ≤ 1 / 48 := by
    rw [hnorm, ← mul_div_assoc, mul_div_right_comm]
    nlinarith [mul_le_mul_of_nonneg_right ht1 hρ0]
  have hVc := pairConfig_complexified S hG hComplex hq
  have key := norm_curvIncrement_sub_commutatorForm_le hG haC (hVc _ _) (hVc _ _) (hVc _ _)
    (hVc _ _) (hBm _ _ b₁) (hBm _ _ b₂) (hBm _ _ b₃) (hBm _ _ b₄) (pB _ _ b₁) (pB _ _ b₄)
    ((hAd _ _ b₁ _).trans (by gcongr; exact pB _ _ b₂))
    ((hAd _ _ b₄ _).trans (by rw [norm_neg]; gcongr; exact pB _ _ b₃))
    (hD μ ν hx) (hD ν μ (plaqIn_swap hx)) hω hω1 hηm
  rw [hnorm] at key
  exact (mul_le_mul_of_nonneg_left key (sq_nonneg s)).trans
    (sq_mul_curvature_remainder_le hs ha has hρ0 hρ (Real.sqrt_nonneg _) hsm)

/-- **The supremum of `Θ`** at a plaquette of `Y`: `a_j²‖Θ_{μν}(x)‖ ≤ 2ρ² + √Nρ`. -/
theorem sq_mul_norm_curvIncrement_le (hComplex : G.carrier ≤ G.complexified)
    (hq : PairConditions Q j Y α₀ α₁ γ₀ q U A') (hsm : Real.sqrt N * α₀ ≤ 1 / 512)
    (hα₁ : 512 * α₁ ≤ 1) (hρ : 48 * ρ ≤ 1)
    (hBm : ∀ μ, ∀ x ∈ bondsOf (fineSet S Y) μ, B μ x ∈ G.lieC)
    (hB1 : sp S.L S.k j * sup1On S Y B ≤ ρ)
    (hB2 : sp S.L S.k j ^ 2 * supGradOn S Y (supportedConfigValue S (fineSet S Y) U) B ≤ ρ)
    {μ ν : Fin 4} {x : Site (SequenceAverages.N0 S)} (hμν : μ ≠ ν)
    (hx : PlaqIn (fineSet S Y) μ ν x) :
    sp S.L S.k j ^ 2 * ‖curvIncrement (aC S) hG (pairConfig S q) B μ ν x‖ ≤
      2 * ρ ^ 2 + Real.sqrt N * ρ := by
  set s := sp S.L S.k j
  have hs : 0 < s := Lattices.sp_pos S.Lpos j
  have hρ0 : 0 ≤ ρ := (mul_nonneg hs.le (supOn_nonneg fun _ => norm_nonneg _)).trans hB1
  have ht1 : a0 S / s ≤ 1 := (div_le_one hs).2 (WalkFamilies.a0_le_sp j)
  have pB : ∀ κ y, y ∈ bondsOf (fineSet S Y) κ → s * ‖B κ y‖ ≤ ρ := fun _ _ hy =>
    (le_div_iff₀' hs).1 (norm_le_div_of_sp_mul_sup1On_le hB1 hy)
  have hC : s ^ 2 * ‖commutatorForm B μ ν x‖ ≤ 2 * ρ ^ 2 := by
    have h1 := pB _ _ (bondsOf_of_plaqIn hx).1
    have h2 := pB _ _ (bondsOf_of_plaqIn hx).2.2.2
    calc s ^ 2 * ‖commutatorForm B μ ν x‖ ≤ s ^ 2 * (2 * (‖B μ x‖ * ‖B ν x‖)) := by
          gcongr; exact norm_commutatorForm_le B μ ν x
      _ = 2 * ((s * ‖B μ x‖) * (s * ‖B ν x‖)) := by ring
      _ ≤ 2 * (ρ * ρ) := by gcongr
      _ = 2 * ρ ^ 2 := by ring
  have hR := sq_mul_norm_curvIncrement_sub_commutatorForm_le hComplex hq hsm hα₁ hρ hBm hB1 hB2
    hμν hx
  have hR' : Real.sqrt N * (a0 S / s) * ρ ≤ Real.sqrt N * ρ := by
    have := mul_le_mul_of_nonneg_left ht1 (Real.sqrt_nonneg N)
    nlinarith
  calc s ^ 2 * ‖curvIncrement (aC S) hG (pairConfig S q) B μ ν x‖
      ≤ s ^ 2 * ‖commutatorForm B μ ν x‖ +
          s ^ 2 * ‖curvIncrement (aC S) hG (pairConfig S q) B μ ν x - commutatorForm B μ ν x‖ := by
        rw [← mul_add]; gcongr; exact norm_le_insert' _ _
    _ ≤ 2 * ρ ^ 2 + Real.sqrt N * ρ := add_le_add hC (hR.trans hR')

/-- **The supremum of `Θ`** over the plaquettes of `Y`: `a_j²‖Θ‖_∞ ≤ 2ρ² + √Nρ`. -/
theorem sq_mul_sup2On_curvIncrement_le (hComplex : G.carrier ≤ G.complexified)
    (hq : PairConditions Q j Y α₀ α₁ γ₀ q U A') (hsm : Real.sqrt N * α₀ ≤ 1 / 512)
    (hα₁ : 512 * α₁ ≤ 1) (hρ : 48 * ρ ≤ 1)
    (hBm : ∀ μ, ∀ x ∈ bondsOf (fineSet S Y) μ, B μ x ∈ G.lieC)
    (hB1 : sp S.L S.k j * sup1On S Y B ≤ ρ)
    (hB2 : sp S.L S.k j ^ 2 * supGradOn S Y (supportedConfigValue S (fineSet S Y) U) B ≤ ρ) :
    sp S.L S.k j ^ 2 * sup2On S Y (curvIncrement (aC S) hG (pairConfig S q) B) ≤
      2 * ρ ^ 2 + Real.sqrt N * ρ := by
  have hs : 0 < sp S.L S.k j := Lattices.sp_pos S.Lpos j
  have hρ0 : 0 ≤ ρ := (mul_nonneg hs.le (supOn_nonneg fun _ => norm_nonneg _)).trans hB1
  rw [← le_div_iff₀' (by positivity)]
  exact (supOn_le_iff (by positivity)).2 fun q hq' => (le_div_iff₀' (by positivity)).2
    (sq_mul_norm_curvIncrement_le hComplex hq hsm hα₁ hρ hBm hB1 hB2 hq'.1 hq'.2)

/-- **The Hölder number of `Θ`**: `a_j²‖Θ‖^{(j)}_{β,Y} ≤ 4ρ² + 2√Nρ`. The commutator gives
`4ρ²`; a Hölder quotient of the remainder `Θ'` over a distance of at least `a₀` is at most
`2(a_j/a₀)` times its supremum `√N(a₀/a_j)ρ a_j⁻²`. -/
theorem sq_mul_holder2On_curvIncrement_le (hComplex : G.carrier ≤ G.complexified)
    (hjk : j ≤ S.k) (hq : PairConditions Q j Y α₀ α₁ γ₀ q U A')
    (hsm : Real.sqrt N * α₀ ≤ 1 / 512) (hα₁ : 512 * α₁ ≤ 1) (hρ : 48 * ρ ≤ 1)
    (hBm : ∀ μ, ∀ x ∈ bondsOf (fineSet S Y) μ, B μ x ∈ G.lieC)
    (hB1 : sp S.L S.k j * sup1On S Y B ≤ ρ)
    (hB2 : sp S.L S.k j ^ 2 * supGradOn S Y (supportedConfigValue S (fineSet S Y) U) B ≤ ρ)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    sp S.L S.k j ^ 2 * holder2On S Y j (supportedConfigValue S (fineSet S Y) U) β
        (curvIncrement (aC S) hG (pairConfig S q) B) ≤ 4 * ρ ^ 2 + 2 * Real.sqrt N * ρ := by
  set s := sp S.L S.k j with hs_def
  set Uc := supportedConfigValue S (fineSet S Y) U
  set Θ := curvIncrement (aC S) hG (pairConfig S q) B
  have ha := a0_pos S
  have hs : 0 < s := Lattices.sp_pos S.Lpos j
  have hLs : a0 S * (S.L : ℝ) ^ j = s := by simp only [hs_def, sp, a0]; ring
  have hρ0 : 0 ≤ ρ := (mul_nonneg hs.le (supOn_nonneg fun _ => norm_nonneg _)).trans hB1
  have hUG := supportedConfigValue_isGField S G _ U hq.real_mem
  -- the remainder `Θ' = Θ - i[B, B]` at the plaquettes of `Y`
  have hT : ∀ μ ν x, μ ≠ ν → PlaqIn (fineSet S Y) μ ν x →
      ‖(Θ - commutatorForm B) μ ν x‖ ≤ Real.sqrt N * (a0 S / s) * ρ / s ^ 2 :=
    fun μ ν x hμν hx =>
    (le_div_iff₀' (by positivity)).2
      (sq_mul_norm_curvIncrement_sub_commutatorForm_le hComplex hq hsm hα₁ hρ hBm hB1 hB2 hμν hx)
  have hH : holder2On S Y j Uc β (Θ - commutatorForm B) ≤
      (S.L : ℝ) ^ j * (0 + 2 * (Real.sqrt N * (a0 S / s) * ρ / s ^ 2)) := by
    refine holderNormOn_le_of_norm_sub_le hβ0 hβ1 (by positivity) le_rfl
      fun i x x' γ hP _ hd _ => ?_
    obtain ⟨μ, ν⟩ := i
    obtain ⟨hμν, hbox⟩ := hP
    have hn := fourD1_lt S hjk hd
    have hx := plaqIn_of_pairBox (p := x) (by rw [Transports.d1_self, zero_add]) hn hbox
    have hx' := plaqIn_of_pairBox (p := x') (by rw [Transports.d1_self, add_zero]) hn hbox
    change ‖Ad (Uc.hol γ) ((Θ - commutatorForm B) μ ν x') - (Θ - commutatorForm B) μ ν x‖ ≤ _
    refine (norm_sub_le _ _).trans ?_
    rw [GaugeGroup.opNorm_Ad (hUG.hol_mem γ), mul_zero, zero_add, two_mul]
    exact add_le_add (hT μ ν x' hμν hx') (hT μ ν x hμν hx)
  have hsplit : Θ = commutatorForm B + (Θ - commutatorForm B) := (add_sub_cancel _ _).symm
  rw [hsplit]
  calc s ^ 2 * holder2On S Y j Uc β (commutatorForm B + (Θ - commutatorForm B))
      ≤ s ^ 2 * holder2On S Y j Uc β (commutatorForm B) +
          s ^ 2 * holder2On S Y j Uc β (Θ - commutatorForm B) := by
        rw [← mul_add]; gcongr; exact holder2On_add_le Y j Uc β _ _
    _ ≤ 4 * ρ ^ 2 + s ^ 2 * ((S.L : ℝ) ^ j * (0 + 2 * (Real.sqrt N * (a0 S / s) * ρ / s ^ 2))) :=
        add_le_add (sq_mul_holder2On_commutatorForm_le hUG hjk hB1 hB2 hβ0 hβ1)
          (mul_le_mul_of_nonneg_left hH (sq_nonneg s))
    _ = 4 * ρ ^ 2 + 2 * Real.sqrt N * ρ * (a0 S * (S.L : ℝ) ^ j / s) := by field_simp; ring
    _ = 4 * ρ ^ 2 + 2 * Real.sqrt N * ρ := by rw [hLs, div_self hs.ne', mul_one]

/-- **The divergence of `Θ`** at an interior bond of `Y`: `a_j³‖(D*_U Θ)_μ(x)‖ ≤ 18ρ² + 6√Nρ`.
Each of the three backward differences is at most `6ρ²a_j⁻³` for the commutator (the rule of
Leibniz, `norm_dbw_comm_le`) and `2a₀⁻¹` times the supremum `√N(a₀/a_j)ρ a_j⁻²` of `Θ'`. -/
theorem cube_mul_norm_Ds2_curvIncrement_le (hComplex : G.carrier ≤ G.complexified)
    (hq : PairConditions Q j Y α₀ α₁ γ₀ q U A') (hsm : Real.sqrt N * α₀ ≤ 1 / 512)
    (hα₁ : 512 * α₁ ≤ 1) (hρ : 48 * ρ ≤ 1)
    (hBm : ∀ μ, ∀ x ∈ bondsOf (fineSet S Y) μ, B μ x ∈ G.lieC)
    (hB1 : sp S.L S.k j * sup1On S Y B ≤ ρ)
    (hB2 : sp S.L S.k j ^ 2 * supGradOn S Y (supportedConfigValue S (fineSet S Y) U) B ≤ ρ)
    {μ : Fin 4} {x : Site (SequenceAverages.N0 S)} (hI : IsInteriorBond S (fineSet S Y) μ x) :
    sp S.L S.k j ^ 3 * ‖Ds2 (aC S) (supportedConfigValue S (fineSet S Y) U)
        (curvIncrement (aC S) hG (pairConfig S q) B) μ x‖ ≤ 18 * ρ ^ 2 + 6 * Real.sqrt N * ρ := by
  set s := sp S.L S.k j
  set Uc := supportedConfigValue S (fineSet S Y) U
  set Θ := curvIncrement (aC S) hG (pairConfig S q) B
  have ha := a0_pos S
  have hs : 0 < s := Lattices.sp_pos S.Lpos j
  have hnorm : ‖aC S‖ = a0 S := by rw [Complex.norm_real, Real.norm_of_nonneg ha.le]
  have haC : aC S ≠ 0 := by rw [← norm_ne_zero_iff, hnorm]; exact ha.ne'
  have hρ0 : 0 ≤ ρ := (mul_nonneg hs.le (supOn_nonneg fun _ => norm_nonneg _)).trans hB1
  have hUG := supportedConfigValue_isGField S G _ U hq.real_mem
  have pB : ∀ κ y, y ∈ bondsOf (fineSet S Y) κ → ‖B κ y‖ ≤ ρ / s := fun _ _ hy =>
    norm_le_div_of_sp_mul_sup1On_le hB1 hy
  -- a backward difference of `B` is a component of `∇_U B` at a plaquette of `Y`
  have dB : ∀ κ la y, PlaqIn (fineSet S Y) κ la (y - unit _ κ) →
      ‖Dbw (aC S) Uc κ (B la) y‖ ≤ ρ / s ^ 2 := fun κ la y hy => by
    rw [Dbw_eq_neg_Ad_Dfw, norm_neg, GaugeGroup.opNorm_Ad (hUG.val_mem _),
      le_div_iff₀' (by positivity)]
    refine (mul_le_mul_of_nonneg_left ?_ (sq_nonneg s)).trans hB2
    exact le_supOn (P := fun q : Fin 4 × Fin 4 × Site (SequenceAverages.N0 S) =>
      PlaqIn (fineSet S Y) q.1 q.2.1 q.2.2)
      (f := fun q => ‖Transports.gradU (aC S) Uc B (q.1, q.2.1) q.2.2‖) (a := (κ, la, _)) hy
  refine (mul_le_mul_of_nonneg_left (norm_Ds2_le_three_mul
    (c := (6 * ρ ^ 2 + 2 * Real.sqrt N * ρ) / s ^ 3) fun ν hν => ?_) (pow_pos hs 3).le).trans_eq
    (by field_simp; ring)
  -- the plaquettes `p_{νμ}(x)`, `p_{νμ}(x - e_ν)` of the star of `(μ, x)`
  have hx := (hI.2 ν hν).1
  have hx' := (hI.2 ν hν).2
  have hy : x - unit _ ν + unit _ ν = x := sub_add_cancel _ _
  -- the commutator: the rule of Leibniz
  have hC : ‖Dbw (aC S) Uc ν (commutatorForm B ν μ) x‖ ≤ 6 * ρ ^ 2 / s ^ 3 := by
    have e : Dbw (aC S) Uc ν (commutatorForm B ν μ) x =
        Complex.I • Dbw (aC S) Uc ν (fun y => B ν y * B μ y - B μ y * B ν y) x := by
      simp only [Dbw, commutatorForm_apply, Ad_smul, ← smul_sub]
      rw [smul_comm]
    have hνν : PlaqIn (fineSet S Y) ν ν (x - unit _ ν) :=
      ⟨hx'.1, by rw [hy]; exact hx.1, by rw [hy]; exact hx.1,
        by rw [hy]; exact hx.2.2.1⟩
    rw [e, norm_smul, Complex.norm_I, one_mul]
    refine (norm_dbw_comm_le (aC S) haC Uc ν x (B ν) (B μ) (m₀ := ρ / s)
      (m₁ := ρ / (2 * s ^ 2)) (pB _ _ (bondsOf_of_plaqIn hx).2.2.2) ?_ ?_ ?_).trans_eq
      (by field_simp; ring)
    · rw [GaugeGroup.opNorm_Ad (hUG.val_mem _)]
      exact (pB _ _ (bondsOf_of_plaqIn hx').1).trans (by linarith [div_nonneg hρ0 hs.le])
    · exact (dB ν ν x hνν).trans_eq (by field_simp)
    · exact (dB ν μ x (plaqIn_swap hx')).trans_eq (by field_simp)
  -- the remainder `Θ'`
  have hR : ∀ y, PlaqIn (fineSet S Y) μ ν y →
      ‖(Θ - commutatorForm B) ν μ y‖ ≤ Real.sqrt N * (a0 S / s) * ρ / s ^ 2 := fun y h =>
    (le_div_iff₀' (by positivity)).2 (sq_mul_norm_curvIncrement_sub_commutatorForm_le hComplex hq
      hsm hα₁ hρ hBm hB1 hB2 hν (plaqIn_swap h))
  have hΘ' : ‖Dbw (aC S) Uc ν ((Θ - commutatorForm B) ν μ) x‖ ≤
      2 * Real.sqrt N * ρ / s ^ 3 := by
    have h := hUG.norm_mul_norm_Dbw_le haC ν ((Θ - commutatorForm B) ν μ) x
    rw [hnorm] at h
    rw [← mul_le_mul_iff_of_pos_left ha]
    refine h.trans ((add_le_add (hR _ hx') (hR _ hx)).trans_eq ?_)
    field_simp
    ring
  have e : Dbw (aC S) Uc ν (Θ ν μ) x = Dbw (aC S) Uc ν (commutatorForm B ν μ) x +
      Dbw (aC S) Uc ν ((Θ - commutatorForm B) ν μ) x := by
    rw [← sub_eq_iff_eq_add', ← Dbw_fun_sub]; rfl
  rw [e]
  refine (norm_add_le _ _).trans ((add_le_add hC hΘ').trans_eq ?_)
  ring

/-- **The five numbers of the nonlinear curvature increment** `Θ = F(e^{ia₀B}V) - F(V) - D_V B`
of Supplement `lem:moved-families`: the forms `(Θ, 0, -D*_U Θ)` have the five numbers at most
`2⁹√N ρ`, for every exponent `β`. In place of the Supplement's hypotheses the statement takes
the consequences that the proof uses, which those hypotheses imply: `48ρ ≤ 1` (the bound
`|a|m₀ ≤ 1/48` of Core `eq:curvature-product`, from `ρ ≤ c_mf min(α₀, α₁)`), `512α₁ ≤ 1` (from
`eq:moved-conditions` `2⁹C_raα₁ ≤ 1` with `C_ra ≥ 1`), and `G` compact and connected, as in the
Core (so that `G ⊆ G^c`). -/
theorem curvatureIncrement_bound [CompactSpace G.carrier] [ConnectedSpace G.carrier]
    {S : SeqDom} (hG : G.LieInput) {Q : PairSetting hG S}
    {j : ℕ} (hjk : j ≤ S.k) {Y : Set (Tor (ellT S.L S.mT))} {α₀ α₁ : ℝ}
    {q : RetainedSmallField.PairOn (N := N) S Y} {U : SupportedConfig S (fineSet S Y) N}
    {A' : XBonds S Y → Mat} (hq : PairConditions Q j Y α₀ α₁ 0 q U A')
    (hsm : Real.sqrt N * α₀ ≤ 1 / 512) (hα₁ : 512 * α₁ ≤ 1)
    {β : ℝ} (hβ : β ∈ Ioo (0 : ℝ) 1) {ρ : ℝ} (hρ : 48 * ρ ≤ 1)
    (B : Form1 N (SequenceAverages.N0 S))
    (hBm : ∀ μ, ∀ x ∈ bondsOf (fineSet S Y) μ, B μ x ∈ G.lieC)
    (hB : FieldBounds S Y j (supportedConfigValue S (fineSet S Y) U) β ρ B) :
    DivergenceFormsOn S hG β Y (supportedConfigValue S (fineSet S Y) U) j
      (2 ^ 9 * Real.sqrt N * ρ) 0
      (curv (aC S) hG (expMul (aC S) B (pairConfig S q)) - curv (aC S) hG (pairConfig S q) -
          D1 (aC S) (pairConfig S q) B) 0
      (-Ds2 (aC S) (supportedConfigValue S (fineSet S Y) U)
        (curv (aC S) hG (expMul (aC S) B (pairConfig S q)) - curv (aC S) hG (pairConfig S q) -
          D1 (aC S) (pairConfig S q) B)) := by
  have hComplex : G.carrier ≤ G.complexified := GaugeGroup.carrier_le_complexified G
  have hs := Lattices.sp_pos (k := S.k) S.Lpos j
  have hρ0 : 0 ≤ ρ := (mul_nonneg hs.le (supOn_nonneg fun _ => norm_nonneg _)).trans hB.sup
  have hN : 1 ≤ Real.sqrt N := by
    rw [Real.one_le_sqrt]; exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have hρN : ρ ^ 2 ≤ Real.sqrt N * ρ := by nlinarith
  have hVc := pairConfig_complexified S hG hComplex hq
  exact DivergenceFormsOn.of_form2 S (supportedConfigValue_isGField S G _ U hq.real_mem)
    (mul_nonneg (by positivity) hρ0)
    (fun μ ν x _ hx =>
      curvIncrement_mem_lieC hG (hVc _ _) (hVc _ _) (hBm _ _ (bondsOf_of_plaqIn hx).1)
        (hBm _ _ (bondsOf_of_plaqIn hx).2.1) (hBm _ _ (bondsOf_of_plaqIn hx).2.2.1)
        (hBm _ _ (bondsOf_of_plaqIn hx).2.2.2))
    (fun μ ν x _ _ => curvIncrement_antisymm _ hG _ B μ ν x)
    ((sq_mul_sup2On_curvIncrement_le hComplex hq hsm hα₁ hρ hBm hB.sup hB.grad).trans
      (by nlinarith))
    ((sq_mul_holder2On_curvIncrement_le hComplex hjk hq hsm hα₁ hρ hBm hB.sup hB.grad hβ.1.le
      hβ.2.le).trans (by nlinarith))
    fun μ x hI => (cube_mul_norm_Ds2_curvIncrement_le hComplex hq hsm hα₁ hρ hBm hB.sup hB.grad
      hI).trans (by nlinarith)

end WilsonLoop

end CoreLean

