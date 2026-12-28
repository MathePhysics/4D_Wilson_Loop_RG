module

public import CoreLean.LR3
public import CoreLean.SS4a
public import CoreLean.DT2

@[expose] public section

/-! # `cor:direct-terms`: the field `ζ𝓗`

The last three bounds of `eq:direct-field`: "`|ζ(x') − ζ(x)| ≤ c_ζ|x' − x|₁/a_j`,
`|(∂_μζ)(x') − (∂_μζ)(x)| ≤ c_ζ|x' − x|₁/a_j²`, `|(∂_μζ)(x)| ≤ c_ζ/a_j` for the sites `x`, `x'` of `X` and the
directions `μ` for which the differences are formed in `X`", for `ζ` with values in `[0, 1]` (`ZetaBounds`; here
`|x' − x|₁/a_j = d₁(x, x')/L^j` and `(∂_μζ)(x) = (ζ(x + a₀e_μ) − ζ(x))/a₀`, `dZeta`), and their change of the scale in
(ii): "the three bounds of `ζ` in the unit `a_j` hold with `(a_j/a_m)c`, `(a_j/a_m)²c`, and `(a_j/a_m)c`"
(`ZetaBounds.scale`, with `(a_j/a_m)² ≤ a_j/a_m`).

*The field `ζ𝓗`*, `(ζ𝓗)(b) = ζ(b₋)𝓗(b)` (`zetaField`): "By `eq:forward-difference`,
`(D_{U,μ}(ζ𝓗_ν))(x) = ζ(x + a₀e_μ)(D_{U,μ}𝓗_ν)(x) + (∂_μζ)(x)𝓗_ν(x)`" (`gradU_zeta`). "Hence `a_j‖ζ𝓗‖_{∞,X} ≤ h` and
`a_j²‖∇_U(ζ𝓗)‖_{∞,X} ≤ (1 + c_ζ)h`. [...] the four terms on the right contribute at most `h`, `c_ζh`, `c_ζh`, and
`c_ζh` to `a_j²‖∇_U(ζ𝓗)‖^{(j)}_{β_d,X}`, which is therefore at most `(1 + 3c_ζ)h`" (`zeta_field_bounds`): the four
terms of the decomposition of `T(ζ(x' + e)f(x') + g(x')𝓗_ν(x')) − (ζ(x + e)f(x) + g(x)𝓗_ν(x))`, with
`‖T𝓗_ν(x') − 𝓗_ν(x)‖ ≤ |x − x'|₁‖∇_U𝓗‖_{∞,X}` (`path_difference_le`, the path in the box of the pair) and
`(d₁/L^j)^{−β_d}(d₁/L^j) ≤ 1`. With them `ζ𝓗` satisfies the first three bounds of `eq:direct-field` with `(1 + 3c_ζ)h`
(`FieldBounds.zeta`).
* `zetaField`, `dZeta`, `ZetaBounds`, `ZetaBounds.scale`, `gradU_zeta`, `zeta_field_bounds`, `FieldBounds.zeta`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceOperators RetainedGauge RetainedVariational PairConcrete LatticePaths

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable (S : SeqDom)

/-- `ζ𝓗`, with `ζ` at the first end of each bond. -/
def zetaField (ζ : Site (SequenceAverages.N0 S) → ℝ) (H : Form1 N (SequenceAverages.N0 S)) :
    Form1 N (SequenceAverages.N0 S) :=
  fun ν x => ((ζ x : ℝ) : ℂ) • H ν x

/-- `(∂_μζ)(x) = (ζ(x + a₀e_μ) − ζ(x))/a₀`. -/
def dZeta (ζ : Site (SequenceAverages.N0 S) → ℝ) (μ : Fin 4) (x : Site (SequenceAverages.N0 S)) : ℝ :=
  (ζ (x + unit _ μ) - ζ x) / a0 S

/-- **The last three bounds of `eq:direct-field`**, for `ζ` with values in `[0, 1]`. -/
structure ZetaBounds (X : Set (Tor (ellT S.L S.mT))) (j : ℕ) (c : ℝ) (ζ : Site (SequenceAverages.N0 S) → ℝ) :
    Prop where
  range : ∀ x ∈ fineSet S X, 0 ≤ ζ x ∧ ζ x ≤ 1
  lip : ∀ x ∈ fineSet S X, ∀ x' ∈ fineSet S X, |ζ x' - ζ x| ≤ c * ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ j)
  dlip : ∀ μ x x', x ∈ fineSet S X → x + unit _ μ ∈ fineSet S X → x' ∈ fineSet S X → x' + unit _ μ ∈ fineSet S X →
    |dZeta S ζ μ x' - dZeta S ζ μ x| ≤ c * ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ j) / sp S.L S.k j
  dsup : ∀ μ x, x ∈ fineSet S X → x + unit _ μ ∈ fineSet S X → |dZeta S ζ μ x| ≤ c / sp S.L S.k j

variable {S}

/-- **`cor:direct-terms`(ii)**, the function `ζ`: the bounds at scale `m ≥ j` with `c` give those at scale `j` with
`(a_j/a_m)c`. -/
theorem ZetaBounds.scale {X : Set (Tor (ellT S.L S.mT))} {j m : ℕ} (hjm : j ≤ m) {c : ℝ} (hc : 0 ≤ c)
    {ζ : Site (SequenceAverages.N0 S) → ℝ} (h : ZetaBounds S X m c ζ) :
    ZetaBounds S X j (sp S.L S.k j / sp S.L S.k m * c) ζ := by
  have hsj := Lattices.sp_pos (k := S.k) S.Lpos j
  have hsm := Lattices.sp_pos (k := S.k) S.Lpos m
  have hLr : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have hLj : (0 : ℝ) < (S.L : ℝ) ^ j := pow_pos hLr j
  have hLm : (0 : ℝ) < (S.L : ℝ) ^ m := pow_pos hLr m
  have hLjm : (S.L : ℝ) ^ j ≤ (S.L : ℝ) ^ m := pow_le_pow_right₀ (by exact_mod_cast S.Lpos) hjm
  have hrat := sp_ratio S.L S.k j m S.Lpos
  have hsj' : sp S.L S.k j = (S.L : ℝ) ^ j / (S.L : ℝ) ^ m * sp S.L S.k m := by
    rw [← hrat]; field_simp
  refine ⟨h.range, fun x hx x' hx' => ?_, fun μ x x' h1 h2 h3 h4 => ?_, fun μ x h1 h2 => ?_⟩
  · refine (h.lip x hx x' hx').trans (le_of_eq ?_)
    rw [hrat]; field_simp
  · have hd : (0 : ℝ) ≤ Blocks.d1 x x' := Nat.cast_nonneg _
    refine (h.dlip μ x x' h1 h2 h3 h4).trans ?_
    calc c * ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ m) / sp S.L S.k m
        ≤ c * ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ j) / sp S.L S.k m := by gcongr
      _ = sp S.L S.k j / sp S.L S.k m * c * ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ j) / sp S.L S.k j := by
          rw [hsj']; field_simp
  · refine (h.dsup μ x h1 h2).trans (le_of_eq ?_)
    field_simp

variable (S)

omit [NeZero N] in
/-- **Leibniz's rule** `D_{U,μ}(ζ𝓗_ν) = ζ(· + a₀e_μ)D_{U,μ}𝓗_ν + (∂_μζ)𝓗_ν`. -/
theorem gradU_zeta (U : Config N (SequenceAverages.N0 S)) (ζ : Site (SequenceAverages.N0 S) → ℝ)
    (H : Form1 N (SequenceAverages.N0 S)) (μ ν : Fin 4) (x : Site (SequenceAverages.N0 S)) :
    Transports.gradU (aC S) U (zetaField S ζ H) (μ, ν) x =
      ((ζ (x + unit _ μ) : ℝ) : ℂ) • Transports.gradU (aC S) U H (μ, ν) x + ((dZeta S ζ μ x : ℝ) : ℂ) • H ν x := by
  simp only [Transports.gradU, Dfw, zetaField, dZeta, Ad_smul]
  push_cast
  module

variable {S}

/-- **The bounds of `ζ𝓗`**: `a_j‖ζ𝓗‖_{∞,X} ≤ h`, `a_j²‖∇_U(ζ𝓗)‖_{∞,X} ≤ (1 + c_ζ)h`, and
`a_j²‖∇_U(ζ𝓗)‖^{(j)}_{β_d,X} ≤ (1 + 3c_ζ)h`. -/
theorem zeta_field_bounds {X : Set (Tor (ellT S.L S.mT))} {j : ℕ} (hjk : j ≤ S.k)
    {U : Config N (SequenceAverages.N0 S)} (hU : LatticeKappa.IsGField G U) {βd h c : ℝ} (hβ1 : βd ≤ 1) (hc : 0 ≤ c) {H : Form1 N (SequenceAverages.N0 S)} {ζ : Site (SequenceAverages.N0 S) → ℝ}
    (hH : FieldBounds S X j U βd h H) (hζ : ZetaBounds S X j c ζ) :
    sp S.L S.k j * sup1On S X (zetaField S ζ H) ≤ h ∧
      sp S.L S.k j ^ 2 * supGradOn S X U (zetaField S ζ H) ≤ (1 + c) * h ∧
      sp S.L S.k j ^ 2 * holderGradOn S X j U βd (zetaField S ζ H) ≤ (1 + 3 * c) * h := by
  have ha := a0_pos S
  have hs := Lattices.sp_pos (k := S.k) S.Lpos j
  have hLr : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have hLj : (0 : ℝ) < (S.L : ℝ) ^ j := pow_pos hLr j
  have haLj : a0 S * (S.L : ℝ) ^ j = sp S.L S.k j := by simp only [sp, a0]; ring
  have nsm : ∀ (r : ℝ) (M : Mat), ‖((r : ℝ) : ℂ) • M‖ = |r| * ‖M‖ := fun r M => by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
  have hS1 : 0 ≤ sup1On S X H := supOn_nonneg fun _ => norm_nonneg _
  have hSG : 0 ≤ supGradOn S X U H := supOn_nonneg fun _ => norm_nonneg _
  have hh0 : 0 ≤ h := (mul_nonneg hs.le hS1).trans hH.sup
  have hsupH : ∀ ν x, x ∈ bondsOf (fineSet S X) ν → ‖H ν x‖ ≤ sup1On S X H := fun ν x hx =>
    le_supOn (P := fun q : Fin 4 × Site (SequenceAverages.N0 S) => q.2 ∈ bondsOf (fineSet S X) q.1)
      (f := fun q => ‖H q.1 q.2‖) (a := (ν, x)) hx
  have hgradH : ∀ μ ν x, PlaqIn (fineSet S X) μ ν x →
      ‖Transports.gradU (aC S) U H (μ, ν) x‖ ≤ supGradOn S X U H := fun μ ν x hx =>
    le_supOn (P := fun q : Fin 4 × Fin 4 × Site (SequenceAverages.N0 S) => PlaqIn (fineSet S X) q.1 q.2.1 q.2.2)
      (f := fun q => ‖Transports.gradU (aC S) U H (q.1, q.2.1) q.2.2‖) (a := (μ, ν, x)) hx
  have hζ1 : ∀ x ∈ fineSet S X, |ζ x| ≤ 1 := fun x hx => by
    rw [abs_of_nonneg (hζ.range x hx).1]; exact (hζ.range x hx).2
  have hc0 : 0 ≤ c / sp S.L S.k j := div_nonneg hc hs.le
  -- the bounds of `𝓗` divided by the powers of `a_j`
  have hSGh : supGradOn S X U H ≤ h / sp S.L S.k j ^ 2 := by
    rw [le_div_iff₀ (by positivity), mul_comm]; exact hH.grad
  have hHGh : holderGradOn S X j U βd H ≤ h / sp S.L S.k j ^ 2 := by
    rw [le_div_iff₀ (by positivity), mul_comm]; exact hH.holder
  have hS1h : sup1On S X H / sp S.L S.k j ≤ h / sp S.L S.k j ^ 2 := by
    rw [div_le_div_iff₀ hs (by positivity)]
    have e : sup1On S X H * sp S.L S.k j ^ 2 = sp S.L S.k j * (sp S.L S.k j * sup1On S X H) := by ring
    rw [e, mul_comm h]; exact mul_le_mul_of_nonneg_left hH.sup hs.le
  refine ⟨?_, ?_, ?_⟩
  · -- the sup norm
    have hle : sup1On S X (zetaField S ζ H) ≤ sup1On S X H := by
      refine (supOn_le_iff hS1).2 fun q hq => ?_
      show ‖((ζ q.2 : ℝ) : ℂ) • H q.1 q.2‖ ≤ _
      rw [nsm]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hζ1 _ hq.1)).trans (hsupH q.1 q.2 hq)
    exact (mul_le_mul_of_nonneg_left hle hs.le).trans hH.sup
  · -- the gradient
    have hle : supGradOn S X U (zetaField S ζ H) ≤ supGradOn S X U H + c / sp S.L S.k j * sup1On S X H := by
      refine (supOn_le_iff (add_nonneg hSG (mul_nonneg hc0 hS1))).2 fun q hq => ?_
      obtain ⟨μ, ν, x⟩ := q
      obtain ⟨x0, x1, x2, x3⟩ := hq
      show ‖Transports.gradU (aC S) U (zetaField S ζ H) (μ, ν) x‖ ≤ _
      rw [gradU_zeta]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [nsm]
        exact mul_le_of_le_one_left (norm_nonneg _) (hζ1 _ x1) |>.trans (hgradH μ ν x ⟨x0, x1, x2, x3⟩)
      · rw [nsm]
        exact mul_le_mul (hζ.dsup μ x x0 x1) (hsupH ν x ⟨x0, x2⟩) (norm_nonneg _) hc0
    have e : sp S.L S.k j ^ 2 * (supGradOn S X U H + c / sp S.L S.k j * sup1On S X H) =
        sp S.L S.k j ^ 2 * supGradOn S X U H + c * (sp S.L S.k j * sup1On S X H) := by
      field_simp
    have k1 := mul_le_mul_of_nonneg_left hle (sq_nonneg (sp S.L S.k j))
    have k2 := mul_le_mul_of_nonneg_left hH.sup hc
    linarith only [k1, k2, e, hH.grad]
  · -- the Hölder number
    have hB0 : 0 ≤ (1 + 3 * c) * h / sp S.L S.k j ^ 2 := by positivity
    have hle : holderGradOn S X j U βd (zetaField S ζ H) ≤ (1 + 3 * c) * h / sp S.L S.k j ^ 2 := by
      refine (holderNormOn_le_iff hB0).2 fun i x x' γ hbox hne hd hγ => ?_
      obtain ⟨μ, ν⟩ := i
      have hn := fourD1_lt S hjk hd
      have hO := squareOffsets_nonempty μ ν
      have h0 : (0 : Fin 4 → ℤ) ∈ squareOffsets μ ν := by simp [squareOffsets]
      have hoμ : (Pi.single μ 1 : Fin 4 → ℤ) ∈ squareOffsets μ ν := by simp [squareOffsets]
      have hoν : (Pi.single ν 1 : Fin 4 → ℤ) ∈ squareOffsets μ ν := by simp [squareOffsets]
      have hoμν : (Pi.single μ 1 + Pi.single ν 1 : Fin 4 → ℤ) ∈ squareOffsets μ ν := by simp [squareOffsets]
      have uμν : (fun κ => ((((Pi.single μ 1 + Pi.single ν 1 : Fin 4 → ℤ)) κ : ℤ) :
          ZMod (SequenceAverages.N0 S))) = unit _ μ + unit _ ν := by
        rw [← unit_eq_single, ← unit_eq_single]; funext κ; simp
      have Lν := ladderIn_of_pairBox S hO h0 hoν hγ hn hbox
      rw [unit_eq_single] at Lν
      have hpx : Blocks.d1 x x + Blocks.d1 x x' = Blocks.d1 x x' := by rw [Transports.d1_self, zero_add]
      have hpx' : Blocks.d1 x x' + Blocks.d1 x' x' = Blocks.d1 x x' := by rw [Transports.d1_self, add_zero]
      have off : ∀ p, Blocks.d1 x p + Blocks.d1 p x' = Blocks.d1 x x' →
          p ∈ fineSet S X ∧ p + unit _ μ ∈ fineSet S X ∧ p + unit _ ν ∈ fineSet S X ∧
            p + unit _ μ + unit _ ν ∈ fineSet S X := fun p hp => by
        have a0' := pairBox_offset S hO h0 hp hn
        have a1 := pairBox_offset S hO hoμ hp hn
        have a2 := pairBox_offset S hO hoν hp hn
        have a3 := pairBox_offset S hO hoμν hp hn
        rw [unit_eq_single] at a1 a2
        rw [uμν, ← add_assoc] at a3
        have e0 : (p + fun κ => (((0 : Fin 4 → ℤ) κ : ℤ) : ZMod (SequenceAverages.N0 S))) = p := by
          funext κ; simp
        rw [e0] at a0'
        exact ⟨hbox a0', hbox a1, hbox a2, hbox a3⟩
      obtain ⟨x0, x1, x2, x3⟩ := off x hpx
      obtain ⟨y0, y1, -, -⟩ := off x' hpx'
      -- the transport of `𝓗_ν` along `γ`
      have hpath := path_difference_le S U hU H (μ := ν) hγ.1 Lν
      rw [hγ.2.1, hγ.2.2] at hpath
      -- the Hölder term of `∇_U𝓗`
      have T1 : ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ j) ^ (-βd) *
          ‖Ad (U.hol γ) (Transports.gradU (aC S) U H (μ, ν) x') - Transports.gradU (aC S) U H (μ, ν) x‖ ≤
          holderGradOn S X j U βd H :=
        (holderNormOn_le_iff (f := Transports.gradU (aC S) U H)
          (P := fun q x x' => pairBox S (squareOffsets q.1 q.2) (squareOffsets_nonempty _ _) x x' ⊆ X)
          holderNormOn_nonneg).1 le_rfl (μ, ν) x x' γ hbox hne hd hγ
      -- the decomposition into four terms
      have hdec : Ad (U.hol γ) (Transports.gradU (aC S) U (zetaField S ζ H) (μ, ν) x') -
          Transports.gradU (aC S) U (zetaField S ζ H) (μ, ν) x =
          ((ζ (x' + unit _ μ) : ℝ) : ℂ) • (Ad (U.hol γ) (Transports.gradU (aC S) U H (μ, ν) x') -
            Transports.gradU (aC S) U H (μ, ν) x) +
          ((ζ (x' + unit _ μ) - ζ (x + unit _ μ) : ℝ) : ℂ) • Transports.gradU (aC S) U H (μ, ν) x +
          ((dZeta S ζ μ x' : ℝ) : ℂ) • (Ad (U.hol γ) (H ν x') - H ν x) +
          ((dZeta S ζ μ x' - dZeta S ζ μ x : ℝ) : ℂ) • H ν x := by
        rw [gradU_zeta, gradU_zeta]
        simp only [Ad_add, Ad_smul]
        push_cast
        module
      -- the four terms
      set s₀ : ℝ := (Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ j with hs₀
      have hd0 : (0 : ℝ) < (Blocks.d1 x x' : ℝ) := by exact_mod_cast Transports.d1_pos hne
      have hs₀0 : 0 < s₀ := div_pos hd0 hLj
      have hs₀1 : s₀ ≤ 1 := (div_le_one hLj).2 (by exact_mod_cast hd)
      have hlip := hζ.lip (x + unit _ μ) x1 (x' + unit _ μ) y1
      rw [WalkLocal.d1_add_add] at hlip
      have k1 : ‖((ζ (x' + unit _ μ) : ℝ) : ℂ) • (Ad (U.hol γ) (Transports.gradU (aC S) U H (μ, ν) x') -
          Transports.gradU (aC S) U H (μ, ν) x)‖ ≤
          ‖Ad (U.hol γ) (Transports.gradU (aC S) U H (μ, ν) x') - Transports.gradU (aC S) U H (μ, ν) x‖ := by
        rw [nsm]; exact mul_le_of_le_one_left (norm_nonneg _) (hζ1 _ y1)
      have k2 : ‖((ζ (x' + unit _ μ) - ζ (x + unit _ μ) : ℝ) : ℂ) • Transports.gradU (aC S) U H (μ, ν) x‖ ≤
          c * s₀ * supGradOn S X U H := by
        rw [nsm]
        exact mul_le_mul hlip (hgradH μ ν x ⟨x0, x1, x2, x3⟩) (norm_nonneg _) (mul_nonneg hc hs₀0.le)
      have k3 : ‖((dZeta S ζ μ x' : ℝ) : ℂ) • (Ad (U.hol γ) (H ν x') - H ν x)‖ ≤
          c * s₀ * supGradOn S X U H := by
        rw [nsm]
        have e : c * s₀ * supGradOn S X U H =
            c / sp S.L S.k j * (a0 S * (Blocks.d1 x x' : ℝ) * supGradOn S X U H) := by
          rw [hs₀, ← haLj]; field_simp
        rw [e]
        exact mul_le_mul (hζ.dsup μ x' y0 y1) hpath (norm_nonneg _) hc0
      have k4 : ‖((dZeta S ζ μ x' - dZeta S ζ μ x : ℝ) : ℂ) • H ν x‖ ≤
          c * s₀ / sp S.L S.k j * sup1On S X H := by
        rw [nsm]
        exact mul_le_mul (hζ.dlip μ x x' x0 x1 y0 y1) (hsupH ν x ⟨x0, x2⟩) (norm_nonneg _) (by positivity)
      have hD := norm_add₄_le.trans (add_le_add (add_le_add (add_le_add k1 k2) k3) k4)
      rw [← hdec] at hD
      -- the weight: `(d₁/L^j)^{−β_d}(d₁/L^j) ≤ 1`
      have hw0 : 0 ≤ s₀ ^ (-βd) := Real.rpow_nonneg hs₀0.le _
      have hws : s₀ ^ (-βd) * s₀ ≤ 1 := by
        have e : s₀ ^ (-βd) * s₀ = s₀ ^ (-βd + 1) := by
          rw [Real.rpow_add hs₀0, Real.rpow_one]
        rw [e]; exact Real.rpow_le_one hs₀0.le hs₀1 (by linarith only [hβ1])
      set K : ℝ := 2 * c * supGradOn S X U H + c * (sup1On S X H / sp S.L S.k j) with hK
      have hK0 : 0 ≤ K := by positivity
      have hD' : ‖Ad (U.hol γ) (Transports.gradU (aC S) U (zetaField S ζ H) (μ, ν) x') -
          Transports.gradU (aC S) U (zetaField S ζ H) (μ, ν) x‖ ≤
          ‖Ad (U.hol γ) (Transports.gradU (aC S) U H (μ, ν) x') - Transports.gradU (aC S) U H (μ, ν) x‖ +
            s₀ * K := by
        have e : c * s₀ * supGradOn S X U H + c * s₀ * supGradOn S X U H +
            c * s₀ / sp S.L S.k j * sup1On S X H = s₀ * K := by
          rw [hK]; field_simp; ring
        linarith only [hD, e]
      have hKh : K ≤ 3 * c * (h / sp S.L S.k j ^ 2) := by
        have m1 := mul_le_mul_of_nonneg_left hSGh (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hc)
        have m2 := mul_le_mul_of_nonneg_left hS1h hc
        rw [hK]; linarith only [m1, m2]
      calc s₀ ^ (-βd) * ‖Ad (U.hol γ) (Transports.gradU (aC S) U (zetaField S ζ H) (μ, ν) x') -
            Transports.gradU (aC S) U (zetaField S ζ H) (μ, ν) x‖
          ≤ s₀ ^ (-βd) * (‖Ad (U.hol γ) (Transports.gradU (aC S) U H (μ, ν) x') -
            Transports.gradU (aC S) U H (μ, ν) x‖ + s₀ * K) := mul_le_mul_of_nonneg_left hD' hw0
        _ = s₀ ^ (-βd) * ‖Ad (U.hol γ) (Transports.gradU (aC S) U H (μ, ν) x') -
            Transports.gradU (aC S) U H (μ, ν) x‖ + s₀ ^ (-βd) * s₀ * K := by ring
        _ ≤ holderGradOn S X j U βd H + 1 * K := add_le_add T1 (mul_le_mul_of_nonneg_right hws hK0)
        _ ≤ (1 + 3 * c) * h / sp S.L S.k j ^ 2 := by
          have e : (1 + 3 * c) * h / sp S.L S.k j ^ 2 =
              h / sp S.L S.k j ^ 2 + 3 * c * (h / sp S.L S.k j ^ 2) := by ring
          rw [e]; linarith only [hHGh, hKh]
    calc sp S.L S.k j ^ 2 * holderGradOn S X j U βd (zetaField S ζ H)
        ≤ sp S.L S.k j ^ 2 * ((1 + 3 * c) * h / sp S.L S.k j ^ 2) :=
          mul_le_mul_of_nonneg_left hle (sq_nonneg _)
      _ = (1 + 3 * c) * h := by field_simp

/-- **`ζ𝓗` satisfies the first three bounds of `eq:direct-field` with `(1 + 3c_ζ)h`.** -/
theorem FieldBounds.zeta {X : Set (Tor (ellT S.L S.mT))} {j : ℕ} (hjk : j ≤ S.k)
    {U : Config N (SequenceAverages.N0 S)} (hU : LatticeKappa.IsGField G U) {βd h c : ℝ} (hβ1 : βd ≤ 1) (hc : 0 ≤ c) {H : Form1 N (SequenceAverages.N0 S)} {ζ : Site (SequenceAverages.N0 S) → ℝ}
    (hH : FieldBounds S X j U βd h H) (hζ : ZetaBounds S X j c ζ) :
    FieldBounds S X j U βd ((1 + 3 * c) * h) (zetaField S ζ H) := by
  obtain ⟨k1, k2, k3⟩ := zeta_field_bounds hjk hU hβ1 hc hH hζ
  have hh0 : 0 ≤ h := (mul_nonneg (Lattices.sp_pos (k := S.k) S.Lpos j).le
    (supOn_nonneg fun _ => norm_nonneg _)).trans hH.sup
  have m1 : h ≤ (1 + 3 * c) * h := le_mul_of_one_le_left hh0 (by linarith only [hc])
  have m2 : (1 + c) * h ≤ (1 + 3 * c) * h := mul_le_mul_of_nonneg_right (by linarith only [hc]) hh0
  exact ⟨k1.trans m1, k2.trans m2, k3⟩

end RetainedSmallField
end CoreLean

end
