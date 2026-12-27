module

public import CoreLean.WilsonLoop.Core.AverageOrderMoved
public import CoreLean.WilsonLoop.Core.DeviationTest
public import CoreLean.WilsonLoop.Core.FieldAverageLocality
public import CoreLean.WilsonLoop.Core.LocalDeviationTest
public import CoreLean.WilsonLoop.Core.MovedAverageLevels
public import CoreLean.WilsonLoop.Core.RegularFieldsMove
public import CoreLean.WilsonLoop.Lattice.ConfigMoveMove
public import CoreLean.WilsonLoop.Lattice.Form1RestrictOnValues

/-!
# The average of a moved field at a bond — `prop:relative-average-order`(vi)

Core `prop:relative-average-order`(vi) (`Continuum Limit Drafts/BALABAN_CORE.tex`) bounds the
deviation of the average `M^n` of a moved field from the average of the field at a bond `c` of
`T^{(j)}`: `‖M^n(e^{ia_iA}𝐔)(c) M^n(𝐔)(c)⁻¹ - 1‖ ≤ C'_3 ‖a_j A‖_{∞,𝖡^n_c}`, for a field whose
plaquettes with corners in `B^n(c)` are at most `α₀ (a_i/a_j)²` and a form with
`‖a_j A‖_{∞,𝖡^n_c} < c'_4`.  This file states it for the averages `fieldAverage` of the fields of
the fine lattice (the scales `i = 0` and `j = n`) and the forms with values in `𝔤`, in the local
form of the Core: the hypotheses read the field and the form on the blocks `B^n(b)` of the bond.

## Main statements

* `CoreLean.WilsonLoop.exists_bondDeviation_fieldAverage_move_move_le`:
  `prop:relative-average-order`(vi) for `fieldAverage`.
* `CoreLean.WilsonLoop.exists_bondDeviation_fieldAverage_move_le`: its case `A' = 0`.
* `CoreLean.GaugeGroup.norm_mul_inv_sub_one_le_of_eq_expU_mul`: the deviation `‖W V⁻¹ - 1‖` of
  `W = e^{iY}e^{iB}V e^{-iZ}` from a value `V` in the gauge group.

## Implementation notes

* The bound is linear in the second form alone, so that it is a statement on the pair `(A', A)` of
  forms.  Upstream's induction over the order for a pair is
  `RetainedAdmissiblePair.admissiblePair_order_levels`; `Core/MovedAverageLevels.lean` reads it at
  the bond (`exists_Mpow_eq_of_move_move`).  Upstream's
  `RetainedRegionalRegularAverages.levels_moved_deviation` and
  `RetainedVariational.supported_deviation` compare the averages of `e^{iX}U` with those of the
  gauge field `U`, for one form `X`; applied to `𝐔` and to `e^{ia_iA}𝐔` they bound the deviation by
  the sizes of both forms.
* The averages of the Core are upstream's holomorphic ones at the bond, since the loops below it
  lie in the ball of `def:average` (`exists_fieldAverage_eq_Mpow_LogM_of_move`, for the two moves
  written as one, `AverageHolo.moveC_moveC_eq_moveC_psi`).
* By the locality of the average (`fieldAverage_apply_congr_of_bondCells`) the forms are replaced by
  their restrictions to the bonds of the blocks (`Form1.restrictOn`), which are small on the whole
  lattice.
* The plaquettes are measured by `plaqDev` (the norm of `regularFields`).

## References

* Core, `prop:relative-average-order`(vi), `eq:average-of-product-order`, `def:average`,
  `lem:average-domain`, `lem:product`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The deviation of `e^{iY}e^{iB}V e^{-iZ}` from `V`** for `V` in a gauge group and matrices
`Y`, `B`, `Z` at most `s`, `1536 s ≤ 1`: it is at most `12 s` (Core,
`prop:relative-average-order`(vi) from `eq:average-of-product-order`; the exponent of the deviation
is at most `6s`, `RetainedAdmissiblePair.rawBase_exp`). -/
theorem GaugeGroup.norm_mul_inv_sub_one_le_of_eq_expU_mul [NeZero N] (G : GaugeGroup N)
    {W V : GLN} (hV : V ∈ G.carrier) {Y B Z : Mat} {s : ℝ} (hs : 1536 * s ≤ 1) (hY : ‖Y‖ ≤ s)
    (hB : ‖B‖ ≤ s) (hZ : ‖Z‖ ≤ s)
    (hW : W = expU (Complex.I • Y) * (expU (Complex.I • B) * V) * (expU (Complex.I • Z))⁻¹) :
    ‖((W * V⁻¹ : GLN) : Mat) - 1‖ ≤ 12 * s := by
  have hs₀ : 0 ≤ s := (norm_nonneg _).trans hY
  obtain ⟨hE, hEn⟩ := RetainedAdmissiblePair.rawBase_exp G hV hs₀ hY hB hZ hs hW
  rw [hE, mul_inv_cancel_right]
  refine (norm_expU_sub_one_le _).1.trans ?_
  rw [norm_smul, Complex.norm_I, one_mul]
  linarith [exp_sub_one_le_two_mul' (norm_nonneg _) (hEn.trans (by linarith))]

namespace WilsonLoop

variable [NeZero N]

/-- **`prop:relative-average-order`(vi) for forms small on the whole lattice** (Core), a step of the
proof of `exists_bondDeviation_fieldAverage_move_move_le`: there are `c > 0` and `C ≥ 0`, depending
on `G`, `r` and `h = (L - 1)/2`, such that for a bond `b` of `T^{(n)}`, a gauge field `U` of the
fine lattice with plaquettes at most `α L^{-2n}` on the blocks of `b`, and forms `X'`, `X` with
values in `𝔤`, `L^n ‖X'‖ ≤ t'` and `L^n ‖X‖ ≤ t` at every bond, `0 ≤ α, t', t ≤ c`, the deviation
of `M^n(e^{iX}e^{iX'}U)` from `M^n(e^{iX'}U)` at `b` is at most `C t`.  In
`exists_bondDeviation_fieldAverage_move_move_le` the forms are small on the blocks of `b` only. -/
private theorem exists_bondDeviation_fieldAverage_move_move_le_of_forall (G : GaugeGroup N)
    [CompactSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r) {h : ℕ} (hh : 1 ≤ h) :
    ∃ c > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ {S : Scales}, S.blockRadius = h → ∀ {n : ℕ} (hn : n ≤ S.k)
      {U : GField G S.size} (b : Fin 4 × Site (S.cellNum n)) {α t' t : ℝ},
      0 ≤ α → α ≤ c → 0 ≤ t' → t' ≤ c → 0 ≤ t → t ≤ c →
      S.PlaqLeOnBlocks hn b U α →
      ∀ {X' X : Form1 N S.size} (hX' : ∀ μ x, X' μ x ∈ G.lie) (hX : ∀ μ x, X μ x ∈ G.lie),
        (∀ μ x, (S.L : ℝ) ^ n * ‖X' μ x‖ ≤ t') → (∀ μ x, (S.L : ℝ) ^ n * ‖X μ x‖ ≤ t) →
        bondDeviation (fieldAverage S hr n hn ((U.move X' hX').move X hX))
          (fieldAverage S hr n hn (U.move X' hX')) b ≤ ENNReal.ofReal (C * t) := by
  obtain ⟨c₁, hc₁, K, hK, hlev⟩ := exists_Mpow_eq_of_move_move G G.isClosed_mats hh
  obtain ⟨c₂, hc₂, havg⟩ := exists_fieldAverage_eq_Mpow_LogM_of_move G hr hh
  refine ⟨min c₁ (min (c₂ / 3) (1 / (1536 * (K + 1)))), lt_min hc₁ (lt_min (by positivity)
    (by positivity)), 12 * K, by positivity, ?_⟩
  intro S hSh n hn U b α t' t hα hαc ht' ht'c ht htc hpl X' X hX' hX hXn' hXn
  have hc : ∀ {u : ℝ}, u ≤ min c₁ (min (c₂ / 3) (1 / (1536 * (K + 1)))) →
      u ≤ c₁ ∧ 3 * u ≤ c₂ ∧ 1536 * (K + 1) * u ≤ 1 := fun {u} hu ↦ by
    obtain ⟨h1, h2, h3⟩ := by simpa only [le_min_iff] using hu
    rw [le_div_iff₀ (by positivity)] at h2 h3
    exact ⟨h1, by linarith, by linarith⟩
  have hLn : (1 : ℝ) ≤ (S.L : ℝ) ^ n := one_le_pow₀ (by exact_mod_cast S.L_pos)
  have hLn₀ : (0 : ℝ) < (S.L : ℝ) ^ n := by linarith
  -- the two moves as one move, at most `3 max(t', t) L^{-n}`
  obtain ⟨-, hs2, hs3⟩ := hc (max_le ht'c htc)
  set s := max t' t with hs
  have hs₀ : 0 ≤ s := ht'.trans (le_max_left _ _)
  have hsum μ x : (S.L : ℝ) ^ n * (‖X μ x‖ + ‖X' μ x‖) ≤ 2 * s := by
    linarith [(hXn' μ x).trans (le_max_left t' t), (hXn μ x).trans (le_max_right t' t)]
  obtain ⟨hZ, hZn⟩ := AverageHolo.moveC_moveC_eq_moveC_psi U.toConfig (X' := X') (X := X)
    fun μ x ↦ (le_mul_of_one_le_left (by positivity) hLn).trans (by nlinarith [hsum μ x])
  -- the two averages of the Core are the holomorphic ones at the bond
  have e₁ := havg hSh hn (V := U.move X' hX') b (U.toConfig_move X' hX') hα
    (by linarith [(hc hαc).2.1]) ht' (by linarith [(hc ht'c).2.1]) hpl fun μ x _ _ ↦ hXn' μ x
  have e₂ := havg hSh hn (V := (U.move X' hX').move X hX) (t := 3 * s) b hZ hα
    (by linarith [(hc hαc).2.1]) (by positivity) hs2 hpl fun μ x _ _ ↦
      (mul_le_mul_of_nonneg_left (hZn μ x) hLn₀.le).trans (by linarith [hsum μ x])
  obtain ⟨Y, B, Z', hYn, hBn, hZn', hW⟩ := hlev hSh hn (V := U.move X' hX')
    (W := (U.move X' hX').move X hX) b (U.toConfig_move X' hX')
    ((U.move X' hX').toConfig_move X hX) hα (hc hαc).1 ht' (hc ht'c).1 ht (hc htc).1 hpl
    (fun ν x _ _ ↦ hXn' ν x) fun ν x _ _ ↦ hXn ν x
  rw [← e₁, ← e₂] at hW
  exact (bondDeviation_le_ofReal_iff (by positivity)).2
    ((G.norm_mul_inv_sub_one_le_of_eq_expU_mul (Subtype.prop _) (by nlinarith [(hc htc).2.2])
      hYn hBn hZn' hW).trans_eq (by ring))

/-- **`prop:relative-average-order`(vi) for the averages of the fields of the fine lattice**
(Core, with the scales `i = 0`, `j = n`, and forms `A' = 𝓗'`, `A = 𝓗` with values in `𝔤`): there
are numbers `c > 0` (the Core's `c'_4`) and `C ≥ 0` (the Core's `C'_3`), depending on `G`, `r_G`
and `L` only, such that for a bond `b` of `T^{(n)}`, a gauge field `U` of the fine lattice whose
plaquettes with corners in `B^n(b)` (`Scales.bondCells`) are at most `α₀ (a₀/a_n)²`, and forms
`𝓗'`, `𝓗` with values in `𝔤` with `‖a_n 𝓗'‖ ≤ α₁` and `‖a_n 𝓗‖ ≤ ρ < c` on the bonds `𝖡^n_b` of
`B^n(b)`, where `α₀, α₁ ≤ c`, the field `𝐔 = e^{ia₀𝓗'}U` has
`‖M^n(e^{ia₀𝓗}𝐔)(b) M^n(𝐔)(b)⁻¹ - 1‖ ≤ C ρ`.

The scales `i ≤ j` of the Core are the scales `0` and `n` of the torus whose fine lattice is
`T^{(i)}`: the statement reads the spacings through `a₀/a_n` and `a_n 𝓗` only.  The forms with
values in `𝔤^c` of the Core are outside `fieldAverage`, the average of the fields with values in
`G`.

The constants come from the induction for the pair `(A', A)` (`exists_Mpow_eq_of_move_move`,
upstream's `RetainedAdmissiblePair.admissiblePair_order_levels`), applied to the restrictions of the
forms to the bonds `𝖡^n_b`, on which alone the averages at `b` read the fields. -/
theorem exists_bondDeviation_fieldAverage_move_move_le {G : GaugeGroup N}
    [CompactSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r) (L : ℕ) :
    ∃ c > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ {S : Scales}, S.L = L → ∀ {n : ℕ} (hn : n ≤ S.k)
      (U : GField G S.size) (b : Fin 4 × Site (S.cellNum n)) {α₀ α₁ : ℝ}, α₀ ≤ c → α₁ ≤ c →
      (∀ p ∈ plaquettesIn (S.bondCells hn b),
        (plaqDev U p : ℝ) ≤ α₀ * (S.spacing 0 / S.spacing n) ^ 2) →
      ∀ (H' : Form1 N S.size) (hH' : ∀ μ x, H' μ x ∈ G.lie),
        (∀ μ x, x ∈ S.bondCells hn b → x + unit _ μ ∈ S.bondCells hn b →
          S.spacing n * ‖H' μ x‖ ≤ α₁) →
        ∀ (H : Form1 N S.size) (hH : ∀ μ x, H μ x ∈ G.lie) {ρ : ℝ},
          (∀ μ x, x ∈ S.bondCells hn b → x + unit _ μ ∈ S.bondCells hn b →
            S.spacing n * ‖H μ x‖ ≤ ρ) → ρ < c →
          bondDeviation
              (fieldAverage S hr n hn
                ((U.move ((S.spacing 0 : ℂ) • H') (smul_mem_lie_of_forall hH' _)).move
                  ((S.spacing 0 : ℂ) • H) (smul_mem_lie_of_forall hH _)))
              (fieldAverage S hr n hn
                (U.move ((S.spacing 0 : ℂ) • H') (smul_mem_lie_of_forall hH' _))) b ≤
            ENNReal.ofReal (C * ρ) := by
  -- without a lattice of the side `L` the statement is empty
  by_cases hL : ∃ S : Scales, S.L = L
  swap
  · exact ⟨1, one_pos, 0, le_rfl, fun {S} hS ↦ absurd ⟨S, hS⟩ hL⟩
  obtain ⟨S₀, rfl⟩ := hL
  have hh : 1 ≤ S₀.blockRadius := by
    have := S₀.three_le_L
    have := S₀.L_eq_two_mul_blockRadius_add_one
    omega
  obtain ⟨c, hc, C, hC, hmain⟩ :=
    exists_bondDeviation_fieldAverage_move_move_le_of_forall G hr hh
  refine ⟨c, hc, C, hC, ?_⟩
  intro S hSL n hn U b α₀ α₁ hα₀ hα₁ hpl H' hH' hHn' H hH ρ hHn hρ
  -- the hypotheses in the units of the average, for the exponents `a₀ 𝓗'` and `a₀ 𝓗`
  have hU : S.PlaqLeOnBlocks hn b U (max α₀ 0) :=
    (Scales.plaqLeOnBlocks_iff_forall_mem_plaquettesIn (le_max_right _ _)).2 fun p hp ↦
      (hpl p hp).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  have hX' := Scales.normLeOnBlocks_spacing_smul_iff.2 hHn'
  have hX := Scales.normLeOnBlocks_spacing_smul_iff.2 hHn
  -- the restrictions of the exponents to the bonds of the blocks have values in `𝔤`
  have hval {A : Form1 N S.size} (hA : ∀ μ x, A μ x ∈ G.lie) :
      ∀ μ x, Form1.restrictOn (· ∈ S.bondCells hn b) A μ x ∈ G.lie :=
    Form1.ValuedIn.restrictOn_apply_mem (fun μ x _ _ ↦ hA μ x) G.zero_mem_lie
  -- and are small at every bond
  have hLn : (0 : ℝ) < (S.L : ℝ) ^ n := pow_pos (by exact_mod_cast S.L_pos) n
  have hsmall {A : Form1 N S.size} {t : ℝ} (hA : S.NormLeOnBlocks hn b A t) (μ : Fin 4)
      (x : Site S.size) :
      (S.L : ℝ) ^ n * ‖Form1.restrictOn (· ∈ S.bondCells hn b) A μ x‖ ≤ t :=
    (le_div_iff₀' hLn).1 (Form1.norm_restrictOn_apply_le (div_nonneg hA.nonneg hLn.le)
      (fun b hb ↦ (le_div_iff₀' hLn).2 (hA _ _ hb.1 hb.2)) μ x)
  have key := hmain (by unfold Scales.blockRadius; rw [hSL]) hn b (le_max_right α₀ 0)
    (max_le hα₀ hc.le) hX'.nonneg hα₁ hX.nonneg hρ.le hU
    (hval (smul_mem_lie_of_forall hH' _)) (hval (smul_mem_lie_of_forall hH _))
    (hsmall hX') (hsmall hX)
  -- the averages at `b` read the forms on the bonds of the blocks only
  refine le_of_eq_of_le (bondDeviation_congr ?_ ?_) key <;>
    refine fieldAverage_apply_congr_of_bondCells S hr hn b fun μ x hx hx' ↦ Subtype.ext ?_ <;>
    simp only [GField.coe_move_apply,
      Form1.restrictOn_apply_of_mem _ (show (μ, x) ∈ Form1.bondsIn (· ∈ S.bondCells hn b) from
        ⟨hx, hx'⟩)]

/-- **`prop:relative-average-order`(vi) at a gauge field** (Core, with `A' = 0`): for a bond `b`
of `T^{(n)}`, a gauge field `U` of the fine lattice whose plaquettes with corners in `B^n(b)` are
at most `α (a₀/a_n)²`, `α ≤ c`, and a form `𝓗` with values in `𝔤` with `‖a_n 𝓗‖ ≤ ρ < c` on the
bonds `𝖡^n_b` of `B^n(b)`, `‖M^n(e^{ia₀𝓗}U)(b) M^n(U)(b)⁻¹ - 1‖ ≤ C ρ`. -/
theorem exists_bondDeviation_fieldAverage_move_le {G : GaugeGroup N} [CompactSpace G.carrier]
    {r : ℝ} (hr : G.IsLogRadius r) (L : ℕ) :
    ∃ c > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ {S : Scales}, S.L = L → ∀ {n : ℕ} (hn : n ≤ S.k)
      (U : GField G S.size) (b : Fin 4 × Site (S.cellNum n)) {α : ℝ}, α ≤ c →
      (∀ p ∈ plaquettesIn (S.bondCells hn b),
        (plaqDev U p : ℝ) ≤ α * (S.spacing 0 / S.spacing n) ^ 2) →
      ∀ (H : Form1 N S.size) (hH : ∀ μ x, H μ x ∈ G.lie) {ρ : ℝ},
        (∀ μ x, x ∈ S.bondCells hn b → x + unit _ μ ∈ S.bondCells hn b →
          S.spacing n * ‖H μ x‖ ≤ ρ) → ρ < c →
        bondDeviation
            (fieldAverage S hr n hn (U.move ((S.spacing 0 : ℂ) • H) (smul_mem_lie_of_forall hH _)))
            (fieldAverage S hr n hn U) b ≤ ENNReal.ofReal (C * ρ) := by
  obtain ⟨c, hc, C, hC, h⟩ := exists_bondDeviation_fieldAverage_move_move_le hr L
  refine ⟨c, hc, C, hC, fun {S} hL {n} hn U b {α} hα hU H hH {ρ} hHρ hρ ↦ ?_⟩
  have h₀ : ∀ μ x, (0 : Form1 N S.size) μ x ∈ G.lie := fun _ _ ↦ G.zero_mem_lie
  have e : U.move ((S.spacing 0 : ℂ) • (0 : Form1 N S.size)) (smul_mem_lie_of_forall h₀ _) = U :=
    (U.move_congr (smul_zero _) _ (fun _ _ ↦ G.zero_mem_lie)).trans (U.move_zero _)
  have := h hL hn U b hα (α₁ := 0) hc.le hU 0 h₀ (fun μ x _ _ ↦ by simp) H hH hHρ hρ
  rwa [e] at this

end WilsonLoop

end CoreLean

end
