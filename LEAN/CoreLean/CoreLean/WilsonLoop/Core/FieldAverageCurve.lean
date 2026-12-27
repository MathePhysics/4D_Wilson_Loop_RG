module

public import CoreLean.WilsonLoop.Core.DeviationMove
public import CoreLean.WilsonLoop.Core.MovedAverageDeviation

/-!
# The averages of a family of gauge fields near a field

`prop:relative-average-order`(vi) of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) bounds the
averages of `e^{ia₀𝓗}U` by the size of `𝓗`.  This file reads it for a family `F(t)` of gauge fields
which tends to `U`: if the values of `F(t)` on the bonds of the two blocks of a bond `b` of
`T^{(n)}` differ from those of `U` by `O(g(t))`, so does the average `M^n(F(t))(b)` from
`M^n(U)(b)`.
No differentiability of the family is needed.

## Main statements

* `CoreLean.WilsonLoop.exists_isBigO_fieldAverage_mul_inv_sub_one`.

## References

* Core, `prop:relative-average-order`(vi), `lem:logarithm`(ii), (iii).
-/

@[expose] public section

open Finset Filter Asymptotics

open scoped Topology ENNReal Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The averages of a family of gauge fields near a field** (Core,
`prop:relative-average-order`(vi)): there is `c > 0`, depending on `G`, `r` and `L`, such that at a
bond `b` of `T^{(n)}` on whose blocks the plaquettes of `U` are at most `α (a₀/a_n)²`, `α ≤ c`, and
for a family `F(t)` with `F(t)U⁻¹ - 1 = O(g(t))` on the bonds of the blocks, `g(t) → 0`, also
`M^n(F(t))(b) M^n(U)(b)⁻¹ - 1 = O(g(t))`. -/
theorem exists_isBigO_fieldAverage_mul_inv_sub_one {G : GaugeGroup N} [CompactSpace G.carrier]
    {r : ℝ} (hr : G.IsLogRadius r) (L : ℕ) :
    ∃ c > (0 : ℝ), ∀ {S : Scales}, S.L = L → ∀ {n : ℕ} (hn : n ≤ S.k) {U : GField G S.size}
      (b : Fin 4 × Site (S.cellNum n)) {α : ℝ}, α ≤ c →
      (∀ p ∈ plaquettesIn (S.bondCells hn b),
        (plaqDev U p : ℝ) ≤ α * (S.spacing 0 / S.spacing n) ^ 2) →
      ∀ {ι : Type*} {l : Filter ι} {F : ι → GField G S.size} {g : ι → ℝ}, Tendsto g l (𝓝 0) →
        (∀ b' ∈ bondsIn (S.bondCells hn b),
          (fun t ↦ ((F t b'.1 b'.2 * (U b'.1 b'.2)⁻¹ : G.carrier) : GLN) - (1 : Mat)) =O[l] g) →
        (fun t ↦ ((fieldAverage S hr n hn (F t) b.1 b.2 *
          (fieldAverage S hr n hn U b.1 b.2)⁻¹ : G.carrier) : GLN) - (1 : Mat)) =O[l] g := by
  obtain ⟨c, hc, C, hC, h⟩ := exists_bondDeviation_fieldAverage_move_le hr L
  refine ⟨c, hc, fun {S} hL {n} hn {U} b {α} hα hU {ι l F g} hg hF ↦ ?_⟩
  have hG := G.lieInput_of_compactSpace
  set X := bondsIn (S.bondCells hn b)
  obtain ⟨K, hK, hF⟩ : ∃ K > (0 : ℝ), ∀ᶠ t in l, ∀ b' ∈ X,
      ‖((F t b'.1 b'.2 * (U b'.1 b'.2)⁻¹ : G.carrier) : GLN) - (1 : Mat)‖ ≤ K * ‖g t‖ := by
    choose! K hK using fun b' hb' ↦ (hF b' hb').bound
    refine ⟨∑ b' ∈ X, |K b'| + 1, by positivity, ?_⟩
    filter_upwards [(eventually_all_finset X).2 hK] with t ht b' hb'
    refine (ht b' hb').trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    linarith [le_abs_self (K b'), single_le_sum (f := fun b' ↦ |K b'|)
      (fun _ _ ↦ abs_nonneg _) hb']
  have ha₀ := S.spacing_pos 0
  have han := S.spacing_pos n
  set M := S.spacing n / S.spacing 0 * (Real.pi / 2 * K) with hM
  have hM₀ : 0 < M := by positivity
  have hsmall (A : ℝ) {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ t in l, A * ‖g t‖ < δ := by
    have : Tendsto (fun t ↦ A * ‖g t‖) l (𝓝 0) := by simpa using hg.norm.const_mul A
    exact this.eventually_lt_const hδ
  refine IsBigO.of_bound (C * M) ?_
  filter_upwards [hF, hsmall K hr.pos, hsmall M hc] with t ht hr₁ hc₁
  have hKt : 0 ≤ K * ‖g t‖ := by positivity
  -- the family is a move of `U` on the bonds of the blocks
  set A := GField.logMoveOn hG X U (F t) with hA
  have hdev : bondsDeviation X (F t) U ≤ ENNReal.ofReal (K * ‖g t‖) :=
    bondsDeviation_le_iff.2 fun b' hb' ↦ (bondDeviation_le_ofReal_iff hKt).2 (ht b' hb')
  have hAn := GField.norm_val_logMoveOn_le hG hr hKt hr₁.le hdev
  set H : Form1 N S.size := (((S.spacing 0)⁻¹ : ℝ) : ℂ) • valForm hG A with hH
  have hHl : ∀ μ x, H μ x ∈ G.lie := smul_mem_lie_of_forall (valForm_mem_lie A) _
  have hback : ((S.spacing 0 : ℝ) : ℂ) • H = valForm hG A := by
    rw [hH, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ ha₀.ne', Complex.ofReal_one, one_smul]
  have key := h hL hn U b hα hU H hHl (ρ := M * ‖g t‖) (fun μ x _ _ ↦ by
    rw [hH, Pi.smul_apply, Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.2 ha₀)]
    calc _ ≤ S.spacing n * ((S.spacing 0)⁻¹ * (Real.pi / 2 * (K * ‖g t‖))) := by
          gcongr
          exact hAn (μ, x)
      _ = M * ‖g t‖ := by rw [hM]; ring) hc₁
  have hFA : fieldAverage S hr n hn (F t) b.1 b.2 = fieldAverage S hr n hn
      (U.move (((S.spacing 0 : ℝ) : ℂ) • H) (smul_mem_lie_of_forall hHl _)) b.1 b.2 := by
    refine fieldAverage_apply_congr_of_bondCells S hr hn b fun μ x hx hx' ↦ ?_
    have hb' : (μ, x) ∈ X := mem_bondsIn.2 ⟨hx, hx'⟩
    rw [GField.move_congr U hback _ (valForm_mem_lie A), ← expField_eq_move, expField_apply]
    exact (GField.expChart_logMoveOn_mul_apply_of_mem hG hr hb'
      (((bondDeviation_le_ofReal_iff hKt).2 (ht _ hb')).trans
        (ENNReal.ofReal_le_ofReal hr₁.le))).symm
  rw [hFA]
  exact ((bondDeviation_le_ofReal_iff (by positivity)).1 key).trans_eq (by ring)

end CoreLean.WilsonLoop
