module

public import CoreLean.WilsonLoop.Core.BoxFrameField
public import CoreLean.WilsonLoop.Core.CollarFlow
public import CoreLean.WilsonLoop.Core.LogMoveField

/-!
# The configuration of a link in a finer setting

Core, `lem:frame-base`(i), (iii), `def:evaluation-pairs`(ii).
Choose the product form once, on the entire enlargement of the first
setting. All three estimates then restrict to smaller units and spacings.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Transports LatticePaths

variable {N : ℕ} {G : GaugeGroup N} {hG : G.LieInput} {S : Scales}
  {e e' R R' f f' T T' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT}
  {hf : f ≤ S.mT} {hf' : f' ≤ S.mT} {𝔖₁ : LocalisedSetting he R he' R'}
  {𝔖 : LocalisedSetting hf T hf' T'} {βd τ : ℝ}
  {U W : Config N S.size} {A : Form1 N S.size}

/-- The three factors of `lem:frame-base`(i), at one site. -/
theorem IsBaseRep.finer_bounds (h : IsBaseRep 𝔖₁ hG βd τ U A W)
    (hX : 𝔖.X ⊆ 𝔖₁.X) {x : Site S.size} (hx : x ∈ 𝔖₁.Y)
    (ha : 𝔖.D.spacingAt x ≤ 𝔖₁.D.spacingAt x)
    (hb : 𝔖.D'.spacingAt x ≤ 𝔖₁.D'.spacingAt x) :
    let p := 𝔖.D.spacingAt x / 𝔖₁.D.spacingAt x
    let q := 𝔖.D'.spacingAt x / 𝔖₁.D'.spacingAt x
    unitNorm U A (𝔖.D.spacingAt x) x ≤ p * τ ∧
    𝔖.D'.spacingAt x ^ 3 * ‖fun μ ↦ current (S.spacing 0 : ℂ) hG W μ x‖ ≤ q ^ 3 * τ ∧
    ∀ z ∈ 𝔖.X, ∀ γ, IsShortest x z γ → d1 x z ≤ S.L ^ 𝔖.D'.toDomSeq.sc x →
      𝔖.D.spacingAt x * 𝔖.D'.spacingAt x * gradIncrement U A x z γ ≤
        p * q ^ (1 + (1 + βd) / 2) * τ *
          ((d1 x z : ℝ) / S.L ^ 𝔖.D'.toDomSeq.sc x) ^ ((1 + βd) / 2) := by
  intro p q
  have ha₁ := 𝔖₁.D.spacingAt_pos x
  have hb₁ := 𝔖₁.D'.spacingAt_pos x
  have ha₀ := 𝔖.D.spacingAt_pos x
  have hb₀ := 𝔖.D'.spacingAt_pos x
  have hp : 0 < p := div_pos ha₀ ha₁
  have hq : 0 < q := div_pos hb₀ hb₁
  have ep : p * 𝔖₁.D.spacingAt x = 𝔖.D.spacingAt x := div_mul_cancel₀ _ ha₁.ne'
  have eq : q * 𝔖₁.D'.spacingAt x = 𝔖.D'.spacingAt x := div_mul_cancel₀ _ hb₁.ne'
  refine ⟨(unitNorm_le_div_mul ha₀.le ha₁ ha).trans
    (mul_le_mul_of_nonneg_left (h.unitNorm_le x hx) hp.le), ?_, ?_⟩
  · rw [← eq, mul_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.current_le x hx) (by positivity)
  intro z hz γ hγ hd
  have hL : (0 : ℝ) < S.L := by exact_mod_cast S.L_pos
  have h₀ := S.spacing_pos 0
  have e : q * (S.L : ℝ) ^ 𝔖₁.D'.toDomSeq.sc x = (S.L : ℝ) ^ 𝔖.D'.toDomSeq.sc x := by
    apply mul_right_cancel₀ h₀.ne'
    rw [mul_assoc, ← Scales.spacing_eq_pow_mul, ← Scales.spacing_eq_pow_mul]
    exact eq
  have hle : S.L ^ 𝔖.D'.toDomSeq.sc x ≤ S.L ^ 𝔖₁.D'.toDomSeq.sc x := by
    have hq' : q ≤ 1 := (div_le_one hb₁).2 hb
    exact_mod_cast e.symm.trans_le (mul_le_of_le_one_left (by positivity) hq')
  have e' : (d1 x z : ℝ) / S.L ^ 𝔖₁.D'.toDomSeq.sc x =
      q * ((d1 x z : ℝ) / S.L ^ 𝔖.D'.toDomSeq.sc x) := by
    rw [← e]; field_simp
  have H := h.gradIncrement_le x hx z (hX hz) γ hγ (hd.trans hle)
  rw [e', Real.mul_rpow hq.le (by positivity)] at H
  rw [← ep, ← eq, Real.rpow_add hq, Real.rpow_one]
  exact (show _ = p * q * (𝔖₁.D.spacingAt x * 𝔖₁.D'.spacingAt x *
    gradIncrement U A x z γ) by ring).trans_le
      ((mul_le_mul_of_nonneg_left H (by positivity)).trans_eq (by ring))

/-- The same base and form on a finer setting (`lem:frame-base`(i)). -/
theorem IsBaseRep.finer (h : IsBaseRep 𝔖₁ hG βd τ U A W)
    (hβ : 0 ≤ (1 + βd) / 2) (hY : 𝔖.Y ⊆ 𝔖₁.Y) (hX : 𝔖.X ⊆ 𝔖₁.X)
    (ha : ∀ x ∈ 𝔖.Y, 𝔖.D.spacingAt x ≤ 𝔖₁.D.spacingAt x)
    (hb : ∀ x ∈ 𝔖.Y, 𝔖.D'.spacingAt x ≤ 𝔖₁.D'.spacingAt x) :
    IsBaseRep 𝔖 hG βd τ U A W := by
  have H (x) (hx : x ∈ 𝔖.Y) := h.finer_bounds hX (hY hx) (ha x hx) (hb x hx)
  have ht (x) (hx : x ∈ 𝔖.Y) := (unitNorm_nonneg (𝔖₁.D.spacingAt_pos x).le).trans
    (h.unitNorm_le x (hY hx))
  have hp (x) (hx : x ∈ 𝔖.Y) := (div_le_one (𝔖₁.D.spacingAt_pos x)).2 (ha x hx)
  have hq (x) (hx : x ∈ 𝔖.Y) := (div_le_one (𝔖₁.D'.spacingAt_pos x)).2 (hb x hx)
  have hq₀ (x) := (div_pos (𝔖.D'.spacingAt_pos x) (𝔖₁.D'.spacingAt_pos x)).le
  refine ⟨h.eq.mono hX, fun b hb ↦ h.form_mem b (bondsIn_mono hX hb),
    fun x hx ↦ (H x hx).1.trans (mul_le_of_le_one_left (ht x hx) (hp x hx)),
    fun x hx ↦ (H x hx).2.1.trans (mul_le_of_le_one_left (ht x hx)
      (pow_le_one₀ (hq₀ x) (hq x hx))), fun x hx z hz γ hγ hd ↦ ?_⟩
  refine ((H x hx).2.2 z hz γ hγ hd).trans (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_left (ht x hx) ?_) (by positivity))
  exact (mul_le_of_le_one_left (Real.rpow_nonneg (hq₀ x) _) (hp x hx)).trans
    (Real.rpow_le_one (hq₀ x) (hq x hx) (by positivity))

namespace LocalisedSetting.IsCollarFlow

variable [NeZero N] [NeZero R'] {ν : FlowNumbers} {Cfl cg t τ₀ s : ℝ} {Cβ : ℝ → ℝ}
  {V : SupportField G 𝔖₁.X} {Z : MinimiserCentre G S} {I : FlowArgument N S}
  {y : Form1 N S.size} {g : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  (h : 𝔖₁.IsCollarFlow hG ν Cfl cg Cβ V Z t τ₀ I y g)

/-- The form of the configuration of a chain, from `lem:collar-flow`(i). -/
def chainBaseForm : Form1 N S.size := h.exists_form.choose

/-- The exponential of the chosen form is the ordered product on every bond of the
first enlargement (`def:evaluation-pairs`(ii)). -/
theorem chainBaseProduct (hB : IsBaseRep 𝔖₁ hG ν.βd τ₀ (V.extend 1).toConfig I.form I.config) :
    IsMoveFieldProduct (S.spacing 0 : ℂ) 𝔖₁.X y I.form h.chainBaseForm := by
  intro b hb
  have e := h.exists_form.choose_spec.2.1 b hb
  change expMul _ y I.config _ _ =
    expMul (S.spacing 0 : ℂ) h.chainBaseForm (V.extend 1).toConfig b.1 b.2 at e
  rw [expMul, hB.eq b hb, expMul, expMul, ← mul_assoc] at e
  exact mul_right_cancel e.symm

/-- The three estimates on the first setting, including the current estimate of
`lem:collar-flow`(i). -/
theorem isBaseRep_chainBaseForm
    (hB : IsBaseRep 𝔖₁ hG ν.βd τ₀ (V.extend 1).toConfig I.form I.config)
    (hs : 𝔖₁.IsFlowSource ν.rate s V I.move I.exponent) :
    IsBaseRep 𝔖₁ hG ν.βd (max ((1 + Cfl * s) * τ₀ + Cfl * s) (Cfl * (t + τ₀ + s)))
      (V.extend 1).toConfig h.chainBaseForm (expMul (S.spacing 0 : ℂ) y I.config) := by
  obtain ⟨hmem, heq, h₁, -⟩ := h.exists_form.choose_spec
  have H (x) (hx : x ∈ 𝔖₁.Y) := (h₁ s hs.norm_le x hx).mono
    (le_max_left _ (Cfl * (t + τ₀ + s)))
  exact ⟨heq, hmem, fun x hx ↦ (H x hx).1, fun x hx ↦
    (h.current_le s hs.norm_le τ₀ le_rfl hB.unitNorm_le x hx).trans (le_max_right _ _),
    fun x hx ↦ (H x hx).2⟩

/-- The configuration of the link is a base with the same form in every interior
setting with smaller units and spacings (`lem:frame-base`(i)). -/
theorem chainBaseRep
    (hB : IsBaseRep 𝔖₁ hG ν.βd τ₀ (V.extend 1).toConfig I.form I.config)
    (hs : 𝔖₁.IsFlowSource ν.rate s V I.move I.exponent)
    (hβ : 0 ≤ (1 + ν.βd) / 2) (hX : 𝔖.X ⊆ 𝔖₁.Y)
    (ha : ∀ x ∈ 𝔖.Y, 𝔖.D.spacingAt x ≤ 𝔖₁.D.spacingAt x)
    (hb : ∀ x ∈ 𝔖.Y, 𝔖.D'.spacingAt x ≤ 𝔖₁.D'.spacingAt x) :
    IsBaseRep 𝔖 hG ν.βd (max ((1 + Cfl * s) * τ₀ + Cfl * s) (Cfl * (t + τ₀ + s)))
      (V.extend 1).toConfig h.chainBaseForm (expMul (S.spacing 0 : ℂ) y I.config) := by
  exact (h.isBaseRep_chainBaseForm hB hs).finer hβ (𝔖.Y_subset_X.trans hX)
    (hX.trans 𝔖₁.Y_subset_X) ha hb

end LocalisedSetting.IsCollarFlow

end CoreLean.WilsonLoop

end
