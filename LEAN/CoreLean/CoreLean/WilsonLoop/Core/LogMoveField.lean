module

public import CoreLean.WilsonLoop.Core.MovedPairConfig
public import CoreLean.WilsonLoop.GaugeGroup.TwistFunction

/-!
# The field of the move of a formation

Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) `def:evaluation-pairs`: a pair of the kinds
(iii)–(v) which is formed by the field `𝐀` over a pair with the field of the move `𝔄` has "the field
of the move `𝔄'` with `e^{ia₀𝔄'} = e^{ia₀𝐀}e^{ia₀𝔄}` on every bond".  The equation determines the
exponential of `𝔄'` only.  The Core means the logarithm of the product: `lem:factor-field`(ii)
bounds `𝔄'` by `lem:product` "applied to the exponentials in turn".

## Main definitions

* `IsMoveFieldProduct a X 𝐀 𝔄 𝔄'`: the equation of the exponentials on the bonds of `X`.
* `IsLogMoveField a X 𝐀 𝔄 𝔄'`: the equation, and `𝔄'` is the logarithm `movedForm a 𝐀 𝔄` there.
* `movedFormOn a X 𝐀 𝔄`: the canonical field of the move, the logarithm on the bonds of `X` and zero
  off them.

## Main statements

* `isLogMoveField_movedFormOn`: for small fields the canonical field is a field of the move.
* `IsLogMoveField.zero_left`: a field of the move is also that of a formation over its pair by the
  zero field.  This is the restriction of a pair to a finer scale, a move by zero.
* `IsLogMoveField.mono`, `IsLogMoveField.gauge`: smaller domains and `G`-transforms
  (`AdF1_movedForm`: the form of the product is covariant).
* `analyticAt_movedForm`, `movedForm_mem_lie`: the form of the product is holomorphic in the two
  fields, and has its values in `𝔤` if they have.

## Implementation notes

* **The conditions are on the bonds of `X` only.**  A pair on `X` is formed over the restriction to
  `X` of a pair on `X' ⊇ X`, whose field of the move is not changed off `X`.  So the equality of
  `𝔄'` with a form fixed off `X`, such as `movedFormOn a X 𝐀 𝔄`, would fail for the restriction of a
  pair by the zero field; the equality at the bonds of `X` holds, and passes to smaller domains.
* **Both clauses are kept.**  For `a‖𝐀‖ + a‖𝔄‖ < log 2` the equation of the exponentials follows
  from the second clause.  Without a bound the series of the logarithm need not converge, and then
  neither clause gives the other one.  The Core states the first; its bounds, which are those of
  `lem:factor-field`, are not among the conditions of a formation.
* `IsMoveField` of `Core/EvaluationPairs.lean` is another notion: the bounds `eq:shift-domain` of
  the field `𝐀` and the function `ψ'` of a step.

## References

* Core `def:evaluation-pairs`, `lem:factor-field`, `lem:product`.
-/

@[expose] public section

open Finset Complex

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The field of the move of a formation** (Core `def:evaluation-pairs`: "the field of the move
`𝔄'` with `e^{ia₀𝔄'} = e^{ia₀𝐀} e^{ia₀𝔄}` on every bond"): on the bonds of `X`, the exponential
of `𝔄'` is the exponential of the field `𝐀` of the formation times that of the field of the move
`𝔄` of the pair over which it is formed. -/
def IsMoveFieldProduct {n : ℕ} [NeZero n] (a : ℂ) (X : Finset (Site n)) (A 𝔄 𝔄' : Form1 N n) :
    Prop :=
  ∀ b ∈ bondsIn X,
    expU ((I * a) • 𝔄' b.1 b.2) = expU ((I * a) • A b.1 b.2) * expU ((I * a) • 𝔄 b.1 b.2)

/-- With the zero field the field of the move is unchanged. -/
theorem isMoveFieldProduct_zero {n : ℕ} [NeZero n] (a : ℂ) (X : Finset (Site n))
    (𝔄 : Form1 N n) : IsMoveFieldProduct a X 0 𝔄 𝔄 := fun b _ ↦ by
  rw [show (0 : Form1 N n) b.1 b.2 = 0 from rfl, smul_zero]
  ext1
  simp

/-- **The field of the move of a formation exists for small fields**: `𝔄' = movedForm a 𝐀 𝔄` if
`a‖𝐀‖ + a‖𝔄‖ < log 2` on the bonds of `X`. -/
theorem isMoveFieldProduct_movedForm {n : ℕ} [NeZero n] {a : ℝ} (ha : 0 < a) {X : Finset (Site n)}
    {A 𝔄 : Form1 N n} (h : ∀ b ∈ bondsIn X, a * ‖A b.1 b.2‖ + a * ‖𝔄 b.1 b.2‖ < Real.log 2) :
    IsMoveFieldProduct a X A 𝔄 (movedForm a A 𝔄) := fun b hb ↦ by
  have ha' : (a : ℂ) ≠ 0 := ofReal_ne_zero.2 ha.ne'
  have hn (B : Mat) : ‖(a : ℂ) • B‖ = a * ‖B‖ := by
    rw [norm_smul, norm_real, Real.norm_of_nonneg ha.le]
  ext1
  rw [Units.val_mul, expU_val, expU_val, expU_val, movedForm_apply, smul_smul, mul_assoc,
    mul_inv_cancel₀ ha', mul_one, mul_smul, mul_smul]
  exact exp_I_psi (by rw [hn, hn]; exact h b hb)

/-- **The form of the product is holomorphic in the two fields**, at a bond where they are small. -/
theorem analyticAt_movedForm {n : ℕ} {a : ℝ} (ha : 0 < a) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {A 𝔄 : E → Form1 N n} {t₀ : E} {μ : Fin 4} {x : Site n}
    (hA : AnalyticAt ℂ (fun t ↦ A t μ x) t₀) (h𝔄 : AnalyticAt ℂ (fun t ↦ 𝔄 t μ x) t₀)
    (h : a * ‖A t₀ μ x‖ + a * ‖𝔄 t₀ μ x‖ < Real.log 2) :
    AnalyticAt ℂ (fun t ↦ movedForm a (A t) (𝔄 t) μ x) t₀ := by
  have hn (B : Mat) : ‖(a : ℂ) • B‖ = a * ‖B‖ := by
    rw [norm_smul, norm_real, Real.norm_of_nonneg ha.le]
  have hpsi := analyticOnNhd_psi ((a : ℂ) • A t₀ μ x, (a : ℂ) • 𝔄 t₀ μ x)
    (by rw [Set.mem_ofPred_eq, hn, hn]; exact h)
  have hc {B : E → Form1 N n} (hB : AnalyticAt ℂ (fun t ↦ B t μ x) t₀) :
      AnalyticAt ℂ (fun t ↦ (a : ℂ) • B t μ x) t₀ := hB.fun_const_smul
  have key : AnalyticAt ℂ (fun t ↦ psi ((a : ℂ) • A t μ x) ((a : ℂ) • 𝔄 t μ x)) t₀ :=
    hpsi.comp₂ (hc hA) (hc h𝔄)
  exact key.fun_const_smul

/-- The form of the product has its values in `𝔤` where the two fields have and are small. -/
theorem movedForm_mem_lie {n : ℕ} {G : GaugeGroup N} (hG : G.LieInput) {a : ℝ} (ha : 0 < a)
    {A 𝔄 : Form1 N n} {μ : Fin 4} {x : Site n} (hA : A μ x ∈ G.lie) (h𝔄 : 𝔄 μ x ∈ G.lie)
    (h : a * ‖A μ x‖ + a * ‖𝔄 μ x‖ < 1 / 10) : movedForm a A 𝔄 μ x ∈ G.lie := by
  rw [movedForm_apply, ← ofReal_inv]
  refine G.smul_mem_lie
    (psi_mem_lie_of_lieInput hG (G.smul_mem_lie hA a) (G.smul_mem_lie h𝔄 a) ?_) _
  simpa only [norm_smul, norm_real, Real.norm_of_nonneg ha.le] using h

/-- **The canonical field of the move of a formation on `X`** (Core `def:evaluation-pairs`, "the
field of the move `𝔄'` with `e^{ia₀𝔄'} = e^{ia₀𝐀}e^{ia₀𝔄}` on every bond", by the logarithm of
`lem:factor-field`): the form `movedForm a 𝐀 𝔄` at the bonds of `X`, and zero off them.  The fields
of a formation are arbitrary off the bonds of `X`, where the logarithm need not be defined. -/
def movedFormOn {n : ℕ} [NeZero n] (a : ℝ) (X : Finset (Site n)) (A 𝔄 : Form1 N n) : Form1 N n :=
  fun μ x ↦ if (μ, x) ∈ bondsIn X then movedForm a A 𝔄 μ x else 0

/-- At the bonds of `X` the canonical field of the move is the form of the product. -/
theorem movedFormOn_of_mem {n : ℕ} [NeZero n] {a : ℝ} {X : Finset (Site n)} (A 𝔄 : Form1 N n)
    {μ : Fin 4} {x : Site n} (hb : (μ, x) ∈ bondsIn X) :
    movedFormOn a X A 𝔄 μ x = movedForm a A 𝔄 μ x :=
  ite_eq_left hb

/-- Off the bonds of `X` the canonical field of the move is zero. -/
theorem movedFormOn_of_notMem {n : ℕ} [NeZero n] {a : ℝ} {X : Finset (Site n)} (A 𝔄 : Form1 N n)
    {μ : Fin 4} {x : Site n} (hb : (μ, x) ∉ bondsIn X) : movedFormOn a X A 𝔄 μ x = 0 :=
  ite_eq_right hb

/-! ### The field of the move as a logarithm -/

section Log

variable {n : ℕ} [NeZero n] {a : ℝ} {X Y : Finset (Site n)} {A 𝔄 𝔄' : Form1 N n}

/-- **The field of the move of a formation, as the Core forms it** (Core `def:evaluation-pairs`,
`lem:factor-field`(ii)): on the bonds of `X`, `e^{ia𝔄'} = e^{ia𝐀}e^{ia𝔄}`, and `𝔄'` is the logarithm
`a⁻¹Ψ(a𝐀, a𝔄)` of the product. -/
structure IsLogMoveField (a : ℝ) (X : Finset (Site n)) (A 𝔄 𝔄' : Form1 N n) : Prop where
  /-- The equation of the exponentials. -/
  product : IsMoveFieldProduct a X A 𝔄 𝔄'
  /-- The field is the logarithm of the product. -/
  eq_movedForm : ∀ b ∈ bondsIn X, 𝔄' b.1 b.2 = movedForm a A 𝔄 b.1 b.2

/-- **For small fields the condition is the equality with the logarithm.** -/
theorem isLogMoveField_iff_of_small (ha : 0 < a)
    (h : ∀ b ∈ bondsIn X, a * ‖A b.1 b.2‖ + a * ‖𝔄 b.1 b.2‖ < Real.log 2) :
    IsLogMoveField a X A 𝔄 𝔄' ↔ ∀ b ∈ bondsIn X, 𝔄' b.1 b.2 = movedForm a A 𝔄 b.1 b.2 :=
  ⟨IsLogMoveField.eq_movedForm, fun h' ↦ ⟨fun b hb ↦ by
    rw [h' b hb]
    exact isMoveFieldProduct_movedForm ha h b hb, h'⟩⟩

/-- **The canonical field of the move is a field of the move** for small fields. -/
theorem isLogMoveField_movedFormOn (ha : 0 < a)
    (h : ∀ b ∈ bondsIn X, a * ‖A b.1 b.2‖ + a * ‖𝔄 b.1 b.2‖ < Real.log 2) :
    IsLogMoveField a X A 𝔄 (movedFormOn a X A 𝔄) :=
  (isLogMoveField_iff_of_small ha h).2 fun _ hb ↦ movedFormOn_of_mem A 𝔄 hb

/-- The zero field is a field of the move of the zero fields. -/
theorem isLogMoveField_zero (a : ℝ) (X : Finset (Site n)) :
    IsLogMoveField a X (0 : Form1 N n) 0 0 :=
  ⟨isMoveFieldProduct_zero _ X 0, fun b _ ↦ by
    have h0 : ‖(0 : Mat)‖ < 1 / 4 := by simp
    simp [movedForm_apply, psi_zero_left h0]⟩

omit [NeZero n] in
/-- The transform of the zero field is zero. -/
@[simp]
theorem AdF1_zero (u : Site n → GLN) : AdF1 u (0 : Form1 N n) = 0 := by
  funext μ x
  simp [AdF1, Ad]

omit [NeZero n] in
/-- The form of the product is covariant under the gauge transformations. -/
theorem AdF1_movedForm (u : Site n → GLN) (A B : Form1 N n) :
    AdF1 u (movedForm a A B) = movedForm a (AdF1 u A) (AdF1 u B) := by
  have hs (c : ℂ) (w : GLN) (B : Mat) : c • Ad w B = Ad w (c • B) := by simp [Ad]
  funext μ x
  simp only [AdF1, movedForm_apply, hs, ← Ad_psi]

namespace IsLogMoveField

/-- The condition passes to smaller domains. -/
theorem mono (h : IsLogMoveField a Y A 𝔄 𝔄') (hXY : X ⊆ Y) : IsLogMoveField a X A 𝔄 𝔄' :=
  ⟨fun b hb ↦ h.product b (bondsIn_mono hXY hb), fun b hb ↦ h.eq_movedForm b (bondsIn_mono hXY hb)⟩

/-- **A field of the move is a field of the move of the zero field over itself**, without a bound:
it is the logarithm of its own exponential. -/
theorem zero_left (h : IsLogMoveField a X A 𝔄 𝔄') : IsLogMoveField a X 0 𝔄' 𝔄' := by
  refine ⟨isMoveFieldProduct_zero _ X 𝔄', fun b hb ↦ ?_⟩
  have e := congrArg Units.val (h.product b hb)
  simp only [Units.val_mul, expU_val, mul_smul] at e
  conv_lhs => rw [h.eq_movedForm b hb]
  rw [movedForm_apply, movedForm_apply, psi_eq_Log, psi_eq_Log, e]
  simp

/-- The condition is covariant under the gauge transformations. -/
theorem gauge (h : IsLogMoveField a X A 𝔄 𝔄') (u : Site n → GLN) :
    IsLogMoveField a X (AdF1 u A) (AdF1 u 𝔄) (AdF1 u 𝔄') := by
  have hs (c : ℂ) (w : GLN) (B : Mat) : c • Ad w B = Ad w (c • B) := by simp [Ad]
  refine ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · simp only [AdF1, hs, ← expU_conj, h.product b hb]
    group
  · rw [← AdF1_movedForm, AdF1, AdF1, h.eq_movedForm b hb]

end IsLogMoveField

end Log

end CoreLean.WilsonLoop
