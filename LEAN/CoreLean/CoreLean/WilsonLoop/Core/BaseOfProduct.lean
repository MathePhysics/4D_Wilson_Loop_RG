module

public import CoreLean.WilsonLoop.Core.ConstructionPairs
public import CoreLean.WilsonLoop.Core.MovedPairConfig
public import CoreLean.WilsonLoop.GaugeGroup.TwistFunction

/-!
# The base of a pair which is formed over another one

Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) `def:evaluation-pairs`: in the formations (iii)–(v)
the configuration of the new pair is `e^{ia₀𝐀}𝐔`, and its field of the move is `𝔄'` with
`e^{ia₀𝔄'} = e^{ia₀𝐀}e^{ia₀𝔄}`.  So its base `e^{-ia₀𝔄'}e^{ia₀𝐀}𝐔 = e^{-ia₀𝔄}𝐔` is that of the pair
over which it is formed, and the condition (E4) of the current of the base, which the kinds (iv) and
(v) ask, passes from the pair to the new one. This is the first step in the proof of
`lem:base-current`(iii), “the pair has the base of `P'`”.

## Main statements

* `PairOn.eqOnBondsIn_base`: the bases agree on the bonds of `X`.
* `HasBaseCurrentConditions.of_isMoveFieldProduct`: (E4) for the current of the base of the new
  pair.
* `isMoveFieldProduct_movedForm`: the field of the move exists for small fields.
* `movedFormOn a X 𝐀 𝔄`: the canonical field of the move, the logarithm of `e^{ia𝐀}e^{ia𝔄}` on the
  bonds of `X` and zero off them; `isMoveFieldProduct_movedFormOn`.
* `analyticAt_movedForm`, `movedForm_mem_lie`: the form of the product is holomorphic in the two
  fields, and has its values in `𝔤` if they have.

## References

* Core `def:evaluation-pairs`, `lem:base-current`.
-/

@[expose] public section

open Finset Complex

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open LatticePaths

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The base is unchanged by a formation** (Core `def:evaluation-pairs`): for
`𝐔' = e^{ia𝐀}𝐔` and `e^{ia𝔄'} = e^{ia𝐀}e^{ia𝔄}` on the bonds of `X`, the configurations
`e^{-ia𝔄'}𝐔'` and `e^{-ia𝔄}𝐔` agree there. -/
theorem PairOn.eqOnBondsIn_base {n : ℕ} [NeZero n] {X : Finset (Site n)} {a : ℂ}
    {q q' : PairOn N X} {A 𝔄 𝔄' : Form1 N n}
    (hU : ∀ b, q'.U b = expU ((I * a) • A b.1.1 b.1.2) * q.U b)
    (h𝔄 : IsMoveFieldProduct a X A 𝔄 𝔄') : EqOnBondsIn X (q'.base a 𝔄') (q.base a 𝔄) := by
  intro b hb
  simp only [base, expMul, Pi.neg_apply, smul_neg, toConfig_of_mem _ hb, hU]
  rw [← expU_inv, ← expU_inv, h𝔄 b hb]
  group

section Pair

variable [NeZero N] {C : CubeSystem} {G : GaugeGroup N} {P : PairSpaceParams N C G}
  {Ω : ℕ → Finset (Site C.size)} {bd : LayerBounds} {j : ℕ} {X : Finset (Site C.size)}
  {q q' : PairOn N X} {U : SupportField G X} {A 𝔄 𝔄' : Form1 N C.size}

/-- (E4) reads the second entry at the interior bonds only. -/
theorem HasLayerDivergenceConditions.congr {J J' : bondsIn X → Matrix (Fin N) (Fin N) ℂ}
    (h : HasLayerDivergenceConditions P Ω bd j U J)
    (hJ : ∀ b : bondsIn X, b.1 ∈ innerBondsIn X → J' b = J b) :
    HasLayerDivergenceConditions P Ω bd j U J' :=
  let ⟨F, hF, hs⟩ := h
  ⟨F, { hF with eq := fun b hb ↦ (hJ ⟨b, _⟩ hb).trans (hF.eq b hb) }, hs⟩

/-- **(E4) of the current of the base passes to a pair which is formed over the pair** at the same
scale and on the same domain. This is the first step in the proof of Core
`lem:base-current`(iii), “the pair has the base of `P'`”. -/
theorem HasBaseCurrentConditions.of_isMoveFieldProduct
    (h : HasBaseCurrentConditions P Ω bd j q U 𝔄)
    (hU : ∀ b, q'.U b = expU ((I * C.spacing 0) • A b.1.1 b.1.2) * q.U b)
    (h𝔄 : IsMoveFieldProduct (C.spacing 0) X A 𝔄 𝔄') :
    HasBaseCurrentConditions P Ω bd j q' U 𝔄' :=
  HasLayerDivergenceConditions.congr (P := P) (U := U) h fun _ hb ↦
    current_congr_of_eqOnBondsIn _ _ (PairOn.eqOnBondsIn_base hU h𝔄) hb

end Pair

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

/-- **The canonical field of the move is a field of the move** for small fields. -/
theorem isMoveFieldProduct_movedFormOn {n : ℕ} [NeZero n] {a : ℝ} (ha : 0 < a)
    {X : Finset (Site n)} {A 𝔄 : Form1 N n}
    (h : ∀ b ∈ bondsIn X, a * ‖A b.1 b.2‖ + a * ‖𝔄 b.1 b.2‖ < Real.log 2) :
    IsMoveFieldProduct a X A 𝔄 (movedFormOn a X A 𝔄) := fun b hb ↦ by
  rw [movedFormOn_of_mem A 𝔄 hb]
  exact isMoveFieldProduct_movedForm ha h b hb

end CoreLean.WilsonLoop
