module

public import CoreLean.WilsonLoop.Core.BondDeviationNorm
public import CoreLean.WilsonLoop.Core.ConstraintLocality
public import CoreLean.WilsonLoop.Core.ZeroCoupling
public import CoreLean.WilsonLoop.GaugeGroup.LogChartAnalytic

/-!
# The deviation of two data at the bonds of the layers in a set

Two data `V`, `V₀` of a sequence of domains deviate by at most `δ` at the bonds of the layers with
both ends in a set `W` of fine sites when `‖V(c) V₀(c)⁻¹ - 1‖ ≤ δ` there (`bondDeviation`, Core
`eq:deviation-test`), the bonds at which the problem on `W` reads the data (Core,
`def:regular-fields`(ii), `def:support`(ii)).  For `δ ≤ r_G` such data are `V = e^{iB} V₀` with
`B = (1/i) log(V V₀⁻¹)` and `‖B‖ ≤ (π/2) δ` (Core, `lem:logarithm`(ii)); conversely `e^{iB} V₀`
deviates from `V₀` by at most `‖B‖` (`lem:logarithm`(i)).  These are the functions `B` of
`thm:background-field`(iii), `lem:localised-background`, `lem:step-plaquettes` and
`lem:join-plaquettes`.

## Main definitions

* `CoreLean.WilsonLoop.Data.DeviationOnLayersLe`: the data `V` deviate from the data `V₀` by at
  most `δ` at the bonds of the layers with both ends in `W`.

## Main statements

* `CoreLean.WilsonLoop.Data.DeviationOnLayersLe.trans`: the triangle inequality of the deviations.
* `CoreLean.WilsonLoop.Data.DeviationOnLayersLe.exists_eqOnLayers_expMul`,
  `CoreLean.WilsonLoop.Data.deviationOnLayersLe_expMul`: data within `δ ≤ r_G` of `V₀` are
  `e^{iB} V₀` at the bonds of the layers in `W`, with `‖B‖_∞ ≤ (π/2) δ` (`lem:logarithm`(ii)); the
  data `e^{iB} V₀` are within `‖B‖` of `V₀`.
* `CoreLean.WilsonLoop.Data.DeviationOnLayersLe.exists_eqOnLayers_expMul_bondDeviation`: the same
  function `B` with the bound `‖B(c)‖ ≤ (π/2) ‖V(c) V₀(c)⁻¹ - 1‖` bond by bond, vanishing off the
  bonds with both ends in `W`.
* `CoreLean.WilsonLoop.Data.EqOnLayers.expMul_mask`: `B` may be taken `0` where the data agree.

## Implementation notes

`Data.DeviationOnLayersLe` with its lemmas belongs next to `Data.EqOnLayers`
(`Core/ConstraintLocality.lean`) and `bondDeviation` (`Core/DeviationTest.lean`); it has a file of
its own to spare the many dependents of those files a rebuild.  The file is light:
`thm:background-field`(iii) (`Core/RegularDataPerturbation.lean`) imports it, and
`lem:step-plaquettes` and `lem:join-plaquettes` use it without importing that heavy file.

## References

* Core `eq:deviation-test`, `lem:logarithm`, `def:regular-fields`, `def:support`.
-/

@[expose] public section

open Finset
open scoped ENNReal Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup

variable {N : ℕ} {G : GaugeGroup N} {r : ℝ} {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### Data near other data -/

/-- **The data `V` deviate from the data `V₀` by at most `δ` at the bonds of the layers in `W`**:
`‖V(c) V₀(c)⁻¹ - 1‖ ≤ δ` (`bondDeviation`) at the bonds `c` of the layers of `D` with both ends
in `W`, the bonds at which the problem on `W` reads the data (Core, `def:regular-fields`(ii),
`def:support`(ii)).  For `δ = 0` the data agree there (`Data.EqOnLayers`).  Such data are
`e^{iB} V₀` with `‖B‖_∞ ≤ (π/2) δ` at these bonds, for `δ ≤ r_G` (`lem:logarithm`(ii),
`Data.DeviationOnLayersLe.exists_eqOnLayers_expMul`), and the data `e^{iB} V₀` deviate from `V₀`
by at most `‖B‖_∞` (`Data.deviationOnLayersLe_expMul`). -/
def Data.DeviationOnLayersLe (D : DomainSeq S e he R) (W : Finset (Site S.size))
    (V V₀ : Data G S) (δ : ℝ) : Prop :=
  ∀ j (hj : j ≤ S.k), ∀ b ∈ D.layerBonds j hj, (S.cells j hj).centre b.2 ∈ W →
    (S.cells j hj).centre (b.2 + unit _ b.1) ∈ W →
    bondDeviation (V j) (V₀ j) b ≤ ENNReal.ofReal δ

section DeviationOnLayersLe

variable {D : DomainSeq S e he R} {W W' : Finset (Site S.size)} {V V₁ V₀ : Data G S} {δ δ' : ℝ}

/-- The bound `δ ≥ 0` in terms of the real numbers `‖V(c) V₀(c)⁻¹ - 1‖`
(`bondDeviation_le_ofReal_iff`). -/
theorem Data.deviationOnLayersLe_iff (hδ : 0 ≤ δ) :
    V.DeviationOnLayersLe D W V₀ δ ↔
      ∀ j (hj : j ≤ S.k), ∀ b ∈ D.layerBonds j hj, (S.cells j hj).centre b.2 ∈ W →
        (S.cells j hj).centre (b.2 + unit _ b.1) ∈ W →
        ‖(((V j b.1 b.2 * (V₀ j b.1 b.2)⁻¹ : G.carrier) : GLN) : Mat) - 1‖ ≤ δ :=
  forall₄_congr fun _ _ _ _ ↦ forall₂_congr fun _ _ ↦ bondDeviation_le_ofReal_iff hδ

/-- Data which agree at the bonds of the layers with both ends in `W` deviate by `0` there. -/
theorem Data.EqOnLayers.deviationOnLayersLe (h : V.EqOnLayers D W V₀) :
    V.DeviationOnLayersLe D W V₀ δ :=
  fun j hj b hb h₁ h₂ ↦ by
    rw [bondDeviation_congr (h.layer j hj b hb h₁ h₂) rfl, bondDeviation_self]
    exact zero_le

/-- **The data `e^{iB} V₀` deviate from `V₀` by at most `‖B‖`** (Core, `lem:logarithm`(i):
`‖e^{iB} - 1‖ ≤ ‖B‖`): if `‖B‖ ≤ δ` at the bonds of the layers with both ends in `W`, the data
`e^{iB} V₀` (`Data.expMul`) deviate from `V₀` by at most `δ` there.  The converse, for `δ ≤ r_G`,
is `Data.DeviationOnLayersLe.exists_eqOnLayers_expMul`. -/
theorem Data.deviationOnLayersLe_expMul (hG : G.LieInput)
    {B : (j : ℕ) → Fin 4 × Site (S.cellNum j) → LieSpace hG} (V₀ : Data G S)
    (hB : ∀ j (hj : j ≤ S.k), ∀ b ∈ D.layerBonds j hj, (S.cells j hj).centre b.2 ∈ W →
      (S.cells j hj).centre (b.2 + unit _ b.1) ∈ W → ‖LieSpace.val (B j b)‖ ≤ δ) :
    (Data.expMul hG B V₀).DeviationOnLayersLe D W V₀ δ := fun j hj b hb h₁ h₂ ↦ by
  have e : Data.expMul hG B V₀ j b.1 b.2 =
      LieSpace.expChart ((1 : ℝ) • B j b) * V₀ j b.1 b.2 := by
    rw [one_smul]
    rfl
  refine (bondDeviation_le_of_apply_eq_expChart_mul e).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [abs_one, one_mul]
  exact hB j hj b hb h₁ h₂

/-- Data which agree on the layers agree there after the multiplication with `e^{iB}`. -/
theorem Data.EqOnLayers.expMul {V' : Data G S} (h : V.EqOnLayers D W V') (hG : G.LieInput)
    (B : (j : ℕ) → Fin 4 × Site (S.cellNum j) → LieSpace hG) :
    (Data.expMul hG B V).EqOnLayers D W (Data.expMul hG B V') :=
  ⟨fun j hj b hb h₁ h₂ ↦ by
    rw [Data.expMul_apply, Data.expMul_apply, h.layer j hj b hb h₁ h₂]⟩

/-- **The function `B` may be taken `0` where the data agree** (Core, the proof of
`lem:localised-background`, "so `B = 0` there"): if `V = e^{iB}V₀` on the layers in `W`, and
`V = V₀` at the bonds without the property `P`, then `V = e^{iB'}V₀` with `B' = B` at the bonds with
the property `P` and `B' = 0` at the others. -/
theorem Data.EqOnLayers.expMul_mask {hG : G.LieInput}
    {B : (j : ℕ) → Fin 4 × Site (S.cellNum j) → LieSpace hG}
    (h : V.EqOnLayers D W (Data.expMul hG B V₀)) (P : (j : ℕ) → Fin 4 × Site (S.cellNum j) → Prop)
    [∀ j b, Decidable (P j b)]
    (hP : ∀ j (hj : j ≤ S.k), ∀ b ∈ D.layerBonds j hj, (S.cells j hj).centre b.2 ∈ W →
      (S.cells j hj).centre (b.2 + unit _ b.1) ∈ W → ¬ P j b → V j b.1 b.2 = V₀ j b.1 b.2) :
    V.EqOnLayers D W (Data.expMul hG (fun j b ↦ if P j b then B j b else 0) V₀) :=
  ⟨fun j hj b hb h₁ h₂ ↦ by
    by_cases hPb : P j b
    · rw [h.layer j hj b hb h₁ h₂, Data.expMul_apply, Data.expMul_apply, ite_eq_left hPb]
    · rw [hP j hj b hb h₁ h₂ hPb, Data.expMul_apply, ite_eq_right hPb, LieSpace.expChart_zero,
        one_mul]⟩

namespace Data.DeviationOnLayersLe

/-- The bound is monotone in `δ` and antitone in the set. -/
theorem mono (h : V.DeviationOnLayersLe D W V₀ δ) (hδ : δ ≤ δ') (hW : W' ⊆ W) :
    V.DeviationOnLayersLe D W' V₀ δ' :=
  fun j hj b hb h₁ h₂ ↦ (h j hj b hb (hW h₁) (hW h₂)).trans (ENNReal.ofReal_le_ofReal hδ)

/-- The deviation is symmetric in the two data (`bondDeviation_comm`). -/
theorem symm (h : V.DeviationOnLayersLe D W V₀ δ) : V₀.DeviationOnLayersLe D W V δ :=
  fun j hj b hb h₁ h₂ ↦ (bondDeviation_comm (V₀ j) (V j) b).trans_le (h j hj b hb h₁ h₂)

/-- **The triangle inequality of the deviations** (`bondDeviation_le_add`): if `V` deviates from
`V₁` by at most `δ ≥ 0` and `V₁` from `V₀` by at most `δ' ≥ 0`, at the bonds of the layers with
both ends in `W`, then `V` deviates from `V₀` by at most `δ + δ'` there. -/
theorem trans (h : V.DeviationOnLayersLe D W V₁ δ) (h' : V₁.DeviationOnLayersLe D W V₀ δ')
    (hδ : 0 ≤ δ) (hδ' : 0 ≤ δ') : V.DeviationOnLayersLe D W V₀ (δ + δ') :=
  fun j hj b hb h₁ h₂ ↦ (bondDeviation_le_add (V j) (V₁ j) (V₀ j) b).trans
    ((add_le_add (h j hj b hb h₁ h₂) (h' j hj b hb h₁ h₂)).trans_eq
      (ENNReal.ofReal_add hδ hδ').symm)

/-- **Data near the data `V₀` are `e^{iB} V₀`, with the bound of `B` bond by bond** (Core,
`lem:logarithm`(ii)): if the data `V` deviate from `V₀` by at most `0 ≤ δ ≤ r_G` at the bonds of the
layers with both ends in `W`, there is a function `B` on the bonds with values in `𝔤` such that
`V = e^{iB} V₀` at these bonds, and `‖B(c)‖ ≤ (π/2) ‖V(c) V₀(c)⁻¹ - 1‖` at every bond `c`:
`B = (1/i) log(V V₀⁻¹)` at these bonds (`LieSpace.logChart`), and `B = 0` at the others. -/
theorem exists_eqOnLayers_expMul_bondDeviation (h : V.DeviationOnLayersLe D W V₀ δ)
    (hr : G.IsLogRadius r) (hG : G.LieInput) (hδ : 0 ≤ δ) (hδr : δ ≤ r) :
    ∃ B : (j : ℕ) → Fin 4 × Site (S.cellNum j) → LieSpace hG,
      V.EqOnLayers D W (Data.expMul hG B V₀) ∧
        (∀ j b, ‖LieSpace.val (B j b)‖ ≤ Real.pi / 2 * δ) ∧
        (∀ j b, ‖LieSpace.val (B j b)‖ ≤ Real.pi / 2 * (bondDeviation (V j) (V₀ j) b).toReal) ∧
        ∀ j (hj : j ≤ S.k) b, ¬ ((S.cells j hj).centre b.2 ∈ W ∧
          (S.cells j hj).centre (b.2 + unit _ b.1) ∈ W) → B j b = 0 := by
  classical
  rw [Data.deviationOnLayersLe_iff hδ] at h
  let B : (j : ℕ) → Fin 4 × Site (S.cellNum j) → LieSpace hG := fun j b ↦
    if ∃ hj : j ≤ S.k, b ∈ D.layerBonds j hj ∧ (S.cells j hj).centre b.2 ∈ W ∧
        (S.cells j hj).centre (b.2 + unit _ b.1) ∈ W then
      LieSpace.logChart hG (V j b.1 b.2 * (V₀ j b.1 b.2)⁻¹) else 0
  have hB : ∀ j (hj : j ≤ S.k), ∀ b ∈ D.layerBonds j hj, (S.cells j hj).centre b.2 ∈ W →
      (S.cells j hj).centre (b.2 + unit _ b.1) ∈ W →
      B j b = LieSpace.logChart hG (V j b.1 b.2 * (V₀ j b.1 b.2)⁻¹) := fun j hj b hb h₁ h₂ ↦ by
    have hcond : ∃ hj : j ≤ S.k, b ∈ D.layerBonds j hj ∧ (S.cells j hj).centre b.2 ∈ W ∧
        (S.cells j hj).centre (b.2 + unit _ b.1) ∈ W := ⟨hj, hb, h₁, h₂⟩
    simp only [B, hcond, ↓reduceIte]
  have key : ∀ j b, ‖LieSpace.val (B j b)‖ ≤
      Real.pi / 2 * min δ (bondDeviation (V j) (V₀ j) b).toReal := fun j b ↦ by
    by_cases hcond : ∃ hj : j ≤ S.k, b ∈ D.layerBonds j hj ∧ (S.cells j hj).centre b.2 ∈ W ∧
        (S.cells j hj).centre (b.2 + unit _ b.1) ∈ W
    · obtain ⟨hj, hb, h₁, h₂⟩ := hcond
      rw [hB j hj b hb h₁ h₂]
      have hd := h j hj b hb h₁ h₂
      refine (LieSpace.norm_val_logChart_le hG hr (hd.trans hδr)).trans
        (mul_le_mul_of_nonneg_left (le_min hd (by
          rw [bondDeviation_eq_ofReal, ENNReal.toReal_ofReal (norm_nonneg _)])) (by positivity))
    · simp only [B, hcond, ↓reduceIte, map_zero, norm_zero]
      have := le_min hδ (ENNReal.toReal_nonneg (a := bondDeviation (V j) (V₀ j) b))
      positivity
  refine ⟨B, ⟨fun j hj b hb h₁ h₂ ↦ ?_⟩,
    fun j b ↦ (key j b).trans (by gcongr; exact min_le_left _ _),
    fun j b ↦ (key j b).trans (by gcongr; exact min_le_right _ _),
    fun j hj b hb ↦ ite_eq_right fun ⟨_, _, h⟩ ↦ hb h⟩
  have e : Data.expMul hG B V₀ j b.1 b.2 = LieSpace.expChart (B j b) * V₀ j b.1 b.2 := rfl
  rw [e, hB j hj b hb h₁ h₂,
    LieSpace.expChart_logChart hG hr ((h j hj b hb h₁ h₂).trans hδr), inv_mul_cancel_right]

/-- **Data near the data `V₀` are `e^{iB} V₀`** (Core, `lem:logarithm`(ii); the proof of
`lem:localised-background`, "the function `B`"): if the data `V` deviate from `V₀` by at most
`0 ≤ δ ≤ r_G` at the bonds of the layers with both ends in `W`, there is a function `B` on the
bonds with values in `𝔤` and `‖B‖_∞ ≤ (π/2) δ` such that `V = e^{iB} V₀` at these bonds
(`exists_eqOnLayers_expMul_bondDeviation`).  The converse is `Data.deviationOnLayersLe_expMul`. -/
theorem exists_eqOnLayers_expMul (h : V.DeviationOnLayersLe D W V₀ δ) (hr : G.IsLogRadius r)
    (hG : G.LieInput) (hδ : 0 ≤ δ) (hδr : δ ≤ r) :
    ∃ B : (j : ℕ) → Fin 4 × Site (S.cellNum j) → LieSpace hG,
      V.EqOnLayers D W (Data.expMul hG B V₀) ∧
        ∀ j b, ‖LieSpace.val (B j b)‖ ≤ Real.pi / 2 * δ :=
  let ⟨B, hB, hn, _, _⟩ := h.exists_eqOnLayers_expMul_bondDeviation hr hG hδ hδr
  ⟨B, hB, hn⟩

end Data.DeviationOnLayersLe

end DeviationOnLayersLe

end CoreLean.WilsonLoop
