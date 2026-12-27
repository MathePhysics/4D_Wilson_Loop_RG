module

public import CoreLean.RetainedBackgroundMovedDataRegular
public import CoreLean.WilsonLoop.Core.AveragesRegularData
public import CoreLean.WilsonLoop.Core.BackgroundFieldAnalytic
public import CoreLean.WilsonLoop.Core.BondDeviationNorm
public import CoreLean.WilsonLoop.Core.CentralBondPlaquettes
public import CoreLean.WilsonLoop.Core.PlaquetteCells
public import CoreLean.WilsonLoop.Core.RegularDataLayers
public import CoreLean.WilsonLoop.Core.SupportBridge
public import CoreLean.WilsonLoop.GaugeGroup.LogChartAnalytic

/-!
# Data near regular data on a support are regular — `thm:background-field`(iii)

Core `thm:background-field`(iii) (`Continuum Limit Drafts/BALABAN_CORE.tex`) includes the
regularity of the moved data: if the data `V₀` are regular with the constant `ε₁` and `B` is a
function on the bonds of the layers with values in `𝔤` and `‖B‖_∞ ≤ ε₁`, then the data
`V_B = e^{iB} V₀` are regular with the constant `C'_d ε₁`; the theorem holds on a support
(`thm:support`).  This file states it for our data on a support
(`exists_isRegularData_expMul`), from upstream's
`CoreLean.RetainedVariational.retained_background_moved_data_regular_on`, and in the form which
does not name `B`: data which deviate by at most `ε₁` from data regular with `ε₁`, on the bonds of
the layers with both ends in the support, are regular with the constant `C ε₁`
(`exists_isRegularData_of_deviationOnLayersLe`).

The second form rests on the locality of the regularity: on a support, the regularity reads the
data on the bonds of the layers with both ends in the support only
(`Data.EqOnLayers.isRegularData_iff`, in `Core/RegularDataLayers.lean`), as the constraints
`𝔙_W(V)` do (`DomainSeq.ContainsLayerBlocks.fieldsWithData_congr`).

## Main definitions

* `CoreLean.WilsonLoop.Data.DeviationOnLayersLe`: the data `V` deviate from the data `V₀` by at
  most `δ` at the bonds of the layers with both ends in `W`.

## Main statements

* `CoreLean.WilsonLoop.DomainSeq.Support.isWide`: the closed union of the cells of a support for
  `R₂ > 5` is upstream's wide domain.
* `CoreLean.WilsonLoop.exists_isRegularData_expMul`: **`thm:background-field`(iii), the
  regularity of `V_B`**, on a support.
* `CoreLean.WilsonLoop.Data.DeviationOnLayersLe.trans`: the triangle inequality of the deviations.
* `CoreLean.WilsonLoop.Data.DeviationOnLayersLe.exists_eqOnLayers_expMul`,
  `CoreLean.WilsonLoop.Data.deviationOnLayersLe_expMul`: data within `δ ≤ r_G` of `V₀` are
  `e^{iB} V₀` at the bonds of the layers in the support, with `‖B‖_∞ ≤ (π/2) δ`
  (`lem:logarithm`(ii)); the data `e^{iB} V₀` are within `‖B‖` of `V₀`.
* `CoreLean.WilsonLoop.Data.DeviationOnLayersLe.exists_eqOnLayers_expMul_bondDeviation`: the same
  function `B` with the bound `‖B(c)‖ ≤ (π/2) ‖V(c) V₀(c)⁻¹ - 1‖` bond by bond, vanishing off the
  bonds with both ends in the support.
* `CoreLean.WilsonLoop.Data.EqOnLayers.expMul_mask`: `B` may be taken `0` where the data agree.
* `CoreLean.WilsonLoop.exists_isRegularData_of_deviationOnLayersLe`: data near regular data are
  regular.
* `CoreLean.WilsonLoop.IsRegularData.add_four_mul_of_bondDeviation_le`: regular data, moved by at
  most `t` on the bonds of the last layer, are regular with `a + 4 t`.

## Implementation notes

* **The sets.**  The two theorems are stated for the supports `DomainSeq.Support` with `M₁ ≥ L` and
  `R₂ > 5`: upstream's theorem asks for its wide domains `SeqDom.IsWide` (the points within `5 a₁`
  of `Ω₁`), and the bridge to upstream's regular data (`DomainSeq.Support.isRegularData_iff`) for a
  union of cells of `T^{(1)}`.  The torus is such a support (`DomainSeq.Support.univ`).
* **`DomainSeq.Support.isWide`** is upstream's
  `CoreLean.RetainedSmallField.isWide_of_wideCollar` (`CoreLean/LP5k.lean`) for our supports,
  restated with its short argument to avoid importing `LP5k`, a file of the chain of
  `lem:layer-pair` which the modules of the variational problem do not import.
* **The place of the lemmas.**  `Data.DeviationOnLayersLe` with its lemmas belongs next to
  `Data.EqOnLayers` (`Core/ConstraintLocality.lean`) and `bondDeviation`
  (`Core/DeviationTest.lean`); they are here to spare the many dependents of those files a rebuild.
* **The constants.**  The thresholds and constants depend on `G`, `r_G` and `L` only.  The Core
  has `‖B‖_∞ ≤ C_d ε₁` with `C_d ≤ 1`; upstream's statement and these take `‖B‖_∞ ≤ ε₁`.

## References

* Core `thm:background-field`(iii), `thm:support`, `def:regular-data`, `def:support`,
  `lem:logarithm`(ii), `lem:average`(ii).
-/

@[expose] public section

open Finset
open scoped ENNReal Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {S : Scales} {e : ℕ}
  {he : e ≤ S.mT} {R : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### The supports are upstream's wide domains -/

/-- **A support for `R₂ > 5` is upstream's wide domain** (`def:support`): the closed union of the
cells of a support for `M₁ = L^{eM₁}` and `R₂ > 5` contains the points of the torus within the
distance `5 a₁` of `Ω₁` (`CoreLean.Lattices.SeqDom.IsWide`), by its collar of the width
`5 M₁ a₁` (`DomainSeq.Support.retainedSupportWideCollar`). -/
theorem DomainSeq.Support.isWide [NeZero R] {D : DomainSeq S e he R} {eM₁ : ℕ}
    {heM₁ : eM₁ ≤ S.mT + S.k} {R₂ : ℕ} (W : D.Support eM₁ heM₁ R₂) (hR₂ : 5 < R₂) :
    D.toSeqDom.IsWide (S.toTorus W.sites) := by
  refine Or.inr fun z ⟨y, hy, hd⟩ ↦ ?_
  by_contra hz
  have h₁ := W.retainedSupportWideCollar hR₂ z hz y hy
  have hsp : 0 < Lattices.sp S.L S.k 1 := Lattices.sp_pos S.L_pos 1
  have hLm : (1 : ℝ) ≤ (S.L : ℝ) ^ eM₁ := one_le_pow₀ (by exact_mod_cast S.L_pos)
  have h₂ : 5 * Lattices.sp S.L S.k 1 ≤
      ((5 : ℕ) : ℝ) * (S.L : ℝ) ^ eM₁ * Lattices.sp S.L S.k 1 := by
    rw [mul_assoc]
    push_cast
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hsp.le hLm) (by norm_num)
  exact absurd (hd.trans h₂) (not_le.2 h₁)

/-! ### The data `e^{iB} V₀` are regular -/

variable [NeZero N]

/-- **The data `V_B = e^{iB} V₀` are regular** (Core, `thm:background-field`(iii), on a support by
`thm:support`): there are numbers `c > 0` and `C ≥ 5`, depending on `G`, `r_G` and `L` only,
such that for every sequence of domains with the scale factor `L` and `2L ≤ RM`, every support `W`
of it for `M₁ = L^{eM₁} ≥ L` and `R₂ > 5`, all data `V₀` regular on `W` with a constant
`0 ≤ ε₁ ≤ c`, and every function `B` on the bonds with values in `𝔤` and `‖B‖ ≤ ε₁` on the bonds
of the layers with both ends in `W`, the data `e^{iB} V₀` (`Data.expMul`) are regular on `W` with
the constant `C ε₁`.

This is upstream's `CoreLean.RetainedVariational.retained_background_moved_data_regular_on`, read
through `DomainSeq.Support.isRegularData_iff` and `DomainSeq.toLayer_expMul`, for the function
which is `B` on the bonds with both ends in `W` and `0` on the others: the regularity on `W` does
not read these (`Data.EqOnLayers.isRegularData_iff`).  The constant `C` is the Core's `C'_d`. -/
theorem exists_isRegularData_expMul (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ 5 ≤ C ∧ ∀ ⦃S : Scales⦄, S.L = L → ∀ ⦃e : ℕ⦄ ⦃he : e ≤ S.mT⦄ ⦃R : ℕ⦄
      [NeZero R] (D : DomainSeq S e he R), 2 * S.L ≤ R * S.L ^ e →
      ∀ ⦃eM₁ : ℕ⦄ ⦃heM₁ : eM₁ ≤ S.mT + S.k⦄ ⦃R₂ : ℕ⦄ (W : D.Support eM₁ heM₁ R₂), 1 ≤ eM₁ →
      5 < R₂ → ∀ ⦃V₀ : Data G S⦄ ⦃ε₁ : ℝ⦄, 0 ≤ ε₁ → ε₁ ≤ c → IsRegularData hr D W.sites V₀ ε₁ →
      ∀ B : (j : ℕ) → Fin 4 × Site (S.cellNum j) → LieSpace hG,
        (∀ j (hj : j ≤ S.k), ∀ b ∈ D.layerBonds j hj, (S.cells j hj).centre b.2 ∈ W.sites →
          (S.cells j hj).centre (b.2 + unit _ b.1) ∈ W.sites → ‖LieSpace.val (B j b)‖ ≤ ε₁) →
        IsRegularData hr D W.sites (Data.expMul hG B V₀) (C * ε₁) := by
  classical
  obtain ⟨r₀, C, hr₀, hC, h⟩ :=
    RetainedVariational.retained_background_moved_data_regular_on G G.isClosed_mats L
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · exact ⟨1, C, one_pos, hC, fun S hS ↦ absurd hS S.L_pos.ne'⟩
  have hα := avgDomainConst_pos (N := N) hr.pos hL
  have hC₀ : 0 < C := by linarith
  refine ⟨min r₀ (avgDomainConst N r L / C), C, lt_min hr₀ (by positivity), hC, ?_⟩
  intro S hS e he R _ D hRM eM₁ heM₁ R₂ W heM₁1 hR₂ V₀ ε₁ hε hεc hV₀ B hB
  subst hS
  have hε₂ : C * ε₁ ≤ avgDomainConst N r S.L := by
    have := hεc.trans (min_le_right _ _)
    rwa [le_div_iff₀ hC₀, mul_comm] at this
  have hε₁ : ε₁ ≤ avgDomainConst N r S.L := le_trans (by nlinarith) hε₂
  -- `B` on the bonds with both ends in `W`, `0` on the others
  let B' : (j : ℕ) → Fin 4 × Site (S.cellNum j) → LieSpace hG := fun j b ↦
    if ∃ hj : j ≤ S.k, (S.cells j hj).centre b.2 ∈ W.sites ∧
        (S.cells j hj).centre (b.2 + unit _ b.1) ∈ W.sites then B j b else 0
  have heq : (Data.expMul hG B V₀).EqOnLayers D W.sites (Data.expMul hG B' V₀) :=
    ⟨fun j hj b _ h₁ h₂ ↦ by
      have hcond : ∃ hj : j ≤ S.k, (S.cells j hj).centre b.2 ∈ W.sites ∧
          (S.cells j hj).centre (b.2 + unit _ b.1) ∈ W.sites := ⟨hj, h₁, h₂⟩
      simp only [Data.expMul_apply, B', hcond, ↓reduceIte]⟩
  have hB' : ∀ j (hj : j ≤ S.k), ∀ b ∈ D.layerBonds j hj, ‖LieSpace.val (B' j b)‖ ≤ ε₁ := by
    intro j hj b hb
    by_cases hcond : ∃ hj : j ≤ S.k, (S.cells j hj).centre b.2 ∈ W.sites ∧
        (S.cells j hj).centre (b.2 + unit _ b.1) ∈ W.sites
    · rcases id hcond with ⟨_, h₁, h₂⟩
      simp only [B', hcond, ↓reduceIte]
      exact hB j hj b hb h₁ h₂
    · simp only [B', hcond, ↓reduceIte, map_zero, norm_zero]
      exact hε
  rw [heq.isRegularData_iff hRM
    (W.hasCollar (le_trans (by omega) (Nat.le_mul_of_pos_right R₂ (pow_pos S.L_pos eM₁))))]
  rw [W.isRegularData_iff hr heM₁1 hRM hε₂, ← D.ef_preimage_toTorus]
  rw [W.isRegularData_iff hr heM₁1 hRM hε₁, ← D.ef_preimage_toTorus] at hV₀
  have hBn : ‖D.lieRows hG B'‖ ≤ ε₁ := (pi_norm_le_iff_of_nonneg hε).2 fun c ↦ by
    rw [DomainSeq.lieRows_apply]
    exact hB' c.scale _ _ (D.mem_layerBonds_lbondSite c)
  obtain ⟨-, hreg⟩ := h D.toSeqDom rfl hRM (S.toTorus W.sites) (W.isWide hR₂) (V₀.toLayer D) ε₁
    hε (hεc.trans (min_le_left _ _))
    (RetainedVariational.retained_support_regular_data_on D.toSeqDom _ _ hV₀)
    (V₀.toLayer_mem D) (D.lieRows hG B') hBn (DomainSeq.lieRows_mem_lie B')
  rw [← DomainSeq.toLayer_expMul] at hreg
  exact fun l i k x hp hc ↦ hreg l i k x hp fun a b ↦ Set.image_preimage_subset _ _ (hc a b)

/-! ### Data near regular data -/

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

omit [CompactSpace G.carrier] [NeZero N] in
/-- The bound `δ ≥ 0` in terms of the real numbers `‖V(c) V₀(c)⁻¹ - 1‖`
(`bondDeviation_le_ofReal_iff`). -/
theorem Data.deviationOnLayersLe_iff (hδ : 0 ≤ δ) :
    V.DeviationOnLayersLe D W V₀ δ ↔
      ∀ j (hj : j ≤ S.k), ∀ b ∈ D.layerBonds j hj, (S.cells j hj).centre b.2 ∈ W →
        (S.cells j hj).centre (b.2 + unit _ b.1) ∈ W →
        ‖(((V j b.1 b.2 * (V₀ j b.1 b.2)⁻¹ : G.carrier) : GLN) : Mat) - 1‖ ≤ δ :=
  forall₄_congr fun _ _ _ _ ↦ forall₂_congr fun _ _ ↦ bondDeviation_le_ofReal_iff hδ

omit [CompactSpace G.carrier] [NeZero N] in
/-- Data which agree at the bonds of the layers with both ends in `W` deviate by `0` there. -/
theorem Data.EqOnLayers.deviationOnLayersLe (h : V.EqOnLayers D W V₀) :
    V.DeviationOnLayersLe D W V₀ δ :=
  fun j hj b hb h₁ h₂ ↦ by
    rw [bondDeviation_congr (h.layer j hj b hb h₁ h₂) rfl, bondDeviation_self]
    exact zero_le

omit [CompactSpace G.carrier] [NeZero N] in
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

omit [CompactSpace G.carrier] [NeZero N] in
/-- Data which agree on the layers agree there after the multiplication with `e^{iB}`. -/
theorem Data.EqOnLayers.expMul {V' : Data G S} (h : V.EqOnLayers D W V') (hG : G.LieInput)
    (B : (j : ℕ) → Fin 4 × Site (S.cellNum j) → LieSpace hG) :
    (Data.expMul hG B V).EqOnLayers D W (Data.expMul hG B V') :=
  ⟨fun j hj b hb h₁ h₂ ↦ by
    rw [Data.expMul_apply, Data.expMul_apply, h.layer j hj b hb h₁ h₂]⟩

omit [CompactSpace G.carrier] [NeZero N] in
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

omit [CompactSpace G.carrier] [NeZero N] in
/-- The bound is monotone in `δ` and antitone in the set. -/
theorem mono (h : V.DeviationOnLayersLe D W V₀ δ) (hδ : δ ≤ δ') (hW : W' ⊆ W) :
    V.DeviationOnLayersLe D W' V₀ δ' :=
  fun j hj b hb h₁ h₂ ↦ (h j hj b hb (hW h₁) (hW h₂)).trans (ENNReal.ofReal_le_ofReal hδ)

omit [CompactSpace G.carrier] [NeZero N] in
/-- The deviation is symmetric in the two data (`bondDeviation_comm`). -/
theorem symm (h : V.DeviationOnLayersLe D W V₀ δ) : V₀.DeviationOnLayersLe D W V δ :=
  fun j hj b hb h₁ h₂ ↦ (bondDeviation_comm (V₀ j) (V j) b).trans_le (h j hj b hb h₁ h₂)

omit [CompactSpace G.carrier] [NeZero N] in
/-- **The triangle inequality of the deviations** (`bondDeviation_le_add`): if `V` deviates from
`V₁` by at most `δ ≥ 0` and `V₁` from `V₀` by at most `δ' ≥ 0`, at the bonds of the layers with
both ends in `W`, then `V` deviates from `V₀` by at most `δ + δ'` there. -/
theorem trans (h : V.DeviationOnLayersLe D W V₁ δ) (h' : V₁.DeviationOnLayersLe D W V₀ δ')
    (hδ : 0 ≤ δ) (hδ' : 0 ≤ δ') : V.DeviationOnLayersLe D W V₀ (δ + δ') :=
  fun j hj b hb h₁ h₂ ↦ (bondDeviation_le_add (V j) (V₁ j) (V₀ j) b).trans
    ((add_le_add (h j hj b hb h₁ h₂) (h' j hj b hb h₁ h₂)).trans_eq
      (ENNReal.ofReal_add hδ hδ').symm)

omit [CompactSpace G.carrier] [NeZero N] in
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

omit [CompactSpace G.carrier] [NeZero N] in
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

/-- **Data near regular data are regular** (Core, `thm:background-field`(iii) with
`lem:logarithm`(ii)): there are numbers `c > 0` and `C ≥ 1`, depending on `G`, `r_G` and `L`
only, such that for every sequence of domains with the scale factor `L` and `2L ≤ RM`, every
support `W` of it for `M₁ = L^{eM₁} ≥ L` and `R₂ > 5`, and all data `V₀` regular on `W` with a
constant `0 ≤ ε₁ ≤ c`, the data `V` which deviate from `V₀` by at most `ε₁` at the bonds of the
layers with both ends in `W` (`Data.DeviationOnLayersLe`) are regular on `W` with the constant
`C ε₁`.

On these bonds `V = e^{iB} V₀` with `B = (1/i) log(V V₀⁻¹)`, `‖B‖ ≤ (π/2) ε₁ ≤ 2 ε₁`
(`Data.DeviationOnLayersLe.exists_eqOnLayers_expMul`); the data `e^{iB} V₀` are regular
with the constant `2 C'_d ε₁` (`exists_isRegularData_expMul`), and the regularity on `W` reads the
data on these bonds only (`Data.EqOnLayers.isRegularData_iff`). -/
theorem exists_isRegularData_of_deviationOnLayersLe (hr : G.IsLogRadius r) (hG : G.LieInput)
    (L : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ 1 ≤ C ∧ ∀ ⦃S : Scales⦄, S.L = L → ∀ ⦃e : ℕ⦄ ⦃he : e ≤ S.mT⦄ ⦃R : ℕ⦄
      [NeZero R] (D : DomainSeq S e he R), 2 * S.L ≤ R * S.L ^ e →
      ∀ ⦃eM₁ : ℕ⦄ ⦃heM₁ : eM₁ ≤ S.mT + S.k⦄ ⦃R₂ : ℕ⦄ (W : D.Support eM₁ heM₁ R₂), 1 ≤ eM₁ →
      5 < R₂ → ∀ ⦃V₀ V : Data G S⦄ ⦃ε₁ : ℝ⦄, 0 ≤ ε₁ → ε₁ ≤ c → IsRegularData hr D W.sites V₀ ε₁ →
      V.DeviationOnLayersLe D W.sites V₀ ε₁ → IsRegularData hr D W.sites V (C * ε₁) := by
  obtain ⟨c, C, hc, hC, h⟩ := exists_isRegularData_expMul hr hG L
  refine ⟨min (c / 2) r, C * 2, lt_min (by positivity) hr.pos, by linarith, ?_⟩
  intro S hS e he R _ D hRM eM₁ heM₁ R₂ W heM₁1 hR₂ V₀ V ε₁ hε hεc hV₀ hV
  -- the exponent `B = (1/i) log(V V₀⁻¹)`
  obtain ⟨B, heq, hB⟩ := hV.exists_eqOnLayers_expMul hr hG hε (hεc.trans (min_le_right _ _))
  rw [heq.isRegularData_iff hRM
    (W.hasCollar (le_trans (by omega) (Nat.le_mul_of_pos_right R₂ (pow_pos S.L_pos eM₁)))),
    mul_assoc]
  refine h hS D hRM W heM₁1 hR₂ (by positivity) ?_ (hV₀.mono (by linarith)) B
    fun j _ b _ _ _ ↦ (hB j b).trans (by nlinarith [Real.pi_le_four])
  have := hεc.trans (min_le_left _ _)
  linarith

/-! ### Data moved on the last layer -/

/-- **Regular data moved on the last layer** (Core, `def:regular-data`): let `V` be regular on `W`
with the constant `a`, and let `V'` agree with `V` on the bonds of the layers below `m` with both
ends in `W` and deviate from it by at most `t` on those of the layer `m`, the last one.  Then `V'`
is regular on `W` with `a + 4 t`.

A plaquette of a layer reads the data at its four bonds, and the averages of the data of the scale
below, which is not `m`.  For data which deviate on all layers the averages contribute as well, and
the constant is not explicit (`exists_isRegularData_of_deviationOnLayersLe`). -/
theorem IsRegularData.add_four_mul_of_bondDeviation_le {hr : G.IsLogRadius r} [NeZero R]
    {D : DomainSeq S e he R} {W : Finset (Site S.size)} {V V' : Data G S} {a t : ℝ}
    (h : IsRegularData hr D W V a) (hRM : 2 * S.L ≤ R * S.L ^ e)
    (hW : D.ContainsPlaquetteBlocks W) {m : ℕ} (hm : D.Ω (m + 1) = ∅) (ht : 0 ≤ t)
    (hlt : ∀ i (hi : i ≤ S.k), i < m → ∀ b ∈ D.layerBonds i hi, (S.cells i hi).centre b.2 ∈ W →
      (S.cells i hi).centre (b.2 + unit _ b.1) ∈ W → V' i b.1 b.2 = V i b.1 b.2)
    (hself : ∀ hi : m ≤ S.k, ∀ b ∈ D.layerBonds m hi, (S.cells m hi).centre b.2 ∈ W →
      (S.cells m hi).centre (b.2 + unit _ b.1) ∈ W →
        bondDeviation (V' m) (V m) b ≤ ENNReal.ofReal t) :
    IsRegularData hr D W V' (a + 4 * t) := by
  classical
  -- the data `V'` with the layer `m` replaced by that of `V`
  set V₁ : Data G S := Function.update V' m (V m) with hV₁
  have hne {i : ℕ} (hi : i ≠ m) : V₁ i = V' i := Function.update_of_ne hi _ _
  have hV₁m : V₁ m = V m := Function.update_self _ _ _
  have h₁ : IsRegularData hr D W V₁ a := by
    refine (Data.EqOnLayers.isRegularData_iff_of_containsPlaquetteBlocks
      ⟨fun i hi b hb hb₁ hb₂ ↦ ?_⟩ hRM hW).1 h
    have him : i ≤ m := (D.mem_layerBonds.1 hb).1.elim (D.le_of_mem_Ω hm) (D.le_of_mem_Ω hm)
    rcases him.lt_or_eq with him | rfl
    · rw [hne him.ne, hlt i hi him b hb hb₁ hb₂]
    · rw [hV₁m]
  intro j hj p hp hpW
  obtain ⟨-, ⟨x, -, hxΩ⟩, hno⟩ := D.mem_layerPlaquettes.1 hp
  have hjm : j ≤ m := D.le_of_mem_Ω hm hxΩ
  refine (GField.plaqDev_le_add_of_bondDeviation_le ht fun b hb ↦ ?_).trans
    (add_le_add_left (h₁ j hj p hp hpW) _)
  obtain ⟨hb₁, hb₂⟩ := mem_bondsIn.1 hb
  have hc₁ := DomainSeq.centre_mem_plaqCornerSites_of_mem hj hb₁
  have hc₂ := DomainSeq.centre_mem_plaqCornerSites_of_mem hj hb₂
  by_cases hbΩ : (S.cells j hj).centre b.2 ∈ D.Ω j ∨
      (S.cells j hj).centre (b.2 + unit _ b.1) ∈ D.Ω j
  · rw [bondDeviation_congr (dataPlaqField_apply_of_mem hr D V' hj hbΩ)
      (dataPlaqField_apply_of_mem hr D V₁ hj hbΩ)]
    rcases hjm.lt_or_eq with hjm | rfl
    · rw [hne hjm.ne, bondDeviation_self]
      exact zero_le
    · rw [hV₁m]
      exact hself hj b (D.mem_layerBonds.2 ⟨hbΩ, hno _ hc₁, hno _ hc₂⟩) (hpW hc₁) (hpW hc₂)
  · rw [bondDeviation_congr (dataPlaqField_apply_congr_of_eqOn_bondCells
      (fun h ↦ absurd h hbΩ)
      fun i _ hij c _ ↦ (congrFun₂ (hne (hij.trans_le hjm).ne) _ _).symm) rfl, bondDeviation_self]
    exact zero_le

end CoreLean.WilsonLoop
