module

public import CoreLean.RetainedBackgroundMovedDataRegular
public import CoreLean.WilsonLoop.Core.AveragesRegularData
public import CoreLean.WilsonLoop.Core.BackgroundFieldAnalytic
public import CoreLean.WilsonLoop.Core.CentralBondPlaquettes
public import CoreLean.WilsonLoop.Core.DataDeviation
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

## Main statements

* `CoreLean.WilsonLoop.DomainSeq.Support.isWide`: the closed union of the cells of a support for
  `R₂ > 5` is upstream's wide domain.
* `CoreLean.WilsonLoop.exists_isRegularData_expMul`: **`thm:background-field`(iii), the
  regularity of `V_B`**, on a support.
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
* **The deviations.**  `Data.DeviationOnLayersLe` and the function `B` of `lem:logarithm`(ii) are
  in `Core/DataDeviation.lean`.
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
