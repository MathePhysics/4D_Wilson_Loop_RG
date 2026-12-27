module

public import CoreLean.WilsonLoop.Core.AveragesRegularData
public import CoreLean.WilsonLoop.Core.ChainBoxRegularData
public import CoreLean.WilsonLoop.Core.ChainMinimiserSetting
public import CoreLean.WilsonLoop.Core.ComponentBody
public import CoreLean.WilsonLoop.Core.HistoryLayerPlaquettes
public import CoreLean.WilsonLoop.Core.StepLayerIncrement

/-!
# The data of the body are regular — `lem:component-hypotheses`(ii)

`lem:component-hypotheses`(ii) of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) asks that the
data of the first configuration `c₁` near a small and old component `X`, the averages of `c₁` on the
layers of the sequence of the label localised to the body `𝖻_X`, are regular with the constant
`2a_⋆`.  At the new background `c₁` is, up to a gauge transformation, the background `U^{(0)}_n` of
the label.

* On `𝖻_X ∩ W⁺` the averages of a gauge field with plaquettes at most `ρ₀(a₀/a_j)²` in `Ω_j` are
  regular with `2L²ρ₀ ≤ 2a_⋆` (`lem:two-minimisers`(i)), also on the layers which the localisation
  has near the complement of `𝖻_X`.
* A plaquette of these data with a corner off `W⁺` is one of the layer `0` in `X^{∼-1}`, where the
  data are those of the component, regular with `2a_⋆` by `lem:label-data-real`(i).

## Main statements

* `Label.LayerPlaquettesLE.plaqDev_le`: the bound `A_l(U) ≤ β_l` of `eq:layer-plaquettes-all` as a
  bound of the plaquettes in `W⁺ ∩ Ω_j`.
* `BoundaryParams.IsOfMinimiser.isRegularData_averages`: the averages of a gauge field with small
  plaquettes are regular with `2a_⋆`, at the numbers of `thm:minimiser`.
* `Label.AreSmallOld.isRegularData_averages_bodyDomain`: the data of the body are regular with
  `2a_⋆`.

## Implementation notes

**The proof is not that of the Core.**  The Core bounds the plaquettes of the data near the
complement of `𝖻_X` through the pair of the third configuration, a gauge transform of
`e^{ia₀𝐒}U` there, and `cor:moved-plaquette`.  At the new background `c₁` is the background of the
label on all of `W⁺`, and `prop:history-regular`(ii) bounds its plaquettes, as the Core remarks for
the background of a term before the operation.  So neither the chain nor a distance to the
complement of `𝖻_X` is needed.  At the other real pairs this argument does not apply.

## References

* Core, `lem:component-hypotheses`(ii), `prop:history-regular`(ii), `eq:layer-plaquettes-all`,
  `lem:two-minimisers`(i), `lem:label-data-real`(i), `def:chain-pair`(i), (v).
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Cubes SupportField _root_.CoreLean.GaugeGroup

variable {N : ℕ} {G : GaugeGroup N} {C : CubeSystem} {n : ℕ} {ℓ : Label C n}

/-- **The bound of the plaquettes in the layers as a bound in the domains** (Core,
`eq:layer-plaquettes-all`): if `A_l(U) ≤ β_l ≤ ρ₀` for `l ≤ n`, the plaquettes of `U` in
`W⁺ ∩ Ω_j` are at most `ρ₀(a₀/a_j)²`: the lowest layer `l` of the corners has `l ≥ j`. -/
theorem Label.LayerPlaquettesLE.plaqDev_le {U : GField G C.size} {β : ℕ → ℝ}
    (h : ℓ.LayerPlaquettesLE U β) {ρ₀ : ℝ} (hρ₀ : 0 ≤ ρ₀) (hβ : ∀ l ≤ n, β l ≤ ρ₀) {j : ℕ}
    {x : Site C.size} {ν κ : Fin 4} (hx : plaqCorners x ν κ ⊆ ℓ.supportPlus ∩ ℓ.Ω j) :
    (plaqDev U (x, ν, κ) : ℝ) ≤ ρ₀ * (C.spacing 0 / C.spacing j) ^ 2 := by
  refine plaqDev_le_of_forall_mem_plaquettesIn (by positivity) (fun p hp ↦ ?_) hx
  obtain ⟨hlt, hpc⟩ := mem_plaquettesIn.1 hp
  obtain ⟨z, hz, hmin⟩ := exists_min_image (plaqCorners p.1 p.2.1 p.2.2)
    ℓ.toDomainSeq.toDomSeq.sc ⟨p.1, mem_plaqCorners_self ..⟩
  have hj := ℓ.le_sc_iff.2 (mem_inter.1 (hpc hz)).2
  have key := (h _ (ℓ.sc_le z) p.1 p.2.1 p.2.2 hlt.ne (hpc.trans inter_subset_left) hmin
    ⟨z, hz, rfl⟩).trans (hβ _ (ℓ.sc_le z))
  have hs := C.toScales.spacing_zero_div_sq_mul_pow j
  have hpow : ((C.L : ℝ) ^ j) ^ 2 ≤ ((C.L : ℝ) ^ ℓ.toDomainSeq.toDomSeq.sc z) ^ 2 :=
    pow_le_pow_left₀ (by positivity)
      (pow_le_pow_right₀ (by exact_mod_cast C.L_pos) hj) 2
  calc (plaqDev U p : ℝ)
      = (((C.L : ℝ) ^ j) ^ 2 * plaqDev U p) * (C.spacing 0 / C.spacing j) ^ 2 := by
        linear_combination (-(plaqDev U p : ℝ)) * hs
    _ ≤ ρ₀ * (C.spacing 0 / C.spacing j) ^ 2 :=
        mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hpow (NNReal.coe_nonneg _)).trans
          key) (by positivity)

variable [CompactSpace G.carrier] [NeZero N]

/-- **The averages of a gauge field with small plaquettes are regular with `2a_⋆`** (Core,
`lem:two-minimisers`(i)), at the numbers of `thm:minimiser`: if the plaquettes of `F` are at most
`ρ₀(a₀/a_j)²` in `W ∩ Ω_j`, with `L²ρ₀ ≤ a_⋆` and `2a_⋆ ≤ a^v_1`. -/
theorem BoundaryParams.IsOfMinimiser.isRegularData_averages {𝔟 : BoundaryParams C G}
    {K : MinimiserConstants G 𝔟.r C.L} (h𝔟 : 𝔟.IsOfMinimiser K) {e R : ℕ} [NeZero R] {he : e ≤ C.mT}
    {D : DomainSeq C.toScales e he R} {W : Finset (Site C.size)}
    (HD : D.MinimiserHyp 𝔟.hr W 𝔟.hG 𝔟.a₀v 𝔟.a₁v K.B₃) {F : GField G C.size} {aStar ρ₀ : ℝ}
    (hρ₀ : 0 ≤ ρ₀)
    (hF : ∀ j ≤ C.k, ∀ x ν κ, plaqCorners x ν κ ⊆ W ∩ D.Ω j →
      (plaqDev F (x, ν, κ) : ℝ) ≤ ρ₀ * (C.spacing 0 / C.spacing j) ^ 2)
    (hρa : (C.L : ℝ) ^ 2 * ρ₀ ≤ aStar) (ha : 2 * aStar ≤ 𝔟.a₁v) :
    IsRegularData 𝔟.hr D W (Data.averages 𝔟.hr F) (2 * aStar) := by
  have ha₀ : 0 ≤ aStar := le_trans (by positivity) hρa
  have hc : (C.L : ℝ) ^ 2 * ρ₀ ≤ regAvgSmallConst G 𝔟.r C.L := by
    refine le_trans ?_ HD.a₀v_le
    have h₁ := K.two_mul_B₃_mul_a₁v_le
    rw [h𝔟.a₀v_eq]
    rw [h𝔟.a₁v_eq] at ha
    nlinarith [K.one_le_B₃, K.a₁v_pos]
  exact (WilsonLoop.isRegularData_averages 𝔟.hr D HD.two_mul_L_le HD.hasCollar hρ₀ hc hF).mono
    (by linarith)

namespace Label

variable {P : OperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
  {X : Finset (C.pi n ℓ.ord_le).Idx}

local notation "W" => CubeGrid.unionSites (C.pi n ℓ.ord_le) X
local notation "Y₁" => Label.bodyDomain ℓ X 0

omit [CompactSpace G.carrier] [NeZero N] in
/-- **The body leaves `W⁺` only deep in the component** (Core, `def:chain-pair`(v)): a site of
`𝖻_X^{∼k} ∩ (W⁺ ∪ 𝒵)`, `k ≤ 3`, off `W⁺` has the sites within `M R_n a_n` of it in `X^{∼-1}`. -/
theorem AreSmallOld.mem_componentInterior_of_notMem_supportPlus (h𝒳 : ℓ.AreSmallOld P 𝒳)
    (hX : X ∈ 𝒳) {k : ℕ} (hk : k ≤ 3) {z x : Site C.size}
    (hz : z ∈ ℓ.bodyDomain X k ∩ ℓ.chainNewSupport 𝒳) (hzW : z ∉ ℓ.supportPlus)
    (hzx : dinf z x < C.M * C.R n * C.L ^ n) : x ∈ ℓ.componentInterior X := by
  obtain ⟨hzY, hzS⟩ := mem_inter.1 hz
  obtain ⟨X', hX', hzX'⟩ := mem_treatedRegion.1 ((mem_union.1 hzS).resolve_left hzW)
  have hX'X : X' ∈ ℓ.componentsIn 𝒳 (ℓ.bodyDomain X k) := by
    by_contra h
    exact disjoint_left.1 ((h𝒳 X hX).disjoint_bodyDomain (h𝒳 X' hX').mem_largeComponents
      (fun he ↦ h (by rw [he, h𝒳.componentsIn_bodyDomain hX hk]; exact mem_singleton_self X)) hk)
      hzY hzX'
  rw [h𝒳.componentsIn_bodyDomain hX hk, mem_singleton] at hX'X
  subst hX'X
  have hn : 1 ≤ n := Nat.one_le_of_lt (h𝒳 X' hX).oldOrder_lt
  exact (h𝒳 X' hX).mem_componentInterior_of_dinf_lt hzX'
    (fun h ↦ hzW (ℓ.Ω_self_subset_supportPlus hn h)) hzx

/-- **The data of the body are regular with `2a_⋆`** (Core, the proof of
`lem:component-hypotheses`(ii)): let `thm:minimiser` hold at the numbers of `𝔟` and let `X ∈ 𝒳`.
Let the data `V₀` of the component be regular with `2a_⋆`, and let the averages of `c₁` be `V₀` on
the bonds of the layers of the label in `X^{∼-1}`.  If the plaquettes of `c₁` in `W⁺ ∩ Ω_j` are at
most `ρ₀(a₀/a_j)²` for all `j`, with `L²ρ₀ ≤ a_⋆` and `2a_⋆ ≤ a^v_1`, then the averages of `c₁` are
regular with `2a_⋆` for the sequence of the label localised to `𝖻_X`. -/
theorem AreSmallOld.isRegularData_averages_bodyDomain (h𝒳 : ℓ.AreSmallOld P 𝒳)
    {𝔟 : BoundaryParams C G} {K : MinimiserConstants G 𝔟.r C.L} (h𝔟 : 𝔟.IsOfMinimiser K)
    (hK : K.IsMinimalOrbit 𝔟.hr 𝔟.hG) (hX : X ∈ 𝒳) {c₁ : GField G C.size} {V₀ : Data G C.toScales}
    {aStar ρ₀ : ℝ} (hlabel : IsRegularData 𝔟.hr (ℓ.labelSeqOn 𝔟 W) W V₀ (2 * aStar))
    (hagree : ∀ i (hi : i ≤ C.k), ∀ b ∈ ℓ.toDomainSeq.layerBonds i hi,
      b ∈ C.bondsWithin i hi (ℓ.componentInterior X) →
        Data.averages 𝔟.hr c₁ i b.1 b.2 = V₀ i b.1 b.2)
    (hρ₀ : 0 ≤ ρ₀)
    (hc₁ : ∀ j ≤ C.k, ∀ x ν κ, plaqCorners x ν κ ⊆ ℓ.supportPlus ∩ ℓ.Ω j →
      (plaqDev c₁ (x, ν, κ) : ℝ) ≤ ρ₀ * (C.spacing 0 / C.spacing j) ^ 2)
    (hρa : (C.L : ℝ) ^ 2 * ρ₀ ≤ aStar) (ha : 2 * aStar ≤ 𝔟.a₁v) :
    IsRegularData 𝔟.hr (ℓ.labelSeqOn 𝔟 Y₁) (Y₁ ∩ ℓ.chainNewSupport 𝒳) (Data.averages 𝔟.hr c₁)
      (2 * aStar) := by
  have hΩ (Y : Finset (Site C.size)) (j : ℕ) : (ℓ.labelSeqOn 𝔟 Y).Ω j ⊆ ℓ.Ω j :=
    DomainSeq.localisedSeq_Ω_subset j
  have hplus := h𝔟.isRegularData_averages (h𝔟.minimiserHyp_labelSeqOn (ℓ := ℓ) (Y := Y₁) hK
    (𝔟.isUnion_grid_of_isUnion_pi isUnion_bodyDomain)) hρ₀
    (fun j hj x ν κ hx ↦ hc₁ j hj x ν κ (hx.trans (inter_subset_inter inter_subset_right
      (hΩ _ j)))) hρa ha
  intro j hj p hp hpW
  by_cases hpP : DomainSeq.plaqCornerSites j hj p ⊆ ℓ.supportPlus
  · exact hplus j hj p hp (subset_inter (hpW.trans inter_subset_left) hpP)
  obtain ⟨z, hz, hzP⟩ := not_subset.1 hpP
  obtain ⟨hlt, ⟨y, hy, hyΩ⟩, -⟩ := DomainSeq.mem_layerPlaquettes _ |>.1 hp
  cases j with
  | succ i =>
    -- `W⁺` contains the corners of the plaquettes of the layers of positive order
    obtain ⟨q, -, rfl⟩ := DomainSeq.exists_centre_eq_of_mem_plaqCornerSites hy
    obtain ⟨u, -, rfl⟩ := DomainSeq.exists_centre_eq_of_mem_plaqCornerSites hz
    exact absurd (ℓ.hasCollar_supportPlus.mem_of_touch C.two_mul_L_le_mul_pow_eM hj (hΩ _ _ hyΩ)
      ((CubeGrid.cubeOf_centre (g := C.cells (i + 1) hj) u).symm ▸
        DomainSeq.touch_of_mem_plaqCornerSites hlt.ne hz hy)) hzP
  | zero =>
    have hnear : ∀ x ∈ DomainSeq.plaqCornerSites 0 hj p, dinf z x ≤ 1 := fun x hx ↦ by
      simpa using DomainSeq.dinf_le_of_mem_plaqCornerSites hlt.ne hz hx
    have hML : 1 < C.M * C.R n * C.L ^ n := by
      have h₁ : 1 < C.M := Nat.one_lt_pow (by have := C.eM₂_add_two_le; omega) C.one_lt_L
      exact h₁.trans_le ((Nat.le_mul_of_pos_right _ (pow_pos C.L_pos _)).trans
        (Nat.le_mul_of_pos_right _ (pow_pos C.L_pos _)))
    have hin : ∀ x ∈ DomainSeq.plaqCornerSites 0 hj p, x ∈ ℓ.componentInterior X := fun x hx ↦
      h𝒳.mem_componentInterior_of_notMem_supportPlus hX (Nat.zero_le 3) (hpW hz) hzP
        ((hnear x hx).trans_lt hML)
    have hoff : ∀ x ∈ DomainSeq.plaqCornerSites 0 hj p, x ∉ ℓ.Ω 1 := fun x hx h ↦
      hzP (ℓ.hasCollar_supportPlus z x h ((hnear x hx).trans
        (Nat.mul_pos two_pos C.L_pos)))
    refine le_trans (le_of_eq ?_) (hlabel 0 hj p ((DomainSeq.mem_layerPlaquettes _).2
      ⟨hlt, ⟨y, hy, by rw [DomainSeq.Ω_zero]; exact mem_univ _⟩,
        fun x hx h ↦ hoff x hx (hΩ _ 1 h)⟩)
      fun x hx ↦ componentInterior_subset X (hin x hx))
    refine congrArg _ (plaqDev_congr (eqOnBondsIn_toConfig_iff.2 fun b hb ↦ ?_))
    obtain ⟨hb₁, hb₂⟩ := mem_bondsIn.1 hb
    have hc₁' := DomainSeq.centre_mem_plaqCornerSites_of_mem hj hb₁
    have hc₂' := DomainSeq.centre_mem_plaqCornerSites_of_mem hj hb₂
    exact hagree 0 hj b (DomainSeq.mem_layerBonds _ |>.2 ⟨.inl (by
      rw [DomainSeq.Ω_zero]; exact mem_univ _), hoff _ hc₁', hoff _ hc₂'⟩)
      (Scales.mem_bondsWithin.2 ⟨hin _ hc₁', hin _ hc₂'⟩)

end Label

end CoreLean.WilsonLoop
