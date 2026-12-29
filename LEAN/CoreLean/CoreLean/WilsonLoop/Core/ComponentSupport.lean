module

public import CoreLean.WilsonLoop.Core.ComponentSites
public import CoreLean.WilsonLoop.Core.LabelBackground
public import CoreLean.WilsonLoop.Core.RegularDataLayers
public import CoreLean.WilsonLoop.Core.CascadeRoom

/-!
# The support `X ∩ W⁺` of the stages of a small and old component

The minimal configurations `U^{(m)}_{n,X}` have the support `X ∩ W⁺` (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`, the convention after `def:successive-sequences`). It
contains the first domain of each of their sequences and the blocks which the data on it read: `X`
is a union of cells of `T^{(n)}`, and `W⁺` has the collar about `Ω₁`, which no stage changes.

## Main statements

* `CoreLean.WilsonLoop.Label.IsSmallOld.containsLayerBlocks_componentSupport`,
  `…containsPlaquetteBlocks_componentSupport`: the support contains the blocks of the bonds of the
  layers and of the data plaquettes.
* `CoreLean.WilsonLoop.Data.EqOnLayers.isStageRegular_iff`, `…stageMinimiser_eq`: the minimal
  configuration of a stage reads the data of the layers on the support only.
-/

@[expose] public section

open Finset

open scoped ENNReal

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ}

/-- Data which agree on the layers in `W` agree on the layers in a smaller set. -/
theorem Data.EqOnLayers.mono_set {G : GaugeGroup N} {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ}
    {D : DomainSeq S e he R} {W W' : Finset (Site S.size)} {V V' : Data G S}
    (h : V.EqOnLayers D W V') (hW : W' ⊆ W) :
    V.EqOnLayers D W' V' := ⟨fun j hj b hb h1 h2 ↦ h.layer j hj b hb (hW h1) (hW h2)⟩

namespace DomainSeq

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} {D : DomainSeq S e he R}

/-- The bonds of the layer `0` as bonds of the fine lattice: those with no end in `Ω₁`. -/
theorem mem_layerBonds_zero_cast_iff {μ : Fin 4} {x : Site S.size} :
    (μ, x.cast S.cellNum_zero.symm) ∈ D.layerBonds 0 (Nat.zero_le _) ↔
      x ∉ D.Ω 1 ∧ x + unit _ μ ∉ D.Ω 1 :=
  (mem_layerBonds_zero D).trans
    (and_congr (iff_of_eq (congrArg (· ∉ D.Ω 1) (S.centre_cells_zero_cast x)))
      (iff_of_eq (congrArg (· ∉ D.Ω 1) (S.centre_cells_zero_cast_add_unit x μ))))

end DomainSeq

namespace Data.EqOnLayers

variable {G : GaugeGroup N} {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} {D : DomainSeq S e he R}
  {W : Finset (Site S.size)} {V V' : Data G S}

/-- **Data which agree on the bonds of the layers in `W` have the same datum `V₀` at the bonds of
`W` with no end in `Ω₁`**: these are bonds of the layer `0` with both ends in `W`. -/
theorem background_apply_eq (h : V.EqOnLayers D W V') {b : Fin 4 × Site S.size}
    (hb : b ∈ bondsIn W) (hΩ : b.2 ∉ D.Ω 1 ∧ b.2 + unit _ b.1 ∉ D.Ω 1) :
    V.background b.1 b.2 = V'.background b.1 b.2 := by
  rw [mem_bondsIn] at hb
  rw [Data.background_apply, Data.background_apply]
  exact h.layer 0 (Nat.zero_le _) (b.1, b.2.cast S.cellNum_zero.symm)
    (DomainSeq.mem_layerBonds_zero_cast_iff.2 hΩ)
    ((congrArg (· ∈ W) (S.centre_cells_zero_cast b.2)).mpr hb.1)
    ((congrArg (· ∈ W) (S.centre_cells_zero_cast_add_unit b.2 b.1)).mpr hb.2)

end Data.EqOnLayers

/-- **The continuation of a field by the data of layer zero reads the data in `U` on the bonds in
`U`**, for any support. -/
theorem Data.EqOnBondsUpTo.extend_background_eq {G : GaugeGroup N} {S : Scales} {n : ℕ}
    {U W : Finset (Site S.size)} {V V' : Data G S} (h : V.EqOnBondsUpTo n U V')
    (F : SupportField G W) {μ : Fin 4} {x : Site S.size}
    (hx : x ∈ U) (hx' : x + unit _ μ ∈ U) : F.extend V.background μ x = F.extend V'.background μ
      x := by
  by_cases hb : (μ, x) ∈ bondsIn W
  · exact SupportField.extend_congr _ _ F hb
  · rw [SupportField.extend_of_notMem _ _ hb, SupportField.extend_of_notMem _ _ hb,
      Data.background_apply, Data.background_apply]
    exact h.eqOnBondsIn (Nat.zero_le _) (Nat.zero_le _) (μ, x.cast S.cellNum_zero.symm)
        (mem_bondsIn.2
      ⟨CubeGrid.mem_pointsIn.2 ((congrArg (· ∈ U) (S.centre_cells_zero_cast x)).mpr hx),
        CubeGrid.mem_pointsIn.2 ((congrArg (· ∈ U) (S.centre_cells_zero_cast_add_unit x μ)).mpr
        hx')⟩)

/-- **The measurable minimiser reads the data of the layers on its support only** (Core,
`thm:minimiser` on a support), for a set which contains the blocks of the layers and of the data
plaquettes. -/
theorem Data.EqOnLayers.measurableAxialMinimiser_eq_of_containsBlocks {G : GaugeGroup N}
    [CompactSpace G.carrier] {r : ℝ} {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ}
    {hr : G.IsLogRadius r} {D : DomainSeq S e he R}
    {W : Finset (Site S.size)} {hG : G.LieInput} {𝔱 : TransportRule G S} {a₀v a₁v : ℝ}
      {V V' : Data G S} (h : V.EqOnLayers D W V') (hRM : 2 * S.L ≤ R * S.L ^ e)
      (hP : D.ContainsPlaquetteBlocks W)
    (hW : D.ContainsLayerBlocks W) (hΩ1 : D.Ω 1 ⊆ W) : measurableAxialMinimiser hr D W hG 𝔱 a₀v a₁v
      V = measurableAxialMinimiser hr D W hG 𝔱 a₀v a₁v V' :=
  measurableOrConst_apply_congr (h.axialMinimiser_eq_of_containsLayerBlocks
    (h.isRegularData_iff_of_containsPlaquetteBlocks hRM hP) hW hΩ1)

/-- **`U ∩ W` contains the blocks of the bonds of the layers** of a sequence of the order `p`, for a
union `U` of cells of `T^{(p)}` and a set `W` with the collar of a larger sequence. -/
theorem DomainSeq.HasCollar.containsLayerBlocks_inter {S : Scales} {e₀ R₀ e R p : ℕ}
    {he₀ : e₀ ≤ S.mT} {he : e ≤ S.mT} {hp : p ≤ S.k} {D₀ : DomainSeq S e₀ he₀ R₀}
    {D : DomainSeq S e he R} {U W : Finset (Site S.size)} (hW : D₀.HasCollar W)
      (hRM : 2 * S.L ≤ R₀ * S.L ^ e₀) (hD : ∀ i, D.Ω i ⊆ D₀.Ω i)
    (hU : (S.cells p hp).IsUnion U) (hΩ : D.Ω (p + 1) = ∅) : D.ContainsLayerBlocks (U ∩ W) := by
  intro i hi b hb h₁ h₂
  refine subset_inter (DomainSeq.containsLayerBlocks_of_isUnion hp hU hΩ i hi b hb
      (mem_inter.1 h₁).1 (mem_inter.1 h₂).1) ?_
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · exact S.bondCells_subset hi (CubeGrid.isUnion_of_side_eq_one (by simp) _) (mem_inter.1 h₁).2
      (mem_inter.1 h₂).2
  · exact hW.bondCells_subset hRM hi hi0 le_rfl (Scales.bondsMeeting_mono (hD i)
      (Scales.mem_bondsMeeting.2 (DomainSeq.mem_layerBonds _ |>.1 hb).1))

/-- **`U ∩ W` contains the blocks of the data plaquettes** of a sequence of the order `p`, for a
union `U` of cells of `T^{(p)}` and a set `W` with the collar of a larger sequence. -/
theorem DomainSeq.HasCollar.containsPlaquetteBlocks_inter {S : Scales} {e₀ R₀ e R p : ℕ}
    {he₀ : e₀ ≤ S.mT} {he : e ≤ S.mT} {hp : p ≤ S.k} {D₀ : DomainSeq S e₀ he₀ R₀}
    {D : DomainSeq S e he R} {U W : Finset (Site S.size)} (hW : D₀.HasCollar W)
      (hRM : 2 * S.L ≤ R₀ * S.L ^ e₀) (hD : ∀ i, D.Ω i ⊆ D₀.Ω i)
    (hU : (S.cells p hp).IsUnion U) (hΩ : D.Ω (p + 1) = ∅) : D.ContainsPlaquetteBlocks (U ∩ W) :=
  fun i hi b q hq ht₁ ht₂ h₁ h₂ ↦ subset_inter
    (DomainSeq.containsPlaquetteBlocks_of_isUnion hp hU hΩ i hi b q hq ht₁ ht₂ (mem_inter.1 h₁).1
      (mem_inter.1 h₂).1)
    (hW.containsPlaquetteBlocks hRM i hi b q (hD _ hq) ht₁ ht₂ (mem_inter.1 h₁).2
      (mem_inter.1 h₂).2)

namespace Label

section SupportPlus

variable {C : CubeSystem} {n : ℕ} (ℓ : Label C n)

/-- The set `W⁺` contains the sites within two sides of a cube of `π₁` of `Ω₁`. -/
theorem mem_supportPlus_of_dinf_le {x y : Site C.size} (hy : y ∈ ℓ.Ω 1)
    (h : Blocks.dinf x y ≤ 2 * (C.M * C.L)) : x ∈ ℓ.supportPlus := by
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · rw [ℓ.supportPlus_of_ord_eq_zero h0]
    exact mem_univ x
  replace hn : 1 ≤ n := hn
  have hc : (C.pi 1 (hn.trans ℓ.ord_le)).cubeOf y ∈ (C.pi 1 (hn.trans ℓ.ord_le)).inner (ℓ.Ω 1) := by
    rw [← (ℓ.isUnion_Ω 1 hn).unionSites_inner, CubeGrid.mem_unionSites] at hy
    exact hy
  rw [ℓ.supportPlus_of_one_le hn, CubeGrid.mem_unionSites, Cubes.mem_enlargeIter]
  exact ⟨_, hc, CubeGrid.near_of_dinf_le_mul_side (r := 2)
      (by rw [C.pi_side, pow_one, Blocks.dinf_comm]; exact h)⟩

/-- **`W⁺` has the collar of `def:support`** for the sequence of its label (Core, `def:density`(i),
`def:support`(ii)): the sites within the distance `2 a₁` of `Ω₁` lie in `W⁺ = Ω₁^{∼2}`
(`mem_supportPlus_of_dinf_le`, `2 L ≤ 2 M`); at the order `0`, `W⁺` is the torus. -/
theorem hasCollar_supportPlus : ℓ.toDomainSeq.HasCollar ℓ.supportPlus := by
  intro x y hy hxy
  rcases Nat.eq_zero_or_pos n with h0 | h1
  · rw [ℓ.supportPlus_of_ord_eq_zero h0]
    exact mem_univ x
  refine ℓ.mem_supportPlus_of_dinf_le hy (hxy.trans ?_)
  have h2 : C.L ^ 1 ≤ C.M := Nat.pow_le_pow_right C.L_pos (by have := C.eM₂_add_two_le; omega)
  have h3 : 2 ≤ C.L := C.one_lt_L
  nlinarith

variable {ℓ}

/-- A bond has its ends in `X ∩ W⁺` if it has them in `X` and in `W⁺`. -/
theorem mem_bondsWithin_componentSupport {X : Finset (C.pi n ℓ.ord_le).Idx} {i : ℕ} {hi : i ≤ C.k}
    {b : Fin 4 × Site (C.cellNum i)} :
    b ∈ C.bondsWithin i hi ((C.pi n ℓ.ord_le).unionSites X) ∧ b ∈ C.bondsWithin i hi ℓ.supportPlus ↔
      (C.cells i hi).centre b.2 ∈ ℓ.componentSupport X ∧ (C.cells i hi).centre (b.2 + unit _ b.1) ∈
        ℓ.componentSupport X := by
  simp only [Scales.mem_bondsWithin, mem_componentSupport]
  exact and_and_and_comm

end SupportPlus

end Label

namespace Label.IsSmallOld

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
    {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P X) (hL : 28 ≤ C.L) {G : GaugeGroup N}
    [CompactSpace G.carrier] (𝔫 : StageNumbers C G)

/-- `W⁺` has the collar about the first domain of every stage. -/
theorem hasCollar_stageSeq_supportPlus (m : ℕ) : (hX.stageSeq hL m).HasCollar ℓ.supportPlus := fun x
    y hy hxy ↦
  ℓ.hasCollar_supportPlus x y ((hX.stageΩ_one m).subset hy) hxy

theorem _root_.CoreLean.WilsonLoop.Label.isUnion_cells_unionSites (ℓ : Label C n)
    (X : Finset (C.pi n ℓ.ord_le).Idx) : (C.cells n ℓ.ord_le).IsUnion
    ((C.pi n ℓ.ord_le).unionSites X) :=
  (CubeGrid.isUnion_unionSites X).of_dvd (C.cells_side_dvd_pi ℓ.ord_le)

omit [CompactSpace G.carrier] in
/-- The first domain of the `m`-th sequence localised to `X` lies in `X ∩ W⁺`. -/
theorem stageLocalSeq_Ω_one_subset (m : ℕ) : (hX.stageLocalSeq hL 𝔫 m).Ω 1 ⊆ ℓ.componentSupport X :=
    fun _ hx ↦
  mem_componentSupport.2 ⟨DomainSeq.localisedSeq_Ω_one_subset hx, (hX.hasCollar_stageSeq_supportPlus
    hL m).Ω_one_subset (DomainSeq.localisedSeq_Ω_subset 1 hx)⟩

/-- **`U ∩ W⁺` contains the blocks of the bonds of the layers** of the sequences of the stages, for
a union `U` of cells of `T^{(n)}`. -/
theorem containsLayerBlocks_inter_supportPlus (m : ℕ) {U : Finset (Site C.size)}
    (hU : (C.cells n ℓ.ord_le).IsUnion U) : (hX.stageLocalSeq hL 𝔫 m).ContainsLayerBlocks
    (U ∩ ℓ.supportPlus) :=
  (hX.hasCollar_stageSeq_supportPlus hL m).containsLayerBlocks_inter C.two_mul_L_le_mul_pow_eM
    (fun i ↦ DomainSeq.localisedSeq_Ω_subset i) hU (DomainSeq.localisedSeq_Ω_of_lt n.lt_succ_self)

/-- **`U ∩ W⁺` contains the blocks of the data plaquettes** of the sequences of the stages, for a
union `U` of cells of `T^{(n)}`. -/
theorem containsPlaquetteBlocks_inter_supportPlus (m : ℕ) {U : Finset (Site C.size)}
    (hU : (C.cells n ℓ.ord_le).IsUnion U) : (hX.stageLocalSeq hL 𝔫 m).ContainsPlaquetteBlocks
    (U ∩ ℓ.supportPlus) :=
  (hX.hasCollar_stageSeq_supportPlus hL m).containsPlaquetteBlocks_inter C.two_mul_L_le_mul_pow_eM
    (fun i ↦ DomainSeq.localisedSeq_Ω_subset i) hU (DomainSeq.localisedSeq_Ω_of_lt n.lt_succ_self)

theorem containsLayerBlocks_componentSupport (m : ℕ) : (hX.stageLocalSeq hL 𝔫 m).ContainsLayerBlocks
    (ℓ.componentSupport X) :=
  hX.containsLayerBlocks_inter_supportPlus hL 𝔫 m (ℓ.isUnion_cells_unionSites X)

theorem containsPlaquetteBlocks_componentSupport (m : ℕ) :
    (hX.stageLocalSeq hL 𝔫 m).ContainsPlaquetteBlocks (ℓ.componentSupport X) :=
  hX.containsPlaquetteBlocks_inter_supportPlus hL 𝔫 m (ℓ.isUnion_cells_unionSites X)

omit [CompactSpace G.carrier] in
include hX hL in
/-- **The problem of a stage on `X ∩ W⁺` reads the data on all layers in the torus only**: off the
bonds of `X`, on which the hypothesis is explicit, a bond which is not one of `W⁺` has no end in
`Ω₁`. -/
theorem eqOnProblem_componentSupport {m : ℕ} {V V' : Data G C.toScales}
    (h : V.EqOnLayers (hX.stageLocalSeq hL 𝔫 m) univ V')
    (hb : ∀ b ∉ bondsIn ((C.pi n ℓ.ord_le).unionSites X), V.background b.1 b.2 = V'.background b.1
      b.2) : V.EqOnProblem (hX.stageLocalSeq hL 𝔫 m) (ℓ.componentSupport X) V' := by
  refine ⟨h.mono_set (subset_univ _), fun b hbW ↦ ?_⟩
  by_cases hbX : b ∈ bondsIn ((C.pi n ℓ.ord_le).unionSites X)
  · have hbP : b ∉ bondsIn ℓ.supportPlus := fun hP ↦ hbW
      (mem_bondsIn.2 ⟨mem_componentSupport.2 ⟨(mem_bondsIn.1 hbX).1, (mem_bondsIn.1 hP).1⟩,
      mem_componentSupport.2 ⟨(mem_bondsIn.1 hbX).2, (mem_bondsIn.1 hP).2⟩⟩)
    have h1 := not_or.1 (mt ((hX.hasCollar_stageSeq_supportPlus hL m).containsΩOneBonds b) hbP)
    exact h.background_apply_eq (mem_bondsIn.2 ⟨mem_univ _, mem_univ _⟩)
        ⟨fun hx ↦ h1.1 (DomainSeq.localisedSeq_Ω_subset 1 hx), fun hx ↦ h1.2
        (DomainSeq.localisedSeq_Ω_subset 1 hx)⟩
  · exact hb b hbX

include hX in
/-- **`X ∖ Ω₁ ⊆ Z_h ∩ X ⊆ W_h`** (Core, the convention after `def:successive-sequences`): the bonds
of `X` off the support are bonds of the old region of large fields. -/
theorem sdiff_Ω_one_subset_oldNbhd (k : ℕ) : (C.pi n ℓ.ord_le).unionSites X \ ℓ.Ω 1 ⊆ ℓ.oldNbhd X
    (P.oldOrder n) k := fun x hx ↦
  inter_Z_subset_oldNbhd hX.oldOrder_lt k
    (mem_inter.2 ⟨mem_compl.2 fun h ↦ (mem_sdiff.1 hx).2
    (ℓ.toDomainSeq.Ω_anti hX.isActive.one_le_oldOrder (ℓ.Λ_subset_Ω _ h)), (mem_sdiff.1 hx).1⟩)

include hX in
/-- The sites of `X` which are not in `W_h^{∼k}` lie in `X ∩ W⁺`. -/
theorem mem_componentSupport_of_notMem_oldNbhd {k : ℕ} {x : Site C.size}
    (hx : x ∈ (C.pi n ℓ.ord_le).unionSites X) (hk : x ∉ ℓ.oldNbhd X (P.oldOrder n) k) : x ∈
    ℓ.componentSupport X :=
  mem_componentSupport.2 ⟨hx, ℓ.support_subset_supportPlus
    (ℓ.Ω_one_subset_support (hX.isActive.one_le_oldOrder.trans (P.oldOrder_le n)) (by
    by_contra h
    exact hk (hX.sdiff_Ω_one_subset_oldNbhd k (mem_sdiff.2 ⟨hx, h⟩))))⟩

include hX in
/-- The part of `X` off `W_h^{∼k}` lies in `X ∩ W⁺`. -/
theorem inter_compl_oldNbhd_subset_componentSupport (k : ℕ) : (C.pi n ℓ.ord_le).unionSites X ∩
    (ℓ.oldNbhd X (P.oldOrder n) k)ᶜ ⊆ ℓ.componentSupport X :=
  fun _ hx ↦ hX.mem_componentSupport_of_notMem_oldNbhd (mem_inter.1 hx).1
    (mem_compl.1 (mem_inter.1 hx).2)

include hX in
/-- A bond in `X` with no end in `W_h^{∼k}` is a bond in `W⁺`. -/
theorem mem_bondsWithin_supportPlus_of_notMem_oldNbhd {k i : ℕ} {hi : i ≤ C.k}
    {b : Fin 4 × Site (C.cellNum i)}
    (hb : b ∈ C.bondsWithin i hi ((C.pi n ℓ.ord_le).unionSites X))
      (hk : b ∉ C.bondsMeeting i hi (ℓ.oldNbhd X (P.oldOrder n) k)) : b ∈ C.bondsWithin i hi
      ℓ.supportPlus := by
  have h := not_or.1 (mt Scales.mem_bondsMeeting.2 hk)
  exact Scales.mem_bondsWithin.2 ⟨ℓ.componentSupport_subset_supportPlus X
      (hX.mem_componentSupport_of_notMem_oldNbhd (Scales.mem_bondsWithin.1 hb).1 h.1),
    ℓ.componentSupport_subset_supportPlus X (hX.mem_componentSupport_of_notMem_oldNbhd
      (Scales.mem_bondsWithin.1 hb).2 h.2)⟩

/-- **The plaquettes which the cascade tests lie in the support `X ∩ W⁺`**: a plaquette with a
corner off it has the threshold `∞`. -/
theorem plaqCorners_subset_componentSupport {P : ROperationParams}
    (hX : ℓ.IsSmallOld P.toOperationParams X) {ε : ℕ → ℝ≥0∞} {m : ℕ}
    {p : Site C.size × Fin 4 × Fin 4} (h : ℓ.cascadeThreshold P X ε m p ≠ ⊤) :
    plaqCorners p.1 p.2.1 p.2.2 ⊆ ℓ.componentSupport X := fun x hx ↦ by
  have h1 := not_not.1 (mt cascadeThreshold_eq_top h) x hx
  obtain ⟨h2, -, h3⟩ := hX.cascadeMarks_nonempty_iff.1 h1
  exact hX.mem_componentSupport_of_notMem_oldNbhd h2 h3

variable {hX hL 𝔫}

/-- **The regularity of the data of a stage reads the layers on `X ∩ W⁺` only.** -/
theorem _root_.CoreLean.WilsonLoop.Data.EqOnLayers.isRegularData_stage_iff {m : ℕ}
    {V V' : Data G C.toScales} (h : V.EqOnLayers (hX.stageLocalSeq hL 𝔫 m) (ℓ.componentSupport X)
    V') {ε₁ : ℝ} :
    IsRegularData 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 m) (ℓ.componentSupport X) V ε₁ ↔
      IsRegularData 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 m) (ℓ.componentSupport X) V' ε₁ :=
  h.isRegularData_iff_of_containsPlaquetteBlocks 𝔫.two_mul_L_le_mul_pow_eMc
    (hX.containsPlaquetteBlocks_componentSupport hL 𝔫 m)

/-- **The minimiser of a stage reads the layers on `X ∩ W⁺` only.** -/
theorem _root_.CoreLean.WilsonLoop.Data.EqOnLayers.measurableAxialMinimiser_stage_eq {m : ℕ}
    {V V' : Data G C.toScales} (h : V.EqOnLayers (hX.stageLocalSeq hL 𝔫 m) (ℓ.componentSupport X)
    V') {hG : G.LieInput}
    {𝔱 : TransportRule G C.toScales} {a₀v a₁v : ℝ} :
    measurableAxialMinimiser 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 m) (ℓ.componentSupport X) hG 𝔱 a₀v
      a₁v V = measurableAxialMinimiser 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 m)
      (ℓ.componentSupport X) hG 𝔱 a₀v a₁v V' :=
  h.measurableAxialMinimiser_eq_of_containsBlocks 𝔫.two_mul_L_le_mul_pow_eMc
    (hX.containsPlaquetteBlocks_componentSupport hL 𝔫 m) (hX.containsLayerBlocks_componentSupport hL
    𝔫 m)
    (hX.stageLocalSeq_Ω_one_subset hL 𝔫 m)

end Label.IsSmallOld

end CoreLean.WilsonLoop

end

end
