module

public import CoreLean.WilsonLoop.Core.CascadeComponents
public import CoreLean.WilsonLoop.Core.RegionsOfCubes
public import CoreLean.WilsonLoop.Core.SmallFieldRegionComponents
public import CoreLean.WilsonLoop.Core.SmallOldComponents
public import CoreLean.WilsonLoop.Core.StepInnerOuter

/-!
# The indicator of the region of a step is a product over the components

`lem:region-components` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) says that the
condition `Λ_{n+1} = Λ` on the region of small fields of a step is a condition on the label, that
`Z^{(0)}` lies in the complement of `Λ`, and one condition for each component `𝒳` of the complement,
that the iteration in `𝒳` ends at `𝒳`.  The Core concludes that the indicator `𝟏_Λ` is the product
of the indicator of the first condition and of one function of the outer field for each component.
This file states the product and its use in `def:component-measure`, where the measure of a treated
component `X` contains "the indicator `𝟏_{Λ_{j+1}}`" on the bonds of the outer variable in `X`.

## Main definitions

* `CoreLean.WilsonLoop.CubeSystem.pieceIndicator`: the factor of a component in `𝟏_Λ`.
* `CoreLean.WilsonLoop.Label.stepLargeCubes`: the cubes of `𝗋_{j+1}` in `Z_{j+1} ∩ X`, for a
  component `X` of `Z_n`.

## Main statements

* `CubeSystem.regionIndicator_eq_mul_prod`,
  `CubeSystem.regionIndicator_eq_mul_prod_touchComponents`: `𝟏_Λ` is the product of the condition on
  the label and of the factors of the parts of the complement of `Λ`, for every division into
  touch-closed parts, and for the components.
* `CubeSystem.pieceIndicator_congr`: under the condition on the label, the factor of a part `𝒳`
  depends on the cubes of `Ω` and of `𝖱` in `𝒳` and on the tests of the field at the bonds of
  `𝖻^*(Ω)` with an end in `𝒳` only.
* `Label.IsSmallOld.isTouchClosed_stepLargeCubes`: `Z_{j+1} ∩ X` is touch-closed in `Z_{j+1}`, for a
  small and old component `X`.
* `Label.AreSmallOld.regionIndicator_eq_mul_prod`: `𝟏_{Λ_{j+1}}` is the product of the condition on
  the label, of the factor of the cubes of `Z_{j+1}` off the treated components, and of the factors
  of the treated components, each with `𝖱 = ∅` and its own outer variable.

## Implementation notes

* **The condition on the label stays a factor.**  The factor of a part reads the data near it only
  if `Z^{(0)} ⊆ 𝕋 \ Λ`; without this the last clause of `lem:region-components` is false (see
  `Core/CascadeComponents.lean`).  In the product the condition is a factor, so that the locality of
  the factors may be used where it holds.
* **A family of parts** is indexed, `𝒳 : ι → Finset _`, so that the treated components of a label,
  which are unions of cubes of `π_n`, index the parts.  The parts need not be distinct.

## References

* Core, `lem:region-components` and the sentence after its proof, `def:step-operation`,
  `def:component-measure`, `eq:old-component`.
-/

@[expose] public section

open Finset

open scoped ENNReal

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid

/-! ### Touch-closed parts -/

namespace Cubes

variable {m : ℕ}

/-- A union of touch-closed parts is touch-closed. -/
theorem IsTouchClosed.biUnion {ι : Type*} {s : Finset ι} {X : ι → Finset (Fin 4 → ZMod m)}
    {U : Finset (Fin 4 → ZMod m)} (h : ∀ i ∈ s, IsTouchClosed (X i) U) :
    IsTouchClosed (s.biUnion X) U where
  subset := biUnion_subset.2 fun i hi ↦ (h i hi).subset
  mem_of_touch _ hc _ hd hcd := by
    obtain ⟨i, hi, hc⟩ := mem_biUnion.1 hc
    exact mem_biUnion.2 ⟨i, hi, (h i hi).mem_of_touch hc hd hcd⟩

end Cubes

namespace CubeGrid

variable {n : ℕ} [NeZero n] {g : CubeGrid n} {X U : Finset (Site n)}

/-- The cubes of a grid in the complement of a union of its cubes. -/
theorem IsUnion.inner_compl (h : g.IsUnion X) : g.inner Xᶜ = (g.inner X)ᶜ := by
  ext c
  rw [mem_inner, mem_compl, mem_inner, subset_compl_iff_disjoint_right, h.disjoint_sites_iff]

/-- **A union of cubes at a positive distance from the rest of `U` is touch-closed in `U`**: two
cubes which touch contain neighbouring sites. -/
theorem IsUnion.isTouchClosed_inner (hX : g.IsUnion X) (hXU : X ⊆ U) (h : DistGE 1 X (U \ X)) :
    IsTouchClosed (g.inner X) (g.inner U) where
  subset := inner_mono hXU
  mem_of_touch c hc d hd hcd := by
    obtain ⟨x, hx, y, hy, hxy⟩ := exists_dinf_le_one_of_touch hcd
    have hyX : y ∈ X := by
      by_contra hyX
      have := h x (mem_inner.1 hc hx) y (mem_sdiff.2 ⟨mem_inner.1 hd hy, hyX⟩)
      omega
    exact mem_inner.2 (mem_sites.1 hy ▸ hX y hyX)

end CubeGrid

/-! ### The factor of a component -/

namespace CubeSystem

variable {C : CubeSystem} {ord : ℕ} {hk : ord < C.k} {Ω Ω' : Finset (C.r (ord + 1) hk).Idx}
  {R R' : Finset (C.s (ord + 1) hk).Idx} {X Λ Λ' : Finset (C.r (ord + 1) hk).Idx} {t : ℝ≥0∞}
  {a a' : Fin 4 × Site (C.cellNum ord) → ℝ≥0∞}

variable (C hk Ω R) in
/-- **The factor of a part `𝒳` of the complement of `Λ` in the indicator `𝟏_Λ`** (Core, the sentence
after `lem:region-components`): one if the iteration in `𝒳`, formed with the magnitudes `a` of the
field at the threshold `t`, ends at `𝒳`, and zero otherwise. -/
noncomputable def pieceIndicator (t : ℝ≥0∞) (X : Finset (C.r (ord + 1) hk).Idx)
    (a : Fin 4 × Site (C.cellNum ord) → ℝ≥0∞) : ℝ :=
  if C.pieceRegion hk Ω R (failingBonds a t) X = X then 1 else 0

theorem pieceIndicator_mem_Icc : C.pieceIndicator hk Ω R t X a ∈ Set.Icc 0 1 := by
  unfold pieceIndicator
  split_ifs <;> simp

/-- The factor of a part is a Borel function of the point, for magnitudes which are. -/
theorem measurable_pieceIndicator {α : Type*} [MeasurableSpace α]
    {a : α → Fin 4 × Site (C.cellNum ord) → ℝ≥0∞} (ha : ∀ b, Measurable fun x ↦ a x b) :
    Measurable fun x ↦ C.pieceIndicator hk Ω R t X (a x) :=
  Measurable.ite (measurable_failingBonds ha t
    (Set.toFinite {F | C.pieceRegion hk Ω R F X = X}).measurableSet) measurable_const
    measurable_const

/-- **`𝟏_Λ` is a product** (Core, the sentence after `lem:region-components`), for any division of
the complement of `Λ` into touch-closed parts: of the indicator of the condition `Z^{(0)} ⊆ 𝕋 \ Λ`
on the label, and of the factors of the parts. -/
theorem regionIndicator_eq_mul_prod {ι : Type*} {s : Finset ι}
    {𝒳 : ι → Finset (C.r (ord + 1) hk).Idx} (h𝒳 : ∀ i ∈ s, IsTouchClosed (𝒳 i) Λᶜ)
    (hcov : ∀ c ∈ Λᶜ, ∃ i ∈ s, c ∈ 𝒳 i) :
    C.regionIndicator hk Ω R t Λ a = (if (C.cascadeStart hk Ω R)ᶜ ⊆ Λᶜ then 1 else 0) *
      ∏ i ∈ s, C.pieceIndicator hk Ω R t (𝒳 i) a := by
  classical
  have h : C.cascadeRegion hk Ω R (failingBonds a t) = Λ ↔ (C.cascadeStart hk Ω R)ᶜ ⊆ Λᶜ ∧
      ∀ i ∈ s, C.pieceRegion hk Ω R (failingBonds a t) (𝒳 i) = 𝒳 i :=
    (cascadeRegion_eq_iff_of_parts (𝒳 := s.image 𝒳) (forall_mem_image.2 h𝒳) fun c hc ↦ by
      simpa using hcov c hc).trans (and_congr_right fun _ ↦ forall_mem_image)
  simp only [pieceIndicator, prod_boole]
  rw [regionIndicator, if_congr h rfl rfl, ite_and, ite_mul, one_mul, zero_mul]

/-- **`𝟏_Λ` is a product over the components of the complement of `Λ`** (Core, the sentence after
`lem:region-components`), the maximal unions of its cubes joined by chains of touching cubes. -/
theorem regionIndicator_eq_mul_prod_touchComponents :
    C.regionIndicator hk Ω R t Λ a = (if (C.cascadeStart hk Ω R)ᶜ ⊆ Λᶜ then 1 else 0) *
      ∏ X ∈ touchComponents Λᶜ, C.pieceIndicator hk Ω R t X a :=
  regionIndicator_eq_mul_prod (𝒳 := id) (fun _ ↦ isTouchClosed_of_mem_touchComponents)
    fun _ ↦ exists_mem_touchComponents

/-- **The factor of a part depends on the data in the part only** (Core, the last clause of
`lem:region-components`), under the condition `Z^{(0)} ⊆ 𝕋 \ Λ` on the label: for two sets of data
`(Ω, 𝖱, Λ)`, `(Ω', 𝖱', Λ')` with this condition, whose sets `Ω` have the same cubes in `𝒳` and whose
sets `𝖱` have the same cubes in `𝒳`, and for two fields which fail at the same bonds of `𝖻^*(Ω)`
with an end in `𝒳`.

The iteration reads `Ω` and `𝖱` in `𝒳^∼` (`pieceRegion_eq_iff_of_agree`).  A cube of `𝒳^∼` which is
not in `Ω`, or which contains a cube of `𝖱`, lies in `Z^{(0)}`, so it lies in `𝒳`. -/
theorem pieceIndicator_congr (hX : IsTouchClosed X Λᶜ) (hX' : IsTouchClosed X Λ'ᶜ)
    (hZ : (C.cascadeStart hk Ω R)ᶜ ⊆ Λᶜ) (hZ' : (C.cascadeStart hk Ω' R')ᶜ ⊆ Λ'ᶜ)
    (hΩ : ∀ c ∈ X, c ∈ Ω ↔ c ∈ Ω')
    (hR : ∀ c, parent (C.s (ord + 1) hk) (C.r (ord + 1) hk) c ∈ X → (c ∈ R ↔ c ∈ R'))
    (ha : ∀ b ∈ C.stepStarBonds ord hk ((C.r (ord + 1) hk).unionSites Ω),
      b ∈ C.bondsMeeting ord hk.le ((C.r (ord + 1) hk).unionSites X) → (t ≤ a b ↔ t ≤ a' b)) :
    C.pieceIndicator hk Ω R t X a = C.pieceIndicator hk Ω' R' t X a' := by
  -- a cube of `Z^{(0)}` in `𝒳^∼` lies in `𝒳`
  have hnear : ∀ {Ω : Finset (C.r (ord + 1) hk).Idx} {R Λ}, IsTouchClosed X Λᶜ →
      (C.cascadeStart hk Ω R)ᶜ ⊆ Λᶜ → (C.cascadeStart hk Ω R)ᶜ ∩ enlarge X ⊆ X := by
    intro Ω R Λ hX hZ c hc
    obtain ⟨d, hd, hdc⟩ := mem_enlarge.1 (mem_inter.1 hc).2
    exact hX.mem_of_touch hd (hZ (mem_inter.1 hc).1) hdc
  have hΩZ : ∀ {Ω : Finset (C.r (ord + 1) hk).Idx} {R c}, c ∉ Ω → c ∈ (C.cascadeStart hk Ω R)ᶜ :=
    fun hc ↦ by
      rw [compl_cascadeStart]
      exact mem_union_left _ (subset_enlargeIter _ _ (mem_compl.2 hc))
  have hRZ : ∀ {Ω : Finset (C.r (ord + 1) hk).Idx} {R c}, c ∈ R →
      parent (C.s (ord + 1) hk) (C.r (ord + 1) hk) c ∈ (C.cascadeStart hk Ω R)ᶜ := by
    intro Ω R c hc
    rw [compl_cascadeStart]
    exact mem_union_right _ (subset_enlarge _ (cover_subset_meet R (mem_cover.2 ⟨c, hc, rfl⟩)))
  have hin := hnear hX hZ
  have hin' := hnear hX' hZ'
  refine if_congr (pieceRegion_eq_iff_of_agree (fun c hc ↦ ?_) (fun c hc ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩)
    (fun b hb hbX ↦ by simpa only [mem_failingBonds] using ha b hb hbX) hin hin') rfl rfl
  · by_cases hcX : c ∈ X
    · exact hΩ c hcX
    · exact iff_of_true (by_contra fun h ↦ hcX (hin (mem_inter.2 ⟨hΩZ h, hc⟩)))
        (by_contra fun h ↦ hcX (hin' (mem_inter.2 ⟨hΩZ h, hc⟩)))
  · exact (hR c (hin (mem_inter.2 ⟨hRZ h, hc⟩))).1 h
  · exact (hR c (hin' (mem_inter.2 ⟨hRZ h, hc⟩))).2 h

end CubeSystem

/-! ### The treated components of a label -/

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n}

variable (ℓ) in
/-- **The cubes of `𝗋_{j+1}` in `Z_{j+1} ∩ X`**, for a union `X` of cubes of `π_n` (Core,
`def:component-measure`): the part of the region of large fields of the step `j + 1` in `X`, near
which the outer variable of `X` lives.  The bonds `𝖡^out_{Z_{j+1} ∩ X}` of that variable are the
bonds of `𝖻^*(Ω_{j+1})` with an end in these cubes. -/
def stepLargeCubes (X : Finset (C.pi n ℓ.ord_le).Idx) (j : ℕ) (hj : j < n) :
    Finset (C.r (j + 1) (hj.trans_le ℓ.ord_le)).Idx :=
  (C.r (j + 1) (hj.trans_le ℓ.ord_le)).inner (ℓ.Z (j + 1) ∩ (C.pi n ℓ.ord_le).unionSites X)

variable {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} {j : ℕ}

namespace IsSmallOld

/-- `Z_{j+1} ∩ X = W_j^{∼10}` is a union of cubes of `𝗋_{j+1}` (`eq:old-component`). -/
theorem isUnion_Z_inter (hX : ℓ.IsSmallOld P X) (hj : P.oldOrder n ≤ j) (hjn : j < n) :
    (C.r (j + 1) (hjn.trans_le ℓ.ord_le)).IsUnion
      (ℓ.Z (j + 1) ∩ (C.pi n ℓ.ord_le).unionSites X) := by
  rw [hX.Z_inter j hj hjn]
  exact isUnion_oldNbhd hjn 10

theorem unionSites_stepLargeCubes (hX : ℓ.IsSmallOld P X) (hj : P.oldOrder n ≤ j) (hjn : j < n) :
    (C.r (j + 1) (hjn.trans_le ℓ.ord_le)).unionSites (ℓ.stepLargeCubes X j hjn) =
      ℓ.Z (j + 1) ∩ (C.pi n ℓ.ord_le).unionSites X :=
  (hX.isUnion_Z_inter hj hjn).unionSites_inner

/-- **`Z_{j+1} ∩ X` is touch-closed in `Z_{j+1}`** for a small and old component `X`: `Z_{j+1}` lies
in `Z_n`, and `X` is far from the rest of `Z_n`. -/
theorem isTouchClosed_stepLargeCubes (hX : ℓ.IsSmallOld P X) (hj : P.oldOrder n ≤ j)
    (hjn : j < n) : IsTouchClosed (ℓ.stepLargeCubes X j hjn)
      ((C.r (j + 1) (hjn.trans_le ℓ.ord_le)).inner (ℓ.Z (j + 1))) := by
  refine (hX.isUnion_Z_inter hj hjn).isTouchClosed_inner inter_subset_left
    (hX.distGE_Z_sdiff.mono (C.one_le_M_mul_R_mul_pow n) inter_subset_right ?_)
  rw [sdiff_inter_self_left]
  exact sdiff_subset_sdiff (ℓ.Z_mono (Nat.succ_le_of_lt hjn)) Subset.rfl

end IsSmallOld

/-- **The indicator `𝟏_{Λ_{j+1}}` and the treated components** (Core, `def:component-measure`,
`lem:region-components`): for a set `𝒳` of small and old components of `Z_n` and a step `j + 1`,
`h ≤ j < n`, whose set `𝖱` has no cube in them (`eq:old-component`), the indicator is the product of
* the condition `Z^{(0)} ⊆ Z_{j+1}` on the label,
* the factor of the cubes of `Z_{j+1}` which lie in no `X ∈ 𝒳`,
* for every `X ∈ 𝒳` the factor of `Z_{j+1} ∩ X`, formed with `𝖱 = ∅` and with any field which has
  the magnitudes of the given one at the bonds of `𝖻^*(Ω_{j+1})` with an end in `Z_{j+1} ∩ X`,
  those of `𝖡^out_{Z_{j+1} ∩ X}`. -/
theorem AreSmallOld.regionIndicator_eq_mul_prod {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
    (h𝒳 : ℓ.AreSmallOld P 𝒳) (hj : P.oldOrder n ≤ j) (hjn : j < n)
    (hΩ : ℓ.RegionsOfCubes) (hℓ : ℓ.ConfinedRelics)
    {R : Finset (C.s (j + 1) (hjn.trans_le ℓ.ord_le)).Idx}
    (hR : ∀ X ∈ 𝒳, ∀ c ∈ R, parent (C.s (j + 1) (hjn.trans_le ℓ.ord_le))
      (C.r (j + 1) (hjn.trans_le ℓ.ord_le)) c ∉ ℓ.stepLargeCubes X j hjn)
    {t : ℝ≥0∞} {a : Fin 4 × Site (C.cellNum j) → ℝ≥0∞}
    {a' : Finset (C.pi n ℓ.ord_le).Idx → Fin 4 × Site (C.cellNum j) → ℝ≥0∞}
    (ha : ∀ X ∈ 𝒳, ∀ b ∈ C.stepStarBonds j (hjn.trans_le ℓ.ord_le) (ℓ.Ω (j + 1)),
      b ∈ C.bondsMeeting j (hjn.trans_le ℓ.ord_le).le
        (ℓ.Z (j + 1) ∩ (C.pi n ℓ.ord_le).unionSites X) → a' X b = a b) :
    let hk := hjn.trans_le ℓ.ord_le
    let Ω := (C.r (j + 1) hk).inner (ℓ.Ω (j + 1))
    let Z := (C.r (j + 1) hk).inner (ℓ.Z (j + 1))
    C.regionIndicator hk Ω R t ((C.r (j + 1) hk).inner (ℓ.Λ (j + 1))) a =
      (if (C.cascadeStart hk Ω R)ᶜ ⊆ Z then 1 else 0) *
        (C.pieceIndicator hk Ω R t (Z \ 𝒳.biUnion fun X ↦ ℓ.stepLargeCubes X j hjn) a *
          ∏ X ∈ 𝒳, C.pieceIndicator hk Ω ∅ t (ℓ.stepLargeCubes X j hjn) (a' X)) := by
  intro hk Ω Z
  have hZ : ((C.r (j + 1) hk).inner (ℓ.Λ (j + 1)))ᶜ = Z :=
    (hℓ.1 (j + 1) hjn j.succ_pos).inner_compl.symm
  have hclosed : ∀ X ∈ 𝒳, IsTouchClosed (ℓ.stepLargeCubes X j hjn) Z := fun X hX ↦
    (h𝒳 X hX).isTouchClosed_stepLargeCubes hj hjn
  rw [CubeSystem.regionIndicator_eq_mul_prod (s := insertNone 𝒳) (𝒳 := fun o ↦
    o.elim (Z \ 𝒳.biUnion fun X ↦ ℓ.stepLargeCubes X j hjn) fun X ↦ ℓ.stepLargeCubes X j hjn), hZ,
    prod_insertNone]
  · -- the factors of the treated components, where the condition on the label holds
    split_ifs with h
    · refine congrArg _ (congrArg _ (prod_congr rfl fun X hX ↦ ?_))
      have hX' := hZ.symm ▸ hclosed X hX
      have h' := hZ.symm ▸ h
      refine CubeSystem.pieceIndicator_congr hX' hX' h' ((compl_subset_compl.2
        (CubeSystem.cascadeStart_anti (empty_subset R))).trans h') (fun _ _ ↦ Iff.rfl)
        (fun c hcX ↦ iff_of_false (fun hc ↦ hR X hX c hc hcX) (notMem_empty c)) fun b hb hbX ↦ ?_
      rw [(hΩ (j + 1) hjn j.succ_pos).unionSites_inner] at hb
      rw [Option.elim_some, (h𝒳 X hX).unionSites_stepLargeCubes hj hjn] at hbX
      rw [ha X hX b hb hbX]
    · rw [zero_mul, zero_mul]
  · rw [hZ]
    rintro (_ | X) hX
    · exact (IsTouchClosed.biUnion hclosed).sdiff
    · exact hclosed X (some_mem_insertNone.1 hX)
  · rw [hZ]
    intro c hc
    by_cases h : c ∈ 𝒳.biUnion fun X ↦ ℓ.stepLargeCubes X j hjn
    · obtain ⟨X, hX, hcX⟩ := mem_biUnion.1 h
      exact ⟨some X, some_mem_insertNone.2 hX, hcX⟩
    · exact ⟨none, none_mem_insertNone, mem_sdiff.2 ⟨hc, h⟩⟩

end Label

end WilsonLoop

end CoreLean
