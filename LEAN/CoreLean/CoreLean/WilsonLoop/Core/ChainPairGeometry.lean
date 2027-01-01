module

public import CoreLean.WilsonLoop.Core.ChainSettingSupport
public import CoreLean.WilsonLoop.Core.LocalisedSetting

/-!
# The settings of the first two links inside the domain of a pair

Core, `def:chain-pair`, `def:label`, `prop:membership-through`: a pair at the new sequence is given on `Y ∩ (W ∪ 𝒵)`, with the support `W` of the label and the region `𝒵` of the treated components.  The first two links are formed on supports with one more layer of cubes.  Their cubes lie in the domain of the pair at the sites outside of the layer
zero, and near the first domain.

## Main statements

* `Label.AreSmallOld.mem_support_union_of_mem_chainNewSeq`: the collar of the new sequence in `W ∪ 𝒵`.
* `Label.AreSmallOld.pairGeometry`: **the setting of a link inside the domain of a pair**.

## References

* Core `def:chain-pair`, `def:label`, `lem:support`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop.Label.AreSmallOld

open Blocks

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}

/-- **The sites within `M'a_i` of a domain of the new sequence lie in `W ∪ 𝒵`** (Core, `def:support`, `def:chain-sequences`(i)), for a block size `M' = L^{e'}` below `M`. -/
theorem mem_support_union_of_mem_chainNewSeq (h𝒳 : ℓ.AreSmallOld P 𝒳) (hL : 28 ≤ C.L) {e' : ℕ} (he' : e' + 1 ≤ C.eM) {i : ℕ} (hi : 1 ≤ i) (hik : i ≤ C.k) {x : Site C.size} (hx : x ∈ (h𝒳.chainNewSeq hL).Ω i) {y : Site C.size} (hyx : dinf y x ≤ C.L ^ e' * C.L ^ i) : y ∈ ℓ.support ∪ ℓ.treatedRegion 𝒳 := by
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · rw [ℓ.support_of_ord_eq_zero h0]
    exact mem_union_left _ (mem_univ y)
  refine (h𝒳.chainNewSeq hL).mem_of_dinf_le_of_mem_Ω (by norm_num) he' (Z := ℓ.support ∪ ℓ.treatedRegion 𝒳) (fun z w hw hzw ↦ ?_) hi hik hx hyx
  rcases mem_union.1 (h𝒳.chainNewSeq_Ω_one_subset hL hw) with h | h
  · exact mem_union_left _ (ℓ.mem_support_of_dinf_le hn h hzw)
  · rcases h𝒳.mem_treatedRegion_or_mem_Λ_of_le h hzw with h' | h'
    · exact mem_union_right _ h'
    · exact mem_union_left _ (ℓ.Ω_one_subset_support hn (ℓ.toDomainSeq.Ω_anti hn (ℓ.Λ_subset_Ω n h')))

/-- **The setting of a link inside the domain of a pair** (Core, `def:chain-pair`, `prop:membership-through`): let the domains of the setting lie in those of the new sequence, and its neighbourhood in the domain `V`. Then the layers of the setting are at most those of the new sequence, and the cubes lie in `V ∩ (W ∪ 𝒵)` at the sites outside of the
layer zero, and at the sites of the least support of the localised sequence for the numbers `R₂` and `M₁ = L^{eM₁}` with `R₂M₁ ≤ M_c`. -/
theorem pairGeometry (h𝒳 : ℓ.AreSmallOld P 𝒳) (hL : 28 ≤ C.L) {e e' R R' : ℕ} {he : e ≤ C.toScales.mT} {he' : e' ≤ C.toScales.mT} (𝔖 : LocalisedSetting he R he' R') (hΩ : ∀ i, 𝔖.D.Ω i ⊆ (h𝒳.chainNewSeq hL).Ω i) {V : Finset (Site C.size)} (hV : 𝔖.X ⊆ V) {eMc eM₁ R₂ : ℕ} (heMc : eMc + 2 ≤ C.eM) (heM₁ : eM₁ ≤ eMc)
    (hR₂ : R₂ * C.L ^ eM₁ ≤ C.L ^ eMc) :
    (∀ x, 𝔖.D.toDomSeq.sc x ≤ n ∧ x ∈ (h𝒳.chainNewSeq hL).Ω (𝔖.D.toDomSeq.sc x)) ∧ (∀ l, 𝔖.D'.Ω l ⊆ (h𝒳.chainNewSeq hL).Ω l) ∧ (∀ l, n < l → 𝔖.D'.Ω l = ∅) ∧
      (∀ x ∈ 𝔖.Y, 𝔖.D.toDomSeq.sc x = 0 ∨ 𝔖.D.unitCube x ⊆ V ∩ (ℓ.support ∪ ℓ.treatedRegion 𝒳)) ∧
      ∀ x ∈ 𝔖.Y, ∀ y ∈ 𝔖.D'.Ω 1, dinf x y ≤ R₂ * C.L ^ eM₁ * C.L + C.L ^ eM₁ → 𝔖.D.unitCube x ⊆ V ∩ (ℓ.support ∪ ℓ.treatedRegion 𝒳) := by
  have hempty (l : ℕ) (hl : n < l) : (h𝒳.chainNewSeq hL).Ω l = ∅ := by
    rw [chainNewSeq_Ω, chainNewΩ]
    exact ite_eq_right (not_le.2 hl)
  have hmem (x : Site C.size) : x ∈ (h𝒳.chainNewSeq hL).Ω (𝔖.D.toDomSeq.sc x) := hΩ _ (𝔖.D.mem_toDomSeq_Ω.1 (𝔖.D.toDomSeq.mem_sc x))
  have hsc (x : Site C.size) : 𝔖.D.toDomSeq.sc x ≤ n := by
    by_contra h
    have h₁ := hmem x
    rw [hempty _ (not_le.1 h)] at h₁
    exact notMem_empty x h₁
  have hΩ' (l : ℕ) : 𝔖.D'.Ω l ⊆ (h𝒳.chainNewSeq hL).Ω l := (𝔖.Ω_subset l).trans (hΩ l)
  have hVc (x : Site C.size) (hx : x ∈ 𝔖.Y) : 𝔖.D.unitCube x ⊆ V := (𝔖.unitCube_subset x hx).trans hV
  have hL₁ : 1 ≤ C.L := C.L_pos
  have hcube (x : Site C.size) (hx : x ∈ 𝔖.Y) (h : 𝔖.D.toDomSeq.sc x ≠ 0) : 𝔖.D.unitCube x ⊆ V ∩ (ℓ.support ∪ ℓ.treatedRegion 𝒳) := fun z hz ↦ by
    have hz' : dinf z x ≤ 2 * C.L ^ 𝔖.D.toDomSeq.sc x := (DomainSeq.mem_unitCube 𝔖.D).1 hz
    have h₁ : 2 ≤ C.L ^ 1 := by rw [pow_one]; omega
    exact mem_inter.2 ⟨hVc x hx hz, h𝒳.mem_support_union_of_mem_chainNewSeq hL (e' := 1) (by omega) (Nat.one_le_iff_ne_zero.2 h) ((hsc x).trans ℓ.ord_le) (hmem x) (hz'.trans (Nat.mul_le_mul_right _ h₁))⟩
  refine ⟨fun x ↦ ⟨hsc x, hmem x⟩, hΩ', fun l hl ↦ subset_empty.1 ((hΩ' l).trans_eq (hempty l hl)), fun x hx ↦ ?_, fun x hx y hy hxy ↦ ?_⟩
  · by_cases h : 𝔖.D.toDomSeq.sc x = 0
    exacts [Or.inl h, Or.inr (hcube x hx h)]
  · by_cases h : 𝔖.D.toDomSeq.sc x = 0
    · intro z hz
      have hz' : dinf z x ≤ 2 * C.L ^ 𝔖.D.toDomSeq.sc x := (DomainSeq.mem_unitCube 𝔖.D).1 hz
      rw [h, pow_zero, mul_one] at hz'
      refine mem_inter.2 ⟨hVc x hx hz, h𝒳.mem_support_union_of_mem_chainNewSeq hL (e' := eMc + 1) (by omega) le_rfl (by
        by_contra hk
        have h₁ := hΩ' 1 hy
        rw [(h𝒳.chainNewSeq hL).Ω_eq_empty 1 (not_le.1 hk)] at h₁
        exact notMem_empty y h₁) (hΩ' 1 hy) ?_⟩
      have h₁ := dinf_triangle z x y
      have h₂ : R₂ * C.L ^ eM₁ * C.L ≤ C.L ^ eMc * C.L := Nat.mul_le_mul_right _ hR₂
      have h₃ : C.L ^ eM₁ ≤ C.L ^ eMc := Nat.pow_le_pow_right hL₁ heM₁
      have h₄ : C.L ^ eMc * 28 ≤ C.L ^ eMc * C.L := Nat.mul_le_mul_left _ hL
      have h₅ : C.L ^ eMc * C.L * 28 ≤ C.L ^ eMc * C.L * C.L := Nat.mul_le_mul_left _ hL
      have h₆ : 1 ≤ C.L ^ eMc := Nat.one_le_pow _ _ hL₁
      rw [pow_one, pow_succ]
      omega
    · exact hcube x hx h

end CoreLean.WilsonLoop.Label.AreSmallOld

end
