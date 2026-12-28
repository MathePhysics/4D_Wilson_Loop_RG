module

public import CoreLean.WilsonLoop.Core.PlaquetteImage

@[expose] public section

/-!
# Fields on a support under a symmetry of the lattice

For a symmetry `k` of the fine lattice and supports with `x ∈ W' ↔ k x ∈ W`, the field `kU` on `W'` of a field `U` on `W` (`SupportField.pull`): its extension
by `kB` is `k` of the extension of `U` by `B` (`pull_extend`), and its action is that of `U` (`action_pull`) (Core, `lem:problem-covariance`; [WL]
`lem:lattice-invariance`).
-/

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N n : ℕ} {G : GaugeGroup N}

namespace LatticeSymm

variable (k : LatticeSymm n)

/-- The ends of the image of a bond are the images of its ends, in one of the two orders. -/
theorem imageBond_ends (b : Fin 4 × Site n) :
    ((k.imageBond b).2 = k.site b.2 ∧ (k.imageBond b).2 + unit n (k.imageBond b).1 = k.site (b.2 + unit n b.1)) ∨
      ((k.imageBond b).2 = k.site (b.2 + unit n b.1) ∧ (k.imageBond b).2 + unit n (k.imageBond b).1 = k.site b.2) := by
  by_cases hs : k.sign b.1
  · refine Or.inl ⟨by simp [imageBond, hs], ?_⟩
    simp [imageBond, hs, site_add_unit, eps]
  · refine Or.inr ⟨by simp [imageBond, hs], ?_⟩
    simp [imageBond, hs, site_add_unit, eps]

variable [NeZero n]

/-- The field `kV` at a bond is a function of the field `V` at the image of the bond. -/
theorem pullback_apply_eq (V : GField G n) (b : Fin 4 × Site n) :
    k.pullback V b.1 b.2 = if k.sign b.1 then V (k.imageBond b).1 (k.imageBond b).2 else (V (k.imageBond b).1 (k.imageBond b).2)⁻¹ := by
  obtain ⟨μ, x⟩ := b
  change V.val ⟨k.site x, k.perm μ, true == k.sign μ⟩ = _
  by_cases hs : k.sign μ
  · simp only [imageBond, hs, ↓reduceIte]
    exact GField.val_pos V _ _
  · simp only [imageBond, hs, Bool.false_eq_true, ↓reduceIte]
    refine (GField.val_neg V _ _).trans ?_
    rw [site_add_unit, eps]
    simp only [hs, Bool.false_eq_true, ↓reduceIte, neg_smul, one_smul, sub_eq_add_neg]

theorem pullback_congr_at {V V' : GField G n} {b : Fin 4 × Site n} (h : V (k.imageBond b).1 (k.imageBond b).2 = V' (k.imageBond b).1 (k.imageBond b).2) :
    k.pullback V b.1 b.2 = k.pullback V' b.1 b.2 := by
  rw [pullback_apply_eq, pullback_apply_eq, h]

theorem imageBond_mem_bondsIn_iff {W W' : Finset (Site n)} (hW : ∀ x, x ∈ W' ↔ k.site x ∈ W) (b : Fin 4 × Site n) : k.imageBond b ∈ bondsIn W ↔ b ∈ bondsIn W' := by
  rw [mem_bondsIn, mem_bondsIn, hW, hW]
  rcases k.imageBond_ends b with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h2, h1]
  exact and_comm

theorem imagePlaq_mem_plaquettesIn_iff {W W' : Finset (Site n)} (hW : ∀ x, x ∈ W' ↔ k.site x ∈ W) {p : Site n × Fin 4 × Fin 4} (hp : p.2.1 < p.2.2) :
    k.imagePlaq p ∈ plaquettesIn W ↔ p ∈ plaquettesIn W' := by
  rw [mem_plaquettesIn, mem_plaquettesIn, plaqCorners_imagePlaq]
  refine and_congr (iff_of_true (k.imagePlaq_lt hp) hp) ⟨fun h x hx => (hW x).2 (h (mem_image_of_mem _ hx)), fun h y hy => ?_⟩
  obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
  exact (hW x).1 (h hx)

/-- The bonds all of whose plaquettes lie in a set, by the sites of these plaquettes. -/
theorem _root_.CoreLean.WilsonLoop.mem_innerBondsIn_iff {D : Finset (Site n)} {b : Fin 4 × Site n} :
    b ∈ innerBondsIn D ↔ ∀ ν, ν ≠ b.1 → ∀ s, s = b.2 ∨ s = b.2 + unit n b.1 → s ∈ D ∧ s + unit n ν ∈ D ∧ s - unit n ν ∈ D := by
  rw [mem_innerBondsIn]
  refine forall₂_congr fun ν _ => ?_
  simp only [plaqCorners, insert_subset_iff, singleton_subset_iff, forall_eq_or_imp, forall_eq, sub_add_cancel]
  rw [show b.2 - unit n ν + unit n b.1 = b.2 + unit n b.1 - unit n ν by abel, show b.2 + unit n ν + unit n b.1 = b.2 + unit n b.1 + unit n ν by abel]
  tauto

theorem imageBond_mem_innerBondsIn {W W' : Finset (Site n)} (hW : ∀ x, x ∈ W' ↔ k.site x ∈ W) {b : Fin 4 × Site n} (hb : b ∈ innerBondsIn W') :
    k.imageBond b ∈ innerBondsIn W := by
  rw [mem_innerBondsIn_iff] at hb ⊢
  intro ν hν s hs
  obtain ⟨ρ, rfl⟩ := k.perm.surjective ν
  rw [imageBond_fst] at hν
  have h1 := hb ρ fun h => hν (by rw [h])
  obtain ⟨s', hs', rfl⟩ : ∃ s', (s' = b.2 ∨ s' = b.2 + unit n b.1) ∧ s = k.site s' := by
    rcases k.imageBond_ends b with ⟨h2, h3⟩ | ⟨h2, h3⟩ <;> rw [h3, h2] at hs <;> rcases hs with rfl | rfl
    · exact ⟨_, Or.inl rfl, rfl⟩
    · exact ⟨_, Or.inr rfl, rfl⟩
    · exact ⟨_, Or.inr rfl, rfl⟩
    · exact ⟨_, Or.inl rfl, rfl⟩
  obtain ⟨h2, h3, h4⟩ := h1 s' hs'
  rw [hW] at h2 h3 h4
  rw [site_add_unit] at h3
  rw [site_sub_unit] at h4
  refine ⟨h2, ?_⟩
  by_cases hs : k.sign ρ
  · simp only [eps, hs, ↓reduceIte, one_smul] at h3 h4
    exact ⟨h3, h4⟩
  · simp only [eps, hs, Bool.false_eq_true, ↓reduceIte, neg_smul, one_smul, sub_neg_eq_add, ← sub_eq_add_neg] at h3 h4
    exact ⟨h4, h3⟩

end LatticeSymm

namespace SupportField

variable [NeZero n] (k : LatticeSymm n) {W : Finset (Site n)} (W' : Finset (Site n))

/-- **The field `kU` on `W' = k⁻¹W`** of a field `U` on `W`. -/
def pull (U : SupportField G W) : SupportField G W' := restrict W' (k.pullback (U.extend 1))

variable {W'} (hW : ∀ x, x ∈ W' ↔ k.site x ∈ W)
include hW

/-- The extension of `kU` by `kB` is `k` of the extension of `U` by `B`. -/
theorem pull_extend (U : SupportField G W) (B : GField G n) : (U.pull k W').extend (k.pullback B) = k.pullback (U.extend B) := by
  funext μ x
  by_cases h : (μ, x) ∈ bondsIn W'
  · have h1 := (k.imageBond_mem_bondsIn_iff hW (μ, x)).2 h
    rw [extend_of_mem _ _ h]
    exact k.pullback_congr_at (b := (μ, x)) ((extend_of_mem 1 U h1).trans (extend_of_mem B U h1).symm)
  · have h1 := mt (k.imageBond_mem_bondsIn_iff hW (μ, x)).1 h
    rw [extend_of_notMem _ _ h]
    exact k.pullback_congr_at (b := (μ, x)) (extend_of_notMem B U h1).symm

theorem pull_extend_one (U : SupportField G W) : (U.pull k W').extend 1 = k.pullback (U.extend 1) := by
  have h := pull_extend k hW U 1
  rwa [LatticeSymm.pullback_trivial] at h

/-- **The action is invariant** (Core, `lem:problem-covariance`). -/
theorem action_pull (U : SupportField G W) : (U.pull k W').action = U.action := by
  classical
  unfold action
  have h1 : plaquettesIn W = (plaquettesIn W').image k.imagePlaq := by
    ext q
    have h2 := k.image_imagePlaq fun p => p ∈ plaquettesIn W
    constructor
    · intro hq
      have h3 : q ∈ univ.filter fun p : Site n × Fin 4 × Fin 4 => p.2.1 < p.2.2 ∧ p ∈ plaquettesIn W := mem_filter.2 ⟨mem_univ _, (mem_plaquettesIn.1 hq).1, hq⟩
      rw [← h2] at h3
      obtain ⟨p, hp, rfl⟩ := mem_image.1 h3
      exact mem_image_of_mem _ ((k.imagePlaq_mem_plaquettesIn_iff hW (mem_filter.1 hp).2.1).1 hq)
    · intro hq
      obtain ⟨p, hp, rfl⟩ := mem_image.1 hq
      exact (k.imagePlaq_mem_plaquettesIn_iff hW (mem_plaquettesIn.1 hp).1).2 hp
  rw [h1, sum_image fun p hp q hq he => k.imagePlaq_injOn (mem_plaquettesIn.1 hp).1 (mem_plaquettesIn.1 hq).1 he, pull_extend_one k hW]
  exact sum_congr rfl fun p _ => congrArg Complex.re (k.actionTerm_pullback_eq _ p)

omit hW in
/-- `k⁻¹(kU) = U`. -/
theorem pull_inv_pull (hW : ∀ x, x ∈ W' ↔ k.site x ∈ W) (U : SupportField G W) : (U.pull k W').pull k⁻¹ W = U := by
  unfold pull
  change restrict W ((k⁻¹).pullback ((U.pull k W').extend 1)) = U
  rw [pull_extend_one k hW, ← LatticeSymm.pullback_mul, mul_inv_cancel, LatticeSymm.pullback_one, restrict_extend]

end SupportField

end CoreLean.WilsonLoop
