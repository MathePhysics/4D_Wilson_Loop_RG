module

public import CoreLean.WilsonLoop.Core.CurrentLatticeSymm
public import CoreLean.WilsonLoop.Core.LatticeTransport
public import CoreLean.WilsonLoop.Core.RegularFields

@[expose] public section

/-!
# The image of a plaquette under a symmetry of the lattice

The positive plaquette `h_* p` (`LatticeSymm.imagePlaq`) onto which a symmetry `h` maps a plaquette `p`, up to orientation: its corners are the images of the
corners of `p` (`plaqCorners_imagePlaq`), `p ↦ h_* p` is a bijection of the positive plaquettes (`image_imagePlaq`), and the plaquette variables and the action
terms of `hU` at `p` are those of `U` at `h_* p` (Core, the proof of `prop:polarisation`(ii); [WL] `lem:lattice-invariance`).
-/

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.LatticeSymm

variable {N n : ℕ} (h : LatticeSymm n)

/-- **The image `h_* p` of a plaquette**, with positive orientation. -/
def imagePlaq (p : Site n × Fin 4 × Fin 4) : Site n × Fin 4 × Fin 4 :=
  let z := squareBase (h.site p.1) (h.perm p.2.1) (h.sign p.2.1) (h.perm p.2.2) (h.sign p.2.2)
  if h.perm p.2.1 < h.perm p.2.2 then (z, h.perm p.2.1, h.perm p.2.2) else (z, h.perm p.2.2, h.perm p.2.1)

theorem imagePlaq_lt {p : Site n × Fin 4 × Fin 4} (hp : p.2.1 < p.2.2) : (h.imagePlaq p).2.1 < (h.imagePlaq p).2.2 := by
  unfold imagePlaq
  dsimp only
  split_ifs with hlt
  · exact hlt
  · exact lt_of_le_of_ne (not_lt.1 hlt) (h.perm.injective.ne hp.ne')

variable [NeZero n]

/-- The corners of the image are the images of the corners. -/
theorem plaqCorners_imagePlaq (p : Site n × Fin 4 × Fin 4) :
    plaqCorners (h.imagePlaq p).1 (h.imagePlaq p).2.1 (h.imagePlaq p).2.2 = (plaqCorners p.1 p.2.1 p.2.2).image h.site := by
  obtain ⟨x, μ, ν⟩ := p
  have key : plaqCorners (squareBase (h.site x) (h.perm μ) (h.sign μ) (h.perm ν) (h.sign ν)) (h.perm μ) (h.perm ν) = (plaqCorners x μ ν).image h.site := by
    ext y
    simp only [plaqCorners, squareBase, mem_image, mem_insert, mem_singleton, exists_eq_or_imp, exists_eq_left, site_add_unit, eps]
    cases h.sign μ <;> cases h.sign ν <;> simp only [Bool.false_eq_true, ↓reduceIte, one_smul, neg_smul, zero_add, add_zero, sub_zero] <;>
    · constructor <;> rintro (h1 | h1 | h1 | h1) <;> first
        | exact Or.inl (h1.symm.trans (by abel1))
        | exact Or.inr (Or.inl (h1.symm.trans (by abel1)))
        | exact Or.inr (Or.inr (Or.inl (h1.symm.trans (by abel1))))
        | exact Or.inr (Or.inr (Or.inr (h1.symm.trans (by abel1))))
        | exact Or.inl (h1.trans (by abel1)).symm
        | exact Or.inr (Or.inl (h1.trans (by abel1)).symm)
        | exact Or.inr (Or.inr (Or.inl (h1.trans (by abel1)).symm))
        | exact Or.inr (Or.inr (Or.inr (h1.trans (by abel1)).symm))
  unfold imagePlaq
  dsimp only
  split_ifs with hlt
  · exact key
  · rw [← key]
    ext y
    simp only [plaqCorners, mem_insert, mem_singleton, add_right_comm _ (unit n (h.perm ν)) (unit n (h.perm μ))]
    tauto

omit [NeZero n] in
/-- `p ↦ h_* p` is injective on the positive plaquettes. -/
theorem imagePlaq_injOn : Set.InjOn h.imagePlaq {p | p.2.1 < p.2.2} := by
  rintro ⟨x, μ, ν⟩ hp ⟨x', μ', ν'⟩ hp' he
  have hp1 : μ < ν := hp
  have hp2 : μ' < ν' := hp'
  unfold imagePlaq at he
  dsimp only at he
  have hsite : ∀ a b a' b', a = a' → b = b' → squareBase (h.site x) (h.perm a) (h.sign a) (h.perm b) (h.sign b) =
      squareBase (h.site x') (h.perm a') (h.sign a') (h.perm b') (h.sign b') → x = x' := by
    rintro a b _ _ rfl rfl he
    exact h.siteEquiv.injective (sub_left_injective he)
  split_ifs at he with h1 h2 h2 <;> simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at he <;> obtain ⟨he, hμ, hν⟩ := he
  · rw [hsite _ _ _ _ hμ hν he, hμ, hν]
  · omega
  · omega
  · rw [hsite _ _ _ _ hν hμ he, hμ, hν]

/-- **A set of positive plaquettes as an image**: the plaquettes which `h` maps onto positive plaquettes with a property. -/
theorem image_imagePlaq (P : Site n × Fin 4 × Fin 4 → Prop) [DecidablePred P] :
    (univ.filter fun p : Site n × Fin 4 × Fin 4 => p.2.1 < p.2.2 ∧ P (h.imagePlaq p)).image h.imagePlaq = univ.filter fun p => p.2.1 < p.2.2 ∧ P p := by
  have h1 : (univ.filter fun p : Site n × Fin 4 × Fin 4 => p.2.1 < p.2.2).image h.imagePlaq = univ.filter fun p => p.2.1 < p.2.2 := by
    refine eq_of_subset_of_card_le (fun q hq => ?_) (le_of_eq (card_image_of_injOn fun p hp q hq he =>
      h.imagePlaq_injOn (mem_filter.1 hp).2 (mem_filter.1 hq).2 he).symm)
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hq
    exact mem_filter.2 ⟨mem_univ _, h.imagePlaq_lt (mem_filter.1 hp).2⟩
  ext q
  constructor
  · intro hq
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hq
    exact mem_filter.2 ⟨mem_univ _, h.imagePlaq_lt (mem_filter.1 hp).2.1, (mem_filter.1 hp).2.2⟩
  · intro hq
    have h2 : q ∈ univ.filter fun p : Site n × Fin 4 × Fin 4 => p.2.1 < p.2.2 := mem_filter.2 ⟨mem_univ _, (mem_filter.1 hq).2.1⟩
    rw [← h1] at h2
    obtain ⟨p, hp, rfl⟩ := mem_image.1 h2
    exact mem_image.2 ⟨p, mem_filter.2 ⟨mem_univ _, (mem_filter.1 hp).2, (mem_filter.1 hq).2.2⟩, rfl⟩

variable {G : GaugeGroup N}

theorem plaqDev_pullback_eq (V : GField G n) (p : Site n × Fin 4 × Fin 4) : plaqDev (h.pullback V) p = plaqDev V (h.imagePlaq p) := by
  rw [h.plaqDev_pullback]
  unfold imagePlaq
  dsimp only
  split_ifs
  · rfl
  · exact (plaqDev_swap _ _ _ _).symm

theorem actionTerm_pullback_eq (V : GField G n) (p : Site n × Fin 4 × Fin 4) :
    actionTerm (h.pullback V).toConfig p.2.1 p.2.2 p.1 = actionTerm V.toConfig (h.imagePlaq p).2.1 (h.imagePlaq p).2.2 (h.imagePlaq p).1 := by
  rw [h.actionTerm_pullback]
  unfold imagePlaq
  dsimp only
  split_ifs
  · rfl
  · exact (actionTerm_comm _ _ _ _).symm

end CoreLean.WilsonLoop.LatticeSymm
