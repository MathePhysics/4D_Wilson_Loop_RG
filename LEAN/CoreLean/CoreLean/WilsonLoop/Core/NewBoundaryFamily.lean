module

public import CoreLean.WilsonLoop.Core.NewBoundaryParts
public import CoreLean.WilsonLoop.Core.LayerPairRead
public import CoreLean.WilsonLoop.Core.RelicAnchors
public import CoreLean.WilsonLoop.Core.TermPairSets

@[expose] public section

/-!
# The new boundary family of a label

Core, `thm:step-density`: the family `𝐁^{(n+1)}`, with the clauses of `def:density`(iii) for the scale `n + 1` of the new label. The support, the reach, the admissible rotations,
the anchors, and the spaces of the pairs are those of the label; what remains are the parts of the terms on a set `𝒜 X` of arguments with their bounds.

* `Label.partsFamily`: the family of the parts, with the width `0`.
* `Label.exists_newBoundaryFamily`: **the clauses of the density for this family, and its value.**
* `Label.mem_termPairSet_of_mem_domain`: the pairs of the domain lie in the sets which the parts ask for; the clause on the collected terms follows.
-/

open Finset
open scoped Matrix Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Cubes BoundaryFamily

namespace Label

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {C : CubeSystem} {m : ℕ} {P : Type*}

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- The relic regions near the set of a term with the width `0`. -/
abbrev bdRelics (ℓ : Label C m) (j : Fin m) (X : Finset (C.pi (j + 1) (ℓ.succ_le_k j)).Idx) : Finset (ℕ × Finset (Site C.size)) :=
  ℓ.nearRelics (j + 1) ((C.pi (j + 1) (ℓ.succ_le_k j)).unionSites (enlargeIter 0 X))

/-- **The family of boundary terms of a label formed from the parts of its values**, with the width `0`, the range `k`, and the bounds `b` of the rotations at the anchors. -/
abbrev partsFamily (G : GaugeGroup N) (ℓ : Label C m) (j : Fin m) (ρ : BoundaryRadii) (Sb : ℕ → Set (Fin 4 × Site C.size)) (k : ℕ) (b : ℕ → ℝ)
    (Dat : (X : Finset (C.pi (j + 1) (ℓ.succ_le_k j)).Idx) → Unit → ScaleForms N C.size → P → Set (BdArgs N C.size (j + 1) (ℓ.boundarySupport (j + 1) (ℓ.succ_le_k j) 0 k X)))
    (val : (X : Finset (C.pi (j + 1) (ℓ.succ_le_k j)).Idx) → Unit → ScaleForms N C.size → P → BdArgs N C.size (j + 1) (ℓ.boundarySupport (j + 1) (ℓ.succ_le_k j) 0 k X) → ℂ) :
    BoundaryFamily N (C.pi (j + 1) (ℓ.succ_le_k j)) (j + 1) P :=
  ofParts G (ℓ.rotationLayers (j + 1) (ℓ.succ_le_k j)) ρ (ℓ.boundaryGeometry (j + 1) (ℓ.succ_le_k j)) Sb 0 k ℓ.support
    (fun X => ℓ.anchorRotations N (j + 1) ((C.pi (j + 1) (ℓ.succ_le_k j)).unionSites (enlargeIter 0 X)) b) (fun _ => univ) Dat val

variable {ℓ : Label C m} {j : Fin m} {ρ : BoundaryRadii} {Sb : ℕ → Set (Fin 4 × Site C.size)} {k : ℕ} {b : ℕ → ℝ}

/-- **The new boundary family** (Core, `thm:step-density`): the clauses `boundary`, `boundary_pending`, `boundary_readsOn`, `boundary_rotated`, and `real` of a density for the
family of the parts, the criterion for its domain, and its value at the arguments `t X ω`. -/
theorem exists_newBoundaryFamily (hG : G.LieInput) (hGc : IsClosed G.mats) (hle : G.carrier ≤ G.complexified) {Sp : DensitySpaces N C} {Pd : PairSpaceParams N C G}
    (hSp : ∀ i Ω Y a₀ a₁, Sp.layerPairs i Ω Y a₀ a₁ = layerPairSpace Pd Ω i Y a₀ a₁) (hρ : ρ.IsValid ((j : ℕ) + 1)) (hk : k ≤ C.R (j + 1) / 8 + 4) {α₀ α₁ : ℕ → ℝ} {B₀ κ : ℝ}
    {𝒜 : (X : Finset (C.pi (j + 1) (ℓ.succ_le_k j)).Idx) → ScaleForms N C.size → P → Set (BdArgs N C.size (j + 1) (ℓ.boundarySupport (j + 1) (ℓ.succ_le_k j) 0 k X))}
    (h𝒜 : ∀ X ∈ ℓ.boundaryDomains j, ∀ F p, ∀ t ∈ 𝒜 X F p, (∀ b, t.1.J b ∈ G.lieC) → t.1 ∈ Sp.layerPairsIn (j + 1) ℓ.Ω α₀ α₁ ℓ.support _)
    (h𝒜o : ∀ X ∈ ℓ.boundaryDomains j, ∀ F p, BdArgs.IsRelOpen G Set.univ (𝒜 X F p))
    (h𝒜f : ∀ X ∈ ℓ.boundaryDomains j, ℓ.bdRelics j X = ∅ → ∀ F p p', 𝒜 X F p = 𝒜 X F p')
    {Ωs : Type*} {F : Ωs → ScaleForms N C.size} {p : Ωs → P} {t : (X : Finset (C.pi (j + 1) (ℓ.succ_le_k j)).Idx) → Ωs →
      BdArgs N C.size (j + 1) (ℓ.boundarySupport (j + 1) (ℓ.succ_le_k j) 0 k X)} {z : Finset (C.pi (j + 1) (ℓ.succ_le_k j)).Idx → Ωs → ℂ}
    {bX : Finset (C.pi (j + 1) (ℓ.succ_le_k j)).Idx → ℝ}
    (h : ∀ X ∈ ℓ.boundaryDomains j, HasPart G ℓ.support (BoundaryFamily.readBonds (ℓ.boundaryGeometry (j + 1) (ℓ.succ_le_k j)) Sb 0 k X) ((ℓ.bdRelics j X).biUnion C.relicAnchors) (𝒜 X)
      (fun ω => cutForms (j + 1) (F ω)) p (t X) (ℓ.bdRelics j X = ∅) (z X) (bX X))
    (hb : ∀ X ∈ ℓ.boundaryDomains j, bX X ≤ B₀ * Real.exp (-κ * (C.pi (j + 1) (ℓ.succ_le_k j)).linSize X)) (hF : ∀ ω i μ x, F ω i μ x ∈ G.lie)
    (ht : ∀ X ∈ ℓ.boundaryDomains j, ∀ ω, (t X ω).Real G)
    (ht𝒜 : ∀ X ∈ ℓ.boundaryDomains j, ∀ ω, t X ω ∈ 𝒜 X (cutForms (j + 1) (F ω)) (p ω) ∧
      (t X ω).normal ℓ.support (BoundaryFamily.readBonds (ℓ.boundaryGeometry (j + 1) (ℓ.succ_le_k j)) Sb 0 k X) ∈ 𝒜 X (cutForms (j + 1) (F ω)) (p ω)) :
    ∃ Dat val, ((ℓ.partsFamily G j ρ Sb k b Dat val).IsBounded G (ℓ.boundaryDomains j)
        (fun X ↦ Sp.layerPairsIn (j + 1) ℓ.Ω α₀ α₁ ℓ.support ((ℓ.partsFamily G j ρ Sb k b Dat val).support X)) (ℓ.rotationLayers (j + 1) (ℓ.succ_le_k j)) ρ (ℓ.boundaryGeometry (j + 1) (ℓ.succ_le_k j)) Sb
        (fun X => ℓ.anchorRotations N (j + 1) ((C.pi (j + 1) (ℓ.succ_le_k j)).unionSites (enlargeIter 0 X)) b) B₀ κ ∧
      (∀ X ∈ ℓ.boundaryDomains j, ∀ F p, ∀ s ∈ (ℓ.partsFamily G j ρ Sb k b Dat val).domain X F p,
        s.2.1 ∈ ℓ.anchorRotations N (j + 1) ((C.pi (j + 1) (ℓ.succ_le_k j)).unionSites (enlargeIter 0 X)) b) ∧
      (ℓ.partsFamily G j ρ Sb k b Dat val).HasOpenDomains G (ℓ.boundaryDomains j) (ℓ.rotationLayers (j + 1) (ℓ.succ_le_k j)) ρ (ℓ.boundaryGeometry (j + 1) (ℓ.succ_le_k j)) Sb
        (fun X => ℓ.anchorRotations N (j + 1) ((C.pi (j + 1) (ℓ.succ_le_k j)).unionSites (enlargeIter 0 X)) b)) ∧
      (∀ X ∈ ℓ.boundaryDomains j, ¬ (ℓ.partsFamily G j ρ Sb k b Dat val).PendingFree X → (ℓ.bdRelics j X).Nonempty) ∧
      (ℓ.partsFamily G j ρ Sb k b Dat val).ReadsOn (ℓ.boundaryDomains j) ℓ.support ∧
      (ℓ.partsFamily G j ρ Sb k b Dat val).ReadsRotatedFields G (ℓ.boundaryDomains j) (fun X => (ℓ.bdRelics j X).biUnion C.relicAnchors) ∧
      (ℓ.partsFamily G j ρ Sb k b Dat val).IsRealOnReal G ∧
      (∀ X ∈ ℓ.boundaryDomains j, ∀ F p, ∀ s ∈ (ℓ.partsFamily G j ρ Sb k b Dat val).domain X F p,
        BdArgs.normal ℓ.support (BoundaryFamily.readBonds (ℓ.boundaryGeometry (j + 1) (ℓ.succ_le_k j)) Sb 0 k X) s ∈ 𝒜 X (cutForms (j + 1) F) p) ∧
      (∀ X ∈ ℓ.boundaryDomains j, ∀ F p (s : BdArgs N C.size (j + 1) (ℓ.boundarySupport (j + 1) (ℓ.succ_le_k j) 0 k X)),
        s.2.1 ∈ ℓ.anchorRotations N (j + 1) ((C.pi (j + 1) (ℓ.succ_le_k j)).unionSites (enlargeIter 0 X)) b →
        IsRotation G (ℓ.rotationLayers (j + 1) (ℓ.succ_le_k j)) ρ (j + 1) (ℓ.boundarySupport (j + 1) (ℓ.succ_le_k j) 0 k X) s.2.1 →
        IsBoundaryField G ρ (j + 1) ((ℓ.boundaryGeometry (j + 1) (ℓ.succ_le_k j)).boundaryBondsIn Sb (ℓ.boundarySupport (j + 1) (ℓ.succ_le_k j) 0 k X)) s.2.2 →
        (∀ u : Site C.size → GLN, (∀ x, u x ∈ G.carrier) → u * s.2.1 ∈ ℓ.anchorRotations N (j + 1) ((C.pi (j + 1) (ℓ.succ_le_k j)).unionSites (enlargeIter 0 X)) b →
          (s.gauge u).normal ℓ.support (BoundaryFamily.readBonds (ℓ.boundaryGeometry (j + 1) (ℓ.succ_le_k j)) Sb 0 k X) ∈ 𝒜 X (cutForms (j + 1) F) p) →
        (∀ u : Site C.size → GLN, (∀ x, u x ∈ G.carrier) → u * s.2.1 ∈ ℓ.anchorRotations N (j + 1) ((C.pi (j + 1) (ℓ.succ_le_k j)).unionSites (enlargeIter 0 X)) b →
          (s.conj.gauge u).normal ℓ.support (BoundaryFamily.readBonds (ℓ.boundaryGeometry (j + 1) (ℓ.succ_le_k j)) Sb 0 k X) ∈ 𝒜 X (cutForms (j + 1) (conjForms F)) p) →
          s ∈ (ℓ.partsFamily G j ρ Sb k b Dat val).domain X F p) ∧
      ∀ X ∈ ℓ.boundaryDomains j, ∀ ω, t X ω ∈ (ℓ.partsFamily G j ρ Sb k b Dat val).domain X (F ω) (p ω) →
        (ℓ.partsFamily G j ρ Sb k b Dat val) X (t X ω).1 (F ω) (p ω) (t X ω).2.1 (t X ω).2.2 = ((z X ω).re : ℂ) := by
  have hrot : ∀ X ∈ (ℓ.boundaryDomains j : Set _), ∀ r r' : Site C.size → GLN, (∀ x ∈ ℓ.boundarySupport (j + 1) (ℓ.succ_le_k j) 0 k X, r x = r' x) →
      r ∈ ℓ.anchorRotations N (j + 1) ((C.pi (j + 1) (ℓ.succ_le_k j)).unionSites (enlargeIter 0 X)) b →
        r' ∈ ℓ.anchorRotations N (j + 1) ((C.pi (j + 1) (ℓ.succ_le_k j)).unionSites (enlargeIter 0 X)) b := fun X _ r r' h hr => anchorRotations_congr h hr
  obtain ⟨Dat, val, k1, k2, k3, k4, k5, k6, k7, k8, k9⟩ := exists_ofHasPart (𝒟 := (ℓ.boundaryDomains j : Set _)) (geo := ℓ.boundaryGeometry (j + 1) (ℓ.succ_le_k j)) (Ω := ℓ.rotationLayers (j + 1) (ℓ.succ_le_k j)) (ρ := ρ)
    (S := Sb) (w := 0) (k := k) (W := ℓ.support) (adm := fun X => ℓ.anchorRotations N (j + 1) ((C.pi (j + 1) (ℓ.succ_le_k j)).unionSites (enlargeIter 0 X)) b)
    (𝔘 := fun X => Sp.layerPairsIn (j + 1) ℓ.Ω α₀ α₁ ℓ.support (ℓ.boundarySupport (j + 1) (ℓ.succ_le_k j) 0 k X)) hG hGc hle (Or.inl rfl) hk hρ
    (fun X _ B hB => ℓ.subset_boundarySupport_of_mem_boundaryFieldReach hB) hrot
    (fun X _ => isClosed_anchorRotations) (fun X _ x hx => by
      obtain ⟨i, hi, hxi⟩ := mem_biUnion.1 hx
      exact ℓ.relicAnchors_subset_boundarySupport hi hxi)
    (fun X _ q q' h1 h2 h3 hq => by
      have hs : ℓ.boundarySupport (j + 1) (ℓ.succ_le_k j) 0 k X ∩ ℓ.support ⊆ ℓ.boundarySupport (j + 1) (ℓ.succ_le_k j) 0 k X := inter_subset_left
      have hq' : q.restrict hs ∈ Sp.layerPairs (j + 1) ℓ.Ω _ α₀ α₁ := hq
      change q'.restrict hs ∈ Sp.layerPairs (j + 1) ℓ.Ω _ α₀ α₁
      rw [hSp] at hq' ⊢
      exact PairOn.layerPairSpace_congr hq' (fun b => h1 ⟨b.1, bondsIn_mono hs b.2⟩ b.2) (fun b hb => h2 ⟨b.1, bondsIn_mono hs b.2⟩ b.2 hb) fun b => h3 _)
    h𝒜 h𝒜o h𝒜f h hb hF ht ht𝒜
  refine ⟨Dat, val, ⟨k1, fun X hX F p s hs => hs.1, k5⟩, fun X hX hf => ?_, k2, k3, k4, fun X _ => k9 X, k7, k8⟩
  · exact nonempty_iff_ne_empty.2 fun he => hf (k6 X hX he)

omit [NeZero N] in
/-- **The pairs of the domain lie in a set which the parts ask for**, if this set reads the pairs on the support of the label. With the sets of `RTermFamily.IsBounded.termPairSet`
this is the clause `boundary_collected`. -/
theorem mem_termPairSet_of_mem_domain {W Y : Finset (Site C.size)} {i : ℕ} {Rb : Fin i → Set (Fin 4 × Site C.size)} {𝒬 : Set (PairOn N Y)} (h𝒬 : TermPairSet G W 𝒬)
    {s : BdArgs N C.size i Y} (hs : (s.normal W Rb).1 ∈ 𝒬) : s.1 ∈ 𝒬 :=
  h𝒬.local_mem _ hs _ (fun b hb => (BdArgs.agree_normal (W := W) (Rb := Rb) s).U b hb) fun b hb hi => (BdArgs.agree_normal (W := W) (Rb := Rb) s).J b hb hi

end Label

end CoreLean.WilsonLoop

end
