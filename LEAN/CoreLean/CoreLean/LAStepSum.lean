module

public import CoreLean.DomainPair1
public import CoreLean.BGT1
public import CoreLean.DomainPair8
public import CoreLean.LAA2Holo
public import CoreLean.LAA2StepIII
public import CoreLean.LABoxPairMem
public import CoreLean.LAChartTransport
public import CoreLean.LAConn4
public import CoreLean.LAConsTermLocal
public import CoreLean.LACubeTQTransport
public import CoreLean.LADivRestrict
public import CoreLean.LAFamilyLin
public import CoreLean.LAIIFC16
public import CoreLean.LAIII1
public import CoreLean.LAIII2
public import CoreLean.LAIII20
public import CoreLean.LAIII28
public import CoreLean.LAIII3
public import CoreLean.LAOneCentre
public import CoreLean.LAPairHolo
public import CoreLean.LASpaceLayer
public import CoreLean.LAStepTerms
public import CoreLean.LAVIa
public import CoreLean.LAVIc
public import CoreLean.LAVpairSplit
public import CoreLean.LAIII39
public import CoreLean.LAConsts
public import CoreLean.PairTerms5

@[expose] public section

/-! # The sum over the domains `Y ∈ 𝐃_n` which meet `Λ`

`prop:localised-action`(i) sums the potentials over the domains `Y ∈ 𝐃_n` which meet `Λ`. The proof gives the sum over
all unions of cubes of `π_n`, indexed by the finite sets of their centres. The potentials vanish at the sets which are
not wall-connected and at the unions which do not meet `Λ`, and `C ↦ cubesOf C` is a bijection onto the rest
(`sum_powerset_eq_domains`).
* `cellsOf` : the centres of the cubes of `π_n` in a set `Y`. -/

open Set
open scoped Classical

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex WalkFamilies RetainedSmallField

/-- **The centres of the cubes of `π_n` which are contained in `Y`.** -/
def cellsOf (S : SeqDom) (n : ℕ) (hmn : S.mM + n ≤ S.mT + S.k) (Y : Set (Tor (ellT S.L S.mT))) :
    Finset (Tor (ellT S.L S.mT)) :=
  (lat_piSide_finite (S := S) hmn).toFinset.filter fun c => cell (piSide (S := S) S.mM n) c ⊆ Y

variable {S : SeqDom} {n : ℕ} (hmn : S.mM + n ≤ S.mT + S.k)

theorem coe_cellsOf (Y : Set (Tor (ellT S.L S.mT))) :
    ((cellsOf S n hmn Y : Finset _) : Set (Tor (ellT S.L S.mT))) = gridCentres S (gridSide S (S.L ^ S.mM) n) Y := by
  rw [GridMaps.gridSide_eq_piSide]
  ext c
  simp only [cellsOf, Finset.coe_filter, Set.Finite.mem_toFinset, gridCentres, Set.mem_ofPred_eq]

theorem cellsOf_mem_powerset (Y : Set (Tor (ellT S.L S.mT))) :
    cellsOf S n hmn Y ∈ (lat_piSide_finite (S := S) hmn).toFinset.powerset :=
  Finset.mem_powerset.2 (Finset.filter_subset _ _)

/-- `Y` is the union of the cubes about `cellsOf Y`. -/
theorem cubesOf_cellsOf {Y : Set (Tor (ellT S.L S.mT))} (hY : IsCubeUnion S (gridSide S (S.L ^ S.mM) n) Y) :
    (⋃ c ∈ (cellsOf S n hmn Y : Set (Tor (ellT S.L S.mT))), cell (piSide (S := S) S.mM n) c) = Y := by
  rw [coe_cellsOf]
  have h := cubesOf_gridCentres S hY
  rw [GridMaps.gridSide_eq_piSide] at h ⊢
  exact h

/-- `cellsOf` recovers a finite set of centres from its union. -/
theorem cellsOf_cubesOf {C : Finset (Tor (ellT S.L S.mT))} (hC : C ∈ (lat_piSide_finite (S := S) hmn).toFinset.powerset) :
    cellsOf S n hmn (⋃ c ∈ (C : Set (Tor (ellT S.L S.mT))), cell (piSide (S := S) S.mM n) c) = C := by
  apply Finset.coe_injective
  rw [coe_cellsOf]
  have h := GridMaps.gridCentres_cubesOf (S := S) hmn (W := C) fun c hc =>
    (lat_piSide_finite (S := S) hmn).mem_toFinset.1 (Finset.mem_powerset.1 hC hc)
  rw [GridMaps.gridSide_eq_piSide]
  exact h

/-- **The sum over all unions of cubes is the sum over the domains `Y ∈ 𝐃_n` which meet `Λ`** (see the module
documentation). -/
theorem sum_powerset_eq_domains (V : Finset (Tor (ellT S.L S.mT)) → ℂ) (Λ : Set (Tor (ellT S.L S.mT)))
    (hW : ∀ C ∈ (lat_piSide_finite (S := S) hmn).toFinset.powerset,
      ¬ WConn (piSide (S := S) S.mM n) (C : Set (Tor (ellT S.L S.mT))) → V C = 0)
    (hΛ : ∀ C ∈ (lat_piSide_finite (S := S) hmn).toFinset.powerset,
      (⋃ c ∈ (C : Set (Tor (ellT S.L S.mT))), cell (piSide (S := S) S.mM n) c) ∩ Λ = ∅ → V C = 0) :
    ∑ C ∈ (lat_piSide_finite (S := S) hmn).toFinset.powerset, V C =
      ∑ᶠ (Y : Set (Tor (ellT S.L S.mT))) (_ : IsLocDomain S n Y ∧ (Y ∩ Λ).Nonempty), V (cellsOf S n hmn Y) := by
  let u : Finset (Tor (ellT S.L S.mT)) → Set (Tor (ellT S.L S.mT)) := fun C =>
    ⋃ c ∈ (C : Set (Tor (ellT S.L S.mT))), cell (piSide (S := S) S.mM n) c
  let D : Set (Set (Tor (ellT S.L S.mT))) := {Y | IsLocDomain S n Y ∧ (Y ∩ Λ).Nonempty}
  let P := (lat_piSide_finite (S := S) hmn).toFinset.powerset
  have h1 : ∑ C ∈ P, V C = ∑ C ∈ P.filter (fun C => u C ∈ D), V C := by
    refine (Finset.sum_filter_of_ne fun C hC hne => ?_).symm
    have hw : WConn (piSide (S := S) S.mM n) (C : Set (Tor (ellT S.L S.mT))) := by
      by_contra h; exact hne (hW C hC h)
    refine ⟨⟨(C : Set (Tor (ellT S.L S.mT))), fun c hc => ?_, ?_, fun c hc c' hc' => ?_⟩, ?_⟩
    · rw [GridMaps.gridSide_eq_piSide]
      exact (lat_piSide_finite (S := S) hmn).mem_toFinset.1 (Finset.mem_powerset.1 hC hc)
    · rw [GridMaps.gridSide_eq_piSide]; rfl
    · rw [GridMaps.gridSide_eq_piSide]
      have hr := hw c hc c' hc'
      induction hr with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hab ih => exact (ih hab.1).tail ⟨hab.1, hab.2.1, hab.2.2⟩
    · by_contra h
      exact hne (hΛ C hC (Set.not_nonempty_iff_eq_empty.1 h))
  have h2 : D = u '' ((P.filter (fun C => u C ∈ D) : Finset _) : Set (Finset (Tor (ellT S.L S.mT)))) := by
    ext Y
    constructor
    · intro hY
      have e := cubesOf_cellsOf hmn hY.1.isCubeUnion
      refine ⟨cellsOf S n hmn Y, ?_, e⟩
      rw [Finset.mem_coe, Finset.mem_filter]
      refine ⟨cellsOf_mem_powerset hmn Y, ?_⟩
      change u (cellsOf S n hmn Y) ∈ D
      rw [show u (cellsOf S n hmn Y) = Y from e]
      exact hY
    · rintro ⟨C, hC, rfl⟩
      exact (Finset.mem_filter.1 (Finset.mem_coe.1 hC)).2
  have hinj : Set.InjOn u ((P.filter (fun C => u C ∈ D) : Finset _) : Set (Finset (Tor (ellT S.L S.mT)))) := by
    intro C hC C' hC' he
    have e1 := cellsOf_cubesOf hmn (Finset.mem_filter.1 (Finset.mem_coe.1 hC)).1
    have e2 := cellsOf_cubesOf hmn (Finset.mem_filter.1 (Finset.mem_coe.1 hC')).1
    rw [← e1, ← e2]
    exact congrArg (cellsOf S n hmn) he
  change ∑ C ∈ P, V C = ∑ᶠ Y ∈ D, V (cellsOf S n hmn Y)
  have h3 : ∑ᶠ Y ∈ D, V (cellsOf S n hmn Y) = ∑ C ∈ P.filter (fun C => u C ∈ D), V (cellsOf S n hmn (u C)) := by
    rw [← finsum_mem_coe_finset, ← finsum_mem_image (f := fun Y => V (cellsOf S n hmn Y)) hinj]
    exact finsum_mem_congr h2 fun _ _ => rfl
  rw [h1, h3]
  exact Finset.sum_congr rfl fun C hC => congrArg V (cellsOf_cubesOf hmn (Finset.mem_filter.1 hC).1).symm

end RetainedUnit
end CoreLean
