module

public import CoreLean.WilsonLoop.Core.LabelTerms
public import CoreLean.WilsonLoop.Core.OldRegionAction
public import CoreLean.WilsonLoop.Core.WilsonBodyOuter

/-!
# The exponent before and after an operation, split over the bodies

Core (`BALABAN_CORE.tex`), `prop:r-local-terms`(i): the exponent of a term before the operation minus that of the new term is a sum over the bodies of the treated components and a sum over the terms which count in no body, for any two configurations at which the two are read.
The parts in the bodies are those of the lumped terms (`def:left-behind`, (K1)–(K4)); the rest is expanded in the pieces of `def:term-pieces`.

* `Label.AreSmallOld.disjoint_bodies`: the bodies of the components are disjoint.
* `TermAction.outsideValue`: the terms of the two exponents which count in no body, with the actions outside the inner parts.
* `TermAction.eval_sub_eval_eq`: the splitting.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Cubes CubeGrid Label

variable {N : ℕ} {C : CubeSystem} {n : ℕ}

namespace Label

variable {ℓ : Label C n} {P : OperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {X X' : Finset (C.pi n ℓ.ord_le).Idx}

/-- **The bodies of different components are disjoint** (Core, `def:treated-components`(v), `def:wilson-part`): `X^{∼(2c+2)}` meets no other component, and `2c + 2 ≥ 4`. -/
theorem AreSmallOld.disjoint_bodies (h𝒳 : ℓ.AreSmallOld P 𝒳) (hX : X ∈ 𝒳) (hX' : X' ∈ 𝒳) (hne : X ≠ X') : Disjoint (ℓ.bodyDomain X 0) (ℓ.bodyDomain X' 0) := by
  have hw := P.three_le_width
  have h := (h𝒳 X hX).free X' (h𝒳 X' hX').mem_largeComponents hne.symm
  have h4 : Disjoint (enlargeIter 2 (cover (C.pi n ℓ.ord_le) (C.r n ℓ.ord_le) X)) (enlargeIter 2 (cover (C.pi n ℓ.ord_le) (C.r n ℓ.ord_le) X')) :=
    h.mono (enlargeIter_mono_left (show 2 ≤ 2 * P.width + 2 by omega) _) (enlargeIter_mono_left (show 2 ≤ P.width by omega) _)
  rw [bodyDomain_zero, bodyDomain_zero, componentNbhd, componentNbhd, ← (h𝒳 X hX).unionSites_cover, ← (h𝒳 X' hX').unionSites_cover, CubeGrid.enlargeSites_unionSites, CubeGrid.enlargeSites_unionSites]
  exact disjoint_left.2 fun x hx hx' ↦ disjoint_left.1 h4 (CubeGrid.mem_unionSites.1 hx) (CubeGrid.mem_unionSites.1 hx')

end Label

/-- A weighted action split over disjoint sets and the rest. -/
theorem weightedAction_eq_sum_indicator_add {m : ℕ} [NeZero m] {κ : Type*} (𝒳 : Finset κ) (I : κ → Finset (Site m)) (hI : ∀ X ∈ 𝒳, ∀ X' ∈ 𝒳, X ≠ X' → Disjoint (I X) (I X')) (w : Site m → ℝ) (U : Config N m) :
    weightedAction w U = ∑ X ∈ 𝒳, weightedAction ((I X : Set (Site m)).indicator w) U + weightedAction (({x | ∀ X ∈ 𝒳, x ∉ I X} : Set (Site m)).indicator w) U := by
  classical
  have h : w = ∑ o ∈ insertNone 𝒳, o.elim (({x | ∀ X ∈ 𝒳, x ∉ I X} : Set (Site m)).indicator w) fun X ↦ (I X : Set (Site m)).indicator w := by
    funext x
    rw [sum_insertNone, Pi.add_apply, Finset.sum_apply]
    simp only [Option.elim_none, Option.elim_some]
    by_cases hx : ∃ X ∈ 𝒳, x ∈ I X
    · obtain ⟨X, hX, hxX⟩ := hx
      rw [sum_eq_single_of_mem X hX fun X' hX' hne ↦ Set.indicator_of_notMem (fun h' ↦ disjoint_left.1 (hI X' hX' X hX hne) h' hxX) _]
      rw [Set.indicator_of_mem (mem_coe.2 hxX), Set.indicator_of_notMem (show x ∉ {x | ∀ X ∈ 𝒳, x ∉ I X} from fun h' ↦ h' X hX hxX), zero_add]
    · push Not at hx
      rw [sum_eq_zero fun X hX ↦ Set.indicator_of_notMem (fun h' ↦ hx X hX (mem_coe.1 h')) _]
      rw [Set.indicator_of_mem (show x ∈ {x | ∀ X ∈ 𝒳, x ∉ I X} from hx), add_zero]
  conv_lhs => rw [h]
  rw [weightedAction_sum, sum_insertNone, add_comm]
  rfl

namespace TermAction

variable {P P' : Type*} (T : TermAction N C P) (T' : TermAction N C P') (D : DensityCouplings N C) (ℓ ℓ' : Label C n) {G : GaugeGroup N} (a : ℂ) (hG : G.LieInput) (𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx))
  (U₀ U : Config N C.size) (F F' : ScaleForms N C.size) (p : P) (p' : P') (h h' : ScaleForms N C.size)

/-- **The terms which count in no body** (Core, `def:left-behind`, `prop:r-local-terms`(i)): the old terms at the old background `U₀` minus the new terms at the new background `U`, over the terms whose sets lie in no body of a treated component, and the difference of the actions outside
the inner parts `X^{∼1}`. -/
def outsideValue : ℂ :=
  -weightedAction (({x | ∀ X ∈ 𝒳, x ∉ ℓ.componentNbhd X 1} : Set (Site C.size)).indicator (invCouplingSq D.coupling T.cutoff n)) U₀ +
      weightedAction (({x | ∀ X ∈ 𝒳, x ∉ ℓ.componentNbhd X 1} : Set (Site C.size)).indicator (invCouplingSq D.coupling T'.cutoff n)) U +
    (∑ ι ∈ T.termIdx ℓ with ∀ X ∈ 𝒳, ¬T.termSet ι ⊆ ℓ.bodyDomain X 0, T.termValue D a hG U₀ F p h ι -
      ∑ ι ∈ T'.termIdx ℓ' with ∀ X ∈ 𝒳, ¬T'.termSet ι ⊆ ℓ.bodyDomain X 0, T'.termValue D a hG U F' p' h' ι)

/-- **The exponent before the operation minus that of the new term** (Core, `prop:r-local-terms`(i)): the sum over the treated components `X` of the differences of the terms which count in the body `𝖻_X` and of the actions of the inner part `X^{∼1}`, the terms which count in no body, and the
difference of the numbers. -/
theorem eval_sub_eval_eq {Q : OperationParams} (h𝒳 : ℓ.AreSmallOld Q 𝒳) :
    T.eval D ℓ a hG U₀ F p h - T'.eval D ℓ' a hG U F' p' h' =
      ∑ X ∈ 𝒳, (-weightedAction ((ℓ.componentNbhd X 1 : Set (Site C.size)).indicator (invCouplingSq D.coupling T.cutoff n)) U₀ + weightedAction ((ℓ.componentNbhd X 1 : Set (Site C.size)).indicator (invCouplingSq D.coupling T'.cutoff n)) U +
        ((T.regularPartIn D ℓ a hG (ℓ.bodyDomain X 0) U₀ + T.rPartIn ℓ a hG (ℓ.bodyDomain X 0) U₀ + T.boundaryPartIn ℓ a hG (ℓ.bodyDomain X 0) U₀ F p h) -
          (T'.regularPartIn D ℓ' a hG (ℓ.bodyDomain X 0) U + T'.rPartIn ℓ' a hG (ℓ.bodyDomain X 0) U + T'.boundaryPartIn ℓ' a hG (ℓ.bodyDomain X 0) U F' p' h'))) +
        T.outsideValue T' D ℓ ℓ' a hG 𝒳 U₀ U F F' p p' h h' - (T.const - T'.const) := by
  have hbody : ∀ X ∈ 𝒳, ∀ X' ∈ 𝒳, X ≠ X' → Disjoint (ℓ.bodyDomain X 0) (ℓ.bodyDomain X' 0) := fun X hX X' hX' hne ↦ h𝒳.disjoint_bodies hX hX' hne
  have hsub : ∀ X, ℓ.componentNbhd X 1 ⊆ ℓ.bodyDomain X 0 := fun X ↦ (CubeGrid.enlargeSites_mono_left _ one_le_two _).trans componentNbhd_two_subset_bodyDomain
  have hinner : ∀ X ∈ 𝒳, ∀ X' ∈ 𝒳, X ≠ X' → Disjoint (ℓ.componentNbhd X 1) (ℓ.componentNbhd X' 1) := fun X hX X' hX' hne ↦ (hbody X hX X' hX' hne).mono (hsub X) (hsub X')
  rw [eval_eq_sum_termValue, eval_eq_sum_termValue, T.sum_termValue_eq_sum_partIn_add D ℓ a hG 𝒳 (ℓ.bodyDomain · 0) hbody, T'.sum_termValue_eq_sum_partIn_add D ℓ' a hG 𝒳 (ℓ.bodyDomain · 0) hbody,
    weightedAction_eq_sum_indicator_add 𝒳 (ℓ.componentNbhd · 1) hinner (invCouplingSq D.coupling T.cutoff n), weightedAction_eq_sum_indicator_add 𝒳 (ℓ.componentNbhd · 1) hinner (invCouplingSq D.coupling T'.cutoff n), outsideValue]
  simp only [sum_add_distrib, sum_sub_distrib, sum_neg_distrib]
  ring_nf

end TermAction

end CoreLean.WilsonLoop

end
