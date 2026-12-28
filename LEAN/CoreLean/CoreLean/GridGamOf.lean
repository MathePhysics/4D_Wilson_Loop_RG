module

public import CoreLean.BlockInverseGamOf
public import Mathlib.Tactic.Monotonicity.Lemmas
public import CoreLean.LocalUnitsUnits
public import Mathlib.Analysis.CStarAlgebra.Unitary.Connected
public import Mathlib.MeasureTheory.Integral.TorusIntegral
public import Mathlib.MeasureTheory.Measure.Complex
public import Mathlib.MeasureTheory.VectorMeasure.WithDensity
public import Mathlib.Topology.Algebra.Star.Unitary

@[expose] public section

/-! # The local inverses `gamOf` under linear maps of the data

`gamOf A F = (F + 1 − 1_A)^{-1} − (1 − 1_A)` is the inverse on the data on a set `A` of bonds of an operator `F`
compressed to `A`, and `−(1 − 1_A)` when `F + 1 − 1_A` is not invertible. A linear map `J` of the data which carries
the restriction to `A` to the restriction to `A'`, maps the data on `A` bijectively onto the data on `A'`, and
intertwines `F` and `F'`, intertwines `gamOf A F` and `gamOf A' F'`: the two operators `F + 1 − 1_A` and
`F' + 1 − 1_{A'}` are invertible together, an injective operator of a finite-dimensional space being invertible
(`clm_isUnit_of_injective`), and the inverses are intertwined (`gamOf_transport`).
* `clm_isUnit_of_injective`, `gamOf_transport`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies SequenceIndex

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- An injective endomorphism of a finite-dimensional normed space is a unit of the continuous linear maps. -/
lemma clm_isUnit_of_injective {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (A : E →L[ℂ] E) (h : Function.Injective A) : IsUnit A := by
  let e : E ≃L[ℂ] E := LinearEquiv.toContinuousLinearEquiv (LinearEquiv.ofInjectiveEndo A.toLinearMap h)
  exact ⟨(ContinuousLinearEquiv.unitsEquiv ℂ E).symm e, ContinuousLinearMap.ext fun x => rfl⟩

variable {S S' : SeqDom}

/-- **`gamOf` under a linear map of the data** which carries the restriction to `A` to that to `A'`, maps the data on
`A` bijectively onto those on `A'`, and intertwines the compressed operators `F` and `F'`. -/
theorem gamOf_transport (J : (LBond S → Mat) →ₗ[ℂ] (LBond S' → Mat)) (A : Set (LBond S)) (A' : Set (LBond S'))
    (F : (LBond S → Mat) →L[ℂ] (LBond S → Mat)) (F' : (LBond S' → Mat) →L[ℂ] (LBond S' → Mat))
    (hJR : ∀ v, J (restrBonds A v) = restrBonds A' (J v))
    (hF : ∀ v, restrBonds A (F (restrBonds A v)) = F v)
    (hF' : ∀ w, restrBonds A' (F' (restrBonds A' w)) = F' w)
    (hJF : ∀ v, F' (J v) = J (F v))
    (hsurj : ∀ w, restrBonds A' w = w → ∃ u, restrBonds A u = u ∧ J u = w)
    (hinj : ∀ u, restrBonds A u = u → J u = 0 → u = 0) (v : LBond S → Mat) :
    gamOf A' F' (J v) = J (gamOf A F v) := by
  have hRi : ∀ u, restrBonds (N := N) A (restrBonds A u) = restrBonds A u := fun u =>
    congrArg (fun T => T u) (restr_idem (N := N) A)
  have hRi' : ∀ u, restrBonds (N := N) A' (restrBonds A' u) = restrBonds A' u := fun u =>
    congrArg (fun T => T u) (restr_idem (N := N) A')
  -- the operators `F + 1 − 1_A` and their parts on `A` and off `A`
  have hB : ∀ u, (F' + compRestr (N := N) A') (J u) = J ((F + compRestr (N := N) A) u) := fun u => by
    simp only [ContinuousLinearMap.add_apply, compRestr, ContinuousLinearMap.sub_apply, ContinuousLinearMap.id_apply,
      map_add, map_sub, hJF, hJR]
  have hFA : ∀ u, restrBonds A (F u) = F u := fun u => by rw [← hF u, hRi]
  have hFA' : ∀ w, restrBonds A' (F' w) = F' w := fun w => by rw [← hF' w, hRi']
  have hsplit : ∀ u, (F + compRestr (N := N) A) u = 0 → F u = 0 ∧ restrBonds A u = u := fun u h => by
    have h1 := congrArg (restrBonds (N := N) A) h
    simp only [ContinuousLinearMap.add_apply, compRestr, ContinuousLinearMap.sub_apply, ContinuousLinearMap.id_apply,
      map_add, map_sub, hFA, hRi, sub_self, add_zero, map_zero] at h1
    refine ⟨h1, ?_⟩
    have h2 : F u + (u - restrBonds A u) = 0 := h
    rw [h1, zero_add, sub_eq_zero] at h2
    exact h2.symm
  have hsplit' : ∀ w, (F' + compRestr (N := N) A') w = 0 → F' w = 0 ∧ restrBonds A' w = w := fun w h => by
    have h1 := congrArg (restrBonds (N := N) A') h
    simp only [ContinuousLinearMap.add_apply, compRestr, ContinuousLinearMap.sub_apply, ContinuousLinearMap.id_apply,
      map_add, map_sub, hFA', hRi', sub_self, add_zero, map_zero] at h1
    refine ⟨h1, ?_⟩
    have h2 : F' w + (w - restrBonds A' w) = 0 := h
    rw [h1, zero_add, sub_eq_zero] at h2
    exact h2.symm
  -- invertible together
  have hinjB' : IsUnit (F + compRestr (N := N) A) → Function.Injective (F' + compRestr (N := N) A') := fun hu => by
    refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
    obtain ⟨hFw, hw'⟩ := hsplit' w hw
    obtain ⟨u, hu', rfl⟩ := hsurj w hw'
    have hFu : F u = 0 := hinj (F u) (hFA u) (by rw [← hJF, hFw])
    have hBu : (F + compRestr (N := N) A) u = 0 := by
      simp only [ContinuousLinearMap.add_apply, compRestr, ContinuousLinearMap.sub_apply,
        ContinuousLinearMap.id_apply, hFu, hu', sub_self, add_zero]
    have h0 : u = 0 := by
      obtain ⟨w, hw⟩ := hu
      have hinv : (↑w⁻¹ : (LBond S → Mat) →L[ℂ] (LBond S → Mat)) ((F + compRestr (N := N) A) u) = u := by
        rw [← hw]
        exact congrArg (fun T : (LBond S → Mat) →L[ℂ] (LBond S → Mat) => T u) (Units.inv_mul w)
      rw [← hinv, hBu, map_zero]
    rw [h0, map_zero]
  have hinjB : IsUnit (F' + compRestr (N := N) A') → Function.Injective (F + compRestr (N := N) A) := fun hu => by
    refine (injective_iff_map_eq_zero _).2 fun u hu0 => ?_
    obtain ⟨-, hu'⟩ := hsplit u hu0
    have hJ : (F' + compRestr (N := N) A') (J u) = 0 := by rw [hB, hu0, map_zero]
    have hJu : J u = 0 := by
      obtain ⟨w, hw⟩ := hu
      have hinv : (↑w⁻¹ : (LBond S' → Mat) →L[ℂ] (LBond S' → Mat)) ((F' + compRestr (N := N) A') (J u)) = J u := by
        rw [← hw]
        exact congrArg (fun T : (LBond S' → Mat) →L[ℂ] (LBond S' → Mat) => T (J u)) (Units.inv_mul w)
      rw [← hinv, hJ, map_zero]
    exact hinj u hu' hJu
  by_cases hu : IsUnit (F + compRestr (N := N) A)
  · have hu' : IsUnit (F' + compRestr (N := N) A') := clm_isUnit_of_injective _ (hinjB' hu)
    have hI : Ring.inverse (F' + compRestr (N := N) A') (J v) = J (Ring.inverse (F + compRestr (N := N) A) v) := by
      refine hinjB' hu ?_
      have e1 : (F' + compRestr (N := N) A') (Ring.inverse (F' + compRestr (N := N) A') (J v)) = J v :=
        congrArg (fun T : (LBond S' → Mat) →L[ℂ] (LBond S' → Mat) => T (J v)) (Ring.mul_inverse_cancel _ hu')
      have e2 : (F + compRestr (N := N) A) (Ring.inverse (F + compRestr (N := N) A) v) = v :=
        congrArg (fun T : (LBond S → Mat) →L[ℂ] (LBond S → Mat) => T v) (Ring.mul_inverse_cancel _ hu)
      rw [e1, hB, e2]
    have hC : compRestr (N := N) A' (J v) = J (compRestr (N := N) A v) := by
      show J v - restrBonds A' (J v) = J (v - restrBonds A v)
      rw [map_sub, hJR]
    show Ring.inverse (F' + compRestr (N := N) A') (J v) - compRestr (N := N) A' (J v) =
      J (Ring.inverse (F + compRestr (N := N) A) v - compRestr (N := N) A v)
    rw [hI, hC, map_sub]
  · have hu' : ¬ IsUnit (F' + compRestr (N := N) A') := fun h => hu (clm_isUnit_of_injective _ (hinjB h))
    have hC : compRestr (N := N) A' (J v) = J (compRestr (N := N) A v) := by
      show J v - restrBonds A' (J v) = J (v - restrBonds A v)
      rw [map_sub, hJR]
    show Ring.inverse (F' + compRestr (N := N) A') (J v) - compRestr (N := N) A' (J v) =
      J (Ring.inverse (F + compRestr (N := N) A) v - compRestr (N := N) A v)
    rw [Ring.inverse_non_unit _ hu, Ring.inverse_non_unit _ hu', ContinuousLinearMap.zero_apply,
      ContinuousLinearMap.zero_apply, zero_sub, zero_sub, map_neg, hC]

end GridMaps
end CoreLean
