module

public import Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic.Abel

/-!
# Defects of data operators under a change of space

## Main statements

* `LinearMap.proj_comp_sq_sub_eq_defect_of_comp` is the expansion before the data maps, for a
  lift which is a right inverse on the range of the coarse operator.
* `LinearMap.comp_sq_sub_eq_defect` expands the difference of two compressed squares.
* `LinearMap.fst_comp_inl_sub_eq` compares the first diagonal block of a left inverse
  with a right inverse on the first summand.

## Implementation notes

The maps called transposes in the Supplement can be arbitrary maps in the opposite direction.
In the first identity the projection `P` includes the cutoff to the coarse space.

## References

* Supplement, `prop:data-operators`(ii), `eq:delta-k-core`, `eq:data-identity-core`.
-/

public section

namespace LinearMap

variable {R A B D : Type*} [Semiring R] [AddCommGroup A] [Module R A]
  [AddCommGroup B] [Module R B]

/-- Supplement `eq:delta-k-core` before composition with the data maps. The lift `L` is a
right inverse of `P` on the range of `GA`, as for a cut lift and a Dirichlet propagator. -/
theorem proj_comp_sq_sub_eq_defect_of_comp
    {P E : B →ₗ[R] A} {L Et : A →ₗ[R] B} {GA : Module.End R A} {GB : Module.End R B}
    (hL : P ∘ₗ L ∘ₗ GA = GA) (hE : E = P ∘ₗ GB - GA ∘ₗ P) (hEt : Et = GB ∘ₗ L - L ∘ₗ GA) :
    (P ∘ₗ GB) ∘ₗ (GB ∘ₗ L) - GA ∘ₗ GA =
      E ∘ₗ L ∘ₗ GA + GA ∘ₗ P ∘ₗ Et + E ∘ₗ Et := by
  ext x
  have h : ∀ a, P (L (GA a)) = GA a := LinearMap.congr_fun hL
  simp only [hE, hEt, LinearMap.sub_apply, LinearMap.add_apply, comp_apply, map_sub, h]
  abel

/-- Supplement `eq:delta-k-core` before composition with the data maps.
The lift `L` is a right inverse of `P`. -/
theorem proj_comp_sq_sub_eq_defect
    {P E : B →ₗ[R] A} {L Et : A →ₗ[R] B} {GA : Module.End R A} {GB : Module.End R B}
    (hL : P ∘ₗ L = id) (hE : E = P ∘ₗ GB - GA ∘ₗ P) (hEt : Et = GB ∘ₗ L - L ∘ₗ GA) :
    (P ∘ₗ GB) ∘ₗ (GB ∘ₗ L) - GA ∘ₗ GA =
      E ∘ₗ L ∘ₗ GA + GA ∘ₗ P ∘ₗ Et + E ∘ₗ Et :=
  proj_comp_sq_sub_eq_defect_of_comp (by rw [← comp_assoc, hL, id_comp]) hE hEt

/-- Supplement `eq:delta-k-core`. The lift `L` is a right inverse of `P`.
The two defects are the errors in intertwining `GA` and `GB` by `P` and by `L`. -/
theorem comp_sq_sub_eq_defect [AddCommGroup D] [Module R D] (Q : A →ₗ[R] D) (Qt : D →ₗ[R] A)
    {P E : B →ₗ[R] A} {L Et : A →ₗ[R] B} {GA : Module.End R A} {GB : Module.End R B}
    (hL : P ∘ₗ L = id) (hE : E = P ∘ₗ GB - GA ∘ₗ P) (hEt : Et = GB ∘ₗ L - L ∘ₗ GA) :
    Q ∘ₗ (P ∘ₗ GB) ∘ₗ (GB ∘ₗ L) ∘ₗ Qt - Q ∘ₗ GA ∘ₗ GA ∘ₗ Qt =
      Q ∘ₗ (E ∘ₗ L ∘ₗ GA + GA ∘ₗ P ∘ₗ Et + E ∘ₗ Et) ∘ₗ Qt := by
  rw [← proj_comp_sq_sub_eq_defect hL hE hEt, sub_comp, comp_sub]
  rfl

/-- Supplement `eq:data-identity-core`. The off-diagonal correction in the resolvent
identity comes from the second summand in the first row of `CB KB = 1`. -/
theorem fst_comp_inl_sub_eq {KB CB : Module.End R (A × B)} {KA CA Δ : Module.End R A}
    (hB : CB ∘ₗ KB = id) (hA : KA ∘ₗ CA = id) (hΔ : fst R A B ∘ₗ KB ∘ₗ inl R A B = KA + Δ) :
    fst R A B ∘ₗ CB ∘ₗ inl R A B - CA =
      -(fst R A B ∘ₗ CB ∘ₗ inl R A B ∘ₗ Δ ∘ₗ CA) -
        (fst R A B ∘ₗ CB ∘ₗ inr R A B ∘ₗ snd R A B ∘ₗ KB ∘ₗ inl R A B ∘ₗ CA) := by
  ext x
  have ha : ∀ a, KA (CA a) = a := LinearMap.congr_fun hA
  have hb : ∀ b, CB (KB b) = b := LinearMap.congr_fun hB
  have hk : ∀ a, (KB (inl R A B a)).1 = KA a + Δ a := LinearMap.congr_fun hΔ
  have row := LinearMap.congr_fun (coprod_comp_inl_inr (fst R A B ∘ₗ CB)) (KB (inl R A B (CA x)))
  simp only [coprod_apply, comp_apply, hk, ha, map_add, hb, fst_apply] at row
  simp only [LinearMap.sub_apply, LinearMap.neg_apply, comp_apply, fst_apply, snd_apply]
  change _ = CA x at row
  conv_lhs => rw [← row]
  abel

end LinearMap
