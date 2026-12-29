module

public import CoreLean.WilsonLoop.ForMathlib.Algebra.Group.Subgroup.Average
public import Mathlib.Algebra.BigOperators.GroupWithZero.Action
public import Mathlib.Algebra.Group.Subgroup.Map

/-!
# The average over a finite subgroup along an isomorphism of groups

Let `R : α ≃+ β` carry a finite subgroup `S` onto `S'`, and let `φ : β → α` carry the translations
of `S'` to those of `S`: `φ(y - R s) = φ y - s`.  Then the average over `S'` of `f ∘ φ` is the
average over `S` of `f`, read at `φ y`.  Along a symmetry `x ↦ R x + t` of the torus, it carries
the average over the translations `T_p` which fix a plane wave to the average over those which fix
the transported plane wave (Supplement `S-sec:symbols`, "Cosets").

## Main statements

* `AddSubgroup.average_comp_of_map_sub`: `S'.average (f ∘ φ) y = S.average f (φ y)`.
* `AddSubgroup.average_smul`: the average is homogeneous.
-/

@[expose] public section

noncomputable section

namespace AddSubgroup

variable {α β M : Type*} {k : Type*} [AddGroup α] [AddGroup β] [DivisionRing k] [AddCommGroup M]
  [Module k M] {S : AddSubgroup α} [Fintype S]

/-- **The average over a finite subgroup along an isomorphism of groups**: if `R : α ≃+ β` carries
`S` onto `S'` and `φ : β → α` carries the translations by `R s` to those by `s`
(`φ(y - R s) = φ y - s` for `s ∈ S`), then `S'.average (f ∘ φ) y = S.average f (φ y)`.  The image
is given as a subgroup `S'` equal to `R(S)`, so that it may be one which is equal without being so
by definition. -/
theorem average_comp_of_map_sub (R : α ≃+ β) {S' : AddSubgroup β} [Fintype S']
    (hS : S.map (R : α →+ β) = S') {φ : β → α} (hφ : ∀ y, ∀ s ∈ S, φ (y - R s) = φ y - s)
    (f : α → M) (y : β) :
    S'.average k (f ∘ φ) y = S.average k f (φ y) := by
  subst hS
  rw [average_apply, average_apply, Nat.card_congr (R.addSubgroupMap S).toEquiv.symm]
  congr 1
  refine Fintype.sum_equiv (R.addSubgroupMap S).toEquiv.symm _ _ fun s ↦ ?_
  obtain ⟨s, rfl⟩ := (R.addSubgroupMap S).surjective s
  simp only [Function.comp_apply, AddEquiv.toEquiv_eq_coe, AddEquiv.coe_toEquiv_symm,
    AddEquiv.symm_apply_apply, ← hφ y s s.2]
  rfl

/-- **The average is homogeneous**: `S.average (c • f) = c • S.average f`, for scalars `c` which
commute with those of `k`. -/
theorem average_smul {R : Type*} [Monoid R] [DistribMulAction R M] [SMulCommClass R k M]
    (c : R) (f : α → M) :
    S.average k (c • f) = c • S.average k f := by
  funext x
  rw [Pi.smul_apply, average_apply, average_apply, smul_comm c]
  simp only [Pi.smul_apply, Finset.smul_sum]

end AddSubgroup
