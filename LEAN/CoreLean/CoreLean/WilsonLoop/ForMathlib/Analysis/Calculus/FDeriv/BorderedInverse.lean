module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.FDeriv.MapInverse
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.FDeriv.WeakSecond

/-!
# The inverse of a bordered operator and its derivatives

For continuous linear maps `T : E → E`, `Q : E → F`, `P : F → E` and `R : F → F` the *bordered
operator* is

`M = [[T, P], [Q, -R]] : E × F → E × F`.

If `T` and `R + Q T⁻¹ P` are invertible, then so is `M`, and the blocks of its inverse are

`M⁻¹ = [[C, H], [L, -S]]`, `S = (R + Q T⁻¹ P)⁻¹`, `H = T⁻¹ P S`, `L = S Q T⁻¹`,
`C = T⁻¹ - T⁻¹ P S Q T⁻¹`.

For `R = 0` these are the inverse of the average covariance, the lift of the constraint `Q x = y`,
its transpose, and the covariance on the kernel of `Q`: the solution of the equations of a
Lagrange multiplier.  The resolvent identity for `M` gives the exact expansion of `S` in a
perturbation `K` of `T`,

`S(T - K) = S - L K H - L K C(T - K) K H`,

and from it the derivatives of `S(T - K)` along any family of `(T, K, Q, P, R)` at a point at which
`K` vanishes.  The part of the second derivative quadratic in `K` consists of two products, one for
each order of the two directions.

## Main definitions

* `ContinuousLinearMap.bordered T Q P R`: the operator `M`.
* `ContinuousLinearMap.schurInverse`, `schurLift`, `schurColift`, `schurCovariance`: the blocks
  `S`, `H`, `L`, `C`.

## Main statements

* `ContinuousLinearMap.comp_schurLift` (`Q H = 1 - R S`), `comp_schurCovariance` (`Q C = R L`),
  `self_comp_schurLift` (`T H = P S`), `self_comp_schurCovariance_add` (`T C + P L = 1`), and the
  transposed identities: the blocks of `M M⁻¹ = 1` and `M⁻¹ M = 1`.
* `ContinuousLinearMap.IsInvertible.bordered`, `ContinuousLinearMap.inverse_bordered`, and
  `ContinuousLinearMap.isInvertible_bordered_iff`: for `T` invertible, `M` is invertible exactly
  when `R + Q T⁻¹ P` is.
* `ContinuousLinearMap.schurInverse_sub`: the exact expansion.
* `ContDiffAt.schurInverse`, `ContDiffAt.schurLift`, `ContDiffAt.schurColift`,
  `ContDiffAt.schurCovariance`: the blocks are as smooth as the family.
* `fderiv_schurInverse_sub_apply`, `fderiv_fderiv_schurInverse_sub_apply`: the two derivatives of
  `S(T - K)` where `K` vanishes, all five operators being families.
* `fderiv_schurInverse_add_apply`: `DS[u] = L A[u] H` for `T = a + A` with `A` linear.
* `fderiv_fderiv_schurInverse_add_apply`:
  `D²S[u, v] = -(L A[u] C A[v] H) - L A[v] C A[u] H`.

## Implementation notes

`P` is not assumed to be the adjoint of `Q`, so the statements apply to the transposes of a
bilinear pairing of complex spaces.  The operator `R` allows for a constraint on a complemented
subspace, on whose complement the inverse is regularised.  It is not the projection `R` of
Supplement `S-eq:pbg-propagators`, which enters only through the operator `T = G⁻¹`.

A Mathlib candidate, for a new file `Mathlib/Analysis/Calculus/FDeriv/BorderedInverse.lean`
next to `Mathlib/Analysis/Calculus/FDeriv/Mul.lean` (the derivative of `Ring.inverse`); the
algebra of the blocks would go to `Mathlib/Topology/Algebra/Module/` with
`ContinuousLinearMap.IsInvertible`.

## References

* Supplement `S-eq:pbg-propagators`: for `T = G⁻¹`, `P = Q^*` and `R = 0` the blocks are
  `S = (Q G Q^*)⁻¹`, the lift `H`, its adjoint `L = H^*`, and `C = C_G`.  For linear maps of inner
  product spaces the bridges are in `ForMathlib/Analysis/InnerProductSpace/BorderedInverse.lean`.
* Supplement `S-eq:top-expansion` for the exact expansion, and `S-eq:theta-trace`, whose loop is a
  second derivative.
* `Matrix.invOf_fromBlocks₁₁_eq` for the inverse of a block matrix through the Schur complement.
* `fderiv_fderiv_clm_comp_apply` for the Leibniz rule of second order.
-/

@[expose] public section

open Filter
open scoped Topology

noncomputable section

namespace ContinuousLinearMap

section Algebra

variable {𝕜 E F : Type*} [Ring 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]
  [IsTopologicalAddGroup F]
  (T : E →L[𝕜] E) (Q : E →L[𝕜] F) (P : F →L[𝕜] E) (R : F →L[𝕜] F)

/-- The bordered operator `(x, y) ↦ (T x + P y, Q x - R y)`. -/
def bordered : E × F →L[𝕜] E × F :=
  (T.coprod P).prod (Q.coprod (-R))

@[simp]
theorem bordered_apply (z : E × F) : bordered T Q P R z = (T z.1 + P z.2, Q z.1 - R z.2) := by
  simp [bordered, sub_eq_add_neg]

/-- The inverse `S = (R + Q T⁻¹ P)⁻¹` of the Schur complement of `T` in the bordered operator, up
to sign: `(Q G Q^*)⁻¹` of Supplement `S-eq:pbg-propagators` for `T = G⁻¹`, `P = Q^*`, `R = 0`. -/
def schurInverse : F →L[𝕜] F :=
  (R + Q ∘L T.inverse ∘L P).inverse

/-- The lift `H = T⁻¹ P S`, the operator `H` of Supplement `S-eq:pbg-propagators`.  See
`LinearMap.schurLift` for the lift through the adjoint of an injective map, which is the case
`Q = P^*`, `R = 0` (`LinearMap.toContinuousLinearMap_schurLift`). -/
def schurLift : F →L[𝕜] E :=
  T.inverse ∘L P ∘L schurInverse T Q P R

/-- The transposed lift `L = S Q T⁻¹`. -/
def schurColift : E →L[𝕜] F :=
  schurInverse T Q P R ∘L Q ∘L T.inverse

/-- The covariance `C = T⁻¹ - T⁻¹ P S Q T⁻¹`, the operator `C_G` of Supplement
`S-eq:pbg-propagators`. -/
def schurCovariance : E →L[𝕜] E :=
  T.inverse - T.inverse ∘L P ∘L schurInverse T Q P R ∘L Q ∘L T.inverse

variable {T Q P R}

/-! ### The blocks of `M M⁻¹ = 1` and `M⁻¹ M = 1` -/

section Blocks

omit [IsTopologicalAddGroup E] in
/-- The lift is a right inverse of `Q` up to `R`: `Q H = 1 - R S`. -/
theorem comp_schurLift (hS : (R + Q ∘L T.inverse ∘L P).IsInvertible) :
    Q ∘L schurLift T Q P R = .id 𝕜 F - R ∘L schurInverse T Q P R :=
  ContinuousLinearMap.ext fun y ↦ eq_sub_of_add_eq' congr($(hS.self_comp_inverse) y)

omit [IsTopologicalAddGroup E] in
/-- The transposed lift is a left inverse of `P` up to `R`: `L P = 1 - S R`. -/
theorem schurColift_comp (hS : (R + Q ∘L T.inverse ∘L P).IsInvertible) :
    schurColift T Q P R ∘L P = .id 𝕜 F - schurInverse T Q P R ∘L R := by
  refine ContinuousLinearMap.ext fun y ↦ eq_sub_of_add_eq' ?_
  exact ((schurInverse T Q P R).map_add _ _).symm.trans congr($(hS.inverse_comp_self) y)

/-- `Q C = R L`: for `R = 0` the covariance takes its values in the kernel of `Q`. -/
theorem comp_schurCovariance (hS : (R + Q ∘L T.inverse ∘L P).IsInvertible) :
    Q ∘L schurCovariance T Q P R = R ∘L schurColift T Q P R := by
  refine ContinuousLinearMap.ext fun x ↦ ?_
  have h := congr($(comp_schurLift hS) (Q (T.inverse x)))
  simp only [schurLift, comp_apply, sub_apply, id_apply] at h
  simp only [schurCovariance, schurColift, comp_apply, sub_apply, map_sub, h, sub_sub_cancel]

/-- `C P = H R`: for `R = 0` the covariance vanishes on the range of `P`. -/
theorem schurCovariance_comp (hS : (R + Q ∘L T.inverse ∘L P).IsInvertible) :
    schurCovariance T Q P R ∘L P = schurLift T Q P R ∘L R := by
  refine ContinuousLinearMap.ext fun y ↦ ?_
  have h := congr($(schurColift_comp hS) y)
  simp only [schurColift, comp_apply, sub_apply, id_apply] at h
  simp only [schurCovariance, schurLift, comp_apply, sub_apply, h, map_sub, sub_sub_cancel]

variable (Q P R)

omit [IsTopologicalAddGroup E] in
/-- The equation of the Lagrange multiplier: `T H = P S`. -/
theorem self_comp_schurLift (hT : T.IsInvertible) :
    T ∘L schurLift T Q P R = P ∘L schurInverse T Q P R := by
  rw [schurLift, ← comp_assoc, hT.self_comp_inverse, id_comp]

omit [IsTopologicalAddGroup E] in
/-- `L T = S Q`, the transpose of `ContinuousLinearMap.self_comp_schurLift`. -/
theorem schurColift_comp_self (hT : T.IsInvertible) :
    schurColift T Q P R ∘L T = schurInverse T Q P R ∘L Q := by
  rw [schurColift, comp_assoc, comp_assoc, hT.inverse_comp_self, comp_id]

/-- `T C + P L = 1`: the covariance inverts `T` up to the range of `P`. -/
theorem self_comp_schurCovariance_add (hT : T.IsInvertible) :
    T ∘L schurCovariance T Q P R + P ∘L schurColift T Q P R = .id 𝕜 E := by
  rw [schurCovariance, comp_sub, ← comp_assoc T, hT.self_comp_inverse, id_comp, schurColift,
    sub_add_cancel]

/-- `C T + H Q = 1`, the transpose of `ContinuousLinearMap.self_comp_schurCovariance_add`. -/
theorem schurCovariance_comp_self_add (hT : T.IsInvertible) :
    schurCovariance T Q P R ∘L T + schurLift T Q P R ∘L Q = .id 𝕜 E := by
  refine ContinuousLinearMap.ext fun x ↦ ?_
  have h (x : E) : T.inverse (T x) = x := congr($(hT.inverse_comp_self) x)
  simp only [schurCovariance, schurLift, add_apply, sub_apply, comp_apply, h, id_apply,
    sub_add_cancel]

end Blocks

/-- The two compositions of the bordered operator with the operator of the four blocks. -/
private theorem bordered_inverse_aux (hT : T.IsInvertible)
    (hS : (R + Q ∘L T.inverse ∘L P).IsInvertible) :
    bordered T Q P R ∘L ((schurCovariance T Q P R).coprod (schurLift T Q P R)).prod
        ((schurColift T Q P R).coprod (-schurInverse T Q P R)) = .id 𝕜 (E × F) ∧
      ((schurCovariance T Q P R).coprod (schurLift T Q P R)).prod
        ((schurColift T Q P R).coprod (-schurInverse T Q P R)) ∘L bordered T Q P R =
          .id 𝕜 (E × F) := by
  have h₁ (x : E) := congr($(self_comp_schurCovariance_add Q P R hT) x)
  have h₂ (y : F) := congr($(self_comp_schurLift Q P R hT) y)
  have h₃ (x : E) := congr($(comp_schurCovariance hS) x)
  have h₄ (y : F) := congr($(comp_schurLift hS) y)
  have h₅ (x : E) := congr($(schurCovariance_comp_self_add Q P R hT) x)
  have h₆ (y : F) := congr($(schurCovariance_comp hS) y)
  have h₇ (x : E) := congr($(schurColift_comp_self Q P R hT) x)
  have h₈ (y : F) := congr($(schurColift_comp hS) y)
  simp only [add_apply, sub_apply, comp_apply, id_apply] at h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  constructor <;> refine ContinuousLinearMap.ext fun z ↦ Prod.ext ?_ ?_ <;>
    simp only [comp_apply, prod_apply, coprod_apply, bordered_apply, neg_apply, map_add, map_sub,
      map_neg, id_apply]
  · rw [h₂, add_add_add_comm, h₁, add_neg_cancel, add_zero]
  · rw [h₃, h₄]
    abel
  · rw [h₆, add_add_sub_cancel, h₅]
  · rw [h₇, h₈]
    abel

/-- The bordered operator is invertible where `T` and the Schur complement are. -/
theorem IsInvertible.bordered (hT : T.IsInvertible)
    (hS : (R + Q ∘L T.inverse ∘L P).IsInvertible) : (bordered T Q P R).IsInvertible :=
  .of_inverse (bordered_inverse_aux hT hS).1 (bordered_inverse_aux hT hS).2

/-- **The blocks of the inverse of the bordered operator.** -/
theorem inverse_bordered (hT : T.IsInvertible)
    (hS : (R + Q ∘L T.inverse ∘L P).IsInvertible) :
    (ContinuousLinearMap.bordered T Q P R).inverse =
      ((schurCovariance T Q P R).coprod (schurLift T Q P R)).prod
        ((schurColift T Q P R).coprod (-schurInverse T Q P R)) :=
  inverse_eq (bordered_inverse_aux hT hS).1 (bordered_inverse_aux hT hS).2

/-- **For `T` invertible the bordered operator is invertible exactly when the Schur complement
`R + Q T⁻¹ P` is.**  The inverse of the latter is minus the lower right block of `M⁻¹`. -/
theorem isInvertible_bordered_iff (hT : T.IsInvertible) :
    (ContinuousLinearMap.bordered T Q P R).IsInvertible ↔
      (R + Q ∘L T.inverse ∘L P).IsInvertible := by
  refine ⟨fun hM ↦ ?_, hT.bordered⟩
  set M := ContinuousLinearMap.bordered T Q P R with hMdef
  have hT₁ (x : E) : T (T.inverse x) = x := congr($(hT.self_comp_inverse) x)
  have hT₂ (x : E) : T.inverse (T x) = x := congr($(hT.inverse_comp_self) x)
  refine .of_inverse (g := -(.snd 𝕜 E F ∘L M.inverse ∘L .inr 𝕜 E F))
    (ContinuousLinearMap.ext fun y ↦ ?_) (ContinuousLinearMap.ext fun y ↦ ?_)
  · -- `M (x, w) = (0, y)` gives `x = -T⁻¹ P w`
    have h : M (M.inverse (0, y)) = (0, y) := congr($(hM.self_comp_inverse) (0, y))
    rw [hMdef, bordered_apply, Prod.mk.injEq, ← hMdef] at h
    have hx : (M.inverse (0, y)).1 = -T.inverse (P (M.inverse (0, y)).2) := by
      rw [← hT₂ (M.inverse (0, y)).1, eq_neg_of_add_eq_zero_left h.1, map_neg]
    have h₂ := h.2
    rw [hx, map_neg] at h₂
    simp only [comp_apply, add_apply, neg_apply, inr_apply, coe_snd', map_neg, id_apply]
    refine Eq.trans ?_ h₂
    abel
  · -- `M (T⁻¹ P y, -y) = (0, (R + Q T⁻¹ P) y)`
    have h : M (T.inverse (P y), -y) = (0, (R + Q ∘L T.inverse ∘L P) y) := by
      rw [hMdef, bordered_apply]
      simp [hT₁, add_comm]
    have h₂ : M.inverse (M (T.inverse (P y), -y)) = (T.inverse (P y), -y) :=
      congr($(hM.inverse_comp_self) _)
    rw [h] at h₂
    simp only [comp_apply, neg_apply, inr_apply, coe_snd', h₂, neg_neg, id_apply]

/-- The resolvent identity for the bordered operators of `T = T' + K` and `T'`, on a vector. -/
private theorem inverse_bordered_apply_eq_add {T' K : E →L[𝕜] E}
    (hT : (ContinuousLinearMap.bordered T Q P R).IsInvertible)
    (hT' : (ContinuousLinearMap.bordered T' Q P R).IsInvertible) (h : T = T' + K) (w : E × F) :
    (ContinuousLinearMap.bordered T' Q P R).inverse w =
      (ContinuousLinearMap.bordered T Q P R).inverse w +
        (ContinuousLinearMap.bordered T' Q P R).inverse
          (K ((ContinuousLinearMap.bordered T Q P R).inverse w).1, 0) := by
  have hK (z : E × F) : ContinuousLinearMap.bordered T Q P R z =
      ContinuousLinearMap.bordered T' Q P R z + (K z.1, 0) :=
    Prod.ext (by simp [h, add_right_comm]) (by simp)
  have h₁ := congr($(hT.self_comp_inverse) w)
  have h₂ := congr($(hT'.inverse_comp_self) ((ContinuousLinearMap.bordered T Q P R).inverse w))
  rw [comp_apply, id_apply] at h₁ h₂
  rw [hK] at h₁
  rw [← congrArg (ContinuousLinearMap.bordered T' Q P R).inverse h₁, map_add, h₂]

/-- **The exact expansion of the inverse of the Schur complement** in a perturbation `K` of the
operator `T`, with the covariance of `T - K` between the two factors `K`:
`S(T - K) = S - L K H - L K C(T - K) K H` (Supplement `S-eq:top-expansion`, with an exact
remainder). -/
theorem schurInverse_sub {K : E →L[𝕜] E} (hT : T.IsInvertible)
    (hS : (R + Q ∘L T.inverse ∘L P).IsInvertible) (hU : (T - K).IsInvertible)
    (hS' : (R + Q ∘L (T - K).inverse ∘L P).IsInvertible) :
    schurInverse (T - K) Q P R = schurInverse T Q P R -
      schurColift T Q P R ∘L K ∘L schurLift T Q P R -
      schurColift T Q P R ∘L K ∘L schurCovariance (T - K) Q P R ∘L K ∘L schurLift T Q P R := by
  refine ContinuousLinearMap.ext fun y ↦ ?_
  have h₁ := congr($(inverse_bordered_apply_eq_add (hT.bordered hS) (hU.bordered hS')
    (sub_add_cancel T K).symm (0, y)).1)
  have h₂ := congr($(inverse_bordered_apply_eq_add (hU.bordered hS') (hT.bordered hS)
    (sub_eq_add_neg T K) (0, y)).2)
  simp only [inverse_bordered hT hS, inverse_bordered hU hS', prod_apply, coprod_apply, map_zero,
    zero_add, add_zero, Prod.fst_add, Prod.snd_add, neg_apply] at h₁ h₂
  rw [h₁, map_neg, map_add, map_add, neg_eq_iff_eq_neg] at h₂
  simp only [sub_apply, comp_apply]
  rw [eq_comm, sub_sub, sub_eq_iff_eq_add, ← neg_inj, h₂]
  abel

end Algebra

end ContinuousLinearMap

open ContinuousLinearMap

section Calculus

variable {𝕜 X E F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

variable [CompleteSpace E] [CompleteSpace F]

section Families

variable {n : WithTop ℕ∞} {T K : X → E →L[𝕜] E} {Q : X → E →L[𝕜] F} {P : X → F →L[𝕜] E}
  {R : X → F →L[𝕜] F} {x : X}

section Smooth

variable (hT : ContDiffAt 𝕜 n T x) (hQ : ContDiffAt 𝕜 n Q x) (hP : ContDiffAt 𝕜 n P x)
  (hR : ContDiffAt 𝕜 n R x) (hu : (T x).IsInvertible)
  (hs : (R x + Q x ∘L (T x).inverse ∘L P x).IsInvertible)
include hT hQ hP hR hu hs

/-- **The inverses of the Schur complements of a family of class `Cⁿ` are of class `Cⁿ`** where they
exist. -/
theorem ContDiffAt.schurInverse :
    ContDiffAt 𝕜 n (fun y ↦ ContinuousLinearMap.schurInverse (T y) (Q y) (P y) (R y)) x :=
  (hR.add (hQ.clm_comp ((hT.clm_inverse hu).clm_comp hP))).clm_inverse hs

/-- The lifts of a family of class `Cⁿ` are of class `Cⁿ`. -/
theorem ContDiffAt.schurLift :
    ContDiffAt 𝕜 n (fun y ↦ ContinuousLinearMap.schurLift (T y) (Q y) (P y) (R y)) x :=
  (hT.clm_inverse hu).clm_comp (hP.clm_comp (hT.schurInverse hQ hP hR hu hs))

/-- The transposed lifts of a family of class `Cⁿ` are of class `Cⁿ`. -/
theorem ContDiffAt.schurColift :
    ContDiffAt 𝕜 n (fun y ↦ ContinuousLinearMap.schurColift (T y) (Q y) (P y) (R y)) x :=
  (hT.schurInverse hQ hP hR hu hs).clm_comp (hQ.clm_comp (hT.clm_inverse hu))

/-- The covariances of a family of class `Cⁿ` are of class `Cⁿ`. -/
theorem ContDiffAt.schurCovariance :
    ContDiffAt 𝕜 n (fun y ↦ ContinuousLinearMap.schurCovariance (T y) (Q y) (P y) (R y)) x :=
  (hT.clm_inverse hu).sub ((hT.clm_inverse hu).clm_comp (hP.clm_comp
    ((hT.schurInverse hQ hP hR hu hs).clm_comp (hQ.clm_comp (hT.clm_inverse hu)))))

end Smooth

omit [NormedSpace 𝕜 X] in
/-- The exact expansion `schurInverse_sub` near a point at which the perturbation vanishes. -/
private theorem eventuallyEq_schurInverse_sub (hT : ContinuousAt T x) (hK : ContinuousAt K x)
    (hQ : ContinuousAt Q x) (hP : ContinuousAt P x) (hR : ContinuousAt R x)
    (hu : (T x).IsInvertible) (hs : (R x + Q x ∘L (T x).inverse ∘L P x).IsInvertible)
    (h0 : K x = 0) :
    (fun y ↦ schurInverse (T y - K y) (Q y) (P y) (R y)) =ᶠ[𝓝 x] fun y ↦
      schurInverse (T y) (Q y) (P y) (R y) -
        schurColift (T y) (Q y) (P y) (R y) ∘L K y ∘L schurLift (T y) (Q y) (P y) (R y) -
        (schurColift (T y) (Q y) (P y) (R y) ∘L K y) ∘L
          schurCovariance (T y - K y) (Q y) (P y) (R y) ∘L K y ∘L
            schurLift (T y) (Q y) (P y) (R y) := by
  have hi {T : X → E →L[𝕜] E} (hT : ContinuousAt T x) (hu : (T x).IsInvertible) :
      ContinuousAt (fun y ↦ R y + Q y ∘L (T y).inverse ∘L P y) x :=
    hR.add (hQ.clm_comp ((ContinuousAt.comp (g := ContinuousLinearMap.inverse)
      (hu.contDiffAt_map_inverse (n := 0)).continuousAt hT).clm_comp hP))
  have h : T x - K x = T x := by rw [h0, sub_zero]
  have hU : ContinuousAt (fun y ↦ T y - K y) x := hT.sub hK
  filter_upwards [hT.eventually hu.eventually_nhds, (hi hT hu).eventually hs.eventually_nhds,
    hU.eventually (h.symm ▸ hu).eventually_nhds,
    (hi hU (h.symm ▸ hu)).eventually (h.symm ▸ hs).eventually_nhds] with y h₁ h₂ h₃ h₄
  exact schurInverse_sub h₁ h₂ h₃ h₄

/-- **The first derivative of the inverse of the Schur complement of `T - K`** at a point at which
the perturbation `K` vanishes, all the operators being families: besides the derivative at `K = 0`
it is `-L DK[u] H`. -/
theorem fderiv_schurInverse_sub_apply (hT : ContDiffAt 𝕜 1 T x) (hK : ContDiffAt 𝕜 1 K x)
    (hQ : ContDiffAt 𝕜 1 Q x) (hP : ContDiffAt 𝕜 1 P x) (hR : ContDiffAt 𝕜 1 R x)
    (hu : (T x).IsInvertible) (hs : (R x + Q x ∘L (T x).inverse ∘L P x).IsInvertible)
    (h0 : K x = 0) (u : X) :
    fderiv 𝕜 (fun y ↦ schurInverse (T y - K y) (Q y) (P y) (R y)) x u =
      fderiv 𝕜 (fun y ↦ schurInverse (T y) (Q y) (P y) (R y)) x u -
        schurColift (T x) (Q x) (P x) (R x) ∘L fderiv 𝕜 K x u ∘L
          schurLift (T x) (Q x) (P x) (R x) := by
  have hS := (hT.schurInverse hQ hP hR hu hs).differentiableAt one_ne_zero
  have hH := (hT.schurLift hQ hP hR hu hs).differentiableAt one_ne_zero
  have hL := (hT.schurColift hQ hP hR hu hs).differentiableAt one_ne_zero
  have hC := (ContDiffAt.schurCovariance (T := fun y ↦ T y - K y) (hT.sub hK) hQ hP hR
    (by simpa [h0]) (by simpa [h0])).differentiableAt one_ne_zero
  have hk := hK.differentiableAt one_ne_zero
  have hB := hL.clm_comp (hk.clm_comp hH)
  have hA := hL.clm_comp hk
  have hD := hC.clm_comp (hk.clm_comp hH)
  rw [(eventuallyEq_schurInverse_sub hT.continuousAt hK.continuousAt hQ.continuousAt
      hP.continuousAt hR.continuousAt hu hs h0).fderiv_eq, fderiv_fun_sub (hS.fun_sub hB)
      (hA.clm_comp hD), fderiv_clm_comp hA hD, fderiv_fun_sub hS hB, fderiv_clm_comp hL
      (hk.clm_comp hH), fderiv_clm_comp hk hH]
  simp [h0, compL_apply]

/-- **The second derivative of the inverse of the Schur complement of `T - K`** at a point at which
the perturbation `K` vanishes, all the operators being families.  The part linear in `K` keeps the
two lifts as functions of the parameter; in the part quadratic in `K` the two orders of the
directions occur once each, with the covariance at the point between them (the terms of second order
in Supplement `S-eq:top-expansion`). -/
theorem fderiv_fderiv_schurInverse_sub_apply (hT : ContDiffAt 𝕜 2 T x) (hK : ContDiffAt 𝕜 2 K x)
    (hQ : ContDiffAt 𝕜 2 Q x) (hP : ContDiffAt 𝕜 2 P x) (hR : ContDiffAt 𝕜 2 R x)
    (hu : (T x).IsInvertible) (hs : (R x + Q x ∘L (T x).inverse ∘L P x).IsInvertible)
    (h0 : K x = 0) (u v : X) :
    fderiv 𝕜 (fderiv 𝕜 fun y ↦ schurInverse (T y - K y) (Q y) (P y) (R y)) x u v =
      fderiv 𝕜 (fderiv 𝕜 fun y ↦ schurInverse (T y) (Q y) (P y) (R y) -
        schurColift (T y) (Q y) (P y) (R y) ∘L K y ∘L schurLift (T y) (Q y) (P y) (R y)) x u v -
        schurColift (T x) (Q x) (P x) (R x) ∘L fderiv 𝕜 K x u ∘L
          schurCovariance (T x) (Q x) (P x) (R x) ∘L fderiv 𝕜 K x v ∘L
            schurLift (T x) (Q x) (P x) (R x) -
        schurColift (T x) (Q x) (P x) (R x) ∘L fderiv 𝕜 K x v ∘L
          schurCovariance (T x) (Q x) (P x) (R x) ∘L fderiv 𝕜 K x u ∘L
            schurLift (T x) (Q x) (P x) (R x) := by
  have hH := hT.schurLift hQ hP hR hu hs
  have hL := hT.schurColift hQ hP hR hu hs
  have hC := ContDiffAt.schurCovariance (T := fun y ↦ T y - K y) (hT.sub hK) hQ hP hR
    (by simpa [h0]) (by simpa [h0])
  have hA := hL.clm_comp hK
  have hD := hC.clm_comp (hK.clm_comp hH)
  have hH' := hH.differentiableAt (by simp)
  have hK' := hK.differentiableAt (by simp)
  rw [(eventuallyEq_schurInverse_sub hT.continuousAt hK.continuousAt hQ.continuousAt
      hP.continuousAt hR.continuousAt hu hs h0).fderiv.fderiv_eq,
    fderiv_fderiv_sub ((hT.schurInverse hQ hP hR hu hs).sub (hL.clm_comp (hK.clm_comp hH)))
      (hA.clm_comp hD), sub_apply, sub_apply, fderiv_fderiv_clm_comp_apply hA hD,
    fderiv_clm_comp (hL.differentiableAt (by simp)) hK',
    fderiv_clm_comp (hC.differentiableAt (by simp)) (hK'.clm_comp hH'), fderiv_clm_comp hK' hH']
  simp [h0, compL_apply, comp_assoc, sub_sub]

end Families

variable {a : E →L[𝕜] E} {Q : E →L[𝕜] F} {P : F →L[𝕜] E} {R : F →L[𝕜] F}
  (hT : a.IsInvertible) (hS : (R + Q ∘L a.inverse ∘L P).IsInvertible)
include hT hS

/-- **The first derivative of the inverse of the Schur complement** in the operator `T`, for the
family `a + A x` with `A` linear: `DS[u] = L A[u] H`. -/
theorem fderiv_schurInverse_add_apply (A : X →L[𝕜] E →L[𝕜] E) (u : X) :
    fderiv 𝕜 (fun x ↦ schurInverse (a + A x) Q P R) 0 u =
      schurColift a Q P R ∘L A u ∘L schurLift a Q P R := by
  have h := fderiv_schurInverse_sub_apply (T := fun _ : X ↦ a) (K := fun x ↦ (-A) x)
    (Q := fun _ ↦ Q) (P := fun _ ↦ P) (R := fun _ ↦ R) (x := 0) (by fun_prop) (by fun_prop)
    (by fun_prop) (by fun_prop) (by fun_prop) hT hS (map_zero _) u
  simpa [sub_neg_eq_add, (-A).fderiv] using h

/-- **The second derivative of the inverse of the Schur complement** in the operator `T`, for the
family `a + A x` with `A` linear.  The two orders of the directions occur once each, with the
covariance between them: `D²S[u, v] = -(L A[u] C A[v] H) - L A[v] C A[u] H`.  It enters the loop
of Supplement `S-eq:theta-trace`. -/
theorem fderiv_fderiv_schurInverse_add_apply (A : X →L[𝕜] E →L[𝕜] E) (u v : X) :
    fderiv 𝕜 (fderiv 𝕜 fun x ↦ schurInverse (a + A x) Q P R) 0 u v =
      -(schurColift a Q P R ∘L A u ∘L schurCovariance a Q P R ∘L A v ∘L schurLift a Q P R) -
        schurColift a Q P R ∘L A v ∘L schurCovariance a Q P R ∘L A u ∘L schurLift a Q P R := by
  have h := fderiv_fderiv_schurInverse_sub_apply (T := fun _ : X ↦ a) (K := fun x ↦ (-A) x)
    (Q := fun _ ↦ Q) (P := fun _ ↦ P) (R := fun _ ↦ R) (x := 0) (by fun_prop) (by fun_prop)
    (by fun_prop) (by fun_prop) (by fun_prop) hT hS (map_zero _) u v
  have h₂ : fderiv 𝕜 (fderiv 𝕜 fun x ↦ schurInverse a Q P R -
      schurColift a Q P R ∘L (-A) x ∘L schurLift a Q P R) 0 = 0 := by
    let B : X →L[𝕜] F →L[𝕜] F := (compL 𝕜 F E F (schurColift a Q P R)) ∘L
      ((compL 𝕜 F E E).flip (schurLift a Q P R)) ∘L (-A)
    have : (fderiv 𝕜 fun x ↦ schurInverse a Q P R - B x) = fun _ ↦ -B :=
      funext fun x ↦ (B.hasFDerivAt.const_sub _).fderiv
    exact (congrArg (fun f ↦ fderiv 𝕜 f 0) this).trans (congrFun (fderiv_fun_const _) 0)
  rw [h₂] at h
  simpa [sub_neg_eq_add, (-A).fderiv] using h

end Calculus
