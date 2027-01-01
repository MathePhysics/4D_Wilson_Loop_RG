module

public import CoreLean.WilsonLoop.Core.CovariantInsertion
public import CoreLean.WilsonLoop.Core.PairFamilies

/-!
# Contraction and flat subtraction for the insertions of a step

## Main statements

* `PairOn.HolomorphicOn.continuousMultilinearMap_comp` and
  `IsCovariantInsertion.continuousMultilinearMap_comp` pass holomorphy and the gauge law
  from the factors to their contraction.
* `InsertionGroup.mul_card_traversals_le` bounds the exponent of the transport by the size.
* `InsertionGroup.prodSize_le` bounds the supremum after subtraction plus the absolute
  flat value.

## Implementation notes

The input to the contraction is a finite family. Scalar factors can occupy their own slots.
The marked activities, transports and old insertions must be supplied with their analytic
and transformation laws. The contraction must intertwine the actions on the pieces and
on the intervals. The estimates allow any set of evaluation points, including a collar.

## Open items

To obtain `DressedLoopForm.insertion`, extend the construction on `X_G` to pairs on
`X_G^+` by restriction and include the outer variables. For a full loop the ordered
product needs an interval starting at a piece end to intertwine the gauge actions.
The production clause also requires summing over the fibre of each `TermGroup`
geometry, since several `StepGroup`s can have that geometry.

## References

[WL] `def:groups-of-step`, `eq:group-product`, `eq:group-sup`, `lem:new-insertions`,
`cor:production-bound`.
-/

@[expose] public section

open Finset PiTensorProduct
open scoped Matrix.Norms.L2Operator TensorProduct ENNReal

noncomputable section

namespace CoreLean.WilsonLoop

variable {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, NormedSpace ℂ (E i)]

-- The natural home of this lemma is beside `HolomorphicOnSet.sum` in Core/PairFamilies.lean.
/-- Finite tuples of holomorphic functions are holomorphic. This collects the factors
of [WL] `lem:new-insertions` before applying the contraction. -/
theorem HolomorphicOnSet.pi [Fintype ι] {X B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    {e : X → B} {M D : Set X} {f : ∀ i, X → E i}
    (hf : ∀ i, HolomorphicOnSet e M D (f i)) :
    HolomorphicOnSet e M D (fun x i ↦ f i x) := by
  classical
  have h := HolomorphicOnSet.sum univ fun i _ ↦
    (hf i).comp_differentiable (ContinuousLinearMap.single ℂ E i).differentiable
  refine h.congr fun x _ ↦ ?_
  ext j
  simp

section

variable {n N : ℕ} [NeZero n] {G : GaugeGroup N} {Y : Finset (Site n)}
  {D : Set (PairOn N Y)} {f : ∀ i, PairOn N Y → E i}

/-- The analytic part of [WL] `lem:new-insertions` for a contraction of holomorphic
factors on the pairs restricted to `Y`. -/
theorem PairOn.HolomorphicOn.continuousMultilinearMap_comp [Finite ι]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (T : ContinuousMultilinearMap ℂ E V) (hf : ∀ i, PairOn.HolomorphicOn G D (f i)) :
    PairOn.HolomorphicOn G D (fun q ↦ T (fun i ↦ f i q)) := by
  classical
  let := Fintype.ofFinite ι
  exact (HolomorphicOnSet.pi hf).comp_differentiable
    (h := T) fun x ↦ (T.hasFDerivAt x).differentiableAt

/-- The covariance part of [WL] `lem:new-insertions`. The action `R` on each factor
can in particular be trivial for scalar weights. The intertwining identity is independent
of the point at which the factors are evaluated. -/
theorem IsCovariantInsertion.continuousMultilinearMap_comp {κ : Type*}
    {γ : κ → List (Bond n)} {d : κ → ℕ} {S : Finset (Σ c, CyclicArc (γ c).length)}
    (T : ContinuousMultilinearMap ℂ E (⨂[ℂ] I : S, Matrix (Fin (d I.1.1)) (Fin (d I.1.1)) ℂ))
    (π : ∀ c, UnitaryRep G (d c)) (R : GaugeTransform G.carrier n → ∀ i, E i → E i)
    (hT : ∀ v x, T (fun i ↦ R v i (x i)) =
      insertionConj ℂ γ (v.repUnits fun c ↦ (π c).toGL) S (T x))
    (hf : ∀ (v : GaugeTransform G.carrier n), ∀ q ∈ D,
      GaugeTransform.map G.carrier.subtype v • q ∈ D →
        ∀ i, f i (GaugeTransform.map G.carrier.subtype v • q) = R v i (f i q)) :
    IsCovariantInsertion ℂ γ (fun c ↦ (π c).toGL) S D (fun q ↦ T (fun i ↦ f i q)) := by
  intro v q hq hvq
  exact (congrArg T (funext (hf v q hq hvq))).trans (hT v (fun i ↦ f i q))

end

variable {X V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {D : Set X}

/-- [WL] `cor:production-bound`, the pointwise bound on `S`. The reference value has
norm `‖c‖` in the split case. In the unsplit case take `c = 0` and zero transport. -/
theorem iSup_enorm_sub_smul_add_enorm_le {Y U : X → V} {c : ℂ} {P z : ℝ} (hz : 0 ≤ z)
    (hY : ∀ x ∈ D, ‖Y x‖ ≤ P) (hU : ∀ x ∈ D, ‖U x‖ ≤ Real.exp z)
    (hc : c = 0 ∨ ∃ x ∈ D, ‖c‖ ≤ ‖Y x‖) :
    (⨆ x ∈ D, ‖Y x - c • U x‖ₑ) + ‖c‖ₑ ≤ ENNReal.ofReal (3 * Real.exp z * P) := by
  have hP : ‖c‖ₑ ≤ ENNReal.ofReal P := by
    rcases hc with rfl | ⟨x, hx, h⟩
    · simp
    · rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (h.trans (hY x hx))
  set B := ENNReal.ofReal (Real.exp z) * ENNReal.ofReal P
  have hB : ENNReal.ofReal P ≤ B :=
    le_mul_of_one_le_left' (by simpa using ENNReal.ofReal_le_ofReal (Real.one_le_exp hz))
  have hsub : (⨆ x ∈ D, ‖Y x - c • U x‖ₑ) ≤ B + B := by
    refine iSup₂_le fun x hx ↦ eNorm_sub_le.trans (add_le_add ?_ ?_)
    · rw [← ofReal_norm]
      exact (ENNReal.ofReal_le_ofReal (hY x hx)).trans hB
    · rw [eNorm_smul, mul_comm, ← ofReal_norm]
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal (hU x hx)) hP
  calc
    _ ≤ B + B + B := add_le_add hsub (hP.trans hB)
    _ = 3 * B := by ring
    _ = _ := by
      rw [mul_assoc, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat,
        ENNReal.ofReal_mul (Real.exp_pos _).le]

/-- The exponent of the transport in [WL] `cor:production-bound`: since `n(W) ≤ M σ(W)`, a rate
`a` per traversal with `a M ≤ ν` costs at most `ν σ(W)`. -/
theorem InsertionGroup.mul_card_traversals_le {n M : ℕ} {κ : Type*} [DecidableEq κ]
    {γ : κ → List (Bond n)} {g : CubeGrid n} (W : InsertionGroup g γ) {a ν : ℝ}
    (hM : 0 < M) (hν : 0 ≤ ν) (ha : a * M ≤ ν) :
    a * (W.traversals M).card ≤ ν * W.size M := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  calc
    _ = a * M * ((W.traversals M).card / (M : ℝ)) := by
      rw [mul_assoc, mul_div_cancel₀ _ hM'.ne']
    _ ≤ ν * W.size M := by
      rw [size]
      exact mul_le_mul ha (le_add_of_nonneg_left (Nat.cast_nonneg _)) (by positivity) hν

/-- [WL] `cor:production-bound` for the contraction of `eq:group-product`. On any
evaluation set, the bound on each transport costs at most `ν σ` in the exponent when
the rate `a` per traversal satisfies `a M ≤ ν`. -/
theorem InsertionGroup.prodSize_le [Fintype ι] {n M : ℕ} {κ : Type*} [DecidableEq κ]
    {γ : κ → List (Bond n)} {g : CubeGrid n} (W : InsertionGroup g γ)
    (T : ContinuousMultilinearMap ℂ E V) (hT : ‖T‖ ≤ 1)
    {f : ∀ i, X → E i} {b : ι → ℝ} (hf : ∀ i, ∀ x ∈ D, ‖f i x‖ ≤ b i)
    {a ν : ℝ} (hM : 0 < M) (hν : 0 ≤ ν) (ha : a * M ≤ ν)
    {U : X → V} (hU : ∀ x ∈ D, ‖U x‖ ≤ Real.exp (a * (W.traversals M).card))
    {c : ℂ} (hc : c = 0 ∨ ∃ x ∈ D, ‖c‖ ≤ ‖T (fun i ↦ f i x)‖) :
    (⨆ x ∈ D, ‖T (fun i ↦ f i x) - c • U x‖ₑ) + ‖c‖ₑ ≤
      ENNReal.ofReal (3 * Real.exp (ν * W.size M) * ∏ i, b i) := by
  have hσ : 0 ≤ W.size M := zero_le_one.trans (W.one_le_size M)
  refine iSup_enorm_sub_smul_add_enorm_le (mul_nonneg hν hσ) ?_ (fun x hx ↦ ?_) hc
  · intro x hx
    simpa using T.le_mul_prod_of_opNorm_le_of_le hT fun i ↦ hf i x hx
  exact (hU x hx).trans (Real.exp_le_exp.mpr (W.mul_card_traversals_le hM hν ha))

end CoreLean.WilsonLoop
