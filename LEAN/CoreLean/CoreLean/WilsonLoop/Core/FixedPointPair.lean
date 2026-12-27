module

public import CoreLean.RetainedContinuationIndependence
public import CoreLean.WilsonLoop.Core.ExpansionFamilyLocality
public import CoreLean.WilsonLoop.Core.PairData

/-!
# The linearising map and the fixed point of a pair — `def:operator-triple`

For a sequence of domains, a Dirichlet domain `Ω` and a pair `(U, J)` of a base and a source, the
Core forms the function `𝓗(μ; f) = T(A₀ + H₀μ)`, `A₀` the fixed point of
`Φ₀(A) = -f + G̃Δ''B - G̃∇𝖵(A + B)`, `B = H₀μ`, with the linearising transformation `T = 1 - HC` of
`prop:linearising`.  Upstream has the map `Φ₀` and the function `𝓗`
(`retainedNestedDirichletFixedMap`, `retainedNestedDirichletSolution`) for any functions `C` and `F`
in the place of the linearising map and of the fixed point.  This file has the property that `C`
and `F` are these.

## Main definitions

* `IsLinearisingOn`: `C` is the linearising map of the pair on a ball.
* `IsFixedPointPair`: `C` and `F` are the linearising map and the fixed point, for the ball of
  radius `a`.

## Main statements

* `IsFixedPointPair.solution_eq`: `𝓗(μ; f)` does not depend on the choice of `C` and `F`.
* `IsFixedPointPair.congr_base`: the property reads the base and the currents near `Ω`.
* `IsFixedPointPair.of_retainedBaseReblock`: the property does not read the block size of the
  sequence.

## Implementation notes

* **The linearising map without its bounds.**  `IsLinearisingOn` keeps the clauses of upstream's
  `RetainedLinearisingPairAt` which determine `C` on the ball (`IsLinearisingOn.eqOn`).  Two of
  the others, `preimage` and `weighted_derivative`, compare the norms `‖·‖_{∞,*}` at `U` of
  arbitrary forms on the whole torus, and so do not pass to a base which agrees with `U` near `Ω`
  only.  `congr_base` needs a property without them.  The remaining clauses are bounds and
  identities of `C` which nothing here reads.
* **The base and the current.**  The potential `𝖵` is formed with the current of `U` in its
  remainder `𝖵₀` and with the argument `J` elsewhere, so `congr_base` has a hypothesis on each.

## References

* Core, `prop:linearising`, `def:potential`, `eq:fixed-point-maps`, `prop:triple-fixed-points`(ii),
  `def:operator-triple`, `def:background-field`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceIndex SequenceAverages SequenceOperators BlockFormDirichlet
  PairConcrete ConcretePairing CompressedInverse SFBounds WalkLocal LatticePaths WalkFamilies
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {S : SeqDom}
  {ΩD : Set (Tor (ellT S.L S.mT))} {U U' : Config N (SequenceAverages.N0 S)}
  {J J' A B : Form1 N (SequenceAverages.N0 S)}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "logM" => fun W : Matˣ ↦ LogM (W : Mat)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Rows" => (retainedLayerBonds S ΩD → Mat)
local notation "Lie" => lieForms (n := SequenceAverages.N0 S) hG

/-! ### The potential near the support -/

/-- The pairing with a form on the support reads the other form on the support. -/
theorem pair1_congr_of_piF1_eq (hA : piF1 hG (S.ef ⁻¹' ΩD) A = A)
    (hJ : piF1 hG (S.ef ⁻¹' ΩD) J = piF1 hG (S.ef ⁻¹' ΩD) J') :
    pair1 (aC S) A J = pair1 (aC S) A J' := by
  have h (X : Forms) : pairForm1 (aC S) A X = pairForm1 (aC S) A (piF1 hG (S.ef ⁻¹' ΩD) X) := by
    rw [← CriticalSequence.piF1_symm, hA]
  exact (h J).trans ((congrArg _ hJ).trans (h J').symm)

omit [NeZero N] in
/-- The compression of a form to the support reads it near the support. -/
theorem piF1_congr_of_nearD (hJ : ∀ i x, x ∈ nearD S (S.ef ⁻¹' ΩD) → J i x = J' i x) :
    piF1 hG (S.ef ⁻¹' ΩD) J = piF1 hG (S.ef ⁻¹' ΩD) J' := by
  funext i
  exact Set.indicator_congr (s := bondsOf (S.ef ⁻¹' ΩD) i) (f := fun y ↦ piProj hG (J i y))
    fun y hy ↦ congrArg (piProj hG) (hJ i y (mem_nearD_of_mem hy.1))

/-- **The change of the action by a form on the support** reads the base near the support. -/
theorem action_expMul_sub_congr_of_nearD
    (hU : ∀ i x, x ∈ nearD S (S.ef ⁻¹' ΩD) → U i x = U' i x)
    (hA : piF1 hG (S.ef ⁻¹' ΩD) A = A) :
    action (expMul (aC S) A U) - action U = action (expMul (aC S) A U') - action U' := by
  unfold action
  simp only [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun i _ ↦
    Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hij : i < j
  swap
  · simp only [ite_eq_right hij, sub_self]
  simp only [ite_eq_left hij]
  have hz {μ : Fin 4} {z : Site (SequenceAverages.N0 S)}
      (h : ¬SupportCont.BondOf (S.ef ⁻¹' ΩD) μ z) (V : Config N (SequenceAverages.N0 S)) :
      expMul (aC S) A V μ z = V μ z :=
    expMul_of_zero A V (eq_zero_of_piF1_eq_of_not_bondOf hA h)
  have h₁ {z : Site (SequenceAverages.N0 S)} {μ : Fin 4} (h : z + unit _ μ ∈ S.ef ⁻¹' ΩD) :
      z ∈ nearD S (S.ef ⁻¹' ΩD) := ⟨_, h, by rw [Blocks.dinf_comm]; exact dinf_add_unit z μ⟩
  by_cases hd : x ∈ nearD S (S.ef ⁻¹' ΩD) ∧ x + unit _ i ∈ nearD S (S.ef ⁻¹' ΩD) ∧
      x + unit _ j ∈ nearD S (S.ef ⁻¹' ΩD)
  · obtain ⟨h, hi, hj⟩ := hd
    rw [actionTerm_congr U U' i j x (hU _ _ h) (hU _ _ hi) (hU _ _ hj) (hU _ _ h),
      actionTerm_congr (expMul (aC S) A U) (expMul (aC S) A U') i j x] <;>
      simp only [expMul, hU _ _ h, hU _ _ hi, hU _ _ hj]
  · have hx (h : x ∈ S.ef ⁻¹' ΩD) : False := hd ⟨mem_nearD_of_mem h, ⟨x, h, dinf_add_unit x i⟩,
      ⟨x, h, dinf_add_unit x j⟩⟩
    have hV (V : Config N (SequenceAverages.N0 S)) :
        actionTerm (expMul (aC S) A V) i j x = actionTerm V i j x := by
      refine actionTerm_congr _ _ _ _ _ (hz (fun h ↦ hx h.1) V) (hz (fun h ↦ hd ?_) V)
        (hz (fun h ↦ hd ?_) V) (hz (fun h ↦ hx h.1) V)
      · exact ⟨h₁ h.1, mem_nearD_of_mem h.1, h₁ (by rw [add_right_comm]; exact h.2)⟩
      · exact ⟨h₁ h.1, h₁ (by rw [add_right_comm]; exact h.2), mem_nearD_of_mem h.1⟩
    rw [hV, hV, sub_self, sub_self]

/-- The Hessian of the action, compressed to the support, reads the base near the support. -/
theorem piF1_hessOp_congr_of_nearD (hU : ∀ i x, x ∈ nearD S (S.ef ⁻¹' ΩD) → U i x = U' i x) :
    piF1 hG (S.ef ⁻¹' ΩD) (hessOp (aC S) hG U A) = piF1 hG (S.ef ⁻¹' ΩD) (hessOp (aC S) hG U' A) :=
  hess_local hG hU (aC S) (aC_ne S) A

/-- **The remainder `𝖵₀` of the action** (Core, `def:potential`) at a form on the support reads the
base and its current near the support. -/
theorem V0_congr_of_nearD (hU : ∀ i x, x ∈ nearD S (S.ef ⁻¹' ΩD) → U i x = U' i x)
    (hJ : ∀ i x, x ∈ nearD S (S.ef ⁻¹' ΩD) →
      current (aC S) hG U i x = current (aC S) hG U' i x)
    (hA : piF1 hG (S.ef ⁻¹' ΩD) A = A) : V0 (aC S) hG U A = V0 (aC S) hG U' A := by
  unfold V0
  rw [action_expMul_sub_congr_of_nearD hU hA, pair1_congr_of_piF1_eq hA (piF1_congr_of_nearD hJ),
    pair1_congr_of_piF1_eq hA (piF1_hessOp_congr_of_nearD hU)]

/-- **The potential `𝖵` at a form on the support** (Core, `def:potential`) reads the base and the
currents near the support. -/
theorem retainedPotential_congr_of_nearD (hΩ : S.IsWide ΩD) (hm : 2 ≤ S.mM)
    (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
    (hU : ∀ i x, x ∈ nearD S (S.ef ⁻¹' ΩD) → U i x = U' i x)
    (hJU : ∀ i x, x ∈ nearD S (S.ef ⁻¹' ΩD) →
      current (aC S) hG U i x = current (aC S) hG U' i x)
    (hJ : ∀ i x, x ∈ nearD S (S.ef ⁻¹' ΩD) → J i x = J' i x)
    (C : Forms → Rows) (hA : piF1 hG (S.ef ⁻¹' ΩD) A = A) :
    retainedPotential hG ΩD U J C A = retainedPotential hG ΩD U' J' C A := by
  have hW := (retained_landau_wide_domain_conditions ΩD hΩ).1
  have hRM' : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by exact_mod_cast hRM
  have hC₂ := retained_pair_quadratic_average_locality_of_bonds (S.ef ⁻¹' ΩD) U U' hW hRM'
    (hn_of_mM S hm) fun i x hx _ ↦ hU i x (mem_nearD_of_mem hx)
  obtain ⟨-, -, -, -, -, hH, -⟩ := retained_pair_operator_locality hG ΩD U U' J J' hW hm hRM' hU hJ
  have hH' : retainedLinearisingHpi hG ΩD U J = retainedLinearisingHpi hG ΩD U' J' := by
    unfold retainedLinearisingHpi
    rw [hH]
  have hs (ν : Rows) := retainedDivergence_Hpi_supported hG ΩD U' J' ν
  have hK : retainedConstraintQuadratic (N := N) ΩD U = retainedConstraintQuadratic ΩD U' := by
    unfold retainedConstraintQuadratic
    rw [hC₂]
  unfold retainedPotential
  simp only [Vpot]
  rw [hH', hK, pair1_congr_of_piF1_eq (hs _) (piF1_congr_of_nearD hJ),
    pair1_congr_of_piF1_eq hA (piF1_hessOp_congr_of_nearD hU),
    pair1_congr_of_piF1_eq (hs _) (piF1_hessOp_congr_of_nearD hU),
    V0_congr_of_nearD hU hJU (by rw [map_sub, hA, hs])]

/-- **The gradient of the potential at a form on the support** (Core, `def:potential`), compressed
to the support, reads the base and the currents near the support, where the linearising map is
analytic. -/
theorem retainedNestedDirichletGradient_congr_of_nearD (hΩ : S.IsWide ΩD) (hm : 2 ≤ S.mM)
    (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
    (hU : ∀ i x, x ∈ nearD S (S.ef ⁻¹' ΩD) → U i x = U' i x)
    (hJU : ∀ i x, x ∈ nearD S (S.ef ⁻¹' ΩD) →
      current (aC S) hG U i x = current (aC S) hG U' i x)
    (hJ : ∀ i x, x ∈ nearD S (S.ef ⁻¹' ΩD) → J i x = J' i x)
    {C : Forms → Rows} (hC : AnalyticAt ℂ C A) (hA : piF1 hG (S.ef ⁻¹' ΩD) A = A) :
    retainedNestedDirichletGradient hG ΩD U J C A =
      retainedNestedDirichletGradient hG ΩD U' J' C A := by
  have hAl : A ∈ lieForms hG := hA ▸ QLieC.piF1_mem hG _ A
  set a : Lie := ⟨A, hAl⟩ with ha
  have haA : retainedLieProjection hG A = a := retainedLieProjection_self hG a
  have hCa : AnalyticAt ℂ (fun X : Lie ↦ C X.val) a :=
    hC.comp ((lieForms hG).subtypeL.analyticAt a)
  have hd (V : Config N (SequenceAverages.N0 S)) (K : Forms) : DifferentiableAt ℂ
      (fun X : Lie ↦ retainedPotential hG ΩD V K C X.val) a :=
    (retainedPotential_Vpot_analytic hG ΩD V K (retainedLinearisingHpi hG ΩD V K) C
      (hessLin (aC S) hG (aC_ne S) V) hCa).differentiableAt
  have hpair (q : Lie → ℂ) (hq : DifferentiableAt ℂ q a) (Y : Lie) :
      pairForm1 (aC S) Y.val (retainedPotentialGradient hG q a) = lineDeriv ℂ q a Y := by
    rw [hq.lineDeriv_eq_fderiv]
    refine (retainedPotential_gradRep_pair hG
      ((fderiv ℂ q a).comp (retainedLieProjection hG)) Y).trans ?_
    exact congrArg (fderiv ℂ q a) (retainedLieProjection_self hG Y)
  unfold retainedNestedDirichletGradient
  rw [haA]
  refine sub_eq_zero.mp ((pairForm1_nondegenerate (a0_pos S)).2 _ fun Z ↦ ?_)
  let Y : Lie := ⟨piF1 hG (S.ef ⁻¹' ΩD) Z, QLieC.piF1_mem hG _ Z⟩
  rw [map_sub, ← CriticalSequence.piF1_symm, ← CriticalSequence.piF1_symm, sub_eq_zero]
  refine (hpair _ (hd U J) Y).trans (Eq.trans ?_ (hpair _ (hd U' J') Y).symm)
  refine congrArg (fun q : ℂ → ℂ ↦ deriv q 0) (funext fun t ↦ ?_)
  refine retainedPotential_congr_of_nearD hΩ hm hRM hU hJU hJ C ?_
  change piF1 hG (S.ef ⁻¹' ΩD) (A + t • piF1 hG (S.ef ⁻¹' ΩD) Z) = A + t • _
  rw [map_add, map_smul, hA, piF1_idem]

/-- **The map `Φ₀` of the pair** (Core, `eq:fixed-point-maps`, `def:operator-triple`) at forms on
the support reads the base and the currents near the support. -/
theorem retainedNestedDirichletFixedMap_congr_of_nearD (hΩ : S.IsWide ΩD) (hm : 2 ≤ S.mM)
    (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
    (hU : ∀ i x, x ∈ nearD S (S.ef ⁻¹' ΩD) → U i x = U' i x)
    (hJU : ∀ i x, x ∈ nearD S (S.ef ⁻¹' ΩD) →
      current (aC S) hG U i x = current (aC S) hG U' i x)
    (hJ : ∀ i x, x ∈ nearD S (S.ef ⁻¹' ΩD) → J i x = J' i x)
    {C : Forms → Rows} (hC : AnalyticAt ℂ C (A + B)) (hA : piF1 hG (S.ef ⁻¹' ΩD) A = A)
    (hB : piF1 hG (S.ef ⁻¹' ΩD) B = B) (f : Forms) :
    retainedNestedDirichletFixedMap hG ΩD U J C B f A =
      retainedNestedDirichletFixedMap hG ΩD U' J' C B f A := by
  obtain ⟨-, -, -, -, -, -, hΔ, -, -, -, -, -, hF⟩ :=
    retained_pair_operator_locality hG ΩD U U' J J'
      (retained_landau_wide_domain_conditions ΩD hΩ).1 hm (by exact_mod_cast hRM) hU hJ
  unfold retainedNestedDirichletFixedMap
  rw [hF, hΔ, retainedNestedDirichletGradient_congr_of_nearD hΩ hm hRM hU hJU hJ hC
    (by rw [map_add, hA, hB])]

/-! ### The pair of the linearising map and the fixed point -/

variable (hG ΩD U J) in
/-- **The linearising map of a pair** `(U, J)` on the ball `|A| ≤ r` (Core, `prop:linearising`): for
each form `A` the value `C A` is the only solution `ν`, `|ν| ≤ r`, of `ν = 𝖱(A - Hν)`, for the
remainder `𝖱` of the constraint at `U` and the lift `H` of the pair, and `C` is analytic.  These
conditions determine `C` on the ball; the bounds of `C` are in upstream's
`RetainedLinearisingPairAt`. -/
structure IsLinearisingOn (r : ℝ) (C : Forms → Rows) : Prop where
  analytic : AnalyticOnNhd ℂ C {A | landauValueNorm (fun _ ↦ 1) (-1) A ≤ r}
  solves : ∀ A : Forms, landauValueNorm (fun _ ↦ 1) (-1) A ≤ r →
    retainedLinearisingLayerNorm ΩD (fun _ ↦ 1) (C A) ≤ r ∧
      C A = retainedConstraintRemainder ΩD U (A - retainedLinearisingHpi hG ΩD U J (C A))
  unique : ∀ A : Forms, landauValueNorm (fun _ ↦ 1) (-1) A ≤ r → ∀ ν : Rows,
    retainedLinearisingLayerNorm ΩD (fun _ ↦ 1) ν ≤ r →
      ν = retainedConstraintRemainder ΩD U (A - retainedLinearisingHpi hG ΩD U J ν) → ν = C A

/-- Upstream's linearising map is one in this sense. -/
theorem _root_.CoreLean.WalkLocal.RetainedLinearisingPairAt.isLinearisingOn {Bd θ c₄ κ κ' : ℝ}
    {C : Forms → Rows} (h : RetainedLinearisingPairAt ΩD U (retainedLinearisingHpi hG ΩD U J)
      Bd θ c₄ κ κ' C) :
    IsLinearisingOn hG ΩD U J (retainedLinearisingRadius S.L c₄ κ κ' Bd) C where
  analytic := h.analytic
  solves := h.solves
  unique A hA _ hν hν' := (h.fixed A hA).unique ⟨hν, hν'⟩ (h.solves A hA)

/-- **The linearising map reads the base and the current near the support.** -/
theorem IsLinearisingOn.congr_base {r : ℝ} {C : Forms → Rows}
    (h : IsLinearisingOn hG ΩD U J r C) (hΩ : S.IsWide ΩD) (hm : 2 ≤ S.mM)
    (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
    (hU : ∀ i x, x ∈ nearD S (S.ef ⁻¹' ΩD) → U i x = U' i x)
    (hJ : ∀ i x, x ∈ nearD S (S.ef ⁻¹' ΩD) → J i x = J' i x) :
    IsLinearisingOn hG ΩD U' J' r C := by
  have hW := (retained_landau_wide_domain_conditions ΩD hΩ).1
  have hRM' : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by exact_mod_cast hRM
  have hUD (i x) (hx : x ∈ bondsOf (S.ef ⁻¹' ΩD) i) : U i x = U' i x :=
    hU i x (mem_nearD_of_mem hx.1)
  have hQ := Qseq_local' hRM' (hn_of_mM S hm)
    (fun x hx ↦ hW x x hx (by rw [dinf_self'']; omega)) hW fun i x hx hx' ↦ hUD i x ⟨hx, hx'⟩
  have hR := retained_continuation_remainder ΩD hΩ hm hRM U U' hUD hQ
  obtain ⟨-, -, -, -, -, hH, -⟩ := retained_pair_operator_locality hG ΩD U U' J J' hW hm hRM' hU hJ
  have hH' : retainedLinearisingHpi hG ΩD U J = retainedLinearisingHpi hG ΩD U' J' := by
    unfold retainedLinearisingHpi
    rw [hH]
  exact ⟨h.analytic, hR ▸ hH' ▸ h.solves, hR ▸ hH' ▸ h.unique⟩

variable (hG ΩD U J) in
/-- **The linearising map and the fixed point of a pair** `(U, J)` (Core, `prop:linearising`,
`prop:triple-fixed-points`(ii), `def:operator-triple`), for the ball of radius `a`: `C` is the
linearising map on a ball which contains the sums `A + B` of forms with
`‖A‖_{∞,*}, ‖B‖_{∞,*} ≤ a`, and `F(B, f)` is the only fixed point in the ball `‖A‖_{∞,*} ≤ a` of
the map `Φ₀(A) = -f + G̃Δ''B - G̃∇𝖵(A + B)`, for all forms `B`, `f` on the support with
`‖B‖_{∞,*} ≤ a`, `‖f‖_{∞,*} ≤ a / 4`.  With such a pair
`retainedNestedDirichletSolution hG ΩD U J C F μ f` is the function `𝓗(μ; f)` of the Core.

The clauses `preimage` and `weighted_derivative` of upstream's `RetainedLinearisingPairAt` are left
out, because they compare norms on the whole torus, on which two bases which agree near the support
may differ.  For the function `𝓗` nothing is lost: it does not depend on the choice of `C` and `F`
(`IsFixedPointPair.solution_eq`). -/
structure IsFixedPointPair (a : ℝ) (C : Forms → Rows) (F : Forms → Forms → Forms) : Prop where
  linearising : ∃ r, 2 * a < r ∧ IsLinearisingOn hG ΩD U J r C
  fixedPoint : RetainedNestedDirichletFixedPointData hG ΩD U J a C F

/-- The sum of two forms of the ball `‖·‖_{∞,*} ≤ a` lies in the ball of the linearising map. -/
theorem landauValueNorm_add_le_of_landauFieldNorm_le {a : ℝ}
    (hA : landauFieldNorm U (fun _ ↦ 1) A ≤ a) (hB : landauFieldNorm U (fun _ ↦ 1) B ≤ a) :
    landauValueNorm (fun _ ↦ 1) (-1) (A + B) ≤ 2 * a := by
  refine (le_max_left _ _).trans ((landauFieldNorm_add_le U _ (fun _ ↦ zero_le_one) A B).trans ?_)
  linarith

/-- **The pair of the linearising map and the fixed point reads the base and the currents near the
support.** -/
theorem IsFixedPointPair.congr_base {a : ℝ} {C : Forms → Rows} {F : Forms → Forms → Forms}
    (h : IsFixedPointPair hG ΩD U J a C F) (hΩ : S.IsWide ΩD) (hm : 2 ≤ S.mM)
    (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
    (hU : ∀ i x, x ∈ nearD S (S.ef ⁻¹' ΩD) → U i x = U' i x)
    (hJU : ∀ i x, x ∈ nearD S (S.ef ⁻¹' ΩD) →
      current (aC S) hG U i x = current (aC S) hG U' i x)
    (hJ : ∀ i x, x ∈ nearD S (S.ef ⁻¹' ΩD) → J i x = J' i x) :
    IsFixedPointPair hG ΩD U' J' a C F := by
  obtain ⟨⟨r, hr, hC⟩, hF⟩ := h
  refine ⟨⟨r, hr, hC.congr_base hΩ hm hRM hU hJ⟩, fun B f hB hf hnB hnf ↦ ?_⟩
  have hn {A : Forms} (hA : piF1 hG (S.ef ⁻¹' ΩD) A = A) :
      landauFieldNorm U (fun _ ↦ 1) A = landauFieldNorm U' (fun _ ↦ 1) A :=
    landauFieldNorm_congr_of_nearD hU hA _
  rw [← hn hB] at hnB
  rw [← hn hf] at hnf
  have hΦ {A : Forms} (hA : piF1 hG (S.ef ⁻¹' ΩD) A = A)
      (hnA : landauFieldNorm U (fun _ ↦ 1) A ≤ a) :=
    retainedNestedDirichletFixedMap_congr_of_nearD hΩ hm hRM hU hJU hJ (hC.analytic (A + B)
      ((landauValueNorm_add_le_of_landauFieldNorm_le hnA hnB).trans hr.le)) hA hB f
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hF B f hB hf hnB hnf
  refine ⟨h₁, (hn h₁).symm.trans_le h₂, (hΦ h₁ h₂).symm.trans h₃, fun A hA hnA hA' ↦ ?_⟩
  rw [← hn hA] at hnA
  exact h₄ A hA hnA ((hΦ hA hnA).trans hA')

/-- **Two linearising maps of a pair agree** on the smaller of their balls. -/
theorem IsLinearisingOn.eqOn {r r' : ℝ} {C C' : Forms → Rows} (h : IsLinearisingOn hG ΩD U J r C)
    (h' : IsLinearisingOn hG ΩD U J r' C') :
    Set.EqOn C C' {A | landauValueNorm (fun _ ↦ 1) (-1) A ≤ min r r'} := by
  intro A hA
  obtain ⟨hr, hr'⟩ := le_min_iff.1 (Set.mem_ofPred.1 hA)
  rcases le_total r r' with hrr | hrr
  · exact h'.unique A hr' _ ((h.solves A hr).1.trans hrr) (h.solves A hr).2
  · exact (h.unique A hr _ ((h'.solves A hr').1.trans hrr) (h'.solves A hr').2).symm

/-- **The function `𝓗(μ; f)` of a pair is well defined** (Core, `def:operator-triple`): it does not
depend on the linearising map and the fixed point from which it is formed, for `‖H₀μ‖_{∞,*} ≤ a`
and `‖f‖_{∞,*} ≤ a / 4`. -/
theorem IsFixedPointPair.solution_eq {a : ℝ} {C C' : Forms → Rows} {F F' : Forms → Forms → Forms}
    (h : IsFixedPointPair hG ΩD U J a C F) (h' : IsFixedPointPair hG ΩD U J a C' F')
    {μ : LBond S → Mat} {f : Forms} (hμ : landauFieldNorm U (fun _ ↦ 1) (dirichletH0 hG ΩD U μ) ≤ a)
    (hf : piF1 hG (S.ef ⁻¹' ΩD) f = f) (hfa : landauFieldNorm U (fun _ ↦ 1) f ≤ a / 4) :
    retainedNestedDirichletSolution hG ΩD U J C F μ f =
      retainedNestedDirichletSolution hG ΩD U J C' F' μ f := by
  obtain ⟨⟨r, hr, hC⟩, hF⟩ := h
  obtain ⟨⟨r', hr', hC'⟩, hF'⟩ := h'
  set B := dirichletH0 hG ΩD U μ with hB
  have hBs : piF1 hG (S.ef ⁻¹' ΩD) B = B := piF1_idem hG _ _
  obtain ⟨h₁, h₂, h₃, -⟩ := hF B f hBs hf hμ hfa
  have hlt := (landauValueNorm_add_le_of_landauFieldNorm_le h₂ hμ).trans_lt (lt_min hr hr')
  have hCC := hC.eqOn hC'
  have hgrad : retainedNestedDirichletGradient hG ΩD U J C (F B f + B) =
      retainedNestedDirichletGradient hG ΩD U J C' (F B f + B) := by
    have hl : F B f + B ∈ lieForms hG := by
      rw [show F B f + B = piF1 hG (S.ef ⁻¹' ΩD) (F B f + B) by rw [map_add, h₁, hBs]]
      exact QLieC.piF1_mem hG _ _
    unfold retainedNestedDirichletGradient retainedPotentialGradient
    refine congrArg _ (funext fun i ↦ funext fun x ↦ ?_)
    rw [Filter.EventuallyEq.fderiv_eq]
    have hcont : Continuous fun X : Lie ↦ landauValueNorm (S := S) (fun _ ↦ 1) (-1) X.val :=
      (continuous_landauValueNorm _ _).comp continuous_subtype_val
    filter_upwards [(isOpen_lt hcont continuous_const).mem_nhds
      (show landauValueNorm (S := S) (fun _ ↦ 1) (-1) (retainedLieProjection hG (F B f + B)).val <
        min r r' by rwa [retainedLieProjection_self hG ⟨_, hl⟩])] with X hX
    unfold retainedPotential
    simp only [Vpot, hCC (Set.mem_ofPred.2 (le_of_lt hX))]
  have hFF : F B f = F' B f := (hF' B f hBs hf hμ hfa).2.2.2 _ h₁ h₂ (by
    refine Eq.trans ?_ h₃
    unfold retainedNestedDirichletFixedMap
    rw [hgrad])
  unfold retainedNestedDirichletSolution retainedNestedDirichletTransform
  simp only [← hB, ← hFF, hCC hlt.le]

/-! ### Reblocked sequences -/

section Reblock

variable (S) {m : ℕ} (hm : m ≤ S.mM) (hC : RetainedBaseCells S m) (hG)

local notation "T" => retainedBaseReblock S m hm hC

/-- The lift `H₀` of the reblocked sequence is that of the sequence. -/
theorem dirichletH0_retainedBaseReblock :
    dirichletH0 (S := T) hG = dirichletH0 (S := S) hG := by
  funext ΩD U
  unfold dirichletH0
  rw [GsD_retainedBaseReblock]
  rfl

/-- The operator `G̃` of the reblocked sequence is that of the sequence. -/
theorem retainedSecondProjectedGreen_retainedBaseReblock :
    retainedSecondProjectedGreen (S := T) hG = retainedSecondProjectedGreen (S := S) hG := by
  funext ΩD U J
  unfold retainedSecondProjectedGreen
  rw [dirichletGc_retainedBaseReblock]
  rfl

/-- The lift `H` on the retained rows of the reblocked sequence is that of the sequence. -/
theorem retainedLinearisingHpi_retainedBaseReblock :
    retainedLinearisingHpi (S := T) hG = retainedLinearisingHpi (S := S) hG := by
  funext ΩD U J
  unfold retainedLinearisingHpi
  rw [dirichletHpi_retainedBaseReblock]
  rfl

/-- The potential of the reblocked sequence is that of the sequence. -/
theorem retainedPotential_retainedBaseReblock :
    retainedPotential (S := T) hG = retainedPotential (S := S) hG := by
  funext ΩD U J C
  unfold retainedPotential
  rw [retainedLinearisingHpi_retainedBaseReblock]
  rfl

/-- The map `Φ₀` of the reblocked sequence is that of the sequence. -/
theorem retainedNestedDirichletFixedMap_retainedBaseReblock :
    retainedNestedDirichletFixedMap (S := T) hG = retainedNestedDirichletFixedMap (S := S) hG := by
  funext ΩD U J C B f A
  unfold retainedNestedDirichletFixedMap retainedNestedDirichletGradient
  rw [retainedSecondProjectedGreen_retainedBaseReblock, dirichletDelta2_retainedBaseReblock,
    retainedPotential_retainedBaseReblock]
  rfl

/-- The function `𝓗` of the reblocked sequence is that of the sequence. -/
theorem retainedNestedDirichletSolution_retainedBaseReblock :
    retainedNestedDirichletSolution (S := T) hG = retainedNestedDirichletSolution (S := S) hG := by
  funext ΩD U J C F μ f
  unfold retainedNestedDirichletSolution retainedNestedDirichletTransform
  rw [dirichletH0_retainedBaseReblock, retainedLinearisingHpi_retainedBaseReblock]
  rfl

variable {S hG}

/-- **The pairs do not read the block size** of the sequence. -/
theorem IsFixedPointPair.of_retainedBaseReblock {a : ℝ} {C : Forms → Rows}
    {F : Forms → Forms → Forms} (h : IsFixedPointPair (S := T) hG ΩD U J a C F) :
    IsFixedPointPair (S := S) hG ΩD U J a C F := by
  obtain ⟨⟨r, hr, h₁, h₂, h₃⟩, hF⟩ := h
  rw [retainedLinearisingHpi_retainedBaseReblock] at h₂ h₃
  unfold RetainedNestedDirichletFixedPointData at hF
  rw [retainedNestedDirichletFixedMap_retainedBaseReblock] at hF
  exact ⟨⟨r, hr, h₁, h₂, h₃⟩, hF⟩

end Reblock

end CoreLean.RetainedVariational
