module

public import CoreLean.WilsonLoop.Proof.MarkedSize
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.PairNorm

/-!
# The size of a marked activity on two tori — [WL] `prop:torus-consistency`(iii)

The second step of the proof of [WL] `prop:torus-consistency`(iii): a marked activity is linear
in its factor `𝒳_M` (Core `lem:marked-activity`), so [WL] `prop:marked-size` holds for the norm
`𝒩` of `eq:pair-norm`, with `𝒩` of the members on its right side. In the first case of
`prop:marked-size` the polymer has no member, and its activity is the same on the two tori.

## Main definitions

* `FluctuationData.withMarked`: the same cut-offs, potentials and marked bonds with other marked
  factors, the data of the second torus.

## Main statements

* `IsActivityTermConstants.activity_activityRestrict_compContinuousMultilinearMap`: in case (b)
  the activity commutes with continuous linear maps of the product of the marked factors.
* `IsActivitySetting.withMarked_prod`: the setting of the pair of the marked factors.
* `norm_markedActivity_sub_le`: the difference of the two activities is bounded by the Core
  bound with the supremum of the difference of the two tensor products.
* `MarkedWord.PairTensorEstimates.exists_norm_markedActivity_pair_le` gives a common bound
  `α` for both activities and a bound `δ` for their difference, with `α + R δ` at most the
  bound of [WL] `eq:marked-size`. The methods `pairNorm_markedActivity_le` and
  `lp_pairNorm_markedActivity_le` give the estimates for `N` and `𝒩`.
* `MarkedWord.PairTensorEstimates.lp_pairNorm_markedActivity_le_of_domains` allows the partner
  to range over its own parameter domain. Only the comparison domain needs difference bounds.
  Use `MarkedWord.PairTensorEstimates.tensorEstimates_partner` to supply the partner's tensor
  estimates from the value and parity bounds on that domain.

## Implementation notes

The activity of the pair of marked factors, with values in `V × V`, has the two activities as
its projections (`activity_activityRestrict_compContinuousMultilinearMap` with `fst` and `snd`),
and the difference `fst - snd` is the activity of the difference of the two tensor products.
With `‖Y_i‖, ‖Y'_i‖ ≤ a_i` and `‖Y_i - Y'_i‖ ≤ d_i` the telescoping bound and
`Finset.prod_add_mul_sum_le_prod_add_mul` give `α + R δ ≤ q ∏ (a_i + R d_i)`: no factor `2`
is lost.

We assume a common local model for the polymer and its lift. The two settings use the same
grids, marked word, geometry, pairing, operators, cut-offs, potentials and marked bonds.
Only the marked values change. Both settings are supplied on the comparison domain.
For separate domains we also assume the partner setting on its own domain in the same
parameter space. The identification of the local data is expected from
the proof of [WL] `prop:torus-consistency`(iii), using Core `def:fluctuation-activities`,
`lem:activity-term` and `prop:activity-locality` on the embedded support.

## References

[WL] `prop:torus-consistency`, `prop:marked-size`, `eq:marked-size`, `eq:pair-norm`,
`lem:pair-norm`, `lem:tensor-members`; Core `lem:marked-activity`, `lem:activity-term`.
-/

@[expose] public section

noncomputable section

open Finset
open scoped NNReal ENNReal

namespace CoreLean.WilsonLoop

open Cubes

namespace IsActivityTermConstants

universe u

/-- **The activity of case (b) commutes with continuous linear maps of the product of the marked
factors** (Core `lem:marked-activity`, "linear in `𝒳_M`"): with the operators of case (b) on `Z`
restricted to the pairs read by the activity, `𝖧(Z)` with `L ∘ m` is `L` of `𝖧(Z)` with `m`. The
background case is `activity_compContinuousMultilinearMap`. -/
theorem activity_activityRestrict_compContinuousMultilinearMap
    {F W : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] [NormedAddCommGroup W] [NormedSpace ℂ W]
    {c : FibrePairing F W} {γf CB cA CA : ℝ}
    {T ι J P E' E'' : Type u} {E : J → Type u} [Fintype T] [DecidableEq T] [Fintype ι]
    [Fintype J] [NormedAddCommGroup P] [NormedSpace ℂ P] [∀ i, NormedAddCommGroup (E i)]
    [∀ i, NormedSpace ℂ (E i)] [∀ i, FiniteDimensional ℂ (E i)] [∀ i, MeasurableSpace (E i)]
    [∀ i, BorelSpace (E i)] [NormedAddCommGroup E'] [NormedSpace ℂ E'] [CompleteSpace E']
    [NormedAddCommGroup E''] [NormedSpace ℂ E''] [CompleteSpace E'']
    {n : ℕ} [NeZero n] {g G : CubeGrid n} {K : FluctuationGeometry T ι J g.Idx}
    {D : FluctuationData T F P ι J E} {m : ContinuousMultilinearMap ℂ E E'} {ν : Seminorm ℝ F}
    {𝓛 : Set P} {κ E₀ εV t κ₁ δI M Xsup : ℝ}
    {O : P → Finset g.Idx → (G.Idx → ℂ) → ConditioningOperators T W} {l : P} {Z : Finset G.Idx}
    (hc : IsActivityTermConstants.{u} c γf CB cA CA)
    (hS : IsActivitySetting K D m ν 𝓛 κ E₀ εV t κ₁ δI M Xsup cA CA)
    (hO : IsActivityOperatorsOn c K O Z κ₁ 𝓛 γf (cA / M ^ 4) CB) (hl : l ∈ 𝓛)
    (L : E' →L[ℂ] E'') :
    activity g G (activityRestrict g G Z
        (D.paramTerm K (L.compContinuousMultilinearMap m) c O l 0)) Z =
      L (activity g G (activityRestrict g G Z (D.paramTerm K m c O l 0)) Z) := by
  have ha := fun Z₀ ↦ hc.analyticOnNhd_activityRestrict_paramTerm hS hO hl Z₀
  rw [← activity_comp_comm L fun Z₀ _ ↦ ha Z₀ _]
  refine activity_congr_of_eqOn
    (fun Z₀ _ ↦ hc.analyticOnNhd_activityRestrict_paramTerm
      (hS.compContinuousMultilinearMap L) hO hl Z₀ _)
    (fun Z₀ _ ↦ (L.analyticOnNhd Set.univ).comp (ha Z₀ _) (Set.mapsTo_univ _ _))
    fun Z₀ hZ₀ s hs ↦ ?_
  simp only [activityRestrict_of_isActivityPair hZ₀]
  refine hc.paramTerm_compContinuousMultilinearMap hS hZ₀.nonempty sdiff_disjoint
    (hO Z₀ hZ₀) (CubeGrid.mk_mem_activityDomain.2 ⟨?_, hl⟩) L
  refine CubeGrid.mapsTo_piecewise_activityPolydisc_compl _ _ _ ?_
  exact CubeGrid.unitBox_subset_activityPolydisc_compl_of_neg_one_lt _ _
    (by linarith [hS.one_le_κ₁]) hs

end IsActivityTermConstants

/-- Replace just the marked values in the common local model assumed for the proof of
[WL] `prop:torus-consistency`(iii). The marked bonds, cut-offs and potentials stay fixed. -/
@[simps!]
def FluctuationData.withMarked {T F P ι J : Type*} {E E' : J → Type*}
    (D : FluctuationData T F P ι J E) (Y : (i : J) → P → (T → F) → E' i) :
    FluctuationData T F P ι J E' :=
  D.withMarks D.markedBonds Y

section Pair

variable {n : ℕ} [NeZero n] {g G : CubeGrid n}
  {F W : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] [NormedAddCommGroup W] [NormedSpace ℂ W]
  {T ι J P : Type} {E : J → Type} [Fintype T] [DecidableEq T] [Fintype ι] [Fintype J]
  [NormedAddCommGroup P] [NormedSpace ℂ P] [∀ i, NormedAddCommGroup (E i)]
  [∀ i, NormedSpace ℂ (E i)] [∀ i, FiniteDimensional ℂ (E i)] [∀ i, MeasurableSpace (E i)]
  [∀ i, BorelSpace (E i)] {K : FluctuationGeometry T ι J g.Idx}
  {D : FluctuationData T F P ι J E} {Y : (i : J) → P → (T → F) → E i} {c : FibrePairing F W}
  {O : P → Finset g.Idx → (G.Idx → ℂ) → ConditioningOperators T W} {l : P}
  {ν : Seminorm ℝ F} {𝓛 : Set P} {γf CB cA CA κ E₀ εV t κ₁ δI M₀ X X' δ : ℝ}

omit [NeZero n] [FiniteDimensional ℝ F] [BorelSpace F] [DecidableEq T]
  [∀ i, BorelSpace (E i)] in
/-- **The setting of the pair of marked factors**: if the data `D` and `D.withMarked Y` of the
two tori satisfy Core `lem:activity-term` with the tensor products of their marked factors, then
so do the data with the pairs of factors, with the pair of the two tensor products and the larger
of the two bounds. -/
theorem IsActivitySetting.withMarked_prod
    (h : IsActivitySetting K D (PiTensorProduct.tprodL ℂ) ν 𝓛 κ E₀ εV t κ₁ δI M₀ X cA CA)
    (h' : IsActivitySetting K (D.withMarked Y) (PiTensorProduct.tprodL ℂ) ν 𝓛 κ E₀ εV t κ₁ δI M₀
      X' cA CA) :
    IsActivitySetting K (D.withMarked fun i l A ↦ (D.marked i l A, Y i l A))
      (((PiTensorProduct.tprodL ℂ (E := E)).compContinuousLinearMap
          fun i ↦ ContinuousLinearMap.fst ℂ (E i) (E i)).prod
        ((PiTensorProduct.tprodL ℂ (E := E)).compContinuousLinearMap
          fun i ↦ ContinuousLinearMap.snd ℂ (E i) (E i)))
      ν 𝓛 κ E₀ εV t κ₁ δI M₀ (max X X') cA CA := by
  have hd := h.isData
  have hd' := h'.isData
  exact { h with
    isData := { hd with
      measurable_marked := fun i l hl ↦ (hd.measurable_marked i l hl).prodMk
        (hd'.measurable_marked i l hl)
      marked_congr := fun i l A A' e ↦ Prod.ext (hd.marked_congr i l A A' e)
        (hd'.marked_congr i l A A' e)
      differentiableOn_marked := fun i A e ↦ (hd.differentiableOn_marked i A e).prodMk
        (hd'.differentiableOn_marked i A e)
      bounded_marked := fun i ↦ by
        obtain ⟨C, hC⟩ := hd.bounded_marked i
        obtain ⟨C', hC'⟩ := hd'.bounded_marked i
        exact ⟨max C C', fun l hl A e ↦ max_le_max (hC l hl A e) (hC' l hl A e)⟩ }
    isMarkedOn := h.isMarkedOn
    norm_marked_le := fun l hl A e ↦ max_le_max (h.norm_marked_le l hl A e)
      (h'.norm_marked_le l hl A e) }

/-- **The difference of the marked activities of two tori** ([WL] `prop:torus-consistency`(iii),
second step). In the assumed common local model the activity is linear in its factor `𝒳_M`
(Core `lem:marked-activity`), so the difference of the two activities is the activity of the
difference of the two tensor products. Core `lem:marked-activity` applies with a bound `δ`
on this difference below the threshold. -/
theorem norm_markedActivity_sub_le {M : Finset G.Idx}
    (hc : IsActivityTermConstants.{0} c γf CB cA CA)
    (h : IsActivitySetting K D (PiTensorProduct.tprodL ℂ) ν 𝓛 κ E₀ εV t κ₁ δI M₀ X cA CA)
    (h' : IsActivitySetting K (D.withMarked Y) (PiTensorProduct.tprodL ℂ) ν 𝓛 κ E₀ εV t κ₁ δI M₀
      X' cA CA)
    (hO : IsActivityOperatorsOn c K O M κ₁ 𝓛 γf (cA / M₀ ^ 4) CB)
    (hA : IsActivitySumSetting g G K κ κ₁)
    (hε : 324 * markedActivityConstant 0 ((G.side / g.side : ℕ) : ℝ) M₀ κ E₀ εV cA
      (cutoffWeight cA M₀ t) ≤ 1)
    (hl : l ∈ 𝓛)
    (hδ : ∀ l ∈ 𝓛, ∀ A : T → F,
      (∀ i : marksIn (K.markedCover g G) M, ∀ b ∈ D.markedBonds i, ν (A b) < t) →
      ‖(PiTensorProduct.tprodL ℂ fun i : marksIn (K.markedCover g G) M ↦ D.marked i l A) -
        PiTensorProduct.tprodL ℂ fun i : marksIn (K.markedCover g G) M ↦ Y i l A‖ ≤ δ) :
    ‖D.markedActivity K c O l M - (D.withMarked Y).markedActivity K c O l M‖ ≤
      K.markedActivityBound g G (marksIn (K.markedCover g G) M) 0 κ δ M := by
  set s := marksIn (K.markedCover g G) M
  let V := PiTensorProduct ℂ fun i : s ↦ E i
  have : CompleteSpace V := FiniteDimensional.completeSpace ℂ _
  let m₁ := (PiTensorProduct.tprodL ℂ (E := fun i : s ↦ E i)).compContinuousLinearMap
    fun i ↦ ContinuousLinearMap.fst ℂ (E i) (E i)
  let m₂ := (PiTensorProduct.tprodL ℂ (E := fun i : s ↦ E i)).compContinuousLinearMap
    fun i ↦ ContinuousLinearMap.snd ℂ (E i) (E i)
  obtain ⟨_, hS⟩ := (h.withMarked_prod h').exists_comapMarks (Subtype.val : s → J) (m₁.prod m₂)
  have hL (L : V × V →L[ℂ] V) := hc.activity_activityRestrict_compContinuousMultilinearMap hS
    (hO.comapMarks Subtype.val) hl L
  have h₁ : D.markedActivity K c O l M = ContinuousLinearMap.fst ℂ V V _ :=
    hL (ContinuousLinearMap.fst ℂ V V)
  have h₂ : (D.withMarked Y).markedActivity K c O l M = ContinuousLinearMap.snd ℂ V V _ :=
    hL (ContinuousLinearMap.snd ℂ V V)
  rw [h₁, h₂, ← sub_apply, ← hL]
  exact hc.norm_activity_activityRestrict_restrictParamTerm_le_marked (h.withMarked_prod h') hO hA
    hδ hε hl

/-- **Core `lem:marked-activity` with a bound on each marked factor**: the projective norm of an
elementary tensor is at most the product of the norms of its factors, so bounds `a i` of the
marked factors below the threshold give the Core bound with `∏ a i`. -/
theorem norm_markedActivity_le_prod {M : Finset G.Idx} {a : J → ℝ}
    (hc : IsActivityTermConstants.{0} c γf CB cA CA)
    (h : IsActivitySetting K D (PiTensorProduct.tprodL ℂ) ν 𝓛 κ E₀ εV t κ₁ δI M₀ X cA CA)
    (hO : IsActivityOperatorsOn c K O M κ₁ 𝓛 γf (cA / M₀ ^ 4) CB)
    (hA : IsActivitySumSetting g G K κ κ₁)
    (hε : 324 * markedActivityConstant 0 ((G.side / g.side : ℕ) : ℝ) M₀ κ E₀ εV cA
      (cutoffWeight cA M₀ t) ≤ 1)
    (hl : l ∈ 𝓛)
    (ha : ∀ l ∈ 𝓛, ∀ A : T → F,
      (∀ i : marksIn (K.markedCover g G) M, ∀ b ∈ D.markedBonds i, ν (A b) < t) →
      ∀ i : marksIn (K.markedCover g G) M, ‖D.marked i l A‖ ≤ a i) :
    ‖D.markedActivity K c O l M‖ ≤
      K.markedActivityBound g G (marksIn (K.markedCover g G) M) 0 κ
        (∏ i ∈ marksIn (K.markedCover g G) M, a i) M := by
  refine hc.norm_activity_activityRestrict_restrictParamTerm_le_marked h hO hA
    (fun l hl A hA' ↦ ?_) hε hl
  refine (PiTensorProduct.projectiveSeminorm_tprod_le (𝕜 := ℂ) _).trans ?_
  exact (prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ ha l hl A hA' i).trans_eq
    (prod_coe_sort _ a)

namespace MarkedWord

variable {U : Type*} [DecidableEq U] {w : MarkedWord g J U} {s : Finset J} {p : MarkedScales}
  {κ₁' r r' e : ℝ} {R : ℝ≥0} {B : U → ℝ} {a d : J → ℝ}

namespace PairTensorEstimates

omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] [DecidableEq T]
  [Fintype ι] [Fintype J] [NormedAddCommGroup P] [NormedSpace ℂ P]
  [∀ i, FiniteDimensional ℂ (E i)] [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)] in
/-- The partner's tensor estimates for [WL] `prop:marked-size` on its own domain `V`.
The joint budget of `prop:torus-consistency`(iii) suffices given the value bounds on `V`
and the one-component parity bounds, assumed here (expected from `lem:tensor-size`,
`lem:tensor-members` and `lem:tensor-parity`). No difference bound on `V` is needed. -/
theorem tensorEstimates_partner {V : Set P}
    (hpair : w.PairTensorEstimates s K D Y ν 𝓛 t κ₁ r r' e B R a d)
    (hVa : ∀ i ∈ s, ∀ l ∈ V, ∀ A : T → F, (∀ b ∈ D.markedBonds i, ν (A b) < t) →
      ‖Y i l A‖ ≤ a i)
    (hpar : w.touched s = ∅ ∧ w.componentCount s = 1 →
      ∀ l ∈ V, ∀ A : T → F, (∀ b ∈ K.bondsIn (K.markedUnion s), ν (A b) < t) →
        ‖evenPart (fun A ↦ PiTensorProduct.tprodL ℂ fun i : s ↦ Y i l A) A‖ ≤
          e * Real.exp (-(κ₁ - 3) * w.cubeCount s) ∧
        ‖oddPart (fun A ↦ PiTensorProduct.tprodL ℂ fun i : s ↦ Y i l A) A‖ ≤
          (r + e) * Real.exp (-(κ₁ - 3) * w.cubeCount s)) :
    w.TensorEstimates s K (D.withMarked Y) ν V t κ₁ r r' e B where
  support_eq := hpair.support_eq
  nonneg := hpair.nonneg
  le := hpair.le
  even_nonneg := hpair.even_nonneg
  member_nonneg := hpair.member_nonneg
  group i hi l hl A hA :=
    (hVa i hi l hl A hA).trans ((le_add_of_nonneg_right
      (mul_nonneg R.coe_nonneg (hpair.diff_nonneg i))).trans (hpair.budget i hi))
  parity := hpar

variable {M : Finset G.Idx}
  (hpair : w.PairTensorEstimates s K D Y ν 𝓛 p.t κ₁' r r' e B R a d)
  (hc : IsActivityTermConstants.{0} c γf CB p.cA CA)
  (h : IsActivitySetting K D (PiTensorProduct.tprodL ℂ) ν 𝓛 p.κ p.E₀ p.εV p.t
    (4 * p.κ) δI p.M X p.cA CA)
  (h' : IsActivitySetting K (D.withMarked Y) (PiTensorProduct.tprodL ℂ) ν 𝓛 p.κ p.E₀ p.εV p.t
    (4 * p.κ) δI p.M X' p.cA CA)
  (hO : IsActivityOperatorsOn c K O M (4 * p.κ) 𝓛 γf (p.cA / p.M ^ 4) CB)
  (hA : IsActivitySumSetting g G K p.κ (4 * p.κ))
  (hp : p.DataConditions (G.side / g.side)) (hχ : D.IsEvenCutoffs)
  (hM : IsInternallyMarked (K.markedCover g G) M)
  (hs : s = marksIn (K.markedCover g G) M)

include hpair hc h h' hO hA hp hχ hM hs

/-- In [WL] `prop:torus-consistency`(iii), choose the bounds on the comparison domain
before specifying the partner domain. The same `α` works on any domain where the partner
satisfies the one-torus hypotheses of `prop:marked-size` and the same factor bounds `a i`. -/
private theorem exists_norm_markedActivity_pair_le_and_partner :
    ∃ α δ : ℝ, 0 ≤ α ∧ 0 ≤ δ ∧
      (∀ l ∈ 𝓛, ‖D.markedActivity K c O l M‖ ≤ α ∧
        ‖(D.withMarked Y).markedActivity K c O l M‖ ≤ α ∧
        ‖D.markedActivity K c O l M - (D.withMarked Y).markedActivity K c O l M‖ ≤ δ) ∧
      (∀ {V : Set P} {Xv : ℝ},
        IsActivitySetting K (D.withMarked Y) (PiTensorProduct.tprodL ℂ) ν V p.κ p.E₀ p.εV p.t
          (4 * p.κ) δI p.M Xv p.cA CA →
        IsActivityOperatorsOn c K O M (4 * p.κ) V γf (p.cA / p.M ^ 4) CB →
        w.TensorEstimates s K (D.withMarked Y) ν V p.t κ₁' r r' e B →
        (∀ i ∈ s, ∀ l ∈ V, ∀ A : T → F, (∀ b ∈ D.markedBonds i, ν (A b) < p.t) →
          ‖Y i l A‖ ≤ a i) →
        ∀ l ∈ V, ‖(D.withMarked Y).markedActivity K c O l M‖ ≤ α) ∧
      α + R * δ ≤ w.markedAmplitude s (p.singleAmplitude (G.side / g.side) r e) r r' *
        Real.exp (-(κ₁' - 3 - supportCost (G.side / g.side) p.κ) * w.cubeCount s) *
        Real.exp (-(p.κ / 360) * #M) * ∏ u ∈ w.touched s, B u := by
  obtain ⟨hY, ha0, hd0, ha, had, hmem⟩ := hpair
  classical
  subst s
  set s := marksIn (K.markedCover g G) M with hsdef
  set L := G.side / g.side
  have hL : 1 ≤ L := le_trans (by norm_num : 1 ≤ 49) hA.le_ratio
  have hk := _root_.CoreLean.PolymerGrid.kappa2_nonneg.trans h.kappa2_le
  have hε := hp.marked_le hL hc.cA_pos h.M_pos (θ := 0) (by norm_num)
  have hle : p.εV ≤ p.ceiling L := by linarith [hp.three_mul_le.1, hp.small, h.εV_pos]
  have hC := p.ceiling_le hL h.M_pos hc.cA_pos h.E₀_pos.le hk
  have h₁ := h.mono_εV hle hC
  have h₂ := h'.mono_εV hle hC
  set S := ∑ i : s, ∏ j : s, if j = i then d i else a j
  have hS : 0 ≤ S := sum_nonneg fun i _ ↦ prod_nonneg fun j _ ↦ by
    split_ifs
    exacts [hd0 i, ha0 j]
  have hdiff (l) (hl : l ∈ 𝓛) (A : T → F)
      (hA' : ∀ i : s, ∀ b ∈ D.markedBonds i, ν (A b) < p.t) :
      ‖(PiTensorProduct.tprodL ℂ fun i : s ↦ D.marked i l A) -
        PiTensorProduct.tprodL ℂ fun i : s ↦ Y i l A‖ ≤ S :=
    ((PiTensorProduct.tprodL ℂ (E := fun i : s ↦ E i)).norm_image_sub_le_of_le
      (a := fun i ↦ a i) (d := fun i ↦ d i) (fun i ↦ (ha i i.2 l hl A (hA' i)).1)
      (fun i ↦ (ha i i.2 l hl A (hA' i)).2.1) fun i ↦ (ha i i.2 l hl A (hA' i)).2.2).trans
      (mul_le_of_le_one_left hS (PiTensorProduct.opNorm_tprodL_le ℂ _))
  have hsub (l) (hl : l ∈ 𝓛) :=
    (norm_markedActivity_sub_le hc h₁ h₂ hO hA hε hl hdiff).trans
      (markedActivityBound_le hY.support_eq hM hk (by norm_num) hS)
  by_cases h1 : w.touched s = ∅ ∧ w.componentCount s = 1
  · -- One component without members: the activities agree on the comparison domain.
    have hz : S = 0 := sum_eq_zero fun i hi ↦ prod_eq_zero hi (by
      rw [ite_eq_left rfl]
      exact hmem i i.2 (subset_empty.1 (h1.1 ▸ subset_biUnion_of_mem w.members i.2)))
    have hD (l) (hl : l ∈ 𝓛) := norm_markedActivity_le hc h hO hA hp hχ hl hM hsdef hY
    have he (l) (hl : l ∈ 𝓛) :
        D.markedActivity K c O l M = (D.withMarked Y).markedActivity K c O l M := by
      refine sub_eq_zero.1 (norm_le_zero_iff.1 ((hsub l hl).trans_eq ?_))
      rw [hz, zero_mul, zero_mul]
    have ham := w.markedAmplitude_nonneg s hp h.εV_pos hY.nonneg hY.le hY.even_nonneg
    refine ⟨_, 0, mul_nonneg (by positivity) (prod_nonneg fun u _ ↦ hY.member_nonneg u), le_rfl,
      fun l hl ↦ ⟨hD l hl, he l hl ▸ hD l hl, by rw [he l hl, sub_self, norm_zero]⟩,
      ?_, by rw [mul_zero, add_zero]⟩
    -- At other arguments use the partner's own parity estimate.
    intro V Xv hV hOV hVY _ l hl
    exact norm_markedActivity_le hc hV hOV hA hp hχ hl hM hsdef hVY
  · set q := Real.exp (supportCost L p.κ * w.cubeCount s) * Real.exp (-(p.κ / 360) * #M)
    have hP : 0 ≤ ∏ i ∈ s, a i := prod_nonneg fun i _ ↦ ha0 i
    have hq : 0 ≤ q := by positivity
    -- The same product bound applies on either domain, independently of the difference.
    have hvalue {D' : FluctuationData T F P ι J E} {V : Set P} {Xv : ℝ}
        (hV : IsActivitySetting K D' (PiTensorProduct.tprodL ℂ) ν V p.κ p.E₀ p.εV p.t
          (4 * p.κ) δI p.M Xv p.cA CA)
        (hOV : IsActivityOperatorsOn c K O M (4 * p.κ) V γf (p.cA / p.M ^ 4) CB)
        (hVa : ∀ i ∈ s, ∀ l ∈ V, ∀ A : T → F, (∀ b ∈ D'.markedBonds i, ν (A b) < p.t) →
          ‖D'.marked i l A‖ ≤ a i) (l) (hl : l ∈ V) :
        ‖D'.markedActivity K c O l M‖ ≤ (∏ i ∈ s, a i) * q :=
      (norm_markedActivity_le_prod hc (hV.mono_εV hle hC) hOV hA hε hl fun l hl A hA' i ↦
        hVa i i.2 l hl A (hA' i)).trans
        ((markedActivityBound_le hY.support_eq hM hk (by norm_num) hP).trans_eq (mul_assoc _ _ _))
    refine ⟨(∏ i ∈ s, a i) * q, S * q, mul_nonneg hP hq, mul_nonneg hS hq,
      fun l hl ↦ ⟨?_, ?_, (hsub l hl).trans_eq (mul_assoc _ _ _)⟩,
      fun hV hOV _ hVa ↦ hvalue hV hOV hVa, ?_⟩
    · exact hvalue h hO (fun i hi l hl A hA' ↦ (ha i hi l hl A hA').1) l hl
    · exact hvalue h' hO (fun i hi l hl A hA' ↦ (ha i hi l hl A hA').2.1) l hl
    · rw [← mul_assoc (R : ℝ), ← add_mul]
      -- No factor is lost: `∏ a_i + R Σ_i d_i ∏_(j ≠ i) a_j ≤ ∏ (a_i + R d_i)`.
      have hsum := prod_add_mul_sum_le_prod_add_mul univ (fun (i : s) _ ↦ ha0 i)
        (fun i _ ↦ hd0 i) R.coe_nonneg
      rw [prod_coe_sort s a, prod_coe_sort s fun j ↦ a j + R * d j] at hsum
      have hprod : (∏ i ∈ s, a i) + R * S ≤
          (if w.touched s = ∅ then r else r') ^ w.componentCount s *
            Real.exp (-(κ₁' - 3) * w.cubeCount s) * ∏ u ∈ w.touched s, B u :=
        hsum.trans (prod_groupBound_le hY.nonneg hY.le hY.member_nonneg
          (fun i _ ↦ add_nonneg (ha0 i) (mul_nonneg R.coe_nonneg (hd0 i))) had)
      refine (mul_le_mul_of_nonneg_right hprod hq).trans_eq ?_
      rw [markedAmplitude, ite_eq_right h1,
        show -(κ₁' - 3 - supportCost L p.κ) * (w.cubeCount s : ℝ) =
          -(κ₁' - 3) * w.cubeCount s + supportCost L p.κ * w.cubeCount s by ring, Real.exp_add]
      ring

/-- **[WL] `prop:marked-size` for two tori** in the proof of `prop:torus-consistency`(iii).
In the assumed common local model, the uniform group bounds in `PairTensorEstimates` give
a common bound `α` for the two marked activities and a bound `δ` for their difference.
Both bounds hold for every `l ∈ 𝓛`, and `α + R δ` satisfies `eq:marked-size` with the
member bounds `B`. -/
theorem exists_norm_markedActivity_pair_le :
    ∃ α δ : ℝ, 0 ≤ α ∧ 0 ≤ δ ∧
      (∀ l ∈ 𝓛, ‖D.markedActivity K c O l M‖ ≤ α ∧
        ‖(D.withMarked Y).markedActivity K c O l M‖ ≤ α ∧
        ‖D.markedActivity K c O l M - (D.withMarked Y).markedActivity K c O l M‖ ≤ δ) ∧
      α + R * δ ≤ w.markedAmplitude s (p.singleAmplitude (G.side / g.side) r e) r r' *
        Real.exp (-(κ₁' - 3 - supportCost (G.side / g.side) p.κ) * w.cubeCount s) *
        Real.exp (-(p.κ / 360) * #M) * ∏ u ∈ w.touched s, B u := by
  obtain ⟨α, δ, hα, hδ, hb, -, hle⟩ :=
    hpair.exists_norm_markedActivity_pair_le_and_partner hc h h' hO hA hp hχ hM hs
  exact ⟨α, δ, hα, hδ, hb, hle⟩

/-- The bound of [WL] `prop:marked-size` for the pointwise norm `N` of `lem:pair-norm`
at one evaluation in the assumed common local model. -/
theorem pairNorm_markedActivity_le (hl : l ∈ 𝓛) :
    pairNorm ℂ R (D.markedActivity K c O l M, (D.withMarked Y).markedActivity K c O l M) ≤
      w.markedAmplitude s (p.singleAmplitude (G.side / g.side) r e) r r' *
        Real.exp (-(κ₁' - 3 - supportCost (G.side / g.side) p.κ) * w.cubeCount s) *
        Real.exp (-(p.κ / 360) * #M) * ∏ u ∈ w.touched s, B u := by
  obtain ⟨α, δ, -, -, hb, hle⟩ :=
    hpair.exists_norm_markedActivity_pair_le hc h h' hO hA hp hχ hM hs
  obtain ⟨h₁, h₂, h₃⟩ := hb l hl
  exact (pairNorm_le_add_mul (𝕜 := ℂ) R h₁ h₂ h₃).trans hle

/-- The bound of [WL] `prop:marked-size` for `𝒩` of `eq:pair-norm` in the assumed common
local model. Take the two suprema on their own domains and compare along `ε`, where
`x' (ε z) = x z`. The input difference estimate holds on all of `𝓛`. -/
theorem lp_pairNorm_markedActivity_le
    {Z Z' : Type*} {ε : Z → Z'} {x : Z → P} {x' : Z' → P} (hx : ∀ z, x z ∈ 𝓛)
    (hx' : ∀ z', x' z' ∈ 𝓛) (hxε : ∀ z, x' (ε z) = x z)
    {f : lp (fun _ : Z ↦ PiTensorProduct ℂ fun i : marksIn (K.markedCover g G) M ↦ E i) ∞}
    {f' : lp (fun _ : Z' ↦ PiTensorProduct ℂ fun i : marksIn (K.markedCover g G) M ↦ E i) ∞}
    (hf : ∀ z, f z = D.markedActivity K c O (x z) M)
    (hf' : ∀ z', f' z' = (D.withMarked Y).markedActivity K c O (x' z') M) :
    lp.pairNorm ℂ R ε (f, f') ≤
      w.markedAmplitude s (p.singleAmplitude (G.side / g.side) r e) r r' *
        Real.exp (-(κ₁' - 3 - supportCost (G.side / g.side) p.κ) * w.cubeCount s) *
        Real.exp (-(p.κ / 360) * #M) * ∏ u ∈ w.touched s, B u := by
  obtain ⟨α, δ, hα, hδ, hb, hle⟩ :=
    hpair.exists_norm_markedActivity_pair_le hc h h' hO hA hp hχ hM hs
  refine (lp.pairNorm_le_add_mul ℂ R hα hδ (fun z ↦ ?_) (fun z' ↦ ?_) fun z ↦ ?_).trans hle
  · exact hf z ▸ (hb _ (hx z)).1
  · exact hf' z' ▸ (hb _ (hx' z')).2.1
  · rw [hf, hf', hxε]
    exact (hb _ (hx z)).2.2

/-- **[WL] `eq:marked-size` in the norm `𝒩` on separate domains** (`prop:torus-consistency`(iii),
`eq:pair-norm`). Take the two suprema over `Z` and `Z'` respectively, comparing along `ε`.
The pair estimates hold throughout `𝓛`. The first marked factors need no bounds on `V`
outside `𝓛`.

We assume the common local model and the agreement of parameters along the lift, as expected
from the proof of `prop:torus-consistency`(iii). The activity and scale conditions, even
cut-offs and tensor estimates with the given ratios and parity amplitudes are assumed here
as in `prop:marked-size`. On `V` we assume the same bounds `a i` for the partner as in the
joint budget of `PairTensorEstimates` (expected from `lem:tensor-size`, `lem:tensor-members`
and `lem:pair-norm`). -/
theorem lp_pairNorm_markedActivity_le_of_domains {V : Set P} {Xv : ℝ}
    (hV : IsActivitySetting K (D.withMarked Y) (PiTensorProduct.tprodL ℂ) ν V p.κ p.E₀ p.εV p.t
      (4 * p.κ) δI p.M Xv p.cA CA)
    (hOV : IsActivityOperatorsOn c K O M (4 * p.κ) V γf (p.cA / p.M ^ 4) CB)
    (hVY : w.TensorEstimates s K (D.withMarked Y) ν V p.t κ₁' r r' e B)
    (hVa : ∀ i ∈ s, ∀ l ∈ V, ∀ A : T → F, (∀ b ∈ D.markedBonds i, ν (A b) < p.t) →
      ‖Y i l A‖ ≤ a i)
    {Z Z' : Type*} {ε : Z → Z'} {x : Z → P} {x' : Z' → P} (hx : ∀ z, x z ∈ 𝓛)
    (hx' : ∀ z', x' z' ∈ V) (hxε : ∀ z, x' (ε z) = x z)
    {f : lp (fun _ : Z ↦ PiTensorProduct ℂ fun i : marksIn (K.markedCover g G) M ↦ E i) ∞}
    {f' : lp (fun _ : Z' ↦ PiTensorProduct ℂ fun i : marksIn (K.markedCover g G) M ↦ E i) ∞}
    (hf : ∀ z, f z = D.markedActivity K c O (x z) M)
    (hf' : ∀ z', f' z' = (D.withMarked Y).markedActivity K c O (x' z') M) :
    lp.pairNorm ℂ R ε (f, f') ≤
      w.markedAmplitude s (p.singleAmplitude (G.side / g.side) r e) r r' *
        Real.exp (-(κ₁' - 3 - supportCost (G.side / g.side) p.κ) * w.cubeCount s) *
        Real.exp (-(p.κ / 360) * #M) * ∏ u ∈ w.touched s, B u := by
  obtain ⟨α, δ, hα, hδ, hb, hpartner, hle⟩ :=
    hpair.exists_norm_markedActivity_pair_le_and_partner hc h h' hO hA hp hχ hM hs
  refine (lp.pairNorm_le_add_mul ℂ R hα hδ (fun z ↦ ?_) (fun z' ↦ ?_) fun z ↦ ?_).trans hle
  · exact hf z ▸ (hb _ (hx z)).1
  · rw [hf']
    exact hpartner hV hOV hVY hVa _ (hx' z')
  · rw [hf, hf', hxε]
    exact (hb _ (hx z)).2.2

end PairTensorEstimates

/-- [WL] `prop:marked-size` as in `PairTensorEstimates.exists_norm_markedActivity_pair_le`,
with the tensor hypotheses supplied separately. -/
@[deprecated PairTensorEstimates.exists_norm_markedActivity_pair_le +typeChanged
  (since := "2027-01-02")]
theorem exists_norm_markedActivity_pair_le {M : Finset G.Idx}
    (hc : IsActivityTermConstants.{0} c γf CB p.cA CA)
    (h : IsActivitySetting K D (PiTensorProduct.tprodL ℂ) ν 𝓛 p.κ p.E₀ p.εV p.t
      (4 * p.κ) δI p.M X p.cA CA)
    (h' : IsActivitySetting K (D.withMarked Y) (PiTensorProduct.tprodL ℂ) ν 𝓛 p.κ p.E₀ p.εV p.t
      (4 * p.κ) δI p.M X' p.cA CA)
    (hO : IsActivityOperatorsOn c K O M (4 * p.κ) 𝓛 γf (p.cA / p.M ^ 4) CB)
    (hA : IsActivitySumSetting g G K p.κ (4 * p.κ))
    (hp : p.DataConditions (G.side / g.side)) (hχ : D.IsEvenCutoffs)
    (hM : IsInternallyMarked (K.markedCover g G) M)
    (hs : s = marksIn (K.markedCover g G) M)
    (hY : w.TensorEstimates s K D ν 𝓛 p.t κ₁' r r' e B)
    (ha0 : ∀ i, 0 ≤ a i) (hd0 : ∀ i, 0 ≤ d i)
    (ha : ∀ i ∈ s, ∀ l ∈ 𝓛, ∀ A : T → F, (∀ b ∈ D.markedBonds i, ν (A b) < p.t) →
      ‖D.marked i l A‖ ≤ a i ∧ ‖Y i l A‖ ≤ a i ∧ ‖D.marked i l A - Y i l A‖ ≤ d i)
    (had : ∀ i ∈ s, a i + R * d i ≤ (if w.members i = ∅ then r else r') ^ #(w.parts i) *
      Real.exp (-(κ₁' - 3) * #(w.cubes i)) * ∏ u ∈ w.members i, B u)
    (hmem : ∀ i ∈ s, w.members i = ∅ → d i = 0) :
    ∃ α δ : ℝ, 0 ≤ α ∧ 0 ≤ δ ∧
      (∀ l ∈ 𝓛, ‖D.markedActivity K c O l M‖ ≤ α ∧
        ‖(D.withMarked Y).markedActivity K c O l M‖ ≤ α ∧
        ‖D.markedActivity K c O l M - (D.withMarked Y).markedActivity K c O l M‖ ≤ δ) ∧
      α + R * δ ≤ w.markedAmplitude s (p.singleAmplitude (G.side / g.side) r e) r r' *
        Real.exp (-(κ₁' - 3 - supportCost (G.side / g.side) p.κ) * w.cubeCount s) *
        Real.exp (-(p.κ / 360) * #M) * ∏ u ∈ w.touched s, B u :=
  PairTensorEstimates.exists_norm_markedActivity_pair_le (.mk hY ha0 hd0 ha had hmem)
    hc h h' hO hA hp hχ hM hs

/-- **[WL] `prop:marked-size` for two tori in the norm `N`** of `lem:pair-norm` at one evaluation
`l ∈ 𝓛`, under the hypotheses of `exists_norm_markedActivity_pair_le`. -/
@[deprecated PairTensorEstimates.pairNorm_markedActivity_le +typeChanged (since := "2027-01-02")]
theorem pairNorm_markedActivity_le {M : Finset G.Idx}
    (hc : IsActivityTermConstants.{0} c γf CB p.cA CA)
    (h : IsActivitySetting K D (PiTensorProduct.tprodL ℂ) ν 𝓛 p.κ p.E₀ p.εV p.t
      (4 * p.κ) δI p.M X p.cA CA)
    (h' : IsActivitySetting K (D.withMarked Y) (PiTensorProduct.tprodL ℂ) ν 𝓛 p.κ p.E₀ p.εV p.t
      (4 * p.κ) δI p.M X' p.cA CA)
    (hO : IsActivityOperatorsOn c K O M (4 * p.κ) 𝓛 γf (p.cA / p.M ^ 4) CB)
    (hA : IsActivitySumSetting g G K p.κ (4 * p.κ))
    (hp : p.DataConditions (G.side / g.side)) (hχ : D.IsEvenCutoffs)
    (hM : IsInternallyMarked (K.markedCover g G) M)
    (hs : s = marksIn (K.markedCover g G) M)
    (hY : w.TensorEstimates s K D ν 𝓛 p.t κ₁' r r' e B)
    (ha0 : ∀ i, 0 ≤ a i) (hd0 : ∀ i, 0 ≤ d i)
    (ha : ∀ i ∈ s, ∀ l ∈ 𝓛, ∀ A : T → F, (∀ b ∈ D.markedBonds i, ν (A b) < p.t) →
      ‖D.marked i l A‖ ≤ a i ∧ ‖Y i l A‖ ≤ a i ∧ ‖D.marked i l A - Y i l A‖ ≤ d i)
    (had : ∀ i ∈ s, a i + R * d i ≤ (if w.members i = ∅ then r else r') ^ #(w.parts i) *
      Real.exp (-(κ₁' - 3) * #(w.cubes i)) * ∏ u ∈ w.members i, B u)
    (hmem : ∀ i ∈ s, w.members i = ∅ → d i = 0) (hl : l ∈ 𝓛) :
    pairNorm ℂ R (D.markedActivity K c O l M, (D.withMarked Y).markedActivity K c O l M) ≤
      w.markedAmplitude s (p.singleAmplitude (G.side / g.side) r e) r r' *
        Real.exp (-(κ₁' - 3 - supportCost (G.side / g.side) p.κ) * w.cubeCount s) *
        Real.exp (-(p.κ / 360) * #M) * ∏ u ∈ w.touched s, B u :=
  PairTensorEstimates.pairNorm_markedActivity_le (.mk hY ha0 hd0 ha had hmem)
    hc h h' hO hA hp hχ hM hs hl

/-- **[WL] `prop:marked-size` for two tori in the norm `𝒩`** of `eq:pair-norm`: bounded families
`f` and `f'` of the marked activities at the evaluations `x z` and `x' z'` of the two tori,
compared along `ε` with `x' (ε z) = x z`, under the hypotheses of
`exists_norm_markedActivity_pair_le`. The two suprema and the supremum of the difference are
taken separately. -/
@[deprecated PairTensorEstimates.lp_pairNorm_markedActivity_le +typeChanged
  (since := "2027-01-02")]
theorem lp_pairNorm_markedActivity_le {M : Finset G.Idx}
    (hc : IsActivityTermConstants.{0} c γf CB p.cA CA)
    (h : IsActivitySetting K D (PiTensorProduct.tprodL ℂ) ν 𝓛 p.κ p.E₀ p.εV p.t
      (4 * p.κ) δI p.M X p.cA CA)
    (h' : IsActivitySetting K (D.withMarked Y) (PiTensorProduct.tprodL ℂ) ν 𝓛 p.κ p.E₀ p.εV p.t
      (4 * p.κ) δI p.M X' p.cA CA)
    (hO : IsActivityOperatorsOn c K O M (4 * p.κ) 𝓛 γf (p.cA / p.M ^ 4) CB)
    (hA : IsActivitySumSetting g G K p.κ (4 * p.κ))
    (hp : p.DataConditions (G.side / g.side)) (hχ : D.IsEvenCutoffs)
    (hM : IsInternallyMarked (K.markedCover g G) M)
    (hs : s = marksIn (K.markedCover g G) M)
    (hY : w.TensorEstimates s K D ν 𝓛 p.t κ₁' r r' e B)
    (ha0 : ∀ i, 0 ≤ a i) (hd0 : ∀ i, 0 ≤ d i)
    (ha : ∀ i ∈ s, ∀ l ∈ 𝓛, ∀ A : T → F, (∀ b ∈ D.markedBonds i, ν (A b) < p.t) →
      ‖D.marked i l A‖ ≤ a i ∧ ‖Y i l A‖ ≤ a i ∧ ‖D.marked i l A - Y i l A‖ ≤ d i)
    (had : ∀ i ∈ s, a i + R * d i ≤ (if w.members i = ∅ then r else r') ^ #(w.parts i) *
      Real.exp (-(κ₁' - 3) * #(w.cubes i)) * ∏ u ∈ w.members i, B u)
    (hmem : ∀ i ∈ s, w.members i = ∅ → d i = 0)
    {Z Z' : Type*} {ε : Z → Z'} {x : Z → P} {x' : Z' → P} (hx : ∀ z, x z ∈ 𝓛)
    (hx' : ∀ z', x' z' ∈ 𝓛) (hxε : ∀ z, x' (ε z) = x z)
    {f : lp (fun _ : Z ↦ PiTensorProduct ℂ fun i : marksIn (K.markedCover g G) M ↦ E i) ∞}
    {f' : lp (fun _ : Z' ↦ PiTensorProduct ℂ fun i : marksIn (K.markedCover g G) M ↦ E i) ∞}
    (hf : ∀ z, f z = D.markedActivity K c O (x z) M)
    (hf' : ∀ z', f' z' = (D.withMarked Y).markedActivity K c O (x' z') M) :
    lp.pairNorm ℂ R ε (f, f') ≤
      w.markedAmplitude s (p.singleAmplitude (G.side / g.side) r e) r r' *
        Real.exp (-(κ₁' - 3 - supportCost (G.side / g.side) p.κ) * w.cubeCount s) *
        Real.exp (-(p.κ / 360) * #M) * ∏ u ∈ w.touched s, B u :=
  PairTensorEstimates.lp_pairNorm_markedActivity_le (.mk hY ha0 hd0 ha had hmem)
    hc h h' hO hA hp hχ hM hs hx hx' hxε hf hf'

end MarkedWord

end Pair

end CoreLean.WilsonLoop
