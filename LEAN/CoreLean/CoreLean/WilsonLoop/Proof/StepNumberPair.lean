module

public import CoreLean.WilsonLoop.Core.BoxDenominatorDefs
public import CoreLean.WilsonLoop.Core.ComponentLift
public import CoreLean.WilsonLoop.Core.StepConstantLocality
public import CoreLean.WilsonLoop.Proof.StoppedConstantCoupling

/-!
# Step numbers and box constants of two runs — Supplement `prop:two-run-stopping`

## Main statements

* `abs_stepConstantAt_sub_le_of_coupling` compares the numbers of a single cube.
* `Label.abs_boxGaussianLog_sub_le` counts only the free bonds of the box.
* `abs_sum_stepConstantAt_sub_le` bounds the difference on any set of cubes at one order.
* `ComparisonScales.exists_eventually_sum_stepConstantAt_le` sums over the late orders at
  the rate of `eq:comparison-scales`.
* `ComparisonScales.exists_eventually_sum_stepConstantAt_le_of_shift` and
  `Label.AgreeShifted.abs_boxGaussianLog_sub_le` compare the late sum and the Gaussian
  constant of a box with run B in its own cube system.

## Implementation notes

We first read both couplings in the cube system of run A. At coupling order `i` each bond is
charged to the cube of order `i + 1` containing its first end. In the shifted comparison, run B
uses order `i + 1`, the lifted cubes and the block preimages of the regions. The thresholds
and coefficients agree. Positions present in only one run and geometric counts remain separate.

## References

Core `eq:step-constant`, `lem:step-constant-locality`, `eq:step-numbers`, `prop:box-denominator`,
`eq:box-denominator`, `def:reduced-regions`. [WL] `lem:shared-parameters`. Supplement
`lem:matched-terms`, `eq:coupling-backward`, `lem:young-constants`,
`prop:two-run-stopping`.
-/

public section

namespace CoreLean.WilsonLoop

open Cubes CubeGrid GaugeGroup Blocks Filter Finset
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] (hG : G.LieInput)
  {C : CubeSystem} {n : ℕ} (hk : n < C.k)

/-- The coupling difference of a cube in Core `eq:step-numbers` at fixed regions and
threshold. Both couplings are read in one cube system. The two terms involving `Λ` cancel.
The coupling bounds of Core `def:admissible`(i) are assumed here for a common reference `gh`. -/
theorem abs_stepConstantAt_sub_le_of_coupling [NeZero N] {gA gB gh ε : ℝ}
    (hA : 0 < gA) (hB : 0 < gB) (hA' : gA ^ 2 ≤ 3 / 2 * gh ^ 2)
    (hB' : gB ^ 2 ≤ 3 / 2 * gh ^ 2) (a b : ℝ) (q : (C.s (n + 1) hk).Idx)
    (Ω Λ : Finset (Site C.size)) :
    |stepConstantAt hG hk gB ε a b q Ω Λ - stepConstantAt hG hk gA ε a b q Ω Λ| ≤
      (#((C.stepStarBonds n hk Ω).filter fun e ↦ C.pointCube n hk.le (C.s (n + 1) hk) e.2 = q) *
          (Module.finrank ℝ (LieSpace hG) * gh ^ 2) +
        (C.L ^ 4 - 1 : ℕ) * #(((C.cells (n + 1) hk).pointsIn Ω).filter fun y ↦
          C.pointCube (n + 1) hk (C.s (n + 1) hk) y = q) * (ε ^ 2 / 2)) *
        |1 / gB ^ 2 - 1 / gA ^ 2| := by
  rw [stepConstantAt, stepConstantAt, sub_sub_sub_cancel_right, sub_sub_sub_cancel_right,
    neg_sub_neg, abs_sub_comm, sub_sub_sub_comm, ← mul_sub, ← mul_sub]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, Nat.abs_cast, abs_mul _ (Real.log _ - _),
    abs_of_nonneg (a := _ * _) (by positivity)]
  have hbond := abs_haarBondConstant_sub_le hG hA hB hA' hB'
  have hpoint := abs_log_gaugeNormalisation_sub_le G gA gB ε
  refine (add_le_add (mul_le_mul_of_nonneg_left hbond (by positivity))
    (mul_le_mul_of_nonneg_left hpoint (by positivity))).trans_eq ?_
  ring

/-- In Core `eq:box-denominator` the Gaussian constant changes by the Haar cost on the bonds
off the tree. Both couplings are read in one cube system with the same box and tree.
The coupling bounds of Core `def:admissible`(i) are assumed here at order `n`. -/
theorem Label.abs_boxGaussianLog_sub_le (ℓ : Label C n) (P : ROperationParams)
    (X : Finset (C.pi n ℓ.ord_le).Idx) (𝔫A 𝔫B : StageNumbers C G) (R : SignedPerm (Fin 4))
    {gh : ℝ} (hA : 0 < 𝔫A.g n) (hB : 0 < 𝔫B.g n) (hA' : 𝔫A.g n ^ 2 ≤ 3 / 2 * gh ^ 2)
    (hB' : 𝔫B.g n ^ 2 ≤ 3 / 2 * gh ^ 2) :
    |ℓ.boxGaussianLog P X 𝔫B R hG - ℓ.boxGaussianLog P X 𝔫A R hG| ≤
      #(ℓ.boxFreeBonds P X R) * (Module.finrank ℝ (LieSpace hG) *
        (gh ^ 2 * |1 / 𝔫B.g n ^ 2 - 1 / 𝔫A.g n ^ 2|)) := by
  rw [Label.boxGaussianLog, Label.boxGaussianLog, neg_sub_neg, abs_sub_comm, ← mul_sub,
    abs_mul, Nat.abs_cast]
  exact mul_le_mul_of_nonneg_left (abs_haarBondConstant_sub_le hG hA hB hA' hB')
    (Nat.cast_nonneg _)

/-! ### Boxes at shared scales -/

section Boxes

variable {C' : CubeSystem} {ℓ : Label C n} {ℓ' : Label C' (n + 1)}

/-- The base order of an active operation shifts by one (Core `def:treated-components`).
Equality of the two depths is assumed here (expected from [WL] `lem:shared-parameters`(i)). -/
theorem CubeSystem.IsShift.baseOrder_succ (hC : C.IsShift C') {P P' : OperationParams}
    (ha : P.IsActive C n) (hd : P'.depth = P.depth) :
    P'.baseOrder C' (n + 1) = P.baseOrder C n + 1 := by
  have hn := ha.depth_lt
  have hs (d : ℕ) : P'.IsStartDepth C' (n + 1) d ↔ P.IsStartDepth C n d := by
    rw [OperationParams.IsStartDepth, OperationParams.IsStartDepth, hd, hC.L_eq]
    refine and_congr_right fun _ ↦ and_congr_right fun hd' ↦ ?_
    rw [show n + 1 - d + 1 = n - d + 1 + 1 by omega, hC.R_succ]
  have ha' : P'.IsActive C' (n + 1) :=
    ⟨by rw [OperationParams.oldOrder, hd]; omega, _, (hs _).2 ha.isStartDepth⟩
  have he := le_antisymm (OperationParams.startDepth_le ((hs _).2 ha.isStartDepth))
    (OperationParams.startDepth_le ((hs _).1 ha'.isStartDepth))
  have := ha.isStartDepth.2.1
  rw [OperationParams.baseOrder, OperationParams.baseOrder, he]
  omega

/-- The box of the lifted component is the block preimage of the box in run A
(Core `def:reduced-regions`). Assume shifted labels, an active order and equal depths
as in [WL] `lem:shared-parameters` and Supplement `lem:matched-terms`. -/
theorem Label.AgreeShifted.treatedBox_map (h : ℓ.AgreeShifted ℓ') (hC : C.IsShift C')
    {P P' : OperationParams} (ha : P.IsActive C n) (hd : P'.depth = P.depth)
    (X : Finset (C.pi n ℓ.ord_le).Idx) :
    ℓ'.treatedBox P' (X.map (hC.isLift_pi ℓ.ord_le ℓ'.ord_le).cubeEquiv.toEmbedding) =
      blockPreimage C.L C'.size (ℓ.treatedBox P X) := by
  rw [Label.treatedBox, Label.treatedBox, hC.baseOrder_succ ha hd]
  exact h.oldNbhd_map hC X (ha.one_le_oldOrder.trans ha.oldOrder_lt_baseOrder.le) 4

/-- The free bonds of a box at a shared scale correspond under the lattice identification
(Core `def:box-background`, `eq:box-denominator`). Assume the matching and depth conditions
of `Label.AgreeShifted.treatedBox_map` and use the same signed permutation. -/
theorem Label.AgreeShifted.boxFreeBonds_map (h : ℓ.AgreeShifted ℓ') (hC : C.IsShift C')
    {P P' : ROperationParams} (ha : P.toOperationParams.IsActive C n) (hd : P'.depth = P.depth)
    (X : Finset (C.pi n ℓ.ord_le).Idx) (R : SignedPerm (Fin 4)) :
    ℓ'.boxFreeBonds P' (X.map (hC.isLift_pi ℓ.ord_le ℓ'.ord_le).cubeEquiv.toEmbedding) R =
      (ℓ.boxFreeBonds P X R).map (Site.bondCastEquiv (hC.cellNum_succ n).symm).toEmbedding := by
  have tree {m m' : ℕ} [NeZero m] [NeZero m'] (e : m = m') (Q : Finset (Site m)) :
      gaugeTree (LatticeSymm.ofSignedPerm R) (Q.map (Site.castEquiv e).toEmbedding) =
        (gaugeTree (LatticeSymm.ofSignedPerm R) Q).map (Site.bondCastEquiv e).toEmbedding := by
    subst m'
    simp
  simp only [Label.boxFreeBonds, Label.treatedBoxBonds, Label.boxGaugeTreeAt,
    Label.treatedBoxPoints, h.treatedBox_map hC ha (P' := P'.toOperationParams) hd,
    hC.bondsMeeting_blockPreimage ℓ.ord_le ℓ'.ord_le,
    (hC.isLift_cells ℓ.ord_le ℓ'.ord_le).pointsIn_blockPreimage, Finset.map_sdiff]
  congr 1
  exact tree (hC.cellNum_succ n).symm (ℓ.treatedBoxPoints P X)

/-- Compare the Gaussian constants of one box in the two cube systems at orders `n` and
`n + 1` (Supplement `prop:two-run-stopping`). Assume matching labels, activity and equal
depths as in `Label.AgreeShifted.treatedBox_map`, and the common reference bounds of Core
`def:admissible`(i). -/
theorem Label.AgreeShifted.abs_boxGaussianLog_sub_le (h : ℓ.AgreeShifted ℓ') (hC : C.IsShift C')
    {P P' : ROperationParams} (ha : P.toOperationParams.IsActive C n) (hd : P'.depth = P.depth)
    (X : Finset (C.pi n ℓ.ord_le).Idx) (𝔫A : StageNumbers C G) (𝔫B : StageNumbers C' G)
    (R : SignedPerm (Fin 4)) {gh : ℝ} (hA : 0 < 𝔫A.g n) (hB : 0 < 𝔫B.g (n + 1))
    (hA' : 𝔫A.g n ^ 2 ≤ 3 / 2 * gh ^ 2) (hB' : 𝔫B.g (n + 1) ^ 2 ≤ 3 / 2 * gh ^ 2) :
    |ℓ'.boxGaussianLog P' (X.map (hC.isLift_pi ℓ.ord_le ℓ'.ord_le).cubeEquiv.toEmbedding)
        𝔫B R hG - ℓ.boxGaussianLog P X 𝔫A R hG| ≤
      #(ℓ.boxFreeBonds P X R) * (Module.finrank ℝ (LieSpace hG) *
        (gh ^ 2 * |1 / 𝔫B.g (n + 1) ^ 2 - 1 / 𝔫A.g n ^ 2|)) := by
  rw [Label.boxGaussianLog, h.boxFreeBonds_map hC ha hd, card_map]
  exact ℓ.abs_boxGaussianLog_sub_le hG P X 𝔫A { 𝔫A with g := fun i ↦ 𝔫B.g (i + 1) }
    R hA hB hA' hB'

end Boxes

/-! ### A set of cubes -/

section Cubes

variable [NeZero N] {gA gB gh ε m : ℝ} (hA : 0 < gA) (hB : 0 < gB)
  (hA' : gA ^ 2 ≤ 3 / 2 * gh ^ 2) (hB' : gB ^ 2 ≤ 3 / 2 * gh ^ 2)
  (a b : ℝ) (T : Finset (C.s (n + 1) hk).Idx) (Ω Λ : Finset (Site C.size))
  (hbonds : (#((C.stepStarBonds n hk Ω).filter fun e ↦
    C.pointCube n hk.le (C.s (n + 1) hk) e.2 ∈ T) : ℝ) ≤ m)
  (hpoints : (#(((C.cells (n + 1) hk).pointsIn Ω).filter fun y ↦
    C.pointCube (n + 1) hk (C.s (n + 1) hk) y ∈ T) : ℝ) ≤ m)

include hA hB hA' hB' hbonds hpoints

/-- Sum Core `eq:step-numbers` on `T` with both couplings in one cube system and separate
costs for the bonds and points. Assume the bounds of Core `def:admissible`(i) and a common upper
bound `m` on the two counts (expected from Supplement `prop:two-run-stopping`). -/
theorem abs_sum_stepConstantAt_sub_le_of_coupling :
    |∑ q ∈ T, (stepConstantAt hG hk gB ε a b q Ω Λ - stepConstantAt hG hk gA ε a b q Ω Λ)| ≤
      (Module.finrank ℝ (LieSpace hG) * (gh ^ 2 * |1 / gB ^ 2 - 1 / gA ^ 2|) +
        (C.L : ℝ) ^ 4 * (ε ^ 2 * |1 / gB ^ 2 - 1 / gA ^ 2|)) * m := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun q _ ↦
    abs_stepConstantAt_sub_le_of_coupling hG hk hA hB hA' hB' a b q Ω Λ).trans ?_)
  rw [← sum_mul, sum_add_distrib, ← sum_mul, ← sum_mul, ← mul_sum, ← Nat.cast_sum,
    ← Nat.cast_sum, sum_card_fiberwise_eq_card_filter, sum_card_fiberwise_eq_card_filter]
  have hL : ((C.L ^ 4 - 1 : ℕ) : ℝ) ≤ (C.L : ℝ) ^ 4 := by exact_mod_cast Nat.sub_le _ _
  have hm := (Nat.cast_nonneg _).trans hbonds
  calc
    _ ≤ (m * (Module.finrank ℝ (LieSpace hG) * gh ^ 2) + (C.L : ℝ) ^ 4 * m * ε ^ 2) *
          |1 / gB ^ 2 - 1 / gA ^ 2| := by
        gcongr
        exact half_le_self (sq_nonneg _)
    _ = _ := by ring

/-- The cost per position in Supplement `prop:two-run-stopping` at one order. Both couplings
are read in one cube system at fixed regions and threshold. The bounds of Core
`def:admissible`(i) and the counts of at most `m` bonds and at most `m` points in the selected
cubes are assumed here. -/
theorem abs_sum_stepConstantAt_sub_le :
    |∑ q ∈ T, (stepConstantAt hG hk gB ε a b q Ω Λ - stepConstantAt hG hk gA ε a b q Ω Λ)| ≤
      (Module.finrank ℝ (LieSpace hG) + (C.L : ℝ) ^ 4) * (gh ^ 2 + ε ^ 2) *
        |1 / gB ^ 2 - 1 / gA ^ 2| * m := by
  refine (abs_sum_stepConstantAt_sub_le_of_coupling hG hk hA hB hA' hB' a b T Ω Λ
    hbonds hpoints).trans ?_
  have hm := (Nat.cast_nonneg _).trans hbonds
  apply mul_le_mul_of_nonneg_right _ hm
  rw [mul_assoc (_ + _), add_mul]
  gcongr
  · exact le_add_of_nonneg_right (sq_nonneg _)
  · exact le_add_of_nonneg_left (sq_nonneg _)

end Cubes

/-! ### The late orders -/

/-- Sum over the late orders of the absolute change of each order's sum of step numbers
(Supplement `prop:two-run-stopping`). Both couplings are read in one cube system with the
same regions and thresholds. The constant is uniform over systems with blocking factor `L`.
Coupling order `i` contributes the numbers of cubes at order `i + 1`.

Assumed here are the backward and second-family bounds as in
`ComparisonScales.exists_eventually_sum_log_gaugeNormalisation_le` (expected from
`eq:coupling-backward`, `lem:young-constants` and `sec:family-comparison`), positivity and
the common reference bound (Core `def:admissible`(i)), and the counts and total volume bound
(expected from the geometry in `prop:two-run-stopping`). -/
theorem ComparisonScales.exists_eventually_sum_stepConstantAt_le [NeZero N]
    (S : ComparisonScales) (L : ℕ) (hS : 0 ≤ S.logPower)
    {c p t Cu Cz Cδ E₀ : ℝ} (hc : 0 < c) (A₀ : ℝ) (hp : 0 ≤ p) (ht : 0 < t) (ht' : t < 1)
    (hu : 0 ≤ Cu) (hz : 0 ≤ Cz) (hd : 0 ≤ Cδ) (h₀ : 0 ≤ E₀) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ K : ℕ in atTop, ∀ {E Z : ℝ}, 0 ≤ E → 0 ≤ Z →
      ∀ {J l n : ℕ} {g gA gB u z e m vol : ℕ → ℝ} {gbar A V : ℝ},
      IsCouplingSlope g K c gbar → 2 * J ≤ K →
      HasSecondComparisonBounds g J K S.aStar Cu Cz u z →
      (∀ i, 0 < i → i ≤ K →
        e i ≤ E * comparisonWeight (S.logFactor K) t (S.comparisonRate K) g i) →
      (∀ j ∈ Icc J K, z j ≤ Z * S.comparisonRate K) →
      (∀ i ≤ K, |1 / gB i ^ 2 - 1 / gA i ^ 2| ≤
        Cδ * ∑ j ∈ Ioc i K, (E₀ * e j + u j * z j)) →
      K ≤ 4 * l → n ≤ K + 1 →
      0 ≤ A → (∀ i ∈ Ico l n, m i ≤ A * vol i) →
      ∑ i ∈ Ico l n, vol i ≤ V →
      (∀ i ∈ Ico l n, 0 < gA i ∧ 0 < gB i ∧
        gA i ^ 2 ≤ 3 / 2 * g i ^ 2 ∧ gB i ^ 2 ≤ 3 / 2 * g i ^ 2) →
      ∀ {C : CubeSystem}, C.L = L → ∀ (hk : ∀ i : Ico l n, i.val < C.k)
        (a b : ℕ → ℝ) (T : ∀ i : Ico l n, Finset (C.s (i.val + 1) (hk i)).Idx)
        (Ω Λ : ℕ → Finset (Site C.size)),
      (∀ i : Ico l n, (#((C.stepStarBonds i (hk i) (Ω i)).filter fun e ↦
        C.pointCube i (hk i).le (C.s (i.val + 1) (hk i)) e.2 ∈ T i) : ℝ) ≤ m i) →
      (∀ i : Ico l n, (#(((C.cells (i.val + 1) (hk i)).pointsIn (Ω i)).filter fun y ↦
        C.pointCube (i.val + 1) (hk i) (C.s (i.val + 1) (hk i)) y ∈ T i) : ℝ) ≤ m i) →
      ∑ i : Ico l n, |∑ q ∈ T i,
        (stepConstantAt hG (hk i) (gB i) (couplingThreshold A₀ p (g i))
            (a i) (b i) q (Ω i) (Λ i) -
          stepConstantAt hG (hk i) (gA i) (couplingThreshold A₀ p (g i))
            (a i) (b i) q (Ω i) (Λ i))| ≤
        B * (1 + E + Z) * A * V * S.comparisonRate K := by
  obtain ⟨B, hB, hsum⟩ :=
    S.exists_eventually_sum_le_of_le_mul_positionCost hS hc A₀ hp ht ht' hu hz hd h₀
  refine ⟨(Module.finrank ℝ (LieSpace hG) + (L : ℝ) ^ 4) * B, by positivity, ?_⟩
  filter_upwards [hsum] with K hK
  intro E Z hE hZ J l n g gA gB u z e m vol gbar A V h hJ hX he hlate hδ hl hn hA
    hvol hV hg C hL hk a b T Ω Λ hbonds hpoints
  have hD : 0 ≤ (Module.finrank ℝ (LieSpace hG) : ℝ) + (L : ℝ) ^ 4 := by positivity
  refine (hK (m := fun i ↦ (Module.finrank ℝ (LieSpace hG) + (L : ℝ) ^ 4) * m i)
    (A := (Module.finrank ℝ (LieSpace hG) + (L : ℝ) ^ 4) * A) hE hZ _ h hJ hX he hlate hδ hl hn
    (by positivity)
    (fun i hi ↦ mul_nonneg hD ((Nat.cast_nonneg _).trans (hbonds ⟨i, hi⟩)))
    (fun i hi ↦ (mul_le_mul_of_nonneg_left (hvol i hi) hD).trans_eq (mul_assoc _ _ _).symm)
    hV fun i ↦ ?_).trans_eq (by ring)
  obtain ⟨ha, hb, ha', hb'⟩ := hg i i.2
  refine (abs_sum_stepConstantAt_sub_le hG (hk i) ha hb ha' hb' (a i) (b i) (T i)
    (Ω i) (Λ i) (hbonds i) (hpoints i)).trans_eq ?_
  rw [hL]
  ring

/-! ### The shifted step numbers -/

/-- The fibre counts in Core `eq:step-numbers` are preserved when the map on the
points or bonds commutes with an injection on cubes. -/
private theorem card_fiber_map {α β γ δ : Type*} [DecidableEq γ] [DecidableEq δ]
    {e : α ↪ β} {q : γ} {s : Finset α} {f : α → γ} {g : β → δ} {u : γ → δ}
    (hu : Function.Injective u) (hf : ∀ x ∈ s, g (e x) = u (f x)) :
    #((s.map e).filter fun x ↦ g x = u q) = #(s.filter fun x ↦ f x = q) := by
  rw [filter_map, card_map]
  exact congrArg card (filter_congr fun x hx ↦ (Eq.congr_left (hf x hx)).trans hu.eq_iff)

/-- The local step number of Core `eq:step-numbers` is unchanged on lifting the cube and
both regions to the next order of run B, with all scalar arguments fixed
([WL] `lem:shared-parameters`). -/
theorem CubeSystem.IsShift.stepConstantAt_blockPreimage {C C' : CubeSystem} (hC : C.IsShift C')
    {n : ℕ} (hk : n < C.k) (hk' : n + 1 < C'.k) (g ε a b : ℝ) (q : (C.s (n + 1) hk).Idx)
    (Ω Λ : Finset (Site C.size)) :
    stepConstantAt hG hk' g ε a b ((hC.isLift_s (j := n + 1) hk hk').cubeEquiv q)
      (blockPreimage C.L C'.size Ω) (blockPreimage C.L C'.size Λ) =
    stepConstantAt hG hk g ε a b q Ω Λ := by
  have hs := hC.isLift_s (j := n + 1) hk hk'
  have star (Ω : Finset (Site C.size)) :
      #((C'.stepStarBonds (n + 1) hk' (blockPreimage C.L C'.size Ω)).filter fun e ↦
        C'.pointCube (n + 1) hk'.le (C'.s (n + 1 + 1) hk') e.2 = hs.cubeEquiv q) =
      #((C.stepStarBonds n hk Ω).filter fun e ↦ C.pointCube n hk.le (C.s (n + 1) hk) e.2 = q) := by
    rw [hC.stepStarBonds_blockPreimage hk hk']
    exact card_fiber_map hs.cubeEquiv.injective fun e _ ↦ hC.pointCube_cast hk.le hk'.le hs e.2
  have within : #((C'.bondsWithin (n + 1 + 1) hk' (blockPreimage C.L C'.size Λ)).filter fun e ↦
        C'.pointCube (n + 1 + 1) hk' (C'.s (n + 1 + 1) hk') e.2 = hs.cubeEquiv q) =
      #((C.bondsWithin (n + 1) hk Λ).filter fun e ↦
        C.pointCube (n + 1) hk (C.s (n + 1) hk) e.2 = q) := by
    rw [hC.bondsWithin_blockPreimage hk hk']
    exact card_fiber_map hs.cubeEquiv.injective fun e _ ↦ hC.pointCube_cast hk hk' hs e.2
  have pts : #(((C'.cells (n + 1 + 1) hk').pointsIn (blockPreimage C.L C'.size Ω)).filter fun y ↦
        C'.pointCube (n + 1 + 1) hk' (C'.s (n + 1 + 1) hk') y = hs.cubeEquiv q) =
      #(((C.cells (n + 1) hk).pointsIn Ω).filter fun y ↦
        C.pointCube (n + 1) hk (C.s (n + 1) hk) y = q) := by
    rw [(hC.isLift_cells hk hk').pointsIn_blockPreimage]
    exact card_fiber_map hs.cubeEquiv.injective fun e _ ↦ hC.pointCube_cast hk hk' hs e
  rw [stepConstantAt, stepConstantAt, star, star, within, pts, hC.L_eq]

/-- Late step numbers in the two cube systems (Supplement `prop:two-run-stopping`).
Run B uses its coupling at order `i + 1` on the lifted cubes and block preimages, with
the same threshold and coefficients as run A at order `i`. Assume the backward, second-family,
coupling, count and volume bounds of `ComparisonScales.exists_eventually_sum_stepConstantAt_le`
with this shift. Both counts are taken in run A. -/
theorem ComparisonScales.exists_eventually_sum_stepConstantAt_le_of_shift [NeZero N]
    (S : ComparisonScales) (L : ℕ) (hS : 0 ≤ S.logPower)
    {c p t Cu Cz Cδ E₀ : ℝ} (hc : 0 < c) (A₀ : ℝ) (hp : 0 ≤ p) (ht : 0 < t) (ht' : t < 1)
    (hu : 0 ≤ Cu) (hz : 0 ≤ Cz) (hd : 0 ≤ Cδ) (h₀ : 0 ≤ E₀) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ K : ℕ in atTop, ∀ {E Z : ℝ}, 0 ≤ E → 0 ≤ Z →
      ∀ {J l n : ℕ} {g gA gB u z e m vol : ℕ → ℝ} {gbar A V : ℝ},
      IsCouplingSlope g K c gbar → 2 * J ≤ K →
      HasSecondComparisonBounds g J K S.aStar Cu Cz u z →
      (∀ i, 0 < i → i ≤ K →
        e i ≤ E * comparisonWeight (S.logFactor K) t (S.comparisonRate K) g i) →
      (∀ j ∈ Icc J K, z j ≤ Z * S.comparisonRate K) →
      (∀ i ≤ K, |1 / gB (i + 1) ^ 2 - 1 / gA i ^ 2| ≤
        Cδ * ∑ j ∈ Ioc i K, (E₀ * e j + u j * z j)) →
      K ≤ 4 * l → n ≤ K + 1 →
      0 ≤ A → (∀ i ∈ Ico l n, m i ≤ A * vol i) →
      ∑ i ∈ Ico l n, vol i ≤ V →
      (∀ i ∈ Ico l n, 0 < gA i ∧ 0 < gB (i + 1) ∧
        gA i ^ 2 ≤ 3 / 2 * g i ^ 2 ∧ gB (i + 1) ^ 2 ≤ 3 / 2 * g i ^ 2) →
      ∀ {C C' : CubeSystem} (hC : C.IsShift C'), C.L = L →
      ∀ (hk : ∀ i : Ico l n, i.val < C.k)
        (a b : ℕ → ℝ) (T : ∀ i : Ico l n, Finset (C.s (i.val + 1) (hk i)).Idx)
        (Ω Λ : ℕ → Finset (Site C.size)),
      (∀ i : Ico l n, (#((C.stepStarBonds i (hk i) (Ω i)).filter fun e ↦
        C.pointCube i (hk i).le (C.s (i.val + 1) (hk i)) e.2 ∈ T i) : ℝ) ≤ m i) →
      (∀ i : Ico l n, (#(((C.cells (i.val + 1) (hk i)).pointsIn (Ω i)).filter fun y ↦
        C.pointCube (i.val + 1) (hk i) (C.s (i.val + 1) (hk i)) y ∈ T i) : ℝ) ≤ m i) →
      ∑ i : Ico l n, |∑ q ∈ T i,
        (stepConstantAt hG ((Nat.succ_lt_succ (hk i)).trans_eq hC.k_eq.symm)
            (gB (i.val + 1)) (couplingThreshold A₀ p (g i)) (a i) (b i)
            ((hC.isLift_s (j := i.val + 1) (hk i)
              ((Nat.succ_le_succ (hk i)).trans_eq hC.k_eq.symm)).cubeEquiv q)
            (blockPreimage C.L C'.size (Ω i)) (blockPreimage C.L C'.size (Λ i)) -
          stepConstantAt hG (hk i) (gA i) (couplingThreshold A₀ p (g i))
            (a i) (b i) q (Ω i) (Λ i))| ≤
        B * (1 + E + Z) * A * V * S.comparisonRate K := by
  obtain ⟨B, hB, hcost⟩ :=
    S.exists_eventually_sum_stepConstantAt_le hG L hS hc A₀ hp ht ht' hu hz hd h₀
  refine ⟨B, hB, ?_⟩
  filter_upwards [hcost] with K hK
  intro E Z hE hZ J l n g gA gB u z e m vol gbar A V h hJ hX he hlate hδ hl hn hA
    hvol hV hg C C' hC hL hk a b T Ω Λ hbonds hpoints
  simp only [hC.stepConstantAt_blockPreimage hG]
  exact hK (gB := fun i ↦ gB (i + 1)) (gA := gA) (m := m) (vol := vol)
    hE hZ h hJ hX he hlate hδ hl hn hA hvol hV hg hL hk a b T Ω Λ hbonds hpoints

end CoreLean.WilsonLoop
