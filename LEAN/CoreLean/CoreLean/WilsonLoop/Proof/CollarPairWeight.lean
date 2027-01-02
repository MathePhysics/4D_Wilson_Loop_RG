module

public import CoreLean.ClusterGrid
public import CoreLean.WilsonLoop.Proof.ClusterValueBox
public import CoreLean.WilsonLoop.Proof.CollarTotalsStopping

/-!
# The collar sum for pairs with the group weight — [WL] `prop:torus-consistency`(iii)

The bounds of [WL] `lem:group-weight` and `prop:collar-groups`(iii) use the vacuum clusters only
through a number `φ̄(𝒞)` which bounds their weights. Core `lem:fluctuation-kp`(iv) forms `φ̄` with
the suprema of the activities. Here it is formed with the right side `e^{-5κ} e^{-κ d(Z)}` of the
vacuum bound `eq:vacuum-activity-bound`, the *vacuum majorant*. This is an explicit activity which
satisfies the bound with equality and dominates every activity that satisfies it. So no common
dominating activity has to be assumed, and the sums over the groups with one vertex set
(`lem:group-weight`) are proved for the products of the box of cluster values bounded by `φ̄`.

## Main definitions

* `CubeGrid.vacuumMajorant g κ P`: the activity `e^{-5κ} e^{-κ d(Z)}`.
* `StepGroup.vacuumClusterBound P κ`: the norms of its cluster weights, the bound `φ̄`.

## Main statements

* `CubeGrid.isVacuumBounded_iff_norm_le_vacuumMajorant`: the vacuum bound is the domination by the
  vacuum majorant.
* `StepGroup.clusterBounds_vacuumClusterBound`: the cluster bounds of `lem:group-weight` on the box
  of the vacuum majorant, from the vacuum bound of the reference activity.
* `StepGroup.groupProduct_weightProduct_le_clusterValueBox`: `eq:group-sup` on a box.
* `StepGroup.exists_common_groupProduct_of_forall_isVacuumBounded`: the common product for
  activities which each satisfy the vacuum bound.
* `StepGroup.tsum_isAtCollar_le_pairNorm_of_clusterValueBox`: the collar sum for pairs, with the
  sums over the groups with one vertex set proved.
* `StepGroup.tsum_isAtCollar_le_pairNorm_of_le`: the same with the constant `8 e^{2ν} E'_α / ν`.
* `exists_stoppingCouplingBound_collarTotals_pair`: the two smallness conditions of the previous
  statement hold below a stopping coupling.

## References

* [WL] `eq:group-sup`, `lem:group-weight`, `eq:collar-total`, `prop:collar-count`,
  `prop:collar-groups`, `eq:collar-bound`, `prop:torus-consistency`(iii), `eq:vacuum-factor-pair`;
  Core `eq:vacuum-activity-bound`, `lem:fluctuation-kp`(iv), `cor:step-kp`.
-/

public section

open Finset
open scoped ENNReal

namespace CoreLean.WilsonLoop

/-! ### The vacuum majorant -/

namespace CubeGrid

variable {n : ℕ} [NeZero n] (g : CubeGrid n)

/-- **The vacuum majorant**: the right side `e^{-5κ} e^{-κ d(Z)}` of Core
`eq:vacuum-activity-bound` as an activity on `P`. -/
noncomputable def vacuumMajorant (κ : ℝ) (P : Finset (Finset g.Idx)) : P → ℂ :=
  fun Z ↦ ((Real.exp (-5 * κ) * Real.exp (-κ * g.linSize Z.1) : ℝ) : ℂ)

variable {g} {P : Finset (Finset g.Idx)} {κ : ℝ} {H : P → ℂ}

@[simp] theorem norm_vacuumMajorant (Z : P) :
    ‖g.vacuumMajorant κ P Z‖ = Real.exp (-5 * κ) * Real.exp (-κ * g.linSize Z.1) :=
  Complex.norm_of_nonneg (by positivity)

/-- The vacuum majorant satisfies the vacuum bound (Core `eq:vacuum-activity-bound`), with
equality. -/
theorem isVacuumBounded_vacuumMajorant (g : CubeGrid n) (κ : ℝ) (P : Finset (Finset g.Idx)) :
    g.IsVacuumBounded κ (g.vacuumMajorant κ P) :=
  fun Z ↦ (norm_vacuumMajorant Z).le

/-- An activity satisfies the vacuum bound (Core `eq:vacuum-activity-bound`) if and only if the
vacuum majorant dominates it. -/
theorem isVacuumBounded_iff_norm_le_vacuumMajorant :
    g.IsVacuumBounded κ H ↔ ∀ Z, ‖H Z‖ ≤ ‖g.vacuumMajorant κ P Z‖ := by
  simp only [norm_vacuumMajorant]
  rfl

/-- The vacuum majorant dominates the activities with the vacuum bound (Core
`eq:vacuum-activity-bound`). -/
theorem IsVacuumBounded.norm_le_vacuumMajorant (h : g.IsVacuumBounded κ H) (Z : P) :
    ‖H Z‖ ≤ ‖g.vacuumMajorant κ P Z‖ :=
  isVacuumBounded_iff_norm_le_vacuumMajorant.1 h Z

end CubeGrid

/-- `2⁹(2 + 16 log 2) ≤ 10 κ₂`: the rate condition of Core `lem:fluctuation-kp`(iv) follows from
the condition `κ ≥ 10 κ₂` of the Core's setting (`10 κ₂ = 2⁹ (20 + 60 log 2)`). -/
theorem two_pow_nine_mul_le_ten_kappa2 :
    2 ^ 9 * (2 + 16 * Real.log 2) ≤ 10 * PolymerGrid.kappa2 := by
  have := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)
  unfold PolymerGrid.kappa2
  nlinarith

namespace StepGroup

open TermConstituent

variable {C : CubeSystem} {k : ℕ} {hk : k + 1 ≤ C.k}
variable {κ : Type*} [DecidableEq κ] {γ : κ → List (Bond C.size)} {N : ℕ} {G : GaugeGroup N}
  {t : CoreTerm C G k} {d : κ → ℕ} {F : DressedLoopForm t γ (d := d)}
  {P : Finset (Finset (C.pi (k + 1) hk).Idx)}

/-- The cluster bound `φ̄` of [WL] `lem:group-weight` formed with the vacuum majorant at the rate
`κv`: the norms of its cluster weights. -/
noncomputable abbrev vacuumClusterBound (P : Finset (Finset (C.pi (k + 1) hk).Idx)) (κv : ℝ) :
    Multiset (Finset (C.pi (k + 1) hk).Idx) → ℝ :=
  fun Γ ↦ ‖Cubes.clusterWeight P ((C.pi (k + 1) hk).vacuumMajorant κv P) Γ‖

/-- The cluster weights of a vacuum-bounded activity lie in the box of the vacuum majorant
(`|φ^T| ≤ φ̄` in [WL] `lem:group-weight`). -/
theorem clusterWeight_mem_clusterValueBox {κv : ℝ} {H : P → ℂ}
    (h : (C.pi (k + 1) hk).IsVacuumBounded κv H) :
    Cubes.clusterWeight P H ∈ clusterValueBox P (vacuumClusterBound P κv) :=
  mem_clusterValueBox.2 fun Γ _ ↦ Cubes.norm_clusterWeight_le h.norm_le_vacuumMajorant Γ

/-- **The cluster bounds on the box of the vacuum majorant** ([WL] `lem:group-weight`, from Core
`lem:fluctuation-kp`(iv)). Only the vacuum bound of the reference activity `H₀` is assumed
(expected from Core `cor:step-kp`, [WL] `sec:marked-polymers`). -/
theorem clusterBounds_vacuumClusterBound {κv : ℝ} (hP : ∀ Z ∈ P, Cubes.IsConn Z)
    (hκ : 2 ^ 9 * (2 + 16 * Real.log 2) ≤ κv) {H₀ : P → ℂ}
    (h₀ : (C.pi (k + 1) hk).IsVacuumBounded κv H₀) :
    ClusterBounds P (clusterValueBox P (vacuumClusterBound P κv)) id (Cubes.clusterWeight P H₀)
      (vacuumClusterBound P κv) :=
  clusterBounds_of_weightedClusterBound P _ id _ _ κv hκ
    (fun M ↦ CubeGrid.IsVacuumBounded.weightedClusterBound
      ((C.pi (k + 1) hk).isVacuumBounded_vacuumMajorant κv P) hP hκ M)
    (mem_clusterValueBox.1 (clusterWeight_mem_clusterValueBox h₀))
    fun Γ hΓ _ hx ↦ mem_clusterValueBox.1 hx Γ hΓ

/-- **`eq:group-sup` on a box** ([WL], for `lem:group-weight`): a presentation whose cluster values
lie in the box of `φb` and whose vertex activities are dominated has group product at most that of
the box. -/
theorem groupProduct_weightProduct_le_clusterValueBox [Fintype κ] (A : StepGroup hk F P) (τ : ℝ)
    {φb : Multiset (Finset (C.pi (k + 1) hk).Idx) → ℝ} {Y : Type*} {D' : Set Y}
    {ψ : Y → Multiset (Finset (C.pi (k + 1) hk).Idx) → ℂ}
    (φ₀ : Multiset (Finset (C.pi (k + 1) hk).Idx) → ℂ)
    {u act : TermConstituent γ t.label.ord_le hk → ℝ≥0∞}
    (hu : ∀ v ∈ A.vertexSet, u v ≤ act v) (hψ : ∀ y ∈ D', ψ y ∈ clusterValueBox P φb) :
    A.groupProduct τ (A.weightProduct D' ψ φ₀ u) ≤
      A.groupProduct τ (A.weightProduct (clusterValueBox P φb) id φ₀ act) :=
  A.groupProduct_mono τ <| A.weightProduct_le hu <| A.clusterProduct_le fun _ _ l _ ↦
    linkFactor_le_iSup_clusterValueBox D' ψ hψ l

/-- `eq:group-sup` ([WL]) on the box of the vacuum majorant, for a presentation whose activities
satisfy the vacuum bound (Core `eq:vacuum-activity-bound`). -/
theorem groupProduct_weightProduct_le_of_isVacuumBounded [Fintype κ] (A : StepGroup hk F P)
    (τ : ℝ) {κv : ℝ} {Y : Type*} {D' : Set Y} {ψ : Y → P → ℂ}
    (φ₀ : Multiset (Finset (C.pi (k + 1) hk).Idx) → ℂ)
    {u act : TermConstituent γ t.label.ord_le hk → ℝ≥0∞}
    (hu : ∀ v ∈ A.vertexSet, u v ≤ act v)
    (hψ : ∀ y ∈ D', (C.pi (k + 1) hk).IsVacuumBounded κv (ψ y)) :
    A.groupProduct τ (A.weightProduct D' (fun y ↦ Cubes.clusterWeight P (ψ y)) φ₀ u) ≤
      A.groupProduct τ
        (A.weightProduct (clusterValueBox P (vacuumClusterBound P κv)) id φ₀ act) :=
  A.groupProduct_weightProduct_le_clusterValueBox τ φ₀ hu fun y hy ↦
    clusterWeight_mem_clusterValueBox (hψ y hy)

variable [Fintype κ] {Λ : ℝ} {c : DressedLoopConstants Λ} {π : ∀ i, UnitaryRep G (d i)}
  {b : DressedLoopBounds} {a : ℂ} {hG : G.LieInput}
  {m : ℕ} [NeZero m] {hm : C.L ^ (k + 1) * m = C.size} {ℓ : κ → Loop m} {r : ℕ}

/-- **A common product for vacuum-bounded activities** ([WL] `lem:group-weight`, Core
`lem:fluctuation-kp`(iv), for `prop:torus-consistency`(iii)): the common product of
`exists_common_groupProduct_of_isVacuumBounded` with the vacuum majorant as `Hm`; every
presentation whose activities satisfy the vacuum bound is bounded, with no common dominating
activity. The vacuum bounds are assumed (expected pointwise from Core `cor:step-kp`, with
`two_pow_nine_mul_le_ten_kappa2` for the rate, and [WL] `sec:marked-polymers`); the charged vertex
totals, the smallness of the totals and the transport restriction are assumed as in
`StepGroup.exists_common_groupProduct`. -/
theorem exists_common_groupProduct_of_forall_isVacuumBounded {τ Eα Eβ Eo κv : ℝ}
    (hF : F.IsDressed π c b a hG) (hP : ∀ Z ∈ P, Cubes.IsConn Z)
    (hγ : IsStepLoops γ (C.L ^ (k + 1)) m hm ℓ Λ r) (hΛ : 2 ≤ Λ) (hτ : τ ≤ c.ν / C.M)
    (H₀ : P → ℂ) (hκ : 2 ^ 9 * (2 + 16 * Real.log 2) ≤ κv)
    (h₀ : (C.pi (k + 1) hk).IsVacuumBounded κv H₀)
    (act : TermConstituent γ t.label.ord_le hk → ℝ≥0∞)
    {w : TermConstituent γ t.label.ord_le hk → ℝ}
    (hR : VertexTotals hk F P c (fun v ↦ act v * Sum.elim (fun _ ↦ 1)
      (fun M ↦ ∏ Γ ∈ M.clusters, clusterCharge (vacuumClusterBound P κv) Γ) v)
      w (Eα + Eβ) Eo)
    (hα : 0 ≤ Eα) (hβ : 0 ≤ Eβ) (hE : Eα + Eβ + Eo ≤ c.ν / 2) :
    ∃ B : StepGroup hk F P → ℝ, (∀ A, 0 ≤ B A) ∧
      SizeBound c.ν (extentRate c.ν Λ) (sizeBoundTotal c.ν Eα Eβ Eo) B ∧
      ∀ (A : StepGroup hk F P) Δ, A.IsMadeAt (.inr Δ) →
        ∀ {Y : Type*} (D' : Set Y) (H : Y → P → ℂ)
          (u : TermConstituent γ t.label.ord_le hk → ℝ≥0∞),
          (∀ v ∈ A.vertexSet, u v ≤ act v) →
          (∀ y ∈ D', (C.pi (k + 1) hk).IsVacuumBounded κv (H y)) →
          A.groupProduct τ (A.weightProduct D' (fun y ↦ Cubes.clusterWeight P (H y))
            (Cubes.clusterWeight P H₀) u) ≤ ENNReal.ofReal (B A) := by
  obtain ⟨B, hB, hsize, h⟩ := exists_common_groupProduct_of_isVacuumBounded hF hP hγ hΛ hτ
    ((C.pi (k + 1) hk).vacuumMajorant κv P) H₀ hκ
    ((C.pi (k + 1) hk).isVacuumBounded_vacuumMajorant κv P) h₀.norm_le_vacuumMajorant act hR hα hβ
    hE
  exact ⟨B, hB, hsize, fun A Δ hΔ {_} D' H u hu hH ↦
    h A Δ hΔ D' H u hu fun y hy ↦ (hH y hy).norm_le_vacuumMajorant⟩

end StepGroup

variable {C : CubeSystem} {κ : Type*} [DecidableEq κ] [Fintype κ]
  {γ : κ → List (Bond C.size)} {k : ℕ} {hk : k + 1 ≤ C.k}
  {N : ℕ} {G : GaugeGroup N} {t : CoreTerm C G k} {d : κ → ℕ}
  {F : DressedLoopForm t γ (d := d)} {P : Finset (Finset (C.pi (k + 1) hk).Idx)}
  {Λ : ℝ} {π : ∀ i, UnitaryRep G (d i)} {c : DressedLoopConstants Λ}
  {b : DressedLoopBounds} {a : ℂ} {hG : G.LieInput}
  {m : ℕ} [NeZero m] {hm : C.L ^ (k + 1) * m = C.size} {ℓ : κ → Loop m}

open Classical in
open scoped NNReal in
/-- **The collar sum for pairs with the group weight** ([WL] `prop:torus-consistency`(iii),
`prop:collar-groups`(iii), `eq:collar-bound`, with `lem:group-weight` and Core
`lem:fluctuation-kp`(iv)): `StepGroup.tsum_isAtCollar_le_pairNorm` with the products of the box of
the vacuum majorant. The sums `hp` over the groups with one vertex set are proved
(`StepGroup.tsum_weightProduct_le`).

The vacuum bound of the reference activity `H₀` at `r ≥ 2⁹(2 + 16 log 2)` is assumed (expected from
Core `cor:step-kp` and [WL] `sec:marked-polymers`). The domination `hU` of the sizes `U` by the
product of the box is assumed as well (expected from `eq:group-sup` and `lem:pair-norm`(ii):
`StepGroup.groupProduct_weightProduct_le_of_isVacuumBounded` reduces it to the product of a
presentation with vacuum-bounded activities, and
`StepGroup.ofReal_pairNorm_insertion_le_groupProduct` bounds the pair norms of the insertions by
such a product). The other hypotheses are those of `StepGroup.tsum_isAtCollar_le_pairNorm`. -/
theorem StepGroup.tsum_isAtCollar_le_pairNorm_of_clusterValueBox {ι : Type*}
    (H : HardCoreGas ι)
    (f : TermGroup C γ t.label.ord_le → ι) (w : ℝ≥0)
    (D : Set (TermGroup C γ t.label.ord_le)) (T : Set (Multiset (TermGroup C γ t.label.ord_le)))
    (y Y : TermGroup C γ t.label.ord_le → ℝ≥0∞) (H₀ : P → ℂ)
    (R : MarkedConstituent (C.pi k t.label.ord_le) (C.pi (k + 1) hk)
      (TermGroup C γ t.label.ord_le) → ℝ≥0∞)
    (Λ' : Finset (Site C.size)) (q : ℕ) (r r₁ α α' ϖ ρ S E Q K J : ℝ)
    (hF : F.IsDressed π c b a hG) (hZ : t.label.NoLargeFields)
    (hP : ∀ Z ∈ P, Cubes.IsConn Z)
    (hγ : IsStepLoops γ (C.L ^ (k + 1)) m hm ℓ Λ (C.L ^ 2 * C.M)) (hΛ : 2 ≤ Λ)
    (hc : CountConditions c.ν Λ C.L r r₁)
    (hD : ∀ W ∈ F.groups, W ∈ D → F.IsDeviationSpecies W)
    (hold : ∀ 𝔫, ∑' W, (F.deviationGroups 𝔫 ∩ D).indicator (fun W ↦ ENNReal.ofReal
      (Real.exp (F.θ W + supSizeRate * c.ν * W.2.size + extentRate c.ν Λ * W.extent)) * y W) W ≤
        ENNReal.ofReal E)
    (hprod : ∀ p, ∑' W, {W | W ∈ F.groups ∧ W.IsMadeAt p ∧ W ∈ D}.indicator (fun W ↦
      ENNReal.ofReal (Real.exp (F.θ W + W.sizeWeight c.ν Λ) * #W.2.domain) *
        (Y W + ENNReal.ofReal (pairNorm ℂ w (F.subtracted W, H.activity (f W))))) W ≤
          ENNReal.ofReal Q)
    (hT : ∀ Γ ∈ T, ∀ W ∈ Γ, W ∈ D)
    (hf : ∀ Γ ∈ T, Set.InjOn f {W | W ∈ Γ})
    (hi : ∀ Γ ∈ T, ∀ W ∈ Γ, ∀ V ∈ Γ, H.Incompatible (f W) (f V) ↔ F.Incompatible W V)
    (hr : 2 ^ 9 * (2 + 16 * Real.log 2) ≤ r)
    (h₀ : (C.pi (k + 1) hk).IsVacuumBounded r H₀)
    (hα : 0 ≤ α) (hα' : 0 ≤ α') (hϖ : 0 ≤ ϖ) (hE : 0 ≤ E)
    (hK : K = boxCount c.ν Λ (unitConstant Λ) C.L C.M)
    (hJ : J = polymerRootCount (polymerRootRate c.ν Λ (unitConstant Λ) C.L) *
      ((C.L : ℝ) ^ 4 * Real.exp (-componentRate C.L r r₁)))
    (hsmall : Real.exp (1 / 50) * K * E ≤ 1 / 2)
    (hQ : 0 ≤ Q) (hQS : Q ≤ 2 * S * ρ)
    (hocc : 10368 * unitConstant Λ * Real.exp (1 / 60) * S * ρ ≤ c.ν)
    (hR : ∀ v, .inr v ∈ StepGroup.occurringVertices hk F P → R v ≤
      ENNReal.ofReal ((if v.touched = ∅ then
          if Disjoint v.polymer (collarCubes (C.pi (k + 1) hk) Λ'ᶜ (2 * q)) then α else α'
        else ϖ) * Real.exp (-(markedPolymerRate r - 2 * PolymerGrid.cKP r) * #v.polymer) *
        Real.exp (-componentRate C.L r r₁ * #(v.components.sup id)) *
        ∏ W ∈ v.touched, (D.indicator y W).toReal))
    (htot : 2 * J * α + 2 * J * α' + 3 * J * K * ϖ * E + oldRootedTotal K S E ρ ≤ c.ν / 2)
    {τ : ℝ} (hτ : τ ≤ c.ν / C.M) {U : StepGroup hk F P → ℝ≥0∞}
    (hU : ∀ A Δ, A.IsMadeAt (.inr Δ) → A.IsAtCollar Λ' q →
      U A ≤ A.groupProduct τ (A.weightProduct
        (StepGroup.clusterValueBox P (StepGroup.vacuumClusterBound P r)) id
        (Cubes.clusterWeight P H₀)
        (StepGroup.constituentActivity (D.indicator y)
          (T.indicator fun Γ ↦ pairNorm ℂ w (F.clusterNumber Γ, H.clusterWeight (Γ.map f))) R)))
    (n : κ × ℕ) {θ : StepGroup hk F P → ℝ}
    (hθ : ∀ A, A.IsMadeAt (.inl n) → θ A ≤ c.ν * A.toInsertionGroup.size C.M / 16) :
    ∑' A : StepGroup hk F P, {A | A.IsMadeAt (.inl n) ∧ A.IsAtCollar Λ' q}.indicator
      (fun A ↦ A.weightedSize (θ A) c.ν (3 / 4 * extentRate c.ν Λ) (U A)) A ≤
        ENNReal.ofReal (2 * Real.exp (2 * c.ν) / c.ν *
          sizeBoundTotal c.ν (2 * J * α + 2 * J * α') (3 * J * K * ϖ * E)
            (oldRootedTotal K S E ρ)) *
          ENNReal.ofReal (attachmentDecay γ (C.L ^ (k + 1)) C.M (extentRate c.ν Λ) n
            ((C.pi (k + 1) hk).unionSites (collarCubes (C.pi (k + 1) hk) Λ'ᶜ (2 * q)))) :=
  StepGroup.tsum_isAtCollar_le_pairNorm_of_isVacuumBounded H f w D T y Y
    ((C.pi (k + 1) hk).vacuumMajorant r P) R Λ' q r r₁ α α' ϖ ρ S E Q K J hF hZ hP hγ hΛ hc hD
    hold hprod hT hf hi hr ((C.pi (k + 1) hk).isVacuumBounded_vacuumMajorant r P) hα hα' hϖ hE hK
    hJ hsmall hQ hQS hocc hR htot hτ
    (fun A ↦ StepGroup.tsum_weightProduct_le (StepGroup.clusterBounds_vacuumClusterBound hP hr h₀)
      _ _ R A.vertexSet) hU n hθ

open Classical in
open scoped NNReal in
/-- **The collar bound for pairs with the constant of `eq:collar-bound`** ([WL]
`prop:collar-groups`(iii), `prop:torus-consistency`(iii)): when the bracket of `eq:collar-count` is
at most `4 E'_α`, `E'_α = 2 J α'` (the remark after `prop:collar-count`), the collar sum is at most
`8 e^{2ν} E'_α / ν` times the decay. The smallness `htot` and the bound `hbr` of the bracket are
assumed here; for `α = c_a ρ` they hold below the stopping coupling of
`exists_stoppingCouplingBound_collarTotals_pair`. The other hypotheses are those of
`StepGroup.tsum_isAtCollar_le_pairNorm_of_clusterValueBox`. The factor `3⁴` of `eq:collar-bound` for
the centres of exterior tensors and the step from `α' = ϖ_k` to `ϑ_k / ε_H` are not included. -/
theorem StepGroup.tsum_isAtCollar_le_pairNorm_of_le {ι : Type*}
    (H : HardCoreGas ι)
    (f : TermGroup C γ t.label.ord_le → ι) (w : ℝ≥0)
    (D : Set (TermGroup C γ t.label.ord_le)) (T : Set (Multiset (TermGroup C γ t.label.ord_le)))
    (y Y : TermGroup C γ t.label.ord_le → ℝ≥0∞) (H₀ : P → ℂ)
    (R : MarkedConstituent (C.pi k t.label.ord_le) (C.pi (k + 1) hk)
      (TermGroup C γ t.label.ord_le) → ℝ≥0∞)
    (Λ' : Finset (Site C.size)) (q : ℕ) (r r₁ α α' ϖ ρ S E Q K J : ℝ)
    (hF : F.IsDressed π c b a hG) (hZ : t.label.NoLargeFields)
    (hP : ∀ Z ∈ P, Cubes.IsConn Z)
    (hγ : IsStepLoops γ (C.L ^ (k + 1)) m hm ℓ Λ (C.L ^ 2 * C.M)) (hΛ : 2 ≤ Λ)
    (hc : CountConditions c.ν Λ C.L r r₁)
    (hD : ∀ W ∈ F.groups, W ∈ D → F.IsDeviationSpecies W)
    (hold : ∀ 𝔫, ∑' W, (F.deviationGroups 𝔫 ∩ D).indicator (fun W ↦ ENNReal.ofReal
      (Real.exp (F.θ W + supSizeRate * c.ν * W.2.size + extentRate c.ν Λ * W.extent)) * y W) W ≤
        ENNReal.ofReal E)
    (hprod : ∀ p, ∑' W, {W | W ∈ F.groups ∧ W.IsMadeAt p ∧ W ∈ D}.indicator (fun W ↦
      ENNReal.ofReal (Real.exp (F.θ W + W.sizeWeight c.ν Λ) * #W.2.domain) *
        (Y W + ENNReal.ofReal (pairNorm ℂ w (F.subtracted W, H.activity (f W))))) W ≤
          ENNReal.ofReal Q)
    (hT : ∀ Γ ∈ T, ∀ W ∈ Γ, W ∈ D)
    (hf : ∀ Γ ∈ T, Set.InjOn f {W | W ∈ Γ})
    (hi : ∀ Γ ∈ T, ∀ W ∈ Γ, ∀ V ∈ Γ, H.Incompatible (f W) (f V) ↔ F.Incompatible W V)
    (hr : 2 ^ 9 * (2 + 16 * Real.log 2) ≤ r)
    (h₀ : (C.pi (k + 1) hk).IsVacuumBounded r H₀)
    (hα : 0 ≤ α) (hα' : 0 ≤ α') (hϖ : 0 ≤ ϖ) (hE : 0 ≤ E)
    (hK : K = boxCount c.ν Λ (unitConstant Λ) C.L C.M)
    (hJ : J = polymerRootCount (polymerRootRate c.ν Λ (unitConstant Λ) C.L) *
      ((C.L : ℝ) ^ 4 * Real.exp (-componentRate C.L r r₁)))
    (hsmall : Real.exp (1 / 50) * K * E ≤ 1 / 2)
    (hQ : 0 ≤ Q) (hQS : Q ≤ 2 * S * ρ)
    (hocc : 10368 * unitConstant Λ * Real.exp (1 / 60) * S * ρ ≤ c.ν)
    (hR : ∀ v, .inr v ∈ StepGroup.occurringVertices hk F P → R v ≤
      ENNReal.ofReal ((if v.touched = ∅ then
          if Disjoint v.polymer (collarCubes (C.pi (k + 1) hk) Λ'ᶜ (2 * q)) then α else α'
        else ϖ) * Real.exp (-(markedPolymerRate r - 2 * PolymerGrid.cKP r) * #v.polymer) *
        Real.exp (-componentRate C.L r r₁ * #(v.components.sup id)) *
        ∏ W ∈ v.touched, (D.indicator y W).toReal))
    (htot : 2 * J * α + 2 * J * α' + 3 * J * K * ϖ * E + oldRootedTotal K S E ρ ≤ c.ν / 2)
    (hbr : sizeBoundTotal c.ν (2 * J * α + 2 * J * α') (3 * J * K * ϖ * E)
      (oldRootedTotal K S E ρ) ≤ 4 * (2 * J * α'))
    {τ : ℝ} (hτ : τ ≤ c.ν / C.M) {U : StepGroup hk F P → ℝ≥0∞}
    (hU : ∀ A Δ, A.IsMadeAt (.inr Δ) → A.IsAtCollar Λ' q →
      U A ≤ A.groupProduct τ (A.weightProduct
        (StepGroup.clusterValueBox P (StepGroup.vacuumClusterBound P r)) id
        (Cubes.clusterWeight P H₀)
        (StepGroup.constituentActivity (D.indicator y)
          (T.indicator fun Γ ↦ pairNorm ℂ w (F.clusterNumber Γ, H.clusterWeight (Γ.map f))) R)))
    (n : κ × ℕ) {θ : StepGroup hk F P → ℝ}
    (hθ : ∀ A, A.IsMadeAt (.inl n) → θ A ≤ c.ν * A.toInsertionGroup.size C.M / 16) :
    ∑' A : StepGroup hk F P, {A | A.IsMadeAt (.inl n) ∧ A.IsAtCollar Λ' q}.indicator
      (fun A ↦ A.weightedSize (θ A) c.ν (3 / 4 * extentRate c.ν Λ) (U A)) A ≤
        ENNReal.ofReal (8 * Real.exp (2 * c.ν) * (2 * J * α') / c.ν) *
          ENNReal.ofReal (attachmentDecay γ (C.L ^ (k + 1)) C.M (extentRate c.ν Λ) n
            ((C.pi (k + 1) hk).unionSites (collarCubes (C.pi (k + 1) hk) Λ'ᶜ (2 * q)))) := by
  refine (StepGroup.tsum_isAtCollar_le_pairNorm_of_clusterValueBox H f w D T y Y H₀ R Λ' q r r₁
    α α' ϖ ρ S E Q K J hF hZ hP hγ hΛ hc hD hold hprod hT hf hi hr h₀ hα hα' hϖ hE hK hJ hsmall hQ
    hQS hocc hR htot hτ hU n hθ).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
  have hν := c.ν_pos
  calc
    _ ≤ 2 * Real.exp (2 * c.ν) / c.ν * (4 * (2 * J * α')) :=
      mul_le_mul_of_nonneg_left hbr (by positivity)
    _ = _ := by ring

/-- **The smallness of the collar count for pairs below a stopping coupling** ([WL]
`prop:collar-count` and the remark after it): `exists_stoppingCouplingBound_collarTotals` in the
normalisation of `StepGroup.tsum_isAtCollar_le_pairNorm_of_le`, with `α = c_a ρ` and
`E'_α = 2 J α'`. The two conclusions are its hypotheses `htot` and `hbr`, with `S = C_S'`. The rates
of `ϖ` and `α'` in the reference coupling and `g ≤ b α'` are assumed as there. -/
theorem exists_stoppingCouplingBound_collarTotals_pair {Λ A₁ p₀ : ℝ}
    (cz : ℝ → DressedRunConstants Λ A₁ p₀) (ν β₀ K B d J b : ℝ)
    (hc : MonotoneOn cz (Set.Ici 0)) (hS₀ : 0 < (cz 0).CS') (hν : 0 < ν) (hβ₀ : 0 ≤ β₀)
    (hK : 0 ≤ K) (hd : 0 < d) (hJ : 0 < J) :
    ∃ s : StoppingCouplingBound, ∀ z : ℝ, 0 ≤ z →
    ∀ ca g ĝ ϖ α' E : ℝ, 0 ≤ 2 * J * ca → productionConstant ν β₀ (2 * J * ca) ≤ (cz z).CS' →
      0 < g → g ≤ s z → 0 < ĝ → ĝ ≤ s z →
      0 ≤ ϖ → ϖ ≤ B / cutoffRadius 1 d ĝ → 0 ≤ α' → α' ≤ B / cutoffRadius 1 d ĝ →
      g ≤ b * α' → 0 ≤ E → E ≤ ((cz z).Cc + 8 * (cz z).CS') * (cz z).params.rho g →
      2 * J * (ca * (cz z).params.rho g) + 2 * J * α' + 3 * J * K * ϖ * E +
          oldRootedTotal K (cz z).CS' E ((cz z).params.rho g) ≤ ν / 2 ∧
      sizeBoundTotal ν (2 * J * (ca * (cz z).params.rho g) + 2 * J * α') (3 * J * K * ϖ * E)
          (oldRootedTotal K (cz z).CS' E ((cz z).params.rho g)) ≤ 4 * (2 * J * α') := by
  obtain ⟨s, hs⟩ := exists_stoppingCouplingBound_collarTotals cz ν β₀ (3 * J * K) K B d (2 * J) b
    hc hS₀ hν hβ₀ (by positivity) hK hd (by positivity)
  refine ⟨s, fun z hz ca g ĝ ϖ α' E hA hprod hg hgs hĝ hĝs hϖ hϖB hα' hα'B hgα hE hE' ↦ ?_⟩
  obtain ⟨-, h2, h3⟩ := hs z hz (2 * J * ca) g ĝ ϖ α' E _ hA hprod hg hgs hĝ hĝs rfl hϖ hϖB hα'
    hα'B hgα hE hE'
  rw [← mul_assoc]
  exact ⟨by linarith, h3⟩

end CoreLean.WilsonLoop
