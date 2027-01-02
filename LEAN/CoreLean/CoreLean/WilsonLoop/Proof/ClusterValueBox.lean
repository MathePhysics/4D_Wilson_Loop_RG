module

public import CoreLean.WilsonLoop.Proof.CommonGroupProduct
public import CoreLean.WilsonLoop.Proof.CollarCountPair
public import CoreLean.WilsonLoop.Proof.UniformClusterWeights

/-!
# The box of bounded cluster values — [WL] `lem:group-weight`

In the proof of [WL] `lem:group-weight` the weights of the vacuum clusters, at every point of the
space of the step and at the reference data, are bounded by one number `φ̄(𝒞)`, and Core
`lem:fluctuation-kp`(iv) gives the smallness `9 N(𝒞) φ̄(𝒞) ≤ c`. The Lean form of these two facts
is the hypothesis `StepGroup.ClusterBounds P D φ φ₀ φ̄` on an evaluation set `D` with evaluation
`φ`. This file shows that the evaluation set can always be taken to be the *box*
`{f | ‖f Γ‖ ≤ φ̄ Γ for the clusters Γ of P}` of all cluster values bounded by `φ̄`, with `φ = id`.
On the box the uniform bound holds by definition, so only the reference bound `‖φ₀ Γ‖ ≤ φ̄ Γ` and
the smallness remain, and both follow from the vacuum bound `eq:vacuum-activity-bound` of one
dominating activity.

## Main definitions

* `StepGroup.clusterValueBox P φb`: the cluster values bounded by `φb` on the clusters of `P`.

## Main statements

* `StepGroup.clusterBounds_clusterValueBox_iff`: on the box, `ClusterBounds` is the reference
  bound and the smallness.
* `StepGroup.clusterBounds_iff_clusterValueBox`: `ClusterBounds` on any evaluation set is
  `ClusterBounds` on the box together with the values lying in the box.
* `StepGroup.exists_common_groupProduct_clusterValueBox`: the common product of
  `StepGroup.exists_common_groupProduct` on the box; it bounds every presentation with cluster
  values in the box, with no comparison of link factors left to check.
* `StepGroup.exists_common_groupProduct_of_isVacuumBounded`: the same for the cluster weights of
  activities dominated by one activity `Hm` with the vacuum bound at `κ ≥ 2⁹(2 + 16 log 2)`; the
  cluster bounds are then proved.
* `StepGroup.tsum_isAtCollar_le_pairNorm_of_isVacuumBounded`: the collar sum for pairs of
  `StepGroup.tsum_isAtCollar_le_pairNorm`, with its weighted cluster bound proved from the vacuum
  bound of `Hm`.

## References

* [WL] `lem:group-weight`, `eq:group-sup`, `prop:rooted-sums`, `prop:torus-consistency`(iii),
  `eq:collar-bound`; Core `lem:fluctuation-kp`(iv), `eq:vacuum-activity-bound`.
-/

public section

open Finset
open scoped ENNReal

namespace CoreLean.WilsonLoop.StepGroup

open TermConstituent

variable {C : CubeSystem} {k : ℕ} {hk : k + 1 ≤ C.k}

/-- **The box of bounded cluster values** (the proof of [WL] `lem:group-weight`): the functions
of multisets of unions of cubes whose value at each cluster `Γ` of `P` is bounded by `φb Γ` in
norm. When `φb = ‖clusterWeight P Hm ·‖` it contains the cluster weights of every activity
dominated by `Hm` (`Cubes.norm_clusterWeight_le`). -/
def clusterValueBox (P : Finset (Finset (C.pi (k + 1) hk).Idx))
    (φb : Multiset (Finset (C.pi (k + 1) hk).Idx) → ℝ) :
    Set (Multiset (Finset (C.pi (k + 1) hk).Idx) → ℂ) :=
  {f | ∀ Γ, Cubes.IsCluster P Γ → ‖f Γ‖ ≤ φb Γ}

variable {P : Finset (Finset (C.pi (k + 1) hk).Idx)}
  {φb φb' : Multiset (Finset (C.pi (k + 1) hk).Idx) → ℝ}
  {φ₀ : Multiset (Finset (C.pi (k + 1) hk).Idx) → ℂ}

@[simp] theorem mem_clusterValueBox {f : Multiset (Finset (C.pi (k + 1) hk).Idx) → ℂ} :
    f ∈ clusterValueBox P φb ↔ ∀ Γ, Cubes.IsCluster P Γ → ‖f Γ‖ ≤ φb Γ :=
  Iff.rfl

theorem clusterValueBox_mono (h : ∀ Γ, Cubes.IsCluster P Γ → φb Γ ≤ φb' Γ) :
    clusterValueBox P φb ⊆ clusterValueBox P φb' :=
  fun _ hf Γ hΓ ↦ (hf Γ hΓ).trans (h Γ hΓ)

/-- **The cluster bounds on the box** ([WL] `lem:group-weight`): with the box as evaluation set,
`ClusterBounds` is the reference bound `‖φ₀ Γ‖ ≤ φb Γ` and the smallness `9 N(Γ) φb(Γ) ≤ 1/1000` on
the clusters; the uniform bound holds by definition of the box. -/
theorem clusterBounds_clusterValueBox_iff :
    ClusterBounds P (clusterValueBox P φb) id φ₀ φb ↔
      (∀ Γ, Cubes.IsCluster P Γ → ‖φ₀ Γ‖ ≤ φb Γ) ∧
        ∀ Γ, Cubes.IsCluster P Γ → 9 * Cubes.clusterVolume Γ * φb Γ ≤ 1 / 1000 :=
  ⟨fun h ↦ ⟨h.norm_φ₀_le, h.small⟩, fun h ↦ ⟨h.1, fun Γ hΓ _ hx ↦ hx Γ hΓ, h.2⟩⟩

/-- **Every use of the cluster bounds factors through the box** ([WL] `lem:group-weight`):
`ClusterBounds` on an evaluation set `D` with evaluation `φ` holds if and only if it holds on the
box, with `φ = id`, and `φ` takes its values in the box. -/
theorem clusterBounds_iff_clusterValueBox {X : Type*} {D : Set X}
    {φ : X → Multiset (Finset (C.pi (k + 1) hk).Idx) → ℂ} :
    ClusterBounds P D φ φ₀ φb ↔
      ClusterBounds P (clusterValueBox P φb) id φ₀ φb ∧ ∀ x ∈ D, φ x ∈ clusterValueBox P φb :=
  ⟨fun h ↦ ⟨⟨h.norm_φ₀_le, fun Γ hΓ _ hx ↦ hx Γ hΓ, h.small⟩,
      fun x hx Γ hΓ ↦ h.norm_φ_le Γ hΓ x hx⟩,
    fun h ↦ ⟨h.1.norm_φ₀_le, fun Γ hΓ x hx ↦ h.2 x hx Γ hΓ, h.1.small⟩⟩

/-- **The link comparison on the box** (`eq:group-sup`): the factor of a link at a cluster value
in the box is at most the supremum of that factor over the box. So the link comparison of
`StepGroup.exists_common_groupProduct` holds on the box for every family of cluster values in it. -/
theorem linkFactor_le_iSup_clusterValueBox {β Y : Type*} (D' : Set Y)
    (ψ : Y → Multiset (Finset (C.pi (k + 1) hk).Idx) → ℂ)
    (hψ : ∀ y ∈ D', ψ y ∈ clusterValueBox P φb)
    (l : Finset β × Multiset (Finset (C.pi (k + 1) hk).Idx)) :
    ∀ y ∈ D', ‖linkFactor (ψ y) φ₀ l‖ₑ ≤ ⨆ x ∈ clusterValueBox P φb, ‖linkFactor x φ₀ l‖ₑ :=
  fun y hy ↦ le_iSup₂_of_le (f := fun x _ ↦ ‖linkFactor x φ₀ l‖ₑ) (ψ y) (hψ y hy) le_rfl

variable {κ : Type*} [DecidableEq κ] {γ : κ → List (Bond C.size)} {N : ℕ} {G : GaugeGroup N}
  {t : CoreTerm C G k} {d : κ → ℕ} {F : DressedLoopForm t γ (d := d)}

variable [Fintype κ] {Λ : ℝ} {c : DressedLoopConstants Λ} {π : ∀ i, UnitaryRep G (d i)}
  {b : DressedLoopBounds} {a : ℂ} {hG : G.LieInput}
  {m : ℕ} [NeZero m] {hm : C.L ^ (k + 1) * m = C.size} {ℓ : κ → Loop m} {r : ℕ}

/-- **A common product on the box** ([WL] `lem:group-weight`, `prop:torus-consistency`(iii)):
`StepGroup.exists_common_groupProduct` with the box of the values bounded by `φb` as evaluation
set. Its real value at a made group bounds the product of every presentation whose cluster values
lie in the box and whose vertex activities are dominated, with no link comparison to check.

The reference bound `h₀` and the smallness `hsmall` are assumed here (expected from Core
`lem:fluctuation-kp`(iv); `exists_common_groupProduct_of_isVacuumBounded` proves them from the
vacuum bound of one dominating activity). The charged vertex totals, the smallness of the totals
and the transport restriction are assumed as in `StepGroup.exists_common_groupProduct`. -/
theorem exists_common_groupProduct_clusterValueBox {τ Eα Eβ Eo : ℝ}
    (hF : F.IsDressed π c b a hG) (hP : ∀ Z ∈ P, Cubes.IsConn Z)
    (hγ : IsStepLoops γ (C.L ^ (k + 1)) m hm ℓ Λ r) (hΛ : 2 ≤ Λ) (hτ : τ ≤ c.ν / C.M)
    (h₀ : ∀ Γ, Cubes.IsCluster P Γ → ‖φ₀ Γ‖ ≤ φb Γ)
    (hsmall : ∀ Γ, Cubes.IsCluster P Γ → 9 * Cubes.clusterVolume Γ * φb Γ ≤ 1 / 1000)
    (act : TermConstituent γ t.label.ord_le hk → ℝ≥0∞)
    {w : TermConstituent γ t.label.ord_le hk → ℝ}
    (hR : VertexTotals hk F P c (fun v ↦ act v * Sum.elim (fun _ ↦ 1)
      (fun M ↦ ∏ Γ ∈ M.clusters, clusterCharge φb Γ) v) w (Eα + Eβ) Eo)
    (hα : 0 ≤ Eα) (hβ : 0 ≤ Eβ) (hE : Eα + Eβ + Eo ≤ c.ν / 2) :
    ∃ B : StepGroup hk F P → ℝ, (∀ A, 0 ≤ B A) ∧
      SizeBound c.ν (extentRate c.ν Λ) (sizeBoundTotal c.ν Eα Eβ Eo) B ∧
      ∀ (A : StepGroup hk F P) Δ, A.IsMadeAt (.inr Δ) →
        ENNReal.ofReal (B A) =
            A.groupProduct τ (A.weightProduct (clusterValueBox P φb) id φ₀ act) ∧
        ∀ {Y : Type*} (D' : Set Y) (ψ : Y → Multiset (Finset (C.pi (k + 1) hk).Idx) → ℂ)
          (u : TermConstituent γ t.label.ord_le hk → ℝ≥0∞),
          (∀ v ∈ A.vertexSet, u v ≤ act v) → (∀ y ∈ D', ψ y ∈ clusterValueBox P φb) →
          A.groupProduct τ (A.weightProduct D' ψ φ₀ u) ≤ ENNReal.ofReal (B A) := by
  obtain ⟨B, hB, hsize, h⟩ := exists_common_groupProduct hF hP hγ hΛ hτ
    (clusterBounds_clusterValueBox_iff.2 ⟨h₀, hsmall⟩) act hR hα hβ hE
  exact ⟨B, hB, hsize, fun A Δ hΔ ↦ ⟨(h A Δ hΔ).1, fun D' ψ u hu hψ ↦
    (h A Δ hΔ).2 D' ψ u hu fun _ _ l _ ↦ linkFactor_le_iSup_clusterValueBox D' ψ hψ l⟩⟩

/-- **A common product for the activities dominated by one vacuum-bounded activity**
([WL] `lem:group-weight` with Core `lem:fluctuation-kp`(iv), for
`prop:torus-consistency`(iii)). Let `Hm` satisfy the vacuum bound `eq:vacuum-activity-bound` at a
rate `κv ≥ 2⁹(2 + 16 log 2)` and dominate the reference activity `H₀`. Then there is one size
bound `B` on the groups of the smaller torus whose real value at a made group bounds the product
of every presentation whose activities `H y` are dominated by `Hm` and whose vertex activities
are dominated by `act`; the clusters are charged with `φ̄ = ‖clusterWeight P Hm‖`.

The cluster bounds of `StepGroup.exists_common_groupProduct` are proved here. The domination
`‖H₀ Z‖ ≤ ‖Hm Z‖` and the vacuum bound of `Hm` are assumed (expected from Core
`lem:activity-sum`(i) at the points of the space of the step, [WL] `sec:marked-polymers`, with
`Hm` their supremum `H̄` of Core `lem:fluctuation-kp`(iv), as in
`CubeGrid.exists_clusterWeight_majorant`); the charged vertex totals, the smallness of the
totals and the transport restriction are assumed as in `StepGroup.exists_common_groupProduct`. -/
theorem exists_common_groupProduct_of_isVacuumBounded {τ Eα Eβ Eo κv : ℝ}
    (hF : F.IsDressed π c b a hG) (hP : ∀ Z ∈ P, Cubes.IsConn Z)
    (hγ : IsStepLoops γ (C.L ^ (k + 1)) m hm ℓ Λ r) (hΛ : 2 ≤ Λ) (hτ : τ ≤ c.ν / C.M)
    (Hm H₀ : P → ℂ) (hκ : 2 ^ 9 * (2 + 16 * Real.log 2) ≤ κv)
    (hHm : (C.pi (k + 1) hk).IsVacuumBounded κv Hm) (h₀ : ∀ Z, ‖H₀ Z‖ ≤ ‖Hm Z‖)
    (act : TermConstituent γ t.label.ord_le hk → ℝ≥0∞)
    {w : TermConstituent γ t.label.ord_le hk → ℝ}
    (hR : VertexTotals hk F P c (fun v ↦ act v * Sum.elim (fun _ ↦ 1)
      (fun M ↦ ∏ Γ ∈ M.clusters, clusterCharge (fun Γ ↦ ‖Cubes.clusterWeight P Hm Γ‖) Γ) v)
      w (Eα + Eβ) Eo)
    (hα : 0 ≤ Eα) (hβ : 0 ≤ Eβ) (hE : Eα + Eβ + Eo ≤ c.ν / 2) :
    ∃ B : StepGroup hk F P → ℝ, (∀ A, 0 ≤ B A) ∧
      SizeBound c.ν (extentRate c.ν Λ) (sizeBoundTotal c.ν Eα Eβ Eo) B ∧
      ∀ (A : StepGroup hk F P) Δ, A.IsMadeAt (.inr Δ) →
        ∀ {Y : Type*} (D' : Set Y) (H : Y → P → ℂ)
          (u : TermConstituent γ t.label.ord_le hk → ℝ≥0∞),
          (∀ v ∈ A.vertexSet, u v ≤ act v) → (∀ y ∈ D', ∀ Z, ‖H y Z‖ ≤ ‖Hm Z‖) →
          A.groupProduct τ (A.weightProduct D' (fun y ↦ Cubes.clusterWeight P (H y))
            (Cubes.clusterWeight P H₀) u) ≤ ENNReal.ofReal (B A) := by
  have hB := fun M ↦ CubeGrid.IsVacuumBounded.weightedClusterBound hHm hP hκ M
  obtain ⟨hv, hs⟩ := clusterBounds_clusterValueBox_iff.1 <| clusterBounds_of_weightedClusterBound
    P _ id _ _ κv hκ hB (fun Γ _ ↦ Cubes.norm_clusterWeight_le h₀ Γ) fun Γ hΓ _ hx ↦ hx Γ hΓ
  obtain ⟨B, hB0, hsize, h⟩ :=
    exists_common_groupProduct_clusterValueBox hF hP hγ hΛ hτ hv hs act hR hα hβ hE
  exact ⟨B, hB0, hsize, fun A Δ hΔ {_} D' H u hu hH ↦ (h A Δ hΔ).2 D' _ u hu
    fun y hy Γ _ ↦ Cubes.norm_clusterWeight_le (hH y hy) Γ⟩

end CoreLean.WilsonLoop.StepGroup

namespace CoreLean.WilsonLoop

variable {C : CubeSystem} {κ : Type*} [DecidableEq κ] [Fintype κ]
  {γ : κ → List (Bond C.size)} {k : ℕ} {hk : k + 1 ≤ C.k}
  {N : ℕ} {G : GaugeGroup N} {t : CoreTerm C G k} {d : κ → ℕ}
  {F : DressedLoopForm t γ (d := d)} {P : Finset (Finset (C.pi (k + 1) hk).Idx)}
  {Λ : ℝ} {π : ∀ i, UnitaryRep G (d i)} {c : DressedLoopConstants Λ}
  {b : DressedLoopBounds} {a : ℂ} {hG : G.LieInput}
  {m : ℕ} [NeZero m] {hm : C.L ^ (k + 1) * m = C.size} {ℓ : κ → Loop m}

open Classical in
open scoped NNReal in
/-- **The collar sum for pairs with the vacuum bound** ([WL] `prop:torus-consistency`(iii),
`eq:collar-bound`, with `prop:rooted-sums`(iv) and Core `lem:fluctuation-kp`(iv)):
`StepGroup.tsum_isAtCollar_le_pairNorm` with the clusters charged with
`φ̄ = ‖clusterWeight P Hm‖`, where `Hm` satisfies the vacuum bound `eq:vacuum-activity-bound` at a
rate `r ≥ 2⁹(2 + 16 log 2)`. The weighted cluster bound `hB` of
`StepGroup.tsum_isAtCollar_le_pairNorm` is proved here; the vacuum bound of `Hm` is assumed
(expected from Core `lem:activity-sum`(i) at the points of the space of the step,
[WL] `sec:marked-polymers`, with `Hm` their supremum `H̄` of Core `lem:fluctuation-kp`(iv)), and all
other hypotheses are those of `StepGroup.tsum_isAtCollar_le_pairNorm`. -/
theorem StepGroup.tsum_isAtCollar_le_pairNorm_of_isVacuumBounded {ι : Type*} (H : HardCoreGas ι)
    (f : TermGroup C γ t.label.ord_le → ι) (w : ℝ≥0)
    (D : Set (TermGroup C γ t.label.ord_le)) (T : Set (Multiset (TermGroup C γ t.label.ord_le)))
    (y Y : TermGroup C γ t.label.ord_le → ℝ≥0∞)
    (Hm : P → ℂ)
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
    (hHm : (C.pi (k + 1) hk).IsVacuumBounded r Hm)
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
    {τ : ℝ} (hτ : τ ≤ c.ν / C.M) {p U : StepGroup hk F P → ℝ≥0∞}
    (hp : ∀ A : StepGroup hk F P,
      ∑' g : {g : StepGroup hk F P // g.vertexSet = A.vertexSet}, p g ≤
        ∏ v ∈ A.vertexSet, StepGroup.constituentActivity (D.indicator y)
          (T.indicator fun Γ ↦ pairNorm ℂ w (F.clusterNumber Γ, H.clusterWeight (Γ.map f)))
          (fun M ↦ R M * ∏ Γ ∈ M.clusters,
            StepGroup.clusterCharge (fun Γ ↦ ‖Cubes.clusterWeight P Hm Γ‖) Γ) v)
    (hU : ∀ A Δ, A.IsMadeAt (.inr Δ) → A.IsAtCollar Λ' q → U A ≤ A.groupProduct τ (p A))
    (n : κ × ℕ) {θ : StepGroup hk F P → ℝ}
    (hθ : ∀ A, A.IsMadeAt (.inl n) → θ A ≤ c.ν * A.toInsertionGroup.size C.M / 16) :
    ∑' A : StepGroup hk F P, {A | A.IsMadeAt (.inl n) ∧ A.IsAtCollar Λ' q}.indicator
      (fun A ↦ A.weightedSize (θ A) c.ν (3 / 4 * extentRate c.ν Λ) (U A)) A ≤
        ENNReal.ofReal (2 * Real.exp (2 * c.ν) / c.ν *
          sizeBoundTotal c.ν (2 * J * α + 2 * J * α') (3 * J * K * ϖ * E)
            (oldRootedTotal K S E ρ)) *
          ENNReal.ofReal (attachmentDecay γ (C.L ^ (k + 1)) C.M (extentRate c.ν Λ) n
            ((C.pi (k + 1) hk).unionSites (collarCubes (C.pi (k + 1) hk) Λ'ᶜ (2 * q)))) :=
  StepGroup.tsum_isAtCollar_le_pairNorm H f w D T y Y _ R Λ' q r r₁ α α' ϖ ρ S E Q K J hF hZ hP hγ
    hΛ hc hD hold hprod hT hf hi
    (fun M ↦ CubeGrid.IsVacuumBounded.weightedClusterBound hHm hP hr M) hα hα' hϖ hE hK hJ hsmall
    hQ hQS hocc hR htot hτ hp hU n hθ

end CoreLean.WilsonLoop
