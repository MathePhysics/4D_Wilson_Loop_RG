module

public import CoreLean.RetainedAdmissiblePrincipalHolomorphy
public import CoreLean.RetainedVariationalConstraintChart
public import CoreLean.WilsonLoop.Core.DeterminingBlockSites
public import CoreLean.WilsonLoop.Core.MeanTransportBridge
public import CoreLean.WilsonLoop.Core.TorusDeterminingSet
public import CoreLean.WilsonLoop.Lattice.ConfigCastMove

/-!
# The gauged move

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:gauged-move`) moves a configuration `W`
by a form `H` to `𝒢(H; W) = (e^{ia₀H}W)^g`, with the explicit gauge transformation `g` of
`eq:gauged-move`.  Every member of the chain is a gauged move of the next one
(`cor:chain-gauged`), and at complex pairs this formula defines the members.

Upstream has this configuration: `CoreLean.RetainedVariational.constraintChartMove`, the transform
of `e^{ia₀A}U` by the principal admissible transformation of `lem:admissible-explicit`(iii).  This
file states what the chain uses of it, and transports it to the fine lattice of the scales
(`DomainSeq.gaugedMove`), on which the moves of several sequences of domains are composed.

## Main definitions

* `CoreLean.RetainedVariational.MoveTransportChart`: the mean transports of a gauged move on a
  block are defined.
* `CoreLean.RetainedVariational.moveEndFactor`: the factors `ρ` of `eq:gauged-averages`.
* `CoreLean.WilsonLoop.DomainSeq.gaugedMove`: the gauged move of a sequence of domains.
* `CoreLean.WilsonLoop.DomainSeq.moveGauge`, `siteFactor`: its gauge transformation and its site
  factors.

## Main statements

For `constraintChartMove`, and with `gaugedMove` in the name for `DomainSeq.gaugedMove`:

* `axialOnBlock_constraintChartMove`: the axial gauge of the result, block by block, at a base in
  the axial gauge; `inAxialGauge_constraintChartMove`: at any base it is in the axial gauge of the
  base.
* `constraintChartMove_congr`: the locality on a union of blocks.
* `analyticAt_constraintChartMove`: the holomorphy in the base and the form there.
* `layerData_constraintChartMove`: the averages on the layers, `eq:gauged-averages`;
  `principalRelativeRatio_eq_expU` writes the first factor as `e^{ia_j𝖷(A)(c)}`.
* `principalAdmissibleTransformation_mul_factor`, `principalAdmissibleTransformation_chain`: the
  two formulas of `eq:gauged-move` for `g`.
* `DomainSeq.cast_gaugedMove`: the bridge.

## Implementation notes

`constraintChartMove` differs from the text of `def:gauged-move` in these points.

* **The normalisation.**  The Core's `g` makes the transports of the result along the chains
  trivial.  The transformation here makes them equal to those of the base.  For a base in the axial
  gauge, as in `cor:chain-gauged` and in `def:chain-pair`(ii), these are the same transformation
  (`principalAdmissibleTransformation_chain`).  For another base the two differ by a transformation
  which is trivial on the determining set, so that the averages of `eq:gauged-averages` are the
  same.  Two statements of the Core are about such a base.  `lem:gauged-covariance` holds for this
  move with `k` in the place of `k̄`, and the form with `k̄` fails for it at a base which is not
  axial.  The first bound of `eq:link-move` is about the transformation at the base `𝐔`, which need
  not be axial.
* **The rule.**  Only the rule `m` of the mean transports, the one of the steps.
* **The logarithm** in the site factors is the principal one, on the matrices with no spectrum on
  the closed negative half line.  The Core asks for a logarithm in `i𝔤ᶜ`.
* **The domain.**  `constraintChartMove` is a total function.  The Core defines the gauged move only
  where the objects of `eq:site-factors` are, and the statements which need it assume the charts.

## References

* Core, `def:gauged-move`, `eq:gauged-move`, `eq:gauged-averages`, `cor:chain-gauged`,
  `lem:admissible-explicit`, `eq:site-factors`, `eq:axial-gauge`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages RetainedGauge
  RetainedVariational RelativeAverage PairConcrete RetainedInteriorParentChain AxialReference
  RetainedGaugedBound Logarithm

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "Forms[" S "]" => Form1 N (SequenceAverages.N0 S)

namespace RetainedVariational

variable {S : SeqDom} {U U' : Config N (SequenceAverages.N0 S)}
  {A A' : Form1 N (SequenceAverages.N0 S)}

/-! ### The axial gauge -/

/-- **The charts of the transports of a gauged move on a block**: the mean transports of the
averages of `e^{ia₀A}U` and of the gauged move along the chains of the block `Δ(p)` are defined
(Core, `def:gauged-move`, "the objects of `eq:site-factors` are defined"). -/
def MoveTransportChart (S : SeqDom) (U : Cfg[S]) (A : Forms[S]) (p : BPt S) : Prop :=
  ∀ j < p.val.1, ∀ y : Site (nn (hS S) S.mT S.k (j + 1)), levelPoint S (j + 1) y ∈ S.Δy p.val →
    MeanTransportChartAt (averaged S (AverageHolo.moveC U (aC S • A)) j)
        (up (hS S) S.mT S.k j y) (hS S) ∧
      MeanTransportChartAt (averaged S (constraintChartMove S U A) j)
        (up (hS S) S.mT S.k j y) (hS S)

/-- **The transports of a gauged move on a block are those of the base** (Core,
`lem:admissible-explicit`(iii)). -/
theorem transportFromParent_constraintChartMove {p : BPt S} (h : MoveTransportChart S U A p)
    {j : ℕ} (hj : j < p.val.1) (x : Site (nn (hS S) S.mT S.k j))
    (hx : levelPoint S j x ∈ S.Δy p.val) :
    transportFromParent S .mean (constraintChartMove S U A) j x =
      transportFromParent S .mean U j x := by
  have hjk := hj.trans_le p.property.1
  have hy := parent_mem_determining_block S p hj x hx
  obtain ⟨h₁, h₂⟩ := h j hj _ hy
  have he : averaged S (constraintChartMove S U A) j =
      (averaged S (AverageHolo.moveC U (aC S • A)) j).gauge
        (principalAdmissibleTransformation S .mean U (AverageHolo.moveC U (aC S • A)) ∘
          SFCov.ups (hS S) S.mT S.k j) := SFCov.Mpow_gauge _ _ _ _ _ j hjk.le
  rw [he] at h₂
  set u := principalAdmissibleTransformation S .mean U (AverageHolo.moveC U (aC S • A)) with hu
  set z := up (hS S) S.mT S.k j (parent S j x) with hz
  set w := parentCoordinate S j x with hw
  have hrec : u (SFCov.ups (hS S) S.mT S.k j (LatticePaths.ofs z (BlockPaths.offP (hS S) w))) =
      (RelativeAverage.trans (averaged S U j) z (hS S) w)⁻¹ * u (SFCov.ups (hS S) S.mT S.k j z) *
        RelativeAverage.trans (averaged S (AverageHolo.moveC U (aC S • A)) j) z (hS S) w :=
    admissibleTransformationWith_chainRecursion S .mean _ U _ p hj _ hy _
  change RelativeAverage.trans (averaged S (constraintChartMove S U A) j) z (hS S) w =
    RelativeAverage.trans (averaged S U j) z (hS S) w
  rw [he, trans_gauge_on_chart _ _ _ _ h₁ h₂ w, Function.comp_apply, Function.comp_apply, hrec]
  group

/-- **The chain formula of `eq:gauged-move`**: at a base in the axial gauge on a block the gauge
transformation `g` of the move satisfies `g(x_n) = g(x_{n+1}) M^n(e^{ia₀A}U)(x_{n+1}, x_n)` along
the chains of the block.  With `principalAdmissibleTransformation_mul_factor`, its value
`v_j(y)⁻¹` at the point of the determining set, this is the Core's definition of `g`. -/
theorem principalAdmissibleTransformation_chain {p : BPt S} (hU : AxialOnBlock S p U)
    (W : Cfg[S]) {j : ℕ} (hj : j < p.val.1) (x : Site (nn (hS S) S.mT S.k j))
    (hx : levelPoint S j x ∈ S.Δy p.val) :
    principalAdmissibleTransformation S .mean U W (SFCov.ups (hS S) S.mT S.k j x) =
      principalAdmissibleTransformation S .mean U W
          (SFCov.ups (hS S) S.mT S.k (j + 1) (parent S j x)) *
        transportFromParent S .mean W j x := by
  have h := admissibleTransformationWith_chainRecursion S .mean
    (fun W : GLN => principalLog (W : Mat)) U W p hj _
    (parent_mem_determining_block S p hj x hx) (parentCoordinate S j x)
  have hT : blockTransport .mean (averaged S U j) (up (hS S) S.mT S.k j (parent S j x)) (hS S)
      (parentCoordinate S j x) = 1 := hU j hj x hx
  simp only [hT, _root_.inv_one, one_mul,
    ← parentCoordinate_eq_ofs S (hj.trans_le p.property.1) x] at h
  exact h

/-- **A gauged move is in the axial gauge if its base is** (Core, `def:gauged-move`,
`eq:axial-gauge`), block by block. -/
theorem axialOnBlock_constraintChartMove {p : BPt S} (h : MoveTransportChart S U A p)
    (hU : AxialOnBlock S p U) : AxialOnBlock S p (constraintChartMove S U A) :=
  fun j hj x hx ↦ (transportFromParent_constraintChartMove h hj x hx).trans (hU j hj x hx)

/-- **A gauged move is in the axial gauge of its base** (Core, `lem:admissible-explicit`(iii)). -/
theorem inAxialGauge_constraintChartMove (h : ∀ p, MoveTransportChart S U A p) :
    InAxialGauge S .mean U (constraintChartMove S U A) :=
  inAxialGauge_iff_transportFromParent.2 fun p _ hj x hx ↦
    transportFromParent_constraintChartMove (h p) hj x hx

/-! ### Locality and holomorphy -/

/-- **A gauged move is local** (Core, `def:gauged-move`: on a block it depends on the base and the
form on the bonds of the block only): on the bonds of a union of blocks it depends on the base and
the form on these bonds only. -/
theorem constraintChartMove_congr {X : Set (Site (SequenceAverages.N0 S))} (hX : IsBlockUnion S X)
    (hU : ∀ μ x, x ∈ X → x + unit _ μ ∈ X → U μ x = U' μ x)
    (hA : ∀ μ x, x ∈ X → x + unit _ μ ∈ X → A μ x = A' μ x) {μ : Fin 4}
    {x : Site (SequenceAverages.N0 S)} (hx : x ∈ X) (hx' : x + unit _ μ ∈ X) :
    constraintChartMove S U A μ x = constraintChartMove S U' A' μ x := by
  have hu : ∀ z ∈ X, principalAdmissibleTransformation S .mean U
      (AverageHolo.moveC U (aC S • A)) z = principalAdmissibleTransformation S .mean U'
        (AverageHolo.moveC U' (aC S • A')) z := fun z hz ↦ by
    have hp := mem_determiningBlockOfFine S z
    have hb : ∀ w, S.ef w ∈ S.Δy (determiningBlockOfFine S z).val → w ∈ X :=
      fun w hw ↦ hX _ z w hp hw hz
    exact principalAdmissibleTransformation_move_congr_on_determining_block S .mean _
      (fun j hj ↦ (by omega : 4 * hS S + 2 ≤ 4 * hS S + 4).trans
        (RetainedInteriorAveragesStep.level_size S
          (hj.trans_le (determiningBlockOfFine S z).property.1)))
      (fun ν w hw hw' ↦ hU ν w (hb _ hw) (hb _ hw'))
      (fun ν w hw hw' ↦ hA ν w (hb _ hw) (hb _ hw')) z hp
  simp only [constraintChartMove, Config.gauge, hu x hx, hu _ hx', AverageHolo.moveC,
    Pi.smul_apply, hU μ x hx hx', hA μ x hx hx']

/-- **A gauged move is holomorphic in the base and the form** (Core, `def:gauged-move`) on the
bonds of a union of blocks, where the base and the form are and the averages, transports and
logarithms of the blocks are in their charts. -/
theorem analyticAt_constraintChartMove {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {X : Set (Site (SequenceAverages.N0 S))} (hX : IsBlockUnion S X) {U : E → Cfg[S]}
    {A : E → Forms[S]} {e₀ : E}
    (hU : ∀ μ x, x ∈ X → x + unit _ μ ∈ X → AnalyticAt ℂ (fun e ↦ (U e μ x : Mat)) e₀)
    (hA : ∀ μ x, x ∈ X → x + unit _ μ ∈ X → AnalyticAt ℂ (fun e ↦ A e μ x) e₀)
    (hchart : ∀ p : BPt S, (∃ x ∈ X, S.ef x ∈ S.Δy p.val) →
      PrincipalAdmissibleTransformationAnalyticChart S .mean (U e₀)
        (AverageHolo.moveC (U e₀) (aC S • A e₀)) p) {μ : Fin 4}
    {x : Site (SequenceAverages.N0 S)} (hx : x ∈ X) (hx' : x + unit _ μ ∈ X) :
    AnalyticAt ℂ (fun e ↦ (constraintChartMove S (U e) (A e) μ x : Mat)) e₀ := by
  have hu : ∀ z ∈ X, AnalyticAt ℂ (fun e ↦ (principalAdmissibleTransformation S .mean (U e)
      (AverageHolo.moveC (U e) (aC S • A e)) z : Mat)) e₀ := fun z hz ↦ by
    have hp := mem_determiningBlockOfFine S z
    have hb : ∀ w, S.ef w ∈ S.Δy (determiningBlockOfFine S z).val → w ∈ X :=
      fun w hw ↦ hX _ z w hp hw hz
    exact principalAdmissibleTransformation_move_analyticAt_on_determining_block S .mean _
      (fun j hj ↦ (by omega : 4 * hS S + 2 ≤ 4 * hS S + 4).trans
        (RetainedInteriorAveragesStep.level_size S
          (hj.trans_le (determiningBlockOfFine S z).property.1)))
      U A e₀ (fun ν w hw hw' ↦ hU ν w (hb _ hw) (hb _ hw'))
      (fun ν w hw hw' ↦ hA ν w (hb _ hw) (hb _ hw')) (hchart _ ⟨z, hz, hp⟩) z hp
  have hm : AnalyticAt ℂ (fun e ↦ (AverageHolo.moveC (U e) (aC S • A e) μ x : Mat)) e₀ := by
    simp only [AverageHolo.moveC, Units.val_mul, expU_val, Pi.smul_apply]
    exact ((NormedSpace.exp_analytic _).comp_of_eq
      (((hA μ x hx hx').fun_const_smul (c := aC S)).fun_const_smul (c := Complex.I)) rfl).fun_mul
        (hU μ x hx hx')
  simp only [constraintChartMove, Config.gauge, Units.val_mul]
  exact ((hu x hx).fun_mul hm).fun_mul (inv_analyticAt (hu _ hx'))

/-! ### The averages on the layers -/

open scoped Classical in
/-- **The factor of the averages of a gauged move at an end of a bond of `Γ_j`** (Core,
`eq:gauged-averages`): `1` at a point of `Γ_j`, and the site factor `v^{(j)}(y)` of
`eq:site-factors` at a point `y` off `Ω_j`, a point of `Γ_{j-1}`. -/
def moveEndFactor (S : SeqDom) (U : Cfg[S]) (A : Forms[S]) : ℕ → Tor (ellT S.L S.mT) → GLN
  | 0, _ => 1
  | n + 1, y => if y ∈ S.Ω (n + 1) then 1 else
      principalAdmissibleStepFactor S .mean U n
        (principalAdmissibleFactorData S .mean U (AverageHolo.moveC U (aC S • A)) n).1
        (crd S (n + 1) y)

/-- The factor is `1` in `Ω_j`. -/
@[simp]
theorem moveEndFactor_of_mem {j : ℕ} {y : Tor (ellT S.L S.mT)} (hy : y ∈ S.Ω j) :
    moveEndFactor S U A j y = 1 := by
  cases j with
  | zero => rfl
  | succ n => exact ite_eq_left hy

/-- The factor off `Ω_j` is the site factor `v^{(j)}(y)` of `eq:site-factors`. -/
@[simp]
theorem moveEndFactor_of_notMem {n : ℕ} {y : Tor (ellT S.L S.mT)} (hy : y ∉ S.Ω (n + 1)) :
    moveEndFactor S U A (n + 1) y = principalAdmissibleStepFactor S .mean U n
      (principalAdmissibleFactorData S .mean U (AverageHolo.moveC U (aC S • A)) n).1
      (crd S (n + 1) y) :=
  ite_eq_right hy

/-- **The value of the principal admissible transformation of any configuration `W` at a point `y`
of `Γ_j`** is the inverse of the site factor `v_j(y)` of `eq:site-factors` (Core,
`lem:admissible-explicit`(iii)). -/
theorem principalAdmissibleTransformation_mul_factor {j : ℕ} (hj : j ≤ S.k)
    {y : Tor (ellT S.L S.mT)} (hy : y ∈ S.Γ j) (W : Cfg[S]) :
    principalAdmissibleTransformation S .mean U W (crd S 0 y) *
      (principalAdmissibleFactorData S .mean U W j).2 (crd S j y) = 1 := by
  have h := admissibleTransformationWith_top S .mean (fun W : GLN => principalLog (W : Mat)) U W
    ⟨(j, y), hj, hy⟩
  rw [ups_crd S hj hy.1.2] at h
  exact (congrArg (· * _) h).trans (inv_mul_cancel _)

/-- **The value of the gauge transformation of a gauged move at an end `y` of a bond of `Γ_j`**,
times the site factor `v_j(y)`: the factor `ρ` of `eq:gauged-averages` (Core,
`lem:admissible-explicit`(iii), `eq:gauged-averages`). -/
theorem principalAdmissibleTransformation_mul_eq_moveEndFactor (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
    {j : ℕ} (hj : j ≤ S.k) {y z : Tor (ellT S.L S.mT)} (hy : y ∈ S.TL j) (hy' : y ∉ S.Ω (j + 1))
    (hyz : y ∈ S.Ω j ∨ z ∈ S.Ω j) (hd : dist y z ≤ sp S.L S.k j) :
    principalAdmissibleTransformation S .mean U (AverageHolo.moveC U (aC S • A)) (crd S 0 y) *
      (principalAdmissibleFactorData S .mean U (AverageHolo.moveC U (aC S • A)) j).2 (crd S j y) =
        moveEndFactor S U A j y := by
  cases j with
  | zero => exact principalAdmissibleTransformation_mul_factor hj ⟨⟨by simp [S.Ω_zero], hy⟩, hy'⟩ _
  | succ n =>
    by_cases hΩ : y ∈ S.Ω (n + 1)
    · rw [principalAdmissibleTransformation_mul_factor hj ⟨⟨hΩ, hy⟩, hy'⟩]
      rw [moveEndFactor_of_mem hΩ]
    · have hn : n < S.k := hj
      set c := up (hS S) S.mT S.k n (crd S (n + 1) y) with hc
      have hcy : levelPoint S n c = y := (levelPoint_up S hn _).trans (levelPoint_crd S hj hy)
      have hΓ : y ∈ S.Γ n := by
        have h := constraintExterior_child_layer S hRM hn hy hΩ (hyz.resolve_left hΩ) hd c ?_
        · rwa [hcy] at h
        · have hs : 4 * hS S + 2 ≤ nn (hS S) S.mT S.k n :=
            (by omega : 4 * hS S + 2 ≤ 4 * hS S + 4).trans
              (RetainedInteriorAveragesStep.level_size S hn)
          have hb := bm_ofs (y := c) hs (inM_zero (hS S))
          rwa [LatticePaths.ofs_zero] at hb
      have h := principalAdmissibleTransformation_mul_factor (U := U) hn.le hΓ
        (AverageHolo.moveC U (aC S • A))
      have hcc : crd S n y = c := by
        rw [← hcy]
        exact RetainedInteriorStraddling.levelCoordinates S hn.le c
      rw [hcc] at h
      rw [moveEndFactor_of_notMem hΩ]
      refine (mul_assoc _ _ _).symm.trans ?_
      exact (congrArg (· * _) h).trans (one_mul _)

/-- **The averages of a gauged move on the bonds of the layers** (Core, `eq:gauged-averages`,
`lem:admissible-explicit`(i)): on a bond `c` of `Γ_j` the average `M^j` of the gauged move is the
configuration `W^{(j)}(c)` of the averaging procedure, here `principalRelativeRatio` times the
average of the base, between the factors `moveEndFactor` of its ends. -/
theorem layerData_constraintChartMove [NeZero N] (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM) (c : LBond S) :
    layerData S (constraintChartMove S U A) c =
      moveEndFactor S U A c.scale c.val.2.1 *
        (principalRelativeRatio S U A c.scale c.val.2.2 (crd S c.scale c.val.2.1) *
          layerData S U c) *
        (moveEndFactor S U A c.scale (S.bend c.scale c.val.2.1 c.val.2.2))⁻¹ := by
  obtain ⟨⟨j, y, μ⟩, hj, hy, hin, hy', hz'⟩ := c
  have he : y + SequenceIndex.step S j μ = S.bend j y μ := (SFBounds.bend_eq_step S j y μ).symm
  change j ≤ S.k at hj
  change y ∈ S.TL j at hy
  change y ∉ S.Ω (j + 1) at hy'
  change y ∈ S.Ω j ∨ y + SequenceIndex.step S j μ ∈ S.Ω j at hin
  change y + SequenceIndex.step S j μ ∉ S.Ω (j + 1) at hz'
  rw [he] at hin hz'
  have hz : S.bend j y μ ∈ S.TL j := S.bend_mem hy μ
  have hd := S.dist_bend j y μ
  have hcrd : crd S j (S.bend j y μ) = crd S j y + unit _ μ := by
    have h := RetainedInteriorStraddling.levelPoint_step S hj (crd S j y) μ
    rw [levelPoint_crd S hj hy, he] at h
    rw [← h, RetainedInteriorStraddling.levelCoordinates S hj]
  have h₁ := principalAdmissibleTransformation_mul_eq_moveEndFactor (U := U) (A := A) hRM hj hy hy'
    hin hd
  have h₂ := principalAdmissibleTransformation_mul_eq_moveEndFactor (U := U) (A := A) hRM hj hz hz'
    hin.symm (by rwa [dist_comm])
  have havg : averaged S (constraintChartMove S U A) j =
      (averaged S (AverageHolo.moveC U (aC S • A)) j).gauge
        (principalAdmissibleTransformation S .mean U (AverageHolo.moveC U (aC S • A)) ∘
          SFCov.ups (hS S) S.mT S.k j) := SFCov.Mpow_gauge _ _ _ _ _ j hj
  change averaged S (constraintChartMove S U A) j μ (crd S j y) = moveEndFactor S U A j y *
    (principalRelativeRatio S U A j μ (crd S j y) * averaged S U j μ (crd S j y)) *
      (moveEndFactor S U A j (S.bend j y μ))⁻¹
  rw [havg, averaged_eq_gauge_factorDataWith S .mean (fun W : GLN => principalLog (W : Mat)) U _
    j hj, ← h₁, ← h₂, hcrd, principalRelativeRatio, inv_mul_cancel_right]
  simp only [Config.gauge, Function.comp_apply, ups_crd S hj hy, ← hcrd, ups_crd S hj hz]
  group

/-- **The first factor of `eq:gauged-averages` for the rule `m`** (Core,
`lem:admissible-explicit`(ii)): on the domain of the principal logarithm the ratio is
`e^{ia_j𝖷(A)(c)}` with the relative average `𝖷(A)` at the base. -/
theorem principalRelativeRatio_eq_expU [NeZero N] {c : LBond S}
    (hc : PrincipalRelativeLogDomainAt S U A c) :
    principalRelativeRatio S U A c.scale c.val.2.2 (crd S c.scale c.val.2.1) =
      expU (Complex.I • ((c.ac : ℂ) • principalRelativeAverage S U A c)) := by
  rw [principalRelativeAverage_scaled, principalRelativeRatio,
    principalRelativeForm_normalized S U A _ _ _ hc, AverageHolo.moveC, mul_inv_cancel_right]

end RetainedVariational

/-! ### The gauged move of a sequence of domains -/

namespace WilsonLoop.DomainSeq

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] (D : DomainSeq S e he R)

/-- **The gauged move** `𝒢(H; W)` of a sequence of domains (Core, `def:gauged-move`) on the fine
lattice of the scales, so that the moves of several sequences can be composed: upstream's
`CoreLean.RetainedVariational.constraintChartMove` for `D.toSeqDom`, transported. -/
def gaugedMove (H : Form1 N S.size) (W : Config N S.size) : Config N S.size :=
  (constraintChartMove D.toSeqDom (W.cast D.size_eq_N0) (Form1.cast D.size_eq_N0 H)).cast
    D.size_eq_N0.symm

variable {D} {H H' : Form1 N S.size} {W W' : Config N S.size}

/-- **The bridge**: on upstream's lattice the gauged move is `constraintChartMove`. -/
theorem cast_gaugedMove : (D.gaugedMove H W).cast D.size_eq_N0 =
    constraintChartMove D.toSeqDom (W.cast D.size_eq_N0) (Form1.cast D.size_eq_N0 H) := by
  rw [gaugedMove, Config.cast_cast, Config.cast_rfl]

/-- The gauged move at a bond is upstream's at the transported bond. -/
theorem gaugedMove_apply (μ : Fin 4) (x : Site S.size) : D.gaugedMove H W μ x =
    constraintChartMove D.toSeqDom (W.cast D.size_eq_N0) (Form1.cast D.size_eq_N0 H) μ
      (x.cast D.size_eq_N0) := by
  rw [← cast_gaugedMove, Config.cast_apply_cast]

/-- The gauged move by the zero form is the base. -/
@[simp]
theorem gaugedMove_zero [NeZero N] : D.gaugedMove 0 W = W := by
  have h : Form1.cast D.size_eq_N0 (0 : Form1 N S.size) = 0 := map_zero (Form1.castₗ D.size_eq_N0)
  rw [gaugedMove, h, constraintChartMove_zero, Config.cast_cast, Config.cast_rfl]

/-- **A gauged move is in the axial gauge if its base is** (Core, `def:gauged-move`,
`eq:axial-gauge`), block by block. -/
theorem axialOnBlock_gaugedMove {p : BPt D.toSeqDom}
    (h : MoveTransportChart D.toSeqDom (W.cast D.size_eq_N0) (Form1.cast D.size_eq_N0 H) p)
    (hW : AxialOnBlock D.toSeqDom p (W.cast D.size_eq_N0)) :
    AxialOnBlock D.toSeqDom p ((D.gaugedMove H W).cast D.size_eq_N0) := by
  rw [cast_gaugedMove]
  exact axialOnBlock_constraintChartMove h hW

/-- **A gauged move is in the axial gauge of its base** (Core, `lem:admissible-explicit`(iii)). -/
theorem inAxialGauge_gaugedMove
    (h : ∀ p, MoveTransportChart D.toSeqDom (W.cast D.size_eq_N0) (Form1.cast D.size_eq_N0 H) p) :
    InAxialGauge D.toSeqDom .mean (W.cast D.size_eq_N0)
      ((D.gaugedMove H W).cast D.size_eq_N0) := by
  rw [cast_gaugedMove]
  exact inAxialGauge_constraintChartMove h

/-- **A gauged move is local** (Core, `def:gauged-move`): on the bonds of a union of blocks it
depends on the base and the form on these bonds only. -/
theorem gaugedMove_congr {Y : Finset (Site S.size)} (hY : D.IsBlockUnion Y)
    (hW : ∀ b ∈ bondsIn Y, W b.1 b.2 = W' b.1 b.2) (hH : ∀ b ∈ bondsIn Y, H b.1 b.2 = H' b.1 b.2)
    {b : Fin 4 × Site S.size} (hb : b ∈ bondsIn Y) :
    D.gaugedMove H W b.1 b.2 = D.gaugedMove H' W' b.1 b.2 := by
  simp only [gaugedMove_apply]
  obtain ⟨h₁, h₂⟩ := mem_bondsIn.1 hb
  refine constraintChartMove_congr (isBlockUnion_image_cast_iff.2 hY) ?_ ?_
    (Site.mem_image_cast.2 (by simpa using h₁))
    (by rw [← Site.cast_add_unit]; exact Site.mem_image_cast.2 (by simpa using h₂))
  · rintro μ _ ⟨x, hx, rfl⟩ hx'
    rw [← Site.cast_add_unit, Site.cast_mem_image_cast] at hx'
    simpa only [Config.cast_apply_cast] using hW (μ, x) (mem_bondsIn.2 ⟨hx, hx'⟩)
  · rintro μ _ ⟨x, hx, rfl⟩ hx'
    rw [← Site.cast_add_unit, Site.cast_mem_image_cast] at hx'
    simpa only [Form1.cast_apply_cast] using hH (μ, x) (mem_bondsIn.2 ⟨hx, hx'⟩)

/-- **A gauged move is holomorphic in the base and the form** (Core, `def:gauged-move`) on the
bonds of a union of blocks, where the base and the form are and the averages, transports and
logarithms of the blocks are in their charts. -/
theorem analyticAt_gaugedMove {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Y : Finset (Site S.size)} (hY : D.IsBlockUnion Y) {W : E → Config N S.size}
    {H : E → Form1 N S.size} {e₀ : E}
    (hW : ∀ b ∈ bondsIn Y, AnalyticAt ℂ (fun e ↦ (W e b.1 b.2 : Mat)) e₀)
    (hH : ∀ b ∈ bondsIn Y, AnalyticAt ℂ (fun e ↦ H e b.1 b.2) e₀)
    (hchart : ∀ p : BPt D.toSeqDom,
      (∃ x ∈ Y, D.toSeqDom.ef (x.cast D.size_eq_N0) ∈ D.toSeqDom.Δy p.val) →
        PrincipalAdmissibleTransformationAnalyticChart D.toSeqDom .mean ((W e₀).cast D.size_eq_N0)
          (AverageHolo.moveC ((W e₀).cast D.size_eq_N0)
            (aC D.toSeqDom • Form1.cast D.size_eq_N0 (H e₀))) p)
    {b : Fin 4 × Site S.size} (hb : b ∈ bondsIn Y) :
    AnalyticAt ℂ (fun e ↦ (D.gaugedMove (H e) (W e) b.1 b.2 : Mat)) e₀ := by
  simp only [gaugedMove_apply]
  obtain ⟨h₁, h₂⟩ := mem_bondsIn.1 hb
  refine analyticAt_constraintChartMove (U := fun e ↦ (W e).cast D.size_eq_N0)
    (A := fun e ↦ Form1.cast D.size_eq_N0 (H e)) (isBlockUnion_image_cast_iff.2 hY) ?_ ?_ ?_
    (Site.mem_image_cast.2 (by simpa using h₁))
    (by rw [← Site.cast_add_unit]; exact Site.mem_image_cast.2 (by simpa using h₂))
  · rintro μ _ ⟨x, hx, rfl⟩ hx'
    rw [← Site.cast_add_unit, Site.cast_mem_image_cast] at hx'
    simpa only [Config.cast_apply_cast] using hW (μ, x) (mem_bondsIn.2 ⟨hx, hx'⟩)
  · rintro μ _ ⟨x, hx, rfl⟩ hx'
    rw [← Site.cast_add_unit, Site.cast_mem_image_cast] at hx'
    simpa only [Form1.cast_apply_cast] using hH (μ, x) (mem_bondsIn.2 ⟨hx, hx'⟩)
  · rintro p ⟨_, ⟨x, hx, rfl⟩, hp⟩
    exact hchart p ⟨x, hx, hp⟩

/-- **The averages of a gauged move on the bonds of the layers** (Core, `eq:gauged-averages`),
read by `RetainedGauge.layerData`, which is our average `M^j` at the fields with values in `G`
(`DomainSeq.layerData_toLBond`). -/
theorem layerData_gaugedMove [NeZero N] (hRM : 2 * S.L ≤ R * S.L ^ e) (c : LBond D.toSeqDom) :
    layerData D.toSeqDom ((D.gaugedMove H W).cast D.size_eq_N0) c =
      moveEndFactor D.toSeqDom (W.cast D.size_eq_N0) (Form1.cast D.size_eq_N0 H) c.scale
          c.val.2.1 *
        (principalRelativeRatio D.toSeqDom (W.cast D.size_eq_N0) (Form1.cast D.size_eq_N0 H)
            c.scale c.val.2.2 (crd D.toSeqDom c.scale c.val.2.1) *
          layerData D.toSeqDom (W.cast D.size_eq_N0) c) *
        (moveEndFactor D.toSeqDom (W.cast D.size_eq_N0) (Form1.cast D.size_eq_N0 H) c.scale
          (D.toSeqDom.bend c.scale c.val.2.1 c.val.2.2))⁻¹ := by
  rw [cast_gaugedMove]
  exact layerData_constraintChartMove hRM c

/-! ### The gauge transformation and the site factors -/

section MoveGauge

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R}

variable (D) in
/-- **The gauge transformation of a gauged move** (Core, `eq:gauged-move`), on the fine lattice of
the scales: `𝒢(A; W) = (e^{ia₀A}W)^g`. -/
def moveGauge (A : Form1 N S.size) (W : Config N S.size) (x : Site S.size) : GLN :=
  principalAdmissibleTransformation D.toSeqDom .mean (W.cast D.size_eq_N0)
    (AverageHolo.moveC (W.cast D.size_eq_N0) (aC D.toSeqDom • Form1.cast D.size_eq_N0 A))
    (x.cast D.size_eq_N0)

variable (D) in
/-- **The site factors `v_j(y)` of a move of `W` by `A`** (Core, `eq:site-factors`), read at a fine
site `x`: the value at the point `y` of the determining set in whose block `x` lies, `j` the scale
of `y`. -/
def siteFactor (A : Form1 N S.size) (W : Config N S.size) (x : Site S.size) : GLN :=
  let p := determiningBlockOfFine D.toSeqDom (x.cast D.size_eq_N0)
  (principalAdmissibleFactorData D.toSeqDom .mean (W.cast D.size_eq_N0)
    (AverageHolo.moveC (W.cast D.size_eq_N0) (aC D.toSeqDom • Form1.cast D.size_eq_N0 A)) p.val.1).2
      (SequenceAverages.crd D.toSeqDom p.val.1 p.val.2)

/-- **A gauged move is a gauge transform of the move** (Core, `eq:gauged-move`). -/
theorem gaugedMove_eq_gauge (A : Form1 N S.size) (W : Config N S.size) :
    D.gaugedMove A W =
      (AverageHolo.moveC W (((S.spacing 0 : ℝ) : ℂ) • A)).gauge (D.moveGauge A W) := by
  funext μ x
  have hx : x.cast D.size_eq_N0 + unit _ μ = (x + unit _ μ).cast D.size_eq_N0 :=
    (Site.cast_add_unit _ _ _).symm
  rw [gaugedMove_apply, constraintChartMove, Config.gauge, Config.gauge, hx]
  simp only [moveGauge, AverageHolo.moveC, Config.cast_apply_cast, Pi.smul_apply,
    Form1.cast_apply_cast, aC, D.a0_toSeqDom]

/-- **The points of `T^{(n)}` whose scale is at most `n` belong to the determining set** (Core,
`def:lattices`(iii), `def:regular-fields`): such a point, read on the fine lattice, is the point of
`𝐁` in whose block it lies. -/
theorem centre_bptSite_determiningBlockOfFine {n : ℕ} (hn : n ≤ S.k) (y : (S.cells n hn).Idx)
    (hy : D.toDomSeq.sc ((S.cells n hn).centre y) ≤ n) :
    let p := determiningBlockOfFine D.toSeqDom (((S.cells n hn).centre y).cast D.size_eq_N0)
    (S.cells p.val.1 p.2.1).centre (D.bptSite p) = (S.cells n hn).centre y := by
  intro p
  set x := (S.cells n hn).centre y with hx
  obtain ⟨hs, hxp⟩ := D.sc_eq_and_mem_sites_of_ef_mem_Δy p
    (mem_determiningBlockOfFine D.toSeqDom (x.cast D.size_eq_N0))
  rw [← CubeGrid.mem_sites.1 hxp]
  refine CubeGrid.centre_cubeOf_eq_self_iff.2 fun μ ↦ ?_
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (hs ▸ hy)
  refine Blocks.IsMul.of_mul (l := S.L ^ m) ?_
  change Blocks.IsMul (S.L ^ p.val.1 * S.L ^ m) _
  rw [← pow_add, ← hm]
  exact (S.cells n hn).isMul_centre y μ

/-- **At a point of the determining set the gauge transformation of a gauged move is the inverse of
the site factor** (Core, `lem:admissible-explicit`(iii)): at the centre of a cell of `T^{(n)}` whose
scale is at most `n`. -/
theorem moveGauge_mul_siteFactor (A : Form1 N S.size) (W : Config N S.size) {n : ℕ} (hn : n ≤ S.k)
    (y : (S.cells n hn).Idx) (hy : D.toDomSeq.sc ((S.cells n hn).centre y) ≤ n) :
    D.moveGauge A W ((S.cells n hn).centre y) * D.siteFactor A W ((S.cells n hn).centre y) = 1 := by
  set x := (S.cells n hn).centre y with hx
  set p := determiningBlockOfFine D.toSeqDom (x.cast D.size_eq_N0) with hp
  have hc : (S.cells p.val.1 p.2.1).centre (D.bptSite p) = x :=
    D.centre_bptSite_determiningBlockOfFine hn y hy
  have h := principalAdmissibleTransformation_mul_factor (U := W.cast D.size_eq_N0) p.2.1 p.2.2
    (AverageHolo.moveC (W.cast D.size_eq_N0) (aC D.toSeqDom • Form1.cast D.size_eq_N0 A))
  have he : crd D.toSeqDom 0 p.val.2 = x.cast D.size_eq_N0 := by
    rw [← D.emb_centre_bptSite p, hc]
    exact D.crd_zero_emb x
  rw [he] at h
  exact h

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **The gauge transformation of a gauged move is holomorphic in the form** (Core,
`def:gauged-move`, `lem:admissible-explicit`) at the sites of a union of blocks, where the averages,
transports and logarithms of the blocks are in their charts. -/
theorem analyticAt_moveGauge {Y : Finset (Site S.size)} (hY : D.IsBlockUnion Y)
    {W : Config N S.size} {H : E → Form1 N S.size} {e₀ : E}
    (hH : ∀ b ∈ bondsIn Y, AnalyticAt ℂ (fun e ↦ H e b.1 b.2) e₀)
    (hchart : ∀ p : BPt D.toSeqDom,
      (∃ x ∈ Y, D.toSeqDom.ef (x.cast D.size_eq_N0) ∈ D.toSeqDom.Δy p.val) →
        PrincipalAdmissibleTransformationAnalyticChart D.toSeqDom .mean (W.cast D.size_eq_N0)
          (AverageHolo.moveC (W.cast D.size_eq_N0)
            (aC D.toSeqDom • Form1.cast D.size_eq_N0 (H e₀))) p)
    {x : Site S.size} (hx : x ∈ Y) :
    AnalyticAt ℂ (fun e ↦ (D.moveGauge (H e) W x : Mat)) e₀ := by
  have hp := mem_determiningBlockOfFine D.toSeqDom (x.cast D.size_eq_N0)
  have hb : ∀ w, D.toSeqDom.ef w ∈
      D.toSeqDom.Δy (determiningBlockOfFine D.toSeqDom (x.cast D.size_eq_N0)).val →
        w ∈ Site.cast D.size_eq_N0 '' (Y : Set (Site S.size)) := fun w hw ↦
    isBlockUnion_image_cast_iff.2 hY _ (x.cast D.size_eq_N0) w hp hw ⟨x, hx, rfl⟩
  refine principalAdmissibleTransformation_move_analyticAt_on_determining_block D.toSeqDom .mean _
    (fun j hj ↦ (by omega : 4 * hS D.toSeqDom + 2 ≤ 4 * hS D.toSeqDom + 4).trans
      (RetainedInteriorAveragesStep.level_size D.toSeqDom (hj.trans_le
        (determiningBlockOfFine D.toSeqDom (x.cast D.size_eq_N0)).property.1)))
    (fun _ ↦ W.cast D.size_eq_N0) (fun e ↦ Form1.cast D.size_eq_N0 (H e)) e₀
    (fun _ _ _ _ ↦ analyticAt_const) (fun μ w hw hw' ↦ ?_) (hchart _ ⟨x, hx, hp⟩) _ hp
  obtain ⟨w, hwY, rfl⟩ := hb w hw
  replace hw' := hb _ hw'
  rw [← Site.cast_add_unit, Site.cast_mem_image_cast] at hw'
  simpa only [Form1.cast_apply_cast] using hH (μ, w) (mem_bondsIn.2 ⟨hwY, hw'⟩)

/-- **The site factors are holomorphic in the form** at the points of the determining set, where the
gauge transformation of the gauged move is. -/
theorem analyticAt_siteFactor {W : Config N S.size} {H : E → Form1 N S.size} {e₀ : E} {n : ℕ}
    (hn : n ≤ S.k) (y : (S.cells n hn).Idx)
    (hy : D.toDomSeq.sc ((S.cells n hn).centre y) ≤ n)
    (h : AnalyticAt ℂ (fun e ↦ (D.moveGauge (H e) W ((S.cells n hn).centre y) : Mat)) e₀) :
    AnalyticAt ℂ (fun e ↦ (D.siteFactor (H e) W ((S.cells n hn).centre y) : Mat)) e₀ := by
  have e (e : E) : D.siteFactor (H e) W ((S.cells n hn).centre y) =
      (D.moveGauge (H e) W ((S.cells n hn).centre y))⁻¹ :=
    (inv_eq_of_mul_eq_one_right (D.moveGauge_mul_siteFactor (H e) W hn y hy)).symm
  simp only [e]
  exact inv_analyticAt h

end MoveGauge

end WilsonLoop.DomainSeq

end CoreLean
