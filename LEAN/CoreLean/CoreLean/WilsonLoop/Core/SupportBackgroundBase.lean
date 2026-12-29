module

public import CoreLean.WilsonLoop.Core.BackgroundFieldNumbers
public import CoreLean.WilsonLoop.Core.Minimiser
public import CoreLean.WilsonLoop.Core.PropagatorNumbers
public import CoreLean.WilsonLoop.Core.SupportBackgroundField

/-!
# The background field on the supports of a sequence — `thm:background-field` with `thm:support`

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) states `thm:background-field` on a support
`W` of a sequence (`thm:support`): at a minimal configuration `U₀` on `W` of data `V₀` regular on
`W` with a constant `ε` (`C'_dε ≤ a^v_1`), given with a continuation off `W`
(`lem:support-continuation`), the function `B ↦ 𝓗(𝔟_B)` exists on the polydisc `‖B‖_∞ ≤ C_dε`, is
bounded by `B₆‖B‖`, and the transform `(e^{ia₀𝓗(𝔟_B)}U₀)^{w_B}` is the minimal configuration on
`W` for `e^{iB}V₀` (`eq:moved-minimiser`).  The identities of the chain
(`prop:chain-identities`(i), (ii)) are this statement read at the members of the chain.

This file states the conclusion at one base (`DomainSeq.IsSupportBackgroundBase`) and the theorem
for all the supports of all the sequences with fixed numbers (`HasSupportBackgroundField`, a named
`Prop`, as `MinimalOrbit` is for `thm:minimiser`), and proves that at such a base the moved
configuration of the chosen field at the rows of data `V` is minimal for `V`.  The `Prop` holds in
the regime of `thm:minimiser` (`eventually_hasSupportBackgroundField`, from
`lem:support-moved-minimiser`).

## Main definitions

* `CoreLean.WilsonLoop.DomainSeq.IsSupportBackgroundBase D hG W a^v_0 V₀ U₀ r B₆`: at the base
  `(V₀, U₀)` (`U₀` a field of the fine lattice, the continuation) on the support `W`, there is a
  Landau family on the polydisc of radius `r`, it is unique, and the moved configuration of every
  such family at the real rows of the polydisc is minimal on `W` in `𝔘_W(a^v_0)` for the moved data,
  and the gauge transformation `w_B` of `thm:background-field`(iii) takes its values in `G` there.
* `CoreLean.WilsonLoop.HasSupportBackgroundField K hr hG P Kd`: `thm:background-field`(ii), (iii)
  with `thm:support` at the numbers `K` of `thm:minimiser`, `P` (the range `R₁`) of
  `thm:propagators` and `Kd` of `thm:background-field`, at every continuation with the bounds
  `eq:base-setting`.

## Main statements

* `CoreLean.WilsonLoop.HasSupportBackgroundField.isSupportBackgroundBase`: under the theorem, a
  continuation of a minimal configuration with the bounds `eq:base-setting` is a base.
* `CoreLean.WilsonLoop.DomainSeq.IsSupportBackgroundBase.supportedMinimalField`: at such a base, for
  data `V` near `V₀` whose rows lie in the polydisc, the moved configuration of the chosen field
  (`supportBackgroundField`) at these rows is minimal on `W` for `V`, in the axial gauge of `U₀`.
* `DomainSeq.IsSupportBackgroundBase.principalAdmissibleTransformation_mem_dataRows`:
  the transformation `w_B` of the moved configuration at these rows takes its values in `G`.

## Implementation notes

* **The continuation.**  The Core forms the operators of `thm:background-field` on a support at a
  continuation of `U₀` to a set `𝒩` as in `lem:base-setting` with the bounds `eq:base-setting`
  with the constant `a^v_0` (`thm:support`, `lem:support-continuation`).  It never asserts that
  such a continuation exists, and `HasSupportBackgroundField` does not either: every continuation
  with these bounds is a base.  The set `𝒩` and the bounds are upstream's
  `RetainedBaseNeighbourhood` and `RetainedBaseFieldBounds`, with which upstream states
  `lem:base-setting` and `lem:support-continuation` (`retained_support_continuation`).
* **The supports** are those of `def:support` (`DomainSeq.Support`, with the numbers `M₁ = L^{eM₁}`
  and `R₂`), so that the collar of upstream's supported theorems is available.

## References

* Core, `thm:background-field`(ii), (iii), `eq:moved-minimiser`, `thm:support`,
  `lem:support-continuation`, `thm:critical`(ii), `prop:chain-identities`.
-/

@[expose] public section

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedVariational SequenceIndex PairConcrete RetainedGauge

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ}
  [NeZero R]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

namespace DomainSeq

variable (D : DomainSeq S e he R)

/-- **The background field at one base on a support** (Core, `thm:background-field`(ii), (iii) on
the support `W`, `thm:support`, `thm:critical`(ii)): at the data `V₀` and the field `U₀` of the
fine lattice (the base on `W` with its continuation), with the closed union of the cells of `W` as
the Dirichlet domain,

* there is a Landau family on the polydisc `‖B‖_∞ ≤ r` with the constant `B₆`;
* the Landau critical field with the bound `B₆‖B‖` is unique at the real rows of the polydisc;
* for every such family `φ` and every real row `B` of the polydisc, the transform of
  `e^{ia₀φ(B)}U₀` by the principal admissible transformation is minimal on `W` in the class
  `𝔘_W(a^v_0)` for the moved data `e^{iB}V₀`, and in the axial gauge of `U₀`
  (`eq:moved-minimiser`), and the principal admissible transformation takes its values in `G`.

The last clause, the values in `G` of the transformation `w_B` of `thm:background-field`(iii) at
the real rows, follows from upstream's `retained_background_gauge_chart_on_blocks` when `B₆r` is
small and `U₀` satisfies upstream's chart condition on the blocks of the determining set
(`CoreLean.RetainedVariational.exists_principalAdmissibleTransformation_moveC_mem_carrier`). -/
structure IsSupportBackgroundBase (hG : G.LieInput) (W : Finset (Site S.size)) (a₀v : ℝ)
    (V₀ : Data G S) (U₀ : GField G S.size) (r B₆ : ℝ) : Prop where
  /-- There is a Landau family on the polydisc. -/
  exists_isLandauFamilyOn : ∃ φ, IsLandauFamilyOn D.toSeqDom hG (S.toTorus W) (V₀.toLayer D)
    (U₀.toConfig.cast D.size_eq_N0) r B₆ φ
  /-- The uniqueness of `thm:critical`(ii) on the polydisc. -/
  isLandauUniqueOn : IsLandauUniqueOn D.toSeqDom hG (S.toTorus W) (V₀.toLayer D)
    (U₀.toConfig.cast D.size_eq_N0) r B₆
  /-- The moved configuration of a Landau family is minimal on `W` for the moved data. -/
  supportedMinimalField : ∀ φ, IsLandauFamilyOn D.toSeqDom hG (S.toTorus W) (V₀.toLayer D)
      (U₀.toConfig.cast D.size_eq_N0) r B₆ φ → ∀ B ∈ rowPolydisc G (LBond D.toSeqDom) r,
    SupportedMinimalField D.toSeqDom hG (Site.cast D.size_eq_N0 '' (W : Set (Site S.size))) a₀v
        (retainedBackgroundMovedData (V₀.toLayer D) B)
        (restrictSupport D.toSeqDom (Site.cast D.size_eq_N0 '' (W : Set (Site S.size)))
          (constraintChartMove D.toSeqDom (U₀.toConfig.cast D.size_eq_N0) (φ B))) ∧
      InAxialGauge D.toSeqDom .mean (U₀.toConfig.cast D.size_eq_N0)
        (constraintChartMove D.toSeqDom (U₀.toConfig.cast D.size_eq_N0) (φ B))
  /-- The gauge transformation `w_B` of the moved minimiser, the principal admissible
  transformation of the move, takes its values in `G` at the real rows (`thm:background-field`(iii):
  "with values in `G` for `B` with values in `𝔤`"). -/
  principalAdmissibleTransformation_mem : ∀ φ, IsLandauFamilyOn D.toSeqDom hG (S.toTorus W)
      (V₀.toLayer D) (U₀.toConfig.cast D.size_eq_N0) r B₆ φ →
    ∀ B ∈ rowPolydisc G (LBond D.toSeqDom) r, ∀ x,
      principalAdmissibleTransformation D.toSeqDom .mean (U₀.toConfig.cast D.size_eq_N0)
        (AverageHolo.moveC (U₀.toConfig.cast D.size_eq_N0) (aC D.toSeqDom • φ B)) x ∈ G.carrier

variable {D} {hG : G.LieInput} {W : Finset (Site S.size)} {a₀v : ℝ} {V₀ V : Data G S}
  {U₀ : GField G S.size} {r B₆ : ℝ}

/-- **At a base the chosen field is a Landau family.** -/
theorem IsSupportBackgroundBase.isLandauFamilyOn_supportBackgroundField
    (h : D.IsSupportBackgroundBase hG W a₀v V₀ U₀ r B₆) :
    IsLandauFamilyOn D.toSeqDom hG (S.toTorus W) (V₀.toLayer D) (U₀.toConfig.cast D.size_eq_N0) r
      B₆ (D.supportBackgroundField hG W V₀ U₀ r B₆) :=
  isLandauFamilyOn_backgroundFieldOn h.exists_isLandauFamilyOn

/-- **The moved configuration of the chosen field at the rows of data `V` is minimal for `V`**
(Core, `eq:moved-minimiser` on a support): at a base, if the rows `B = (1/i) log(V V₀⁻¹)` lie in the
real polydisc and `‖V(c)V₀(c)⁻¹ - 1‖ < 1` on the bonds of the layers (so that `e^{iB}V₀ = V`), the
transform of `e^{ia₀𝓗(𝔟_B)}U₀` by the principal admissible transformation is minimal on `W` for `V`
and in the axial gauge of `U₀`. -/
theorem IsSupportBackgroundBase.supportedMinimalField_dataRows
    (h : D.IsSupportBackgroundBase hG W a₀v V₀ U₀ r B₆)
    (hB : D.dataRows V V₀ ∈ rowPolydisc G (LBond D.toSeqDom) r)
    (hV : ∀ c, ‖((V.toLayer D c * (V₀.toLayer D c)⁻¹ : Matˣ) : Mat) - 1‖ < 1) :
    SupportedMinimalField D.toSeqDom hG (Site.cast D.size_eq_N0 '' (W : Set (Site S.size))) a₀v
        (V.toLayer D)
        (restrictSupport D.toSeqDom (Site.cast D.size_eq_N0 '' (W : Set (Site S.size)))
          (constraintChartMove D.toSeqDom (U₀.toConfig.cast D.size_eq_N0)
            (D.supportBackgroundField hG W V₀ U₀ r B₆ (D.dataRows V V₀)))) ∧
      InAxialGauge D.toSeqDom .mean (U₀.toConfig.cast D.size_eq_N0)
        (constraintChartMove D.toSeqDom (U₀.toConfig.cast D.size_eq_N0)
          (D.supportBackgroundField hG W V₀ U₀ r B₆ (D.dataRows V V₀))) := by
  have hm := h.supportedMinimalField _ h.isLandauFamilyOn_supportBackgroundField _ hB
  rwa [show retainedBackgroundMovedData (V₀.toLayer D) (D.dataRows V V₀) = V.toLayer D from
    funext fun c ↦ retainedBackgroundMovedData_dataRows (hV c)] at hm

/-- **The transformation of the moved minimiser at the rows of data `V` is real** (Core,
`thm:background-field`(iii)): at a base, if the rows `B = (1/i) log(V V₀⁻¹)` lie in the real
polydisc, the principal admissible transformation of the moved configuration takes its values in
`G`. -/
theorem IsSupportBackgroundBase.principalAdmissibleTransformation_mem_dataRows
    (h : D.IsSupportBackgroundBase hG W a₀v V₀ U₀ r B₆)
    (hB : D.dataRows V V₀ ∈ rowPolydisc G (LBond D.toSeqDom) r) (x) :
    principalAdmissibleTransformation D.toSeqDom .mean (U₀.toConfig.cast D.size_eq_N0)
      (D.supportMovedConfig hG W V V₀ U₀ r B₆) x ∈ G.carrier :=
  h.principalAdmissibleTransformation_mem _ h.isLandauFamilyOn_supportBackgroundField _ hB x

end DomainSeq

/-! ### The theorem at fixed numbers -/

/-- **The background field on the supports of the sequences** (Core, `thm:background-field`(ii),
(iii) with `thm:support`, `lem:support-continuation`, `thm:critical`(ii)), at the numbers `K` of
`thm:minimiser` (the side `L`, `M₁ = L^{eM₁}`, `R₂`, `a^v_0`, `a^v_1`), the range `R₁` of
`thm:propagators` with `L(20 + 5R₁) + 6 ≤ R₂` (`P`) and the numbers `Kd` of `thm:background-field`:
on every sequence which fits `K` (`DomainSeq.FitsBlock`) and has a block size `M ≥ L R₂ M₁` and a
separation `R ≥ 27` (`cor:minimiser-regular`), at every support `W` of `def:support`, data `V₀`
regular on `W` with a constant `ε ≥ 0` with `C'_dε ≤ a^v_1`, and minimal configuration `U₀` on `W`
of `V₀` in the class `𝔘_W(a^v_0)`, **every** continuation `U` of `U₀` which satisfies the bounds
`eq:base-setting` with the constant `a^v_0` on a set `𝒩` as in `lem:base-setting` for the Dirichlet
domain `W` (the sites within `(20 + 5R₁)M₁a_j` of the points near `W` in the layer `j`, upstream's
`RetainedBaseNeighbourhood`) is a base of the background field on the polydisc `‖B‖_∞ ≤ C_dε` with
the constant `B₆` (`DomainSeq.IsSupportBackgroundBase`).

This is the form of `thm:support`: the field `U₀` at which the operators are formed "is given with
a continuation to the bonds of a set `𝒩` as in `lem:base-setting` for the Dirichlet domain `W`
which satisfies the bounds `eq:base-setting` on `𝒩` … with the constant `a^v_0`"; the Core never
asserts that such a continuation exists (in the chain the members on `W⁺` provide it, the remark
after `def:chain-members`).  The values of `U` off `𝒩` are not read by the operators with the
Dirichlet domain `W` (the remark before `lem:support-continuation`).  The condition
`20 M₁ a_k < ℓ_𝕋` of `DomainSeq.FitsBlock` is the standing one of the Core (the remark before
`thm:walks`); the others of `FitsBlock` follow from `M ≥ L R₂ M₁`.  The separation `RM ≥ 6LR₁M₁` of
`lem:base-setting` follows from `M ≥ L R₂ M₁` and `R ≥ 27` (`PropagatorNumbers.six_mul_le_mul`);
its smallness `(20L + 3R₁)M₁L³a^v_0 ≤ c'_5` is one of the upper bounds on `a^v_0` of
`thm:minimiser` which `MinimiserConstants` omits.  The clause
`IsSupportBackgroundBase.principalAdmissibleTransformation_mem` (the values in `G` of `w_B`) needs
two more smallness conditions which neither `MinimiserConstants` nor `BackgroundFieldNumbers`
carries, with the constant `c(G, L)` of upstream's `retained_background_gauge_chart_on_blocks`
(`RetainedVariational.exists_principalAdmissibleTransformation_moveC_mem_carrier`): `L²a^v_0 ≤ c`,
with upstream's chart condition on the blocks of the determining set at `U`, which is to come from
`U₀ ∈ 𝔘_W(a^v_0)` (`determiningBlock_chart_plaquettes_local`: the plaquettes which it reads lie in
`W ∩ Ω_{j-1}`), an upper bound on `a^v_0` of the kind of `c'_5`; and `B₆C_d a^v_1 ≤ C'_d c/4`, so
that `B₆C_dε ≤ c/4` when `C'_dε ≤ a^v_1`, which the theorem allows ("with smaller numbers `a^v_1`
… if necessary").  So this `Prop` is the Core's
claim at the Core's numbers only, not at every `K`, `P`, `Kd`: it is to be discharged as
`∃ K P Kd` with the numbers the Core chooses, never as a statement for every `K` with
`MinimiserConstants.IsMinimalOrbit`.

A named `Prop`, as `MinimiserConstants.IsMinimalOrbit` is for `thm:minimiser`.  It holds at the
numbers of the regime of `thm:minimiser`: `HasSupportMovedMinimiser.hasSupportBackgroundField`
derives it from `lem:support-moved-minimiser`, and `eventually_hasSupportBackgroundField` gives the
numbers. -/
def HasSupportBackgroundField [CompactSpace G.carrier] {r : ℝ} {L : ℕ}
    (K : MinimiserConstants G r L) (hr : G.IsLogRadius r) (hG : G.LieInput)
    (P : PropagatorNumbers L K.R₂) (Kd : BackgroundFieldNumbers) : Prop :=
  HoldsOnSupportsAt L K.eM₁ K.R₂ fun {S} {e} {_} {R} _ D W ↦
    L * K.R₂ * K.M₁ ≤ S.L ^ e → 27 ≤ R →
    ∀ (V₀ : Data G S) (U₀ : SupportField G W) (ε : ℝ),
      0 ≤ ε → Kd.Cd' * ε ≤ K.a₁v → IsRegularData hr D W V₀ ε →
      IsMinimal hr D W hG K.a₀v V₀ U₀ →
      ∀ (U : GField G S.size) (𝒩 : Set (Site (SequenceAverages.N0 D.toSeqDom))),
        SupportField.restrict W U = U₀ →
        WalkLocal.RetainedBaseNeighbourhood D.toSeqDom K.eM₁ P.R₁ (S.toTorus W) 𝒩 →
        WalkLocal.RetainedBaseFieldBounds hG 𝒩 (U.toConfig.cast D.size_eq_N0) K.a₀v →
        D.IsSupportBackgroundBase hG W K.a₀v V₀ U (Kd.Cd * ε) Kd.B₆

/-- **A continuation with the bounds `eq:base-setting` is a base** (Core, `thm:support` with
`thm:background-field`): the theorem `HasSupportBackgroundField` read at one sequence, support,
data, minimal configuration and continuation. -/
theorem HasSupportBackgroundField.isSupportBackgroundBase [CompactSpace G.carrier] {r : ℝ} {L : ℕ}
    {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}
    {P : PropagatorNumbers L K.R₂} {Kd : BackgroundFieldNumbers}
    (h : HasSupportBackgroundField K hr hG P Kd)
    {D : DomainSeq S e he R} (hD : D.FitsBlock L K.eM₁ K.R₂) (hM : L * K.R₂ * K.M₁ ≤ S.L ^ e)
    (hR : 27 ≤ R) {heM₁ : K.eM₁ ≤ S.mT + S.k} (W : D.Support K.eM₁ heM₁ K.R₂) {V₀ : Data G S}
    {ε : ℝ} (hε : 0 ≤ ε) (hCd' : Kd.Cd' * ε ≤ K.a₁v) (hV₀ : IsRegularData hr D W.sites V₀ ε)
    {U : GField G S.size}
    (hU : IsMinimal hr D W.sites hG K.a₀v V₀ (SupportField.restrict W.sites U))
    {𝒩 : Set (Site (SequenceAverages.N0 D.toSeqDom))}
    (h𝒩 : WalkLocal.RetainedBaseNeighbourhood D.toSeqDom K.eM₁ P.R₁ (S.toTorus W.sites) 𝒩)
    (hb : WalkLocal.RetainedBaseFieldBounds hG 𝒩 (U.toConfig.cast D.size_eq_N0) K.a₀v) :
    D.IsSupportBackgroundBase hG W.sites K.a₀v V₀ U (Kd.Cd * ε) Kd.B₆ :=
  h D hD heM₁ W hM hR V₀ _ ε hε hCd' hV₀ hU U 𝒩 rfl h𝒩 hb

end CoreLean.WilsonLoop
