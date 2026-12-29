module

public import CoreLean.WilsonLoop.Core.BlockAverageAnalytic
public import CoreLean.WilsonLoop.Core.PairAnalytic
public import CoreLean.WilsonLoop.Core.StepWordExpansion
public import CoreLean.WilsonLoop.GaugeGroup.Connected
public import CoreLean.WilsonLoop.Lattice.CurrentAnalytic

@[expose] public section

/-!
# The moved pairs are analytic in the parameters

In the expansion of a word of the dressed loop ([WL],
`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`, `sec:localisation-expansion`, "The
expansion of a word", and `lem:word-expansion`) the insertions are evaluated at the *moved pairs*
`(e^{iη𝐇(s, B')}U, its current)|_X` (`LocalisationField.movedPair`), and the proof uses that the
result is analytic in the parameters `s` on the polydisc `|s(Δ)| ≤ e^{κ₁}`: "the factors of the
words of the step `k` are defined and analytic there" (l.1527); likewise for the tensors
(`lem:tensor-members`, l.1621).  Two facts enter: the insertions are holomorphic on the space of
the step (`def:dressed-loop`(iii), l.1298: holomorphic along the families of the pairs of the
constructions, and in the pair on the sets `𝒮_k(U)`), and the moved pairs lie in that space
(l.1527, from `eq:expansion-condition`).

This file proves the remaining part: the moved pairs are an analytic family of points of the
complex manifold `(G^c)^𝖻 × (𝔤^c)^𝖻` of the pairs.  With it, the structure
`LocalisationField.AnalyticOnMovedPairs` which `lem:word-expansion` takes as its hypothesis follows
from the holomorphy of an insertion, in either of the two senses of the Core, and from the
membership of the moved pairs in its domain.

## Main definitions

* `CoreLean.WilsonLoop.CovariantInsertionFamily.MovedPairsMemDomains`: the moved pairs lie in the
  domains of the insertions of a family ([WL] l.1527), the remaining debt.

## Main statements

* `CoreLean.WilsonLoop.PairOn.analyticAt_toAmbient_ofCurrent`: the pair `(U, J(U))|_X` of an
  analytic family of configurations is analytic in the ambient space.
* `CoreLean.WilsonLoop.PairOn.memComplexified_ofCurrent`: the pair of a configuration with values
  in `G^c` lies in `(G^c)^𝖻 × (𝔤^c)^𝖻`.
* `CoreLean.WilsonLoop.LocalisationField.analyticOnNhd_toAmbient_movedPair`: the moved pairs are
  analytic in `s` on the polydisc `‖s‖ < R` of the field.
* `CoreLean.WilsonLoop.LocalisationField.movedPair_memComplexified`: for a compact connected `G`
  and a field `B'` with values in `𝔤^c`, the moved pairs lie in `(G^c)^𝖻 × (𝔤^c)^𝖻`.
* `CoreLean.WilsonLoop.LocalisationField.AnalyticOnMovedPairs.of_holomorphicAlong`,
  `CoreLean.WilsonLoop.LocalisationField.AnalyticOnMovedPairs.of_holomorphicAlong_univ`,
  `CoreLean.WilsonLoop.LocalisationField.AnalyticOnMovedPairs.of_holomorphicOn`: an insertion
  holomorphic along a class of families containing the family of the moved pairs, along all the
  families, or on its domain, is analytic along the moved pairs on every polydisc `‖s‖ < r ≤ R`
  on which they lie in its domain.
* `CoreLean.WilsonLoop.CovariantInsertionFamily.AnalyticOnMovedPairs.of_holomorphicAlong`,
  `CoreLean.WilsonLoop.CovariantInsertionFamily.AnalyticOnMovedPairs.of_holomorphicAlong_univ`,
  `CoreLean.WilsonLoop.CovariantInsertionFamily.AnalyticOnMovedPairs.of_holomorphicOn`: the same
  for the insertions of all the members of a family.
* `HistoryTests.StepIdentitySetting.word_oldBackground_fibreStep_eq_sum_of_holomorphicAlong`:
  [WL] `lem:word-expansion` at the configuration of integration in the setting of
  `thm:step-identity`, with the analyticity along the moved pairs derived from the holomorphy of
  the insertions and `MovedPairsMemDomains`; the field bound it uses is
  `HistoryTests.StepIdentitySetting.norm_moveField_fibreStep_lt`.

## Implementation notes

* **The membership is a hypothesis.**  The constructors take the clause
  `MapsTo (movedPair …) (ball 0 r) D` as an argument, for a family under the name
  `CovariantInsertionFamily.MovedPairsMemDomains`.  In [WL] it is l.1527: under
  `eq:expansion-condition` the moved pairs lie in the space of the step `k`, the pairs of Core
  `def:evaluation-pairs`, which is not formalised, and whose proof uses Core
  `prop:space-stability`.  It remains a debt.
* **Connectedness.**  The pairs of the gauge field `U` lie in `(G^c)^𝖻 × (𝔤^c)^𝖻` because
  `G ⊆ G^c`, which holds for a compact connected `G` (`GaugeGroup.carrier_le_complexified`; the
  Core and [WL] take `G` connected).  The two typeclasses enter only the constructors and
  `movedPair_memComplexified`.
* **The polydisc.**  The source asks for the closed polydisc `|s(Δ)| ≤ e^{κ₁}`; the structure is
  stated on open ones, and the constructors give it on every `‖s‖ < r` with `r ≤ R`, the radius of
  the field (in [WL] `R = e^{κ₁}`); the closed polydisc of a smaller radius lies inside.
* **The class of families.**  The family of the moved pairs on the ball `‖s‖ < r` of `ℂ^ι` is
  `PolydiscFamily.ofPolydisc σ 0 (fun _ ↦ r) (movedPair …)`, with a numbering `σ : ι ≃ Fin m` of
  the cubes; the constructor from holomorphy along a class asks this family to be in the class.

## References

* [WL], `def:dressed-loop`(iii) (l.1298, `eq:production-space`), `sec:localisation-expansion`
  (l.1527, `eq:expansion-condition`), `lem:word-expansion`, `lem:tensor-members` (l.1610–1625).
* Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), `def:current`, `lem:current-expansion`,
  `def:pair-families`, `def:evaluation-pairs`, `lem:logarithm`(ii).
-/

open Set Metric

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

section Pairs

variable {N n : ℕ} [NeZero n] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-! ### The pairs of configurations with their current -/

namespace PairOn

variable (a : ℂ) (hG : G.LieInput) (X : Finset (Site n))

/-- **The pair of an analytic family of configurations with its current is analytic** in the
ambient space `M_N(ℂ)^𝖻 × M_N(ℂ)^𝖻` (Core, `def:current`; `CoreLean.analyticAt_current`). -/
theorem analyticAt_toAmbient_ofCurrent {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U : E → Config N n} {p₀ : E} (hU : ∀ μ x, AnalyticAt ℂ (fun p ↦ (U p μ x : Mat)) p₀) :
    AnalyticAt ℂ (fun p ↦ (ofCurrent a hG X (U p)).toAmbient) p₀ := by
  have hJ := analyticAt_current a hG hU
  refine AnalyticAt.prod (analyticAt_pi_iff.2 fun b ↦ hU b.1.1 b.1.2)
    (analyticAt_pi_iff.2 fun b ↦ ?_)
  exact analyticAt_pi_iff.1 (analyticAt_pi_iff.1 hJ b.1.1) b.1.2

variable {X} in
/-- **The pair of a configuration with values in `G^c` lies in `(G^c)^𝖻 × (𝔤^c)^𝖻`** (Core, the
remark after `def:current`: the current has its values in `𝔤^c`). -/
theorem memComplexified_ofCurrent {U : Config N n} (hU : ∀ μ x, U μ x ∈ G.complexified) :
    (ofCurrent a hG X U).MemComplexified G :=
  fun b ↦ ⟨hU b.1.1 b.1.2, current_mem_lieC a hG hU b.1.1 b.1.2⟩

end PairOn

/-! ### The moved pairs -/

namespace LocalisationField

variable {m : ℕ} [NeZero m] {ι : Type*} [Fintype ι] (H : LocalisationField G n m ι)
  (a : ℂ) (hG : G.LieInput) (η : ℂ) (U : GField G n)
  {B' : Fin 4 → Site m → Matrix (Fin N) (Fin N) ℂ}
  (X : Finset (Site n))

/-- **The moved pairs are analytic in the parameters** at every point of the polydisc
`‖s‖ < R`, at a field `‖B'‖ < ε` ([WL] `sec:localisation-expansion`(c) and l.1527: the
configuration `e^{iη𝐇(s, B')}U` and its current are analytic in `s`). -/
theorem analyticAt_toAmbient_movedPair {s : ι → ℂ} (hs : ‖s‖ < H.paramRadius)
    (hB' : ‖B'‖ < H.fieldRadius) :
    AnalyticAt ℂ (fun s ↦ (H.movedPair a hG η U B' X s).toAmbient) s := by
  have hB : AnalyticAt ℂ (fun s ↦ η • H s B') s :=
    (analyticAt_const (v := η)).smul (H.analyticAt_left hs hB')
  have hmove (μ : Fin 4) (x : Site n) : AnalyticAt ℂ
      (fun s ↦ (AverageHolo.moveC U.toConfig (η • H s B') μ x : Mat)) s :=
    AverageHolo.analyticAt_moveC_apply (U := fun _ ↦ U.toConfig) (fun _ _ ↦ analyticAt_const)
      hB μ x
  exact PairOn.analyticAt_toAmbient_ofCurrent a hG X hmove

/-- **The moved pairs are analytic on the polydisc** `‖s‖ < R` of the parameters, at a field
`‖B'‖ < ε` (`analyticAt_toAmbient_movedPair`). -/
theorem analyticOnNhd_toAmbient_movedPair (hB' : ‖B'‖ < H.fieldRadius) :
    AnalyticOnNhd ℂ (fun s ↦ (H.movedPair a hG η U B' X s).toAmbient) (ball 0 H.paramRadius) :=
  fun _ hs ↦ H.analyticAt_toAmbient_movedPair a hG η U X (mem_ball_zero_iff.1 hs) hB'

/-- **The moved pairs lie in `(G^c)^𝖻 × (𝔤^c)^𝖻`** on the polydisc, for a compact connected `G`
and a field `B'` with values in `𝔤^c` ([WL] `sec:localisation-expansion`: `𝐇(s, B')` has values in
`𝔤^c`, so that `e^{iη𝐇(s, B')}U` is a configuration with values in `G^c`, Core `lem:logarithm`(ii)
for `U`). -/
theorem movedPair_memComplexified [CompactSpace G.carrier] [ConnectedSpace G.carrier]
    {s : ι → ℂ} (hs : ‖s‖ < H.paramRadius) (hB' : ‖B'‖ < H.fieldRadius)
    (hB'mem : ∀ μ x, B' μ x ∈ G.lieC) : (H.movedPair a hG η U B' X s).MemComplexified G :=
  PairOn.memComplexified_ofCurrent a hG <| AverageHolo.moveC_mem_complexified hG
    (fun μ x ↦ G.carrier_le_complexified (U μ x).2) fun μ x ↦
      (GaugeGroup.lieCSubmodule hG).smul_mem η (H.mem_lieC s B' hs hB' hB'mem μ x)

/-! ### The analytic clause of `AnalyticOnMovedPairs` -/

variable {H a hG η U X} [CompactSpace G.carrier] [ConnectedSpace G.carrier] {r : ℝ}
  {D : Set (PairOn N X)} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  {Y : PairOn N X → E}

/-- **An insertion holomorphic along a class of families containing the family of the moved pairs
is analytic along them** ([WL] `def:dressed-loop`(iii), l.1298: "a function on the space of the
step is holomorphic if it is holomorphic along the families of the pairs of these sets"; l.1527):
for a compact connected `G`, a field `‖B'‖ < ε` with values in `𝔤^c` and `r ≤ R`, if `Y` is
holomorphic along the families of the class `𝒜` in `D`, the family of the moved pairs on the ball
`‖s‖ < r` belongs to `𝒜`, and the moved pairs on that ball lie in `D`, then `Y` is analytic along
the moved pairs on the ball.

The membership `hD` is [WL] l.1527 (the moved pairs lie in the space of the step under
`eq:expansion-condition`), which is not formalised: it is a hypothesis, and a debt. -/
theorem AnalyticOnMovedPairs.of_holomorphicAlong {𝒜 : Set (PolydiscFamily (PairOn N X))}
    {k : ℕ} {σ : ι ≃ Fin k} (hr : r ≤ H.paramRadius) (hB' : ‖B'‖ < H.fieldRadius)
    (hB'mem : ∀ μ x, B' μ x ∈ G.lieC) (hY : PairOn.HolomorphicAlong G 𝒜 D Y)
    (h𝒜 : PolydiscFamily.ofPolydisc σ 0 (fun _ ↦ r) (H.movedPair a hG η U B' X) ∈ 𝒜)
    (hD : MapsTo (H.movedPair a hG η U B' X) (ball 0 r) D) :
    H.AnalyticOnMovedPairs a hG η U B' r D Y where
  mapsTo := hD
  analyticOnNhd := by
    have hball : ball (0 : ι → ℂ) r ⊆ ball 0 H.paramRadius := ball_subset_ball hr
    refine hY.analyticOnNhd_comp_ball h𝒜
      ((H.analyticOnNhd_toAmbient_movedPair a hG η U X hB').differentiableOn.mono hball)
      fun s hs ↦ ⟨hD hs, ?_⟩
    exact H.movedPair_memComplexified a hG η U X (mem_ball_zero_iff.1 (hball hs)) hB' hB'mem

/-- **An insertion holomorphic along all the families in its domain is analytic along the moved
pairs** ([WL] `def:dressed-loop`(iii), l.1298, with the class of all families; l.1527):
`AnalyticOnMovedPairs.of_holomorphicAlong` with the class `univ`, which contains the family of the
moved pairs for the standard numbering of the cubes.

The membership `hD` is [WL] l.1527, a hypothesis and a debt. -/
theorem AnalyticOnMovedPairs.of_holomorphicAlong_univ (hr : r ≤ H.paramRadius)
    (hB' : ‖B'‖ < H.fieldRadius) (hB'mem : ∀ μ x, B' μ x ∈ G.lieC)
    (hY : PairOn.HolomorphicAlong G univ D Y)
    (hD : MapsTo (H.movedPair a hG η U B' X) (ball 0 r) D) :
    H.AnalyticOnMovedPairs a hG η U B' r D Y :=
  of_holomorphicAlong (σ := Fintype.equivFin ι) hr hB' hB'mem hY (mem_univ _) hD

/-- **An insertion holomorphic on its domain is analytic along the moved pairs** ([WL]
`def:dressed-loop`(iii): "on a set `𝒮_k(U)` this is holomorphy in the pair"; l.1527): for a
compact connected `G`, a field `‖B'‖ < ε` with values in `𝔤^c` and `r ≤ R`, if `Y` is holomorphic
on `D` and the moved pairs on the ball `‖s‖ < r` lie in `D`, then `Y` is analytic along them
(`AnalyticOnMovedPairs.of_holomorphicAlong_univ`).

The membership `hD` is [WL] l.1527, a hypothesis and a debt. -/
theorem AnalyticOnMovedPairs.of_holomorphicOn (hr : r ≤ H.paramRadius)
    (hB' : ‖B'‖ < H.fieldRadius) (hB'mem : ∀ μ x, B' μ x ∈ G.lieC)
    (hY : PairOn.HolomorphicOn G D Y) (hD : MapsTo (H.movedPair a hG η U B' X) (ball 0 r) D) :
    H.AnalyticOnMovedPairs a hG η U B' r D Y :=
  of_holomorphicAlong_univ hr hB' hB'mem hY.holomorphicAlong hD

end LocalisationField

/-! ### Families of insertions -/

namespace CovariantInsertionFamily

section Domains

variable {m : ℕ} [NeZero m] {ι : Type*} [Fintype ι] {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {κ : Type*} {γ : κ → List (Bond n)} {𝒜 : κ → Type*} [∀ c, NormedRing (𝒜 c)]
  [∀ c, NormedAlgebra 𝕜 (𝒜 c)] {ρ : ∀ c, G.carrier →* (𝒜 c)ˣ} {Q : Type*}
  {ints : Q → Finset (Σ c, CyclicArc (γ c).length)} {𝔅 : Finset Q}

/-- **The moved pairs lie in the domains of the insertions** ([WL] l.1527, under
`eq:expansion-condition`: "for every `s` with `|s(Δ)| ≤ e^{κ₁}`, the moved pair with the field
`𝐇(s, B')` … is a point of the space of the step `k`"): for every member `W ∈ 𝔅`, the moved pairs
on the dependence set `X_W` at the parameters of the ball `‖s‖ < r` lie in the domain `D_W` of its
insertion.

This is a **debt**: in [WL] it follows from `eq:expansion-condition` because the domains contain
the space of the step (`def:dressed-loop`(iii), `eq:production-space`), the pairs of Core
`def:evaluation-pairs`, which are not formalised, and its proof uses Core `prop:space-stability`.
The statements which need it take it as a hypothesis under this name. -/
def MovedPairsMemDomains (ℐ : CovariantInsertionFamily 𝕜 γ ρ ints 𝔅)
    (H : LocalisationField G n m ι) (a : ℂ) (hG : G.LieInput) (η : ℂ) (U : GField G n)
    (B' : Fin 4 → Site m → Matrix (Fin N) (Fin N) ℂ) (r : ℝ) : Prop :=
  ∀ W ∈ 𝔅, MapsTo (H.movedPair a hG η U B' (ℐ.X W)) (ball 0 r) (ℐ.D W)

end Domains

variable {m : ℕ} [NeZero m] {ι : Type*} [Fintype ι] {κ : Type*} {γ : κ → List (Bond n)}
  {𝒜 : κ → Type*} [∀ c, NormedRing (𝒜 c)] [∀ c, NormedAlgebra ℂ (𝒜 c)]
  [∀ c, FiniteDimensional ℂ (𝒜 c)] {ρ : ∀ c, G.carrier →* (𝒜 c)ˣ} {Q : Type*}
  {ints : Q → Finset (Σ c, CyclicArc (γ c).length)} {𝔅 : Finset Q}
  {ℐ : CovariantInsertionFamily ℂ γ ρ ints 𝔅} {H : LocalisationField G n m ι} {a : ℂ}
  {hG : G.LieInput} {η : ℂ} {U : GField G n} {B' : Fin 4 → Site m → Matrix (Fin N) (Fin N) ℂ}
  {r : ℝ} [CompactSpace G.carrier] [ConnectedSpace G.carrier]

/-- **Insertions holomorphic along classes of families containing the families of the moved pairs
are analytic along them** ([WL] `def:dressed-loop`(iii), l.1298, and l.1527): the family form of
`LocalisationField.AnalyticOnMovedPairs.of_holomorphicAlong`, with a class `𝔉 W` of families for
each member.  The membership `hD` is the debt `MovedPairsMemDomains` ([WL] l.1527). -/
theorem AnalyticOnMovedPairs.of_holomorphicAlong
    {𝔉 : ∀ W, Set (PolydiscFamily (PairOn N (ℐ.X W)))} {k : ℕ} {σ : ι ≃ Fin k}
    (hr : r ≤ H.paramRadius) (hB' : ‖B'‖ < H.fieldRadius) (hB'mem : ∀ μ x, B' μ x ∈ G.lieC)
    (hY : ∀ W ∈ 𝔅, PairOn.HolomorphicAlong G (𝔉 W) (ℐ.D W) (ℐ.Y W))
    (h𝔉 : ∀ W ∈ 𝔅,
      PolydiscFamily.ofPolydisc σ 0 (fun _ ↦ r) (H.movedPair a hG η U B' (ℐ.X W)) ∈ 𝔉 W)
    (hD : ℐ.MovedPairsMemDomains H a hG η U B' r) :
    ℐ.AnalyticOnMovedPairs H a hG η U B' r :=
  fun W hW ↦ .of_holomorphicAlong hr hB' hB'mem (hY W hW) (h𝔉 W hW) (hD W hW)

/-- **Insertions holomorphic along all the families in their domains are analytic along the moved
pairs** ([WL] `def:dressed-loop`(iii), l.1527): the family form of
`LocalisationField.AnalyticOnMovedPairs.of_holomorphicAlong_univ`.  The membership `hD` is the
debt `MovedPairsMemDomains` ([WL] l.1527). -/
theorem AnalyticOnMovedPairs.of_holomorphicAlong_univ (hr : r ≤ H.paramRadius)
    (hB' : ‖B'‖ < H.fieldRadius) (hB'mem : ∀ μ x, B' μ x ∈ G.lieC)
    (hY : ∀ W ∈ 𝔅, PairOn.HolomorphicAlong G univ (ℐ.D W) (ℐ.Y W))
    (hD : ℐ.MovedPairsMemDomains H a hG η U B' r) :
    ℐ.AnalyticOnMovedPairs H a hG η U B' r :=
  fun W hW ↦ .of_holomorphicAlong_univ hr hB' hB'mem (hY W hW) (hD W hW)

/-- **Insertions holomorphic on their domains are analytic along the moved pairs** ([WL]
`def:dressed-loop`(iii), l.1527): the family form of
`LocalisationField.AnalyticOnMovedPairs.of_holomorphicOn`.  The membership `hD` is the debt
`MovedPairsMemDomains` ([WL] l.1527). -/
theorem AnalyticOnMovedPairs.of_holomorphicOn (hr : r ≤ H.paramRadius)
    (hB' : ‖B'‖ < H.fieldRadius) (hB'mem : ∀ μ x, B' μ x ∈ G.lieC)
    (hY : ∀ W ∈ 𝔅, PairOn.HolomorphicOn G (ℐ.D W) (ℐ.Y W))
    (hD : ℐ.MovedPairsMemDomains H a hG η U B' r) :
    ℐ.AnalyticOnMovedPairs H a hG η U B' r :=
  of_holomorphicAlong_univ hr hB' hB'mem (fun W hW ↦ (hY W hW).holomorphicAlong) hD

end CovariantInsertionFamily

end Pairs

/-! ### The expansion of a word at the step, from the holomorphy of the insertions -/

section Settings

open Cubes CubeGrid GaugeGroup CyclicArc

variable {N : ℕ} {G : GaugeGroup N} {C : CubeSystem} [CompactSpace G.carrier] [NeZero N]
  {r : ℝ} {L : ℕ} {H : HistoryTests C G} {n : ℕ} {ℓ : Label C n} {hk : n < C.k}
  {O : OldTestsConstants} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r}
  {hG : G.LieInput} {eMc : ℕ} (T : H.StepIdentitySetting O K hr hG eMc ℓ hk)
  {σ : ℓ.StepChoice hk} {Vout : ℓ.stepOutBonds σ.region → G.carrier}
  {w : (ℓ.stepCoordinateSets T.hLR σ.region).coarse → G.carrier}

/-- **The field `B'(A)` of a fluctuation of the domain of integration is within the radius**: at
the step of a fibre `(W, V^{out}_n)` with `W ∈ 𝒲` (`fibreStep`), for a fluctuation `A` with
`g_n‖A‖_∞ ≤ (π/2)C₁₂ε_n`, `‖B'(A)‖_∞ < ε` once `(7/6)(1 + 2L³C_ul)(π/2)C₁₂ε_n < ε`
(`BoundaryChangeStep.norm_moveField_le`, with `StepIdentitySetting.isCoordinateStep_fibreStep`;
Core, the proof of `thm:fluctuation-coordinates`). -/
theorem HistoryTests.StepIdentitySetting.norm_moveField_fibreStep_lt
    (hw : w ∈ T.regularSet σ.region Vout) {ε : ℝ}
    (hε : 7 / 6 * (1 + 2 * C.L ^ 3 * unitConst H.cubeTest.r C.L) * H.stepRadius O n < ε)
    {A : ℓ.regionUnitBonds σ.region → GaugeGroup.LieSpace H.cubeTest.hG}
    (hA : A ∈ fluctDomain H.cubeTest.hG T.g (H.stepRadius O n)) :
    ‖(T.fibreStep σ w Vout).moveField A‖ < ε :=
  have hS := T.isCoordinateStep_fibreStep hw
  ((T.fibreStep σ w Vout).norm_moveField_le
    ⟨hS.isStepReferenceFamily, hS.mem_stepRegularSet, T.hyp.mul_stepRadius_le⟩ T.hyp.g_pos.le
    (H.stepRadius_nonneg O n) le_rfl hA).trans_lt hε

variable [ConnectedSpace G.carrier] {R ε εᵣ CH : ℝ}
  {F : LocalisationField G C.size (C.cellNum n) (C.pi n hk.le).Idx}
  [DecidablePred (wallGraph (ZMod (C.pi n hk.le).num)).IsComponentFamily]
  {κ : Type*} [Fintype κ] [DecidableEq κ] {d : κ → ℕ} (π : ∀ c, UnitaryRep G (d c))
  {γ : κ → List (Bond C.size)} {x : κ → Site C.size} (hγ : ∀ c, IsPathFromTo (x c) (γ c) (x c))
  {Q : Type*} [DecidableEq Q] {ints : Q → Finset (Σ c, CyclicArc (γ c).length)} {𝔅 : Finset Q}
  (h : IsArcFamily ints 𝔅) {τ : ∀ c, Matrix (Fin (d c)) (Fin (d c)) ℂ →L[ℂ] ℂ}
  (hτ : ∀ c, IsClassFunction (τ c)) (a : ℂ)
  (ℐ : CovariantInsertionFamily ℂ γ (fun c ↦ (π c).toGL) ints 𝔅) {ρ : ℝ} (hρ : 1 < ρ)

include hγ hτ hρ in
/-- **[WL] `lem:word-expansion` at the configuration of integration, in the setting of
`thm:step-identity`, from the holomorphy of the insertions** ([WL] `def:dressed-loop`(iii),
l.1298, `sec:localisation-expansion`, l.1527):
`StepIdentitySetting.word_oldBackground_fibreStep_eq_sum` with its hypothesis of analyticity
along the moved pairs derived by
`CovariantInsertionFamily.AnalyticOnMovedPairs.of_holomorphicAlong`.  For a compact connected
`G`, a radius `1 < ρ ≤ R` of the parameters, insertions holomorphic along classes `𝔉 W` of
families which contain the families of the moved pairs, and the moved pairs in the domains of the
insertions on the polydisc `‖s‖ < ρ` (`CovariantInsertionFamily.MovedPairsMemDomains`, [WL]
l.1527, a debt), the word of `𝔅` with its insertions at the configuration of integration and its
pairs is `Σ_𝔜 w(𝔅, 𝔜)`.  The field `B'(A)` has values in `𝔤` (`moveField_mem_lie`) and is within
the radius of `𝐇` (`StepIdentitySetting.norm_moveField_fibreStep_lt`). -/
theorem HistoryTests.StepIdentitySetting.word_oldBackground_fibreStep_eq_sum_of_holomorphicAlong
    (hw : w ∈ T.regularSet σ.region Vout)
    (hF : (T.fibreStep σ w Vout).IsLocalisationField R ε εᵣ CH F)
    (hε : 7 / 6 * (1 + 2 * C.L ^ 3 * unitConst H.cubeTest.r C.L) * H.stepRadius O n < min ε εᵣ)
    {A : ℓ.regionUnitBonds σ.region → GaugeGroup.LieSpace H.cubeTest.hG}
    (hA : A ∈ fluctDomain H.cubeTest.hG T.g (H.stepRadius O n)) (hρR : ρ ≤ F.paramRadius)
    {𝔉 : ∀ W, Set (PolydiscFamily (PairOn N (ℐ.X W)))} {k : ℕ} {e : (C.pi n hk.le).Idx ≃ Fin k}
    (hY : ∀ W ∈ 𝔅, PairOn.HolomorphicAlong G (𝔉 W) (ℐ.D W) (ℐ.Y W))
    (h𝔉 : ∀ W ∈ 𝔅, PolydiscFamily.ofPolydisc e 0 (fun _ ↦ ρ)
      (F.movedPair a hG ((C.L : ℂ) ^ n)⁻¹ (T.fibreStep σ w Vout).background
        ((T.fibreStep σ w Vout).moveField A) (ℐ.X W)) ∈ 𝔉 W)
    (hD : ℐ.MovedPairsMemDomains F a hG ((C.L : ℂ) ^ n)⁻¹ (T.fibreStep σ w Vout).background
      ((T.fibreStep σ w Vout).moveField A) ρ) :
    h.word τ (fun c b ↦ (π c (((T.fibreStep σ w Vout).oldBackground A).val b) :
          Matrix (Fin (d c)) (Fin (d c)) ℂ))
        (ℐ.atPairs a hG ((T.fibreStep σ w Vout).oldBackground A).toConfig) =
      ∑ 𝔜 ∈ (C.pi n hk.le).activeFamilies ints 𝔅
          (fun b ↦ {(C.pi n hk.le).cubeOf b.posCoord.2}) ℐ.nbhd,
        h.expansionTerm (C.pi n hk.le) (fun b ↦ {(C.pi n hk.le).cubeOf b.posCoord.2})
          ℐ.nbhd τ
          (F.moveTransport hG ((C.L : ℂ) ^ n)⁻¹ (T.fibreStep σ w Vout).background
            ((T.fibreStep σ w Vout).moveField A) π)
          (ℐ.atMovedPairs F a hG ((C.L : ℂ) ^ n)⁻¹ (T.fibreStep σ w Vout).background
            ((T.fibreStep σ w Vout).moveField A)) 𝔜 :=
  T.word_oldBackground_fibreStep_eq_sum π hγ h hτ a ℐ hρ hw hF hε hA <|
    .of_holomorphicAlong hρR (hF.fieldRadius_eq ▸ T.norm_moveField_fibreStep_lt hw (lt_min_iff.1 hε).1 hA)
      (fun μ x ↦ lie_subset_lieC ((T.fibreStep σ w Vout).moveField_mem_lie A μ x)) hY h𝔉 hD

end Settings

end CoreLean.WilsonLoop
