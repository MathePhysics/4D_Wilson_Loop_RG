module

public import CoreLean.WilsonLoop.Cluster.LimitGas
public import CoreLean.WilsonLoop.Proof.Coefficients

/-!
# The line and bent-path gases of the reference gas, and the coefficients of a step

In [WL] `sec:coefficients` the coefficients `κ_v`, `ζ_{v,w}` of a step (and `μ^𝐑`, `ζ^𝐑` at an
`𝐑`-step, `def:r-coefficients`) are read off the *line gas* of the line `ℓ_v` and the *bent-path
gas* of the bent path `B_{v,w}`. These are gases of clusters `Γ` on `ℤ⁴` with positions `J_Γ ⊆ ℤ`
(the traversals of the line or the bent path in the arcs of their groups), whose weights
`Φ^{∘,∞}(Γ)` are the limits, along the tori `T_m` of the family `𝔗`, of the Ursell weights
`Φ^∘(Γ; T_m) = φ^U(Γ) Π_{𝒢 ∈ Γ} c_𝒢` of the clusters in the reference gas of a square on `T_m`
(`sec:reference-gas`, `prop:torus-consistency`(ii)).

This file builds these gases from given reference gases: a `TorusGasSequence` is, for every
torus `T_m`, a hard-core gas of groups with activities (`HardCoreGas`), together with the lift of
each cluster to it. Its cluster gas on `T_m` (`TorusGasSequence.torusGas`) has the Ursell weights
of the lifts, and its limit gas (`TorusGasSequence.limitGas`) the limits of these weights. A
`StepReferenceGases` collects the line and bent-path gases of a step, and its coefficients are the
line and corner coefficients of `CoreLean.WilsonLoop.Proof.Coefficients`.

## Main definitions

* `TorusGasSequence K ι`: the reference gases on the tori `T_m`, the clusters `K` with their
  positions in `ι`, and their lifts.
* `TorusGasSequence.torusWeight`, `TorusGasSequence.torusGas`: `Φ^∘(Γ; T_m)`, the Ursell weight
  of the lift of `Γ` (`sec:reference-gas`).
* `TorusGasSequence.limitWeight`, `TorusGasSequence.limitGas`: `Φ^{∘,∞}(Γ)` as the limit along the
  tori, and the line or bent-path gas (`sec:coefficients`).
* `TorusGasSequence.TorusConsistent ε`: the comparison of the weights on the tori `T_m ⊂ T_{m+1}`
  (from `prop:torus-consistency`(i), `lem:locality`(i) and `eq:cluster-tail`).
* `TorusGasSequence.RootBounded D C`: the root bound `eq:root-bound`, with the weights `e^D`, on
  every torus.
* `TorusGasSequence.Controlled ε D C`, `TorusGasSequence.ReferenceBounds ε D C c`: the hypotheses
  of `lem:coefficients`(i) and (ii) on one gas, bundled (torus consistency, the root bound, and the
  cost of crossing the corner).
* `StepReferenceGases V K K'`: the line gases of `ℓ_v`, the bent-path gases of `B_{v,w}`, the
  period.
* `StepReferenceGases.lineCoefficient`, `.meanLineCoefficient`, `.cornerCoefficient`:
  `κ_v` (`eq:line-coefficient`), `μ^𝐑_v` (`eq:r-coefficients`), `ζ_{v,w}`
  (`eq:corner-coefficient`); `StepReferenceGases.cornerExcess`: `a_{v,w}(b) - k_{v,w}(b)`.

## Main statements

* `TorusGasSequence.TorusConsistent.tendsto_torusWeight`, `.summable_and_tsum_rootNorm_sub_le`:
  `prop:torus-consistency`(ii), the convergence of the weights and `eq:torus-limit`.
* `TorusGasSequence.TorusConsistent.tendsto_density`, `.tendsto_lineCoeff`: the densities and the
  line coefficients on `T_m` converge to those of the limit gas.
* `TorusGasSequence.TorusConsistent.norm_density_limitGas_le`,
  `StepReferenceGases.lineCoefficient_spec`: `lem:coefficients`(i), the periodicity of the density
  of the line gas, its bound and those of `κ_v` and `μ^𝐑_v`, from a root bound on every torus passed
  to the limit by Fatou's lemma, and the convergence of the line coefficients of the tori to `κ_v`.
* `StepReferenceGases.cornerCoefficient_spec`: `lem:coefficients`(ii), the exponential decay of
  `a_{v,w} - k_{v,w}`, the absolute convergence of `ζ_{v,w}` and its bound
  (`eq:corner-coefficient-bound`), from the root bound with the weight `a°` passed to the limit,
  the cost of crossing the corner (`eq:network-diameter`), and the agreement of the bent path with
  the lines on its two rays (`lem:locality`(i), `TorusGasSequence.agreeOn_limitGas`).
* `TorusGasSequence.summable_and_tsum_rootNorm_torusGas_mul_le`: the root bound on `T_m`
  (`lem:root-bound`, second bound) from the condition of Kotecký and Preiss for its reference gas;
  `TorusGasSequence.rootBounded_of_KP`: on every torus, for a weight `D` below the weights of the
  lifts.
* `TorusGasSequence.density_limitGas_periodic`: the periodicity of `lem:coefficients`(i) from the
  translation invariance of the weights on every torus (`lem:locality`(ii)).

## Implementation notes

* **One square per torus.** [WL] computes the weight of `Γ` on a torus `T'` in the gas of any square
  `C'` on `T'` which contains the arcs of `Γ` and is long compared with its network, independent of
  the choice by `lem:locality`(i). Here the gas of each torus is a field: the instance takes one
  square `C_m` on `T_m` growing with `m`, and lifts the clusters which fit in it (the others lift to
  `0`, whose weight is `0`). By `lem:locality`(i) the weights agree with those of [WL] once `Γ`
  fits, hence so do the limits.
* **The tori.** The family `𝔗` is indexed by `m` (the tori of the periods `L^m T`), as in
  `prop:torus-consistency`(ii); the limit along `𝔗` is the limit along `atTop`.
* **What is assumed.** The statements take the comparison of consecutive tori as the named
  hypothesis `TorusConsistent`, the root bound as `RootBounded`, `lem:locality`(ii) as a
  hypothesis on the weights, and for the corner `lem:locality`(i) as `ClusterGas.AgreeOn` and
  `eq:network-diameter` as `ClusterGas.CrossingCost`. They are results of [WL] about the
  reference gases of the construction, to be proved for the instance. With one square `C_m` per
  torus, `TorusConsistent` compares the gas of `C_m` on `T_m` with that of the larger `C_{m+1}` on
  `T_{m+1}`, and it counts the clusters which embed in `T_m` without fitting in `C_m`; so it rests
  on `prop:torus-consistency`(i) together with `lem:locality`(i) (the independence of the square)
  and `eq:cluster-tail` (those clusters are large), not on (i) alone.

## References

* [WL] `Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`, `sec:reference-gas`,
  `prop:torus-consistency`, `lem:locality`, `lem:root-bound`, `eq:network-diameter`,
  `sec:coefficients`, `eq:line-coefficient`, `eq:corner-coefficient`, `lem:coefficients`,
  `def:r-coefficients`.
-/

@[expose] public section

universe u u' v w

open Filter Topology

noncomputable section

namespace CoreLean.WilsonLoop

/-- **The reference gases along a sequence of tori** ([WL] `sec:reference-gas`,
`sec:coefficients`): on every torus `T_m` of the family `𝔗` the hard-core gas of the groups of the
step with the activities `c_𝒢` (the reference gas of a loop on `T_m`), the clusters `K` on `ℤ⁴`
with their positions `J_Γ` in `ι` (the traversals in the arcs of their groups), and the lift of
every cluster to the reference gas of `T_m`. -/
structure TorusGasSequence (K : Type v) (ι : Type w) where
  /-- The groups of the reference gas on `T_m`. -/
  Group : ℕ → Type u
  /-- The reference gas on `T_m`: the groups, their compatibility, the activities `c_𝒢`. -/
  gas (m : ℕ) : HardCoreGas (Group m)
  /-- The positions `J_Γ` of a cluster: the traversals in the arcs of its groups. -/
  positions : K → Finset ι
  /-- The lift `Γ̃` of a cluster to `T_m`, a multiset of groups of the reference gas on `T_m`;
  `0` if the cluster does not embed in `T_m`. -/
  lift (m : ℕ) : K → Multiset (Group m)

namespace TorusGasSequence

variable {K : Type v} {ι : Type w} (S : TorusGasSequence.{u} K ι)

/-- **The weight of a cluster on `T_m`** ([WL] `sec:reference-gas`):
`Φ^∘(Γ; T_m) = φ^U(Γ̃) Π_{𝒢 ∈ Γ̃} c_𝒢`, the Ursell weight of its lift; `0` if `Γ` does not embed
in `T_m`. -/
def torusWeight (m : ℕ) (Γ : K) : ℂ := (S.gas m).clusterWeight (S.lift m Γ)

/-- The cluster gas on `T_m`: the positions `J_Γ` and the weights `Φ^∘(Γ; T_m)`. -/
def torusGas (m : ℕ) : ClusterGas K ι ℂ := ⟨S.positions, S.torusWeight m⟩

/-- **The weights in infinite volume** ([WL] `sec:coefficients`, `prop:torus-consistency`(ii)):
`Φ^{∘,∞}(Γ) = lim_m Φ^∘(Γ; T_m)`. -/
def limitWeight : K → ℂ := ClusterGas.limWeight atTop S.torusWeight

/-- **The line gas** (or the bent-path gas) ([WL] `sec:coefficients`): the positions `J_Γ` and the
weights `Φ^{∘,∞}(Γ)`. -/
def limitGas : ClusterGas K ι ℂ := ⟨S.positions, S.limitWeight⟩

@[simp] lemma torusGas_positions (m : ℕ) : (S.torusGas m).positions = S.positions := rfl

@[simp] lemma torusGas_weight (m : ℕ) : (S.torusGas m).weight = S.torusWeight m := rfl

@[simp] lemma limitGas_positions : S.limitGas.positions = S.positions := rfl

@[simp] lemma limitGas_weight : S.limitGas.weight = S.limitWeight := rfl

/-- A cluster which does not embed in `T_m` has the weight `0` there. -/
lemma torusWeight_of_lift_eq_zero {m : ℕ} {Γ : K} (h : S.lift m Γ = 0) : S.torusWeight m Γ = 0 := by
  simp [torusWeight, h]

/-- A cluster whose lift is not a cluster of the reference gas of `T_m` has the weight `0`
there. -/
lemma torusWeight_of_not_isCluster {m : ℕ} {Γ : K} (h : ¬(S.gas m).IsCluster (S.lift m Γ)) :
    S.torusWeight m Γ = 0 :=
  (S.gas m).clusterWeight_eq_zero_of_not_isCluster h

lemma lift_ne_zero_of_torusWeight_ne_zero {m : ℕ} {Γ : K} (h : S.torusWeight m Γ ≠ 0) :
    S.lift m Γ ≠ 0 :=
  fun h0 => h (S.torusWeight_of_lift_eq_zero h0)

/-! ### Torus consistency -/

/-- **Torus consistency**: at every traversal `b`,
`Σ_{Γ : b ∈ J_Γ} |Φ^∘(Γ; T_m) - Φ^∘(Γ; T_{m+1})| ≤ ε_m`, with `Σ_m ε_m < ∞`.

For the reference gases of [WL], with the weights on `T_m` computed in the gas of one square `C_m`
growing with `m`, this is not `prop:torus-consistency`(i) alone, which compares the gas of one loop
on `T_m` with that of its lift to `T_{m+1}`. It also needs `lem:locality`(i), to replace the lift
of `C_m` by `C_{m+1}` on `T_{m+1}`, and `eq:cluster-tail`, for the clusters which embed in `T_m`
but do not fit in `C_m`. In [WL], `ε_m` is of order `𝔞_{k+1} e^{-c ι_{T_m,k+1}}`. -/
def TorusConsistent (ε : ℕ → ℝ) : Prop :=
  ClusterGas.RootedCauchy S.positions S.torusWeight ε

/-- **The root bound on every torus** ([WL] `eq:root-bound`, second bound):
`Σ_{Γ : b ∈ J_Γ} |Φ^∘(Γ; T_m)| e^{D(Γ)} ≤ C` for every torus `T_m` and every traversal `b`, the
series converging. In [WL], `D = a°` and `C = C_{S'} 𝔞_{k+1}` (`lem:root-bound`). The weight
`D` is one function on the clusters, the same on every torus; it follows from the condition of
Kotecký and Preiss on every torus (`TorusGasSequence.rootBounded_of_KP`) if `D(Γ)` is at most the
weight `Σ_{𝒢 ∈ Γ̃} d(𝒢)` of the lift `Γ̃` of `Γ` to each torus, as `a°` is. The bound on the
density in `lem:coefficients`(i) uses the case `D = 0`, the tail `eq:cluster-tail` in
`lem:coefficients`(ii) the weight `a°`. -/
def RootBounded (D : K → ℝ) (C : ℝ) : Prop :=
  ∀ m, (S.torusGas m).RootBounded D C

namespace TorusConsistent

variable {S} {ε : ℕ → ℝ}

/-- **The weights converge** ([WL] `prop:torus-consistency`(ii)): the weight of every cluster
with a position converges along the tori to `Φ^{∘,∞}(Γ)`. -/
theorem tendsto_torusWeight (h : S.TorusConsistent ε) {Γ : K} (hΓ : (S.positions Γ).Nonempty) :
    Tendsto (S.torusWeight · Γ) atTop (𝓝 (S.limitWeight Γ)) :=
  ClusterGas.RootedCauchy.tendsto h hΓ

/-- **The rooted distance to the limit** ([WL] `prop:torus-consistency`(ii), `eq:torus-limit`):
`Σ_{Γ : b ∈ J_Γ} |Φ^∘(Γ; T_m) - Φ^{∘,∞}(Γ)| ≤ Σ_{n ≥ m} ε_n`. -/
theorem summable_and_tsum_rootNorm_sub_le (h : S.TorusConsistent ε) (m : ℕ) (b : ι) :
    Summable ((ClusterGas.mk S.positions (S.torusWeight m - S.limitWeight)).rootNorm b) ∧
      ∑' Γ, (ClusterGas.mk S.positions (S.torusWeight m - S.limitWeight)).rootNorm b Γ ≤
        ∑' n, ε (n + m) :=
  ClusterGas.RootedCauchy.summable_and_tsum_rootNorm_sub_le h m b

/-- The density on `T_m` is within `Σ_{n ≥ m} ε_n` of the density of the limit gas. -/
theorem norm_density_sub_le (h : S.TorusConsistent ε) {m : ℕ} {b : ι}
    (hm : Summable ((S.torusGas m).rootNorm b)) :
    ‖(S.torusGas m).density b - S.limitGas.density b‖ ≤ ∑' n, ε (n + m) :=
  ClusterGas.RootedCauchy.norm_density_sub_le h hm

/-- **The densities converge**: the densities on the tori tend to the density of the limit gas. -/
theorem tendsto_density (h : S.TorusConsistent ε) {b : ι} (hb : Summable (S.limitGas.rootNorm b)) :
    Tendsto (fun m => (S.torusGas m).density b) atTop (𝓝 (S.limitGas.density b)) :=
  ClusterGas.RootedCauchy.tendsto_density h hb

/-- **The line coefficients converge**: `Σ_{b < p} a_m(b) → Σ_{b < p} a(b)` along the tori. -/
theorem tendsto_lineCoeff {S : TorusGasSequence.{u} K ℤ} (h : S.TorusConsistent ε)
    (hb : ∀ b, Summable (S.limitGas.rootNorm b)) (p : ℕ) :
    Tendsto (fun m => (S.torusGas m).lineCoeff p) atTop (𝓝 (S.limitGas.lineCoeff p)) :=
  tendsto_finsetSum _ fun b _ => h.tendsto_density (hb b)

/-- **Root bounds pass to the limit gas** (Fatou's lemma, [WL] `lem:coefficients`(i) and the limit
of `eq:cluster-tail`): if eventually `Σ_{Γ ∋ b} |Φ^∘(Γ; T_m)| e^{D(Γ)} ≤ C`, then
`Σ_{Γ ∋ b} |Φ^{∘,∞}(Γ)| e^{D(Γ)} ≤ C`. -/
theorem summable_and_tsum_rootNorm_limitGas_mul_le (h : S.TorusConsistent ε) {b : ι} (D : K → ℝ)
    {C : ℝ} (hC : ∀ᶠ m in atTop,
      Summable (fun Γ => (S.torusGas m).rootNorm b Γ * Real.exp (D Γ)) ∧
        ∑' Γ, (S.torusGas m).rootNorm b Γ * Real.exp (D Γ) ≤ C) :
    Summable (fun Γ => S.limitGas.rootNorm b Γ * Real.exp (D Γ)) ∧
      ∑' Γ, S.limitGas.rootNorm b Γ * Real.exp (D Γ) ≤ C :=
  ClusterGas.summable_and_tsum_rootNorm_mul_le_of_tendsto S.positions D
    (fun _ hb => h.tendsto_torusWeight ⟨b, hb⟩) hC

/-- **The root bound of the limit gas** (Fatou's lemma, [WL] `lem:coefficients`(i) and (ii)):
under the root bound with the weight `e^D` on every torus,
`Σ_{Γ ∋ b} |Φ^{∘,∞}(Γ)| e^{D(Γ)} ≤ C`. -/
theorem rootBounded_limitGas (h : S.TorusConsistent ε) {D : K → ℝ} {C : ℝ}
    (hC : S.RootBounded D C) : S.limitGas.RootBounded D C := fun b =>
  h.summable_and_tsum_rootNorm_limitGas_mul_le D (Eventually.of_forall fun m => hC m b)

/-- **The bound on the density** ([WL] `lem:coefficients`(i)): under the root bound on every torus
(`eq:root-bound`), `|a(b)| ≤ C` for the limit gas. -/
theorem norm_density_limitGas_le (h : S.TorusConsistent ε) {C : ℝ} (hC : S.RootBounded 0 C)
    (b : ι) : ‖S.limitGas.density b‖ ≤ C :=
  (h.rootBounded_limitGas hC).norm_density_le le_rfl b

end TorusConsistent

/-- **Periodicity of the limit density** ([WL] `lem:coefficients`(i), from `lem:locality`(ii)
applied on every torus): if the translation by `p` of the positions lifts to a bijection `σ` of
the clusters which preserves the weights on every torus, the density of the limit gas is
`p`-periodic. -/
theorem density_limitGas_periodic [AddGroup ι] (σ : K ≃ K) (p : ι)
    (hs : ∀ Γ, S.positions (σ Γ) = (S.positions Γ).map (Equiv.addRight p).toEmbedding)
    (hw : ∀ m Γ, S.torusWeight m (σ Γ) = S.torusWeight m Γ) :
    Function.Periodic S.limitGas.density p :=
  ClusterGas.density_limWeight_periodic S.positions σ p hs hw

/-- **Agreement passes to the limit gases** ([WL] `lem:locality`(i) on each torus, as the proof of
`lem:coefficients`(ii) uses it): if a correspondence of the clusters within a set `A` of positions
preserves the positions, and for every cluster eventually the weights on the tori, then the limit
gases agree on `A`. -/
theorem agreeOn_limitGas {K' : Type*} (S' : TorusGasSequence.{u'} K' ι) {A : Set ι}
    (e : S.limitGas.clustersWithin A ≃ S'.limitGas.clustersWithin A)
    (hs : ∀ Γ, S'.positions (e Γ) = S.positions Γ)
    (hw : ∀ Γ, ∀ᶠ m in atTop, S'.torusWeight m (e Γ) = S.torusWeight m Γ) :
    S.limitGas.AgreeOn S'.limitGas A :=
  ⟨e, fun Γ => ⟨hs Γ, by
    simp only [limitGas_weight, limitWeight, ClusterGas.limWeight, limUnder,
      Filter.map_congr (hw Γ)]⟩⟩

/-- **The root bound on a torus** ([WL] `lem:root-bound`, second bound): if the positions of the
clusters at `b` come from the arcs `J_𝒢` of the groups of their lifts, the lift is injective on the
clusters which embed, and the reference gas of `T_m` satisfies the condition of Kotecký and Preiss
for `h̄e^d` and `a` with `|c| ≤ h̄`, then
`Σ_{Γ ∋ b} |Φ^∘(Γ; T_m)| e^{d(Γ̃)} ≤ Σ_{𝒢 : b ∈ J_𝒢} h̄(𝒢) e^{a(𝒢) + d(𝒢)}`. -/
theorem summable_and_tsum_rootNorm_torusGas_mul_le (m : ℕ)
    (arcs : S.Group m → Finset ι) {hbar d a : S.Group m → ℝ}
    (hc : ∀ q, ‖(S.gas m).activity q‖ ≤ hbar q)
    (hKP : (S.gas m).KP (fun q => hbar q * Real.exp (d q)) a) {b : ι}
    (hN : Summable fun q : {q | b ∈ arcs q} => hbar q * Real.exp (a q + d q))
    (hpos : ∀ Γ, b ∈ S.positions Γ → S.lift m Γ ≠ 0 → ∃ q ∈ S.lift m Γ, b ∈ arcs q)
    (hinj : ∀ Γ₁ Γ₂, S.lift m Γ₁ = S.lift m Γ₂ → S.lift m Γ₁ ≠ 0 → Γ₁ = Γ₂) :
    Summable (fun Γ => (S.torusGas m).rootNorm b Γ * Real.exp ((S.lift m Γ).map d).sum) ∧
      ∑' Γ, (S.torusGas m).rootNorm b Γ * Real.exp ((S.lift m Γ).map d).sum ≤
        ∑' q : {q | b ∈ arcs q}, hbar q * Real.exp (a q + d q) := by
  classical
  have hcomp := ClusterGas.summable_and_tsum_rootNorm_mul_le_of_comp (S.torusGas m)
    ((S.gas m).toClusterGas arcs) (S.lift m) id (b := b) (fun Γ' => (Γ'.map d).sum)
    (fun _ _ _ => rfl)
    (fun Γ hb h0 => (S.gas m).mem_toClusterGas_positions.2
      (hpos Γ hb (S.lift_ne_zero_of_torusWeight_ne_zero h0)))
    (fun Γ₁ Γ₂ _ h₁ _ _ h => hinj Γ₁ Γ₂ h (S.lift_ne_zero_of_torusWeight_ne_zero h₁))
    ((S.gas m).summable_rootNorm_mul_exp_toClusterGas hc hKP hN)
  exact ⟨hcomp.1, hcomp.2.trans ((S.gas m).tsum_rootNorm_mul_exp_toClusterGas_le hc hKP hN)⟩

/-- **The root bound on every torus from the condition of Kotecký and Preiss** ([WL]
`lem:root-bound`, second bound): if on every torus `T_m` the hypotheses of
`TorusGasSequence.summable_and_tsum_rootNorm_torusGas_mul_le` hold with
`Σ_{𝒢 : b ∈ J_𝒢} h̄(𝒢) e^{a(𝒢) + d(𝒢)} ≤ C` (the first bound of `eq:root-bound`), and the weight
`D(Γ)` of a cluster is at most the weight `Σ_{𝒢 ∈ Γ̃} d(𝒢)` of its lift to every torus to which it
lifts, then the root bound `C` with the weight `e^D` holds on every torus. -/
theorem rootBounded_of_KP (arcs : ∀ m, S.Group m → Finset ι) {hbar d a : ∀ m, S.Group m → ℝ}
    {D : K → ℝ} {C : ℝ} (hc : ∀ m q, ‖(S.gas m).activity q‖ ≤ hbar m q)
    (hKP : ∀ m, (S.gas m).KP (fun q => hbar m q * Real.exp (d m q)) (a m))
    (hN : ∀ m b, Summable fun q : {q | b ∈ arcs m q} => hbar m q * Real.exp (a m q + d m q))
    (hC : ∀ m b, ∑' q : {q | b ∈ arcs m q}, hbar m q * Real.exp (a m q + d m q) ≤ C)
    (hpos : ∀ m b Γ, b ∈ S.positions Γ → S.lift m Γ ≠ 0 → ∃ q ∈ S.lift m Γ, b ∈ arcs m q)
    (hinj : ∀ m Γ₁ Γ₂, S.lift m Γ₁ = S.lift m Γ₂ → S.lift m Γ₁ ≠ 0 → Γ₁ = Γ₂)
    (hD : ∀ m Γ, S.lift m Γ ≠ 0 → D Γ ≤ ((S.lift m Γ).map (d m)).sum) :
    S.RootBounded D C := fun m b => by
  obtain ⟨hs, hle⟩ := S.summable_and_tsum_rootNorm_torusGas_mul_le m (arcs m) (hc m) (hKP m)
    (hN m b) (hpos m b) (hinj m)
  have hcmp : ∀ Γ, (S.torusGas m).rootNorm b Γ * Real.exp (D Γ) ≤
      (S.torusGas m).rootNorm b Γ * Real.exp ((S.lift m Γ).map (d m)).sum := fun Γ => by
    by_cases h0 : S.lift m Γ = 0
    · have h := (S.torusGas m).rootNorm_le b Γ
      rw [torusGas_weight, S.torusWeight_of_lift_eq_zero h0, norm_zero] at h
      rw [le_antisymm h ((S.torusGas m).rootNorm_nonneg b Γ), zero_mul, zero_mul]
    · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (hD m Γ h0))
        ((S.torusGas m).rootNorm_nonneg b Γ)
  have hs' := hs.of_nonneg_of_le
    (fun Γ => mul_nonneg ((S.torusGas m).rootNorm_nonneg b Γ) (Real.exp_pos _).le) hcmp
  exact ⟨hs', (Summable.tsum_le_tsum hcmp hs' hs).trans (hle.trans (hC m b))⟩

/-! ### The bounds of a reference gas -/

/-- **A controlled sequence of reference gases** ([WL] `prop:torus-consistency`, `eq:root-bound`):
the weights are consistent along the tori (`TorusGasSequence.TorusConsistent ε`) and satisfy the
root bound `C` with the weights `e^D` on every torus (`TorusGasSequence.RootBounded D C`). These
are the hypotheses of `lem:coefficients`(i), with `D = 0`. -/
structure Controlled (ε : ℕ → ℝ) (D : K → ℝ) (C : ℝ) : Prop where
  consistent : S.TorusConsistent ε
  rootBounded : S.RootBounded D C

namespace Controlled

variable {S} {ε : ℕ → ℝ} {D D' : K → ℝ} {C : ℝ}

/-- **The root bound of the limit gas** (Fatou's lemma). -/
theorem limitGas_rootBounded (h : S.Controlled ε D C) : S.limitGas.RootBounded D C :=
  h.consistent.rootBounded_limitGas h.rootBounded

theorem mono (h : S.Controlled ε D C) (hD : D' ≤ D) : S.Controlled ε D' C :=
  ⟨h.consistent, fun m => (h.rootBounded m).mono hD le_rfl⟩

end Controlled

/-- **The bounds of a line or bent-path gas** ([WL] `prop:torus-consistency`, `eq:root-bound`,
`eq:network-diameter`): a controlled sequence of reference gases on the traversals `ℤ`, under
whose weight `D` the clusters which cross the corner cost `c|b|` (`ClusterGas.CrossingCost`).
These are the hypotheses of `lem:coefficients`(ii) on each of its three gases, with `D = a°`,
`C = C_{S'} 𝔞_{k+1}` and `c = 2c^T_E`. -/
structure ReferenceBounds (S : TorusGasSequence.{u} K ℤ) (ε : ℕ → ℝ) (D : K → ℝ) (C c : ℝ) : Prop
    extends S.Controlled ε D C where
  crossingCost : S.limitGas.CrossingCost D c

/-- The bounds of a line gas give the hypotheses of `lem:coefficients`(i): the weight `D ≥ 0`
may be dropped. -/
theorem ReferenceBounds.controlled_zero {S : TorusGasSequence.{u} K ℤ} {ε : ℕ → ℝ} {D : K → ℝ}
    {C c : ℝ} (h : S.ReferenceBounds ε D C c) : S.Controlled ε 0 C :=
  h.toControlled.mono h.crossingCost.nonneg

end TorusGasSequence

/-! ### The coefficients of a step -/

/-- **The reference gases of a step** ([WL] `sec:coefficients`): for every orientation `v` the
line gas of the line `ℓ_v`, for every ordered pair `(v, w)` the bent-path gas of `B_{v,w}`, as
sequences of reference gases along the tori, with the traversals numbered by `ℤ`, and the period
`Π`. At an `𝐑`-step the `𝐑`-line and `𝐑`-bent-path gases, with the period `Π^𝐑`, form a second
such family (`def:r-coefficients`). The clusters of the line gases are of a type `K`, those of
the bent-path gases of a type `K'`, which may be `K`. -/
structure StepReferenceGases (V : Type*) (K : Type v) (K' : Type w) where
  /-- The line gas of `ℓ_v`. -/
  line : V → TorusGasSequence.{u} K ℤ
  /-- The bent-path gas of `B_{v,w}`. -/
  bent : V → V → TorusGasSequence.{u} K' ℤ
  /-- The period `Π_{k+1}` (or `Π^𝐑_j`). -/
  period : ℕ

namespace StepReferenceGases

variable {V : Type*} {K : Type v} {K' : Type w} (S : StepReferenceGases.{u} V K K')

/-- **The line coefficient** ([WL] `eq:line-coefficient`): `κ_v = Σ_{b=0}^{Π-1} a_v(b)`, with the
density `a_v` of the line gas of `ℓ_v`. -/
def lineCoefficient (v : V) : ℂ := (S.line v).limitGas.lineCoeff S.period

/-- **The line coefficient of an `𝐑`-step** ([WL] `eq:r-coefficients`):
`μ^𝐑_v = (1/Π^𝐑) Σ_{b=0}^{Π^𝐑-1} a^𝐑_v(b)`, for the `𝐑`-line gases. -/
def meanLineCoefficient (v : V) : ℂ := (S.line v).limitGas.meanLineCoeff S.period

/-- **The corner coefficient** ([WL] `eq:corner-coefficient`, `eq:r-coefficients`):
`ζ_{v,w} = Σ_{b ∈ ℤ} (a_{v,w}(b) - k_{v,w}(b))`, with `k_{v,w}(b) = a_v(b)` for `b < 0` and
`a_w(b)` for `b ≥ 0`. -/
def cornerCoefficient (v w : V) : ℂ :=
  ClusterGas.cornerCoeff (S.bent v w).limitGas (S.line v).limitGas (S.line w).limitGas

/-- **The excess of the bent path over its rays** ([WL] `eq:corner-coefficient`):
`a_{v,w}(b) - k_{v,w}(b)`, with the density of the bent-path gas of `B_{v,w}`, and
`k_{v,w}(b) = a_v(b)` for `b < 0`, `a_w(b)` for `b ≥ 0`. -/
def cornerExcess (v w : V) (b : ℤ) : ℂ :=
  ClusterGas.cornerExcess (S.bent v w).limitGas (S.line v).limitGas (S.line w).limitGas b

lemma cornerCoefficient_eq_tsum (v w : V) :
    S.cornerCoefficient v w = ∑' b, S.cornerExcess v w b :=
  rfl

/-- **The bound on the line coefficient** ([WL] `lem:coefficients`(i)): under torus consistency
and the root bound `C` on every torus (`eq:root-bound`), `|κ_v| ≤ Π C`. -/
theorem norm_lineCoefficient_le {v : V} {ε : ℕ → ℝ} {C : ℝ}
    (h : (S.line v).Controlled ε 0 C) : ‖S.lineCoefficient v‖ ≤ S.period * C :=
  ClusterGas.norm_lineCoeff_le _ _ (h.consistent.norm_density_limitGas_le h.rootBounded)

/-- **The bound on the line coefficient of an `𝐑`-step**: under torus consistency and the root
bound `C` on every torus, `|μ^𝐑_v| ≤ C`. -/
theorem norm_meanLineCoefficient_le {v : V} {ε : ℕ → ℝ} {C : ℝ}
    (h : (S.line v).Controlled ε 0 C) : ‖S.meanLineCoefficient v‖ ≤ C :=
  ClusterGas.norm_meanLineCoeff_le _ _ (h.consistent.norm_density_limitGas_le h.rootBounded)

/-- **The line coefficient is the limit of those of the tori**: under torus consistency and the
root bound, `Σ_{b < Π} a_m(b) → κ_v` along the tori. -/
theorem tendsto_lineCoefficient {v : V} {ε : ℕ → ℝ} {C : ℝ}
    (h : (S.line v).Controlled ε 0 C) :
    Tendsto (fun m => ((S.line v).torusGas m).lineCoeff S.period) atTop
      (𝓝 (S.lineCoefficient v)) :=
  h.consistent.tendsto_lineCoeff (h.limitGas_rootBounded.summable_rootNorm le_rfl) S.period

/-- **The line coefficients of a step** ([WL] `lem:coefficients`(i), with `def:r-coefficients`):
if the weights of the line gas of `ℓ_v` are consistent along the tori, satisfy the root bound `C`
on every torus (`eq:root-bound`), and are invariant under the translation by the period, lifted to
a bijection `σ` of the clusters (`lem:locality`(ii)), then
* the density `a_v` is `Π`-periodic;
* `|a_v(b)| ≤ C` for every traversal `b`;
* `|κ_v| ≤ Π C` and `|μ^𝐑_v| ≤ C`;
* `κ_v` is the limit of the line coefficients of the tori. -/
theorem lineCoefficient_spec {v : V} {ε : ℕ → ℝ} {C : ℝ} (h : (S.line v).Controlled ε 0 C)
    (σ : K ≃ K)
    (hs : ∀ Γ, (S.line v).positions (σ Γ) =
      ((S.line v).positions Γ).map (Equiv.addRight (S.period : ℤ)).toEmbedding)
    (hw : ∀ m Γ, (S.line v).torusWeight m (σ Γ) = (S.line v).torusWeight m Γ) :
    Function.Periodic (S.line v).limitGas.density (S.period : ℤ) ∧
      (∀ b, ‖(S.line v).limitGas.density b‖ ≤ C) ∧
      ‖S.lineCoefficient v‖ ≤ S.period * C ∧ ‖S.meanLineCoefficient v‖ ≤ C ∧
      Tendsto (fun m => ((S.line v).torusGas m).lineCoeff S.period) atTop
        (𝓝 (S.lineCoefficient v)) :=
  ⟨(S.line v).density_limitGas_periodic σ _ hs hw,
    h.consistent.norm_density_limitGas_le h.rootBounded, S.norm_lineCoefficient_le h,
    S.norm_meanLineCoefficient_le h, S.tendsto_lineCoefficient h⟩

/-- **The corner coefficients of a step** ([WL] `lem:coefficients`(ii), with
`def:r-coefficients`): let the bent-path gas of `B_{v,w}` and the line gases of `ℓ_v` and `ℓ_w`
have the bounds `TorusGasSequence.ReferenceBounds`: their weights are consistent along the tori and
satisfy the root bound `C` with weights `e^{D}` on every torus (`eq:root-bound`, `D = a°`), under
which the clusters which cross the corner cost `c|b|`, with `c > 0` (`eq:network-diameter`,
`c = 2c^T_E`); and let the clusters of the bent path on
the incoming ray `{b < 0}` be those of the line gas of `ℓ_v` on `{b < 0}`, and those on the
outgoing ray `{b ≥ 0}` those of the line gas of `ℓ_w` on `{b ≥ 0}`, with the same weights
(`lem:locality`(i)). Then, with `y = e^{-c}`,
* `|a_{v,w}(b) - k_{v,w}(b)| ≤ 2C y^{|b|}` for every traversal `b`;
* the series of `ζ_{v,w}` converges absolutely;
* `|ζ_{v,w}| ≤ 2C(1 + y)/(1 - y)` (`eq:corner-coefficient-bound`).

With `C = C_{S'} 𝔞_{k+1}` and `c = 2c^T_E` the last bound is `C_ζ 𝔞_{k+1}`, since
`1 + 2/(e^c - 1) = (1 + y)/(1 - y)`. -/
theorem cornerCoefficient_spec {v w : V} {εB ε₁ ε₂ : ℕ → ℝ} {D' : K' → ℝ} {D₁ D₂ : K → ℝ}
    {c C : ℝ} (hc : 0 < c) (hB : (S.bent v w).ReferenceBounds εB D' C c)
    (h₁ : (S.line v).ReferenceBounds ε₁ D₁ C c) (h₂ : (S.line w).ReferenceBounds ε₂ D₂ C c)
    (hIn : (S.bent v w).limitGas.AgreeOn (S.line v).limitGas (Set.Iio 0))
    (hOut : (S.bent v w).limitGas.AgreeOn (S.line w).limitGas (Set.Ici 0)) :
    (∀ b, ‖S.cornerExcess v w b‖ ≤ 2 * C * Real.exp (-c) ^ b.natAbs) ∧
      Summable (fun b => ‖S.cornerExcess v w b‖) ∧
      ‖S.cornerCoefficient v w‖ ≤ 2 * C * ((1 + Real.exp (-c)) / (1 - Real.exp (-c))) := by
  have hy : |Real.exp (-c)| < 1 := by
    rw [abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]
    exact neg_neg_of_pos hc
  have hb := ClusterGas.norm_cornerExcess_le hIn hOut hB.limitGas_rootBounded
    h₁.limitGas_rootBounded h₂.limitGas_rootBounded hB.crossingCost h₁.crossingCost
    h₂.crossingCost
  exact ⟨hb, ClusterGas.summable_norm_cornerExcess _ _ _ hy hb,
    ClusterGas.norm_cornerCoeff_le _ _ _ hy hb⟩

end StepReferenceGases

end CoreLean.WilsonLoop
