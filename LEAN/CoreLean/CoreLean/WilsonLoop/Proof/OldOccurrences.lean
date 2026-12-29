module

public import CoreLean.WilsonLoop.Cluster.Expansion
public import CoreLean.WilsonLoop.Proof.DressedLoopClass
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Algebra.ExponentialFinsupp
public import CoreLean.WilsonLoop.ForMathlib.Data.Finsupp.Graph

/-!
# The old occurrences — [WL] `eq:old-occurrences`

The interaction of a family `𝔅` of groups of a term ([WL] `def:dressed-loop`(d)) is
`Q_k(𝔅) = exp(-Σ_Γ φ_k(Γ))`, the sum over the clusters `Γ` of the reference gas of the step `k`
which are incompatible with a member of `𝔅`.  In the inductive step ([WL] `sec:inductive-class`)
it is expanded into its *old occurrences* (`eq:old-occurrences`): when `Σ_Γ |φ_k(Γ)| < ∞`,
`Q_k(𝔅) = Σ_μ Π_Γ (-φ_k(Γ))^{μ(Γ)} / μ(Γ)!`,
the sum over the finitely supported multiplicities `μ` of these clusters, absolutely convergent.
The occurrences of `μ` are the pairs `(Γ, μ(Γ))` of its graph, the occurrence vertices of [WL]
`sec:count`, and the norm of the term of `μ` is the product of their activities
`|φ_k(Γ)|ⁿ / n!`.

## Main definitions

* `DressedLoopForm.oldClusters`: the clusters of the reference gas of the step `k` which are
  incompatible with a member of a family, the clusters of its old occurrences
  (`DressedLoopForm.monotone_oldClusters`).
* `DressedLoopForm.OldVertexSet`, `DressedLoopForm.occurrenceFactor`: the finite sets of
  occurrence vertices `(Γ, n)`, `n ≥ 1`, of pairwise distinct old clusters, and their factor
  `Π_{(Γ, n) ∈ V} (-φ_k(Γ))ⁿ / n!`.

## Main statements

* `DressedLoopForm.interaction_eq_exp_tsum_oldClusters`: `Q_k(𝔅) = exp(-Σ_{Γ old} φ_k(Γ))`.
* `DressedLoopForm.hasSum_interaction`: [WL] `eq:old-occurrences`, over the multiplicities of the
  old clusters.
* `DressedLoopForm.summable_norm_oldOccurrence`, `DressedLoopForm.norm_oldOccurrence_eq_prod_graph`:
  the expansion converges absolutely, and the norm of the term of the multiplicities `μ` is the
  product over the occurrence vertices `(Γ, μ(Γ))` of `|φ_k(Γ)|^{μ(Γ)} / μ(Γ)!` ([WL] `sec:count`,
  the proof of `thm:size-bound`).
* `DressedLoopForm.hasSum_interaction_occurrenceVertices`,
  `DressedLoopForm.summable_norm_occurrenceVertices`: the same sum over the finite sets of
  occurrence vertices `(Γ, n)` of pairwise distinct old clusters, the graphs of the multiplicities,
  the form in which the vertices are distributed over the groups of the next step.
* `DressedLoopForm.IsDressed.hasSum_interaction`: in the class, whose clause
  `summable_clusterNumber` gives `Σ_Γ |φ_k(Γ)| < ∞`, `eq:old-occurrences` holds for every family, on
  every term.
* `DressedLoopForm.summable_norm_clusterNumber_of_kp`: the condition of Kotecký and Preiss for the
  reference gas gives `Σ_Γ |φ_k(Γ)| < ∞`, discharging that clause where it holds.
* `InsertionGroup.instFinite`: on finitely many loops, a grid carries finitely many groups.

## Implementation notes

[WL] writes `eq:old-occurrences` over the sequences `(Γ_1, …, Γ_m)` with the factor `(-1)^m / m!`
and passes to the multiplicities when it counts (`sec:count`: "the old occurrences with their
multiplicities, to which there correspond `m! / Π n!` sequences").  The sum over the multiplicities
is the same series with the `m! / Π n!` sequences of given multiplicities grouped, and it is the
form which the occurrence vertices use; it is stated here.  The absolute convergence of
`Σ_Γ |φ_k(Γ)|`, which [WL] takes from `lem:root-bound` at the step `k` ("on every labelled term"),
is the hypothesis of `hasSum_interaction`; in the class it is the clause
`IsDressed.summable_clusterNumber`.  Where the reference gas satisfies the condition of Kotecký and
Preiss (on the terms without large-field regions, `IsDressed.kp_referenceGas` in
`Proof/OccurrenceVertices.lean`), that clause follows
(`summable_norm_clusterNumber_of_kp`), because the groups of a term are finite in number, so that
the rooted bound at the set of all of them bounds every cluster.

## References

* [WL] (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`), `def:dressed-loop`(d),
  `sec:reference-gas`, `eq:old-occurrences`, `sec:count`, `eq:vertex-weights`.
-/

@[expose] public section

open scoped Nat

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} {k : ℕ} {t : CoreTerm C G k}
  {κ : Type*} [DecidableEq κ] {d : κ → ℕ} {γ : κ → List (Bond C.size)}

/-! ### The groups of a term are finite in number -/

-- The home of these instances is next to `CyclicArc` and `InsertionGroup`
-- (`Core/InsertionGroups.lean`); they are here to spare the many dependents of that file a
-- rebuild.
instance CyclicArc.instFinite (P : ℕ) : Finite (CyclicArc P) :=
  Finite.of_injective (fun a : CyclicArc P ↦ (a.start, (⟨a.len, Nat.lt_succ_of_le a.len_le⟩ :
    Fin (P + 1)))) fun a b h ↦ by
      cases a
      cases b
      simp only [Prod.mk.injEq, Fin.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl

/-- On finitely many loops, a grid carries finitely many groups. -/
instance InsertionGroup.instFinite {n : ℕ} [NeZero n] (g : CubeGrid n) [Finite κ]
    (γ : κ → List (Bond n)) : Finite (InsertionGroup g γ) :=
  Finite.of_injective (fun W : InsertionGroup g γ ↦ (W.domains, W.intervals)) fun _ _ h ↦
    InsertionGroup.ext (Prod.ext_iff.1 h).1 (Prod.ext_iff.1 h).2

namespace DressedLoopForm

variable (F : DressedLoopForm t γ (d := d))

/-- **The clusters of the old occurrences of a family** ([WL] `eq:old-occurrences`): the clusters
`Γ` of the reference gas of the step `k` (`IsReferenceCluster`) which are incompatible with a
member of the family `𝔅`, that is, one of whose groups is incompatible with a member of `𝔅`. -/
def oldClusters (𝔅 : Finset (TermGroup C γ t.label.ord_le)) :
    Set (Multiset (TermGroup C γ t.label.ord_le)) :=
  {Γ | F.IsReferenceCluster Γ ∧ ∃ q ∈ Γ, ∃ W ∈ 𝔅, F.Incompatible q W}

theorem mem_oldClusters {𝔅 : Finset (TermGroup C γ t.label.ord_le)}
    {Γ : Multiset (TermGroup C γ t.label.ord_le)} :
    Γ ∈ F.oldClusters 𝔅 ↔ F.IsReferenceCluster Γ ∧ ∃ q ∈ Γ, ∃ W ∈ 𝔅, F.Incompatible q W :=
  Iff.rfl

/-- **The old occurrences are monotone in the family**: a cluster incompatible with a member of
`𝔅` is incompatible with a member of any larger family. -/
theorem monotone_oldClusters : Monotone F.oldClusters := fun _ _ h _ ⟨hΓ, q, hq, W, hW, hqW⟩ ↦
  ⟨hΓ, q, hq, W, h hW, hqW⟩

/-- On the multisets incompatible with a member of `𝔅`, the numbers `φ_k` are those of the old
clusters: `φ_k` vanishes off the clusters of the reference gas. -/
theorem indicator_incompatible_clusterNumber (𝔅 : Finset (TermGroup C γ t.label.ord_le)) :
    {Γ : Multiset _ | ∃ q ∈ Γ, ∃ W ∈ 𝔅, F.Incompatible q W}.indicator F.clusterNumber =
      (F.oldClusters 𝔅).indicator F.clusterNumber := by
  classical
  ext Γ
  by_cases hΓ : F.IsReferenceCluster Γ
  · simp only [Set.indicator_apply, oldClusters, Set.mem_ofPred_eq, hΓ, true_and]
  · rw [Set.indicator_apply_eq_zero.2 fun _ ↦ F.clusterNumber_eq_zero_of_not_isReferenceCluster hΓ,
      Set.indicator_of_notMem fun h : Γ ∈ F.oldClusters 𝔅 ↦ hΓ h.1]

/-- **The interaction is the exponential of the sum over the old clusters**:
`Q_k(𝔅) = exp(-Σ_{Γ old} φ_k(Γ))` ([WL] `def:dressed-loop`(d)). -/
theorem interaction_eq_exp_tsum_oldClusters (𝔅 : Finset (TermGroup C γ t.label.ord_le)) :
    F.interaction 𝔅 = Complex.exp (-∑' Γ : F.oldClusters 𝔅, F.clusterNumber Γ) := by
  rw [interaction, indicator_incompatible_clusterNumber, tsum_subtype]

/-- **The old occurrences** ([WL] `eq:old-occurrences`): if `Σ_{Γ old} |φ_k(Γ)| < ∞`, the
interaction of a family `𝔅` is the absolutely convergent sum, over the finitely supported
multiplicities `μ` of the clusters of the reference gas of the step `k` incompatible with a member
of `𝔅`, of `Π_{Γ ∈ supp μ} (-φ_k(Γ))^{μ(Γ)} / μ(Γ)!`.  [WL] writes the same series over the
sequences of old occurrences with the factor `(-1)^m / m!`; see the module docstring. -/
theorem hasSum_interaction {𝔅 : Finset (TermGroup C γ t.label.ord_le)}
    (h : Summable fun Γ : F.oldClusters 𝔅 ↦ ‖F.clusterNumber Γ‖) :
    HasSum (fun μ : {μ : Multiset (TermGroup C γ t.label.ord_le) →₀ ℕ //
        ↑μ.support ⊆ F.oldClusters 𝔅} ↦ μ.1.prod fun Γ n ↦ (-F.clusterNumber Γ) ^ n / n !)
      (F.interaction 𝔅) := by
  rw [interaction_eq_exp_tsum_oldClusters, ← tsum_neg]
  exact Complex.hasSum_subtype_finsupp_prod_pow_div_factorial (by simpa only [norm_neg] using h)

/-- **The old occurrences converge absolutely**: if `Σ_{Γ old} |φ_k(Γ)| < ∞`, the terms of
`eq:old-occurrences` are absolutely summable over the multiplicities. -/
theorem summable_norm_oldOccurrence {𝔅 : Finset (TermGroup C γ t.label.ord_le)}
    (h : Summable fun Γ : F.oldClusters 𝔅 ↦ ‖F.clusterNumber Γ‖) :
    Summable fun μ : {μ : Multiset (TermGroup C γ t.label.ord_le) →₀ ℕ //
        ↑μ.support ⊆ F.oldClusters 𝔅} ↦ ‖μ.1.prod (fun Γ n ↦ (-F.clusterNumber Γ) ^ n / n !)‖ :=
  NormedSpace.summable_norm_subtype_finsupp_prod_pow_div_factorial
    (by simpa only [norm_neg] using h)

/-- **The term of the multiplicities `μ` and its occurrence vertices** ([WL] `sec:count`, the proof
of `thm:size-bound`): the norm of `Π_Γ (-φ_k(Γ))^{μ(Γ)} / μ(Γ)!` is the product, over the
occurrence vertices `(Γ, n)` of `μ` (its graph `μ.graph`, `n = μ(Γ) ≥ 1`), of their activities
`|φ_k(Γ)|ⁿ / n!` (`eq:vertex-weights`). -/
theorem norm_oldOccurrence_eq_prod_graph (μ : Multiset (TermGroup C γ t.label.ord_le) →₀ ℕ) :
    ‖μ.prod (fun Γ n ↦ (-F.clusterNumber Γ) ^ n / n !)‖ =
      ∏ v ∈ μ.graph, ‖F.clusterNumber v.1‖ ^ v.2 / v.2 ! := by
  rw [norm_finsupp_prod_pow_div_factorial, ← Finsupp.prod_graph]
  simp only [norm_neg]

/-! ### The old occurrences as occurrence vertices -/

/-- **The sets of occurrence vertices of a family** ([WL] `eq:old-occurrences`, `sec:count`): the
finite sets `V` of pairs `(Γ, n)`, `n ≥ 1`, of pairwise distinct clusters `Γ` of the reference gas
of the step `k` incompatible with a member of `𝔅` (`Finsupp.IsGraph`, `oldClusters`). -/
abbrev OldVertexSet (𝔅 : Finset (TermGroup C γ t.label.ord_le)) : Type _ :=
  {V : Finset (Multiset (TermGroup C γ t.label.ord_le) × ℕ) //
    Finsupp.IsGraph V ∧ ∀ v ∈ V, v.1 ∈ F.oldClusters 𝔅}

/-- **The factor of a set of occurrence vertices** ([WL] `eq:old-occurrences` with the sequences of
given multiplicities grouped, `sec:count`): `Π_{(Γ, n) ∈ V} (-φ_k(Γ))ⁿ / n!`. -/
def occurrenceFactor (V : Finset (Multiset (TermGroup C γ t.label.ord_le) × ℕ)) : ℂ :=
  ∏ v ∈ V, (-F.clusterNumber v.1) ^ v.2 / v.2 !

@[simp]
theorem occurrenceFactor_empty : F.occurrenceFactor ∅ = 1 :=
  Finset.prod_empty

/-- The norm of the factor of a set of occurrence vertices is the product of their activities
`|φ_k(Γ)|ⁿ / n!` (`eq:vertex-weights`). -/
theorem norm_occurrenceFactor (V : Finset (Multiset (TermGroup C γ t.label.ord_le) × ℕ)) :
    ‖F.occurrenceFactor V‖ = ∏ v ∈ V, ‖F.clusterNumber v.1‖ ^ v.2 / v.2 ! := by
  simp only [occurrenceFactor, norm_prod, norm_div, norm_pow, norm_neg, RCLike.norm_natCast]

/-- **[WL] `eq:old-occurrences` over the occurrence vertices** (`sec:count`): if
`Σ_{Γ old} |φ_k(Γ)| < ∞`, the interaction of a family `𝔅` is the sum, over the finite sets `V` of
occurrence vertices `(Γ, n)`, `n ≥ 1`, of pairwise distinct old clusters (`Finsupp.IsGraph`), of
`Π_{(Γ, n) ∈ V} (-φ_k(Γ))ⁿ / n!`.  The sets `V` are the graphs of the multiplicities of
`hasSum_interaction` (`Finsupp.graphEquivOfSubset`): each old cluster of a term carries one vertex,
with its multiplicity. -/
theorem hasSum_interaction_occurrenceVertices {𝔅 : Finset (TermGroup C γ t.label.ord_le)}
    (h : Summable fun Γ : F.oldClusters 𝔅 ↦ ‖F.clusterNumber Γ‖) :
    HasSum (fun V : F.OldVertexSet 𝔅 ↦ F.occurrenceFactor V.1) (F.interaction 𝔅) :=
  (Finsupp.hasSum_subtype_graph_iff _ fun Γ n ↦ (-F.clusterNumber Γ) ^ n / n !).2
    (F.hasSum_interaction h)

/-- **The occurrence vertices converge absolutely**: if `Σ_{Γ old} |φ_k(Γ)| < ∞`, the products
over the finite sets of occurrence vertices of pairwise distinct old clusters of
`hasSum_interaction_occurrenceVertices` are absolutely summable. -/
theorem summable_norm_occurrenceVertices {𝔅 : Finset (TermGroup C γ t.label.ord_le)}
    (h : Summable fun Γ : F.oldClusters 𝔅 ↦ ‖F.clusterNumber Γ‖) :
    Summable fun V : F.OldVertexSet 𝔅 ↦ ‖F.occurrenceFactor V.1‖ := by
  simp only [norm_occurrenceFactor]
  refine (Finsupp.summable_subtype_graph_iff _ fun Γ n ↦ ‖F.clusterNumber Γ‖ ^ n / n !).2 ?_
  simpa only [norm_finsupp_prod_pow_div_factorial, norm_neg] using F.summable_norm_oldOccurrence h

/-! ### The convergence of the old occurrences -/

/-- **The condition of Kotecký and Preiss makes the numbers of the clusters summable** ([WL]
`lem:root-bound`, `eq:kp-condition`): on finitely many loops, if the reference gas of the step `k`
satisfies the condition of Kotecký and Preiss with the weights `|c_W| e^{d(W)}`, `d ≥ 0`, and `a`,
then `Σ_Γ |φ_k(Γ)| < ∞` over all the multisets of groups of the term.  The groups are finite in
number, so that the rooted bound (`HardCoreGas.summable_norm_clusterWeight_mul_exp`) at the set of
all of them bounds every cluster.  This discharges the clause `IsDressed.summable_clusterNumber` of
the class wherever the condition holds, as on the terms without large-field regions
(`IsDressed.kp_referenceGas`, in `Proof/OccurrenceVertices.lean`). -/
theorem summable_norm_clusterNumber_of_kp [Finite κ] {d a : F.madeGroups → ℝ} (hd : ∀ W, 0 ≤ d W)
    (hKP : F.referenceGas.KP (fun W ↦ ‖F.subtracted W‖ * Real.exp (d W)) a) :
    Summable fun Γ : Multiset (TermGroup C γ t.label.ord_le) ↦ ‖F.clusterNumber Γ‖ := by
  -- the clusters of the reference gas, which contain a polymer of the finite set of all of them
  have hgas := F.referenceGas.summable_norm_clusterWeight_mul_exp (hbar := fun W ↦ ‖F.subtracted W‖)
    (fun _ ↦ le_rfl) hKP (N := Set.univ) Summable.of_finite
  have hw : Summable fun Γ : Multiset F.madeGroups ↦ ‖F.referenceGas.clusterWeight Γ‖ := by
    refine hgas.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun Γ ↦ ?_
    rcases Multiset.empty_or_exists_mem Γ with rfl | ⟨W, hW⟩
    · rw [HardCoreGas.clusterWeight_eq_zero_of_not_isCluster _ fun hc ↦ hc.1 rfl, norm_zero]
      exact Set.indicator_nonneg (fun _ _ ↦ by positivity) _
    · rw [Set.indicator_of_mem (show Γ ∈ {Γ | ∃ q ∈ Γ, q ∈ Set.univ} from
        ⟨W, hW, Set.mem_univ W⟩)]
      exact le_mul_of_one_le_right (norm_nonneg _)
        (Real.one_le_exp (Multiset.sum_nonneg fun x hx ↦ by
          obtain ⟨W', -, rfl⟩ := Multiset.mem_map.1 hx
          exact hd W'))
  -- `φ_k` is the cluster weight of the reference gas, and vanishes off its clusters
  refine ((Multiset.map_injective (Subtype.val_injective (p := (· ∈ F.madeGroups)))).summable_iff
    fun Γ hΓ ↦ ?_).1 ?_
  · refine norm_eq_zero.2 (F.clusterNumber_eq_zero_of_not_isReferenceCluster fun hc ↦ hΓ ?_)
    obtain ⟨Γ', rfl⟩ := F.exists_map_val_eq hc.2
    exact ⟨Γ', rfl⟩
  · simpa only [Function.comp_def, F.clusterNumber_map_val] using hw

namespace IsDressed

variable [Fintype κ] {π : ∀ c, UnitaryRep G (d c)} {Λ : ℝ} {F} {c : DressedLoopConstants Λ}
  {b : DressedLoopBounds} {a : ℂ} {hG : G.LieInput}

/-- **The old clusters have summable numbers** in the class: `Σ_{Γ old} |φ_k(Γ)| < ∞` for every
family `𝔅`, by the clause `summable_clusterNumber`; the hypothesis of
`DressedLoopForm.hasSum_interaction`. -/
theorem summable_norm_clusterNumber_oldClusters (h : F.IsDressed π c b a hG)
    (𝔅 : Finset (TermGroup C γ t.label.ord_le)) :
    Summable fun Γ : F.oldClusters 𝔅 ↦ ‖F.clusterNumber Γ‖ :=
  h.summable_clusterNumber.subtype _

/-- **[WL] `eq:old-occurrences` in the class**: the interaction of every family is the absolutely
convergent sum of its old occurrences, over their multiplicities
(`DressedLoopForm.hasSum_interaction`), on every term of the class. -/
theorem hasSum_interaction (h : F.IsDressed π c b a hG)
    (𝔅 : Finset (TermGroup C γ t.label.ord_le)) :
    HasSum (fun μ : {μ : Multiset (TermGroup C γ t.label.ord_le) →₀ ℕ //
        ↑μ.support ⊆ F.oldClusters 𝔅} ↦ μ.1.prod fun Γ n ↦ (-F.clusterNumber Γ) ^ n / n !)
      (F.interaction 𝔅) :=
  F.hasSum_interaction (h.summable_norm_clusterNumber_oldClusters 𝔅)

/-- **[WL] `eq:old-occurrences` over the occurrence vertices, in the class**: the interaction of
every family is the absolutely convergent sum over the finite sets of occurrence vertices of
pairwise distinct old clusters (`DressedLoopForm.hasSum_interaction_occurrenceVertices`), on every
term of the class. -/
theorem hasSum_interaction_occurrenceVertices (h : F.IsDressed π c b a hG)
    (𝔅 : Finset (TermGroup C γ t.label.ord_le)) :
    HasSum (fun V : F.OldVertexSet 𝔅 ↦ F.occurrenceFactor V.1) (F.interaction 𝔅) :=
  F.hasSum_interaction_occurrenceVertices (h.summable_norm_clusterNumber_oldClusters 𝔅)

end IsDressed

end DressedLoopForm

end CoreLean.WilsonLoop
