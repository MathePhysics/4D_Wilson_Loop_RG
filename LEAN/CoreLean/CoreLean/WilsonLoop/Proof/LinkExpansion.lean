module

public import CoreLean.WilsonLoop.Core.VacuumClusters
public import CoreLean.WilsonLoop.ForMathlib.Algebra.BigOperators.PowersetSign
public import CoreLean.WilsonLoop.ForMathlib.Analysis.SpecialFunctions.Log.Summable

/-!
# The expansion of the soft interactions of the marked polymers — `eq:link-expansion`,
`eq:vacuum-occurrences`

[WL] (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`, `sec:groups-of-step`)
expands the soft interaction of the marked polymers of a term of `eq:pre-grouping` into sums over
finite sets.  With `Ψ_≥(T) = Σ φ^T(𝒞)` over the clusters incompatible with every member of a set
`T` of marked polymers, `Ψ(M) = Ψ_≥({M})`, `Q(𝔐) = exp Σ_{T ⊆ 𝔐, |T| ≥ 2} (-1)^{|T|} Ψ_≥(T)`, and
the same quantities `Ψ_∘`, `Q_∘` with the weights `φ^T_∘` at the reference data:

* `eq:link-expansion`: `Π_M e^{-Ψ(M)} Q(𝔐) = Π_M e^{-Ψ_∘(M)} Q_∘(𝔐) Σ_𝓛 Π_{λ ∈ 𝓛} u_λ`, the sum
  over the finite sets `𝓛` of links `λ = (T, 𝒞)`, `T ⊆ 𝔐` nonempty and `𝒞` incompatible with every
  member of `T`, with the factors `u_λ = exp((-1)^{|T|} (φ^T(𝒞) - φ^T_∘(𝒞))) - 1`
  (`eq:link-factor`);
* `eq:vacuum-occurrences`: `Q_∘(𝔐) = Σ_𝒪 Π_{𝒞 ∈ 𝒪} v_𝒞`, the sum over the finite sets `𝒪` of
  clusters incompatible with `s(𝒞) ≥ 2` members of `𝔐`, `v_𝒞 = exp((s(𝒞) - 1) φ^T_∘(𝒞)) - 1`.

Both are proved here for any weights `φ`, `φ₀` of any clusters with any relation of
incompatibility with the marked polymers, under the absolute convergence of the weights of the
clusters incompatible with each member of `𝔐`, and then for upstream's `Ψ`, `Q` of the vacuum
polymers (`CoreLean.PolymerGrid.Psi`, `CoreLean.PolymerGrid.Qm`), with vacuum-bounded activities
at the configuration and at the reference data.

## Main definitions

* `linkFactor φ φ₀ λ`, `vacuumOccurrenceFactor φ₀ s 𝒞`: the factors `u_λ` and `v_𝒞`.
* `ClusterIncidence.incSum inc φ T`: `Ψ_≥(T)` for the weights `φ` and the incompatibility `inc`.
* `ClusterIncidence.IsLink inc 𝔐 λ`: `λ = (T, 𝒞)` is a link of `𝔐`.
* `ClusterIncidence.incCount inc 𝔐 𝒞`: the number `s(𝒞)` of the members of `𝔐` incompatible with
  `𝒞`.

## Main statements

* `ClusterIncidence.hasSum_prod_linkFactor`:
  `Σ_𝓛 Π_{λ ∈ 𝓛} u_λ = exp Σ_{∅ ≠ T ⊆ 𝔐} (-1)^{|T|} (Ψ_≥(T) - Ψ_≥,∘(T))`.
* `ClusterIncidence.prod_exp_neg_mul_exp_sum`:
  `Π_M e^{-Ψ(M)} Q(𝔐) = exp Σ_{∅ ≠ T ⊆ 𝔐} (-1)^{|T|} Ψ_≥(T)`.
* `ClusterIncidence.sum_mul_incSum_eq_tsum`: the inclusion–exclusion
  `Σ_{T ⊆ 𝔐, |T| ≥ 2} (-1)^{|T|} Ψ_≥(T) = Σ_{s(𝒞) ≥ 2} (s(𝒞) - 1) φ(𝒞)`;
  `ClusterIncidence.hasSum_prod_vacuumOccurrenceFactor`: `Σ_𝒪 Π_{𝒞 ∈ 𝒪} v_𝒞 = Q_∘(𝔐)`.
* `CubeGrid.IsVacuumBounded.hasSum_linkExpansion`: **`eq:link-expansion`** for upstream's `Ψ`, `Q`;
  `CubeGrid.IsVacuumBounded.hasSum_linkExpansion_pair`: the same with the reference activities on
  another family of polymers.
* `CubeGrid.IsVacuumBounded.hasSum_vacuumOccurrences`: **`eq:vacuum-occurrences`** for upstream's
  `Q`.

## Implementation notes

* **The sums over finite sets** are sums over `Finset` of the subtype of the links, resp. of the
  clusters with `s(𝒞) ≥ 2`, converging unconditionally (`HasSum`); [WL]'s absolute convergence of
  `Π_λ (1 + u_λ)` is the summability of `|u_λ|` behind `Complex.hasSum_prod_exp_sub_one`.
* **The clusters** are arbitrary here: for the vacuum polymers they are the multisets of unions of
  cubes with the weights `Cubes.clusterWeight` (`eq:vacuum-cluster-weight`), which vanish off the
  clusters, so that the factors `u_λ`, `v_𝒞` vanish off the clusters too.

## References

* [WL] `eq:vacuum-cluster-weight`, `prop:marked-polymers`, `eq:vacuum-interaction`,
  `eq:link-factor`, `eq:link-expansion`, `eq:vacuum-occurrences`; Core
  (`Continuum Limit Drafts/BALABAN_CORE.tex`), `lem:marked-expansion` and its proof (the
  inclusion–exclusion).
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

/-! ### The factors of the links and of the vacuum occurrences -/

section Factors

variable {ι β : Type*} (φ φ₀ : ι → ℂ)

/-- **The factor of a link** ([WL] `eq:link-factor`): for a link `λ = (T, 𝒞)` of a set `T` of
marked polymers and a cluster `𝒞`, `u_λ = exp((-1)^{|T|} y_𝒞) - 1`, `y_𝒞 = φ(𝒞) - φ₀(𝒞)` the
difference of the weights of the cluster at the configuration and at the reference data. -/
def linkFactor (l : Finset β × ι) : ℂ :=
  Complex.exp ((-1) ^ #l.1 * (φ l.2 - φ₀ l.2)) - 1

/-- **The factor of a vacuum occurrence** ([WL] `eq:vacuum-occurrences`): for a cluster `𝒞`
incompatible with `s` marked polymers, `v_𝒞 = exp((s - 1) φ₀(𝒞)) - 1`, `φ₀(𝒞)` the weight of the
cluster at the reference data. -/
def vacuumOccurrenceFactor (s : ℕ) (𝒞 : ι) : ℂ :=
  Complex.exp (((s : ℂ) - 1) * φ₀ 𝒞) - 1

variable {φ φ₀}

/-- **The factor of a link vanishes at the reference data** ([WL] after `eq:link-factor`). -/
theorem linkFactor_eq_zero {l : Finset β × ι} (h : φ l.2 = φ₀ l.2) : linkFactor φ φ₀ l = 0 := by
  simp [linkFactor, h]

/-- The factor of a link whose cluster has the weight `0` at the configuration and at the
reference data (a multiset which is not a cluster, for the weights of the clusters as multisets)
vanishes. -/
theorem linkFactor_eq_zero_of_eq_zero {l : Finset β × ι} (h : φ l.2 = 0) (h₀ : φ₀ l.2 = 0) :
    linkFactor φ φ₀ l = 0 :=
  linkFactor_eq_zero (h.trans h₀.symm)

/-- The factor of a vacuum occurrence incompatible with one marked polymer vanishes. -/
@[simp]
theorem vacuumOccurrenceFactor_one (𝒞 : ι) : vacuumOccurrenceFactor φ₀ 1 𝒞 = 0 := by
  simp [vacuumOccurrenceFactor]

/-- The factor of a vacuum occurrence whose cluster has the weight `0` at the reference data (a
multiset which is not a cluster, for the weights of the clusters as multisets) vanishes. -/
theorem vacuumOccurrenceFactor_eq_zero {𝒞 : ι} (h : φ₀ 𝒞 = 0) (s : ℕ) :
    vacuumOccurrenceFactor φ₀ s 𝒞 = 0 := by
  simp [vacuumOccurrenceFactor, h]

end Factors

/-! ### The cluster sums of the sets of marked polymers -/

namespace ClusterIncidence

variable {ι β : Type*} (inc : ι → β → Prop)

/-- **`Ψ_≥(T)`** ([WL] `prop:marked-polymers`(iii)): the sum of the weights `φ(𝒞)` of the clusters
`𝒞` which are incompatible (`inc`) with every member of `T`. -/
def incSum {E : Type*} [AddCommMonoid E] [TopologicalSpace E] (φ : ι → E) (T : Finset β) : E :=
  ∑' 𝒞, {𝒞 | ∀ M ∈ T, inc 𝒞 M}.indicator φ 𝒞

/-- **A link of a set `𝔐` of marked polymers** ([WL] before `eq:link-factor`): a pair `(T, 𝒞)` of a
nonempty subset `T ⊆ 𝔐` and a cluster `𝒞` which is incompatible with every member of `T`. -/
def IsLink (𝔐 : Finset β) (l : Finset β × ι) : Prop :=
  l.1 ⊆ 𝔐 ∧ l.1.Nonempty ∧ ∀ M ∈ l.1, inc l.2 M

open scoped Classical in
/-- **The number `s(𝒞)`** ([WL] before `eq:vacuum-occurrences`): the number of the members of `𝔐`
with which the cluster `𝒞` is incompatible. -/
def incCount (𝔐 : Finset β) (𝒞 : ι) : ℕ :=
  #{M ∈ 𝔐 | inc 𝒞 M}

variable {inc} {𝔐 : Finset β}

/-- `s(𝒞)` is the number of the members of `𝔐` incompatible with `𝒞`, for any decidability of the
incompatibility. -/
theorem incCount_eq_card {𝒞 : ι} [DecidablePred (inc 𝒞)] :
    incCount inc 𝔐 𝒞 = #{M ∈ 𝔐 | inc 𝒞 M} := by
  unfold incCount
  convert rfl

open scoped Classical in
/-- `s(𝒞) > 0` iff `𝒞` is incompatible with a member of `𝔐`. -/
theorem incCount_pos_iff {𝒞 : ι} : 0 < incCount inc 𝔐 𝒞 ↔ ∃ M ∈ 𝔐, inc 𝒞 M := by
  rw [incCount, card_pos, filter_nonempty_iff]

open scoped Classical in
/-- `s(𝒞) ≥ 2` iff `𝒞` is incompatible with two distinct members of `𝔐`. -/
theorem two_le_incCount_iff {𝒞 : ι} :
    2 ≤ incCount inc 𝔐 𝒞 ↔ ∃ M₁ ∈ 𝔐, ∃ M₂ ∈ 𝔐, M₁ ≠ M₂ ∧ inc 𝒞 M₁ ∧ inc 𝒞 M₂ := by
  rw [incCount, show (2 ≤ _) ↔ 1 < _ from Iff.rfl, one_lt_card]
  simp only [mem_filter]
  exact ⟨fun ⟨a, ⟨ha, ha'⟩, b, ⟨hb, hb'⟩, hab⟩ ↦ ⟨a, ha, b, hb, hab, ha', hb'⟩,
    fun ⟨a, ha, b, hb, hab, ha', hb'⟩ ↦ ⟨a, ⟨ha, ha'⟩, b, ⟨hb, hb'⟩, hab⟩⟩

/-- The clusters incompatible with every member of a nonempty `T ⊆ 𝔐` are absolutely summable if
those incompatible with each member of `𝔐` are. -/
theorem summable_norm_indicator_forall {E : Type*} [SeminormedAddCommGroup E] {φ : ι → E}
    (hφ : ∀ M ∈ 𝔐, Summable fun 𝒞 ↦ ‖{𝒞 | inc 𝒞 M}.indicator φ 𝒞‖) {T : Finset β}
    (hT : T ⊆ 𝔐) (hne : T.Nonempty) :
    Summable fun 𝒞 ↦ ‖{𝒞 | ∀ M ∈ T, inc 𝒞 M}.indicator φ 𝒞‖ := by
  obtain ⟨M, hM⟩ := hne
  refine (hφ M (hT hM)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun 𝒞 ↦ ?_
  by_cases h : ∀ M ∈ T, inc 𝒞 M
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem (h M hM)]
  · rw [Set.indicator_of_notMem h, norm_zero]
    exact norm_nonneg _

/-- **A sum over the links** ([WL] `eq:link-expansion`): if `g` is absolutely summable over the
clusters incompatible with each member of `𝔐`, then `Σ_λ c(T) g(𝒞)` over the links `λ = (T, 𝒞)` of
`𝔐` is `Σ_{∅ ≠ T ⊆ 𝔐} c(T) Σ_{𝒞 ≁ T} g(𝒞)`. -/
theorem hasSum_mul_link {R : Type*} [NormedRing R] [CompleteSpace R] (c : Finset β → R)
    {g : ι → R} (hg : ∀ M ∈ 𝔐, Summable fun 𝒞 ↦ ‖{𝒞 | inc 𝒞 M}.indicator g 𝒞‖) :
    HasSum (fun l : {l // IsLink inc 𝔐 l} ↦ c l.1.1 * g l.1.2)
      (∑ T ∈ 𝔐.powerset with T.Nonempty, c T * incSum inc g T) := by
  classical
  have key : ∀ T ∈ 𝔐.powerset.filter Finset.Nonempty,
      HasSum (fun l : {l // IsLink inc 𝔐 l} ↦ if l.1.1 = T then c T * g l.1.2 else 0)
        (c T * incSum inc g T) := fun T hT ↦ by
    obtain ⟨hT𝔐, hne⟩ := mem_filter.1 hT
    have hs := (summable_norm_indicator_forall hg (mem_powerset.1 hT𝔐) hne).of_norm
    have h₁ := (hasSum_subtype_iff_indicator.2 hs.hasSum).mul_left (c T)
    let e : {𝒞 | ∀ M ∈ T, inc 𝒞 M} → {l // IsLink inc 𝔐 l} :=
      fun 𝒞 ↦ ⟨(T, 𝒞), mem_powerset.1 hT𝔐, hne, 𝒞.2⟩
    have he : Function.Injective e := fun a b h ↦ Subtype.ext (congrArg (·.1.2) h)
    refine (he.hasSum_iff fun l hl ↦ ?_).1 ?_
    · refine ite_eq_right_iff.2 fun hlT ↦ absurd ?_ hl
      exact ⟨⟨l.1.2, (hlT ▸ l.2.2.2 : ∀ M ∈ T, inc l.1.2 M)⟩, Subtype.ext (Prod.ext hlT.symm rfl)⟩
    · convert h₁ using 1
      all_goals first | rfl | (ext 𝒞; simp [e])
  convert hasSum_sum key using 1
  ext l
  rw [Finset.sum_ite_eq]
  split_ifs with hl
  · rfl
  · exact absurd (mem_filter.2 ⟨mem_powerset.2 l.2.1, l.2.2.1⟩) hl

variable {φ φ₀ : ι → ℂ}

/-- **The product of the link factors** ([WL] `eq:link-expansion`): if the weights `φ`, `φ₀` of the
clusters incompatible with each member of `𝔐` are absolutely summable,
`Σ_𝓛 Π_{λ ∈ 𝓛} u_λ = exp Σ_{∅ ≠ T ⊆ 𝔐} (-1)^{|T|} (Ψ_≥(T) - Ψ_≥,∘(T))`, the sum over the finite
sets `𝓛` of links of `𝔐`. -/
theorem hasSum_prod_linkFactor
    (hφ : ∀ M ∈ 𝔐, Summable fun 𝒞 ↦ ‖{𝒞 | inc 𝒞 M}.indicator φ 𝒞‖)
    (hφ₀ : ∀ M ∈ 𝔐, Summable fun 𝒞 ↦ ‖{𝒞 | inc 𝒞 M}.indicator φ₀ 𝒞‖) :
    HasSum (fun 𝓛 : Finset {l // IsLink inc 𝔐 l} ↦ ∏ l ∈ 𝓛, linkFactor φ φ₀ l.1)
      (Complex.exp (∑ T ∈ 𝔐.powerset with T.Nonempty,
        (-1) ^ #T * (incSum inc φ T - incSum inc φ₀ T))) := by
  have hy : ∀ M ∈ 𝔐, Summable fun 𝒞 ↦ ‖{𝒞 | inc 𝒞 M}.indicator (φ - φ₀) 𝒞‖ := fun M hM ↦
    .of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun 𝒞 ↦ by rw [Set.indicator_sub', Pi.sub_apply]; exact norm_sub_le _ _)
      ((hφ M hM).add (hφ₀ M hM))
  have ha := hasSum_mul_link (fun T ↦ ((-1) ^ #T : ℂ)) hy
  have hna : Summable fun l : {l // IsLink inc 𝔐 l} ↦ ‖(-1) ^ #l.1.1 * (φ - φ₀) l.1.2‖ := by
    have := (hasSum_mul_link (𝔐 := 𝔐) (fun _ ↦ (1 : ℝ)) (g := fun 𝒞 ↦ ‖(φ - φ₀) 𝒞‖)
      fun M hM ↦ by simpa [norm_indicator_eq_indicator_norm] using hy M hM).summable
    simpa using this
  have hsub : ∀ T ∈ {T ∈ 𝔐.powerset | T.Nonempty},
      (-1) ^ #T * incSum inc (φ - φ₀) T = (-1) ^ #T * (incSum inc φ T - incSum inc φ₀ T) :=
    fun T hT ↦ by
      obtain ⟨hT𝔐, hne⟩ := mem_filter.1 hT
      rw [incSum, incSum, incSum, Set.indicator_sub', ← Summable.tsum_sub
        (summable_norm_indicator_forall hφ (mem_powerset.1 hT𝔐) hne).of_norm
        (summable_norm_indicator_forall hφ₀ (mem_powerset.1 hT𝔐) hne).of_norm]
      rfl
  rw [← sum_congr rfl hsub, ← ha.tsum_eq]
  exact Complex.hasSum_prod_exp_sub_one hna

/-- **The marked factors and the soft interaction** ([WL] before `eq:link-expansion`): with
`Ψ(M) = Ψ_≥({M})` and `Q(𝔐) = exp Σ_{T ⊆ 𝔐, |T| ≥ 2} (-1)^{|T|} Ψ_≥(T)`,
`Π_M e^{-Ψ(M)} Q(𝔐) = exp Σ_{∅ ≠ T ⊆ 𝔐} (-1)^{|T|} Ψ_≥(T)`. -/
theorem prod_exp_neg_mul_exp_sum (F : Finset β → ℂ) (𝔐 : Finset β) :
    (∏ M ∈ 𝔐, Complex.exp (-F {M})) *
        Complex.exp (∑ T ∈ 𝔐.powerset with 2 ≤ #T, (-1) ^ #T * F T) =
      Complex.exp (∑ T ∈ 𝔐.powerset with T.Nonempty, (-1) ^ #T * F T) := by
  classical
  have hsplit : {T ∈ 𝔐.powerset | T.Nonempty} =
      𝔐.powersetCard 1 ∪ {T ∈ 𝔐.powerset | 2 ≤ #T} := by
    ext T
    by_cases hT : T ⊆ 𝔐
    · simp only [mem_filter, mem_powerset, mem_union, mem_powersetCard, ← card_pos, hT, true_and]
      omega
    · simp [hT]
  have hdisj : Disjoint (𝔐.powersetCard 1) {T ∈ 𝔐.powerset | 2 ≤ #T} :=
    disjoint_left.2 fun T h₁ h₂ ↦ by
      have := (mem_powersetCard.1 h₁).2
      have := (mem_filter.1 h₂).2
      omega
  rw [hsplit, sum_union hdisj, Complex.exp_add, powersetCard_one, sum_map]
  congr 1
  rw [Complex.exp_sum]
  exact prod_congr rfl fun M _ ↦ by
    simp only [Function.Embedding.coeFn_mk, card_singleton, pow_one, neg_one_mul]

open scoped Classical in
/-- **The inclusion–exclusion of the soft interaction** ([WL] before `eq:vacuum-occurrences`; Core,
the proof of `lem:marked-expansion`): if the weights of the clusters incompatible with each member
of `𝔐` are absolutely summable,
`Σ_{T ⊆ 𝔐, |T| ≥ 2} (-1)^{|T|} Ψ_≥(T) = Σ_𝒞 (s(𝒞) - 1) φ(𝒞)`, the sum over the clusters
incompatible with `s(𝒞) ≥ 2` members of `𝔐`, since `Σ_{T ⊆ S, |T| ≥ 2} (-1)^{|T|} = #S - 1` for
`S ≠ ∅`. -/
theorem sum_mul_incSum_eq_tsum (hφ : ∀ M ∈ 𝔐, Summable fun 𝒞 ↦ ‖{𝒞 | inc 𝒞 M}.indicator φ 𝒞‖) :
    ∑ T ∈ 𝔐.powerset with 2 ≤ #T, (-1) ^ #T * incSum inc φ T =
      ∑' 𝒞, {𝒞 | 2 ≤ incCount inc 𝔐 𝒞}.indicator
        (fun 𝒞 ↦ ((incCount inc 𝔐 𝒞 : ℂ) - 1) * φ 𝒞) 𝒞 := by
  have hs : ∀ T ∈ {T ∈ 𝔐.powerset | 2 ≤ #T}, Summable fun 𝒞 ↦
      (-1) ^ #T * {𝒞 | ∀ M ∈ T, inc 𝒞 M}.indicator φ 𝒞 := fun T hT ↦ by
    obtain ⟨hT𝔐, h2⟩ := mem_filter.1 hT
    exact ((summable_norm_indicator_forall hφ (mem_powerset.1 hT𝔐)
      (card_pos.1 (by omega))).of_norm).mul_left _
  simp_rw [incSum, ← tsum_mul_left]
  rw [← Summable.tsum_finsetSum hs]
  refine tsum_congr fun 𝒞 ↦ ?_
  classical
  simp only [Set.indicator_apply, Set.mem_ofPred_eq]
  rw [_root_.CoreLean.PolymerGrid.sum_powerset_ite 𝔐 (inc 𝒞) (inst := inferInstance) (φ 𝒞),
    sum_powerset_filter_two_le_neg_one_pow_card, ite_mul, zero_mul]
  simp only [incCount_eq_card]

/-- **The expansion of the flat soft interaction** ([WL] `eq:vacuum-occurrences`): if the weights
of the clusters incompatible with each member of `𝔐` are absolutely summable,
`Σ_𝒪 Π_{𝒞 ∈ 𝒪} v_𝒞 = exp Σ_{T ⊆ 𝔐, |T| ≥ 2} (-1)^{|T|} Ψ_≥(T)`, the sum over the finite sets `𝒪`
of clusters incompatible with `s(𝒞) ≥ 2` members of `𝔐`. -/
theorem hasSum_prod_vacuumOccurrenceFactor
    (hφ : ∀ M ∈ 𝔐, Summable fun 𝒞 ↦ ‖{𝒞 | inc 𝒞 M}.indicator φ 𝒞‖) :
    HasSum (fun 𝒪 : Finset {𝒞 // 2 ≤ incCount inc 𝔐 𝒞} ↦
        ∏ 𝒞 ∈ 𝒪, vacuumOccurrenceFactor φ (incCount inc 𝔐 𝒞) 𝒞)
      (Complex.exp (∑ T ∈ 𝔐.powerset with 2 ≤ #T, (-1) ^ #T * incSum inc φ T)) := by
  classical
  set a : {𝒞 // 2 ≤ incCount inc 𝔐 𝒞} → ℂ := fun 𝒞 ↦ ((incCount inc 𝔐 𝒞 : ℂ) - 1) * φ 𝒞
  have hb : Summable fun 𝒞 ↦ (#𝔐 : ℝ) * ∑ M ∈ 𝔐, ‖{𝒞 | inc 𝒞 M}.indicator φ 𝒞‖ :=
    (summable_sum hφ).mul_left _
  have hna : Summable fun 𝒞 ↦ ‖a 𝒞‖ := by
    refine (hb.comp_injective Subtype.val_injective).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      fun 𝒞 ↦ ?_
    obtain ⟨𝒞, h𝒞⟩ := 𝒞
    have hle : incCount inc 𝔐 𝒞 ≤ #𝔐 := card_filter_le _ _
    obtain ⟨M, hM𝔐, hMinc⟩ := incCount_pos_iff.1 (lt_of_lt_of_le two_pos h𝒞)
    simp only [a, Function.comp_apply, norm_mul]
    refine mul_le_mul ?_ ?_ (norm_nonneg _) (Nat.cast_nonneg _)
    · rw [show ((incCount inc 𝔐 𝒞 : ℂ) - 1) = ((incCount inc 𝔐 𝒞 - 1 : ℕ) : ℂ) by
        rw [Nat.cast_sub (by omega), Nat.cast_one], Complex.norm_natCast]
      exact_mod_cast (Nat.sub_le _ _).trans hle
    · refine le_trans ?_ (single_le_sum (fun M _ ↦ norm_nonneg _) hM𝔐)
      rw [Set.indicator_of_mem (show inc 𝒞 M from hMinc)]
  have ht : ∑' 𝒞, a 𝒞 = ∑' 𝒞, {𝒞 | 2 ≤ incCount inc 𝔐 𝒞}.indicator
      (fun 𝒞 ↦ ((incCount inc 𝔐 𝒞 : ℂ) - 1) * φ 𝒞) 𝒞 :=
    _root_.tsum_subtype {𝒞 | 2 ≤ incCount inc 𝔐 𝒞}
      (fun 𝒞 ↦ ((incCount inc 𝔐 𝒞 : ℂ) - 1) * φ 𝒞)
  rw [sum_mul_incSum_eq_tsum hφ, ← ht]
  exact Complex.hasSum_prod_exp_sub_one hna

end ClusterIncidence

open ClusterIncidence

/-! ### The vacuum polymers -/


namespace CubeGrid.IsVacuumBounded

open _root_.CoreLean.PolymerGrid

variable {n : ℕ} [NeZero n] {g : CubeGrid n} {P : Finset (Finset g.Idx)} {H : P → ℂ} {κ : ℝ}
  (h : g.IsVacuumBounded κ H) (hP : ∀ Z ∈ P, Cubes.IsConn Z) (hκ : kappaVac ≤ κ)
include h hP hκ

/-- The weights of the clusters incompatible with each member of `𝔐` are absolutely summable, the
hypothesis of the expansions. -/
theorem summable_norm_indicator_clusterNotSim (M : Finset g.Idx) :
    Summable fun 𝒞 ↦ ‖{𝒞 | Cubes.ClusterNotSim 𝒞 M}.indicator (Cubes.clusterWeight P H) 𝒞‖ :=
  h.summable_norm_indicator_clusterWeight hP hκ _ M fun _ h𝒞 ↦ h𝒞

/-- **`Ψ_≥(T)` of upstream is `incSum`** of the weights of the clusters, for a nonempty `T`. -/
theorem psiGe_eq_incSum {T : Finset (Finset g.Idx)} (hT : T.Nonempty) :
    PsiGe P H T = incSum Cubes.ClusterNotSim (Cubes.clusterWeight P H) T :=
  h.psiGe_eq_tsum_clusterWeight hP hκ hT

/-- **`Ψ(M)` of upstream is `incSum`** of the weights of the clusters over `{M}`. -/
theorem psi_eq_incSum (M : Finset g.Idx) :
    Psi P H M = incSum Cubes.ClusterNotSim (Cubes.clusterWeight P H) {M} := by
  rw [h.psi_eq_tsum_clusterWeight hP hκ, incSum]
  simp only [mem_singleton, forall_eq]

/-- **The marked factors and the soft interaction of upstream** are
`exp Σ_{∅ ≠ T ⊆ 𝔐} (-1)^{|T|} Ψ_≥(T)`, with `Ψ_≥` the sums of the weights of the clusters. -/
theorem prod_exp_neg_psi_mul_qm (𝔐 : Finset (Finset g.Idx)) :
    (∏ M ∈ 𝔐, Complex.exp (-Psi P H M)) * Qm P H 𝔐 =
      Complex.exp (∑ T ∈ 𝔐.powerset with T.Nonempty,
        (-1) ^ #T * incSum Cubes.ClusterNotSim (Cubes.clusterWeight P H) T) := by
  rw [← prod_exp_neg_mul_exp_sum, Qm]
  congr 1
  · exact prod_congr rfl fun M _ ↦ by rw [h.psi_eq_incSum hP hκ]
  · congr 1
    refine sum_congr rfl fun T hT ↦ ?_
    rw [h.psiGe_eq_incSum hP hκ (card_pos.1 (by have := (mem_filter.1 hT).2; omega))]

/-- **[WL] `eq:link-expansion` for two vacuum gases**: the expansion of `Π_M e^{-Ψ(M)} Q(𝔐)` for
vacuum-bounded activities `H` on a family `P` around vacuum-bounded activities `H₀` on any other
family `Q`, with the links `λ = (T, 𝒞)` of `𝔐` and the factors
`u_λ = exp((-1)^{|T|} (φ^T(𝒞) - φ^T_∘(𝒞))) - 1`. The weight of a cluster is `0` for a gas on whose
family it does not occur, as in `sec:new-region`. -/
theorem hasSum_linkExpansion_pair {Q : Finset (Finset g.Idx)} (hQ : ∀ Z ∈ Q, Cubes.IsConn Z)
    {H₀ : Q → ℂ} {κ₀ : ℝ} (h₀ : g.IsVacuumBounded κ₀ H₀) (hκ₀ : kappaVac ≤ κ₀)
    (𝔐 : Finset (Finset g.Idx)) :
    HasSum (fun 𝓛 : Finset {l // IsLink Cubes.ClusterNotSim 𝔐 l} ↦
        (∏ M ∈ 𝔐, Complex.exp (-Psi Q H₀ M)) * Qm Q H₀ 𝔐 *
          ∏ l ∈ 𝓛, linkFactor (Cubes.clusterWeight P H) (Cubes.clusterWeight Q H₀) l.1)
      ((∏ M ∈ 𝔐, Complex.exp (-Psi P H M)) * Qm P H 𝔐) := by
  rw [h.prod_exp_neg_psi_mul_qm hP hκ, h₀.prod_exp_neg_psi_mul_qm hQ hκ₀]
  convert (hasSum_prod_linkFactor (inc := Cubes.ClusterNotSim) (𝔐 := 𝔐)
    (φ := Cubes.clusterWeight P H) (φ₀ := Cubes.clusterWeight Q H₀)
    (fun M _ ↦ h.summable_norm_indicator_clusterNotSim hP hκ M)
    fun M _ ↦ h₀.summable_norm_indicator_clusterNotSim hQ hκ₀ M).mul_left _ using 1
  rw [← Complex.exp_add, ← sum_add_distrib]
  exact congrArg _ (sum_congr rfl fun T _ ↦ by ring)

/-- **[WL] `eq:link-expansion`**: for vacuum-bounded activities `H` at the configuration and `H₀`
at the reference data (rates `κ, κ₀ ≥ κ_vac`) and any finite family `𝔐` of unions of cubes,
`Π_M e^{-Ψ(M)} Q(𝔐) = Π_M e^{-Ψ_∘(M)} Q_∘(𝔐) Σ_𝓛 Π_{λ ∈ 𝓛} u_λ`, the sum over the finite sets `𝓛`
of links `λ = (T, 𝒞)` of `𝔐` converging unconditionally, with
`u_λ = exp((-1)^{|T|} (φ^T(𝒞) - φ^T_∘(𝒞))) - 1`. -/
theorem hasSum_linkExpansion {H₀ : P → ℂ} {κ₀ : ℝ} (h₀ : g.IsVacuumBounded κ₀ H₀)
    (hκ₀ : kappaVac ≤ κ₀) (𝔐 : Finset (Finset g.Idx)) :
    HasSum (fun 𝓛 : Finset {l // IsLink Cubes.ClusterNotSim 𝔐 l} ↦
        (∏ M ∈ 𝔐, Complex.exp (-Psi P H₀ M)) * Qm P H₀ 𝔐 *
          ∏ l ∈ 𝓛, linkFactor (Cubes.clusterWeight P H) (Cubes.clusterWeight P H₀) l.1)
      ((∏ M ∈ 𝔐, Complex.exp (-Psi P H M)) * Qm P H 𝔐) :=
  h.hasSum_linkExpansion_pair hP hκ hP h₀ hκ₀ 𝔐

/-- **[WL] `eq:vacuum-occurrences`**: for vacuum-bounded activities `H₀` at the reference data
(rate `κ₀ ≥ κ_vac`) and any finite family `𝔐` of unions of cubes, `Q_∘(𝔐) = Σ_𝒪 Π_{𝒞 ∈ 𝒪} v_𝒞`,
the sum over the finite sets `𝒪` of clusters incompatible with `s(𝒞) ≥ 2` members of `𝔐`
converging unconditionally, with `v_𝒞 = exp((s(𝒞) - 1) φ^T_∘(𝒞)) - 1`. -/
theorem hasSum_vacuumOccurrences (𝔐 : Finset (Finset g.Idx)) :
    HasSum (fun 𝒪 : Finset {𝒞 // 2 ≤ incCount Cubes.ClusterNotSim 𝔐 𝒞} ↦
        ∏ 𝒞 ∈ 𝒪, vacuumOccurrenceFactor (Cubes.clusterWeight P H)
          (incCount Cubes.ClusterNotSim 𝔐 𝒞) 𝒞)
      (Qm P H 𝔐) := by
  rw [Qm]
  convert hasSum_prod_vacuumOccurrenceFactor (inc := Cubes.ClusterNotSim) (𝔐 := 𝔐)
    (φ := Cubes.clusterWeight P H)
    (fun M _ ↦ h.summable_norm_indicator_clusterNotSim hP hκ M) using 3 with T hT
  rw [h.psiGe_eq_incSum hP hκ (card_pos.1 (by have := (mem_filter.1 hT).2; omega))]

end CubeGrid.IsVacuumBounded

end CoreLean.WilsonLoop
