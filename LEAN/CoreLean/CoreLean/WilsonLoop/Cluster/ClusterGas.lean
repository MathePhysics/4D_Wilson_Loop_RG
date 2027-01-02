module

public import CoreLean.WilsonLoop.Cluster.Expansion
public import Mathlib.Data.Multiset.Functor
public import CoreLean.WilsonLoop.ForMathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Gases of weighted clusters — cluster densities

In [WL] `sec:coefficients` the step factor is extracted from the reference gas along each loop by
allocating every cluster `Γ` equally to the traversals `b ∈ J_Γ` in the arcs of its groups. The
*line gas* and the *bent-path gas* are families of clusters with given weights (limits of the
weights of the reference gas over larger and larger tori), and their densities
`a(b) = Σ_{Γ : b ∈ J_Γ} Φ(Γ)/|J_Γ|` give the coefficients `κ_v`, `ζ_{v,w}` (and, at an
`𝐑`-step, `μ^𝐑`, `ζ^𝐑`) of `def:step-factor`.

This file treats these objects for arbitrary weights: a *cluster gas* is a type `K` of clusters,
each with a finite set `J_Γ` of positions in an index set `ι` and a weight `Φ(Γ)` in a real normed
space. The cluster gas of a hard-core gas (`HardCoreGas.toClusterGas`) is the case of the
reference gas on a torus; the line and corner coefficients are in
`CoreLean.WilsonLoop.Proof.Coefficients`.

## Main definitions

* `CoreLean.WilsonLoop.ClusterGas K ι E`: positions `J_Γ ⊆ ι` and weights `Φ(Γ) ∈ E`.
* `ClusterGas.density`: `a(b) = Σ_{Γ : b ∈ J_Γ} Φ(Γ)/|J_Γ|` (`eq:line-coefficient`,
  `eq:allocation`).
* `ClusterGas.RootBounded g D C`: `Σ_{Γ : b ∈ J_Γ} |Φ(Γ)| e^{D(Γ)} ≤ C` at every `b` (the second
  bound of `eq:root-bound`).
* `ClusterGas.AgreeOn g₁ g₂ S` matches all clusters within `S` with equal positions and weights.
  On a whole ray this is a sufficient condition stronger than `lem:locality`(i).
  See `ClusterGas.RootMatch` for the comparison in `lem:coefficients`(ii).
* `HardCoreGas.toClusterGas`: the clusters of a hard-core gas with `J_Γ = ⋃_{𝒢 ∈ Γ} J_𝒢`.

## Main statements

* `ClusterGas.sum_density`: `Σ_b a(b) = Σ_Γ Φ(Γ)` on a finite index set (`eq:allocation`);
  `HardCoreGas.sum_density_toClusterGas`, under the rooted hypotheses of `eq:root-bound`, which
  give the summability `Σ_𝒢 w(𝒢) e^{a(𝒢)} < ∞` of the cluster expansion
  (`HardCoreGas.summable_of_summable_rooted`).
* `ClusterGas.density_equiv`, `ClusterGas.density_periodic`: relabelling and periodicity of the
  densities (the generic content of `lem:locality`(ii) and of the periodicity in
  `lem:coefficients`(i)); `HardCoreGas.density_toClusterGas_periodic`.
* `ClusterGas.norm_density_sub_le`: two gases which agree on all but a small part of the clusters
  at `b` have close densities at `b` (the argument of `lem:coefficients`(ii));
  `ClusterGas.tsum_compl_rootNorm_le` bounds that part by the tail of large clusters
  (`eq:cluster-tail`); `ClusterGas.norm_density_sub_le_of_agreeOn` combines the two for gases which
  agree on a set of positions.
* `ClusterGas.RootBounded.mono`, `ClusterGas.RootBounded.norm_density_le`: root bounds are monotone
  in the weight, and bound the density.
* `ClusterGas.norm_density_le`, `HardCoreGas.norm_density_toClusterGas_le`: `|a(b)|` is at most
  the rooted sum, hence at most `Σ_{𝒢 : b ∈ J_𝒢} w(𝒢) e^{a(𝒢)}` for a hard-core gas (the first bound
  of `lem:coefficients`(i), from the case `d = 0` of the second bound of `lem:root-bound`);
  `HardCoreGas.tsum_rootNorm_mul_exp_toClusterGas_le`: the second bound of `lem:root-bound`, with
  the weights `e^{d(Γ)}`, as `ClusterGas.tsum_compl_rootNorm_le` uses it.

## References

* [WL] `Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`, `sec:coefficients`,
  `eq:line-coefficient`, `lem:coefficients`, `eq:allocation` (proof of `thm:flat-part`),
  `lem:locality`, `lem:root-bound`, `eq:cluster-tail`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

/-- **A gas of weighted clusters** ([WL] `sec:coefficients`): clusters of a type `K`, each with a
finite set `J_Γ` of positions in `ι` (the traversals in the arcs of its groups) and a weight
`Φ(Γ)`. The line and bent-path gases of [WL] are of this form with `ι = ℤ`. -/
structure ClusterGas (K ι E : Type*) where
  /-- The positions `J_Γ` of a cluster. -/
  positions : K → Finset ι
  /-- The weight `Φ(Γ)` of a cluster. -/
  weight : K → E

namespace ClusterGas

variable {K K' ι ι' E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### The density -/

section Density

variable (g : ClusterGas K ι E)

/-- The clusters at the position `b`: those with `b ∈ J_Γ`. -/
def clustersAt (b : ι) : Set K := {Γ | b ∈ g.positions Γ}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
@[simp] lemma mem_clustersAt {b : ι} {Γ : K} : Γ ∈ g.clustersAt b ↔ b ∈ g.positions Γ := Iff.rfl

/-- The share `Φ(Γ)/|J_Γ|` of a cluster at `b`, and `0` if `b ∉ J_Γ`. -/
def densityTerm (b : ι) : K → E :=
  (g.clustersAt b).indicator fun Γ => ((g.positions Γ).card : ℝ)⁻¹ • g.weight Γ

/-- **The density** ([WL] `eq:line-coefficient`, `eq:allocation`):
`a(b) = Σ_{Γ : b ∈ J_Γ} Φ(Γ)/|J_Γ|`. -/
def density (b : ι) : E := ∑' Γ, g.densityTerm b Γ

lemma densityTerm_of_mem {b : ι} {Γ : K} (h : b ∈ g.positions Γ) :
    g.densityTerm b Γ = ((g.positions Γ).card : ℝ)⁻¹ • g.weight Γ :=
  Set.indicator_of_mem (show Γ ∈ g.clustersAt b from h) _

lemma densityTerm_of_notMem {b : ι} {Γ : K} (h : b ∉ g.positions Γ) : g.densityTerm b Γ = 0 :=
  Set.indicator_of_notMem (show Γ ∉ g.clustersAt b from h) _

/-- The rooted norms `|Φ(Γ)|` of the clusters at `b`, and `0` on the others. -/
def rootNorm (b : ι) : K → ℝ := (g.clustersAt b).indicator fun Γ => ‖g.weight Γ‖

omit [NormedSpace ℝ E] in
lemma rootNorm_of_mem {b : ι} {Γ : K} (h : b ∈ g.positions Γ) : g.rootNorm b Γ = ‖g.weight Γ‖ :=
  Set.indicator_of_mem (show Γ ∈ g.clustersAt b from h) _

omit [NormedSpace ℝ E] in
lemma rootNorm_of_notMem {b : ι} {Γ : K} (h : b ∉ g.positions Γ) : g.rootNorm b Γ = 0 :=
  Set.indicator_of_notMem (show Γ ∉ g.clustersAt b from h) _

omit [NormedSpace ℝ E] in
lemma rootNorm_nonneg (b : ι) (Γ : K) : 0 ≤ g.rootNorm b Γ :=
  Set.indicator_nonneg (fun _ _ => norm_nonneg _) Γ

omit [NormedSpace ℝ E] in
lemma rootNorm_le (b : ι) (Γ : K) : g.rootNorm b Γ ≤ ‖g.weight Γ‖ := by
  by_cases h : b ∈ g.positions Γ
  · rw [g.rootNorm_of_mem h]
  · rw [g.rootNorm_of_notMem h]
    exact norm_nonneg _

lemma norm_densityTerm_le (b : ι) (Γ : K) : ‖g.densityTerm b Γ‖ ≤ g.rootNorm b Γ := by
  by_cases hΓ : b ∈ g.positions Γ
  · rw [g.densityTerm_of_mem hΓ, g.rootNorm_of_mem hΓ, norm_smul, norm_inv, Real.norm_natCast]
    have h1 : (1 : ℝ) ≤ (g.positions Γ).card := by exact_mod_cast card_pos.2 ⟨b, hΓ⟩
    exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ h1)
  · rw [g.densityTerm_of_notMem hΓ, g.rootNorm_of_notMem hΓ, norm_zero]

variable [CompleteSpace E]

lemma summable_densityTerm {b : ι} (hb : Summable (g.rootNorm b)) :
    Summable (g.densityTerm b) :=
  hb.of_norm_bounded (g.norm_densityTerm_le b)

omit [CompleteSpace E] in
/-- The part of the density which comes from a set `S` of clusters is bounded by the rooted norms
of `S`. -/
lemma norm_tsum_subtype_densityTerm_le {b : ι} (hb : Summable (g.rootNorm b)) (S : Set K) :
    ‖∑' Γ : S, g.densityTerm b Γ‖ ≤ ∑' Γ : S, g.rootNorm b Γ :=
  tsum_of_norm_bounded (hb.subtype (· ∈ S)).hasSum fun Γ => g.norm_densityTerm_le b Γ

omit [CompleteSpace E] in
/-- **The density is bounded by the rooted sum** (the first step of [WL] `lem:coefficients`(i),
`|J_Γ| ≥ 1`): `|a(b)| ≤ Σ_{Γ : b ∈ J_Γ} |Φ(Γ)|`. -/
theorem norm_density_le {b : ι} (hb : Summable (g.rootNorm b)) :
    ‖g.density b‖ ≤ ∑' Γ, g.rootNorm b Γ :=
  tsum_of_norm_bounded hb.hasSum fun Γ => g.norm_densityTerm_le b Γ

/-- **The allocation of the clusters to their positions** ([WL] `eq:allocation`): on a finite set
of positions, if the weights are absolutely summable and every cluster of nonzero weight has a
position, then `Σ_b a(b) = Σ_Γ Φ(Γ)`. -/
theorem sum_density [Fintype ι] (hs : Summable fun Γ => ‖g.weight Γ‖)
    (hJ : ∀ Γ, g.weight Γ ≠ 0 → (g.positions Γ).Nonempty) :
    ∑ b, g.density b = ∑' Γ, g.weight Γ := by
  have hsum : ∀ b, Summable (g.densityTerm b) := fun b =>
    g.summable_densityTerm (hs.of_nonneg_of_le (g.rootNorm_nonneg b) (g.rootNorm_le b))
  simp only [density]
  rw [← Summable.tsum_finsetSum fun b _ => hsum b]
  refine tsum_congr fun Γ => ?_
  classical
  simp only [densityTerm, Set.indicator_apply, mem_clustersAt]
  rw [Finset.sum_ite, sum_const_zero, add_zero, sum_const, filter_mem_eq_inter, univ_inter]
  by_cases hΓ : g.weight Γ = 0
  · rw [hΓ, smul_zero, smul_zero]
  · have hc : ((g.positions Γ).card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.2 (hJ Γ hΓ)).ne'
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hc, one_smul]

end Density

/-! ### Relabelling and periodicity -/

/-- **Relabelling of the densities** (the generic content of [WL] `lem:locality`(ii)): a bijection
`σ` of the clusters over a bijection `τ` of the positions, which preserves the weights, carries the
density at `b` to the density at `τ b`. -/
theorem density_equiv (g : ClusterGas K ι E) (g' : ClusterGas K' ι' E) (σ : K ≃ K') (τ : ι ≃ ι')
    (hs : ∀ Γ, g'.positions (σ Γ) = (g.positions Γ).map τ.toEmbedding)
    (hw : ∀ Γ, g'.weight (σ Γ) = g.weight Γ) (b : ι) :
    g'.density (τ b) = g.density b := by
  rw [density, ← σ.tsum_eq]
  refine tsum_congr fun Γ => ?_
  by_cases h : b ∈ g.positions Γ
  · have h' : τ b ∈ g'.positions (σ Γ) := by rw [hs]; exact mem_map_of_mem _ h
    rw [g'.densityTerm_of_mem h', g.densityTerm_of_mem h, hs, card_map, hw]
  · have h' : τ b ∉ g'.positions (σ Γ) := by simpa [hs] using h
    rw [g'.densityTerm_of_notMem h', g.densityTerm_of_notMem h]

/-- **Periodicity of the densities** (the generic content of the periodicity in [WL]
`lem:coefficients`(i)): if the translation by `p` of the positions lifts to a bijection of the
clusters which preserves the weights, the density is `p`-periodic. -/
theorem density_periodic [AddGroup ι] (g : ClusterGas K ι E) (σ : K ≃ K) (p : ι)
    (hs : ∀ Γ, g.positions (σ Γ) = (g.positions Γ).map (Equiv.addRight p).toEmbedding)
    (hw : ∀ Γ, g.weight (σ Γ) = g.weight Γ) :
    Function.Periodic g.density p :=
  fun b => g.density_equiv g σ (Equiv.addRight p) hs hw b

/-! ### Comparison of two gases -/

/-- **Two gases which agree on most clusters at `b` have close densities at `b`** (the argument
of [WL] `lem:coefficients`(ii)): if a set `A₁` of clusters of `g₁` corresponds to a set `A₂` of
clusters of `g₂` with the same positions and weights, and the clusters at `b` outside `A₁` and
`A₂` have rooted norms at most `ε₁` and `ε₂`, then `|a₁(b) - a₂(b)| ≤ ε₁ + ε₂`. -/
theorem norm_density_sub_le [CompleteSpace E] {K₁ K₂ : Type*} (g₁ : ClusterGas K₁ ι E)
    (g₂ : ClusterGas K₂ ι E) {b : ι} (h₁ : Summable (g₁.rootNorm b))
    (h₂ : Summable (g₂.rootNorm b)) {A₁ : Set K₁} {A₂ : Set K₂} (e : A₁ ≃ A₂)
    (hs : ∀ Γ, g₂.positions (e Γ) = g₁.positions Γ) (hw : ∀ Γ, g₂.weight (e Γ) = g₁.weight Γ)
    {ε₁ ε₂ : ℝ} (hε₁ : ∑' Γ : ↥A₁ᶜ, g₁.rootNorm b Γ ≤ ε₁)
    (hε₂ : ∑' Γ : ↥A₂ᶜ, g₂.rootNorm b Γ ≤ ε₂) :
    ‖g₁.density b - g₂.density b‖ ≤ ε₁ + ε₂ := by
  have hA : ∑' Γ : A₁, g₁.densityTerm b Γ = ∑' Γ : A₂, g₂.densityTerm b Γ := by
    rw [← e.tsum_eq]
    refine tsum_congr fun Γ => ?_
    by_cases h : b ∈ g₁.positions Γ
    · rw [g₁.densityTerm_of_mem h, g₂.densityTerm_of_mem (by rwa [hs]), hs, hw]
    · rw [g₁.densityTerm_of_notMem h, g₂.densityTerm_of_notMem (by rwa [hs])]
  rw [density, density, ← (g₁.summable_densityTerm h₁).tsum_subtype_add_tsum_subtype_compl A₁,
    ← (g₂.summable_densityTerm h₂).tsum_subtype_add_tsum_subtype_compl A₂, hA,
    add_sub_add_left_eq_sub]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · exact (g₁.norm_tsum_subtype_densityTerm_le h₁ _).trans hε₁
  · exact (g₂.norm_tsum_subtype_densityTerm_le h₂ _).trans hε₂

omit [NormedSpace ℝ E] in
/-- **The tail of the clusters at `b`** (the generic form of [WL] `eq:cluster-tail`, as it is used
in `lem:coefficients`(ii)): if the clusters at `b` outside a set `A` have size `s(Γ) ≥ R`, and the
size is controlled by a weight, `c s(Γ) ≤ D(Γ)` with `c ≥ 0`, then their rooted norms add up to at
most `e^{-cR} Σ_{Γ : b ∈ J_Γ} |Φ(Γ)| e^{D(Γ)}`. -/
theorem tsum_compl_rootNorm_le (g : ClusterGas K ι E) {b : ι} {A : Set K} (s D : K → ℝ)
    {c R : ℝ} (hc : 0 ≤ c) (hsize : ∀ Γ ∉ A, b ∈ g.positions Γ → R ≤ s Γ)
    (hD : ∀ Γ, c * s Γ ≤ D Γ) (hsum : Summable fun Γ => g.rootNorm b Γ * Real.exp (D Γ)) :
    ∑' Γ : ↥Aᶜ, g.rootNorm b Γ ≤ Real.exp (-(c * R)) * ∑' Γ, g.rootNorm b Γ * Real.exp (D Γ) := by
  have hle : ∀ Γ : ↥Aᶜ, g.rootNorm b Γ ≤
      Real.exp (-(c * R)) * (g.rootNorm b Γ * Real.exp (D Γ)) := fun Γ => by
    by_cases hb : b ∈ g.positions Γ
    · rw [mul_left_comm, ← Real.exp_add]
      refine le_mul_of_one_le_right (g.rootNorm_nonneg b Γ) (Real.one_le_exp ?_)
      nlinarith [hsize Γ Γ.2 hb, hD Γ]
    · rw [g.rootNorm_of_notMem hb]
      simp
  have hsum' : Summable fun Γ => Real.exp (-(c * R)) * (g.rootNorm b Γ * Real.exp (D Γ)) :=
    hsum.mul_left _
  calc ∑' Γ : ↥Aᶜ, g.rootNorm b Γ
      ≤ ∑' Γ : ↥Aᶜ, Real.exp (-(c * R)) * (g.rootNorm b Γ * Real.exp (D Γ)) :=
        Summable.tsum_le_tsum hle ((hsum'.subtype _).of_nonneg_of_le
          (fun Γ => g.rootNorm_nonneg b Γ) hle) (hsum'.subtype _)
    _ ≤ ∑' Γ, Real.exp (-(c * R)) * (g.rootNorm b Γ * Real.exp (D Γ)) :=
        Summable.tsum_subtype_le _ _ (fun Γ => mul_nonneg (Real.exp_pos _).le
          (mul_nonneg (g.rootNorm_nonneg b Γ) (Real.exp_pos _).le)) hsum'
    _ = Real.exp (-(c * R)) * ∑' Γ, g.rootNorm b Γ * Real.exp (D Γ) := tsum_mul_left

/-! ### Root bounds -/

section RootBounded

omit [NormedSpace ℝ E] in
/-- **The root bound with an exponential weight** (the generic form of the second bound of [WL]
`eq:root-bound`): `Σ_{Γ : b ∈ J_Γ} |Φ(Γ)| e^{D(Γ)} ≤ C` at every position `b`, the series
converging. In [WL] `D = a°`, the weight of the condition of Kotecký and Preiss, and
`C = C_{S'} 𝔞_{k+1}`; the bound on the density in `lem:coefficients`(i) uses the case `D = 0`
(`ClusterGas.rootBounded_zero_iff`). -/
def RootBounded (g : ClusterGas K ι E) (D : K → ℝ) (C : ℝ) : Prop :=
  ∀ b, Summable (fun Γ => g.rootNorm b Γ * Real.exp (D Γ)) ∧
    ∑' Γ, g.rootNorm b Γ * Real.exp (D Γ) ≤ C

omit [NormedSpace ℝ E] in
/-- The rooted sums of [WL] `eq:root-bound` are monotone in the exponent. It suffices to
compare exponents on the clusters at `b` of nonzero weight. -/
theorem summable_and_tsum_rootNorm_mul_exp_le
    (g : ClusterGas K ι E) {b : ι} {D D' : K → ℝ}
    (hD : ∀ Γ, b ∈ g.positions Γ → g.weight Γ ≠ 0 → D Γ ≤ D' Γ)
    (hs : Summable fun Γ ↦ g.rootNorm b Γ * Real.exp (D' Γ)) :
    Summable (fun Γ ↦ g.rootNorm b Γ * Real.exp (D Γ)) ∧
      ∑' Γ, g.rootNorm b Γ * Real.exp (D Γ) ≤ ∑' Γ, g.rootNorm b Γ * Real.exp (D' Γ) := by
  have hle : ∀ Γ, g.rootNorm b Γ * Real.exp (D Γ) ≤ g.rootNorm b Γ * Real.exp (D' Γ) := fun Γ ↦ by
    by_cases hb : b ∈ g.positions Γ
    · by_cases h0 : g.weight Γ = 0
      · simp [g.rootNorm_of_mem hb, h0]
      · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (hD Γ hb h0)) (g.rootNorm_nonneg b Γ)
    · simp [g.rootNorm_of_notMem hb]
  have hs' := hs.of_nonneg_of_le
    (fun Γ ↦ mul_nonneg (g.rootNorm_nonneg b Γ) (Real.exp_pos _).le) hle
  exact ⟨hs', hs'.tsum_le_tsum hle hs⟩

variable {g : ClusterGas K ι E} {D D' : K → ℝ} {C C' : ℝ}

section

omit [NormedSpace ℝ E]

lemma RootBounded.summable (h : g.RootBounded D C) (b : ι) :
    Summable fun Γ => g.rootNorm b Γ * Real.exp (D Γ) :=
  (h b).1

lemma RootBounded.tsum_le (h : g.RootBounded D C) (b : ι) :
    ∑' Γ, g.rootNorm b Γ * Real.exp (D Γ) ≤ C :=
  (h b).2

/-- The root bound without a weight: `Σ_{Γ : b ∈ J_Γ} |Φ(Γ)| ≤ C` at every position `b`. -/
lemma rootBounded_zero_iff :
    g.RootBounded 0 C ↔ ∀ b, Summable (g.rootNorm b) ∧ ∑' Γ, g.rootNorm b Γ ≤ C := by
  simp [RootBounded]

/-- **Root bounds are monotone** in the weight and in the bound. -/
theorem RootBounded.mono (h : g.RootBounded D C) (hD : D' ≤ D) (hC : C ≤ C') :
    g.RootBounded D' C' := fun b => by
  obtain ⟨hs, hle⟩ := g.summable_and_tsum_rootNorm_mul_exp_le
    (fun Γ _ _ ↦ hD Γ) (h.summable b)
  exact ⟨hs, hle.trans ((h.tsum_le b).trans hC)⟩

/-- Under a root bound with a nonnegative weight the rooted norms are summable. -/
lemma RootBounded.summable_rootNorm (h : g.RootBounded D C) (hD : 0 ≤ D) (b : ι) :
    Summable (g.rootNorm b) :=
  (rootBounded_zero_iff.1 (h.mono hD le_rfl) b).1

end

/-- **The bound on the density** ([WL] `lem:coefficients`(i), with `|J_Γ| ≥ 1`): under a root
bound `C` with a nonnegative weight, `|a(b)| ≤ C`. -/
theorem RootBounded.norm_density_le (h : g.RootBounded D C) (hD : 0 ≤ D) (b : ι) :
    ‖g.density b‖ ≤ C :=
  have h0 := rootBounded_zero_iff.1 (h.mono hD le_rfl) b
  (g.norm_density_le h0.1).trans h0.2

end RootBounded

/-! ### Gases which agree on a set of positions -/

section AgreeOn

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- The clusters within a set `S` of positions: those with a position, all of their positions
in `S`. -/
def clustersWithin (g : ClusterGas K ι E) (S : Set ι) : Set K :=
  {Γ | (g.positions Γ).Nonempty ∧ ↑(g.positions Γ) ⊆ S}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
@[simp] lemma mem_clustersWithin {g : ClusterGas K ι E} {S : Set ι} {Γ : K} :
    Γ ∈ g.clustersWithin S ↔ (g.positions Γ).Nonempty ∧ ↑(g.positions Γ) ⊆ S :=
  Iff.rfl

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- **Two gases agree on a set of positions** if their clusters within `S` correspond with
the same positions and weights. For the bent path `B_{v,w}` and the line `ℓ_w`, agreement on
the outgoing ray `S = {b ≥ 0}` is a sufficient condition stronger than [WL] `lem:locality`(i).
The network of a cluster with all positions on that ray may reach the other ray. See
`ClusterGas.RootMatch` for the comparison at each traversal in `lem:coefficients`(ii). -/
def AgreeOn (g₁ : ClusterGas K ι E) (g₂ : ClusterGas K' ι E) (S : Set ι) : Prop :=
  ∃ e : g₁.clustersWithin S ≃ g₂.clustersWithin S,
    ∀ Γ, g₂.positions (e Γ) = g₁.positions Γ ∧ g₂.weight (e Γ) = g₁.weight Γ

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma AgreeOn.symm {g₁ : ClusterGas K ι E} {g₂ : ClusterGas K' ι E} {S : Set ι}
    (h : g₁.AgreeOn g₂ S) : g₂.AgreeOn g₁ S := by
  obtain ⟨e, he⟩ := h
  refine ⟨e.symm, fun Γ => ?_⟩
  obtain ⟨hs, hw⟩ := he (e.symm Γ)
  rw [Equiv.apply_symm_apply] at hs hw
  exact ⟨hs.symm, hw.symm⟩

/-- **Two gases which agree on `S` have close densities** (the argument of [WL]
`lem:coefficients`(ii)): if the clusters at `b` with a position outside `S` have weights
`D ≥ R`, then
`|a₁(b) - a₂(b)| ≤ e^{-R} (Σ_{Γ ∋ b} |Φ₁(Γ)| e^{D₁(Γ)} + Σ_{Γ ∋ b} |Φ₂(Γ)| e^{D₂(Γ)})`. -/
theorem norm_density_sub_le_of_agreeOn [CompleteSpace E] {g₁ : ClusterGas K ι E}
    {g₂ : ClusterGas K' ι E} {S : Set ι} (h : g₁.AgreeOn g₂ S) {b : ι} (D₁ : K → ℝ)
    (D₂ : K' → ℝ) {R : ℝ}
    (hR₁ : ∀ Γ, b ∈ g₁.positions Γ → ¬↑(g₁.positions Γ) ⊆ S → R ≤ D₁ Γ)
    (hR₂ : ∀ Γ, b ∈ g₂.positions Γ → ¬↑(g₂.positions Γ) ⊆ S → R ≤ D₂ Γ)
    (h₁ : Summable (g₁.rootNorm b)) (h₂ : Summable (g₂.rootNorm b))
    (hs₁ : Summable fun Γ => g₁.rootNorm b Γ * Real.exp (D₁ Γ))
    (hs₂ : Summable fun Γ => g₂.rootNorm b Γ * Real.exp (D₂ Γ)) :
    ‖g₁.density b - g₂.density b‖ ≤ Real.exp (-R) *
      (∑' Γ, g₁.rootNorm b Γ * Real.exp (D₁ Γ) + ∑' Γ, g₂.rootNorm b Γ * Real.exp (D₂ Γ)) := by
  obtain ⟨e, he⟩ := h
  rw [mul_add]
  refine g₁.norm_density_sub_le g₂ h₁ h₂ e (fun Γ => (he Γ).1) (fun Γ => (he Γ).2) ?_ ?_
  · simpa using g₁.tsum_compl_rootNorm_le (A := g₁.clustersWithin S) D₁ D₁ zero_le_one
      (fun Γ hΓ hb => hR₁ Γ hb fun hS => hΓ ⟨⟨b, hb⟩, hS⟩) (fun Γ => (one_mul _).le) hs₁
  · simpa using g₂.tsum_compl_rootNorm_le (A := g₂.clustersWithin S) D₂ D₂ zero_le_one
      (fun Γ hΓ hb => hR₂ Γ hb fun hS => hΓ ⟨⟨b, hb⟩, hS⟩) (fun Γ => (one_mul _).le) hs₂

end AgreeOn

end ClusterGas

/-! ### The cluster gas of a hard-core gas -/

namespace HardCoreGas

variable {Q ι : Type*} [DecidableEq ι] (G : HardCoreGas Q)

/-- **The cluster gas of a hard-core gas** ([WL] `sec:reference-gas`): the multisets `Γ` of
polymers with the positions `J_Γ = ⋃_{𝒢 ∈ Γ} J_𝒢` (the traversals in the arcs of the groups of
`Γ`) and the weights `Φ(Γ)`. -/
def toClusterGas (J : Q → Finset ι) : ClusterGas (Multiset Q) ι ℂ where
  positions Γ := (Γ.bind fun q => (J q).val).toFinset
  weight := G.clusterWeight

@[simp] lemma toClusterGas_weight (J : Q → Finset ι) :
    (G.toClusterGas J).weight = G.clusterWeight := rfl

@[simp] lemma mem_toClusterGas_positions {J : Q → Finset ι} {Γ : Multiset Q} {b : ι} :
    b ∈ (G.toClusterGas J).positions Γ ↔ ∃ q ∈ Γ, b ∈ J q := by
  simp [toClusterGas]

/-- The clusters at `b` are the multisets which meet the polymers whose positions contain `b`. -/
lemma toClusterGas_clustersAt (J : Q → Finset ι) (b : ι) :
    (G.toClusterGas J).clustersAt b = {Γ | ∃ q ∈ Γ, q ∈ {q | b ∈ J q}} :=
  Set.ext fun _ => G.mem_toClusterGas_positions

/-- The rooted norms of the cluster gas of a hard-core gas, with the weights `e^{d(Γ)}`, are the
weights of the clusters which meet the polymers with `b ∈ J_𝒢`. -/
lemma rootNorm_mul_exp_toClusterGas (J : Q → Finset ι) (d : Q → ℝ) (b : ι) (Γ : Multiset Q) :
    (G.toClusterGas J).rootNorm b Γ * Real.exp (Γ.map d).sum =
      {Γ : Multiset Q | ∃ q ∈ Γ, q ∈ {q | b ∈ J q}}.indicator
        (fun Γ => ‖G.clusterWeight Γ‖ * Real.exp (Γ.map d).sum) Γ := by
  rw [ClusterGas.rootNorm, toClusterGas_clustersAt, toClusterGas_weight,
    Set.indicator_mul_left]

section RootBound

variable {J : Q → Finset ι} {hbar d a : Q → ℝ}

/-- **The root bound for the cluster gas of a hard-core gas** ([WL] `lem:root-bound`, second
bound): under the condition of Kotecký and Preiss for `h̄e^d` and `a` with `|c| ≤ h̄`, the clusters
at `b` have `Σ_{Γ : b ∈ J_Γ} |Φ(Γ)| e^{d(Γ)} < ∞` if `Σ_{𝒢 : b ∈ J_𝒢} h̄(𝒢) e^{a(𝒢) + d(𝒢)} < ∞`. -/
theorem summable_rootNorm_mul_exp_toClusterGas (hc : ∀ q, ‖G.activity q‖ ≤ hbar q)
    (hKP : G.KP (fun q => hbar q * Real.exp (d q)) a) {b : ι}
    (hN : Summable fun q : {q | b ∈ J q} => hbar q * Real.exp (a q + d q)) :
    Summable fun Γ => (G.toClusterGas J).rootNorm b Γ * Real.exp (Γ.map d).sum := by
  simpa only [rootNorm_mul_exp_toClusterGas] using
    G.summable_norm_clusterWeight_mul_exp hc hKP hN

/-- **The root bound for the cluster gas of a hard-core gas** ([WL] `lem:root-bound`, second
bound): under the hypotheses of `HardCoreGas.summable_rootNorm_mul_exp_toClusterGas`,
`Σ_{Γ : b ∈ J_Γ} |Φ(Γ)| e^{d(Γ)} ≤ Σ_{𝒢 : b ∈ J_𝒢} h̄(𝒢) e^{a(𝒢) + d(𝒢)}`. -/
theorem tsum_rootNorm_mul_exp_toClusterGas_le (hc : ∀ q, ‖G.activity q‖ ≤ hbar q)
    (hKP : G.KP (fun q => hbar q * Real.exp (d q)) a) {b : ι}
    (hN : Summable fun q : {q | b ∈ J q} => hbar q * Real.exp (a q + d q)) :
    ∑' Γ, (G.toClusterGas J).rootNorm b Γ * Real.exp (Γ.map d).sum ≤
      ∑' q : {q | b ∈ J q}, hbar q * Real.exp (a q + d q) := by
  simpa only [rootNorm_mul_exp_toClusterGas] using
    G.tsum_norm_clusterWeight_mul_exp_le hc hKP hN

end RootBound

section Density

variable {J : Q → Finset ι} {w a : Q → ℝ}

/-- The case `d = 0` of the root bound: the clusters at `b` are absolutely summable. -/
theorem summable_rootNorm_toClusterGas (hc : ∀ q, ‖G.activity q‖ ≤ w q) (hKP : G.KP w a) {b : ι}
    (hN : Summable fun q : {q | b ∈ J q} => w q * Real.exp (a q)) :
    Summable ((G.toClusterGas J).rootNorm b) := by
  simpa using G.summable_rootNorm_mul_exp_toClusterGas (d := 0) hc (by simpa using hKP)
    (by simpa using hN)

/-- **The density of a hard-core gas is bounded by the root bound** ([WL] `lem:coefficients`(i),
from the case `d = 0` of the second bound of `lem:root-bound`): under the condition of Kotecký and
Preiss with `|c| ≤ w`, `|a(b)| ≤ Σ_{𝒢 : b ∈ J_𝒢} w(𝒢) e^{a(𝒢)}`. -/
theorem norm_density_toClusterGas_le (hc : ∀ q, ‖G.activity q‖ ≤ w q) (hKP : G.KP w a) {b : ι}
    (hN : Summable fun q : {q | b ∈ J q} => w q * Real.exp (a q)) :
    ‖(G.toClusterGas J).density b‖ ≤ ∑' q : {q | b ∈ J q}, w q * Real.exp (a q) := by
  refine ((G.toClusterGas J).norm_density_le (G.summable_rootNorm_toClusterGas hc hKP hN)).trans ?_
  simpa using G.tsum_rootNorm_mul_exp_toClusterGas_le (d := 0) hc (by simpa using hKP)
    (by simpa using hN)

omit [DecidableEq ι] in
/-- The sums `Σ_{𝒢 : b ∈ J_𝒢} w(𝒢) e^{a(𝒢)}` of the first bound of [WL] `eq:root-bound` over the
finitely many positions `b`, each polymer having one, give `Σ_𝒢 w(𝒢) e^{a(𝒢)} < ∞`, the hypothesis
of the cluster expansion (`HardCoreGas.exp_tsum_clusterWeight`). -/
theorem summable_of_summable_rooted [Finite ι] (hJ : ∀ q, (J q).Nonempty)
    (hw : ∀ q, 0 ≤ w q) (hN : ∀ b, Summable fun q : {q | b ∈ J q} => w q * Real.exp (a q)) :
    Summable fun q => w q * Real.exp (a q) :=
  Summable.of_finite_cover (fun q => mul_nonneg (hw q) (Real.exp_pos _).le)
    (s := fun b => {q | b ∈ J q}) (fun q => (hJ q).imp fun _ hb => hb) hN

/-- **The allocation for a hard-core gas** ([WL] `eq:allocation`): if every polymer has a position
in a finite set `ι`, then under the condition of Kotecký and Preiss, with the rooted sums
`Σ_{𝒢 : b ∈ J_𝒢} w(𝒢) e^{a(𝒢)}` convergent (the first bound of `eq:root-bound`), the densities
add up to the cluster sum, the logarithm of the partition function
(`HardCoreGas.exp_tsum_clusterWeight`): `Σ_b a(b) = Σ_Γ Φ(Γ)`. -/
theorem sum_density_toClusterGas [Fintype ι] (hJ : ∀ q, (J q).Nonempty)
    (hc : ∀ q, ‖G.activity q‖ ≤ w q) (hKP : G.KP w a)
    (hN : ∀ b, Summable fun q : {q | b ∈ J q} => w q * Real.exp (a q)) :
    ∑ b, (G.toClusterGas J).density b = ∑' Γ, G.clusterWeight Γ := by
  have hs := summable_of_summable_rooted hJ (fun q => (norm_nonneg _).trans (hc q)) hN
  refine (G.toClusterGas J).sum_density (G.summable_norm_clusterWeight hc hKP hs) fun Γ hΓ => ?_
  obtain ⟨q, hq⟩ := Multiset.exists_mem_of_ne_zero fun h : Γ = 0 => hΓ (by simp [h])
  obtain ⟨b, hb⟩ := hJ q
  exact ⟨b, G.mem_toClusterGas_positions.2 ⟨q, hq, hb⟩⟩

end Density

/-- **Periodicity of the density of a hard-core gas** ([WL] `lem:locality`(ii) and the
periodicity in `lem:coefficients`(i)): if a bijection `σ` of the polymers preserves the
incompatibility and the activities and translates the positions by `p`, the density is
`p`-periodic. -/
theorem density_toClusterGas_periodic [AddGroup ι] (J : Q → Finset ι) (σ : Q ≃ Q) (p : ι)
    (hinc : ∀ q q', G.Incompatible (σ q) (σ q') ↔ G.Incompatible q q')
    (hact : ∀ q, G.activity (σ q) = G.activity q)
    (hJ : ∀ q, J (σ q) = (J q).map (Equiv.addRight p).toEmbedding) :
    Function.Periodic (G.toClusterGas J).density p := by
  refine (G.toClusterGas J).density_periodic (Functor.mapEquiv Multiset σ) p (fun Γ => ?_)
    fun Γ => G.clusterWeight_map_equiv σ hinc hact Γ
  ext b
  simp only [Functor.mapEquiv_apply, Multiset.fmap_def, mem_toClusterGas_positions,
    Multiset.mem_map, mem_map_equiv, exists_exists_and_eq_and, hJ]

end HardCoreGas

end CoreLean.WilsonLoop
