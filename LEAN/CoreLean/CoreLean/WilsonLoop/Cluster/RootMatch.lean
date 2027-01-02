module

public import CoreLean.WilsonLoop.Cluster.ClusterGas

/-!
# Comparison of rooted densities over different index sets — cluster densities

In the proof of [WL] `thm:flat-part` the density `a_C(b; T)` of the gas of a loop on a torus is
compared with the density `a_{v,w}(b)` of the gas of a bent path in `ℤ⁴`. The positions of the two
gases are of different types (the traversals of a closed loop, and `ℤ`), only the small clusters at
the two roots correspond, and the weights of corresponding clusters are close but not equal
(`eq:torus-limit`). `ClusterGas.norm_density_sub_le` asks for equal sets of positions and equal
weights; here a partial bijection of the clusters at the two roots which preserves the *number* of
positions is enough, with a summable discrepancy of the weights.

## Main definitions

* `CoreLean.WilsonLoop.ClusterGas.RootMatch g g' b b' D D' R δ`: a bijection between some clusters
  of `g` at `b` and some clusters of `g'` at `b'`, with equal numbers of positions and weights which
  differ by at most `δ` in the sum; the other clusters of nonzero weight at the roots have costs at
  least `R`.
* `ClusterGas.RootMatch.symm`, `ClusterGas.RootMatch.ofWeightEq`, `ClusterGas.RootMatch.refl`: the
  inverse match, a match with equal weights, and the match of a gas with itself.
* `ClusterGas.AgreeOn.nonempty_rootMatch`: gases which agree on a set of positions match at every
  root, if the clusters with a position outside the set are costly.

## Main statements

* `ClusterGas.RootBounded.tsum_compl_rootNorm_le`: the tail of the clusters at `b` of nonzero
  weight under a root bound (the generic form of `eq:cluster-tail`).
* `ClusterGas.norm_density_sub_le_of_equiv` bounds the density difference by the error on
  paired clusters and the two tails.
* `ClusterGas.RootMatch.norm_density_sub_le`: `|a(b) - a'(b')| ≤ δ + e^{-R} (C + C')`, the generic
  form of `eq:density-comparison`.
* `ClusterGas.exists_tendsto_density_of_rootMatch` gives convergence along consecutive matches
  with summable errors and tails.

## References

* [WL] `Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`, `eq:cluster-tail`,
  `lem:locality`, `eq:torus-limit`, `eq:allocation`, `eq:density-comparison`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

namespace ClusterGas

section

variable {K K' ι ι' E : Type*} [NormedAddCommGroup E]

/-- **The tail of the clusters at `b` under a root bound** (the generic form of [WL]
`eq:cluster-tail`): if the clusters of nonzero weight at `b` outside a set `A` have `D(Γ) ≥ R`,
then their rooted norms add up to at most `e^{-R} C`. -/
theorem RootBounded.tsum_compl_rootNorm_le {g : ClusterGas K ι E} {D : K → ℝ} {C : ℝ}
    (h : g.RootBounded D C) {b : ι} {A : Set K} {R : ℝ}
    (hR : ∀ Γ ∉ A, b ∈ g.positions Γ → g.weight Γ ≠ 0 → R ≤ D Γ) :
    ∑' Γ : ↥Aᶜ, g.rootNorm b Γ ≤ Real.exp (-R) * C := by
  classical
  -- The cost of a cluster of weight zero is irrelevant: raise it to `R`.
  let D₀ : K → ℝ := fun Γ => if g.weight Γ = 0 then R else D Γ
  have hD₀ : (fun Γ => g.rootNorm b Γ * Real.exp (D₀ Γ)) =
      fun Γ => g.rootNorm b Γ * Real.exp (D Γ) := funext fun Γ => by
    by_cases hw : g.weight Γ = 0
    · have h0 : g.rootNorm b Γ = 0 :=
        le_antisymm ((g.rootNorm_le b Γ).trans (by simp [hw])) (g.rootNorm_nonneg b Γ)
      simp [h0]
    · simp [D₀, hw]
  have hsize : ∀ Γ ∉ A, b ∈ g.positions Γ → R ≤ D₀ Γ := fun Γ hΓ hb => by
    by_cases hw : g.weight Γ = 0
    · simp [D₀, hw]
    · simpa [D₀, hw] using hR Γ hΓ hb hw
  have htail := g.tsum_compl_rootNorm_le D₀ D₀ zero_le_one hsize (fun Γ => (one_mul _).le)
    (hD₀ ▸ h.summable b)
  rw [hD₀, one_mul] at htail
  exact htail.trans (mul_le_mul_of_nonneg_left (h.tsum_le b) (Real.exp_pos _).le)

/-- Split the comparison in [WL] `eq:density-comparison` into paired clusters and two tails.
On the paired clusters, `m` bounds the difference of the shares in `eq:allocation` in norm,
with sum at most `δ`. On each complement, a bound on the sum of rooted norms suffices.
The two roots may belong to different position types. -/
theorem norm_density_sub_le_of_equiv [NormedSpace ℝ E] [CompleteSpace E]
    {g : ClusterGas K ι E} {g' : ClusterGas K' ι' E} {b : ι} {b' : ι'}
    (hs : Summable (g.rootNorm b)) (hs' : Summable (g'.rootNorm b'))
    {A : Set K} {A' : Set K'} (e : A ≃ A') {m : A → ℝ} {z δ ε₁ ε₂ : ℝ}
    (hm : ∀ x : A, ‖g.densityTerm b x - g'.densityTerm b' (e x)‖ ≤ m x)
    (hsum : HasSum m z) (hz : z ≤ δ)
    (h₁ : ∑' x : ↥Aᶜ, g.rootNorm b x ≤ ε₁) (h₂ : ∑' y : ↥A'ᶜ, g'.rootNorm b' y ≤ ε₂) :
    ‖g.density b - g'.density b'‖ ≤ δ + (ε₁ + ε₂) := by
  have ht := g.summable_densityTerm hs
  have ht' := g'.summable_densityTerm hs'
  have hmatched : ‖∑' x : A, g.densityTerm b x - ∑' y : A', g'.densityTerm b' y‖ ≤ δ := by
    have hl : Summable fun x : A => g.densityTerm b x := ht.subtype _
    have hr : Summable fun x : A => g'.densityTerm b' (e x) :=
      e.summable_iff.2 (ht'.subtype (· ∈ A'))
    rw [← e.tsum_eq fun y : A' => g'.densityTerm b' y, ← hl.tsum_sub hr]
    exact (tsum_of_norm_bounded hsum hm).trans hz
  rw [density, density, ← ht.tsum_subtype_add_tsum_subtype_compl A,
    ← ht'.tsum_subtype_add_tsum_subtype_compl A', add_sub_add_comm]
  refine (norm_add_le _ _).trans (add_le_add hmatched ((norm_sub_le _ _).trans (add_le_add ?_ ?_)))
  · exact (g.norm_tsum_subtype_densityTerm_le hs _).trans h₁
  · exact (g'.norm_tsum_subtype_densityTerm_le hs' _).trans h₂

/-- **A match of the clusters at two roots** (the generic form of the correspondence of the small
clusters in the proof of [WL] `thm:flat-part`, from `lem:locality` and `eq:torus-limit`): some
clusters of `g` at `b` correspond to some clusters of `g'` at `b'`, with the same number of
positions, and the norms of the differences of the weights add up to at most `δ`. The clusters of
nonzero weight at the roots without a partner have cost `D` or `D'` at least `R`. The positions of
the two gases may be of different types. -/
structure RootMatch (g : ClusterGas K ι E) (g' : ClusterGas K' ι' E) (b : ι) (b' : ι')
    (D : K → ℝ) (D' : K' → ℝ) (R δ : ℝ) where
  /-- The clusters of `g` with a partner. -/
  left : Set K
  /-- The clusters of `g'` with a partner. -/
  right : Set K'
  /-- The correspondence. -/
  equiv : left ≃ right
  /-- The matched clusters of `g` are at `b`. -/
  mem_left : ∀ x ∈ left, b ∈ g.positions x
  /-- The matched clusters of `g'` are at `b'`. -/
  mem_right : ∀ y ∈ right, b' ∈ g'.positions y
  /-- Partners have the same number of positions. -/
  card_eq : ∀ x : left, (g.positions x).card = (g'.positions (equiv x)).card
  /-- The clusters of `g` at `b` without a partner are costly. -/
  cost_left : ∀ x ∉ left, b ∈ g.positions x → g.weight x ≠ 0 → R ≤ D x
  /-- The clusters of `g'` at `b'` without a partner are costly. -/
  cost_right : ∀ y ∉ right, b' ∈ g'.positions y → g'.weight y ≠ 0 → R ≤ D' y
  /-- The weights of partners differ by at most `δ` in the sum. -/
  error : ∃ z ≤ δ, HasSum (fun x : left ↦ ‖g.weight x - g'.weight (equiv x)‖) z

namespace RootMatch

variable {g : ClusterGas K ι E} {g' : ClusterGas K' ι' E} {b : ι} {b' : ι'}
  {D : K → ℝ} {D' : K' → ℝ} {R δ C C' : ℝ}

/-- The inverse of a match. -/
@[simps left right equiv]
def symm (h : g.RootMatch g' b b' D D' R δ) : g'.RootMatch g b' b D' D R δ where
  left := h.right
  right := h.left
  equiv := h.equiv.symm
  mem_left := h.mem_right
  mem_right := h.mem_left
  card_eq y := by simpa using (h.card_eq (h.equiv.symm y)).symm
  cost_left := h.cost_right
  cost_right := h.cost_left
  error := by
    obtain ⟨z, hz, hsum⟩ := h.error
    refine ⟨z, hz, h.equiv.hasSum_iff.1 ?_⟩
    simpa [Function.comp_def, norm_sub_rev] using hsum

/-- **A match with equal weights** (the case of one torus in [WL] `lem:locality`(i)): the error
is zero. -/
@[simps left right equiv]
def ofWeightEq {left : Set K} {right : Set K'} (e : left ≃ right)
    (mem_left : ∀ x ∈ left, b ∈ g.positions x) (mem_right : ∀ y ∈ right, b' ∈ g'.positions y)
    (card_eq : ∀ x : left, (g.positions x).card = (g'.positions (e x)).card)
    (weight_eq : ∀ x : left, g.weight x = g'.weight (e x))
    (cost_left : ∀ x ∉ left, b ∈ g.positions x → g.weight x ≠ 0 → R ≤ D x)
    (cost_right : ∀ y ∉ right, b' ∈ g'.positions y → g'.weight y ≠ 0 → R ≤ D' y) :
    g.RootMatch g' b b' D D' R 0 where
  left := left
  right := right
  equiv := e
  mem_left := mem_left
  mem_right := mem_right
  card_eq := card_eq
  cost_left := cost_left
  cost_right := cost_right
  error := ⟨0, le_rfl, by simp [weight_eq, hasSum_zero]⟩

/-- The match of a gas with itself on all clusters at `b`, for every `R`. -/
@[simps! left right equiv]
def refl (g : ClusterGas K ι E) (b : ι) (D D' : K → ℝ) (R : ℝ) :
    g.RootMatch g b b D D' R 0 :=
  ofWeightEq (Equiv.refl (g.clustersAt b)) (fun _ h => h) (fun _ h => h) (fun _ => rfl)
    (fun _ => rfl) (fun _ hx hb => absurd hb hx) (fun _ hx hb => absurd hb hx)

variable [NormedSpace ℝ E]

/-- The shares of two partners at the roots differ by at most the difference of their weights,
since they have the same number `≥ 1` of positions. -/
lemma norm_densityTerm_sub_le (h : g.RootMatch g' b b' D D' R δ) (x : h.left) :
    ‖g.densityTerm b x - g'.densityTerm b' (h.equiv x)‖ ≤
      ‖g.weight x - g'.weight (h.equiv x)‖ := by
  have hb := h.mem_left x x.2
  rw [g.densityTerm_of_mem hb, g'.densityTerm_of_mem (h.mem_right _ (h.equiv x).2),
    ← h.card_eq x, ← smul_sub, norm_smul, norm_inv, Real.norm_natCast]
  have h1 : (1 : ℝ) ≤ (g.positions x).card := by exact_mod_cast card_pos.2 ⟨b, hb⟩
  exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ h1)

/-- **Comparison of the densities at two matched roots** (the generic form of [WL]
`eq:density-comparison`): if the clusters at `b` and `b'` match up to clusters of cost at least `R`,
with an error `δ` of the weights, then under root bounds with nonnegative costs
`|a(b) - a'(b')| ≤ δ + e^{-R} (C + C')`. The match is assumed here (expected from `lem:locality`
and `eq:torus-limit`). -/
theorem norm_density_sub_le [CompleteSpace E] (h : g.RootMatch g' b b' D D' R δ) (hD : 0 ≤ D)
    (hD' : 0 ≤ D') (hg : g.RootBounded D C) (hg' : g'.RootBounded D' C') :
    ‖g.density b - g'.density b'‖ ≤ δ + Real.exp (-R) * (C + C') := by
  obtain ⟨z, hz, hsum⟩ := h.error
  rw [mul_add]
  exact norm_density_sub_le_of_equiv (hg.summable_rootNorm hD b) (hg'.summable_rootNorm hD' b')
    h.equiv h.norm_densityTerm_sub_le hsum hz (hg.tsum_compl_rootNorm_le h.cost_left)
    (hg'.tsum_compl_rootNorm_le h.cost_right)

end RootMatch

/-- **Gases which agree on a set of positions match at every root**: if the clusters of `g` and `g'`
within `A` correspond with the same positions and weights, and the clusters at `b` with a position
outside `A` cost at least `R`, then the two gases match at `b` with the error `0`. -/
theorem AgreeOn.nonempty_rootMatch {g : ClusterGas K ι E} {g' : ClusterGas K' ι E} {A : Set ι}
    (h : g.AgreeOn g' A) {D : K → ℝ} {D' : K' → ℝ} {R : ℝ} (b : ι)
    (hD : ∀ Γ, b ∈ g.positions Γ → ¬ (↑(g.positions Γ) ⊆ A) → R ≤ D Γ)
    (hD' : ∀ Γ, b ∈ g'.positions Γ → ¬ (↑(g'.positions Γ) ⊆ A) → R ≤ D' Γ) :
    Nonempty (g.RootMatch g' b b D D' R 0) := by
  obtain ⟨e, he⟩ := h
  have he' (y) : g.positions (e.symm y) = g'.positions y := by simpa using (he (e.symm y)).1.symm
  let e' : {Γ | b ∈ g.positions Γ ∧ ↑(g.positions Γ) ⊆ A} ≃
      {Γ | b ∈ g'.positions Γ ∧ ↑(g'.positions Γ) ⊆ A} :=
    { toFun Γ := ⟨e ⟨Γ, ⟨b, Γ.2.1⟩, Γ.2.2⟩, by rw [(he _).1]; exact Γ.2.1, (e _).2.2⟩
      invFun Γ := ⟨e.symm ⟨Γ, ⟨b, Γ.2.1⟩, Γ.2.2⟩, by rw [he']; exact Γ.2.1, (e.symm _).2.2⟩
      left_inv Γ := Subtype.ext <|
        congrArg (Subtype.val : g.clustersWithin A → K) (e.symm_apply_apply _)
      right_inv Γ := Subtype.ext <|
        congrArg (Subtype.val : g'.clustersWithin A → K') (e.apply_symm_apply _) }
  exact ⟨.ofWeightEq e' (fun _ hΓ => hΓ.1) (fun _ hΓ => hΓ.1)
    (fun Γ => congrArg card (he ⟨Γ, ⟨b, Γ.2.1⟩, Γ.2.2⟩).1.symm)
    (fun Γ => (he ⟨Γ, ⟨b, Γ.2.1⟩, Γ.2.2⟩).2.symm)
    (fun Γ hΓ hb _ => hD Γ hb fun hA => hΓ ⟨hb, hA⟩)
    (fun Γ hΓ hb _ => hD' Γ hb fun hA => hΓ ⟨hb, hA⟩)⟩

end

open Filter
open scoped Topology

/-- **The density at a root converges along consecutive matches** ([WL] `eq:allocation` along the
covers of `prop:torus-consistency`(ii)): let the gases `g n` have root bounds `C n` with nonnegative
costs, and let the clusters of `g n` at `b n` match those of `g (n + 1)` at `b (n + 1)` up to
clusters of cost at least `r n`, with an error `δ n` of the weights, all for large `n`. If
`δ n + e^{-r n} (C n + C (n + 1))`, the bound of `eq:density-comparison`, is summable, then the
densities at `b n` converge. The root bounds, matches and summability are assumed here
(expected from `eq:root-bound`, `prop:torus-consistency`(i) and the growth in `eq:torus-margin`). -/
theorem exists_tendsto_density_of_rootMatch
    {K ι : ℕ → Type*} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (g : ∀ n, ClusterGas (K n) (ι n) E) (b : ∀ n, ι n)
    {D : ∀ n, K n → ℝ} {C r δ : ℕ → ℝ}
    (hD : ∀ᶠ n in atTop, 0 ≤ D n)
    (hg : ∀ᶠ n in atTop, (g n).RootBounded (D n) (C n))
    (hm : ∀ᶠ n in atTop, Nonempty ((g n).RootMatch (g (n + 1)) (b n) (b (n + 1))
      (D n) (D (n + 1)) (r n) (δ n)))
    (hs : Summable fun n ↦ δ n + Real.exp (-r n) * (C n + C (n + 1))) :
    ∃ z, Tendsto (fun n ↦ (g n).density (b n)) atTop (𝓝 z) := by
  have hdist : ∀ᶠ n in atTop, ‖dist ((g n).density (b n)) ((g (n + 1)).density (b (n + 1)))‖ ≤
      δ n + Real.exp (-r n) * (C n + C (n + 1)) := by
    have hshift := tendsto_add_atTop_nat 1
    filter_upwards [hD, hshift.eventually hD, hg, hshift.eventually hg, hm]
      with n hDn hDn' hgn hgn' ⟨h⟩
    rw [Real.norm_of_nonneg dist_nonneg, dist_eq_norm]
    exact h.norm_density_sub_le hDn hDn' hgn hgn'
  exact cauchySeq_tendsto_of_complete <| cauchySeq_of_summable_dist <|
    hs.of_norm_bounded_eventually_nat hdist

end ClusterGas

end CoreLean.WilsonLoop
