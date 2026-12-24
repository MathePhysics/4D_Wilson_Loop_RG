module

public import CoreLean.WilsonLoop.Cluster.ClusterGas
public import CoreLean.WilsonLoop.ForMathlib.Topology.Algebra.InfiniteSum.Comparison

@[expose] public section

/-!
# Limits of cluster gases — weights along a sequence of tori

The weights `Φ^{∘,∞}(Γ)` of the line and bent-path gases of [WL] `sec:coefficients` are the limits
of the weights `Φ^∘(Γ; T_m)` of the same clusters on the tori `T_m` of the family `𝔗`
(`prop:torus-consistency`(ii)). This file treats such limits for arbitrary weights: a family
`Φ a` of weights on one set of clusters with fixed positions `J`, its limit weights
`ClusterGas.limWeight l Φ`, and the cluster gas `ClusterGas.mk J (limWeight l Φ)` they form.

Its main statement is the generic form of the proof of `prop:torus-consistency`(ii) from (i): if
consecutive weights are close in the rooted sums, `Σ_{Γ ∋ b} |Φ_m(Γ) - Φ_{m+1}(Γ)| ≤ ε_m` with
`Σ ε_m < ∞` (`ClusterGas.RootedCauchy`), then the weights converge, with
`Σ_{Γ ∋ b} |Φ_m(Γ) - Φ^∞(Γ)| ≤ Σ_{n ≥ m} ε_n` (`eq:torus-limit`), and the densities converge.

## Main definitions

* `ClusterGas.limWeight l Φ`: `Φ^∞(Γ) = lim_{a → l} Φ_a(Γ)`.
* `ClusterGas.RootedCauchy J Φ ε`: `Σ_{Γ : b ∈ J_Γ} |Φ_m(Γ) - Φ_{m+1}(Γ)| ≤ ε_m` for all `m`, `b`,
  with `Σ ε_m < ∞`: the comparison of the weights on the tori `T_m ⊂ T_{m+1}`, which for the line
  gases follows from `prop:torus-consistency`(i), `lem:locality`(i) and `eq:cluster-tail`.

## Main statements

* `ClusterGas.norm_density_mk_sub_le`: `|a_Φ(b) - a_Ψ(b)| ≤ Σ_{Γ ∋ b} |Φ(Γ) - Ψ(Γ)|`.
* `ClusterGas.summable_and_tsum_rootNorm_mul_le_of_tendsto`: bounds on the rooted sums pass to the
  limit (Fatou's lemma, as in the proofs of `lem:coefficients`(i) and `prop:torus-consistency`(ii)).
* `ClusterGas.RootedCauchy.tendsto`: the weights converge (`prop:torus-consistency`(ii));
  `ClusterGas.RootedCauchy.summable_and_tsum_rootNorm_sub_le`: with the bound of
  `eq:torus-limit`; `ClusterGas.RootedCauchy.tendsto_density`: the densities converge.
* `ClusterGas.density_limWeight_periodic`: the limit of periodic weights has a periodic density
  (the step from `lem:locality`(ii) to the periodicity of `lem:coefficients`(i)).
* `ClusterGas.summable_and_tsum_rootNorm_mul_le_of_comp`: the rooted sums of a gas whose weights are
  those of the clusters of another gas, injectively, are bounded by those of the other gas (the
  transfer of `lem:root-bound` from the reference gas of a torus to its clusters).

## References

* [WL] `Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`, `sec:coefficients`,
  `prop:torus-consistency`, `eq:torus-limit`, `lem:coefficients`, `lem:locality`,
  `lem:root-bound`.
-/

open Filter Topology

noncomputable section

namespace CoreLean.WilsonLoop

namespace ClusterGas

variable {K K' ι ι' E α : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### Two weights on the same clusters -/

section Weights

variable (J : K → Finset ι)

omit [NormedSpace ℝ E] in
/-- Rooted norms are monotone in the norms of the weights: if `|Φ| ≤ |Ψ₁| + |Ψ₂|`, the rooted
norms of `Φ` are at most the sums of those of `Ψ₁` and `Ψ₂`. -/
lemma rootNorm_mk_le_add {Φ Ψ₁ Ψ₂ : K → E} (h : ∀ Γ, ‖Φ Γ‖ ≤ ‖Ψ₁ Γ‖ + ‖Ψ₂ Γ‖) (b : ι) (Γ : K) :
    (mk J Φ).rootNorm b Γ ≤ (mk J Ψ₁).rootNorm b Γ + (mk J Ψ₂).rootNorm b Γ := by
  by_cases hb : b ∈ J Γ
  · simpa only [rootNorm_of_mem (mk J _) hb] using h Γ
  · simp [rootNorm_of_notMem (mk J _) hb]

omit [NormedSpace ℝ E] in
/-- Rooted norms depend only on the norms of the weights. -/
lemma rootNorm_mk_congr {Φ Ψ : K → E} (h : ∀ Γ, ‖Φ Γ‖ = ‖Ψ Γ‖) (b : ι) :
    (mk J Φ).rootNorm b = (mk J Ψ).rootNorm b := by
  funext Γ
  by_cases hb : b ∈ J Γ
  · simpa only [rootNorm_of_mem (mk J _) hb] using h Γ
  · simp [rootNorm_of_notMem (mk J _) hb]

variable (Φ Ψ : K → E)

omit [NormedSpace ℝ E] in
/-- If the rooted norms of `Ψ` and of `Φ - Ψ` are summable at `b`, so are those of `Φ`. -/
lemma summable_rootNorm_mk_of_sub {b : ι} (hΨ : Summable ((mk J Ψ).rootNorm b))
    (hΦΨ : Summable ((mk J (Φ - Ψ)).rootNorm b)) : Summable ((mk J Φ).rootNorm b) :=
  (hΨ.add hΦΨ).of_nonneg_of_le (rootNorm_nonneg _ b) <|
    rootNorm_mk_le_add J (fun Γ => by simpa using norm_add_le (Ψ Γ) (Φ Γ - Ψ Γ)) b

/-- The shares of the clusters at `b` are linear in the weights. -/
lemma densityTerm_mk_sub (b : ι) :
    (mk J (Φ - Ψ)).densityTerm b = (mk J Φ).densityTerm b - (mk J Ψ).densityTerm b := by
  funext Γ
  by_cases h : b ∈ J Γ
  · simp [densityTerm_of_mem (mk J _) h, smul_sub]
  · simp [densityTerm_of_notMem (mk J _) h]

/-- The density is linear in the weights: `a_{Φ - Ψ}(b) = a_Φ(b) - a_Ψ(b)`. -/
lemma density_mk_sub [CompleteSpace E] {b : ι} (hΦ : Summable ((mk J Φ).rootNorm b))
    (hΨ : Summable ((mk J Ψ).rootNorm b)) :
    (mk J (Φ - Ψ)).density b = (mk J Φ).density b - (mk J Ψ).density b := by
  rw [density, densityTerm_mk_sub]
  exact (summable_densityTerm _ hΦ).tsum_sub (summable_densityTerm _ hΨ)

/-- **Two weights with close rooted sums have close densities**:
`|a_Φ(b) - a_Ψ(b)| ≤ Σ_{Γ : b ∈ J_Γ} |Φ(Γ) - Ψ(Γ)|`. -/
theorem norm_density_mk_sub_le [CompleteSpace E] {b : ι} (hΦ : Summable ((mk J Φ).rootNorm b))
    (hΨ : Summable ((mk J Ψ).rootNorm b)) :
    ‖(mk J Φ).density b - (mk J Ψ).density b‖ ≤ ∑' Γ, (mk J (Φ - Ψ)).rootNorm b Γ := by
  rw [← density_mk_sub J Φ Ψ hΦ hΨ]
  exact norm_density_le _ ((hΦ.add hΨ).of_nonneg_of_le (rootNorm_nonneg _ b)
    (rootNorm_mk_le_add J (fun Γ => norm_sub_le (Φ Γ) (Ψ Γ)) b))

end Weights

/-! ### Limit weights -/

section Limit

variable (l : Filter α) (Φ : α → K → E)

/-- **The limit weights** `Φ^∞(Γ) = lim_{a → l} Φ_a(Γ)` ([WL] `prop:torus-consistency`(ii),
`sec:coefficients`): the weights `Φ^{∘,∞}` of the line and bent-path gases are of this form, with
`Φ_m(Γ) = Φ^∘(Γ; T_m)` along the tori `T_m` of `𝔗`. Where the limit does not exist the value is
`limUnder`'s junk value; the statements below give the convergence. -/
def limWeight (Γ : K) : E := limUnder l (Φ · Γ)

variable {l Φ}

omit [NormedSpace ℝ E] in
lemma limWeight_eq_of_tendsto [l.NeBot] {Γ : K} {x : E} (h : Tendsto (Φ · Γ) l (𝓝 x)) :
    limWeight l Φ Γ = x :=
  h.limUnder_eq

variable (J : K → Finset ι)

omit [NormedSpace ℝ E] in
/-- **Bounds on the rooted sums pass to the limit** (Fatou's lemma, as in [WL]
`lem:coefficients`(i) and the proof of `prop:torus-consistency`(ii)): if the weights of the
clusters at `b` converge, and eventually `Σ_{Γ ∋ b} |Φ_a(Γ)| e^{D(Γ)} ≤ C`, then
`Σ_{Γ ∋ b} |Φ^∞(Γ)| e^{D(Γ)} ≤ C`. -/
theorem summable_and_tsum_rootNorm_mul_le_of_tendsto [l.NeBot] {Ψ : K → E} {b : ι} (D : K → ℝ)
    (h : ∀ Γ, b ∈ J Γ → Tendsto (Φ · Γ) l (𝓝 (Ψ Γ))) {C : ℝ}
    (hC : ∀ᶠ a in l, Summable (fun Γ => (mk J (Φ a)).rootNorm b Γ * Real.exp (D Γ)) ∧
      ∑' Γ, (mk J (Φ a)).rootNorm b Γ * Real.exp (D Γ) ≤ C) :
    Summable (fun Γ => (mk J Ψ).rootNorm b Γ * Real.exp (D Γ)) ∧
      ∑' Γ, (mk J Ψ).rootNorm b Γ * Real.exp (D Γ) ≤ C := by
  refine summable_and_tsum_le_of_tendsto
    (fun a Γ => mul_nonneg (rootNorm_nonneg _ b Γ) (Real.exp_pos _).le) (fun Γ => ?_) hC
  by_cases hb : b ∈ J Γ
  · simp only [rootNorm_of_mem (mk J _) hb]
    exact ((h Γ hb).norm.mul_const _)
  · simp only [rootNorm_of_notMem (mk J _) hb, zero_mul]
    exact tendsto_const_nhds

/-- **The limit of periodic weights has a periodic density** (the step from [WL]
`lem:locality`(ii), applied on each torus, to the periodicity in `lem:coefficients`(i)): if the
translation by `p` of the positions lifts to a bijection `σ` of the clusters which preserves every
weight `Φ_a`, the density of the limit weights is `p`-periodic. -/
theorem density_limWeight_periodic [AddGroup ι] (σ : K ≃ K) (p : ι)
    (hs : ∀ Γ, J (σ Γ) = (J Γ).map (Equiv.addRight p).toEmbedding)
    (hw : ∀ a Γ, Φ a (σ Γ) = Φ a Γ) :
    Function.Periodic (mk J (limWeight l Φ)).density p :=
  density_periodic _ σ p hs fun Γ => by simp only [limWeight, hw]

end Limit

/-! ### Weights at summable rooted distances -/

/-- **Weights at summable rooted distances**: `Σ_{Γ : b ∈ J_Γ} |Φ_m(Γ) - Φ_{m+1}(Γ)| ≤ ε_m` for
every `m` and every position `b`, the series converging, with `Σ_m ε_m < ∞`.

This is the form in which [WL] compares the weights along the tori `T_m ⊂ T_{m+1}` of `𝔗`. For the
line and bent-path gases, whose weights on `T_m` are computed in the gas of a square `C_m` growing
with `m` (`CoreLean.WilsonLoop.TorusGasSequence`), it follows from three results of [WL] together:
`prop:torus-consistency`(i) (the same square on `T_m` and on `T_{m+1}`), `lem:locality`(i) (the
weight does not depend on the square, which moves `C_m` to `C_{m+1}` on `T_{m+1}`), and
`eq:cluster-tail` (the clusters which embed in `T_m` but do not fit in `C_m`, which are large).
In [WL], `ε_m` is of order `𝔞_{k+1} e^{-c ι_{T_m,k+1}}` and `ι_{T_m,k+1} ≥ L^m ι_{T,k+1}`. -/
structure RootedCauchy (J : K → Finset ι) (Φ : ℕ → K → E) (ε : ℕ → ℝ) : Prop where
  summable_eps : Summable ε
  summable_rootNorm (m : ℕ) (b : ι) : Summable ((ClusterGas.mk J (Φ m - Φ (m + 1))).rootNorm b)
  tsum_rootNorm_le (m : ℕ) (b : ι) : ∑' Γ, (ClusterGas.mk J (Φ m - Φ (m + 1))).rootNorm b Γ ≤ ε m

namespace RootedCauchy

variable {J : K → Finset ι} {Φ : ℕ → K → E} {ε : ℕ → ℝ}

section

omit [NormedSpace ℝ E]

lemma eps_nonneg [Nonempty ι] (h : RootedCauchy J Φ ε) (m : ℕ) : 0 ≤ ε m :=
  (tsum_nonneg fun Γ => rootNorm_nonneg _ (Classical.arbitrary ι) Γ).trans
    (h.tsum_rootNorm_le m _)

/-- A single cluster at `b`: `|Φ_m(Γ) - Φ_{m+1}(Γ)| ≤ ε_m`. -/
lemma norm_sub_succ_le (h : RootedCauchy J Φ ε) (m : ℕ) {b : ι} {Γ : K} (hb : b ∈ J Γ) :
    ‖Φ m Γ - Φ (m + 1) Γ‖ ≤ ε m := by
  have := (h.summable_rootNorm m b).le_tsum Γ fun _ _ => rootNorm_nonneg _ b _
  rw [rootNorm_of_mem (ClusterGas.mk J _) hb] at this
  exact this.trans (h.tsum_rootNorm_le m b)

/-- The weights of a cluster with a position form a Cauchy sequence. -/
theorem cauchySeq (h : RootedCauchy J Φ ε) {Γ : K} (hΓ : (J Γ).Nonempty) :
    CauchySeq (Φ · Γ) := by
  obtain ⟨b, hb⟩ := hΓ
  exact cauchySeq_of_dist_le_of_summable ε
    (fun m => (dist_eq_norm _ _).trans_le (h.norm_sub_succ_le m hb)) h.summable_eps

/-- **The weights converge** ([WL] `prop:torus-consistency`(ii)): the weight of every cluster
with a position converges to its limit weight. -/
theorem tendsto [CompleteSpace E] (h : RootedCauchy J Φ ε) {Γ : K} (hΓ : (J Γ).Nonempty) :
    Tendsto (Φ · Γ) atTop (𝓝 (limWeight atTop Φ Γ)) :=
  (h.cauchySeq hΓ).tendsto_limUnder

/-- Telescoping: `Σ_{Γ ∋ b} |Φ_m(Γ) - Φ_{m+k}(Γ)| ≤ Σ_{i < k} ε_{m+i}`. -/
lemma summable_and_tsum_rootNorm_sub_add_le (h : RootedCauchy J Φ ε) (m : ℕ) (b : ι) :
    ∀ k, Summable ((ClusterGas.mk J (Φ m - Φ (m + k))).rootNorm b) ∧
      ∑' Γ, (ClusterGas.mk J (Φ m - Φ (m + k))).rootNorm b Γ ≤ ∑ i ∈ Finset.range k, ε (m + i)
  | 0 => by simp [rootNorm]
  | k + 1 => by
    obtain ⟨hs, hle⟩ := summable_and_tsum_rootNorm_sub_add_le h m b k
    have hdom : ∀ Γ, (ClusterGas.mk J (Φ m - Φ (m + (k + 1)))).rootNorm b Γ ≤
        (ClusterGas.mk J (Φ m - Φ (m + k))).rootNorm b Γ +
          (ClusterGas.mk J (Φ (m + k) - Φ (m + k + 1))).rootNorm b Γ := fun Γ => by
      refine rootNorm_mk_le_add J (fun Γ => ?_) b Γ
      simpa [← add_assoc] using norm_add_le (Φ m Γ - Φ (m + k) Γ) (Φ (m + k) Γ - Φ (m + k + 1) Γ)
    have hs' := hs.add (h.summable_rootNorm (m + k) b)
    refine ⟨hs'.of_nonneg_of_le (rootNorm_nonneg _ b) hdom, ?_⟩
    rw [Finset.sum_range_succ]
    refine (Summable.tsum_le_tsum hdom (hs'.of_nonneg_of_le (rootNorm_nonneg _ b) hdom)
      hs').trans ?_
    rw [hs.tsum_add (h.summable_rootNorm (m + k) b)]
    exact add_le_add hle (h.tsum_rootNorm_le (m + k) b)

end

variable [CompleteSpace E]

omit [NormedSpace ℝ E] in
/-- **The rooted distance to the limit** ([WL] `eq:torus-limit`, the telescoping in the proof of
`prop:torus-consistency`(ii)): `Σ_{Γ : b ∈ J_Γ} |Φ_m(Γ) - Φ^∞(Γ)| ≤ Σ_{n ≥ m} ε_n`. -/
theorem summable_and_tsum_rootNorm_sub_le (h : RootedCauchy J Φ ε) (m : ℕ) (b : ι) :
    Summable ((ClusterGas.mk J (Φ m - limWeight atTop Φ)).rootNorm b) ∧
      ∑' Γ, (ClusterGas.mk J (Φ m - limWeight atTop Φ)).rootNorm b Γ ≤ ∑' n, ε (n + m) := by
  have : Nonempty ι := ⟨b⟩
  have hlim : ∀ Γ, b ∈ J Γ → Tendsto (fun n => (Φ m - Φ n) Γ) atTop
      (𝓝 ((Φ m - limWeight atTop Φ) Γ)) := fun Γ hb =>
    tendsto_const_nhds.sub (h.tendsto ⟨b, hb⟩)
  have := summable_and_tsum_rootNorm_mul_le_of_tendsto (l := atTop)
    (Φ := fun n => Φ m - Φ n) J 0 hlim (C := ∑' n, ε (n + m)) ?_
  · simpa only [Pi.zero_apply, Real.exp_zero, mul_one] using this
  rw [eventually_atTop]
  refine ⟨m, fun n hn => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨hs, hle⟩ := h.summable_and_tsum_rootNorm_sub_add_le m b k
  refine ⟨by simpa using hs, ?_⟩
  simp only [Pi.zero_apply, Real.exp_zero, mul_one]
  refine hle.trans ?_
  simpa [add_comm] using (summable_nat_add_iff m |>.2 h.summable_eps).sum_le_tsum
    (Finset.range k) fun n _ => h.eps_nonneg (n + m)

omit [NormedSpace ℝ E] in
/-- The rooted norms of the limit weights are summable at `b` if those of one `Φ_m` are, and
conversely. -/
theorem summable_rootNorm_limWeight_iff (h : RootedCauchy J Φ ε) (m : ℕ) {b : ι} :
    Summable ((ClusterGas.mk J (limWeight atTop Φ)).rootNorm b) ↔
      Summable ((ClusterGas.mk J (Φ m)).rootNorm b) := by
  have hs := (h.summable_and_tsum_rootNorm_sub_le m b).1
  refine ⟨fun hl => summable_rootNorm_mk_of_sub J _ _ hl hs, fun hm => ?_⟩
  exact summable_rootNorm_mk_of_sub J _ _ hm
    (by rwa [rootNorm_mk_congr J (Φ := limWeight atTop Φ - Φ m) (Ψ := Φ m - limWeight atTop Φ)
      (fun Γ => norm_sub_rev _ _) b])

/-- **The densities at `T_m` approach the limit density**: if the rooted norms of `Φ_m` are
summable at `b`, then `|a_m(b) - a^∞(b)| ≤ Σ_{n ≥ m} ε_n` (the term
`3 C̄_Z 𝔞_{k+1} P_k(C) e^{-c^Z ι}` of [WL] `eq:flat-remainder` comes from this bound). -/
theorem norm_density_sub_le (h : RootedCauchy J Φ ε) {m : ℕ} {b : ι}
    (hm : Summable ((ClusterGas.mk J (Φ m)).rootNorm b)) :
    ‖(ClusterGas.mk J (Φ m)).density b - (ClusterGas.mk J (limWeight atTop Φ)).density b‖ ≤
      ∑' n, ε (n + m) :=
  (norm_density_mk_sub_le J _ _ hm ((h.summable_rootNorm_limWeight_iff m).2 hm)).trans
    (h.summable_and_tsum_rootNorm_sub_le m b).2

/-- **The densities converge** to the density of the limit weights, if the rooted norms of the
limit weights are summable at `b` (equivalently, those of one `Φ_m`,
`ClusterGas.RootedCauchy.summable_rootNorm_limWeight_iff`). -/
theorem tendsto_density (h : RootedCauchy J Φ ε) {b : ι}
    (hb : Summable ((ClusterGas.mk J (limWeight atTop Φ)).rootNorm b)) :
    Tendsto (fun m => (ClusterGas.mk J (Φ m)).density b) atTop
      (𝓝 ((ClusterGas.mk J (limWeight atTop Φ)).density b)) := by
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _)
    (fun m => h.norm_density_sub_le ((h.summable_rootNorm_limWeight_iff m).1 hb)) ?_)
  exact tendsto_sum_nat_add ε

end RootedCauchy

/-! ### Clusters with the weights of another gas -/

omit [NormedSpace ℝ E] in
/-- **Rooted sums through an injective correspondence of clusters** (the transfer of [WL]
`lem:root-bound` from the clusters of the reference gas of a torus to the clusters which lift to
them): if every cluster `Γ` of `g` at `b` with a nonzero weight has the weight of a cluster `f Γ`
of `g'` at `τ b`, and `f` is injective on these clusters, then
`Σ_{Γ ∋ b} |Φ(Γ)| e^{D(f Γ)} ≤ Σ_{Γ' ∋ τ b} |Φ'(Γ')| e^{D(Γ')}`. -/
theorem summable_and_tsum_rootNorm_mul_le_of_comp (g : ClusterGas K ι E) (g' : ClusterGas K' ι' E)
    (f : K → K') (τ : ι → ι') {b : ι} (D : K' → ℝ)
    (hw : ∀ Γ, b ∈ g.positions Γ → g.weight Γ ≠ 0 → g.weight Γ = g'.weight (f Γ))
    (hpos : ∀ Γ, b ∈ g.positions Γ → g.weight Γ ≠ 0 → τ b ∈ g'.positions (f Γ))
    (hinj : ∀ Γ₁ Γ₂, b ∈ g.positions Γ₁ → g.weight Γ₁ ≠ 0 → b ∈ g.positions Γ₂ →
      g.weight Γ₂ ≠ 0 → f Γ₁ = f Γ₂ → Γ₁ = Γ₂)
    (hs : Summable fun Γ' => g'.rootNorm (τ b) Γ' * Real.exp (D Γ')) :
    Summable (fun Γ => g.rootNorm b Γ * Real.exp (D (f Γ))) ∧
      ∑' Γ, g.rootNorm b Γ * Real.exp (D (f Γ)) ≤
        ∑' Γ', g'.rootNorm (τ b) Γ' * Real.exp (D Γ') := by
  have hsupp : ∀ Γ, g.rootNorm b Γ * Real.exp (D (f Γ)) ≠ 0 →
      b ∈ g.positions Γ ∧ g.weight Γ ≠ 0 := fun Γ hΓ => by
    by_cases hb : b ∈ g.positions Γ
    · refine ⟨hb, fun h0 => hΓ ?_⟩
      rw [rootNorm_of_mem g hb, h0, norm_zero, zero_mul]
    · exact absurd (by rw [rootNorm_of_notMem g hb, zero_mul]) hΓ
  refine summable_and_tsum_le_of_le_comp f
    (fun Γ => mul_nonneg (rootNorm_nonneg _ b Γ) (Real.exp_pos _).le)
    (fun Γ' => mul_nonneg (rootNorm_nonneg _ _ Γ') (Real.exp_pos _).le) (fun Γ => ?_)
    (fun Γ₁ h₁ Γ₂ h₂ => hinj Γ₁ Γ₂ (hsupp Γ₁ h₁).1 (hsupp Γ₁ h₁).2 (hsupp Γ₂ h₂).1
      (hsupp Γ₂ h₂).2) hs
  by_cases hΓ : g.rootNorm b Γ * Real.exp (D (f Γ)) = 0
  · rw [hΓ]
    exact mul_nonneg (rootNorm_nonneg _ _ _) (Real.exp_pos _).le
  obtain ⟨hb, h0⟩ := hsupp Γ hΓ
  rw [rootNorm_of_mem g hb, rootNorm_of_mem g' (hpos Γ hb h0), hw Γ hb h0]

end ClusterGas

end CoreLean.WilsonLoop
