module

public import CoreLean.WilsonLoop.Cluster.Ursell
public import CoreLean.WilsonLoop.ForMathlib.Topology.Algebra.InfiniteSum.Multiset
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Analysis.Normed.Group.Tannery

/-!
# The cluster expansion of a hard-core gas

Under the condition of Kotecký and Preiss, the logarithm of the partition function of a hard-core
gas is the absolutely convergent sum of the weights of its clusters, `log S° = Σ_Γ Φ(Γ)`, and the
clusters which meet a set `N` of polymers have
`Σ_Γ |Φ(Γ)| e^{d(Γ)} ≤ Σ_{𝒢 ∈ N} h̄(𝒢) e^{a(𝒢) + d(𝒢)}`
([WL] `sec:reference-gas`, `lem:root-bound`; [FV, Theorem 5.4]; Core `thm:polymer-logarithm`,
`eq:cluster-sum`).

The set of polymers is arbitrary (in [WL], the groups on a torus, a countably infinite set). The
proof reduces to finitely many polymers, where the expansion is upstream's
(`CoreLean.TreeGraph.polymer_log`, `CoreLean.TreeGraph.cluster_bound`, for sequences of polymers):

* **Finitely many polymers.** Upstream's sums over sequences of `n` polymers are regrouped by the
  multiset of their entries (`HardCoreGas.sum_sym_clusterWeight`).
* **Exhaustion.** The weights of the sub-gas of a finite set `Λ` of polymers are those of the
  clusters of polymers of `Λ` (`HardCoreGas.clusterWeight_comap`), and the condition of Kotecký and
  Preiss passes to it (`HardCoreGas.KP.comap`). The rooted bounds hold uniformly in `Λ`, hence for
  the whole gas (`Multiset.summable_of_tsum_map_val_le`). For the logarithm, `Σ_{Γ ⊆ Λ} Φ(Γ)` tends
  to `Σ_Γ Φ(Γ)` by dominated convergence, and `Ξ_Λ` tends to `S°`
  (`HardCoreGas.tendsto_xi_partitionFunction`).

## Main statements

* `HardCoreGas.summable_norm_clusterWeight_mul_exp`,
  `HardCoreGas.tsum_norm_clusterWeight_mul_exp_le`: the rooted bound of [FV, (5.29)] and Core
  `eq:cluster-sum`, behind [WL] `lem:root-bound` and `eq:cluster-tail`.
* `HardCoreGas.tsum_norm_clusterWeight_mul_exp_le_of_le`,
  `HardCoreGas.tsum_incompatible_norm_clusterWeight_mul_exp_le`: the clusters incompatible with a
  polymer `Z₀`, bounded by `a(Z₀)` (Core `eq:cluster-sum`, [WL] `def:dressed-loop`).
* `HardCoreGas.summable_norm_clusterWeight`: the weights are absolutely summable.
* `HardCoreGas.exp_tsum_clusterWeight`: `exp Σ_Γ Φ(Γ) = S°`;
  `HardCoreGas.partitionFunction_ne_zero`.
* `HardCoreGas.hasSum_clusterWeight_of_continuousOn`: the continuous logarithm `L` of
  `t ↦ S°(tc)` on `[0, 1]` with `L(0) = 0` has `L(1) = Σ_Γ Φ(Γ)`.
* `HardCoreGas.EX_eq_tsum_clusterWeight`: for finitely many polymers and absolutely summable
  weights (e.g. under the condition of Kotecký and Preiss), upstream's terms
  `CoreLean.TreeGraph.EX` of the logarithm grouped by the union `X` of the polymers are the sums
  of the weights of the clusters with union `X` (Core `eq:polymer-logarithm`).

## Hypotheses

The activities are bounded by weights, `|c| ≤ w` (`|c| ≤ h̄` for the rooted bound), and `w`, `a`
satisfy the condition of Kotecký and Preiss `HardCoreGas.KP`. The statements about `S°` also take
`Σ_𝒢 w(𝒢) e^{a(𝒢)} < ∞`, without which `S°` need not converge (for finitely many polymers it is
automatic). In [WL] it follows from the rooted sums of the first bound of `eq:root-bound`, over
the finitely many traversals of a torus, each group having one
(`HardCoreGas.summable_of_summable_rooted`). The rooted bound over a set `N` takes the
convergence of its right-hand side.

## References

* [WL] `Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`, `sec:reference-gas`,
  `lem:root-bound`.
* [FV] S. Friedli, Y. Velenik, *Statistical Mechanics of Lattice Systems*, Chapter 5.
* Core, `lem:cluster-bounds`, `eq:kotecky-preiss`, `eq:cluster-sum`, `thm:polymer-logarithm`.
-/

@[expose] public section

open Finset Filter Topology

noncomputable section

namespace CoreLean.WilsonLoop

namespace HardCoreGas

variable {Q : Type*} (G : HardCoreGas Q)

/-! ### Finitely many polymers: regrouping upstream's expansion by multisets -/

section Fintype

variable [Fintype Q] [DecidableEq Q]

/-- The labellings of the multisets of `n` polymers are the sequences of length `n`, each once. -/
lemma sum_sym_sum_labellings {M : Type*} [AddCommMonoid M] (n : ℕ) (F : (Fin n → Q) → M) :
    ∑ Γ : Sym Q n, ∑ Z ∈ labellings n (Γ : Multiset Q), F Z = ∑ Z, F Z := by
  rw [← Finset.sum_fiberwise univ
    (fun Z : Fin n → Q => Sym.mk (n := n) (univ.val.map Z) (by simp)) F]
  refine Fintype.sum_congr _ _ fun Γ => Finset.sum_congr ?_ fun _ _ => rfl
  ext Z
  simp only [mem_labellings, mem_filter, mem_univ, true_and, ← Sym.coe_inj, Sym.coe_mk]

omit [Fintype Q] [DecidableEq Q] in
private lemma sym_ne_zero {n : ℕ} (hn : n ≠ 0) (Γ : Sym Q n) : (Γ : Multiset Q) ≠ 0 := fun h =>
  hn (by simpa [h] using (Sym.card_coe (s := Γ)).symm)

/-- **Regrouping by multisets, on a set of multisets**: the weights of the multisets of `n ≥ 1`
polymers which lie in a set `S` add up to `(1/n!) Σ_Z ρ^T(Z) Π_i c(Z_i)`, the sum over the
sequences `Z ∈ Q^n` whose multiset of entries lies in `S`. -/
lemma sum_sym_indicator_clusterWeight {n : ℕ} (hn : n ≠ 0) (S : Set (Multiset Q)) :
    ∑ Γ : Sym Q n, S.indicator G.clusterWeight Γ = ((n.factorial : ℂ))⁻¹ *
      ∑ Z : Fin n → Q, {Z : Fin n → Q | univ.val.map Z ∈ S}.indicator
        (fun Z => (TreeGraph.ursS G.Incompatible Z : ℂ) * ∏ i, G.activity (Z i)) Z := by
  rw [← sum_sym_sum_labellings, Finset.mul_sum]
  refine Fintype.sum_congr _ _ fun Γ => ?_
  rw [Finset.mul_sum]
  by_cases hΓ : (Γ : Multiset Q) ∈ S
  · rw [Set.indicator_of_mem hΓ, G.clusterWeight_eq_sum Sym.card_coe (sym_ne_zero hn Γ),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun Z hZ => ?_
    rw [Set.indicator_of_mem (by rwa [Set.mem_ofPred_eq, mem_labellings.1 hZ])]
  · rw [Set.indicator_of_notMem hΓ]
    refine (Finset.sum_eq_zero fun Z hZ => ?_).symm
    rw [Set.indicator_of_notMem (by rwa [Set.mem_ofPred_eq, mem_labellings.1 hZ]), mul_zero]

/-- **Regrouping by multisets**: the weights of the multisets of `n ≥ 1` polymers add up to the
term `C_n/n! = (1/n!) Σ_{Z ∈ Q^n} ρ^T(Z) Π_i c(Z_i)` of upstream's cluster expansion. -/
lemma sum_sym_clusterWeight {n : ℕ} (hn : n ≠ 0) :
    ∑ Γ : Sym Q n, G.clusterWeight Γ =
      TreeGraph.Ck (inc := G.Incompatible) G.activity n / n.factorial := by
  have h := G.sum_sym_indicator_clusterWeight hn Set.univ
  simp only [Set.indicator_univ, Set.mem_univ, Set.ofPred_true] at h
  rw [h, div_eq_inv_mul]
  rfl

/-- The weights `|Φ(Γ)| e^{d(Γ)}`, `d(Γ) = Σ_{𝒢 ∈ Γ} d(𝒢)`, of the multisets of `k + 1` polymers
which meet `N` add up to at most upstream's term of `eq:cluster-sum` for the weights `h̄e^d`. -/
lemma sum_sym_norm_mul_exp_le (hbar d : Q → ℝ) (hc : ∀ q, ‖G.activity q‖ ≤ hbar q)
    (N : Finset Q) (k : ℕ) :
    ∑ Γ : Sym Q (k + 1), {Γ : Multiset Q | ∃ q ∈ Γ, q ∈ N}.indicator
        (fun Γ => ‖G.clusterWeight Γ‖ * Real.exp (Γ.map d).sum) (Γ : Multiset Q) ≤
      TreeGraph.clusterTerm G.Incompatible (fun q => hbar q * Real.exp (d q)) N k := by
  have hh : ∀ q, 0 ≤ hbar q := fun q => (norm_nonneg _).trans (hc q)
  rw [TreeGraph.clusterTerm, ← sum_sym_sum_labellings, Finset.mul_sum]
  refine sum_le_sum fun Γ _ => ?_
  by_cases hN : ∃ q ∈ (Γ : Multiset Q), q ∈ N
  swap
  · rw [Set.indicator_of_notMem hN]
    refine mul_nonneg (by positivity) (sum_nonneg fun Z _ => ?_)
    split_ifs
    · exact mul_nonneg (abs_nonneg _) (prod_nonneg fun i _ => mul_nonneg (hh _) (Real.exp_pos _).le)
    · exact le_rfl
  rw [Set.indicator_of_mem hN, G.clusterWeight_eq_sum Sym.card_coe (sym_ne_zero k.succ_ne_zero Γ),
    norm_mul, norm_inv, Complex.norm_natCast, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (Real.exp_pos _).le).trans ?_
  rw [Finset.sum_mul]
  refine sum_le_sum fun Z hZ => ?_
  obtain ⟨q, hq, hqN⟩ := hN
  obtain ⟨i, rfl⟩ := exists_eq_of_mem_labellings hZ hq
  simp only [show ∃ i, Z i ∈ N from ⟨i, hqN⟩, ↓reduceIte]
  rw [Real.exp_multiset_sum, Multiset.map_map,
    prod_map_eq_prod_of_mem_labellings _ hZ, norm_mul, Complex.norm_intCast, norm_prod,
    mul_assoc, ← prod_mul_distrib]
  refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun i _ =>
    mul_nonneg (norm_nonneg _) (Real.exp_pos _).le) fun i _ => ?_) (abs_nonneg _)
  exact mul_le_mul_of_nonneg_right (hc _) (Real.exp_pos _).le

end Fintype

/-- The rooted bound for finitely many polymers, from upstream's `CoreLean.TreeGraph.cluster_bound`.
-/
private lemma rooted_fintype [Finite Q] (hbar d a : Q → ℝ) (hc : ∀ q, ‖G.activity q‖ ≤ hbar q)
    (hKP : G.KP (fun q => hbar q * Real.exp (d q)) a) (N : Finset Q) :
    Summable ({Γ : Multiset Q | ∃ q ∈ Γ, q ∈ N}.indicator
        fun Γ => ‖G.clusterWeight Γ‖ * Real.exp (Γ.map d).sum) ∧
      ∑' Γ, {Γ : Multiset Q | ∃ q ∈ Γ, q ∈ N}.indicator
        (fun Γ => ‖G.clusterWeight Γ‖ * Real.exp (Γ.map d).sum) Γ ≤
        ∑ q ∈ N, hbar q * Real.exp (a q + d q) := by
  classical
  have := Fintype.ofFinite Q
  have hh : ∀ q, 0 ≤ hbar q := fun q => (norm_nonneg _).trans (hc q)
  have hKP' : ∀ q, ∑ q' ∈ univ.filter (G.Incompatible · q),
      hbar q' * Real.exp (a q' + d q') ≤ a q := fun q => by
    simpa only [mul_assoc, ← Real.exp_add, add_comm (d _)] using
      hKP.sum_le (fun q => mul_nonneg (hh q) (Real.exp_pos _).le) q
        (S := univ.filter (G.Incompatible · q)) fun _ hq' => (mem_filter.1 hq').2
  obtain ⟨hs, hle, -⟩ := TreeGraph.cluster_bound G.incompatible_refl G.incompatible_symm hbar d a
    hh hKP' N _ le_rfl
  have hf : ∀ Γ, 0 ≤ {Γ : Multiset Q | ∃ q ∈ Γ, q ∈ N}.indicator
      (fun Γ => ‖G.clusterWeight Γ‖ * Real.exp (Γ.map d).sum) Γ :=
    fun Γ => Set.indicator_nonneg (fun _ _ => by positivity) Γ
  have h0 : {Γ : Multiset Q | ∃ q ∈ Γ, q ∈ N}.indicator
      (fun Γ => ‖G.clusterWeight Γ‖ * Real.exp (Γ.map d).sum) 0 = 0 :=
    Set.indicator_of_notMem (by simp) _
  exact ⟨Multiset.summable_of_sum_sym_succ_le hf hs (G.sum_sym_norm_mul_exp_le hbar d hc N),
    (Multiset.tsum_le_of_sum_sym_succ_le hf h0 hs (G.sum_sym_norm_mul_exp_le hbar d hc N)).trans
      hle⟩

/-! ### The rooted bound -/

section Rooted

variable {hbar d a : Q → ℝ}

/-- The rooted bound on the clusters of polymers of a finite set `Λ`, uniformly in `Λ`. -/
private lemma rooted_restrict (hc : ∀ q, ‖G.activity q‖ ≤ hbar q)
    (hKP : G.KP (fun q => hbar q * Real.exp (d q)) a) {N : Set Q}
    (hN : Summable fun q : N => hbar q * Real.exp (a q + d q)) (Λ : Finset Q) :
    Summable (fun Γ : Multiset Λ => {Γ : Multiset Q | ∃ q ∈ Γ, q ∈ N}.indicator
        (fun Γ => ‖G.clusterWeight Γ‖ * Real.exp (Γ.map d).sum) (Γ.map (↑))) ∧
      ∑' Γ : Multiset Λ, {Γ : Multiset Q | ∃ q ∈ Γ, q ∈ N}.indicator
        (fun Γ => ‖G.clusterWeight Γ‖ * Real.exp (Γ.map d).sum) (Γ.map (↑)) ≤
        ∑' q : N, hbar q * Real.exp (a q + d q) := by
  classical
  have hh : ∀ q, 0 ≤ hbar q := fun q => (norm_nonneg _).trans (hc q)
  set N' : Finset Λ := univ.filter fun q => (q : Q) ∈ N
  have heq : ∀ Γ : Multiset Λ, {Γ : Multiset Q | ∃ q ∈ Γ, q ∈ N}.indicator
      (fun Γ => ‖G.clusterWeight Γ‖ * Real.exp (Γ.map d).sum) (Γ.map (↑)) =
      {Γ : Multiset Λ | ∃ q ∈ Γ, q ∈ N'}.indicator (fun Γ =>
        ‖(G.comap (↑)).clusterWeight Γ‖ * Real.exp (Γ.map fun q : Λ => d q).sum) Γ := fun Γ => by
    have hm : (∃ q ∈ Γ.map (↑), q ∈ N) ↔ ∃ q ∈ Γ, q ∈ N' := by simp [N']
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, hm,
      G.clusterWeight_comap Subtype.val_injective, Multiset.map_map, Function.comp_def]
  obtain ⟨hs, hle⟩ := (G.comap ((↑) : Λ → Q)).rooted_fintype (fun q => hbar q) (fun q => d q)
    (fun q => a q) (fun q => hc q)
    (hKP.comap (fun q => mul_nonneg (hh q) (Real.exp_pos _).le) (f := Subtype.val)
      Subtype.val_injective) N'
  simp only [heq]
  refine ⟨hs, hle.trans ?_⟩
  refine (sum_map N' (Function.Embedding.subtype _)
    fun q => hbar q * Real.exp (a q + d q)).symm.trans_le ?_
  refine hN.sum_le_tsum_subtype _ (fun q hq => ?_) fun q _ =>
    mul_nonneg (hh q) (Real.exp_pos _).le
  obtain ⟨q', hq', rfl⟩ := mem_map.1 hq
  exact (mem_filter.1 hq').2

/-- **The clusters which meet a set of polymers** ([FV, Theorem 5.4, (5.29)]; Core
`eq:cluster-sum`; the bound behind [WL] `lem:root-bound`): let `|c| ≤ h̄`, and let `h̄e^d` and `a`
satisfy the condition of Kotecký and Preiss `Σ_{𝒢' ≁ 𝒢} h̄(𝒢') e^{a(𝒢') + d(𝒢')} ≤ a(𝒢)`. Then for
every set `N` of polymers with `Σ_{𝒢 ∈ N} h̄(𝒢) e^{a(𝒢) + d(𝒢)} < ∞` (in [WL], the polymers which
are incompatible with an external polymer, e.g. the groups whose arcs contain a traversal) the
series `Σ_{Γ meets N} |Φ(Γ)| e^{d(Γ)}`, `d(Γ) = Σ_{𝒢 ∈ Γ} d(𝒢)`, converges. -/
theorem summable_norm_clusterWeight_mul_exp (hc : ∀ q, ‖G.activity q‖ ≤ hbar q)
    (hKP : G.KP (fun q => hbar q * Real.exp (d q)) a) {N : Set Q}
    (hN : Summable fun q : N => hbar q * Real.exp (a q + d q)) :
    Summable ({Γ : Multiset Q | ∃ q ∈ Γ, q ∈ N}.indicator
      fun Γ => ‖G.clusterWeight Γ‖ * Real.exp (Γ.map d).sum) :=
  Multiset.summable_of_tsum_map_val_le (fun _ => Set.indicator_nonneg (fun _ _ => by positivity) _)
    (fun Λ => (G.rooted_restrict hc hKP hN Λ).1) fun Λ => (G.rooted_restrict hc hKP hN Λ).2

/-- **The clusters which meet a set of polymers**, the bound ([FV, (5.29)]; Core
`eq:cluster-sum`; [WL] `lem:root-bound`): under the hypotheses of
`HardCoreGas.summable_norm_clusterWeight_mul_exp`,
`Σ_{Γ meets N} |Φ(Γ)| e^{d(Γ)} ≤ Σ_{𝒢 ∈ N} h̄(𝒢) e^{a(𝒢) + d(𝒢)}`. -/
theorem tsum_norm_clusterWeight_mul_exp_le (hc : ∀ q, ‖G.activity q‖ ≤ hbar q)
    (hKP : G.KP (fun q => hbar q * Real.exp (d q)) a) {N : Set Q}
    (hN : Summable fun q : N => hbar q * Real.exp (a q + d q)) :
    ∑' Γ, {Γ : Multiset Q | ∃ q ∈ Γ, q ∈ N}.indicator
        (fun Γ => ‖G.clusterWeight Γ‖ * Real.exp (Γ.map d).sum) Γ ≤
      ∑' q : N, hbar q * Real.exp (a q + d q) :=
  Multiset.tsum_le_of_tsum_map_val_le (fun _ => Set.indicator_nonneg (fun _ _ => by positivity) _)
    (fun Λ => (G.rooted_restrict hc hKP hN Λ).1) fun Λ => (G.rooted_restrict hc hKP hN Λ).2

/-- **The clusters incompatible with an external polymer** (Core `eq:cluster-sum`, in the form
`≤ a(Z₀)` which [WL] uses in `def:dressed-loop`): if `N` is the set of the polymers incompatible
with an external polymer `Z₀`, and `Σ_{𝒢 ∈ N} h̄(𝒢) e^{a(𝒢) + d(𝒢)} ≤ a₀` (the condition of
Kotecký and Preiss at `Z₀`, with `a₀ = a(Z₀)`), then `Σ_{Γ meets N} |Φ(Γ)| e^{d(Γ)} ≤ a₀`. -/
theorem tsum_norm_clusterWeight_mul_exp_le_of_le (hc : ∀ q, ‖G.activity q‖ ≤ hbar q)
    (hKP : G.KP (fun q => hbar q * Real.exp (d q)) a) {N : Set Q}
    (hN : Summable fun q : N => hbar q * Real.exp (a q + d q)) {a₀ : ℝ}
    (h₀ : ∑' q : N, hbar q * Real.exp (a q + d q) ≤ a₀) :
    ∑' Γ, {Γ : Multiset Q | ∃ q ∈ Γ, q ∈ N}.indicator
        (fun Γ => ‖G.clusterWeight Γ‖ * Real.exp (Γ.map d).sum) Γ ≤ a₀ :=
  (G.tsum_norm_clusterWeight_mul_exp_le hc hKP hN).trans h₀

/-- **The clusters incompatible with a polymer** (Core `eq:cluster-sum`): for a polymer `Z₀` of the
gas, the condition of Kotecký and Preiss at `Z₀` gives
`Σ_{Γ ≁ Z₀} |Φ(Γ)| e^{d(Γ)} ≤ a(Z₀)`, the sum over the clusters with a polymer incompatible with
`Z₀`. -/
theorem tsum_incompatible_norm_clusterWeight_mul_exp_le (hc : ∀ q, ‖G.activity q‖ ≤ hbar q)
    (hKP : G.KP (fun q => hbar q * Real.exp (d q)) a) (Z₀ : Q) :
    ∑' Γ, {Γ : Multiset Q | ∃ q ∈ Γ, q ∈ {q | G.Incompatible q Z₀}}.indicator
        (fun Γ => ‖G.clusterWeight Γ‖ * Real.exp (Γ.map d).sum) Γ ≤ a Z₀ := by
  have he : ∀ q, hbar q * Real.exp (d q) * Real.exp (a q) = hbar q * Real.exp (a q + d q) :=
    fun q => by rw [mul_assoc, ← Real.exp_add, add_comm (d q)]
  obtain ⟨hs, hle⟩ := hKP Z₀
  simp only [he] at hs hle
  exact G.tsum_norm_clusterWeight_mul_exp_le_of_le (N := {q | G.Incompatible q Z₀}) hc hKP hs hle

end Rooted

/-! ### The logarithm of the partition function -/

section Expansion

variable {w a : Q → ℝ}

/-- **Absolute convergence of the cluster sum**: if `|c| ≤ w`, `w` and `a` satisfy the condition of
Kotecký and Preiss and `Σ_𝒢 w(𝒢) e^{a(𝒢)} < ∞`, the weights `Φ(Γ)` are absolutely summable over the
multisets (equivalently, by `HardCoreGas.clusterWeight_eq_zero_of_not_isCluster`, over the
clusters). -/
theorem summable_norm_clusterWeight (hc : ∀ q, ‖G.activity q‖ ≤ w q) (hKP : G.KP w a)
    (hs : Summable fun q => w q * Real.exp (a q)) : Summable fun Γ => ‖G.clusterWeight Γ‖ := by
  have hKP' : G.KP (fun q => w q * Real.exp ((0 : Q → ℝ) q)) a := by simpa using hKP
  have hN : Summable fun q : (Set.univ : Set Q) => w q * Real.exp (a q + (0 : Q → ℝ) q) := by
    exact (hs.comp_injective Subtype.val_injective).congr fun q => by simp
  refine (G.summable_norm_clusterWeight_mul_exp hc hKP' hN).congr fun Γ => ?_
  rcases eq_or_ne Γ 0 with rfl | hΓ
  · simp
  obtain ⟨q, hq⟩ := Multiset.exists_mem_of_ne_zero hΓ
  rw [Set.indicator_of_mem (show Γ ∈ {Γ : Multiset Q | ∃ q ∈ Γ, q ∈ Set.univ} from
    ⟨q, hq, Set.mem_univ q⟩)]
  simp

/-- The cluster expansion for finitely many polymers, from upstream's
`CoreLean.TreeGraph.polymer_log`. -/
private lemma exp_tsum_clusterWeight_fintype [Finite Q] (hc : ∀ q, ‖G.activity q‖ ≤ w q)
    (hKP : G.KP w a) : Complex.exp (∑' Γ, G.clusterWeight Γ) = G.partitionFunction := by
  classical
  have := Fintype.ofFinite Q
  have hw : ∀ q, 0 ≤ w q := fun q => (norm_nonneg _).trans (hc q)
  obtain ⟨-, L, -, -, hLe, -, hL⟩ := TreeGraph.polymer_log G.incompatible_refl
    G.incompatible_symm w a hw hKP.clusterKP G.activity hc
  have hsum := (G.summable_norm_clusterWeight hc hKP (.of_finite)).of_norm
  have hg : HasSum (fun n => ∑ Γ : Sym Q n, G.clusterWeight Γ) (L 1) := by
    refine (hasSum_nat_add_iff' 1).1 ?_
    have h0 : ∑ Γ : Sym Q 0, G.clusterWeight Γ = 0 :=
      sum_eq_zero fun Γ _ => by rw [Sym.eq_nil_of_card_zero Γ, Sym.coe_nil, clusterWeight_zero]
    simp only [range_one, sum_singleton, h0, sub_zero]
    convert hL using 2 with k
    rw [G.sum_sym_clusterWeight k.succ_ne_zero, TreeGraph.logTerm]
  rw [Multiset.tsum_eq_tsum_sum_sym hsum, hg.tsum_eq, hLe 1 ⟨zero_le_one, le_rfl⟩,
    partitionFunction_eq_xi]
  simp

/-- **The logarithm of the partition function is the cluster sum** ([WL] `sec:reference-gas`;
[FV, Theorem 5.4]; Core `thm:polymer-logarithm`): if `|c| ≤ w`, `w` and `a` satisfy the condition
of Kotecký and Preiss and `Σ_𝒢 w(𝒢) e^{a(𝒢)} < ∞`, then `exp Σ_Γ Φ(Γ) = S°`. -/
theorem exp_tsum_clusterWeight (hc : ∀ q, ‖G.activity q‖ ≤ w q) (hKP : G.KP w a)
    (hs : Summable fun q => w q * Real.exp (a q)) :
    Complex.exp (∑' Γ, G.clusterWeight Γ) = G.partitionFunction := by
  classical
  have hw : ∀ q, 0 ≤ w q := fun q => (norm_nonneg _).trans (hc q)
  have hsc : Summable fun q => ‖G.activity q‖ :=
    hs.of_nonneg_of_le (fun _ => norm_nonneg _) fun q =>
      (hc q).trans (le_mul_of_one_le_right (hw q) (Real.one_le_exp (hKP.nonneg hw q)))
  have hΦ := G.summable_norm_clusterWeight hc hKP hs
  -- the clusters of polymers of `Λ` are those of the sub-gas of `Λ`
  have hΛ : ∀ Λ : Finset Q, Complex.exp (∑' Γ, {Γ : Multiset Q | ∀ q ∈ Γ, q ∈ Λ}.indicator
      G.clusterWeight Γ) = Cluster.Xi G.Incompatible Λ G.activity := fun Λ => by
    rw [← G.partitionFunction_comap_subtype,
      ← (G.comap ((↑) : Λ → Q)).exp_tsum_clusterWeight_fintype (w := fun q => w q)
        (a := fun q => a q) (fun q => hc q)
      (hKP.comap hw (f := Subtype.val) Subtype.val_injective),
      ← (Multiset.map_injective Subtype.val_injective).tsum_eq]
    · refine congrArg _ (tsum_congr fun Γ => ?_)
      have hΓ : ∀ q ∈ Γ.map Subtype.val, q ∈ Λ := fun q hq => by
        obtain ⟨q, -, rfl⟩ := Multiset.mem_map.1 hq
        exact q.2
      rw [Set.indicator_of_mem hΓ, G.clusterWeight_comap Subtype.val_injective]
    · intro Γ hΓ
      have hΓ : ∀ q ∈ Γ, q ∈ Λ := by
        by_contra h
        exact hΓ (Set.indicator_of_notMem h _)
      lift Γ to Multiset Λ using hΓ
      exact ⟨Γ, rfl⟩
  have hlim : Tendsto (fun Λ : Finset Q => ∑' Γ, {Γ : Multiset Q | ∀ q ∈ Γ, q ∈ Λ}.indicator
      G.clusterWeight Γ) atTop (𝓝 (∑' Γ, G.clusterWeight Γ)) := by
    refine tendsto_tsum_of_dominated_convergence hΦ (fun Γ => ?_)
      (Eventually.of_forall fun Λ Γ => norm_indicator_le_norm_self _ _)
    refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨Γ.toFinset, fun Λ hΛ => ?_⟩)
    exact (Set.indicator_of_mem (fun q hq => hΛ (Multiset.mem_toFinset.2 hq)) _).symm
  exact tendsto_nhds_unique (((Complex.continuous_exp.tendsto _).comp hlim).congr hΛ)
    (G.tendsto_xi_partitionFunction hsc)

/-- **The partition function does not vanish** ([WL] `sec:reference-gas`): under the hypotheses of
`HardCoreGas.exp_tsum_clusterWeight`, `S° ≠ 0`. -/
theorem partitionFunction_ne_zero (hc : ∀ q, ‖G.activity q‖ ≤ w q) (hKP : G.KP w a)
    (hs : Summable fun q => w q * Real.exp (a q)) : G.partitionFunction ≠ 0 :=
  G.exp_tsum_clusterWeight hc hKP hs ▸ Complex.exp_ne_zero _

/-- **The cluster sum is the continuous logarithm** ([WL] `sec:reference-gas`; [FV, Theorem 5.4];
Core `thm:polymer-logarithm`): under the hypotheses of `HardCoreGas.exp_tsum_clusterWeight`, every
continuous logarithm `L` of `t ↦ S°(tc)` on `[0, 1]` with `L(0) = 0` has `L(1) = Σ_Γ Φ(Γ)`, the
series converging absolutely. -/
theorem hasSum_clusterWeight_of_continuousOn (hc : ∀ q, ‖G.activity q‖ ≤ w q) (hKP : G.KP w a)
    (hs : Summable fun q => w q * Real.exp (a q)) {L : ℝ → ℂ}
    (hLc : ContinuousOn L (Set.Icc 0 1)) (hL0 : L 0 = 0)
    (hLe : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      Complex.exp (L t) = (G.withActivity fun q => t * G.activity q).partitionFunction) :
    HasSum G.clusterWeight (L 1) := by
  have hΦ := G.summable_norm_clusterWeight hc hKP hs
  set M : ℝ → ℂ := fun t => ∑' Γ, (t : ℂ) ^ Γ.card * G.clusterWeight Γ with hM
  have hMc : ContinuousOn M (Set.Icc 0 1) := by
    refine continuousOn_tsum (fun Γ => by fun_prop) hΦ fun Γ t ht => ?_
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ ht.1 ht.2)
  have hM0 : M 0 = 0 := by
    refine (tsum_congr fun Γ => ?_).trans tsum_zero
    rcases eq_or_ne Γ 0 with rfl | hΓ
    · simp
    · simp [hΓ]
  have hMe : ∀ t ∈ Set.Icc (0 : ℝ) 1, Complex.exp (L t) = Complex.exp (M t) := fun t ht => by
    have hct : ∀ q, ‖(t : ℂ) * G.activity q‖ ≤ w q := fun q => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans (hc q)
    rw [hLe t ht, ← (G.withActivity _).exp_tsum_clusterWeight hct hKP hs, hM]
    exact congrArg _ (tsum_congr fun Γ => G.clusterWeight_withActivity_mul t Γ)
  rw [TreeGraph.clog_unique hLc hMc (hL0.trans hM0.symm) hMe, hM]
  simpa using hΦ.of_norm.hasSum

end Expansion

/-! ### Grouping the cluster sum by the union of the polymers -/

section Union

variable [Fintype Q] {C : Type*} [DecidableEq C]

/-- **The terms `𝖤(X)` of the logarithm are the cluster sums at fixed union** (Core
`eq:polymer-logarithm`, [WL] `sec:reference-gas`): for finitely many polymers, each a finite set
`u(𝒢)` of points of `C` (the cubes of a polymer), and absolutely summable weights, upstream's
`𝖤(X) = Σ_{m ≥ 1} (1/m!) Σ_{⋃ u(Z_i) = X} ρ^T(Z) Π_i c(Z_i)` (`CoreLean.TreeGraph.EX`) is
`Σ_{Γ : ⋃_{𝒢 ∈ Γ} u(𝒢) = X} Φ(Γ)`, the sum of the weights of the clusters `Γ` with union `X`. -/
theorem EX_eq_tsum_clusterWeight (u : Q → Finset C) (X : Finset C)
    (hΦ : Summable fun Γ => ‖G.clusterWeight Γ‖) :
    TreeGraph.EX G.Incompatible u G.activity X =
      ∑' Γ, {Γ : Multiset Q | (Γ.map u).sup = X}.indicator G.clusterWeight Γ := by
  classical
  set S := {Γ : Multiset Q | (Γ.map u).sup = X}
  have hS : Summable (S.indicator G.clusterWeight) :=
    hΦ.of_norm.indicator S
  have h0 : ∑ Γ : Sym Q 0, S.indicator G.clusterWeight Γ = 0 :=
    sum_eq_zero fun Γ _ => by
      rw [Sym.eq_nil_of_card_zero Γ, Sym.coe_nil, Set.indicator_apply_eq_zero]
      exact fun _ => clusterWeight_zero G
  rw [Multiset.tsum_eq_tsum_sum_sym hS, ← (Nat.succ_injective).tsum_eq fun n hn => ?_]
  · refine tsum_congr fun k => ?_
    rw [G.sum_sym_indicator_clusterWeight k.succ_ne_zero, TreeGraph.unionTerm]
    refine congrArg _ (Fintype.sum_congr _ _ fun Z => ?_)
    have hZ : TreeGraph.unionOf u Z = ((univ.val.map Z).map u).sup := by
      rw [TreeGraph.unionOf, Finset.sup_def, Multiset.map_map]
      rfl
    split_ifs with h
    · rw [Set.indicator_of_mem]
      exact (hZ ▸ h : ((univ.val.map Z).map u).sup = X)
    · rw [Set.indicator_of_notMem]
      exact (hZ ▸ h : ¬((univ.val.map Z).map u).sup = X)
  · obtain _ | n := n
    · exact absurd h0 hn
    · exact ⟨n, rfl⟩

end Union

end HardCoreGas

end CoreLean.WilsonLoop
