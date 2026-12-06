import CoreLean.ClusterGrid
import CoreLean.WilsonLoop.Cluster.HardCoreGas
import CoreLean.WilsonLoop.ForMathlib.Logic.Relation

/-!
# Clusters of a hard-core gas and their Ursell weights

The logarithm of the partition function of a hard-core gas is a sum over clusters: finite
multisets `Γ` of polymers with connected incompatibility graph, with the weights
`Φ(Γ) = φ^U(Γ) Π_{𝒢 ∈ Γ} c_𝒢` ([WL] `sec:reference-gas`, [FV, Chapter 5]). This file defines the
clusters, the Ursell function of a multiset and the weights, and proves that the weights vanish
off the clusters and depend only on the incompatibility graph and the activities. The expansion
itself is in `CoreLean.WilsonLoop.Cluster.Expansion`.

Upstream's abstract cluster expansion (`CoreLean.TreeGraph`, `ClusterLogXi.lean`,
`ClusterSum.lean`) works with sequences `(Z_1, …, Z_m)` of polymers, the truncated function
`ρ^T(Z) = CoreLean.TreeGraph.ursS` and the factors `1/m!`; the Ursell function of a multiset is
`1/m!` times the sum of `ρ^T` over its labellings.

## Main definitions

* `HardCoreGas.labellings n Γ`: the sequences `Z : Fin n → Q` whose multiset of entries is `Γ`.
* `HardCoreGas.ursell Γ`: the Ursell function `φ^U(Γ) = (1/n!) Σ_Z ρ^T(Z)` of a nonempty multiset.
* `HardCoreGas.clusterWeight Γ`: `Φ(Γ) = φ^U(Γ) Π_{𝒢 ∈ Γ} c_𝒢`.
* `HardCoreGas.IsCluster Γ`: `Γ` is a nonempty multiset with connected incompatibility graph.

## Main statements

* `HardCoreGas.isCluster_iff_conn`: `Γ` is a cluster iff upstream's incompatibility graph
  `CoreLean.TreeGraph.incG` of any labelling of `Γ` is connected.
* `HardCoreGas.ursell_eq_zero_of_not_isCluster`: `φ^U` vanishes off the clusters, so that sums over
  all multisets are the sums over the clusters of [WL]; from upstream's
  `CoreLean.PolymerGrid.conn_of_ursS_ne`.
* `HardCoreGas.clusterWeight_map`, `HardCoreGas.isCluster_map_iff`: the weight of a multiset, and
  whether it is a cluster, depend only on its incompatibility graph and its activities (the
  generic content of `lem:locality`).
* `HardCoreGas.ursell_singleton`, `HardCoreGas.clusterWeight_singleton`: `φ^U(𝒢) = 1`,
  `Φ(𝒢) = c_𝒢`.

## Implementation notes

* **Multisets and sequences.** Since `ρ^T` does not depend on the order (upstream's
  `CoreLean.TreeGraph.ursS_equiv`), `φ^U(Γ)` equals `ρ^T(Γ)/Π_𝒢 (mult_Γ 𝒢)!`, the usual Ursell
  function of a multiset; the definition by labellings needs no count of the labellings in the
  regrouping of upstream's sums (`HardCoreGas.sum_sym_clusterWeight`).
* **The empty multiset.** `φ^U` is defined for nonempty multisets; we put `φ^U(0) = 0`, so that
  `Σ_Γ Φ(Γ)` over all multisets is the logarithm (the empty cluster does not occur in [WL]).

## References

* [WL] `Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`, `sec:reference-gas`,
  `lem:locality`, `lem:reference-gas-term`.
* [FV] S. Friedli, Y. Velenik, *Statistical Mechanics of Lattice Systems*, Chapter 5.
-/

open Finset

noncomputable section

/-! ### The truncated function of a sequence depends only on its incompatibility graph -/

namespace CoreLean.TreeGraph

variable {P Q ι : Type*}

/-- `ρ^T` of a composite sequence `f ∘ Z` is `ρ^T` of `Z` for the pulled-back relation. -/
theorem ursS_comp [Fintype ι] [DecidableEq ι] (inc : Q → Q → Prop) (f : P → Q) (Z : ι → P) :
    ursS inc (f ∘ Z) = ursS (fun a b => inc (f a) (f b)) Z :=
  rfl

/-- The incompatibility graph of a composite sequence `f ∘ Z` is that of `Z` for the pulled-back
relation. -/
theorem incG_comp (inc : Q → Q → Prop) (f : P → Q) {m : ℕ} (Z : Fin m → P) :
    incG inc (f ∘ Z) = incG (fun a b => inc (f a) (f b)) Z :=
  rfl

/-- `ρ^T` of a sequence depends only on the relation between its entries. -/
theorem ursS_congr [Fintype ι] [DecidableEq ι] {inc inc' : Q → Q → Prop} (Z : ι → Q)
    (h : ∀ i j, inc (Z i) (Z j) ↔ inc' (Z i) (Z j)) : ursS inc Z = ursS inc' Z := by
  unfold ursS
  refine sum_congr rfl fun g _ => prod_congr rfl fun e _ => ?_
  simp only [fp]
  congr 1
  exact propext (exists_congr fun i => exists_congr fun j => and_congr_right fun _ => h i j)

/-- The incompatibility graph of a sequence depends only on the relation between its entries. -/
theorem incG_congr {inc inc' : Q → Q → Prop} {m : ℕ} (Z : Fin m → Q)
    (h : ∀ i j, inc (Z i) (Z j) ↔ inc' (Z i) (Z j)) : incG inc Z = incG inc' Z := by
  classical
  exact filter_congr fun _ _ =>
    exists_congr fun i => exists_congr fun j => and_congr_right fun _ => h i j

/-- `ρ^T` of a sequence with at most one entry is `1`: the only graph is the empty one. -/
theorem ursS_of_subsingleton [Fintype ι] [DecidableEq ι] [Subsingleton ι] (inc : Q → Q → Prop)
    (Z : ι → Q) : ursS inc Z = 1 := by
  have hp : pairsIn (univ : Finset ι) = ∅ := by
    ext e
    induction e using Sym2.ind with
    | h a b => simp [pairsIn, Subsingleton.elim a b]
  have hc : Conn (univ : Finset ι) id ∅ := fun x _ y _ =>
    Subsingleton.elim x y ▸ Relation.ReflTransGen.refl
  simp [ursS, hp, filter_singleton, hc]

/-- **`ρ^T` vanishes off the connected incompatibility graphs**: upstream's
`CoreLean.PolymerGrid.conn_of_ursS_ne` for an arbitrary type of polymers. -/
theorem conn_incG_of_ursS_ne_zero {inc : Q → Q → Prop} {m : ℕ} (hm : 1 ≤ m) (Z : Fin m → Q)
    (h : ursS inc Z ≠ 0) : Conn (univ : Finset (Fin m)) id (incG inc Z) :=
  PolymerGrid.conn_of_ursS_ne (inc := fun i j => inc (Z i) (Z j)) hm id h

end CoreLean.TreeGraph

namespace CoreLean.WilsonLoop

namespace HardCoreGas

variable {Q Q' : Type*} (G : HardCoreGas Q)

/-! ### Labellings -/

open scoped Classical in
/-- The labellings of a multiset `Γ` by `{0, …, n - 1}`: the sequences `Z : Fin n → Q` whose
multiset of entries is `Γ` (there are none unless `n` is the cardinality of `Γ`). -/
def labellings (n : ℕ) (Γ : Multiset Q) : Finset (Fin n → Q) :=
  (Fintype.piFinset fun _ => Γ.toFinset).filter fun Z => univ.val.map Z = Γ

lemma mem_labellings {n : ℕ} {Γ : Multiset Q} {Z : Fin n → Q} :
    Z ∈ labellings n Γ ↔ univ.val.map Z = Γ := by
  classical
  simp only [labellings, mem_filter, Fintype.mem_piFinset, Multiset.mem_toFinset,
    and_iff_right_iff_imp]
  rintro rfl i
  exact Multiset.mem_map_of_mem _ (mem_univ_val i)

lemma mem_of_mem_labellings {n : ℕ} {Γ : Multiset Q} {Z : Fin n → Q}
    (hZ : Z ∈ labellings n Γ) (i : Fin n) : Z i ∈ Γ := by
  rw [← mem_labellings.1 hZ]
  exact Multiset.mem_map_of_mem _ (mem_univ_val i)

lemma exists_eq_of_mem_labellings {n : ℕ} {Γ : Multiset Q} {Z : Fin n → Q}
    (hZ : Z ∈ labellings n Γ) {q : Q} (hq : q ∈ Γ) : ∃ i, Z i = q := by
  rw [← mem_labellings.1 hZ] at hq
  obtain ⟨i, -, hi⟩ := Multiset.mem_map.1 hq
  exact ⟨i, hi⟩

/-- Every multiset has a labelling by `{0, …, |Γ| - 1}`. -/
lemma exists_mem_labellings (Γ : Multiset Q) : ∃ Z, Z ∈ labellings Γ.card Γ := by
  induction Γ using Quotient.inductionOn with
  | h l =>
    refine ⟨fun i => l.get (Fin.cast (Multiset.coe_card l) i), mem_labellings.2 ?_⟩
    rw [Fin.univ_val_map]
    exact congrArg _ ((List.ofFn_congr (Multiset.coe_card l) _).trans (List.ofFn_get l))

/-- The product of a function over a multiset is its product along any labelling. -/
lemma prod_map_eq_prod_of_mem_labellings {M : Type*} [CommMonoid M] (f : Q → M) {n : ℕ}
    {Γ : Multiset Q} {Z : Fin n → Q} (hZ : Z ∈ labellings n Γ) :
    (Γ.map f).prod = ∏ i, f (Z i) := by
  rw [← mem_labellings.1 hZ, Multiset.map_map]
  rfl

/-! ### The Ursell function and the weights -/

/-- **The Ursell function of a multiset** ([WL] `sec:reference-gas`, [FV, (5.27)]): for a
nonempty multiset `Γ` of `n` polymers, `φ^U(Γ) = (1/n!) Σ_Z ρ^T(Z)`, the sum over the labellings
`Z` of `Γ` of upstream's truncated function `ρ^T(Z) = Σ_g Π_{{i,j} ∈ g} (ζ(Z_i, Z_j) - 1)` over
the connected graphs `g` on `{0, …, n - 1}` (`CoreLean.TreeGraph.ursS`). By convention
`φ^U(0) = 0`. -/
def ursell (Γ : Multiset Q) : ℚ :=
  open scoped Classical in
  if Γ = 0 then 0
  else ((Γ.card.factorial : ℚ))⁻¹ *
    ∑ Z ∈ labellings Γ.card Γ, (TreeGraph.ursS G.Incompatible Z : ℚ)

/-- **The weight of a cluster** ([WL] `sec:reference-gas`): `Φ(Γ) = φ^U(Γ) Π_{𝒢 ∈ Γ} c_𝒢`. -/
def clusterWeight (Γ : Multiset Q) : ℂ :=
  (G.ursell Γ : ℂ) * (Γ.map G.activity).prod

@[simp] lemma ursell_zero : G.ursell 0 = 0 := by simp [ursell]

@[simp] lemma clusterWeight_zero : G.clusterWeight 0 = 0 := by simp [clusterWeight]

lemma ursell_eq_sum {Γ : Multiset Q} {n : ℕ} (hn : Γ.card = n) (hΓ : Γ ≠ 0) :
    G.ursell Γ = ((n.factorial : ℚ))⁻¹ *
      ∑ Z ∈ labellings n Γ, (TreeGraph.ursS G.Incompatible Z : ℚ) := by
  subst hn
  simp [ursell, hΓ]

/-- The weight of a nonempty multiset of `n` polymers as a sum over its labellings:
`Φ(Γ) = (1/n!) Σ_Z ρ^T(Z) Π_i c(Z_i)`, the form of upstream's cluster expansion. -/
lemma clusterWeight_eq_sum {Γ : Multiset Q} {n : ℕ} (hn : Γ.card = n) (hΓ : Γ ≠ 0) :
    G.clusterWeight Γ = ((n.factorial : ℂ))⁻¹ *
      ∑ Z ∈ labellings n Γ, (TreeGraph.ursS G.Incompatible Z : ℂ) * ∏ i, G.activity (Z i) := by
  rw [clusterWeight, G.ursell_eq_sum hn hΓ]
  push_cast
  rw [mul_assoc, Finset.sum_mul]
  congr 1
  exact Finset.sum_congr rfl fun Z hZ => by rw [prod_map_eq_prod_of_mem_labellings _ hZ]

/-- `φ^U(𝒢) = 1` for a single polymer. -/
@[simp] theorem ursell_singleton (q : Q) : G.ursell {q} = 1 := by
  have hl : labellings 1 {q} = {fun _ => q} := by
    ext Z
    simp only [mem_labellings, mem_singleton, Fin.univ_val_map, List.ofFn_succ, List.ofFn_zero,
      Multiset.coe_singleton, Multiset.singleton_inj]
    exact ⟨fun h => funext fun i => Subsingleton.elim i 0 ▸ h, fun h => h ▸ rfl⟩
  rw [G.ursell_eq_sum (Multiset.card_singleton q) (Multiset.singleton_ne_zero q), hl,
    sum_singleton, TreeGraph.ursS_of_subsingleton]
  simp

/-- `Φ(𝒢) = c_𝒢` for a single polymer. -/
@[simp] theorem clusterWeight_singleton (q : Q) : G.clusterWeight {q} = G.activity q := by
  simp [clusterWeight]

/-- The Ursell function depends only on the incompatibility. -/
@[simp] lemma ursell_withActivity (c : Q → ℂ) : (G.withActivity c).ursell = G.ursell := rfl

lemma clusterWeight_withActivity (c : Q → ℂ) (Γ : Multiset Q) :
    (G.withActivity c).clusterWeight Γ = (G.ursell Γ : ℂ) * (Γ.map c).prod :=
  rfl

/-- **Scaling the activities**: the weights of the gas with the activities `t c` are
`Φ_{tc}(Γ) = t^{|Γ|} Φ(Γ)`. -/
theorem clusterWeight_withActivity_mul (t : ℂ) (Γ : Multiset Q) :
    (G.withActivity fun q => t * G.activity q).clusterWeight Γ =
      t ^ Γ.card * G.clusterWeight Γ := by
  rw [clusterWeight_withActivity, Multiset.prod_map_mul, Multiset.map_const',
    Multiset.prod_replicate, clusterWeight]
  ring

/-! ### Clusters -/

/-- **A cluster** ([WL] `sec:reference-gas`): a nonempty finite multiset of polymers whose
incompatibility graph is connected, i.e. which cannot be split into two nonempty parts with every
polymer of one compatible with every polymer of the other. -/
def IsCluster (Γ : Multiset Q) : Prop :=
  Γ ≠ 0 ∧ ∀ Γ₁ Γ₂ : Multiset Q, Γ₁ + Γ₂ = Γ → Γ₁ ≠ 0 → Γ₂ ≠ 0 →
    ∃ q ∈ Γ₁, ∃ q' ∈ Γ₂, G.Incompatible q q'

variable {G} in
theorem IsCluster.ne_zero {Γ : Multiset Q} (h : G.IsCluster Γ) : Γ ≠ 0 := h.1

/-- A single polymer is a cluster. -/
theorem isCluster_singleton (q : Q) : G.IsCluster {q} := by
  refine ⟨Multiset.singleton_ne_zero q, fun Γ₁ Γ₂ h h₁ h₂ => absurd (congrArg Multiset.card h) ?_⟩
  rw [Multiset.card_add, Multiset.card_singleton]
  have := Multiset.card_pos.2 h₁
  have := Multiset.card_pos.2 h₂
  omega

/-- **Clusters and connected graphs**: a nonempty multiset is a cluster iff the incompatibility
graph of any of its labellings (upstream's `CoreLean.TreeGraph.incG`) is connected. -/
theorem isCluster_iff_conn {Γ : Multiset Q} (hΓ : Γ ≠ 0) {n : ℕ} {Z : Fin n → Q}
    (hZ : Z ∈ labellings n Γ) :
    G.IsCluster Γ ↔ TreeGraph.Conn univ id (TreeGraph.incG G.Incompatible Z) := by
  classical
  constructor
  · rintro ⟨-, h⟩ x - y -
    set R := Relation.ReflTransGen (TreeGraph.Adj id (TreeGraph.incG G.Incompatible Z)) x
    by_contra hy
    have hsum : ((univ.filter R).val.map Z) + ((univ.filter fun k => ¬R k).val.map Z) = Γ := by
      rw [← Multiset.map_add, filter_val, filter_val, Multiset.filter_add_not, mem_labellings.1 hZ]
    obtain ⟨_, hq, _, hq', hinc⟩ := h _ _ hsum
      (fun h0 => ne_empty_of_mem (mem_filter.2 ⟨mem_univ x, .refl⟩)
        (val_eq_zero.1 (Multiset.map_eq_zero.1 h0)))
      (fun h0 => ne_empty_of_mem (mem_filter.2 ⟨mem_univ y, hy⟩)
        (val_eq_zero.1 (Multiset.map_eq_zero.1 h0)))
    obtain ⟨k, hk, rfl⟩ := Multiset.mem_map.1 hq
    obtain ⟨l, hl, rfl⟩ := Multiset.mem_map.1 hq'
    have hk : R k := (mem_filter.1 (mem_def.2 hk)).2
    have hl : ¬R l := (mem_filter.1 (mem_def.2 hl)).2
    have hkl : k ≠ l := fun e => hl (e ▸ hk)
    refine hl (hk.tail ⟨s(k, l), ?_, rfl⟩)
    simp only [TreeGraph.incG, TreeGraph.offdiag, mem_filter, mem_univ, Sym2.mk_isDiag_iff,
      true_and]
    exact ⟨hkl, k, l, rfl, hinc⟩
  · refine fun hc => ⟨hΓ, fun Γ₁ Γ₂ hsum h₁ h₂ => ?_⟩
    obtain ⟨q₁, hq₁⟩ := Multiset.exists_mem_of_ne_zero h₁
    obtain ⟨q₂, hq₂⟩ := Multiset.exists_mem_of_ne_zero h₂
    by_cases h₂₁ : q₂ ∈ Γ₁
    · exact ⟨q₂, h₂₁, q₂, hq₂, G.incompatible_refl q₂⟩
    obtain ⟨i, rfl⟩ := exists_eq_of_mem_labellings hZ (hsum ▸ Multiset.mem_add.2 (.inl hq₁))
    obtain ⟨j, rfl⟩ := exists_eq_of_mem_labellings hZ (hsum ▸ Multiset.mem_add.2 (.inr hq₂))
    obtain ⟨k, l, hkl, hk, hl⟩ := (PolymerGrid.chain_of_conn G.incompatible_symm Z hc i
      j).exists_boundary (p := fun k => Z k ∈ Γ₁) hq₁ h₂₁
    have hl₂ : Z l ∈ Γ₂ := by
      have := mem_of_mem_labellings hZ l
      rw [← hsum, Multiset.mem_add] at this
      exact this.resolve_left hl
    exact ⟨Z k, hk, Z l, hl₂, hkl⟩

/-- **The Ursell function vanishes off the clusters**: for a multiset which is not a cluster,
`φ^U(Γ) = 0` (from upstream's `CoreLean.PolymerGrid.conn_of_ursS_ne`). Hence sums of `Φ` over all
multisets are the sums over the clusters of [WL]. -/
theorem ursell_eq_zero_of_not_isCluster {Γ : Multiset Q} (h : ¬G.IsCluster Γ) :
    G.ursell Γ = 0 := by
  rcases eq_or_ne Γ 0 with rfl | hΓ
  · exact G.ursell_zero
  rw [G.ursell_eq_sum rfl hΓ]
  refine mul_eq_zero_of_right _ (sum_eq_zero fun Z hZ => ?_)
  by_contra hne
  exact h ((G.isCluster_iff_conn hΓ hZ).2 (TreeGraph.conn_incG_of_ursS_ne_zero
    (Multiset.card_pos.2 hΓ) Z (Int.cast_ne_zero.1 hne)))

theorem clusterWeight_eq_zero_of_not_isCluster {Γ : Multiset Q} (h : ¬G.IsCluster Γ) :
    G.clusterWeight Γ = 0 := by
  rw [clusterWeight, G.ursell_eq_zero_of_not_isCluster h, Rat.cast_zero, zero_mul]

/-! ### Relabelling: the weight depends only on the incompatibility graph and the activities -/

/-- **The Ursell function under relabelling** (the generic content of [WL] `lem:locality`(i)):
if `f` is injective on the polymers of `Γ` and carries their incompatibility relation to that of
`G'`, then `φ^U_{G'}(f(Γ)) = φ^U_G(Γ)`. -/
theorem ursell_map (G' : HardCoreGas Q') (f : Q → Q') {Γ : Multiset Q}
    (hf : Set.InjOn f {q | q ∈ Γ})
    (hinc : ∀ q ∈ Γ, ∀ q' ∈ Γ, G'.Incompatible (f q) (f q') ↔ G.Incompatible q q') :
    G'.ursell (Γ.map f) = G.ursell Γ := by
  rcases eq_or_ne Γ 0 with rfl | hΓ
  · simp
  have hΓ' : Γ.map f ≠ 0 := by simpa using hΓ
  have : Nonempty Q := let ⟨q, _⟩ := Multiset.exists_mem_of_ne_zero hΓ; ⟨q⟩
  rw [G'.ursell_eq_sum (Multiset.card_map f Γ) hΓ', G.ursell_eq_sum rfl hΓ]
  congr 1
  set g := Function.invFunOn f {q | q ∈ Γ}
  have hgf : ∀ q ∈ Γ, g (f q) = q := fun q hq => hf.leftInvOn_invFunOn hq
  have hfg : ∀ q' ∈ Γ.map f, f (g q') = q' := fun q' hq' =>
    Function.invFunOn_eq (by simpa [eq_comm] using Multiset.mem_map.1 hq')
  refine (Finset.sum_nbij' (fun Z => f ∘ Z) (fun Z => g ∘ Z) (fun Z hZ => ?_) (fun Z hZ => ?_)
    (fun Z hZ => ?_) (fun Z hZ => ?_) (fun Z hZ => ?_)).symm
  · rw [mem_labellings, ← Multiset.map_map, mem_labellings.1 hZ]
  · rw [mem_labellings, ← Multiset.map_map, mem_labellings.1 hZ, Multiset.map_map]
    exact (Multiset.map_congr rfl hgf).trans (Multiset.map_id' Γ)
  · exact funext fun i => hgf _ (mem_of_mem_labellings hZ i)
  · exact funext fun i => hfg _ (mem_of_mem_labellings hZ i)
  · rw [TreeGraph.ursS_comp, TreeGraph.ursS_congr (inc := fun a b => G'.Incompatible (f a) (f b)) Z
      fun i j =>
      hinc _ (mem_of_mem_labellings hZ i) _ (mem_of_mem_labellings hZ j)]

/-- **The weight of a cluster under relabelling** (the generic content of [WL] `lem:locality` and
`lem:reference-gas-term`): if `f` is injective on the polymers of `Γ`, carries their
incompatibility relation to that of `G'` and preserves their activities, then
`Φ_{G'}(f(Γ)) = Φ_G(Γ)`. -/
theorem clusterWeight_map (G' : HardCoreGas Q') (f : Q → Q') {Γ : Multiset Q}
    (hf : Set.InjOn f {q | q ∈ Γ})
    (hinc : ∀ q ∈ Γ, ∀ q' ∈ Γ, G'.Incompatible (f q) (f q') ↔ G.Incompatible q q')
    (hact : ∀ q ∈ Γ, G'.activity (f q) = G.activity q) :
    G'.clusterWeight (Γ.map f) = G.clusterWeight Γ := by
  rw [clusterWeight, clusterWeight, G.ursell_map G' f hf hinc, Multiset.map_map]
  exact congrArg _ (congrArg _ (Multiset.map_congr rfl hact))

/-- **Clusters under relabelling**: under the hypotheses of `HardCoreGas.ursell_map`, `f(Γ)` is a
cluster of `G'` iff `Γ` is a cluster of `G`. -/
theorem isCluster_map_iff (G' : HardCoreGas Q') (f : Q → Q') {Γ : Multiset Q}
    (hinc : ∀ q ∈ Γ, ∀ q' ∈ Γ, G'.Incompatible (f q) (f q') ↔ G.Incompatible q q') :
    G'.IsCluster (Γ.map f) ↔ G.IsCluster Γ := by
  rcases eq_or_ne Γ 0 with rfl | hΓ
  · simp [IsCluster]
  obtain ⟨Z, hZ⟩ := exists_mem_labellings Γ
  have hZ' : f ∘ Z ∈ labellings Γ.card (Γ.map f) := by
    rw [mem_labellings, ← Multiset.map_map, mem_labellings.1 hZ]
  rw [G'.isCluster_iff_conn (by simpa using hΓ) hZ', G.isCluster_iff_conn hΓ hZ,
    TreeGraph.incG_comp, TreeGraph.incG_congr (inc := fun a b => G'.Incompatible (f a) (f b)) Z
      fun i j =>
      hinc _ (mem_of_mem_labellings hZ i) _ (mem_of_mem_labellings hZ j)]

/-- **The weights of a sub-gas** are those of the gas: for an injective map `f` of the polymers,
`Φ_{G ∘ f}(Γ) = Φ_G(f(Γ))`. -/
theorem clusterWeight_comap {f : Q' → Q} (hf : Function.Injective f) (Γ : Multiset Q') :
    (G.comap f).clusterWeight Γ = G.clusterWeight (Γ.map f) :=
  ((G.comap f).clusterWeight_map G f hf.injOn (fun _ _ _ _ => Iff.rfl) fun _ _ => rfl).symm

/-- **Symmetries of a gas preserve the weights** (the generic content of [WL] `lem:locality`(ii)):
a bijection of the polymers which preserves the incompatibility and the activities preserves the
weight of every multiset. -/
theorem clusterWeight_map_equiv (σ : Q ≃ Q)
    (hinc : ∀ q q', G.Incompatible (σ q) (σ q') ↔ G.Incompatible q q')
    (hact : ∀ q, G.activity (σ q) = G.activity q) (Γ : Multiset Q) :
    G.clusterWeight (Γ.map σ) = G.clusterWeight Γ :=
  G.clusterWeight_map G σ σ.injective.injOn (fun q _ q' _ => hinc q q') fun q _ => hact q

end HardCoreGas

end CoreLean.WilsonLoop
