module

public import CoreLean.WilsonLoop.Cluster.Ursell
public import CoreLean.WilsonLoop.Core.LinfDiam

/-!
# The diameter of the network of a cluster

The network of a cluster `Γ` is the union of the networks of its groups. Incompatible groups have
networks at distance at most a fixed gap, one cube side in [WL] `lem:root-bound`, and the groups
are connected under incompatibility. Hence the diameter of the network is bounded by the sum of
the diameters of the groups and of the gaps (`eq:network-diameter`).

## Main statements

* `HardCoreGas.IsCluster.induction_cons`: a cluster grows from one polymer by adding, one
  occurrence at a time, a polymer incompatible with one already present.
* `HardCoreGas.IsCluster.dinfDiam_biUnion_le`: the first inequality of `eq:network-diameter`, with
  one gap to spare.
* `HardCoreGas.IsCluster.dinfDiam_le_mul_sum`: the second inequality of `eq:network-diameter`.

## Implementation notes

The network is a map `X` from polymers to finite sets of sites. The contact of incompatible
networks, the diameter of one network and the lower bound on the sizes are hypotheses. The
union need not be connected as a set of sites, since the gap may exceed one; for connected
unions see `Blocks.dinfDiam_biUnion_le_of_connected`. The sums over `Γ` count repeated
polymers with their multiplicity.

## References

* [WL] `lem:root-bound`, `eq:cluster-tail`, `eq:network-diameter`.
-/

public section

open CoreLean.Blocks

namespace CoreLean.WilsonLoop.HardCoreGas

variable {Q : Type*} {G : HardCoreGas Q} {Γ : Multiset Q}

/-- **Growing a cluster**: a property of multisets holds for a cluster `Γ` if it holds for each
single polymer of `Γ` and is preserved when a polymer `r` of `Γ` is added to a part `V` of `Γ`
containing a polymer incompatible with `r`. The polymer `r` may already occur in `V`. -/
@[elab_as_elim]
theorem IsCluster.induction_cons (hΓ : G.IsCluster Γ) {motive : Multiset Q → Prop}
    (singleton : ∀ q ∈ Γ, motive {q})
    (cons : ∀ V ≤ Γ, ∀ q ∈ V, ∀ r ∈ Γ, G.Incompatible q r → motive V → motive (r ::ₘ V)) :
    motive Γ := by
  have grow (n : ℕ) : ∀ U V : Multiset Q, U.card = n → V + U = Γ → V ≠ 0 → motive V →
      motive Γ := by
    induction n with
    | zero =>
      intro U V hU hVU _ hV
      rwa [← hVU, Multiset.card_eq_zero.1 hU, add_zero]
    | succ n ih =>
      intro U V hU hVU hV₀ hV
      have hU₀ : U ≠ 0 := Multiset.card_pos.1 (by omega)
      obtain ⟨q, hq, r, hr, hqr⟩ := hΓ.2 V U hVU hV₀ hU₀
      obtain ⟨U', rfl⟩ := Multiset.exists_cons_of_mem hr
      refine ih U' (r ::ₘ V) (by simpa using hU) ?_ (Multiset.cons_ne_zero) ?_
      · rw [← hVU, Multiset.cons_add, Multiset.add_cons]
      · exact cons V (hVU ▸ Multiset.le_add_right V _) q hq r
          (hVU ▸ Multiset.mem_add.2 (.inr hr)) hqr hV
  obtain ⟨q, hq⟩ := Multiset.exists_mem_of_ne_zero hΓ.ne_zero
  obtain ⟨U, hU⟩ := Multiset.exists_cons_of_mem hq
  exact grow _ U {q} rfl (by rw [hU, Multiset.singleton_add]) (Multiset.singleton_ne_zero q)
    (singleton q hq)

variable [DecidableEq Q] {n : ℕ} [NeZero n]

/-- **The diameter of the network of a cluster** ([WL] `eq:network-diameter`, first inequality):
if the networks of distinct incompatible polymers of `Γ` have points at distance at most `s`, then
`diam N(Γ) + s ≤ Σ_{q ∈ Γ} (diam X(q) + s)`, the sum with multiplicity. The contact is assumed
here (expected from `lem:group-covering`(v)). -/
theorem IsCluster.dinfDiam_biUnion_le (hΓ : G.IsCluster Γ) (X : Q → Finset (Site n)) {s : ℕ}
    (ht : ∀ q ∈ Γ, ∀ r ∈ Γ, q ≠ r → G.Incompatible q r →
      ∃ x ∈ X q, ∃ y ∈ X r, dinf x y ≤ s) :
    dinfDiam (Γ.toFinset.biUnion X) + s ≤ (Γ.map fun q ↦ dinfDiam (X q) + s).sum := by
  refine hΓ.induction_cons (fun q _ ↦ by simp) fun V hV q hq r hr hqr ih ↦ ?_
  rw [Multiset.map_cons, Multiset.sum_cons, Multiset.toFinset_cons]
  by_cases hrV : r ∈ V
  · rw [Finset.insert_eq_of_mem (Multiset.mem_toFinset.2 hrV)]
    exact ih.trans (Nat.le_add_left _ _)
  · obtain ⟨x, hx, y, hy, hxy⟩ :=
      ht q (Multiset.mem_of_le hV hq) r hr (fun h ↦ hrV (h ▸ hq)) hqr
    have hunion := dinfDiam_union_le
      (Finset.mem_biUnion.2 ⟨q, Multiset.mem_toFinset.2 hq, hx⟩) hy
    rw [Finset.biUnion_insert, Finset.union_comm]
    omega

/-- **The diameter of the network is bounded by the size of the cluster** ([WL]
`eq:network-diameter`, second inequality): if moreover `diam X(q) ≤ s σ(q)` and `1 ≤ σ(q)` for the
polymers of `Γ`, then `diam N(Γ) ≤ 2 s Σ_{q ∈ Γ} σ(q)`. In the units of the scale `k` the source
has `s = M L`. The contact (expected from `lem:group-covering`(v)), the diameter of one network
and `1 ≤ σ` (both expected from the proof of `lem:root-bound`) are assumed here. -/
theorem IsCluster.dinfDiam_le_mul_sum (hΓ : G.IsCluster Γ) (X : Q → Finset (Site n)) {s : ℕ}
    {σ : Q → ℝ}
    (ht : ∀ q ∈ Γ, ∀ r ∈ Γ, q ≠ r → G.Incompatible q r →
      ∃ x ∈ X q, ∃ y ∈ X r, dinf x y ≤ s)
    (hX : ∀ q ∈ Γ, (dinfDiam (X q) : ℝ) ≤ s * σ q)
    (hσ : ∀ q ∈ Γ, 1 ≤ σ q) :
    (dinfDiam (Γ.toFinset.biUnion X) : ℝ) ≤ 2 * s * (Γ.map σ).sum :=
  calc (dinfDiam (Γ.toFinset.biUnion X) : ℝ)
      ≤ ((Γ.map fun q ↦ dinfDiam (X q) + s).sum : ℕ) :=
        Nat.cast_le.2 ((Nat.le_add_right _ s).trans (hΓ.dinfDiam_biUnion_le X ht))
    _ = (Γ.map fun q ↦ (dinfDiam (X q) + s : ℝ)).sum := by
        simp [Multiset.sum_map_add]
    _ ≤ (Γ.map fun q ↦ 2 * s * σ q).sum := by
        refine Multiset.sum_map_le_sum_map _ _ fun q hq ↦ ?_
        have hs : (s : ℝ) ≤ s * σ q := le_mul_of_one_le_right s.cast_nonneg (hσ q hq)
        linarith [hX q hq]
    _ = 2 * s * (Γ.map σ).sum := Multiset.sum_map_mul_left

end CoreLean.WilsonLoop.HardCoreGas
