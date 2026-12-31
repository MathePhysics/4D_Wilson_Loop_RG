module

public import CoreLean.WilsonLoop.Core.VacuumClusters
public import CoreLean.WilsonLoop.Proof.CollarOccurrences

/-!
# Weighted finite sums of the vacuum clusters — `prop:rooted-sums`(iv)

[WL] (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`) bounds, in the proofs of
`lem:group-weight` and `prop:rooted-sums`(iv), the sums over the clusters `𝒞` of vacuum polymers
incompatible with a union `M` of cubes of `φ̄(𝒞) e^{d(𝒞) + N(𝒞)}`, `d(𝒞) = 9 log 2 · N(𝒞)`
(`eq:vertex-constants`), by `c #(M)`, citing Core `lem:fluctuation-kp`(iv).  This file proves
that estimate for the weights `φ^T(𝒞)` of `eq:vacuum-cluster-weight` as multisets of unions of
cubes (`Cubes.clusterWeight`), on every finite family of such clusters, in the form
`Cubes.WeightedClusterBound` which the counts of `prop:rooted-sums`(iv) and `prop:collar-count`
take as input.

## Main statements

* `HardCoreGas.sum_norm_clusterWeight_mul_exp_le`: for a hard-core gas with the condition of
  Kotecký and Preiss, every finite family of clusters with a polymer incompatible with `Z₀` has
  `Σ_Γ |Φ(Γ)| e^{d(Γ)} ≤ a(Z₀)`.
* `CubeGrid.IsVacuumBounded.kp_unionGas`: vacuum-bounded activities extended by zero to all unions
  of cubes satisfy the condition of Kotecký and Preiss with the weight `e^{(9 log 2 + 1) #(X)}` and
  `a(X) = c #(X)` (Core `lem:fluctuation-kp`(iv), first conclusion).
* `CubeGrid.IsVacuumBounded.weightedClusterBound`: **`Σ_{𝒞 ∈ t} |φ^T(𝒞)| e^{9 log 2 N(𝒞) + N(𝒞)}
  ≤ c #(M)`** for every finite family `t` of clusters incompatible with `M`.

## Implementation notes

* The cluster weights are those of the gas of all unions of cubes with the activities extended by
  zero (`Cubes.clusterWeight`), so the condition of Kotecký and Preiss is checked at every union
  `Y` of cubes, also at those outside `P`.  At the empty union `Y = ∅` both sides vanish: the only
  union incompatible with `∅` is `∅` itself, which is not a polymer (the polymers are
  connected, hence nonempty), so its activity is `0`; and `c #(∅) = 0`.
* The multiplicities of a multiset count in its volume `N(𝒞)` (`Cubes.clusterVolume`): the
  exponent `d(Γ)` of the gas is additive, the sum of the exponents of the polymers of `Γ` with
  multiplicity, so the weight `e^{d(Γ)}` is the product of their exponential weights.

## References

* [WL] `eq:vacuum-cluster-weight`, `eq:vertex-constants`, `lem:group-weight`,
  `prop:rooted-sums`(iv); Core (`Continuum Limit Drafts/BALABAN_CORE.tex`),
  `lem:fluctuation-kp`(iv), `eq:cluster-sum`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.PolymerGrid

namespace HardCoreGas

variable {Q : Type*} (G : HardCoreGas Q) {hbar d a : Q → ℝ}

/-- **Finite families of clusters incompatible with a polymer** (Core `eq:cluster-sum`, on finite
subsums; [WL] `prop:rooted-sums`(iv)): under the condition of Kotecký and Preiss with `|c| ≤ h̄`,
every finite family `t` of multisets each of which has a polymer incompatible with `Z₀` satisfies
`Σ_{Γ ∈ t} |Φ(Γ)| e^{d(Γ)} ≤ a(Z₀)`. -/
theorem sum_norm_clusterWeight_mul_exp_le (hc : ∀ q, ‖G.activity q‖ ≤ hbar q)
    (hKP : G.KP (fun q => hbar q * Real.exp (d q)) a) (Z₀ : Q) (t : Finset (Multiset Q))
    (ht : ∀ Γ ∈ t, ∃ q ∈ Γ, G.Incompatible q Z₀) :
    ∑ Γ ∈ t, ‖G.clusterWeight Γ‖ * Real.exp (Γ.map d).sum ≤ a Z₀ := by
  set S := {Γ : Multiset Q | ∃ q ∈ Γ, q ∈ {q | G.Incompatible q Z₀}}
  have hN : Summable fun q : {q | G.Incompatible q Z₀} => hbar q * Real.exp (a q + d q) :=
    (hKP Z₀).1.congr fun q => by rw [mul_assoc, ← Real.exp_add, add_comm (d q)]
  calc ∑ Γ ∈ t, ‖G.clusterWeight Γ‖ * Real.exp (Γ.map d).sum
      = ∑ Γ ∈ t, S.indicator (fun Γ => ‖G.clusterWeight Γ‖ * Real.exp (Γ.map d).sum) Γ :=
        sum_congr rfl fun Γ hΓ => by rw [Set.indicator_of_mem (show Γ ∈ S from ht Γ hΓ)]
    _ ≤ ∑' Γ, S.indicator (fun Γ => ‖G.clusterWeight Γ‖ * Real.exp (Γ.map d).sum) Γ :=
        (G.summable_norm_clusterWeight_mul_exp hc hKP hN).sum_le_tsum t
          fun _ _ => Set.indicator_nonneg (fun _ _ => by positivity) _
    _ ≤ a Z₀ := G.tsum_incompatible_norm_clusterWeight_mul_exp_le hc hKP Z₀

end HardCoreGas

namespace Cubes

variable {m : ℕ}

/-- The volume `N(Γ)` of [WL] `eq:vertex-constants` is the sum of the numbers of cubes of the
members of `Γ`, with multiplicity. -/
theorem clusterVolume_eq_sum (Γ : Multiset (Finset (Cube m))) :
    clusterVolume Γ = (Γ.map fun X => (#X : ℝ)).sum := by
  rw [clusterVolume, clusterCubeCount, Nat.cast_multiset_sum, Multiset.map_map]
  rfl

/-- A weight proportional to the number of cubes, summed over a multiset, is proportional to its
volume `N(Γ)` ([WL] `eq:vertex-constants`, `d(𝒞) = 9 log 2 · N(𝒞)`). -/
theorem sum_map_mul_card (r : ℝ) (Γ : Multiset (Finset (Cube m))) :
    (Γ.map fun X => r * (#X : ℝ)).sum = r * clusterVolume Γ := by
  rw [clusterVolume_eq_sum, Multiset.sum_map_mul_left]

end Cubes

namespace CubeGrid.IsVacuumBounded

variable {n : ℕ} [NeZero n] {g : CubeGrid n} {P : Finset (Finset g.Idx)} {H : P → ℂ} {κ : ℝ}

open scoped Classical in
/-- A sum over the unions of cubes incompatible with `q` in the gas of all unions, of weights which
vanish off `P`, is the sum over the polymers of `P` incompatible with `q`. -/
private theorem sum_incompatible_eq (hP : ∀ Z ∈ P, Cubes.IsConn Z) (q : Finset g.Idx)
    (w b : Finset g.Idx → ℝ) (hw : ∀ X ∉ P, w X = 0) :
    ∑' X : {X // Cubes.unionGas.Incompatible X q}, w X * Real.exp (b X) =
      ∑ Z ∈ (univ : Finset P).filter fun Z => NotSim Z.1 q, w Z.1 * Real.exp (b Z.1) := by
  classical
  rw [tsum_fintype, ← sum_subtype _ (fun _ => mem_filter_univ _) fun X => w X * Real.exp (b X),
    sum_filter, sum_filter, ← sum_subset (subset_univ P) fun X _ hX => by simp [hw X hX],
    ← sum_coe_sort P]
  refine sum_congr rfl fun Z _ => ?_
  rw [Cubes.unionGas_incompatible_iff (hP Z.1 Z.2).nonempty]

/-- **The condition of Kotecký and Preiss for the vacuum clusters** (Core `lem:fluctuation-kp`(iv),
first conclusion, at one parameter): vacuum-bounded activities `H` on connected polymers with
`κ ≥ 2⁹(2 + 16 log 2)`, extended by zero to all unions of cubes, satisfy the condition of
Kotecký and Preiss of the gas of all unions of cubes with the weight `e^{(9 log 2 + 1) #(X)}`
and `a(X) = c #(X)`, `c = cKP κ`: `Σ_{X ≁ Y} |H(X)| e^{(9 log 2 + 1) #(X)} e^{c #(X)} ≤ c #(Y)`
for every union `Y` of cubes. -/
theorem kp_unionGas (h : g.IsVacuumBounded κ H) (hP : ∀ Z ∈ P, Cubes.IsConn Z)
    (hκ : 2 ^ 9 * (2 + 16 * Real.log 2) ≤ κ) :
    Cubes.unionGas.KP
      (fun X => ‖if hX : X ∈ P then H ⟨X, hX⟩ else 0‖ * Real.exp ((9 * Real.log 2 + 1) * #X))
      (fun X => cKP κ * #X) := by
  classical
  have hs : (0 : ℝ) < g.side := by exact_mod_cast g.side_pos
  intro q
  refine ⟨Summable.of_finite, ?_⟩
  set w : Finset g.Idx → ℝ := fun X => ‖if hX : X ∈ P then H ⟨X, hX⟩ else 0‖ *
    Real.exp ((9 * Real.log 2 + 1) * #X)
  rw [sum_incompatible_eq hP q w (fun X => cKP κ * #X) fun X hX => by simp [w, hX]]
  refine le_of_eq_of_le (sum_congr rfl fun Z _ => ?_) (kp_weighted hs P hP zero_le_one
    (by linarith) (fun Z => ‖H Z‖) (fun _ => norm_nonneg _) (h.norm_le_size hP) q)
  simp only [w, Z.2, dite_true, Subtype.coe_eta]
  rw [mul_assoc, ← Real.exp_add, add_comm]

/-- **[WL] `prop:rooted-sums`(iv), the weighted cluster bound** (the proofs of `lem:group-weight`
and `prop:rooted-sums`(iv), from Core `lem:fluctuation-kp`(iv)): for vacuum-bounded activities on
connected polymers with `κ ≥ 2⁹(2 + 16 log 2)` and every union `M` of cubes, the weights
`φ^T(𝒞)` of `eq:vacuum-cluster-weight` satisfy
`Σ_{𝒞 ∈ t} |φ^T(𝒞)| e^{9 log 2 · N(𝒞) + N(𝒞)} ≤ c #(M)` on every finite family `t` of clusters
incompatible with `M`, `c = cKP κ`.  [WL] states it with the bound `φ̄(𝒞)` of
`lem:fluctuation-kp`(iv), the weight of the suprema of the activities: it is this statement at the
real activities `H̄` cast to `ℂ`, which are vacuum-bounded. -/
theorem weightedClusterBound (h : g.IsVacuumBounded κ H) (hP : ∀ Z ∈ P, Cubes.IsConn Z)
    (hκ : 2 ^ 9 * (2 + 16 * Real.log 2) ≤ κ) (M : Finset g.Idx) :
    Cubes.WeightedClusterBound M (fun Γ => ‖Cubes.clusterWeight P H Γ‖) (cKP κ * #M) := by
  refine ⟨fun _ => norm_nonneg _, fun t ht => ?_⟩
  have hb := HardCoreGas.sum_norm_clusterWeight_mul_exp_le
    (Cubes.unionGas.withActivity fun X => if hX : X ∈ P then H ⟨X, hX⟩ else 0)
    (hbar := fun X => ‖if hX : X ∈ P then H ⟨X, hX⟩ else 0‖)
    (d := fun X => (9 * Real.log 2 + 1) * #X) (a := fun X => cKP κ * #X)
    (fun _ => le_rfl) (h.kp_unionGas hP hκ) M t
    fun Γ hΓ => (ht Γ hΓ).imp fun _ => And.imp_right Or.inl
  simp only [Cubes.sum_map_mul_card] at hb
  simpa only [add_one_mul, Cubes.clusterWeight] using hb

end CubeGrid.IsVacuumBounded

end CoreLean.WilsonLoop
