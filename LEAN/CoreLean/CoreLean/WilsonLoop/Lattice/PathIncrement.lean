module

public import CoreLean.HolderTelescope
public import CoreLean.SA2d
public import CoreLean.ShortestPaths
public import CoreLean.WilsonLoop.Lattice

/-!
# Transport along a path with local gauge values

## Main statements

* `hol_mem_of_forall_bond` gives membership of the holonomy from positive representatives.
* `norm_transport_sub_le_of_forall_bond` sums covariant differences along a shortest path.

## References

Core `lem:walk-cube` (vi), Supplement `lem:moved-curvature`, `eq:moved-curvature`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop

open LatticePaths Transports

variable {N n : ℕ} [NeZero n] {G : GaugeGroup N} {V : Config N n} {x y : Site n}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The holonomy belongs to the gauge group if each positive representative does. -/
theorem hol_mem_of_forall_bond {γ : List (Bond n)}
    (hV : ∀ b ∈ γ, V b.posCoord.1 b.posCoord.2 ∈ G.carrier) : V.hol γ ∈ G.carrier := by
  apply WalkFamilies.hol_mem_G
  rintro ⟨z, i, p⟩ hb
  have h := hV _ hb
  cases p
  · exact G.carrier.inv_mem h
  · exact h

/-- Along a shortest path, a bound on each forward difference at the positive
representative gives a bound proportional to the distance, even for reversed bonds. -/
theorem norm_transport_sub_le_of_forall_bond {γ : List (Bond n)} (hγ : IsShortest x y γ)
    (hV : ∀ b ∈ γ, V b.posCoord.1 b.posCoord.2 ∈ G.carrier) {f : Site n → Mat} {δ : ℝ}
    (h : ∀ b ∈ γ,
      ‖Ad (V b.dir b.posCoord.2) (f (b.posCoord.2 + unit n b.dir)) - f b.posCoord.2‖ ≤ δ) :
    ‖Ad (V.hol γ) (f y) - f x‖ ≤ Blocks.d1 x y * δ := by
  have ht := telescope_le V f (C := 1) γ x 1 hγ.1 fun π hp Z ↦ by
    have hv : V.hol π ∈ G.carrier := hol_mem_of_forall_bond fun b hb ↦ hV b (hp.subset hb)
    rw [Ad_one, G.opNorm_Ad hv, one_mul]
  rw [Ad_one, hγ.2.1, one_mul] at ht
  have hsum := List.sum_le_length_nsmul (γ.map fun b ↦ ‖bondDiff V f b‖) δ fun u hu ↦ by
    obtain ⟨⟨z, i, p⟩, hb, rfl⟩ := List.mem_map.1 hu
    have hp := h _ hb
    have hv := hV _ hb
    cases p
    · change V i (z - unit n i) ∈ G.carrier at hv
      have e : bondDiff V f ⟨z, i, false⟩ = -Ad (V i (z - unit n i))⁻¹
          (Ad (V i (z - unit n i)) (f (z - unit n i + unit n i)) - f (z - unit n i)) := by
        simp [bondDiff, Config.val, Bond.plus, Ad_sub, ← Ad_mul]
      rw [e, norm_neg, G.opNorm_Ad (G.carrier.inv_mem hv)]
      exact hp
    · exact hp
  rw [List.length_map, hγ.2.2, nsmul_eq_mul] at hsum
  exact ht.trans hsum

end CoreLean.WilsonLoop
