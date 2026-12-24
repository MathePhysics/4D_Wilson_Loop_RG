/-
`cor:block-form-dirichlet` of BALABAN_CORE.tex, the geometry ("An end of a bond `c` of a layer `Γ_j`, `j ≥ 1`, is within the
distance `a_j` of `Ω_j`, and the points of the blocks `B^j(c)` and of the box `P_c` … are within `2a_j` of `Ω_j`; for `j ≥ 2`
they lie in `Ω_{j-1} ⊂ Ω_1`, and for `j = 1` in `Ω_D` by the hypothesis"), in abstract form on a pseudometric space:

* `near_layer_mem_D`: for a decreasing sequence `Ω_0 ⊇ Ω_1 ⊇ …` with the separation (the points within `3a_j` of `Ω_j` lie
  in `Ω_{j-1}`, `j ≥ 1`), `a_j` increasing, and `Ω_D` containing the points within `2a_1` of `Ω_1`: every point within `2a_j`
  of a point of `Ω_j`, `j ≥ 1`, lies in `Ω_D`.
-/
module

public import CoreLean.FunctionField3
public import CoreLean.LayerBonds2
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

@[expose] public section

noncomputable section

namespace CoreLean
namespace BlockFormDirichletGeom

/-- **The points near a layer of a scale `j ≥ 1` lie in the Dirichlet domain.** -/
theorem near_layer_mem_D {X : Type*} [PseudoMetricSpace X] (Ω : ℕ → Set X) (ΩD : Set X) (a : ℕ → ℝ)
    (hdec : ∀ j, Ω (j + 1) ⊆ Ω j) (hsep : ∀ j, ∀ x ∈ Ω (j + 1), ∀ z, dist x z ≤ 3 * a (j + 1) → z ∈ Ω j)
    (ha : ∀ j, 0 ≤ a j) (hD : ∀ x ∈ Ω 1, ∀ z, dist x z ≤ 2 * a 1 → z ∈ ΩD) (hD1 : Ω 1 ⊆ ΩD)
    {j : ℕ} (hj : 1 ≤ j) {x z : X} (hx : x ∈ Ω j) (hz : dist x z ≤ 2 * a j) : z ∈ ΩD := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  rcases Nat.eq_zero_or_pos i with h0 | hpos
  · subst h0; exact hD x hx z hz
  · -- `z ∈ Ω_i ⊆ Ω_1`
    have hzi : z ∈ Ω i := hsep i x hx z (by linarith [ha (i + 1)])
    have hmono : ∀ k, Ω (k + 1) ⊆ Ω 1 := by
      intro k
      induction k with
      | zero => exact le_rfl
      | succ k ih => exact (hdec (k + 1)).trans ih
    obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    exact hD1 (hmono k hzi)

/-- For a layer bond retained on a Dirichlet domain, every site used by its average or its
test field also lies in the domain. At scale zero the average and the test field use the
bond itself. At higher scales the average uses the cubes of the two ends, and the test
field is supported in the layer domain. -/
theorem layer_bond_support {X B C : Type*} [PseudoMetricSpace X]
    {D : FunctionField3.LayerData X B C} (h : FunctionField3.LayerHyp D)
    (ΩD : Set X) (hdec : ∀ j, D.Ω (j + 1) ⊆ D.Ω j) (ha : ∀ j, 0 ≤ D.a j)
    (hD : ∀ x ∈ D.Ω 1, ∀ z, dist x z ≤ 2 * D.a 1 → z ∈ ΩD)
    (T : C → Set X) (hbase : ∀ c, D.jc c = 0 → D.Bset c ∪ T c ⊆ Set.range (D.ends c))
    (hT : ∀ c, 1 ≤ D.jc c → T c ⊆ D.Ω (D.jc c))
    (c : C) (hc : D.jc c = 0 → ∀ i, D.ends c i ∈ ΩD) :
    (∀ i, D.ends c i ∈ ΩD) ∧ D.Bset c ∪ T c ⊆ ΩD := by
  by_cases hj : D.jc c = 0
  · refine ⟨hc hj, fun z hz => ?_⟩
    obtain ⟨i, rfl⟩ := hbase c hj hz
    exact hc hj i
  · have hj' : 1 ≤ D.jc c := Nat.one_le_iff_ne_zero.mpr hj
    have hD1 : D.Ω 1 ⊆ ΩD := fun z hz => hD z hz z (by simpa using ha 1)
    have hnear z (hz : dist (D.pos (D.yC c)) z ≤ 2 * D.a (D.jc c)) : z ∈ ΩD :=
      near_layer_mem_D D.Ω ΩD D.a hdec h.sep ha hD hD1 hj' (h.yC_mem c) hz
    refine ⟨fun i => hnear _ (le_trans (h.len c i) (by linarith [ha (D.jc c)])), ?_⟩
    intro z hz
    rcases hz with hz | hz
    · have hmem : ∃ i, z ∈ D.Cube c i := by
        rcases h.Bsub c hz with h0 | h1
        · exact ⟨0, h0⟩
        · exact ⟨1, h1⟩
      obtain ⟨i, hi⟩ := hmem
      refine hnear z ((dist_triangle _ (D.ends c i) _).trans ?_)
      linarith [h.len c i, h.rad c i z hi, ha (D.jc c)]
    · exact near_layer_mem_D D.Ω ΩD D.a hdec h.sep ha hD hD1 hj' (hT c hj' hz)
        (by simpa using ha (D.jc c))

/-- The averaging blocks of a positive-scale layer bond lie inside the Dirichlet domain
of the concrete torus model. The scale-zero average reads the bond itself. -/
theorem layer_blocks_in_dirichlet (S : Lattices.SeqDom)
    (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM) (ΩD : Set (Tor (Lattices.ellT S.L S.mT)))
    (hD : ∀ x ∈ S.Ω 1, ∀ z, dist z x ≤ 2 * Lattices.sp S.L S.k 1 → z ∈ ΩD)
    {j : ℕ} {y : Tor (Lattices.ellT S.L S.mT)} {i : Fin 4}
    (hj : 1 ≤ j) (hc : S.IsLayerBond j y i) : S.blocks j y i ⊆ ΩD := by
  intro z hz
  by_cases h1 : j = 1
  · subst j
    obtain ⟨x, hx, hz'⟩ := S.near_end hc hz
    exact hD x hx z (by linarith [Lattices.SeqDom.sp_pos (k := S.k) S.Lpos 1])
  · have hz' : z ∈ S.Ω 1 := S.Ω_anti (show 1 ≤ j - 1 by omega)
      (S.layer_bonds_ii hRM hc hz)
    exact hD z hz' z (by simpa using (Lattices.SeqDom.sp_pos (k := S.k) S.Lpos 1).le)

end BlockFormDirichletGeom
end CoreLean

end
