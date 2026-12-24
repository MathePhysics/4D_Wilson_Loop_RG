module

public import CoreLean.CubeCountTorus
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

@[expose] public section

/-! # `lem:pair-terms`: the linear size of a connected union of cubes is at most the number of its cubes less one

BALABAN_CORE.tex, proof of `lem:pair-terms`, "The sets `X_c`": "For a connected union `X` of cubes of a grid of side
`s` we have `d(X) ≤ #(X) - 1`: a spanning tree of the graph whose vertices are the cubes of `X` and whose edges join the
cubes which share a wall has `#(X) - 1` edges, and the union of the segments of the length `s` which join the centres of
the cubes of its edges through a common wall lies in `X`, meets every cube, and is connected (`def:localisation`(iii))."

The spanning tree is grown one cube at a time. For a nonempty set `B` of cubes of `X` and a family of segments in `X`
whose union is connected and passes through the centres of the cubes of `B`, of a total length of at most
`s(#(B) - 1)`, a cube `p` of `X` outside `B` which shares a wall with a cube `q` of `B` exists while `B ≠ X`, by the
connectedness of `X` (a walk from `B` to `p` leaves `B` along an edge, `Walk.exists_boundary_dart`); the segment
`edge` from the centre of the lower of the two cubes to the centre of the upper one has the length `s`, lies in the two
cubes (`edge_subset`), and passes through both centres, so that adding it keeps the union connected and adds `p`. The
induction starts from the point at the centre of one cube (`hub`). Hence `d(X) ≤ #(X) - 1`, the linear size being `s⁻¹`
times the infimum of the total lengths of the admissible families.
* `eu_edge`, `size_le_card_sub_one`. -/

open Set

noncomputable section

namespace CoreLean
namespace PairTerms

variable {s : ℝ} {N : ℕ} [NeZero N]

omit [NeZero N] in
/-- **The segment `edge s c μ` has the Euclidean length `s`.** -/
lemma eu_edge (hs : 0 < s) (c : Fin 4 → ZMod N) (μ : Fin 4) : eu (edge s c μ).2 = s := by
  unfold eu edge
  have h : ∑ ν, ((s • (Pi.single μ (1 : ℝ) : Fin 4 → ℝ)) ν) ^ 2 = s ^ 2 := by
    rw [Finset.sum_eq_single μ]
    · simp
    · intro ν _ hν
      simp [hν]
    · intro h; exact absurd (Finset.mem_univ μ) h
  rw [h, Real.sqrt_sq hs.le]

/-- The families of segments of the induction: in the cubes of `X`, through the centres of the cubes of `B`, with a
connected union. -/
def TreeFamily (s : ℝ) (N : ℕ) [NeZero N] (X B : Finset (Fin 4 → ZMod N))
    (S : Finset ((Fin 4 → ℝ) × (Fin 4 → ℝ))) : Prop :=
  (∀ σ ∈ S, segSet s N σ ⊆ cubes s N X) ∧ (∀ c ∈ B, ∃ σ ∈ S, centre s N c ∈ segSet s N σ) ∧
    IsPreconnected (⋃ σ ∈ S, segSet s N σ)

omit [NeZero N] in
/-- A cube of `X` outside a nonempty proper subset `B` which shares a wall with a cube of `B`. -/
lemma exists_wall_out {X B : Finset (Fin 4 → ZMod N)}
    (hX : ((wallGraph (ZMod N)).induce (X : Set (Fin 4 → ZMod N))).Connected) (hBX : B ⊆ X) (hB : B.Nonempty)
    (hXB : (X \ B).Nonempty) : ∃ q ∈ B, ∃ p ∈ X \ B, (wallGraph (ZMod N)).Adj q p := by
  obtain ⟨q₀, hq₀⟩ := hB
  obtain ⟨p₀, hp₀⟩ := hXB
  have hp₀X := (Finset.mem_sdiff.1 hp₀).1
  obtain ⟨w⟩ := hX.preconnected (⟨q₀, hBX hq₀⟩ : (X : Set (Fin 4 → ZMod N))) ⟨p₀, hp₀X⟩
  obtain ⟨d, -, hd1, hd2⟩ := w.exists_boundary_dart {x | x.1 ∈ B} hq₀ (Finset.mem_sdiff.1 hp₀).2
  refine ⟨d.fst.1, hd1, d.snd.1, Finset.mem_sdiff.2 ⟨d.snd.2, hd2⟩, ?_⟩
  exact d.adj

/-- **`d(X) ≤ #(X) - 1`** for a set `X` of cubes which is connected through the walls (see the module
documentation). -/
theorem size_le_card_sub_one (hs : 0 < s) {X : Finset (Fin 4 → ZMod N)}
    (hX : ((wallGraph (ZMod N)).induce (X : Set (Fin 4 → ZMod N))).Connected) :
    size s N X ≤ (X.card : ℝ) - 1 := by
  classical
  have hXne : X.Nonempty := by
    obtain ⟨⟨c, hc⟩⟩ := hX.nonempty
    exact ⟨c, hc⟩
  -- the induction on the number of the cubes outside `B`
  have key : ∀ k : ℕ, ∀ B ⊆ X, B.Nonempty → (X \ B).card = k → ∀ S, TreeFamily s N X B S →
      ∑ σ ∈ S, eu σ.2 ≤ s * ((B.card : ℝ) - 1) →
      ∃ S', TreeFamily s N X X S' ∧ ∑ σ ∈ S', eu σ.2 ≤ s * ((X.card : ℝ) - 1) := by
    intro k
    induction k with
    | zero =>
      intro B hBX _ hk S hS hSl
      have : B = X := Finset.Subset.antisymm hBX (Finset.sdiff_eq_empty_iff_subset.1 (Finset.card_eq_zero.1 hk))
      subst this
      exact ⟨S, hS, hSl⟩
    | succ k ih =>
      intro B hBX hB hk S hS hSl
      have hXB : (X \ B).Nonempty := Finset.card_pos.1 (by omega)
      obtain ⟨q, hqB, p, hpXB, hqp⟩ := exists_wall_out hX hBX hB hXB
      obtain ⟨hpX, hpB⟩ := Finset.mem_sdiff.1 hpXB
      have hqX := hBX hqB
      -- the segment joining the centres of `q` and `p`
      obtain ⟨σ, hσX, hσq, hσp, hσl⟩ : ∃ σ, segSet s N σ ⊆ cubes s N X ∧ centre s N q ∈ segSet s N σ ∧
          centre s N p ∈ segSet s N σ ∧ eu σ.2 = s := by
        obtain ⟨-, ⟨μ, t⟩, hpt⟩ := hqp
        cases t
        · have e : p + Pi.single μ 1 = q := by rw [hpt]; simp [wallNbr]
          refine ⟨edge s p μ, edge_subset hs hpX (e ▸ hqX), e ▸ centre_add_mem_edge p μ, centre_mem_edge p μ,
            eu_edge hs p μ⟩
        · have e : q + Pi.single μ 1 = p := by rw [hpt]; simp [wallNbr]
          refine ⟨edge s q μ, edge_subset hs hqX (e ▸ hpX), centre_mem_edge q μ, e ▸ centre_add_mem_edge q μ,
            eu_edge hs q μ⟩
      refine ih (insert p B) (Finset.insert_subset hpX hBX) (Finset.insert_nonempty _ _) ?_ (insert σ S) ?_ ?_
      · rw [Finset.sdiff_insert, Finset.card_erase_of_mem hpXB]; omega
      · obtain ⟨hSX, hSc, hSp⟩ := hS
        refine ⟨fun τ hτ => ?_, fun c hc => ?_, ?_⟩
        · rcases Finset.mem_insert.1 hτ with rfl | hτ
          · exact hσX
          · exact hSX τ hτ
        · rcases Finset.mem_insert.1 hc with rfl | hc
          · exact ⟨σ, Finset.mem_insert_self _ _, hσp⟩
          · obtain ⟨τ, hτ, hcτ⟩ := hSc c hc
            exact ⟨τ, Finset.mem_insert_of_mem hτ, hcτ⟩
        · rw [Finset.set_biUnion_insert]
          obtain ⟨τ, hτ, hqτ⟩ := hSc q hqB
          refine IsPreconnected.union (centre s N q) hσq (mem_biUnion hτ hqτ) (isPreconnected_segSet σ) hSp
      · have hcard : ((insert p B).card : ℝ) = (B.card : ℝ) + 1 := by
          rw [Finset.card_insert_of_notMem hpB]; push_cast; ring
        rw [hcard]
        by_cases hσS : σ ∈ S
        · rw [Finset.insert_eq_of_mem hσS]
          linarith only [hSl, hs]
        · rw [Finset.sum_insert hσS, hσl]
          linarith only [hSl]
  -- the start: the centre of one cube
  obtain ⟨c₀, hc₀⟩ := hXne
  have hstart : TreeFamily s N X {c₀} {hub s c₀} := by
    refine ⟨fun σ hσ => ?_, fun c hc => ?_, ?_⟩
    · rw [Finset.mem_singleton.1 hσ, segSet_hub, singleton_subset_iff]
      exact mem_biUnion hc₀ (Metric.mem_closedBall_self (by linarith))
    · rw [Finset.mem_singleton.1 hc]
      exact ⟨hub s c₀, Finset.mem_singleton_self _, by rw [segSet_hub]; rfl⟩
    · simp only [Finset.mem_singleton, iUnion_iUnion_eq_left, segSet_hub]
      exact isPreconnected_singleton
  have hstartl : ∑ σ ∈ ({hub s c₀} : Finset _), eu σ.2 ≤ s * ((({c₀} : Finset (Fin 4 → ZMod N)).card : ℝ) - 1) := by
    simp [hub, eu]
  obtain ⟨S, hS, hSl⟩ := key _ {c₀} (Finset.singleton_subset_iff.2 hc₀) (Finset.singleton_nonempty _) rfl _ hstart
    hstartl
  -- the admissible family and the infimum
  have hadm : Admissible s N X S := by
    obtain ⟨hSX, hSc, hSp⟩ := hS
    refine ⟨hSX, fun c hc => ?_, hSp⟩
    obtain ⟨σ, hσ, hcσ⟩ := hSc c hc
    exact ⟨σ, hσ, centre s N c, hcσ, Metric.mem_closedBall_self (by linarith)⟩
  have hinf : sInf ((fun S => ∑ σ ∈ S, eu σ.2) '' {S | Admissible s N X S}) ≤ ∑ σ ∈ S, eu σ.2 := by
    refine csInf_le ⟨0, ?_⟩ ⟨S, hadm, rfl⟩
    rintro _ ⟨S', -, rfl⟩
    exact Finset.sum_nonneg fun σ _ => eu_nonneg _
  unfold size
  calc s⁻¹ * sInf ((fun S => ∑ σ ∈ S, eu σ.2) '' {S | Admissible s N X S})
      ≤ s⁻¹ * (s * ((X.card : ℝ) - 1)) := mul_le_mul_of_nonneg_left (hinf.trans hSl) (inv_nonneg.2 hs.le)
    _ = (X.card : ℝ) - 1 := by field_simp

end PairTerms
end CoreLean
