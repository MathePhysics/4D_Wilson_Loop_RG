module

public import CoreLean.GridLocalLayer
public import CoreLean.WilsonLoop.Lattice.PlaqIn
public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Algebra.Lie.Semisimple.Basic
public import Mathlib.Algebra.Lie.TraceForm
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.GroupTheory.GroupAction.Blocks
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.MeasureTheory.Measure.Haar.MulEquivHaarChar
public import Mathlib.MeasureTheory.Measure.Tilted

@[expose] public section

/-! # `lem:derived-grid-maps`, DG4: the layer bonds of the minimal sequences

Let the domains of the minimal sequences of `Z` and `Z'` correspond under `τ` (`WGrid.minimalDomain_map`). A point of
`X` lies in a domain of the first sequence iff its image lies in the same domain of the second (`WGrid.minSeq_Ω_iff`):
the domain `Ω_0` is the torus, the domains `Ω_i`, `1 ≤ i ≤ m`, correspond, and those of an order above `m` are empty.
So a layer bond with both ends in `X` has as image the layer bond `(j, τc₋, μ)` (`WGrid.minLbMap`).
-/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies SequenceAverages LatticePaths RetainedSmallField SequenceIndex
  BlockFormDirichlet.LayerBump Blocks

namespace WGrid

variable (G : WGrid) {m₁ mc m : ℕ} (hm : m ≤ G.T.k) (hm' : m ≤ G.T'.k) (hmc : mc ≤ G.T.mT)
  (hmc' : mc ≤ G.T'.mT) (Z : Set (Tor (ellT G.T.L G.T.mT))) (Z' : Set (Tor (ellT G.T'.L G.T'.mT)))

/-- **A point of `X` lies in a domain of the minimal sequence of `Z` iff its image lies in that of `Z'`.** -/
theorem minSeq_Ω_iff
    (hΩ : ∀ i, 1 ≤ i → i ≤ m → G.T'.ef ⁻¹' minimalDomain G.T' m₁ mc Z' i =
      G.τ.map '' (G.T.ef ⁻¹' minimalDomain G.T m₁ mc Z i))
    (hΩX : ∀ i, 1 ≤ i → i ≤ m → G.T.ef ⁻¹' minimalDomain G.T m₁ mc Z i ⊆ G.X)
    {x : Site (SequenceAverages.N0 G.T)} (hx : x ∈ G.X) (i : ℕ) :
    G.T.ef x ∈ (minimalSeq G.T m₁ mc Z m hm hmc).Ω i ↔
      G.T'.ef (G.τ.map x) ∈ (minimalSeq G.T' m₁ mc Z' m hm' hmc').Ω i := by
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · rw [(minimalSeq G.T m₁ mc Z m hm hmc).Ω_zero, (minimalSeq G.T' m₁ mc Z' m hm' hmc').Ω_zero]
    exact ⟨fun _ => Set.mem_univ _, fun _ => Set.mem_univ _⟩
  by_cases him : i ≤ m
  · rw [minimalSeq_Ω hm hmc him, minimalSeq_Ω hm' hmc' him]
    have e := hΩ i hi0 him
    constructor
    · intro h
      show G.τ.map x ∈ G.T'.ef ⁻¹' minimalDomain G.T' m₁ mc Z' i
      rw [e]
      exact ⟨x, h, rfl⟩
    · intro h
      have h2 : G.τ.map x ∈ G.T'.ef ⁻¹' minimalDomain G.T' m₁ mc Z' i := h
      rw [e] at h2
      obtain ⟨y, hy, hye⟩ := h2
      have hyx : y = x := G.τ.injOn (hΩX i hi0 him hy) hx hye
      rw [← hyx]
      exact hy
  · push Not at him
    rw [minimalSeq_Ω_of_lt hm hmc him, minimalSeq_Ω_of_lt hm' hmc' him]
    exact ⟨fun h => h.elim, fun h => h.elim⟩

end WGrid

namespace WGrid

variable (G : WGrid) {m₁ mc m : ℕ} (hm : m ≤ G.T.k) (hm' : m ≤ G.T'.k) (hmc : mc ≤ G.T.mT)
  (hmc' : mc ≤ G.T'.mT) (Z : Set (Tor (ellT G.T.L G.T.mT))) (Z' : Set (Tor (ellT G.T'.L G.T'.mT)))

/-- A layer bond of the minimal sequence of order `m` has a scale of at most `m`. -/
lemma minSeq_scale_le (c : LBond (minimalSeq G.T m₁ mc Z m hm hmc)) : c.1.1 ≤ m := by
  by_contra h
  push Not at h
  obtain ⟨-, -, hΩ, -, -⟩ := c.property
  rw [minimalSeq_Ω_of_lt hm hmc h] at hΩ
  rcases hΩ with h' | h' <;> exact h'.elim

/-- The second end of a layer bond of the minimal sequence, as a shift of the first. -/
lemma minSeq_end_ef (c : LBond (minimalSeq G.T m₁ mc Z m hm hmc)) :
    (minimalSeq G.T m₁ mc Z m hm hmc).ef (ofs (initialFine (minimalSeq G.T m₁ mc Z m hm hmc) c)
      (Pi.single c.1.2.2 ((G.S.L ^ c.1.1 : ℕ) : ℤ))) =
      c.1.2.1 + step (minimalSeq G.T m₁ mc Z m hm hmc) c.1.1 c.1.2.2 := by
  rw [ef_ofs_single (minimalSeq G.T m₁ mc Z m hm hmc) (L := G.S.L) rfl, ef_initialFine]

/-- **The image of a layer bond of the minimal sequence of `Z`** with both ends in `X`: `(j, τc₋, μ)`. -/
def minLbMap
    (hΩ : ∀ i, 1 ≤ i → i ≤ m → G.T'.ef ⁻¹' minimalDomain G.T' m₁ mc Z' i =
      G.τ.map '' (G.T.ef ⁻¹' minimalDomain G.T m₁ mc Z i))
    (hΩX : ∀ i, 1 ≤ i → i ≤ m → G.T.ef ⁻¹' minimalDomain G.T m₁ mc Z i ⊆ G.X)
    (hmM : m ≤ G.T.mM + G.n + 1) (hsm : 2 * G.S.L ^ m < SequenceAverages.N0 G.T)
    (hsm' : 2 * G.S.L ^ m < SequenceAverages.N0 G.T')
    (c : LBond (minimalSeq G.T m₁ mc Z m hm hmc))
    (hc : initialFine (minimalSeq G.T m₁ mc Z m hm hmc) c ∈ G.X)
    (hend : ofs (initialFine (minimalSeq G.T m₁ mc Z m hm hmc) c) (Pi.single c.1.2.2 ((G.S.L ^ c.1.1 : ℕ) : ℤ)) ∈
      G.X) :
    LBond (minimalSeq G.T' m₁ mc Z' m hm' hmc') :=
  ⟨(c.1.1, G.T'.ef (G.τ.map (initialFine (minimalSeq G.T m₁ mc Z m hm hmc) c)), G.τ.σ c.1.2.2), by
    have hj := G.minSeq_scale_le hm hmc Z c
    set x := initialFine (minimalSeq G.T m₁ mc Z m hm hmc) c with hx_def
    have hLj : G.S.L ^ c.1.1 ≤ G.S.L ^ m := Nat.pow_le_pow_right G.S.Lpos hj
    have hw : ∀ i, 2 * |(Pi.single c.1.2.2 ((G.S.L ^ c.1.1 : ℕ) : ℤ) : Fin 4 → ℤ) i| <
        (SequenceAverages.N0 G.T : ℤ) := fun i => by
      by_cases hi : i = c.1.2.2
      · subst hi; rw [Pi.single_eq_same, abs_of_nonneg (by positivity)]; exact_mod_cast (by omega)
      · rw [Pi.single_eq_of_ne hi, abs_zero, mul_zero]; exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have hw' : ∀ i, 2 * |(Pi.single c.1.2.2 ((G.S.L ^ c.1.1 : ℕ) : ℤ) : Fin 4 → ℤ) i| <
        (SequenceAverages.N0 G.T' : ℤ) := fun i => by
      by_cases hi : i = c.1.2.2
      · subst hi; rw [Pi.single_eq_same, abs_of_nonneg (by positivity)]; exact_mod_cast (by omega)
      · rw [Pi.single_eq_of_ne hi, abs_zero, mul_zero]; exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have hme := (G.τ.map_ofs hc hend hw hw').trans (congrArg (ofs _) (single_comp_symm G.τ.σ c.1.2.2 _))
    have hendef : G.T'.ef (G.τ.map (ofs x (Pi.single c.1.2.2 ((G.S.L ^ c.1.1 : ℕ) : ℤ)))) =
        G.T'.ef (G.τ.map x) + step G.T' c.1.1 (G.τ.σ c.1.2.2) := by
      rw [hme]; exact ef_ofs_single G.T' G.hL _ _ _
    obtain ⟨hk, hlat, hor, hn1, hn2⟩ := c.property
    have hx0 : (minimalSeq G.T m₁ mc Z m hm hmc).ef x = c.1.2.1 := ef_initialFine _ c
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · show c.1.1 ≤ G.S'.k
      rw [G.hk]; exact hk
    · refine G.T'.ef_mem_TL_of ?_
      refine G.τ.inLat_map rfl (pow_dvd_pow _ (le_trans hj hmM)) ?_ ?_ G.hL hc (initialFine_inLat _ c)
      · rw [SequenceAverages.N0_eq]
        exact Dvd.dvd.mul_left (pow_dvd_pow _ (by have := hk; show c.1.1 ≤ G.T.mT + G.T.k; omega)) _
      · rw [SequenceAverages.N0_eq, show G.T'.L = G.T.L from G.hL]
        exact Dvd.dvd.mul_left (pow_dvd_pow _ (by
          have := hk; have e : G.T'.k = G.T.k := G.hk; show c.1.1 ≤ G.T'.mT + G.T'.k; omega)) _
    · rcases hor with h | h
      · left
        have h' : (minimalSeq G.T m₁ mc Z m hm hmc).ef x ∈ (minimalSeq G.T m₁ mc Z m hm hmc).Ω c.1.1 := by
          rw [hx0]; exact h
        exact (G.minSeq_Ω_iff hm hm' hmc hmc' Z Z' hΩ hΩX hc _).1 h'
      · right
        have h' : (minimalSeq G.T m₁ mc Z m hm hmc).ef (ofs x (Pi.single c.1.2.2 ((G.S.L ^ c.1.1 : ℕ) : ℤ))) ∈
            (minimalSeq G.T m₁ mc Z m hm hmc).Ω c.1.1 := by
          rw [G.minSeq_end_ef hm hmc Z c]; exact h
        have h2 := (G.minSeq_Ω_iff hm hm' hmc hmc' Z Z' hΩ hΩX hend _).1 h'
        exact hendef ▸ h2
    · intro h
      apply hn1
      have h2 := (G.minSeq_Ω_iff hm hm' hmc hmc' Z Z' hΩ hΩX hc _).2 h
      have h3 : (minimalSeq G.T m₁ mc Z m hm hmc).ef x ∈ (minimalSeq G.T m₁ mc Z m hm hmc).Ω (c.1.1 + 1) := h2
      rw [hx0] at h3
      exact h3
    · intro h
      apply hn2
      have h1 : G.T'.ef (G.τ.map (ofs x (Pi.single c.1.2.2 ((G.S.L ^ c.1.1 : ℕ) : ℤ)))) ∈
          (minimalSeq G.T' m₁ mc Z' m hm' hmc').Ω (c.1.1 + 1) := hendef ▸ h
      have h2 := (G.minSeq_Ω_iff hm hm' hmc hmc' Z Z' hΩ hΩX hend _).2 h1
      have h3 : (minimalSeq G.T m₁ mc Z m hm hmc).ef (ofs x (Pi.single c.1.2.2 ((G.S.L ^ c.1.1 : ℕ) : ℤ))) ∈
          (minimalSeq G.T m₁ mc Z m hm hmc).Ω (c.1.1 + 1) := h2
      rw [G.minSeq_end_ef hm hmc Z c] at h3
      exact h3⟩

end WGrid

end GridMaps
end CoreLean
