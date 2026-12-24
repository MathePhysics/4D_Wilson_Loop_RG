module

public import CoreLean.GridCellsMeet
public import CoreLean.GridDG5

@[expose] public section

/-! # `lem:derived-grid-maps`, DG6a: the minimal sequences at offsets from the sites of `X`

The domains `Ω_i(Z)`, `i ≥ 1`, lie in `Z` (`minimalDomain_subset_X`). A point at a small offset from a site of `X` lies in a
domain of the minimal sequence of `Z` iff the point at the same offset from the image lies in that of `Z'`
(`WGrid.minSeq_Ω_ofs_iff`): inside `X` this is `WGrid.minSeq_Ω_iff`, and outside `X` both points lie outside `Z`, resp.
`Z'` (`GridMap.ofs_mem_image_iff`), hence in `Ω_0` only. A fine site at an offset is on the lattice `T^{(j)}` iff its
image offset is (`WGrid.inLat_ofs_iff`), and so the layer bonds at offsets correspond (`WGrid.isLayerBond_ofs_iff`).
-/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies SequenceAverages LatticePaths RetainedSmallField SequenceIndex Blocks

namespace WGrid

variable (G : WGrid) {m₁ mc m : ℕ} (hm : m ≤ G.T.k) (hm' : m ≤ G.T'.k) (hmc : mc ≤ G.T.mT)
  (hmc' : mc ≤ G.T'.mT) (Z : Set (Tor (ellT G.T.L G.T.mT))) (Z' : Set (Tor (ellT G.T'.L G.T'.mT)))

/-- **Domain membership at offsets from a site of `X`.** -/
theorem minSeq_Ω_ofs_iff
    (hZX : G.T.ef ⁻¹' Z ⊆ G.X) (hZZ : G.T'.ef ⁻¹' Z' = G.τ.map '' (G.T.ef ⁻¹' Z))
    (hΩ : ∀ i, 1 ≤ i → i ≤ m → G.T'.ef ⁻¹' minimalDomain G.T' m₁ mc Z' i =
      G.τ.map '' (G.T.ef ⁻¹' minimalDomain G.T m₁ mc Z i))
    (hΩX : ∀ i, 1 ≤ i → i ≤ m → G.T.ef ⁻¹' minimalDomain G.T m₁ mc Z i ⊆ G.X)
    {x₀ : Site (SequenceAverages.N0 G.T)} (hx₀ : x₀ ∈ G.X) {w : Fin 4 → ℤ}
    (hw : ∀ i, 2 * |w i| < (SequenceAverages.N0 G.T : ℤ)) (hw' : ∀ i, 2 * |w i| < (SequenceAverages.N0 G.T' : ℤ))
    (i : ℕ) :
    G.T.ef (ofs x₀ w) ∈ (minimalSeq G.T m₁ mc Z m hm hmc).Ω i ↔
      G.T'.ef (ofs (G.τ.map x₀) (w ∘ G.τ.σ.symm)) ∈ (minimalSeq G.T' m₁ mc Z' m hm' hmc').Ω i := by
  by_cases hin : ofs x₀ w ∈ G.X
  · rw [← G.τ.map_ofs hx₀ hin hw hw']
    exact G.minSeq_Ω_iff hm hm' hmc hmc' Z Z' hΩ hΩX hin i
  · rcases Nat.eq_zero_or_pos i with rfl | hi0
    · rw [(minimalSeq G.T m₁ mc Z m hm hmc).Ω_zero, (minimalSeq G.T' m₁ mc Z' m hm' hmc').Ω_zero]
      exact ⟨fun _ => Set.mem_univ _, fun _ => Set.mem_univ _⟩
    -- outside `X`, the points lie outside `Z` and `Z'`
    have hsub : (minimalSeq G.T m₁ mc Z m hm hmc).Ω i ⊆ Z := by
      by_cases him : i ≤ m
      · rw [minimalSeq_Ω hm hmc him]; exact CoreLean.RetainedSmallField.minimalDomain_subset_X G.T m₁ mc Z i hi0
      · rw [minimalSeq_Ω_of_lt hm hmc (by omega)]; exact Set.empty_subset _
    have hsub' : (minimalSeq G.T' m₁ mc Z' m hm' hmc').Ω i ⊆ Z' := by
      by_cases him : i ≤ m
      · rw [minimalSeq_Ω hm' hmc' him]; exact CoreLean.RetainedSmallField.minimalDomain_subset_X G.T' m₁ mc Z' i hi0
      · rw [minimalSeq_Ω_of_lt hm' hmc' (by omega)]; exact Set.empty_subset _
    constructor
    · intro h
      exact absurd (hZX (hsub h)) hin
    · intro h
      have h1 : ofs (G.τ.map x₀) (w ∘ G.τ.σ.symm) ∈ G.T'.ef ⁻¹' Z' := hsub' h
      rw [hZZ] at h1
      exact absurd (hZX ((G.τ.ofs_mem_image_iff hZX hx₀ hw hw').1 h1)) hin

/-- **A site at an offset from a site of `X` is on the lattice of the scale `j ≤ m_w + n + 1` iff the image offset
is.** -/
theorem inLat_ofs_iff {j : ℕ} (hjM : j ≤ G.T.mM + G.n + 1) (hjk : j ≤ G.T.k) (hjk' : j ≤ G.T'.k)
    {x₀ : Site (SequenceAverages.N0 G.T)} (hx₀ : x₀ ∈ G.X) (w : Fin 4 → ℤ) :
    InLat G.T.L j (ofs x₀ w) ↔ InLat G.T'.L j (ofs (G.τ.map x₀) (w ∘ G.τ.σ.symm)) := by
  have hdN : G.T.L ^ j ∣ SequenceAverages.N0 G.T := by
    rw [SequenceAverages.N0_eq]
    exact Dvd.dvd.mul_left (pow_dvd_pow _ (by omega)) _
  have hdN' : G.T.L ^ j ∣ SequenceAverages.N0 G.T' := by
    rw [SequenceAverages.N0_eq, show G.T'.L = G.T.L from G.hL]
    exact Dvd.dvd.mul_left (pow_dvd_pow _ (by omega)) _
  have key : ∀ μ, IsMul (G.T.L ^ j) (ofs x₀ w μ) ↔ IsMul (G.T.L ^ j) (ofs (G.τ.map x₀) (w ∘ G.τ.σ.symm) (G.τ.σ μ)) := by
    intro μ
    have e : ofs (G.τ.map x₀) (w ∘ G.τ.σ.symm) (G.τ.σ μ) = G.τ.map x₀ (G.τ.σ μ) + ((w μ : ℤ) : ZMod _) := by
      show G.τ.map x₀ (G.τ.σ μ) + ((w (G.τ.σ.symm (G.τ.σ μ)) : ℤ) : ZMod _) = _
      rw [Equiv.symm_apply_apply]
    rw [e]
    rw [isMul_iff_dvd hdN, isMul_iff_dvd hdN']
    have h1 := val_add_intCast_modEq hdN (x₀ μ) (w μ)
    have h2 := val_add_intCast_modEq hdN' (G.τ.map x₀ (G.τ.σ μ)) (w μ)
    have h3 := G.τ.val_modEq (pow_dvd_pow _ hjM) hdN hdN' hx₀ μ
    exact Int.ModEq.dvd_iff (h1.trans ((h3.symm.add_right _).trans h2.symm))
  have hL : G.T'.L = G.T.L := G.hL
  constructor
  · intro h μ'
    obtain ⟨μ, rfl⟩ := G.τ.σ.surjective μ'
    rw [hL]
    exact (key μ).1 (h μ)
  · intro h μ
    have := h (G.τ.σ μ)
    rw [hL] at this
    exact (key μ).2 this

end WGrid

namespace WGrid

variable (G : WGrid) {m₁ mc m : ℕ} (hm : m ≤ G.T.k) (hm' : m ≤ G.T'.k) (hmc : mc ≤ G.T.mT)
  (hmc' : mc ≤ G.T'.mT) (Z : Set (Tor (ellT G.T.L G.T.mT))) (Z' : Set (Tor (ellT G.T'.L G.T'.mT)))

/-- **The layer bonds at equal offsets from a site of `X` and from its image correspond.** -/
theorem isLayerBond_ofs_iff
    (hZX : G.T.ef ⁻¹' Z ⊆ G.X) (hZZ : G.T'.ef ⁻¹' Z' = G.τ.map '' (G.T.ef ⁻¹' Z))
    (hΩ : ∀ i, 1 ≤ i → i ≤ m → G.T'.ef ⁻¹' minimalDomain G.T' m₁ mc Z' i =
      G.τ.map '' (G.T.ef ⁻¹' minimalDomain G.T m₁ mc Z i))
    (hΩX : ∀ i, 1 ≤ i → i ≤ m → G.T.ef ⁻¹' minimalDomain G.T m₁ mc Z i ⊆ G.X)
    {x₀ : Site (SequenceAverages.N0 G.T)} (hx₀ : x₀ ∈ G.X) {j : ℕ} (hjM : j ≤ G.T.mM + G.n + 1)
    (hjk : j ≤ G.T.k) (hjk' : j ≤ G.T'.k) {w : Fin 4 → ℤ} (μ : Fin 4)
    (hw : ∀ i, 2 * |w i| < (SequenceAverages.N0 G.T : ℤ)) (hw' : ∀ i, 2 * |w i| < (SequenceAverages.N0 G.T' : ℤ))
    (hwe : ∀ i, 2 * |((w + Pi.single μ ((G.S.L ^ j : ℕ) : ℤ) : Fin 4 → ℤ)) i| < (SequenceAverages.N0 G.T : ℤ))
    (hwe' : ∀ i, 2 * |((w + Pi.single μ ((G.S.L ^ j : ℕ) : ℤ) : Fin 4 → ℤ)) i| < (SequenceAverages.N0 G.T' : ℤ)) :
    IsLayerBond (minimalSeq G.T m₁ mc Z m hm hmc) (j, (minimalSeq G.T m₁ mc Z m hm hmc).ef (ofs x₀ w), μ) ↔
      IsLayerBond (minimalSeq G.T' m₁ mc Z' m hm' hmc') (j, (minimalSeq G.T' m₁ mc Z' m hm' hmc').ef (ofs (G.τ.map x₀) (w ∘ G.τ.σ.symm)), G.τ.σ μ) := by
  have hend : (minimalSeq G.T m₁ mc Z m hm hmc).ef (ofs x₀ (w + Pi.single μ ((G.S.L ^ j : ℕ) : ℤ))) =
      (minimalSeq G.T m₁ mc Z m hm hmc).ef (ofs x₀ w) + step (minimalSeq G.T m₁ mc Z m hm hmc) j μ := by
    exact (congrArg (minimalSeq G.T m₁ mc Z m hm hmc).ef (GridMaps.ofs_ofs x₀ w _).symm).trans (ef_ofs_single (minimalSeq G.T m₁ mc Z m hm hmc) (L := G.S.L) rfl _ _ _)
  have hcs : (w + Pi.single μ ((G.S.L ^ j : ℕ) : ℤ)) ∘ G.τ.σ.symm = w ∘ G.τ.σ.symm + Pi.single (G.τ.σ μ) ((G.S.L ^ j : ℕ) : ℤ) :=
    congrArg (w ∘ G.τ.σ.symm + ·) (single_comp_symm G.τ.σ μ _)
  have hend' : (minimalSeq G.T' m₁ mc Z' m hm' hmc').ef (ofs (G.τ.map x₀) ((w + Pi.single μ ((G.S.L ^ j : ℕ) : ℤ)) ∘ G.τ.σ.symm)) =
      (minimalSeq G.T' m₁ mc Z' m hm' hmc').ef (ofs (G.τ.map x₀) (w ∘ G.τ.σ.symm)) + step (minimalSeq G.T' m₁ mc Z' m hm' hmc') j (G.τ.σ μ) := by
    exact (congrArg (minimalSeq G.T' m₁ mc Z' m hm' hmc').ef ((congrArg (ofs (G.τ.map x₀)) hcs).trans (GridMaps.ofs_ofs (G.τ.map x₀) (w ∘ G.τ.σ.symm) _).symm)).trans
      (ef_ofs_single (minimalSeq G.T' m₁ mc Z' m hm' hmc') (L := G.S.L) G.hL _ _ _)
  have hΩ0 := G.minSeq_Ω_ofs_iff hm hm' hmc hmc' Z Z' hZX hZZ hΩ hΩX hx₀ hw hw'
  have hΩ1 := G.minSeq_Ω_ofs_iff hm hm' hmc hmc' Z Z' hZX hZZ hΩ hΩX hx₀ hwe hwe'
  have hTL : (minimalSeq G.T m₁ mc Z m hm hmc).ef (ofs x₀ w) ∈ (minimalSeq G.T m₁ mc Z m hm hmc).TL j ↔ (minimalSeq G.T' m₁ mc Z' m hm' hmc').ef (ofs (G.τ.map x₀) (w ∘ G.τ.σ.symm)) ∈ (minimalSeq G.T' m₁ mc Z' m hm' hmc').TL j := by
    rw [← inLat_iff (minimalSeq G.T m₁ mc Z m hm hmc).Lpos (SequenceAverages.N0_eq (minimalSeq G.T m₁ mc Z m hm hmc)),
      ← inLat_iff (minimalSeq G.T' m₁ mc Z' m hm' hmc').Lpos (SequenceAverages.N0_eq (minimalSeq G.T' m₁ mc Z' m hm' hmc'))]
    exact G.inLat_ofs_iff hjM hjk hjk' hx₀ w
  have hk : (minimalSeq G.T' m₁ mc Z' m hm' hmc').k = (minimalSeq G.T m₁ mc Z m hm hmc).k := G.hk
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨by rw [hk]; exact h1, hTL.1 h2, ?_, fun h => h4 ((hΩ0 _).2 h), fun h => h5 ?_⟩
    · rcases h3 with h | h
      · exact Or.inl ((hΩ0 _).1 h)
      · right
        have h' := (hΩ1 _).1 (hend ▸ h)
        exact hend' ▸ h'
    · have h' := (hΩ1 _).2 (hend' ▸ h)
      exact hend ▸ h'
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨by rw [← hk]; exact h1, hTL.2 h2, ?_, fun h => h4 ((hΩ0 _).1 h), fun h => h5 ?_⟩
    · rcases h3 with h | h
      · exact Or.inl ((hΩ0 _).2 h)
      · right
        have h' := (hΩ1 _).2 (hend' ▸ h)
        exact hend ▸ h'
    · have h' := (hΩ1 _).1 (hend ▸ h)
      exact hend' ▸ h'

end WGrid

end GridMaps
end CoreLean
