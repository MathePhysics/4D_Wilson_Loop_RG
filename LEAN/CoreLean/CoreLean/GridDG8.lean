module

public import CoreLean.GridU5
public import CoreLean.GridDG7

@[expose] public section

/-! # `lem:derived-grid-maps`, DG6b: the layer configurations of the data on coarse boxes

The layer configuration of the data `M^j(U)` at a bond of `T^{(j)}` is the average `M^j(U)` there if the bond is a layer
bond, and `1` otherwise (`layerConfig_layerData`). The averages agree on coarse boxes about corresponding sites
(`Mpow_agree`), and the layer bonds at equal offsets correspond (`WGrid.isLayerBond_ofs_iff`), so the layer
configurations agree on the boxes (`WGrid.layerConfig_agree`).
-/

open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies SequenceAverages LatticePaths RetainedSmallField SequenceIndex Blocks RetainedGauge
  RetainedUnit MultiscaleAverages

variable {N : ℕ}

/-- **The layer configuration of the data.** -/
lemma layerConfig_layerData (S : SeqDom) (U : Config N (SequenceAverages.N0 S)) {j : ℕ} (hj : j ≤ S.k)
    (μ : Fin 4) (z : Site (nn (hS S) S.mT S.k j)) :
    layerConfig S (layerData S U) j μ z =
      if IsLayerBond S (j, levelPoint S j z, μ) then
        Mpow (hS S) S.mT S.k (fun _ => True) (fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ => LogM (W : Matrix (Fin N) (Fin N) ℂ))
          U j μ z
      else 1 := by
  unfold layerConfig
  simp only
  split_ifs with h1
  · show Mpow (hS S) S.mT S.k (fun _ => True) _ U j μ (crd S j (levelPoint S j z)) = _
    rw [RetainedInteriorStraddling.levelCoordinates S hj]
  · rfl

namespace WGrid

variable (G : WGrid) {m₁ mc m : ℕ} (hm : m ≤ G.T.k) (hm' : m ≤ G.T'.k) (hmc : mc ≤ G.T.mT)
  (hmc' : mc ≤ G.T'.mT) (Z : Set (Tor (ellT G.T.L G.T.mT))) (Z' : Set (Tor (ellT G.T'.L G.T'.mT)))

/-- **The layer configurations of the data agree on coarse boxes** about sites over a site of `X` and its image. -/
theorem layerConfig_agree
    (hZX : G.T.ef ⁻¹' Z ⊆ G.X) (hZZ : G.T'.ef ⁻¹' Z' = G.τ.map '' (G.T.ef ⁻¹' Z))
    (hΩ : ∀ i, 1 ≤ i → i ≤ m → G.T'.ef ⁻¹' minimalDomain G.T' m₁ mc Z' i =
      G.τ.map '' (G.T.ef ⁻¹' minimalDomain G.T m₁ mc Z i))
    (hΩX : ∀ i, 1 ≤ i → i ≤ m → G.T.ef ⁻¹' minimalDomain G.T m₁ mc Z i ⊆ G.X)
    (U : Config N (SequenceAverages.N0 (minimalSeq G.T m₁ mc Z m hm hmc)))
    (U' : Config N (SequenceAverages.N0 (minimalSeq G.T' m₁ mc Z' m hm' hmc')))
    {j : ℕ} (hjM : j ≤ G.T.mM + G.n + 1) (hjk : j ≤ G.T.k) (hjk' : j ≤ G.T'.k)
    {x₀ : Site (SequenceAverages.N0 G.T)} (hx₀ : x₀ ∈ G.X)
    {y : Site (nn (SequenceAverages.hS (minimalSeq G.T m₁ mc Z m hm hmc)) (minimalSeq G.T m₁ mc Z m hm hmc).mT
      (minimalSeq G.T m₁ mc Z m hm hmc).k j)}
    {y' : Site (nn (SequenceAverages.hS (minimalSeq G.T' m₁ mc Z' m hm' hmc')) (minimalSeq G.T' m₁ mc Z' m hm' hmc').mT
      (minimalSeq G.T' m₁ mc Z' m hm' hmc').k j)}
    (hy : upN (SequenceAverages.hS (minimalSeq G.T m₁ mc Z m hm hmc)) (minimalSeq G.T m₁ mc Z m hm hmc).mT
      (minimalSeq G.T m₁ mc Z m hm hmc).k j y = x₀)
    (hy' : upN (SequenceAverages.hS (minimalSeq G.T' m₁ mc Z' m hm' hmc')) (minimalSeq G.T' m₁ mc Z' m hm' hmc').mT
      (minimalSeq G.T' m₁ mc Z' m hm' hmc').k j y' = G.τ.map x₀)
    {R : ℕ} (hRs : 2 * (G.S.L ^ j * (R + 1)) < SequenceAverages.N0 G.T)
    (hRs' : 2 * (G.S.L ^ j * (R + 1)) < SequenceAverages.N0 G.T')
    (hA : AgreeP G.τ.σ U U' x₀ (G.τ.map x₀) (radL (SequenceAverages.hS (minimalSeq G.T m₁ mc Z m hm hmc)) j R)) :
    AgreeP G.τ.σ (layerConfig (minimalSeq G.T m₁ mc Z m hm hmc) (layerData (minimalSeq G.T m₁ mc Z m hm hmc) U) j)
      (layerConfig (minimalSeq G.T' m₁ mc Z' m hm' hmc') (layerData (minimalSeq G.T' m₁ mc Z' m hm' hmc') U') j)
      y y' R := by
  intro v hv μ
  rw [layerConfig_layerData _ U' hjk', layerConfig_layerData _ U hjk]
  -- the averages agree
  have hM := Mpow_agreeP₂ (σ := G.τ.σ) (SequenceAverages.hS (minimalSeq G.T m₁ mc Z m hm hmc))
    (SequenceAverages.hS (minimalSeq G.T' m₁ mc Z' m hm' hmc')) G.hS_eq (fun _ => True)
    (fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U U' j hjk hjk' y y' R
    (by rw [hy, hy']; exact hA) v hv μ
  -- the layer bonds correspond
  have hL : (2 * SequenceAverages.hS (minimalSeq G.T m₁ mc Z m hm hmc) + 1) = G.S.L := by
    show 2 * ((G.S.L - 1) / 2) + 1 = G.S.L
    have := G.S.L_odd
    obtain ⟨r, hr⟩ := this
    omega
  set w : Fin 4 → ℤ := fun σ => ((G.S.L ^ j : ℕ) : ℤ) * v σ with hw_def
  have hL' : (2 * SequenceAverages.hS (minimalSeq G.T' m₁ mc Z' m hm' hmc') + 1) = G.S.L := by
    rw [show SequenceAverages.hS (minimalSeq G.T' m₁ mc Z' m hm' hmc') = SequenceAverages.hS (minimalSeq G.T m₁ mc Z m hm hmc) from G.hS_eq, hL]
  have hu : upN (SequenceAverages.hS (minimalSeq G.T m₁ mc Z m hm hmc)) (minimalSeq G.T m₁ mc Z m hm hmc).mT (minimalSeq G.T m₁ mc Z m hm hmc).k j (ofs y v) =
      ofs (upN (SequenceAverages.hS (minimalSeq G.T m₁ mc Z m hm hmc)) (minimalSeq G.T m₁ mc Z m hm hmc).mT (minimalSeq G.T m₁ mc Z m hm hmc).k j y) w := by
    rw [upN_ofs (SequenceAverages.hS (minimalSeq G.T m₁ mc Z m hm hmc)) (minimalSeq G.T m₁ mc Z m hm hmc).mT (minimalSeq G.T m₁ mc Z m hm hmc).k j hjk y v]
    all_goals rw [hL]
  have hu' : upN (SequenceAverages.hS (minimalSeq G.T' m₁ mc Z' m hm' hmc')) (minimalSeq G.T' m₁ mc Z' m hm' hmc').mT (minimalSeq G.T' m₁ mc Z' m hm' hmc').k j (ofs y' (v ∘ G.τ.σ.symm)) =
      ofs (upN (SequenceAverages.hS (minimalSeq G.T' m₁ mc Z' m hm' hmc')) (minimalSeq G.T' m₁ mc Z' m hm' hmc').mT (minimalSeq G.T' m₁ mc Z' m hm' hmc').k j y') (w ∘ G.τ.σ.symm) := by
    rw [upN_ofs (SequenceAverages.hS (minimalSeq G.T' m₁ mc Z' m hm' hmc')) (minimalSeq G.T' m₁ mc Z' m hm' hmc').mT (minimalSeq G.T' m₁ mc Z' m hm' hmc').k j hjk' y' (v ∘ G.τ.σ.symm)]
    all_goals first | (rw [hL']; done) | (rw [hL']; rfl)
  have hpt : levelPoint (minimalSeq G.T m₁ mc Z m hm hmc) j (ofs y v) = (minimalSeq G.T m₁ mc Z m hm hmc).ef (ofs x₀ w) :=
    (levelPoint_eq_ef (minimalSeq G.T m₁ mc Z m hm hmc) hjk (ofs y v)).trans ((congrArg (minimalSeq G.T m₁ mc Z m hm hmc).ef hu).trans (congrArg (fun t => (minimalSeq G.T m₁ mc Z m hm hmc).ef (ofs t w)) hy))
  have hpt' : levelPoint (minimalSeq G.T' m₁ mc Z' m hm' hmc') j (ofs y' (v ∘ G.τ.σ.symm)) = (minimalSeq G.T' m₁ mc Z' m hm' hmc').ef (ofs (G.τ.map x₀) (w ∘ G.τ.σ.symm)) :=
    (levelPoint_eq_ef (minimalSeq G.T' m₁ mc Z' m hm' hmc') hjk' (ofs y' (v ∘ G.τ.σ.symm))).trans
      ((congrArg (minimalSeq G.T' m₁ mc Z' m hm' hmc').ef hu').trans (congrArg (fun t => (minimalSeq G.T' m₁ mc Z' m hm' hmc').ef (ofs t (w ∘ G.τ.σ.symm))) hy'))
  have hLj' : ((G.S.L ^ j : ℕ) : ℤ) = (G.S.L : ℤ) ^ j := by push_cast; rfl
  have hP0 : (0 : ℤ) ≤ (G.S.L : ℤ) ^ j := by positivity
  have hsmall : ∀ u : Fin 4 → ℤ, (∀ i, |u i| ≤ (G.S.L : ℤ) ^ j * ((R : ℤ) + 1)) →
      (∀ i, 2 * |u i| < (SequenceAverages.N0 G.T : ℤ)) ∧ (∀ i, 2 * |u i| < (SequenceAverages.N0 G.T' : ℤ)) :=
    fun u hu => ⟨fun i => by
        have h1 := hu i
        have h2 : ((2 * (G.S.L ^ j * (R + 1)) : ℕ) : ℤ) < SequenceAverages.N0 G.T := by exact_mod_cast hRs
        push_cast at h2; linarith,
      fun i => by
        have h1 := hu i
        have h2 : ((2 * (G.S.L ^ j * (R + 1)) : ℕ) : ℤ) < SequenceAverages.N0 G.T' := by exact_mod_cast hRs'
        push_cast at h2; linarith⟩
  have hw1 : ∀ i, |w i| ≤ (G.S.L : ℤ) ^ j * ((R : ℤ) + 1) := fun i => by
    rw [hw_def]
    simp only
    rw [abs_mul, hLj', abs_of_nonneg hP0]
    have h1 := hv i
    calc (G.S.L : ℤ) ^ j * |v i| ≤ (G.S.L : ℤ) ^ j * (R : ℤ) := mul_le_mul_of_nonneg_left h1 hP0
      _ ≤ _ := by nlinarith
  have hw2 : ∀ i, |((w + Pi.single μ ((G.S.L ^ j : ℕ) : ℤ) : Fin 4 → ℤ)) i| ≤
      (G.S.L : ℤ) ^ j * ((R : ℤ) + 1) := fun i => by
    have h1 := hv i
    by_cases hi : i = μ
    · subst hi
      simp only [Pi.add_apply, Pi.single_eq_same, hw_def]
      rw [hLj']
      calc |(G.S.L : ℤ) ^ j * v i + (G.S.L : ℤ) ^ j| ≤ |(G.S.L : ℤ) ^ j * v i| + |(G.S.L : ℤ) ^ j| :=
            abs_add_le _ _
        _ = (G.S.L : ℤ) ^ j * |v i| + (G.S.L : ℤ) ^ j := by rw [abs_mul, abs_of_nonneg hP0]
        _ ≤ (G.S.L : ℤ) ^ j * (R : ℤ) + (G.S.L : ℤ) ^ j := by
            have := mul_le_mul_of_nonneg_left h1 hP0; linarith
        _ = _ := by ring
    · simp only [Pi.add_apply, Pi.single_eq_of_ne hi, add_zero, hw_def]
      rw [abs_mul, hLj', abs_of_nonneg hP0]
      calc (G.S.L : ℤ) ^ j * |v i| ≤ (G.S.L : ℤ) ^ j * (R : ℤ) := mul_le_mul_of_nonneg_left h1 hP0
        _ ≤ _ := by nlinarith
  obtain ⟨hs1, hs1'⟩ := hsmall w hw1
  obtain ⟨hs2, hs2'⟩ := hsmall _ hw2
  have hiff := G.isLayerBond_ofs_iff hm hm' hmc hmc' Z Z' hZX hZZ hΩ hΩX hx₀ hjM hjk hjk' μ hs1 hs1' hs2 hs2'
  rw [← hpt, ← hpt'] at hiff
  by_cases h : IsLayerBond (minimalSeq G.T m₁ mc Z m hm hmc) (j, levelPoint (minimalSeq G.T m₁ mc Z m hm hmc) j
      (ofs y v), μ)
  · rw [if_pos h, if_pos (hiff.1 h)]
    exact hM
  · rw [if_neg h, if_neg (fun h' => h (hiff.2 h'))]

end WGrid

end GridMaps
end CoreLean
