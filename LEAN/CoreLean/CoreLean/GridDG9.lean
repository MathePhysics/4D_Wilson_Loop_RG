module

public import CoreLean.GridDG8

@[expose] public section

/-! # `lem:derived-grid-maps`, DG6c: the data at the levels on coarse boxes

The layer bonds at the points of the coarse sites at equal offsets from sites over `x₀ ∈ X` and `τx₀` correspond
(`WGrid.isLayerBond_level_iff`). The data at the level `j + 1` are the layer configuration at the layer bonds and the
relative average of the layer configuration of the level `j` elsewhere (`dataAtLevel_succ`), so they agree on coarse
boxes (`WGrid.dataAtLevel_agree`, from `WGrid.layerConfig_agree` and `Mcfg_agree`).
-/

open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies SequenceAverages LatticePaths RetainedSmallField SequenceIndex Blocks RetainedGauge
  RetainedUnit MultiscaleAverages RetainedVariational

variable {N : ℕ}

/-- `Mcfg_agreeP` for two values of `h` known to be equal. -/
lemma Mcfg_agreeP₂ {σ : Equiv.Perm (Fin 4)} (hh hh' : ℕ) (hhh : hh' = hh) {m k m' k' : ℕ} (inN : (Matrix (Fin N) (Fin N) ℂ)ˣ → Prop)
    (log : (Matrix (Fin N) (Fin N) ℂ)ˣ → Matrix (Fin N) (Fin N) ℂ) {j : ℕ} (hj : j < k) (hj' : j < k')
    {V : Config N (nn hh m k j)} {V' : Config N (nn hh' m' k' j)} {y : Site (nn hh m k (j + 1))}
    {y' : Site (nn hh' m' k' (j + 1))} {R R' : ℕ} (hA : AgreeP σ V V' (up hh m k j y) (up hh' m' k' j y') R)
    (hR : (2 * hh + 1) * R' + 5 * hh + (2 * hh + 1) + 1 ≤ R) :
    AgreeP σ (Mcfg hh m k inN log j V) (Mcfg hh' m' k' inN log j V') y y' R' := by
  subst hh'
  exact Mcfg_agreeP hh inN log hj hj' hA hR

/-- **The data at the level `j + 1`**: the layer configuration at the layer bonds, the relative average of the layer
configuration of the level `j` elsewhere. -/
lemma dataAtLevel_succ (S : SeqDom) (V : LBond S → (Matrix (Fin N) (Fin N) ℂ)ˣ) (j : ℕ) (μ : Fin 4)
    (x : Site (nn (hS S) S.mT S.k (j + 1))) :
    dataAtLevel S V (j + 1) μ x =
      if IsLayerBond S (j + 1, levelPoint S (j + 1) x, μ) then layerConfig S V (j + 1) μ x
      else Mcfg (hS S) S.mT S.k (fun _ => True)
        (fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ => LogM (W : Matrix (Fin N) (Fin N) ℂ)) j (layerConfig S V j) μ x := by
  unfold dataAtLevel layerConfig
  simp only
  split_ifs <;> rfl

namespace WGrid

variable (G : WGrid) {m₁ mc m : ℕ} (hm : m ≤ G.T.k) (hm' : m ≤ G.T'.k) (hmc : mc ≤ G.T.mT)
  (hmc' : mc ≤ G.T'.mT) (Z : Set (Tor (ellT G.T.L G.T.mT))) (Z' : Set (Tor (ellT G.T'.L G.T'.mT)))

/-- **The layer bonds at the points of corresponding offset coarse sites correspond.** -/
theorem isLayerBond_level_iff
    (hZX : G.T.ef ⁻¹' Z ⊆ G.X) (hZZ : G.T'.ef ⁻¹' Z' = G.τ.map '' (G.T.ef ⁻¹' Z))
    (hΩ : ∀ i, 1 ≤ i → i ≤ m → G.T'.ef ⁻¹' minimalDomain G.T' m₁ mc Z' i =
      G.τ.map '' (G.T.ef ⁻¹' minimalDomain G.T m₁ mc Z i))
    (hΩX : ∀ i, 1 ≤ i → i ≤ m → G.T.ef ⁻¹' minimalDomain G.T m₁ mc Z i ⊆ G.X)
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
    {v : Fin 4 → ℤ} (hv : ∀ i, |v i| ≤ (R : ℤ)) (μ : Fin 4) :
    IsLayerBond (minimalSeq G.T m₁ mc Z m hm hmc) (j, levelPoint (minimalSeq G.T m₁ mc Z m hm hmc) j (ofs y v), μ) ↔
      IsLayerBond (minimalSeq G.T' m₁ mc Z' m hm' hmc') (j, levelPoint (minimalSeq G.T' m₁ mc Z' m hm' hmc') j (ofs y' (v ∘ G.τ.σ.symm)), G.τ.σ μ) := by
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
  exact hiff

end WGrid

namespace WGrid

variable (G : WGrid) {m₁ mc m : ℕ} (hm : m ≤ G.T.k) (hm' : m ≤ G.T'.k) (hmc : mc ≤ G.T.mT)
  (hmc' : mc ≤ G.T'.mT) (Z : Set (Tor (ellT G.T.L G.T.mT))) (Z' : Set (Tor (ellT G.T'.L G.T'.mT)))

/-- **The data at the levels agree on coarse boxes** about sites over a site of `X` and its image. -/
theorem dataAtLevel_agree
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
    (hRs₁ : 2 * (G.S.L ^ (j - 1) * ((2 * SequenceAverages.hS (minimalSeq G.T m₁ mc Z m hm hmc) + 1) * R +
      5 * SequenceAverages.hS (minimalSeq G.T m₁ mc Z m hm hmc) +
      (2 * SequenceAverages.hS (minimalSeq G.T m₁ mc Z m hm hmc) + 1) + 1 + 1)) < SequenceAverages.N0 G.T)
    (hRs₁' : 2 * (G.S.L ^ (j - 1) * ((2 * SequenceAverages.hS (minimalSeq G.T m₁ mc Z m hm hmc) + 1) * R +
      5 * SequenceAverages.hS (minimalSeq G.T m₁ mc Z m hm hmc) +
      (2 * SequenceAverages.hS (minimalSeq G.T m₁ mc Z m hm hmc) + 1) + 1 + 1)) < SequenceAverages.N0 G.T')
    (hA : AgreeP G.τ.σ U U' x₀ (G.τ.map x₀) (radL (SequenceAverages.hS (minimalSeq G.T m₁ mc Z m hm hmc)) j R)) :
    AgreeP G.τ.σ (dataAtLevel (minimalSeq G.T m₁ mc Z m hm hmc) (layerData (minimalSeq G.T m₁ mc Z m hm hmc) U) j)
      (dataAtLevel (minimalSeq G.T' m₁ mc Z' m hm' hmc') (layerData (minimalSeq G.T' m₁ mc Z' m hm' hmc') U') j)
      y y' R := by
  cases j with
  | zero =>
    exact G.layerConfig_agree hm hm' hmc hmc' Z Z' hZX hZZ hΩ hΩX U U' hjM hjk hjk' hx₀ hy hy' hRs hRs' hA
  | succ i =>
    intro v hv μ
    rw [dataAtLevel_succ, dataAtLevel_succ]
    have hiff := G.isLayerBond_level_iff hm hm' hmc hmc' Z Z' hZX hZZ hΩ hΩX hjM hjk hjk' hx₀ hy hy' hRs hRs' hv μ
    by_cases h : IsLayerBond (minimalSeq G.T m₁ mc Z m hm hmc)
        (i + 1, levelPoint (minimalSeq G.T m₁ mc Z m hm hmc) (i + 1) (ofs y v), μ)
    · rw [if_pos h, if_pos (hiff.1 h)]
      exact G.layerConfig_agree hm hm' hmc hmc' Z Z' hZX hZZ hΩ hΩX U U' hjM hjk hjk' hx₀ hy hy' hRs hRs' hA v hv μ
    · rw [if_neg h, if_neg (fun h' => h (hiff.2 h'))]
      simp only [Nat.add_sub_cancel] at hRs₁ hRs₁'
      have hA1 := G.layerConfig_agree hm hm' hmc hmc' Z Z' hZX hZZ hΩ hΩX U U' (j := i) (by omega) (by omega)
        (by omega) hx₀ hy hy' hRs₁ hRs₁' hA
      exact Mcfg_agreeP₂ _ _ G.hS_eq _ _ hjk hjk' hA1 le_rfl v hv μ

end WGrid

end GridMaps
end CoreLean
