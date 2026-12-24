module

public import CoreLean.GridDG12

@[expose] public section

/-! # `lem:derived-grid-maps`, DG6e: the currents and the plaquettes at offsets

The current `J(U) = D^*_UF(U)` at a bond reads the plaquettes at its first end and at the first end shifted back by
`e_ν`, and the bond at the first end (`current_agree`, radius `4`). The plaquettes of `W` at offsets from a site of `X`
correspond to those of `τ(W)` at the same offsets from its image (`WGrid.plaqIn_ofs_map`).
-/

open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies SequenceAverages LatticePaths RetainedSmallField SequenceIndex Blocks RetainedGauge
  RetainedUnit MultiscaleAverages RetainedVariational SequenceOperators

variable {N : ℕ}

/-- **The currents of configurations agreeing on the boxes of the radius `4` agree.** -/
lemma current_agree [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (a : ℂ) {n n' : ℕ} [NeZero n] [NeZero n']
    {U : Config N n} {U' : Config N n'} {y : Site n} {y' : Site n'} (h : AgreeOn U U' y y' 4) (μ : Fin 4) :
    current a hG U' μ y' = current a hG U μ y := by
  unfold current Ds2 Dbw curv
  refine Finset.sum_congr rfl fun ν _ => ?_
  split_ifs
  · have hv := val_agree h 0 (fun i => by simp) ν false
    rw [GridMaps.ofs_zero, GridMaps.ofs_zero] at hv
    have hp1 := plaq_agree (h.mono (by norm_num : 3 ≤ 4)) ν μ
    have hsh := h.shift (Pi.single ν (-1)) 3 (fun i => by
      by_cases hi : i = ν
      · subst hi; simp
      · simp [Pi.single_eq_of_ne hi])
    have hp2 := plaq_agree hsh ν μ
    rw [sub_unit_eq_ofs, sub_unit_eq_ofs, hv, hp1, hp2]
  · rfl

/-- **The currents of configurations agreeing along `σ` on the boxes of the radius `4` agree.** -/
lemma current_agreeP [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (a : ℂ) {σ : Equiv.Perm (Fin 4)} {n n' : ℕ}
    [NeZero n] [NeZero n'] {U : Config N n} {U' : Config N n'} {y : Site n} {y' : Site n'}
    (h : AgreeP σ U U' y y' 4) (μ : Fin 4) : current a hG U' (σ μ) y' = current a hG U μ y :=
  (current_agree hG a h.toOn (σ μ)).trans (current_dirP a σ hG U μ y)

namespace WGrid

variable (G : WGrid) {W : Set (Site (SequenceAverages.N0 G.T))} (hW : W ⊆ G.X)

include hW in
/-- Offsets of size at most `3` from a site of `X`. -/
lemma ofs_mem_iff3 {x : Site (SequenceAverages.N0 G.T)} (hx : x ∈ G.X) (u : Fin 4 → ℤ) (hu : ∀ i, |u i| ≤ 3) :
    ofs x u ∈ W ↔ ofs (G.τ.map x) (u ∘ G.τ.σ.symm) ∈ G.τ.map '' W := by
  have h40 := G.N0_gt
  have hs : ∀ i, 2 * |u i| < (SequenceAverages.N0 G.T : ℤ) := fun i => by
    have := hu i; have : (40 : ℤ) < SequenceAverages.N0 G.T := by exact_mod_cast h40.1
    linarith
  have hs' : ∀ i, 2 * |u i| < (SequenceAverages.N0 G.T' : ℤ) := fun i => by
    have := hu i; have : (40 : ℤ) < SequenceAverages.N0 G.T' := by exact_mod_cast h40.2
    linarith
  exact (G.τ.ofs_mem_image_iff hW hx hs hs').symm

include hW in
/-- **The plaquettes of `W` at offsets from a site of `X` correspond to those of `τ(W)`.** -/
lemma plaqIn_ofs_map {x : Site (SequenceAverages.N0 G.T)} (hx : x ∈ G.X) {w : Fin 4 → ℤ} (hw : ∀ i, |w i| ≤ 1)
    (μ ν : Fin 4) : PlaqIn W μ ν (ofs x w) ↔
      PlaqIn (G.τ.map '' W) (G.τ.σ μ) (G.τ.σ ν) (ofs (G.τ.map x) (w ∘ G.τ.σ.symm)) := by
  have e1 : ∀ {M : ℕ} [NeZero M] (y : Site M) (κ : Fin 4), ofs y w + unit M κ = ofs y (w + Pi.single κ 1) :=
    fun y κ => by rw [ofs_add_single, one_smul]
  have e2 : ∀ {M : ℕ} [NeZero M] (y : Site M), ofs y w + unit M μ + unit M ν =
      ofs y (w + Pi.single μ 1 + Pi.single ν 1) := fun y => by rw [ofs_add_single, ofs_add_single, one_smul, one_smul]
  have hc : ∀ (u : Fin 4 → ℤ) (κ : Fin 4),
      (u + Pi.single κ 1) ∘ G.τ.σ.symm = u ∘ G.τ.σ.symm + Pi.single (G.τ.σ κ) 1 :=
    fun u κ => congrArg (u ∘ G.τ.σ.symm + ·) (single_comp_symm G.τ.σ κ 1)
  have e1' : ∀ {M : ℕ} [NeZero M] (y : Site M) (κ : Fin 4),
      ofs y (w ∘ G.τ.σ.symm) + unit M (G.τ.σ κ) = ofs y ((w + Pi.single κ 1) ∘ G.τ.σ.symm) :=
    fun y κ => by rw [hc, ofs_add_single, one_smul]
  have e2' : ∀ {M : ℕ} [NeZero M] (y : Site M), ofs y (w ∘ G.τ.σ.symm) + unit M (G.τ.σ μ) + unit M (G.τ.σ ν) =
      ofs y ((w + Pi.single μ 1 + Pi.single ν 1) ∘ G.τ.σ.symm) := fun y => by
    rw [hc, hc, ofs_add_single, ofs_add_single, one_smul, one_smul]
  have hb : ∀ u : Fin 4 → ℤ, (∀ i, |u i| ≤ 3) → (ofs x u ∈ W ↔ ofs (G.τ.map x) (u ∘ G.τ.σ.symm) ∈ G.τ.map '' W) :=
    G.ofs_mem_iff3 hW hx
  have hsi : ∀ (κ i : Fin 4), |(Pi.single κ (1 : ℤ) : Fin 4 → ℤ) i| ≤ 1 := fun κ i => by
    by_cases h : i = κ
    · subst h; simp
    · simp [Pi.single_eq_of_ne h]
  have b1 : ∀ κ i, |((w + Pi.single κ 1 : Fin 4 → ℤ)) i| ≤ 3 := fun κ i => by
    simp only [Pi.add_apply]
    calc _ ≤ |w i| + |(Pi.single κ (1 : ℤ) : Fin 4 → ℤ) i| := abs_add_le _ _
      _ ≤ 1 + 1 := add_le_add (hw i) (hsi κ i)
      _ ≤ 3 := by norm_num
  have b2 : ∀ i, |((w + Pi.single μ 1 + Pi.single ν 1 : Fin 4 → ℤ)) i| ≤ 3 := fun i => by
    simp only [Pi.add_apply]
    calc _ ≤ |w i + (Pi.single μ (1 : ℤ) : Fin 4 → ℤ) i| + |(Pi.single ν (1 : ℤ) : Fin 4 → ℤ) i| := abs_add_le _ _
      _ ≤ (|w i| + |(Pi.single μ (1 : ℤ) : Fin 4 → ℤ) i|) + 1 := add_le_add (abs_add_le _ _) (hsi ν i)
      _ ≤ (1 + 1) + 1 := by linarith [hw i, hsi μ i]
      _ ≤ 3 := by norm_num
  have b0 : ∀ i, |w i| ≤ 3 := fun i => (hw i).trans (by norm_num)
  unfold PlaqIn
  rw [e2 x, e1 x μ, e1 x ν, e2' (G.τ.map x), e1' (G.τ.map x) μ, e1' (G.τ.map x) ν, hb _ b0, hb _ (b1 μ), hb _ (b1 ν), hb _ b2]

end WGrid

end GridMaps
end CoreLean
