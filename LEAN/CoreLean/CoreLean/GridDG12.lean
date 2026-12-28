module

public import CoreLean.GridU17
public import CoreLean.PermCov
public import CoreLean.GridX0
public import CoreLean.GridDG11
public import CoreLean.GridDG4

@[expose] public section

/-! # `lem:derived-grid-maps`, DG6e: supported configurations under a grid map

For a support `W ⊂ X`, the configurations supported on `τ(W)` pull back to configurations supported on `W`
(`WGrid.pullSupp`), and the configurations supported on `W` push forward (`WGrid.pushSupp`, by the preimages of the
bonds); the two are inverse (`WGrid.pull_push`, `WGrid.push_pull`) and agree at corresponding bonds
(`WGrid.scv_push`).
-/

open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies SequenceAverages LatticePaths RetainedSmallField SequenceIndex Blocks RetainedGauge
  RetainedUnit MultiscaleAverages RetainedVariational SequenceOperators

variable {N : ℕ}

namespace WGrid

variable (G : WGrid)

/-- The unit step at a site of `X` whose neighbour lies in `X`. -/
lemma map_add_unit {x : Site (SequenceAverages.N0 G.T)} (hx : x ∈ G.X) {μ : Fin 4} (hx' : x + unit _ μ ∈ G.X) :
    G.τ.map (x + unit _ μ) = G.τ.map x + unit _ (G.τ.σ μ) := by
  have hw : ∀ i, 2 * |(Pi.single μ (1 : ℤ) : Fin 4 → ℤ) i| < (SequenceAverages.N0 G.T : ℤ) := fun i => by
    have := G.Lpow_n_lt
    have h1 : (1 : ℤ) ≤ ((G.S.L ^ G.n : ℕ) : ℤ) := by exact_mod_cast Nat.one_le_pow _ _ G.S.Lpos
    by_cases hi : i = μ
    · subst hi; simp; linarith
    · simp [Pi.single_eq_of_ne hi]; linarith
  have hw' : ∀ i, 2 * |(Pi.single μ (1 : ℤ) : Fin 4 → ℤ) i| < (SequenceAverages.N0 G.T' : ℤ) := fun i => by
    have := G.Lpow_n_lt'
    have h1 : (1 : ℤ) ≤ ((G.S.L ^ G.n : ℕ) : ℤ) := by exact_mod_cast Nat.one_le_pow _ _ G.S.Lpos
    by_cases hi : i = μ
    · subst hi; simp; linarith
    · simp [Pi.single_eq_of_ne hi]; linarith
  have e : ∀ {M : ℕ} [NeZero M] (κ : Fin 4) (y : Site M), ofs y (Pi.single κ 1) = y + unit M κ := fun κ y => by
    have := ofs_add_single y 0 κ 1
    rwa [zero_add, GridMaps.ofs_zero, one_smul] at this
  rw [← e μ] at hx'
  rw [← e μ, ← e (G.τ.σ μ), ← single_comp_symm G.τ.σ μ 1]
  exact G.τ.map_ofs hx hx' hw hw'

variable {W : Set (Site (SequenceAverages.N0 G.T))} (hW : W ⊆ G.X)

include hW in
/-- A bond of `W` has its image bond in `τ(W)`. -/
lemma bondsOf_map {μ : Fin 4} {x : Site (SequenceAverages.N0 G.T)} (hx : x ∈ bondsOf W μ) :
    G.τ.map x ∈ bondsOf (G.τ.map '' W) (G.τ.σ μ) :=
  ⟨⟨x, hx.1, rfl⟩, ⟨x + unit _ μ, hx.2, G.map_add_unit (hW hx.1) (hW hx.2)⟩⟩

include hW in
/-- A bond of `τ(W)` is the image of a bond of `W`. -/
lemma bondsOf_pre {μ : Fin 4} {y : Site (SequenceAverages.N0 G.T')}
    (hy : y ∈ bondsOf (G.τ.map '' W) (G.τ.σ μ)) : ∃ x ∈ bondsOf W μ, G.τ.map x = y := by
  obtain ⟨⟨x, hx, rfl⟩, ⟨x', hx', he⟩⟩ := hy
  refine ⟨x, ⟨hx, ?_⟩, rfl⟩
  -- `x' = x + e_μ`, the offsets being kept
  have hw : ∀ i, 2 * |(Pi.single μ (1 : ℤ) : Fin 4 → ℤ) i| < (SequenceAverages.N0 G.T : ℤ) := fun i => by
    have := G.Lpow_n_lt
    have h1 : (1 : ℤ) ≤ ((G.S.L ^ G.n : ℕ) : ℤ) := by exact_mod_cast Nat.one_le_pow _ _ G.S.Lpos
    by_cases hi : i = μ
    · subst hi; simp; linarith
    · simp [Pi.single_eq_of_ne hi]; linarith
  have hw' : ∀ i, 2 * |(Pi.single μ (1 : ℤ) : Fin 4 → ℤ) i| < (SequenceAverages.N0 G.T' : ℤ) := fun i => by
    have := G.Lpow_n_lt'
    have h1 : (1 : ℤ) ≤ ((G.S.L ^ G.n : ℕ) : ℤ) := by exact_mod_cast Nat.one_le_pow _ _ G.S.Lpos
    by_cases hi : i = μ
    · subst hi; simp; linarith
    · simp [Pi.single_eq_of_ne hi]; linarith
  have e : ∀ {M : ℕ} [NeZero M] (κ : Fin 4) (y : Site M), ofs y (Pi.single κ 1) = y + unit M κ := fun κ y => by
    have := ofs_add_single y 0 κ 1
    rwa [zero_add, GridMaps.ofs_zero, one_smul] at this
  have h := (G.τ.ofs_mem_image_iff hW (hW hx) hw hw').1 (by rw [single_comp_symm, e, ← he]; exact ⟨x', hx', rfl⟩)
  rwa [e] at h

include hW in
/-- A bond of `τ(W)` of the direction `μ'` is the image of a bond of `W` of the direction `σ⁻¹(μ')`. -/
lemma bondsOf_pre' {μ' : Fin 4} {y : Site (SequenceAverages.N0 G.T')} (hy : y ∈ bondsOf (G.τ.map '' W) μ') :
    ∃ x ∈ bondsOf W (G.τ.σ.symm μ'), G.τ.map x = y :=
  G.bondsOf_pre hW (by rw [Equiv.apply_symm_apply]; exact hy)

end WGrid

namespace WGrid

variable (G : WGrid) {W : Set (Site (SequenceAverages.N0 G.T))} (hW : W ⊆ G.X)

/-- **The pull-back of a configuration supported on `τ(W)`.** -/
def pullSupp (U' : SupportedConfig G.T' (G.τ.map '' W) N) : SupportedConfig G.T W N :=
  fun b => U' ⟨(G.τ.σ b.1.1, G.τ.map b.1.2), G.bondsOf_map hW b.2⟩

/-- **The push-forward of a configuration supported on `W`.** -/
def pushSupp (U : SupportedConfig G.T W N) : SupportedConfig G.T' (G.τ.map '' W) N :=
  fun b' => U ⟨(G.τ.σ.symm b'.1.1, Classical.choose (G.bondsOf_pre' hW b'.2)),
    (Classical.choose_spec (G.bondsOf_pre' hW b'.2)).1⟩

lemma pushSupp_apply (U : SupportedConfig G.T W N) {μ : Fin 4} {x : Site (SequenceAverages.N0 G.T)}
    (hx : x ∈ bondsOf W μ) :
    G.pushSupp hW U ⟨(G.τ.σ μ, G.τ.map x), G.bondsOf_map hW hx⟩ = U ⟨(μ, x), hx⟩ := by
  unfold pushSupp
  have hs := Classical.choose_spec (G.bondsOf_pre' hW (G.bondsOf_map hW hx))
  have he : Classical.choose (G.bondsOf_pre' hW (G.bondsOf_map hW hx)) = x :=
    G.τ.injOn (hW hs.1.1) (hW hx.1) hs.2
  exact congrArg U (Subtype.ext (Prod.ext (G.τ.σ.symm_apply_apply μ) he))

/-- The pull-back of the push-forward. -/
lemma pull_push (U : SupportedConfig G.T W N) : G.pullSupp hW (G.pushSupp hW U) = U := by
  funext b
  exact G.pushSupp_apply hW U b.2

/-- The push-forward of the pull-back. -/
lemma push_pull (U' : SupportedConfig G.T' (G.τ.map '' W) N) : G.pushSupp hW (G.pullSupp hW U') = U' := by
  funext b'
  unfold pushSupp pullSupp
  have hs := Classical.choose_spec (G.bondsOf_pre' hW b'.2)
  exact congrArg U' (Subtype.ext (Prod.ext (G.τ.σ.apply_symm_apply b'.1.1) hs.2))

/-- **The supported configurations on `W` and on `τ(W)` correspond.** -/
def suppEquiv : SupportedConfig G.T W N ≃ SupportedConfig G.T' (G.τ.map '' W) N where
  toFun := G.pushSupp hW
  invFun := G.pullSupp hW
  left_inv := G.pull_push hW
  right_inv := G.push_pull hW

/-- **The continuations agree at corresponding bonds.** -/
lemma scv_push (U : SupportedConfig G.T W N) {μ : Fin 4} {x : Site (SequenceAverages.N0 G.T)}
    (hx : x ∈ bondsOf W μ) :
    supportedConfigValue G.T' (G.τ.map '' W) (G.pushSupp hW U) (G.τ.σ μ) (G.τ.map x) =
      supportedConfigValue G.T W U μ x := by
  unfold supportedConfigValue
  rw [dif_pos (show (G.τ.σ μ, G.τ.map x) ∈ supportBondSet G.T' (G.τ.map '' W) from G.bondsOf_map hW hx),
    dif_pos (show (μ, x) ∈ supportBondSet G.T W from hx)]
  exact G.pushSupp_apply hW U hx

end WGrid

namespace WGrid

variable (G : WGrid) {W : Set (Site (SequenceAverages.N0 G.T))} (hW : W ⊆ G.X)

lemma N0_gt : 40 < SequenceAverages.N0 G.T ∧ 40 < SequenceAverages.N0 G.T' := by
  have h1 : 1 ≤ G.S.L ^ (G.mw + G.n) := Nat.one_le_pow _ _ G.S.Lpos
  have h2 : 40 * G.S.L ^ (G.mw + G.n) < SequenceAverages.N0 G.T := G.hsm40
  have h3 : 40 * G.S.L ^ (G.mw + G.n) < SequenceAverages.N0 G.T' := G.hsm40'
  constructor <;> omega

lemma small_two (i : Fin 4) (w : Fin 4 → ℤ) (hw : ∀ i, |w i| ≤ 2) :
    2 * |w i| < (SequenceAverages.N0 G.T : ℤ) ∧ 2 * |w i| < (SequenceAverages.N0 G.T' : ℤ) := by
  have h1 : (40 * 1 : ℤ) ≤ 40 * ((G.S.L ^ (G.mw + G.n) : ℕ) : ℤ) := by
    have : (1 : ℤ) ≤ ((G.S.L ^ (G.mw + G.n) : ℕ) : ℤ) := by exact_mod_cast Nat.one_le_pow _ _ G.S.Lpos
    linarith
  have h2 : (40 * G.S.L ^ (G.mw + G.n) : ℤ) < SequenceAverages.N0 G.T := by exact_mod_cast G.hsm40
  have h3 : (40 * G.S.L ^ (G.mw + G.n) : ℤ) < SequenceAverages.N0 G.T' := by exact_mod_cast G.hsm40'
  have := hw i
  push_cast at h1
  constructor <;> linarith

include hW in
/-- **The plaquettes of `W` at a site of `X` correspond to those of `τ(W)` at its image.** -/
lemma plaqIn_map {x : Site (SequenceAverages.N0 G.T)} (hx : x ∈ G.X) (μ ν : Fin 4) :
    PlaqIn W μ ν x ↔ PlaqIn (G.τ.map '' W) (G.τ.σ μ) (G.τ.σ ν) (G.τ.map x) := by
  have e1 : ∀ {M : ℕ} [NeZero M] (y : Site M) (κ : Fin 4), y + unit M κ = ofs y (Pi.single κ 1) := fun y κ => by
    have := ofs_add_single y 0 κ 1
    rwa [zero_add, GridMaps.ofs_zero, one_smul, eq_comm] at this
  have e2 : ∀ {M : ℕ} [NeZero M] (y : Site M) (κ ρ : Fin 4),
      y + unit M κ + unit M ρ = ofs y (Pi.single κ 1 + Pi.single ρ 1) :=
    fun y κ ρ => by rw [ofs_add_single, e1 y κ, one_smul]
  have hb : ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ 2) → (ofs x w ∈ W ↔ ofs (G.τ.map x) (w ∘ G.τ.σ.symm) ∈ G.τ.map '' W) := fun w hw =>
    (G.τ.ofs_mem_image_iff hW hx (fun i => (G.small_two i w hw).1) (fun i => (G.small_two i w hw).2)).symm
  have hs1 : ∀ κ : Fin 4, ∀ i, |(Pi.single κ (1 : ℤ) : Fin 4 → ℤ) i| ≤ 2 := fun κ i => by
    by_cases hi : i = κ
    · subst hi; simp
    · simp [Pi.single_eq_of_ne hi]
  have hs2 : ∀ i, |((Pi.single μ (1 : ℤ) + Pi.single ν 1 : Fin 4 → ℤ)) i| ≤ 2 := fun i => by
    simp only [Pi.add_apply]
    calc _ ≤ |(Pi.single μ (1 : ℤ) : Fin 4 → ℤ) i| + |(Pi.single ν (1 : ℤ) : Fin 4 → ℤ) i| := abs_add_le _ _
      _ ≤ 1 + 1 := by
          refine add_le_add ?_ ?_ <;> (by_cases h : i = μ <;> by_cases h' : i = ν <;> simp_all [Pi.single_apply])
      _ = 2 := by norm_num
  have h0 : x ∈ W ↔ G.τ.map x ∈ G.τ.map '' W :=
    ⟨fun h => ⟨x, h, rfl⟩, fun ⟨y, hy, he⟩ => G.τ.injOn (hW hy) hx he ▸ hy⟩
  have hb1 : ∀ κ, ofs x (Pi.single κ 1) ∈ W ↔ ofs (G.τ.map x) (Pi.single (G.τ.σ κ) 1) ∈ G.τ.map '' W := fun κ => by
    rw [← single_comp_symm]; exact hb _ (hs1 κ)
  have hb2 : ofs x (Pi.single μ 1 + Pi.single ν 1) ∈ W ↔
      ofs (G.τ.map x) (Pi.single (G.τ.σ μ) 1 + Pi.single (G.τ.σ ν) 1) ∈ G.τ.map '' W := by
    rw [← single_comp_symm G.τ.σ μ 1, ← single_comp_symm G.τ.σ ν 1]; exact hb _ hs2
  unfold PlaqIn
  rw [e2 x, e1 x μ, e1 x ν, e2 (G.τ.map x), e1 (G.τ.map x) (G.τ.σ μ), e1 (G.τ.map x) (G.τ.σ ν), h0, hb1 μ, hb1 ν, hb2]

include hW in
/-- **The actions of corresponding supported configurations are equal.** -/
theorem supportAction_push [NeZero N] (U : SupportedConfig G.T W N) :
    supportAction G.T' (G.τ.map '' W) (G.pushSupp hW U) = supportAction G.T W U := by
  have hA : ∀ x ∈ G.X, AgreeP G.τ.σ (supportedConfigValue G.T W U)
      (supportedConfigValue G.T' (G.τ.map '' W) (G.pushSupp hW U)) x (G.τ.map x) 3 := fun x hx =>
    G.supported_agree hW U _ (fun μ y hy => G.scv_push hW U hy) hx
      (by have := G.N0_gt.1; omega) (by have := G.N0_gt.2; omega)
  -- the terms at a site of `X` and at its image
  have hterm : ∀ x ∈ G.X, (∑ μ : Fin 4, ∑ ν : Fin 4, if μ < ν ∧ PlaqIn W μ ν x then
      (actionTerm (supportedConfigValue G.T W U) μ ν x).re else 0) =
      ∑ μ : Fin 4, ∑ ν : Fin 4, if μ < ν ∧ PlaqIn (G.τ.map '' W) μ ν (G.τ.map x) then
      (actionTerm (supportedConfigValue G.T' (G.τ.map '' W) (G.pushSupp hW U)) μ ν (G.τ.map x)).re else 0 := by
    intro x hx
    have hand : ∀ (p q : Prop) [Decidable p] [Decidable q] [Decidable (p ∧ q)] (a : ℝ), (if p ∧ q then a else 0) = if p then (if q then a else 0) else 0 := by
      intro p q _ _ _ a
      by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]
    -- the plaquettes of the image in the order of the directions, against the permuted order
    have hsym : ∀ μ ν : Fin 4, (if PlaqIn (G.τ.map '' W) ν μ (G.τ.map x) then
        (actionTerm (supportedConfigValue G.T' (G.τ.map '' W) (G.pushSupp hW U)) ν μ (G.τ.map x)).re else 0) =
        if PlaqIn (G.τ.map '' W) μ ν (G.τ.map x) then
        (actionTerm (supportedConfigValue G.T' (G.τ.map '' W) (G.pushSupp hW U)) μ ν (G.τ.map x)).re else 0 := by
      intro μ ν
      have hs : ∀ κ ρ : Fin 4, PlaqIn (G.τ.map '' W) κ ρ (G.τ.map x) → PlaqIn (G.τ.map '' W) ρ κ (G.τ.map x) :=
        fun κ ρ h => ⟨h.1, h.2.2.1, h.2.1, by rw [add_right_comm]; exact h.2.2.2⟩
      rw [actionTerm_comm _ μ ν]
      exact if_congr ⟨hs ν μ, hs μ ν⟩ rfl rfl
    refine Eq.trans ?_ ((sum_lt_comp_perm (fun μ ν => if PlaqIn (G.τ.map '' W) μ ν (G.τ.map x) then
      (actionTerm (supportedConfigValue G.T' (G.τ.map '' W) (G.pushSupp hW U)) μ ν (G.τ.map x)).re else 0)
      hsym G.τ.σ).trans (Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => (hand _ _ _).symm))
    refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => (hand _ _ _).trans ?_
    by_cases hμν : μ < ν
    · rw [if_pos hμν, if_pos hμν]
      refine if_congr (G.plaqIn_map hW hx μ ν) ?_ rfl
      unfold actionTerm
      rw [plaq_agreeP (hA x hx) μ ν]
    · rw [if_neg hμν, if_neg hμν]
  unfold supportAction
  symm
  refine Finset.sum_bij_ne_zero (fun x _ _ => G.τ.map x) (fun _ _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · -- a nonzero term sits at a site of `W`
    have hW0 : ∀ x, (∑ μ : Fin 4, ∑ ν : Fin 4, if μ < ν ∧ PlaqIn W μ ν x then
        (actionTerm (supportedConfigValue G.T W U) μ ν x).re else 0) ≠ 0 → x ∈ W := fun x h => by
      by_contra hxW
      apply h
      refine Finset.sum_eq_zero fun μ _ => Finset.sum_eq_zero fun ν _ => ?_
      rw [if_neg (fun h' => hxW h'.2.1)]
    intro a _ ha b _ hb he
    exact G.τ.injOn (hW (hW0 a ha)) (hW (hW0 b hb)) he
  · intro b' _ hb'
    have hW0' : b' ∈ G.τ.map '' W := by
      by_contra hxW
      apply hb'
      refine Finset.sum_eq_zero fun μ _ => Finset.sum_eq_zero fun ν _ => ?_
      rw [if_neg (fun h' => hxW h'.2.1)]
    obtain ⟨x, hxW, rfl⟩ := hW0'
    refine ⟨x, Finset.mem_univ _, ?_, rfl⟩
    rw [hterm x (hW hxW)]
    exact hb'
  · intro a _ ha
    by_cases hx : a ∈ G.X
    · exact hterm a hx
    · exfalso
      apply ha
      refine Finset.sum_eq_zero fun μ _ => Finset.sum_eq_zero fun ν _ => ?_
      rw [if_neg (fun h' => hx (hW h'.2.1))]

end WGrid

end GridMaps
end CoreLean
