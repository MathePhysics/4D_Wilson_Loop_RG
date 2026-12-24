module

public import CoreLean.PhiBox
public import CoreLean.NearActionTerm
public import CoreLean.ParamLocA
public import CoreLean.LAPotTransport

@[expose] public section

/-! # The box terms under a grid map

BALABAN_CORE.tex, proof of `prop:localised-action`(ii), the grid maps: the cube terms of `V_g` are
`Φ_□ = 𝒜(ζ_□, e^{iηA}𝐔) − 𝒜(ζ_□, 𝐔)` of the field restricted to the cube (`phiBox`, `formP`). The difference of the
weighted actions is a sum over the plaquettes with a link in the support of the form, which start within distance `1`
of `𝐞⁻¹Z` (`actionWDiff_carried`, as `actionDiff_carried`, with weights agreeing at corresponding sites there); so
`Φ_□` of carried forms agrees (`phiBox_carried`). The restriction of a carried form to a set agreeing with its
counterpart at the sites of `X` is carried (`formP_carried`).
* `actionW_sub_eq`, `actionWDiff_carried`, `phiBox_carried`, `formP_carried`. -/

open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies WalkBridge PartitionUnity WalkLocal SequenceOperators SequenceIndex
  BlockFormDirichlet.LayerBump LatticePaths

namespace WGrid

variable {G : WGrid} {N : ℕ} [NeZero N]
  {Z : Set (Tor (ellT G.T.L G.T.mT))}

/-- The difference of weighted actions as a sum over the sites. -/
lemma actionW_sub_eq {n : ℕ} [NeZero n] (ζ : Site n → ℝ) (U₁ U₂ : Config N n) :
    actionW ζ U₁ - actionW ζ U₂ = ∑ x, ∑ μ : Fin 4, ∑ ν : Fin 4,
      (if μ < ν then (ζ x : ℂ) * (actionTerm U₁ μ ν x - actionTerm U₂ μ ν x) else 0) := by
  unfold actionW
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun ν _ => ?_
  split_ifs <;> ring

/-- **The differences of the weighted actions agree** for carried forms and weights agreeing near `𝐞⁻¹Z`. -/
lemma actionWDiff_carried (a : ℂ) (hZX : G.T.ef ⁻¹' Z ⊆ G.X) {V : Config N (SequenceAverages.N0 G.T)}
    {V' : Config N (SequenceAverages.N0 G.T')} (h : BoxAgree4 G Z V V') {A : Form1 N (SequenceAverages.N0 G.T)}
    {A' : Form1 N (SequenceAverages.N0 G.T')} (hA : G.Carried Z A A') (ζ : Site (SequenceAverages.N0 G.T) → ℝ)
    (ζ' : Site (SequenceAverages.N0 G.T') → ℝ)
    (hζ : ∀ z ∈ G.T.ef ⁻¹' Z, ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ 1) → ζ' (G.τ.map (ofs z v)) = ζ (ofs z v)) :
    actionW ζ' (expMul a A' V') - actionW ζ' V' = actionW ζ (expMul a A V) - actionW ζ V := by
  classical
  rw [actionW_sub_eq, actionW_sub_eq]
  set W1 : Set (Site (SequenceAverages.N0 G.T)) :=
    {y | ∃ z ∈ G.T.ef ⁻¹' Z, ∃ v : Fin 4 → ℤ, (∀ i, |v i| ≤ 1) ∧ y = ofs z v} with hW1
  have hW1X : W1 ⊆ G.X := by
    rintro y ⟨z, hz, v, hv, rfl⟩
    exact (h z hz v (fun i => (hv i).trans (by norm_num))).1
  have h0 : ∀ i, |(0 : Fin 4 → ℤ) i| ≤ 1 := fun i => by simp
  have hin : ∀ s ∈ G.T.ef ⁻¹' Z, ∀ (w : Fin 4 → ℤ), (∀ i, |w i| ≤ 1) → ofs s w ∈ W1 :=
    fun s hs w hw => ⟨s, hs, w, hw, rfl⟩
  have hin' : ∀ z ∈ G.T.ef ⁻¹' Z, ∀ (w : Fin 4 → ℤ), (∀ i, |w i| ≤ 1) → ofs (G.τ.map z) w ∈ G.τ.map '' W1 :=
    fun z hz w hw => ⟨ofs z (w ∘ G.τ.σ), hin z hz _ fun i => hw _,
      (G.map_ofs4 (hZX hz) (w := w ∘ G.τ.σ) (fun i => (hw _).trans (by norm_num))
        (h z hz _ (fun i => (hw _).trans (by norm_num))).1).trans (congrArg (ofs _) (by
          rw [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]))⟩
  refine G.sum_transport hW1X _ _ (fun y hy => ?_) (fun y hy => ?_) (fun y hy => ?_)
  · by_contra hW
    apply hy
    refine Finset.sum_eq_zero fun μ _ => Finset.sum_eq_zero fun ν _ => ?_
    split_ifs
    · have z1 : A μ y = 0 := hA.2.2 μ y fun hy' => hW (by have := hin y hy' 0 h0; rwa [ofs_zero] at this)
      have z4 : A ν y = 0 := hA.2.2 ν y fun hy' => hW (by have := hin y hy' 0 h0; rwa [ofs_zero] at this)
      have z2 : A ν (y + CoreLean.unit _ μ) = 0 := hA.2.2 ν _ fun hy' => hW (by
        have := hin _ hy' _ (abs_single_neg_le μ); rwa [ofs_add_unit_neg] at this)
      have z3 : A μ (y + CoreLean.unit _ ν) = 0 := hA.2.2 μ _ fun hy' => hW (by
        have := hin _ hy' _ (abs_single_neg_le ν); rwa [ofs_add_unit_neg] at this)
      rw [actionTerm_expMul_of a A V μ ν y z1 z2 z3 z4, sub_self, mul_zero]
    · rfl
  · by_contra hW
    apply hy
    refine Finset.sum_eq_zero fun μ _ => Finset.sum_eq_zero fun ν _ => ?_
    split_ifs
    · have hz : ∀ (ρ : Fin 4) (s : Site (SequenceAverages.N0 G.T')) (w : Fin 4 → ℤ), (∀ i, |w i| ≤ 1) →
          ofs s w = y → A' ρ s = 0 := fun ρ s w hw hsw => by
        by_contra hne
        obtain ⟨z, hzZ, rfl⟩ := hA.2.1 ρ s hne
        exact hW (hsw ▸ hin' z hzZ w hw)
      have z1 := hz μ y 0 h0 (ofs_zero y)
      have z4 := hz ν y 0 h0 (ofs_zero y)
      have z2 := hz ν _ _ (abs_single_neg_le μ) (ofs_add_unit_neg y μ)
      have z3 := hz μ _ _ (abs_single_neg_le ν) (ofs_add_unit_neg y ν)
      rw [actionTerm_expMul_of a A' V' μ ν y z1 z2 z3 z4, sub_self, mul_zero]
    · rfl
  · obtain ⟨z, hz, v, hv, rfl⟩ := hy
    obtain ⟨h1, h2⟩ := expMul_agreeOn a h hA hz hv
    refine (sum_lt_comp_perm (fun μ ν => (ζ' (G.τ.map (ofs z v)) : ℂ) *
      (actionTerm (expMul a A' V') μ ν (G.τ.map (ofs z v)) - actionTerm V' μ ν (G.τ.map (ofs z v)))) (fun μ ν => by
        rw [actionTerm_comm (expMul a A' V') μ ν, actionTerm_comm V' μ ν]) G.τ.σ).symm.trans
      (Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_)
    split_ifs
    · unfold actionTerm
      rw [plaq_agreeP h1 μ ν, plaq_agreeP h2 μ ν, hζ z hz v hv]
    · rfl

/-- **The box terms of carried forms agree.** -/
lemma phiBox_carried (η : ℝ) (hZX : G.T.ef ⁻¹' Z ⊆ G.X) {V : Config N (SequenceAverages.N0 G.T)}
    {V' : Config N (SequenceAverages.N0 G.T')} (h : BoxAgree4 G Z V V') {A : Form1 N (SequenceAverages.N0 G.T)}
    {A' : Form1 N (SequenceAverages.N0 G.T')} (hA : G.Carried Z A A') (ζ : Site (SequenceAverages.N0 G.T) → ℝ)
    (ζ' : Site (SequenceAverages.N0 G.T') → ℝ)
    (hζ : ∀ z ∈ G.T.ef ⁻¹' Z, ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ 1) → ζ' (G.τ.map (ofs z v)) = ζ (ofs z v)) :
    DirectAction.phiBox ζ' V' η A' = DirectAction.phiBox ζ V η A :=
  actionWDiff_carried (η : ℂ) hZX h hA ζ ζ' hζ

/-- **The restriction of a carried form** to sets corresponding at the sites of `X` is carried. -/
lemma formP_carried {A : Form1 N (SequenceAverages.N0 G.T)} {A' : Form1 N (SequenceAverages.N0 G.T')}
    (hA : G.Carried Z A A') (C : Set (Tor (ellT G.T.L G.T.mT))) (C' : Set (Tor (ellT G.T'.L G.T'.mT)))
    (hC : ∀ x ∈ G.X, G.T'.ef (G.τ.map x) ∈ C' ↔ G.T.ef x ∈ C) :
    G.Carried Z (WalkFamilies.formP (S := G.T) C A) (WalkFamilies.formP (S := G.T') C' A') := by
  refine ⟨fun z hz μ => ?_, fun μ y hy => ?_, fun μ z hz => ?_⟩
  · show (if G.T'.ef (G.τ.map z) ∈ C' then A' (G.τ.σ μ) (G.τ.map z) else 0) = (if G.T.ef z ∈ C then A μ z else 0)
    rw [hA.1 z hz μ]
    by_cases hc : G.T.ef z ∈ C
    · rw [if_pos ((hC z hz).2 hc), if_pos hc]
    · rw [if_neg (fun h' => hc ((hC z hz).1 h')), if_neg hc]
  · have h' : A' μ y ≠ 0 := by
      intro h0; apply hy
      show (if G.T'.ef y ∈ C' then A' μ y else 0) = 0
      rw [h0]; simp
    exact hA.2.1 μ y h'
  · show (if G.T.ef z ∈ C then A μ z else 0) = 0
    rw [hA.2.2 μ z hz]; simp

end WGrid
end GridMaps
end CoreLean
