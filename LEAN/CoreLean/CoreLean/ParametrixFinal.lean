module

public import CoreLean.ParametrixIII

@[expose] public section

/-! # `lem:parametrix-walks` (core l. 9851)

`parametrix_walks : ParametrixWalksStatement G hD RW`: (i) `parametrix_i_core` (the terms in the statement's form by
`theta_eq`), (ii) `parametrix_ii_core`, (iii) `parametrix_iii_core`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal WalkBridge PartitionUnity

variable {N : ℕ} [NeZero N] {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} {RW : ℕ}

open Classical in
/-- **`lem:parametrix-walks`.** -/
theorem parametrix_walks (G : GaugeGroup N) : ParametrixWalksStatement G hD RW := by
  intro _ hsep RM E 𝔔 Sb q δ θ A CΓ τ Ch rs x hδ hδ1 hθ hθδ hA0 hCΓ hτ hCh hrs I ω b Aι hA hent Ssq Isq hbar
    hSsq hbar01 hsum hLip hEent hOp Γ hΓ D ω₁ hω₁ hb1 hb2 θΘ hMc hsmall K Θ
  obtain ⟨b₁, hF1⟩ := hb1
  obtain ⟨b₂, hF2⟩ := hb2
  have hfirst₁ : ∀ sq, (ω₁ sq).first = (sq.1, rs) := fun sq => first_of_single _ (hω₁ sq)
  have hr1 : (S.toContSeq).r1 (1 / 4) θ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    have h := (hMc 0 (by norm_num)).1
    simp only [pow_zero, div_one] at h
    exact h
  have hp : 4 * |(q : ℝ)| * Real.log S.L ≤ θ * ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    have h := (hMc 0 (by norm_num)).2.2
    simp only [pow_zero, div_one] at h
    exact h
  have hr14 : (S.toContSeq).r1 (1 / 4) (θ / 4) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    have h := (hMc 2 (by norm_num)).1
    norm_num at h
    exact h
  have hr24 : (S.toContSeq).r1 (1 / 2) (θ / 4) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    have h := (hMc 2 (by norm_num)).2.1
    norm_num at h
    exact h
  -- (i)
  obtain ⟨bΘ, hΘ⟩ := parametrix_i_core hsep 𝔔 q δ θ A CΓ τ Ch rs hδ hθ hθδ hτ hCh hrs ω b Aι hA
    hent Ssq Isq hbar (fun sq c => ⟨(hbar01 sq c).1, (hbar01 sq c).2.1⟩) hLip hEent ω₁ hω₁ b₂ hr1 hp
  set ωΘ := errW ω Isq rs ω₁ hω₁ with hωΘdef
  have hcubesΘ := errW_cubes ω Isq rs ω₁ hω₁
  replace hΘ := hΘ Γ hF2
  have hΘeq : Θ = fun (k : ErrIdx ω Isq rs) Φ => (errOp (Aι k.1.1 Φ) (hbar k.1.2.1.1) (Ssq k.1.2.1.1)
      k.1.2.2).comp ((Γ k.1.2.1.1 Φ).comp (hMul (hbar k.1.2.1.1))) :=
    funext fun k => funext fun Φ => theta_eq _ _ _ _ _
  have hθΘ0 : 0 ≤ θΘ := by
    have h1 := c1_nonneg (S := S) (1 / 4) θ
    have h2 : 0 ≤ countN2 S.L RW := by unfold countN2; positivity
    have h3 : 0 ≤ (δ * (S.L : ℝ) ^ S.mM)⁻¹ := by positivity
    show 0 ≤ 8 * (S.toContSeq).c1 (1 / 4) θ * (S.L : ℝ) ^ q.natAbs * countN2 S.L RW * CΓ * A * Ch * S.L *
      ((δ * (S.L : ℝ) ^ S.mM)⁻¹ + τ)
    have h4 : 0 ≤ Ch := by linarith
    positivity
  refine ⟨ωΘ, hcubesΘ, ⟨bΘ, by rw [hΘeq]; exact hΘ⟩, ?_⟩
  -- (ii)
  obtain ⟨bP, hP⟩ := parametrix_ii_core hsep 𝔔 q θ CΓ θΘ hθ (by linarith) hCΓ hθΘ0 ω₁ b₁ ωΘ bΘ hr14 hr24
    hsmall
  replace hP := hP _ hF1 _ hΘ
  refine ⟨parWalk ω₁ ωΘ, fun w => rfl, ⟨bP, by rw [hΘeq]; exact hP⟩, fun Φ Aop hΦ hexp => ?_⟩
  -- (iii)
  have hsum' : ∀ c ∈ Sb, ∑ d : {sq : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD sq},
      hbar d.1 c ^ 2 = 1 := fun c hc =>
    (Finset.sum_subtype (Finset.univ.filter fun sq => (toDomainsDirichlet S hM hR hD).InD sq)
      (fun sq => by simp) (fun sq => hbar sq c ^ 2)).symm.trans (hsum c hc)
  obtain ⟨Inv, h1, h2, h3, h4⟩ := parametrix_iii_core hsep q δ A θ CΓ θΘ hδ.le hθ ω b Aι hA rs Sb Ssq Isq hbar
    (fun sq => (hSsq sq).1) (fun sq c hS hc => (hbar01 sq c).2.2 hS hc) hsum' x Γ ω₁ hfirst₁ hF1 hF2 ωΘ hΘ hr14 hr24
    hsmall Φ Aop hΦ hexp (fun sq => hΓ sq.1 Φ (hΦ.mono (Set.subset_univ _)))
  refine ⟨Inv, h1, h2, h3, ?_⟩
  rw [hΘeq]
  exact h4

end WalkFamilies
end CoreLean

end
