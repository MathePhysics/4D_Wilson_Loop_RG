module

public import CoreLean.TW12
public import CoreLean.LR2
public import CoreLean.CubeField3
public import CoreLean.FieldBoundsCongr

@[expose] public section

/-! # The bounds of a field on a domain read the configuration on the bonds of the domain

The bounds `eq:cube-field` (`FieldBounds`) on `X` read the configuration through the covariant differences at the
plaquettes of `X` and the parallel transports along the shortest paths of the pairs whose box lies in `X`; all these
bonds are bonds of `X`. So two configurations which agree on the bonds of `X` give the same bounds
(`FieldBounds.congr_config`); this transfers the bounds of the field at the background to the configuration of the
representative of a cube, which is the background on the bonds of `□₀ ⊃ □^{∼4}`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete

variable {N : ℕ} [NeZero N]

omit [NeZero N] in
/-- The value of a configuration at a bond with both ends in `W` is read on the bonds of `W`. -/
theorem val_congr_of_ends {S : SeqDom} {W : Set (Site (SequenceAverages.N0 S))}
    {U U' : Config N (SequenceAverages.N0 S)} (hUU : ∀ μ x, x ∈ bondsOf W μ → U μ x = U' μ x)
    {b : Bond (SequenceAverages.N0 S)} (hb : b.site ∈ W ∧ b.plus ∈ W) : U.val b = U'.val b := by
  unfold Config.val
  by_cases hp : b.pos
  · rw [if_pos hp, if_pos hp]
    refine hUU _ _ ⟨hb.1, ?_⟩
    have := hb.2; simpa [Bond.plus, hp] using this
  · rw [if_neg hp, if_neg hp]
    have h1 : b.site - unit _ b.dir ∈ W := by have := hb.2; simpa [Bond.plus, hp] using this
    rw [hUU _ _ ⟨h1, by rw [sub_add_cancel]; exact hb.1⟩]

/-- **`eq:cube-field` on `X` reads the configuration on the bonds of `X` only.** -/
theorem FieldBounds.congr_config {S : SeqDom} {X : Set (Tor (ellT S.L S.mT))} {j : ℕ}
    {U U' : Config N (SequenceAverages.N0 S)} {β h : ℝ} {H : Form1 N (SequenceAverages.N0 S)}
    (hN : 4 * (S.L ^ j + 2) < SequenceAverages.N0 S)
    (hUU : ∀ μ x, x ∈ bondsOf (fineSet S X) μ → U μ x = U' μ x) (hF : FieldBounds S X j U β h H) :
    FieldBounds S X j U' β h H := by
  have hgrad : ∀ (μ ν : Fin 4) (x : Site (SequenceAverages.N0 S)), x ∈ fineSet S X →
      x + unit _ μ ∈ fineSet S X →
      Transports.gradU (aC S) U H (μ, ν) x = Transports.gradU (aC S) U' H (μ, ν) x := fun μ ν x hx hxμ => by
    simp only [Transports.gradU, Dfw, hUU μ x ⟨hx, hxμ⟩]
  refine ⟨hF.sup, ?_, ?_⟩
  · have e : supGradOn S X U' H = supGradOn S X U H := by
      unfold supGradOn supOn
      refine congrArg sSup (Set.image_congr fun q hq => ?_)
      obtain ⟨h0, hμ, -, -⟩ := hq
      rw [hgrad q.1 q.2.1 q.2.2 h0 hμ]
    have hg := hF.grad
    rw [← e] at hg
    exact hg
  · have e : holderGradOn S X j U' β H = holderGradOn S X j U β H := by
      have key : ∀ (i : Fin 4 × Fin 4) (x x' : Site (SequenceAverages.N0 S)) (γ : List (Bond (SequenceAverages.N0 S))),
          pairBox S (squareOffsets i.1 i.2) (squareOffsets_nonempty _ _) x x' ⊆ X → Blocks.d1 x x' ≤ S.L ^ j →
          Transports.IsShortest x x' γ →
          U'.hol γ = U.hol γ ∧ Transports.gradU (aC S) U' H i x' = Transports.gradU (aC S) U H i x' ∧
            Transports.gradU (aC S) U' H i x = Transports.gradU (aC S) U H i x := by
        rintro ⟨μ, ν⟩ x x' γ hP hd hγ
        have hN' : 4 * Blocks.d1 x x' < SequenceAverages.N0 S := by
          have := Nat.mul_le_mul_left 4 hd; omega
        have hpath := shortest_pairBox S (squareOffsets_nonempty μ ν) (by simp [squareOffsets]) hγ hN'
        have hN2 : 2 * (Blocks.d1 x x' + 2) < SequenceAverages.N0 S := by omega
        have hc := squareOffsets_range μ ν
        have mμ : Pi.single μ 1 ∈ squareOffsets μ ν := by simp [squareOffsets]
        have m0 : (0 : Fin 4 → ℤ) ∈ squareOffsets μ ν := by simp [squareOffsets]
        have hN4 : 4 < SequenceAverages.N0 S := by omega
        have l0 := hP (corner_mem_pairBox_left S (squareOffsets_nonempty μ ν) m0 (hc _ m0) hN4 x x')
        have lμ := hP (corner_mem_pairBox_left S (squareOffsets_nonempty μ ν) mμ (hc _ mμ) hN4 x x')
        have r0 := hP (corner_mem_pairBox_right S (squareOffsets_nonempty μ ν) m0 (hc _ m0) x x' hN2)
        have rμ := hP (corner_mem_pairBox_right S (squareOffsets_nonempty μ ν) mμ (hc _ mμ) x x' hN2)
        rw [offSite_zero] at l0 r0
        rw [offSite_single] at lμ rμ
        refine ⟨RetainedUnit.hol_congr U' U γ ?_, (hgrad μ ν x' r0 rμ).symm, (hgrad μ ν x l0 lμ).symm⟩
        exact fun b hb => (val_congr_of_ends hUU ⟨hP (hpath b hb).1, hP (hpath b hb).2⟩).symm
      have hset : holderTermsOn S.L j U' β (Transports.gradU (aC S) U' H)
          (fun q x x' => pairBox S (squareOffsets q.1 q.2) (squareOffsets_nonempty _ _) x x' ⊆ X) =
          holderTermsOn S.L j U β (Transports.gradU (aC S) U H)
          (fun q x x' => pairBox S (squareOffsets q.1 q.2) (squareOffsets_nonempty _ _) x x' ⊆ X) := by
        ext t
        constructor
        · rintro ⟨i, x, x', γ, hP, hne, hd, hγ, rfl⟩
          obtain ⟨e1, e2, e3⟩ := key i x x' γ hP hd hγ
          exact ⟨i, x, x', γ, hP, hne, hd, hγ, by rw [e1, e2, e3]⟩
        · rintro ⟨i, x, x', γ, hP, hne, hd, hγ, rfl⟩
          obtain ⟨e1, e2, e3⟩ := key i x x' γ hP hd hγ
          exact ⟨i, x, x', γ, hP, hne, hd, hγ, by rw [e1, e2, e3]⟩
      rw [holderGradOn, holderGradOn, holderNormOn, holderNormOn, hset]
    have hg := hF.holder
    rw [← e] at hg
    exact hg

/-- **`FieldBounds` on `X` from the pointwise bounds at the plaquettes and the pairs of `X`** (the form of the conclusions
of `lem:step-field`(iii), `step_field_iii`, with `a = a_j` and `η = a₀`): `a_j|𝓗(b)|` at the sites of `X`,
`a_j²|∇_U𝓗|` at the cells whose first two corners lie in `X`, and the Hölder quotients along the shortest paths in `X`
of the pairs whose box lies in `X`. -/
theorem FieldBounds.of_pointwise_plaq {S : SeqDom} {X : Set (Tor (ellT S.L S.mT))} {j : ℕ}
    {U : Config N (SequenceAverages.N0 S)} {β h : ℝ} {H : Form1 N (SequenceAverages.N0 S)} (hh : 0 ≤ h)
    (hN : 4 * (S.L ^ j + 2) < SequenceAverages.N0 S)
    (hB1 : ∀ μ y, y ∈ fineSet S X → sp S.L S.k j * ‖H μ y‖ ≤ h)
    (hB2 : ∀ μ ν y, y ∈ fineSet S X → y + unit _ μ ∈ fineSet S X →
      sp S.L S.k j ^ 2 * ‖Dfw ((a0 S : ℝ) : ℂ) U μ (H ν) y‖ ≤ h)
    (hB3 : ∀ μ ν x x' (γ : List (Bond (SequenceAverages.N0 S))), x ∈ fineSet S X → x' ∈ fineSet S X →
      x + unit _ μ ∈ fineSet S X → x' + unit _ μ ∈ fineSet S X → x ≠ x' →
      a0 S * Blocks.d1 x x' ≤ sp S.L S.k j → Transports.IsShortest x x' γ →
      (∀ b ∈ γ, b.site ∈ fineSet S X ∧ b.plus ∈ fineSet S X) →
      sp S.L S.k j ^ 2 * ‖Ad (U.hol γ) (Dfw ((a0 S : ℝ) : ℂ) U μ (H ν) x') - Dfw ((a0 S : ℝ) : ℂ) U μ (H ν) x‖ ≤
        h * (a0 S * Blocks.d1 x x' / sp S.L S.k j) ^ β) :
    FieldBounds S X j U β h H := by
  have hsp := Lattices.sp_pos (k := S.k) S.Lpos j
  have hsp2 : 0 < sp S.L S.k j ^ 2 := by positivity
  have ha0 := a0_pos S
  have hspa : sp S.L S.k j = (S.L : ℝ) ^ j * a0 S := WalkFamilies.sp_eq_a0 j
  have hLj : (0 : ℝ) < (S.L : ℝ) ^ j := by have := S.Lpos; positivity
  refine ⟨?_, ?_, ?_⟩
  · rw [← le_div_iff₀' hsp]
    refine (supOn_le_iff (div_nonneg hh hsp.le)).2 fun q hq => ?_
    rw [le_div_iff₀' hsp]
    exact hB1 q.1 q.2 hq.1
  · rw [← le_div_iff₀' hsp2]
    refine (supOn_le_iff (div_nonneg hh hsp2.le)).2 fun q hq => ?_
    rw [le_div_iff₀' hsp2]
    exact hB2 q.1 q.2.1 q.2.2 hq.1 hq.2.1
  · rw [← le_div_iff₀' hsp2]
    refine (holderNormOn_le_iff (div_nonneg hh hsp2.le)).2 fun ι x x' γ hP hne hd hγ => ?_
    obtain ⟨μ, ν⟩ := ι
    have hd0 : 0 < Blocks.d1 x x' := by
      by_contra h0
      push Not at h0
      exact hne (Transports.eq_of_d1_eq_zero (by omega))
    have hdpos : 0 < (Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ j := div_pos (by exact_mod_cast hd0) hLj
    have hN' : 4 * Blocks.d1 x x' < SequenceAverages.N0 S := by
      have := Nat.mul_le_mul_left 4 hd; omega
    have hpath := shortest_pairBox S (squareOffsets_nonempty μ ν) (by simp [squareOffsets]) hγ hN'
    have hN2 : 2 * (Blocks.d1 x x' + 2) < SequenceAverages.N0 S := by omega
    have hc := squareOffsets_range μ ν
    have mμ : Pi.single μ 1 ∈ squareOffsets μ ν := by simp [squareOffsets]
    have m0 : (0 : Fin 4 → ℤ) ∈ squareOffsets μ ν := by simp [squareOffsets]
    have hN4 : 4 < SequenceAverages.N0 S := by omega
    have l0 := hP (corner_mem_pairBox_left S (squareOffsets_nonempty μ ν) m0 (hc _ m0) hN4 x x')
    have lμ := hP (corner_mem_pairBox_left S (squareOffsets_nonempty μ ν) mμ (hc _ mμ) hN4 x x')
    have r0 := hP (corner_mem_pairBox_right S (squareOffsets_nonempty μ ν) m0 (hc _ m0) x x' hN2)
    have rμ := hP (corner_mem_pairBox_right S (squareOffsets_nonempty μ ν) mμ (hc _ mμ) x x' hN2)
    rw [offSite_zero] at l0 r0
    rw [offSite_single] at lμ rμ
    have hdd : a0 S * Blocks.d1 x x' ≤ sp S.L S.k j := by
      rw [hspa]
      have : (Blocks.d1 x x' : ℝ) ≤ (S.L : ℝ) ^ j := by exact_mod_cast hd
      nlinarith
    have hb := hB3 μ ν x x' γ l0 r0 lμ rμ hne hdd hγ fun b hbγ => ⟨hP (hpath b hbγ).1, hP (hpath b hbγ).2⟩
    have hq : a0 S * Blocks.d1 x x' / sp S.L S.k j = (Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ j := by
      rw [hspa]; field_simp
    rw [hq] at hb
    have hrp : 0 < ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ j) ^ (-β) := Real.rpow_pos_of_pos hdpos _
    rw [le_div_iff₀' hsp2]
    calc sp S.L S.k j ^ 2 * (((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ j) ^ (-β) *
          ‖Ad (U.hol γ) (Transports.gradU (aC S) U H (μ, ν) x') - Transports.gradU (aC S) U H (μ, ν) x‖)
        = ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ j) ^ (-β) * (sp S.L S.k j ^ 2 *
          ‖Ad (U.hol γ) (Dfw ((a0 S : ℝ) : ℂ) U μ (H ν) x') - Dfw ((a0 S : ℝ) : ℂ) U μ (H ν) x‖) := by
          simp only [Transports.gradU]
          show _ = _ * (_ * ‖Ad (U.hol γ) (Dfw (aC S) U μ (H ν) x') - Dfw (aC S) U μ (H ν) x‖)
          ring
      _ ≤ ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ j) ^ (-β) * (h * ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ j) ^ β) :=
          mul_le_mul_of_nonneg_left hb hrp.le
      _ = h := by
          rw [mul_comm h, ← mul_assoc, ← Real.rpow_add hdpos, neg_add_cancel, Real.rpow_zero, one_mul]

end RetainedSmallField
end CoreLean
