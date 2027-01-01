module

public import CoreLean.WilsonLoop.Core.MoveFamilies

/-!
# Affine variation of a current in divergence form

In Supplement `lem:regular-real-points`(iii) the pull-back and the correction are measured on
the same domain with the transports of the averaged gauge field. The five numbers in Core
`eq:local-divergence-size` therefore use the same plaquettes, sites, interior bonds and paths
for both summands.

## Main results

* `DivergenceFormsOn.nonneg` recovers the nonnegativity of the size from any witness.
* `DivergenceFormsOn.add_smul` combines two local representations of currents at a fixed base.
* `DivergenceFormsOn.comb` gives the bound `γ + ‖w‖ * δ` for the forms of `BaseForms.comb`.
* `DivergenceFormsOn.comb_of_mul_norm_le_one` applies the two bounds of
  `def:regular-families`(iii) and `lem:regular-real-points`(iii) on the full disc.

## Implementation

The affine estimates for the supremum and Hölder numbers apply before multiplying by the
spacing powers. Keeping the factor `‖w‖` allows the disc of variation to have radius above one.
-/

public section

open scoped Matrix.Norms.L2Operator

namespace CoreLean.RetainedSmallField

open Lattices WilsonLoop

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput}
  {S : SeqDom} {X : Set (Tor (ellT S.L S.mT))} {U : Config N (SequenceAverages.N0 S)}
  {j : ℕ} {β γ δ : ℝ}

omit [NeZero N] in
/-- The size in Core `def:local-divergence-form` is nonnegative as soon as the five bounds
hold, even when the tested sets are empty. -/
protected theorem DivergenceFormsOn.nonneg
    {J p : Form1 N (SequenceAverages.N0 S)}
    {K : Form2 N (SequenceAverages.N0 S)} {ψ : Form0 N (SequenceAverages.N0 S)}
    (h : DivergenceFormsOn S hG β X U j γ J K ψ p) : 0 ≤ γ := by
  refine le_trans ?_ h.ψ_sup
  exact mul_nonneg (sq_nonneg _) (supOn_nonneg fun _ ↦ norm_nonneg _)

/-- An affine combination of local witnesses in Core `def:local-divergence-form` represents
the corresponding combination of currents. The currents need agree with their divergence
expressions only on the interior bonds of `X`. -/
protected theorem DivergenceFormsOn.add_smul
    {J J' p p' : Form1 N (SequenceAverages.N0 S)}
    {K K' : Form2 N (SequenceAverages.N0 S)} {ψ ψ' : Form0 N (SequenceAverages.N0 S)}
    (w : ℂ) (h : DivergenceFormsOn S hG β X U j γ J K ψ p)
    (h' : DivergenceFormsOn S hG β X U j δ J' K' ψ' p') :
    DivergenceFormsOn S hG β X U j (γ + ‖w‖ * δ)
      (J + w • J') (K + w • K') (ψ + w • ψ') (p + w • p') := by
  have mem {A B : Matrix (Fin N) (Fin N) ℂ} (hA : A ∈ G.lieC) (hB : B ∈ G.lieC) :
      A + w • B ∈ G.lieC :=
    (G.lieCSubmodule hG).add_mem hA ((G.lieCSubmodule hG).smul_mem w hB)
  -- The same scale factor multiplies both terms of each of the five numbers.
  have scale {k : ℕ} {a b c : ℝ} (ha : sp S.L S.k j ^ k * a ≤ γ)
      (hb : sp S.L S.k j ^ k * b ≤ δ) (hc : c ≤ a + ‖w‖ * b) :
      sp S.L S.k j ^ k * c ≤ γ + ‖w‖ * δ := by
    refine (mul_le_mul_of_nonneg_left hc (pow_nonneg (sp_pos S.Lpos j).le k)).trans ?_
    rw [mul_add, mul_left_comm _ ‖w‖]
    exact add_le_add ha (mul_le_mul_of_nonneg_left hb (norm_nonneg _))
  refine
    { K_mem := fun μ ν x hne hx ↦ mem (h.K_mem μ ν x hne hx) (h'.K_mem μ ν x hne hx)
      ψ_mem := fun x hx ↦ mem (h.ψ_mem x hx) (h'.ψ_mem x hx)
      p_mem := fun μ x hx ↦ mem (h.p_mem μ x hx) (h'.p_mem μ x hx)
      eq := ?_
      K_sup := scale h.K_sup h'.K_sup ?_
      K_holder := scale h.K_holder h'.K_holder ?_
      ψ_sup := scale h.ψ_sup h'.ψ_sup ?_
      ψ_holder := scale h.ψ_holder h'.ψ_holder ?_
      p_sup := scale h.p_sup h'.p_sup ?_
      K_skew := ?_ }
  · intro μ x hx
    change J μ x + w • J' μ x = _
    rw [h.eq μ x hx, h'.eq μ x hx]
    exact (BaseForms.second_comb (S := S) { A := 0, K := K, ψ := ψ, p := p } w
      { A := 0, K := K', ψ := ψ', p := p' } U μ x).symm
  · exact (supOn_line
      (fun q : Fin 4 × Fin 4 × Site (SequenceAverages.N0 S) ↦ K q.1 q.2.1 q.2.2)
      (fun q ↦ K' q.1 q.2.1 q.2.2) w one_pos).1
  · exact (holderNormOn_line (fun q : Fin 4 × Fin 4 ↦ K q.1 q.2)
      (fun q ↦ K' q.1 q.2) w one_pos).1
  · exact (supOn_line ψ ψ' w one_pos).1
  · exact (holderNormOn_line (fun _ : Unit ↦ ψ) (fun _ ↦ ψ') w one_pos).1
  · exact (supOn_line (fun q : Fin 4 × Site (SequenceAverages.N0 S) ↦ p q.1 q.2)
      (fun q ↦ p' q.1 q.2) w one_pos).1
  · intro μ ν x hne hx
    change K ν μ x + w • K' ν μ x = -(K μ ν x + w • K' μ ν x)
    rw [h.K_skew μ ν x hne hx, h'.K_skew μ ν x hne hx, smul_neg, neg_add]

variable {F D : BaseForms N S}

/-- The five bounds of Supplement `lem:regular-real-points`(iii) for the affine family at
a fixed base, with arbitrary sizes and complex parameter. The first forms of `F` and `D`
do not enter the estimate. -/
theorem DivergenceFormsOn.comb (w : ℂ)
    (hF : DivergenceFormsOn S hG β X U j γ (F.second U) F.K F.ψ F.p)
    (hD : DivergenceFormsOn S hG β X U j δ (D.second U) D.K D.ψ D.p) :
    DivergenceFormsOn S hG β X U j (γ + ‖w‖ * δ) ((F.comb w D).second U)
      (F.comb w D).K (F.comb w D).ψ (F.comb w D).p := by
  have he : (F.comb w D).second U = F.second U + w • D.second U :=
    funext fun μ ↦ funext (F.second_comb w D U μ)
  rw [he]
  exact hF.add_smul w hD

/-- In Supplement `lem:regular-real-points`(iii) the pull-back uses `3α₀/4` by
`def:regular-families`(iii), and the correction uses `ηα₀/4`. Writing the disc condition
as `η * ‖w‖ ≤ 1` also covers a vanishing correction bound when `η = 0`. -/
theorem DivergenceFormsOn.comb_of_mul_norm_le_one {α₀ η : ℝ}
    (hF : DivergenceFormsOn S hG β X U j (3 * α₀ / 4) (F.second U) F.K F.ψ F.p)
    (hD : DivergenceFormsOn S hG β X U j (η * α₀ / 4) (D.second U) D.K D.ψ D.p)
    {w : ℂ} (hw : η * ‖w‖ ≤ 1) :
    DivergenceFormsOn S hG β X U j α₀ ((F.comb w D).second U)
      (F.comb w D).K (F.comb w D).ψ (F.comb w D).p := by
  have hα : 0 ≤ α₀ / 4 := by linarith only [hF.nonneg]
  refine (hF.comb w hD).mono_size ?_
  calc
    3 * α₀ / 4 + ‖w‖ * (η * α₀ / 4) = 3 * α₀ / 4 + (η * ‖w‖) * (α₀ / 4) := by ring
    _ ≤ 3 * α₀ / 4 + α₀ / 4 :=
      add_le_add le_rfl (mul_le_of_le_one_left hα hw)
    _ = α₀ := by ring

end CoreLean.RetainedSmallField
