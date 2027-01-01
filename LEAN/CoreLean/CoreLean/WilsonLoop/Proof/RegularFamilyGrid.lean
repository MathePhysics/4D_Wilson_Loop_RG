module

public import CoreLean.WilsonLoop.Core.AlignedPairBoxes
public import CoreLean.WilsonLoop.Core.DivergenceFormsGrid
public import CoreLean.WilsonLoop.Core.TwoLatticeCurrent

/-!
# The forms of a regular family near a finite set of sites of `T^{(0)}`

A regular family of scale `j` on `X` bounds the forms `𝔰_ϑ = (K_ϑ, ψ_ϑ, p_ϑ)` of run B on the set
`X⁺` of the continuum torus.  The change of base reads the forms on the finite set `S⁺` of the sites
of `T^{(-1)}` within `6a₀` of a set `S` of sites of `T^{(0)}`, on the grid of run B.  This file
restricts the bounds of the family from `X⁺` to `S⁺`, for the sites `S = Y` of `T^{(0)}` in `X`.

## Main statements

* `IsLocalShift.siteNbhd_blockCentres`: the neighbourhoods of the centres of the blocks of `Y` are
  the neighbourhoods `liftNbhd` of `Y`, read on the grid of run B.
* `IsLocalShift.divergenceFormsOn_offDiag_on_liftNbhd`: forms with the five bounds on `X⁺`, for any
  exponent, have them on `S⁺`.
* `IsLocalShift.IsRegularFamily.offDiag_on_liftNbhd`: the forms of a regular family at a real point
  `ϑ ∈ [-2, 2]` represent the second entry on `S⁺`, and their five numbers there are at most `α₀/2`
  for both exponents `β_d` and `β_b = (1 + β_d)/2`.

## Implementation notes

* The two exponents come from different clauses of the definition: `β_d` from (ii), which holds on
  the disc `|ϑ| < 4`, and `β_b` from (iii), at the real points only.
* The diagonal of `K` is set to `0` (`SecondEntryForms.offDiag`), since the bounds of the family
  read `K_{μν}` for `μ ≠ ν` only.  The second entry does not change.

## References

Supplement `def:regular-families`, `lem:change-of-base`, `lem:regular-real-points`,
`lem:two-lattice-current`. Core `def:local-divergence-form`, `def:pair-space`.
-/

@[expose] public section

noncomputable section

open scoped Matrix.Norms.L2Operator Pointwise

namespace CoreLean.Lattices.SeqDom.IsLocalShift

open SequenceAverages MultiscaleAverages RetainedSmallField PairConcrete WilsonLoop

variable {N : ℕ} {G : GaugeGroup N} {hG : G.LieInput} {A : SeqDom} (s : A.IsLocalShift)
  {X : Set (Tor (ellT A.L A.mT))} {j : ℕ} {U : Config N (SequenceAverages.N0 s.fine)}

/-- **The neighbourhoods of the centres of the blocks of `Y` are those of the lift of `Y`**: the set
`S⁺` of Supplement `lem:two-lattice-current` for `S = Y`, the sites of `Y` being read in
`T^{(0)}` as the first level of the grid of run B. -/
theorem siteNbhd_blockCentres (Y : Finset (Site (SequenceAverages.N0 A))) (ρ : ℕ) :
    siteNbhd (s.blockCentres Y) ρ =
      liftNbhd (h := hS A) (m := A.mT) (k := A.k)
        (Y.image (Site.cast (nn_succ_succ (hS A) A.mT A.k 0).symm)) ρ := by
  rw [liftNbhd, Finset.image_image]
  rfl

variable {s}

/-- **Forms of a second entry on `X⁺` on the sites of `T^{(-1)}` within `6a₀` of sites of `X`**
(Core `def:local-divergence-form`; Supplement `lem:regular-real-points`, where `S⁺` lies in
`X⁺`): with the diagonal of `K` set to `0` they represent the second entry, and their five numbers
on the grid of run B are at most the bound `γ` on `X⁺`, for the same exponent `β`. -/
theorem divergenceFormsOn_offDiag_on_liftNbhd [NeZero (hS A)] [NeZero A.mT] {β γ : ℝ}
    {J : Form1 N (SequenceAverages.N0 s.fine)} {F : SecondEntryForms N (SequenceAverages.N0 s.fine)}
    (h : DivergenceFormsOn s.fine hG β (plusDomain A X) U (j + 1) γ J F.K F.ψ F.p) (hγ : 0 ≤ γ)
    {Y : Finset (Site (SequenceAverages.N0 A))} (hY : ∀ y ∈ Y, A.ef y ∈ X) :
    F.offDiag.IsFormOf G (aC s.fine) U
        (liftNbhd (h := hS A) (m := A.mT) (k := A.k)
          (Y.image (Site.cast (nn_succ_succ (hS A) A.mT A.k 0).symm)) (6 * A.L))
        (fun b ↦ J b.1.1 b.1.2) ∧
      F.offDiag.IsOfSizeOn (S := ChangeOfBase.grid (hS A) A.mT (A.k + 1)) U
        (liftNbhd (h := hS A) (m := A.mT) (k := A.k)
          (Y.image (Site.cast (nn_succ_succ (hS A) A.mT A.k 0).symm)) (6 * A.L))
        (liftNbhd (h := hS A) (m := A.mT) (k := A.k)
          (Y.image (Site.cast (nn_succ_succ (hS A) A.mT A.k 0).symm)) (6 * A.L))
        (j + 1) β γ := by
  have := ChangeOfBase.neZero_hS s.fine
  have := ChangeOfBase.neZero_mT s.fine
  have e := s.siteNbhd_blockCentres Y (6 * A.L)
  exact h.offDiag_on_finset hγ (e ▸ siteNbhd_blockCentres_subset_fineSet_plusDomain hY)
    fun _ hO _ _ hz ↦ pairBox_subset_plusDomain hY hO fun z hz' ↦ e ▸ hz z hz'

/-- **The forms of a regular family at a real point, near the sites of `X`** (Supplement
`lem:regular-real-points`, the application of `lem:change-of-base`): for `ϑ ∈ [-2, 2]` and a finite
set `Y` of sites of `T^{(0)}` in `X`, the forms `(K_ϑ, ψ_ϑ, p_ϑ)`, with the diagonal of `K_ϑ` set
to `0`, represent the second entry `f^B_{𝔰_ϑ}` on the sites of `T^{(-1)}` within `6a₀` of `Y`.
Their five numbers there, on the grid of run B, are at most `α₀/2` with the exponent `β_d`
(`def:regular-families`(ii)) and with the exponent `β_b = (1 + β_d)/2`
(`def:regular-families`(iii)). -/
theorem IsRegularFamily.offDiag_on_liftNbhd [NeZero N] [NeZero (hS A)] [NeZero A.mT]
    {QA : PairSetting hG A} {QB : PairSetting hG s.fine}
    {Lt : Form1 N (SequenceAverages.N0 s.fine) →ₗ[ℂ] Form1 N (SequenceAverages.N0 A)}
    {α₀ α₁ αr : ℝ} {F : ℂ → BaseForms N s.fine}
    (h : s.IsRegularFamily QA QB Lt j X α₀ α₁ αr U F) (hα₀ : 0 ≤ α₀)
    {t : ℝ} (ht : t ∈ Set.Icc (-2 : ℝ) 2)
    {Y : Finset (Site (SequenceAverages.N0 A))} (hY : ∀ y ∈ Y, A.ef y ∈ X) :
    (SecondEntryForms.mk (F t).K (F t).ψ (F t).p).offDiag.IsFormOf G (aC s.fine) U
        (liftNbhd (h := hS A) (m := A.mT) (k := A.k)
          (Y.image (Site.cast (nn_succ_succ (hS A) A.mT A.k 0).symm)) (6 * A.L))
        (fun b ↦ (F t).second U b.1.1 b.1.2) ∧
      ∀ β : ℝ, β = QB.βd ∨ β = (1 + QB.βd) / 2 →
        (SecondEntryForms.mk (F t).K (F t).ψ (F t).p).offDiag.IsOfSizeOn
          (S := ChangeOfBase.grid (hS A) A.mT (A.k + 1)) U
          (liftNbhd (h := hS A) (m := A.mT) (k := A.k)
            (Y.image (Site.cast (nn_succ_succ (hS A) A.mT A.k 0).symm)) (6 * A.L))
          (liftNbhd (h := hS A) (m := A.mT) (k := A.k)
            (Y.image (Site.cast (nn_succ_succ (hS A) A.mT A.k 0).symm)) (6 * A.L))
          (j + 1) β (α₀ / 2) := by
  have hγ : 0 ≤ α₀ / 2 := by positivity
  have hball : (t : ℂ) ∈ Metric.ball (0 : ℂ) 4 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
    exact (abs_le.2 ht).trans_lt (by norm_num)
  have hd := divergenceFormsOn_offDiag_on_liftNbhd
    (F := SecondEntryForms.mk (F t).K (F t).ψ (F t).p) (h.forms t hball) hγ hY
  have hb := divergenceFormsOn_offDiag_on_liftNbhd
    (F := SecondEntryForms.mk (F t).K (F t).ψ (F t).p) (h.real_forms t ht) hγ hY
  refine ⟨hd.1, ?_⟩
  rintro β (rfl | rfl)
  exacts [hd.2, hb.2]

end CoreLean.Lattices.SeqDom.IsLocalShift
