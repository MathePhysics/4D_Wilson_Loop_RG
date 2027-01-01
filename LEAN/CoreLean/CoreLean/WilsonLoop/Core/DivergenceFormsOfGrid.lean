module

public import CoreLean.WilsonLoop.Core.DivergenceFormsGrid

/-!
# The five local bounds of a second entry from a finite set of sites

The change of base of the Supplement bounds the forms of a second entry on finite sets of sites of
the grid of a run (`SecondEntryForms.IsFormOf`, `SecondEntryForms.IsOfSizeOn`). The representatives
of Core `def:pair-space` ask for the five bounds on a set `X` of the continuum torus
(`RetainedSmallField.DivergenceFormsOn`). This file passes from the first to the second, the
direction opposite to `RetainedSmallField.DivergenceFormsOn.offDiag_on_finset`, with the same bound.

## Main statements

* `SecondEntryForms.IsFormOf.divergenceFormsOn_of_subset`: forms on a finite set `Y` which contains
  the sites of `X` are forms on `X`, with the same five bounds.
* `SecondEntryForms.IsOfSizeOn.divergenceFormsOn_of_eqOnBondsIn`: the same with respect to a second
  configuration which agrees with the first on the bonds of a set containing the sites of `X`.

## Implementation notes

A pair of sites is counted by the Hölder numbers on `X` if its real box lies in `X`. The box of
sites then lies in `Y`, so no condition on the shape of `X` is needed. The second entry is the one
which the forms give at the configuration in the conclusion.

## References

Core `def:local-divergence-form`, `eq:local-divergence-size`, `eq:holder`. Supplement
`lem:change-of-base`(iii), `lem:regular-real-points`(iii).
-/

public section

open scoped Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop.SecondEntryForms

open Lattices SequenceAverages RetainedSmallField PairConcrete LatticePaths

variable {N : ℕ} {G : GaugeGroup N} {S : SeqDom} [NeZero (hS S)] [NeZero S.mT]
  {F : SecondEntryForms N (SequenceAverages.N0 S)} {U V : Config N (SequenceAverages.N0 S)}
  {X : Set (Tor (ellT S.L S.mT))} {Y Z : Finset (Site (SequenceAverages.N0 S))} {a : ℂ}
  {j : ℕ} {β γ : ℝ}

/-- **Forms of a second entry on a finite set `Y` are forms on every set `X` of the torus whose
sites lie in `Y`** (Core `def:local-divergence-form`), with the same transports, exponent and bound
of the five numbers `eq:local-divergence-size`. -/
theorem IsFormOf.divergenceFormsOn_of_subset {J : bondsIn Y → Matrix (Fin N) (Fin N) ℂ}
    (h : F.IsFormOf G a V Y J)
    (hs : F.IsOfSizeOn (S := ChangeOfBase.grid (hS S) S.mT S.k) V Y Y j β γ) (hγ : 0 ≤ γ)
    (hG : G.LieInput) (hX : fineSet S X ⊆ Y) :
    DivergenceFormsOn S hG β X V j γ (F.secondEntry (aC S) V) F.K F.ψ F.p := by
  have hj := Lattices.sp_pos (k := S.k) S.Lpos j
  have he := ChangeOfBase.grid_spacing_seq S j
  have hL : (ChangeOfBase.grid (hS S) S.mT S.k).L = S.L := (L_eq S).symm
  have plaq {μ ν x} (hx : PlaqIn (fineSet S X) μ ν x) : plaqCorners x μ ν ⊆ Y :=
    plaqIn_coe_iff.1 (plaqIn_mono S hX hx)
  have inner {μ x} (hx : IsInteriorBond S (fineSet S X) μ x) : (μ, x) ∈ innerBondsIn Y :=
    mem_innerBondsIn.2 fun ν hν ↦ ⟨plaq (hx.2 ν hν).1.swap, plaq (hx.2 ν hν).2.swap⟩
  have sup {ι : Type} [Finite ι] {P : ι → Prop} {f : ι → ℝ} {k : ℕ}
      (hu : ∀ i, P i → (ChangeOfBase.grid (hS S) S.mT S.k).spacing j ^ k * f i ≤ γ) :
      sp S.L S.k j ^ k * supOn P f ≤ γ := by
    rw [← le_div_iff₀' (pow_pos hj k)]
    refine (supOn_le_iff (by positivity)).2 fun i hi ↦ ?_
    rw [le_div_iff₀' (pow_pos hj k), ← he]
    exact hu i hi
  refine
    { K_mem := fun μ ν x _ hx ↦ h.K_mem x μ ν (plaq hx)
      ψ_mem := fun x hx ↦ h.ψ_mem x (hX hx)
      p_mem := fun μ x hx ↦ h.p_mem _ (inner hx)
      eq := fun _ _ _ ↦ rfl
      K_sup := sup fun ⟨μ, ν, x⟩ hx ↦ hs.K_le x (hX hx.2.1) μ ν (plaq hx.2)
      K_holder := ?_
      ψ_sup := sup fun x hx ↦ hs.ψ_le x (hX hx) (hX hx)
      ψ_holder := ?_
      p_sup := sup fun b hb ↦ hs.p_le b (inner hb) (hX hb.1.1)
      K_skew := fun μ ν x _ hx ↦ h.K_antisymm x μ ν (plaq hx) }
  · have hK := hs.K_holder
    rw [he, hL, plaqCell_eq_squareOffsets] at hK
    rw [← le_div_iff₀' (pow_pos hj 2)]
    exact hK.holderNormOn_le hX (fun _ ↦ squareOffsets_nonempty _ _)
      (fun _ ↦ by simp [squareOffsets]) (by positivity) fun _ _ _ hp ↦ hp.2
  · have hψ := hs.ψ_holder
    rw [he, hL, siteCell_eq_siteOffsets] at hψ
    rw [← le_div_iff₀' (pow_pos hj 2)]
    exact hψ.holderNormOn_le hX (fun _ ↦ siteOffsets_nonempty)
      (fun _ ↦ by simp [siteOffsets]) (by positivity) fun _ _ _ hp ↦ hp

/-- **The five bounds on a local domain for a configuration which agrees there** (Core
`def:local-divergence-form`, for the forms of Supplement `lem:change-of-base`(iii)): let forms on a
finite set `Z` have five numbers at most `γ`, formed with the transports of `U`, and let `V` agree
with `U` on the bonds of `Y`. Then on every set `X` of the torus whose sites lie in `Y` and in `Z`,
the same forms represent the second entry which they give at `V`, and their five numbers formed with
the transports of `V` are at most `γ`. In the application `Z` is the whole lattice. -/
theorem IsOfSizeOn.divergenceFormsOn_of_eqOnBondsIn {J : bondsIn Z → Matrix (Fin N) (Fin N) ℂ}
    (hs : F.IsOfSizeOn (S := ChangeOfBase.grid (hS S) S.mT S.k) U Z Z j β γ)
    (h : F.IsFormOf G a U Z J) (hG : G.LieInput) (hj : j ≤ S.k) (hγ : 0 ≤ γ)
    (hXZ : fineSet S X ⊆ Z) (hXY : fineSet S X ⊆ Y) (hUV : EqOnBondsIn Y U V) :
    DivergenceFormsOn S hG β X V j γ (F.secondEntry (aC S) V) F.K F.ψ F.p := by
  classical
  have hUV' : EqOnBondsIn (Y ∩ Z) U V := hUV.mono Finset.inter_subset_left
  have hs' : F.IsOfSizeOn (S := ChangeOfBase.grid (hS S) S.mT S.k) V (Y ∩ Z) (Y ∩ Z) j β γ :=
    (hs.mono Finset.inter_subset_right Finset.inter_subset_right).congr hUV' hj
  have h' := (h.restrict Finset.inter_subset_right).congr hUV'
  exact h'.divergenceFormsOn_of_subset hs' hγ hG
    (Finset.coe_inter Y Z ▸ Set.subset_inter hXY hXZ)

end CoreLean.WilsonLoop.SecondEntryForms
