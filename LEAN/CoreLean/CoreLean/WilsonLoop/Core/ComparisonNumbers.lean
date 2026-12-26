module

public import CoreLean.WilsonLoop.Core.MinimiserComparison

/-!
# The numbers of the comparison of two minimisers — `prop:comparison`

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) states `prop:comparison` with numbers which
depend on `L` and `G` only, and with the rate `δ₂` of `thm:background-field`(iv), "made smaller if
necessary".  Here the proposition is proved from upstream's comparison theorem
(`Core/MinimiserComparison.lean`), with a rate of its own.  This file gives the proposition at
every smaller rate and at numbers which serve all numbers of `thm:minimiser` at once; the rate is
tied to that of `thm:background-field` in `Core/ComparisonRate.lean`.

* The rate of `eq:comparison` and `eq:two-moves-comparison` can be lowered at will: the moment
  `∑_{c'} e^{-δ₂ d'(y, c'_-)} ‖B(c')‖` grows as `δ₂` decreases
  (`RetainedVariational.antitone_retainedComparisonMoment`), so that the conclusions of the
  proposition at the numbers `Q` hold at the numbers `Q` with every smaller rate
  (`ComparisonConstants.withδ₂`).
* The numbers of the proposition can be taken independent of the numbers `K` of `thm:minimiser`,
  for the block size `M₁` and the width `R₂` of every `K`
  (`exists_comparesAt_minimiserConstants`).  Their rate `δ_c` bounds the rates at which the
  proposition holds (`exists_comparesAt_δ₂_eq`).

## Main definitions

* `CoreLean.WilsonLoop.ComparisonConstants.withδ₂`: the numbers `Q` with another rate.

## Main statements

* `CoreLean.RetainedVariational.IsSupportedComparisonOn.withδ₂`,
  `CoreLean.WilsonLoop.IsRestrictionComparison.withδ₂`,
  `CoreLean.WilsonLoop.ComparisonConstants.Compares.withδ₂`,
  `CoreLean.WilsonLoop.ComparisonConstants.ComparesAt.withδ₂`: the conclusions at a smaller rate.
* `CoreLean.WilsonLoop.exists_comparesAt_minimiserConstants`,
  `CoreLean.WilsonLoop.exists_comparesAt_δ₂_eq`: numbers of the proposition for all `K` at once,
  at every small rate.

## Implementation notes

* **The constant `B₆`.**  Only the rates are lowered: the constant `B₆` of `eq:comparison` is that
  of upstream's construction, with the term of the diagonal band
  (`Core/MinimiserComparisonDefs.lean`), not the field `Kd.B₆` of `thm:background-field`.

## References

* Core, `prop:comparison` and its proof, `lem:two-moves-comparison`, `thm:background-field`(iv).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

open WilsonLoop (ComparisonConstants)

/-! ### The numbers with a smaller rate -/

namespace WilsonLoop.ComparisonConstants

/-- **The numbers `Q` with another rate** (Core, `prop:comparison`, `eq:comparison`): the numbers
of `Q` with the rate `δ₂` replaced by `δ > 0`.  For `δ ≤ Q.δ₂` the proposition holds with them
where it holds with `Q` (`Compares.withδ₂`). -/
def withδ₂ (Q : ComparisonConstants) (δ : ℝ) (hδ : 0 < δ) : ComparisonConstants :=
  { Q with δ₂ := δ, δ₂_pos := hδ }

variable (Q : ComparisonConstants) {δ : ℝ} (hδ : 0 < δ)

@[simp] theorem withδ₂_a₀ : (Q.withδ₂ δ hδ).a₀ = Q.a₀ := rfl

@[simp] theorem withδ₂_εMax : (Q.withδ₂ δ hδ).εMax = Q.εMax := rfl

@[simp] theorem withδ₂_B₃ : (Q.withδ₂ δ hδ).B₃ = Q.B₃ := rfl

@[simp] theorem withδ₂_ρ : (Q.withδ₂ δ hδ).ρ = Q.ρ := rfl

@[simp] theorem withδ₂_ε' : (Q.withδ₂ δ hδ).ε' = Q.ε' := rfl

@[simp] theorem withδ₂_B₆ : (Q.withδ₂ δ hδ).B₆ = Q.B₆ := rfl

@[simp] theorem withδ₂_δ₂ : (Q.withδ₂ δ hδ).δ₂ = δ := rfl

@[simp] theorem withδ₂_Ctm : (Q.withδ₂ δ hδ).Ctm = Q.Ctm := rfl

@[simp] theorem withδ₂_ϱ : (Q.withδ₂ δ hδ).ϱ = Q.ϱ := rfl

/-- Replacing the rate by its own value gives the numbers back. -/
@[simp] theorem withδ₂_self : Q.withδ₂ Q.δ₂ Q.δ₂_pos = Q := rfl

end WilsonLoop.ComparisonConstants

namespace RetainedVariational

open Lattices SequenceIndex WalkFamilies

variable {N : ℕ} {G : GaugeGroup N}

/-- **The moment of `eq:comparison` decreases with the rate** (Core, `eq:comparison`): the sum
`∑_{c' ∈ s} e^{-δ d(y, c'_-)} ‖b(c')‖` is antitone in `δ`, since the weighted distance is
nonnegative. -/
theorem antitone_retainedComparisonMoment (S : SeqDom) (s : Finset (LBond S))
    (b : LBond S → Matrix (Fin N) (Fin N) ℂ) (y : WalkLocal.Bp S) :
    Antitone fun δ ↦ retainedComparisonMoment S δ s b y := fun _ _ hδ ↦
  Finset.sum_le_sum fun _ _ ↦ mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (neg_le_neg hδ) (S.dF_nonneg _ _)))
    (norm_nonneg _)

variable [NeZero N] {S : SeqDom} {hG : G.LieInput} {W : Set (Site (SequenceAverages.N0 S))}
  {Ω : Set (Tor (ellT S.L S.mT))} {V₀ : LBond S → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {U₀ : Config N (SequenceAverages.N0 S)} {Q : ComparisonConstants}
  {φ : (LBond S → Matrix (Fin N) (Fin N) ℂ) → Form1 N (SequenceAverages.N0 S)}
  {w : (LBond S → Matrix (Fin N) (Fin N) ℂ) → Site (SequenceAverages.N0 S) →
    (Matrix (Fin N) (Fin N) ℂ)ˣ}

/-- **The moved configurations of a support at a smaller rate** (Core, `prop:comparison`(ii),
`eq:comparison`, `eq:two-moves-comparison`): the bounds of `(𝓗', w)` at the rate `Q.δ₂` hold at
every smaller rate (`antitone_retainedComparisonMoment`); no other property reads the rate. -/
theorem IsSupportedComparisonOn.withδ₂ (h : IsSupportedComparisonOn S hG W Ω V₀ U₀ Q φ w)
    {δ : ℝ} (hδ : 0 < δ) (hδ₂ : δ ≤ Q.δ₂) :
    IsSupportedComparisonOn S hG W Ω V₀ U₀ (Q.withδ₂ δ hδ) φ w :=
  have hm (B x) := mul_le_mul_of_nonneg_left
    (antitone_retainedComparisonMoment S Finset.univ B (blockPoint x) hδ₂)
    (mul_nonneg zero_le_two Q.B₆_nonneg)
  { toIsLandauMoveFamilyOn := h.toIsLandauMoveFamilyOn
    isWide := h.isWide
    mem_lieC := h.mem_lieC
    layerData_eq := h.layerData_eq
    size_le := fun B hB x ↦ (h.size_le B hB x).trans (hm B x)
    sub_size_le := fun B₁ hB₁ B₂ hB₂ x ↦ (h.sub_size_le B₁ hB₁ B₂ hB₂ x).trans (hm _ x)
    exists_relative_move := fun B₁ hB₁ B₂ hB₂ ↦
      let ⟨A, hA, hle⟩ := h.exists_relative_move B₁ hB₁ B₂ hB₂
      ⟨A, hA, fun x ↦ (hle x).trans (mul_le_mul_of_nonneg_left (hm _ x) Q.Ctm_pos.le)⟩
    mem_lie := h.mem_lie
    minimalField := h.minimalField
    regularData := h.regularData
    minimalOrbit := h.minimalOrbit }

end RetainedVariational

namespace WilsonLoop

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}
  {hr : G.IsLogRadius r} {hG : G.LieInput} {L : ℕ}

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R}
  {W : Finset (Site S.size)} {V : GField G S.size} {Q : ComparisonConstants} {ε δ : ℝ}

/-- **The conclusions of `prop:comparison` at a smaller rate** (`IsSupportedComparisonOn.withδ₂`;
the class, the radius and the constants of the regularity do not change). -/
theorem IsRestrictionComparison.withδ₂ (h : IsRestrictionComparison hG hr D W V Q ε)
    (hδ : 0 < δ) (hδ₂ : δ ≤ Q.δ₂) : IsRestrictionComparison hG hr D W V (Q.withδ₂ δ hδ) ε :=
  let ⟨hmin, hreg, Ω, φ, w, h⟩ := h
  ⟨hmin, hreg, Ω, φ, w, h.withδ₂ hδ hδ₂⟩

/-- **`prop:comparison` in all its settings at a smaller rate**: the settings read the cutoff `a₀`
and the threshold `ε_max` only (`IsComparisonSetting.of_constants`). -/
theorem ComparisonConstants.Compares.withδ₂ {e' : ℕ} {he' : e' ≤ S.mT} {R' : ℕ} [NeZero R']
    {D' : DomainSeq S e' he' R'} (h : Q.Compares hG hr D' W) (hδ : 0 < δ) (hδ₂ : δ ≤ Q.δ₂) :
    (Q.withδ₂ δ hδ).Compares hG hr D' W := by
  intro e he R _ D W₁ V₁ U ε hX
  exact (h (hX.of_constants rfl le_rfl)).withδ₂ hδ hδ₂

namespace ComparisonConstants.ComparesAt

variable {m₁ R₂ : ℕ}

/-- **`prop:comparison` at a smaller rate** (`Compares.withδ₂`). -/
theorem withδ₂ (h : Q.ComparesAt hG hr L m₁ R₂) (hδ : 0 < δ) (hδ₂ : δ ≤ Q.δ₂) :
    (Q.withδ₂ δ hδ).ComparesAt hG hr L m₁ R₂ :=
  ⟨h.a₀_le, h.εMax_le, h.holdsOnSupportsAt.mono (fun _ _ h hϱ ↦ (h hϱ).withδ₂ hδ hδ₂) le_rfl
    le_rfl⟩

end ComparisonConstants.ComparesAt

/-- **The numbers of `prop:comparison` for all numbers of `thm:minimiser`** (Core,
`prop:comparison`, whose numbers depend on `L` and `G` only): there are numbers `Q` at which the
proposition holds at the block size `M₁` and the width `R₂` of all numbers `K` of `thm:minimiser`
at once.  They are those at the floors of `K` (`hasRestrictionComparison_of_minimiserFloors_le`),
which do not depend on `K`. -/
theorem exists_comparesAt_minimiserConstants [ConnectedSpace G.carrier] (L : ℕ)
    (hr : G.IsLogRadius r) (hG : G.LieInput) :
    ∃ Q : ComparisonConstants, ∀ K : MinimiserConstants G r L,
      Q.ComparesAt hG hr L K.eM₁ K.R₂ := by
  by_cases hL : 1 < L
  · obtain ⟨Q, hQ⟩ := (hasRestrictionComparison_of_minimiserFloors_le hG hr hL le_rfl le_rfl)
    exact ⟨Q, fun K ↦ hQ.mono K.minimiserFloors_fst_le K.minimiserFloors_snd_le⟩
  · exact ⟨default, fun K ↦ absurd K.one_lt_L hL⟩

/-- **`prop:comparison` at every small rate, for all numbers of `thm:minimiser`** (Core,
`prop:comparison`): there is a rate `δ_c > 0` such that for every `δ ∈ (0, δ_c]` there are numbers
`Q` with the rate `δ` at which the proposition holds at the block size `M₁` and the width `R₂` of
all numbers `K` of `thm:minimiser` (`exists_comparesAt_minimiserConstants`,
`ComparesAt.withδ₂`). -/
theorem exists_comparesAt_δ₂_eq [ConnectedSpace G.carrier] (L : ℕ) (hr : G.IsLogRadius r)
    (hG : G.LieInput) :
    ∃ δc > (0 : ℝ), ∀ δ, 0 < δ → δ ≤ δc → ∃ Q : ComparisonConstants, Q.δ₂ = δ ∧
      ∀ K : MinimiserConstants G r L, Q.ComparesAt hG hr L K.eM₁ K.R₂ := by
  obtain ⟨Q, hQ⟩ := exists_comparesAt_minimiserConstants L hr hG
  exact ⟨Q.δ₂, Q.δ₂_pos, fun δ hδ hδ₂ ↦ ⟨Q.withδ₂ δ hδ, rfl, fun K ↦ (hQ K).withδ₂ hδ hδ₂⟩⟩

end WilsonLoop

end CoreLean
