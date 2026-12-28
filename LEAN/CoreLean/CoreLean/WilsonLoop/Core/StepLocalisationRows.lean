module

public import CoreLean.WilsonLoop.Core.FullSeqLayers
public import CoreLean.WilsonLoop.Core.LayerRows

/-!
# The constraint field of a step on the full sequence

On a full sequence of the order `n` (`Lattices.SeqDom.IsFull`) the single layer is `T^{(n)}`
(Core `eq:layers`): every bond of the layers has the scale `n` and its first end in `Ω_n = 𝕋`, so
that the constraint field `Lattices.SeqDom.localisationRows` of a form of `T^{(n)}` is read on the
bonds of `T^{(n)}` through `IsFull.lbondEquiv`.

## Main statements

* `IsFull.isLevelRow_iff`: on a full sequence a bond of the layers carries a row exactly when its
  bond of `T^{(n)}` lies in the selection.
* `IsFull.localisationRows_eq` and `IsFull.localisationRows_apply` give the rows on arbitrary and on
  Lie-valued inputs.

## References

* [WL] `sec:localisation-expansion` (b), (c).
* Core `eq:layers`, `lem:norms`, `prop:parameter-field`, `lem:step-field`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.Lattices.SeqDom.IsFull

open SequenceAverages SequenceIndex MultiscaleAverages

variable {T : SeqDom} {n : ℕ} (h : T.IsFull n)

variable {N l : ℕ} [NeZero l] {G : GaugeGroup N} (hG : G.LieInput)
  (hl : nn (hS T) T.mT T.k n = l) (E : Finset (Fin 4 × Site l))

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

omit [NeZero l] in
include h in
/-- **On a full sequence a bond of the layers carries a row exactly when its bond of `T^{(n)}` lies
in the selection**: its scale is `n` and its first end lies in `Ω_n = 𝕋`. -/
theorem isLevelRow_iff (c : LBond T) :
    c.IsLevelRow hl E ↔ ((h.lbondEquiv c).1, (h.lbondEquiv c).2.cast hl) ∈ E := by
  rw [LBond.IsLevelRow, h.Ω_eq_univ_of_le le_rfl]
  exact ⟨fun hc ↦ hc.2.2, fun hc ↦ ⟨h.scale_eq c, Set.mem_univ _, hc⟩⟩

open Classical in
/-- The row on a layer bond is the projected input in units of `a_c⁻¹` on the selected
bonds and zero off them ([WL] `sec:localisation-expansion`). -/
theorem localisationRows_eq (B : Form1 N l) (c : LBond T) :
    T.localisationRows hG hl E B c =
      if ((h.lbondEquiv c).1, (h.lbondEquiv c).2.cast hl) ∈ E then
        (c.ac : ℂ)⁻¹ • piProj hG (B (h.lbondEquiv c).1 ((h.lbondEquiv c).2.cast hl))
      else 0 := by
  rw [localisationRows_apply]
  exact if_congr (h.isLevelRow_iff hl E c) rfl rfl

open Classical in
/-- On `𝔤^c`, the row is precisely `a_n⁻¹B'(b)` on `E` and zero elsewhere
([WL] `sec:localisation-expansion`). -/
theorem localisationRows_apply [NeZero N] (B : Form1 N l) (hB : ∀ μ x, B μ x ∈ G.lieC)
    (c : LBond T) :
    T.localisationRows hG hl E B c =
      if ((h.lbondEquiv c).1, (h.lbondEquiv c).2.cast hl) ∈ E then
        (sp T.L T.k n : ℂ)⁻¹ • B (h.lbondEquiv c).1 ((h.lbondEquiv c).2.cast hl)
      else 0 := by
  rw [h.localisationRows_eq, h.ac_eq, RelativeAverage.piProj_self hG (hB _ _)]

end CoreLean.Lattices.SeqDom.IsFull
