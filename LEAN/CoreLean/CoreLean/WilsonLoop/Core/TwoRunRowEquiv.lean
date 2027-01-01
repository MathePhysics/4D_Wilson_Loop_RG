module

public import CoreLean.WilsonLoop.Core.TwoRunRowRemainder
import CoreLean.BlockFormBumpAverage

/-!
# The common rows of two runs

## Main definition

* `TwoRunStep.rowEquiv` identifies the rows of `Z^A(σ)` with those of `Z^B(σ)` by `layerBond`.
  In particular a multiplier `μ` on these rows can be read in either run.

## Main statements

* `Lattices.SeqDom.IsLocalShift.layerBond_bijective` identifies the bonds of all layers.
* `TwoRunStep.exists_row_eq` gives a preimage for each retained row of run B.
* `TwoRunStep.rowsA_rowEquiv_symm_apply` recovers each value of a datum read in run A.

## Implementation notes

The initial point of every layer bond of run A is a site of its finest lattice.
At those sites `TwoRunStep.mem_zA_of_mem_zB` supplies the converse to `TwoRunStep.zA_subset_zB`.

## References

* Supplement `def:two-run-step`(i), `prop:two-run-gradients`.
* Core `prop:parameter-field`.
-/

@[expose] public section

noncomputable section

namespace CoreLean

open Lattices SeqDom SequenceIndex WalkLocal

namespace Lattices.SeqDom.IsLocalShift

variable {A : SeqDom} (sh : A.IsLocalShift)

/-- Different bonds of the layers of run A are different bonds of the layers of run B (Supplement
`def:two-run-step`). -/
theorem layerBond_injective (hE : sh.E = Set.univ) : Function.Injective (sh.layerBond hE) := by
  intro c c' h
  obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (congrArg Subtype.val h)
  exact Subtype.ext (Prod.ext (Nat.succ_injective h₁) h₂)

/-- **Every bond of a layer of run B is one of run A**, when `Ω^B_1 = 𝕋`: the additional layer of
run B is empty (Supplement `def:two-run-step`). -/
theorem layerBond_surjective (hE : sh.E = Set.univ) :
    Function.Surjective (sh.layerBond hE) := by
  rintro ⟨⟨j, y, μ⟩, h₁, h₂, h₃, h₄, h₅⟩
  have hΩ := sh.fine_Ω_succ_of_E_eq hE
  rcases j with _ | j
  · exact absurd ((hΩ 0).trans A.Ω_zero ▸ Set.mem_univ y) h₄
  · have hstep : step sh.fine (j + 1) μ = step A j μ :=
      congrArg (fun r : ℝ ↦ fun ν ↦ if ν = μ then (r : AddCircle (ellT A.L A.mT)) else 0)
        (A.sp_shift j)
    refine ⟨⟨(j, y, μ), Nat.le_of_succ_le_succ h₁, sh.fine_TL_succ _ ▸ h₂, ?_, ?_, ?_⟩, rfl⟩
    · rwa [hΩ, hstep] at h₃
    · rwa [hΩ] at h₄
    · rwa [hΩ, hstep] at h₅

/-- **The layers of the two runs have the same bonds**, when `Ω^B_1 = 𝕋` (Supplement
`def:two-run-step`). -/
theorem layerBond_bijective (hE : sh.E = Set.univ) : Function.Bijective (sh.layerBond hE) :=
  ⟨sh.layerBond_injective hE, sh.layerBond_surjective hE⟩

end Lattices.SeqDom.IsLocalShift

namespace WilsonLoop.TwoRunStep

open BlockFormDirichlet.LayerBump (ef_initialFine)

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {ν : TwoRunNumbers}
  {T : TwoRunStep hG ν} {Yc : Set (Tor (ellT T.A.L T.A.mT))} {σ : Finset (Tor (ellT T.A.L T.A.mT))}
  {s : Tor (ellT T.A.L T.A.mT) → ℂ}

/-- Each row of `Z^B(σ)` comes from a row of `Z^A(σ)` (Supplement `def:two-run-step`(i)).
This direction holds for every centre and finite set of parameter cubes. -/
theorem exists_row_eq (b : retainedTripleSetRows (S := T.shift.fine) (T.zB Yc σ)) :
    ∃ c : retainedTripleSetRows (S := T.A) (T.zA Yc σ), T.shift.layerBond T.E_eq c.val = b.val := by
  obtain ⟨c, hc⟩ := T.shift.layerBond_surjective T.E_eq b.val
  have hb := b.property
  rw [← hc] at hb
  refine ⟨⟨c, ?_⟩, hc⟩
  change c.val.2.1 ∈ T.zA Yc σ
  rw [← ef_initialFine T.A c]
  apply mem_zA_of_mem_zB
  rw [ef_initialFine]
  exact hb

/-- The common rows for the multipliers of Supplement `prop:two-run-gradients` at the
parameters of `def:two-run-step`(i). The forward map increments the layer index by one. -/
def rowEquiv (hs : T.IsParameter Yc σ s) :
    retainedTripleSetRows (S := T.A) (T.zA Yc σ) ≃
      retainedTripleSetRows (S := T.shift.fine) (T.zB Yc σ) :=
  Equiv.ofBijective (fun c ↦ ⟨T.shift.layerBond T.E_eq c.val, zA_subset_zB hs c.property⟩) (by
    constructor
    · exact fun _ _ h ↦ Subtype.ext (T.shift.layerBond_injective T.E_eq (congrArg Subtype.val h))
    · intro b
      obtain ⟨c, hc⟩ := exists_row_eq b
      exact ⟨c, Subtype.ext hc⟩)

/-- The bond of the corresponding row in B (Supplement `def:two-run-step`(i)). -/
@[simp] theorem rowEquiv_apply_val (hs : T.IsParameter Yc σ s)
    (c : retainedTripleSetRows (S := T.A) (T.zA Yc σ)) :
    (rowEquiv hs c).val = T.shift.layerBond T.E_eq c.val := rfl

/-- The inverse row has the given bond in B (Supplement `def:two-run-step`(i)). -/
@[simp] theorem layerBond_rowEquiv_symm_apply (hs : T.IsParameter Yc σ s)
    (b : retainedTripleSetRows (S := T.shift.fine) (T.zB Yc σ)) :
    T.shift.layerBond T.E_eq ((rowEquiv hs).symm b).val = b.val :=
  congrArg Subtype.val ((rowEquiv hs).apply_symm_apply b)

/-- Reading a multiplier in A recovers its value at every row of B
(Supplement `prop:two-run-gradients`). -/
@[simp] theorem rowsA_rowEquiv_symm_apply (hs : T.IsParameter Yc σ s)
    (μ : retainedTripleSetRows (S := T.shift.fine) (T.zB Yc σ) → Matrix (Fin N) (Fin N) ℂ)
    (b : retainedTripleSetRows (S := T.shift.fine) (T.zB Yc σ)) :
    T.rowsA Yc σ μ ((rowEquiv hs).symm b) = μ b := by
  rw [T.rowsA_apply Yc σ s hs]
  exact congrArg μ ((rowEquiv hs).apply_symm_apply b)

end WilsonLoop.TwoRunStep

end CoreLean
