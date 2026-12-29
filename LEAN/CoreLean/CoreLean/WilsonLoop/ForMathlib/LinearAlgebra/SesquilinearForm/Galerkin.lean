module

public import Mathlib.LinearAlgebra.SesquilinearForm.Basic

/-!
# Galërkin identities

Let `O_A` and `O_B` be invertible operators on two modules `F_A` (coarse) and `F_B` (fine), with
inverses `G_A` and `G_B`, let `P : F_B → F_A` be a projection onto the coarse module and
`L : F_A → F_B` a lift, `P L = 1`.  The inverses differ, up to `P` and `L`, by the *Galërkin defect*
`P* O_A P - O_B`, the difference between the operator `O_A` pulled back by `P` and `O_B`:

* `P G_B - G_A L* = G_A L* (P* O_A P - O_B) G_B` (the coarse identity),
* `L G_A - G_B P* = -G_B (P* O_A P - O_B) L G_A` (the fine identity).

In the Wilson-loop paper (`WILSON_LOOPS_CONTINUUM_LIMIT.tex`, `lem:galerkin`) `O_A` and `O_B` are
the local operators of two runs of the renormalisation group whose fine lattices differ by one
step, and `P = χ_A Q₁` is the block average.

## Main definitions

* `LinearMap.galerkinDefect P Pt OA OB`: the defect `P* O_A P - O_B`.

## Main statements

* `LinearMap.galerkin_coarse`, `LinearMap.galerkin_fine`: the identities between linear maps over
  a semiring.  The transposes `L*` and `P*` are arbitrary linear maps, with `L* P* = 1` in the place
  of `P L = 1` in the coarse identity.
* `LinearMap.IsAdjointPair.galerkin_coarse`, `LinearMap.IsAdjointPair.galerkin_fine`: the
  identities as the paper states them, with `L*` and `P*` the transposes for two pairings and the
  defect given by a source which represents the bilinear defect
  `β(F, A) = ⟨P F, O_A P A⟩_A - ⟨F, O_B A⟩_B`.
* `LinearMap.IsAdjointPair.apply_galerkinDefect`: the Galërkin defect represents `β`.

## Implementation notes

Each identity uses the inverses on one side only, and none uses that `O_A` or `O_B` is symmetric.
The pairings may be sesquilinear with values in a module; they only have to separate the points of
their second argument.  Mathlib candidates, next to `LinearMap.IsAdjointPair` in
`Mathlib/LinearAlgebra/SesquilinearForm/Basic.lean`.

## References

* `Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`: `lem:galerkin`,
  `eq:bilinear-defect`, `eq:galerkin-coarse`, `eq:galerkin-fine`.
-/

public section

namespace LinearMap

section Semiring

variable {R FA FB : Type*} [Semiring R] [AddCommGroup FA] [Module R FA] [AddCommGroup FB]
  [Module R FB] {P Lt : FB →ₗ[R] FA} {L Pt : FA →ₗ[R] FB} {OA GA : Module.End R FA}
  {OB GB : Module.End R FB}

/-- **The Galërkin defect** `P* O_A P - O_B` of the operators `O_A` and `O_B` (`lem:galerkin`):
the difference between `O_A`, pulled back by `P` and a transpose `P*` of `P`, and `O_B`. -/
@[expose] def galerkinDefect (P : FB →ₗ[R] FA) (Pt : FA →ₗ[R] FB) (OA : Module.End R FA)
    (OB : Module.End R FB) : Module.End R FB :=
  Pt ∘ₗ OA ∘ₗ P - OB

@[simp]
theorem galerkinDefect_apply (x : FB) : galerkinDefect P Pt OA OB x = Pt (OA (P x)) - OB x := rfl

/-- **The coarse Galërkin identity** (`eq:galerkin-coarse`), between linear maps:
`P G_B - G_A L* = G_A L* (P* O_A P - O_B) G_B` if `L* P* = 1`, `G_A O_A = 1` and `O_B G_B = 1`. -/
theorem galerkin_coarse (hL : Lt ∘ₗ Pt = .id) (hA : GA ∘ₗ OA = .id) (hB : OB ∘ₗ GB = .id) :
    P ∘ₗ GB - GA ∘ₗ Lt = GA ∘ₗ Lt ∘ₗ galerkinDefect P Pt OA OB ∘ₗ GB := by
  ext x
  have hL' := LinearMap.congr_fun hL
  have hA' := LinearMap.congr_fun hA
  have hB' := LinearMap.congr_fun hB
  simp only [comp_apply, id_apply] at hL' hA' hB'
  simp only [LinearMap.sub_apply, comp_apply, galerkinDefect_apply, map_sub, hL', hA', hB']

/-- **The fine Galërkin identity** (`eq:galerkin-fine`), between linear maps:
`L G_A - G_B P* = -G_B (P* O_A P - O_B) L G_A` if `P L = 1`, `O_A G_A = 1` and `G_B O_B = 1`. -/
theorem galerkin_fine (hL : P ∘ₗ L = .id) (hA : OA ∘ₗ GA = .id) (hB : GB ∘ₗ OB = .id) :
    L ∘ₗ GA - GB ∘ₗ Pt = -(GB ∘ₗ galerkinDefect P Pt OA OB ∘ₗ L ∘ₗ GA) := by
  ext x
  have hL' := LinearMap.congr_fun hL
  have hA' := LinearMap.congr_fun hA
  have hB' := LinearMap.congr_fun hB
  simp only [comp_apply, id_apply] at hL' hA' hB'
  simp only [LinearMap.sub_apply, LinearMap.neg_apply, comp_apply, galerkinDefect_apply, map_sub,
    hL', hA', hB', neg_sub]

end Semiring

namespace IsAdjointPair

variable {R FA FB N : Type*} [CommSemiring R] [AddCommGroup FA] [Module R FA] [AddCommGroup FB]
  [Module R FB] [AddCommGroup N] [Module R N] {I : R →+* R}
  {bA : FA →ₗ[R] FA →ₛₗ[I] N} {bB : FB →ₗ[R] FB →ₛₗ[I] N}
  {P Lt : FB →ₗ[R] FA} {L Pt : FA →ₗ[R] FB} {OA GA : Module.End R FA} {OB GB : Module.End R FB}

/-- **The Galërkin defect `P* O_A P - O_B` represents the bilinear defect** (`eq:bilinear-defect`)
`β(F, A) = ⟨P F, O_A P A⟩_A - ⟨F, O_B A⟩_B`, if `P*` is the transpose of `P`. -/
theorem apply_galerkinDefect (hP : IsAdjointPair bB bA P Pt) (F A : FB) :
    bB F (galerkinDefect P Pt OA OB A) = bA (P F) (OA (P A)) - bB F (OB A) := by
  rw [galerkinDefect_apply, map_sub, ← hP]

/-- **The coarse Galërkin identity** (`lem:galerkin`, `eq:galerkin-coarse`): if `P L = 1`, `L*` is
the transpose of `L`, and the source `s` represents the bilinear defect `β(·, G_B g)`, then
`P G_B g - G_A L* g = G_A L* s`. -/
theorem galerkin_coarse (hbA : bA.SeparatingRight) (hL : IsAdjointPair bA bB L Lt)
    (hPL : P ∘ₗ L = .id) (hA : GA ∘ₗ OA = .id) (hB : OB ∘ₗ GB = .id) {g s : FB}
    (hs : ∀ F, bB F s = bA (P F) (OA (P (GB g))) - bB F (OB (GB g))) :
    P (GB g) - GA (Lt g) = GA (Lt s) := by
  have hLs : Lt s = OA (P (GB g)) - Lt g := by
    refine sub_eq_zero.1 (hbA _ fun X ↦ ?_)
    have hPLX : P (L X) = X := LinearMap.congr_fun hPL X
    have hBg : OB (GB g) = g := LinearMap.congr_fun hB g
    rw [map_sub, map_sub, ← hL, ← hL, hs, hPLX, hBg, sub_self]
  rw [hLs, map_sub, ← comp_apply GA OA, hA, id_apply]

/-- **The fine Galërkin identity** (`lem:galerkin`, `eq:galerkin-fine`): if `P L = 1`, `P*` is the
transpose of `P`, and the source `s` represents the bilinear defect `β(·, L G_A f)`, then
`L G_A f - G_B P* f = -G_B s`. -/
theorem galerkin_fine (hbB : bB.SeparatingRight) (hP : IsAdjointPair bB bA P Pt)
    (hPL : P ∘ₗ L = .id) (hA : OA ∘ₗ GA = .id) (hB : GB ∘ₗ OB = .id) {f : FA} {s : FB}
    (hs : ∀ F, bB F s = bA (P F) (OA (P (L (GA f)))) - bB F (OB (L (GA f)))) :
    L (GA f) - GB (Pt f) = -GB s := by
  have hsf : s = Pt f - OB (L (GA f)) := by
    refine sub_eq_zero.1 (hbB _ fun F ↦ ?_)
    have hPLf : P (L (GA f)) = GA f := LinearMap.congr_fun hPL _
    have hAf : OA (GA f) = f := LinearMap.congr_fun hA f
    rw [map_sub, map_sub, ← hP, hs, hPLf, hAf, sub_self]
  rw [hsf, map_sub, ← comp_apply GB OB, hB, id_apply, neg_sub]

end IsAdjointPair

end LinearMap
