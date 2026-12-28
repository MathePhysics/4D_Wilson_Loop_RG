module

public import CoreLean.WalkFamilies
public import Mathlib.Tactic.Monotonicity.Lemmas
public import CoreLean.LocalUnitsUnits
public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Algebra.Lie.Semisimple.Basic
public import Mathlib.Algebra.Lie.TraceForm
public import Mathlib.Analysis.CStarAlgebra.Unitary.Connected
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.GroupTheory.GroupAction.Blocks
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.MeasureTheory.Integral.TorusIntegral
public import Mathlib.MeasureTheory.Measure.Complex
public import Mathlib.MeasureTheory.Measure.Haar.MulEquivHaarChar
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.MeasureTheory.VectorMeasure.WithDensity
public import Mathlib.Topology.Algebra.Star.Unitary

@[expose] public section

/-! # Covariance of families under a global map of the settings

For a coordinate permutation `θ_σ` the comparison of `lem:permuted-grid-maps` is global: the family formed in the
permuted setting at the permuted quadruple is the permutation of the family, term by term. `Cov W Q T₁ T₂` states this
for a map `W` of the walks and a map `Q` of the quadruples: a bijection `e` of the indices with `ω'(e ι) = W(ω(ι))` and
`K'_{eι}(QΦ)(T₁f) = T₂(K_ι(Φ)f)` at every quadruple. It is preserved by reindexing (`Cov.equiv`), unions (`Cov.sumElim`),
composition with corresponding operators (`Cov.comp_left`, `Cov.comp_right`), changes of the terms (`Cov.congr`), and
negation (`Cov.neg`).
* `Cov`, `Cov.equiv`, `Cov.sumElim`, `Cov.comp_left`, `Cov.comp_right`, `Cov.congr`, `Cov.neg`. -/

noncomputable section

namespace CoreLean
namespace PermGrid

open Lattices WalkFamilies WalkBridge

variable {N : ℕ} {T T' : SeqDom} {hM : 12 ≤ T.L ^ T.mM} {hR : 12 * T.L ≤ T.R} {hM' : 12 ≤ T'.L ^ T'.mM}
  {hR' : 12 * T'.L ≤ T'.R} {ΩD : Set (Tor (ellT T.L T.mT))} {ΩD' : Set (Tor (ellT T'.L T'.mT))} {RW : ℕ}
  {hD : GridDirichlet T hM hR ΩD} {hD' : GridDirichlet T' hM' hR' ΩD'}

/-- **Covariance of two families** under a map `W` of the walks and a map `Q` of the quadruples, with the maps `T₁`,
`T₂` of the objects. -/
def Cov (W : RWalk hD RW → RWalk hD' RW) (Q : Quad T N → Quad T' N) {E₁ E₂ E₁' E₂' : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [NormedAddCommGroup E₁']
    [NormedSpace ℂ E₁'] [NormedAddCommGroup E₂'] [NormedSpace ℂ E₂'] (T₁ : E₁ → E₁') (T₂ : E₂ → E₂') {I I' : Type*}
    (ω : I → RWalk hD RW) (K : I → Quad T N → E₁ →L[ℂ] E₂) (ω' : I' → RWalk hD' RW)
    (K' : I' → Quad T' N → E₁' →L[ℂ] E₂') : Prop :=
  ∃ e : I ≃ I', ∀ ι, ω' (e ι) = W (ω ι) ∧ ∀ Φ f, K' (e ι) (Q Φ) (T₁ f) = T₂ (K ι Φ f)

section Combinators

variable {W : RWalk hD RW → RWalk hD' RW} {Q : Quad T N → Quad T' N} {E₁ E₂ E₃ E₁' E₂' E₃' : Type*}
  [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [NormedAddCommGroup E₃]
  [NormedSpace ℂ E₃] [NormedAddCommGroup E₁'] [NormedSpace ℂ E₁'] [NormedAddCommGroup E₂'] [NormedSpace ℂ E₂']
  [NormedAddCommGroup E₃'] [NormedSpace ℂ E₃'] {T₁ : E₁ → E₁'} {T₂ : E₂ → E₂'} {T₃ : E₃ → E₃'}

theorem Cov.equiv {I I' J J' : Type*} {ω : I → RWalk hD RW} {K : I → Quad T N → E₁ →L[ℂ] E₂}
    {ω' : I' → RWalk hD' RW} {K' : I' → Quad T' N → E₁' →L[ℂ] E₂'} (h : Cov W Q T₁ T₂ ω K ω' K') (eJ : J ≃ I)
    (eJ' : J' ≃ I') : Cov W Q T₁ T₂ (ω ∘ eJ) (fun j => K (eJ j)) (ω' ∘ eJ') (fun j => K' (eJ' j)) := by
  obtain ⟨e, he⟩ := h
  refine ⟨(eJ.trans e).trans eJ'.symm, fun j => ?_⟩
  have hb : eJ' (((eJ.trans e).trans eJ'.symm) j) = e (eJ j) := eJ'.apply_symm_apply _
  simp only [Function.comp_apply, hb]
  exact he (eJ j)

theorem Cov.sumElim {I I' J J' : Type*} {ω : I → RWalk hD RW} {K : I → Quad T N → E₁ →L[ℂ] E₂}
    {ω' : I' → RWalk hD' RW} {K' : I' → Quad T' N → E₁' →L[ℂ] E₂'} {ν : J → RWalk hD RW}
    {L : J → Quad T N → E₁ →L[ℂ] E₂} {ν' : J' → RWalk hD' RW} {L' : J' → Quad T' N → E₁' →L[ℂ] E₂'}
    (h : Cov W Q T₁ T₂ ω K ω' K') (h₂ : Cov W Q T₁ T₂ ν L ν' L') :
    Cov W Q T₁ T₂ (Sum.elim ω ν) (Sum.elim K L) (Sum.elim ω' ν') (Sum.elim K' L') := by
  obtain ⟨e, he⟩ := h
  obtain ⟨e₂, he₂⟩ := h₂
  refine ⟨Equiv.sumCongr e e₂, fun ι => ?_⟩
  rcases ι with i | j
  · exact he i
  · exact he₂ j

theorem Cov.comp_left {I I' : Type*} {ω : I → RWalk hD RW} {K : I → Quad T N → E₁ →L[ℂ] E₂}
    {ω' : I' → RWalk hD' RW} {K' : I' → Quad T' N → E₁' →L[ℂ] E₂'} (h : Cov W Q T₁ T₂ ω K ω' K')
    (M : E₂ →L[ℂ] E₃) (M' : E₂' →L[ℂ] E₃') (hMM : ∀ g, M' (T₂ g) = T₃ (M g)) :
    Cov W Q T₁ T₃ ω (fun ι Φ => M.comp (K ι Φ)) ω' (fun ι Φ => M'.comp (K' ι Φ)) := by
  obtain ⟨e, he⟩ := h
  refine ⟨e, fun ι => ⟨(he ι).1, fun Φ f => ?_⟩⟩
  simp only [ContinuousLinearMap.comp_apply]
  rw [(he ι).2 Φ f, hMM]

theorem Cov.comp_right {I I' : Type*} {ω : I → RWalk hD RW} {K : I → Quad T N → E₂ →L[ℂ] E₃}
    {ω' : I' → RWalk hD' RW} {K' : I' → Quad T' N → E₂' →L[ℂ] E₃'} (h : Cov W Q T₂ T₃ ω K ω' K')
    (M : E₁ →L[ℂ] E₂) (M' : E₁' →L[ℂ] E₂') (hMM : ∀ g, M' (T₁ g) = T₂ (M g)) :
    Cov W Q T₁ T₃ ω (fun ι Φ => (K ι Φ).comp M) ω' (fun ι Φ => (K' ι Φ).comp M') := by
  obtain ⟨e, he⟩ := h
  refine ⟨e, fun ι => ⟨(he ι).1, fun Φ f => ?_⟩⟩
  simp only [ContinuousLinearMap.comp_apply]
  rw [hMM, (he ι).2 Φ (M f)]

theorem Cov.congr {I I' : Type*} {ω : I → RWalk hD RW} {K L : I → Quad T N → E₁ →L[ℂ] E₂}
    {ω' : I' → RWalk hD' RW} {K' L' : I' → Quad T' N → E₁' →L[ℂ] E₂'} (h : Cov W Q T₁ T₂ ω K ω' K')
    (hL : ∀ ι Φ, L ι Φ = K ι Φ) (hL' : ∀ ι Φ, L' ι Φ = K' ι Φ) : Cov W Q T₁ T₂ ω L ω' L' := by
  obtain ⟨e, he⟩ := h
  exact ⟨e, fun ι => ⟨(he ι).1, fun Φ f => by rw [hL, hL']; exact (he ι).2 Φ f⟩⟩

theorem Cov.neg {I I' : Type*} {ω : I → RWalk hD RW} {K : I → Quad T N → E₁ →L[ℂ] E₂}
    {ω' : I' → RWalk hD' RW} {K' : I' → Quad T' N → E₁' →L[ℂ] E₂'} (h : Cov W Q T₁ T₂ ω K ω' K')
    (hT₂ : ∀ g, T₂ (-g) = -T₂ g) : Cov W Q T₁ T₂ ω (fun ι Φ => -K ι Φ) ω' (fun ι Φ => -K' ι Φ) := by
  obtain ⟨e, he⟩ := h
  refine ⟨e, fun ι => ⟨(he ι).1, fun Φ f => ?_⟩⟩
  simp only [ContinuousLinearMap.neg_apply]
  rw [(he ι).2 Φ f, hT₂]

end Combinators

end PermGrid
end CoreLean
