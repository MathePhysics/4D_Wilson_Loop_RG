module

public import CoreLean.WilsonLoop.Lattice.GaugeTransform
public import CoreLean.BGA5
public import CoreLean.WilsonLoop.ForMathlib.Analysis.CStarAlgebra.Matrix
public import CoreLean.GridFam
public import CoreLean.GridBox
public import CoreLean.WilsonLoop.Core.Grid
public import CoreLean.RealWalkFamiliesII
public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Algebra.Lie.Semisimple.Basic
public import Mathlib.Algebra.Lie.TraceForm
public import Mathlib.Analysis.CStarAlgebra.Unitary.Connected
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.GroupTheory.GroupAction.Blocks
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.MeasureTheory.Measure.Complex
public import Mathlib.MeasureTheory.Measure.Haar.MulEquivHaarChar
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.MeasureTheory.VectorMeasure.WithDensity

@[expose] public section

/-! # The real versions of families under grid maps

The real version `𝒦^♯_ι(q) = ½(𝒦_ι(q) + \overline{𝒦_ι(q̄)})` (`realTerm`, `lem:real-walk-families`(ii)) of a family is
carried with the family, with the same bijection, when the local domains are invariant under the conjugation `q ↦ q̄`
of the quadruples and the transports commute with the adjoints of the objects: the conjugate of a quadruple which agrees
with the transport of `Φ` agrees with the transport of `Φ̄` (`eqOn_conj`), the transports being taken pointwise
(`transportQuad_map`). So `eq:walk-locality` holds for the real versions (`FamTransport.real`).
* `GridMap.eqOn_conj`, `FamTransport.real`. -/

open scoped Matrix Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies WalkBridge PartitionUnity WalkLocal

variable {N n : ℕ} {T T' : SeqDom} {hM : 12 ≤ T.L ^ T.mM} {hR : 12 * T.L ≤ T.R} {hM' : 12 ≤ T'.L ^ T'.mM}
  {hR' : 12 * T'.L ≤ T'.R} {X : Set (Site (SequenceAverages.N0 T))} {RW : ℕ}
  {ΩD : Set (Tor (ellT T.L T.mT))} {hD : GridDirichlet T hM hR ΩD} [Fact (T.IsWide ΩD)]
  {ΩD : Set (Tor (ellT (T').L (T').mT))} {hD' : GridDirichlet T' hM' hR' ΩD} [Fact ((T').IsWide ΩD)]

/-- **The conjugate of a quadruple agreeing with a transport agrees with the transport of the conjugate.** -/
lemma GridMap.eqOn_conj (τ : GridMap T T' n X) {Y : Set (Site (SequenceAverages.N0 T))} (hY : Y ⊆ X)
    {Φ : Quad T N} {Φ' : Quad T' N} (h : τ.QuadCorr Y Φ Φ') :
    τ.QuadCorr Y Φ.conj Φ'.conj := by
  obtain ⟨⟨h1, h2, h3⟩, hg⟩ := h
  refine ⟨⟨fun x hx => ?_, fun μ x hx hx' => ⟨?_, ?_⟩, fun μ ν x hx a b c => ?_⟩, hg.imp id fun hg x hx => (hg x hx).conj⟩
  · obtain ⟨z, hz, rfl⟩ := hx
    show (Φ'.ψ (τ.map z)).conjTranspose = (τ.transportQuad Y Φ.conj).ψ (τ.map z)
    rw [h1 _ ⟨z, hz, rfl⟩, (τ.transportQuad_map Φ hz (hY hz)).2.2.1, (τ.transportQuad_map Φ.conj hz (hY hz)).2.2.1]
    rfl
  · obtain ⟨z, hz, rfl⟩ := hx
    obtain ⟨μ, rfl⟩ := τ.σ.surjective μ
    show (star (Φ'.U (τ.σ μ) (τ.map z)))⁻¹ = (τ.transportQuad Y Φ.conj).U (τ.σ μ) (τ.map z)
    rw [(h2 _ _ ⟨z, hz, rfl⟩ hx').1, (τ.transportQuad_map Φ hz (hY hz)).1 μ,
      (τ.transportQuad_map Φ.conj hz (hY hz)).1 μ]
    rfl
  · obtain ⟨z, hz, rfl⟩ := hx
    obtain ⟨μ, rfl⟩ := τ.σ.surjective μ
    show (Φ'.p (τ.σ μ) (τ.map z)).conjTranspose = (τ.transportQuad Y Φ.conj).p (τ.σ μ) (τ.map z)
    rw [(h2 _ _ ⟨z, hz, rfl⟩ hx').2, (τ.transportQuad_map Φ hz (hY hz)).2.2.2 μ,
      (τ.transportQuad_map Φ.conj hz (hY hz)).2.2.2 μ]
    rfl
  · obtain ⟨z, hz, rfl⟩ := hx
    obtain ⟨μ, rfl⟩ := τ.σ.surjective μ
    obtain ⟨ν, rfl⟩ := τ.σ.surjective ν
    show (Φ'.K (τ.σ μ) (τ.σ ν) (τ.map z)).conjTranspose = (τ.transportQuad Y Φ.conj).K (τ.σ μ) (τ.σ ν) (τ.map z)
    rw [h3 _ _ _ ⟨z, hz, rfl⟩ a b c, (τ.transportQuad_map Φ hz (hY hz)).2.1 μ ν,
      (τ.transportQuad_map Φ.conj hz (hY hz)).2.1 μ ν]
    rfl

/-- **`eq:walk-locality` for the real version of a family** (`lem:real-walk-families`(ii)), with the bijection of the
family, on local domains invariant under the conjugation, for transports which commute with the adjoints of the
objects (the second one linear). -/
theorem FamTransport.real {τ : GridMap T T' n X} {hk : T'.k = T.k} {E₁ E₂ E₁' E₂' : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℂ E₁] [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [NormedAddCommGroup E₁'] [NormedSpace ℂ E₁']
    [NormedAddCommGroup E₂'] [NormedSpace ℂ E₂'] {κ₁ : ObjKind (N := N) (S := T) E₁} {κ₂ : ObjKind (N := N) (S := T) E₂}
    {κ₁' : ObjKind (N := N) (S := T') E₁'} {κ₂' : ObjKind (N := N) (S := T') E₂'} (c₁ : κ₁.ConjStr)
    (c₂ : κ₂.ConjStr) (c₁' : κ₁'.ConjStr) (c₂' : κ₂'.ConjStr) {T₁ : E₁ → E₁'} (L₂ : E₂ →ₗ[ℂ] E₂')
    {𝔔 : DomFamily (S := T) (hM := hM) (hR := hR) (N := N)} (h𝔔 : ConjInvariant 𝔔)
    (hc₁ : ∀ f, T₁ (c₁.star f) = c₁'.star (T₁ f)) (hc₂ : ∀ g, L₂ (c₂.star g) = c₂'.star (L₂ g)) {I I' : Type*}
    {ω : I → RWalk hD RW} {K : I → Quad T N → E₁ →L[ℂ] E₂} {ω' : I' → RWalk hD' RW}
    {K' : I' → Quad T' N → E₁' →L[ℂ] E₂'}
    (h : FamTransport τ hk T₁ L₂ 𝔔 (fun w => w.X) (fun w => w.X) ω K ω' K') :
    FamTransport τ hk T₁ L₂ 𝔔 (fun w => w.X) (fun w => w.X) ω (realTerm c₁ c₂ K) ω' (realTerm c₁' c₂' K') := by
  obtain ⟨e, he⟩ := h
  refine ⟨e, fun ι => ⟨(he ι).1, fun Φ Φ' hΦ hE f => ?_⟩⟩
  rw [realTerm_apply, realTerm_apply, ← hc₁, (he ι).2 Φ Φ' hΦ hE f,
    (he ι).2 Φ.conj Φ'.conj (Admissible.conj h𝔔 hΦ) (τ.eqOn_conj ι.2 hE) (c₁.star f), ← hc₂, ← map_add, ← map_smul]

end GridMaps
end CoreLean
