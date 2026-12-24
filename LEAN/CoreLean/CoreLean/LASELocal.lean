module

public import CoreLean.LAJLocal
public import CoreLean.LAZGeom
public import CoreLean.WalkProductI
public import CoreLean.SecondEntry2

@[expose] public section

/-! # `lem:second-entry` with the configurations agreeing on the set of the walk only

BALABAN_CORE.tex, `lem:second-entry`(i) for quadruples on `X(ω)`: the terms take the same values at two admissible
quadruples "with the same configuration and the same second entry at the interior bonds". The formalisation's
quadruples are given on the torus, and `SEProper` asks for the same configuration everywhere; the terms read the
quadruple on `X(ω)` only (`lem:walk-locality`, (W2) of `IsWalkFamily`, `local_quad`). So the configurations need to
agree on the bonds of `X(ω)` only (`SEProper.of_local`): the quadruple `Φ'' = (Φ.U, Φ'.K, Φ'.ψ, Φ'.p)` agrees with `Φ'`
on `X(ω)`, hence gives the same term and is admissible there (the local domains read the quadruple on the sets
`enl q (r + 9) ⊂ X(ω)`, `admissible_of_eqOn`), its second entry is that of `Φ'` at the interior bonds of `X(ω)`
(`quadJ_congr_interior`), and it has the configuration of `Φ`.
* `admissible_of_eqOn`, `SEProper.of_local`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies WalkBridge PartitionUnity WalkLocal LatticePaths

variable {N : ℕ} [NeZero N] {T : SeqDom} {hM : 12 ≤ T.L ^ T.mM} {hR : 12 * T.L ≤ T.R} {ΩD : Set (Tor (ellT T.L T.mT))}
  {RW : ℕ} {hD : GridDirichlet T hM hR ΩD}

/-- **Admissibility passes to a quadruple which agrees on the set**, for local domains. -/
theorem admissible_of_eqOn {G : GaugeGroup N} {𝔔 : DomFamily (S := T) (hM := hM) (hR := hR) (N := N)}
    (hloc : IsLocalDomains G 𝔔) {X : Set (Site (SequenceAverages.N0 T))} {Φ Φ' : Quad T N} (hEq : Φ.EqOn Φ' X)
    (h : WalkFamilies.Admissible hD RW 𝔔 X Φ) : WalkFamilies.Admissible hD RW 𝔔 X Φ' :=
  fun q r hq hr hqX => (hloc.1 q r Φ Φ' (hEq.mono hqX)).1 (h q r hq hr hqX)

variable {E₁ E₂ : Type*} [TopologicalSpace E₁] [AddCommMonoid E₁] [Module ℂ E₁] [TopologicalSpace E₂]
  [AddCommMonoid E₂] [Module ℂ E₂]

/-- **`lem:second-entry`(i) with the configurations agreeing on the bonds of `X(ω)` only** (see the module
documentation). -/
theorem SEProper.of_local {G : GaugeGroup N} {𝔔 : DomFamily (S := T) (hM := hM) (hR := hR) (N := N)}
    {Ok : Quad T N → Prop} {I : Type*} {ω : I → RWalk hD RW} {K : I → Quad T N → E₁ →L[ℂ] E₂}
    (hSE : SEProper 𝔔 Ok ω K) (hlocK : ∀ ι Φ Φ', Φ.EqOn Φ' (ω ι).X → K ι Φ = K ι Φ') (hloc : IsLocalDomains G 𝔔)
    (hOk : ∀ Φ Φ' : Quad T N, Ok Φ → Ok Φ' → Ok ⟨Φ.U, Φ'.K, Φ'.ψ, Φ'.p⟩) (ι : I) (Φ Φ' : Quad T N)
    (hO : Ok Φ) (hO' : Ok Φ') (hadm : WalkFamilies.Admissible hD RW 𝔔 (ω ι).X Φ)
    (hadm' : WalkFamilies.Admissible hD RW 𝔔 (ω ι).X Φ')
    (hU : ∀ ν y, y ∈ (ω ι).X → y + unit _ ν ∈ (ω ι).X → Φ'.U ν y = Φ.U ν y) (hJ : JAgree (ω ι).X Φ Φ') :
    K ι Φ' = K ι Φ := by
  set Φ'' : Quad T N := ⟨Φ.U, Φ'.K, Φ'.ψ, Φ'.p⟩ with hΦ''
  have hEq : Φ'.EqOn Φ'' (ω ι).X :=
    ⟨fun _ _ => rfl, fun μ y hy hy' => ⟨hU μ y hy hy', rfl⟩, fun _ _ _ _ _ _ _ => rfl⟩
  have h1 : K ι Φ' = K ι Φ'' := hlocK ι Φ' Φ'' hEq
  have hadm'' : WalkFamilies.Admissible hD RW 𝔔 (ω ι).X Φ'' := admissible_of_eqOn hloc hEq hadm'
  have hJ'' : JAgree (ω ι).X Φ Φ'' := by
    intro μ x hsix
    have hI := WalkFamilies.six_interior (subset_refl _) hsix
    have e : Φ''.J μ x = Φ'.J μ x :=
      quadJ_congr_interior hI (fun ν y hy hy' => (hU ν y hy hy').symm) rfl rfl rfl
    rw [e]
    exact hJ μ x hsix
  rw [h1]
  exact hSE ι Φ Φ'' hO (hOk Φ Φ' hO hO') hadm hadm'' rfl hJ''

end GridMaps
end CoreLean
