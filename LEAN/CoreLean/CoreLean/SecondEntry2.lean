module

public import CoreLean.GridFam
public import CoreLean.PermCov
public import CoreLean.SecondEntry1
public import CoreLean.WilsonLoop.Lattice.PlaqIn

@[expose] public section

/-! # `lem:second-entry`, SE2: proper families and the combinators

The property (i) of `lem:second-entry` for a family `(K_ι)` with walks `ω`: for admissible quadruples `Φ`, `Φ'` on
`X(ω(ι))` with the same configuration whose second entries `𝐉 = D^*_𝐔K + D_𝐔ψ + p` agree at the bonds of `X(ω(ι))` all
of whose plaquettes are plaquettes of this set (`JAgree`), `K_ι(Φ') = K_ι(Φ)` (`SEProper`). The quadruples of the
formalisation are given on the torus; the core's statement for quadruples on `X(ω(ι))` follows by extending both with
one configuration, the terms reading the quadruple on their region only (`lem:walk-locality`).

The property passes to the families formed by the combinators of the walk calculus, as in the proof of the lemma
(the operation (1) and the reindexings). The predicate `Ok` carries the properties which the core's quadruples have by
definition and the formalisation's do not (a configuration in `G^c`, antisymmetric `2`-forms): `SEProper.equiv`, `SEProper.sumElim`, `SEProper.comp_left`,
`SEProper.comp_right`, `SEProper.product` (the walk of a product being the concatenation, `X` of the union). A family
whose terms read the configuration only is proper (`SEProper.of_U`).
-/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies WalkBridge PartitionUnity WalkLocal LatticePaths

variable {N : ℕ} {T : SeqDom} {hM : 12 ≤ T.L ^ T.mM} {hR : 12 * T.L ≤ T.R} {ΩD : Set (Tor (ellT T.L T.mT))}
  {RW : ℕ} {hD : GridDirichlet T hM hR ΩD}

/-- **The second entries agree at the interior bonds of `Y`**: the bonds all of whose six plaquettes lie in `Y`. -/
def JAgree (Y : Set (Site (SequenceAverages.N0 T))) (Φ Φ' : Quad T N) : Prop :=
  ∀ μ x, SupportCont.Six (PlaqIn Y) μ x → Φ'.J μ x = Φ.J μ x

/-- The agreement passes to the subsets. -/
lemma JAgree.mono {Y Y₁ : Set (Site (SequenceAverages.N0 T))} (hY : Y₁ ⊆ Y) {Φ Φ' : Quad T N}
    (h : JAgree Y Φ Φ') : JAgree Y₁ Φ Φ' := by
  intro μ x hsix
  refine h μ x fun ν hν => ?_
  obtain ⟨h1, h2⟩ := hsix ν hν
  exact ⟨⟨hY h1.1, hY h1.2.1, hY h1.2.2.1, hY h1.2.2.2⟩, ⟨hY h2.1, hY h2.2.1, hY h2.2.2.1, hY h2.2.2.2⟩⟩

/-- Admissibility passes to the subsets. -/
lemma seAdm_mono {𝔔 : DomFamily (S := T) (hM := hM) (hR := hR) (N := N)}
    {Y Y₁ : Set (Site (SequenceAverages.N0 T))} (hY : Y₁ ⊆ Y) {Φ : Quad T N}
    (h : WalkFamilies.Admissible hD RW 𝔔 Y Φ) : WalkFamilies.Admissible hD RW 𝔔 Y₁ Φ :=
  fun q r hq hr hqY => h q r hq hr (hqY.trans hY)

variable {E₁ E₂ E₃ : Type*} [TopologicalSpace E₁] [AddCommMonoid E₁] [Module ℂ E₁] [TopologicalSpace E₂]
  [AddCommMonoid E₂] [Module ℂ E₂] [TopologicalSpace E₃] [AddCommMonoid E₃] [Module ℂ E₃]

/-- **The property (i) of `lem:second-entry`** for a family (see the module documentation). -/
def SEProper (𝔔 : DomFamily (S := T) (hM := hM) (hR := hR) (N := N)) (Ok : Quad T N → Prop) {I : Type*}
    (ω : I → RWalk hD RW) (K : I → Quad T N → E₁ →L[ℂ] E₂) : Prop :=
  ∀ ι (Φ Φ' : Quad T N), Ok Φ → Ok Φ' → WalkFamilies.Admissible hD RW 𝔔 (ω ι).X Φ →
    WalkFamilies.Admissible hD RW 𝔔 (ω ι).X Φ' → Φ'.U = Φ.U → JAgree (ω ι).X Φ Φ' → K ι Φ' = K ι Φ

variable {𝔔 : DomFamily (S := T) (hM := hM) (hR := hR) (N := N)} {Ok : Quad T N → Prop}

/-- **A family whose terms read the configuration only is proper.** -/
theorem SEProper.of_U {I : Type*} (ω : I → RWalk hD RW) (K : I → Quad T N → E₁ →L[ℂ] E₂)
    (hK : ∀ ι (Φ Φ' : Quad T N), Φ'.U = Φ.U → K ι Φ' = K ι Φ) : SEProper 𝔔 Ok ω K :=
  fun ι Φ Φ' _ _ _ _ hU _ => hK ι Φ Φ' hU

/-- Reindexing. -/
theorem SEProper.equiv {I J : Type*} {ω : I → RWalk hD RW} {K : I → Quad T N → E₁ →L[ℂ] E₂}
    (h : SEProper 𝔔 Ok ω K) (e : J → I) : SEProper 𝔔 Ok (fun j => ω (e j)) (fun j => K (e j)) :=
  fun j => h (e j)

/-- Disjoint union. -/
theorem SEProper.sumElim {I J : Type*} {ω : I → RWalk hD RW} {K : I → Quad T N → E₁ →L[ℂ] E₂}
    {ν : J → RWalk hD RW} {L : J → Quad T N → E₁ →L[ℂ] E₂} (h : SEProper 𝔔 Ok ω K) (h' : SEProper 𝔔 Ok ν L) :
    SEProper 𝔔 Ok (Sum.elim ω ν) (Sum.elim K L) := by
  rintro (ι | κ)
  · exact h ι
  · exact h' κ

/-- Composition on the left with a fixed operator. -/
theorem SEProper.comp_left {I : Type*} {ω : I → RWalk hD RW} {K : I → Quad T N → E₁ →L[ℂ] E₂}
    (h : SEProper 𝔔 Ok ω K) (A : E₂ →L[ℂ] E₃) : SEProper 𝔔 Ok ω (fun ι Φ => A.comp (K ι Φ)) :=
  fun ι Φ Φ' hO hO' hΦ hΦ' hU hJ => by dsimp only; rw [h ι Φ Φ' hO hO' hΦ hΦ' hU hJ]

/-- Composition on the right with a fixed operator. -/
theorem SEProper.comp_right {I : Type*} {ω : I → RWalk hD RW} {K : I → Quad T N → E₂ →L[ℂ] E₃}
    (h : SEProper 𝔔 Ok ω K) (A : E₁ →L[ℂ] E₂) : SEProper 𝔔 Ok ω (fun ι Φ => (K ι Φ).comp A) :=
  fun ι Φ Φ' hO hO' hΦ hΦ' hU hJ => by dsimp only; rw [h ι Φ Φ' hO hO' hΦ hΦ' hU hJ]

/-- **The product of two proper families** (the operation (1)), with the walks of the concatenated cubes. -/
theorem SEProper.product {I J : Type*} {ω : I → RWalk hD RW} {K : I → Quad T N → E₂ →L[ℂ] E₃}
    {ν : J → RWalk hD RW} {L : J → Quad T N → E₁ →L[ℂ] E₂} (h : SEProper 𝔔 Ok ω K) (h' : SEProper 𝔔 Ok ν L)
    {P : I × J → Prop} (W : {q : I × J // P q} → RWalk hD RW)
    (hW : ∀ q, (W q).cubes = (ω q.1.1).cubes ++ (ν q.1.2).cubes) :
    SEProper 𝔔 Ok W (fun q Φ => (K q.1.1 Φ).comp (L q.1.2 Φ)) := by
  intro q Φ Φ' hO hO' hΦ hΦ' hU hJ
  dsimp only
  have hX := RWalk.X_of_append (hW q)
  have h1 : (ω q.1.1).X ⊆ (W q).X := by rw [hX]; exact subset_union_left
  have h2 : (ν q.1.2).X ⊆ (W q).X := by rw [hX]; exact subset_union_right
  rw [h q.1.1 Φ Φ' hO hO' (seAdm_mono h1 hΦ) (seAdm_mono h1 hΦ') hU (hJ.mono h1),
    h' q.1.2 Φ Φ' hO hO' (seAdm_mono h2 hΦ) (seAdm_mono h2 hΦ') hU (hJ.mono h2)]

end GridMaps
end CoreLean
