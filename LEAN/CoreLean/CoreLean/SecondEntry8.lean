module

public import CoreLean.SecondEntry3
public import CoreLean.SecondEntry4
public import CoreLean.SecondEntry7

@[expose] public section

/-! # `lem:second-entry`, SE8: terms reading the configuration only, and terms reading sources through `f_𝔰`

* `UOnly K`: the terms read the quadruple through its configuration only ("the families whose terms do not depend
  on the second entry" of the proof of the lemma). Closed under unions, products, compositions, sums, multiples, and
  the products along lists (`UOnly.sumElim`, `UOnly.prodK`, `UOnly.comp_left`, `UOnly.comp_right`, `UOnly.add`,
  `UOnly.smul`, `UOnly.neg`, `UOnly.foldr`); a family with `K_ι(Φ) = K_ι(𝐔, 0, 0, 0)` has it (`UOnly.of_reset`); and
  it implies the property (i) (`UOnly.seProper`).
* `SEReads ω K`: the terms act on sources in divergence form through their `1`-forms at the sites of `□̃⁰` for the
  last cube `□` of the walk (the property (ii), with the region on which the `1`-form is read). The units `𝒰_□`,
  `𝒱_□` on the walks `(□)` have it (`seReads_unitU`, `seReads_unitV`, from `unitU_read`, `unitV_read`), and a
  product has it when its right factor has it, the last cube of the composed walk being that of the right factor
  (`RWalk.last_of_append` of `LW1b`, `SEReads.prodK`); unions (`SEReads.sumElim`).
-/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity GridMaps

variable {N : ℕ} {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R} {ΩD : Set (Tor (ellT S.L S.mT))}
  {hD : GridDirichlet S hM hR ΩD} {RW : ℕ}

local notation "E3" => Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)

section UOnly

variable {E₁ E₂ E₃ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
  [NormedAddCommGroup E₃] [NormedSpace ℂ E₃]

/-- **The terms read the quadruple through its configuration only.** -/
def UOnly {I : Type*} (K : I → Quad S N → E₁ →L[ℂ] E₂) : Prop :=
  ∀ ι (Φ Φ' : Quad S N), Φ'.U = Φ.U → K ι Φ' = K ι Φ

lemma UOnly.of_reset {I : Type*} {K : I → Quad S N → E₁ →L[ℂ] E₂} (h : ∀ ι Φ, K ι Φ = K ι Φ.reset) : UOnly K :=
  fun ι Φ Φ' hU => by rw [h ι Φ, h ι Φ', Quad.reset_congr hU]

lemma UOnly.sumElim {I J : Type*} {K : I → Quad S N → E₁ →L[ℂ] E₂} {L : J → Quad S N → E₁ →L[ℂ] E₂}
    (h : UOnly K) (h' : UOnly L) : UOnly (Sum.elim K L) := by
  rintro (ι | κ)
  · exact h ι
  · exact h' κ

lemma UOnly.prodK {I J : Type*} {ω : I → RWalk hD RW} {ω' : J → RWalk hD RW} {K : I → Quad S N → E₂ →L[ℂ] E₃}
    {K' : J → Quad S N → E₁ →L[ℂ] E₂} (h : UOnly K) (h' : UOnly K') : UOnly (prodK (ω := ω) (ω' := ω') K K') :=
  fun x Φ Φ' hU => by
    show (K x.1.1 Φ').comp (K' x.1.2 Φ') = (K x.1.1 Φ).comp (K' x.1.2 Φ)
    rw [h _ Φ Φ' hU, h' _ Φ Φ' hU]

lemma UOnly.comp_left {I : Type*} {K : I → Quad S N → E₁ →L[ℂ] E₂} (h : UOnly K) (A : E₂ →L[ℂ] E₃) :
    UOnly (fun ι Φ => A.comp (K ι Φ)) :=
  fun ι Φ Φ' hU => by dsimp only; rw [h ι Φ Φ' hU]

lemma UOnly.comp_right {I : Type*} {K : I → Quad S N → E₂ →L[ℂ] E₃} (h : UOnly K) (A : E₁ →L[ℂ] E₂) :
    UOnly (fun ι Φ => (K ι Φ).comp A) :=
  fun ι Φ Φ' hU => by dsimp only; rw [h ι Φ Φ' hU]

lemma UOnly.add {I : Type*} {K L : I → Quad S N → E₁ →L[ℂ] E₂} (h : UOnly K) (h' : UOnly L) :
    UOnly (fun ι Φ => K ι Φ + L ι Φ) :=
  fun ι Φ Φ' hU => by dsimp only; rw [h ι Φ Φ' hU, h' ι Φ Φ' hU]

lemma UOnly.smul {I : Type*} {K : I → Quad S N → E₁ →L[ℂ] E₂} (h : UOnly K) (c : I → ℂ) :
    UOnly (fun ι Φ => c ι • K ι Φ) :=
  fun ι Φ Φ' hU => by dsimp only; rw [h ι Φ Φ' hU]

lemma UOnly.neg {I : Type*} {K : I → Quad S N → E₁ →L[ℂ] E₂} (h : UOnly K) : UOnly (fun ι Φ => -K ι Φ) :=
  fun ι Φ Φ' hU => by dsimp only; rw [h ι Φ Φ' hU]

/-- The products along lists of the terms of a family reading the configuration only. -/
lemma UOnly.foldr {I J : Type*} {R : I → Quad S N → E₁ →L[ℂ] E₁} (h : UOnly R) (l : J → List I) :
    UOnly (fun j Φ => (l j).foldr (fun ι A => (R ι Φ).comp A) (ContinuousLinearMap.id ℂ E₁)) := by
  intro j Φ Φ' hU
  dsimp only
  induction l j with
  | nil => rfl
  | cons a t ih => simp only [List.foldr_cons]; rw [h a Φ Φ' hU, ih]

/-- **A family reading the configuration only has the property (i).** -/
lemma UOnly.seProper {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} {Ok : Quad S N → Prop} {I : Type*}
    {ω : I → RWalk hD RW} {K : I → Quad S N → E₁ →L[ℂ] E₂} (h : UOnly K) : SEProper 𝔔 Ok ω K :=
  SEProper.of_U ω K h

end UOnly

section Reads

variable {E E' : Type*} [TopologicalSpace E] [AddCommMonoid E] [Module ℂ E] [TopologicalSpace E']
  [AddCommMonoid E'] [Module ℂ E']

/-- **The terms read their argument, a source in divergence form, through its `1`-form on `□̃⁰`** for the last cube
`□` of the walk. -/
def SEReads {I : Type*} (ω : I → RWalk hD RW) (K : I → Quad S N → E3 →L[ℂ] E) : Prop :=
  ∀ ι (Φ : Quad S N) (s s' : E3), (∀ ν x, x ∈ enl (ω ι).last.1 0 → fSource Φ.U s ν x = fSource Φ.U s' ν x) →
    K ι Φ s = K ι Φ s'

lemma SEReads.sumElim {I J : Type*} {ω : I → RWalk hD RW} {ν : J → RWalk hD RW} {K : I → Quad S N → E3 →L[ℂ] E}
    {L : J → Quad S N → E3 →L[ℂ] E} (h : SEReads ω K) (h' : SEReads ν L) :
    SEReads (Sum.elim ω ν) (Sum.elim K L) := by
  rintro (ι | κ)
  · exact h ι
  · exact h' κ

/-- **A product whose right factor reads through the `1`-form reads through it.** -/
lemma SEReads.prodK {I J : Type*} {ω : I → RWalk hD RW} {ω' : J → RWalk hD RW} (K : I → Quad S N → E' →L[ℂ] E)
    {K' : J → Quad S N → E3 →L[ℂ] E'} (h' : SEReads ω' K') :
    SEReads (prodW ω ω') (prodK (ω := ω) (ω' := ω') K K') := by
  intro x Φ s s' hs
  have hl : (prodW ω ω' x).last = (ω' x.1.2).last := RWalk.last_of_append (prodW_cubes ω ω' x)
  rw [hl] at hs
  show (K x.1.1 Φ) (K' x.1.2 Φ s) = (K x.1.1 Φ) (K' x.1.2 Φ s')
  rw [h' x.1.2 Φ s s' hs]

omit [TopologicalSpace E] [AddCommMonoid E] [Module ℂ E] [TopologicalSpace E'] [AddCommMonoid E'] [Module ℂ E'] in
/-- The last cube of the walk `(□)` is `□`. -/
lemma walkZ_last (q : DCube hD) : (walkZ hD RW q).last = (q.1, 0) := by
  unfold RWalk.last
  simp only [walkZ_cubes, List.getLast_singleton]

variable [NeZero N] {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM) {G : GaugeGroup N} (hG : G.LieInput)

/-- **The units `𝒰_□` read the source through its `1`-form on `□̃⁰`.** -/
lemma seReads_unitU :
    SEReads (walkZ hD RW) (fun (q : DCube hD) (Φ : Quad S N) =>
      LinearMap.toContinuousLinearMap (unitU (hD := hD) hme heM hG q.1 Φ.U)) := by
  intro q Φ s s' hs
  rw [walkZ_last] at hs
  exact GridMaps.unitU_read hme heM hG q.1 Φ.U hs

/-- **The units `𝒱_□` read the source through its `1`-form on `□̃⁰`.** -/
lemma seReads_unitV :
    SEReads (walkZ hD RW) (fun (q : DCube hD) (Φ : Quad S N) =>
      LinearMap.toContinuousLinearMap (unitV (hD := hD) hme heM hG q.1 Φ.U)) := by
  intro q Φ s s' hs
  rw [walkZ_last] at hs
  exact GridMaps.unitV_read hme heM hG q.1 Φ.U hs

end Reads

end WalkFamilies
end CoreLean
