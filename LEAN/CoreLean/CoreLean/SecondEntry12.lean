module

public import CoreLean.LW2a
public import CoreLean.SecondEntry8
public import CoreLean.SecondEntry11

@[expose] public section

/-! # `lem:second-entry`, SE12: the divergence walks read the `1`-form; the Landau products

* `SEReads.dwK`, `seReads_dwTK`: every term of `lem:divergence-walks` has one of the units `𝒰_□`, `𝒱_□` as its right
  factor, on the last cube of its walk; so the family acts on sources in divergence form through their `1`-forms
  (the property (ii)).
* `SE1Form`: the `1`-forms of the terms with values in sources in divergence form agree at two quadruples with the
  same configuration whose second entries agree at the interior bonds of the set of the walk (the property (i) for
  such families); `se1Form_vwTIIK` for `lem:vertex-walks`(ii), from `vwTIIK_fSource`, at the quadruples `VOk` with
  the configuration in `G^c` and antisymmetric `2`-forms.
* `SEProper.readProd`: the product `W·𝒱` of a family reading the configuration only and the source through its
  `1`-form on the last cube with a family with `SE1Form` has the property (i): the right factors have the same
  `1`-forms at the two quadruples, and the left factor reads only them (the case of a product (1) in the proof of
  the lemma). For the terms `ℛ_ι = W'_ι₁𝒱_ι₂` of `lem:landau-walks` (`seProper_lwR`).
* `SEProper.lwKP`: the products `ℛ_{ι₁}⋯ℛ_{ιₙ}F_κ` of `lem:landau-walks`(ii) have the property (i) when `(ℛ_ι)` and
  `(F_κ)` have it: every factor is a term of a walk whose set lies in the set of the product.
-/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity GridMaps

variable {N : ℕ} [NeZero N] {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
  {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} [Fact (S.IsWide ΩD)] {RW : ℕ}

local notation "E3" => Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)
local notation "F1" => Form1 N (SequenceAverages.N0 S)

/-- **The family of `lem:divergence-walks` reads the source through its `1`-form** on the last cube. -/
theorem SEReads.dwK {IG IP IU IV : Type} {ωG : IG → RWalk hD RW} {ωP : IP → RWalk hD RW} {ωU : IU → RWalk hD RW}
    {ωV : IV → RWalk hD RW} (KG : IG → Quad S N → F1 →L[ℂ] F1) (KP : IP → Quad S N → F1 →L[ℂ] F1)
    {KU : IU → Quad S N → E3 →L[ℂ] F1} {KV : IV → Quad S N → E3 →L[ℂ] F1} (hU : SEReads ωU KU)
    (hV : SEReads ωV KV) : SEReads (dwW ωG ωP ωU ωV) (dwK (ωG := ωG) (ωP := ωP) (ωU := ωU) (ωV := ωV) KG KP KU KV) := by
  with_reducible apply SEReads.sumElim hU
  with_reducible apply SEReads.sumElim
  · with_reducible exact SEReads.prodK KG hV
  · with_reducible exact SEReads.prodK KG (SEReads.prodK KP hU)

/-- **The `1`-forms of the terms agree** at quadruples with the same configuration and second entries equal at the
interior bonds of the set of the walk. -/
def SE1Form {E : Type*} [TopologicalSpace E] [AddCommMonoid E] [Module ℂ E] (Ok : Quad S N → Prop) {I : Type*}
    (ω : I → RWalk hD RW) (K : I → Quad S N → E →L[ℂ] E3) : Prop :=
  ∀ ι (Φ Φ' : Quad S N), Ok Φ → Ok Φ' → Φ'.U = Φ.U → JAgree (ω ι).X Φ Φ' → ∀ A,
    fSource Φ.U (K ι Φ' A) = fSource Φ.U (K ι Φ A)

/-- **The products of a reader with a family whose `1`-forms agree** have the property (i). -/
theorem SEProper.readProd {E E' : Type*} [TopologicalSpace E] [AddCommMonoid E] [Module ℂ E] [TopologicalSpace E']
    [AddCommMonoid E'] [Module ℂ E'] {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)}
    {Ok : Quad S N → Prop} {IW IV : Type} {ωW : IW → RWalk hD RW} {ωV : IV → RWalk hD RW}
    {KW : IW → Quad S N → E3 →L[ℂ] E} {KV : IV → Quad S N → E' →L[ℂ] E3} (hW : UOnly' KW) (hR : SEReads ωW KW)
    (hV : SE1Form Ok ωV KV) : SEProper 𝔔 Ok (prodW ωW ωV) (prodK (ω := ωW) (ω' := ωV) KW KV) := by
  intro x Φ Φ' hO hO' _ _ hU hJ
  have hX : (ωV x.1.2).X ⊆ (prodW ωW ωV x).X := by rw [prodW_X]; exact subset_union_right
  show (KW x.1.1 Φ').comp (KV x.1.2 Φ') = (KW x.1.1 Φ).comp (KV x.1.2 Φ)
  rw [hW _ Φ Φ' hU]
  ext A
  show KW x.1.1 Φ (KV x.1.2 Φ' A) = KW x.1.1 Φ (KV x.1.2 Φ A)
  exact hR x.1.1 Φ _ _ fun ν y _ => by rw [hV x.1.2 Φ Φ' hO hO' hU (hJ.mono hX) A]

/-- **The products `ℛ_{ι₁}⋯ℛ_{ιₙ}F_κ`** have the property (i) when `(ℛ_ι)` and `(F_κ)` have it. -/
theorem SEProper.lwKP {E₀ : Type} [TopologicalSpace E₀] [AddCommMonoid E₀] [Module ℂ E₀]
    {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} {Ok : Quad S N → Prop} {IW' IV IF : Type}
    {ωW' : IW' → RWalk hD RW} {ωV : IV → RWalk hD RW} {ωF : IF → RWalk hD RW} {KW' : IW' → Quad S N → E3 →L[ℂ] F1}
    {KV : IV → Quad S N → F1 →L[ℂ] E3} {KF : IF → Quad S N → E₀ →L[ℂ] F1}
    (hRℛ : SEProper 𝔔 Ok (prodW ωW' ωV) (lwKR (ωW' := ωW') (ωV := ωV) KW' KV)) (hF : SEProper 𝔔 Ok ωF KF) :
    SEProper 𝔔 Ok (lwJPW ωW' ωV ωF) (lwKP (ωW' := ωW') (ωV := ωV) (ωF := ωF) KW' KV KF) := by
  intro w Φ Φ' hO hO' hΦ hΦ' hU hJ
  have hX : (lwJPW ωW' ωV ωF w).X = (lwChainW ωW' ωV ωF w).X ∪ (ωF w.1.2).X := RWalk.compose_X _
  have hXc : (lwChainW ωW' ωV ωF w).X = ⋃ t ∈ w.1.1, (prodW ωW' ωV t).X := chainRW_X _ _ _ _
  have hsubF : (ωF w.1.2).X ⊆ (lwJPW ωW' ωV ωF w).X := by rw [hX]; exact subset_union_right
  have hsub : ∀ t ∈ w.1.1, (prodW ωW' ωV t).X ⊆ (lwJPW ωW' ωV ωF w).X := fun t ht y hy => by
    rw [hX, hXc]; exact Or.inl (mem_iUnion₂.mpr ⟨t, ht, hy⟩)
  have key : ∀ l : List (ProdIdx ωW' ωV), (∀ t ∈ l, (prodW ωW' ωV t).X ⊆ (lwJPW ωW' ωV ωF w).X) →
      lwProdR KW' KV l Φ' = lwProdR KW' KV l Φ := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons a t ih =>
      intro hl
      have ha := hl a List.mem_cons_self
      have e := hRℛ a Φ Φ' hO hO' (seAdm_mono ha hΦ) (seAdm_mono ha hΦ') hU (hJ.mono ha)
      dsimp only [lwKR] at e
      show ((KW' a.1.1 Φ').comp (KV a.1.2 Φ')).comp (lwProdR KW' KV t Φ') =
        ((KW' a.1.1 Φ).comp (KV a.1.2 Φ)).comp (lwProdR KW' KV t Φ)
      rw [e, ih fun s hs => hl s (List.mem_cons_of_mem _ hs)]
  show (lwProdR KW' KV w.1.1 Φ').comp (KF w.1.2 Φ') = (lwProdR KW' KV w.1.1 Φ).comp (KF w.1.2 Φ)
  rw [key w.1.1 hsub, hF w.1.2 Φ Φ' hO hO' (seAdm_mono hsubF hΦ) (seAdm_mono hsubF hΦ') hU (hJ.mono hsubF)]

/-- The union of `(F_κ)` and of the products `ℛ_{ι₁}⋯ℛ_{ιₙ}F_κ` (`lwKU`). -/
theorem SEProper.lwKU {E₀ : Type} [TopologicalSpace E₀] [AddCommMonoid E₀] [Module ℂ E₀]
    {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} {Ok : Quad S N → Prop} {IW' IV IF : Type}
    {ωW' : IW' → RWalk hD RW} {ωV : IV → RWalk hD RW} {ωF : IF → RWalk hD RW} {KW' : IW' → Quad S N → E3 →L[ℂ] F1}
    {KV : IV → Quad S N → F1 →L[ℂ] E3} {KF : IF → Quad S N → E₀ →L[ℂ] F1}
    (hRℛ : SEProper 𝔔 Ok (prodW ωW' ωV) (lwKR (ωW' := ωW') (ωV := ωV) KW' KV)) (hF : SEProper 𝔔 Ok ωF KF) :
    SEProper 𝔔 Ok (Sum.elim ωF (lwJPW ωW' ωV ωF)) (lwKU (ωW' := ωW') (ωV := ωV) (ωF := ωF) KW' KV KF) :=
  hF.sumElim (SEProper.lwKP hRℛ hF)

section Step

variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM) {G : GaugeGroup N} (hG : G.LieInput)

/-- **The family of `lem:divergence-walks` of the step reads the source through its `1`-form.** -/
theorem seReads_dwTK (hRW : 2 ≤ RW) :
    SEReads (dwTW hD RW hRW) (dwTK hme heM hD G hG RW hRW) :=
  SEReads.dwK _ _ (seReads_unitU hme heM hG) (seReads_unitV hme heM hG)

variable (G) in
/-- The quadruples of the core: the configuration in `G^c`, the `2`-form antisymmetric. -/
def VOk (Φ : Quad S N) : Prop := (∀ μ x, Φ.U μ x ∈ G.complexified) ∧ (∀ μ ν x, Φ.K ν μ x = -Φ.K μ ν x)

/-- **The last statement of `lem:vertex-walks`(ii)** as the property `SE1Form`. -/
theorem se1Form_vwTIIK (hRW : 2 ≤ RW) :
    SE1Form (VOk G) (vwTIIW hD RW hRW) (vwTIIK hG hme heM hD RW hRW) :=
  fun ι Φ Φ' hO hO' hU hJ A => (vwTIIK_fSource hG hme heM hRW ι Φ Φ' hU.symm hO.1 hO.2 hO'.2 hJ A).symm

/-- **The terms `ℛ_ι = W'_ι₁𝒱_ι₂` of `lem:landau-walks`** have the property (i). -/
theorem seProper_lwR (𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)) (hRW : 2 ≤ RW) :
    SEProper 𝔔 (VOk G) (prodW (dwTW hD RW hRW) (vwTIIW hD RW hRW))
      (lwKR (ωW' := dwTW hD RW hRW) (ωV := vwTIIW hD RW hRW) (dwTK hme heM hD G hG RW hRW)
        (vwTIIK hG hme heM hD RW hRW)) :=
  SEProper.readProd (uonly_dwTK hme heM hD G hG RW hRW) (seReads_dwTK hme heM hG hRW) (se1Form_vwTIIK hme heM hG hRW)

end Step

end WalkFamilies
end CoreLean
