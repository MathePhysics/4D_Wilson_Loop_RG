module

public import CoreLean.HoloOsgood5
public import CoreLean.LACentres
public import CoreLean.LACubeChartConfig
public import CoreLean.LACubeScaleSites
public import CoreLean.LAFieldNear
public import CoreLean.LAIVReal
public import CoreLean.LAKActionSum
public import CoreLean.LAKDirectFull
public import CoreLean.LAScaleSmall
public import CoreLean.ParameterContinuity
public import CoreLean.LACritQuad
public import CoreLean.LAFieldCongr
public import CoreLean.LABoxTermBg
public import CoreLean.LADomMap
public import CoreLean.LACentreTerms
public import CoreLean.LAWalkParamImage

@[expose] public section

/-! # The parameters of the walks at a centre under a grid map

BALABAN_CORE.tex, proof of `prop:localised-action`(ii): "the operators with parameters of the second setting are formed
with the parameters of the image cells". For a centre `Y_c = ⋃_{c ∈ C} □_c` of good cells of `π_n` and its image
`Y'_c = ⋃_{c ∈ C} □'_{τc}`, and parameters `s'` which take at the image of a good cell the value of `s` at the cell, the
parameter of an image walk is the parameter of the walk (`walkParam_centre`, from `walkParam_image`): when `X̂` is closed
under the cells of `π_n` (a cell of `π_n` containing a fine site of `X̂` has its centre in `X̂`, as for a union of cubes of
`π_{n+1}`), the cells meeting a walk in `X̂` are good, a cell of the second torus meeting the image walk is the image of
the cell of the preimage site (`mem_cell_map`, `cell_unique`), and a good cell lies in `Y_c` iff its image lies in `Y'_c`
(`cell_sub_union_iff`, `cellMap_inj_good`).
The walks whose parameter does not vanish lie in `Y(σ)` (`walkParam_sub_YSigma`), hence in any set containing it
(`walk_sub_of_param`): the supports of `opParam_rows_transport`.
For the fields of the constituent functions, the parameters are the extensions `extendParam (finT σ) (restrLift σ ·)` of
the functions `extendSig v` of the lifts of `Y ∖ C` and of `v ∘ e⁻¹` of the image lifts (`centreLiftEquiv`); they take
the same value at a good cell and at its image (`extendParam_lift_corr`), which is the hypothesis `hs` above.
* `walkParam_centre`, `walk_sub_of_param`, `extendParam_lift_corr`. -/

open Set
open scoped Classical

noncomputable section

namespace CoreLean
namespace GridMaps
namespace WGrid

open Lattices WalkFamilies WalkBridge SequenceAverages RetainedUnit RemainderLocal RetainedSmallField

variable {G : WGrid}

/-- **The parameter of an image walk at a centre and its image** (see the module documentation). -/
theorem walkParam_centre (hmM : G.S'.mM = G.S.mM)
    (hvd : G.τ.isId = false → ∀ μ, ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) ∣ G.τ.v μ)
    (hdN : G.S.L ^ (G.S.mM + G.n) ∣ SequenceAverages.N0 G.T) (hdN' : G.S.L ^ (G.S.mM + G.n) ∣ SequenceAverages.N0 G.T')
    (hmn : G.S.mM + G.n ≤ G.T.mT + G.T.k) (hmn' : G.S.mM + G.n ≤ G.T'.mT + G.T'.k)
    (hXcell : ∀ x ∈ G.X, ∀ c ∈ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) G.S.mM G.n),
      G.T.ef x ∈ cell (piSide (S := G.T) G.S.mM G.n) c → crd G.T 0 c ∈ G.X)
    {C : Finset (Tor (ellT G.T.L G.T.mT))}
    (hC : ∀ c ∈ C, c ∈ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) G.S.mM G.n) ∧ crd G.T 0 c ∈ G.X)
    (s : Tor (ellT G.T.L G.T.mT) → ℂ) (s' : Tor (ellT G.T'.L G.T'.mT) → ℂ)
    (hs : ∀ c ∈ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) G.S.mM G.n), crd G.T 0 c ∈ G.X → s' (G.cellMap c) = s c)
    {RW : ℕ} {w : RWalk G.hD RW} {w' : RWalk G.hD' RW} (hw : WalkImage G.τ G.hk w w') (hwX : w.X ⊆ G.X)
    (hsm : 2 * (RW + 9 + 1) * G.S.L ^ (G.mw + G.n) ≤ SequenceAverages.N0 G.T) :
    walkParam G.S.mM G.n (⋃ c ∈ C.image G.cellMap, cell (piSide (S := G.T') G.S.mM G.n) c) s' w' =
      walkParam G.S.mM G.n (⋃ c ∈ C, cell (piSide (S := G.T) G.S.mM G.n) c) s w := by
  have hps : piSide (S := G.T') G.S.mM G.n = piSide (S := G.T) G.S.mM G.n := piSide_corr _ _
  have hlatC : ∀ c ∈ C.image G.cellMap, c ∈ Lat (ellT G.T'.L G.T'.mT) (piSide (S := G.T') G.S.mM G.n) := by
    intro c hc
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hc
    exact G.cellMap_lat hvd hdN hdN' (hC d hd).1 (hC d hd).2
  refine G.walkParam_image hw hwX hsm _ _ _ _ s s' (fun c hc ⟨x, hx, hxc⟩ => hXcell x (hwX hx) c hc hxc)
    (fun c' hc' ⟨x', hx', hxc'⟩ => ?_) (fun c hc hcX => G.cellMap_lat hvd hdN hdN' hc hcX) (fun c hc hcX => ?_) hs
  · -- a cell of the second torus meeting the image walk is an image
    rw [G.walkImage_X hw hwX hsm] at hx'
    obtain ⟨x, hx, rfl⟩ := hx'
    obtain ⟨c, hcL, hxc⟩ := cells_cover (piSide_pos (S := G.T) G.S.mM G.n) (G.T.ef x)
    have hcX := hXcell x (hwX hx) c hcL hxc
    have himg : G.T'.ef (G.τ.map x) ∈ cell (piSide (S := G.T') G.S.mM G.n) (G.cellMap c) := by
      rw [hps]; exact (G.mem_cell_map hcL hcX (hwX hx) _).2 hxc
    refine ⟨c, hcL, hcX, (cell_unique hmn' hc' (G.cellMap_lat hvd hdN hdN' hcL hcX) hxc' himg).symm⟩
  · -- the cells outside the centres correspond
    have hgc : GoodCell (G := G) c := ⟨latPt_spec G.T hc, hcX⟩
    rw [cell_sub_union_iff hmn' (G.cellMap_lat hvd hdN hdN' hc hcX) hlatC,
      cell_sub_union_iff hmn hc fun c' hc' => (hC c' hc').1]
    constructor
    · intro h
      obtain ⟨d, hd, e⟩ := Finset.mem_image.1 h
      rw [← cellMap_inj_good ⟨latPt_spec G.T (hC d hd).1, (hC d hd).2⟩ hgc e]
      exact hd
    · intro h
      exact Finset.mem_image_of_mem _ h


section Ops

/-- **The walks with a nonvanishing parameter at a centre lie in `Y(σ)`, hence in `X̂`**, in either setting
(`walkParam_sub_YSigma`). -/
lemma walk_sub_of_param {RW : ℕ} {T : SeqDom} {hM : 12 ≤ T.L ^ T.mM} {hR : 12 * T.L ≤ T.R} {hD : GridDirichlet T hM hR Set.univ}
    {m n : ℕ} (hmn : m + n ≤ T.mT + T.k) {Yc : Set (Tor (ellT T.L T.mT))} {σ : Finset (Tor (ellT T.L T.mT))}
    {t : σ → ℂ} {W : Set (Site (SequenceAverages.N0 T))} (hYW : YSigma (S := T) m n Yc σ ⊆ W) (w : RWalk hD RW)
    (h : walkParam (S := T) m n Yc (extendParam σ t) w ≠ 0) : w.X ⊆ W :=
  (walkParam_sub_YSigma hmn w h).trans hYW

end Ops


section Lift

variable (hmM : G.S'.mM = G.S.mM)
  (hmn : G.S.mM + G.n ≤ G.T.mT + G.T.k) (hmn' : G.S'.mM + G.n ≤ G.T'.mT + G.T'.k)
  (hvd : G.τ.isId = false → ∀ μ, ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) ∣ G.τ.v μ)
  (hdN : G.S.L ^ (G.S.mM + G.n) ∣ SequenceAverages.N0 G.T) (hdN' : G.S.L ^ (G.S.mM + G.n) ∣ SequenceAverages.N0 G.T')
  {Y : Finset (Tor (ellT G.T.L G.T.mT))}
  (hY : ∀ c ∈ Y, c ∈ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) G.S.mM G.n) ∧ crd G.T 0 c ∈ G.X)
  (C : Finset (Tor (ellT G.T.L G.T.mT))) (hCY : C ⊆ Y)

include hmM hvd hdN hdN' hY hCY in
/-- **The parameters of a lift and of its image at the image cells**: the parameter of the image of a good cell for
the function `v ∘ e⁻¹` of the image lift is the parameter of the cell for `v` (the hypothesis `hs` of
`walkParam_centre` for the fields of the constituent functions). -/
lemma extendParam_lift_corr
    (v : liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn C) (Y \ C) → ℂ) {c : Tor (ellT G.T.L G.T.mT)}
    (hcL : c ∈ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) G.S.mM G.n)) (hcX : crd G.T 0 c ∈ G.X) :
    extendParam (finT (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' (C.image G.cellMap))
        (Y.image G.cellMap \ C.image G.cellMap)))
      (restrLift (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' (C.image G.cellMap))
        (Y.image G.cellMap \ C.image G.cellMap))
        (ParamExp.extendSig (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' (C.image G.cellMap))
          (Y.image G.cellMap \ C.image G.cellMap))
          (v ∘ (centreLiftEquiv hmM hmn hmn' hvd hdN hdN' hY C hCY).symm))) (G.cellMap c) =
      extendParam (finT (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn C) (Y \ C)))
        (restrLift (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn C) (Y \ C))
          (ParamExp.extendSig (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn C) (Y \ C)) v)) c := by
  have hgY : ∀ d ∈ Y, GoodCell (G := G) d := fun d hd => goodCell_of_lat (hY d hd).1 (hY d hd).2
  have hgc : GoodCell (G := G) c := goodCell_of_lat hcL hcX
  have hσ := sub_centreSigma0 G.S G.n G.mw G.hmw G.hC hmn C (fun d hd => (hY d (hCY hd)).1) fun d hd => (hY d hd).1
  have hσ' := sub_centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' (C.image G.cellMap)
    (fun d hd => by
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hd
      rw [hmM]; exact G.cellMap_lat hvd hdN hdN' (hY e (hCY he)).1 (hY e (hCY he)).2)
    fun d hd => by
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hd
      rw [hmM]; exact G.cellMap_lat hvd hdN hdN' (hY e he).1 (hY e he).2
  -- the image cell lies in `τ(Y) ∖ τ(C)` iff the cell lies in `Y ∖ C`
  have hmem : G.cellMap c ∈ Y.image G.cellMap \ C.image G.cellMap ↔ c ∈ Y \ C := by
    rw [image_sdiff_good hgY hCY]
    constructor
    · intro h
      obtain ⟨d, hd, e⟩ := Finset.mem_image.1 h
      rw [← cellMap_inj_good (hgY d (Finset.mem_sdiff.1 hd).1) hgc e]; exact hd
    · intro h; exact Finset.mem_image_of_mem _ h
  unfold extendParam
  by_cases hc : c ∈ Y \ C
  · have hc' : G.cellMap c ∈ Y.image G.cellMap \ C.image G.cellMap := hmem.2 hc
    have h1 : c ∈ finT (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn C) (Y \ C)) := by
      rw [finT_liftF hσ]; exact hc
    have h1' : G.cellMap c ∈ finT (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' (C.image G.cellMap))
        (Y.image G.cellMap \ C.image G.cellMap)) := by
      rw [finT_liftF hσ']; exact hc'
    rw [dif_pos h1, dif_pos h1', restrLift_apply, restrLift_apply]
    have ha : (⟨c, finT_sub _ h1⟩ : centreSigma0 G.S G.n G.mw G.hmw G.hC hmn C) ∈
        liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn C) (Y \ C) := (mem_liftF_iff _).2 hc
    have ha' : (⟨G.cellMap c, finT_sub _ h1'⟩ : centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' (C.image G.cellMap)) ∈
        liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' (C.image G.cellMap))
          (Y.image G.cellMap \ C.image G.cellMap) := (mem_liftF_iff _).2 hc'
    rw [ParamExp.extendSig_apply _ _ ⟨_, ha'⟩, ParamExp.extendSig_apply _ _ ⟨_, ha⟩]
    show v ((centreLiftEquiv hmM hmn hmn' hvd hdN hdN' hY C hCY).symm ⟨_, ha'⟩) = v ⟨_, ha⟩
    congr 1
    rw [Equiv.symm_apply_eq]
    rfl
  · have hc' : G.cellMap c ∉ Y.image G.cellMap \ C.image G.cellMap := fun h => hc (hmem.1 h)
    have h1 : c ∉ finT (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn C) (Y \ C)) := by
      rw [finT_liftF hσ]; exact hc
    have h1' : G.cellMap c ∉ finT (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' (C.image G.cellMap))
        (Y.image G.cellMap \ C.image G.cellMap)) := by
      rw [finT_liftF hσ']; exact hc'
    rw [dif_neg h1, dif_neg h1']

end Lift

end WGrid
end GridMaps
end CoreLean
