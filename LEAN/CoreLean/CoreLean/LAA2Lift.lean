module

public import CoreLean.CoverPolarisation
public import CoreLean.LADomMap
public import CoreLean.LAStepCubeTerm
public import Mathlib.Topology.UniformSpace.Ascoli

@[expose] public section

/-! # The sets and the parameters of a lift under a grid map

BALABAN_CORE.tex, proof of `prop:localised-action`(ii), the grid maps: "The operators with parameters whose parameters
vanish outside a union `Y₀ ⊂ Y` are the sums of the terms whose sets `X⁺(ω)` lie in `Y^∼ ⊂ Z`, and Lemma
`lem:walk-locality` carries these terms; hence the field `𝓗°(q; s; a)` at the transported quadruple, parameters, and
function is the transport of the field." For a centre `Y_c = ⋃_{c ∈ C} □_c` with `C ⊆ Y` and the cells `σ ⊆ Y` of a
lift, the set `Y(σ)` lies in the fine sites of the cells of `Y` (`ySigma_sub_cells`), and `Z(σ)` in `Y(σ)`
(`zSigma_sub_ySigma`, the cubes `□̃⁴ ⊆ □̃⁹ ⊆ Y(σ)`); for the image centre and cells, `Y'(σ')` lies in the image of the fine
sites of the cells of `Y` (`ySigma_image_sub`, from `fineSet_domMap`), and a fine site of `X̂` lies in `Y_c` iff its image
lies in the image centre (`centre_corr`, from `mem_cell_map`). The parameters of the lifts of `Y ∖ Y_c(□)` of a cube of
the step and of its image agree at a good cell and at its image (`extendParam_stepLift_corr`, as
`extendParam_lift_corr` for the centres of the constituents). The extension by `0` of the parameters of a lift is
holomorphic (`extendSig_analyticAt`), and it and the parameters of the lift of a point `v` of the polydisc of a radius
`R > 0` lie in that polydisc (`norm_extendSig_lt`, `norm_restrLift_extendSig_lt`).
* `ySigma_sub_cells`, `zSigma_sub_ySigma`, `zSigma_sub_cells`, `norm_restrLift_extendSig_lt`, `extendSig_analyticAt`, `norm_extendSig_lt`,
  `centre_corr`, `ySigma_image_sub`, `extendParam_stepLift_corr`. -/

open Set
open scoped Classical

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies WalkBridge SequenceAverages SequenceIndex RetainedUnit RemainderLocal RetainedSmallField
  LatticePaths StepCubes ParamExp

/-- **`Y(σ)` lies in the fine sites of the cells of `Y`** when the centre and the cells of `σ` are cells of `Y`. -/
lemma ySigma_sub_cells {T : SeqDom} (m n : ℕ) {C σ Y : Finset (Tor (ellT T.L T.mT))} (hC : C ⊆ Y) (hσ : σ ⊆ Y) :
    YSigma (S := T) m n (⋃ c ∈ C, cell (piSide (S := T) m n) c) (σ : Set (Tor (ellT T.L T.mT))) ⊆
      T.ef ⁻¹' (⋃ c ∈ Y, cell (piSide (S := T) m n) c) := by
  intro x hx
  simp only [YSigma, Set.mem_preimage, Set.mem_union, Set.mem_iUnion, Finset.mem_coe, exists_prop] at hx ⊢
  rcases hx with ⟨c, hc, h⟩ | ⟨c, hc, h⟩
  · exact ⟨c, hC hc, h⟩
  · exact ⟨c, hσ hc, h⟩

/-- **The fine sites of `Z(σ)` lie in `Y(σ)`**: `Z(σ)` is the union of the cubes `□̃⁴` with `□̃⁹ ⊆ Y(σ)`. -/
lemma zSigma_sub_ySigma {T : SeqDom} {hM : 12 ≤ T.L ^ T.mM} {hR : 12 * T.L ≤ T.R} {ΩD : Set (Tor (ellT T.L T.mT))}
    (hD : GridDirichlet T hM hR ΩD) (m n : ℕ) (Yc σ : Set (Tor (ellT T.L T.mT))) :
    T.ef ⁻¹' ZSigma hD m n Yc σ ⊆ YSigma (S := T) m n Yc σ := by
  rintro x ⟨q, -, hq9, x₀, hx₀, hx₀x⟩
  have e : x₀ = x := ef_inj hx₀x
  subst e
  exact hq9 (enl_mono q (by norm_num) hx₀)

/-- **`Z(σ)` lies in the cells of `Y`** when the centre and the cells of `σ` are cells of `Y`. -/
lemma zSigma_sub_cells {T : SeqDom} {hM : 12 ≤ T.L ^ T.mM} {hR : 12 * T.L ≤ T.R} {ΩD : Set (Tor (ellT T.L T.mT))}
    (hD : GridDirichlet T hM hR ΩD) (m n : ℕ) {C σ Y : Finset (Tor (ellT T.L T.mT))} (hC : C ⊆ Y) (hσ : σ ⊆ Y) :
    ZSigma hD m n (⋃ c ∈ C, cell (piSide (S := T) m n) c) (σ : Set (Tor (ellT T.L T.mT))) ⊆
      ⋃ c ∈ Y, cell (piSide (S := T) m n) c := by
  rintro t ⟨q, -, hq9, x, hx, rfl⟩
  exact ySigma_sub_cells m n hC hσ (hq9 (enl_mono q (by norm_num) hx))

/-- **The cubes of `Z(σ)`**: a point of `Z(σ)` lies in `□̃⁴` of a cube of `𝒟(Ω_D)` with `□̃⁹` in the cells of `Y`. -/
lemma zSigma_cubes {T : SeqDom} {hM : 12 ≤ T.L ^ T.mM} {hR : 12 * T.L ≤ T.R} {ΩD : Set (Tor (ellT T.L T.mT))}
    (hD : GridDirichlet T hM hR ΩD) (m n : ℕ) {C σ Y : Finset (Tor (ellT T.L T.mT))} (hC : C ⊆ Y) (hσ : σ ⊆ Y) :
    ∀ t ∈ ZSigma hD m n (⋃ c ∈ C, cell (piSide (S := T) m n) c) (σ : Set (Tor (ellT T.L T.mT))),
      ∃ q : Cube T hM hR, (toDomainsDirichlet T hM hR hD).InD q ∧
        (∀ z ∈ enl q 9, T.ef z ∈ ⋃ c ∈ Y, cell (piSide (S := T) m n) c) ∧ ∃ x ∈ enl q 4, T.ef x = t := by
  rintro t ⟨q, hq, hq9, x, hx, e⟩
  exact ⟨q, hq, fun z hz => ySigma_sub_cells m n hC hσ (hq9 hz), x, hx, e⟩

/-- **The parameters of the lift of a point of the polydisc lie in the polydisc.** -/
lemma norm_restrLift_extendSig_lt {T : SeqDom} {σ₀ : Finset (Tor (ellT T.L T.mT))} (σ : Finset σ₀) {R : ℝ}
    (hR : 0 < R) {v : σ → ℂ} (hv : ∀ i, ‖v i‖ < R) (c : finT σ) : ‖restrLift σ (extendSig σ v) c‖ < R := by
  rw [restrLift_apply]
  unfold extendSig
  split_ifs with h
  · exact hv _
  · rw [norm_zero]; exact hR

/-- **The extension by `0` is holomorphic** (it is linear in the finitely many parameters). -/
lemma extendSig_analyticAt {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : Finset ι) (v : σ → ℂ) :
    AnalyticAt ℂ (extendSig σ) v := by
  refine analyticAt_pi_iff.2 fun i => ?_
  by_cases h : i ∈ σ
  · have e : (fun w : σ → ℂ => extendSig σ w i) = fun w => w ⟨i, h⟩ := by
      funext w; unfold extendSig; rw [dif_pos h]
    rw [e]
    exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : σ => ℂ) ⟨i, h⟩).analyticAt v
  · have e : (fun w : σ → ℂ => extendSig σ w i) = fun _ => 0 := by
      funext w; unfold extendSig; rw [dif_neg h]
    rw [e]
    exact analyticAt_const

/-- **The extension by `0` of a point of the polydisc of a radius `R > 0` lies in it.** -/
lemma norm_extendSig_lt {ι : Type*} [DecidableEq ι] (σ : Finset ι) {R : ℝ} (hR : 0 < R) {v : σ → ℂ}
    (hv : ∀ i, ‖v i‖ < R) (i : ι) : ‖extendSig σ v i‖ < R := by
  unfold extendSig
  split_ifs with h
  · exact hv _
  · rw [norm_zero]; exact hR

namespace WGrid

variable {G : WGrid}

/-- **A fine site of `X̂` lies in a centre of good cells iff its image lies in the image centre.** -/
lemma centre_corr (hmM : G.S'.mM = G.S.mM) {C : Finset (Tor (ellT G.T.L G.T.mT))}
    (hC : ∀ c ∈ C, c ∈ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) G.S.mM G.n) ∧ crd G.T 0 c ∈ G.X) :
    ∀ x ∈ G.X, G.T'.ef (G.τ.map x) ∈ ⋃ c ∈ C.image G.cellMap, cell (piSide (S := G.T') G.S'.mM G.n) c ↔
      G.T.ef x ∈ ⋃ c ∈ C, cell (piSide (S := G.T) G.S.mM G.n) c := by
  intro x hx
  have hps : piSide (S := G.T') G.S'.mM G.n = piSide (S := G.T) G.S.mM G.n := by rw [hmM]; exact piSide_corr _ _
  simp only [Set.mem_iUnion, exists_prop, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨c, hc, rfl⟩, h⟩
    rw [hps] at h
    exact ⟨c, hc, (G.mem_cell_map (hC c hc).1 (hC c hc).2 hx _).1 h⟩
  · rintro ⟨c, hc, h⟩
    refine ⟨G.cellMap c, ⟨c, hc, rfl⟩, ?_⟩
    rw [hps]
    exact (G.mem_cell_map (hC c hc).1 (hC c hc).2 hx _).2 h

/-- **`Y'(σ')` of the image centre and cells lies in `τ(X̂)`** when the fine sites within `L^{m_M+n}` of the centres
of the cells of `Y` lie in `X̂`. -/
lemma ySigma_image_sub (hmM : G.S'.mM = G.S.mM) (hmn : G.S.mM + G.n ≤ G.T.mT + G.T.k)
    {C σ Y : Finset (Tor (ellT G.T.L G.T.mT))} (hCY : C ⊆ Y) (hσY : σ ⊆ Y)
    (hYL : ∀ c ∈ Y, c ∈ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) G.S.mM G.n))
    (hdeep : ∀ c ∈ Y, ∀ w : Fin 4 → ℤ, (∀ ν, |w ν| ≤ ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ)) →
      ofs (crd G.T 0 c) w ∈ G.X)
    (hsm : 2 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) < (SequenceAverages.N0 G.T : ℤ))
    (hsm' : 2 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) < (SequenceAverages.N0 G.T' : ℤ)) :
    YSigma (S := G.T') G.S'.mM G.n (⋃ c ∈ C.image G.cellMap, cell (piSide (S := G.T') G.S'.mM G.n) c)
        ((σ.image G.cellMap : Finset _) : Set (Tor (ellT G.T'.L G.T'.mT))) ⊆ G.τ.map '' G.X := by
  have hsub := ySigma_sub_cells (T := G.T') G.S'.mM G.n (Finset.image_subset_image (f := G.cellMap) hCY)
    (Finset.image_subset_image (f := G.cellMap) hσY)
  refine hsub.trans ?_
  have hYL' : ((Y : Set (Tor (ellT G.T.L G.T.mT)))) ⊆ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) G.S.mM G.n) :=
    fun c hc => hYL c hc
  have hF := fineSet_domMap hmn hYL' (fun c hc => hdeep c hc) hsm hsm'
  have hdom : G.domMap G.n (⋃ c ∈ (Y : Set (Tor (ellT G.T.L G.T.mT))), cell (piSide (S := G.T) G.S.mM G.n) c) =
      ⋃ c ∈ Y.image G.cellMap, cell (piSide (S := G.T') G.S'.mM G.n) c := by
    unfold domMap
    rw [domCells_cubes hmn hYL', hmM]
    ext y
    simp only [Set.mem_iUnion, exists_prop, Finset.mem_coe, Finset.mem_image]
    constructor
    · rintro ⟨c, hc, h⟩; exact ⟨_, ⟨c, hc, rfl⟩, h⟩
    · rintro ⟨_, ⟨c, hc, rfl⟩, h⟩; exact ⟨c, hc, h⟩
  have hX : fineSet G.T (⋃ c ∈ (Y : Set (Tor (ellT G.T.L G.T.mT))), cell (piSide (S := G.T) G.S.mM G.n) c) ⊆ G.X := by
    intro x hx
    obtain ⟨c, hcY, hxc⟩ := Set.mem_iUnion₂.1 hx
    have hxc' : ‖G.T.ef x - G.T.ef (crd G.T 0 c)‖ ≤
        ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℝ) * SequenceAverages.a0 G.T := by
      have h := mem_cell.1 hxc
      rw [latPt_spec G.T (hYL c hcY)]
      have hs : piSide (S := G.T) G.S.mM G.n = ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℝ) * SequenceAverages.a0 G.T := by
        rw [WalkFamilies.piSide_eq]; rfl
      have hpos : (0 : ℝ) ≤ ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℝ) * SequenceAverages.a0 G.T := by
        have := CoreLean.SequenceAverages.a0_pos G.T; positivity
      rw [hs] at h
      linarith only [h, hpos]
    obtain ⟨e, hw⟩ := fine_near G.T hxc'
    rw [e]
    exact hdeep c hcY _ hw
  intro y hy
  have hy' : y ∈ fineSet G.T' (G.domMap G.n
      (⋃ c ∈ (Y : Set (Tor (ellT G.T.L G.T.mT))), cell (piSide (S := G.T) G.S.mM G.n) c)) := by
    show G.T'.ef y ∈ G.domMap G.n
      (⋃ c ∈ (Y : Set (Tor (ellT G.T.L G.T.mT))), cell (piSide (S := G.T) G.S.mM G.n) c)
    rw [hdom]; exact hy
  rw [← hF] at hy'
  obtain ⟨x, hx, rfl⟩ := hy'
  exact ⟨x, hX hx, rfl⟩

variable (hmM : G.S'.mM = G.S.mM)
  (hmn : G.S.mM + G.n ≤ G.T.mT + G.T.k) (hmn' : G.S'.mM + G.n ≤ G.T'.mT + G.T'.k)
  (hvd : G.τ.isId = false → ∀ μ, ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) ∣ G.τ.v μ)
  (hdN : G.S.L ^ (G.S.mM + G.n) ∣ SequenceAverages.N0 G.T) (hdN' : G.S.L ^ (G.S.mM + G.n) ∣ SequenceAverages.N0 G.T')
  {Y : Finset (Tor (ellT G.T.L G.T.mT))}
  (hY : ∀ c ∈ Y, c ∈ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) G.S.mM G.n) ∧ crd G.T 0 c ∈ G.X)
  (k : Fin 4 → Fin (StepCubes.stepQ (oldSeq G.S G.n) G.n)) (k' : Fin 4 → Fin (StepCubes.stepQ (oldSeq G.S' G.n) G.n))
  (hkY : stepCellsW G.S G.n G.mw G.hmw G.hC k ⊆ Y)
  (hk' : stepCellsW G.S' G.n G.mw G.hmw' G.hC' k' = (stepCellsW G.S G.n G.mw G.hmw G.hC k).image G.cellMap)

include hmM hvd hdN hdN' hY hkY hk' in
/-- **The parameters of the lift of `Y ∖ Y_c(□)` of a cube of the step and of its image** at a good cell and at its
image (the hypothesis `hs` of `paramOps_centre` for the fields of the cube functions; as `extendParam_lift_corr`). -/
lemma extendParam_stepLift_corr
    (v : liftF (stepSigma0 G.S G.n G.mw G.hmw G.hC hmn k) (Y \ stepCellsW G.S G.n G.mw G.hmw G.hC k) → ℂ)
    {c : Tor (ellT G.T.L G.T.mT)}
    (hcL : c ∈ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) G.S.mM G.n)) (hcX : crd G.T 0 c ∈ G.X) :
    extendParam (finT (liftF (stepSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' k')
        (Y.image G.cellMap \ stepCellsW G.S' G.n G.mw G.hmw' G.hC' k')))
      (restrLift (liftF (stepSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' k')
        (Y.image G.cellMap \ stepCellsW G.S' G.n G.mw G.hmw' G.hC' k'))
        (extendSig (liftF (stepSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' k')
          (Y.image G.cellMap \ stepCellsW G.S' G.n G.mw G.hmw' G.hC' k'))
          (v ∘ (stepLiftEquiv hmM hmn hmn' hvd hdN hdN' hY k k' hkY hk').symm))) (G.cellMap c) =
      extendParam (finT (liftF (stepSigma0 G.S G.n G.mw G.hmw G.hC hmn k) (Y \ stepCellsW G.S G.n G.mw G.hmw G.hC k)))
        (restrLift (liftF (stepSigma0 G.S G.n G.mw G.hmw G.hC hmn k) (Y \ stepCellsW G.S G.n G.mw G.hmw G.hC k))
          (extendSig (liftF (stepSigma0 G.S G.n G.mw G.hmw G.hC hmn k)
            (Y \ stepCellsW G.S G.n G.mw G.hmw G.hC k)) v)) c := by
  have hgY : ∀ d ∈ Y, GoodCell (G := G) d := fun d hd => goodCell_of_lat (hY d hd).1 (hY d hd).2
  have hgc : GoodCell (G := G) c := goodCell_of_lat hcL hcX
  have hσ := sub_stepSigma0 G.S G.n G.mw G.hmw G.hC hmn k fun d hd => (hY d hd).1
  have hσ' := sub_stepSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' k' (Y := Y.image G.cellMap) fun d hd => by
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hd
    rw [hmM]; exact G.cellMap_lat hvd hdN hdN' (hY e he).1 (hY e he).2
  have hmem : G.cellMap c ∈ Y.image G.cellMap \ stepCellsW G.S' G.n G.mw G.hmw' G.hC' k' ↔
      c ∈ Y \ stepCellsW G.S G.n G.mw G.hmw G.hC k := by
    rw [hk', image_sdiff_good hgY hkY]
    constructor
    · intro h
      obtain ⟨d, hd, e⟩ := Finset.mem_image.1 h
      rw [← cellMap_inj_good (hgY d (Finset.mem_sdiff.1 hd).1) hgc e]; exact hd
    · intro h; exact Finset.mem_image_of_mem _ h
  unfold extendParam
  by_cases hc : c ∈ Y \ stepCellsW G.S G.n G.mw G.hmw G.hC k
  · have hc' := hmem.2 hc
    have h1 : c ∈ finT (liftF (stepSigma0 G.S G.n G.mw G.hmw G.hC hmn k) (Y \ stepCellsW G.S G.n G.mw G.hmw G.hC k)) := by
      rw [finT_liftF hσ]; exact hc
    have h1' : G.cellMap c ∈ finT (liftF (stepSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' k')
        (Y.image G.cellMap \ stepCellsW G.S' G.n G.mw G.hmw' G.hC' k')) := by
      rw [finT_liftF hσ']; exact hc'
    rw [dif_pos h1, dif_pos h1', restrLift_apply, restrLift_apply]
    have ha : (⟨c, finT_sub _ h1⟩ : stepSigma0 G.S G.n G.mw G.hmw G.hC hmn k) ∈
        liftF (stepSigma0 G.S G.n G.mw G.hmw G.hC hmn k) (Y \ stepCellsW G.S G.n G.mw G.hmw G.hC k) :=
      (mem_liftF_iff _).2 hc
    have ha' : (⟨G.cellMap c, finT_sub _ h1'⟩ : stepSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' k') ∈
        liftF (stepSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' k')
          (Y.image G.cellMap \ stepCellsW G.S' G.n G.mw G.hmw' G.hC' k') := (mem_liftF_iff _).2 hc'
    rw [extendSig_apply _ _ ⟨_, ha'⟩, extendSig_apply _ _ ⟨_, ha⟩]
    show v ((stepLiftEquiv hmM hmn hmn' hvd hdN hdN' hY k k' hkY hk').symm ⟨_, ha'⟩) = v ⟨_, ha⟩
    congr 1
    rw [Equiv.symm_apply_eq]
    rfl
  · have hc' : G.cellMap c ∉ Y.image G.cellMap \ stepCellsW G.S' G.n G.mw G.hmw' G.hC' k' := fun h => hc (hmem.1 h)
    have h1 : c ∉ finT (liftF (stepSigma0 G.S G.n G.mw G.hmw G.hC hmn k) (Y \ stepCellsW G.S G.n G.mw G.hmw G.hC k)) := by
      rw [finT_liftF hσ]; exact hc
    have h1' : G.cellMap c ∉ finT (liftF (stepSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' k')
        (Y.image G.cellMap \ stepCellsW G.S' G.n G.mw G.hmw' G.hC' k')) := by
      rw [finT_liftF hσ']; exact hc'
    rw [dif_neg h1, dif_neg h1']

end WGrid
end GridMaps
end CoreLean
