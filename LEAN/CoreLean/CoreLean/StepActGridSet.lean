module

public import CoreLean.CoverSetting
public import CoreLean.GridDetLoc5
public import CoreLean.GridCubeIso
public import CoreLean.StepActLoc
public import CoreLean.WalkLocalityFams

@[expose] public section

/-! # The parameters of the walks of a step under a grid map

BALABAN_CORE.tex, proof of `prop:activity-locality`, "The expansion": "the parameters correspond, `s'_{ι'} = s_ι` for
`s' = s ∘ τ^{-1}` on the cubes of `τ(σ)`, since the cubes of `π_{n+1}` which meet `X⁺(τω) = τ(X⁺(ω))` are the images of
those which meet `X⁺(ω)`".
* `ActGrid`: two steps with their walk families and a grid map of a union `P` of cubes of `π_{n+1}`;
  `ActGrid.W`: the bundled setting of the two walk sequences;
* `ActGrid.image_gfine`: the image of the sites of `P`; `ActGrid.meets_iff`, `ActGrid.meets_sub_iff`: the cubes which meet `X⁺(ω)`; `ActGrid.cf_map`: the parameters agree. -/

open Set
open scoped Classical Matrix Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages
  RetainedGauge RetainedUnit SequenceOperators CompressedInverse ConcretePairing LatticePaths Contracted Contracted.Grid
  GridMaps RetainedSmallField

variable {N : ℕ} [NeZero N]

/-- **The fine site of the centre of a cube.** -/
lemma ef_refSite (S : SeqDom) (j : ℕ) (c : (scaleGrid S j).Idx) :
    S.ef (refSite (N := SequenceAverages.N0 S) S.L S.mM j c) = gctr S j c := by
  funext ν
  have h1 := Cover.emb_reduce (ellT_eq_N (k := S.k) (m := S.mT) S.Lpos (SequenceAverages.N0_eq S)) ((c ν).val * S.L ^ (S.mM + j))
  show (((((((c ν).val * S.L ^ (S.mM + j) : ℕ) : ZMod (SequenceAverages.N0 S))).val : ℝ) * eta S.L S.k : ℝ) :
    AddCircle (ellT S.L S.mT)) = _
  rw [ZMod.val_natCast, h1]
  show _ = ((gridSide S (S.L ^ S.mM) j * ((c ν).val : ℝ) : ℝ) : AddCircle (ellT S.L S.mT))
  congr 1
  unfold gridSide sp
  push_cast
  rw [pow_add]; ring

/-- The fine site of the centre of a cube of `π_{n+1}` as a cell of the walk sequence. -/
lemma crd_gctr (S : SeqDom) (j : ℕ) (c : (scaleGrid S j).Idx) :
    crd S 0 (gctr S j c) = refSite (N := SequenceAverages.N0 S) S.L S.mM j c := by
  rw [← ef_refSite, crd_ef0]

/-- The centre of a cube lies in the cube. -/
lemma refSite_mem_cell (S : SeqDom) (j : ℕ) (c : (scaleGrid S j).Idx) :
    S.ef (refSite (N := SequenceAverages.N0 S) S.L S.mM j c) ∈ cell (gridSide S (S.L ^ S.mM) j) (gctr S j c) := by
  rw [ef_refSite, mem_cell, sub_self, norm_zero]
  exact (div_pos (gridSide_pos S S.mM j) two_pos).le

/-- **The fine sites of a union of cubes of `π_j`.** -/
def gfine (S : SeqDom) (j : ℕ) (Z : Finset (scaleGrid S j).Idx) : Set (Site (SequenceAverages.N0 S)) := S.ef ⁻¹' gset S j Z

/-- The centre of a cube of `π_j` lies in a union of cubes iff the cube is one of them. -/
lemma refSite_mem_gfine (S : SeqDom) {j : ℕ} (hj : j ≤ S.k) (Z : Finset (scaleGrid S j).Idx) (C : (scaleGrid S j).Idx) :
    refSite (N := SequenceAverages.N0 S) S.L S.mM j C ∈ gfine S j Z ↔ C ∈ Z := by
  constructor
  · intro h
    obtain ⟨D, hD, hCD⟩ := mem_iUnion₂.1 h
    rw [ef_refSite] at hCD
    rwa [gctr_cell S hj hCD]
  · exact fun h => mem_iUnion₂.2 ⟨C, h, refSite_mem_cell S j C⟩

/-- **The cubes of `π_{n+1}` of the domain `P` are the cubes of `P`.** -/
lemma cubeS_gfine (S : SeqDom) {j : ℕ} (hj : j ≤ S.k) (Z : Finset (scaleGrid S j).Idx) : cubeS S (gfine S j Z) j = Z := by
  ext C
  unfold cubeS
  rw [Finset.mem_filter, refSite_mem_gfine S hj Z C, and_iff_right (Finset.mem_univ _)]

set_option hygiene false in
local notation "TT" => walkSeq S n mw hmw hC

set_option hygiene false in
local notation "TT'" => walkSeq S' n mw hmw' hC'

/-! ### Two steps with a grid map -/

/-- **Two steps and a grid map of a union `P` of cubes of `π_{n+1}`** (`prop:activity-locality`) whose sites and their
images lie in the regions of the steps. -/
structure ActGrid {G : GaugeGroup N} {hG : G.LieInput} {rM : ℝ} {F : ActNums} {S S' : SeqDom} {n : ℕ} {hj : n + 1 ≤ S.k}
    {hj' : n + 1 ≤ S'.k} {mw : ℕ} {hmw : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw}
    {hmw' : mw ≤ (oldSeq S' n).mM} {hC' : RetainedBaseCells (oldSeq S' n) mw} {γ CD CD' : ℝ}
    {ΩD : Set (Tor (ellT S.L S.mT))} [Fact (S.IsWide ΩD)] (A : ActStep hG rM F hj hmw hC ΩD γ CD) {ΩD' : Set (Tor (ellT S'.L S'.mT))} [Fact (S'.IsWide ΩD')] (A' : ActStep hG rM F hj' hmw' hC' ΩD' γ CD')
    (P : Finset (scaleGrid S (n + 1)).Idx) where
  hk : S'.k = S.k
  hL : S'.L = S.L
  hmM : S'.mM = S.mM
  wide : 10 * S.L ^ S.mM < S.L ^ S.mT
  wide' : 10 * S'.L ^ S'.mM < S'.L ^ S'.mT
  R4 : 4 ≤ S.R
  R4' : 4 ≤ S'.R
  τ : GridMap S S' n (gfine S (n + 1) P)
  sub : ∀ x ∈ gfine S (n + 1) P, S.ef x ∈ S.Ω (n + 1)
  sub' : ∀ x ∈ gfine S (n + 1) P, S'.ef (τ.map x) ∈ S'.Ω (n + 1)
  RW_ge : 30 ≤ F.RW
  mw_ge : 4 ≤ mw
  /-- the second layer after the step is empty in both sequences -/
  hΩ : S.Ω (n + 2) = ∅
  hΩ' : S'.Ω (n + 2) = ∅
  RX_ge : 32 * S.L ≤ F.RX
  RWX : F.RW ≠ F.RX
  γ_pos : 0 < γ
  γr_pos : 0 < F.γr

namespace ActGrid

variable {G : GaugeGroup N} {hG : G.LieInput} {rM : ℝ} {F : ActNums} {S S' : SeqDom} {n : ℕ} {hj : n + 1 ≤ S.k}
  {hj' : n + 1 ≤ S'.k} {mw : ℕ} {hmw : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw}
  {hmw' : mw ≤ (oldSeq S' n).mM} {hC' : RetainedBaseCells (oldSeq S' n) mw} {γ CD CD' : ℝ}
  {ΩD : Set (Tor (ellT S.L S.mT))} [Fact (S.IsWide ΩD)] {A : ActStep hG rM F hj hmw hC ΩD γ CD} {ΩD' : Set (Tor (ellT S'.L S'.mT))} [Fact (S'.IsWide ΩD')] {A' : ActStep hG rM F hj' hmw' hC' ΩD' γ CD'}
  {P : Finset (scaleGrid S (n + 1)).Idx} (D : ActGrid A A' P)

/-- The grid map of the walk sequences. -/
def τw : GridMap (TT) (TT') n (gfine S (n + 1) P) where
  map := D.τ.map
  σ := D.τ.σ
  isId := D.τ.isId
  id_spec := D.τ.id_spec
  lift := D.τ.lift
  v := D.τ.v
  corner := D.τ.corner
  side := D.τ.side
  lift_spec := D.τ.lift_spec
  lift_box := D.τ.lift_box
  side_lt := D.τ.side_lt
  v_dvd := fun h μ => (Int.natCast_dvd_natCast.2 (pow_dvd_pow S.L (show mw + n + 1 ≤ S.mM + n + 1 from
    Nat.add_le_add_right (Nat.add_le_add_right hmw _) _))).trans (D.τ.v_dvd h μ)
  map_spec := D.τ.map_spec

/-- The bundled setting of `WGrid.ofSetting`. -/
def base : WGrid :=
  WGrid.ofSetting S S' n hj D.hk D.hL mw hmw hmw' hC hC' D.R4 D.R4' A.hM A.hR A'.hM A'.hR Fact.out Fact.out A.hD A'.hD
    (gfine S (n + 1) P) D.τw
    D.sub D.sub' F.e F.m' F.hme A.heM A'.heM F.RW D.RW_ge A.size D.wide A'.size D.wide' (by have := A.h28; omega) D.mw_ge

/-- **The bundled setting of the two walk sequences**, with its data written out. -/
@[reducible] def W : WGrid where
  S := S
  S' := S'
  n := n
  hn := hj
  hn' := hj'
  hk := D.hk
  hL := D.hL
  hjk := hj
  mw := mw
  hmw := hmw
  hmw' := hmw'
  hC := hC
  hC' := hC'
  hR4 := D.R4
  hR4' := D.R4'
  hMw := D.base.hMw
  hMw' := D.base.hMw'
  hmw4 := D.mw_ge
  hM := A.hM
  hR := A.hR
  hM' := A'.hM
  hR' := A'.hR
  ΩD := ΩD
  ΩD' := ΩD'
  hWd := Fact.out
  hWd' := Fact.out
  hD := A.hD
  hD' := A'.hD
  X := gfine S (n + 1) P
  τ := D.τw
  hcorr := D.base.hcorr
  hOcorr := D.base.hOcorr
  hDcorr := D.base.hDcorr
  hDstep := D.base.hDstep
  hsm := D.base.hsm
  hsm' := D.base.hsm'
  hsm40 := D.base.hsm40
  hsm40' := D.base.hsm40'
  e := F.e
  m' := F.m'
  hme := F.hme
  heM := A.heM
  heM' := A'.heM
  ρB := D.base.ρB
  Rd := D.base.Rd
  R := D.base.R
  hρB := D.base.hρB
  hρB3 := D.base.hρB3
  hρB9 := D.base.hρB9
  hρB10 := D.base.hρB10
  hNB := D.base.hNB
  hNB' := D.base.hNB'
  hRR := D.base.hRR
  hsmall := D.base.hsmall
  hsmall' := D.base.hsmall'
  hRd := D.base.hRd
  hpu := D.base.hpu
  hlb := D.base.hlb
  hlb' := D.base.hlb'

lemma built : D.W.Built := ⟨fun _ => rfl, fun _ => rfl⟩

lemma inRegion : D.W.InRegion := D.sub

/-- The image of a cube of `π_i`. -/
abbrev φ (i : ℕ) : (scaleGrid S i).Idx → (scaleGrid S' i).Idx := cubeφ D.τ i

/-- The cube of `π_i` with a given image. -/
abbrev ψ (i : ℕ) : (scaleGrid S' i).Idx → (scaleGrid S i).Idx := cubeψ D.τ i

/-- **The cubes of `π_n` and `π_{n+1}` correspond.** -/
theorem iso {i : ℕ} (hi : i ≤ n + 1) :
    IdxIso (scaleGrid S i) (scaleGrid S' i) (D.φ i) (D.ψ i) (cubeS S (gfine S (n + 1) P) i) (cubeS' D.τ i) :=
  cubeIso D.τ D.hk D.hL D.hmM hj D.wide D.wide' hi

/-- The centres of the cubes of `P` lie in the domain of the map. -/
lemma mem_X {C : (scaleGrid S (n + 1)).Idx} (hC : C ∈ P) :
    refSite (N := SequenceAverages.N0 S) S.L S.mM (n + 1) C ∈ gfine S (n + 1) P :=
  mem_iUnion₂.2 ⟨C, hC, refSite_mem_cell S (n + 1) C⟩

include D in
lemma P_sub : P ⊆ cubeS S (gfine S (n + 1) P) (n + 1) := (cubeS_gfine S hj P).ge

/-- The centre of the image of a cube of `P`. -/
lemma cellMap_gctr {C : (scaleGrid S (n + 1)).Idx} (hC : C ∈ P) :
    D.W.cellMap (gctr S (n + 1) C) = gctr S' (n + 1) (D.φ (n + 1) C) := by
  have h1 := ref_cubeφ D.τ D.hk D.hL D.hmM hj le_rfl (D.P_sub hC)
  have h2 := ef_refSite S' (n + 1) (D.φ (n + 1) C)
  have h3 : refSite (N := SequenceAverages.N0 S') S'.L S'.mM (n + 1) (D.φ (n + 1) C) =
      refSite (N := SequenceAverages.N0 S') S.L S.mM (n + 1) (D.φ (n + 1) C) :=
    congrArg₂ (fun l m => refSite (N := SequenceAverages.N0 S') l m (n + 1) (D.φ (n + 1) C)) D.hL D.hmM
  rw [← crd_gctr S (n + 1) C] at h1
  exact (congrArg S'.ef (h3.trans h1)).symm.trans h2

/-- **The image of the sites of `P` are the sites of the image of `P`.** -/
theorem image_gfine : D.τ.map '' gfine S (n + 1) P = gfine S' (n + 1) (P.image (D.φ (n + 1))) := by
  have e : piSide (S := TT) (S.mM + 1) n = gridSide S (S.L ^ S.mM) (n + 1) := piSide_step S n
  have e' : piSide (S := TT') (S.mM + 1) n = gridSide S' (S'.L ^ S'.mM) (n + 1) := by
    rw [← D.hmM]; exact piSide_step S' n
  have hN0 : SequenceAverages.N0 (TT) = 2 * S.L ^ ((TT).mT + (TT).k) := SequenceAverages.N0_eq (TT)
  have hN0' : SequenceAverages.N0 (TT') = 2 * S.L ^ ((TT').mT + (TT').k) := by
    rw [SequenceAverages.N0_eq, show (TT').L = S.L from D.hL]
  have hmn' : S.mM + 1 + n ≤ (TT').mT + (TT').k := by have := A'.hmn; rwa [D.hmM] at this
  have hlt : ∀ a b, a ≤ b → S.L ^ a < 2 * S.L ^ b := fun a b hab => by
    have h1 := Nat.pow_le_pow_right S.Lpos hab
    have h2 : 0 < S.L ^ b := pow_pos S.Lpos _
    omega
  have key := D.W.image_cells (m := S.mM + 1) (n' := n) (P.image (gctr S (n + 1))) (fun c hc => by
      obtain ⟨C, -, rfl⟩ := Finset.mem_image.1 hc
      rw [e]; exact gctr_lat S hj C) (by
      rw [e]
      exact (congrArg (S.ef ⁻¹' ·) (Finset.set_biUnion_finset_image (s := P) (f := gctr S (n + 1))
        (g := fun c => cell (gridSide S (S.L ^ S.mM) (n + 1)) c))).symm) (hN0.symm ▸ hlt _ _ A.hmn) (hN0'.symm ▸ hlt _ _ hmn')
  rw [e'] at key
  refine Eq.trans key (congrArg (S'.ef ⁻¹' ·) ?_)
  refine (Finset.set_biUnion_finset_image (s := P) (f := gctr S (n + 1))
    (g := fun c => cell (gridSide S' (S'.L ^ S'.mM) (n + 1)) (D.W.cellMap c))).trans (Eq.trans ?_
      (Finset.set_biUnion_finset_image (s := P) (f := D.φ (n + 1))
        (g := fun C => cell (gridSide S' (S'.L ^ S'.mM) (n + 1)) (gctr S' (n + 1) C))).symm)
  exact iUnion₂_congr fun C hC => congrArg (cell (gridSide S' (S'.L ^ S'.mM) (n + 1))) (D.cellMap_gctr hC)

/-- **A cube of `P` meets `X⁺(ω)` iff its image meets `X⁺(τω)`.** -/
theorem meets_iff {ω : RWalk A.hD F.RW} {ω' : RWalk A'.hD F.RW} (h : WalkImage D.W.τ D.W.hk ω ω') (hX : ω.X ⊆ D.W.X)
    {C : (scaleGrid S (n + 1)).Idx} (hCP : C ∈ P) : D.φ (n + 1) C ∈ A'.cls ω' ↔ C ∈ A.cls ω := by
  have e : piSide (S := TT) (S.mM + 1) n = gridSide S (S.L ^ S.mM) (n + 1) := piSide_step S n
  have hs : gridSide S' (S'.L ^ S'.mM) (n + 1) = gridSide S (S.L ^ S.mM) (n + 1) := by
    unfold gridSide; rw [D.hL, D.hk, D.hmM]
  have h1 := D.W.meet_map h hX (m := S.mM + 1) (n' := n) (c := gctr S (n + 1) C)
    (by rw [e]; exact gctr_lat S hj C) (by
      show crd S 0 (gctr S (n + 1) C) ∈ _
      rw [crd_gctr]; exact mem_X hCP) (s := gridSide S (S.L ^ S.mM) (n + 1)) (gridSide_pos S S.mM (n + 1)).le
  rw [D.cellMap_gctr hCP] at h1
  rw [ActStep.mem_cls, ActStep.mem_cls, hs]
  exact (iff_of_eq (congrArg Set.Nonempty (inter_comm _ _))).trans (h1.trans (iff_of_eq (congrArg Set.Nonempty (inter_comm _ _))))

/-- **The cubes which meet `X⁺(ω)` lie in `P` iff those which meet `X⁺(τω)` lie in the image of `P`** (`cellsP_sub_iff`
with a cube of `P` as the excluded cell). -/
theorem meets_sub_iff {ω : RWalk A.hD F.RW} {ω' : RWalk A'.hD F.RW} (h : WalkImage D.W.τ D.W.hk ω ω')
    (hX : ω.X ⊆ D.W.X) (hP : P.Nonempty) :
    A.cls ω ⊆ P ↔ A'.cls ω' ⊆ P.image (D.φ (n + 1)) := by
  obtain ⟨C₀, hC₀⟩ := hP
  have e : piSide (S := TT) (S.mM + 1) n = gridSide S (S.L ^ S.mM) (n + 1) := piSide_step S n
  have e' : piSide (S := TT') (S.mM + 1) n = gridSide S' (S'.L ^ S'.mM) (n + 1) := by
    rw [← D.hmM]; exact piSide_step S' n
  have hmn : S.mM + 1 + n ≤ (TT).mT + (TT).k := A.hmn
  have hmn' : S.mM + 1 + n ≤ (TT').mT + (TT').k := by have := A'.hmn; rwa [D.hmM] at this
  have h28 := A.h28
  have hsize : (20 + 2 * F.RW) * S.L * S.L ^ mw ≤ S.L ^ (S.mM + 1) :=
    A.size.trans (Nat.pow_le_pow_right S.Lpos (Nat.le_succ _))
  have hN0 : SequenceAverages.N0 (TT) = 2 * S.L ^ ((TT).mT + (TT).k) := SequenceAverages.N0_eq (TT)
  have hN0' : SequenceAverages.N0 (TT') = 2 * S.L ^ ((TT').mT + (TT').k) := by
    rw [SequenceAverages.N0_eq, show (TT').L = S.L from D.hL]
  have hη : 0 < eta S.L S.k := eta_pos (k := S.k) S.Lpos
  have hlat : ∀ C, gctr S (n + 1) C ∈ Lat (ellT (TT).L (TT).mT) (piSide (S := TT) (S.mM + 1) n) := fun C => by
    rw [e]; exact gctr_lat S hj C
  have hcX : ∀ C ∈ P, crd (TT) 0 (gctr S (n + 1) C) ∈ D.W.X := fun C hC => by
    show crd S 0 (gctr S (n + 1) C) ∈ _
    rw [crd_gctr]; exact mem_X hC
  have key := D.W.cellsP_sub_iff h hX (m := S.mM + 1) (n' := n) hmn hmn'
    (fun hi μ => by have := D.τ.v_dvd hi μ; rwa [show S.mM + n + 1 = S.mM + 1 + n by omega] at this)
    (D.W.dvd_N0 hmn) (D.W.dvd_N0' hmn') (hlat C₀) (hcX C₀ hC₀) (fun q hq => by
      have hlev : (q.1.1 : ℕ) = n := D.W.good_level_eq D.inRegion (D.W.good_of_mem hX hq)
      have hr : q.2 ≤ F.RW := (ω.mem q hq).2
      have e1 : sM (TT) q.1.1 = ((S.L ^ mw : ℕ) : ℝ) * (((S.L ^ n : ℕ) : ℝ) * eta S.L S.k) := by
        show ((S.L ^ mw : ℕ) : ℝ) * sp S.L S.k q.1.1 = _
        rw [hlev]; unfold sp; push_cast; ring
      have e2 : sp S.L S.k n = ((S.L ^ n : ℕ) : ℝ) * eta S.L S.k := by unfold sp; push_cast; ring
      have e3 : piSide (S := TT) (S.mM + 1) n = ((S.L ^ (S.mM + 1 + n) : ℕ) : ℝ) * eta S.L S.k :=
        WalkFamilies.piSide_eq (S := TT) (S.mM + 1) n
      show 2 * ((((q.2 : ℝ) + 10) * sM (TT) q.1.1 + sp S.L S.k n + piSide (S := TT) (S.mM + 1) n / 2) / eta S.L S.k) + 1 < _ ∧
        2 * ((((q.2 : ℝ) + 10) * sM (TT) q.1.1 + sp S.L S.k n + piSide (S := TT) (S.mM + 1) n / 2) / eta S.L S.k) + 1 < _
      rw [e1, e2, e3, real_size hη, hN0, hN0']
      exact ⟨by exact_mod_cast (det_sizes (q2 := q.2) (by omega) hsize hmn hr).1,
        by exact_mod_cast (det_sizes (q2 := q.2) (by omega) hsize hmn' hr).1⟩)
    (gctr S (n + 1) '' (P : Set _)) (by
      rintro _ ⟨C, hC, rfl⟩
      exact ⟨hlat C, hcX C hC⟩)
  -- the cubes which meet `X⁺` and are not the excluded one, in both settings
  have h1 : A.cls ω ⊆ P ↔
      LE.le (α := Set (Tor (ellT (TT).L (TT).mT)))
        ↑(cellsP (S := TT) hmn (cell (piSide (S := TT) (S.mM + 1) n) (gctr S (n + 1) C₀)) ω) (gctr S (n + 1) '' (P : Set _)) := by
    constructor
    · intro hh c hc
      obtain ⟨⟨hcL, -⟩, y, hy, hm⟩ := mem_cellsP.1 hc
      rw [e] at hcL hm
      obtain ⟨C, rfl⟩ := exists_gctr S hj hcL
      exact ⟨C, hh (ActStep.mem_cls.2 ⟨y, hm, hy⟩), rfl⟩
    · intro hh C hm
      obtain ⟨y, hyC, hy⟩ := ActStep.mem_cls.1 hm
      by_cases hCC : C = C₀
      · rwa [hCC]
      · have h2 : gctr S (n + 1) C ∈ cellsP (S := TT) hmn (cell (piSide (S := TT) (S.mM + 1) n) (gctr S (n + 1) C₀)) ω :=
          mem_cellsP.2 ⟨⟨hlat C, (not_cell_sub_iff (S := TT) hmn (hlat C) (hlat C₀)).2 fun hh =>
            hCC (gctr_injective S hj hh)⟩, y, hy, by rw [e]; exact hyC⟩
        obtain ⟨C₁, hC₁, h3⟩ := hh h2
        rwa [← gctr_injective S hj h3]
  have h1' : A'.cls ω' ⊆ P.image (D.φ (n + 1)) ↔
      LE.le (α := Set (Tor (ellT (TT').L (TT').mT)))
        ↑(cellsP (S := TT') hmn' (cell (piSide (S := TT') (S.mM + 1) n) (D.W.cellMap (gctr S (n + 1) C₀))) ω')
        (D.W.cellMap '' (gctr S (n + 1) '' (P : Set _))) := by
    have hlat' : ∀ C, gctr S' (n + 1) C ∈ Lat (ellT (TT').L (TT').mT) (piSide (S := TT') (S.mM + 1) n) := fun C => by
      rw [e']; exact gctr_lat S' hj' C
    rw [D.cellMap_gctr hC₀]
    constructor
    · intro hh c hc
      obtain ⟨⟨hcL, -⟩, y, hy, hm⟩ := mem_cellsP.1 hc
      rw [e'] at hcL hm
      obtain ⟨C', rfl⟩ := exists_gctr S' hj' hcL
      obtain ⟨C, hC, rfl⟩ := Finset.mem_image.1 (hh (ActStep.mem_cls.2 ⟨y, hm, hy⟩))
      exact ⟨_, ⟨C, hC, rfl⟩, D.cellMap_gctr hC⟩
    · intro hh C' hm
      obtain ⟨y, hyC, hy⟩ := ActStep.mem_cls.1 hm
      by_cases hCC : C' = D.φ (n + 1) C₀
      · rw [hCC]; exact Finset.mem_image_of_mem _ hC₀
      · have h2 : gctr S' (n + 1) C' ∈ cellsP (S := TT') hmn' (cell (piSide (S := TT') (S.mM + 1) n)
            (gctr S' (n + 1) (D.φ (n + 1) C₀))) ω' :=
          mem_cellsP.2 ⟨⟨hlat' C', (not_cell_sub_iff (S := TT') hmn' (hlat' C') (hlat' _)).2 fun hh =>
            hCC (gctr_injective S' hj' hh)⟩, y, hy, by rw [e']; exact hyC⟩
        obtain ⟨_, ⟨C, hC, rfl⟩, h3⟩ := hh h2
        rw [D.cellMap_gctr hC] at h3
        rw [← gctr_injective S' hj' h3]
        exact Finset.mem_image_of_mem _ hC
  rw [h1, h1']
  exact key

/-- **The parameters of corresponding walks agree**: `s'_{τω} = s_ω` for parameters which vanish outside `P`, respectively
outside its image, and correspond on `P`. -/
theorem cf_map {Z : Finset (scaleGrid S n).Idx} {Z' : Finset (scaleGrid S' n).Idx} (hP : P.Nonempty)
    (hZ : coarseSet S hj Z ⊆ P) (hZ' : coarseSet S' hj' Z' = (coarseSet S hj Z).image (D.φ (n + 1)))
    {s : (scaleGrid S (n + 1)).Idx → ℂ} {s' : (scaleGrid S' (n + 1)).Idx → ℂ} (hs : ∀ C, C ∉ P → s C = 0)
    (hs' : ∀ C', C' ∉ P.image (D.φ (n + 1)) → s' C' = 0) (hss : ∀ C ∈ P, s' (D.φ (n + 1) C) = s C)
    {ω : RWalk A.hD F.RW} {ω' : RWalk A'.hD F.RW} (h : WalkImage D.W.τ D.W.hk ω ω') (hX : ω.X ⊆ D.W.X) :
    A'.cf Z' s' ω' = A.cf Z s ω := by
  have hiso := D.iso (le_refl (n + 1))
  have hsub := D.meets_sub_iff h hX hP
  rw [ActStep.cf_eq, ActStep.cf_eq]
  by_cases hin : A.cls ω ⊆ P
  · have hin' := hsub.1 hin
    have h1 : A'.cls ω' \ coarseSet S' hj' Z' = (A.cls ω \ coarseSet S hj Z).image (D.φ (n + 1)) := by
      ext C'
      rw [hZ', Finset.mem_image]
      constructor
      · intro hC'
        obtain ⟨h3, h2⟩ := Finset.mem_sdiff.1 hC'
        obtain ⟨C, hC, rfl⟩ := Finset.mem_image.1 (hin' h3)
        exact ⟨C, Finset.mem_sdiff.2 ⟨(D.meets_iff h hX hC).1 h3, fun h4 => h2 (Finset.mem_image_of_mem _ h4)⟩, rfl⟩
      · rintro ⟨C, hC1, rfl⟩
        obtain ⟨h3, h2⟩ := Finset.mem_sdiff.1 hC1
        have hC := hin h3
        exact Finset.mem_sdiff.2 ⟨(D.meets_iff h hX hC).2 h3,
          fun h4 => h2 ((hiso.mem_image_iff (hZ.trans D.P_sub) (D.P_sub hC)).1 h4)⟩
    rw [h1, Finset.prod_image fun C hC1 E hE1 he => hiso.injOn (D.P_sub (hin (Finset.mem_sdiff.1 hC1).1))
      (D.P_sub (hin (Finset.mem_sdiff.1 hE1).1)) he]
    exact Finset.prod_congr rfl fun C hC1 => hss C (hin (Finset.mem_sdiff.1 hC1).1)
  · -- a cube outside `P` meets `X⁺(ω)`: both parameters vanish
    obtain ⟨C, hm, hCP⟩ := Finset.not_subset.1 hin
    obtain ⟨C', hm', hCP'⟩ := Finset.not_subset.1 fun h2 => hin (hsub.2 h2)
    rw [Finset.prod_eq_zero (Finset.mem_sdiff.2 ⟨hm', fun h2 => hCP' (by
        rw [hZ'] at h2; exact Finset.image_subset_image hZ h2)⟩) (hs' C' hCP'),
      Finset.prod_eq_zero (Finset.mem_sdiff.2 ⟨hm, fun h2 => hCP (hZ h2)⟩) (hs C hCP)]

end ActGrid

end WalkFamilies
end CoreLean
