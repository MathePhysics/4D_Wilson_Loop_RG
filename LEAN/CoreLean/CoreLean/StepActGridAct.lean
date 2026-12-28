module

public import CoreLean.LAA2Lift
public import CoreLean.StepActH
public import CoreLean.StepActGridInt
public import CoreLean.StepActGridSum

@[expose] public section

/-! # The activities under a grid map

BALABAN_CORE.tex, `prop:activity-locality`(i), (ii): for two steps with a grid map of a polymer `Z` of `π_{n+1}` and with
corresponding cut-offs, potentials, and marked factors, `𝖧'_{𝔊''}(τ(Z); τ_*q) = 𝖧_{𝔊'}(Z; q)`.
* `ActGrid.K_surj`, `isoN`, `isoP`: the cubes of `π_n` and `π_{n+1}` in `Z` correspond;
* `ActGrid.BRel`: the relation of the bonds of `T^{(n)}`; `ActGrid.sumCorr`: the sums of the two activities correspond;
* `ActGrid.actH_map`: the activities agree. -/

open Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace Contracted.Grid.IdxIso

variable {g g' : Grid} {φ : g.Idx → g'.Idx} {ψ : g'.Idx → g.Idx} {X : Finset g.Idx} {X' : Finset g'.Idx}

/-- **The restriction to a subset of the cubes.** -/
theorem restrict (h : IdxIso g g' φ ψ X X') {Y : Finset g.Idx} (hY : Y ⊆ X) : IdxIso g g' φ ψ Y (Y.image φ) where
  maps := fun _ hc => Finset.mem_image_of_mem _ hc
  maps' := fun c' hc' => by
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hc'
    rwa [h.li c (hY hc)]
  li := fun c hc => h.li c (hY hc)
  ri := fun c' hc' => h.ri c' (h.image_sub hY hc')
  step := by
    obtain ⟨σ, h1, h2⟩ := h.step
    exact ⟨σ, fun c hc δ hδ hcδ => h1 c (hY hc) δ hδ (hY hcδ),
      fun c' hc' δ hδ hcδ => h2 c' (h.image_sub hY hc') δ hδ (h.image_sub hY hcδ)⟩

end Contracted.Grid.IdxIso

namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages
  RetainedGauge RetainedUnit SequenceOperators CompressedInverse ConcretePairing LatticePaths Contracted Contracted.Grid
  GridMaps ComplexGauss BlockFormDirichlet BlockFormDirichlet.LayerBump ActStep RetainedSmallField ParamExp

variable {N : ℕ} [NeZero N]

/-- **The centre of a cube of `π_n` lies in the cube of `π_{n+1}` which contains it.** -/
lemma refSite_mem_K (S : SeqDom) {n : ℕ} (hj : n + 1 ≤ S.k) (c : (scaleGrid S n).Idx) :
    S.ef (refSite (N := SequenceAverages.N0 S) S.L S.mM n c) ∈
      cell (gridSide S (S.L ^ S.mM) (n + 1)) (gctr S (n + 1) (K (scaleCells_succ S hj) c)) := by
  obtain ⟨r, hr, e⟩ := (K_eq_iff S hj c _).1 rfl
  rw [e, mem_cell]
  refine (congrArg (fun t => ‖S.ef _ - t‖) (ef_refSite S (n + 1) (K (scaleCells_succ S hj) c)).symm).trans_le ?_
  rw [norm_emb_sub S.Lpos (N0_eq S)]
  have h1 := GridMaps.dinf_ofs_le (S := S) (refSite S.L S.mM (n + 1) (K (scaleCells_succ S hj) c))
    (w := fun ν => r ν * (S.L ^ (S.mM + n) : ℕ)) (r := hS S * S.L ^ (S.mM + n)) fun ν => by
      rw [abs_mul, Nat.abs_cast]
      push_cast
      exact mul_le_mul_of_nonneg_right (hr ν) (by positivity)
  have h2 : ((Blocks.dinf (ofs (refSite (N := SequenceAverages.N0 S) S.L S.mM (n + 1) (K (scaleCells_succ S hj) c))
      fun ν => r ν * (S.L ^ (S.mM + n) : ℕ)) (refSite S.L S.mM (n + 1) (K (scaleCells_succ S hj) c)) : ℕ) : ℝ) ≤
        ((hS S * S.L ^ (S.mM + n) : ℕ) : ℝ) := by exact_mod_cast h1
  have hη : 0 < eta S.L S.k := eta_pos (k := S.k) S.Lpos
  refine (mul_le_mul_of_nonneg_right h2 hη.le).trans ?_
  rw [gridSide_succ]
  have h3 : gridSide S (S.L ^ S.mM) n = (S.L : ℝ) ^ (S.mM + n) * eta S.L S.k := by
    unfold gridSide sp; push_cast; rw [pow_add]; ring
  rw [h3]
  have h4 : 0 ≤ (S.L : ℝ) ^ (S.mM + n) * eta S.L S.k := by positivity
  push_cast
  linarith only [h4]

/-- A bond of `𝖻^*(𝒪)` is a bond of the layer `n` of the walk sequence. -/
lemma exists_lbond {S : SeqDom} {n : ℕ} (hj : n + 1 ≤ S.k) {mw : ℕ} (hmw : mw ≤ (oldSeq S n).mM)
    (hC : RetainedBaseCells (oldSeq S n) mw) {b : Bd S n} (hb : b ∈ bStarO S n) :
    ∃ c : LBond (walkSeq S n mw hmw hC), key S n b = c.1 :=
  ⟨⟨(n, levelPoint S n b.2, b.1), isLayerBond_bO hj hb.1⟩, rfl⟩

set_option hygiene false in
local notation "TT" => walkSeq S n mw hmw hC

set_option hygiene false in
local notation "TT'" => walkSeq S' n mw hmw' hC'

namespace ActGrid

variable {G : GaugeGroup N} {hG : G.LieInput} {rM : ℝ} {F : ActNums} {S S' : SeqDom} {n : ℕ} {hj : n + 1 ≤ S.k}
  {hj' : n + 1 ≤ S'.k} {mw : ℕ} {hmw : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw}
  {hmw' : mw ≤ (oldSeq S' n).mM} {hC' : RetainedBaseCells (oldSeq S' n) mw} {γ CD CD' : ℝ}
  {ΩD : Set (Tor (ellT S.L S.mT))} [Fact (S.IsWide ΩD)] {A : ActStep hG rM F hj hmw hC ΩD γ CD} {ΩD' : Set (Tor (ellT S'.L S'.mT))} [Fact (S'.IsWide ΩD')] {A' : ActStep hG rM F hj' hmw' hC' ΩD' γ CD'}
  {P : Finset (scaleGrid S (n + 1)).Idx} (D : ActGrid A A' P)

/-! ### The cubes -/

include D in
/-- The cubes of `π_n` in `P` have their centres in the domain of the map. -/
lemma fine_sub : fineSet hj P ⊆ cubeS S (gfine S (n + 1) P) n := fun c hc =>
  Finset.mem_filter.2 ⟨Finset.mem_univ _, mem_iUnion₂.2 ⟨_, (Finset.mem_filter.1 hc).2, refSite_mem_K S hj c⟩⟩

/-- The cube of `π_{n+1}` which contains the image of a cube of `π_n` in `P`. -/
lemma K_map {c : (scaleGrid S n).Idx} (hc : c ∈ fineSet hj P) :
    K (scaleCells_succ S' hj') (D.φ n c) = D.φ (n + 1) (K (scaleCells_succ S hj) c) :=
  K_cubeφ D.τ D.hk D.hL D.hmM hj D.wide D.wide' (D.fine_sub hc) hj' (D.P_sub (Finset.mem_filter.1 hc).2)

/-- **The cubes of `π_n` in the image of `P` are images of cubes of `P`.** -/
theorem K_surj {c' : (scaleGrid S' n).Idx} (hc' : c' ∈ fineSet hj' (P.image (D.φ (n + 1)))) :
    ∃ c ∈ fineSet hj P, D.φ n c = c' := by
  haveI h0 : NeZero (scaleCells S n) := (scaleGrid S n).hn
  haveI h0' : NeZero (scaleCells S' n) := (scaleGrid S' n).hn
  haveI h1 : NeZero (scaleCells S (n + 1)) := (scaleGrid S (n + 1)).hn
  obtain ⟨C, hC, hCc⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hc').2
  obtain ⟨r₁, hr₁, e⟩ := (K_eq_iff S' hj' c' _).1 hCc.symm
  -- the offset in the directions of `S`
  obtain ⟨r, rfl⟩ : ∃ r : Fin 4 → ℤ, r₁ = r ∘ D.τ.σ.symm :=
    ⟨r₁ ∘ D.τ.σ, by rw [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]⟩
  have hr : ∀ ν, |r ν| ≤ (hS S' : ℤ) := fun ν => by
    have := hr₁ (D.τ.σ ν); rwa [Function.comp_apply, Equiv.symm_apply_apply] at this
  have hh : hS S' = hS S := by
    have h1 := SequenceAverages.L_eq S; have h2 := SequenceAverages.L_eq S'; have := D.hL; omega
  rw [hh] at hr
  rw [D.hL, D.hmM] at e
  have hP := scaleCells_mul S (i := n) (by omega)
  have hP' := scaleCells_mul S' (i := n) (by omega)
  have hP1 := scaleCells_mul S hj
  rw [D.hL, D.hmM] at hP'
  -- the cube of `π_n` at the offset `r` from the centre of `C`
  obtain ⟨c, hcr⟩ : ∃ c : (scaleGrid S n).Idx, refSite (N := SequenceAverages.N0 S) S.L S.mM n c =
      ofs (refSite S.L S.mM (n + 1) C) fun ν => r ν * (S.L ^ (S.mM + n) : ℕ) := by
    refine ⟨fun ν => ((((C ν).val * S.L : ℕ) : ℤ) + r ν : ℤ), ?_⟩
    refine (refSite_int hP (v := fun ν => (((C ν).val * S.L : ℕ) : ℤ) + r ν) fun ν => rfl).trans (Eq.trans ?_
      (congrArg (fun y : Site (SequenceAverages.N0 S) => ofs y (fun ν => r ν * (S.L ^ (S.mM + n) : ℕ) : Fin 4 → ℤ)) (refSite_int hP1 (v := fun ν => ((C ν).val : ℤ))
        fun ν => (Int.cast_natCast _).trans (ZMod.natCast_zmod_val (C ν))).symm))
    funext ν
    show _ = ((((C ν).val : ℤ) * (S.L ^ (S.mM + (n + 1)) : ℕ) : ℤ) : ZMod (SequenceAverages.N0 S)) + ((r ν * (S.L ^ (S.mM + n) : ℕ) : ℤ) : ZMod (SequenceAverages.N0 S))
    rw [← add_assoc, pow_succ]
    push_cast; ring
  have hK : K (scaleCells_succ S hj) c = C := (K_eq_iff S hj c C).2 ⟨r, hr, hcr⟩
  have hcP : c ∈ fineSet hj P := Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [hK]; exact hC⟩
  refine ⟨c, hcP, refSite_inj S.Lpos hP' (Eq.trans ((ref_ofs_iff D.τ D.hk D.hL D.hmM hj D.wide D.wide' (Nat.le_succ n) le_rfl
    (D.fine_sub hcP) (D.P_sub hC) fun ν => ?_).2 hcr) e.symm)⟩
  have h1 : |r ν| ≤ (S.L : ℤ) := (hr ν).trans (by have := SequenceAverages.L_eq S; omega)
  rw [abs_mul, Nat.abs_cast, ← add_assoc, pow_succ, mul_comm]
  push_cast
  exact mul_le_mul_of_nonneg_left h1 (by positivity)

lemma fine_image : (fineSet hj P).image (D.φ n) = fineSet hj' (P.image (D.φ (n + 1))) := by
  ext c'
  constructor
  · intro h
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 h
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by
      rw [D.K_map hc]; exact Finset.mem_image_of_mem _ (Finset.mem_filter.1 hc).2⟩
  · intro h
    obtain ⟨c, hc, rfl⟩ := D.K_surj h
    exact Finset.mem_image_of_mem _ hc

/-- **The cubes of `π_n` in `P` correspond.** -/
theorem isoN : IdxIso (scaleGrid S n) (scaleGrid S' n) (D.φ n) (D.ψ n) (fineSet hj P)
    (fineSet hj' (P.image (D.φ (n + 1)))) := by
  rw [← D.fine_image]
  exact (D.iso (Nat.le_succ n)).restrict D.fine_sub

/-- **The cubes of `P` correspond.** -/
theorem isoP : IdxIso (scaleGrid S (n + 1)) (scaleGrid S' (n + 1)) (D.φ (n + 1)) (D.ψ (n + 1)) P (P.image (D.φ (n + 1))) :=
  (D.iso le_rfl).restrict D.P_sub

/-- **A site of `P` lies in a cube of `π_n` in `P` iff its image lies in the image of the cube.** -/
theorem mem_cellφ {c : (scaleGrid S n).Idx} (hc : c ∈ fineSet hj P) {x : Site (SequenceAverages.N0 S)}
    (hx : x ∈ gfine S (n + 1) P) : S'.ef (D.τ.map x) ∈ cell (gridSide S' (S'.L ^ S'.mM) n) (gctr S' n (D.φ n c)) ↔
      S.ef x ∈ cell (gridSide S (S.L ^ S.mM) n) (gctr S n c) := by
  have hcX := (Finset.mem_filter.1 (D.fine_sub hc)).2
  have hs : gridSide S' (S'.L ^ S'.mM) n = gridSide S (S.L ^ S.mM) n := by
    unfold gridSide; rw [D.hL, D.hk, D.hmM]
  have h1 := ref_cubeφ D.τ D.hk D.hL D.hmM hj (Nat.le_succ n) (D.fine_sub hc)
  have h2 : D.W.cellMap (gctr S n c) = gctr S' n (D.φ n c) := by
    have hp : S'.L ^ (S'.mM + n) = S.L ^ (S.mM + n) := by rw [D.hL, D.hmM]
    have hL : refSite (N := SequenceAverages.N0 S') S'.L S'.mM n (D.φ n c) = refSite S.L S.mM n (D.φ n c) := funext fun μ =>
      congrArg (fun t : ℕ => (((D.φ n c μ).val * t : ℕ) : ZMod (SequenceAverages.N0 S'))) hp
    exact (congrArg (fun y => S'.ef (D.τ.map y)) (crd_gctr S n c)).trans
      ((congrArg S'.ef (hL.trans h1)).symm.trans (ef_refSite S' n (D.φ n c)))
  have h4 := D.W.mem_cell_map (m := S.mM) (n := n) (c := gctr S n c) (gctr_lat S (Nat.le_of_succ_le hj) c) (by
    show crd S 0 (gctr S n c) ∈ _
    rw [crd_gctr]; exact hcX) (x := x) hx (gridSide S (S.L ^ S.mM) n)
  rw [h2] at h4
  rw [hs]
  exact h4

/-! ### The bonds -/

/-- **Corresponding bonds of `T^{(n)}`**: they are given by bonds of the layer `n` which the grid map carries. -/
def BRel (b : Bd S n) (b' : Bd S' n) : Prop :=
  ∃ (c : LBond (TT)) (hc : initialFine (TT) c ∈ D.W.inn.X), key S n b = c.1 ∧ key S' n b' = (D.W.inn.lbMap c hc).1

lemma brel_uniq {b : Bd S n} {b' c' : Bd S' n} (h : D.BRel b b') (h' : D.BRel b c') : b' = c' := by
  obtain ⟨c, hc, h1, h2⟩ := h
  obtain ⟨e, he, h3, h4⟩ := h'
  have h5 : c = e := Subtype.ext (h1.symm.trans h3)
  subst h5
  exact key_injective (Nat.le_of_succ_le hj') (h2.trans h4.symm)

lemma brel_uniq' {b c : Bd S n} {b' : Bd S' n} (h : D.BRel b b') (h' : D.BRel c b') : b = c := by
  obtain ⟨e, he, h1, h2⟩ := h
  obtain ⟨f, hf, h3, h4⟩ := h'
  have h5 : e = f := D.W.inn.lbMap_inj he hf (Subtype.ext (h2.symm.trans h4))
  subst h5
  exact key_injective (Nat.le_of_succ_le hj) (h1.trans h3.symm)

/-- The first ends of corresponding bonds. -/
lemma brel_end {b : Bd S n} {b' : Bd S' n} (h : D.BRel b b') : ∃ x ∈ gfine S (n + 1) P,
    levelPoint S n b.2 = S.ef x ∧ levelPoint S' n b'.2 = S'.ef (D.τ.map x) := by
  obtain ⟨c, hc, h1, h2⟩ := h
  have hcX : initialFine (TT) c ∈ gfine S (n + 1) P := D.W.inner_sub hc
  refine ⟨_, hcX, (key_ends (Nat.le_of_succ_le hj) h1).1.symm, (key_ends (Nat.le_of_succ_le hj') h2).1.symm.trans ?_⟩
  exact congrArg S'.ef (D.W.initialFine_lbMap c hcX)

/-- The second ends of corresponding bonds. -/
lemma brel_end' {b : Bd S n} {b' : Bd S' n} (h : D.BRel b b') : ∃ x ∈ gfine S (n + 1) P,
    levelPoint S n (b.2 + unit _ b.1) = S.ef x ∧ levelPoint S' n (b'.2 + unit _ b'.1) = S'.ef (D.τ.map x) := by
  obtain ⟨c, hc, h1, h2⟩ := h
  have hcX : initialFine (TT) c ∈ gfine S (n + 1) P := D.W.inner_sub hc
  have hend : GridMaps.WGrid.bondEnd (TT) c ∈ gfine S (n + 1) P := D.W.end_mem hc
  refine ⟨_, hend, (key_ends (Nat.le_of_succ_le hj) h1).2.symm, (key_ends (Nat.le_of_succ_le hj') h2).2.symm.trans ?_⟩
  exact congrArg S'.ef (D.W.bondEnd_lbMap D.inRegion c hcX hend)

variable {Sb : Set (Bd S n)} {Sb' : Set (Bd S' n)} (hSb : Sb ⊆ bStarO S n) (hSb' : Sb' ⊆ bStarO S' n)
  (hcorr : D.W.inn.SbCorr Sb Sb')

include hcorr in
/-- Corresponding bonds lie in `S` and `S'` simultaneously. -/
lemma brel_mem {b : Bd S n} {b' : Bd S' n} (h : D.BRel b b') : b' ∈ Sb' ↔ b ∈ Sb := by
  obtain ⟨c, hc, h1, h2⟩ := h
  have e1 : b ∈ Sb ↔ c ∈ ulpS S mw hmw hC Sb := ⟨fun hb => ⟨b, hb, h1⟩, fun ⟨e, he, h3⟩ => by
    rwa [key_injective (Nat.le_of_succ_le hj) (h1.trans h3.symm)]⟩
  have e2 : b' ∈ Sb' ↔ D.W.inn.lbMap c hc ∈ ulpS S' mw hmw' hC' Sb' := ⟨fun hb => ⟨b', hb, h2⟩, fun ⟨e, he, h3⟩ => by
    rwa [key_injective (Nat.le_of_succ_le hj') (h2.trans h3.symm)]⟩
  rw [e1, e2]
  exact (hcorr c hc).symm

include hSb hcorr in
/-- **A bond of `S_0(Y)` has an image.** -/
lemma brel_ex {Y : Finset (scaleGrid S n).Idx} (hY : coarseSet S hj Y ⊆ P) {b : Bd S n} (hb : b ∈ S₀ S n Sb Y) :
    ∃ b', D.BRel b b' := by
  obtain ⟨c, hbc⟩ := exists_lbond hj hmw hC (hSb hb.1)
  have hc : initialFine (TT) c ∈ D.W.inn.X := u₀_inner (A := A) hY ⟨b, hb, hbc⟩
  obtain ⟨b', -, hb'⟩ := (hcorr c hc).1 ⟨b, hb.1, hbc⟩
  exact ⟨b', c, hc, hbc, hb'⟩

include hSb' hcorr in
/-- **A bond of `S_0'(Y')` is an image.** -/
lemma brel_ex' {Y' : Finset (scaleGrid S' n).Idx} (hY : coarseSet S' hj' Y' ⊆ P.image (D.φ (n + 1))) {b' : Bd S' n}
    (hb : b' ∈ S₀ S' n Sb' Y') : ∃ b, D.BRel b b' := by
  obtain ⟨c', hbc⟩ := exists_lbond hj' hmw' hC' (hSb' hb.1)
  have h1 := u₀_inner (A := A') hY (c := c') ⟨b', hb, hbc⟩
  rw [← D.image_gfine, D.hL] at h1
  obtain ⟨x, hx, hxe⟩ := D.W.image_inner.ge h1
  obtain ⟨c, hc, rfl⟩ := D.W.inn.lbMap_surj c' hx hxe.symm
  obtain ⟨b, -, hb1⟩ := (hcorr c hc).2 ⟨b', hb.1, hbc⟩
  exact ⟨b, c, hc, hb1, hbc⟩

/-! ### The sums -/

section Sum

variable {Λ : Finset (scaleGrid S (n + 1)).Idx} {Λ' : Finset (scaleGrid S' (n + 1)).Idx}
  {Pr : Type*} [NormedAddCommGroup Pr] [NormedSpace ℂ Pr] {𝓛 : Set Pr} {𝔸 : Type*} [NormedCommRing 𝔸] [NormedAlgebra ℂ 𝔸]
  {Gm Gm' : Type*} {κ E₀ εV t : ℝ} {d : FluctData G S n Λ Sb 𝓛 𝔸 Gm κ E₀ εV t} {d' : FluctData G S' n Λ' Sb' 𝓛 𝔸 Gm' κ E₀ εV t}
  {𝔊₁ : Finset Gm} {𝔊₂ : Finset Gm'}

/-- A domain in a polymer in `Λ` meets `Λ`. -/
lemma meets_of_fine {S : SeqDom} {n : ℕ} {hj : n + 1 ≤ S.k} {P Λ : Finset (scaleGrid S (n + 1)).Idx} (hPΛ : P ⊆ Λ)
    {Y : Finset (scaleGrid S n).Idx} (hY : Y ⊆ fineSet hj P) : Meets Λ Y ↔ (scaleGrid S n).Conn Y :=
  ⟨fun h => h.1, fun h => by
    obtain ⟨c, hc⟩ := h.nonempty
    exact ⟨h, _, mem_iUnion₂.2 ⟨c, hc, refSite_mem_cell S n c⟩,
      mem_iUnion₂.2 ⟨_, hPΛ (Finset.mem_filter.1 (hY hc)).2, refSite_mem_K S hj c⟩⟩⟩

include hSb hSb' hcorr in
/-- **The sums of the activities of `P` and of its image correspond.** -/
theorem sumCorr (hPΛ : P ⊆ Λ) (hPΛ' : P.image (D.φ (n + 1)) ⊆ Λ') (hsub : 𝔊₁.biUnion d.D ⊆ fineSet hj P)
    (hmk : 𝔊₂.biUnion d'.D = (𝔊₁.biUnion d.D).image (D.φ n)) :
    SumCorr hj hj' d d' 𝔊₁ 𝔊₂ (D.φ n) (D.ψ n) (D.φ (n + 1)) (D.ψ (n + 1)) P (P.image (D.φ (n + 1))) D.BRel where
  iso := D.isoN
  iso₁ := D.isoP
  Kφ := fun _ hc => D.K_map hc
  uniq := fun _ _ _ => D.brel_uniq
  uniq' := fun _ _ _ => D.brel_uniq'
  ex := fun _ hY _ hb => D.brel_ex hSb hcorr hY hb
  ex' := fun _ hY _ hb => D.brel_ex' hSb' hcorr hY hb
  relS := fun _ _ h => D.brel_mem hcorr h
  cell₁ := fun b b' h c hc => by
    obtain ⟨x, hx, h1, h2⟩ := D.brel_end h
    unfold InC
    rw [h1, h2]
    exact D.mem_cellφ hc hx
  cell₂ := fun b b' h c hc => by
    obtain ⟨x, hx, h1, h2⟩ := D.brel_end' h
    unfold InC
    rw [h1, h2]
    exact D.mem_cellφ hc hx
  dom := fun Y hY => by
    rw [meets_of_fine hPΛ hY, meets_of_fine hPΛ' (D.isoN.image_sub hY)]
    exact D.isoN.conn_iff hY
  sub := hsub
  marks := hmk

/-! ### The activities -/

/-- The bijection of the parameters. -/
def eσ {Y : Finset (scaleGrid S n).Idx} {Y' : Finset (scaleGrid S' n).Idx} (hY : coarseSet S hj Y ⊆ P)
    (hY' : coarseSet S' hj' Y' = (coarseSet S hj Y).image (D.φ (n + 1))) :
    (P \ coarseSet S hj Y : Finset _) ≃ (P.image (D.φ (n + 1)) \ coarseSet S' hj' Y' : Finset _) :=
  Equiv.ofBijective (fun C => ⟨D.φ (n + 1) C.1, Finset.mem_sdiff.2 ⟨Finset.mem_image_of_mem _ (Finset.mem_sdiff.1 C.2).1,
    fun h => (Finset.mem_sdiff.1 C.2).2 ((D.isoP.mem_image_iff hY (Finset.mem_sdiff.1 C.2).1).1 (hY' ▸ h))⟩⟩) (by
    constructor
    · intro C E h
      exact Subtype.ext (D.isoP.injOn (Finset.mem_sdiff.1 C.2).1 (Finset.mem_sdiff.1 E.2).1 (congrArg Subtype.val h))
    · rintro ⟨C', hC''⟩
      obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hC''
      obtain ⟨C, hCP, rfl⟩ := Finset.mem_image.1 h1
      exact ⟨⟨C, Finset.mem_sdiff.2 ⟨hCP, fun h => h2 (by rw [hY']; exact Finset.mem_image_of_mem _ h)⟩⟩, rfl⟩)

variable [NormOneClass 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℂ Pr] {ν : Gm → Gm'}

include hSb hSb' hcorr in
/-- **`prop:activity-locality`, the activities**: `𝖧'_{𝔊''}(τ(Z); τ_*q) = 𝖧_{𝔊'}(Z; q)` for `Z = P`, at the quadruples of the
case (b) of `lem:activity-term` for `Z` and `τ(Z)` which correspond on `Z`. -/
theorem actH_map (T : TermCorr hj hj' d d' 𝔊₁ 𝔊₂ (D.φ n) (D.ψ n) (D.φ (n + 1)) (D.ψ (n + 1)) P (P.image (D.φ (n + 1))) D.BRel ν)
    {cA CA Cr : ℝ} (hc : ActConst F N (Module.finrank ℝ (HS hG)) cA CA Cr) (hcond : ActCond F S cA CA κ εV t)
    (h𝓛 : IsOpen 𝓛) {U : Config N (SequenceAverages.N0 (TT))} (hU : ∀ μ x, U μ x ∈ G.carrier)
    {U' : Config N (SequenceAverages.N0 (TT'))} (hU' : ∀ μ x, U' μ x ∈ G.carrier)
    {w : Pr → QuadCoord hG (S := TT)} (hw : AnalyticOnNhd ℂ w 𝓛) (hadm : ∀ l ∈ 𝓛, A.AdmT P CA U (w l))
    {w' : Pr → QuadCoord hG (S := TT')} (hw' : AnalyticOnNhd ℂ w' 𝓛)
    (hadm' : ∀ l ∈ 𝓛, A'.AdmT (P.image (D.φ (n + 1))) CA U' (w' l)) {l : Pr} (hl : l ∈ 𝓛)
    (heq : (pt hG U' (w' l)).EqOn (D.W.τ.transportQuad (gfine S (n + 1) P) (pt hG U (w l))) (D.W.τ.map '' gfine S (n + 1) P))
    (hgood : D.W.τ.σ = 1 ∨ ∀ x ∈ D.W.inn.X, SGoodCOn (S := TT) D.W.inn.X (pt hG U (w l)).U x ((TT).toDomSeq.sc x + 1)) :
    A'.actH d' 𝔊₂ (P.image (D.φ (n + 1))) (pt hG U' (w' l)) l = A.actH d 𝔊₁ P (pt hG U (w l)) l := by
  have hcond' : ActCond F S' cA CA κ εV t := by
    refine ⟨?_, hcond.κ10, ?_, ?_, hcond.εV0, hcond.t0, ?_⟩
    · rw [D.hL]; exact hcond.L49
    · rw [D.hL, D.hmM]; exact hcond.κM
    · rw [D.hL, D.hmM]; exact hcond.exp
    · rw [D.hL, D.hmM]; exact hcond.εA
  have hκ1 := kap_ge hcond.κ10
  have hR : 1 < Real.exp (4 * κ + 1) := (Real.one_lt_exp_iff).2 (by linarith only [hκ1])
  have hg₂ : 0 ≤ gam2 cA ((S.L : ℝ) ^ S.mM) := mul_nonneg hc.1.le (by positivity)
  have hg₂' : 0 ≤ gam2 cA ((S'.L : ℝ) ^ S'.mM) := mul_nonneg hc.1.le (by positivity)
  -- the quadruples are admissible
  have h1CA : ‖(1 : ℂ)‖ ≤ CA * ((S.L : ℝ) ^ S.mM) ^ (4 : ℕ) := by
    rw [norm_one]
    have h4 : 1 ≤ ((S.L : ℝ) ^ S.mM) ^ (4 : ℕ) := one_le_pow₀ (by linarith only [A.side_ge])
    have := mul_le_mul hc.2.2.1 h4 zero_le_one (by linarith only [hc.2.2.1])
    linarith only [this]
  have ha1 := hadm l hl 1 h1CA
  have ha1' := hadm' l hl 1 (by rw [D.hL, D.hmM]; exact h1CA)
  rw [mixW_one] at ha1 ha1'
  unfold ActStep.actH ActStep.actHc FluctData.actSum
  refine T.toSumCorr.sum_pairs fun p hp p' hp' hpp => ?_
  have hsub : coarseSet S hj (d.Z0 𝔊₁ p.1 p.2) ⊆ P := (Finset.mem_filter.1 hp).2.2.2.2.1
  have hsub' : coarseSet S' hj' (d'.Z0 𝔊₂ p'.1 p'.2) ⊆ P.image (D.φ (n + 1)) := (Finset.mem_filter.1 hp').2.2.2.2.1
  have hZ0 : d'.Z0 𝔊₂ p'.1 p'.2 = (d.Z0 𝔊₁ p.1 p.2).image (D.φ n) := by
    rw [hpp.2.1]; exact T.toSumCorr.Z0_map hsub hpp.2.2.1 hpp.2.2.2
  have hcs : coarseSet S' hj' (d'.Z0 𝔊₂ p'.1 p'.2) = (coarseSet S hj (d.Z0 𝔊₁ p.1 p.2)).image (D.φ (n + 1)) := by
    rw [hZ0]; exact T.toSumCorr.coarse_map hsub
  have hPne : P.Nonempty := by
    obtain ⟨c, hc0⟩ := (Finset.mem_filter.1 hp).2.2.2.1
    exact ⟨_, hsub (K_mem_prime (subset_tilde _ (subset_tilde _ hc0)))⟩
  rw [T.toSumCorr.card_map hpp]
  congr 1
  -- the holomorphy of the two functions of the parameters
  have h0 : ∀ {R : Type} [Fintype R], nsq (reV (0 : R → ℂ)) + nsq (imV (0 : R → ℂ)) = 0 := by simp [nsq, reV, imV]
  have han := (actHc_term A d hc hcond hU hSb h𝓛 hw hadm (𝔊' := 𝔊₁) (𝔠 := d.cutF 𝔊₁) (r := fun _ _ _ => 0) (D := p.1) (P := p.2)
    (Finset.mem_filter.1 hp).2.1 (d.cutF_factor hcond.t0 hg₂ 𝔊₁ p.1 p.2) hsub (ϱ := 0) (fun _ _ => h0.le)
    fun _ => analyticOnNhd_const).2
  have han' := (actHc_term A' d' hc hcond' hU' hSb' h𝓛 hw' hadm' (𝔊' := 𝔊₂) (𝔠 := d'.cutF 𝔊₂) (r := fun _ _ _ => 0) (D := p'.1)
    (P := p'.2) (Finset.mem_filter.1 hp').2.1 (d'.cutF_factor hcond.t0 hg₂' 𝔊₂ p'.1 p'.2) hsub' (ϱ := 0) (fun _ _ => h0.le)
    fun _ => analyticOnNhd_const).2
  have hR0 : 0 < Real.exp (4 * κ + 1) := Real.exp_pos _
  refine ParamExp.step_term_transport hR _ _ (D.eσ hsub hcs) (Finset.nodup_toList _)
    (fun i => Finset.mem_toList.2 (Finset.mem_univ i)) (Finset.nodup_toList _) (fun i => Finset.mem_toList.2 (Finset.mem_univ i))
    _ _ (fun s => ?_) (fun s => ?_) (fun v hv => ?_) (fun v hv => ?_) fun v hv => ?_
  · -- only the parameters of `Z ∖ Z'_0` enter
    have e : A.ext0 (d.Z0 𝔊₁ p.1 p.2) P s = A.ext0 (d.Z0 𝔊₁ p.1 p.2) P (extendSig (P \ coarseSet S hj (d.Z0 𝔊₁ p.1 p.2))
        (restrSig (P \ coarseSet S hj (d.Z0 𝔊₁ p.1 p.2)) s)) := by
      funext C
      unfold ActStep.ext0
      split_ifs with h
      · exact ((extendSig_apply _ _ ⟨C, Finset.mem_sdiff.2 h⟩).trans (restrSig_apply _ s _)).symm
      · rfl
    unfold ActStep.fPair
    rw [← e]
  · have e : A'.ext0 (d'.Z0 𝔊₂ p'.1 p'.2) (P.image (D.φ (n + 1))) s = A'.ext0 (d'.Z0 𝔊₂ p'.1 p'.2) (P.image (D.φ (n + 1)))
        (extendSig (P.image (D.φ (n + 1)) \ coarseSet S' hj' (d'.Z0 𝔊₂ p'.1 p'.2))
          (restrSig (P.image (D.φ (n + 1)) \ coarseSet S' hj' (d'.Z0 𝔊₂ p'.1 p'.2)) s)) := by
      funext C
      unfold ActStep.ext0
      split_ifs with h
      · exact ((extendSig_apply _ _ ⟨C, Finset.mem_sdiff.2 h⟩).trans (restrSig_apply _ s _)).symm
      · rfl
    unfold ActStep.fPair
    rw [← e]
  · refine AnalyticAt.comp (f := extendSig _) (g := fun s => A.fPair d 𝔊₁ P (d.cutF 𝔊₁) (fun _ _ _ => 0) (pt hG U (w l)) l p.1 p.2 s)
      ?_ (extendSig_analyticAt _ v)
    exact AnalyticAt.comp (f := fun s : (scaleGrid S (n + 1)).Idx → ℂ => (s, l))
      (g := fun q : ((scaleGrid S (n + 1)).Idx → ℂ) × Pr =>
        A.fPair d 𝔊₁ P (d.cutF 𝔊₁) (fun _ _ _ => 0) (pt hG U (w q.2)) q.2 p.1 p.2 q.1)
      (han (_, l) ⟨fun C _ _ => norm_extendSig_lt _ hR0 hv C, hl⟩) (analyticAt_id.prod analyticAt_const)
  · refine AnalyticAt.comp (f := extendSig _) (g := fun s =>
      A'.fPair d' 𝔊₂ (P.image (D.φ (n + 1))) (d'.cutF 𝔊₂) (fun _ _ _ => 0) (pt hG U' (w' l)) l p'.1 p'.2 s)
      ?_ (extendSig_analyticAt _ v)
    exact AnalyticAt.comp (f := fun s : (scaleGrid S' (n + 1)).Idx → ℂ => (s, l))
      (g := fun q : ((scaleGrid S' (n + 1)).Idx → ℂ) × Pr =>
        A'.fPair d' 𝔊₂ (P.image (D.φ (n + 1))) (d'.cutF 𝔊₂) (fun _ _ _ => 0) (pt hG U' (w' q.2)) q.2 p'.1 p'.2 q.1)
      (han' (_, l) ⟨fun C _ _ => norm_extendSig_lt _ hR0 hv C, hl⟩) (analyticAt_id.prod analyticAt_const)
  · -- the integrals at corresponding parameters
    have hx : ∀ (σ : Finset (scaleGrid S (n + 1)).Idx) (u : σ → ℂ), (∀ i, ‖u i‖ < Real.exp (4 * κ + 1)) → ∀ C,
        ‖A.ext0 (d.Z0 𝔊₁ p.1 p.2) P (extendSig σ u) C‖ ≤ Real.exp (4 * κ + 1) := fun σ u hu C => by
      unfold ActStep.ext0
      split_ifs
      · exact (norm_extendSig_lt _ hR0 hu C).le
      · rw [norm_zero]; exact hR0.le
    have hx' : ∀ (σ : Finset (scaleGrid S' (n + 1)).Idx) (u : σ → ℂ), (∀ i, ‖u i‖ < Real.exp (4 * κ + 1)) → ∀ C,
        ‖A'.ext0 (d'.Z0 𝔊₂ p'.1 p'.2) (P.image (D.φ (n + 1))) (extendSig σ u) C‖ ≤ Real.exp (4 * κ + 1) := fun σ u hu C => by
      unfold ActStep.ext0
      split_ifs
      · exact (norm_extendSig_lt _ hR0 hu C).le
      · rw [norm_zero]; exact hR0.le
    have H : D.Full Sb Sb' (d.Z0 𝔊₁ p.1 p.2) (d'.Z0 𝔊₂ p'.1 p'.2)
        (A.ext0 (d.Z0 𝔊₁ p.1 p.2) P (extendSig (P \ coarseSet S hj (d.Z0 𝔊₁ p.1 p.2)) v))
        (A'.ext0 (d'.Z0 𝔊₂ p'.1 p'.2) (P.image (D.φ (n + 1)))
          (extendSig (P.image (D.φ (n + 1)) \ coarseSet S' hj' (d'.Z0 𝔊₂ p'.1 p'.2)) (v ∘ (D.eσ hsub hcs).symm)))
        (pt hG U (w l)) (pt hG U' (w' l)) (4 * κ + 1) := by
      refine { ne := hPne, hZ := hsub, hZ' := hcs, s0 := fun C h => ite_eq_right fun h' => h h'.1,
               s0' := fun C h => ite_eq_right fun h' => h h'.1, ss := fun C hC => ?_, adm := ha1, adm' := ha1', eqOn := heq, good := hgood,
               hSb := hSb, hSb' := hSb', hcorr := hcorr, hκ := by linarith only [hκ1], hκM := hcond.κM,
               hs := fun C _ => hx _ _ hv C, hs' := fun C _ => hx' _ _ (fun i => hv _) C, hZn := fun x hx => ?_ }
      · unfold ActStep.ext0
        by_cases hC0 : C ∈ coarseSet S hj (d.Z0 𝔊₁ p.1 p.2)
        · rw [ite_eq_right fun h => h.2 (by rw [hcs]; exact Finset.mem_image_of_mem _ hC0), ite_eq_right fun h => h.2 hC0]
        · have h1 : C ∈ P \ coarseSet S hj (d.Z0 𝔊₁ p.1 p.2) := Finset.mem_sdiff.2 ⟨hC, hC0⟩
          have h2 := (D.eσ hsub hcs ⟨C, h1⟩).2
          refine (ite_eq_left (Finset.mem_sdiff.1 h2)).trans (Eq.trans ?_ (ite_eq_left ⟨hC, hC0⟩).symm)
          refine (extendSig_apply _ _ (D.eσ hsub hcs ⟨C, h1⟩)).trans (Eq.trans ?_ (extendSig_apply _ v ⟨C, h1⟩).symm)
          show v ((D.eσ hsub hcs).symm (D.eσ hsub hcs ⟨C, h1⟩)) = _
          rw [Equiv.symm_apply_apply]
      · have h0 : d.Z0 𝔊₁ p.1 p.2 ⊆ fineSet hj P := subset_fineSet hj hsub
        rw [hZ0]
        show S'.ef (D.τ.map x) ∈ gset S' n _ ↔ S.ef x ∈ gset S n _
        unfold gset
        rw [mem_iUnion₂, mem_iUnion₂]
        constructor
        · rintro ⟨c', hc', h1⟩
          obtain ⟨c, hc1, rfl⟩ := Finset.mem_image.1 hc'
          exact ⟨c, hc1, (D.mem_cellφ (h0 hc1) hx).1 h1⟩
        · rintro ⟨c, hc1, h1⟩
          exact ⟨_, Finset.mem_image_of_mem _ hc1, (D.mem_cellφ (h0 hc1) hx).2 h1⟩
    refine H.fI_map (fun _ => rfl) fun x => T.actTerm_map hcond.t0 hp hpp hl (A.fld_lie x) (A'.fld_lie _) ?_
    rintro b b' ⟨c, hc1, hb, hb'⟩
    exact H.fld_map x hc1 hb hb'

end Sum

end ActGrid

end WalkFamilies
end CoreLean
