module

public import CoreLean.WilsonLoop.Core.CellCentreDistance
public import CoreLean.WilsonLoop.Core.CubeLayers
public import CoreLean.WilsonLoop.Core.InnerCutoff
public import CoreLean.WilsonLoop.Core.StepLink

@[expose] public section

/-!
# The mean of the inner fluctuation

Core `lem:inner-mean`, `eq:inner-mean`: the mean `a = C^{(n)}(Λ)ΓA^out` at a bond of `𝖻^*(Λ)`, for an outer field which is at most `t₁` at the bonds of
`𝖻^∂(Λ)` and at most `t₂` everywhere.

* `ActStep.dist_key_le_dF`: the distance of two points of the lattice of the scale `n` in units of `a_n` is at most the weighted distance of the old sequence.
* `ActStep.norm_unitInnerMean_le`: the bound of the mean with the distance `D` of the outer bonds where the field is not below `t₁`.
* `CubeSystem.le_dist_of_not_mem_bondsAtBoundary`: an outer bond which is not in `𝖻^∂(Λ)` has the distance `LMR_{n+1}a_n` from the bonds of `𝖻^*(Λ)`.
* `CubeSystem.norm_innerMean_le`: `eq:inner-mean`.
-/

open Set
open scoped Classical Matrix Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages
  RetainedGauge RetainedUnit SequenceOperators CompressedInverse ConcretePairing RetainedSmallField GaugeGroup Contracted Contracted.Grid
open CoreLean.WilsonLoop (StepForms unitRealForm unitInnerMean lieForm)

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

set_option hygiene false in
local notation "TT" => walkSeq S n mw hmw hC

variable {G : GaugeGroup N} {hG : G.LieInput} {rM : ℝ} {F : ActNums} {S : SeqDom} {n : ℕ} {hj : n + 1 ≤ S.k}
  {mw : ℕ} {hmw : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw} {γ CD : ℝ}

namespace ActStep

omit [NeZero N] in
/-- The distance of two points of the lattice of the scale `n`, in units of `a_n`, is at most the weighted distance of the old sequence. -/
theorem dist_key_le_dF {b b' : Bd S n} {c c' : LBond (TT)} (hb : key S n b = c.1) (hb' : key S n b' = c'.1) :
    dist (levelPoint S n b.2) (levelPoint S n b'.2) / sp S.L S.k n ≤ (TT).dF (cm c) (cm c') := by
  have h1 := SeqDom.dF_ge_dinf (S := TT) (m := n) (by rw [walkSeq_Ω, oldSeq_Ω_gt S (Nat.lt_succ_self n)]; rfl) (cm c) (cm c')
  have h2 := dist_ef_le_dinf (S := TT) (cm c) (cm c')
  have e : ∀ {b : Bd S n} {c : LBond (TT)}, key S n b = c.1 → (TT).ef (cm c) = levelPoint S n b.2 := fun {b c} h =>
    (BlockFormDirichlet.LayerBump.ef_initialFine _ c).trans (congrArg (fun p => p.2.1) h).symm
  rw [e hb, e hb'] at h2
  have hη : 0 < eta S.L S.k := eta_pos S.Lpos
  have hs : sp S.L S.k n = (S.L : ℝ) ^ n * eta S.L S.k := rfl
  refine le_trans (le_of_eq ?_) h1
  have h3 : dist (levelPoint S n b.2) (levelPoint S n b'.2) = (Blocks.dinf (cm c) (cm c') : ℝ) * eta S.L S.k := h2
  rw [h3, hs, mul_div_mul_right _ _ hη.ne']
  rfl

variable {L m : ℕ} [NeZero (L * m)] (e : nn (hS S) S.mT S.k n = L * m)

/-- **`eq:inner-mean` in the walk setting**: if the outer field is at most `t₁` at the bonds within `D` units of the scale `n` from an inner bond, and at
most `t₂` everywhere, the mean is at most `C_W(t₁ + e^{-δ_ΓD/8}t₂)`. -/
theorem norm_unitInnerMean_le {ΩD : Set (Tor (ellT S.L S.mT))} [Fact (S.IsWide ΩD)] (A : ActStep hG rM F hj hmw hC ΩD γ CD) {T T' : Finset (Fin 4 × Site (L * m))} {d : StepForms hG (L * m)}
    {Φ : Quad (TT) N} {σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n} (hL : IsFormLink hG e ΩD d Φ.U Φ.J σ) (hTT : T' ⊆ T)
    (hT : bondsOf (S := S) e T = bStarO S n) (h : A.Bg (bondsOf e T') Φ σ) (h' : A.Bg (bStarO S n) Φ σ) (hγr : 0 ≤ F.γr) {B : T → LieSpace hG}
    (hB : ∀ b : T, b.1 ∈ T' → B b = 0) {t₁ t₂ D : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂)
    (h1 : ∀ b ∈ bondsOf (S := S) e T', ∀ b' : Bd S n, ∀ hb' : b' ∈ bondsOf (S := S) e T, b' ∉ bondsOf (S := S) e T' →
      dist (levelPoint S n b.2) (levelPoint S n b'.2) < D * sp S.L S.k n → ‖(LieSpace.val (B ⟨_, hb'⟩) : Matrix (Fin N) (Fin N) ℂ)‖ ≤ t₁)
    (h2 : ∀ b, ‖(LieSpace.val (B b) : Matrix (Fin N) (Fin N) ℂ)‖ ≤ t₂) (b : T') :
    ‖(LieSpace.val (unitInnerMean hG d hTT B b) : Matrix (Fin N) (Fin N) ℂ)‖ ≤ F.meanBd (TT) CD * (t₁ + Real.exp (-(F.δI / 8 * D)) * t₂) := by
  have hSb : bondsOf (S := S) e T' ⊆ bStarO S n := fun b hb => hT ▸ (hTT hb : b ∈ bondsOf (S := S) e T)
  have hs : 0 < sp S.L S.k n := SeqDom.sp_pos S.Lpos n
  have hb : ((b.1.1, b.1.2.cast e.symm) : Bd S n) ∈ bondsOf (S := S) e T' := by
    show (b.1.1, (b.1.2.cast e.symm).cast e) ∈ T'
    rw [Site.cast_cast]; exact b.2
  obtain ⟨c, hk⟩ : ∃ c : LBond (TT), key S n (b.1.1, b.1.2.cast e.symm) = c.1 :=
    ⟨⟨_, isLayerBond_bO (Nat.lt_of_succ_le hj) (hSb hb).1⟩, rfl⟩
  have hval : ∀ {b' : Bd S n} {c' : LBond (TT)} (_ : key S n b' = c'.1) (hb' : b' ∈ bondsOf (S := S) e T),
      A.dataOf e T B c' = LieSpace.val (B ⟨_, hb'⟩) := fun hk' hb' => (A.lif_of_key _ hk').trans (formOf_of_mem e B hb')
  have key := IsInnerMean.norm_le (c := c) (D := D) (t₁ := t₁) (t₂ := t₂) A hγr hSb ht₁ ht₂ (fun c' hc' hd => by
      obtain ⟨b', hb', hk'⟩ := hc'
      have hb'T : b' ∈ bondsOf (S := S) e T := hT ▸ hb'.1
      rw [hval hk' hb'T]
      exact h1 _ hb b' hb'T hb'.2 ((div_lt_iff₀ hs).1 ((dist_key_le_dF hk hk').trans_lt hd)))
    (fun c' hc' => by
      obtain ⟨b', hb', hk'⟩ := hc'
      rw [hval hk' (hT ▸ hb'.1)]
      exact h2 _) h h' (fun c => GaugeGroup.lie_subset_lieC (((mem_realOn hG).1 (A.dataOf_mem e B)).2 c)) (A.isInnerMean_dataOf e hL hTT hT h h' hB)
  have e1 : A.dataOf e T' (unitInnerMean hG d hTT B) c = LieSpace.val (unitInnerMean hG d hTT B b) := by
    refine (A.lif_of_key _ hk).trans ((formOf_of_mem e _ hb).trans (congrArg (fun b => LieSpace.val (unitInnerMean hG d hTT B b)) (Subtype.ext ?_)))
    show (b.1.1, (b.1.2.cast e.symm).cast e) = b.1
    rw [Site.cast_cast]; rfl
  rwa [e1] at key

end ActStep

end WalkFamilies

namespace WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal MultiscaleAverages RetainedGauge RetainedUnit SequenceOperators
  CompressedInverse ConcretePairing GaugeGroup WalkFamilies Cubes CubeGrid

namespace CubeSystem

variable {C : CubeSystem} {n : ℕ} {hk : n < C.k} {Ω Λ : Finset (C.r (n + 1) hk).Idx}

/-- **An outer bond which is not in `𝖻^∂(Λ)` is far from the bonds of `𝖻^*(Λ)`** (`lem:inner-mean`): the first ends have the distance of a side of a cube
of `𝗋_{n+1}`. -/
theorem side_lt_dinf_of_notMem_bondsAtBoundary {b b' : Fin 4 × Site (C.cellNum n)} (hb : b ∈ C.bondsWithin n hk.le ((C.r (n + 1) hk).unionSites Λ))
    (hΩ : b' ∈ C.stepStarBonds n hk ((C.r (n + 1) hk).unionSites Ω)) (hΛ : b' ∉ C.bondsWithin n hk.le ((C.r (n + 1) hk).unionSites Λ))
    (hbdry : b' ∉ C.bondsAtBoundary hk Ω Λ) :
    (C.r (n + 1) hk).side ≤ Blocks.dinf ((C.cells n hk.le).centre b.2) ((C.cells n hk.le).centre b'.2) := by
  have h1 : b' ∉ C.bondsMeeting n hk.le ((C.r (n + 1) hk).unionSites (enlarge Λ)) := fun h => hbdry (mem_bondsAtBoundary.2 ⟨hΩ, h, hΛ⟩)
  have h2 := distGE_unionSites_enlargeIter (C.r (n + 1) hk) Λ 0 1 _ (Scales.mem_bondsWithin.1 hb).1 _
    (Finset.mem_compl.2 fun h => h1 (Scales.mem_bondsMeeting.2 (Or.inl h)))
  rw [one_mul] at h2
  exact h2.trans (Nat.sub_le _ _)

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {rM : ℝ} {F : ActNums} {e₀ : ℕ} {he : e₀ ≤ C.mT} {R : ℕ}
  (D : DomainSeq C.toScales e₀ he R) [NeZero R] {hj : n + 1 ≤ D.toSeqDom.k} {mw : ℕ} {hmw : mw ≤ (oldSeq D.toSeqDom n).mM}
  {hC : RetainedBaseCells (oldSeq D.toSeqDom n) mw} {γ CD : ℝ}

/-- **`eq:inner-mean`** (Core, `lem:inner-mean`): if the outer field is at most `t₁` at the bonds of `𝖻^∂(Λ)` and at most `t₂` everywhere, the mean
`a = C^{(n)}(Λ)ΓA^out` is at most `C_W(t₁ + e^{-δ_ΓLMR_{n+1}/8}t₂)` at every bond of `𝖻^*(Λ)`. -/
theorem norm_innerMean_le {ΩD : Set (Tor (ellT D.toSeqDom.L D.toSeqDom.mT))} [Fact (D.toSeqDom.IsWide ΩD)] (A : ActStep hG rM F hj hmw hC ΩD γ CD) {d : StepForms hG (C.L * C.cellNum (n + 1))}
    {Φ : Quad (walkSeq D.toSeqDom n mw hmw hC) N} {σ : CoordSetting G (r0 (hS D.toSeqDom) rM) (hS D.toSeqDom) D.toSeqDom.mT D.toSeqDom.k n}
    (hL : IsFormLink hG (D.nn_toSeqDom_eq_L_mul_cellNum hk) ΩD d Φ.U Φ.J σ) (hDΩ : D.Ω (n + 1) = (C.r (n + 1) hk).unionSites Ω)
    (h : A.Bg (bondsOf (D.nn_toSeqDom_eq_L_mul_cellNum hk)
      (C.unitStarBondsIn n hk ((C.r (n + 1) hk).unionSites Ω) ((C.r (n + 1) hk).unionSites Λ))) Φ σ)
    (h' : A.Bg (bStarO D.toSeqDom n) Φ σ) (hγr : 0 ≤ F.γr)
    (Aout : C.unitStarBondsOut n hk ((C.r (n + 1) hk).unionSites Ω) ((C.r (n + 1) hk).unionSites Λ) → LieSpace hG) {t₁ t₂ : ℝ}
    (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) (h1 : ∀ b ∈ C.bondsAtBoundary hk Ω Λ, ∀ hb : C.unitBond n hk b ∈ C.unitStarBondsOut n hk _ _,
      ‖LieSpace.val (Aout ⟨_, hb⟩)‖ ≤ t₁) (h2 : ∀ b, ‖LieSpace.val (Aout b)‖ ≤ t₂)
    (b : C.unitStarBondsIn n hk ((C.r (n + 1) hk).unionSites Ω) ((C.r (n + 1) hk).unionSites Λ)) :
    ‖LieSpace.val (unitInnerMean hG d (C.unitStarBondsIn_subset n hk _ _) (extendFluct hG (C.unitStarBondsOut_subset n hk _ _) Aout) b)‖ ≤
      F.meanBd (walkSeq D.toSeqDom n mw hmw hC) CD * (t₁ + Real.exp (-(F.δI / 8 * (C.L * C.M * C.R (n + 1) : ℕ))) * t₂) := by
  have hn : n ≤ C.k := hk.le
  have hdisj := C.disjoint_unitStarBondsIn_unitStarBondsOut n hk ((C.r (n + 1) hk).unionSites Ω) ((C.r (n + 1) hk).unionSites Λ)
  refine A.norm_unitInnerMean_le _ hL _ (hDΩ ▸ D.bondsOf_unitStarBonds hk) h h' hγr
    (fun b hb => extendFluct_apply_of_notMem _ _ (Finset.disjoint_left.1 hdisj hb)) ht₁ ht₂ ?_ (fun b => ?_) b
  · rintro ⟨μ, y⟩ hb ⟨μ', y'⟩ hbT hbT' hd
    obtain ⟨y, rfl⟩ := Site.cast_surjective (D.cellNum_eq_nn hn) y
    obtain ⟨y', rfl⟩ := Site.cast_surjective (D.cellNum_eq_nn hn) y'
    have e1 : ∀ (μ : Fin 4) (y : Site (C.cellNum n)), ((μ, (y.cast (D.cellNum_eq_nn hn)).cast (D.nn_toSeqDom_eq_L_mul_cellNum hk)) :
        Fin 4 × Site (C.L * C.cellNum (n + 1))) = C.unitBond n hk (μ, y) := fun μ y => by rw [Scales.unitBond_apply, Site.cast_cast]
    have hb1 : C.unitBond n hk (μ, y) ∈ C.unitStarBondsIn n hk ((C.r (n + 1) hk).unionSites Ω) ((C.r (n + 1) hk).unionSites Λ) := e1 μ y ▸ hb
    have hb2 : C.unitBond n hk (μ', y') ∈ C.unitStarBonds n hk ((C.r (n + 1) hk).unionSites Ω) := e1 μ' y' ▸ hbT
    have hb3 : C.unitBond n hk (μ', y') ∉ C.unitStarBondsIn n hk ((C.r (n + 1) hk).unionSites Ω) ((C.r (n + 1) hk).unionSites Λ) := e1 μ' y' ▸ hbT'
    have hΩ := Scales.mem_unitStarBonds.1 hb2
    have hΛ : (μ', y') ∉ C.bondsWithin n hk.le ((C.r (n + 1) hk).unionSites Λ) := fun h => hb3 (Scales.mem_unitStarBondsIn.2 ⟨hΩ, h⟩)
    have hout : C.unitBond n hk (μ', y') ∈ C.unitStarBondsOut n hk ((C.r (n + 1) hk).unionSites Ω) ((C.r (n + 1) hk).unionSites Λ) :=
      Scales.mem_unitStarBondsOut.2 ⟨hΩ, hΛ⟩
    have hbd : (μ', y') ∈ C.bondsAtBoundary hk Ω Λ := by
      by_contra hbdry
      have h3 := side_lt_dinf_of_notMem_bondsAtBoundary (Scales.mem_unitStarBondsIn.1 hb1).2 hΩ hΛ hbdry
      have h4 : dist (levelPoint D.toSeqDom n (y.cast (D.cellNum_eq_nn hn))) (levelPoint D.toSeqDom n (y'.cast (D.cellNum_eq_nn hn))) =
          (Blocks.dinf ((C.cells n hn).centre y) ((C.cells n hn).centre y') : ℝ) * C.spacing 0 :=
        (congrArg₂ dist (D.levelPoint_cast hn y) (D.levelPoint_cast hn y')).trans (C.dist_emb _ _)
      have h5 : ((C.L * C.M * C.R (n + 1) : ℕ) : ℝ) * sp D.toSeqDom.L D.toSeqDom.k n = ((C.r (n + 1) hk).side : ℝ) * C.spacing 0 := by
        have e3 : sp D.toSeqDom.L D.toSeqDom.k n = (C.L : ℝ) ^ n * C.spacing 0 := by rw [← C.eta_eq_spacing_zero]; rfl
        rw [CubeSystem.r_side, e3]
        push_cast
        ring
      have h6 : (0 : ℝ) < C.spacing 0 := C.spacing_pos 0
      rw [show dist (levelPoint D.toSeqDom n ((μ, y.cast (D.cellNum_eq_nn hn)) : Bd D.toSeqDom n).2)
        (levelPoint D.toSeqDom n ((μ', y'.cast (D.cellNum_eq_nn hn)) : Bd D.toSeqDom n).2) = _ from h4, h5] at hd
      exact absurd ((mul_lt_mul_iff_left₀ h6).1 hd) (not_lt.2 (by exact_mod_cast h3))
    have e2 : (⟨_, hbT⟩ : C.unitStarBonds n hk ((C.r (n + 1) hk).unionSites Ω)) = ⟨C.unitBond n hk (μ', y'), hb2⟩ := Subtype.ext (e1 μ' y')
    rw [e2, extendFluct_apply_of_mem _ _ (b := ⟨C.unitBond n hk (μ', y'), hb2⟩) hout]
    exact h1 _ hbd hout
  · by_cases hb : b.1 ∈ C.unitStarBondsOut n hk ((C.r (n + 1) hk).unionSites Ω) ((C.r (n + 1) hk).unionSites Λ)
    · rw [extendFluct_apply_of_mem _ _ hb]; exact h2 _
    · rw [extendFluct_apply_of_notMem _ _ hb, map_zero, norm_zero]; exact ht₂

end CubeSystem

end WilsonLoop

end CoreLean

end
