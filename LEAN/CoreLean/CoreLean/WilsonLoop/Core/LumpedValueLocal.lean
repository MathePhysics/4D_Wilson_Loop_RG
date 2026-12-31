module

public import CoreLean.WilsonLoop.Core.LumpedValue
public import CoreLean.WilsonLoop.Core.WilsonPartLocality
public import CoreLean.WilsonLoop.Core.StepWordExpansion
public import CoreLean.WilsonLoop.Core.ChainEntries
public import CoreLean.WilsonLoop.Core.LabelConfigRealPair

/-!
# Locality of the lumped term at a frame of the body

Core (`BALABAN_CORE.tex`), `def:left-behind`, `lem:wilson-part` and
`prop:r-local-terms`(ii). The three layers of the reading set suffice
even for an uncollected term of width three at the last scale, since
the second entry is only read at interior bonds.
-/

@[expose] public section

open Finset
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Label Cubes CubeGrid

variable {C : CubeSystem} {n N : ℕ} {G : GaugeGroup N}

namespace TermAction

variable {Q : Type*} (T : TermAction N C Q) (D : DensityCouplings N C) (ℓ : Label C n)
  (a : ℂ) (hG : G.LieInput) {Y : Finset (Site C.size)} {U V : Config N C.size}

/-- The regular terms, cells and coupling in `Y` read the configuration
on the enlargement of `Y` by one layer of `π_n`. -/
theorem regularPartIn_congr (h : EqOnBondsIn ((C.pi n ℓ.ord_le).enlargeSites 1 Y) U V) :
    T.regularPartIn D ℓ a hG Y U = T.regularPartIn D ℓ a hG Y V := by
  have he {S : Finset (Site C.size)} (hs : S ⊆ Y) :
      PairOn.ofCurrent a hG S U = PairOn.ofCurrent a hG S V := by
    refine PairOn.ofCurrent_congr a hG (h.mono ((siteNbhd_mono hs ?_).trans
      ((C.pi n ℓ.ord_le).siteNbhd_subset_enlargeSites 1 Y)))
    rw [mul_one]
    exact (C.pi n ℓ.ord_le).side_pos
  rw [regularPartIn,regularPartIn,add_assoc _ (farPartIn _ _ _ _ _ U),add_assoc _ (farPartIn _ _ _ _ _ V),
    farPartIn_add_lastPartIn,farPartIn_add_lastPartIn]
  refine congrArg₂ (· - ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) ?_
  · refine sum_congr rfl fun j _ ↦ sum_congr rfl fun b hb ↦ ?_
    exact T.cellTerm_congr D ℓ a hG _ (he
      (lowerCellCube_subset_unionSites_cellDomain.trans (mem_cellsIn.1 hb).2))
  · refine sum_congr rfl fun j _ ↦ sum_congr rfl fun z _ ↦ sum_congr rfl fun X hX ↦ ?_
    rw [he ((CubeSystem.unionSites_subset_scaleSet j.2 ℓ.ord_le X).trans (mem_filter.1 hX).2)]
  · refine sum_congr rfl fun j _ ↦ sum_congr rfl fun z _ ↦ sum_congr rfl fun X hX ↦ ?_
    rw [he (unionSites_subset_of_mem_domainsIn (mem_filter.1 hX).2)]
  · refine sum_congr rfl fun j _ ↦ sum_congr rfl fun z hz ↦ congrArg _
      (weightedAction_congr_of_bondsIn (h.mono ((C.pi n ℓ.ord_le).subset_enlargeSites 1 Y)) ?_)
    intro x hx μ ν hμν y hy
    refine unionSites_subset_of_mem_domainsIn (mem_filter.1 hz).2
      (siteBox_subset_unionSites_ballCubes (mem_siteBox.2 ?_))
    have h₁ := dinf_lt_of_hat_ne_zero (right_ne_zero_of_mul hx)
    have h₂ := dinf_le_one_of_mem_plaqCorners hμν.ne hy (mem_plaqCorners_self x μ ν)
    rw [Scales.cells_side] at h₁
    exact (dinf_triangle y x _).trans (by omega)

/-- The width of the `𝐑`-terms is paid only once. Their interior
locality removes the extra layer which the current would otherwise need. -/
theorem rPartIn_congr [NeZero N] {Sp : DensitySpaces N C} [CompactSpace G.carrier] {c : DensityConstants C G}
    (hR : ∀ j : Fin n, let R := T.R (j + 1) (ℓ.succ_le_k j)
      R.IsBounded G (fun X ↦ Sp.pairs (j + 1) (R.sites X) (c.fR * c.α₀ (j + 1))
        (c.fR * c.α₁ (j + 1))) (C.r (j + 1) (ℓ.succ_le_k j)) (c.ϱ (j + 1)) c.κ)
    (h : EqOnBondsIn ((C.pi n ℓ.ord_le).enlargeSites 3 Y) U V) :
    T.rPartIn ℓ a hG Y U = T.rPartIn ℓ a hG Y V := by
  refine sum_congr rfl fun j _ ↦ sum_congr rfl fun X hX ↦ congrArg (· - _)
    ((hR j).interior_local X (mem_domainsIn.1 (mem_filter.1 hX).2).1 _ _ ?_).2
  have hw : (T.R (j + 1) (ℓ.succ_le_k j)).width ≤ 3 := by
    rcases (hR j).width_eq with hw|hw <;> rw [hw]; decide
  have hsub := unionSites_subset_of_mem_domainsIn (mem_filter.1 hX).2
  have hloc := ((C.pi (j + 1) (ℓ.succ_le_k j)).enlargeSites_mono 3 hsub).trans
    (enlargeSites_subset_of_dvd (C.pi_side_dvd_pi_of_le j.2 ℓ.ord_le) (by decide) _)
  rw [enlargeSites_unionSites] at hloc
  exact (h.mono ((unionSites_mono (enlargeIter_mono_left hw X)).trans hloc)).eqOnInterior_ofCurrent a hG

end TermAction

namespace CoreTerm

variable [NeZero N] [CompactSpace G.carrier] (t : CoreTerm C G n) (D : DensityCouplings N C)
  (c : DensityConstants C G)
variable {P' : Type*} (T' : TermAction N C P') (ℓ' : Label C n) (g : ℕ → ℝ)
  (op : ℕ → ROperationParams) (γr : ℝ) {𝒳 : Finset (Finset (C.pi n t.label.ord_le).Idx)}
  (h𝒳 : t.label.AreSmallOld (op n).toOperationParams 𝒳) (hL : 28 ≤ C.L)
  (R : Finset (C.pi n t.label.ord_le).Idx → SignedPerm (Fin 4)) (s : ℝ)
  {X : Finset (C.pi n t.label.ord_le).Idx} (hX : X ∈ 𝒳)
  (𝒵 : t.label.BodyCentre (op n).toOperationParams G (c.stageNumbers g).cubeTest.hG)
  (I : (bondsIn ((C.pi n t.label.ord_le).unionSites X) →
    (Matrix (Fin N) (Fin N) ℂ)ˣ) → ℂ)

variable {κ : ℝ} (E : ChainFamilies h𝒳 hL (c.stageNumbers g).toBoundaryParams κ)

/-- The lumped term at the pair of a frame, with the fields of the
chain of the body computed at that pair. The reading `b` supplies the
representative, rotation and boundary fields at the third configuration. -/
def lumpedAtFrame (A : PairFrame N C.size)
    (f : Finset (C.pi n t.label.ord_le).Idx → ComponentFields C n (op n).toOperationParams G)
    (u : t.label.ChainParameters) (𝔣 : ChainFrames N C.size) (b : TermPieceReading N C)
    (F : ScaleForms N C.size) (p : t.Pending) : ℂ :=
  let 𝔫 := c.stageNumbers g
  let H₁ := h𝒳.bodyThirdField hL 𝔫 R s X 𝒵 E A f u 𝔣
  let H₂ := h𝒳.bodySecondField hL 𝔫 R s X 𝒵 E A f u 𝔣
  let H₃ := h𝒳.bodyFirstField hL 𝔫 R s X 𝒵 E A u
  let c₁ := h𝒳.bodyConfig hL 𝔫 R s X 𝒵 A.pairConfig f H₁ H₂ H₃
  let W := h𝒳.lastStageDataAt hL (c.stageNumbers g) R s hX 𝒵 f A.pairConfig
  t.complexLumpedValue D c T' ℓ' g op γr h𝒳 hL R s hX 𝒵 I A.pairConfig c₁ b f H₁ H₂ H₃ F p W

variable {t c g op h𝒳 hL R s hX 𝒵 E}
  {f f' : Finset (C.pi n t.label.ord_le).Idx → ComponentFields C n (op n).toOperationParams G}

/-- Locality of the data of the last stage, including the reference field of the box. -/
theorem bodyStageData_congr {U V : Config N C.size}
    (hU : EqOnBondsIn ((C.pi n t.label.ord_le).unionSites X) U V)
    (hf : (h𝒳 X hX).FieldsAgree hL (f X) (f' X)) :
    h𝒳.lastStageDataAt hL (c.stageNumbers g) R s hX 𝒵 f U = h𝒳.lastStageDataAt hL (c.stageNumbers g) R s hX 𝒵 f' V := by
  have hout := complexAverages_eq_of_mem_outerBonds t.label (op n) hU
  exact (h𝒳 X hX).lastStageData_congr hL (c.stageNumbers g) hout (fun i hi b hb ↦
    CubeTestParams.boxPairReference_apply_congr (isUnion_cells_unionSites t.label X) hout
      ((h𝒳 X hX).le_and_mem_bondsWithin_of_mem hL (R := R X) (.inr hb)).2) hf.box
    fun i hi b hb hbW ↦ congrArg Subtype.val (hf.old i hi b hb hbW)

/-- Locality of (K0)–(K7) with the frames of `lem:wilson-part`. The
new action retains the old `𝐑`-families by `StepFrame.IsNewAction.R_eq`. -/
theorem lumpedAtFrame_congr {Sp : DensitySpaces N C} (ht : t.IsDensityTerm c D Sp)
    (hR : ∀ j hj, T'.R j hj = t.action.R j hj)
    {A A' : PairFrame N C.size} {u : t.label.ChainParameters} {𝔣 𝔣' : ChainFrames N C.size}
    (h : AreSmallOld.AgreeOnBody h𝒳 hL A A' f f' 𝔣 𝔣' hX)
    (h₁ : h𝒳.IsBodyDefined hL (c.stageNumbers g) R s X 𝒵 E A f u 𝔣 16)
    (h₂ : h𝒳.IsBodyDefined hL (c.stageNumbers g) R s X 𝒵 E A' f' u 𝔣' 1)
    (h₃ : h𝒳.AreBodyFrames hL (c.stageNumbers g) R s X 𝒵 E A f u 𝔣)
    (h₄ : h𝒳.AreBodyFrames hL (c.stageNumbers g) R s X 𝒵 E A' f' u 𝔣')
    (b : TermPieceReading N C) (F : ScaleForms N C.size) (p : t.Pending) :
    t.lumpedAtFrame D c T' ℓ' g op γr h𝒳 hL R s hX 𝒵 I E A f u 𝔣 b F p =
      t.lumpedAtFrame D c T' ℓ' g op γr h𝒳 hL R s hX 𝒵 I E A' f' u 𝔣' b F p := by
  have hu := h.pair.eqOnBondsIn
  have hv := hu.mono (unionSites_subset_bodyDomain (ℓ := t.label) (X := X))
  have hreg := T'.regularPartIn_congr D ℓ' (C.spacing 0) c.hG
    (Y := t.label.bodyDomain X 0) (U := A.pairConfig) (V := A'.pairConfig)
    (by rw [enlargeSites_bodyDomain]; exact hu.mono (bodyDomain_mono (by decide)))
  have hr := T'.rPartIn_congr ℓ' (C.spacing 0) c.hG (Sp := Sp) (c := c)
    (Y := t.label.bodyDomain X 0) (U := A.pairConfig) (V := A'.pairConfig)
    (fun j ↦ by dsimp only; rw [hR]; exact ht.rTerm j)
    (by rw [enlargeSites_bodyDomain]; exact hu)
  have he : (fun b : bondsIn ((C.pi n t.label.ord_le).unionSites X) ↦ A.pairConfig b.1.1 b.1.2) =
      (fun b ↦ A'.pairConfig b.1.1 b.1.2) := funext fun b ↦ hv b.val b.property
  have hu₂ := hu.mono (bodyDomain_mono (by decide : 2 ≤ 3))
  dsimp only [lumpedAtFrame, complexLumpedValue, AreSmallOld.bodyOuterAction]
  rw [AreSmallOld.bodyThirdField_congr h h₁ h₂ h₃ h₄, AreSmallOld.bodySecondField_congr h h₁ h₂ h₃ h₄,
    AreSmallOld.bodyFirstField_congr h h₁ h₂, hreg, hr, he,
    bodyStageData_congr hv h.fields, h𝒳.fullConfig_congr hu₂,
    h𝒳.bodyConfig_congr hX hu₂ h.fields (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl),
    h𝒳.wilsonPart_congr hX hu₂ h.fields (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)]

end CoreTerm

end CoreLean.WilsonLoop

end
