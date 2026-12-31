module

public import CoreLean.WilsonLoop.Core.BodyConfigMove
public import CoreLean.WilsonLoop.Core.BodyConfigRows
public import CoreLean.WilsonLoop.Core.ThirdInsideMove
public import CoreLean.WilsonLoop.Core.ThirdLinkSupport

/-!
# The third configuration inside a treated component

Core (`BALABAN_CORE.tex`), `prop:third-inside`, the first identity of `eq:third-inside` with the first
line of `eq:third-inside-bounds`: in a component `X ⊆ Y₁` the third configuration `c₁` of a chain is a
move `(e^{ia₀H}c₁^r)^w` of the minimal configuration `c₁^r` for its regular data.  Near the old region
`W_h` a bond of the sequence of the label localised to `Y₁` is a bond of the sequence of the label, and
with an end in `W_h^{∼1}` both data are the field `F` of the term.  So the rows of the data vanish
there, and `HasSupportMovedMinimiser.exists_move_thirdInside` applies on the whole domain `Y₁`.

## Main statements

* `Label.IsSmallOld.mem_layerBonds_of_labelSeqOn`: the bonds of the layers near `W_h`.
* `Label.AreSmallOld.centredRows_thirdLink_eq_zero`: the rows vanish near `W_h`.
* `Label.AreSmallOld.exists_move_thirdConfig`: the first identity and its bound.

## References

* Core `prop:third-inside`, `eq:third-inside`, `eq:third-inside-bounds`, `def:chain-pair`(i), (v).
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedVariational SequenceIndex

namespace Label

variable {N : ℕ} {G : GaugeGroup N} {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
  {𝔟 : BoundaryParams C G} {Y₁ : Finset (Site C.size)}

/-- **A bond of the localised sequence with an end in `W_h^{∼3}` is one of the label** (Core, the proof
of `prop:third-inside`: "it is far from the boundary of `Y₁`"), for a component `X ⊆ Y₁`. -/
theorem IsSmallOld.mem_layerBonds_of_labelSeqOn {X : Finset (C.pi n ℓ.ord_le).Idx}
    (hX : ℓ.IsSmallOld P X) (hL : 28 ≤ C.L) (hXY : (C.pi n ℓ.ord_le).unionSites X ⊆ Y₁) {i : ℕ}
    {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)}
    (hb : b ∈ (ℓ.labelSeqOn 𝔟 Y₁).layerBonds i hi)
    (hbW : b ∈ C.bondsMeeting i hi (ℓ.oldNbhd X (P.oldOrder n) 3)) :
    b ∈ ℓ.toDomainSeq.layerBonds i hi :=
  by_contra fun hbℓ ↦ (Scales.mem_bondsMeeting.1 hbW).elim
    (hX.notMem_oldNbhd_three_of_mem_bondCells hL hXY hb hbℓ (C.centre_mem_bondCells_left hi b))
    (hX.notMem_oldNbhd_three_of_mem_bondCells hL hXY hb hbℓ (C.centre_mem_bondCells_right hi b))

namespace AreSmallOld

variable {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} (h𝒳 : ℓ.AreSmallOld P 𝒳)
  [CompactSpace G.carrier] {Z : ℓ.ChainCentre G} {A : ℓ.ChainArguments N}

include h𝒳

/-- **The regular data of the third link near `W_h`** (Core, `def:chain-pair`(i), (v)): on a bond of
the layers with an end in `W_h^{∼1}`, for a component `X ⊆ Y₁` of `𝒳`, they are the field `F` of the
term. -/
theorem thirdLink_data_apply_of_mem_bondsMeeting (hL : 28 ≤ C.L)
    {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ 𝒳) (hXY : (C.pi n ℓ.ord_le).unionSites X ⊆ Y₁)
    {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)}
    (hb : b ∈ (ℓ.labelSeqOn 𝔟 Y₁).layerBonds i hi)
    (hbW : b ∈ C.bondsMeeting i hi (ℓ.oldNbhd X (P.oldOrder n) 1)) :
    (ℓ.thirdLink P 𝒳 𝔟 Y₁ Z).data i b.1 b.2 = Z.oldField i b.1 b.2 :=
  (Data.piecewise_apply_of_mem hi ((h𝒳 X hX).mem_layerBonds_of_labelSeqOn hL hXY hb
    (Scales.bondsMeeting_mono (oldNbhd_mono (by norm_num)) hbW))).trans
      (gluedLabelData_of_mem_chainNbhd (Scales.bondsMeeting_mono
        (fun _ hx ↦ mem_chainNbhd.2 ⟨X, mem_componentsIn.2 ⟨hX, hXY⟩, hx⟩) hbW))

/-- **The rows of the third link vanish near `W_h`** (Core, the proof of `prop:third-inside`: "both sets
of data are the field `F` of the term"): on a bond with the first end in `W_h^{∼1}`, for a component
`X ⊆ Y₁` of `𝒳`. -/
theorem centredRows_thirdLink_eq_zero (hL : 28 ≤ C.L) {X : Finset (C.pi n ℓ.ord_le).Idx}
    (hX : X ∈ 𝒳) (hXY : (C.pi n ℓ.ord_le).unionSites X ⊆ Y₁) (W : Finset (Site C.size))
    (H : Form1 N C.size) (U : Config N C.size) {c : LBond (ℓ.labelSeqOn 𝔟 Y₁).toSeqDom}
    (hc : (ℓ.labelSeqOn 𝔟 Y₁).lbondCentre c ∈ ℓ.oldNbhd X (P.oldOrder n) 1) :
    (ℓ.labelSeqOn 𝔟 Y₁).centredRows W (ℓ.thirdLink P 𝒳 𝔟 Y₁ Z)
      (ℓ.toDomainSeq.linkData (Z.pairLabelData P 𝒳 A Y₁) H U) c = 0 := by
  have hbD := (ℓ.labelSeqOn 𝔟 Y₁).mem_layerBonds_lbondSite c
  have hbW : ((c.1.2.2, (ℓ.labelSeqOn 𝔟 Y₁).lbondSite c) : Fin 4 × Site (C.cellNum c.scale)) ∈
      C.bondsMeeting c.scale c.2.1 (ℓ.oldNbhd X (P.oldOrder n) 1) :=
    Scales.mem_bondsMeeting.2 (.inl hc)
  have hb := (h𝒳 X hX).mem_layerBonds_of_labelSeqOn hL hXY hbD
    (Scales.bondsMeeting_mono (oldNbhd_mono (by norm_num)) hbW)
  have hF : ((c.1.2.2, (ℓ.labelSeqOn 𝔟 Y₁).lbondSite c) : Fin 4 × Site (C.cellNum c.scale)) ∈
      C.bondsMeeting c.scale c.2.1 (ℓ.chainNbhd P (ℓ.componentsIn 𝒳 Y₁) 1) :=
    Scales.mem_bondsMeeting.2 (.inl (mem_chainNbhd.2 ⟨X, mem_componentsIn.2 ⟨hX, hXY⟩, hc⟩))
  have hreal : (ℓ.thirdLink P 𝒳 𝔟 Y₁ Z).data.toLayer (ℓ.labelSeqOn 𝔟 Y₁) c =
      Z.oldField.toComplex c.scale c.1.2.2 ((ℓ.labelSeqOn 𝔟 Y₁).lbondSite c) :=
    congrArg _ (h𝒳.thirdLink_data_apply_of_mem_bondsMeeting (Z := Z) hL hX hXY hbD hbW)
  have h : (ComplexData.piecewise (fun i hi ↦ C.bondsWithin i hi W)
      (ℓ.toDomainSeq.linkData (Z.pairLabelData P 𝒳 A Y₁) H U)
      (ℓ.thirdLink P 𝒳 𝔟 Y₁ Z).data.toComplex).toLayer (ℓ.labelSeqOn 𝔟 Y₁) c =
        (ℓ.thirdLink P 𝒳 𝔟 Y₁ Z).data.toLayer (ℓ.labelSeqOn 𝔟 Y₁) c := by
    by_cases hW : ((c.1.2.2, (ℓ.labelSeqOn 𝔟 Y₁).lbondSite c) :
        Fin 4 × Site (C.cellNum c.scale)) ∈ C.bondsWithin c.scale c.2.1 W
    · have h₁ := ComplexData.piecewise_apply_of_mem (B := fun i hi ↦ C.bondsWithin i hi W)
        (W := ℓ.toDomainSeq.linkData (Z.pairLabelData P 𝒳 A Y₁) H U)
        (W' := (ℓ.thirdLink P 𝒳 𝔟 Y₁ Z).data.toComplex) c.2.1 hW
      have h₂ := DomainSeq.linkData_of_mem (V := Z.pairLabelData P 𝒳 A Y₁) (H := H) (U := U) c.2.1 hb
      have h₃ : Z.pairLabelData P 𝒳 A Y₁ c.scale c.1.2.2 ((ℓ.labelSeqOn 𝔟 Y₁).lbondSite c) =
          Z.oldField.toComplex c.scale c.1.2.2 ((ℓ.labelSeqOn 𝔟 Y₁).lbondSite c) :=
        gluedLabelData_of_mem_chainNbhd hF
      exact (h₁.trans (h₂.trans h₃)).trans hreal.symm
    · exact ComplexData.piecewise_apply_of_notMem (B := fun i hi ↦ C.bondsWithin i hi W)
        (W := ℓ.toDomainSeq.linkData (Z.pairLabelData P 𝒳 A Y₁) H U)
        (W' := (ℓ.thirdLink P 𝒳 𝔟 Y₁ Z).data.toComplex) c.2.1 hW
  rw [DomainSeq.centredRows, layerRows, h, mul_inv_cancel, Average.logU_one, smul_zero]

end AreSmallOld

/-- **The third configuration inside a treated component** (Core, `prop:third-inside`, the first
identity of `eq:third-inside` with the first line of `eq:third-inside-bounds`): there are `κ > 0`,
`A₀ ≥ 0`, `ϱ` and `c₀ > 0`, depending on the numbers `K` of `thm:minimiser` and `Kd` of
`thm:background-field` only, with the following property.

Let `M_c ≥ ϱ`, let `X ⊆ Y₁` be a component of `𝒳`, and let the regular data `𝖣₁^r` be regular on
`Y₁ ∩ W'` with a constant `ε ≤ c₀`, with the minimal configuration `c₁^r` in the axial gauge.  Let the
third configuration be defined, and let the rows `(1/i) log(𝖣₁(𝖣₁^r)⁻¹)` be at most `b₀` at the bonds
with the first end in `W_h^{∼3}`.  Then `c₁ = (e^{ia₀H}c₁^r)^w` on `Y₁ ∩ W'`, and at every site
`x ∈ Y_h^-` of the layer `j` the left side of the first line of `eq:third-inside-bounds` and
`‖w(x) - 1‖` are at most `A₀ (b₀ + e^{-κLMR_{h+1}}C_dε) λ_j`. -/
theorem _root_.CoreLean.WilsonLoop.HasSupportMovedMinimiser.exists_move_thirdConfig [NeZero N]
    [CompactSpace G.carrier] [ConnectedSpace G.carrier] {r : ℝ} {L : ℕ}
    {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}
    {Kd : BackgroundFieldNumbers} (hS : HasSupportMovedMinimiser K hr hG Kd)
    (hK : K.IsMinimalOrbit hr hG) :
    ∃ κ A₀ ϱ c₀ : ℝ, 0 < κ ∧ 0 ≤ A₀ ∧ 0 < c₀ ∧ ∀ ⦃eMc : ℕ⦄, L * K.R₂ * K.M₁ ≤ L ^ eMc →
      ϱ ≤ (L : ℝ) ^ eMc → ∀ ⦃C : CubeSystem⦄ (hL : 28 ≤ C.L) ⦃𝔫 : StageNumbers C G⦄,
      𝔫.MinimiserSetting K hr hG eMc → ∀ ⦃n : ℕ⦄ ⦃ℓ : Label C n⦄ ⦃P : OperationParams⦄
        ⦃𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)⦄ (h𝒳 : ℓ.AreSmallOld P 𝒳)
        ⦃Y₁ : Finset (Site C.size)⦄, (C.pi n ℓ.ord_le).IsUnion Y₁ →
      ∀ ⦃X⦄, X ∈ 𝒳 → (C.pi n ℓ.ord_le).unionSites X ⊆ Y₁ →
      ∀ ⦃Z : ℓ.ChainCentre G⦄ ⦃ε : ℝ⦄, 0 ≤ ε → ε ≤ c₀ →
      IsRegularData 𝔫.cubeTest.hr (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁) (Y₁ ∩ ℓ.linkSupport)
        (ℓ.thirdLink P 𝒳 𝔫.toBoundaryParams Y₁ Z).data ε →
      (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁).IsCentreAt 𝔫.cubeTest.hr 𝔫.cubeTest.hG
        (Y₁ ∩ ℓ.linkSupport) 𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v Kd ε
          (ℓ.thirdLink P 𝒳 𝔫.toBoundaryParams Y₁ Z).data (ℓ.thirdLink P 𝒳 𝔫.toBoundaryParams Y₁ Z) →
      ∀ ⦃A : ℓ.ChainArguments N⦄ ⦃Y₂ Y₃ : Finset (Site C.size)⦄,
      (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁).IsCentredMinimiserDefined 𝔫.cubeTest.hG
        (Y₁ ∩ ℓ.linkSupport) 𝔫.cubeTest.a₀v (ℓ.thirdLink P 𝒳 𝔫.toBoundaryParams Y₁ Z)
          (ℓ.toDomainSeq.linkData (Z.pairLabelData P 𝒳 A Y₁) A.form₁
            (h𝒳.secondConfig 𝔫.toBoundaryParams hL ℓ.linkSupport Y₂ Y₃ Z A)) →
      ∀ ⦃b₀ : ℝ⦄, 0 ≤ b₀ →
      (∀ c, (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁).lbondCentre c ∈ ℓ.oldNbhd X (P.oldOrder n) 3 →
        ‖(ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁).centredRows (Y₁ ∩ ℓ.linkSupport)
          (ℓ.thirdLink P 𝒳 𝔫.toBoundaryParams Y₁ Z)
          (ℓ.toDomainSeq.linkData (Z.pairLabelData P 𝒳 A Y₁) A.form₁
            (h𝒳.secondConfig 𝔫.toBoundaryParams hL ℓ.linkSupport Y₂ Y₃ Z A)) c‖ ≤ b₀) →
      ∃ H w, IsFormMove G (Y₁ ∩ ℓ.linkSupport) (C.spacing 0)
          ((SupportField.restrict (Y₁ ∩ ℓ.linkSupport) Z.field₁).extend 1).toConfig H w
          (h𝒳.thirdConfig 𝔫.toBoundaryParams hL ℓ.linkSupport Y₁ Y₂ Y₃ Z A) ∧
        ∀ x ∈ ℓ.thirdInsideSites P X 8,
          comparisonFieldSize ((SupportField.restrict (Y₁ ∩ ℓ.linkSupport) Z.field₁).extend 1) H
              (C.spacing ((ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁).toDomSeq.sc x)) x ≤
            A₀ * ((b₀ + Real.exp (-(κ * (C.L * C.M * C.R (P.oldOrder n + 1)))) * (Kd.Cd * ε)) *
              oldLayerDecay C.L (P.oldOrder n)
                ((ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁).toDomSeq.sc x)) ∧
          ‖(w x : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤
            A₀ * ((b₀ + Real.exp (-(κ * (C.L * C.M * C.R (P.oldOrder n + 1)))) * (Kd.Cd * ε)) *
              oldLayerDecay C.L (P.oldOrder n)
                ((ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁).toDomSeq.sc x)) := by
  obtain ⟨κ, A₀, ϱ, c₀, hκ, hA₀, hc₀, H⟩ := hS.exists_move_thirdInside hK
  refine ⟨κ, A₀, ϱ, c₀, hκ, hA₀, hc₀, ?_⟩
  intro eMc hMc hϱ C hL 𝔫 h𝔫 n ℓ P 𝒳 h𝒳 Y₁ hY X hX hXY Z ε hε hεc hreg hcentre A Y₂ Y₃ hdef b₀ hb₀ hb
  obtain rfl := h𝔫.L_eq
  obtain rfl := h𝔫.r_eq
  obtain rfl := h𝔫.eMc_eq
  have h𝔟 : 𝔫.toBoundaryParams.IsOfMinimiser K := ⟨h𝔫.cubeTest_eq, hMc⟩
  obtain ⟨W, hW⟩ := h𝔟.exists_support_labelSeqOn_linkSupport (ℓ := ℓ)
    (𝔫.toBoundaryParams.isUnion_grid_of_isUnion_pi hY)
  have hrad := hcentre.radius_eq
  have hρ₀ : 0 ≤ Kd.Cd * ε := mul_nonneg (zero_le_one.trans Kd.one_le_Cd) hε
  have h := H rfl (h𝒳 X hX).oldOrder_lt ((h𝒳 X hX).hasOldLayers_labelSeqOn hL 𝔫 hXY)
    (K.fits_of_le rfl 𝔫.cubeTest.heMc h𝔟.R₂_mul_M₁_le (by norm_num) le_rfl
      (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁))
    (hϱ.trans (by exact_mod_cast Nat.le_mul_of_pos_left (C.L ^ 𝔫.cubeTest.eMc) (by norm_num : 0 < 27)))
    hMc le_rfl W hε hεc (hW ▸ hreg)
    (by rw [hW, ← h𝔫.a₀v_eq, ← h𝔫.a₁v_eq]; exact hcentre.restrict_field) hrad
    (by rw [hW, ← h𝔫.a₀v_eq]; exact hdef) hb₀ hρ₀
    (fun c hc ↦ h𝒳.centredRows_thirdLink_eq_zero hL hX hXY _ _ _ hc)
    (fun c hc ↦ hb c (mem_filter.1 hc).1)
    (fun c ↦ (norm_le_pi_norm _ c).trans (hdef.layerRows_mem.2.trans hrad.le))
  rw [hW] at h
  exact h

end Label

end CoreLean.WilsonLoop

end
