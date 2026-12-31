module

public import CoreLean.WilsonLoop.Core.ChainSettingSupport
public import CoreLean.WilsonLoop.Core.OldRegionStages
public import CoreLean.WilsonLoop.Core.ThirdInsideConfig
public import CoreLean.WilsonLoop.Core.ThirdInsideReal
public import CoreLean.WilsonLoop.Core.ThirdLinkSupport

/-!
# The regular third configuration against the configuration of the last test

Core (`BALABAN_CORE.tex`), `prop:third-inside`, the second identity of `eq:third-inside` with the second
line of `eq:third-inside-bounds`: in a treated component `X ⊆ Y₁` the minimal configuration `c₁^r` for
the regular data of the third configuration is a move `(e^{ia₀H''}U_{h,1/2})^{w''}` of the
configuration of the last test, with `H''` with values in `𝔤` and `w''` with values in `G`.

On the layers of the sequence `{Ω^h_i}` localised to `Y_h = W_h^{∼3}` the averages of `c₁^r` are
`e^{iB}D_h`.  They are the data `D_h` at the bonds with an end in `W_h^{∼1}`, where both are the field
`F` of the term; at the other bonds of the layers of the label they are its data, within `ϖ` of
`D_h = 1`; and at the boundary bonds, within `(4M_c + 2)a_h` of the complement of `Y_h`, they are near
`1` by `cor:axial-straight` (`exists_isOldRegionConfig_of_agreeIn`).

## Main statements

* `Label.IsSmallOld.labelSeqOn_agreeIn_depth`: the sequence of `c₁` agrees near `W_h` with that of the
  last stage.
* `Label.IsSmallOld.hasOldLayers_boxHalfSeq`: the sequence `{Ω^h_i}` has the layers of the label.
* `MinimiserConstants.IsMinimalOrbit.exists_axialMinimiser_eq_spacingMove_boxHalf`: the second identity
  for a sequence which agrees with that of the last stage around the old region.
* `MinimiserConstants.IsMinimalOrbit.exists_thirdLink_eq_spacingMove`: the second identity.

## References

* Core `prop:third-inside`, `lem:third-exists`, `lem:last-tests-supports`, `cor:axial-straight`,
  `def:box-fluctuation`(v).
-/

@[expose] public section

open Finset Filter Topology

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedVariational SequenceIndex Label _root_.CoreLean.GaugeGroup

variable {N : ℕ} {G : GaugeGroup N}

namespace Label.IsSmallOld

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L)
  (𝔫 : StageNumbers C G)

include hX hL

/-- **The sequence of the third configuration agrees on `W_h^{∼3}` with that of the last stage** (Core,
the proof of `prop:third-inside`), for a domain `Y₁` which contains the component: there the domains of
the orders `i ≤ h` are those of the label, and those of the orders `i > h` are empty. -/
theorem labelSeqOn_agreeIn_depth {Y₁ : Finset (Site C.size)}
    (hY : (C.pi n ℓ.ord_le).unionSites X ⊆ Y₁) :
    (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁).AgreeIn (hX.stageLocalSeq hL 𝔫 P.depth)
      (ℓ.oldNbhd X (P.oldOrder n) 3) := by
  refine DomainSeq.AgreeIn.trans (fun i ↦ ?_) (hX.stageLocalSeq_agreeIn_depth hL 𝔫 0)
  ext x
  simp only [mem_inter]
  refine and_congr_left fun hx ↦ ?_
  have hsub : (hX.stageLocalSeq hL 𝔫 0).Ω i ⊆ (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁).Ω i := fun y hy ↦
    mem_inter.2 ⟨hX.stageLocalSeq_zero_Ω_subset hL 𝔫 _ hy,
      minimalSeq_Ω_mono hY _ (DomainSeq.localisedSeq_Ω_subset_minimalSeq _ hy)⟩
  refine ⟨fun h ↦ ?_, fun h ↦ hsub h⟩
  obtain hi | hi := le_or_gt i (P.oldOrder n)
  · have hℓ : x ∈ ℓ.Ω i := DomainSeq.localisedSeq_Ω_subset _ h
    rw [hX.mem_stageLocalSeq_Ω hL 𝔫 (hi.trans (P.oldOrder_le n))]
    refine ⟨by rwa [stageΩ_zero], ?_⟩
    cases i with
    | zero => exact mem_univ x
    | succ i =>
      exact hX.oldNbhd_subset_minimalDomain (by norm_num) hL 𝔫.M₁_le 𝔫.eMc_add_two_le
        le_rfl hX.oldOrder_lt (Nat.le_of_succ_le hi) hx
  · exact absurd (DomainSeq.Ω_anti _ hi h) ((hX.hasOldLayers_labelSeqOn hL 𝔫 hY).notMem x hx)

/-- **The sequence `{Ω^h_i}` has the layers of the label around the old region** (Core, the second and
the third of the facts in the proof of `prop:third-inside`): at a site of `Y_h` at a distance of more
than `4M_ca_h` from the complement its layers are those of the label, and none is above `h`. -/
theorem hasOldLayers_boxHalfSeq :
    ℓ.HasOldLayers P.toOperationParams X (ℓ.boxHalfSeq P X 𝔫) where
  notMem x _ := by
    rw [boxHalfSeq_Ω_succ_oldOrder]
    exact notMem_empty x
  mem x hx hx₀ := by
    obtain ⟨hx₃, hx₈⟩ := mem_filter.1 hx
    have hℓ : x ∈ ℓ.Ω (P.oldOrder n) := hX.stageLocalSeq_zero_Ω_subset hL 𝔫 _
      (hX.mem_stageLocalSeq_zero_Ω hL 𝔫 le_rfl hX.oldOrder_lt (oldNbhd_mono (by norm_num) hx₃) hx₀)
    refine mem_inter.2 ⟨hℓ, ?_⟩
    rw [minimalSeq_Ω_of_le le_rfl]
    have hh := hX.isActive.one_le_oldOrder
    have he := 𝔫.eMc_add_two_le
    have hm := C.eM_le_mT
    refine subset_minimalDomain_of_distGE_two_mul (A := {x}) 𝔫.M₁_le (by
      have := (P.oldOrder_le n).trans ℓ.ord_le
      change 𝔫.cubeTest.eMc + _ ≤ C.mT + C.k
      omega) (fun y hy z hz ↦ ?_) (mem_singleton_self x)
    rw [mem_singleton.1 hz, Blocks.dinf_comm]
    have h₁ := hx₈ y (mem_compl.1 hy)
    obtain ⟨h, hh'⟩ := Nat.exists_eq_add_of_le' hh
    rw [hh', Nat.add_sub_cancel]
    rw [hh'] at h₁
    have h₂ : C.L ^ (𝔫.cubeTest.eMc + 2) * C.L ^ (h + 1 + 1) ≤
        C.M * C.R (h + 1 + 1) * C.L ^ (h + 1 + 1) :=
      Nat.mul_le_mul_right _ ((Nat.pow_le_pow_right C.L_pos he).trans
        (Nat.le_mul_of_pos_right _ (pow_pos C.L_pos _)))
    have h₃ : C.L ^ (𝔫.cubeTest.eMc + 2) * C.L ^ (h + 1 + 1) =
        C.L ^ 4 * (C.L ^ 𝔫.cubeTest.eMc * C.L ^ h) := by ring
    have h₄ : 1 ≤ C.L ^ 𝔫.cubeTest.eMc * C.L ^ h :=
      Nat.mul_pos (pow_pos C.L_pos _) (pow_pos C.L_pos _)
    have h₅ : 8 * (2 * (27 + C.L)) + 8 ≤ C.L ^ 4 := by
      have h₆ : C.L * 28 ^ 3 ≤ C.L ^ 4 := by
        rw [pow_succ' C.L 3]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hL 3)
      omega
    have h₆ := Nat.mul_le_mul_right (C.L ^ 𝔫.cubeTest.eMc * C.L ^ h) h₅
    rw [add_mul, mul_assoc 8] at h₆
    rw [mul_assoc (2 * (27 + C.L))]
    omega

/-- **The boundary bonds of `{Ω^h_i}` are near the complement of `Y_h`** (Core,
`lem:last-tests-supports`(ii), the proof of `prop:third-inside`, the set `S_+`): a bond of the layers
within `Y_h`, with the first end at the distance `σ/16` from the complement, is one of the last
stage. -/
theorem mem_layerBonds_depth_of_mem_boxHalfSeq {i : ℕ} {hi : i ≤ C.k}
    {b : Fin 4 × Site (C.cellNum i)} (hb : b ∈ (ℓ.boxHalfSeq P X 𝔫).layerBonds i hi)
    (hbW : (C.cells i hi).centre b.2 ∈ ℓ.thirdInsideSites P.toOperationParams X 16)
    (hbY : b ∈ C.bondsWithin i hi (ℓ.oldNbhd X (P.oldOrder n) 3)) :
    b ∈ (hX.stageLocalSeq hL 𝔫 P.depth).layerBonds i hi := by
  refine (hX.mem_layerBonds_or_isBoundaryBond_boxHalfSeq hL 𝔫 hb hbY).resolve_right fun h ↦ ?_
  have hrim := (Scales.mem_bondsWithin.1 h.mem_bondsWithin).1
  obtain ⟨y, hy, hxy⟩ := mem_siteNbhd.1 (mem_inter.1 hrim).2
  have h₁ := (mem_filter.1 hbW).2 y (mem_compl.1 hy)
  have he := 𝔫.eMc_add_two_le
  have h₂ : C.L ^ (𝔫.cubeTest.eMc + 2) * C.L ^ (P.oldOrder n + 1) ≤
      C.M * C.R (P.oldOrder n + 1) * C.L ^ (P.oldOrder n + 1) :=
    Nat.mul_le_mul_right _ ((Nat.pow_le_pow_right C.L_pos he).trans
      (Nat.le_mul_of_pos_right _ (pow_pos C.L_pos _)))
  have h₃ : C.L ^ (𝔫.cubeTest.eMc + 2) * C.L ^ (P.oldOrder n + 1) =
      C.L ^ 3 * (C.L ^ 𝔫.cubeTest.eMc * C.L ^ P.oldOrder n) := by ring
  have h₄ : 28 ^ 3 ≤ C.L ^ 3 := Nat.pow_le_pow_left hL 3
  have h₅ := Nat.mul_le_mul_right (C.L ^ 𝔫.cubeTest.eMc * C.L ^ P.oldOrder n) h₄
  have h₆ := Nat.le_mul_of_pos_left (C.L ^ P.oldOrder n) (pow_pos C.L_pos 𝔫.cubeTest.eMc)
  have h₇ := pow_pos C.L_pos (P.oldOrder n)
  rw [add_mul, mul_assoc 4] at hxy
  omega

end Label.IsSmallOld

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}

variable (ℓ P X) in
/-- **The part `Y_h ∩ W'` of the support of `U_{h,1/2}`** in the support of the links (`Label.linkSupport`). -/
def boxLinkSites : Finset (Site C.size) := ℓ.oldNbhd X (P.oldOrder n) 3 ∩ ℓ.linkSupport

theorem boxLinkSites_subset_boxHalfSites : ℓ.boxLinkSites P X ⊆ ℓ.boxHalfSites P X :=
  inter_subset_inter_left ℓ.linkSupport_subset_supportPlus

/-- **`Y_h ∩ W'` is a support of the sequence of the box** (Core, `def:support`). -/
def boxLinkSupport {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {L : ℕ}
    {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ} {𝔫 : StageNumbers C G}
    (hS : 𝔫.MinimiserSetting K hr hG eMc) (hX : ℓ.IsSmallOld P.toOperationParams X) :
    (ℓ.boxHalfSeq P X 𝔫).Support K.eM₁ hS.eM₁_le K.R₂ where
  sites := ℓ.boxLinkSites P X
  isUnion := by
    have hs : ℓ.boxLinkSites P X = ℓ.boxHalfSites P X ∩ ℓ.linkSupport := by
      ext x
      simp only [boxLinkSites, boxHalfSites, mem_inter]
      exact ⟨fun h ↦ ⟨⟨h.1, ℓ.linkSupport_subset_supportPlus h.2⟩, h.2⟩, fun h ↦ ⟨h.1.1, h.2⟩⟩
    rw [hs]
    exact (hS.boxHalfSupport hX).isUnion.inter
      (ℓ.isUnion_linkSupport ((K.eM₁_le_of_mul_le (hS.L_eq ▸ hS.R₂_mul_M₁_le)).trans hS.eMc_le_eM))
  mem_of_dinf_le := fun x y hy hxy ↦ by
    have hpow : K.R₂ * C.L ^ K.eM₁ ≤ C.L ^ C.eM := by
      have h : K.R₂ * L ^ K.eM₁ ≤ C.L ^ eMc := hS.R₂_mul_M₁_le
      have hLe : C.L ^ K.eM₁ = L ^ K.eM₁ := congrArg (· ^ K.eM₁) hS.L_eq
      exact ((congrArg (K.R₂ * ·) hLe).trans_le h).trans (Nat.pow_le_pow_right C.L_pos hS.eMc_le_eM)
    exact mem_inter.2 ⟨(mem_inter.1 ((hS.boxHalfSupport hX).mem_of_dinf_le x y hy hxy)).1,
      ℓ.mem_linkSupport_of_dinf_le (Nat.one_le_of_lt hX.oldOrder_lt)
        (DomainSeq.localisedSeq_Ω_subset 1 hy) (hxy.trans (Nat.mul_le_mul_right C.L hpow))⟩

end Label

/-- **A regular minimiser around the old region against the configuration of the last test** (Core, `prop:third-inside`, the second identity of `eq:third-inside`, with the last sentence of `lem:old-region-configuration`): the statement of
`exists_thirdLink_eq_spacingMove` for every sequence `D` which agrees with that of the last stage on `W_h^{∼3}`, on a support between `Y_h ∩ W⁺` and `W⁺`, and for the minimal configuration `U` in the axial gauge at data which are the field `F` of the term
at the bonds with an end in `W_h^{∼1}` and within `ϖ` of `1` on the bonds of `T^{(h)}` with their blocks in `W_h^{∼3} \ W_h^{∼1}`. -/
theorem MinimiserConstants.IsMinimalOrbit.exists_axialMinimiser_eq_spacingMove_boxHalf [NeZero N]
    [CompactSpace G.carrier] [ConnectedSpace G.carrier] {r : ℝ} {L : ℕ}
    {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}
    (hK : K.IsMinimalOrbit hr hG) {Q : ComparisonConstants}
    (hQ : Q.ComparesAt hG hr L K.eM₁ K.R₂) :
    ∃ κ A Cs ϱ c₀ : ℝ, 0 < κ ∧ 0 ≤ A ∧ 1 ≤ Cs ∧ 0 < c₀ ∧ ∀ ⦃eMc : ℕ⦄, ϱ ≤ (L : ℝ) ^ eMc →
      ∀ ⦃C : CubeSystem⦄ (hL : 28 ≤ C.L) ⦃𝔫 : StageNumbers C G⦄,
      𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports →
      ∀ ⦃n : ℕ⦄ ⦃ℓ : Label C n⦄ ⦃P : ROperationParams⦄ ⦃X : Finset (C.pi n ℓ.ord_le).Idx⦄
        (hsm : ℓ.IsSmallOld P.toOperationParams X) ⦃e : ℕ⦄ ⦃he : e ≤ C.mT⦄ ⦃R : ℕ⦄ [NeZero R]
        ⦃D : DomainSeq C.toScales e he R⦄, K.Fits D →
      ∀ ⦃heM₁ : K.eM₁ ≤ C.mT + C.k⦄ (W : D.Support K.eM₁ heM₁ K.R₂),
      ℓ.boxLinkSites P X ⊆ W.sites →
      D.AgreeIn (hsm.stageLocalSeq hL 𝔫 P.depth) (ℓ.oldNbhd X (P.oldOrder n) 3) →
      ∀ ⦃V₁ F : Data G C.toScales⦄ ⦃ε : ℝ⦄, 0 ≤ ε → ε ≤ c₀ → IsRegularData hr D W.sites V₁ ε →
      (∀ i (hi : i ≤ C.k), ∀ b ∈ D.layerBonds i hi,
        b ∈ C.bondsMeeting i hi (ℓ.oldNbhd X (P.oldOrder n) 1) → V₁ i b.1 b.2 = F i b.1 b.2) →
      P.aStar ≤ c₀ → ℓ.IsBoxHalfRegular P X 𝔫 F →
      ∀ ⦃ϖ : ℝ⦄, 0 ≤ ϖ → ϖ ≤ c₀ →
      (∀ (hh : P.oldOrder n ≤ C.k) (b : Fin 4 × Site (C.cellNum (P.oldOrder n))),
        C.bondCells hh b ⊆ ℓ.oldNbhd X (P.oldOrder n) 3 \ ℓ.oldNbhd X (P.oldOrder n) 1 →
          ‖((V₁ (P.oldOrder n) b.1 b.2 : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
            Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ ϖ) →
      ∀ ⦃U : SupportField G W.sites⦄,
      U = axialMinimiser hr D W.sites hG (TransportRule.mean C.toScales hr hG) K.a₀v K.a₁v V₁ →
      ∃ (H : Form1 N C.size) (hH : ∀ μ x, H μ x ∈ G.lie) (w : Site C.size → G.carrier),
        SupportField.restrict (ℓ.boxLinkSites P X) (U.extend 1) =
          SupportField.restrict (ℓ.boxLinkSites P X)
            (((SupportField.restrict (ℓ.boxLinkSites P X) ((ℓ.boxHalfMinimiser P X 𝔫 F).extend 1)).extend 1).spacingMove hH w) ∧
        ∀ x ∈ ℓ.thirdInsideSites P.toOperationParams X 8,
          comparisonFieldSize ((SupportField.restrict (ℓ.boxLinkSites P X) ((ℓ.boxHalfMinimiser P X 𝔫 F).extend 1)).extend 1) H
              (C.spacing ((ℓ.boxHalfSeq P X 𝔫).toDomSeq.sc x)) x ≤
            A * ((ϖ + Real.exp (-(κ * (C.L * C.M * C.R (P.oldOrder n + 1)))) * (Cs * ε + ϖ)) *
              oldLayerDecay C.L (P.oldOrder n) ((ℓ.boxHalfSeq P X 𝔫).toDomSeq.sc x)) ∧
          ‖((w x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤
            A * ((ϖ + Real.exp (-(κ * (C.L * C.M * C.R (P.oldOrder n + 1)))) * (Cs * ε + ϖ)) *
              oldLayerDecay C.L (P.oldOrder n) ((ℓ.boxHalfSeq P X 𝔫).toDomSeq.sc x)) := by
  have hL₁ := K.one_lt_L
  have hB₃ := K.B₃_nonneg
  obtain ⟨κ, A, ϱ, c, hκ, hA, hc, hca, hmain⟩ := hK.exists_spacingMove_thirdInside hQ
  obtain ⟨Cs, hCs, cs, hcs, hconf⟩ := exists_averages_eqOnLayers_boxHalfData_of_agreeIn hr hG
  have hCs₀ : 0 ≤ Cs := zero_le_one.trans hCs
  obtain ⟨c₀, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩, hc₀⟩ : ∃ d : ℝ, (K.B₃ * d ≤ Q.a₀ ∧
      (L : ℝ) ^ 2 * K.B₃ * d ≤ regAvgSmallConst G r L ∧ 2 * ((L : ℝ) ^ 2 * K.B₃) * d ≤ Q.εMax ∧
      2 * ((L : ℝ) ^ 2 * K.B₃) * d ≤ K.a₁v ∧ K.B₃ * (2 * ((L : ℝ) ^ 2 * K.B₃)) * d ≤ Q.a₀ ∧
      K.B₃ * d ≤ cs ∧ (Cs * K.B₃ + 1) * d ≤ r ∧ (2 * (Cs * K.B₃ + 1) + 1) * d ≤ c) ∧
        d ∈ Set.Ioi 0 :=
    (((eventually_mul_le_nhdsGT K.B₃ Q.a₀_pos).and
      ((eventually_mul_le_nhdsGT ((L : ℝ) ^ 2 * K.B₃)
        (regAvgSmallConst_pos G hr.pos (zero_lt_one.trans hL₁))).and
      ((eventually_mul_le_nhdsGT (2 * ((L : ℝ) ^ 2 * K.B₃)) Q.εMax_pos).and
      ((eventually_mul_le_nhdsGT (2 * ((L : ℝ) ^ 2 * K.B₃)) K.a₁v_pos).and
      ((eventually_mul_le_nhdsGT (K.B₃ * (2 * ((L : ℝ) ^ 2 * K.B₃))) Q.a₀_pos).and
      ((eventually_mul_le_nhdsGT K.B₃ hcs).and
      ((eventually_mul_le_nhdsGT (Cs * K.B₃ + 1) hr.pos).and
      (eventually_mul_le_nhdsGT (2 * (Cs * K.B₃ + 1) + 1) hc)))))))).and
        self_mem_nhdsWithin).exists
  replace hc₀ : 0 < c₀ := hc₀
  have hCB : 0 ≤ Cs * K.B₃ := mul_nonneg hCs₀ hB₃
  have hcc : c₀ ≤ c := by
    have := mul_nonneg hCB hc₀.le
    linarith only [h₈, this, hc₀]
  refine ⟨κ, 2 * A, max 1 (Cs * K.B₃), ϱ, c₀, hκ, by positivity, le_max_left _ _, hc₀, ?_⟩
  rintro eMc hϱ C hL 𝔫 hS h𝔱 n ℓ P X hsm e he R _ D hfitD heM₁ W hYW hagree V₁ F ε hε hεc hreg hF haS hbox ϖ
    hϖ hϖc hdat U hU
  obtain rfl := hS.L_eq
  obtain rfl := hS.r_eq
  obtain rfl := hS.eMc_eq
  have hεa : ε ≤ K.a₁v := (hεc.trans hcc).trans hca
  have hα : 0 ≤ K.B₃ * ε := mul_nonneg hB₃ hε
  have hBε : K.B₃ * ε ≤ K.B₃ * c₀ := mul_le_mul_of_nonneg_left hεc hB₃
  have hLε : 2 * ((C.L : ℝ) ^ 2 * (K.B₃ * ε)) ≤ 2 * ((C.L : ℝ) ^ 2 * K.B₃) * c₀ := by
    rw [← mul_assoc ((C.L : ℝ) ^ 2), ← mul_assoc 2]
    exact mul_le_mul_of_nonneg_left hεc (by positivity)
  have hsum : Cs * (K.B₃ * ε) + ϖ ≤ (Cs * K.B₃ + 1) * c₀ := by
    have := mul_le_mul_of_nonneg_left hεc hCB
    linarith only [this, hϖc]
  -- the two sequences and their supports
  have hfitS : K.Fits (ℓ.boxHalfSeq P X 𝔫) := hS.fits le_rfl (by norm_num) _
  have hminD := hK.minimiserHyp hfitD W
  have hcolD := W.hasCollar hfitD.two_le_R₂_mul
  have hminS : (ℓ.boxHalfSeq P X 𝔫).MinimiserHyp hr (ℓ.boxLinkSites P X) hG K.a₀v K.a₁v K.B₃ :=
    hK.minimiserHyp hfitS (Label.boxLinkSupport hS hsm)
  have hΩs : ∀ j, (ℓ.boxHalfSeq P X 𝔫).Ω j ⊆ D.Ω j := fun j x hx ↦ by
    obtain _ | j := j
    · rw [DomainSeq.Ω_zero]
      exact mem_univ x
    have hx₃ : x ∈ ℓ.oldNbhd X (P.oldOrder n) 3 :=
      DomainSeq.localisedSeq_Ω_one_subset (DomainSeq.Ω_anti _ (Nat.succ_pos j) hx)
    exact (mem_inter.1 ((hagree _).ge (mem_inter.2 ⟨hsm.boxHalfSeq_Ω_subset hL 𝔫 _ hx, hx₃⟩))).1
  have hcrit := hminD.isCritical_axialMinimiser_of_le (TransportRule.mean C.toScales hr hG) hε hεa
    hreg (hBε.trans h₁)
  have hmem := hminD.axialMinimiser_mem_regularFields (TransportRule.mean C.toScales hr hG) hε hεa hreg
  have hax := hminD.isAxialGaugeOn_axialMinimiser (TransportRule.mean C.toScales hr hG)
    (hreg.mono hεa)
  rw [← hU] at hcrit hmem hax
  obtain ⟨B, hBn, hBE, hB₀, hBs⟩ := hconf hL rfl h𝔱 hsm (T := ℓ.boxLinkSites P X) hfitD.two_mul_L_le hcolD
    inter_subset_left hYW (fun x hx hxΩ ↦ mem_inter.2 ⟨hx, ℓ.Ω_one_subset_linkSupport (Nat.one_le_of_lt hsm.oldOrder_lt) hxΩ⟩)
    hminS.containsLayerBlocks hagree (V := F) hcrit hmem hα (hBε.trans h₆)
    (by rw [h𝔱]; exact hax)
    (fun i hi b hb _ hbW ↦ hF i hi b hb hbW) hϖ hdat
    (hsum.trans h₇)
  -- its restriction to `Y_h ∩ W'` is the minimiser of `{Ω^h_i}` for its averages
  have hregS : IsRegularData hr (ℓ.boxHalfSeq P X 𝔫) (ℓ.boxLinkSites P X)
      (Data.averages hr (U.extend 1)) (2 * ((C.L : ℝ) ^ 2 * (K.B₃ * ε))) := by
    rw [hU]
    exact (hK.isComparisonSetting_axialMinimiser (Q := Q) hfitD hfitS W (Label.boxLinkSupport hS hsm)
      hΩs hYW (TransportRule.mean C.toScales hr hG) hε hεa (hBε.trans h₁)
      (by linarith only [hLε, h₂]) (hLε.trans h₃) hreg).isRegularData
  have hres : SupportField.restrict (ℓ.boxLinkSites P X) (U.extend 1) = axialMinimiser hr
      (ℓ.boxHalfSeq P X 𝔫) (ℓ.boxLinkSites P X) hG (TransportRule.mean C.toScales hr hG) K.a₀v K.a₁v
        (Data.averages hr (U.extend 1)) :=
    hminD.toMinimiserUniquenessHyp.restrict_eq_axialMinimiser_averages hcolD
      hminS.toMinimiserUniquenessHyp hminS.hasCollar hYW hΩs (hreg.mono hεa)
      ((SupportField.restrict_extend _ _).trans hU) (hregS.mono (hLε.trans h₄))
  have hε' : 0 ≤ 2 * ((C.L : ℝ) ^ 2 * (K.B₃ * ε)) := by positivity
  have hcritS := hminS.isCritical_axialMinimiser_of_le (TransportRule.mean C.toScales hr hG) hε'
    (hLε.trans h₄) hregS
    (((mul_le_mul_of_nonneg_left hLε hB₃).trans_eq (mul_assoc _ _ _).symm).trans h₅)
  have haxS := hminS.isAxialGaugeOn_axialMinimiser (TransportRule.mean C.toScales hr hG)
    (hregS.mono (hLε.trans h₄))
  rw [← hres] at hcritS haxS
  -- the configuration `U_{h,1/2}`
  have hU₀ : ℓ.boxHalfMinimiser P X 𝔫 F = axialMinimiser hr (ℓ.boxHalfSeq P X 𝔫)
      (ℓ.boxHalfSites P X) hG (TransportRule.mean C.toScales hr hG) K.a₀v K.a₁v
        (ℓ.boxHalfData P X F) := by
    have h := congrFun ((hS.boxHalfMinimal hsm).measurableAxialMinimiser_eq 𝔫.𝔱)
      (ℓ.boxHalfData P X F)
    rw [hS.a₀v_eq, hS.a₁v_eq, h𝔱] at h
    rw [Label.boxHalfMinimiser, hS.a₀v_eq, hS.a₁v_eq, h𝔱]
    exact h
  -- its restriction is the minimiser on `Y_h ∩ W'`
  have hUS : SupportField.restrict (ℓ.boxLinkSites P X) ((ℓ.boxHalfMinimiser P X 𝔫 F).extend 1) = axialMinimiser hr
      (ℓ.boxHalfSeq P X 𝔫) (ℓ.boxLinkSites P X) hG (TransportRule.mean C.toScales hr hG) K.a₀v K.a₁v (ℓ.boxHalfData P X F) := by
    have hminH : (ℓ.boxHalfSeq P X 𝔫).MinimiserHyp hr (ℓ.boxHalfSites P X) hG K.a₀v K.a₁v K.B₃ :=
      hK.minimiserHyp hfitS (hS.boxHalfSupport hsm)
    have h := DomainSeq.extend_axialMinimiser_eq (𝔱 := TransportRule.mean C.toScales hr hG) (W₁ := ℓ.boxLinkSites P X)
      (W₂ := ℓ.boxHalfSites P X) hfitS.two_mul_L_le Label.boxLinkSites_subset_boxHalfSites
      (fun x y hy hxy ↦ (Label.boxLinkSupport hS hsm).mem_of_dinf_le x y hy (hxy.trans
        (Nat.mul_le_mul_right C.L ((by norm_num : 8 ≤ 1 * 10).trans (Nat.mul_le_mul K.R₂_pos K.ten_le_pow_eM₁))))) hminS.minimalOrbit hminH.minimalOrbit hminS.a₁v_nonneg
      (hbox.1.mono ((haS.trans hcc).trans hca))
    rw [← SupportField.restrict_extend (ℓ.boxHalfData P X F).background (axialMinimiser hr (ℓ.boxHalfSeq P X 𝔫)
      (ℓ.boxLinkSites P X) hG (TransportRule.mean C.toScales hr hG) K.a₀v K.a₁v (ℓ.boxHalfData P X F)), h, ← hU₀]
    exact funext fun b ↦ SupportField.extend_congr _ _ _ (bondsIn_mono Label.boxLinkSites_subset_boxHalfSites b.2)
  have hϱ' : ϱ ≤ ((27 * C.L ^ 𝔫.cubeTest.eMc : ℕ) : ℝ) :=
    hϱ.trans (by exact_mod_cast Nat.le_mul_of_pos_left _ (by norm_num : 0 < 27))
  obtain ⟨H, hH, w, hEq, hbd⟩ := hmain rfl hsm.oldOrder_lt (hsm.hasOldLayers_boxHalfSeq hL 𝔫) hfitS
    hϱ' (Label.boxLinkSupport hS hsm) P.aStar_pos.le (haS.trans hcc) (fun j hj p hp hpW ↦ hbox.1 j hj p hp (hpW.trans Label.boxLinkSites_subset_boxHalfSites))
    (mul_nonneg zero_le_two hϖ) (by linarith only [hsum, h₈, hc₀]) hBn
    (fun j hj b hb hbW ↦ hB₀ j hj b hb (Scales.mem_bondsMeeting.2 (.inl hbW)))
    (fun j hj b hb hbW ↦ hBs j hj b hb (hsm.mem_layerBonds_depth_of_mem_boxHalfSeq hL 𝔫 hb hbW))
    hcritS hBE haxS
  rw [hUS]
  refine ⟨H, hH, w, hEq, fun x hx ↦ ?_⟩
  obtain ⟨t, ht⟩ : ∃ t, t = Real.exp (-(κ * (C.L * C.M * C.R (P.oldOrder n + 1)))) := ⟨_, rfl⟩
  have ht₀ : 0 ≤ t := ht ▸ Real.exp_nonneg _
  have hle : A * ((2 * ϖ + t * (2 * (Cs * (K.B₃ * ε) + ϖ))) *
      oldLayerDecay C.L (P.oldOrder n) ((ℓ.boxHalfSeq P X 𝔫).toDomSeq.sc x)) ≤
      2 * A * ((ϖ + t * (max 1 (Cs * K.B₃) * ε + ϖ)) *
        oldLayerDecay C.L (P.oldOrder n) ((ℓ.boxHalfSeq P X 𝔫).toDomSeq.sc x)) := by
    have h : Cs * (K.B₃ * ε) ≤ max 1 (Cs * K.B₃) * ε := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) hε
    have hw := oldLayerDecay_nonneg C.L (P.oldOrder n) ((ℓ.boxHalfSeq P X 𝔫).toDomSeq.sc x)
    have h' : 2 * ϖ + t * (2 * (Cs * (K.B₃ * ε) + ϖ)) ≤
        2 * (ϖ + t * (max 1 (Cs * K.B₃) * ε + ϖ)) := by
      have := mul_le_mul_of_nonneg_left h ht₀
      linarith only [this]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h' hw) hA).trans_eq (by ring)
  rw [← ht] at hbd ⊢
  exact ⟨(hbd x hx).1.trans hle, (hbd x hx).2.trans hle⟩

/-- **The regular third configuration against the configuration of the last test** (Core,
`prop:third-inside`, the second identity of `eq:third-inside` with the second line of
`eq:third-inside-bounds`): there are `κ > 0`, `A ≥ 0`, `C_s ≥ 1`, `ϱ` and `c₀ > 0`, depending on the
numbers `K` of `thm:minimiser` and `Q` of `prop:comparison` only, with the following property.

Let `M_c ≥ ϱ`, let `X ⊆ Y₁` be a component of `𝒳`, let the regular data `𝖣₁^r` be regular on
`Y₁ ∩ W'` with a constant `ε ≤ c₀`, with the minimal configuration `c₁^r` in the axial gauge, and let
the data `D_h` formed with the field `F` of the term be regular with the constant `a_⋆ ≤ c₀`.  Let
`𝖣₁^r` be within `ϖ ≤ c₀` of `1` on the bonds of `T^{(h)}` with their blocks in
`W_h^{∼3} \ W_h^{∼1}`.  Then `c₁^r = (e^{ia₀H}U_{h,1/2})^w` on `Y_h ∩ W'`, with `H` with values in
`𝔤` and `w` with values in `G`, and at every site `x ∈ Y_h^-` of the layer `j` of `{Ω^h_i}` the left
side of the second line of `eq:third-inside-bounds` and `‖w(x) - 1‖` are at most
`A (ϖ + e^{-κLMR_{h+1}}(C_s ε + ϖ)) λ_j`. -/
theorem MinimiserConstants.IsMinimalOrbit.exists_thirdLink_eq_spacingMove [NeZero N]
    [CompactSpace G.carrier] [ConnectedSpace G.carrier] {r : ℝ} {L : ℕ}
    {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}
    {Kd : BackgroundFieldNumbers} (hK : K.IsMinimalOrbit hr hG) {Q : ComparisonConstants}
    (hQ : Q.ComparesAt hG hr L K.eM₁ K.R₂) :
    ∃ κ A Cs ϱ c₀ : ℝ, 0 < κ ∧ 0 ≤ A ∧ 1 ≤ Cs ∧ 0 < c₀ ∧ ∀ ⦃eMc : ℕ⦄,
      L * K.R₂ * K.M₁ ≤ L ^ eMc → ϱ ≤ (L : ℝ) ^ eMc →
      ∀ ⦃C : CubeSystem⦄, 28 ≤ C.L → ∀ ⦃𝔫 : StageNumbers C G⦄,
      𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports →
      ∀ ⦃n : ℕ⦄ ⦃ℓ : Label C n⦄ ⦃P : ROperationParams⦄
        ⦃𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)⦄, ℓ.AreSmallOld P.toOperationParams 𝒳 →
      ∀ ⦃Y₁ : Finset (Site C.size)⦄, (C.pi n ℓ.ord_le).IsUnion Y₁ →
      ∀ ⦃X⦄, X ∈ 𝒳 → (C.pi n ℓ.ord_le).unionSites X ⊆ Y₁ →
      ∀ ⦃Z : ℓ.ChainCentre G⦄ ⦃ε : ℝ⦄, 0 ≤ ε → ε ≤ c₀ →
      IsRegularData 𝔫.cubeTest.hr (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁) (Y₁ ∩ ℓ.linkSupport)
        (ℓ.thirdLink P.toOperationParams 𝒳 𝔫.toBoundaryParams Y₁ Z).data ε →
      (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁).IsCentreAt 𝔫.cubeTest.hr 𝔫.cubeTest.hG
        (Y₁ ∩ ℓ.linkSupport) 𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v Kd ε
          (ℓ.thirdLink P.toOperationParams 𝒳 𝔫.toBoundaryParams Y₁ Z).data
            (ℓ.thirdLink P.toOperationParams 𝒳 𝔫.toBoundaryParams Y₁ Z) →
      P.aStar ≤ c₀ → ℓ.IsBoxHalfRegular P X 𝔫 Z.oldField →
      ∀ ⦃ϖ : ℝ⦄, 0 ≤ ϖ → ϖ ≤ c₀ →
      (∀ (hh : P.oldOrder n ≤ C.k) (b : Fin 4 × Site (C.cellNum (P.oldOrder n))),
        C.bondCells hh b ⊆ ℓ.oldNbhd X (P.oldOrder n) 3 \ ℓ.oldNbhd X (P.oldOrder n) 1 →
          ‖(((ℓ.thirdLink P.toOperationParams 𝒳 𝔫.toBoundaryParams Y₁ Z).data (P.oldOrder n) b.1 b.2 :
            (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ ϖ) →
      ∃ (H : Form1 N C.size) (hH : ∀ μ x, H μ x ∈ G.lie) (w : Site C.size → G.carrier),
        SupportField.restrict (ℓ.boxLinkSites P X) Z.field₁ = SupportField.restrict (ℓ.boxLinkSites P X)
          (((SupportField.restrict (ℓ.boxLinkSites P X) ((ℓ.boxHalfMinimiser P X 𝔫 Z.oldField).extend 1)).extend 1).spacingMove hH w) ∧
        ∀ x ∈ ℓ.thirdInsideSites P.toOperationParams X 8,
          comparisonFieldSize ((SupportField.restrict (ℓ.boxLinkSites P X) ((ℓ.boxHalfMinimiser P X 𝔫 Z.oldField).extend 1)).extend 1) H
              (C.spacing ((ℓ.boxHalfSeq P X 𝔫).toDomSeq.sc x)) x ≤
            A * ((ϖ + Real.exp (-(κ * (C.L * C.M * C.R (P.oldOrder n + 1)))) * (Cs * ε + ϖ)) *
              oldLayerDecay C.L (P.oldOrder n) ((ℓ.boxHalfSeq P X 𝔫).toDomSeq.sc x)) ∧
          ‖((w x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤
            A * ((ϖ + Real.exp (-(κ * (C.L * C.M * C.R (P.oldOrder n + 1)))) * (Cs * ε + ϖ)) *
              oldLayerDecay C.L (P.oldOrder n) ((ℓ.boxHalfSeq P X 𝔫).toDomSeq.sc x)) := by
  obtain ⟨κ, A, Cs, ϱ, c₀, hκ, hA, hCs, hc₀, H⟩ := hK.exists_axialMinimiser_eq_spacingMove_boxHalf hQ
  refine ⟨κ, A, Cs, ϱ, c₀, hκ, hA, hCs, hc₀, ?_⟩
  rintro eMc hMc hϱ C hL 𝔫 hS h𝔱 n ℓ P 𝒳 h𝒳 Y₁ hY X hX hXY Z ε hε hεc hreg hcentre haS hbox ϖ hϖ hϖc
    hdat
  obtain rfl := hS.L_eq
  obtain rfl := hS.r_eq
  obtain rfl := hS.eMc_eq
  have hsm := h𝒳 X hX
  obtain ⟨W, hW⟩ := (show 𝔫.toBoundaryParams.IsOfMinimiser K from
    ⟨hS.cubeTest_eq, hMc⟩).exists_support_labelSeqOn_linkSupport (ℓ := ℓ)
      (𝔫.toBoundaryParams.isUnion_grid_of_isUnion_pi hY)
  have hYW : ℓ.boxLinkSites P X ⊆ Y₁ ∩ ℓ.linkSupport :=
    inter_subset_inter_right (hsm.oldNbhd_oldOrder_three_subset_unionSites.trans hXY)
  have hU := hcentre.restrict_field
  rw [hS.a₀v_eq, hS.a₁v_eq] at hU
  rw [← hW] at hYW hreg hU
  obtain ⟨H, hH, w, hEq, hbd⟩ := H hϱ hL hS h𝔱 hsm (hS.fits le_rfl (by norm_num) _) W hYW
    (hsm.labelSeqOn_agreeIn_depth hL 𝔫 hXY) hε hεc hreg
      (fun i hi b hb hbW ↦ h𝒳.thirdLink_data_apply_of_mem_bondsMeeting hL hX hXY hb hbW) haS hbox hϖ
        hϖc hdat hU
  refine ⟨H, hH, w, Eq.trans ?_ hEq, hbd⟩
  exact funext fun b ↦ (SupportField.extend_of_mem 1 (SupportField.restrict W.sites Z.field₁)
    (bondsIn_mono hYW b.2)).symm

end CoreLean.WilsonLoop

end
