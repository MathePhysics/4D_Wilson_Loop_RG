module

public import CoreLean.WilsonLoop.Core.SmallMoveOfOne
public import CoreLean.WilsonLoop.Core.ThirdInsideSurface

/-!
# The third configuration next to the surface

Core (`BALABAN_CORE.tex`), `prop:third-configuration`(iv), first part: near the surface `∂𝒲₂` in a
treated component `X ⊆ Y₁` there are a complex gauge transformation `κ₁` and a form `T₁` with values in
`𝔤ᶜ` with `c₁ = (e^{ia₀T₁})^{κ₁}`, and `a_h‖T₁‖ + a_h²‖∇T₁‖ + ‖κ₁ - 1‖`, with the modulus of the first
differences of `T₁`, is at most a constant times `b° + b°_r + ω_h`.

The proof joins the three identities of `eq:third-inside` (`exists_move_thirdConfig`,
`exists_thirdLink_eq_spacingMove`, `exists_boxHalfMinimiser_eq_spacingMove_one`) by the step
`exists_isSmallMoveOfOne_move`, applied over the trivial configuration, over `U_{h,1/2}`, and over
`c₁^r`.

## Main statements

* `Label.HasOldLayers.sc_eq`: the sites next to the surface are in the layer `h`.
* `MinimiserConstants.IsMinimalOrbit.exists_isSmallMoveOfOne_thirdConfig`: the clause.

## References

* Core `prop:third-configuration`(iv), `prop:third-inside`.
-/

@[expose] public section

open Finset Filter Topology

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedVariational SequenceIndex Label _root_.CoreLean.GaugeGroup

variable {N : ℕ} {G : GaugeGroup N}

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
  {X : Finset (C.pi n ℓ.ord_le).Idx}

/-- The sites next to the surface lie in `Y_h^-`, and not in `W_h`. -/
theorem thirdSurfaceSites_two_subset :
    ℓ.thirdSurfaceSites P X 2 ⊆ ℓ.thirdInsideSites P X 8 \ ℓ.oldNbhd X (P.oldOrder n) 0 :=
  fun x hx ↦ by
    obtain ⟨h, h'⟩ := mem_filter.1 hx
    have h₁ := mem_sdiff.1 h
    refine mem_sdiff.2 ⟨mem_filter.2 ⟨h₁.1, fun y hy ↦ ?_⟩, fun h₂ ↦
      h₁.2 (oldNbhd_mono (by norm_num) h₂)⟩
    have := h' y fun h₃ ↦ hy (mem_sdiff.1 h₃).1
    omega

/-- **The sites next to the surface are in the layer `h`** (Core, the proof of `prop:third-inside`, "in
the layer `h`"). -/
theorem HasOldLayers.sc_eq {e R : ℕ} {he : e ≤ C.mT} {D : DomainSeq C.toScales e he R}
    (hD : ℓ.HasOldLayers P X D) {x : Site C.size} (hx : x ∈ ℓ.thirdSurfaceSites P X 2) :
    D.toDomSeq.sc x = P.oldOrder n := by
  have h := mem_sdiff.1 (thirdSurfaceSites_two_subset hx)
  exact (D.mem_sdiff_iff_eq_sc.1 (mem_sdiff.2 ⟨hD.mem x h.1 h.2,
    hD.notMem x (mem_filter.1 h.1).1⟩)).symm

end Label

/-- A moved gauge field as a configuration. -/
theorem GField.toConfig_spacingMove {S : Scales} (V : GField G S.size) {H : Form1 N S.size}
    (hH : ∀ μ x, H μ x ∈ G.lie) (w : Site S.size → G.carrier) :
    (V.spacingMove hH w).toConfig =
      (expMul (S.spacing 0 : ℂ) H V.toConfig).gauge fun x ↦ (w x : (Matrix (Fin N) (Fin N) ℂ)ˣ) := by
  funext μ x
  rw [Config.gauge, expMul, ← smul_smul]
  rfl

/-- The layer `h` has no gain. -/
theorem oldLayerDecay_self (L h : ℕ) : oldLayerDecay L h h = 1 := by
  simp [oldLayerDecay]

/-- **A minimiser next to the surface** (Core, `prop:third-configuration`(iv), the first part, and the step `N` of the proof of `lem:stage-frame`): the statement of `exists_isSmallMoveOfOne_thirdConfig` for every sequence `D` which agrees with that of the
last stage on `W_h^{∼3}`, on a support between `Y_h ∩ W⁺` and `W⁺`, and for the minimiser `c` of `D` about a centre `Z`, at data `V` whose rows vanish at the bonds with the first end in `W_h^{∼1}` and are at most `b₀` at those with the first end in `W_h^{∼3}`. -/
theorem MinimiserConstants.IsMinimalOrbit.exists_isSmallMoveOfOne_centredMinimiser [NeZero N]
    [CompactSpace G.carrier] [ConnectedSpace G.carrier] {r : ℝ} {L : ℕ}
    {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}
    {Kd : BackgroundFieldNumbers} (hK : K.IsMinimalOrbit hr hG)
    (hM : HasSupportMovedMinimiser K hr hG Kd) {Q : ComparisonConstants}
    (hQ : Q.ComparesAt hG hr L K.eM₁ K.R₂) {β : ℝ} (hβ : 0 < β) (hβ₁ : β < 1) :
    ∃ κ A Ce ϱ c₀ : ℝ, 0 < κ ∧ 0 ≤ A ∧ 0 ≤ Ce ∧ 0 < c₀ ∧ ∀ ⦃eMc : ℕ⦄,
      L * K.R₂ * K.M₁ ≤ L ^ eMc → ϱ ≤ (L : ℝ) ^ eMc →
      ∀ ⦃C : CubeSystem⦄ (hL : 28 ≤ C.L) ⦃𝔫 : StageNumbers C G⦄,
      𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports →
      ∀ ⦃n : ℕ⦄ ⦃ℓ : Label C n⦄ ⦃P : ROperationParams⦄ ⦃X : Finset (C.pi n ℓ.ord_le).Idx⦄
        (hsm : ℓ.IsSmallOld P.toOperationParams X)
        ⦃D : DomainSeq C.toScales 𝔫.toBoundaryParams.eMc 𝔫.toBoundaryParams.heMc 27⦄
        ⦃heM₁ : K.eM₁ ≤ C.mT + C.k⦄ (W : D.Support K.eM₁ heM₁ K.R₂),
      ℓ.boxLinkSites P X ⊆ W.sites →
      D.AgreeIn (hsm.stageLocalSeq hL 𝔫 P.depth) (ℓ.oldNbhd X (P.oldOrder n) 3) →
      ℓ.HasOldLayers P.toOperationParams X D →
      -- the regular data and the last test
      ∀ ⦃Z : MinimiserCentre G C.toScales⦄ ⦃F : Data G C.toScales⦄ ⦃ε : ℝ⦄, 0 ≤ ε → ε ≤ c₀ →
      IsRegularData hr D W.sites Z.data ε →
      D.IsCentreAt hr hG W.sites K.a₀v K.a₁v Kd ε Z.data Z →
      (∀ i (hi : i ≤ C.k), ∀ b ∈ D.layerBonds i hi,
        b ∈ C.bondsMeeting i hi (ℓ.oldNbhd X (P.oldOrder n) 1) → Z.data i b.1 b.2 = F i b.1 b.2) →
      P.aStar ≤ c₀ → ℓ.IsBoxHalfRegular P X 𝔫 F →
      ∀ ⦃ϖ : ℝ⦄, 0 ≤ ϖ → ϖ ≤ c₀ →
      (∀ (hh : P.oldOrder n ≤ C.k) (b : Fin 4 × Site (C.cellNum (P.oldOrder n))),
        C.bondCells hh b ⊆ ℓ.oldNbhd X (P.oldOrder n) 3 \ ℓ.oldNbhd X (P.oldOrder n) 1 →
          ‖((Z.data (P.oldOrder n) b.1 b.2 : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
            Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ ϖ) →
      -- the data
      ∀ ⦃V : ComplexData N C.toScales⦄, D.IsCentredMinimiserDefined hG W.sites K.a₀v Z V →
      ∀ ⦃b₀ : ℝ⦄, 0 ≤ b₀ → b₀ ≤ c₀ →
      (∀ c, D.lbondCentre c ∈ ℓ.oldNbhd X (P.oldOrder n) 1 → D.centredRows W.sites Z V c = 0) →
      (∀ c, D.lbondCentre c ∈ ℓ.thirdInsideSites P.toOperationParams X 16 → ‖D.centredRows W.sites Z V c‖ ≤ b₀) →
      ∀ ⦃T : Finset (Site C.size)⦄, (∀ x ∈ T, siteNbhd {x} (15 * C.L ^ P.oldOrder n) ⊆
        ℓ.thirdSurfaceSites P.toOperationParams X 2) →
      ∃ (T₁ : Form1 N C.size) (κ₁ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ),
        IsSmallMoveOfOne G (P.oldOrder n) β
          (A * (b₀ + ϖ + Real.exp (-(κ * (C.L * C.M * C.R (P.oldOrder n + 1)))) *
            (Ce * ε + ϖ + P.aStar))) T (D.centredMinimiser hG W.sites Z V) T₁ κ₁ := by
  obtain ⟨C₀, s₀, hC₀, hs₀, hstep⟩ := exists_isSmallMoveOfOne_move (N := N) hβ hβ₁
  obtain ⟨κ₁, A₁, ϱ₁, c₁, hκ₁, hA₁, hc₁, hone⟩ := hM.exists_move_thirdInside hK
  obtain ⟨κ₂, A₂, Cs, ϱ₂, c₂, hκ₂, hA₂, hCs, hc₂, htwo⟩ := hK.exists_axialMinimiser_eq_spacingMove_boxHalf hQ
  obtain ⟨κ₃, A₃, ϱ₃, c₃, hκ₃, hA₃, hc₃, hthree⟩ :=
    hK.exists_boxHalfMinimiser_eq_spacingMove_one hQ
  obtain ⟨Ce, hCe⟩ : ∃ Ce, Ce = max Kd.Cd Cs := ⟨_, rfl⟩
  have hCe₁ : Kd.Cd ≤ Ce := hCe ▸ le_max_left _ _
  have hCe₂ : Cs ≤ Ce := hCe ▸ le_max_right _ _
  have hCe₀ : 0 ≤ Ce := (zero_le_one.trans hCs).trans hCe₂
  have hC₀' : 0 ≤ C₀ := zero_le_one.trans hC₀
  obtain ⟨A, hA⟩ : ∃ A, A = A₁ + A₂ + A₃ := ⟨_, rfl⟩
  have hA₀ : 0 ≤ A := by rw [hA]; positivity
  obtain ⟨B, hB⟩ : ∃ B, B = C₀ + C₀ ^ 2 + C₀ ^ 3 := ⟨_, rfl⟩
  have hB₁ : 1 ≤ B := by
    have h₁ := pow_nonneg hC₀' 2
    have h₂ := pow_nonneg hC₀' 3
    linarith only [hB, hC₀, h₁, h₂]
  obtain ⟨c₀, ⟨h₁, h₂, h₃, h₄⟩, hc₀⟩ : ∃ d : ℝ, (1 * d ≤ c₁ ∧ 1 * d ≤ c₂ ∧ 1 * d ≤ c₃ ∧
      B * A * (Ce + 4) * d ≤ s₀) ∧ d ∈ Set.Ioi 0 :=
    (((eventually_mul_le_nhdsGT 1 hc₁).and ((eventually_mul_le_nhdsGT 1 hc₂).and
      ((eventually_mul_le_nhdsGT 1 hc₃).and
      (eventually_mul_le_nhdsGT (B * A * (Ce + 4)) hs₀)))).and self_mem_nhdsWithin).exists
  replace hc₀ : 0 < c₀ := hc₀
  rw [one_mul] at h₁ h₂ h₃
  refine ⟨min κ₁ (min κ₂ κ₃), B * A, Ce, max ϱ₁ (max ϱ₂ ϱ₃), c₀, lt_min hκ₁ (lt_min hκ₂ hκ₃),
    by positivity, hCe₀, hc₀, ?_⟩
  intro eMc hMc hϱ C hL 𝔫 hS h𝔱 n ℓ P X hsm D heM₁ W hYW hagree hlab Z F ε hε hεc hreg hcentre hF haS hbox
    ϖ hϖ hϖc hdat V hdef b₀ hb₀ hb₀c hzero hb T hT
  obtain rfl := hS.L_eq
  obtain rfl := hS.r_eq
  obtain rfl := hS.eMc_eq
  obtain ⟨hϱ₁, hϱ₂, hϱ₃⟩ : ϱ₁ ≤ (C.L : ℝ) ^ 𝔫.cubeTest.eMc ∧ ϱ₂ ≤ (C.L : ℝ) ^ 𝔫.cubeTest.eMc ∧
      ϱ₃ ≤ (C.L : ℝ) ^ 𝔫.cubeTest.eMc :=
    ⟨(le_max_left _ _).trans hϱ, ((le_max_left _ _).trans (le_max_right _ _)).trans hϱ,
      ((le_max_right _ _).trans (le_max_right _ _)).trans hϱ⟩
  have hfit : K.Fits D := hS.fits le_rfl (by norm_num) D
  have hpow : (C.L : ℝ) ^ 𝔫.cubeTest.eMc ≤ ((27 * C.L ^ 𝔫.toBoundaryParams.eMc : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_mul_of_pos_left (C.L ^ 𝔫.cubeTest.eMc) (by norm_num : 0 < 27)
  -- the three identities
  obtain ⟨H₁, w₁, hmove₁, hbd₁⟩ := hone rfl hsm.oldOrder_lt hlab hfit
    (hϱ₁.trans hpow) hMc le_rfl W hε (hεc.trans h₁) hreg hcentre.restrict_field
      hcentre.radius_eq hdef hb₀ (mul_nonneg (zero_le_one.trans Kd.one_le_Cd) hε) hzero
        hb
          (fun c ↦ (norm_le_pi_norm _ c).trans (hdef.layerRows_mem.2.trans hcentre.radius_eq.le))
  obtain ⟨H₂, hH₂, w₂, hEq₂, hbd₂⟩ := htwo hϱ₂ hL hS h𝔱 hsm hfit W hYW hagree hε (hεc.trans h₂)
    hreg hF (haS.trans h₂) hbox hϖ (hϖc.trans h₂) hdat hcentre.restrict_field
  obtain ⟨H₃, hH₃, w₃, hEq₃, hbd₃⟩ := hthree hϱ₃ hL hS h𝔱 hsm (haS.trans h₃) hbox
  -- the common bound of the three fields
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = C.L * C.M * C.R (P.oldOrder n + 1) := ⟨_, rfl⟩
  have hq₀ : 0 ≤ q := hq ▸ by positivity
  obtain ⟨E, hE⟩ : ∃ E, E = Real.exp (-(min κ₁ (min κ₂ κ₃) * q)) := ⟨_, rfl⟩
  have hE₀ : 0 ≤ E := hE ▸ Real.exp_nonneg _
  have hE₁ : E ≤ 1 := hE ▸ Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
  have hEκ : ∀ {κ}, min κ₁ (min κ₂ κ₃) ≤ κ → Real.exp (-(κ * q)) ≤ E := fun h ↦
    hE ▸ Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right h hq₀))
  have haS₀ := P.aStar_pos.le
  obtain ⟨M, hMdef⟩ : ∃ M, M = b₀ + ϖ + E * (Ce * ε + ϖ + P.aStar) := ⟨_, rfl⟩
  have hin₀ : 0 ≤ Ce * ε + ϖ + P.aStar := by positivity
  have hM₀ : 0 ≤ M := hMdef ▸ by positivity
  have hMc₀ : M ≤ (Ce + 4) * c₀ := by
    have k₁ := mul_le_mul_of_nonneg_left hεc hCe₀
    have k₂ := mul_le_mul_of_nonneg_right hE₁ hin₀
    linarith only [hMdef, k₁, k₂, hb₀c, hϖc, haS]
  have hle₁ : A₁ * (b₀ + Real.exp (-(κ₁ * q)) * (Kd.Cd * ε)) ≤ A * M := by
    have k₁ : Real.exp (-(κ₁ * q)) * (Kd.Cd * ε) ≤ E * (Ce * ε + ϖ + P.aStar) :=
      mul_le_mul (hEκ (min_le_left _ _)) (by
        have := mul_le_mul_of_nonneg_right hCe₁ hε
        linarith only [this, hϖ, haS₀]) (mul_nonneg (zero_le_one.trans Kd.one_le_Cd) hε) hE₀
    exact mul_le_mul (by linarith only [hA, hA₂, hA₃]) (by linarith only [hMdef, k₁, hϖ])
      (add_nonneg hb₀ (mul_nonneg (Real.exp_nonneg _)
        (mul_nonneg (zero_le_one.trans Kd.one_le_Cd) hε))) hA₀
  have hle₂ : A₂ * (ϖ + Real.exp (-(κ₂ * q)) * (Cs * ε + ϖ)) ≤ A * M := by
    have k₀ : 0 ≤ Cs * ε := mul_nonneg (zero_le_one.trans hCs) hε
    have k₁ : Real.exp (-(κ₂ * q)) * (Cs * ε + ϖ) ≤ E * (Ce * ε + ϖ + P.aStar) :=
      mul_le_mul (hEκ ((min_le_right _ _).trans (min_le_left _ _))) (by
        have := mul_le_mul_of_nonneg_right hCe₂ hε
        linarith only [this, haS₀]) (by linarith only [k₀, hϖ]) hE₀
    exact mul_le_mul (by linarith only [hA, hA₁, hA₃]) (by linarith only [hMdef, k₁, hb₀])
      (add_nonneg hϖ (mul_nonneg (Real.exp_nonneg _) (add_nonneg k₀ hϖ))) hA₀
  have hle₃ : A₃ * (Real.exp (-(κ₃ * q)) * P.aStar) ≤ A * M := by
    have k₁ : Real.exp (-(κ₃ * q)) * P.aStar ≤ E * (Ce * ε + ϖ + P.aStar) :=
      mul_le_mul (hEκ ((min_le_right _ _).trans (min_le_right _ _))) (by
        have := mul_nonneg hCe₀ hε
        linarith only [this, hϖ]) haS₀ hE₀
    exact mul_le_mul (by linarith only [hA, hA₁, hA₂]) (by linarith only [hMdef, k₁, hb₀, hϖ])
      (mul_nonneg (Real.exp_nonneg _) haS₀) hA₀
  -- the constants of the three steps
  obtain ⟨s, hs⟩ : ∃ s, s = A * M := ⟨_, rfl⟩
  have hs₁ : 0 ≤ s := hs ▸ mul_nonneg hA₀ hM₀
  have hBs : B * s ≤ s₀ := by
    refine le_trans ?_ h₄
    rw [hs, mul_assoc (B * A), mul_assoc B A]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hMc₀ hA₀) (zero_le_one.trans hB₁)
  have hCs₂ : 0 ≤ C₀ ^ 2 * s := by positivity
  have hCs₃ : 0 ≤ C₀ ^ 3 * s := by positivity
  have hCs₁ : 0 ≤ C₀ * s := by positivity
  have hss₀ : s ≤ s₀ := (le_mul_of_one_le_left hs₁ hB₁).trans hBs
  -- the sites next to the surface
  obtain ⟨S₀, hS₀⟩ : ∃ S₀, S₀ = ℓ.thirdSurfaceSites P.toOperationParams X 2 := ⟨_, rfl⟩
  have hbox₁ := hsm.hasOldLayers_boxHalfSeq hL 𝔫
  have hsub₁ : S₀ ⊆ W.sites := fun x hx ↦ by
    have h := mem_sdiff.1 (thirdSurfaceSites_two_subset (hS₀ ▸ hx))
    exact (hK.minimiserHyp hfit W).containsΩOneBonds.Ω_one_subset
      (DomainSeq.Ω_anti _ hsm.isActive.one_le_oldOrder (hlab.mem x h.1 h.2))
  have hsubL : S₀ ⊆ ℓ.linkSupport := fun x hx ↦ by
    have h := mem_sdiff.1 (thirdSurfaceSites_two_subset (hS₀ ▸ hx))
    exact ℓ.Ω_one_subset_linkSupport (Nat.one_le_of_lt hsm.oldOrder_lt) (DomainSeq.localisedSeq_Ω_subset 1
      (DomainSeq.Ω_anti _ hsm.isActive.one_le_oldOrder (hbox₁.mem x h.1 h.2)))
  have hsub₂ : S₀ ⊆ ℓ.boxLinkSites P X := fun x hx ↦
    mem_inter.2 ⟨(mem_filter.1 (mem_sdiff.1 (thirdSurfaceSites_two_subset (hS₀ ▸ hx))).1).1, hsubL hx⟩
  have hsub₃ : S₀ ⊆ ℓ.thirdSurfaceSites P.toOperationParams X 4 ∩ ℓ.supportPlus := fun x hx ↦ by
    obtain ⟨h, h'⟩ := mem_filter.1 (hS₀ ▸ hx)
    refine mem_inter.2 ⟨mem_filter.2 ⟨h, fun y hy ↦ ?_⟩, ℓ.linkSupport_subset_supportPlus (hsubL hx)⟩
    have := h' y hy
    omega
  have hsc₁ : ∀ x ∈ S₀, D.toDomSeq.sc x = P.oldOrder n :=
    fun x hx ↦ hlab.sc_eq (hS₀ ▸ hx)
  have hsc₂ : ∀ x ∈ S₀, (ℓ.boxHalfSeq P X 𝔫).toDomSeq.sc x = P.oldOrder n :=
    fun x hx ↦ hbox₁.sc_eq (hS₀ ▸ hx)
  have hroom : 16 * C.L ^ P.oldOrder n ≤ C.size := by
    have h₁ : C.L ^ P.oldOrder n ≤ C.L ^ C.k :=
      Nat.pow_le_pow_right C.L_pos ((P.oldOrder_le n).trans ℓ.ord_le)
    have h₂ : C.L ^ 1 ≤ C.L ^ C.mT := Nat.pow_le_pow_right C.L_pos
      (by have := 𝔫.eMc_add_two_le; have := C.eM_le_mT; omega)
    rw [Scales.size, pow_add]
    have h₃ := Nat.mul_le_mul h₂ h₁
    have h₄ := Nat.mul_le_mul_right (C.L ^ P.oldOrder n) hL
    rw [pow_one] at h₃
    omega
  -- the two smaller sets
  have hnest : ∀ {a b : ℕ} {x y : Site C.size}, siteNbhd {x} (a + b) ⊆ S₀ →
      y ∈ siteNbhd {x} a → siteNbhd {y} b ⊆ S₀ := fun {a b x y} h hy z hz ↦ by
    obtain ⟨x', hx', h₁⟩ := mem_siteNbhd.1 hy
    obtain ⟨y', hy', h₂⟩ := mem_siteNbhd.1 hz
    rw [mem_singleton.1 hx'] at h₁
    rw [mem_singleton.1 hy'] at h₂
    exact h (mem_siteNbhd.2 ⟨x, mem_singleton_self x, by
      have := Blocks.dinf_triangle z y x
      omega⟩)
  obtain ⟨S₁, hS₁⟩ : ∃ S₁ : Finset (Site C.size),
      ∀ x, x ∈ S₁ ↔ siteNbhd {x} (5 * C.L ^ P.oldOrder n) ⊆ S₀ :=
    ⟨univ.filter fun x ↦ siteNbhd {x} (5 * C.L ^ P.oldOrder n) ⊆ S₀, fun x ↦ by simp⟩
  obtain ⟨S₂, hS₂⟩ : ∃ S₂ : Finset (Site C.size),
      ∀ x, x ∈ S₂ ↔ siteNbhd {x} (10 * C.L ^ P.oldOrder n) ⊆ S₀ :=
    ⟨univ.filter fun x ↦ siteNbhd {x} (10 * C.L ^ P.oldOrder n) ⊆ S₀, fun x ↦ by simp⟩
  have hself : ∀ (x : Site C.size) (a : ℕ), x ∈ siteNbhd {x} a := fun x a ↦
    mem_siteNbhd.2 ⟨x, mem_singleton_self x, by simp⟩
  have hS₁₀ : S₁ ⊆ S₀ := fun x hx ↦ (hS₁ x).1 hx (hself x _)
  have hS₂₀ : S₂ ⊆ S₀ := fun x hx ↦ (hS₂ x).1 hx (hself x _)
  -- over the trivial configuration
  obtain ⟨F₃, hF₃⟩ := hstep (ℓ.boxHalfSeq P X 𝔫) hG hroom (T := S₀) (T' := S₁)
    (fun x hx ↦ (hS₁ x).1 hx) (V := 1) hs₀.le (fun _ ↦ G.carrier.one_mem)
    (isSmallMoveOfOne_one G hG _ β _) (H := H₃) hss₀
    (fun b _ ↦ GaugeGroup.lie_subset_lieC (hH₃ _ _))
    (fun x hx ↦ ((hbd₃ x (hS₀ ▸ hx)).1.trans (hq ▸ hle₃)).trans hs.ge)
    (w := fun x ↦ (w₃ x : (Matrix (Fin N) (Fin N) ℂ)ˣ))
    (fun x hx ↦ ((hbd₃ x (hS₀ ▸ hx)).2.trans (hq ▸ hle₃)).trans hs.ge)
    (fun x _ ↦ (le_sup_right : G.carrier ≤ _) (w₃ x).2)
    (c := ((SupportField.restrict (ℓ.boxLinkSites P X) ((ℓ.boxHalfMinimiser P X 𝔫 F).extend 1)).extend 1).toConfig) (fun b hb ↦ by
      rw [← GField.toConfig_spacingMove 1 hH₃ w₃]
      exact congrArg Subtype.val ((SupportField.extend_of_mem 1 _ (bondsIn_mono hsub₂ hb)).trans (congrFun hEq₃ ⟨b, bondsIn_mono hsub₃ hb⟩)))
  -- over the configuration of the last test
  obtain ⟨F₂, hF₂⟩ := hstep (ℓ.boxHalfSeq P X 𝔫) hG hroom (T := S₁) (T' := S₂)
    (fun x hx y hy ↦ (hS₁ y).2 (hnest (a := 5 * C.L ^ P.oldOrder n)
      (by rw [← add_mul]; exact (hS₂ x).1 hx) hy))
    (V := (SupportField.restrict (ℓ.boxLinkSites P X) ((ℓ.boxHalfMinimiser P X 𝔫 F).extend 1)).extend 1)
    (by linarith only [hBs, hB, hCs₂, hCs₃, congrArg (· * s) hB])
    (fun x ↦ G.carrier.mul_mem (w₃ x).2 G.carrier.one_mem) hF₃ (H := H₂) hss₀
    (fun b _ ↦ GaugeGroup.lie_subset_lieC (hH₂ _ _))
    (fun x hx ↦ by
      have h := (hbd₂ x (mem_sdiff.1 (thirdSurfaceSites_two_subset (hS₀ ▸ hS₁₀ hx))).1).1
      rw [hsc₂ x (hS₁₀ hx), oldLayerDecay_self, mul_one, ← hq] at h
      exact (h.trans hle₂).trans hs.ge)
    (w := fun x ↦ (w₂ x : (Matrix (Fin N) (Fin N) ℂ)ˣ))
    (fun x hx ↦ by
      have h := (hbd₂ x (mem_sdiff.1 (thirdSurfaceSites_two_subset (hS₀ ▸ hS₁₀ hx))).1).2
      rw [hsc₂ x (hS₁₀ hx), oldLayerDecay_self, mul_one, ← hq] at h
      exact (h.trans hle₂).trans hs.ge)
    (fun x _ ↦ (le_sup_right : G.carrier ≤ _) (w₂ x).2)
    (c := ((SupportField.restrict W.sites Z.field).extend 1).toConfig) (fun b hb ↦ by
      rw [← GField.toConfig_spacingMove _ hH₂ w₂]
      exact congrArg Subtype.val (congrFun hEq₂ ⟨b, bondsIn_mono (hS₁₀.trans hsub₂) hb⟩))
  -- over the regular configuration
  obtain ⟨F₁, hF₁⟩ := hstep (ℓ.boxHalfSeq P X 𝔫) hG hroom (T := S₂) (T' := T)
    (fun x hx y hy ↦ (hS₂ y).2 (hnest (a := 5 * C.L ^ P.oldOrder n)
      (by rw [← add_mul, hS₀]; exact hT x hx) hy))
    (V := (SupportField.restrict W.sites Z.field).extend 1)
    (by linarith only [hBs, hB, hCs₂, hCs₃, congrArg (· * s) hB])
    (fun x ↦ G.carrier.mul_mem (w₂ x).2 (G.carrier.mul_mem (w₃ x).2 G.carrier.one_mem)) hF₂
    (H := H₁) hss₀ (fun b _ ↦ hmove₁.mem_lieC _ _)
    (fun x hx ↦ by
      have h := (hbd₁ x (mem_sdiff.1 (thirdSurfaceSites_two_subset (hS₀ ▸ hS₂₀ hx))).1).1
      rw [hsc₁ x (hS₂₀ hx), oldLayerDecay_self, mul_one, ← hq] at h
      exact (h.trans hle₁).trans hs.ge)
    (w := w₁)
    (fun x hx ↦ by
      have h := (hbd₁ x (mem_sdiff.1 (thirdSurfaceSites_two_subset (hS₀ ▸ hS₂₀ hx))).1).2
      rw [hsc₁ x (hS₂₀ hx), oldLayerDecay_self, mul_one, ← hq] at h
      exact (h.trans hle₁).trans hs.ge)
    (fun x _ ↦ (le_sup_left : G.complexified ≤ _) (hmove₁.gauge_mem_complexified x))
    (c := D.centredMinimiser hG W.sites Z V) (fun b hb ↦ by
      refine (hmove₁.eq_gauge_moveC b (bondsIn_mono (hS₂₀.trans hsub₁) hb)).trans ?_
      simp only [Config.gauge, expMul, AverageHolo.moveC, Pi.smul_apply, smul_smul])
  have hfin : B * A * (b₀ + ϖ + Real.exp (-(min κ₁ (min κ₂ κ₃) *
      (C.L * C.M * C.R (P.oldOrder n + 1)))) * (Ce * ε + ϖ + P.aStar)) =
      C₀ * (s + C₀ * (s + C₀ * (s + 0))) := by
    rw [← hq, ← hE, ← hMdef, mul_assoc, ← hs, hB]
    ring
  rw [hfin]
  exact ⟨F₁, _, hF₁⟩

/-- **The third configuration next to the surface** (Core, `prop:third-configuration`(iv), the first
part): for `0 < β < 1` there are `κ > 0`, `A ≥ 0`, `C_e ≥ 0`, `ϱ` and `c₀ > 0`, depending on `β` and the
numbers `K`, `Q`, `K_d` only, with the following property.  In the setting of `prop:third-inside`, with
`ε`, `b₀`, `ϖ` and `a_⋆` at most `c₀`, the third configuration `c₁` is
`(e^{ia₀T₁})^{κ₁}` on the bonds between the sites whose neighbourhoods of the size `15a_h` lie next to
the surface, and there `a_h‖T₁‖ + a_h²‖∇T₁‖`, `‖κ₁ - 1‖`, and the modulus of the first differences of
`T₁` are at most `A (b₀ + ϖ + e^{-κLMR_{h+1}}(C_e ε + ϖ + a_⋆))`.  The number `b₀` bounds the rows of the
data at the bonds which start in `W_h^{∼3}` at a distance of at least `MR_{h+1}a_{h+1}/16` from its
complement; the other bonds enter with the exponential factor. -/
theorem MinimiserConstants.IsMinimalOrbit.exists_isSmallMoveOfOne_thirdConfig [NeZero N]
    [CompactSpace G.carrier] [ConnectedSpace G.carrier] {r : ℝ} {L : ℕ}
    {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}
    {Kd : BackgroundFieldNumbers} (hK : K.IsMinimalOrbit hr hG)
    (hM : HasSupportMovedMinimiser K hr hG Kd) {Q : ComparisonConstants}
    (hQ : Q.ComparesAt hG hr L K.eM₁ K.R₂) {β : ℝ} (hβ : 0 < β) (hβ₁ : β < 1) :
    ∃ κ A Ce ϱ c₀ : ℝ, 0 < κ ∧ 0 ≤ A ∧ 0 ≤ Ce ∧ 0 < c₀ ∧ ∀ ⦃eMc : ℕ⦄,
      L * K.R₂ * K.M₁ ≤ L ^ eMc → ϱ ≤ (L : ℝ) ^ eMc →
      ∀ ⦃C : CubeSystem⦄ (hL : 28 ≤ C.L) ⦃𝔫 : StageNumbers C G⦄,
      𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports →
      ∀ ⦃n : ℕ⦄ ⦃ℓ : Label C n⦄ ⦃P : ROperationParams⦄
        ⦃𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)⦄ (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳)
        ⦃Y₁ : Finset (Site C.size)⦄, (∃ hg, (C.grid (𝔫.toBoundaryParams.eMc + 1) hg).IsUnion Y₁) →
      ∀ ⦃X⦄, X ∈ 𝒳 → (C.pi n ℓ.ord_le).unionSites X ⊆ Y₁ →
      -- the regular data and the last test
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
      -- the arguments
      ∀ ⦃A' : ℓ.ChainArguments N⦄ ⦃Y₂ Y₃ : Finset (Site C.size)⦄,
      (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁).IsCentredMinimiserDefined 𝔫.cubeTest.hG
        (Y₁ ∩ ℓ.linkSupport) 𝔫.cubeTest.a₀v
          (ℓ.thirdLink P.toOperationParams 𝒳 𝔫.toBoundaryParams Y₁ Z)
          (ℓ.toDomainSeq.linkData (Z.pairLabelData P.toOperationParams 𝒳 A' Y₁) A'.form₁
            (h𝒳.secondConfig 𝔫.toBoundaryParams hL ℓ.linkSupport Y₂ Y₃ Z A')) →
      ∀ ⦃b₀ : ℝ⦄, 0 ≤ b₀ → b₀ ≤ c₀ →
      (∀ c, (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁).lbondCentre c ∈ ℓ.thirdInsideSites P.toOperationParams X 16 →
        ‖(ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁).centredRows (Y₁ ∩ ℓ.linkSupport)
          (ℓ.thirdLink P.toOperationParams 𝒳 𝔫.toBoundaryParams Y₁ Z)
          (ℓ.toDomainSeq.linkData (Z.pairLabelData P.toOperationParams 𝒳 A' Y₁) A'.form₁
            (h𝒳.secondConfig 𝔫.toBoundaryParams hL ℓ.linkSupport Y₂ Y₃ Z A')) c‖ ≤ b₀) →
      ∀ ⦃T : Finset (Site C.size)⦄, (∀ x ∈ T, siteNbhd {x} (15 * C.L ^ P.oldOrder n) ⊆
        ℓ.thirdSurfaceSites P.toOperationParams X 2) →
      ∃ (T₁ : Form1 N C.size) (κ₁ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ),
        IsSmallMoveOfOne G (P.oldOrder n) β
          (A * (b₀ + ϖ + Real.exp (-(κ * (C.L * C.M * C.R (P.oldOrder n + 1)))) *
            (Ce * ε + ϖ + P.aStar))) T
          (h𝒳.thirdConfig 𝔫.toBoundaryParams hL ℓ.linkSupport Y₁ Y₂ Y₃ Z A') T₁ κ₁ := by
  obtain ⟨κ, A, Ce, ϱ, c₀, hκ, hA, hCe, hc₀, H⟩ := hK.exists_isSmallMoveOfOne_centredMinimiser hM hQ hβ hβ₁
  refine ⟨κ, A, Ce, ϱ, c₀, hκ, hA, hCe, hc₀, ?_⟩
  intro eMc hMc hϱ C hL 𝔫 hS h𝔱 n ℓ P 𝒳 h𝒳 Y₁ ⟨hg, hY⟩ X hX hXY Z ε hε hεc hreg hcentre haS hbox ϖ hϖ hϖc
    hdat A' Y₂ Y₃ hdef b₀ hb₀ hb₀c hb T hT
  obtain rfl := hS.L_eq
  obtain rfl := hS.r_eq
  obtain rfl := hS.eMc_eq
  have hsm := h𝒳 X hX
  obtain ⟨W, hW⟩ := (show 𝔫.toBoundaryParams.IsOfMinimiser K from
    ⟨hS.cubeTest_eq, hMc⟩).exists_support_labelSeqOn_linkSupport (ℓ := ℓ)
      (hg := hg) hY
  rw [hS.a₀v_eq, hS.a₁v_eq] at hcentre
  rw [hS.a₀v_eq] at hdef
  have hrows : ∀ c, (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁).lbondCentre c ∈
      ℓ.oldNbhd X (P.oldOrder n) 1 → _ := fun c hc ↦
    h𝒳.centredRows_thirdLink_eq_zero (𝔟 := 𝔫.toBoundaryParams) (Z := Z) (A := A') hL hX hXY
      (Y₁ ∩ ℓ.linkSupport) A'.form₁ (h𝒳.secondConfig 𝔫.toBoundaryParams hL ℓ.linkSupport Y₂ Y₃ Z A') hc
  have h := H hMc hϱ hL hS h𝔱 hsm W
    (hW ▸ inter_subset_inter_right (hsm.oldNbhd_oldOrder_three_subset_unionSites.trans hXY))
    (hsm.labelSeqOn_agreeIn_depth hL 𝔫 hXY)
    (hsm.hasOldLayers_labelSeqOn hL 𝔫 hXY)
    (Z := ℓ.thirdLink P.toOperationParams 𝒳 𝔫.toBoundaryParams Y₁ Z) (F := Z.oldField) hε hεc
    (hW ▸ hreg) (hW ▸ hcentre)
    (fun i hi b hb hbW ↦ h𝒳.thirdLink_data_apply_of_mem_bondsMeeting hL hX hXY hb hbW) haS hbox hϖ hϖc
    hdat (V := ℓ.toDomainSeq.linkData (Z.pairLabelData P.toOperationParams 𝒳 A' Y₁) A'.form₁
      (h𝒳.secondConfig 𝔫.toBoundaryParams hL ℓ.linkSupport Y₂ Y₃ Z A')) (hW ▸ hdef) hb₀ hb₀c
    (hW ▸ hrows) (hW ▸ hb) hT
  rw [hW] at h
  exact h

end CoreLean.WilsonLoop

end
