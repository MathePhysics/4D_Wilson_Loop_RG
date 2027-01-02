module

public import CoreLean.WilsonLoop.Core.InnerRegionGeometry
public import CoreLean.WilsonLoop.Core.LocalBoundaryField
public import CoreLean.WilsonLoop.Core.ThirdLinkSupport

@[expose] public section

/-!
# The boundary field in the treated components at a minimiser of the third link

Core, `lem:chain-boundary-fields`(i), at a bond of `𝖲_{m+1}` in a treated component: the boundary field of a minimiser of the sequence of the third link, formed on the part of `𝖸` in the treated components.

* `MinimiserConstants.IsMinimalOrbit.exists_innerRegion_field`: it is a holomorphic function of the configuration with the decay over the collar, and at real data it is the boundary field of the localised minimiser.
-/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices Blocks Cubes CubeGrid SmallFieldBlocks ChainBoundaryField

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-- **The boundary field at a bond in a treated component** (Core, `lem:chain-boundary-fields`(i), `eq:chain-boundary-field`). Let `Q` be a minimiser of the sequence localised to `Y₁` at data which are a move by at most `ε` of data regular with the constant `ε`. At a bond `b` of `𝖲_{m+1}` in the part `Y` of `𝖸` in the treated components and in `Y₁`, the boundary field of `Q` is the value at `Q` of a function `h`, which does not depend on `Q`; it is at most `Cεe^{-δM₂R_{m+1}}` and is holomorphic where `Q` is. At data with values in `G` it is in `𝔤`, and it is formed with the minimiser `U_𝖸` of `def:boundary-field`. -/
theorem MinimiserConstants.IsMinimalOrbit.exists_innerRegion_field [ConnectedSpace G.carrier] {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {Kd : BackgroundFieldNumbers} (hK : K.IsMinimalOrbit hr hG) (hS : HasSupportMovedMinimiser K hr hG Kd) :
    ∃ c C₀ δ ϱ : ℝ, 0 < c ∧ 0 ≤ C₀ ∧ 0 < δ ∧ ∀ ⦃eMc : ℕ⦄, L * K.R₂ * K.M₁ ≤ L ^ eMc → ϱ ≤ (L : ℝ) ^ eMc → ∀ ⦃C : CubeSystem⦄ ⦃𝔫 : StageNumbers C G⦄, 28 ≤ C.L → (C.L + 9) * C.M₂ ≤ C.M → 𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports →
      ∀ ⦃n : ℕ⦄ ⦃ℓ : Label C n⦄ (f : ℓ.Formation) (ρ : ℓ.RChoice) ⦃Y₁ : Finset (Site C.size)⦄, (C.grid (C.eM - 1 + n) (C.eM_sub_one_add_le ℓ.ord_le)).IsUnion Y₁ →
      (∀ X ∈ ρ.treated, ((C.pi n ℓ.ord_le).unionSites X ∩ Y₁).Nonempty → (C.pi n ℓ.ord_le).unionSites X ⊆ Y₁) → DistGE (C.L ^ (C.eM - 1 + n)) (ρ.region ∩ Y₁) Y₁ᶜ →
      ∀ ⦃ε : ℝ⦄, 0 ≤ ε → ε ≤ c → ∀ ⦃V₀ : Data G C.toScales⦄ ⦃Z : MinimiserCentre G C.toScales⦄, IsRegularData 𝔫.cubeTest.hr (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁) (Y₁ ∩ ℓ.linkSupport) V₀ ε →
      (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁).IsCentreAt 𝔫.cubeTest.hr 𝔫.cubeTest.hG (Y₁ ∩ ℓ.linkSupport) 𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v Kd ε V₀ Z →
      ∀ ⦃m : ℕ⦄, m + 1 ≤ n → ∀ (hm : m + 1 ≤ C.k) ⦃Y : Finset (Site C.size)⦄, Y = ℓ.boundaryRegion m ∩ ρ.region ∩ (Y₁ ∩ ℓ.linkSupport) →
      ∀ ⦃b : Fin 4 × Site (C.cellNum m)⦄, C.fineBond m (Nat.le_of_succ_le hm) b ∈ f.boundaryBonds (m + 1) → (C.cells m (Nat.le_of_succ_le hm)).centre b.2 ∈ Y →
      ∃ h : Config N C.size → Matrix (Fin N) (Fin N) ℂ, ∀ ⦃V : ComplexData N C.toScales⦄,
        (∀ i (hi : i ≤ C.k), G.IsMoveOn ((ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁).layerBonds i hi ∩ C.bondsWithin i hi (Y₁ ∩ ℓ.linkSupport)) (V₀.toComplex i) ε (V i)) →
        ∀ ⦃Q : Config N C.size⦄, Q = (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁).centredMinimiser 𝔫.toBoundaryParams.hG (Y₁ ∩ ℓ.linkSupport) Z V →
        ‖h Q‖ ≤ C₀ * ε * Real.exp (-(δ * (C.M₂ * C.R (m + 1)))) ∧
        (∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {P : E → Config N C.size} {x : E}, P x = Q → (∀ a ∈ bondsIn (Y₁ ∩ ℓ.linkSupport), AnalyticAt ℂ (fun z ↦ (P z a.1 a.2 : Matrix (Fin N) (Fin N) ℂ)) x) → AnalyticAt ℂ (fun z ↦ h (P z)) x) ∧
        ∀ V' : Data G C.toScales, (∀ i (hi : i ≤ C.k), ∀ a ∈ (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁).layerBonds i hi ∩ C.bondsWithin i hi (Y₁ ∩ ℓ.linkSupport), V i a.1 a.2 = V'.toComplex i a.1 a.2) →
          ∃ F : GField G C.size, Q = F.toConfig ∧ h Q ∈ G.lie ∧ h Q = boundaryValue 1 1 (fieldAverage C.toScales 𝔫.toBoundaryParams.hr m (Nat.le_of_succ_le hm) F b.1 b.2)
            (ℓ.toDomainSeq.localisedField 𝔫.toBoundaryParams.toBoundaryNumbers Y m hm (fieldAverage C.toScales 𝔫.toBoundaryParams.hr (m + 1) hm F) (fieldAverage C.toScales 𝔫.toBoundaryParams.hr m (Nat.le_of_succ_le hm) F) b.1 b.2) := by
  obtain ⟨c, C₀, δ, ϱ, hc, hC₀, hδ, H⟩ := hK.exists_localBoundaryField hS
  refine ⟨c, C₀, δ / 2, ϱ, hc, hC₀, half_pos hδ, ?_⟩
  intro eMc hMc hϱ C 𝔫 hL hM h𝔫 h𝔱 n ℓ f ρ Y₁ hYu hYX hYd ε hε hεc V₀ Z hV₀ hZ m hmn hm Y hY b hb hbY
  obtain rfl := h𝔫.L_eq
  obtain rfl := h𝔫.r_eq
  obtain rfl := h𝔫.eMc_eq
  have h𝔟 : 𝔫.toBoundaryParams.IsOfMinimiser K := ⟨h𝔫.cubeTest_eq, hMc⟩
  have he₂ : 𝔫.toBoundaryParams.eMc + 2 ≤ C.eM := 𝔫.toBoundaryParams.eMc_add_two_le
  have hgr : 𝔫.toBoundaryParams.eMc + 1 ≤ C.mT + C.k := by have h₁ := C.eM_le_mT; omega
  have hY₁ : (C.grid (𝔫.toBoundaryParams.eMc + 1) hgr).IsUnion Y₁ := hYu.of_dvd (Scales.grid_side_dvd _ _ (by omega))
  obtain ⟨W, hW⟩ := h𝔟.exists_support_labelSeqOn_linkSupport (ℓ := ℓ) hY₁
  have hpow : ϱ ≤ ((27 * C.L ^ 𝔫.toBoundaryParams.eMc : ℕ) : ℝ) := hϱ.trans (by exact_mod_cast Nat.le_mul_of_pos_left (C.L ^ 𝔫.toBoundaryParams.eMc) (by norm_num : 0 < 27))
  have hfit (D : DomainSeq C.toScales 𝔫.toBoundaryParams.eMc 𝔫.toBoundaryParams.heMc 27) : K.Fits D := h𝔫.fits le_rfl (by norm_num) D
  obtain ⟨D', hD'⟩ : ∃ D' : DomainSeq C.toScales 𝔫.toBoundaryParams.eMc 𝔫.toBoundaryParams.heMc 27, D' = ℓ.toDomainSeq.boundarySeq 𝔫.toBoundaryParams.toBoundaryNumbers Y m hm := ⟨_, rfl⟩
  obtain ⟨g₁, ⟨hg₂, g₂⟩, g₃, g₄, g₅, g₆, g₇, g₈⟩ := Label.Formation.innerRegion_geometry 𝔫.toBoundaryParams hL hM f ρ hYu hYX hYd hmn hm hY hD'
  obtain ⟨hbm, hbc, Sb, hSb, hdist⟩ := g₈ b hb hbY
  have hYsub : Y ⊆ Y₁ ∩ ℓ.linkSupport := by rw [hY]; exact Finset.inter_subset_right
  subst hD'
  have hM₁ : 0 < 𝔫.toBoundaryParams.M₁ := h𝔟.M₁_eq.symm ▸ K.M₁_pos
  obtain ⟨W', hW'⟩ : ∃ W' : (ℓ.toDomainSeq.boundarySeq 𝔫.toBoundaryParams.toBoundaryNumbers Y m hm).Support K.eM₁ h𝔟.eM₁_le K.R₂, W'.sites = Y :=
    ⟨DomainSeq.localisedSeqSupport (D := ℓ.toDomainSeq) (X := Y) (g₂.of_dvd (Scales.grid_side_dvd _ _ (h𝔟.eM₁_le_eMc.trans (Nat.le_succ _)))) (fun _ ↦ g₂) hM₁ h𝔟.R₂_mul_M₁_le, rfl⟩
  have hΩu : (C.cells (m + 1) hm).IsUnion (ℓ.Ω (m + 1)) := (ℓ.isUnion_Ω (m + 1) hmn).of_dvd (pow_dvd_pow C.L (Nat.le_add_left (m + 1) C.eM))
  rw [← hW, h𝔫.a₀v_eq, h𝔫.a₁v_eq] at hZ
  rw [← hW] at hV₀ hYsub
  have k₀ : W'.sites ⊆ W.sites := by rw [hW']; exact hYsub
  have k₁ : ∃ hg : 1 + (m + 1) ≤ C.mT + C.k, (C.grid (1 + (m + 1)) hg).IsUnion W'.sites := by rw [hW']; exact g₁
  have k₆ : ∀ x ∈ W'.sites, x ∈ (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁).Ω m ∧ x ∉ (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁).Ω (m + 2) ∧ (x ∈ ℓ.Ω (m + 1) ↔ x ∈ (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁).Ω (m + 1)) := by rw [hW']; exact g₆
  have k₇ : DistGE (C.L ^ (m + 1)) ((ℓ.Ω (m + 1) ∩ W'.sites) \ (ℓ.toDomainSeq.boundarySeq 𝔫.toBoundaryParams.toBoundaryNumbers Y m hm).Ω (m + 1)) (W'.sites \ ℓ.Ω (m + 1)) := by rw [hW']; exact g₇
  obtain ⟨Z', HZ⟩ := H C.two_le_mT (D := ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁) (D' := ℓ.toDomainSeq.boundarySeq 𝔫.toBoundaryParams.toBoundaryNumbers Y m hm) 𝔫.one_le_eMc (hfit _) hpow hMc le_rfl (hfit _) hpow hMc le_rfl
    W W' k₀ g₅ hm (Ω := ℓ.Ω (m + 1)) g₃ g₄ hΩu k₁ k₆ k₇ hε hεc (V₀ := V₀) (Z := Z) hV₀ hZ
  rw [hW, hW'] at HZ
  rw [hW] at hYsub
  refine ⟨fun Q ↦ localBoundary (ℓ.toDomainSeq.boundarySeq 𝔫.toBoundaryParams.toBoundaryNumbers Y m hm) hG Y Z' (mixedAverages (ℓ.Ω (m + 1)) hm Q) Q (Nat.le_of_succ_le hm) b, fun V hV Q hQ ↦ ?_⟩
  obtain ⟨p₁, p₂, p₃⟩ := HZ (V := V) hV (b := b) hbm hbc (Q := Q) hQ
  refine ⟨?_, fun {E} _ _ {P x} hP ha ↦ p₂ hP fun a haY ↦ ha a (bondsIn_mono hYsub haY), fun V' hV' ↦ ?_⟩
  · have h : ‖localBoundary (ℓ.toDomainSeq.boundarySeq 𝔫.toBoundaryParams.toBoundaryNumbers Y m hm) hG Y Z' (mixedAverages (ℓ.Ω (m + 1)) hm Q) Q (Nat.le_of_succ_le hm) b‖ ≤ C₀ * ε * Real.exp (-(δ / 2 * ((C.M₂ * C.R (m + 1) : ℕ) : ℝ))) :=
      p₁ (Sb := Sb) (d := ((C.M₂ * C.R (m + 1) : ℕ) : ℝ)) hSb hdist
    rwa [Nat.cast_mul] at h
  · obtain ⟨F, hF, hl, hv⟩ := p₃ V' hV'
    refine ⟨F, hF, hl, (hv (ℓ.toDomainSeq.boundaryData 𝔫.toBoundaryParams.toBoundaryNumbers m hm (fieldAverage C.toScales 𝔫.toBoundaryParams.hr (m + 1) hm F) (fieldAverage C.toScales 𝔫.toBoundaryParams.hr m (Nat.le_of_succ_le hm) F)).background).trans ?_⟩
    have hyp := h𝔟.minimiserHyp hK le_rfl (ℓ.toDomainSeq.boundarySeq 𝔫.toBoundaryParams.toBoundaryNumbers Y m hm) W'
    rw [hW'] at hyp
    have e := hyp.toMinimiserUniquenessHyp.localisedMinimiser_eq_axialMinimiser (fieldAverage C.toScales 𝔫.toBoundaryParams.hr (m + 1) hm F) (fieldAverage C.toScales 𝔫.toBoundaryParams.hr m (Nat.le_of_succ_le hm) F)
    have h𝔱' : 𝔫.toBoundaryParams.toBoundaryNumbers.𝔱 = TransportRule.mean C.toScales hr hG := h𝔱
    have ha₀ : 𝔫.toBoundaryParams.toBoundaryNumbers.a₀v = K.a₀v := h𝔟.a₀v_eq
    have ha₁ : 𝔫.toBoundaryParams.toBoundaryNumbers.a₁v = K.a₁v := h𝔟.a₁v_eq
    rw [ha₀, ha₁, h𝔱'] at e
    rw [DomainSeq.localisedField, e]
    rfl

end CoreLean.WilsonLoop

end
