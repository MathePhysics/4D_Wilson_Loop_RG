module

public import CoreLean.WilsonLoop.Core.OuterOperationCollars
public import CoreLean.WilsonLoop.Core.OuterOperationParameters
public import CoreLean.WilsonLoop.Core.ChainSecondExists

/-!
# The second configuration on the outer reading set

Core, `def:chain-fields` and `prop:third-configuration`. The boundary
factor of the second link is one at the centres read by the family.
The real part of the transformation comes from the reference gauges
of the boxes and is independent of the three link parameters.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.Label.TermPieceChain

open Blocks Cubes SmallFieldBlocks SequenceIndex

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {A : TermPieceChain ℓ G P 𝒳}
  {D : ℓ.ChainDomains}

/-- The first enlargement on the coarse grid places the second boundary
bonds outside the reading set (`def:term-pieces`(i)). -/
theorem outerStageBoundary (hs : A.IsPieceStage D) {x : Site C.size}
    (hx : x ∈ A.outerReadingSet) :
    ∀ w ∉ (C.pi n ℓ.ord_le).unionSites D.Y₂,
      6 * (C.L ^ A.𝔫.toBoundaryParams.eMc * C.L ^ n) + 3 * C.L ^ n < dinf x w := by
  let π := C.pi n ℓ.ord_le
  let B := pieceBase (fun X : 𝒳 ↦ X.val) A.D
  have hsub : π.enlargeSites 1 (π.unionSites B) ⊆ π.unionSites D.Y₂ := by
    obtain ⟨σ, k, rfl⟩ : ∃ σ k, D = A.pieceStages σ k := hs
    rw [π.enlargeSites_unionSites, enlargeIter_one]
    apply CubeGrid.unionSites_mono (g := π)
    simp only [pieceStages]
    split
    · exact enlarge_pieceDomain_subset (X := fun X : 𝒳 ↦ X.val) (D := A.D) (σ := σ) 0
    · exact subset_univ _
  have hm : 1 ≤ C.L ^ A.𝔫.toBoundaryParams.eMc := Nat.one_le_pow _ _ C.L_pos
  have hm2 : 2 ≤ C.L ^ A.𝔫.toBoundaryParams.eMc :=
    (show 2 ≤ C.L from le_trans (by norm_num) A.hL).trans ((pow_one C.L).symm.le.trans (Nat.pow_le_pow_right C.L_pos A.𝔫.one_le_eMc))
  have hside : 6 * (C.L ^ A.𝔫.toBoundaryParams.eMc * C.L ^ n) + 8 * C.L ^ n ≤ π.side := by
    rw [← mul_assoc, ← add_mul]
    exact (Nat.mul_le_mul_right _ (show 6 * C.L ^ A.𝔫.toBoundaryParams.eMc + 8 ≤
      12 * C.L ^ A.𝔫.toBoundaryParams.eMc by omega)).trans
      (A.𝔫.toBoundaryParams.twelve_mul_le_pi_side A.hL ℓ.ord_le)
  intro w hw
  by_contra! hd
  apply hw
  apply hsub
  obtain ⟨i, hi, z, hz, -, -, hxz⟩ := (mem_readingNbhd.1 (mem_sdiff.1 hx).1).1
  have hin : C.L ^ i ≤ C.L ^ n := Nat.pow_le_pow_right C.L_pos hi
  have h1 : 1 ≤ C.L ^ n := Nat.one_le_pow _ _ C.L_pos
  refine π.siteNbhd_subset_enlargeSites 1 (π.unionSites B) (mem_siteNbhd.2 ⟨z, hz, ?_⟩)
  rw [mul_one]
  rw [dinf_comm] at hd
  exact ((dinf_triangle w x z).trans (Nat.add_le_add hd hxz)).trans (le_trans (by omega) hside)

/-- At the output of `MinimiserConstants.exists_isSecondConfig`, the flow
has the base and sources of the second link. Its real gauge is the
reference transformation evaluated at the localised block centres.
The remaining factor has the bound of `prop:second-configuration`(iii). -/
theorem IsPieceGeometry.outerStageSecond (hg : A.IsPieceGeometry) (hs : A.IsPieceStage D)
    (u : A.TermPiecePoint) (s : Fin 3 → (C.pi n ℓ.ord_le).Idx → ℂ)
    {ν : FlowNumbers} {Zr : MinimiserCentre G C.toScales}
    {Cfl Cl er C₂₈ ϑcol ϑf ϑ cg t τ₀ ς : ℝ} {Cβ : ℝ → ℝ} {B : FlowBase N C.toScales}
    {𝔄 A₀ y₃ y₂ 𝒜 : Form1 N C.size}
    {h₀ : Finset (C.pi n ℓ.ord_le).Idx → GaugeTransform G.carrier (C.cellNum n)}
    {v u₀ k₃ h υ g₂ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    {θ χ₂ : Site C.size → ℝ} {J : LinkArgument N C.toScales}
    {E : LayerValues (Matrix (Fin N) (Fin N) ℂ) C.toScales} :
    let π := C.pi n ℓ.ord_le
    let b := A.𝔫.toBoundaryParams
    let Y₂ := π.unionSites D.Y₂
    let Z := A.centre.chainOf 𝒳 u.f
    let 𝔖 := A.h𝒳.secondSetting b A.hL Y₂
    let V := SupportField.restrict 𝔖.X Z.base
    let I : FlowArgument N C.toScales := ⟨J.toFlowBase, 𝒜, E⟩
    let k₂ := fun x ↦ h (bc 𝔖.D'.toDomSeq x) * υ (bc 𝔖.D'.toDomSeq x) * (g₂ x)⁻¹
    let q := fun x ↦ A.h𝒳.secondReference (P := P) b A.hL (π.unionSites D.Y₃) h₀ v
      (bc 𝔖.D'.toDomSeq x)
    A.h𝒳.IsSecondOutput (P := P) A.hL A.𝔫 ν D.Y₃ D.Y₂ Zr Z ℓ.linkSupport
      Cfl Cl er C₂₈ ϑcol ϑf ϑ cg Cβ t τ₀ ς B 𝔄 (u.outerPieceArguments D s)
      h₀ v A₀ θ u₀ y₃ k₃ χ₂ J h 𝒜 E υ y₂ g₂ k₂ →
    𝔖.IsCollarFlow A.𝔫.cubeTest.hG ν Cfl cg Cβ V Zr t τ₀ I y₂ g₂ ∧
    𝔖.IsFlowBase A.𝔫.cubeTest.hG ν V Zr τ₀ I.toFlowBase ∧
    𝔖.IsFlowSource ν.rate ϑcol V I.move I.exponent ∧
    EqOnBondsIn (A.Y₁ ∩ (ℓ.chainOuterRegion P.toOperationParams 𝒳 ∩ ℓ.linkSupport))
      (u.pieceSecond D s) ((expMul (C.spacing 0 : ℂ) y₂ I.config).gauge k₂) ∧
    (∀ x, q x ∈ G.carrier) ∧
    ∀ x ∈ A.outerReadingSet, ∃ e ∈ G.complexified,
      ‖(e : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ C₂₈ * ς ∧ k₂ x = e * q x * (g₂ x)⁻¹ := by
  intro π b Y₂ Z 𝔖 V I k₂ q H
  have hY : A.Y₁ ⊆ Y₂ := (hg.outerStageDomains (D := D) hs).2.1
  have hT : A.Y₁ ∩ (ℓ.chainOuterRegion P.toOperationParams 𝒳 ∩ ℓ.linkSupport) ⊆ 𝔖.Y :=
    fun _ hz ↦ mem_inter.2 ⟨mem_sdiff.2 ⟨hY (mem_inter.1 hz).1,
      mem_compl.1 (mem_inter.1 (mem_inter.1 hz).2).1⟩, (mem_inter.1 (mem_inter.1 hz).2).2⟩
  refine ⟨H.collarFlow, H.chainLink.isFlowArgument.isFlowBase,
    H.chainLink.isFlowArgument.isFlowSource, fun a ha ↦
      H.secondConfig.eq_gauge a (bondsIn_mono hT ha),
    fun x ↦ H.source.reference_mem (bc 𝔖.D'.toDomSeq x), ?_⟩
  intro x hx
  have hfar : ∀ w ∉ Y₂, 6 * (C.L ^ b.eMc * C.L ^ n) + 3 * C.L ^ n < dinf x w :=
    outerStageBoundary (A := A) (D := D) (x := x) hs hx
  have hxy : x ∈ 𝔖.Y :=
    (hg.outerStageMargins (D := D) hs x hx).2.1 x (by simp [Transports.d1_self])
  have hbc : bc 𝔖.D'.toDomSeq x ∈ (C.pi n ℓ.ord_le).unionSites D.Y₂ ∩ (ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳) :=
    AreSmallOld.bc_secondSetting_mem (P := P) (h𝒳 := A.h𝒳) (𝔫 := A.𝔫) (hL := A.hL)
      (Y₂ := D.Y₂) (x := x) hxy
  have htop : 𝔖.D'.Ω (n + 1) = ∅ := by
    change (A.h𝒳.outerSeqOn b A.hL Y₂).Ω (n + 1) = ∅
    rw [AreSmallOld.outerSeqOn, DomainSeq.localisedSeq_Ω_of_lt (Nat.lt_succ_self n)]
  have hsc : 𝔖.D'.toDomSeq.sc x ≤ n := DomainSeq.sc_le_of_notMem (D := 𝔖.D')
    (i := n) (x := x) (by rw [htop]; exact notMem_empty _)
  have hdc : dinf x (bc 𝔖.D'.toDomSeq x) ≤ C.L ^ n :=
    (dinf_bc_lt 𝔖.D'.toDomSeq x).le.trans (Nat.pow_le_pow_right C.L_pos hsc)
  have hυ : υ (bc 𝔖.D'.toDomSeq x) = 1 := by
    refine H.chainLink.factor_eq_one x hxy ?_
    intro i hi a ha
    have hin : i ≤ n := DomainSeq.le_of_mem_layerBonds (D := 𝔖.D') (j := n)
      (i := i) (hi := hi) (b := a) htop (mem_sdiff.1 (mem_inter.1 ha).1).1
    have hf : bc 𝔖.D'.toDomSeq x ∉ C.bondCells hi a := by
      intro hc
      have hne (y : Site (C.cellNum i)) (hy : y = a.2 ∨ y = a.2 + unit _ a.1) :
          (C.cells i hi).centre y ∉ 𝔖.boundarySites n Y₂ := by
        intro hy'
        obtain ⟨w, hw, hw'⟩ : ∃ w ∈ Y₂ᶜ, dinf ((C.cells i hi).centre y) w ≤
            6 * C.L ^ b.eMc * C.L ^ n := mem_siteNbhd.1 (mem_inter.1 hy').2
        have hdist : dinf (bc 𝔖.D'.toDomSeq x) ((C.cells i hi).centre y) ≤
            (C.L ^ i - 1) / 2 + C.L ^ i :=
          C.toScales.dinf_centre_le_of_mem_bondCells (i := i) (hi := hi)
            (b := a) (x := bc 𝔖.D'.toDomSeq x) (y := y) hc hy
        have hle : C.L ^ i ≤ C.L ^ n := Nat.pow_le_pow_right C.L_pos hin
        have htri : dinf x w ≤ C.L ^ n + ((C.L ^ i - 1) / 2 + C.L ^ i +
            6 * C.L ^ b.eMc * C.L ^ n) :=
          (dinf_triangle x (bc 𝔖.D'.toDomSeq x) w).trans (Nat.add_le_add hdc
            ((dinf_triangle _ ((C.cells i hi).centre y) _).trans (Nat.add_le_add hdist hw')))
        apply (hfar w (mem_compl.1 hw)).not_ge
        rw [mul_assoc] at htri
        omega
      exact (Scales.mem_bondsMeeting (S := C.toScales) (j := i) (hj := hi)
        (b := a) (Ω := 𝔖.boundarySites n Y₂)).1 (mem_inter.1 ha).2 |>.elim
          (hne _ (.inl rfl)) (hne _ (.inr rfl))
    exact ⟨fun he ↦ hf (he ▸ C.centre_mem_bondCells_left hi a),
      fun he ↦ hf (he ▸ C.centre_mem_bondCells_right hi a)⟩
  obtain ⟨w, hw, hn, he⟩ : ∃ w ∈ G.complexified,
      ‖(w : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ C₂₈ * ς ∧ h (bc 𝔖.D'.toDomSeq x) = w * q x :=
    H.source.transform _ hbc
  refine ⟨w, hw, hn, ?_⟩
  unfold k₂
  rw [hυ, mul_one, he]

end CoreLean.WilsonLoop.Label.TermPieceChain

end
