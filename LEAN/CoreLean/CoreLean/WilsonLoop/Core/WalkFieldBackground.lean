module

public import CoreLean.WilsonLoop.Core.ComponentField
public import CoreLean.WilsonLoop.Core.ComponentWalkQuad
public import CoreLean.WilsonLoop.Core.TransportedGauge
public import CoreLean.WilsonLoop.Core.StepFieldsAgree
public import CoreLean.WilsonLoop.Core.RemainderBackground

@[expose] public section

/-!
# The walk fields of a component are those of the background

Core, `def:component-weight`(iii), (v): "For a configuration `𝐔` in the place of the background, `U_ι(𝐔)` is the configuration of (iii) for the fields
`V_{n+1} = M^{n+1}(𝐔)` and `V_n = M^n(𝐔)` on the bonds of the layers"; "at the background … `𝔨_𝒳(U_{n+1}) = 𝔨_𝒳`". The field `U_ι` of a component is formed
with the fields of the label in the component (`CoreTerm.compWalkField`); for a walk which stays near the component it is that of the averages of the
background (`DomainSeq.walkField`).

* `transportedData_congr_on`: the data with the transport factor read the fields on the bonds of the layers.
* `MinimiserConstants.IsMinimalOrbit.boundarySeq`: `thm:minimiser` for the localised sequence of a union of blocks.
* `DomainSeq.transportedMinimiser_congr`: the localised minimal configuration reads the fields on the bonds of the layers in the support.
* `CoreTerm.compWalkField_eq_walkField`: the walk fields of a component.
-/

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {S : Scales} {n : ℕ} {hn : n + 1 ≤ S.k}

/-- **The data with the transport factor in a union of cells of `T^{(n+1)}`** read there `V_{n+1}` on the bonds with an end in `Ω` and `V_n` on the bonds
with no end in `Ω`. -/
theorem transportedData_congr_on {hr : G.IsLogRadius r} (𝔱 : TransportRule G S) {Ω Z : Finset (Site S.size)} (hZ : (S.cells (n + 1) hn).IsUnion Z)
    (hΩ : (S.cells (n + 1) hn).IsUnion Ω) {V₁ V₁' : GField G (S.cellNum (n + 1))} {V₀ V₀' : GField G (S.cellNum n)}
    (h₁ : ∀ b ∈ S.bondsMeeting (n + 1) hn Ω, (S.cells (n + 1) hn).centre b.2 ∈ Z → (S.cells (n + 1) hn).centre (b.2 + unit _ b.1) ∈ Z →
      V₁ b.1 b.2 = V₁' b.1 b.2)
    (h₀ : ∀ b ∉ S.bondsMeeting n (Nat.le_of_succ_le hn) Ω, (S.cells n (Nat.le_of_succ_le hn)).centre b.2 ∈ Z →
      (S.cells n (Nat.le_of_succ_le hn)).centre (b.2 + unit _ b.1) ∈ Z → V₀ b.1 b.2 = V₀' b.1 b.2) :
    (transportedData S hr 𝔱 Ω n hn V₁ V₀).EqOnBondsUpTo (n + 1) Z (transportedData S hr 𝔱 Ω n hn V₁' V₀') := by
  have hnk := Nat.le_of_succ_le hn
  have h1 : EqOnBondsIn (n := S.cellNum n) ((S.cells n hnk).pointsIn (Z \ Ω)) V₀ V₀' := fun b hb => by
    have h2 := mem_sdiff.1 (CubeGrid.mem_pointsIn.1 (mem_bondsIn.1 hb).1)
    have h3 := mem_sdiff.1 (CubeGrid.mem_pointsIn.1 (mem_bondsIn.1 hb).2)
    exact h₀ b (fun h4 => (Scales.mem_bondsMeeting.1 h4).elim h2.2 h3.2) h2.1 h3.1
  have hout : ∀ z ∈ Z, outerTransport 𝔱 Ω n hn V₀ z = outerTransport 𝔱 Ω n hn V₀' z := fun z hz => by
    unfold outerTransport
    split_ifs with hzΩ
    · rfl
    · refine 𝔱.transport_congr n hn _ _ _ (EqOnBondsIn.eqOnBlock hn h1 fun v hv => CubeGrid.mem_pointsIn.2 ?_)
      have h2 := (CubeGrid.mem_children.1 hv).trans (CubeGrid.parent_cubeOf (Scales.grid_side_dvd _ _ n.le_succ) z)
      exact (hZ.sdiff hΩ) z (mem_sdiff.2 ⟨hz, hzΩ⟩) (CubeGrid.mem_sites.2 ((CubeGrid.cubeOf_centre_eq_parent (Scales.grid_side_dvd _ _ n.le_succ) v).trans h2))
  have hmix := Data.eqOnBondsUpTo_iff.1 (mixedData_congr_on (hr := hr) hZ hΩ h₁ h₀)
  refine Data.eqOnBondsUpTo_iff.2 fun i hi hin b hb => ?_
  have h2 := hmix i hi hin b hb
  obtain ⟨μ, y⟩ := b
  by_cases hm : (μ, y) ∈ S.bondsMeeting i hi Ω
  · refine (transportedData_of_mem hi hm).trans (Eq.trans ?_ (transportedData_of_mem hi hm).symm)
    exact congrArg₂ (· * ·) (congrArg₂ (fun p q : G.carrier => p⁻¹ * q) (hout _ (CubeGrid.mem_pointsIn.1 (mem_bondsIn.1 hb).1)) h2)
      (hout _ (CubeGrid.mem_pointsIn.1 (mem_bondsIn.1 hb).2))
  · exact (transportedData_of_notMem hi hm).trans (h2.trans (transportedData_of_notMem hi hm).symm)

namespace DomainSeq

variable {e : ℕ} {he : e ≤ S.mT} {R : ℕ} {D : DomainSeq S e he R} {P : BoundaryNumbers G S e R} {Y : Finset (Site S.size)}

/-- **The localised minimal configuration reads the fields on the bonds of the layers in the support**. -/
theorem transportedMinimiser_congr [NeZero N] (hRM : 2 * S.L ≤ 27 * S.L ^ P.eMc) (hWL : (D.boundarySeq P Y n hn).ContainsLayerBlocks Y)
    (hW : (D.boundarySeq P Y n hn).ContainsΩOneBonds Y) {B₃ : ℝ} (hM : MinimalOrbit P.hr (D.boundarySeq P Y n hn) Y P.hG P.a₀v P.a₁v B₃) (ha₁ : 0 ≤ P.a₁v)
    (ha₀ : 0 ≤ P.a₀v) (hc : P.a₀v ≤ regAvgSmallConst G P.r S.L) (hY : (S.cells (n + 1) hn).IsUnion Y) (hΩ1 : (D.boundarySeq P Y n hn).Ω 1 ⊆ Y)
    (hΩ2 : (D.boundarySeq P Y n hn).Ω (n + 2) = ∅) {V₁ V₁' : GField G (S.cellNum (n + 1))} {V₀ V₀' : GField G (S.cellNum n)}
    (h₁ : ∀ b ∈ S.bondsMeeting (n + 1) hn (D.Ω (n + 1)), (S.cells (n + 1) hn).centre b.2 ∈ Y → (S.cells (n + 1) hn).centre (b.2 + unit _ b.1) ∈ Y →
      V₁ b.1 b.2 = V₁' b.1 b.2)
    (h₀ : ∀ b ∉ S.bondsMeeting n (Nat.le_of_succ_le hn) (D.Ω (n + 1)), (S.cells n (Nat.le_of_succ_le hn)).centre b.2 ∈ Y →
      (S.cells n (Nat.le_of_succ_le hn)).centre (b.2 + unit _ b.1) ∈ Y → V₀ b.1 b.2 = V₀' b.1 b.2) :
    D.transportedMinimiser P Y n hn V₁ V₀ = D.transportedMinimiser P Y n hn V₁' V₀' := by
  rw [transportedMinimiser_eq_axialMinimiser hRM hWL hW hM ha₁ ha₀ hc, transportedMinimiser_eq_axialMinimiser hRM hWL hW hM ha₁ ha₀ hc]
  exact (transportedData_congr_on P.𝔱 hY (D.isUnion_cells hn) h₁ h₀).axialMinimiser_eq hn hY hΩ1 hΩ2

end DomainSeq

/-- **`thm:minimiser` for the localised sequence of a union `Y` of blocks of the size `M_c a_{n+1}`** (Core, `def:localised-sequence`, `thm:support`), with
`R₂ M₁ ≤ M_c`: `Y` is a support of its sequence. -/
theorem MinimiserConstants.IsMinimalOrbit.boundarySeq [NeZero N] {L : ℕ} {hr : G.IsLogRadius r} {hG : G.LieInput} {K : MinimiserConstants G r L} (hK : K.IsMinimalOrbit hr hG)
    (hSL : S.L = L) {e : ℕ} {he : e ≤ S.mT} {R : ℕ} (D : DomainSeq S e he R) {P : BoundaryNumbers G S e R} (hPr : P.r = r)
    (hPa₀ : P.a₀v = K.a₀v) (hPa₁ : P.a₁v = K.a₁v) (hM₁ : 0 < P.M₁) (heM₁ : K.eM₁ ≤ S.mT + S.k) (hMc : K.R₂ * S.L ^ K.eM₁ ≤ S.L ^ P.eMc)
    (hT : 10 * L ^ K.eM₁ < S.L ^ S.mT) (hKe : K.eM₁ ≤ P.eMc) (hR2 : 2 ≤ K.R₂ * S.L ^ K.eM₁) {Y : Finset (Site S.size)} {hg : P.eMc + (n + 1) ≤ S.mT + S.k}
    (hY : (S.grid (P.eMc + (n + 1)) hg).IsUnion Y) (hRM : 2 * S.L ≤ 27 * S.L ^ P.eMc) :
    (D.boundarySeq P Y n hn).ContainsLayerBlocks Y ∧ (D.boundarySeq P Y n hn).ContainsΩOneBonds Y ∧ (D.boundarySeq P Y n hn).Ω 1 ⊆ Y ∧
      MinimalOrbit P.hr (D.boundarySeq P Y n hn) Y P.hG P.a₀v P.a₁v K.B₃ := by
  obtain ⟨r', hr', hG', 𝔱, eMc, he', hle, hR, M', a, b⟩ := P
  dsimp only at hPr hPa₀ hPa₁ hM₁ hMc hKe hY hRM hg
  subst hSL
  obtain rfl := hPr.symm
  obtain rfl := hPa₀.symm
  obtain rfl := hPa₁.symm
  have hgr : eMc + 1 ≤ S.mT + S.k := by omega
  have hYu' : (S.grid (eMc + 1) hgr).IsUnion Y := hY.of_dvd (Scales.grid_side_dvd _ _ (by omega))
  let WK : (D.boundarySeq ⟨r, hr', hG', 𝔱, eMc, he', hle, hR, M', K.a₀v, K.a₁v⟩ Y n hn).Support K.eM₁ heM₁ K.R₂ :=
    DomainSeq.localisedSeqSupport (D := D) (heMc_le := hle) (hR := hR) (hYu'.of_dvd (Scales.grid_side_dvd _ _ (by omega))) (fun _ => hYu') hM₁ hMc
  have hR₂ : 0 < K.R₂ := Nat.pos_of_ne_zero fun h => by
    rw [h, zero_mul] at hR2
    omega
  exact ⟨WK.containsLayerBlocks hRM hR2, WK.containsΩOneBonds hR₂, WK.Ω_one_subset,
    hK _ ⟨rfl, hKe, hMc.trans (Nat.le_mul_of_pos_left _ (by norm_num)), hT⟩ heM₁ WK⟩

/-! ### The walk fields of a component -/

section Component

open HistoryTests
open Lattices Blocks SeqDom SequenceAverages SequenceIndex MultiscaleAverages RetainedGauge RetainedUnit RetainedSmallField WalkBridge WalkLocal PartitionUnity WalkFamilies

variable {C : CubeSystem} {H : HistoryTests C G} {eM₁ R₂ : ℕ} {n : ℕ} {ℓ : Label C n} {hk : n < C.k} {σ : ℓ.StepChoice hk} (S : H.BoundaryChangeStep eM₁ R₂ σ)
  {mw : ℕ} {hmw : mw ≤ (oldSeq S.seqDom n).mM} {hC : RetainedBaseCells (oldSeq S.seqDom n) mw}

/-- A site of the support of a walk which stays in `𝒳_Ω^{[m]}` lies within `m + 2` sides of a cube of `π_{n+1}` of a site of `𝒳 ∩ Ω_{n+1}`. -/
theorem HistoryTests.BoundaryChangeStep.exists_dinf_lt_of_mem_walkSupport {m : ℕ} {X : S.Comp}
    {Xw : Set (Site (SequenceAverages.N0 (walkSeq S.seqDom n mw hmw hC)))} (hX : Xw ⊆ S.compRegion m X) (hg : C.eM + n ≤ C.mT + C.k) {z : Site C.size}
    (hz : z ∈ (ℓ.step σ S.hLR).toDomainSeq.walkSupport hg Xw) :
    ∃ w ∈ (C.r (n + 1) hk).unionSites (σ.region : Finset _), (C.r (n + 1) hk).cubeOf w ∈ X ∧ dinf w z < (m + 2) * (C.pi (n + 1) hk).side := by
  classical
  obtain ⟨c, hc, hcz⟩ := Cubes.mem_enlarge.1 (mem_unionSites.1 hz)
  obtain ⟨-, y, hy, rfl⟩ := Finset.mem_filter.1 hc
  obtain ⟨y', hy', he⟩ := hX hy
  obtain rfl := Site.cast_injective _ he
  obtain ⟨c, hc, hcy⟩ := Cubes.mem_enlargeIter.1 (mem_unionSites.1 hy')
  obtain ⟨-, w, hw, hwX, rfl⟩ := Finset.mem_filter.1 hc
  have h1 := dinf_lt_of_near hcz
  have h2 := dinf_lt_of_near hcy
  have h3 := dinf_triangle w y' z
  have h4 : ((C.toScales.grid (C.eM + n) hg).side : ℕ) = C.M * C.L ^ n := by rw [Scales.grid_side, pow_add]; rfl
  have h5 : 3 * (C.M * C.L ^ n) ≤ C.M * C.L ^ (n + 1) := (Nat.mul_le_mul_right _ C.three_le_L).trans_eq (by ring)
  rw [h4] at h1
  rw [C.pi_side] at h2
  refine ⟨w, hw, hwX, ?_⟩
  rw [C.pi_side]
  have h7 : (m + 2) * (C.M * C.L ^ (n + 1)) = (m + 1) * (C.M * C.L ^ (n + 1)) + C.M * C.L ^ (n + 1) := Nat.succ_mul _ _
  omega

/-- **The supports of the walks which stay in `𝒳_Ω^{[m]}` lie in the outer region of the step**, so that they lie in the support of the step. -/
theorem HistoryTests.BoundaryChangeStep.walkSupport_subset_outerRegion {m : ℕ} (hm : m + 2 ≤ C.R (n + 1)) {X : S.Comp}
    {Xw : Set (Site (SequenceAverages.N0 (walkSeq S.seqDom n mw hmw hC)))} (hX : Xw ⊆ S.compRegion m X) (hg : C.eM + n ≤ C.mT + C.k) :
    (ℓ.step σ S.hLR).toDomainSeq.walkSupport hg Xw ⊆ (ℓ.step σ S.hLR).outerRegion n := fun z hz => by
  obtain ⟨w, hw, -, h1⟩ := S.exists_dinf_lt_of_mem_walkSupport hX hg hz
  have h6 : (m + 2) * (C.pi (n + 1) hk).side ≤ 1 * (C.r (n + 1) hk).side :=
    (Nat.mul_le_mul_right _ hm).trans_eq (by rw [C.r_side, C.pi_side]; ring)
  have h8 : (C.r (n + 1) hk).cubeOf z ∈ Cubes.enlarge (σ.region : Finset _) :=
    Cubes.mem_enlarge.2 ⟨_, mem_unionSites.1 hw, near_of_dinf_le_mul_side (h1.le.trans h6)⟩
  rw [Label.outerRegion_step, Label.stepOuter]
  split_ifs with h0
  · exact mem_unionSites.2 (by rwa [Cubes.enlargeIter_one])
  · obtain ⟨P, -, Q, -, h9⟩ := Label.mem_newRegions.1 σ.region.2
    rw [← h9] at h8
    exact ℓ.unionSites_enlarge_newΩ_subset_Λ hk (mem_unionSites.2 h8)

end Component

namespace CoreTerm

open DensityTerm.ComponentForm HistoryTests
open Lattices Blocks SeqDom SequenceAverages SequenceIndex MultiscaleAverages RetainedGauge RetainedUnit RetainedSmallField WalkBridge WalkLocal PartitionUnity WalkFamilies

variable [NeZero N] {C : CubeSystem} {n : ℕ} {t : CoreTerm C G n} {c : DensityConstants C G} {f : t.ComponentForm} {r : ℝ} {L : ℕ} {O : OldTestsConstants}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ} {hk : n < C.k}
  {T : c.historyTests.StepIdentitySetting O K hr hG eMc t.label hk} {Ω : t.label.newRegions hk} {R : Finset (C.s (n + 1) hk).Idx}
  {Λ : Finset (C.r (n + 1) hk).Idx} (hT : T.HasReferenceFamilies) {φ : f.Fields} {v : t.label.stepOutBonds Ω → G.carrier}
  {w : (t.label.stepCoordinateSets T.hLR Ω).coarse → G.carrier}
  {mw : ℕ} {hmw : mw ≤ (oldSeq (refStep T Ω R Λ).seqDom n).mM} {hC : RetainedBaseCells (oldSeq (refStep T Ω R Λ).seqDom n) mw}

/-- **The field `U_ι` of a component is that of the averages of the background** (Core, `def:component-weight`(iii), (v)), or of a gauge field which agrees with it on the support, for a walk which stays in
`𝒳_Ω^{[m]}`, `2(m + 2) ≤ R_{n+1}`. -/
theorem compWalkField_eq_walkField (hw : w ∈ (T.componentFibre hT f φ).regularSet Ω v) {B : BoundaryChangeConstants}
    (hB : B.LocalisedFieldClose O c.historyTests K.eM₁ K.R₂) (hS : (fibreStepAt R Λ hT φ v w).Hyp B O) {Fb : GField G C.size}
    (hF : ∀ μ x, x ∈ (fibreStepAt R Λ hT φ v w).W.sites → x + unit _ μ ∈ (fibreStepAt R Λ hT φ v w).W.sites → Fb μ x = (fibreStepAt R Λ hT φ v w).background μ x)
    {X : Finset (C.pi (n + 1) (stepLabel T Ω R Λ).ord_le).Idx} (hX : X ∈ (stepLabel T Ω R Λ).largeComponents) {m : ℕ} (hm : 2 * (m + 2) ≤ C.R (n + 1))
    {Xw : Set (Site (SequenceAverages.N0 (walkSeq (refStep T Ω R Λ).seqDom n mw hmw hC)))} (hXw : Xw ⊆ outerRegion T Ω R Λ m X) :
    (compWalkField T Ω R Λ X (newFieldAt T φ v w) φ v Xw).toConfig =
      (stepLabel T Ω R Λ).toDomainSeq.walkField T.minimiserSetting.boundaryParams.toBoundaryNumbers hk (C.eM_add_le hk)
        Fb Xw := by
  set Y := (stepLabel T Ω R Λ).toDomainSeq.walkSupport (C.eM_add_le hk) Xw with hYdef
  have hs := T.minimiserSetting
  have hPe : T.minimiserSetting.boundaryParams.eMc = eMc := congrArg CubeTestParams.eMc hs.cubeTest_eq
  have hPr : T.minimiserSetting.boundaryParams.r = r := congrArg CubeTestParams.r hs.cubeTest_eq
  have hPa₀ : T.minimiserSetting.boundaryParams.a₀v = K.a₀v := congrArg CubeTestParams.a₀v hs.cubeTest_eq
  have hPa₁ : T.minimiserSetting.boundaryParams.a₁v = K.a₁v := congrArg CubeTestParams.a₁v hs.cubeTest_eq
  have hPM : T.minimiserSetting.boundaryParams.M₁ = K.M₁ := congrArg CubeTestParams.M₁ hs.cubeTest_eq
  have hside : (C.r (n + 1) hk).side = C.R (n + 1) * (C.pi (n + 1) hk).side := by rw [C.r_side, C.pi_side]; ring
  -- a site of the support of the walk is near a site of the component in `Ω_{n+1}`
  have hnear : ∀ {z}, z ∈ Y → ∃ x ∈ (C.pi (n + 1) (stepLabel T Ω R Λ).ord_le).unionSites X, 2 * dinf z x ≤ (C.r (n + 1) hk).side := fun {z} hz => by
    obtain ⟨x, -, hx, h1⟩ := (refStep T Ω R Λ).exists_dinf_lt_of_mem_walkSupport hXw (C.eM_add_le hk) hz
    refine ⟨x, ?_, ?_⟩
    · rw [← Label.unionSites_compCubes hX]
      exact mem_unionSites.2 hx
    · rw [hside, dinf_comm]
      exact (Nat.mul_le_mul_left 2 h1.le).trans (by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ hm)
  have hYW : ∀ {z}, z ∈ Y → z ∈ (fibreStepAt R Λ hT φ v w).W.sites := fun hz =>
    (Label.outerRegion_step_eq_boundaryHull _ _).trans_subset hS.boundaryHull_subset
      ((refStep T Ω R Λ).walkSupport_subset_outerRegion (by omega) hXw (C.eM_add_le hk) hz)
  have hYu : (C.toScales.grid (C.eM + n) (C.eM_add_le hk)).IsUnion Y := isUnion_unionSites _
  have heMc : T.minimiserSetting.boundaryParams.eMc + 2 ≤ C.eM := (congrArg (· + 2) hPe).trans_le hs.eMc_add_two_le
  have hC3 := C.three_le_L
  have hKR := K.twentyOne_mul_le_R₂
  have hLL := hs.L_eq
  have hMc : K.R₂ * C.L ^ K.eM₁ ≤ C.L ^ T.minimiserSetting.boundaryParams.eMc := by
    have h1 := hs.R₂_mul_M₁_le
    rw [hLL] at h1
    rw [hPe, hLL]
    exact h1
  have hRM : 2 * C.L ≤ 27 * C.L ^ T.minimiserSetting.boundaryParams.eMc := by
    have h1 : C.L ≤ K.R₂ * C.L ^ K.eM₁ := (by omega : C.L ≤ K.R₂).trans (Nat.le_mul_of_pos_right _ (pow_pos C.L_pos _))
    omega
  have hfit := hs.fits (R := 27) hs.eMc_le_eM (by norm_num) ((stepLabel T Ω R Λ).toDomainSeq)
  have hg : T.minimiserSetting.boundaryParams.eMc + (n + 1) ≤ C.mT + C.k := by
    have := C.eM_add_le hk
    omega
  obtain ⟨hWL, hWO, hΩ1, hM⟩ := hs.isMinimalOrbit.boundarySeq hLL (stepLabel T Ω R Λ).toDomainSeq (P := T.minimiserSetting.boundaryParams.toBoundaryNumbers)
    (hn := hk) hPr hPa₀ hPa₁ (K.M₁_pos.trans_eq hPM.symm) hs.eM₁_le hMc hfit.ten_mul_lt
    ((K.eM₁_le_of_mul_le (hLL ▸ hs.R₂_mul_M₁_le)).trans_eq hPe.symm)
    ((by omega : 2 ≤ K.R₂).trans (Nat.le_mul_of_pos_right _ (pow_pos C.L_pos _))) (hg := hg) (hYu.of_dvd (Scales.grid_side_dvd _ _ (by change T.minimiserSetting.boundaryParams.eMc + (n + 1) ≤ C.eM + n; omega))) hRM
  have hΩ : (stepLabel T Ω R Λ).toDomainSeq.Ω (n + 1) = (C.r (n + 1) hk).unionSites (Ω : Finset _) := t.label.step_Ω_succ (.ofCascade Ω R Λ) T.hLR
  have hΩ2 : (stepLabel T Ω R Λ).toDomainSeq.Ω (n + 1 + 1) = ∅ := (stepLabel T Ω R Λ).Ω_of_lt _ (Nat.lt_succ_self _)
  -- the averages read the field in the support of the walk
  have hFa : ∀ (i : ℕ) (hi : i ≤ n + 1) (b : Fin 4 × Site (C.cellNum i)), (C.cells i (hi.trans hk)).centre b.2 ∈ Y → (C.cells i (hi.trans hk)).centre (b.2 + unit _ b.1) ∈ Y →
      fieldAverage C.toScales T.minimiserSetting.boundaryParams.hr i (hi.trans hk) Fb b.1 b.2 =
        fieldAverage C.toScales T.minimiserSetting.boundaryParams.hr i (hi.trans hk) (fibreStepAt R Λ hT φ v w).background b.1 b.2 := fun i hi b h1 h2 =>
    fieldAverage_apply_congr C.toScales _ hk (hYu.of_dvd (Scales.grid_side_dvd _ _ (by omega))) (fun μ x hx hx' => hF μ x (hYW hx) (hYW hx')) hi b.1 b.2 h1 h2
  have key : (stepLabel T Ω R Λ).toDomainSeq.transportedMinimiser T.minimiserSetting.boundaryParams.toBoundaryNumbers Y n hk
      (C.fill (n + 1) hk (nearSites T Ω R Λ X) (newFieldAt T φ v w))
      (C.fill n hk.le ((C.pi (n + 1) (stepLabel T Ω R Λ).ord_le).unionSites X \ (C.r (n + 1) hk).unionSites (Ω : Finset _)) (outAt f Ω φ v)) =
      (stepLabel T Ω R Λ).toDomainSeq.transportedMinimiser T.minimiserSetting.boundaryParams.toBoundaryNumbers Y n hk
        (fieldAverage C.toScales T.minimiserSetting.boundaryParams.hr (n + 1) hk Fb)
        (fieldAverage C.toScales T.minimiserSetting.boundaryParams.hr n hk.le Fb) := by
    refine DomainSeq.transportedMinimiser_congr hRM hWL hWO hM (K.a₁v_pos.le.trans_eq hPa₁.symm) (K.a₀v_pos.le.trans_eq hPa₀.symm)
      (by
        change T.minimiserSetting.boundaryParams.a₀v ≤ regAvgSmallConst G T.minimiserSetting.boundaryParams.r C.L
        rw [hPa₀, hPr, hLL]
        exact K.a₀v_le_regAvgSmallConst)
      (hYu.of_dvd (Scales.grid_side_dvd _ _ (by omega))) hΩ1 ?_ (fun b hb h1 h2 => ?_) fun b hb h1 h2 => ?_
    · exact Finset.subset_empty.1 ((DomainSeq.boundarySeq_Ω_subset _).trans hΩ2.subset)
    · -- the bonds of the new layer
      have hl : b ∈ (stepLabel T Ω R Λ).toDomainSeq.layerBonds (n + 1) hk :=
        ((stepLabel T Ω R Λ).toDomainSeq.mem_layerBonds).2 ⟨Scales.mem_bondsMeeting.1 hb, by rw [hΩ2]; exact notMem_empty _, by rw [hΩ2]; exact notMem_empty _⟩
      refine (ite_eq_left ⟨mem_nearSites.2 (hnear h1), mem_nearSites.2 (hnear h2)⟩).trans ?_
      refine Eq.trans ?_ ((hFa (n + 1) le_rfl b h1 h2).trans (hB.average_eq _ hS (n + 1) hk b hl (hYW h1) (hYW h2))).symm
      rw [Data.afterStep_succ, stepAverage_fibreStepAt hT hw]
    · -- the bonds of the old layer
      have h3 := not_or.1 fun h => hb (Scales.mem_bondsMeeting.2 h)
      have hX' : ∀ {z}, z ∈ Y → z ∉ (stepLabel T Ω R Λ).toDomainSeq.Ω (n + 1) → z ∈ (C.pi (n + 1) (stepLabel T Ω R Λ).ord_le).unionSites X := fun {z} hz hzΩ => by
        obtain ⟨x, hx, h4⟩ := hnear hz
        rw [hΩ] at hzΩ
        have hzZ : z ∈ (stepLabel T Ω R Λ).Z (n + 1) := Label.mem_step_Z_of_notMem_region (.ofCascade Ω R Λ) T.hLR hzΩ
        have hxZ : x ∈ (stepLabel T Ω R Λ).Z (n + 1) := Label.unionSites_subset_Z_of_mem_largeComponents hX hx
        have h5 := Label.compAt_step_eq_of_dinf_le hzZ hxZ (by omega)
        rw [← Label.compAt_eq_of_mem hX hx, h5]
        exact Label.mem_unionSites_compAt hzZ
      have hYn : (C.cells n hk.le).centre b.2 ∈ (stepLabel T Ω R Λ).toDomainSeq.Ω n :=
        (refStep T Ω R Λ).walkSupport_subset (by omega) hXw (C.eM_add_le hk) h1
      have hl : b ∈ (stepLabel T Ω R Λ).toDomainSeq.layerBonds n hk.le := ((stepLabel T Ω R Λ).toDomainSeq.mem_layerBonds).2 ⟨.inl hYn, h3.1, h3.2⟩
      refine (ite_eq_left ⟨mem_sdiff.2 ⟨hX' h1 h3.1, hΩ ▸ h3.1⟩, mem_sdiff.2 ⟨hX' h2 h3.2, hΩ ▸ h3.2⟩⟩).trans ?_
      refine Eq.trans ?_ ((hFa n (Nat.le_succ n) b h1 h2).trans (hB.average_eq _ hS n hk.le b hl (hYW h1) (hYW h2))).symm
      rw [Data.afterStep_self]
      refine (fibreStepAt_Vn_of_notMem hT fun h => hb ?_).symm
      rw [hΩ]
      exact Scales.mem_bondsMeeting.2 (C.mem_stepBonds.1 h)
  unfold compWalkField DomainSeq.walkField
  rw [key]
  exact GField.toConfig_cast _ _

end CoreTerm

end WilsonLoop

end CoreLean

end
