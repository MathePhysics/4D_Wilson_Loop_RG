module

public import CoreLean.WilsonLoop.Core.BondDeviationNorm
public import CoreLean.WilsonLoop.Core.LinkAverages
public import CoreLean.WilsonLoop.Core.LocalDeviationTest
public import CoreLean.WilsonLoop.Core.MinimalOrbitRegular
public import CoreLean.WilsonLoop.Core.StepLowerBound
public import CoreLean.WilsonLoop.Core.StepUnitFormBridge

/-!
# The coercive bound of a step on a support

Core (`BALABAN_CORE.tex`), the proof of `lem:stage-coercive`, (4)–(6), on a support `W`: `D` is a sequence of domains with the last domain `𝒪 = Ω_{n+1}`, `F` a minimal configuration of `D` on `W`, and `U'` a
minimal configuration of the old sequence `D.truncate n` for the data `Ψ(B) = e^{iB'}M^n(F)` at the scale `n`.  Then `A(U') − A(F) + 𝐆(Ψ(B)) ≥ γ ∑_b |B(b)|²`.

* `stepMovedLayer`: the field `Ψ(B)` on the lattice of the scale `n`; `stepAverage_stepMovedLayer`: its averages.
* `action_le_of_stepMovedLayer`: the action does not decrease along `Ψ`.
* `SupportNumbers.exists_step_coercive`: the bound.
-/

@[expose] public section

open Finset Filter
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices GaugeGroup SequenceIndex SequenceAverages RetainedVariational WalkLocal PairConcrete ConcretePairing RetainedUnit RetainedGauge MultiscaleAverages WalkFamilies

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {hG : G.LieInput}

section Moved

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] (D : DomainSeq S e he R) {r : ℝ} {n : ℕ} (hn : n + 1 ≤ S.k)

/-- The field `Ψ(B) = e^{iB'}V` on the lattice of the scale `n`, for a field `V` read on the unit lattice of the next scale. -/
def stepMovedLayer (r : ℝ) (V : GField G (S.L * S.cellNum (n + 1))) (B : (D.stepCoordinateSets n hn).starBonds → LieSpace hG) : GField G (S.cellNum n) :=
  (GField.glue (D.stepCoordinateSets n hn).fine (fluctCoord hG r S.L (D.stepCoordinateSets n hn) V B) V).cast (S.L_mul_cellNum_succ (by omega))

variable {D hn} {V₀ : GField G (S.cellNum n)}

/-- `Ψ(B)` is `e^{iB'}V`. -/
theorem stepMovedLayer_apply (hr : G.IsLogRadius r) (hL : Odd S.L) {F : Config N (S.L * S.cellNum (n + 1))}
    (hS : IsRealCoordinateSetting G r (D.stepCoordinateSets n hn) F (V₀.cast (S.L_mul_cellNum_succ (by omega)).symm).toConfig) {B : (D.stepCoordinateSets n hn).starBonds → LieSpace hG}
    (hB : ‖unitProj r S.L (V₀.cast (S.L_mul_cellNum_succ (by omega)).symm).toConfig (D.stepCoordinateSets n hn).coarse (lieForm hG _ B)‖ ≤ unitFixedRadius r S.L) (b : Fin 4 × Site (S.cellNum n)) :
    ((stepMovedLayer D hn r (V₀.cast (S.L_mul_cellNum_succ (by omega)).symm) B b.1 b.2 : G.carrier) : (Matrix (Fin N) (Fin N) ℂ)ˣ) =
      expU (Complex.I • LieSpace.val (latticeLayerField hG (S.L_mul_cellNum_succ (by omega)).symm
        (linearisedForm hG r S.L (D.stepCoordinateSets n hn) (V₀.cast (S.L_mul_cellNum_succ (by omega)).symm).toConfig B) b)) * V₀ b.1 b.2 := by
  have hm : 2 ≤ S.cellNum (n + 1) := S.two_le_cellNum _
  have h1 : (GField.glue (D.stepCoordinateSets n hn).fine (fluctCoord hG r S.L (D.stepCoordinateSets n hn) (V₀.cast (S.L_mul_cellNum_succ (by omega)).symm) B)
      (V₀.cast (S.L_mul_cellNum_succ (by omega)).symm)).toConfig = AverageHolo.moveC (V₀.cast (S.L_mul_cellNum_succ (by omega)).symm).toConfig
        (linearisedForm hG r S.L (D.stepCoordinateSets n hn) (V₀.cast (S.L_mul_cellNum_succ (by omega)).symm).toConfig B) := by
    have h2 := GField.toConfig_glue_expChartAt hG (D.stepCoordinateSets n hn).fine (GField.restrict (D.stepCoordinateSets n hn).fine (V₀.cast (S.L_mul_cellNum_succ (by omega)).symm))
      (linearisedField hG r S.L (D.stepCoordinateSets n hn) (V₀.cast (S.L_mul_cellNum_succ (by omega)).symm).toConfig B) (V₀.cast (S.L_mul_cellNum_succ (by omega)).symm)
    rw [hS.lieForm_linearisedField hr hL hm hB, GField.glue_restrict] at h2
    exact h2
  have h3 := congrFun (congrFun h1 b.1) (b.2.cast (S.L_mul_cellNum_succ (by omega)).symm)
  rw [val_latticeLayerField _ (hS.linearisedForm_apply_mem_lie hr hL hm hB), stepMovedLayer, GField.cast_apply_eq]
  refine h3.trans ?_
  simp only [AverageHolo.moveC, GField.toConfig, GField.cast_apply_cast]

omit [NeZero N] [NeZero R] in
/-- **The averages of `Ψ(B)` on `𝖼(𝒪)` are those of `V`** (Core, `thm:fluctuation-coordinates`(i)). -/
theorem stepAverage_stepMovedLayer (hr : G.IsLogRadius r) (hL : Odd S.L) {Vu : GField G (S.L * S.cellNum (n + 1))} (hVu : Vu = V₀.cast (S.L_mul_cellNum_succ (by omega)).symm)
    (hS : IsCoordinateSetting G r (D.stepCoordinateSets n hn) Vu.toConfig Vu.toConfig) {a₈ : ℝ} (ha₈ : (2 + 4 * S.L ^ 3 * unitConst r S.L) * a₈ ≤ unitFixedRadius r S.L)
    {B : (D.stepCoordinateSets n hn).starBonds → LieSpace hG} (hB : ‖lieForm hG _ B‖ ≤ a₈) {c : Fin 4 × Site (S.cellNum (n + 1))} (hc : c ∈ S.bondsMeeting (n + 1) hn (D.Ω (n + 1))) :
    stepAverage S hr n hn (stepMovedLayer D hn r Vu B) c.1 c.2 = stepAverage S hr n hn V₀ c.1 c.2 := by
  have h := congrFun (coarseAverage_glue_fluctCoord hL (S.three_le_cellNum_succ hn) (hS.isReferenceFamily_singleton hr) ha₈ rfl hB) ⟨c, hc⟩
  have h1 : (stepMovedLayer D hn r Vu B).cast (S.L_mul_cellNum_succ (by omega)).symm = GField.glue (D.stepCoordinateSets n hn).fine (fluctCoord hG r S.L (D.stepCoordinateSets n hn) Vu B) Vu := by
    rw [stepMovedLayer, GField.cast_cast, GField.cast_rfl]
  rw [stepAverage, stepAverage, h1, ← hVu]
  exact h

omit [NeZero N] [CompactSpace G.carrier] in
/-- `Ψ(B)` is `V` off the bonds which meet `𝒪`. -/
theorem stepMovedLayer_apply_of_notMem {Vu : GField G (S.L * S.cellNum (n + 1))} (hVu : Vu = V₀.cast (S.L_mul_cellNum_succ (by omega)).symm) (B : (D.stepCoordinateSets n hn).starBonds → LieSpace hG)
    {b : Fin 4 × Site (S.cellNum n)} (hb : b ∉ S.bondsMeeting n (by omega) (D.Ω (n + 1))) : stepMovedLayer D hn r Vu B b.1 b.2 = V₀ b.1 b.2 := by
  have h : S.unitBond n hn b ∉ (D.stepCoordinateSets n hn).fine := fun h ↦ hb ((D.unitBond_mem_fine_stepCoordinateSets_iff hn).1 h)
  rw [Scales.unitBond_apply] at h
  rw [stepMovedLayer, GField.cast_apply_eq, GField.glue_of_notMem h, hVu, GField.cast_apply_cast]

omit [NeZero R] in
/-- A sequence with the last domain `Ω_{n+1}` grows from its truncation. -/
theorem DomainSeq.isGrowthAt_truncate (hΩ : D.Ω (n + 2) = ∅) : (D.truncate n).IsGrowthAt D n where
  Ω_eq_of_ne i hi := by
    rcases Nat.lt_or_ge n i with h | h
    · rw [D.truncate_Ω_of_lt h]
      exact subset_empty.1 (hΩ ▸ D.Ω_anti (by omega))
    · rw [D.truncate_Ω_of_le h]
  Ω_subset := D.truncate_Ω_subset n (n + 1)

end Moved

/-- **The coercive bound of a step on a support** (Core, the proof of `lem:stage-coercive`, (4)–(6)). -/
theorem SupportNumbers.exists_step_coercive [ConnectedSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput) {L : ℕ} (hL : 28 ≤ L) (hLo : Odd L) :
    ∃ (mMin : ℕ) (γ : ℝ), 0 < γ ∧ ∀ s : SupportNumbers hG L, mMin ≤ s.m₁ → ∀ {K : MinimiserConstants G r L}, s.thresholds.Holds K →
    ∃ ε₀ t₀ ϱ : ℝ, 0 < ε₀ ∧ 0 < t₀ ∧
    ∀ {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R} {W : Finset (Site S.size)} {n : ℕ} (hn : n + 1 ≤ S.k), 1 ≤ n →
      s.IsCollared (D.truncate n) W → ϱ ≤ ((R * S.L ^ e : ℕ) : ℝ) → D.Ω (n + 2) = ∅ → MinimalOrbit hr D W hG K.a₀v K.a₁v K.B₃ → MinimalOrbit hr (D.truncate n) W hG K.a₀v K.a₁v K.B₃ →
    ∀ {V : Data G S} {F : SupportField G W} {Vu : GField G (S.L * S.cellNum (n + 1))}, IsRegularData hr D W V ε₀ → IsMinimal hr D W hG K.a₀v V F →
      Vu = (fieldAverage S hr n (by omega) (F.extend 1)).cast (S.L_mul_cellNum_succ (by omega)).symm →
      IsCoordinateSetting G r (D.stepCoordinateSets n hn) Vu.toConfig Vu.toConfig → (∀ y ∈ D.layer (n + 1) hn, IsNearOneOnBlock S.L Vu.toConfig y) →
      (∀ y ∈ D.layer (n + 1) hn, ∀ x ∈ blockPtsNonCentre S.L, unitTransport S.L Vu.toConfig y x = 1) →
    ∀ {B : (D.stepCoordinateSets n hn).starBonds → LieSpace hG}, ‖lieForm hG _ B‖ ≤ t₀ →
    ∀ {V' : Data G S} {U' : SupportField G W}, IsRegularData hr (D.truncate n) W V' ε₀ → IsMinimal hr (D.truncate n) W hG K.a₀v V' U' →
      (∀ i (hi : i ≤ S.k), i < n → ∀ b ∈ (D.truncate n).layerBonds i hi, (S.cells i hi).centre b.2 ∈ W → (S.cells i hi).centre (b.2 + unit _ b.1) ∈ W → V' i b.1 b.2 = V i b.1 b.2) →
      (∀ b ∈ (D.truncate n).layerBonds n (by omega), V' n b.1 b.2 = stepMovedLayer D hn r Vu B b.1 b.2) →
      γ * ∑ b, ‖B b‖ ^ 2 ≤ U'.action - F.action + (unitGaugeFixing S.L Vu.toConfig (D.layer (n + 1) hn) (linearisedForm hG r S.L (D.stepCoordinateSets n hn) Vu.toConfig B)).re := by
  obtain ⟨mMin, γ₀, a, ϱ₂, hγ₀, ha, E2⟩ := SupportNumbers.exists_le_dataActionBracket hr hG hL hLo
  refine ⟨mMin, γ₀ / 4, by positivity, fun s hs K hK ↦ ?_⟩
  obtain ⟨εₛ, R₀, C, ϱ₁, hεₛ, hR₀, hC, E1⟩ := s.exists_action_expansion hL hr hK
  have hLp : 0 < L := by omega
  have hLr : (0 : ℝ) < L := by exact_mod_cast hLp
  have hB₃ : 0 < K.B₃ := one_pos.trans_le K.one_le_B₃
  have hcu := unitConst_pos hr.pos hLp
  have ha7 := unitFixedRadius_pos hr.pos hLp
  have hbt := blockTransportRadius_pos L
  have hcr := regAvgSmallConst_pos (G := G) hr.pos hLp
  obtain ⟨Ce, hCe⟩ : ∃ c, c = |stepErrorConst N r L (2 * C)| + 1 := ⟨_, rfl⟩
  have hCe0 : 0 < Ce := by rw [hCe]; positivity
  obtain ⟨cp, hcp⟩ : ∃ c, c = 1 + 2 * (L : ℝ) ^ 3 * unitConst r L := ⟨_, rfl⟩
  have hcp1 : 1 ≤ cp := by rw [hcp]; linarith only [show 0 ≤ 2 * (L : ℝ) ^ 3 * unitConst r L by positivity]
  have hcp0 : 0 < cp := one_pos.trans_le hcp1
  -- the bound of the data of the expansion and the bound `t` of the move
  obtain ⟨ε₁, hε₁⟩ : ∃ x, x = min εₛ (min K.a₁v (min (K.a₀v / (L ^ 3 * K.B₃)) (γ₀ / (8 * Ce)))) := ⟨_, rfl⟩
  have hε₁0 : 0 < ε₁ := by have := K.a₀v_pos; have := K.a₁v_pos; rw [hε₁]; positivity
  obtain ⟨hε₁1, hε₁2, hε₁3, hε₁4⟩ : ε₁ ≤ εₛ ∧ ε₁ ≤ K.a₁v ∧ ε₁ ≤ K.a₀v / (L ^ 3 * K.B₃) ∧ ε₁ ≤ γ₀ / (8 * Ce) := by
    have h := hε₁.le
    simpa only [le_min_iff] using h
  obtain ⟨t, ht⟩ : ∃ x, x = min (R₀ / 2) (min (ε₁ / 16) (min (blockTransportRadius L / 1024) (min (unitFixedRadius r L / 2) (min 1 (γ₀ / (8 * Ce)))))) := ⟨_, rfl⟩
  have ht0 : 0 < t := by rw [ht]; positivity
  obtain ⟨ht1, ht2, ht3, ht4, ht5, ht6⟩ : t ≤ R₀ / 2 ∧ t ≤ ε₁ / 16 ∧ t ≤ blockTransportRadius L / 1024 ∧ t ≤ unitFixedRadius r L / 2 ∧ t ≤ 1 ∧ t ≤ γ₀ / (8 * Ce) := by
    have h := ht.le
    simpa only [le_min_iff] using h
  obtain ⟨ε₀, hε₀⟩ : ∃ x, x = min ε₁ (min (ε₁ / (4 * L ^ 2 * K.B₃)) (min (regAvgSmallConst G r L / (L ^ 2 * K.B₃)) (a / (L ^ s.m₁ * K.B₃)))) := ⟨_, rfl⟩
  have hε₀0 : 0 < ε₀ := by rw [hε₀]; positivity
  obtain ⟨hε₀1, hε₀2, hε₀3, hε₀4⟩ : ε₀ ≤ ε₁ ∧ ε₀ ≤ ε₁ / (4 * L ^ 2 * K.B₃) ∧ ε₀ ≤ regAvgSmallConst G r L / (L ^ 2 * K.B₃) ∧ ε₀ ≤ a / (L ^ s.m₁ * K.B₃) := by
    have h := hε₀.le
    simpa only [le_min_iff] using h
  refine ⟨ε₀, t / cp, max ϱ₁ ϱ₂, hε₀0, by positivity, ?_⟩
  intro S e he R _ D W n hn h1n h hϱ hΩ H₁ H₂ V F Vu hV hF hVu hset hnear htr B hB V' U' hV' hU' hlt hself
  obtain rfl := h.L_eq
  have hreal : IsRealCoordinateSetting G r (D.stepCoordinateSets n hn) Vu.toConfig Vu.toConfig := .of_gField hset
  have hm : 2 ≤ S.cellNum (n + 1) := S.two_le_cellNum _
  have hnk : n ≤ S.k := by omega
  have hRM := h.two_mul_L_le
  have hT := D.isGrowthAt_truncate hΩ
  have hcolT : (D.truncate n).HasCollar W := DomainSeq.supportCollar_iff.1 h.supportCollar
  have hcol : D.HasCollar W := fun x y hy hxy ↦ hcolT x y (by rwa [D.truncate_Ω_of_le h1n]) hxy
  have hLT := hcolT.containsLayerBlocks hRM
  have hLD := hcol.containsLayerBlocks hRM
  have hPT := hcolT.containsPlaquetteBlocks hRM
  have hempty : (D.truncate n).Ω (n + 1) = ∅ := D.truncate_Ω_of_lt (by omega)
  obtain ⟨V₀, hV₀⟩ : ∃ x, x = fieldAverage S hr n hnk (F.extend 1) := ⟨_, rfl⟩
  rw [← hV₀] at hVu
  -- the coordinates
  have hBt : ∀ {B₁ : (D.stepCoordinateSets n hn).starBonds → LieSpace hG}, ‖lieForm hG _ B₁‖ ≤ t / cp →
      ‖unitProj r S.L Vu.toConfig (D.stepCoordinateSets n hn).coarse (lieForm hG _ B₁)‖ ≤ t := fun {B₁} hB₁ ↦ by
    refine (hset.norm_unitProj_le hr hLo hm _).trans ?_
    rw [← hcp]
    exact (mul_le_mul_of_nonneg_left hB₁ hcp0.le).trans_eq (mul_div_cancel₀ t hcp0.ne')
  have ht7 : t ≤ unitFixedRadius r S.L := ht4.trans (half_le_self ha7.le)
  -- `F` on the scales of the old sequence
  have hFα := H₁.mem_regularFields_of_isMinimal hε₀0.le (hε₀1.trans hε₁2) hV hF
  have hFV : ∀ i (hi : i ≤ S.k), ∀ b ∈ D.layerBonds i hi, (S.cells i hi).centre b.2 ∈ W → (S.cells i hi).centre (b.2 + unit _ b.1) ∈ W → fieldAverage S hr i hi (F.extend 1) b.1 b.2 = V i b.1 b.2 :=
    fun i hi b hb h₁ h₂ ↦ (hLD.fieldAverage_extend_eq hr subset_rfl F 1 V.background hb h₁ h₂).trans (hF.1.2 i hi b hb h₁ h₂)
  obtain ⟨V₁, hV₁⟩ : ∃ x : Data G S, x = Function.update V' n V₀ := ⟨_, rfl⟩
  have hV₁n : V₁ n = V₀ := by rw [hV₁, Function.update_self]
  have hV₁i : ∀ i, i ≠ n → V₁ i = V' i := fun i hi ↦ by rw [hV₁, Function.update_of_ne hi]
  have hav : ∀ i (hi : i ≤ S.k), ∀ b ∈ (D.truncate n).layerBonds i hi, (S.cells i hi).centre b.2 ∈ W → (S.cells i hi).centre (b.2 + unit _ b.1) ∈ W →
      fieldAverage S hr i hi (F.extend 1) b.1 b.2 = V₁ i b.1 b.2 := fun i hi b hb h₁ h₂ ↦ by
    have hin : i ≤ n := ((D.truncate n).mem_layerBonds.1 hb).1.elim ((D.truncate n).le_of_mem_Ω hempty) ((D.truncate n).le_of_mem_Ω hempty)
    rcases hin.lt_or_eq with hin | rfl
    · rw [hV₁i i hin.ne, hlt i hi hin b hb h₁ h₂]
      refine hFV i hi b ?_ h₁ h₂
      rwa [hT.layerBonds_eq hi hin.ne (by omega)]
    · rw [hV₁n, hV₀]
  have hεr : 2 * ((S.L : ℝ) ^ 2 * (K.B₃ * ε₀)) ≤ ε₁ / 2 := by
    have h2 := (le_div_iff₀ (by positivity)).1 hε₀2
    linarith only [h2]
  have hregV₁ : IsRegularData hr (D.truncate n) W V₁ (ε₁ / 2) := by
    have h2 := isRegularData_averages_extend_of_mem_regularFields hr (D.truncate n) hRM hcolT D (D.truncate_Ω_subset n) subset_rfl hG (mul_nonneg hB₃.le hε₀0.le)
      (by have h2 := (le_div_iff₀ (by positivity)).1 hε₀3; linarith only [h2]) hFα 1
    have h3 := (Data.EqOnLayers.isRegularData_iff_of_containsPlaquetteBlocks (V := Data.averages hr (F.extend 1)) (V' := V₁)
      ⟨fun i hi b hb h₁ h₂ ↦ (congrFun (congrFun (Data.averages_apply_of_le hr (F.extend 1) hi) b.1) b.2).trans (hav i hi b hb h₁ h₂)⟩ hRM hPT).1 h2
    exact fun j hj p hp hpW ↦ (h3 j hj p hp hpW).trans hεr
  have hregV₁' : IsRegularData hr (D.truncate n) W V₁ ε₁ := fun j hj p hp hpW ↦ (hregV₁ j hj p hp hpW).trans (half_le_self hε₁0.le)
  have hV1 : IsRegularData hr D W V ε₁ := fun j hj p hp hpW ↦ (hV j hj p hp hpW).trans hε₀1
  have hFmin : IsMinimal hr (D.truncate n) W hG K.a₀v V₁ F := by
    have h2 := H₁.isMinimal_restrict_extend_of_Ω_subset H₂.criticalOrbit (D.truncate_Ω_subset n) hRM hRM hcol hcolT subset_rfl hLT hε₁0.le hε₁2 hV1 hregV₁' hF (by
      rw [SupportField.restrict_extend]
      exact fun i hi b hb h₁ h₂ ↦ (hLT.fieldAverage_extend_eq hr subset_rfl F V₁.background 1 hb h₁ h₂).trans (hav i hi b hb h₁ h₂))
    rwa [SupportField.restrict_extend] at h2
  obtain ⟨ℓ, hℓ, E⟩ := E1 h ((le_max_left _ _).trans hϱ) hε₁0.le hε₁1 hregV₁' hFmin hnk h1n hempty
  rw [hV₁n] at E
  obtain ⟨P, hP⟩ := (D.truncate n).exists_dataActionBracket_eq_bilin (hG := hG) (retainedSupportInner (D.truncate n).toSeqDom s.m₁ s.R₁ (S.toTorus W)) ((F.extend 1).toConfig.cast (D.truncate n).size_eq_N0)
    (current (aC (D.truncate n).toSeqDom) hG ((F.extend 1).toConfig.cast (D.truncate n).size_eq_N0)) n
  simp only [hP] at E
  -- the fields which vanish off the bonds of `Ω_n`
  let M : Submodule ℝ (Fin 4 × Site (S.cellNum n) → LieSpace hG) :=
    { carrier := {δ | ∀ b, δ b ≠ 0 → (S.cells n hnk).centre b.2 ∈ (D.truncate n).Ω n ∧ (S.cells n hnk).centre (b.2 + unit _ b.1) ∈ (D.truncate n).Ω n}
      add_mem' := fun {x y} hx hy b hb ↦ by
        by_cases hx0 : x b = 0
        · exact hy b fun hy0 ↦ hb (by rw [Pi.add_apply, hx0, hy0, add_zero])
        · exact hx b hx0
      zero_mem' := fun b hb ↦ absurd rfl hb
      smul_mem' := fun c x hx b hb ↦ hx b fun hx0 ↦ hb (by rw [Pi.smul_apply, hx0, smul_zero]) }
  have hM : ∀ X : Form1 N (S.L * S.cellNum (n + 1)), (∀ σ w, X σ w ∈ G.lie) → (∀ σ w, (σ, w) ∉ (D.stepCoordinateSets n hn).fine → X σ w = 0) →
      latticeLayerField hG (S.L_mul_cellNum_succ (by omega)).symm X ∈ M := fun X hX hX0 b hb ↦ by
    have hb1 : S.unitBond n hn b ∈ (D.stepCoordinateSets n hn).fine := by
      by_contra hb1
      refine hb (LieSpace.val_injective ?_)
      rw [val_latticeLayerField _ hX, map_zero]
      exact hX0 _ _ hb1
    have hb2 := D.bondCells_subset_Ω_of_mem_bondsMeeting hRM hnk (by omega : n ≤ n + 1) ((D.unitBond_mem_fine_stepCoordinateSets_iff hn).1 hb1)
    rw [D.truncate_Ω_of_le le_rfl]
    exact ⟨hb2 (S.centre_mem_bondCells_left hnk b), hb2 (S.centre_mem_bondCells_right hnk b)⟩
  have hBn2 : ∀ {B₁ : (D.stepCoordinateSets n hn).starBonds → LieSpace hG}, ‖lieForm hG _ B₁‖ ≤ t / cp → ‖linearisedForm hG r S.L (D.stepCoordinateSets n hn) Vu.toConfig B₁‖ ≤ 2 * t := fun {B₁} hB₁ ↦ by
    have hBn := hBt hB₁
    have h2 := hset.norm_unitLinearising_sub_le_div_six hr hLo hm (hBn.trans ht7)
    have h3 := norm_le_norm_add_norm_sub' (linearisedForm hG r S.L (D.stepCoordinateSets n hn) Vu.toConfig B₁) (unitProj r S.L Vu.toConfig (D.stepCoordinateSets n hn).coarse (lieForm hG _ B₁))
    rw [linearisedForm] at h3 ⊢
    linarith only [h2, h3, hBn, ht0]
  -- the expansion at `Ψ(B₁)`
  have key : ∀ {B₁ : (D.stepCoordinateSets n hn).starBonds → LieSpace hG}, ‖lieForm hG _ B₁‖ ≤ t / cp → ∀ {V₂ : Data G S} {U₂ : SupportField G W} {ε₂ : ℝ}, 0 ≤ ε₂ → ε₂ ≤ ε₁ →
      IsRegularData hr (D.truncate n) W V₂ ε₂ → IsMinimal hr (D.truncate n) W hG K.a₀v V₂ U₂ → (∀ i, i ≠ n → V₂ i = V' i) →
      (∀ b ∈ (D.truncate n).layerBonds n hnk, V₂ n b.1 b.2 = stepMovedLayer D hn r Vu B₁ b.1 b.2) →
      |U₂.action - F.action - ℓ (latticeLayerField hG (S.L_mul_cellNum_succ (by omega)).symm (linearisedForm hG r S.L (D.stepCoordinateSets n hn) Vu.toConfig B₁)) -
        1 / 2 * (P (latticeLayerField hG (S.L_mul_cellNum_succ (by omega)).symm (linearisedForm hG r S.L (D.stepCoordinateSets n hn) Vu.toConfig B₁))
          (latticeLayerField hG (S.L_mul_cellNum_succ (by omega)).symm (linearisedForm hG r S.L (D.stepCoordinateSets n hn) Vu.toConfig B₁))).re| ≤
        2 * C * t * ∑ b, ‖LieSpace.val (latticeLayerField hG (S.L_mul_cellNum_succ (by omega)).symm (linearisedForm hG r S.L (D.stepCoordinateSets n hn) Vu.toConfig B₁) b)‖ ^ 2 := by
    intro B₁ hB₁ V₂ U₂ ε₂ hε₂ hε₂1 hV₂ hU₂ hi hself₂
    have hBn := hBt hB₁
    have hBl := hreal.linearisedForm_apply_mem_lie hr hLo hm (hBn.trans ht7)
    have h4 := (E _ (hM _ hBl fun σ w hw ↦ linearisedForm_apply_of_notMem_fine _ B₁ hw)).2.2 (t := 2 * t) (by positivity) (by linarith only [ht1]) (fun b ↦ by
      rw [val_latticeLayerField _ hBl]
      exact ((norm_le_pi_norm (linearisedForm hG r S.L (D.stepCoordinateSets n hn) Vu.toConfig B₁ b.1) _).trans (norm_le_pi_norm _ b.1)).trans (hBn2 hB₁)) hε₂ (hε₂1.trans hε₁1) hV₂ hU₂
      (fun i _ hin b _ ↦ by rw [hi i hin, hV₁i i hin]) fun b hb ↦ by
        rw [hself₂ b hb, hVu]
        exact stepMovedLayer_apply hr hLo (hVu ▸ hreal) (hVu ▸ hBn.trans ht7) b
    exact h4.trans_eq (by ring)
  -- the linear part vanishes at `CB`
  have h0 : ℓ (latticeLayerField hG (S.L_mul_cellNum_succ (by omega)).symm (unitProj r S.L Vu.toConfig (D.stepCoordinateSets n hn).coarse (lieForm hG _ B))) = 0 := by
    refine hreal.linear_part_eq_zero hr hLo hm _ (C := C * ε₁) (c := C / 2 + 2 * C * t) (by positivity) (by positivity) ht0.le ht7 hℓ (hBt hB) fun τ hτ ↦ ?_
    have hBτ : ‖lieForm hG _ (τ • B)‖ ≤ t / cp := by
      rw [map_smul, norm_smul, Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (norm_nonneg _) hτ).trans hB
    have hBl := hreal.linearisedForm_apply_mem_lie hr hLo hm ((hBt hBτ).trans ht7)
    obtain ⟨V₂, hV₂⟩ : ∃ x : Data G S, x = Function.update V' n (stepMovedLayer D hn r Vu (τ • B)) := ⟨_, rfl⟩
    have hV₂n : V₂ n = stepMovedLayer D hn r Vu (τ • B) := by rw [hV₂, Function.update_self]
    have hV₂i : ∀ i, i ≠ n → V₂ i = V' i := fun i hi ↦ by rw [hV₂, Function.update_of_ne hi]
    have hregV₂ : IsRegularData hr (D.truncate n) W V₂ ε₁ := by
      have h2 := hregV₁.add_four_mul_of_bondDeviation_le hRM hPT hempty (V' := V₂) (t := 2 * t) (by positivity) (fun i _ hi b _ _ _ ↦ by rw [hV₂i i hi.ne, hV₁i i hi.ne]) fun _ b _ _ _ ↦ by
        have h3 := stepMovedLayer_apply hr hLo (hVu ▸ hreal) (hVu ▸ (hBt hBτ).trans ht7) b
        rw [← hVu, ← LieSpace.coe_expChart] at h3
        have h4 : V₂ n b.1 b.2 = LieSpace.expChart ((1 : ℝ) • latticeLayerField hG (S.L_mul_cellNum_succ (by omega)).symm (linearisedForm hG r S.L (D.stepCoordinateSets n hn) Vu.toConfig (τ • B)) b) * V₁ n b.1 b.2 := by
          rw [hV₂n, hV₁n, one_smul]
          exact Subtype.ext h3
        refine (bondDeviation_le_of_apply_eq_expChart_mul h4).trans (ENNReal.ofReal_le_ofReal ?_)
        rw [abs_one, one_mul, val_latticeLayerField _ hBl]
        refine ((norm_le_pi_norm (linearisedForm hG r S.L (D.stepCoordinateSets n hn) Vu.toConfig (τ • B) b.1) _).trans (norm_le_pi_norm _ b.1)).trans ?_
        exact hBn2 hBτ
      exact fun j hj p hp hpW ↦ (h2 j hj p hp hpW).trans (by linarith only [ht2])
    obtain ⟨U₂, hU₂α, hU₂⟩ := H₂.minimiserExists V₂ ε₁ hε₁0.le hε₁2 hregV₂
    have hact : F.action ≤ U₂.action := by
      refine hT.action_le hRM hn hLT hLD (V := V₂) (V' := V) (fun i hi b hb hbD h₁ h₂ ↦ ?_) (fun c hc _ h₁ h₂ ↦ ?_) (mul_nonneg hB₃.le hε₁0.le) ?_ hU₂α hU₂.1.2 hF
      · have hin : i ≤ n := ((D.truncate n).mem_layerBonds.1 hb).1.elim ((D.truncate n).le_of_mem_Ω hempty) ((D.truncate n).le_of_mem_Ω hempty)
        rcases hin.lt_or_eq with hin | rfl
        · rw [hV₂i i hin.ne, hlt i hi hin b hb h₁ h₂]
        · have hb2 : b ∉ S.bondsMeeting i (by omega) (D.Ω (i + 1)) := fun hb2 ↦ (Scales.mem_bondsMeeting.1 hb2).elim (D.mem_layerBonds.1 hbD).2.1 (D.mem_layerBonds.1 hbD).2.2
          rw [hV₂n, stepMovedLayer_apply_of_notMem hVu _ hb2, hV₀, hFV i hi b hbD h₁ h₂]
      · rw [hV₂n, stepAverage_stepMovedLayer hr hLo hVu hset (a₈ := t / cp) ?_ hBτ (Scales.mem_bondsMeeting.2 (D.mem_layerBonds.1 hc).1), hV₀, ← fieldAverage_succ_eq_stepAverage, hFV (n + 1) hn c hc h₁ h₂]
        have h2 : (2 + 4 * (S.L : ℝ) ^ 3 * unitConst r S.L) * (t / cp) = 2 * t := by
          rw [show 2 + 4 * (S.L : ℝ) ^ 3 * unitConst r S.L = 2 * cp by rw [hcp]; ring]
          field_simp
        rw [h2]
        linarith only [ht4]
      · have h2 := (le_div_iff₀ (by positivity)).1 hε₁3
        linarith only [h2]
    have h2 := (abs_le.1 (key hBτ hε₁0.le le_rfl hregV₂ hU₂ hV₂i fun b _ ↦ by rw [hV₂n])).2
    have h3 := (Complex.re_le_norm _).trans (E _ (hM _ hBl fun σ w hw ↦ linearisedForm_apply_of_notMem_fine _ (τ • B) hw)).2.1
    linarith only [h2, h3, hact]
  -- the form of the unit lattice
  have hconf : (D.stepData r n hn (F.extend 1).toConfig 0).config = Vu.toConfig := by rw [D.config_stepData_toConfig (hr := hr), hVu, hV₀]
  have hXl := (hreal.isRealUnitAverage hG hr hLo hm).unitProj_apply_mem_lie hG (lieForm_apply_mem B)
  have hCl := hreal.unitH_unitC2_mem_lie hG hr hLo hm hXl
  have hlow := E2 s hs hn h1n h ((le_max_right _ _).trans hϱ) hΩ (mul_pos hB₃ hε₀0) hFα (by have h2 := (le_div_iff₀ (by positivity)).1 hε₀4; linarith only [h2]) B
    (unitProj r S.L Vu.toConfig (D.stepCoordinateSets n hn).coarse (lieForm hG _ B)) (by rw [← hconf]; rfl)
    (latticeLayerField hG (S.L_mul_cellNum_succ (by omega)).symm (unitProj r S.L Vu.toConfig (D.stepCoordinateSets n hn).coarse (lieForm hG _ B)))
    (latticeLayerField hG (S.L_mul_cellNum_succ (by omega)).symm (unitH r S.L Vu.toConfig (D.stepCoordinateSets n hn).coarse (unitC2 r S.L Vu.toConfig
      (unitProj r S.L Vu.toConfig (D.stepCoordinateSets n hn).coarse (lieForm hG _ B))))) (fun b ↦ val_latticeLayerField _ hXl b) (fun b ↦ by rw [hconf]; exact val_latticeLayerField _ hCl b)
  rw [hP, hconf, fluctPairing_self_eq_sum_norm_sq, ← (E _ (hM _ hCl fun σ w hw ↦ unitH_apply_of_forall_ne (fun c hc he ↦ hw (he ▸ (D.stepCoordinateSets n hn).unitCentralBond_mem c hc)) _)).1] at hlow
  -- the sum
  have hsum := hreal.step_lower_bound hr hLo hm hnear htr (S.L_mul_cellNum_succ (by omega)).symm (ℓ := ℓ) (P := P) (M := M) (C := 2 * C) (ε := ε₁) (t := t) (by positivity) hε₁0.le ht0 ht5 ht3 ht7
    (fun δ ↦ (hℓ δ).trans (by gcongr; linarith only [hC])) (fun δ hδ ↦ (E δ hδ).2.1.trans (by gcongr; linarith only [hC])) hM (hBt hB) h0 hlow
  have h2 := (abs_le.1 (key hB hε₀0.le hε₀1 hV' hU' (fun _ _ ↦ rfl) hself)).1
  have h3 : stepErrorConst N r S.L (2 * C) * (t + ε₁) ≤ γ₀ / 4 := by
    calc _ ≤ Ce * (γ₀ / (8 * Ce) + γ₀ / (8 * Ce)) := mul_le_mul (by rw [hCe]; linarith only [le_abs_self (stepErrorConst N r S.L (2 * C))]) (add_le_add ht6 hε₁4) (by positivity) hCe0.le
      _ = _ := by field_simp; norm_num
  have h4 : γ₀ / 4 * ∑ b, ‖B b‖ ^ 2 ≤ (γ₀ / 2 - stepErrorConst N r S.L (2 * C) * (t + ε₁)) * ∑ b, ‖B b‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith only [h3]) (sum_nonneg fun _ _ ↦ sq_nonneg _)
  linarith only [hsum, h2, h4]

end CoreLean.WilsonLoop

end
