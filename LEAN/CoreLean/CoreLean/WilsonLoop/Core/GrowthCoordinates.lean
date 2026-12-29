module

public import CoreLean.WilsonLoop.Core.AxialSmallnessBetweenOp
public import CoreLean.WilsonLoop.Core.BondDeviationNorm
public import CoreLean.WilsonLoop.Core.LabelDataOrdersGaugeFixing
public import CoreLean.WilsonLoop.Core.LargeFieldFactors
public import CoreLean.WilsonLoop.Core.MeanTransportUnit
public import CoreLean.WilsonLoop.Core.StepMovedFieldLog
public import CoreLean.WilsonLoop.Core.StepMoveField
public import CoreLean.WilsonLoop.Core.SupportStepCoercive

/-!
# The coordinates of a field about the averages of a minimiser, and its gauge fixing

Core (`BALABAN_CORE.tex`), the proof of `lem:stage-coercive`, steps (3)(b) and (5).

* `exists_norm_mul_inv_sub_one_le_of_near_or_eq`: `lem:block-bond-comparison`, where in each of the two blocks the transports of both fields are near `id` or the two fields are equal (the second case is needed at the bonds with an end outside `𝒪`).
* `exists_stepMovedLayer_eq`: a field near `V₀` with the same averages is `Ψ(B)` for small coordinates `B`, and its distance from `V₀` is at most a multiple of `‖B‖`.
* `unitGaugeFixing_re_eq_gaugeFixingFunction`: the gauge-fixing function of the moved field is that of the unit lattice.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Cubes CubeGrid GaugeGroup LatticeKappa LatticePaths RelativeAverage

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **Two fields with the same average on a coarse bond** (Core, `lem:block-bond-comparison`), where in each block the transports of both fields are within `η'` of `id` or the fields are equal. -/
theorem exists_norm_mul_inv_sub_one_le_of_near_or_eq (hr : G.IsLogRadius r) (hG : G.LieInput) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ (S : Scales) (n : ℕ) (hn : n + 1 ≤ S.k) (c : Fin 4 × Site (S.cellNum (n + 1))) (V V' : GField G (S.cellNum n)) (η η' : ℝ), 1200 * (S.L : ℝ) ^ 2 * η ≤ η₀ → 0 ≤ η' →
      stepAverage S hr n hn V c.1 c.2 = stepAverage S hr n hn V' c.1 c.2 →
      (∀ p ∈ plaquettesIn (S.bondPts hn c), ‖((plaq V.toConfig p.2.1 p.2.2 p.1 : GLN) : Mat) - 1‖ ≤ η) →
      (∀ p ∈ plaquettesIn (S.bondPts hn c), ‖((plaq V'.toConfig p.2.1 p.2.2 p.1 : GLN) : Mat) - 1‖ ≤ η) →
      (∀ z ∈ S.bondPts hn c, (‖((((TransportRule.mean S hr hG).transport n hn V z : G.carrier) : GLN) : Mat) - 1‖ ≤ η' ∧
        ‖((((TransportRule.mean S hr hG).transport n hn V' z : G.carrier) : GLN) : Mat) - 1‖ ≤ η') ∨ S.EqOnBlock hn z V V') →
      ∀ (μ : Fin 4) (x : Site (S.cellNum n)), x ∈ S.bondPts hn c → x + unit _ μ ∈ S.bondPts hn c →
        ‖(((V μ x * (V' μ x)⁻¹ : G.carrier) : GLN) : Mat) - 1‖ ≤ 4 * η' + 1400 * S.L ^ 2 * η := by
  obtain ⟨η₁, hη₁, H₁⟩ := exists_norm_sub_one_le_of_parent_eq hr hG
  obtain ⟨η₂, hη₂, H₂⟩ := exists_norm_val_sub_transport_mul_stepAverage_le hr hG
  refine ⟨min η₁ η₂, lt_min hη₁ hη₂, fun S n hn c V V' η η' hη hη' hM hP hP' hT μ x hx hx' ↦ ?_⟩
  obtain ⟨p, hp⟩ := S.plaquettesIn_blockPts_nonempty hn c.2
  have hη0 : 0 ≤ η := (norm_nonneg _).trans (hP p (plaquettesIn_mono (S.blockPts_subset_bondPts (.inl rfl)) hp))
  have hLη : 0 ≤ (S.L : ℝ) ^ 2 * η := by positivity
  rw [Subgroup.coe_mul, Subgroup.coe_inv, LatticeKappa.norm_mul_inv_sub_one'' (G.unitary _ (Subtype.prop _))]
  rcases S.parent_add_unit_eq_or_of_mem_bondPts hn hx hx' with h | ⟨rfl, h₁, h₂⟩
  · -- a bond in one block
    have hsub := S.blockPts_subset_bondPts (hn := hn) (c := c) (Scales.mem_bondPts.1 hx)
    by_cases heq : S.EqOnBlock hn x V V'
    · have h0 : V μ x = V' μ x := heq (μ, x) (mem_bondsIn.2 ⟨CubeGrid.mem_children.2 rfl, CubeGrid.mem_children.2 h⟩)
      rw [h0, sub_self, norm_zero]; linarith
    have hnear : ∀ z ∈ S.blockPts hn (parent (S.cells n (by omega)) (S.cells (n + 1) hn) x), ‖((((TransportRule.mean S hr hG).transport n hn V z : G.carrier) : GLN) : Mat) - 1‖ ≤ η' ∧
        ‖((((TransportRule.mean S hr hG).transport n hn V' z : G.carrier) : GLN) : Mat) - 1‖ ≤ η' := fun z hz ↦ by
      refine (hT z (hsub hz)).resolve_right fun h' ↦ heq ?_
      rwa [Scales.EqOnBlock, Scales.mem_blockPts.1 hz] at h'
    have e₁ := H₁ S _ (Or.inr rfl) n hn _ V η η' (hη.trans (min_le_left _ _)) (fun p hp ↦ hP p (plaquettesIn_mono hsub hp)) (fun z hz ↦ (hnear z hz).1) μ x rfl h
    have e₂ := H₁ S _ (Or.inr rfl) n hn _ V' η η' (hη.trans (min_le_left _ _)) (fun p hp ↦ hP' p (plaquettesIn_mono hsub hp)) (fun z hz ↦ (hnear z hz).2) μ x rfl h
    rw [norm_sub_rev] at e₂
    have := norm_sub_le_norm_sub_add_norm_sub (((V μ x : G.carrier) : GLN) : Mat) 1 ((V' μ x : G.carrier) : GLN)
    linarith
  · -- a bond between the blocks
    have ht : TransportRule.ofRetained S hr hG .mean = TransportRule.mean S hr hG := rfl
    have hη₂' : (S.L : ℝ) ^ 2 * η ≤ η₂ := by
      have := hη.trans (min_le_right _ _); linarith
    have hdiff : ∀ z ∈ S.bondPts hn c, ‖((((TransportRule.mean S hr hG).transport n hn V z : G.carrier) : GLN) : Mat) - (((TransportRule.mean S hr hG).transport n hn V' z : G.carrier) : GLN)‖ ≤ 2 * η' := by
      intro z hz
      rcases hT z hz with ⟨a, b⟩ | h
      · rw [norm_sub_rev] at b
        have := norm_sub_le_norm_sub_add_norm_sub ((((TransportRule.mean S hr hG).transport n hn V z : G.carrier) : GLN) : Mat) 1 (((TransportRule.mean S hr hG).transport n hn V' z : G.carrier) : GLN)
        linarith
      · rw [TransportRule.transport_congr _ n hn _ _ z h, sub_self, norm_zero]; linarith
    have e := H₂ S .mean n hn V η hη0 hη₂' c.1 c.2 hP x h₁ h₂
    have e' := H₂ S .mean n hn V' η hη0 hη₂' c.1 c.2 hP' x h₁ h₂
    rw [ht] at e e'
    rw [hM] at e
    have d₁ := hdiff x hx
    have d₂ := hdiff _ hx'
    rw [← norm_inv_sub_inv_of_isU (isU_of_mem (Subtype.prop _)) (isU_of_mem (Subtype.prop _))] at d₁
    have hX := norm_mul_mul_sub_mul_mul_le (isU_of_mem ((TransportRule.mean S hr hG).transport n hn V x)⁻¹.2) (isU_of_mem (stepAverage S hr n hn V' c.1 c.2).2)
      (isU_of_mem ((TransportRule.mean S hr hG).transport n hn V (x + unit _ c.1)).2) (isU_of_mem ((TransportRule.mean S hr hG).transport n hn V' x)⁻¹.2)
      (isU_of_mem (stepAverage S hr n hn V' c.1 c.2).2) (isU_of_mem ((TransportRule.mean S hr hG).transport n hn V' (x + unit _ c.1)).2)
    rw [sub_self, norm_zero, add_zero] at hX
    rw [norm_sub_rev] at e'
    have t₁ := norm_sub_le_norm_sub_add_norm_sub (((V c.1 x : G.carrier) : GLN) : Mat)
      ((((TransportRule.mean S hr hG).transport n hn V x)⁻¹ * stepAverage S hr n hn V' c.1 c.2 * (TransportRule.mean S hr hG).transport n hn V (x + unit _ c.1) : G.carrier) : GLN) ((V' c.1 x : G.carrier) : GLN)
    have t₂ := norm_sub_le_norm_sub_add_norm_sub
      ((((((TransportRule.mean S hr hG).transport n hn V x)⁻¹ * stepAverage S hr n hn V' c.1 c.2 * (TransportRule.mean S hr hG).transport n hn V (x + unit _ c.1) : G.carrier) : GLN)) : Mat)
      ((((TransportRule.mean S hr hG).transport n hn V' x)⁻¹ * stepAverage S hr n hn V' c.1 c.2 * (TransportRule.mean S hr hG).transport n hn V' (x + unit _ c.1) : G.carrier) : GLN) ((V' c.1 x : G.carrier) : GLN)
    push_cast at t₁ t₂ e e' hX d₁ ⊢
    linarith

/-- **The gauge-fixing function of a moved field is that of the unit lattice** (Core, the proof of `lem:stage-coercive`, step (5)), if the transports of the reference field are `id`. -/
theorem unitGaugeFixing_re_eq_gaugeFixingFunction (hr : G.IsLogRadius r) (hG : G.LieInput) {S : Scales} {n : ℕ} (hn : n + 1 ≤ S.k) {Vu : Config N (S.L * S.cellNum (n + 1))} {A : Form1 N (S.L * S.cellNum (n + 1))}
    {V : GField G (S.cellNum n)} (hV : V.toConfig = (AverageHolo.moveC Vu A).cast (S.L_mul_cellNum_succ (by omega))) (P : Finset (Site (S.cellNum (n + 1))))
    (h1 : ∀ y ∈ P, ∀ x ∈ blockPtsNonCentre S.L, unitTransport S.L Vu y x = 1)
    (hmd : ∀ z ∈ S.offCentrePoints n hn P, S.MeanDomain hn (GaugeGroup.meanRadiusOf r) V.toConfig z) :
    (unitGaugeFixing S.L Vu P A).re = (TransportRule.mean S hr hG).gaugeFixingFunction n hn P V := by
  refine (congrArg Complex.re (unitGaugeFixing_apply (ys := P) _)).trans ?_
  symm
  refine (Scales.sum_offCentrePoints_blockPoint P _).trans (Eq.trans ?_ (Complex.re_sum _ _).symm)
  refine sum_congr rfl fun y hy ↦ Eq.trans ?_ (Complex.re_sum _ _).symm
  refine sum_congr rfl fun x hx ↦ ?_
  have hz : S.blockPoint hn y x ∈ S.offCentrePoints n hn P :=
    Scales.mem_offCentrePoints.2 ⟨by rwa [Scales.parent_blockPoint], Scales.blockCentre_blockPoint_ne_iff.2 hx⟩
  have hT := TransportRule.mean_transport_of_meanDomain hr hG hn (hmd _ hz)
  rw [hV, Scales.meanTrans_cast_blockPoint] at hT
  have hU : ((unitTransport S.L (AverageHolo.moveC Vu A) y x : GLN) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ := by
    rw [← hT]; exact G.unitary _ (Subtype.prop _)
  rw [h1 y hy x hx, _root_.inv_one, mul_one, RelativeAverage.aTerm, Complex.sub_re, Complex.one_re, RetainedSmallField.re_ntr_reW hU, ← hT]

/-- `Ψ(B)`, read on the unit lattice, is `e^{iB'}V`. -/
theorem toConfig_stepMovedLayer (hr : G.IsLogRadius r) {hG : G.LieInput} {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} (D : DomainSeq S e he R) {n : ℕ} (hn : n + 1 ≤ S.k) (hLo : Odd S.L) {Vu : GField G (S.L * S.cellNum (n + 1))}
    (hS : IsCoordinateSetting G r (D.stepCoordinateSets n hn) Vu.toConfig Vu.toConfig) {B : (D.stepCoordinateSets n hn).starBonds → LieSpace hG}
    (hB : ‖unitProj r S.L Vu.toConfig (D.stepCoordinateSets n hn).coarse (lieForm hG _ B)‖ ≤ unitFixedRadius r S.L) :
    (stepMovedLayer D hn r Vu B).toConfig = (AverageHolo.moveC Vu.toConfig (linearisedForm hG r S.L (D.stepCoordinateSets n hn) Vu.toConfig B)).cast (S.L_mul_cellNum_succ (by omega)) := by
  have h2 := GField.toConfig_glue_expChartAt hG (D.stepCoordinateSets n hn).fine (GField.restrict (D.stepCoordinateSets n hn).fine Vu) (linearisedField hG r S.L (D.stepCoordinateSets n hn) Vu.toConfig B) Vu
  rw [(IsRealCoordinateSetting.of_gField hS).lieForm_linearisedField hr hLo (S.two_le_cellNum _) hB, GField.glue_restrict] at h2
  rw [stepMovedLayer, GField.toConfig_cast]
  exact congrArg (fun X ↦ Config.cast (S.L_mul_cellNum_succ (by omega)) X) h2

/-- **A field near `V₀` with the same averages is `Ψ(B)` for small coordinates `B`** (Core, `thm:fluctuation-coordinates`(ii), as the proof of `lem:stage-coercive`, step (3)(b), uses it), and its distance from `V₀` is at most a multiple of `‖B‖`. -/
theorem exists_stepMovedLayer_eq (hr : G.IsLogRadius r) (hG : G.LieInput) {L : ℕ} (hLo : Odd L) :
    ∃ C : ℝ, 0 < C ∧ ∀ t₀ > (0 : ℝ), ∃ t > (0 : ℝ), ∀ {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] (D : DomainSeq S e he R) {n : ℕ} (hn : n + 1 ≤ S.k), S.L = L →
      ∀ {V₀ V₁ : GField G (S.cellNum n)} {Vu : GField G (S.L * S.cellNum (n + 1))}, Vu = V₀.cast (S.L_mul_cellNum_succ (by omega)).symm →
      IsCoordinateSetting G r (D.stepCoordinateSets n hn) Vu.toConfig Vu.toConfig →
      (∀ c ∈ S.bondsMeeting (n + 1) hn (D.Ω (n + 1)), stepAverage S hr n hn V₁ c.1 c.2 = stepAverage S hr n hn V₀ c.1 c.2) →
      (∀ c ∈ S.bondsMeeting (n + 1) hn (D.Ω (n + 1)), ∀ b ∈ S.bondsWithin n (by omega) (S.bondCells hn c), b ∉ S.bondsMeeting n (by omega) (D.Ω (n + 1)) → V₁ b.1 b.2 = V₀ b.1 b.2) →
      (∀ b ∈ S.bondsMeeting n (by omega) (D.Ω (n + 1)), ‖(((V₁ b.1 b.2 * (V₀ b.1 b.2)⁻¹ : G.carrier) : GLN) : Mat) - 1‖ ≤ t) →
      ∃ B : (D.stepCoordinateSets n hn).starBonds → LieSpace hG, ‖lieForm hG _ B‖ ≤ t₀ ∧ ‖unitProj r S.L Vu.toConfig (D.stepCoordinateSets n hn).coarse (lieForm hG _ B)‖ ≤ unitFixedRadius r S.L ∧
        (∀ b ∈ S.bondsMeeting n (by omega) (D.Ω (n + 1)), V₁ b.1 b.2 = stepMovedLayer D hn r Vu B b.1 b.2) ∧
        ∀ b ∈ S.bondsMeeting n (by omega) (D.Ω (n + 1)), ‖(((V₁ b.1 b.2 : G.carrier) : GLN) : Mat) - ((V₀ b.1 b.2 : G.carrier) : GLN)‖ ≤ C * ‖lieForm hG _ B‖ := by
  have hLp : 0 < L := hLo.pos
  have hq := unitConst_pos hr.pos hLp
  have hρ := unitFixedRadius_pos hr.pos hLp
  refine ⟨7 / 6 * (1 + 2 * L ^ 3 * unitConst r L), by positivity, fun t₀ ht₀ ↦ ?_⟩
  obtain ⟨a, ha⟩ : ∃ a, a = min t₀ (unitFixedRadius r L / (2 + 4 * L ^ 3 * unitConst r L)) := ⟨_, rfl⟩
  have ha0 : 0 < a := ha ▸ lt_min ht₀ (by positivity)
  have ha1 : (2 + 4 * L ^ 3 * unitConst r L) * a ≤ unitFixedRadius r L := by
    rw [ha, mul_comm]; exact (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  refine ⟨min r (a / 8), lt_min hr.pos (by positivity), fun {S e he R _} D {n} hn hSL {V₀ V₁ Vu} hVu hS havg hfix hnear ↦ ?_⟩
  subst hSL
  have hfix' : ∀ b ∈ (D.stepCoordinateSets n hn).fixedBonds, (V₁.cast (S.L_mul_cellNum_succ (by omega)).symm) b.1 b.2 = Vu b.1 b.2 := by
    intro b hb
    obtain ⟨c, hc, hbw⟩ := Scales.exists_mem_bondsWithin_bondCells_of_mem_fixedBonds hb
    have hnf : (S.unitBond n hn).symm b ∉ S.bondsMeeting n (by omega) (D.Ω (n + 1)) := fun hm ↦
      hb.1 (by have := (D.unitBond_mem_fine_stepCoordinateSets_iff hn).2 hm; rwa [Equiv.apply_symm_apply] at this)
    rw [hVu, GField.cast_apply_eq, GField.cast_apply_eq]
    exact hfix c hc _ hbw hnf
  have hco : coarseAverage hr (D.stepCoordinateSets n hn) (GField.glue (D.stepCoordinateSets n hn).fine (GField.restrict (D.stepCoordinateSets n hn).fine (V₁.cast (S.L_mul_cellNum_succ (by omega)).symm)) Vu) =
      coarseAverage hr (D.stepCoordinateSets n hn) Vu := by
    rw [coarseAverage_glue_restrict hLo (S.two_le_cellNum _) hfix']
    funext c
    have := havg c.1 c.2
    rw [hVu]
    exact this
  obtain ⟨B, hB, hBV⟩ := exists_fluctCoord_eq hLo (S.three_le_cellNum_succ hn) (hS.isReferenceFamily_singleton hr) ha0 ha1
    (Vj := GField.restrict (D.stepCoordinateSets n hn).fine (V₁.cast (S.L_mul_cellNum_succ (by omega)).symm)) (by rw [hco]; exact Set.mem_singleton _) fun b ↦ by
      obtain ⟨b', hb'⟩ := (S.unitBond n hn).surjective b.1
      have hm : b' ∈ S.bondsMeeting n (by omega) (D.Ω (n + 1)) := (D.unitBond_mem_fine_stepCoordinateSets_iff hn).1 (hb' ▸ b.2)
      obtain ⟨X, hX, hXe⟩ := exists_eq_expChart_mul_of_bondDeviation_le hr hG (V := V₀) (V' := V₁) (b := b') (t := min r (a / 8)) (lt_min hr.pos (by positivity)).le (min_le_left _ _)
        ((bondDeviation_le_ofReal_iff (lt_min hr.pos (by positivity)).le).2 (hnear b' hm))
      refine ⟨X, hX.trans (by linarith [min_le_right r (a / 8)]), ?_⟩
      rw [GField.restrict_apply, ← hb', Scales.unitBond_apply, hVu, GField.cast_apply_cast, GField.cast_apply_cast]
      exact hXe
  have hnp : ‖unitProj r S.L Vu.toConfig (D.stepCoordinateSets n hn).coarse (lieForm hG _ B)‖ ≤ unitFixedRadius r S.L := by
    refine (hS.norm_unitProj_le hr hLo (S.two_le_cellNum _) _).trans (le_trans ?_ ha1)
    have : 0 ≤ 2 * (S.L : ℝ) ^ 3 * unitConst r S.L := by positivity
    exact mul_le_mul (by linarith) hB (norm_nonneg _) (by positivity)
  have heq : ∀ b ∈ S.bondsMeeting n (by omega) (D.Ω (n + 1)), V₁ b.1 b.2 = stepMovedLayer D hn r Vu B b.1 b.2 := by
    intro b hb
    have h := (D.unitBond_mem_fine_stepCoordinateSets_iff hn).2 hb
    rw [Scales.unitBond_apply] at h
    have h1 := congrFun hBV ⟨_, h⟩
    rw [GField.restrict_apply, GField.cast_apply_cast] at h1
    rw [stepMovedLayer, GField.cast_apply_eq, GField.glue_of_mem h]
    exact h1.symm
  refine ⟨B, hB.trans (ha ▸ min_le_left _ _), hnp, heq, fun b hb ↦ ?_⟩
  have hSr := IsRealCoordinateSetting.of_gField hS
  rw [heq b hb, ← LatticeKappa.norm_mul_inv_sub_one'' (G.unitary _ (Subtype.prop _))]
  subst hVu
  rw [stepMovedLayer_apply hr hLo hSr hnp b, mul_inv_cancel_right, ← LieSpace.coe_expChart]
  refine (LieSpace.norm_expChart_sub_one_le _).trans ?_
  rw [val_latticeLayerField _ (hSr.linearisedForm_apply_mem_lie hr hLo (S.two_le_cellNum _) hnp)]
  exact ((norm_le_pi_norm _ _).trans (norm_le_pi_norm _ _)).trans (hS.norm_linearisedForm_le_mul hr hLo (S.two_le_cellNum _) hnp)

end CoreLean.WilsonLoop

end
