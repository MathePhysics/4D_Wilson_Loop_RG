import CoreLean.RetainedLandauGaugeStatement
import CoreLean.RetainedLandauGaugeStepOperators
import CoreLean.RetainedFluctuationPropagatorGaugeBound
import CoreLean.Logarithm
import CoreLean.CubicBound

/-! The constraint equation at the initial scale of the Landau induction. -/

namespace CoreLean.RetainedGauge

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators PairConcrete MultiscaleAverages
open SFBounds SmallFieldBlocks WalkLocal WalkBridge CompressedInverse
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} {S : SeqDom}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "logUnit" => (fun W : Matˣ => LogM (W : Mat))

/-- The nonlinear sequence remainder is zero at scale zero and the
relative average is the original form at the same fine bond. -/
theorem relativeAverage_scale_zero (U₀ : Cfg) (A : Forms) (c : LBond S) (hc : c.scale = 0) :
    relativeAverage S U₀ A c = A c.val.2.2 (crd S 0 c.val.2.1) := by
  have hj : c.val.1 = 0 := hc
  have hQ := Qseq_scale_zero S (fun _ => True) logUnit U₀ A c hj
  have hB : remMap S (fun _ => True) logUnit U₀ c A =
      aC S • A c.val.2.2 (crd S 0 c.val.2.1) := by
    obtain ⟨⟨j, x, i⟩, h⟩ := c
    simp only at hj
    subst j
    rfl
  have hL : RemainderLink.Lseq S (fun _ => True) logUnit U₀ c A =
      aC S • A c.val.2.2 (crd S 0 c.val.2.1) := by
    rw [RemainderLink.Lseq_apply, RemainderLink.ac_eq, hj, pow_zero, one_mul, hQ]
  rw [relativeAverage, RemainderLink.Cseq, hB, hL, sub_self, smul_zero, add_zero, hQ]

/-- At scale zero the constraint contains no lower-layer site factors. -/
theorem constraintField_scale_zero (t : TransportRule) (V V₀ : LBond S → Matˣ)
    (c : LBond S) (hc : c.scale = 0) :
    constraintField S t V V₀ c =
      (Complex.I * aC S)⁻¹ • LogM ((V c * (V₀ c)⁻¹ : Matˣ) : Mat) := by
  have hj : c.val.1 = 0 := hc
  have hs : (c.ac : ℂ) = aC S := by
    rw [RemainderLink.ac_eq, hj, pow_zero, one_mul]
  simp only [constraintField, hc, hs, constraintFactor, inv_one, one_mul, mul_one]

private theorem averagedGauge_one (S : SeqDom) (t : TransportRule)
    (U₀ : Config N (SequenceAverages.N0 S)) :
    ∀ j, averagedGauge S t U₀ (fun _ => 1) j = fun _ => 1 := by
  intro j
  induction j with
  | zero => rfl
  | succ j ih =>
    funext y
    simp only [averagedGauge, ih, inv_one, one_mul, mul_one, mul_inv_cancel, expMeanLog,
      Units.val_one, LogM_one, Finset.sum_const_zero, smul_zero, expU_zero]

/-- The identity is admissible at every depth. -/
theorem admissible_one (S : SeqDom) (t : TransportRule) (U₀ : Config N (SequenceAverages.N0 S)) :
    Admissible S t U₀ (fun _ => 1) := by
  intro y
  rw [averagedGauge_one]

/-- All bonds of the zero truncation are on its fine layer. -/
theorem truncate_zero_bond_scale (S : SeqDom) (c : LBond (S.truncate 0)) :
    c.scale = 0 := by
  by_contra h
  have he := truncate_Ω_of_lt S (Nat.pos_of_ne_zero h)
  rcases c.property.2.2.1 with hx | hx <;>
    change _ ∈ (S.truncate 0).Ω c.scale at hx <;> rw [he] at hx <;> exact hx

/-- The fine bond viewed as a data bond of the zero truncation. -/
def initialBond (S : SeqDom) (μ : Fin 4) (x : Site (SequenceAverages.N0 S)) :
    LBond (S.truncate 0) := by
  refine ⟨(0, S.ef x, μ), Nat.zero_le _, S.ef_mem_TL0 x, Or.inl ?_, ?_, ?_⟩
  · change S.ef x ∈ (S.truncate 0).Ω 0
    rw [truncate_Ω_of_le _ le_rfl, S.Ω_zero]
    exact Set.mem_univ _
  · change S.ef x ∉ (S.truncate 0).Ω 1
    rw [truncate_Ω_of_lt _ (by decide : 0 < 1)]
    exact Set.notMem_empty _
  · change _ ∉ (S.truncate 0).Ω 1
    rw [truncate_Ω_of_lt _ (by decide : 0 < 1)]
    exact Set.notMem_empty _

/-- The scale-zero data are the fine bond values. -/
theorem layerData_scale_zero (U : Cfg) (c : LBond S) (hc : c.scale = 0) :
    layerData S U c = U c.val.2.2 (crd S 0 c.val.2.1) := by
  obtain ⟨⟨j, y, μ⟩, h⟩ := c
  change j = 0 at hc
  subst j
  rfl

set_option maxHeartbeats 1400000 in
-- Choose the same Lie logarithm for the field and for its layer data.
/-- The real logarithm and the exact constraint at depth zero. -/
theorem retained_landau_initial_chart (G : GaugeGroup N) (hGc : IsClosed G.mats) :
    ∃ r : ℝ, 0 < r ∧ ∀ (S : SeqDom) (U₀ U : Config N (SequenceAverages.N0 S)) (α₁ : ℝ),
      LatticeKappa.IsGField G U₀ → LatticeKappa.IsGField G U → α₁ ≤ r →
      (∀ c : LBond (S.truncate 0),
        ‖((layerData (S.truncate 0) U c * (layerData (S.truncate 0) U₀ c)⁻¹ : Matˣ) : Mat) - 1‖
          ≤ α₁) →
      ∃ A : Form1 N (SequenceAverages.N0 S), (∀ μ x, A μ x ∈ G.lie) ∧
        U = AverageHolo.moveC U₀ (aC S • A) ∧
        (∀ μ x, a0 S * ‖A μ x‖ ≤ Real.pi / 2 * α₁) ∧
        relativeAverage (S.truncate 0) U₀ A =
          constraintField (S.truncate 0) .mean (layerData (S.truncate 0) U)
            (layerData (S.truncate 0) U₀) := by
  obtain ⟨r, hr, _, hChart⟩ := GaugeGroup.chart_ii (G := G) hGc
  refine ⟨r, hr, ?_⟩
  intro S U₀ U α₁ hU₀ hU hα hData
  let T := S.truncate 0
  have hRatio (μ : Fin 4) (x : Site (SequenceAverages.N0 S)) :
      ‖((U μ x * (U₀ μ x)⁻¹ : Matˣ) : Mat) - 1‖ ≤ α₁ := by
    let c := initialBond S μ x
    have h := hData c
    rw [layerData_scale_zero (S := T) U c rfl, layerData_scale_zero (S := T) U₀ c rfl] at h
    change ‖((U μ (crd S 0 (S.ef x)) * (U₀ μ (crd S 0 (S.ef x)))⁻¹ : Matˣ) : Mat) - 1‖
      ≤ α₁ at h
    rwa [crd_zero_emb S x] at h
  have hExp (μ : Fin 4) (x : Site (SequenceAverages.N0 S)) :=
    hChart (U μ x * (U₀ μ x)⁻¹) (G.carrier.mul_mem (hU μ x) (G.carrier.inv_mem (hU₀ μ x)))
      ((hRatio μ x).trans hα)
  choose X hLie hNorm hExp hLog hUnique using hExp
  let A : Form1 N (SequenceAverages.N0 S) := fun μ x => (a0 S)⁻¹ • X μ x
  have ha := a0_pos S
  have hScaled (μ : Fin 4) (x : Site (SequenceAverages.N0 S)) : (aC S • A) μ x = X μ x := by
    change (a0 S : ℂ) • ((a0 S)⁻¹ • X μ x) = X μ x
    rw [← Complex.coe_smul, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ ha.ne',
      Complex.ofReal_one, one_smul]
  refine ⟨A, fun μ x => ?_, ?_, ?_, ?_⟩
  · simpa only [A, Complex.coe_smul] using G.smul_mem_lie (hLie μ x) (a0 S)⁻¹
  · funext μ x
    have he : expU (Complex.I • X μ x) = U μ x * (U₀ μ x)⁻¹ := Units.ext (hExp μ x)
    rw [AverageHolo.moveC, hScaled, he, mul_assoc, inv_mul_cancel, mul_one]
  · intro μ x
    have hB := (ChartBounds.chart_iii (hLie μ x).1 (hNorm μ x).le).2.1
    rw [hExp μ x] at hB
    change a0 S * ‖(a0 S)⁻¹ • X μ x‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha.le), ← mul_assoc,
      mul_inv_cancel₀ ha.ne', one_mul]
    exact hB.trans (mul_le_mul_of_nonneg_left (hRatio μ x) (by positivity))
  · funext c
    have hc := truncate_zero_bond_scale S c
    rw [relativeAverage_scale_zero (S := T) U₀ A c hc, constraintField_scale_zero _ _ _ c hc,
      layerData_scale_zero (S := T) U c hc, layerData_scale_zero (S := T) U₀ c hc]
    let μ := c.val.2.2
    let x := crd S 0 c.val.2.1
    change (a0 S)⁻¹ • X μ x = (Complex.I * aC S)⁻¹ • LogM ((U μ x * (U₀ μ x)⁻¹ : Matˣ) : Mat)
    rw [hLog μ x]
    rw [smul_smul, mul_inv_rev, mul_assoc, inv_mul_cancel₀ Complex.I_ne_zero, mul_one]
    rw [← Complex.ofReal_inv, Complex.coe_smul]

set_option maxHeartbeats 1400000 in
-- At depth zero every nonempty domain has the fine spacing.
/-- The elementary difference bounds which start the Landau induction. -/
theorem zero_depth_regional_bound (S : SeqDom) {G : GaugeGroup N}
    (U₀ : Config N (SequenceAverages.N0 S)) (hU₀ : LatticeKappa.IsGField G U₀)
    (A : Form1 N (SequenceAverages.N0 S)) {M : ℝ} (hM : 0 ≤ M)
    (hVal : ∀ μ x, a0 S * ‖A μ x‖ ≤ M) :
    RegionalGaugeBounds (S.truncate 0) U₀ A (36 * M) := by
  let T := S.truncate 0
  let a := a0 S
  let m₀ := M / a
  let m₁ := 2 * a⁻¹ * m₀
  have ha : 0 < a := a0_pos S
  have hm₀ : 0 ≤ m₀ := by dsimp only [m₀]; positivity
  have hm₁ : 0 ≤ m₁ := by dsimp only [m₁]; positivity
  have hNorma : ‖aC T‖ = a := by
    change ‖(a : ℂ)‖ = a
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
  have hf (μ : Fin 4) (x : Site (SequenceAverages.N0 S)) : ‖A μ x‖ ≤ m₀ :=
    (le_div_iff₀ ha).2 (by rw [mul_comm]; exact hVal μ x)
  have hFw (ν μ : Fin 4) (x : Site (SequenceAverages.N0 S)) :
      ‖Dfw (aC T) U₀ ν (A μ) x‖ ≤ m₁ := by
    rw [Dfw, norm_smul, norm_inv, hNorma]
    have h := norm_sub_le (Ad (U₀ ν x) (A μ (x + unit _ ν))) (A μ x)
    rw [GaugeGroup.opNorm_Ad (hU₀ ν x)] at h
    calc
      _ ≤ a⁻¹ * (m₀ + m₀) := mul_le_mul_of_nonneg_left
        (h.trans (add_le_add (hf μ _) (hf μ x))) (by positivity)
      _ = _ := by dsimp only [m₁]; ring
  have hTr (ν : Fin 4) (x : Site (SequenceAverages.N0 S)) (Z : Mat) :
      ‖Ad (U₀.val ⟨x, ν, false⟩) Z‖ ≤ 2 * ‖Z‖ := by
    rw [GaugeGroup.opNorm_Ad (LatticeKappa.IsGField.val_mem hU₀ _)]
    linarith [norm_nonneg Z]
  intro j hj μ x hx
  have hj₀ : j = 0 := by
    by_contra h
    rw [truncate_Ω_of_lt S (Nat.pos_of_ne_zero h)] at hx
    exact hx
  subst j
  dsimp only
  have hSpacing : sp (S.truncate 0).L (S.truncate 0).k 0 = a := by
    change sp S.L S.k 0 = a0 S
    simp only [sp, pow_zero, one_mul]
  rw [hSpacing]
  refine ⟨(hVal μ x).trans (by linarith), ?_, ?_, ?_⟩
  · intro ν
    refine (mul_le_mul_of_nonneg_left (hFw ν μ x) (sq_nonneg _)).trans ?_
    have he : a ^ 2 * m₁ = 2 * M := by dsimp only [m₁, m₀]; field_simp
    rw [he]
    linarith
  · have h := norm_DsD_le (aC T) U₀ A μ x (fun ν _ => hTr ν x)
      (fun ν _ y _ => ⟨hFw ν μ y, hFw μ ν y⟩)
    rw [hNorma] at h
    refine (mul_le_mul_of_nonneg_left h (pow_nonneg ha.le 3)).trans_eq ?_
    dsimp only [m₁, m₀]
    field_simp
    ring
  · have hterm (ν : Fin 4) :
        ‖Dbw (aC T) U₀ ν (Dfw (aC T) U₀ ν (A μ)) x‖ ≤ 3 * a⁻¹ * m₁ := by
      have h := norm_dbw_le (aC T) U₀ ν x (Dfw (aC T) U₀ ν (A μ)) (hTr ν x)
      rw [hNorma] at h
      refine h.trans ?_
      have hd := add_le_add (mul_le_mul_of_nonneg_left (hFw ν μ (x - unit _ ν)) (by norm_num : 0 ≤ (2 : ℝ)))
        (hFw ν μ x)
      exact (mul_le_mul_of_nonneg_left hd (inv_nonneg.mpr ha.le)).trans_eq (by ring)
    have hLap : ‖Lap (aC T) U₀ (A μ) x‖ ≤ 12 * a⁻¹ * m₁ := by
      unfold Lap
      exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun ν _ => hterm ν).trans_eq (by simp; ring))
    refine (mul_le_mul_of_nonneg_left hLap (pow_nonneg ha.le 3)).trans ?_
    have he : a ^ 3 * (12 * a⁻¹ * m₁) = 24 * M := by
      dsimp only [m₁, m₀]
      field_simp
      ring
    rw [he]
    linarith

/-- At depth zero the scalar average reads every fine site, so it is injective. -/
theorem qprime_truncate_zero_injective (S : SeqDom) (U₀ : Config N (SequenceAverages.N0 S)) :
    Function.Injective (Qpseq (S.truncate 0) (fun _ => True) logUnit U₀) := by
  intro f g h
  funext x
  let T := S.truncate 0
  have hx : (0, S.ef x) ∈ T.detSet := by
    refine ⟨Nat.zero_le _, ⟨?_, S.ef_mem_TL0 x⟩, ?_⟩
    · rw [truncate_Ω_of_le _ le_rfl, S.Ω_zero]
      exact Set.mem_univ _
    · rw [truncate_Ω_of_lt _ (by decide : 0 < 1)]
      exact Set.notMem_empty _
  let y : BPt T := ⟨(0, S.ef x), hx⟩
  have hAt := congrFun h y
  rw [Qpseq_scale_zero T _ _ U₀ f y rfl, Qpseq_scale_zero T _ _ U₀ g y rfl] at hAt
  have hCoord : crd T 0 y.val.2 = x := crd_zero_emb S x
  rwa [hCoord] at hAt

set_option maxHeartbeats 1400000 in
-- At depth zero the coarse identity detects every scalar Green response.
/-- The scalar gauge remainder vanishes in the base of the induction. -/
theorem landau_projection_truncate_zero [NeZero N] (S : SeqDom) {G : GaugeGroup N}
    (hG : G.LieInput) (ΩD : Set (Tor (ellT S.L S.mT))) (U₀ : Config N (SequenceAverages.N0 S))
    (hWide : WideDom (S.truncate 0) (S.ef ⁻¹' ΩD))
    (hInv : RetainedPropagatorInvertible hG (S := S.truncate 0) ΩD U₀)
    (f : Form0 N (SequenceAverages.N0 S)) :
    RsD (S.truncate 0) hG (fun _ => True) logUnit U₀ 1 (S.ef ⁻¹' ΩD) f = 0 := by
  let T := S.truncate 0
  let D := T.ef ⁻¹' ΩD
  let P := piF0 hG D
  let Rf := RsD T hG (fun _ => True) logUnit U₀ 1 D f
  let Δ := DeltaP T (fun _ => True) logUnit U₀ 1
  have hW : ∀ y ∈ detB T.toDomSeq, ∀ x ∈ Blk T.toDomSeq (T.toDomSeq.sc y) y,
      Wf T U₀ y x ∈ G.complexified := by
    intro y _ x _
    have hsc : T.toDomSeq.sc y = 0 := by
      by_contra! h
      have hm := T.ef_mem_sc y
      change T.ef y ∈ (S.truncate 0).Ω (T.toDomSeq.sc y) at hm
      rw [truncate_Ω_of_lt S (Nat.pos_of_ne_zero h)] at hm
      exact hm
    unfold Wf
    simp only [hsc]
    split
    · exact G.complexified.one_mem
    · exact G.complexified.one_mem
  have hCoarse := correctionGreen_coarse_zero T hG ΩD U₀ hWide hW hInv.2.1 f
  have hGf : correctionGreen T hG ΩD U₀ f = 0 := by
    apply qprime_truncate_zero_injective S U₀
    rw [map_zero]
    exact hCoarse
  have hP : P Rf = Rf := retainedFluctuation_RsD_supported (S := T) hG ΩD U₀ f
  have h := P_T_cinv (T := Δ) (piF0_idem hG D) hInv.1 Rf
  change P (Δ (correctionGreen T hG ΩD U₀ f)) = P Rf at h
  rw [hGf, map_zero, map_zero, hP] at h
  exact h.symm

/-- A fine bond outside the retained Dirichlet bonds belongs to layer zero.
Its field is therefore bounded by the relative-average data at that layer. -/
theorem gauge_exterior_field_bound
    {ΩD : Set (Tor (ellT S.L S.mT))} (hWide : S.IsWide ΩD)
    (U₀ : Cfg) (A : Forms) {M : ℝ}
    (hAverage : ∀ c : LBond S, c.ac * ‖relativeAverage S U₀ A c‖ ≤ M)
    (μ : Fin 4) (x : Site (SequenceAverages.N0 S))
    (hx : S.ef x ∉ ΩD ∨ S.ef (x + unit _ μ) ∉ ΩD) :
    a0 S * ‖A μ x‖ ≤ M := by
  let y := x + unit (SequenceAverages.N0 S) μ
  have hy : S.ef y = S.ef x + step S 0 μ := by
    dsimp only [y]
    rw [SFBounds.ef_add_unit]
    funext ν
    by_cases hν : ν = μ <;> simp [SeqDom.bend, SequenceIndex.step, hν]
  have hDist : dist (S.ef x) (S.ef y) ≤ 2 * sp S.L S.k 0 := by
    dsimp only [y]
    rw [SFBounds.ef_add_unit]
    linarith only [S.dist_bend 0 (S.ef x) μ, (Lattices.sp_pos (k := S.k) S.Lpos 0).le]
  have hΓ : S.ef x ∈ S.Γ 0 ∧ S.ef y ∈ S.Γ 0 := by
    rcases hx with hx | hy
    · exact ⟨(S.wide_domain_i hWide (S.ef_mem_TL0 x) (Or.inl hx)).1,
        (S.wide_domain_i hWide (S.ef_mem_TL0 y)
          (Or.inr ⟨S.ef x, hx, by simpa only [dist_comm] using hDist⟩)).1⟩
    · exact ⟨(S.wide_domain_i hWide (S.ef_mem_TL0 x) (Or.inr ⟨S.ef y, hy, hDist⟩)).1,
        (S.wide_domain_i hWide (S.ef_mem_TL0 y) (Or.inl hy)).1⟩
  have hLayer : SequenceIndex.IsLayerBond S (0, S.ef x, μ) := by
    refine ⟨Nat.zero_le _, S.ef_mem_TL0 x, Or.inl hΓ.1.1.1, hΓ.1.2, ?_⟩
    rw [← hy]
    exact hΓ.2.2
  let c : LBond S := ⟨(0, S.ef x, μ), hLayer⟩
  have h := hAverage c
  rw [relativeAverage_scale_zero U₀ A c rfl] at h
  change sp S.L S.k 0 * ‖A μ (crd S 0 (S.ef x))‖ ≤ M at h
  rw [crd_zero_emb S x] at h
  simpa only [sp, pow_zero, one_mul] using h

/-- The base case of the Landau induction, with the identity transformation. -/
theorem retained_landau_initial [NeZero N] (G : GaugeGroup N) (hG : G.LieInput)
    (hGc : IsClosed G.mats) :
    ∃ r : ℝ, 0 < r ∧ ∀ (S : SeqDom) (ΩD : Set (Tor (ellT S.L S.mT)))
      (U₀ U : Config N (SequenceAverages.N0 S)) (α₁ : ℝ),
      WideDom (S.truncate 0) (S.ef ⁻¹' ΩD) →
      RetainedPropagatorInvertible hG (S := S.truncate 0) ΩD U₀ →
      LatticeKappa.IsGField G U₀ → LatticeKappa.IsGField G U → 0 ≤ α₁ → α₁ ≤ r →
      (∀ c : LBond (S.truncate 0),
        ‖((layerData (S.truncate 0) U c * (layerData (S.truncate 0) U₀ c)⁻¹ : Matˣ) : Mat) - 1‖
          ≤ α₁) →
      RetainedLandauGaugeAt (S.truncate 0) hG ΩD U₀ U α₁ (18 * Real.pi) := by
  obtain ⟨r, hr, H⟩ := retained_landau_initial_chart G hGc
  refine ⟨r, hr, ?_⟩
  intro S ΩD U₀ U α₁ hWide hInv hU₀ hU hα₁ hα hData
  obtain ⟨A, hA, hMove, hVal, hEq⟩ := H S U₀ U α₁ hU₀ hU hα hData
  let T := S.truncate 0
  refine ⟨fun _ => 1, A, fun _ => G.carrier.one_mem, admissible_one T .mean U₀,
    hA, ?_, ?_, ?_, hEq⟩
  · have hId : U.gauge (fun _ => 1) = U := by
      funext μ x
      simp [Config.gauge]
    simp only [inv_one]
    change U.gauge (fun _ => 1) = AverageHolo.moveC U₀ (aC S • A)
    exact hId.trans hMove
  · exact landau_projection_truncate_zero S hG ΩD U₀ hWide hInv (Ds1 (aC T) U₀ A)
  · have h := zero_depth_regional_bound S U₀ hU₀ A (by positivity : 0 ≤ Real.pi / 2 * α₁) hVal
    convert h using 1
    ring

end

end CoreLean.RetainedGauge
