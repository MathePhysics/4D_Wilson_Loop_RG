module

public import CoreLean.RetainedVariationalConstraintChart
public import CoreLean.RetainedAdmissiblePairComplete
public import CoreLean.RetainedAdmissibleReal
public import CoreLean.RetainedLandauGaugeInitialScale

@[expose] public section

/-! The real axial representative and its local holomorphic extension. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages PairConcrete RetainedGauge
  LatticeKappa RetainedAdmissiblePair AverageHolo RelativeAverage WalkLocal LatticePaths
  LevelsBridge RegularAverages SFBounds BoxGeometry AxialStraightLattice Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "Forms[" S "]" => Form1 N (SequenceAverages.N0 S)

private theorem analyticAt_second_slice {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f : E × E → F} {x : E} (hf : AnalyticAt ℂ f (0, x)) :
    AnalyticAt ℂ (fun y => f (0, y)) x :=
  hf.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl

/-- The physical principal representative is real and axial on the real
slice of the existing admissible-pair chart. -/
theorem constraintChartMove_real_axial (S : SeqDom) (G : GaugeGroup N) (U : Cfg[S]) (A : Forms[S])
    {c₄ C₁ C₂ : ℝ} (hPair : AdmissiblePairAt G S U 0 A c₄ C₁ C₂)
    (hU : IsGField G U) (hA : ∀ μ x, A μ x ∈ G.lie) :
    IsGField G (constraintChartMove S U A) ∧ InAxialGauge S .mean U (constraintChartMove S U A) := by
  let W := moveC U (aC S • A)
  let u := principalAdmissibleTransformation S .mean U W
  have hu (x : Site (SequenceAverages.N0 S)) : u x = pairTransformation S U 0 A x := by
    simpa only [W, u, smul_zero, RelativeAverage.moveC_zero] using hPair.principal x
  have huG (x : Site (SequenceAverages.N0 S)) : u x ∈ G.carrier := by
    rw [hu x]
    exact hPair.real (fun _ _ => G.zero_mem_lie) hA x
  have hW (μ : Fin 4) (x : Site (SequenceAverages.N0 S)) : W μ x ∈ G.carrier :=
    G.carrier.mul_mem (exp_mem_of_lie G (G.smul_mem_lie (hA μ x) (a0 S))) (hU μ x)
  refine ⟨fun μ x => G.carrier.mul_mem (G.carrier.mul_mem (huG x) (hW μ x))
    (G.carrier.inv_mem (huG (x + unit _ μ))), ?_⟩
  have h := hPair.defined.1
  change InAxialGauge S .mean (moveC U (aC S • (0 : Forms[S])))
    ((moveC (moveC U (aC S • (0 : Forms[S]))) (aC S • A)).gauge
      (pairTransformation S U 0 A)) at h
  rw [smul_zero, RelativeAverage.moveC_zero, ← funext hu] at h
  exact h

/-- When the fine move already satisfies the axial equations, its canonical
admissible gauge equals the identity. -/
theorem principalAdmissibleTransformation_eq_one_of_axial_move
    (S : SeqDom) (G : GaugeGroup N) (U : Cfg[S]) (A : Forms[S]) {c₄ C₁ C₂ : ℝ}
    (hPair : AdmissiblePairAt G S U 0 A c₄ C₁ C₂)
    (hAxial : InAxialGauge S .mean U (moveC U (aC S • A))) :
    principalAdmissibleTransformation S .mean U (moveC U (aC S • A)) = fun _ => 1 := by
  let W := moveC U (aC S • A)
  let idGauge : Site (SequenceAverages.N0 S) → GLN := fun _ => 1
  let v := pairTransformation S U 0 A
  have hv : IsAdmissibleRepresentative S .mean U W v := by
    simpa only [W, v, smul_zero, RelativeAverage.moveC_zero] using hPair.defined
  have hCov := admissibleTransformationCovariant_of_domain S .mean U W v hv.2.2
  have hIdGauge {n : ℕ} (V : Config N n) : V.gauge (fun _ => 1) = V := by
    funext μ x
    simp only [Config.gauge, one_mul, _root_.inv_one, mul_one]
  have hCovId : AdmissibleTransformationCovariant S .mean U W idGauge := by
    intro p j hj y hy
    refine ⟨?_, (hCov p j hj y hy).2⟩
    intro x
    simp only [idGauge, Function.comp_def, hIdGauge, one_mul, _root_.inv_one, mul_one]
  have hIdAx : InAxialGauge S .mean U (W.gauge idGauge) := by
    simpa only [W, idGauge, hIdGauge] using hAxial
  have hCanonical : idGauge = admissibleTransformation S .mean U W :=
    admissibleTransformation_unique_of_covariant S .mean U W idGauge hIdAx (admissible_one S .mean U) hCovId
  have hPrincipal : principalAdmissibleTransformation S .mean U W = v := by
    funext x
    simpa only [W, v, smul_zero, RelativeAverage.moveC_zero] using hPair.principal x
  exact hPrincipal.trans ((admissibleTransformation_unique S .mean U W v hv).trans hCanonical.symm)

/-- The actual representative is holomorphic on the neighbourhood on
which the admissible-pair chart supplies the common formula. -/
theorem constraintChartMove_analyticAt (S : SeqDom) (G : GaugeGroup N) (U : Cfg[S]) (A : Forms[S])
    {c₄ C₁ C₂ : ℝ} (hNear : ∀ᶠ B in 𝓝 A, AdmissiblePairAt G S U 0 B c₄ C₁ C₂)
    (μ : Fin 4) (x : Site (SequenceAverages.N0 S)) :
    AnalyticAt ℂ (fun B => (constraintChartMove S U B μ x : Mat)) A := by
  let W (B : Forms[S]) := moveC U (aC S • B)
  let u (B : Forms[S]) := principalAdmissibleTransformation S .mean U (W B)
  have hAt : AdmissiblePairAt G S U 0 A c₄ C₁ C₂ := hNear.self_of_nhds
  have hu (z : Site (SequenceAverages.N0 S)) : AnalyticAt ℂ (fun B => (u B z : Mat)) A := by
    have hHol : AnalyticAt ℂ
        (fun p : Forms[S] × Forms[S] => (pairTransformation S U p.1 p.2 z : Mat)) (0, A) :=
      hAt.holomorphic z
    have hSeries : AnalyticAt ℂ (fun B => (pairTransformation S U 0 B z : Mat)) A :=
      analyticAt_second_slice hHol
    refine hSeries.congr ?_
    filter_upwards [hNear] with B hB
    have he := congrArg (fun w : Matˣ => (w : Mat)) (hB.principal z)
    simpa only [W, u, smul_zero, RelativeAverage.moveC_zero] using he.symm
  have hW : AnalyticAt ℂ (fun B => (W B μ x : Mat)) A := by
    simp only [W, moveC, Pi.smul_apply, Units.val_mul, expU_val]
    have hCoord := analyticAt_coord μ x A
    have hExp : AnalyticAt ℂ (NormedSpace.exp : Mat → Mat)
        (Complex.I • ((aC S) • A μ x : Mat)) := NormedSpace.exp_analytic _
    have hArg : AnalyticAt ℂ (fun B : Forms[S] => Complex.I • (aC S • B μ x)) A :=
      (hCoord.fun_const_smul (c := aC S)).fun_const_smul (c := Complex.I)
    have hExpB : AnalyticAt ℂ (fun B : Forms[S] =>
        NormedSpace.exp (Complex.I • (aC S • B μ x))) A := hExp.comp_of_eq hArg rfl
    exact hExpB.fun_mul analyticAt_const
  change AnalyticAt ℂ (fun B => ((W B).gauge (u B) μ x : Mat)) A
  simp only [Config.gauge, Units.val_mul]
  exact ((hu x).fun_mul hW).fun_mul (inv_analyticAt (hu (x + unit _ μ)))

/-- Small physical gauge fields and perturbations put the principal chart
in the real axial representative, with analytic dependence on the perturbation. -/
theorem retained_constraintChart_representative (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (h : ℕ) (hh : 1 ≤ h) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (S : SeqDom), hS S = h →
      2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
      ∀ (U : Cfg[S]) (α : ℝ), 0 ≤ α → (S.L : ℝ)^2 * α ≤ ε → IsGField G U →
      (∀ j ≤ S.k, ∀ μ ν x, μ ≠ ν → PlaqIn (S.ef ⁻¹' S.Ω j) μ ν x →
        hs ((plaq U μ ν x : Mat) - 1) ≤ α * (a0 S / sp S.L S.k j)^2) →
      ∀ (A : Forms[S]), (∀ μ x, vectorBlockSpacing S x * ‖A μ x‖ < ε / 2) →
      (∀ μ x, A μ x ∈ G.lie) →
      IsGField G (constraintChartMove S U A) ∧ InAxialGauge S .mean U (constraintChartMove S U A) ∧
      ∀ μ x, AnalyticAt ℂ (fun B => (constraintChartMove S U B μ x : Mat)) A := by
  obtain ⟨c₄, _, ε, C₁, C₂, _, _, hε, _, _, _, _, _, hChart⟩ :=
    retained_admissible_pair_small_fields_all_scales G hGc h hh (r₀ := 1) zero_lt_one
  refine ⟨ε, hε, ?_⟩
  intro S hS' hRM U α hα hSmall hU hP A hA hLie
  have hCharts (B : Forms[S]) (hB : ∀ μ x, vectorBlockSpacing S x * ‖B μ x‖ ≤ ε / 2) :
      AdmissiblePairAt G S U 0 B c₄ C₁ C₂ :=
    (hChart S hS' hRM U 0 B α hα hSmall hU hP fun μ x =>
      ⟨by simpa only [Pi.zero_apply, norm_zero, mul_zero] using (half_pos hε).le, hB μ x⟩).1
  have hWithin : ∀ᶠ B : Forms[S] in 𝓝 A, ∀ μ x, vectorBlockSpacing S x * ‖B μ x‖ < ε / 2 := by
    refine eventually_all.2 fun μ => eventually_all.2 fun x => ?_
    have hc := ((analyticAt_coord μ x A).continuousAt.norm).const_mul (vectorBlockSpacing S x)
    exact hc.eventually_lt continuousAt_const (hA μ x)
  have hNear : ∀ᶠ B in 𝓝 A, AdmissiblePairAt G S U 0 B c₄ C₁ C₂ :=
    hWithin.mono fun B hB => hCharts B (fun μ x => (hB μ x).le)
  obtain ⟨hReal, hAxial⟩ := constraintChartMove_real_axial S G U A hNear.self_of_nhds hU hLie
  exact ⟨hReal, hAxial, constraintChartMove_analyticAt S G U A hNear⟩

/-- The physical layer equation for the series relative average in the
principal representative, on the quantitative row chart. -/
theorem constraintChartMove_series_identity (S : SeqDom) (G : GaugeGroup N) (U : Cfg[S])
    (A : Forms[S]) {c₄ C₁ C₂ α t : ℝ} (hPair : AdmissiblePairAt G S U 0 A c₄ C₁ C₂)
    (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM) (c : LBond S) (b : Fin 4 → ℤ)
    (hb : baseOf (hS S) S.mT S.k b c.scale c.scale = crd S c.scale c.val.2.1)
    (hChart : AdmissibleChartLevels G S U (aC S • A) c.scale c.val.2.2 b α t) :
    LayerConstraintIdentityAt S U A
      (principalAdmissibleTransformation S .mean U (moveC U (aC S • A))) c := by
  let u := pairTransformation S U 0 A
  have hu : principalAdmissibleTransformation S .mean U (moveC U (aC S • A)) = u := by
    funext x
    simpa only [u, smul_zero, RelativeAverage.moveC_zero] using hPair.principal x
  have hSpec : IsAdmissibleRepresentative S .mean U (moveC U (aC S • A)) u := by
    simpa only [u, smul_zero, RelativeAverage.moveC_zero] using hPair.defined
  rw [hu]
  exact retained_layerConstraintIdentityAt_of_chart S G U A u c b hRM
    (fun _ hj => RetainedInteriorAveragesStep.level_size S hj) hSpec.2.1 hSpec.1 hSpec.2.2 hb hChart

/-- On the small chart, equality of the series relative averages is
equivalent to equality of the data of the two principal representatives. -/
theorem constraintChartMove_series_data_iff (S : SeqDom) (U : Cfg[S]) (A B : Forms[S])
    (hA : ∀ c, LayerConstraintIdentityAt S U A
      (principalAdmissibleTransformation S .mean U (moveC U (aC S • A))) c)
    (hB : ∀ c, LayerConstraintIdentityAt S U B
      (principalAdmissibleTransformation S .mean U (moveC U (aC S • B))) c)
    (hSmallA : ∀ c : LBond S, ‖(c.ac : ℂ) • relativeAverage S U A c‖ < Real.log 2)
    (hSmallB : ∀ c : LBond S, ‖(c.ac : ℂ) • relativeAverage S U B c‖ < Real.log 2) :
    layerData S (constraintChartMove S U A) = layerData S (constraintChartMove S U B) ↔
      relativeAverage S U A = relativeAverage S U B := by
  let V₀ := layerData S U
  let V (C : Forms[S]) := layerData S (constraintChartMove S U C)
  let Q (C : Forms[S]) (c : LBond S) :=
    constraintQuotientWithFactor S (fun D => constraintFactor S .mean D V₀) (V C) V₀ c
  have hChart (C : Forms[S]) (hC : ∀ c, LayerConstraintIdentityAt S U C
      (principalAdmissibleTransformation S .mean U (moveC U (aC S • C))) c)
      (hSmall : ∀ c : LBond S, ‖(c.ac : ℂ) • relativeAverage S U C c‖ < Real.log 2) :
      (∀ c, ‖(Q C c : Mat) - 1‖ < 1) ∧
        relativeAverage S U C = constraintField S .mean (V C) V₀ := by
    refine ⟨?_, funext fun c => (hC c).2 (hSmall c)⟩
    intro c
    have hEq : expU (Complex.I • ((c.ac : ℂ) • relativeAverage S U C c)) = Q C c := (hC c).1
    rw [← hEq, expU_val]
    apply norm_exp_sub_one_lt_one
    rw [norm_smul, Complex.norm_I, one_mul]
    exact hSmall c
  obtain ⟨hQA, hRelA⟩ := hChart A hA hSmallA
  obtain ⟨hQB, hRelB⟩ := hChart B hB hSmallB
  rw [hRelA, hRelB]
  exact ⟨fun h => congrArg (fun D => constraintField S .mean D V₀) h,
    constraintField_injective_on_chart S (V A) (V B) V₀ hQA hQB⟩

/-- The relative average on a layer row is real whenever the two-block
chart consists of a real reference field and a small real perturbation. -/
theorem relativeAverage_real_on_row_chart (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (h : ℕ) (hh : 1 ≤ h) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (S : SeqDom), hS S = h →
      ∀ (U : Cfg[S]), IsGField G U → ∀ (A : Forms[S]), (∀ μ x, A μ x ∈ G.lie) →
      ∀ (α t : ℝ), 0 ≤ α → α ≤ ε → 0 ≤ t → t ≤ ε →
      ∀ (c : LBond S) (b : Fin 4 → ℤ),
      baseOf (hS S) S.mT S.k b c.scale c.scale = crd S c.scale c.val.2.1 →
      AdmissibleChartLevels G S U (aC S • A) c.scale c.val.2.2 b α t →
      relativeAverage S U A c ∈ G.lie := by
  obtain ⟨r, hr, hReal⟩ := gchainV_real_of_local_chart G hGc h hh
  refine ⟨r / 2, half_pos hr, ?_⟩
  intro S hS' U hU A hA α t hα hαr ht htr c b hb hChart
  subst h
  let n := c.scale
  let d := c.val.2.2
  let base := baseOf (hS S) S.mT S.k b n
  let V := VBchain (hS S) S.mT S.k G U
  let A₀ := aC S • A
  let B := BchainV (hS S) S.mT S.k V A₀
  let L : ℝ := ((2 * hS S + 1 : ℕ) : ℝ)
  have hL : 1 ≤ L := by
    change (1 : ℝ) ≤ (((2 * hS S + 1 : ℕ) : ℝ))
    exact_mod_cast (Nat.succ_le_succ (Nat.zero_le (2 * hS S)))
  have hA₀ : ∀ μ x, A₀ μ x ∈ G.lie := fun μ x => G.smul_mem_lie (hA μ x) (a0 S)
  have h2α : 2 * α ≤ r := by
    simpa only [mul_comm α (2 : ℝ)] using (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mp hαr
  have h2t : 2 * t ≤ r := by
    simpa only [mul_comm t (2 : ℝ)] using (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mp htr
  have hSize (l : ℕ) (hl : l < n) : 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l :=
    RetainedInteriorAveragesStep.level_size S (hl.trans_le c.property.1)
  have hRealAt := hReal S.mT S.k n c.property.1 d b hSize V
    (VBchain_mem (hS S) S.mT S.k G hGc U hU) A₀ hA₀
  have hP (l : ℕ) (hl : l < n) (ρ : Fin 4) (x : Fin 4 → ℤ) (hx : RB (hS S) n d (l + 1) x ρ)
      (μ ν : Fin 4) (z : Site (nn (hS S) S.mT S.k l))
      (hz : PlaqIn (boxR (img (hS S) (base l) l x) (loD (hS S)) (hiD (hS S) ρ ρ)) μ ν z) :
      hs ((plaq (V l) μ ν z : Mat) - 1) ≤ r := by
    have hLinv : (L^2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hL)
    have hPow : ((L^2)⁻¹)^(n - l) ≤ 1 := pow_le_one₀ (by positivity) hLinv
    have hBound := hChart.2.1 l hl ρ x hx μ ν z hz
    exact hBound.trans ((mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hα hPow)
      (by norm_num)).trans h2α)
  have hB (l : ℕ) (hl : l < n) (ρ : Fin 4) (x : Fin 4 → ℤ) (hx : RB (hS S) n d l x ρ) :
      ‖B l ρ (img (hS S) (base l) l x)‖ ≤ r := by
    have hInv : (L^(n - l))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hL)
    exact (hChart.2.2.1 l hl.le ρ x hx).trans
      ((mul_le_of_le_one_right (mul_nonneg (by norm_num) ht) hInv).trans h2t)
  have hTop : img (hS S) (base n) n 0 = crd S n c.val.2.1 := by
    rw [img, show qt (hS S) n 0 = 0 by funext i; simp [qt], ofs_zero]
    exact hb
  have hRel := Bseq_eq_BchainV_on_chart S U A₀ n c.property.1 d b hSize V
    (fun l hl μ x hx => (hChart.1 l hl μ x hx).1) n le_rfl d 0 (RB_top S n d)
  have hBreal := (hRealAt hP hB n le_rfl).1 d 0 (RB_top S n d)
  have hScaled : PairConcrete.remMap S (fun _ => True) (fun W : GLN => LogM (W : Mat)) U c A ∈ G.lie := by
    change Bseq (hS S) S.mT S.k (fun _ => True) (fun W : GLN => LogM (W : Mat)) U A₀
      n d (crd S n c.val.2.1) ∈ G.lie
    rw [← hTop, hRel]
    exact hBreal
  have hc : (c.ac : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr c.ac_pos.ne'
  have hEq : relativeAverage S U A c = (c.ac : ℂ)⁻¹ •
      PairConcrete.remMap S (fun _ => True) (fun W : GLN => LogM (W : Mat)) U c A := by
    rw [← scaledRelativeAverage_eq_remMap, smul_smul, inv_mul_cancel₀ hc, one_smul]
  rw [hEq, show (c.ac : ℂ)⁻¹ = ((c.ac)⁻¹ : ℝ) from (Complex.ofReal_inv _).symm]
  exact G.smul_mem_lie hScaled _

end

end CoreLean.RetainedVariational
