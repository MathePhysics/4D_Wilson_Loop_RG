import CoreLean.PairQuadraticProbe
import CoreLean.LocalLevels
import CoreLean.RegionalLevelData

/-! The multiscale derivatives of the field in a layer chart. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages
  RelativeAverage RegularAverages AxialStraightLattice SFBounds
  BlockFormDirichlet.LayerBump ConcretePairing PairConcrete
open Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] (S : SeqDom)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
set_option hygiene false in
local notation "Fine" => Site (SequenceAverages.N0 S)
set_option hygiene false in
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
set_option hygiene false in
local notation "Layer" => LBond S
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
set_option hygiene false in
local notation "h₀" => hS S
set_option hygiene false in
local notation "Nₗ" => nn (hS S) S.mT S.k
set_option hygiene false in
local notation "V[" U "]" => Mpow (hS S) S.mT S.k (fun _ => True) logM U

private theorem layerBase_up (c : Layer) (l : ℕ) (hl : l < c.scale) :
    up h₀ S.mT S.k l (layerChartBase S c (l + 1)) = layerChartBase S c l :=
  LevelsBridge.base_up h₀ S.mT S.k _ c.scale l hl (hl.trans_le c.property.1)

/-- The image of a regional bond on level l of the chart for a layer bond. -/
private def layerRegion (c : Layer) (l : ℕ) : Set (Fin 4 × Site (Nₗ l)) :=
  {b | ∃ x, RB h₀ c.scale c.1.2.2 l x b.1 ∧ b.2 = img h₀ (layerChartBase S c l) l x}

set_option maxHeartbeats 1800000 in
-- Transfer the local logarithm chart through the closed family of averaging boxes.
private theorem layerBseq_analyticAt_of_boxes (U : Config N (SequenceAverages.N0 S)) (c : Layer)
    (hn : ∀ l, 4 * h₀ + 4 ≤ Nₗ l)
    (hBoxes : SFAnalytic.AveragingBoxesGood (layerChartBase S c) c.scale c.1.2.2 V[U])
    {l : ℕ} (hl : l ≤ c.scale) {i : Fin 4} {z : Site (Nₗ l)} (hz : (i, z) ∈ layerRegion S c l) :
    AnalyticAt ℂ (fun A : Forms => Bseq h₀ S.mT S.k (fun _ => True) logM U
      (aC S • A) l i z) 0 := by
  have hClosed : LocalLevels.ConeClosed h₀ S.mT S.k (layerRegion S c) c.scale := by
    rintro l hl ρ y ⟨x, hx, rfl⟩ ν z hz₁ hz₂
    rw [LevelsBridge.up_img h₀ S.mT S.k (layerChartBase S c) l
      (hl.trans_le c.property.1) (layerBase_up S c l hl) x hx.1] at hz₁ hz₂
    obtain ⟨x', hLat, h₁, h₂, hImg⟩ :=
      box_site (hn l) (layerChartBase S c l) hx.1 hx.2.1 hx.2.2 ⟨hz₁, hz₂⟩
    exact ⟨x', ⟨hLat, h₁, h₂⟩, hImg⟩
  have hLocal : ∀ l < c.scale, ∀ ρ y, (ρ, y) ∈ layerRegion S c (l + 1) →
      LocalLevels.AnAt (V[U] l) (up h₀ S.mT S.k l y) ρ h₀ := by
    rintro l hl ρ y ⟨x, hx, rfl⟩
    rw [LevelsBridge.up_img h₀ S.mT S.k (layerChartBase S c) l
      (hl.trans_le c.property.1) (layerBase_up S c l hl) x hx.1]
    obtain ⟨h₁, h₂, h₃⟩ := hBoxes l hl ρ x hx.1 hx.2.1 hx.2.2
    exact relLog_analyticAt h₁ h₂ h₃
  have ha := LocalLevels.Bseq_comp_analyticAt h₀ S.mT S.k (fun _ => True) logM U
    (layerRegion S c) c.scale c.property.1 hClosed hLocal l hl i z hz
  have hs : AnalyticAt ℂ (fun A : Forms => aC S • A) 0 := analyticAt_id.fun_const_smul
  exact ha.comp_of_eq hs (smul_zero _)

/-- The quadratic derivative of the actual layer average exists under
the logarithm chart conditions on the layer region. -/
theorem layer_remMap_contDiffAt_of_boxes (U : Config N (SequenceAverages.N0 S)) (c : Layer)
    (hn : ∀ l, 4 * h₀ + 4 ≤ Nₗ l)
    (hBoxes : SFAnalytic.AveragingBoxesGood (layerChartBase S c) c.scale c.1.2.2 V[U]) :
    ContDiffAt ℂ 2 (remMap S (fun _ => True) logM U c) 0 := by
  have h := crd_ef S c.property.1 (initialFine_inLat S c)
  rw [ef_initialFine] at h
  change crd S c.scale c.1.2.1 = layerChartBase S c c.scale at h
  have hh : (c.1.2.2, crd S c.scale c.1.2.1) ∈ layerRegion S c c.scale := by
    refine ⟨0, RB_top S _ _, ?_⟩
    rw [img_top, h]
  have ha := layerBseq_analyticAt_of_boxes S U c hn hBoxes le_rfl hh
  exact ha.contDiffAt

/-- The small level data on the chart of an actual layer bond. -/
abbrev LayerAverageLevelData (U : Config N (SequenceAverages.N0 S)) (c : Layer) (e : ℝ) :=
  RegionalLevelData (layerChartBase S c) c.scale c.1.2.2 V[U] e

set_option hygiene false in
local notation "Lc" => (((2 * hS S + 1 : ℕ) : ℂ))
set_option hygiene false in
local notation "Lr" => (((2 * hS S + 1 : ℕ) : ℝ))

/-- The linear layer average in the chart units of each level. -/
def layerLineFirst (U : Config N (SequenceAverages.N0 S)) (A : Forms)
    (l : ℕ) : Form1 N (Nₗ l) :=
  Lc ^ l • Qcomp h₀ S.mT S.k (fun _ => True) logM U l (aC S • A)

private theorem layerLineFirst_add (U : Config N (SequenceAverages.N0 S)) (A B : Forms)
    (l : ℕ) : layerLineFirst S U (A + B) l = layerLineFirst S U A l + layerLineFirst S U B l := by
  simp only [layerLineFirst, smul_add, map_add]

private theorem layerLineFirst_sub (U : Config N (SequenceAverages.N0 S)) (A B : Forms)
    (l : ℕ) : layerLineFirst S U (A - B) l = layerLineFirst S U A l - layerLineFirst S U B l := by
  simp only [layerLineFirst, smul_sub, map_sub]

open scoped Classical in
private def layerSecondRecursion (U : Config N (SequenceAverages.N0 S)) (A : Forms) :
    ∀ l, Form1 N (Nₗ l)
  | 0 => 0
  | l + 1 => fun ρ y =>
    let w := up h₀ S.mT S.k l y
    let X := restrictF (layerLineFirst S U A l) (InBoxB w h₀ ρ)
    Lc • Qlin (V[U] l) w ρ h₀ (layerSecondRecursion U A l) +
      fderiv ℂ (fun B => fderiv ℂ (fun B' => Crem (V[U] l) B' w ρ h₀) B X) 0 X

private theorem layer_relLog_chart_eq_active (U : Config N (SequenceAverages.N0 S)) (c : Layer)
    (hn : ∀ l < c.scale, 4 * h₀ + 4 ≤ Nₗ l) {e : ℝ} (d : LayerAverageLevelData S U c e)
    {l : ℕ} (hl : l < c.scale) {ρ : Fin 4} {x : Fin 4 → ℤ}
    (hx : RB h₀ c.scale c.1.2.2 (l + 1) x ρ) :
    let y := img h₀ (layerChartBase S c l) l x
    (fun B => relLog (V[U] l) B y ρ h₀) =
      fun B => relLog (AverageHolo.moveC (d.reference l) (d.relative l)) B y ρ h₀ := by
  intro y
  apply relLog_fun_local (by have := hn l hl; omega)
  intro ν z hz hz'
  obtain ⟨w, hw, h₁, h₂, rfl⟩ :=
    box_site (hn l hl) (layerChartBase S c l) hx.1 hx.2.1 hx.2.2 ⟨hz, hz'⟩
  exact d.agrees l hl ν w ⟨hw,h₁,h₂⟩

/-- The physical first variation obeys the one-step average on the layer chart. -/
theorem layerLineFirst_rec_active (U : Config N (SequenceAverages.N0 S)) (c : Layer)
    (hn : ∀ l < c.scale, 4 * h₀ + 4 ≤ Nₗ l) {e : ℝ} (d : LayerAverageLevelData S U c e) (A : Forms)
    {l : ℕ} (hl : l < c.scale) {ρ : Fin 4} {x : Fin 4 → ℤ}
    (hx : RB h₀ c.scale c.1.2.2 (l + 1) x ρ) :
    layerLineFirst S U A (l + 1) ρ (img h₀ (layerChartBase S c (l + 1)) (l + 1) x) =
      Lc • Qlin (AverageHolo.moveC (d.reference l) (d.relative l))
        (img h₀ (layerChartBase S c l) l x) ρ h₀ (layerLineFirst S U A l) := by
  have hup := LevelsBridge.up_img h₀ S.mT S.k (layerChartBase S c) l
    (hl.trans_le c.property.1) (layerBase_up S c l hl) x hx.1
  have hh := layer_relLog_chart_eq_active S U c hn d hl hx
  dsimp only at hh
  have hQ : Qlin (V[U] l) (img h₀ (layerChartBase S c l) l x) ρ h₀ =
      Qlin (AverageHolo.moveC (d.reference l) (d.relative l))
        (img h₀ (layerChartBase S c l) l x) ρ h₀ := by
    rw [Qlin, Qlin, hh]
  simp only [layerLineFirst, Pi.smul_apply, LevelsBridge.qcomp_succ_apply, hup,
    hQ, map_smul, smul_smul, pow_succ]
  congr 1
  ring

private theorem layer_relLog_chart_eq (U : Config N (SequenceAverages.N0 S)) (c : Layer)
    (hn : ∀ l, 4 * h₀ + 4 ≤ Nₗ l) {e : ℝ} (d : LayerAverageLevelData S U c e)
    {l : ℕ} (hl : l < c.scale) {ρ : Fin 4} {x : Fin 4 → ℤ}
    (hx : RB h₀ c.scale c.1.2.2 (l + 1) x ρ) :
    let y := img h₀ (layerChartBase S c l) l x
    (fun B => relLog (V[U] l) B y ρ h₀) =
      fun B => relLog (AverageHolo.moveC (d.reference l) (d.relative l)) B y ρ h₀ :=
  layer_relLog_chart_eq_active S U c (fun l _ => hn l) d hl hx

/-- The first variation when the lattice-size bound is given at all levels. -/
theorem layerLineFirst_rec (U : Config N (SequenceAverages.N0 S)) (c : Layer)
    (hn : ∀ l, 4 * h₀ + 4 ≤ Nₗ l) {e : ℝ} (d : LayerAverageLevelData S U c e) (A : Forms)
    {l : ℕ} (hl : l < c.scale) {ρ : Fin 4} {x : Fin 4 → ℤ}
    (hx : RB h₀ c.scale c.1.2.2 (l + 1) x ρ) :
    layerLineFirst S U A (l + 1) ρ (img h₀ (layerChartBase S c (l + 1)) (l + 1) x) =
      Lc • Qlin (AverageHolo.moveC (d.reference l) (d.relative l))
        (img h₀ (layerChartBase S c l) l x) ρ h₀ (layerLineFirst S U A l) :=
  layerLineFirst_rec_active S U c (fun l _ => hn l) d A hl hx

open scoped Classical in
private theorem layerSecondRecursion_rec (U : Config N (SequenceAverages.N0 S)) (c : Layer)
    (hn : ∀ l, 4 * h₀ + 4 ≤ Nₗ l) {e : ℝ} (d : LayerAverageLevelData S U c e) (A : Forms)
    {l : ℕ} (hl : l < c.scale) {ρ : Fin 4} {x : Fin 4 → ℤ}
    (hx : RB h₀ c.scale c.1.2.2 (l + 1) x ρ) :
    let y := img h₀ (layerChartBase S c l) l x
    let V := AverageHolo.moveC (d.reference l) (d.relative l)
    let X := restrictF (layerLineFirst S U A l) (InBoxB y h₀ ρ)
    layerSecondRecursion S U A (l + 1) ρ (img h₀ (layerChartBase S c (l + 1)) (l + 1) x) =
      Lc • Qlin V y ρ h₀ (layerSecondRecursion S U A l) +
        fderiv ℂ (fun B => fderiv ℂ (fun B' => Crem V B' y ρ h₀) B X) 0 X := by
  intro y V X
  have hup := LevelsBridge.up_img h₀ S.mT S.k (layerChartBase S c) l
    (hl.trans_le c.property.1) (layerBase_up S c l hl) x hx.1
  have hh : (fun B => relLog (V[U] l) B y ρ h₀) = fun B => relLog V B y ρ h₀ :=
    layer_relLog_chart_eq S U c hn d hl hx
  have hQ : Qlin (V[U] l) y ρ h₀ = Qlin V y ρ h₀ := by
    rw [Qlin, Qlin, hh]
  have hC : (fun B => Crem (V[U] l) B y ρ h₀) = fun B => Crem V B y ρ h₀ := by
    funext B
    simp only [Crem, congrFun hh B, hQ]
  simp only [layerSecondRecursion, hup]
  change _ = Lc • Qlin V y ρ h₀ (layerSecondRecursion S U A l) +
    fderiv ℂ (fun B => fderiv ℂ (fun B' => Crem V B' y ρ h₀) B X) 0 X
  have hRestrict : restrictF (layerLineFirst S U A l)
      (InBoxB (up h₀ S.mT S.k l (img h₀ (layerChartBase S c (l + 1)) (l + 1) x)) h₀ ρ) = X := by
    funext ν z
    dsimp only [restrictF, X, y]
    simp only [hup]
  rw [hQ, hC, hRestrict]

private theorem layerLine_differentiable_ball (U : Config N (SequenceAverages.N0 S)) (c : Layer)
    (hn : ∀ l, 4 * h₀ + 4 ≤ Nₗ l)
    (hBoxes : SFAnalytic.AveragingBoxesGood (layerChartBase S c) c.scale c.1.2.2 V[U])
    (A : Forms) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ l < c.scale, ∀ ν x, RB h₀ c.scale c.1.2.2 l x ν →
      ∀ s ∈ Metric.ball (0 : ℂ) ε,
        DifferentiableAt ℂ (fun t : ℂ => Bseq h₀ S.mT S.k (fun _ => True) logM U
          (aC S • (t • A)) l ν (img h₀ (layerChartBase S c l) l x)) s := by
  have hUniform : ∀ᶠ s in 𝓝 (0 : ℂ), ∀ l : Fin c.scale,
      ∀ b : Fin 4 × Site (Nₗ l), b ∈ layerRegion S c l →
      DifferentiableAt ℂ (fun t : ℂ => Bseq h₀ S.mT S.k (fun _ => True) logM U
        (aC S • (t • A)) l b.1 b.2) s := by
    refine Filter.eventually_all.2 fun l => Filter.eventually_all.2 fun b => ?_
    by_cases hb : b ∈ layerRegion S c l
    · have h := layerBseq_analyticAt_of_boxes S U c hn hBoxes l.isLt.le hb
      have hs : AnalyticAt ℂ (fun t : ℂ => t • A) 0 := analyticAt_id.smul analyticAt_const
      have hLine := h.comp_of_eq hs (zero_smul ℂ A)
      exact hLine.eventually_analyticAt.mono fun _ ht _ => ht.differentiableAt
    · exact Eventually.of_forall fun _ h => (hb h).elim
  obtain ⟨ε, hε, hBall⟩ := Metric.mem_nhds_iff.1 hUniform
  refine ⟨ε, hε, fun l hl ν x hx s hs => ?_⟩
  exact hBall hs ⟨l, hl⟩ (ν, img h₀ (layerChartBase S c l) l x) ⟨x, hx, rfl⟩

set_option maxHeartbeats 3000000 in
-- Instantiate the second derivative theorem with the concrete recursions.
private theorem layerLineSecond_recursion (h : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (S : SeqDom), hS S = h → ∀ (U : Config N (SequenceAverages.N0 S)) (c : Layer)
      (hn : ∀ l, 4 * h₀ + 4 ≤ Nₗ l)
      (hBoxes : SFAnalytic.AveragingBoxesGood (layerChartBase S c) c.scale c.1.2.2 V[U])
      {e : ℝ} (he : 0 ≤ e) (heδ : e ≤ δ) (d : LayerAverageLevelData S U c e) (A : Forms)
      {l : ℕ} (hl : l ≤ c.scale) {ν : Fin 4} {x : Fin 4 → ℤ} (hx : RB h₀ c.scale c.1.2.2 l x ν),
      layerLineSecond S U A l ν (img h₀ (layerChartBase S c l) l x) =
        layerSecondRecursion S U A l ν (img h₀ (layerChartBase S c l) l x) := by
  obtain ⟨δ, hδ, hDerivs⟩ := forms_second_deriv (N := N) h
  refine ⟨δ, hδ, ?_⟩
  intro S hSeq U c hn hBoxes e he heδ d A l hl ν x hx
  subst h
  obtain ⟨ε, hε, hHol⟩ := layerLine_differentiable_ball S U c hn hBoxes A
  let base := layerChartBase S c
  let Bf (s : ℂ) := Bseq h₀ S.mT S.k (fun _ => True) logM U (aC S • (s • A))
  let D := layerLineFirst S U A
  let P := layerSecondRecursion S U A
  have hRec (k : ℕ) (hk : k < c.scale) (ρ : Fin 4) (y : Fin 4 → ℤ)
      (hy : RB h₀ c.scale c.1.2.2 (k + 1) y ρ) (s : ℂ) :
      Bf s (k + 1) ρ (img h₀ (base (k + 1)) (k + 1) y) =
        relLog (AverageHolo.moveC (d.reference k) (d.relative k)) (Bf s k)
          (img h₀ (base k) k y) ρ h₀ := by
    have hup := LevelsBridge.up_img h₀ S.mT S.k base k
      (hk.trans_le c.property.1) (layerBase_up S c k hk) y hy.1
    simp only [Bf, Bseq, hup]
    exact congrFun (layer_relLog_chart_eq S U c hn d hk hy) _
  have hSmall (k : ℕ) (hk : k < c.scale) :
      0 ≤ d.curvature k ∧ 0 ≤ d.size k ∧ d.curvature k ≤ δ ∧ d.size k ≤ δ := by
    obtain ⟨h₁, h₂, h₃⟩ := d.small k hk
    have hL : 1 ≤ Lr := by exact_mod_cast (show 1 ≤ 2 * h₀ + 1 by omega)
    have hp := inv_le_one_of_one_le₀ (one_le_pow₀ (n := c.scale - k) hL)
    have hh := h₃.trans ((mul_le_mul_of_nonneg_left hp he).trans_eq (mul_one e))
    exact ⟨h₁, h₂, le_trans (by linarith) heδ, le_trans (by linarith) heδ⟩
  have hInit (ρ : Fin 4) (y : Fin 4 → ℤ) :
      (∀ s, Bf s 0 ρ (img h₀ (base 0) 0 y) = s • (aC S • A) ρ (img h₀ (base 0) 0 y)) ∧
      D 0 ρ (img h₀ (base 0) 0 y) = (aC S • A) ρ (img h₀ (base 0) 0 y) ∧
      P 0 ρ (img h₀ (base 0) 0 y) = 0 := by
    refine ⟨fun s => ?_, ?_, rfl⟩
    · simp only [Bf, Bseq, Pi.smul_apply, smul_comm (aC S) s]
    · simp only [D, layerLineFirst, pow_zero, one_smul, Qcomp_zero, LinearMap.id_apply]
  have hf := hDerivs c.scale c.1.2.2 Nₗ hn base d.reference d.relative D P Bf (aC S • A)
    d.curvature d.size ε d.isGaugeField
    (fun k hk ρ y hy h₁ h₂ => by
      let hy' : RB h₀ c.scale c.1.2.2 (k + 1) y ρ := ⟨hy,h₁,h₂⟩
      obtain ⟨hb, ha⟩ := d.boxBounds k hk ρ y hy'
      exact ⟨hb, ha, hRec k hk ρ y hy', layerLineFirst_rec S U c hn d A hk hy',
        layerSecondRecursion_rec S U c hn d A hk hy'⟩)
    hSmall hε (fun k hk ρ y h₀' h₁ h₂ => hHol k hk ρ y ⟨h₀',h₁,h₂⟩)
    (fun ρ y _ _ _ => hInit ρ y) l hl ν x hx.1 hx.2.1 hx.2.2
  exact hf.2.deriv

set_option maxHeartbeats 3200000 in
-- Use the established linear bound at every level of the same region.
private theorem layerLineFirst_sup_bound (h : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (S : SeqDom), hS S = h → ∀ (U : Config N (SequenceAverages.N0 S)) (c : Layer)
      (hn : ∀ l, 4 * h₀ + 4 ≤ Nₗ l)
      {e : ℝ} (he : 0 ≤ e) (heδ : e ≤ δ) (d : LayerAverageLevelData S U c e)
      (A : Forms) {m : ℝ} (hm : 0 ≤ m) (hA : ∀ b ∈ layerAverageSupport S c, ‖A b.2 b.1‖ ≤ m)
      {l : ℕ} (hl : l ≤ c.scale) {ν : Fin 4} {x : Fin 4 → ℤ} (hx : RB h₀ c.scale c.1.2.2 l x ν),
      ‖layerLineFirst S U A l ν (img h₀ (layerChartBase S c l) l x)‖ ≤
        (Real.exp 1 * (a0 S * m)) * Lr ^ l := by
  obtain ⟨δ₀, C, hδ₀, hC, hLinear⟩ := linear_forms_bound (N := N) h
  refine ⟨min δ₀ (1 / (C + 1)), lt_min hδ₀ (by positivity), ?_⟩
  intro S hSeq U c hn e he heδ d A m hm hA l hl ν x hx
  subst h
  let s₀ := a0 S * m
  let τ (k : ℕ) := if k < c.scale then d.curvature k + d.size k else 0
  let s (k : ℕ) := s₀ * ∏ r ∈ Finset.range k, (Lr + C * τ r)
  let base := layerChartBase S c
  let D := layerLineFirst S U A
  have hs₀ : 0 ≤ s₀ := mul_nonneg (a0_pos S).le hm
  have hL3 : (3 : ℝ) ≤ Lr := by
    have hh := one_le_hS S S.three_le_L
    exact_mod_cast (show 3 ≤ 2 * h₀ + 1 by omega)
  have hL : 0 < Lr := by linarith
  have hτ (k : ℕ) : 0 ≤ τ k := by
    unfold τ
    split_ifs with hk
    · exact add_nonneg (d.small k hk).1 (d.small k hk).2.1
    · exact le_rfl
  have hCe : C * e ≤ 1 := by
    have h := (le_div_iff₀ (show 0 < C + 1 by positivity)).mp (heδ.trans (min_le_right _ _))
    nlinarith only [h, he]
  have hScale (k : ℕ) (hk : k < c.scale) :
      0 ≤ d.curvature k ∧ 0 ≤ d.size k ∧ d.curvature k ≤ δ₀ ∧ d.size k ≤ δ₀ ∧
        0 ≤ s k ∧ s (k + 1) = (Lr + C * (d.curvature k + d.size k)) * s k := by
    obtain ⟨h₁, h₂, h₃⟩ := d.small k hk
    have hL' : 1 ≤ Lr := by linarith
    have hp := inv_le_one_of_one_le₀ (one_le_pow₀ (n := c.scale - k) hL')
    have hh := h₃.trans ((mul_le_mul_of_nonneg_left hp he).trans_eq (mul_one e))
    refine ⟨h₁, h₂, (show d.curvature k ≤ e by linarith).trans (heδ.trans (min_le_left _ _)),
      (show d.size k ≤ e by linarith).trans (heδ.trans (min_le_left _ _)), ?_, ?_⟩
    · exact mul_nonneg hs₀ (Finset.prod_nonneg fun r _ => by have := hτ r; positivity)
    · simp only [s, Finset.prod_range_succ, τ, ite_eq_left hk]
      ring
  have hInit (ρ : Fin 4) (y : Fin 4 → ℤ) (hy : RB h₀ c.scale c.1.2.2 0 y ρ) :
      ‖D 0 ρ (img h₀ (base 0) 0 y)‖ ≤ s 0 := by
    have hBase : base 0 = initialFine S c := baseOf_zero S (initialFine_inLat S c)
    have hSite := hA _ (layer_chart_bond_mem S c y ρ hy)
    simp only [D, layerLineFirst, pow_zero, one_smul, Qcomp_zero, LinearMap.id_apply,
      Pi.smul_apply, hBase, img_zero, norm_smul, aC, Complex.norm_real,
      Real.norm_of_nonneg (a0_pos S).le, s, Finset.range_zero, Finset.prod_empty, mul_one]
    exact mul_le_mul_of_nonneg_left hSite (a0_pos S).le
  have h := hLinear c.scale c.1.2.2 Nₗ hn base d.reference
    (fun k => AverageHolo.moveC (d.reference k) (d.relative k)) d.relative D d.curvature d.size s
    d.isGaugeField (fun _ _ _ _ _ _ _ => rfl)
    (fun k hk ρ y hy h₁ h₂ => d.boxBounds k hk ρ y ⟨hy,h₁,h₂⟩)
    (fun k hk ρ y hy h₁ h₂ => layerLineFirst_rec S U c hn d A hk ⟨hy,h₁,h₂⟩)
    hScale (fun ρ y hy h₁ h₂ => hInit ρ y ⟨hy,h₁,h₂⟩) l hl ν x hx.1 hx.2.1 hx.2.2
  have hSum : ∑ k ∈ Finset.range l, τ k ≤ e := by
    have hGeom := geom_partial hL3 c.scale c.scale le_rfl
    rw [Nat.sub_self, pow_zero, _root_.inv_one, mul_one] at hGeom
    calc
      _ ≤ ∑ k ∈ Finset.range c.scale, τ k :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hl) (fun k _ _ => hτ k)
      _ ≤ ∑ k ∈ Finset.range c.scale, e * (Lr ^ (c.scale - k))⁻¹ :=
        Finset.sum_le_sum fun k hk => by
          simpa only [τ, ite_eq_left (Finset.mem_range.mp hk)] using
            (d.small k (Finset.mem_range.mp hk)).2.2
      _ ≤ e * (1 / 2) := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hGeom he
      _ ≤ e := by linarith
  have hExponent : C * (∑ k ∈ Finset.range l, τ k) / Lr ≤ 1 := by
    apply (div_le_iff₀ hL).mpr
    have := (mul_le_mul_of_nonneg_left hSum hC).trans hCe
    linarith
  calc
    _ ≤ s l := h
    _ ≤ s₀ * (Lr ^ l * Real.exp (C * (∑ k ∈ Finset.range l, τ k) / Lr)) :=
      mul_le_mul_of_nonneg_left (prod_le_exp hL hC τ hτ l) hs₀
    _ ≤ s₀ * (Lr ^ l * Real.exp 1) := by gcongr
    _ = _ := by dsimp only [s₀]; ring

open scoped Classical in
set_option maxHeartbeats 4000000 in
-- Combine the regional estimates with the physical fine-to-layer scaling.
/-- Uniform single-bond quadratic bounds for the actual layer averages
once the relative fields and plaquettes on their charts satisfy the
levelwise smallness inequalities. -/
theorem C2_single_le_of_small_level_data_uniform (h : ℕ) (hh : 1 ≤ h) :
    ∃ δ K : ℝ, 0 < δ ∧ 0 ≤ K ∧
      ∀ (S : SeqDom), hS S = h → ∀ (U : Config N (SequenceAverages.N0 S)) (c : Layer)
        (hn : ∀ l, 4 * h₀ + 4 ≤ Nₗ l)
        {e : ℝ} (he : 0 ≤ e) (heδ : e ≤ δ) (d : LayerAverageLevelData S U c e),
      ContDiffAt ℂ 2 (remMap S (fun _ => True) logM U c) 0 ∧
      ∀ (A : Forms) (i : Fin 4) (x : Fine) (Z : Mat) (m : ℝ), 0 ≤ m →
        (∀ b ∈ layerAverageSupport S c, ‖A b.2 b.1‖ ≤ m) →
        ‖C2 S (fun _ => True) logM U (sgl S i x Z) A c‖ ≤
          if (x, i) ∈ layerAverageSupport S c
          then K * c.ac * ((a0 S)^4 / c.ac^4) * ‖Z‖ * m else 0 := by
  obtain ⟨δD, hδD, hDeriv⟩ := layerLineSecond_recursion (N := N) h
  obtain ⟨δL, hδL, hLinear⟩ := layerLineFirst_sup_bound (N := N) h
  obtain ⟨δA, hδA, hGood⟩ := SFAnalytic.averagingBoxesGood_of_perturbed_levels (N := N) h
  obtain ⟨δQ, C, C₂, hδQ, hC, hC₂, hKernel⟩ := average_kernels_ii (N := N) h hh
  let Lp : ℝ := ((2 * h + 1 : ℕ) : ℝ)
  let δ := min δD (min δL (min δA (min δQ (1 / (8 * Lp ^ 3 * C + 1)))))
  let K := 32 * (8 / 3 * C₂) * Lp ^ 3 * Real.exp 1
  have hδ : 0 < δ := lt_min hδD (lt_min hδL (lt_min hδA (lt_min hδQ (by positivity))))
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  refine ⟨δ, K, hδ, hK, ?_⟩
  intro S hSeq U c hn e he heδ d
  subst h
  let j := c.scale
  let μ := c.1.2.2
  let base := layerChartBase S c
  let V (l : ℕ) := AverageHolo.moveC (d.reference l) (d.relative l)
  have heD : e ≤ δD := heδ.trans (min_le_left _ _)
  have heL : e ≤ δL := heδ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have heA : e ≤ δA := heδ.trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have heQ : e ≤ δQ := heδ.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have heSmall : 8 * Lr ^ 3 * C * e ≤ 1 := by
    have p : 0 < 8 * Lr ^ 3 * C + 1 := by positivity
    have hd : e ≤ 1 / (8 * Lr ^ 3 * C + 1) := heδ.trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
    have he' := (le_div_iff₀ p).mp hd
    nlinarith only [he', he]
  have hBoxes : SFAnalytic.AveragingBoxesGood base j μ V[U] := by
    refine hGood hn base j μ d.reference V[U] d.relative d.curvature d.size d.isGaugeField ?_
      (fun l hl ν x hx h₁ h₂ => d.agrees l hl ν x ⟨hx,h₁,h₂⟩)
      (fun l hl ρ x hx h₁ h₂ => d.boxBounds l hl ρ x ⟨hx,h₁,h₂⟩)
    intro l hl
    obtain ⟨ha, hb, hab⟩ := d.small l hl
    have hL : 1 ≤ Lr := by exact_mod_cast (show 1 ≤ 2 * h₀ + 1 by omega)
    have hp := inv_le_one_of_one_le₀ (one_le_pow₀ (n := c.scale - l) hL)
    have ht := hab.trans ((mul_le_mul_of_nonneg_left hp he).trans_eq (mul_one e))
    exact ⟨ha, hb, (show d.curvature l ≤ e by linarith).trans heA,
      (show d.size l ≤ e by linarith).trans heA⟩
  have h2 := layer_remMap_contDiffAt_of_boxes S U c hn hBoxes
  refine ⟨h2, fun A i x Z m hm hA => ?_⟩
  let F := sgl S i x Z
  let Pp := layerSecondRecursion S U (F + A)
  let Pm := layerSecondRecursion S U (F - A)
  let D₁ := layerLineFirst S U F
  let D₂ := layerLineFirst S U A
  let M := Real.exp 1 * (a0 S * m)
  have hBound := hKernel j μ Nₗ hn base d.reference d.relative D₁ D₂ Pp Pm
    d.curvature d.size e M d.isGaugeField
    (fun l hl ρ y hy h₁ h₂ => d.boxBounds l hl ρ y ⟨hy,h₁,h₂⟩)
    d.small he heQ heSmall (mul_nonneg (Real.exp_pos _).le (mul_nonneg (a0_pos S).le hm))
    (fun l hl ρ y hy h₁ h₂ => by
      let hy' : RB h₀ j μ (l + 1) y ρ := ⟨hy,h₁,h₂⟩
      refine ⟨layerLineFirst_rec S U c hn d F hl hy',
        layerLineFirst_rec S U c hn d A hl hy', ?_, ?_⟩
      · rw [← layerLineFirst_add]
        exact layerSecondRecursion_rec S U c hn d (F + A) hl hy'
      · rw [← layerLineFirst_sub]
        exact layerSecondRecursion_rec S U c hn d (F - A) hl hy')
    (fun l hl ν y hy h₁ h₂ => hLinear S rfl U c hn he heL d A hm hA hl.le ⟨hy,h₁,h₂⟩)
    (fun _ _ _ _ _ => ⟨rfl,rfl⟩)
  refine C2_single_le_of_level_kernel S U c hn h2 A i x Z hK hm ?_
  change ell1 h₀ j μ j (fun y ν => ‖(1 / 8 : ℂ) •
      (layerLineSecond S U (F + A) j ν (img h₀ (base j) j y) -
        layerLineSecond S U (F - A) j ν (img h₀ (base j) j y))‖) ≤ _
  refine (ell1_mono fun y ν hy => ?_).trans (hBound.trans_eq ?_)
  · rw [hDeriv S rfl U c hn hBoxes he heD d (F + A) le_rfl hy,
        hDeriv S rfl U c hn hBoxes he heD d (F - A) le_rfl hy]
  · have hPow : ((Lr ^ 2)⁻¹) ^ j = (((S.L : ℝ) ^ j) ^ 2)⁻¹ := by
      rw [Lr_hS S, ← inv_pow, ← pow_mul, ← pow_mul, Nat.mul_comm, inv_pow]
    simp only [D₁, layerLineFirst, pow_zero, one_smul, Qcomp_zero, LinearMap.id_apply,
      hPow, M, K]
    ring

open scoped Classical in
theorem C2_single_le_of_small_level_data :
    ∃ δ K : ℝ, 0 < δ ∧ 0 ≤ K ∧
      ∀ (U : Config N (SequenceAverages.N0 S)) (c : Layer)
        (hn : ∀ l, 4 * h₀ + 4 ≤ Nₗ l)
        {e : ℝ} (he : 0 ≤ e) (heδ : e ≤ δ) (d : LayerAverageLevelData S U c e),
      ContDiffAt ℂ 2 (remMap S (fun _ => True) logM U c) 0 ∧
      ∀ (A : Forms) (i : Fin 4) (x : Fine) (Z : Mat) (m : ℝ), 0 ≤ m →
        (∀ b ∈ layerAverageSupport S c, ‖A b.2 b.1‖ ≤ m) →
        ‖C2 S (fun _ => True) logM U (sgl S i x Z) A c‖ ≤
          if (x, i) ∈ layerAverageSupport S c
          then K * c.ac * ((a0 S)^4 / c.ac^4) * ‖Z‖ * m else 0 := by
  obtain ⟨δ, K, hδ, hK, hProbe⟩ :=
    C2_single_le_of_small_level_data_uniform (N := N) (hS S) (one_le_hS S S.three_le_L)
  exact ⟨δ, K, hδ, hK, hProbe S rfl⟩

private theorem layer_rowIndex_surj (q : ℕ × Fine × Fin 4) (hq : q ∈ QB S) :
    ∃ c : Layer, rowIndex S c = q := by
  classical
  obtain ⟨j,y,μ⟩ := q
  simp only [QB, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_univ,
    and_true] at hq
  obtain ⟨hj, hy, hb⟩ := hq
  have hBond : SequenceIndex.IsLayerBond S (j, S.ef y, μ) := by
    refine ⟨by omega, S.ef_mem_TL_of hy, ?_⟩
    unfold SeqDom.IsLayerBond at hb
    rw [SFBounds.bend_eq_step] at hb
    exact hb.2
  let c : Layer := ⟨(j, S.ef y, μ), hBond⟩
  have he : initialFine S c = y := by
    apply Lattices.emb_injective S.Lpos (N0_eq S)
    exact ef_initialFine S c
  exact ⟨c, by simp only [rowIndex, he]; rfl⟩

set_option maxHeartbeats 2800000 in
-- The linear recursion supplies the row sum on the same charts as the quadratic probe.
/-- The row bound for the actual layer average from the small level
data, with one threshold for all sequences of fixed lattice ratio. -/
theorem Qat_row_bound_of_small_level_data_active (h : ℕ) (hh : 1 ≤ h) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (S : SeqDom), hS S = h →
      ∀ (U : Config N (SequenceAverages.N0 S))
        (hn : ∀ l < S.k, 4 * h₀ + 4 ≤ Nₗ l) {e : ℝ} (he : 0 ≤ e) (heδ : e ≤ δ)
        (hData : ∀ c : Layer, LayerAverageLevelData S U c e)
        (A : Forms) (q : ℕ × Fine × Fin 4), q ∈ QB S →
      ‖Qat S U A q‖ ≤ 2 * (((S.L : ℝ)^q.1)^4)⁻¹ *
        ∑ b ∈ Bq S q.1 q.2.1 q.2.2, ‖A b.2 b.1‖ := by
  obtain ⟨δ₀, C, hδ₀, hC, hKernel⟩ := average_kernels_i_active (N := N) h hh
  let Lp : ℝ := ((2 * h + 1 : ℕ) : ℝ)
  refine ⟨min δ₀ (1 / (8 * Lp ^ 3 * C + 1)), lt_min hδ₀ (by positivity), ?_⟩
  intro S hSeq U hn e he heδ hData A q hq
  subst h
  obtain ⟨c, rfl⟩ := layer_rowIndex_surj S q hq
  let j := c.scale
  let μ := c.1.2.2
  let base := layerChartBase S c
  let D := layerLineFirst S U A
  let d := hData c
  have hCe : 8 * Lr ^ 3 * C * e ≤ 1 := by
    have hp : 0 < 8 * Lr ^ 3 * C + 1 := by positivity
    have h := (le_div_iff₀ hp).mp (heδ.trans (min_le_right _ _))
    nlinarith only [h, he]
  have hSum := hKernel j μ Nₗ (fun l hl => hn l (hl.trans_le c.property.1)) base d.reference
    (fun l => AverageHolo.moveC (d.reference l) (d.relative l)) d.relative D d.curvature d.size e
    d.isGaugeField (fun _ _ _ _ _ _ _ => rfl)
    (fun l hl ρ x hx h₁ h₂ => d.boxBounds l hl ρ x ⟨hx,h₁,h₂⟩)
    d.small he (heδ.trans (min_le_left _ _)) hCe
    (fun l hl ρ x hx h₁ h₂ => layerLineFirst_rec_active S U c (fun l hl => hn l (hl.trans_le c.property.1)) d A hl ⟨hx,h₁,h₂⟩)
  have hTop := le_ell1 (f := fun x ν => ‖D j ν (img h₀ (base j) j x)‖)
    (fun _ _ => norm_nonneg _) (RB_top S j μ)
  rw [img_top] at hTop
  have hBasej : crd S c.1.1 c.1.2.1 = base j := by
    have h := crd_ef S c.property.1 (initialFine_inLat S c)
    rwa [ef_initialFine] at h
  have hTopMap : D j μ (base j) = (c.ac : ℂ) • Qat S U A (rowIndex S c) := by
    rw [← qseq_rowIndex, Qseq_apply, RemainderLink.ac_eq, hBasej]
    simp only [D, layerLineFirst, Pi.smul_apply, map_smul, smul_smul]
    rfl
  rw [hTopMap, norm_smul, Complex.norm_real, Real.norm_of_nonneg c.ac_pos.le] at hTop
  have hBase₀ : base 0 = initialFine S c := baseOf_zero S (initialFine_inLat S c)
  have hImg (x : Fin 4 → ℤ) : img h₀ (base 0) 0 x = initialFine S c +
      fun σ => (x σ : ZMod (SequenceAverages.N0 S)) := by rw [hBase₀, img_zero]
  have hInput : ell1 h₀ j μ 0 (fun x ν => ‖D 0 ν (img h₀ (base 0) 0 x)‖) ≤
      a0 S * ∑ b ∈ Bq S j (initialFine S c) μ, ‖A b.2 b.1‖ := by
    have h := ell1_le_Bq S hq (fun ν y => a0 S * ‖A ν y‖)
      (fun _ _ => mul_nonneg (a0_pos S).le (norm_nonneg _))
    simp only [D, layerLineFirst, pow_zero, one_smul, Qcomp_zero, LinearMap.id_apply,
      Pi.smul_apply, norm_smul, aC, Complex.norm_real, Real.norm_of_nonneg (a0_pos S).le,
      hImg]
    rw [Finset.mul_sum]
    exact h
  have hAc : c.ac = a0 S * (S.L : ℝ)^j := by
    change c.ac = a0 S * (S.L : ℝ)^c.scale
    unfold LBond.ac LBond.scale sp
    ring
  have hPow : ((Lr ^ 3)⁻¹) ^ j = (((S.L : ℝ) ^ j) ^ 3)⁻¹ := by
    rw [Lr_hS S, ← inv_pow, ← pow_mul, ← pow_mul, Nat.mul_comm, inv_pow]
  rw [hPow] at hSum
  change ‖Qat S U A (rowIndex S c)‖ ≤
    2 * (((S.L : ℝ)^j)^4)⁻¹ * ∑ b ∈ Bq S j (initialFine S c) μ, ‖A b.2 b.1‖
  apply (le_of_mul_le_mul_left _ c.ac_pos)
  calc
    _ ≤ 2 * (((S.L : ℝ)^j)^3)⁻¹ *
        (a0 S * ∑ b ∈ Bq S j (initialFine S c) μ, ‖A b.2 b.1‖) :=
      hTop.trans (hSum.trans (mul_le_mul_of_nonneg_left hInput (by positivity)))
    _ = _ := by
      have hL : 0 < (S.L : ℝ)^j := pow_pos (Nat.cast_pos.mpr S.Lpos) _
      rw [hAc]
      field_simp [hL.ne']
      <;> ring

/-- Version with a bound on the whole sequence of levels. -/
theorem Qat_row_bound_of_small_level_data (h : ℕ) (hh : 1 ≤ h) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (S : SeqDom), hS S = h →
      ∀ (U : Config N (SequenceAverages.N0 S))
        (hn : ∀ l, 4 * h₀ + 4 ≤ Nₗ l) {e : ℝ} (he : 0 ≤ e) (heδ : e ≤ δ)
        (hData : ∀ c : Layer, LayerAverageLevelData S U c e)
        (A : Forms) (q : ℕ × Fine × Fin 4), q ∈ QB S →
      ‖Qat S U A q‖ ≤ 2 * (((S.L : ℝ)^q.1)^4)⁻¹ *
        ∑ b ∈ Bq S q.1 q.2.1 q.2.2, ‖A b.2 b.1‖ := by
  obtain ⟨δ, hδ, hbound⟩ := Qat_row_bound_of_small_level_data_active (N := N) h hh
  exact ⟨δ, hδ, fun S hS U hn => hbound S hS U (fun l _ => hn l)⟩

end

end CoreLean.WalkLocal
