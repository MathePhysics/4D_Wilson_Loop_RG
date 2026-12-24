module

public import CoreLean.RetainedAverageWeightedTheorem

@[expose] public section

/-! Initial local hypotheses for the relative-average order theorem. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages SFBounds RelativeAverage
  RegularAverages AxialStraightLattice LatticeKappa BlockFormDirichlet.LayerBump
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] (S : SeqDom)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
set_option hygiene false in
local notation "h₀" => hS S
set_option hygiene false in
local notation "Nₗ" => nn h₀ S.mT S.k
set_option hygiene false in
local notation "Lr" => (((2 * h₀ + 1 : ℕ) : ℝ))
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
set_option hygiene false in
local notation "V[" U "]" => Mpow h₀ S.mT S.k (fun _ => True) logM U

/-- The hypotheses of relative-average order on the actual chart of
a layer bond, with fine reference curvature α₀ and relative size α₁. -/
structure RetainedAverageInitialData (G : GaugeGroup N) (U : Config N (SequenceAverages.N0 S))
    (c : LBond S) (α₀ α₁ : ℝ) where
  reference : ∀ l, Config N (Nₗ l)
  relative : ∀ l, Form1 N (Nₗ l)
  gauge : ∀ l, Site (Nₗ l) → Matˣ
  isGField : ∀ l, IsGField G (reference l)
  levels : ∀ l < c.scale, ∀ i x, RB h₀ c.scale c.val.2.2 (l + 1) x i →
    reference (l + 1) i (img h₀ (layerChartBase S c (l + 1)) (l + 1) x) =
      avgM (reference l) (img h₀ (layerChartBase S c l) l x) i h₀ ∧
    V[U] (l + 1) i (img h₀ (layerChartBase S c (l + 1)) (l + 1) x) =
      avgM (V[U] l) (img h₀ (layerChartBase S c l) l x) i h₀ ∧
    relative (l + 1) i (img h₀ (layerChartBase S c (l + 1)) (l + 1) x) =
      relLog (reference l) (relative l) (img h₀ (layerChartBase S c l) l x) i h₀
  gauge_levels : ∀ l < c.scale, ∀ x, BoxGeometry.Lat (Lz h₀) (l + 1) x →
    Rg h₀ c.scale c.val.2.2 (l + 1) x →
    gauge (l + 1) (img h₀ (layerChartBase S c (l + 1)) (l + 1) x) =
      gauge l (img h₀ (layerChartBase S c l) l x) *
        siteFactor (reference l) (relative l) (img h₀ (layerChartBase S c l) l x) h₀
  gauge_zero : ∀ z, gauge 0 z = 1
  initial_bonds : ∀ i x, RB h₀ c.scale c.val.2.2 0 x i →
    V[U] 0 i (img h₀ (layerChartBase S c 0) 0 x) =
      AverageHolo.moveC (reference 0) (relative 0) i (img h₀ (layerChartBase S c 0) 0 x) ∧
    ‖relative 0 i (img h₀ (layerChartBase S c 0) 0 x)‖ ≤ α₁ * (Lr ^ c.scale)⁻¹
  initial_plaquettes : ∀ i i' x, BoxGeometry.Lat (Lz h₀) 0 x →
    Rg h₀ c.scale c.val.2.2 0 x → Rg h₀ c.scale c.val.2.2 0 (x + Pi.single i 1) →
    Rg h₀ c.scale c.val.2.2 0 (x + Pi.single i' 1) →
    Rg h₀ c.scale c.val.2.2 0 (x + Pi.single i 1 + Pi.single i' 1) →
    hs (((plaq (reference 0) i i' (img h₀ (layerChartBase S c 0) 0 x) : Matˣ) : Mat) - 1) ≤
      α₀ * ((Lr ^ 2)⁻¹) ^ c.scale

set_option maxHeartbeats 2500000 in
/-- Local bounds from the initial hypotheses of relative-average order
on each actual layer bond. -/
theorem retainedAverage_local_of_initial (G : GaugeGroup N)
    (hGc : IsClosed G.mats) (h : ℕ) (hh : 1 ≤ h) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ (S : SeqDom), hS S = h →
      ∀ (U : Config N (SequenceAverages.N0 S))
        (α₀ α₁ : LBond S → ℝ), (∀ c, 0 ≤ α₀ c ∧ 0 ≤ α₁ c ∧ α₀ c ≤ c₀ ∧ α₁ c ≤ c₀) →
        (∀ c, Nonempty (RetainedAverageInitialData S G U c (α₀ c) (α₁ c))) →
        ∀ C_Q : ℝ, 2 ≤ C_Q → RetainedAverageLocalBounds S U C_Q := by
  obtain ⟨e₀, he₀, hLocal⟩ := retainedAverage_local_of_level_data_active (N := N) h hh
  obtain ⟨c, K, hc, hK, hOrder⟩ := order_data_active G hGc (NeZero.pos N) h hh
  let c₀ := min c (e₀ / (2 + K))
  have hc₀ : 0 < c₀ := lt_min hc (div_pos he₀ (by positivity))
  refine ⟨c₀, hc₀, ?_⟩
  intro S hSeq U α₀ α₁ hsmall hd C_Q hCQ
  have hn := retainedAverage_active_level_size S
  subst h
  refine hLocal S rfl U hn (e := e₀) he₀.le le_rfl (fun b => ?_) C_Q hCQ
  apply Nonempty.some
  let d := (hd b).some
  let j := b.scale
  let μ := b.val.2.2
  let base := layerChartBase S b
  obtain ⟨ha₀, ha₁, ha₀c, ha₁c⟩ := hsmall b
  have hn' (l : ℕ) (hl : l < j) : 4 * h₀ + 4 ≤ Nₗ l := hn l (hl.trans_le b.property.1)
  obtain ⟨A, hA, hBox, hGeom⟩ := hOrder j μ Nₗ hn' base d.reference (V[U]) d.relative d.gauge
    (α₀ b) (α₁ b) d.isGField
    (fun l hl i x hx h₁ h₂ => d.levels l hl i x ⟨hx,h₁,h₂⟩) d.gauge_levels d.gauge_zero
    (fun i x hx h₁ h₂ => d.initial_bonds i x ⟨hx,h₁,h₂⟩) d.initial_plaquettes
    ha₀ ha₁ (ha₀c.trans (min_le_left _ _)) (ha₁c.trans (min_le_left _ _))
  have hBudget : 2 * α₀ b + K * α₁ b ≤ e₀ := by
    calc
      _ ≤ (2 + K) * c₀ := by
        have h := add_le_add (mul_le_mul_of_nonneg_left ha₀c (by norm_num : (0 : ℝ) ≤ 2))
          (mul_le_mul_of_nonneg_left ha₁c hK)
        linarith
      _ ≤ _ := by
        have h := (le_div_iff₀ (by positivity : 0 < 2 + K)).1
          (show c₀ ≤ e₀ / (2 + K) from min_le_right _ _)
        simpa only [mul_comm c₀] using h
  refine ⟨⟨d.reference, A,
    fun l => 2 * (α₀ b * ((Lr ^ 2)⁻¹) ^ (j-l)),
    fun l => K * α₁ b * (Lr ^ (j-l))⁻¹,
    fun l => (d.isGField l).gauge,
    fun l hl i x hx => (hA l hl.le i x hx.1 hx.2.1 hx.2.2).1,
    fun l hl i x hx => hBox l hl i x hx.1 hx.2.1 hx.2.2, ?_⟩⟩
  intro l _
  refine ⟨by positivity, by positivity, ?_⟩
  calc
    _ ≤ (2 * α₀ b + K * α₁ b) * (Lr ^ (j-l))⁻¹ := by
      rw [add_mul]
      exact add_le_add (hGeom l) le_rfl
    _ ≤ _ := mul_le_mul_of_nonneg_right hBudget (by positivity)

/-- Apply the weighted layer-average lemma directly under the local
hypotheses of relative-average order on every layer bond. -/
theorem retained_average_weighted_of_initial_active {G : GaugeGroup N} (hG : G.LieInput)
    (hGc : IsClosed G.mats) (h : ℕ) (hh : 1 ≤ h) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ (S : SeqDom), hS S = h →
      ∀ (U : Config N (SequenceAverages.N0 S))
        (α₀ α₁ : LBond S → ℝ), (∀ c, 0 ≤ α₀ c ∧ 0 ≤ α₁ c ∧ α₀ c ≤ c₀ ∧ α₁ c ≤ c₀) →
        (∀ c, Nonempty (RetainedAverageInitialData S G U c (α₀ c) (α₁ c))) →
        ∀ δ₀ C_Q : ℝ, 0 < δ₀ → 2 ≤ C_Q →
          4 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
        RetainedAverageWeighted S hG U δ₀ C_Q := by
  obtain ⟨c₀, hc₀, hLocal⟩ := retainedAverage_local_of_initial G hGc h hh
  exact ⟨c₀, hc₀, fun S hSeq U α₀ α₁ hsmall hd _ C_Q hδ hCQ hRM =>
    retained_average_weighted_of_local hG U hδ hRM (hLocal S hSeq U α₀ α₁ hsmall hd C_Q hCQ)⟩

/-- The same theorem for callers supplying an all-level size bound. -/
theorem retained_average_weighted_of_initial {G : GaugeGroup N} (hG : G.LieInput)
    (hGc : IsClosed G.mats) (h : ℕ) (hh : 1 ≤ h) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ (S : SeqDom), hS S = h →
      ∀ (U : Config N (SequenceAverages.N0 S)) (hn : ∀ l, 4 * h₀ + 4 ≤ Nₗ l)
        (α₀ α₁ : LBond S → ℝ), (∀ c, 0 ≤ α₀ c ∧ 0 ≤ α₁ c ∧ α₀ c ≤ c₀ ∧ α₁ c ≤ c₀) →
        (∀ c, Nonempty (RetainedAverageInitialData S G U c (α₀ c) (α₁ c))) →
        ∀ δ₀ C_Q : ℝ, 0 < δ₀ → 2 ≤ C_Q →
          4 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
        RetainedAverageWeighted S hG U δ₀ C_Q := by
  obtain ⟨c₀, hc₀, hWeighted⟩ := retained_average_weighted_of_initial_active hG hGc h hh
  exact ⟨c₀, hc₀, fun S hSeq U _ => hWeighted S hSeq U⟩


end

end CoreLean.WalkLocal