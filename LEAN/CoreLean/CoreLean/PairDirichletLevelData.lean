module

public import CoreLean.PairDirichletQuadratic
public import CoreLean.WalkDirichletTransport
public import CoreLean.BlockFormWideTorusPositivity

@[expose] public section

/-! The wide-domain small level data for vector layer bonds. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages SmallFieldBlocks SFBounds
  BlockFormDirichlet BlockFormDirichlet.LayerBump

open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
-- Apply the regional result to the same retained-relative-field family at every layer.
theorem layerAverageLevelData_of_wide_regular_lie (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (L : ℕ) (hL : 3 ≤ L) {ε : ℝ} (hε : 0 < ε) :
    ∃ a : ℝ, 0 < a ∧ ∀ S : SeqDom, S.L = L →
      21 * S.L ≤ S.R →
      (∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) →
      ∀ {ΩD : Set (Tor (ellT S.L S.mT))},
        WideDom S (S.ef ⁻¹' ΩD) →
      ∀ (U : Config N (SequenceAverages.N0 S)) (α₀ : ℝ), 0 ≤ α₀ →
        LatticeKappa.IsGField G U →
        S.toDomSeq.RegWide G S.mM U α₀ (dirichletRegularSites S ΩD) →
      ∀ (A : Form1 N (SequenceAverages.N0 S)),
        (∀ ρ x, x ∈ nearD S (S.ef ⁻¹' ΩD) → A ρ x ∈ G.lieC) →
      ∀ α₁ : ℝ, 0 ≤ α₁ →
        RegCovFieldOn S (nearD S (S.ef ⁻¹' ΩD)) U A α₁ →
        (S.L : ℝ) ^ S.mM * α₀ + α₁ ≤ a →
      ∀ b : LBond S, Nonempty {d : LayerAverageLevelData S
        (AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) A)) b ε //
        (∀ l < b.scale, LatticeKappa.IsGField G (d.reference l)) ∧
        (∀ l < b.scale, ∀ i x, d.relative l i x ∈ G.lieC)} := by
  obtain ⟨c, hc, hLevels⟩ := dirichlet_regional_average_levels_lie
    ((L - 1) / 2) (by omega) G hGc (NeZero.pos N) hε
  let a := c / (2 * (L : ℝ)^5)
  have hL₁ : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hL₀ : (0 : ℝ) < L := zero_lt_one.trans_le hL₁
  have ha : 0 < a := div_pos hc (by positivity)
  have hLa : (L : ℝ)^5 * a = c / 2 := by
    dsimp only [a]
    field_simp [hL₀.ne']
  refine ⟨a, ha, ?_⟩
  intro S hSL hR hn ΩD hWide U α₀ hα₀ hU hReg A hAc α₁ hα₁ hA hSmall b
  let D := S.ef ⁻¹' ΩD
  let Y := truncD S D A
  let V := AverageHolo.moveC U Y
  have hSize₀ : (S.L : ℝ)^5 * (S.L : ℝ)^S.mM * α₀ ≤ c := by
    have h := mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right hα₁).trans hSmall)
      (show 0 ≤ (L : ℝ)^5 by positivity)
    rw [hSL, hLa] at h
    rw [mul_assoc, hSL]
    exact h.trans (by linarith)
  have hSize₁ : α₁ * S.L < c := by
    have hle : (L : ℝ) ≤ (L : ℝ)^5 := le_self_pow₀ hL₁ (by norm_num)
    have hα : α₁ ≤ a := (le_add_of_nonneg_left (by positivity : 0 ≤ (S.L : ℝ)^S.mM * α₀)).trans hSmall
    calc
      α₁ * S.L = (L : ℝ) * α₁ := by rw [hSL, mul_comm]
      _ ≤ (L : ℝ) * a := mul_le_mul_of_nonneg_left hα hL₀.le
      _ ≤ (L : ℝ)^5 * a := mul_le_mul_of_nonneg_right hle ha.le
      _ < c := by rw [hLa]; linarith
  have hYc (ρ : Fin 4) (x : Site (SequenceAverages.N0 S)) : Y ρ x ∈ G.lieC := by
    change truncD S D A ρ x ∈ G.lieC
    by_cases hx : x ∈ nearD S D
    · rw [truncD_of_mem hx]
      exact hAc ρ x hx
    · rw [truncD_of_not_mem hx]
      exact GaugeGroup.lie_subset_lieC G.zero_mem_lie
  have hY := regCovField_truncD G hU hα₁ hWide hA
  have hGG := AverageHolo.carrier_le_complexified G hGc hconn
  have hRM : 21 * (S.L : ℝ) * (S.L : ℝ)^S.mM ≤ ((S.R * S.L^S.mM : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_le_mul_right (S.L^S.mM) hR
  have hRM₄ : 4 * S.L ≤ S.R * S.L^S.mM :=
    (show 4 * S.L ≤ S.R by omega).trans (Nat.le_mul_of_pos_right _ (pow_pos S.Lpos _))
  have hb := rowIndex_mem S b
  change (b.scale, initialFine S b, b.1.2.2) ∈ QB S at hb
  have hRegion (hj : 0 < b.scale) (z : Fin 4 → ℤ)
      (hz : RelativeAverage.Rg (hS S) b.scale b.1.2.2 0 z) :
      let y := initialFine S b + fun σ => (z σ : ZMod (SequenceAverages.N0 S))
      y ∈ S.toDomSeq.Ω (b.scale - 1) ∧ S.ef y ∈ ΩD := by
    intro y
    have hBox : y ∈ rowBox S b := Xc_subset_rowBox S b (region_Xc S hb z hz)
    exact ⟨S.mem_toDomSeq_Ω.mpr (rowBox_mem_prev S hRM₄ b hBox),
      rowBox_subset_wide hWide hRM₄ b hj hBox⟩
  have h := hLevels S (by simp [hS, hSL]) hRM hn hGG hWide
    U α₀ hα₀ hReg hU hSize₀ Y hYc α₁ hα₁
    (fun i ρ x hx hx' _ _ => hY.value i ρ x (Set.mem_univ x) hx hx')
    hSize₁ V (fun _ _ _ _ => rfl) b.scale (initialFine S b)
    (initialFine_inLat S b) b.property.1 b.1.2.2 hRegion
  exact h.2.2

/-- The same small level data after forgetting the group and Lie witnesses. -/
theorem layerAverageLevelData_of_wide_regular (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (L : ℕ) (hL : 3 ≤ L) {ε : ℝ} (hε : 0 < ε) :
    ∃ a : ℝ, 0 < a ∧ ∀ S : SeqDom, S.L = L →
      21 * S.L ≤ S.R →
      (∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) →
      ∀ {ΩD : Set (Tor (ellT S.L S.mT))},
        WideDom S (S.ef ⁻¹' ΩD) →
      ∀ (U : Config N (SequenceAverages.N0 S)) (α₀ : ℝ), 0 ≤ α₀ →
        LatticeKappa.IsGField G U →
        S.toDomSeq.RegWide G S.mM U α₀ (dirichletRegularSites S ΩD) →
      ∀ (A : Form1 N (SequenceAverages.N0 S)),
        (∀ ρ x, x ∈ nearD S (S.ef ⁻¹' ΩD) → A ρ x ∈ G.lieC) →
      ∀ α₁ : ℝ, 0 ≤ α₁ →
        RegCovFieldOn S (nearD S (S.ef ⁻¹' ΩD)) U A α₁ →
        (S.L : ℝ) ^ S.mM * α₀ + α₁ ≤ a →
      ∀ b : LBond S, Nonempty (LayerAverageLevelData S
        (AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) A)) b ε) := by
  obtain ⟨a, ha, h⟩ := layerAverageLevelData_of_wide_regular_lie G hGc hconn L hL hε
  refine ⟨a, ha, ?_⟩
  intro S hSL hR hn ΩD hWide U α₀ hα₀ hU hReg A hAc α₁ hα₁ hA hSmall b
  obtain ⟨d⟩ := h S hSL hR hn hWide U α₀ hα₀ hU hReg A hAc α₁ hα₁ hA hSmall b
  exact ⟨d.val⟩

/-- The unprojected quadratic correction on a wide Dirichlet domain.
The regularity cutoff and the coefficient are uniform across the
sequences with the fixed lattice ratio. -/
theorem dirichletDelta2_weighted_of_wide_regular (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (hG : G.LieInput) (hconn : IsConnected (G.carrier : Set Matˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ a K : ℝ, 0 < a ∧ 0 ≤ K ∧ ∀ S : SeqDom, S.L = L →
      21 * S.L ≤ S.R →
      (∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) →
      ∀ {ΩD : Set (Tor (ellT S.L S.mT))},
        WideDom S (S.ef ⁻¹' ΩD) →
      ∀ (U : Config N (SequenceAverages.N0 S)) (α₀ : ℝ), 0 ≤ α₀ →
        LatticeKappa.IsGField G U →
        S.toDomSeq.RegWide G S.mM U α₀ (dirichletRegularSites S ΩD) →
      ∀ (X : Form1 N (SequenceAverages.N0 S)),
        (∀ ρ x, x ∈ nearD S (S.ef ⁻¹' ΩD) → X ρ x ∈ G.lieC) →
      ∀ α₁ : ℝ, 0 ≤ α₁ →
        RegCovFieldOn S (nearD S (S.ef ⁻¹' ΩD)) U X α₁ →
        (S.L : ℝ) ^ S.mM * α₀ + α₁ ≤ a →
      let V := AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) X)
      ∀ (J : Form1 N (SequenceAverages.N0 S)) {γ ρ : ℝ}, 0 ≤ γ → 0 ≤ ρ →
        (∀ c : LBond S, c.ac ^ 3 * ‖dirichletHpiTransposeCurrent hG ΩD V J c‖ ≤ γ) →
      ∀ (p : Bp S) (A : Form1 N (SequenceAverages.N0 S)) (M : ℝ), 0 ≤ M →
        (∀ i x, fineAveragingWeight S ρ 1 p x * ‖A i x‖ ≤ M) →
      ∀ i x, fineAveragingWeight S ρ 3 p x * ‖dirichletDelta2 hG ΩD V J A i x‖ ≤
        48 * (N : ℝ) * K * averagingWeightLoss S ρ ^ 2 * γ * M := by
  obtain ⟨δ, K, hδ, hK, hProbe⟩ := C2_single_le_of_small_level_data_uniform
    (N := N) ((L - 1) / 2) (by omega)
  obtain ⟨a, ha, hData⟩ := layerAverageLevelData_of_wide_regular G hGc hconn L hL hδ
  refine ⟨a, K, ha, hK, ?_⟩
  intro S hSL hR hn ΩD hWide U α₀ hα₀ hU hReg X hXc α₁ hα₁ hX hSmall V
    J γ ρ hγ hρ hJ p A M hM hA i x
  have hRM : 18 * (S.L : ℝ) ≤ ((S.R * S.L^S.mM : ℕ) : ℝ) := by
    exact_mod_cast (show 18 * S.L ≤ S.R by omega).trans
      (Nat.le_mul_of_pos_right _ (pow_pos S.Lpos _))
  have hBoxes (c : LBond S) := Classical.choice
    (hData S hSL hR hn hWide U α₀ hα₀ hU hReg X hXc α₁ hα₁ hX hSmall c)
  have hBounds (c : LBond S) := hProbe S (by simp [hS, hSL]) V c hn hδ.le le_rfl (hBoxes c)
  exact dirichletDelta2_weighted_of_probe hG ΩD V J
    (fun c => (hBounds c).1) hK hγ hρ hRM hJ
    (fun A' j y Z c m hm hA' => (hBounds c).2 A' j y Z m hm hA') p A M hM hA i x

/-- The row bound for the physical layer average on a wide domain. -/
theorem Qat_row_bound_of_wide_regular (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ a : ℝ, 0 < a ∧ ∀ S : SeqDom, S.L = L →
      21 * S.L ≤ S.R →
      (∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) →
      ∀ {ΩD : Set (Tor (ellT S.L S.mT))},
        WideDom S (S.ef ⁻¹' ΩD) →
      ∀ (U : Config N (SequenceAverages.N0 S)) (α₀ : ℝ), 0 ≤ α₀ →
        LatticeKappa.IsGField G U →
        S.toDomSeq.RegWide G S.mM U α₀ (dirichletRegularSites S ΩD) →
      ∀ (A : Form1 N (SequenceAverages.N0 S)),
        (∀ ρ x, x ∈ nearD S (S.ef ⁻¹' ΩD) → A ρ x ∈ G.lieC) →
      ∀ α₁ : ℝ, 0 ≤ α₁ →
        RegCovFieldOn S (nearD S (S.ef ⁻¹' ΩD)) U A α₁ →
        (S.L : ℝ) ^ S.mM * α₀ + α₁ ≤ a →
      let V := AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) A)
      ∀ (F : Form1 N (SequenceAverages.N0 S))
        (q : ℕ × Site (SequenceAverages.N0 S) × Fin 4), q ∈ QB S →
      ‖Qat S V F q‖ ≤ 2 * (((S.L : ℝ)^q.1)^4)⁻¹ *
        ∑ b ∈ Bq S q.1 q.2.1 q.2.2, ‖F b.2 b.1‖ := by
  obtain ⟨δ, hδ, hRow⟩ := Qat_row_bound_of_small_level_data
    (N := N) ((L - 1) / 2) (by omega)
  obtain ⟨a, ha, hData⟩ := layerAverageLevelData_of_wide_regular G hGc hconn L hL hδ
  refine ⟨a, ha, ?_⟩
  intro S hSL hR hn ΩD hWide U α₀ hα₀ hU hReg A hAc α₁ hα₁ hA hSmall V F q hq
  exact hRow S (by simp [hS, hSL]) V hn hδ.le le_rfl
    (fun c => Classical.choice (hData S hSL hR hn hWide U α₀ hα₀ hU hReg A hAc α₁ hα₁ hA hSmall c))
    F q hq

end CoreLean.WalkLocal
