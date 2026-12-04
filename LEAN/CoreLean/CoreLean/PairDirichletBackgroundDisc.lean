import CoreLean.PairDirichletLevelData
import CoreLean.PropagatorsCorAnalyticWide

/-! The analytic averaging and Green operators on the background disc. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SmallFieldBlocks SFBounds SequenceAverages MultiscaleAverages
  SequenceIndex SequenceOperators WalkBridge PairConcrete BlockFormDirichlet.LayerBump

open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "logM" => fun W : Matˣ => LogM (W : Mat)

/-- Scaling a relative field scales both of its covariant bounds. -/
theorem regCovFieldOn_scale {S : SeqDom} {E : Set (Site (SequenceAverages.N0 S))}
    {U : Config N (SequenceAverages.N0 S)} {X : Form1 N (SequenceAverages.N0 S)}
    {α : ℝ} (hX : RegCovFieldOn S E U X α) (z : ℂ) :
    RegCovFieldOn S E U (z • X) (‖z‖ * α) := by
  constructor
  · intro j ρ x hx h₁ h₂
    have h := hX.value j ρ x hx h₁ h₂
    calc
      _ = ‖z‖ * ((S.L : ℝ)^j * ‖X ρ x‖) := by
        simp only [Pi.smul_apply, norm_smul, mul_left_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left h (norm_nonneg _)
  · intro j ρ κ x hx hx' h₁ h₂ h₃ h₄
    have h := hX.difference j ρ κ x hx hx' h₁ h₂ h₃ h₄
    calc
      _ = ‖z‖ * (((S.L : ℝ)^j)^2 * ‖Ad (U ρ x) (X κ (x + unit _ ρ)) - X κ x‖) := by
        simp only [Pi.smul_apply, Ad_smul, ← smul_sub, norm_smul, mul_left_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left h (norm_nonneg _)

set_option maxHeartbeats 2400000 in
-- The uniform cutoff must accommodate the largest relative field on the disc.
/-- The retained (Q) and (G_D) are analytic along the background disc,
and the bound on the rows of (Q) holds throughout that same disc. -/
theorem retained_background_disc_analytic_and_rows (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (hG : G.LieInput) (hconn : IsConnected (G.carrier : Set Matˣ)) (L : ℕ) (hL : 3 ≤ L)
    {a_sf : ℝ} (ha_sf : 0 < a_sf) :
    ∃ mW : ℕ, ∃ a : ℝ, 0 < a ∧ a ≤ a_sf ∧
      ∀ S : SeqDom, S.L = L → mW ≤ S.mM → 21 * S.L ≤ S.R →
        10 * S.L ^ S.mM < S.L ^ S.mT →
        (∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) →
      ∀ ΩD : Set (Tor (ellT S.L S.mT)),
        (∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R), GridDirichlet S hM hR ΩD) →
        WideDom S (S.ef ⁻¹' ΩD) →
      ∀ (U : Config N (SequenceAverages.N0 S)) (α₀ : ℝ), 0 ≤ α₀ →
        LatticeKappa.IsGField G U →
        S.toDomSeq.RegWide G S.mM U α₀ (dirichletRegularSites S ΩD) →
      ∀ (X : Form1 N (SequenceAverages.N0 S)),
        (∀ i x, x ∈ nearD S (S.ef ⁻¹' ΩD) → X i x ∈ G.lieC) →
      ∀ α : ℝ, 0 ≤ α →
        RegCovFieldOn S (nearD S (S.ef ⁻¹' ΩD)) U X α →
      ∀ R : ℝ, (S.L : ℝ)^S.mM * α₀ + R * α ≤ a →
        let V (z : ℂ) := AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) (z • X))
        ∀ z ∈ Metric.ball (0 : ℂ) R,
          (∀ F : Form1 N (SequenceAverages.N0 S),
            AnalyticAt ℂ (fun w => Qseq S (fun _ => True) logM (V w) F) z) ∧
          (∀ F : Form1 N (SequenceAverages.N0 S),
            AnalyticAt ℂ (fun w => GsD S hG (fun _ => True) logM (V w)
              1 (S.ef ⁻¹' ΩD) (aC_ne S) F) z) ∧
          ∀ (F : Form1 N (SequenceAverages.N0 S)) (q : ℕ × Site (SequenceAverages.N0 S) × Fin 4),
            q ∈ QB S → ‖Qat S (V z) F q‖ ≤
              2 * (((S.L : ℝ)^q.1)^4)⁻¹ * ∑ b ∈ Bq S q.1 q.2.1 q.2.2, ‖F b.2 b.1‖ := by
  obtain ⟨mW, aG, haG, ha_sf', hGreen⟩ :=
    retained_propagators_analyticAt_of_wide_regular G hGc hG hconn L hL ha_sf
  obtain ⟨aQ, haQ, hQ⟩ := Qseq_analyticAt_of_wide_regular G hGc L hL
  obtain ⟨aB, haB, hRow⟩ := Qat_row_bound_of_wide_regular G hGc hconn L hL
  let a := min aG (min aQ aB)
  refine ⟨mW, a, lt_min haG (lt_min haQ haB), (min_le_left _ _).trans ha_sf', ?_⟩
  intro S hSL hmW hR hTor hn ΩD hGrid hWide U α₀ hα₀ hU hReg X hX α hα hRegX R hSmall V z hz
  have hzR : ‖z‖ ≤ R := (by simpa only [Metric.mem_ball, dist_zero_right] using hz : ‖z‖ < R).le
  have hαz : 0 ≤ ‖z‖ * α := mul_nonneg (norm_nonneg _) hα
  have hSmallz : (S.L : ℝ)^S.mM * α₀ + ‖z‖ * α ≤ a :=
    (add_le_add (le_refl _) (mul_le_mul_of_nonneg_right hzR hα)).trans hSmall
  have hRegz := regCovFieldOn_scale hRegX z
  have hXz (i : Fin 4) (x : Site (SequenceAverages.N0 S))
      (hx : x ∈ nearD S (S.ef ⁻¹' ΩD)) : (z • X) i x ∈ G.lieC :=
    (GaugeGroup.lieCSubmodule hG).smul_mem z (hX i x hx)
  have hLine : AnalyticAt ℂ (fun w : ℂ => w • X) z := analyticAt_id.smul analyticAt_const
  have hQz := hQ S hSL hR hn hWide U α₀ hα₀ hU hReg (z • X) (‖z‖ * α) hαz hRegz
    (hSmallz.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hGz := (hGreen S hSL hmW hR hTor ΩD hGrid hWide U α₀ hα₀ hU hReg (z • X) hXz
    (‖z‖ * α) hαz hRegz (hSmallz.trans (min_le_left _ _))).2.2.2.2
  exact ⟨fun F => (hQz F).comp_of_eq hLine rfl, fun F => (hGz F).comp_of_eq hLine rfl,
    hRow S hSL hR hn hWide U α₀ hα₀ hU hReg (z • X) hXz (‖z‖ * α) hαz hRegz
      (hSmallz.trans ((min_le_right _ _).trans (min_le_right _ _)))⟩

set_option maxHeartbeats 3000000 in
-- Both the analytic and physical conclusions must hold on the whole disc with common parameters.
/-- The wide background disc has a single decay rate and physical
propagator constants, with analytic averages and Green operators
on the same disc. -/
theorem retained_background_disc_claims (S₀ : SeqDom) (G : GaugeGroup N)
    (hGc : IsClosed G.mats) (hG : G.LieInput) (hconn : IsConnected (G.carrier : Set Matˣ))
    {Cn a_sf δ_base B_base : ℝ} (hCn : 1 ≤ Cn) (ha_sf : 0 < a_sf) (hδ_base : 0 < δ_base) :
    ∃ mW : ℕ, ∃ a r B₀ : ℝ,
      0 < a ∧ a ≤ a_sf ∧ 0 < r ∧ r ≤ δ_base ∧ 0 ≤ B₀ ∧ B_base ≤ B₀ ∧
      ∀ β₀ : ℝ, 0 ≤ β₀ → β₀ < 1 → ∃ Bβ : ℝ, 0 ≤ Bβ ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ B'₀ B'β : ℝ, 0 ≤ B'₀ ∧ 0 ≤ B'β ∧
      ∀ S : SeqDom, S.L = S₀.L → mW ≤ S.mM → 21 * S.L ≤ S.R →
        10 * S.L ^ S.mM < S.L ^ S.mT →
        (∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) →
      ∀ ΩD : Set (Tor (ellT S.L S.mT)),
        (∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R), GridDirichlet S hM hR ΩD) →
        WideDom S (S.ef ⁻¹' ΩD) →
      ∀ (U : Config N (SequenceAverages.N0 S)) (α₀ : ℝ), 0 ≤ α₀ →
        LatticeKappa.IsGField G U →
        S.toDomSeq.RegWide G S.mM U α₀ (dirichletRegularSites S ΩD) →
      ∀ (X : Form1 N (SequenceAverages.N0 S)),
        (∀ i x, x ∈ nearD S (S.ef ⁻¹' ΩD) → X i x ∈ G.lieC) →
      ∀ α : ℝ, 0 ≤ α → RegCovFieldOn S (nearD S (S.ef ⁻¹' ΩD)) U X α →
      ∀ R : ℝ, (S.L : ℝ)^S.mM * α₀ + R * α ≤ a →
        let V (z : ℂ) := AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) (z • X))
        ∀ z ∈ Metric.ball (0 : ℂ) R,
          RetainedPropagatorInvertible hG ΩD (V z) ∧
          PhysicalPropagatorBounds hG ΩD (V 0) (V z) r β₀ ε B₀ Bβ B'₀ B'β ∧
          (∀ F : Form1 N (SequenceAverages.N0 S),
            AnalyticAt ℂ (fun w => Qseq S (fun _ => True) logM (V w) F) z) ∧
          (∀ F : Form1 N (SequenceAverages.N0 S),
            AnalyticAt ℂ (fun w => GsD S hG (fun _ => True) logM (V w)
              1 (S.ef ⁻¹' ΩD) (aC_ne S) F) z) ∧
          ∀ (F : Form1 N (SequenceAverages.N0 S)) (q : ℕ × Site (SequenceAverages.N0 S) × Fin 4),
            q ∈ QB S → ‖Qat S (V z) F q‖ ≤
              2 * (((S.L : ℝ)^q.1)^4)⁻¹ * ∑ b ∈ Bq S q.1 q.2.1 q.2.2, ‖F b.2 b.1‖ := by
  obtain ⟨mP, aP, r, B₀, haP, haPsf, hr, hrδ, hB₀, hBBase, hPhys⟩ :=
    physical_propagator_bounds_of_wide_regular S₀ G hGc hG hconn
      (B_base := B_base) hCn ha_sf hδ_base
  obtain ⟨mA, aA, haA, _, hAnalytic⟩ := retained_background_disc_analytic_and_rows
    G hGc hG hconn S₀.L S₀.three_le_L ha_sf
  refine ⟨max 3 (max mP mA), min aP aA, r, B₀, lt_min haP haA,
    (min_le_left _ _).trans haPsf, hr, hrδ, hB₀, hBBase, ?_⟩
  intro β₀ hβ₀ hβ₁
  obtain ⟨Bβ, hBβ, hPhys⟩ := hPhys β₀ hβ₀ hβ₁
  refine ⟨Bβ, hBβ, ?_⟩
  intro ε hε₀ hε₁
  obtain ⟨B'₀, B'β, hB'₀, hB'β, hPhys⟩ := hPhys ε hε₀ hε₁
  refine ⟨B'₀, B'β, hB'₀, hB'β, ?_⟩
  intro S hSL hm hR hTor hn ΩD hGrid hWide U α₀ hα₀ hU hReg X hX α hα hRegX R hSmall V z hz
  have hA := hAnalytic S hSL ((le_max_right _ _).trans ((le_max_right _ _).trans hm)) hR hTor hn ΩD hGrid hWide
    U α₀ hα₀ hU hReg X hX α hα hRegX R (hSmall.trans (min_le_right _ _)) z hz
  have hzR : ‖z‖ ≤ R := (by simpa only [Metric.mem_ball, dist_zero_right] using hz : ‖z‖ < R).le
  have hSmallz : (S.L : ℝ)^S.mM * α₀ + ‖z‖ * α ≤ aP :=
    (add_le_add (le_refl _) (mul_le_mul_of_nonneg_right hzR hα)).trans
      (hSmall.trans (min_le_left _ _))
  have hXz (i : Fin 4) (x : Site (SequenceAverages.N0 S))
      (hx : x ∈ nearD S (S.ef ⁻¹' ΩD)) : (z • X) i x ∈ G.lieC :=
    (GaugeGroup.lieCSubmodule hG).smul_mem z (hX i x hx)
  have hM : 12 ≤ S.L ^ S.mM := by
    have hm₃ : 3 ≤ S.mM := (le_max_left _ _).trans hm
    exact (show 12 ≤ 3^3 by norm_num).trans
      ((Nat.pow_le_pow_left S.three_le_L 3).trans (Nat.pow_le_pow_right S.Lpos hm₃))
  have hR₁ : 12 * S.L ≤ S.R := by omega
  have hP := hPhys S hSL ((le_max_left _ _).trans ((le_max_right _ _).trans hm)) hR hTor hM hR₁ (hGrid hM hR₁) hWide
    U α₀ hα₀ hU hReg (z • X) hXz (‖z‖ * α) (mul_nonneg (norm_nonneg _) hα)
    (regCovFieldOn_scale hRegX z) hSmallz
  have hZero : V 0 = U := by
    have ht : truncD S (S.ef ⁻¹' ΩD) (0 : Form1 N (SequenceAverages.N0 S)) = 0 := by
      funext i x
      simp [truncD]
    simp only [V, zero_smul, ht, RelativeAverage.moveC_zero]
  rw [hZero]
  exact ⟨hP.1, hP.2, hA⟩

end

end CoreLean.WalkLocal
