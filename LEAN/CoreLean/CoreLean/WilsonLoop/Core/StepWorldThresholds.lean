module

public import CoreLean.WilsonLoop.Core.StepWorldGamma
public import CoreLean.WilsonLoop.Core.StepBoundsMono
public import CoreLean.WilsonLoop.Core.DensityGammaNums

@[expose] public section

/-!
# The Constants of the Thresholds

`exists_thresholdStage`: for given constants of the action and given data of the thresholds, with `A₁` small against `A₀`, the constants which depend on the thresholds exist, together with the numbers of the bounds of `P(X)`
in a region. They are chosen in the order of the core (the choice of the constants after `eq:boundary-field-bound`): the ratios `K₁`, `K₂`, the factors `f`, `c_ρ` of the radii, the size of the moves of the fields, the constants
`c_θ`, `c_h` of the rotations and of the boundary fields, `B₀`, the bound `τ` of the thresholds, and `E₀`.
-/

open Set Filter MeasureTheory

open scoped Classical Matrix Matrix.Norms.L2Operator Topology ENNReal NNReal

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedUnit Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage WalkLocal PairConcrete WalkFamilies WalkBridge RetainedSmallField SequenceOperators BlockFormDirichlet BlockFormDirichlet.LayerBump
open Cubes CubeGrid Blocks
open DensityTerm.ComponentForm HistoryTests CoreTerm
open WalkFamilies.ActStep GridMaps

variable {N : ℕ} [NeZero N]

/-- A multiple of a small positive number is small. -/
theorem eventually_mul_le_nhdsGT (K : ℝ) {B : ℝ} (hB : 0 < B) : ∀ᶠ x : ℝ in 𝓝[>] 0, K * x ≤ B := by
  have h : Tendsto (fun x : ℝ => K * x) (𝓝 0) (𝓝 (K * 0)) := (continuous_const.mul continuous_id).tendsto 0
  rw [mul_zero] at h
  exact (h.eventually (eventually_le_nhds hB)).filter_mono nhdsWithin_le_nhds

/-- **The constants of the thresholds exist** (see the module documentation), for any given lower bound `f₁` of the factor `f` of the radii and any given upper bound `c₁` of the number `c_ρ`. The radii of the rotations and of the boundary fields have the same number `c_ρ`,
and the number `cr` of the regularity is bounded below by the constants of `L` and `G` and the ratio of the thresholds. -/
theorem exists_thresholdStage {G : GaugeGroup N} [CompactSpace G.carrier] [ConnectedSpace G.carrier] {L : ℕ} {κ : ℝ} {e : ℕ} {S : ActionStage G L κ e} (Z : RegionAction S) (D : ThresholdData)
    (hp₀ : 1 / 2 < D.p₀) (hq : D.p₀ + 2 < D.q₀) (hq₁ : D.q₁ = D.q₀) (hA : D.A₁ ≤ min S.O.c₈ (Real.pi / 2 * S.O.C₁₂) * D.A₀) {κ₀ b : ℝ} (hκ₀ : 8 < κ₀) (hb : 0 ≤ b) {f₁ c₁ : ℝ} (hc₁ : 0 < c₁) :
    ∃ T : ThresholdStage S D κ₀ b, Nonempty (RegionStage T Z) ∧ (f₁ ≤ T.f ∧ T.cρ ≤ c₁ ∧ T.cθ = T.cρ ∧ T.ch = T.cρ) ∧ T.CJ = 1 ∧ T.Cα = max 1 (D.Cα₀ / D.Cα₁) ∧
      min (1 / 16) (min (1 / (2 * (|S.Cgau| + 1))) (1 / max 1 (D.Cα₀ / D.Cα₁))) ≤ T.cr := by
  have hLn : 0 < L := S.L_pos
  have hL49 : 49 ≤ L := by rw [S.L_eq]; exact S.L49
  have hL : (0 : ℝ) < L := by exact_mod_cast hLn
  have hNn : 0 < N := NeZero.pos N
  have hN : (0 : ℝ) < N := by exact_mod_cast hNn
  have hsN : 0 < Real.sqrt N := Real.sqrt_pos.2 hN
  have hA₀ := D.A₀_pos
  have hA₁ := D.A₁_pos
  have hα₀ := D.Cα₀_pos
  have hα₁ := D.Cα₁_pos
  have hC₁₂ := S.C₁₂_pos
  have hc₈ := S.O.c₈_pos
  have hδ₂ := S.O.δ₂_pos
  have hC₁₃ : 0 < S.B.C₁₃ := by have h := S.B.twentyFour_le_C₁₃; linarith only [h]
  have hu : 0 < unitConst S.r L := unitConst_pos S.hr.pos hLn
  have huf : 0 < unitFixedRadius S.r L := unitFixedRadius_pos S.hr.pos hLn
  have hB₃ : 0 < S.K.B₃ := zero_lt_one.trans_le S.B₃_eq
  have hCp : 0 < S.Cp := S.isLayerPlaq.2.1
  have hδI := S.𝔫.F.δI_pos
  have hᾱ₀ := S.ᾱ₀_pos
  have hᾱ₁ := S.ᾱ₁_pos
  have hE₀ := S.one_le_E₀
  obtain ⟨hcroot, hKroot, -⟩ := S.roots
  obtain ⟨hrep₅, hrepdl, hCrep, -, -⟩ := S.reps
  obtain ⟨hcgau, hCgau, -⟩ := S.margin
  obtain ⟨-, -, -, -, hCrm, -⟩ := S.newR
  obtain ⟨hcb, -, -, -⟩ := S.isBoundaryField
  -- the ratios of the thresholds
  obtain ⟨CW, hCW, hCW'⟩ : ∃ CW : ℝ, 0 < CW ∧ ∀ T' : SeqDom, T'.L = L → S.𝔫.F.meanBd T' S.𝔫.CD ≤ CW :=
    ⟨max 1 (S.𝔫.F.meanBd S.R₀ S.𝔫.CD), lt_max_of_lt_left one_pos, fun T' h => (meanBd_congr (h.trans S.L_eq) S.𝔫.F S.𝔫.CD).le.trans (le_max_right _ _)⟩
  obtain ⟨K₁, hK₁, hK₁1, hK₁W⟩ : ∃ K₁ : ℝ, 0 ≤ K₁ ∧ K₁ ≤ 1 ∧ 4 * (CW * K₁) ≤ 1 :=
    ⟨min 1 (1 / (4 * CW)), by positivity, min_le_left _ _, by
      have h := (le_div_iff₀' (by positivity)).1 (min_le_right (1 : ℝ) (1 / (4 * CW)))
      linarith only [h]⟩
  obtain ⟨K₂, hK₂⟩ : ∃ K₂ : ℝ, K₂ = 1 + Real.pi / 2 * S.O.C₁₂ * (D.A₀ / D.A₁) := ⟨_, rfl⟩
  have hK₂0 : 0 < K₂ := by rw [hK₂]; have := Real.pi_pos; positivity
  -- the factors of the radii
  obtain ⟨f, hf1, hf2, hfC, hff⟩ : ∃ f : ℝ, 1 ≤ f ∧ 4 ≤ f * 1 ∧ 8 * (S.Crm * D.Cα₁) ≤ f * 1 * D.Cα₀ ∧ f₁ ≤ f :=
    ⟨max f₁ (max 4 (8 * (S.Crm * D.Cα₁) / D.Cα₀)), (by norm_num : (1 : ℝ) ≤ 4).trans ((le_max_left _ _).trans (le_max_right _ _)), by rw [mul_one]; exact (le_max_left _ _).trans (le_max_right _ _),
      by rw [mul_one]; exact (div_le_iff₀ hα₀).1 ((le_max_right _ _).trans (le_max_right _ _)), le_max_left _ _⟩
  have hf0 : 0 < f := one_pos.trans_le hf1
  obtain ⟨Cα, hCα, hCαα, hCαe⟩ : ∃ Cα : ℝ, 1 ≤ Cα ∧ D.Cα₀ ≤ Cα * D.Cα₁ ∧ Cα = max 1 (D.Cα₀ / D.Cα₁) := ⟨max 1 (D.Cα₀ / D.Cα₁), le_max_left _ _, (div_le_iff₀ hα₁).1 (le_max_right _ _), rfl⟩
  have hCα0 : 0 < Cα := one_pos.trans_le hCα
  obtain ⟨n₀, hn₀⟩ : ∃ n₀ : ℝ, n₀ = 13 + 3 * (1024 * N) := ⟨_, rfl⟩
  have hn₀13 : 13 ≤ n₀ := by rw [hn₀]; linarith only [hN]
  have hn₀0 : 0 < n₀ := by linarith only [hn₀13]
  obtain ⟨r₀, hr₀⟩ : ∃ r₀ : ℝ, r₀ = 1 / (1024 * Real.sqrt N * (L : ℝ) ^ 2) := ⟨_, rfl⟩
  have hr₀0 : 0 < r₀ := by rw [hr₀]; positivity
  obtain ⟨cD, hcD⟩ : ∃ cD : ℝ, cD = 1 / (64 * n₀) := ⟨_, rfl⟩
  have hcD0 : 0 < cD := by rw [hcD]; positivity
  have hcD4 : cD ≤ 1 / 4 := by rw [hcD]; exact one_div_le_one_div_of_le (by norm_num) (by linarith only [hn₀13])
  have hroom₀ : S.ᾱ₀ ≤ cD * r₀ := by rw [hcD, hr₀, hn₀]; exact Z.room₀
  have hroom₁ : S.ᾱ₁ ≤ r₀ / 4 := by rw [hr₀]; exact Z.room₁
  have hgr : RadiusGrowth fun _ => r₀ := fun i g hig => by
    have h1 : (2 : ℝ) ^ 1 ≤ 2 ^ (g - i) := pow_le_pow_right₀ one_le_two (by omega)
    have h2 := mul_le_mul_of_nonneg_right h1 hr₀0.le
    linarith only [h2, hr₀0]
  -- the sizes of the moves of the fields
  obtain ⟨a₈, ha₈, ha₈0⟩ := ((eventually_mul_le_nhdsGT (2 + 4 * (L : ℝ) ^ 3 * unitConst S.r L) huf).and self_mem_nhdsWithin).exists
  have ha₈0 : 0 < a₈ := ha₈0
  have hX1 := (HistoryTests.BoundaryChangeStep.exists_fluctRemainder_add_eq (L := L) S.hr S.hG).choose_spec.1
  have hX2 := (HistoryTests.BoundaryChangeStep.exists_isMinimal_oldBackground (L := L) S.hG S.hr).choose_spec.choose_spec.1
  have hX3 := (HistoryTests.BoundaryChangeStep.exists_isMinimal_oldBackground (L := L) S.hG S.hr).choose_spec.choose_spec.2.1
  have hmin : 0 < min (min S.K.a₁v (1 / 48 / Real.sqrt N)) (min (S.K.a₀v / (14 * N)) (min S.cb S.cd)) :=
    lt_min (lt_min S.K.a₁v_pos (by positivity)) (lt_min (div_pos S.K.a₀v_pos (by positivity)) (lt_min hcb S.cd_pos))
  have hmean : 0 < GaugeGroup.meanRadiusOf S.r := GaugeGroup.meanRadiusOf_pos S.hr.pos
  obtain ⟨mv, ⟨m1, m2, m3, m4, m5⟩, hmv⟩ := (((eventually_mul_le_nhdsGT 1 (by norm_num : (0 : ℝ) < 1 / 16)).and ((eventually_mul_le_nhdsGT 1 (half_pos hX1)).and ((eventually_mul_le_nhdsGT 4 (half_pos hX2)).and
    ((eventually_mul_le_nhdsGT ((HistoryTests.BoundaryChangeStep.exists_isMinimal_oldBackground (L := L) S.hG S.hr).choose_spec.choose * 4) (half_pos hmin)).and
      (eventually_mul_le_nhdsGT (Real.sqrt N * (6 * (((L - 1) / 2 : ℕ) : ℝ) ^ 2 * 8)) (half_pos hmean)))))).and self_mem_nhdsWithin).exists
  have hmv : 0 < mv := hmv
  rw [one_mul] at m1 m2
  -- the constants of the fluctuation field
  obtain ⟨Kτ, hKτ⟩ : ∃ Kτ, Kτ = S.Kroot := ⟨_, rfl⟩
  have hKτ0 : 0 < Kτ := by rw [hKτ]; exact one_pos.trans_le hKroot
  obtain ⟨Kα, hKα⟩ : ∃ Kα, Kα = 4 * (L : ℝ) ^ 2 * S.K.B₃ + 8 * (S.Cp * S.O.C₁₂) := ⟨_, rfl⟩
  have hKα0 : 0 < Kα := by rw [hKα]; positivity
  have hKK : 1 ≤ Kτ * Kα := by
    have h₁ : (1 : ℝ) ≤ L := by exact_mod_cast hLn
    have h₂ : 1 ≤ (L : ℝ) ^ 2 * S.K.B₃ := one_le_mul_of_one_le_of_one_le (one_le_pow₀ h₁) S.B₃_eq
    have h₃ : 0 < S.Cp * S.O.C₁₂ := mul_pos hCp hC₁₂
    exact one_le_mul_of_one_le_of_one_le (hKτ ▸ hKroot) (by rw [hKα]; linarith only [h₂, h₃])
  obtain ⟨k₁, hk₁⟩ : ∃ k₁, k₁ = max 1 (Kτ * Kα * (D.A₀ / D.Cα₀)) := ⟨_, rfl⟩
  have hk₁0 : 0 < k₁ := hk₁ ▸ lt_max_of_lt_left one_pos
  have hk₁r : Kτ * Kα * (D.A₀ / D.Cα₀) ≤ k₁ := hk₁ ▸ le_max_right _ _
  -- the regularity of the gauge fields
  obtain ⟨cr, hcr, r1, r2, r3, hcre⟩ : ∃ cr : ℝ, 0 < cr ∧ cr ≤ 1 / 16 ∧ cr ≤ 1 / (2 * (|S.Cgau| + 1)) ∧ cr ≤ 1 / Cα ∧ cr = min (1 / 16) (min (1 / (2 * (|S.Cgau| + 1))) (1 / Cα)) :=
    ⟨min (1 / 16) (min (1 / (2 * (|S.Cgau| + 1))) (1 / Cα)), by positivity, min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _), rfl⟩
  have r0 : cr ≤ 1 := r1.trans (by norm_num)
  have hL128 : 1 ≤ 128 * (L : ℝ) ^ 2 := by
    have h₁ : (1 : ℝ) ≤ L := by exact_mod_cast hLn
    linarith only [one_le_pow₀ (n := 2) h₁]
  -- the numbers of the terms of `P(X)`
  obtain ⟨cR, hcR⟩ : ∃ cR, cR = S.𝔫.F.δI / 256 := ⟨_, rfl⟩
  have hcR0 : 0 < cR := by rw [hcR]; positivity
  obtain ⟨Crr, hCrr⟩ : ∃ Crr, Crr = Real.exp (S.𝔫.F.δI / 16) := ⟨_, rfl⟩
  have hCrr0 : 0 < Crr := by rw [hCrr]; exact Real.exp_pos _
  obtain ⟨Kj, hKj⟩ : ∃ Kj, Kj = 8 * ((L : ℝ) ^ (e + 1)) ^ 4 * (jacConst.{0, 0} * Module.finrank ℝ (GaugeGroup.LieSpace S.hG)) := ⟨_, rfl⟩
  have hKj0 : 0 ≤ Kj := by rw [hKj]; have := jacConst_pos.{0, 0}; positivity
  obtain ⟨Cu, cu, HU⟩ := Z.uncut
  obtain ⟨ch₀, c₂u, hch₀, hc₂u, HU⟩ := HU D hp₀ hq₁ hK₂0 hCrr0.le hcR0 (one_pos : (0 : ℝ) < 1)
  obtain ⟨η, ε', c₀, hc₀, HP⟩ := exists_gamma_partsNums D hp₀ hq hq₁ S.𝔫 (E₀ := 2 * S.E₀) (cJ := jacConst.{0, 0}) (Kj := Kj) (W := (2 * S.𝔫.F.RW + 20) * L * (L : ℝ) ^ S.𝔫.mw + 2 * (L : ℝ) ^ admExp S.hG S.R₀ ((by norm_num : 28 ≤ 49).trans S.L49))
    (f := f) (CJ := 1) (Cτ := Kτ * Kα) (k₁ := k₁) (k₃ := k₁ + 1) hL49 Z.actConst S.C₁₀_pos Z.cly_pos Z.actGood.cGam'_pos S.γF_pos (by linarith only [hE₀]) S.κ_L Z.κM Z.act_exp hCW' hCW hK₁ hK₂0 hK₁W hcR0 hCrr0.le jacConst_pos.{0, 0} hKj0 (by positivity)
    (admRad_pos S.hG S.R₀ ((by norm_num : 28 ≤ 49).trans S.L49)) (admDer_nonneg S.hG S.R₀ ((by norm_num : 28 ≤ 49).trans S.L49)) hf1 le_rfl (mul_pos hKτ0 hKα0).le hk₁0 hk₁r le_rfl (one_pos : (0 : ℝ) < 1)
  -- the number of the radii of the rotations, of the boundary fields, and of the anchors
  obtain ⟨cρ, hcρ, hcρ1, hcρs, hcρc, hcρh, hcρd⟩ : ∃ cρ : ℝ, 0 < cρ ∧ cρ ≤ 1 ∧ n₀ * 1 * Cα * cρ ≤ 1 / 2 * (1 / 8) / 4 ∧ cρ ≤ c₀ ∧ cρ ≤ ch₀ ∧ cρ ≤ c₁ := by
    have h1 : 1 * 1 ≤ n₀ * Cα := mul_le_mul (by linarith only [hn₀13]) hCα zero_le_one hn₀0.le
    have h2 : 1 / (64 * n₀ * Cα) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith only [h1]
    have h3 : n₀ * 1 * Cα * (1 / (64 * n₀ * Cα)) = 1 / 2 * (1 / 8) / 4 := by
      field_simp
      norm_num
    refine ⟨min (1 / (64 * n₀ * Cα)) (min (min c₀ ch₀) c₁), lt_min (by positivity) (lt_min (lt_min hc₀ hch₀) hc₁), (min_le_left _ _).trans h2, (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)).trans_eq h3, ?_, ?_, (min_le_right _ _).trans (min_le_right _ _)⟩
    · exact (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
    · exact (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  obtain ⟨τp, hτp, HP⟩ := HP hcρ hcρc hcρ hcρc
  -- the constants of the density
  obtain ⟨bP, hbP⟩ : ∃ bP, bP = Real.exp (2 * κ) * stepE₀ S.𝔫.F (Module.finrank ℝ (JacReal.VR S.hG)) L e κ + 6 * 1 := ⟨_, rfl⟩
  have hbP0 : 0 ≤ bP := by
    rw [hbP]
    have h : 1 ≤ stepE₀ S.𝔫.F (Module.finrank ℝ (JacReal.VR S.hG)) L e κ := le_max_left _ _
    have h1 := mul_nonneg (Real.exp_pos (2 * κ)).le (zero_le_one.trans h)
    linarith only [h1]
  obtain ⟨B₀, hB₀⟩ : ∃ B₀, B₀ = bP + 2 ^ 9 * ((L : ℝ) ^ e) ^ 4 * (S.E₀ + 1 / 2) + 1 / 2 + 1 / 2 := ⟨_, rfl⟩
  have hB₀0 : 0 < B₀ := by
    have h : 0 ≤ 2 ^ 9 * ((L : ℝ) ^ e) ^ 4 * (S.E₀ + 1 / 2) := mul_nonneg (by positivity) (by linarith only [hE₀])
    rw [hB₀]; linarith only [h, hbP0]
  obtain ⟨ct, hct, hct0⟩ := ((eventually_mul_le_nhdsGT 2 (div_pos hcρ hf0)).and self_mem_nhdsWithin).exists
  have hct0 : 0 < ct := hct0
  -- the length of the collars
  have hgap : 0 < 1 / 4 * WalkFamilies.gammaGap S.hG S.R₀ S.𝔫.rM := mul_pos (by norm_num) (WalkFamilies.gammaGap_pos _ _ _)
  obtain ⟨Rm, ⟨hR50, R1, R2, R3, R4⟩⟩ : ∃ Rm : ℕ, 50 ≤ Rm ∧ 12 * S.O.C₁₂ * Real.exp (-(S.O.δ₂ * Rm) / 4) ≤ D.A₁ / D.A₀ ∧ S.B.C₁₃ * S.B.C₁₃ * Real.exp (-(S.O.δ₂ * Rm)) ≤ D.A₁ / D.A₀ ∧
      S.O.C₁₂ * Real.exp (-(S.O.δ₂ * Rm) / 4) ≤ D.A₁ / D.A₀ ∧ S.𝔫.F.gapFactor N S.R₀ S.𝔫.CD * S.𝔫.F.gapDiam S.R₀.L S.𝔫.mw * Crr * Real.exp (-(cR * Rm)) ≤ 1 / 4 * WalkFamilies.gammaGap S.hG S.R₀ S.𝔫.rM := by
    have k : ∀ (K : ℝ) {δ B : ℝ}, 0 < δ → 0 < B → ∀ᶠ m : ℕ in atTop, K * Real.exp (-(δ * m)) ≤ B := fun K δ B hδ hB => by
      have h : Tendsto (fun m : ℕ => K * Real.exp (-(δ * m))) atTop (𝓝 (K * 0)) :=
        (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hδ)).const_mul K
      rw [mul_zero] at h
      exact h.eventually (eventually_le_nhds hB)
    have q4 : ∀ m : ℕ, -(S.O.δ₂ * m) / 4 = -(S.O.δ₂ / 4 * m) := fun m => by ring
    simp only [q4]
    exact ((eventually_ge_atTop 50).and ((k _ (by positivity) (div_pos hA₁ hA₀)).and ((k _ hδ₂ (div_pos hA₁ hA₀)).and ((k _ (by positivity) (div_pos hA₁ hA₀)).and (k _ hcR0 hgap))))).exists
  -- the bound of the thresholds
  have hMe : 0 < (L : ℝ) ^ e := by positivity
  obtain ⟨τ, ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9, t10⟩, ⟨t11, t12, t13, t14, t15, t16, t17, t18, t19, t20⟩, ⟨t21, t22⟩, hτ⟩ :=
    (((eventually_mul_le_nhdsGT 4 hr₀0).and ((eventually_mul_le_nhdsGT 1 (lt_min hᾱ₀ hᾱ₁)).and ((eventually_mul_le_nhdsGT Kα hcroot).and ((eventually_mul_le_nhdsGT (20 * (L : ℝ) ^ 4 * (L : ℝ) ^ e * (Kτ * Kα)) hrep₅).and
      ((eventually_mul_le_nhdsGT ((L : ℝ) ^ e * (2 * (Kτ * Kα))) hrepdl).and ((eventually_mul_le_nhdsGT (Real.sqrt N * (Kτ * Kα)) (by norm_num : (0 : ℝ) < 1 / 512)).and
      ((eventually_mul_le_nhdsGT (Kτ * Kα) (by norm_num : (0 : ℝ) < 1 / 512)).and ((eventually_mul_le_nhdsGT (S.Crep * (2 * (Kτ * Kα))) hᾱ₀).and ((eventually_mul_le_nhdsGT (Kτ * Kα) (lt_min hᾱ₀ hᾱ₁)).and
      (eventually_mul_le_nhdsGT ((L : ℝ) ^ e * (Kτ * Kα)) hcgau)))))))))).and
    (((eventually_mul_le_nhdsGT 2 hc₈).and ((eventually_mul_le_nhdsGT 1 (by norm_num : (0 : ℝ) < 1 / 64)).and ((eventually_mul_le_nhdsGT (8 / 3 + 2 * K₂) S.εmax_pos).and
      ((eventually_mul_le_nhdsGT (5 / 2 * (L : ℝ) ^ 2) (lt_min (lt_min (lt_min S.K.a₁v_pos hcb) (lt_min S.cr_pos S.cd_pos)) S.cs_pos)).and
      ((eventually_mul_le_nhdsGT S.O.C₁₂ (lt_min hcb (lt_min (by positivity : 0 < a₈ / 8) S.hr.pos))).and ((eventually_mul_le_nhdsGT (5 / 2) (meanTransportConst_pos (G := G) S.hr.pos hLn)).and
      ((eventually_mul_le_nhdsGT 1 S.B.c_bc_pos).and ((eventually_mul_le_nhdsGT (7 / 6 * (1 + 2 * (L : ℝ) ^ 3 * unitConst S.r L) * (8 / 3 + 2 * K₂)) hmv).and
      ((eventually_mul_le_nhdsGT ((2 + 4 * (L : ℝ) ^ 3 * unitConst S.r L) * (8 / 3 + 2 * K₂)) huf).and (eventually_mul_le_nhdsGT ct (by norm_num : (0 : ℝ) < 1 / 2))))))))))).and
    (((eventually_mul_le_nhdsGT ((L : ℝ) ^ e * (Kτ * Kα + 1)) hrepdl).and (eventually_mul_le_nhdsGT (S.Crep * (Kτ * Kα + 1)) hᾱ₀)).and self_mem_nhdsWithin))).exists
  have hτ : 0 < τ := hτ
  rw [one_mul] at t2 t12 t17
  have hτf : 4 * (τ / f) ≤ r₀ := (mul_le_mul_of_nonneg_left (div_le_self hτ.le hf1) (by norm_num)).trans t1
  obtain ⟨E₀c, hE₀c⟩ : ∃ E₀c, E₀c = max 1 (2 ^ 11 * (2 ^ (6 * 2 ^ 10) + 1) * Real.exp (24 * κ) * ((L : ℝ) * max 1 (max (L * (L ^ e : ℕ) * (2 * D.r / Real.exp 1) ^ D.r)
    (max (r₀ * f / (1 / 2 * D.Cα₀)) (max (r₀ * f / (1 / 2 * D.Cα₁)) (cD * r₀ * f / (cρ * D.Cα₀)))))) ^ 4) := ⟨_, rfl⟩
  have pe : ∀ x y : ℝ, x * (Kτ * (Kα * y)) = x * (Kτ * Kα) * y := fun x y => by ring
  let T : ThresholdStage S D κ₀ b :=
    { E₀c := E₀c, cθ := cρ, ch := cρ, fR := 1, f := f, cρ := cρ, CJ := 1, Cα := Cα, r₀ := r₀, r₁ := r₀, cD := cD, K₁ := K₁, K₂ := K₂, B₀ := B₀, cmv := 1, Kα := Kα, Kτ := Kτ, τ := τ, a₈ := a₈, mv := mv
      Kε := 16 * (Kτ * Kα) * f * (32 * Kτ) * (128 * (L : ℝ) ^ 2) / cr, bP := bP, cr := cr, Da := 0, Rm := Rm
      E₀c_pos := hE₀c ▸ lt_max_of_lt_left one_pos, cθ_pos := hcρ, ch_pos := hcρ, f_pos := hf0, cρ_pos := hcρ, r₀_pos := hr₀0, r₁_pos := hr₀0, cD_pos := hcD0, one_le_CJ := le_rfl
      valid_const :=
        { half_le := le_rfl, lt_one := by norm_num, β_nonneg := by norm_num, β_le := by norm_num, one_le_CJ := le_rfl, one_le_Cα := le_rfl, c_nonneg := hcD0.le, ρ₀_nonneg := fun _ => hr₀0.le, ρ₁_nonneg := fun _ => hr₀0.le, reg_nonneg := fun _ => le_rfl, one_le_Kreg := le_rfl
          growth₀ := hgr, growth₁ := hgr, ρ₀_le := fun _ => (one_mul r₀).ge
          step := by show (13 + 3 * (1024 * (N : ℝ))) * 1 * 1 * cD ≤ 1 / 2 * (1 / 8) / 4; rw [← hn₀, hcD]; exact le_of_eq (by field_simp; norm_num)
          small := fun _ => le_of_eq (by show (L : ℝ) ^ 2 * (r₀ + r₀) = 1 / (512 * Real.sqrt N); rw [hr₀]; field_simp; norm_num) }
      ᾱ₀_le := hroom₀.trans (by rw [mul_one]; have h := mul_le_mul_of_nonneg_right hcD4 hr₀0.le; linarith only [h]), ᾱ₁_le := hroom₁, ᾱ_min := (min_le_left _ _).trans hroom₀, κ₀_gt := hκ₀, third₀ := hτf, third₁ := hτf
      fR_pos := one_pos, f_fR := hf2, one_le_f := hf1, one_le_Cα := hCα, radii_step := by rw [← hn₀]; exact hcρs, Cα_le := hCαα, f_Crm := hfC, fR_small := by rw [one_mul]; exact t2, Kτ_eq := hKτ, root_le := t3
      rep_le := ⟨by rw [pe]; exact t4, by rw [← two_mul]; exact le_trans (le_of_eq (by ring)) t5, by rw [pe]; exact t6, by rw [← mul_assoc]; exact t7, by rw [← two_mul]; exact le_trans (le_of_eq (by ring)) t8, by rw [← mul_assoc]; exact t9, by rw [pe]; exact t10⟩
      explicitRep_le := ⟨le_trans (le_of_eq (by ring)) t21, le_trans (le_of_eq (by ring)) t22⟩
      cr_pos := hcr, cr_CJ := by linarith only [r1], cr_Cα := (le_div_iff₀' hCα0).1 r3, cr_le := r0.trans hKK, cr_k₁ := r0.trans (le_max_left _ _)
      cr_gau := by
        have h1 := (le_div_iff₀' (by positivity)).1 r2
        have h2 := mul_le_mul_of_nonneg_right (le_abs_self S.Cgau) hcr.le
        linarith only [h1, h2, hcr]
      Kε_ge := (le_mul_of_one_le_right (by positivity) hL128).trans (mul_div_cancel₀ _ hcr.ne').ge, Kε_layers := (mul_div_cancel₀ _ hcr.ne').ge, cmv_pos := one_pos, cρ_le := hcρ1, E₀c_ge := hE₀c ▸ le_max_right _ _, B₀_ge := hB₀.ge, Kα_pos := hKα0, Kα_ge := hKα.ge, τ_pos := hτ, τ_le_c₈ := t11, τ_small := t12, τ_εmax := t13, τ_data := t14, τ_dev := t15, τ_mean := t16
      τ_cbc := t17, a₈_le := ha₈, A₁_le := hA, K₁_nonneg := hK₁, K₁_le := hK₁1, K₂_ge := hK₂.ge, B₀_pos := hB₀0, Rm_ge := hR50, Rm_tail := R1, Rm_field := R2, Rm_const := R3
      mv_ge := by rw [← mul_assoc]; exact t18, coord := by rw [← mul_assoc]; exact t19, mv_le := m1, mv_lt := m2.trans_lt (half_lt_self hX1)
      mv_data := (add_le_add Z.cs_data m3).trans (add_halves _).le
      mv_min := (mul_add _ _ _).trans_le ((add_le_add Z.cs_min ((mul_assoc _ _ _).symm.trans_le m4)).trans (add_halves _).le)
      mv_const := zero_le_one.trans hX3
      mv_mean := by
        have e1 : Real.sqrt N * (6 * (((L - 1) / 2 : ℕ) : ℝ) ^ 2 * (2 * (S.K.B₃ * S.cs) + 8 * mv)) = Real.sqrt N * (6 * (((L - 1) / 2 : ℕ) : ℝ) ^ 2 * (2 * (S.K.B₃ * S.cs))) + Real.sqrt N * (6 * (((L - 1) / 2 : ℕ) : ℝ) ^ 2 * 8) * mv := by ring
        exact e1.trans_le ((add_le_add Z.cs_mean m5).trans (add_halves _).le) }
  refine ⟨T, ?_, ⟨hff, hcρd, rfl, rfl⟩, rfl, hCαe, by rw [← hCαe]; exact hcre.ge⟩
  obtain ⟨c₂p, γp, hc₂p, hγp, -, HS⟩ := Z.stepParts D hp₀ hq hq₁ (κ₀ := κ₀) (KD := T.KD) (cζ := stepZeta_bounds.choose) hK₂0 (by linarith only [hκ₀]) hf0 hcρ hb hB₀0.le hct0 hτp stepZeta_bounds.choose_spec.1.le
  obtain ⟨γu, hγu, -, HU⟩ := HU hcρ hcρh
  obtain ⟨γq, hγq, -, HP⟩ := HP (lt_min hc₂p hc₂u)
  obtain ⟨c₃, hc₃, hreads⟩ := Z.reads
  have hcG := Z.actGood.cGam'_pos
  have hγF := S.γF_pos
  have hcurr : 0 < min (1 / (48 * Real.sqrt N)) (min (S.𝔫.F.cGam' / (8 * (L : ℝ) ^ 4)) (S.𝔫.γ / (64 * (L : ℝ) ^ 6 * (1 + 2560 * N)))) := by positivity
  obtain ⟨a, ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩, ha⟩ := (((eventually_mul_le_nhdsGT 1 hc₃).and ((eventually_mul_le_nhdsGT 1 (by norm_num : (0 : ℝ) < 1 / 2048)).and ((eventually_mul_le_nhdsGT ((L : ℝ) ^ 2) Z.moves.c_pos).and
    ((eventually_mul_le_nhdsGT 1 Z.cw_pos).and ((eventually_mul_le_nhdsGT (((2 * S.𝔫.F.RW + 20) * L * (L : ℝ) ^ S.𝔫.mw + 2 * (L : ℝ) ^ Z.mW) * (L : ℝ) ^ 3) Z.c5'_pos).and
    ((eventually_mul_le_nhdsGT (2 * (L : ℝ) ^ 2 * Z.B2' * ((2 * S.𝔫.F.RW + 20) * L * (L : ℝ) ^ S.𝔫.mw + 2 * (L : ℝ) ^ Z.mW) * (L : ℝ) ^ 3) (half_pos hcG)).and ((eventually_mul_le_nhdsGT (64 * (L : ℝ) ^ 6) hγF).and
    ((eventually_mul_le_nhdsGT 1 (by positivity : 0 < 1 / (48 * Real.sqrt N))).and ((eventually_mul_le_nhdsGT Z.Cw (half_pos hcurr)).and (eventually_mul_le_nhdsGT (S.𝔫.F.gapFactor N S.R₀ S.𝔫.CD * (2 * Z.Cw / (min (1 / (48 * Real.sqrt N)) (min (S.𝔫.F.cGam' / (8 * (L : ℝ) ^ 4)) (S.𝔫.γ / (64 * (L : ℝ) ^ 6 * (1 + 2560 * N))))) + 4 * Z.Cw)) hgap)))))))))).and self_mem_nhdsWithin).exists
  have ha : 0 < a := ha
  rw [one_mul] at a1 a2 a4 a8
  exact ⟨
    { cA := S.𝔫.cA, CA := S.𝔫.CA, Cr := S.𝔫.Cr, cR := cR, Crr := Crr, Kj := Kj, c₂ := min c₂p c₂u, β := 1, τ := τp, η := η, ε' := ε', ct := ct, c₃ := c₃, k₁ := k₁, k₃ := k₁ + 1, a := a
      cR_nonneg := hcR0.le, cR_le := hcR.le, Crr_ge := hCrr.ge, Kj_ge := hKj.ge, bP_nonneg := hbP ▸ hbP0, bP_le := hbP.ge, τ_nonneg := hτp.le, ct_pos := hct0, ct_le := hct, ct_half := t20, Da_le := Nat.zero_le _, reads := hreads
      a_pos := ha, k₁_pos := hk₁0, k₁_ge := hk₁.ge, k₃_ge := le_rfl, a_c₃ := a1, a_lt := a2.trans_lt (by norm_num), a_move := a3, a_cw := a4, a_reg := by rw [← mul_assoc]; exact a5, a_der := by rw [← mul_assoc]; exact a6, a_γ := a7, a_N := a8
      a_curr := a9.trans_lt (half_lt_self hcurr), a_gap := by rw [CoreTerm.stayCost_eq, ← mul_assoc]; exact a10
      cut := le_of_eq_of_le (by ring) R4
      parts := ⟨γq, hγq, fun γ hγ h {s C} hs hL' {n} hn {E A t₀ n' γ₀ θ δ y εf Rr} e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 => HP γ hγ h hs hL' hn e1 e2 e3 e4 e5 e6 e7 e8 e9 e10⟩
      stepParts := ⟨γp, hγp, fun γ hγ h => StepPartsHold.mono (HS γ hγ h) (min_le_left _ _)⟩
      uncut := ⟨Cu, cu, γu, hγu, fun γ hγ h => UncutTermsHold.mono (HU γ hγ h) (min_le_right _ _)⟩ }⟩

end CoreLean.WilsonLoop

end
