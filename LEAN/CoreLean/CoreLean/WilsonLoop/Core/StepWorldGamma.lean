module

public import CoreLean.WilsonLoop.Core.StepFrameOperation
public import CoreLean.WilsonLoop.Core.StepWorldOfStages

@[expose] public section

/-!
# The Common Objects of the Steps for a Small Coupling

`exists_gamma_stepWorld`: for the constants of `StepWorldStages` there is `γ₅ > 0` such that for `γ ≤ γ₅` and every system of parameters there is a frame of the construction for which every step has the common objects
`StepWorld` with the numbers of its regions. The facts of `StepWorldFrame` and `StepWorldOfStages` hold for small `γ` by the theorems `exists_gamma_…`; two of them are proved here: the threshold of the activities without a
background field (`forSmall_sharp`) and the bound of the boundary fields by the threshold `ϑ_n` (`forSmall_weight`).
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

/-- **The threshold of the mean integral**: at the bound `(1 + 2¹¹M⁸E²)C₁₀·(5/3)ϑ_nM^q` of the potentials, `E = ϑ_n/g_n`, the number `ε^m_H` is below the threshold of the convergence of the expansions for small `γ`. -/
theorem forSmall_sharp (D : ThresholdData) (hp₀ : 1 / 2 < D.p₀) (hpq : D.p₀ < D.q₀) (hq₁ : D.q₁ = D.q₀) {cA E₀ C₁₀ κ L M : ℝ} (hcA : 0 < cA) (hC : 0 < C₁₀) (hL : 0 < L) (hM : 0 < M) (q : ℕ) : ForSmall D fun s C =>
    ∀ n < C.k, 2 ^ 11 * epsHm cA E₀ ((1 + 2 ^ 11 * M ^ 8 * (3 / 5 * (5 / 3 * s.ϑ n / s.g n)) ^ 2) * (C₁₀ * (5 / 3 * s.ϑ n) * M ^ q)) κ L M (3 / 5 * (5 / 3 * s.ϑ n / s.g n)) 0 ≤
      PolymerGrid.c7 * Real.exp (-(15 / 4 * κ)) := by
  have hp : 0 < D.p₀ := by linarith only [hp₀]
  have hA := D.A₁_pos
  have hA₀ := D.A₀_pos
  obtain ⟨B, hB⟩ : ∃ B, B = C₁₀ * (5 / 3) * M ^ q := ⟨_, rfl⟩
  have hB0 : 0 < B := by rw [hB]; positivity
  obtain ⟨K, hK⟩ : ∃ K, K = Real.exp (2 ^ 9 + 32) * createdRatio cA E₀ κ L M (1 / B) := ⟨_, rfl⟩
  have hK0 : 0 < K := by rw [hK]; exact mul_pos (Real.exp_pos _) (createdRatio_pos hcA hL hM (by positivity))
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = PolymerGrid.c7 * Real.exp (-(15 / 4 * κ)) / (2 ^ 11 * K) := ⟨_, rfl⟩
  have hτ0 : 0 < τ := by rw [hτ]; have := PolymerGrid.c7_pos; positivity
  obtain ⟨W, hW⟩ : ∃ W, W = 1 + 2 ^ 11 * M ^ 8 := ⟨_, rfl⟩
  have hW1 : 1 ≤ W := by rw [hW]; have : 0 < M ^ 8 := by positivity
                         linarith only [this]
  have hg2 : 0 < gam2 cA M := by unfold gam2; positivity
  obtain ⟨γ₁, g₁, g₁', H₁⟩ := exists_gamma_thresholds D hp₀ (K := 1) (c₁ := 9 / (2 * gam2 cA M)) (b := 1) one_pos (by positivity) one_pos
  obtain ⟨γ₂, g₂, -, H₂⟩ := exists_gamma_outer D hp hq₁ (E₁ := 1) (cR := 1) (Ct := 0) (Cs := 1) (cs := 1) one_pos le_rfl zero_le_one one_pos
  obtain ⟨γ₃, g₃, -, H₃⟩ := exists_gamma_eps_le D hp hq₁ hpq (η := τ / (W * B * (D.A₁ / D.A₀))) (by positivity)
  refine ⟨min γ₁ (min γ₂ γ₃), lt_min g₁ (lt_min g₂ g₃), (min_le_left _ _).trans_lt g₁', fun γ hγ h {s C} hs n hn => ?_⟩
  obtain ⟨-, h1⟩ := H₁ γ hγ (h.trans (min_le_left _ _)) hs hn.le
  obtain ⟨-, h2, -, -, h3⟩ := H₂ γ hγ (h.trans ((min_le_right _ _).trans (min_le_left _ _))) hs hn
  obtain ⟨h4, h5⟩ := H₃ γ hγ (h.trans ((min_le_right _ _).trans (min_le_right _ _))) hs (Nat.le_succ n) hn
  have hϑ := hs.ϑ_eq n hn.le
  have hϑ0 : 0 < s.ϑ n := by rw [hϑ]; exact mul_pos (div_pos hA hA₀) h4
  have h6 : 0 ≤ s.α₁ (n + 1) := by
    have k1 := hs.ĝ_pos _ hn
    have k2 : 0 < logInv (s.ĝ (n + 1)) := by rw [logInv_eq]; have := Real.log_neg k1 (((hs.ĝ_le _ hn).trans h).trans_lt ((min_le_left _ _).trans_lt g₁')); linarith only [this]
    rw [hs.α₁_eq _ hn]; exact mul_nonneg (mul_nonneg D.Cα₁_pos.le k1.le) (Real.rpow_nonneg k2.le _)
  obtain ⟨E, hE⟩ : ∃ E, E = s.ϑ n / s.g n := ⟨_, rfl⟩
  rw [one_mul, ← hE] at h1
  rw [← hE] at h2 h3
  have e1 : 3 / 5 * (5 / 3 * s.ϑ n / s.g n) = E := by rw [hE]; ring
  obtain ⟨x, hx⟩ : ∃ x, x = (1 + 2 ^ 11 * M ^ 8 * E ^ 2) * (C₁₀ * (5 / 3 * s.ϑ n) * M ^ q) := ⟨_, rfl⟩
  rw [e1, ← hx]
  have e2 : x = (1 + 2 ^ 11 * M ^ 8 * E ^ 2) * (B * s.ϑ n) := by rw [hx, hB]; ring
  have hE2 : 0 ≤ E ^ 2 := sq_nonneg E
  have hBϑ : 0 < B * s.ϑ n := mul_pos hB0 hϑ0
  have hx1 : B * s.ϑ n ≤ x := by rw [e2]; exact le_mul_of_one_le_left hBϑ.le (le_add_of_nonneg_right (by positivity))
  have hxτ : x ≤ τ := by
    have k1 : 1 + 2 ^ 11 * M ^ 8 * E ^ 2 ≤ W * (1 + E ^ 2) := by
      have k2 : 0 ≤ 2 ^ 11 * M ^ 8 := by positivity
      rw [hW, show (1 + 2 ^ 11 * M ^ 8) * (1 + E ^ 2) = 1 + 2 ^ 11 * M ^ 8 * E ^ 2 + (2 ^ 11 * M ^ 8 + E ^ 2) by ring]
      linarith only [k2, hE2]
    have k3 : s.ϑ n ≤ D.A₁ / D.A₀ * (τ / (W * B * (D.A₁ / D.A₀)) * (s.α₀ (n + 1) + s.α₁ (n + 1))) := by
      rw [hϑ]
      exact mul_le_mul_of_nonneg_left (h5.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right h6) (by positivity))) (by positivity)
    calc x ≤ W * (1 + E ^ 2) * (B * s.ϑ n) := by rw [e2]; exact mul_le_mul_of_nonneg_right k1 hBϑ.le
      _ ≤ W * (1 + E ^ 2) * (B * (D.A₁ / D.A₀ * (τ / (W * B * (D.A₁ / D.A₀)) * (s.α₀ (n + 1) + s.α₁ (n + 1))))) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left k3 hB0.le) (by positivity)
      _ = τ * ((1 + E ^ 2) * (s.α₀ (n + 1) + s.α₁ (n + 1))) := by field_simp
      _ ≤ τ * 1 := mul_le_mul_of_nonneg_left h3 hτ0.le
      _ = τ := mul_one τ
  have hw : wM cA M E ≤ 1 / B * x := by
    have k1 : s.ϑ n ≤ 1 / B * x := by rw [one_div, ← div_eq_inv_mul, le_div_iff₀' hB0]; exact hx1
    refine le_trans (le_of_eq ?_) (h1.trans k1)
    rw [wM]; congr 1; field_simp
  have h7 := epsHm_le_ratio_of_le_one (E₀ := E₀) (κ := κ) hcA hL hM (hBϑ.le.trans hx1) zero_le_one hw
  have h8 : epsHm cA E₀ x κ L M E 0 ≤ K * x := h7.trans (le_of_eq (by rw [hK]; ring))
  have h9 := (le_div_iff₀' (by positivity)).1 (hxτ.trans hτ.le)
  linarith only [h8, h9]

/-- **The bound of the boundary fields is small against the threshold** `ϑ_n` for small `γ`. -/
theorem forSmall_weight (D : ThresholdData) (hp₀ : 0 < D.p₀) (hq₁ : D.q₁ = D.q₀) (K : ℝ) {ch : ℝ} (hch : 0 < ch) : ForSmall D fun s C => ∀ n < C.k, K * (s.bdFieldRadius C.k ch (n + 1) / 2) ≤ s.ϑ n := by
  have hA := D.A₁_pos
  have hA₀ := D.A₀_pos
  obtain ⟨γ₂, g₂, g₂', H₂⟩ := exists_gamma_outer D hp₀ hq₁ (E₁ := |K| * ch * (D.A₁ / D.A₀)) (cR := 1) (Ct := 0) (Cs := 1) (cs := 1) one_pos le_rfl zero_le_one one_pos
  refine ⟨γ₂, g₂, g₂', fun γ hγ h {s C} hs n hn => ?_⟩
  obtain ⟨h1, h2, -⟩ := H₂ γ hγ h hs hn
  have hg : 0 < s.g n := (hs.ĝ_pos n hn.le).trans_le (hs.ĝ_le_g n hn.le)
  have hϑ := hs.ϑ_eq n hn.le
  have hϑ0 : 0 < s.ϑ n := hg.trans_le ((one_le_div hg).1 h2)
  have hε0 : 0 < s.ε n := by
    rw [hϑ] at hϑ0; exact (mul_pos_iff_of_pos_left (div_pos hA hA₀)).1 hϑ0
  have hR : s.bdFieldRadius C.k ch (n + 1) = ch * s.g n ^ 2 / s.ε n := by rw [StepNumbers.bdFieldRadius, Nat.add_sub_cancel, min_eq_left hn.le]
  have e1 : ch * s.g n ^ 2 / s.ε n = ch * (D.A₁ / D.A₀) * s.g n ^ 2 / s.ϑ n := by rw [hϑ]; field_simp
  have h3 : |K| * ch * (D.A₁ / D.A₀) * s.g n ≤ s.ϑ n := (le_div_iff₀ hg).1 h1
  have h4 : s.g n ≤ s.ϑ n := (one_le_div hg).1 h2
  have h5 : |K| * (ch * (D.A₁ / D.A₀) * s.g n ^ 2) ≤ s.ϑ n * s.ϑ n := by
    calc |K| * (ch * (D.A₁ / D.A₀) * s.g n ^ 2) = |K| * ch * (D.A₁ / D.A₀) * s.g n * s.g n := by ring
      _ ≤ s.ϑ n * s.ϑ n := mul_le_mul h3 h4 hg.le hϑ0.le
  have h6 : 0 ≤ ch * (D.A₁ / D.A₀) * s.g n ^ 2 / s.ϑ n := by positivity
  rw [hR, e1]
  calc K * (ch * (D.A₁ / D.A₀) * s.g n ^ 2 / s.ϑ n / 2) ≤ |K| * (ch * (D.A₁ / D.A₀) * s.g n ^ 2 / s.ϑ n) := mul_le_mul (le_abs_self K) (half_le_self h6) (by linarith only [h6]) (abs_nonneg K)
    _ = |K| * (ch * (D.A₁ / D.A₀) * s.g n ^ 2) / s.ϑ n := by ring
    _ ≤ s.ϑ n := (div_le_iff₀ hϑ0).2 h5

/-- **The common objects of the steps for a small coupling** (see the module documentation), for every reference length `ℓr` of the coefficients and every choice `𝓕` of the classes of families of the relic terms. Their constants
are those of `ThresholdStage.stepConsts`. The numbers `op` of the operations and the smallness `s₀`
of the boxes, which the histories read (`def:history` (iii)(c)), and the numbers `nb` of the condition on the bases of the pairs, are fixed before the step
(`def:admissible`): the frame carries the given ones. -/
theorem ThresholdStage.exists_gamma_stepWorld {G : GaugeGroup N} [CompactSpace G.carrier] [ConnectedSpace G.carrier] {L : ℕ} {κ : ℝ} {e : ℕ} {S : ActionStage G L κ e} {D : ThresholdData} {κ₀ b : ℝ} (T : ThresholdStage S D κ₀ b)
    {Z : RegionAction S} (Y : RegionStage T Z) (hp₀ : 1 / 2 < D.p₀) (hq : D.p₀ + 2 < D.q₀) (hqr : D.p₀ + D.r * Real.log 4 / Real.log L + 1 < D.q₀) (hq₁ : D.q₁ = D.q₀) :
    ∃ γ₅ : ℝ, 0 < γ₅ ∧ ∀ (γ : ℝ) (hγ : 0 < γ), γ ≤ γ₅ → ∀ (C : CubeSystem) (s : StepNumbers), s.IsAdmissible { D with γ := γ, γ_pos := hγ } C → C.L = L → C.eM = e → S.eMc ≤ C.eM₂ → (C.L + 9) * C.M₂ ≤ C.M →
      20 * C.M * C.L ^ C.k < C.size → (∀ i ≤ C.k, 516 * C.M * C.R i * C.L ^ i ≤ C.size) → s.κs ≤ 1 / 4 →
        ∀ ℓr : ℝ, (C.M : ℝ) ≤ ℓr ∧ ℓr ≤ Lattices.ellT C.L C.mT → ∀ 𝓕 : RelicClasses N C,
            ∀ (op : ℕ → ROperationParams) (s₀ : ℝ) (nb : BaseNumbers),
        ∃ (hα : ∀ i ≤ C.k, 0 < s.α₀ i ∧ 0 < s.α₁ i) (Φ : StepFrame C G), Φ.IsFor s κ κ₀ T.E₀c T.cθ
            T.ch ∧ Φ.HasOperationRadii T.f T.cρ (T.cr / (32 * T.Kτ)) T.CJ T.Cα (32 * T.Kτ) ∧ Φ.c.HasMinimiser S.K S.eMc ∧ Φ.ℓr = ℓr ∧ Φ.Sp.relicFamilies = 𝓕 ∧
          Φ.c.op = op ∧ Φ.c.boxSmallness = s₀ ∧ Φ.nb = nb ∧ (∀ q, Φ.Sp.relicNumber q = relicCount C s.ĝ q.1) ∧
          ∀ n (hk : n < C.k), Φ.SeqAgree (.torus C.toScales C.eM C.eM_le_mT Φ.R₁ (n + 1) hk) ∧
            ∃ 𝒲 : StepWorld (Φ.withSeq (.torus C.toScales C.eM C.eM_le_mT Φ.R₁ (n + 1) hk)), 𝒲.consts = T.stepConsts C s ((T.collection C s hα).depth C) S.A.Br ∧ StepRegionNums 𝒲 hk b := by
  have hp : 0 < D.p₀ := by linarith only [hp₀]
  have hq0 : 0 ≤ D.q₀ := by linarith only [hp, hq]
  have hq0' : 0 < D.q₀ := by linarith only [hp, hq]
  have hpq : D.p₀ < D.q₀ := by linarith only [hq]
  have hA₀ := D.A₀_pos
  have hA₁ := D.A₁_pos
  have hL49 : 49 ≤ L := by rw [S.L_eq]; exact S.L49
  have hLp : (0 : ℝ) < L := by exact_mod_cast S.L_pos
  have hE₀c := T.E₀c_pos
  have hcθ := T.cθ_pos
  have hch := T.ch_pos
  have hKα := T.Kα_pos
  have hKτ : 0 < T.Kτ := T.Kτ_eq ▸ zero_lt_one.trans_le S.roots.2.1
  have hκ₀ := T.κ₀_gt
  have hf := T.f_pos
  have hcρ := T.cρ_pos
  have hδ := S.F.δ_pos
  have hct := Y.ct_pos
  have hcζ : 0 < stepZeta_bounds.choose := stepZeta_bounds.choose_spec.1
  have hCJ : 0 < T.CJ := zero_lt_one.trans_le T.one_le_CJ
  have hK₂ : 0 < T.K₂ := by
    have h1 : 0 < Real.pi / 2 * S.O.C₁₂ * (D.A₀ / D.A₁) := mul_pos (mul_pos (half_pos Real.pi_pos) S.C₁₂_pos) (div_pos hA₀ hA₁)
    have h2 := T.K₂_ge
    linarith only [h1, h2]
  have hKf : 0 < 8 / 3 + 2 * T.K₂ := by linarith only [hK₂]
  have hKτ₁ : 1 ≤ T.Kτ := T.Kτ_eq ▸ S.roots.2.1
  have hKreg : 1 ≤ 32 * T.Kτ := by linarith only [hKτ₁]
  have hKε : 0 < T.Kε := pos_of_mul_pos_right ((by positivity : 0 < 16 * (T.Kτ * T.Kα) * T.f * (32 * T.Kτ)).trans_le T.Kε_ge) T.cr_pos.le
  have hB₃ : 0 < S.K.B₃ := zero_lt_one.trans_le S.B₃_eq
  have hthr : 0 < Z.thr := (Z.walk (F := S.F) (C₁₉ := S.C₁₉) S.c₁₂_pos Z.a₃_pos Z.a₅_pos S.γF_pos.le (RegionAction.one_lt_κp S) one_pos).choose_spec.1
  have hcA := S.cA_pos
  have hc11 : 0 < c11n S.𝔫.cA (2 * S.E₀) κ L ((L : ℝ) ^ e) S.𝔫.C₁₀ S.𝔫.q := lt_max_of_lt_right (lt_max_of_lt_left (by positivity))
  have hc7 := PolymerGrid.c7_pos
  have hY := Y.a_pos
  have hk₁ := Y.k₁_pos
  have hτ := T.τ_pos
  have hN : 1 ≤ N := NeZero.one_le
  have hmB : 1 ≤ e := by have := S.eMc_le; omega
  obtain ⟨-, -, hc₅, hcdl, hCrm, -⟩ := S.newR
  obtain ⟨hcb, hCb, hδb, -⟩ := S.isBoundaryField
  -- the statements for small `γ`
  obtain ⟨γ₁, g₁, -, H₁⟩ := forSmall_basic D hp hq0 hq₁ (τ := min T.τ (min (1 / T.E₀c) (Z.thr / (8 / 3 + 2 * T.K₂)))) (by positivity) T.Rm
  obtain ⟨γ₂, g₂, -, H₂⟩ := forSmall_field D hp hq0 hq₁ (mul_nonneg hCb.le hcb.le) hδb hch
  obtain ⟨γ₃, g₃, -, H₃⟩ := exists_gamma_thresholds D hp₀ (K := 5 / 3) (by norm_num) hc11 (b := PolymerGrid.c7 * Real.exp (-3 * (5 / 4 * κ)) / 5) (by positivity)
  obtain ⟨γ₄, g₄, -, H₄⟩ := forSmall_sharp D hp₀ hpq hq₁ (E₀ := 2 * S.E₀) (κ := κ) hcA S.C₁₀_pos hLp (pow_pos hLp e) S.𝔫.q
  obtain ⟨γ₅, g₅, -, H₅⟩ := T.created.exists_gamma_hasNums (N := N) D hp.le hq hq₁
  obtain ⟨γ₆, g₆, -, H₆⟩ := exists_gamma_radii (D := D) hq0 hq₁ hN S.L_pos hmB S.mB_le (R₁ := 21 * S.R₀.L) (by have h := S.box_lt.le; rwa [← S.L_eq] at h ⊢) (θ := 1 / 2) (β := 1 / 8) (CJ := T.CJ) (Cα := T.Cα) (ϖ := T.cr / (32 * T.Kτ)) (Kreg := 32 * T.Kτ) (f := T.f) (c := T.cρ)
    (fR := T.fR) le_rfl (by norm_num) (by norm_num) (by norm_num) T.one_le_CJ T.one_le_Cα hcρ.le (div_pos T.cr_pos (zero_lt_one.trans_le hKreg)).le hKreg T.radii_step T.Cα_le T.one_le_f T.fR_pos T.f_fR T.f_Crm hc₅ hcdl hCrm
  obtain ⟨γ₇, g₇, H₇⟩ := cascade_factor L (by omega) D.r D.p₀ D.q₁ hp.le
  obtain ⟨γ₈, g₈, -, H₈⟩ := exists_gamma_radii_le D hq0 hq₁ hpq.le
  obtain ⟨γ₉, g₉, -, H₉⟩ := exists_gamma_eps_le D hp hq₁ hpq (η := 1 / T.Kε) (by positivity)
  obtain ⟨γa, ga, -, Ha⟩ := exists_gamma_eps_le D hp hq₁ hpq (η := Y.k₁ / (4 * (L : ℝ) ^ 2 * S.K.B₃)) (by positivity)
  obtain ⟨γb, gb, -, Hb⟩ := exists_gamma_turn D hp hq0 hcθ hch (cR := 1) (C₁ := 0) (C₂ := 0) (C₃ := 0) one_pos le_rfl le_rfl le_rfl one_pos
  obtain ⟨γc, gc, -, Hc⟩ := forSmall_collectedConst D hq0 (hq₁ ▸ hq0) (κ := κ) (κ₀ := κ₀) (E₀c := T.E₀c) hf hcρ (by linarith only [hκ₀])
  obtain ⟨γd, gd, -, Hd⟩ := forSmall_weight D hp hq₁ exists_stepTermIntegrand_eq_weight_smul.choose hch
  obtain ⟨γe, ge, -, He⟩ := exists_gamma_stepRadii D hp hq₁ hpq.le T.one_le_f T.one_le_CJ (mul_pos hKτ hKα).le hk₁ ((le_max_right 1 _).trans Y.k₁_ge) Y.k₃_ge (Cs := 0) le_rfl hY hcθ hch one_pos
  obtain ⟨γf, gf, -, Hf⟩ := exists_gamma_moves (G := G) D hp hq0 hq₁ L (by omega) hcθ hch (cR := S.F.δ / 8) (by positivity) Z.moves.c_pos Z.moves.C_pos.le (ct := 2 * Y.ct) (by positivity) (cρ := T.cρ / T.f) (by positivity) T.cmv_pos
  obtain ⟨γg, gg, -, Hg⟩ := exists_gamma_stepOld D hp₀ hq hq₁ L e (KD := T.KD) (βw := 0) (rs := 1) (κp := S.κp) hδ (by linarith only [hκ₀] : 5 < κ₀) hf hcρ hcζ.le le_rfl T.B₀_pos.le S.C₁₉_pos.le Z.Cb_pos.le hKf S.c₁₂_pos one_pos hct one_pos
  obtain ⟨γh, gh, Hh⟩ := Y.parts
  obtain ⟨γi, gi, Hi⟩ := Y.stepParts
  obtain ⟨Cu, cu, γj, gj, Hj⟩ := Y.uncut
  have gk := Real.exp_pos (-(1 / 2))
  refine ⟨min γ₁ (min γ₂ (min γ₃ (min γ₄ (min γ₅ (min γ₆ (min γ₇ (min γ₈ (min γ₉ (min γa (min γb
      (min γc (min γd (min γe (min γf (min γg (min γh (min γi (min γj (Real.exp
      (-(1 / 2))))))))))))))))))))), by positivity, fun γ hγ h C s hs hL he hM₂ hMM hsize hsizeR hκs
                                          ℓr hℓ 𝓕 op s₀ nb => ?_⟩
  simp only [le_min_iff] at h
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, ha, hb, hc, hd, he', hf', hg', hh, hi, hj, hk'⟩ := h
  subst hL he
  obtain ⟨b₁, b₂, b₃, b₄, b₅⟩ := H₁ γ hγ h₁ hs
  have hα : ∀ i ≤ C.k, 0 < s.α₀ i ∧ 0 < s.α₁ i := fun i hi => (b₁ i hi).2.2.2.2
  have hγ1 : ∀ j ≤ C.k, s.ĝ j ≤ 1 := fun j hj => (hs.ĝ_le j hj).trans (hk'.trans (Real.exp_le_one_iff.2 (by norm_num)))
  have hF : T.Facts s :=
    { pos := b₁
      le := fun j hj => ⟨(b₂ j hj).1.trans (min_le_left _ _), (b₂ j hj).2.1.trans (min_le_left _ _), (b₂ j hj).2.2.1.trans (min_le_left _ _), (b₂ j hj).2.2.2.1.trans (min_le_left _ _), (b₂ j hj).2.2.2.2.trans (min_le_left _ _)⟩
      mono := b₃, double := b₄, R_ge := b₅, field := H₂ γ hγ h₂ hs
      thr := fun n hn => ⟨by have k := (H₃ γ hγ h₃ hs hn.le).1; linarith only [k], (H₃ γ hγ h₃ hs hn.le).2⟩
      thr_sharp := H₄ γ hγ h₄ hs, created := H₅ γ hγ h₅ hs S.hG
      sets := fun n hn S' h1 h2 => (H₆ γ hγ h₆ hs).2 hn h1 h2 (mul_pos T.cr_pos (div_pos (b₁ _ (min_le_right _ _)).2.2.2.2.1 hf)) (by
        have k := T.regJ_le_ρ₁ (H₆ γ hγ h₆ hs).1 (n + 1)
        rwa [show (T.rad s).ρ₁ (n + 1) = s.α₁ (n + 1) / T.f from congrArg (fun i => s.α₁ i / T.f) (min_eq_left (Nat.succ_le_of_lt hn))] at k)
      γ_half := fun j hj => by
        have k1 := Real.log_le_log (b₁ j hj).1 ((hs.ĝ_le j hj).trans hk')
        rw [Real.log_exp] at k1
        rw [logInv_eq]; linarith only [k1]
      depth := fun j n hj hn R r0 r1 r2 hd => CollectionRadii.sub_le_of_lt_depth hs hk' hq0 (hq₁ ▸ hq0) hf hcρ hj hn r0 r1 r2 hd
      mono_α := fun i j hij hj => ⟨(H₈ γ hγ h₈ hs hij hj).2.1, (H₈ γ hγ h₈ hs hij hj).2.2.2.1⟩
      valid := (H₆ γ hγ h₆ hs).1
      ε_le := fun j hj => by
        have k := (H₉ γ hγ h₉ hs (le_refl j) hj).2
        rwa [one_div, ← div_eq_inv_mul, le_div_iff₀' hKε] at k
      turn := fun i => by have k := (Hb γ hγ hb hs (by omega)).1 i; exact ⟨⟨k.1, k.2.1⟩, k.2.2⟩
      Ec_le := fun j hj => by
        have k1 := (b₂ j hj).1.trans ((min_le_right _ _).trans (min_le_left _ _))
        have k2 : s.ĝ j ^ (κ₀ - 4) ≤ s.ĝ j := by
          have k3 := Real.rpow_le_rpow_of_exponent_ge (b₁ j hj).1 (hγ1 j hj) (by linarith only [hκ₀] : (1 : ℝ) ≤ κ₀ - 4)
          rwa [Real.rpow_one] at k3
        exact (mul_le_mul_of_nonneg_left (k2.trans k1) hE₀c.le).trans (le_of_eq (mul_one_div_cancel hE₀c.ne'))
      Ec_mono := fun i j hij hj => hs.ĝ_le_of_le hij hj
      ϱ_le := fun j hj => Real.rpow_le_one (b₁ j hj).1.le (hγ1 j hj) (by linarith only [hκ₀])
      collected := Hc γ hγ hc hs, weight := Hd γ hγ hd hs }
  refine ⟨hα, T.frame s hα 𝓕 ℓr op s₀ nb, T.frame_isFor s hα 𝓕 ℓr, T.frame_hasOperationRadii hF hα 𝓕 ℓr hsize, ⟨rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, fun _ => rfl,
    T.exists_stepWorld_of_facts Y s hα 𝓕 op s₀ nb hℓ hs hF ?_ hκs hM₂ hMM hsize hsizeR⟩
  exact
    { parts := fun n hn => Hh γ hγ hh hs rfl hn rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      stepParts := Hi γ hγ hi, uncut := ⟨Cu, cu, Hj γ hγ hj⟩
      radii := fun n hn A hA => by
        obtain ⟨⟨k1, k2, k3⟩, k4, k5, k6, -⟩ := He γ hγ he' hs (by omega) hn hA rfl rfl rfl rfl rfl
        refine ⟨⟨k1, k2, k3⟩, k4, fun l hl => ⟨?_, (k5 l hl).2.2.2⟩, k6⟩
        have m1 := (H₈ γ hγ h₈ hs hl (Nat.succ_le_of_lt hn)).2.1
        have m2 := (b₁ (n + 1) (Nat.succ_le_of_lt hn)).2.2.2.2.2
        have m3 := (b₁ l (hl.trans (Nat.succ_le_of_lt hn))).2.2.2.2.1
        have m4 : s.α₀ l / T.f ≤ A := (div_le_self m3.le T.one_le_f).trans (by linarith only [hA, m1, m2])
        exact mul_le_mul (T.cr_k₁.trans Y.k₁_ge) m4 (div_pos m3 hf).le hk₁.le
      move := fun _ _ n hn S' h1 => Hf γ hγ hf' hs rfl hn (fun _ _ _ => rfl) (fun _ =>
          rfl) (fun m _ hm => by
          show T.cρ * (s.α₀ (min m C.k) / T.f) = T.cρ / T.f * s.α₀ m
          rw [min_eq_left (hm.trans hn.le)]; ring) (fun m _ hm => by rw [min_eq_left (hm.trans hn.le)]) (Real.exp_pos _) (nearFactor_le_exp h1 hδ n)
      thr_field := fun n hn => (le_div_iff₀' hKf).1 ((b₂ n hn.le).2.2.1.trans ((min_le_right _ _).trans (min_le_right _ _)))
      old := fun n hn S' h1 h2 h27 hmw hC => by
        obtain ⟨-, -, η, -, k1, k2, k3, -⟩ := (Hg γ hγ hg' hs rfl rfl).2 (Nat.succ_le_of_lt hn) h1
            (F := S.F) rfl hmw hC (pow_layerOmega_le S.F 12 h1 h2 h27 S.omega) (R :=
            (T.consts s hα op s₀).collection) le_rfl
          (fun j hj => congrArg (fun i => s.α₀ i / T.f) (min_eq_left (hj.trans hn.le))) (fun j hj => congrArg (fun i => s.α₁ i / T.f) (min_eq_left (hj.trans hn.le))) (fun _ _ => rfl)
          (ϱ := fun j => s.ĝ j ^ κ₀) (fun j hj => ⟨Real.rpow_nonneg (b₁ j (hj.trans hn.le)).1.le _, le_rfl⟩) ∅ (Bb := Z.Cb * ((8 / 3 + 2 * T.K₂) * s.ϑ n)) le_rfl (ts := Y.ct * s.α₀ n) le_rfl
        exact ⟨k2.trans (by linarith only [k1]), k3⟩
      near := (Hg γ hγ hg' hs rfl rfl).1
      zero := fun h0 => by
        obtain ⟨k1, k2⟩ := Ha γ hγ ha hs (Nat.zero_le 1) h0
        have k3 := (hα 1 h0).2
        have k4 := hs.κs_pos
        have k5 : 0 < 4 * (C.L : ℝ) ^ 2 * S.K.B₃ := by positivity
        rw [div_mul_eq_mul_div, le_div_iff₀' k5] at k2
        calc S.K.B₃ * (2 * (C.L : ℝ) ^ 2 * (1 + s.κs) * s.ε 0) ≤ S.K.B₃ * (2 * (C.L : ℝ) ^ 2 * 2 * s.ε 0) := by gcongr; linarith only [hκs]
          _ = 4 * (C.L : ℝ) ^ 2 * S.K.B₃ * s.ε 0 := by ring
          _ ≤ Y.k₁ * s.α₀ 1 := k2
          _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right k3.le) hk₁.le }

end CoreLean.WilsonLoop

end
