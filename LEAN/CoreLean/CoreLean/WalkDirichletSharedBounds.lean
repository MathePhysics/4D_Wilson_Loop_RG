module

public import CoreLean.WalkDirichletCommonSeries
public import CoreLean.WalkScalarDirichletHolderBounds
public import CoreLean.WalkScalarDirichletMixedPointwiseBounds
public import CoreLean.WalkScalarDirichletPlainPointwise
public import CoreLean.WalkScalarDirichletL2Bounds
public import CoreLean.WalkScalarPlainCoefficients
public import CoreLean.WalkScalarDirichletExpansion
public import CoreLean.WalkGlobalHolderTransfer
public import CoreLean.WalkScalarDirichletGlobalHolder
public import CoreLean.WalkVectorDirichletGlobalHolder
public import CoreLean.WalkVectorDirichletHolderCommon
public import CoreLean.WalkVectorDirichletPlainPointwise
public import CoreLean.WalkVectorDirichletPlainL2
public import CoreLean.PropagatorsCorWideAverages

@[expose] public section

/-! The joint thresholds and Hölder constants for the concrete Dirichlet walks. -/

namespace CoreLean.WalkLocal

open Lattices WalkBridge PartitionUnity SmallFieldBlocks SmallFieldDecay SFBounds
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- A lower threshold on the product of local size and separation
supplies the geometric premises of the walk estimates at the chosen
local size exponent. The torus inequality supplies the fine grid sizes. -/
theorem retained_walk_product_geometry (S : SeqDom) (m₀ e₀ e : ℕ)
    (he : max e₀ (m₀ + 4) ≤ e) (heM : e + 1 ≤ S.mM)
    (hR : 21 * S.L ≤ S.R) (hTor : 10 * S.L ^ S.mM < S.L ^ S.mT) :
    e₀ ≤ e ∧ m₀ + 1 ≤ e ∧ 2 ≤ e ∧ 3 ≤ S.mM ∧
    12 ≤ S.L ^ S.mM ∧ 12 * S.L ≤ S.R ∧ 21 * S.L ≤ S.L ^ (e - m₀) ∧
    (∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l) ∧
    21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
  have h4 := (le_max_right e₀ (m₀ + 4)).trans he
  have hm3 : 3 ≤ S.mM := by omega
  have hL := S.three_le_L
  have h21 : 21 ≤ S.L ^ 3 :=
    (by norm_num : 21 ≤ (3 : ℕ) ^ 3).trans (Nat.pow_le_pow_left hL _)
  have hNear : 21 * S.L ≤ S.L ^ (e - m₀) := by
    calc
      _ ≤ S.L ^ 3 * S.L := Nat.mul_le_mul_right _ h21
      _ = S.L ^ 4 := (pow_succ S.L 3).symm
      _ ≤ _ := Nat.pow_le_pow_right S.Lpos (by omega)
  have hSize : 12 ≤ S.L ^ S.mM := (by norm_num : 12 ≤ 21).trans
    (h21.trans (Nat.pow_le_pow_right S.Lpos hm3))
  have hLM : S.L ≤ S.L ^ S.mM := by
    simpa only [pow_one] using Nat.pow_le_pow_right S.Lpos (by omega : 1 ≤ S.mM)
  have hLT : S.L + 1 ≤ S.L ^ S.mT := by omega
  refine ⟨(le_max_left _ _).trans he, by omega, by omega, hm3, hSize, by omega, hNear, ?_, ?_⟩
  · intro l
    rw [MultiscaleAverages.nn, ← SequenceAverages.L_eq S]
    have hp : S.L ^ S.mT ≤ S.L ^ (S.mT + (S.k - l)) :=
      Nat.pow_le_pow_right S.Lpos (by omega)
    have h := SequenceAverages.L_eq S
    omega
  · rw [Nat.cast_mul, Nat.cast_pow]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hR) (by positivity)
/-- The concrete Dirichlet series and the scalar and vector Hölder
estimates have common boundary and size thresholds on one configuration.
The vector constants have the prescribed lower bounds in terms of the
scalar constants. The same threshold gives the group membership and
transport bounds needed to express the kernels in the physical pairing. -/
theorem retained_walk_series_and_holder_bounds (R : SeqDom) (G : GaugeGroup N)
    (hGc : IsClosed G.mats) (hG : G.LieInput) (hconn : IsConnected (G.carrier : Set Matˣ))
    {Cn a_sf δ_base B_base : ℝ} (hCn : 0 < Cn) (ha_sf : 0 < a_sf) (hδ_base : 0 < δ_base) :
    ∃ m₀ e₀ m_w : ℕ, 2 ≤ m₀ ∧ 3 ≤ m_w ∧ ∃ a_w δ_sf B_sf C_w B_G₀ : ℝ,
      0 < a_w ∧ a_w ≤ a_sf ∧ 0 < δ_sf ∧ δ_sf ≤ δ_base ∧ B_base ≤ B_sf ∧ 0 < B_sf ∧ 0 < C_w ∧
      2304 * Cn * B_sf ≤ B_G₀ ∧
      ∀ β₀ : ℝ, 0 ≤ β₀ → β₀ < 1 → ∃ Bsf₀ Bsf_β B_G : ℝ, 0 ≤ Bsf₀ ∧ 0 ≤ Bsf_β ∧
      let B_e := B_sf + Bsf_β
      2304 * Cn * B_e ≤ B_G ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ B'sf₀ B'sf_β B'_G₀ B'_G : ℝ,
      let B'_e₀ := B_sf + Bsf₀ + B'sf₀ + B'sf₀
      let B'_e := B_e + B'sf₀ + B'sf_β
      let C'_e := Cn * (B'_e + B_e * B'_e₀ / B_sf)
      0 ≤ B'sf₀ ∧ 0 ≤ B'sf_β ∧ 0 ≤ B'_G₀ ∧ 2304 * C'_e ≤ B'_G ∧
      ∀ S : SeqDom, S.L = R.L → ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
        {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM),
        10 * S.L ^ S.mM < S.L ^ S.mT → 2 ≤ e → m₀ ≤ m' → e₀ ≤ e → m_w ≤ S.mM →
        21 * R.L ≤ S.L ^ (e - m') →
        (∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l) →
        21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
        ∀ {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD),
          WideDom S (S.ef ⁻¹' ΩD) →
        ∀ (U₀ : Config N (SequenceAverages.N0 S)) (α₀ : ℝ), 0 ≤ α₀ →
          LatticeKappa.IsGField G U₀ →
          S.toDomSeq.RegWide G S.mM U₀ α₀ (dirichletRegularSites S ΩD) →
        ∀ (A : Form1 N (SequenceAverages.N0 S)),
          (∀ μ x, x ∈ nearD S (S.ef ⁻¹' ΩD) → A μ x ∈ G.lieC) →
        ∀ α₁ : ℝ, 0 ≤ α₁ → RegCovFieldOn S (nearD S (S.ef ⁻¹' ΩD)) U₀ A α₁ →
        ∀ U : Config N (SequenceAverages.N0 S),
          (∀ μ x, x ∈ nearD S (S.ef ⁻¹' ΩD) → U μ x = expU (Complex.I • A μ x) * U₀ μ x) →
          (S.L : ℝ) ^ S.mM * α₀ + α₁ ≤ a_w →
          let V : Config N (SequenceAverages.N0 S) :=
            fun μ x => expU (Complex.I • truncD S (S.ef ⁻¹' ΩD) A μ x) * U₀ μ x
          RetainedWalkSeriesClaims R.L S hG hM hR hme heM hD V δ_sf B_sf C_w ∧
          ScalarWalkExpansionClaims hM hR hme heM hD V ∧
          ScalarWalkPlainPointwiseClaims hM hR hme heM hD V C_w B_sf (24 * Cn * B_sf) (δ_sf / 2) ∧
          ScalarWalkL2Claims hM hR hme heM hD V C_w (24 * Cn * B_sf) δ_sf ∧
          ScalarWalkFullHolderClaims hM hR hme heM hD U₀ V β₀ ε C_w (24 * Cn * B_e) (24 * C'_e) (δ_sf / 2) ∧
          ScalarWalkMixedPointwiseClaims hM hR hme heM hD U₀ V ε C_w (24 * Cn * B'_e₀) (δ_sf / 2) 1 ∧
          VectorWalkPointwiseClaims S hG ΩD U₀ V ε B_G₀ B'_G₀ (δ_sf / 2 ^ (15 : ℕ)) ∧
          VectorWalkL2Claims S hG ΩD V B_G₀ (δ_sf / 2 ^ (15 : ℕ)) ∧
          VectorWalkFullHolderClaims S hG ΩD U₀ V β₀ ε B_G B'_G (δ_sf / 2 ^ (15 : ℕ)) ∧
          RetainedWalkHolderTransferClaims S U₀ V ∧
          (∀ μ x, V μ x ∈ G.complexified) ∧
          ∀ y ∈ detB S.toDomSeq, ∀ x, Wf S V y x ∈ G.complexified ∧
            ∀ Z : Mat, ‖Ad (Wf S V y x) Z‖ ≤ 2 * ‖Z‖ ∧
              ‖Ad (Wf S V y x)⁻¹ Z‖ ≤ 2 * ‖Z‖ := by
  have hL := R.three_le_L
  obtain ⟨mV, eV, mwV, hmV, hmwV, aV, σ, haV, hσ, hVector⟩ :=
    retained_vector_walk_holder_common G hGc hG hconn R.L hL
  obtain ⟨mVP, eVP, mwVP, _, _, aVP, σP, CP, haVP, hσP, hCP, hVectorPoint⟩ :=
    retained_vector_walk_pointwise_bounds G hGc hG hconn R.L hL
  obtain ⟨mVL, eVL, mwVL, _, _, aVL, σL, CL, haVL, hσL, hCL, hVectorL2⟩ :=
    retained_vector_walk_plain_l2_bounds G hGc hG hconn R.L hL
  let σ₀ := min σ (min σP σL)
  have hσ₀ : 0 < σ₀ := lt_min hσ (lt_min hσP hσL)
  let δmax := min δ_base (2 ^ (15 : ℕ) * σ₀)
  have hδmax : 0 < δmax := lt_min hδ_base (by positivity)
  obtain ⟨mC, eC, mwC, hmC, hmwC, aC, δ, BsfBase, Cw, C₁, C₂, haC, haCsf, hδ, hδmax', hBbase, hBsfBase, hCw,
    hC₁, hLip, hC₂, hSecond, hSteps, hSeries⟩ :=
    retained_walk_common_series G hGc hG hconn R.L hL (B_base := B_base) ha_sf hδmax
  obtain ⟨Bplain, hBplain, hPlain⟩ := exists_scalar_walk_plain_coefficients R N C₁ C₂ hC₁ hC₂
  let BP := (R.L : ℝ) ^ 2 * Bplain
  let Bsf := max BsfBase (max BP (BP / (24 * Cn)))
  have hBP : Bplain ≤ BP := by
    have hl : (1 : ℝ) ≤ R.L := by exact_mod_cast R.Lpos
    exact le_mul_of_one_le_left hBplain (one_le_pow₀ hl)
  have hBsfLe : BsfBase ≤ Bsf := le_max_left _ _
  have hBsf : 0 < Bsf := hBsfBase.trans_le hBsfLe
  have hBpSf : Bplain ≤ Bsf := hBP.trans ((le_max_left _ _).trans (le_max_right _ _))
  have hBPSf' : BP ≤ 24 * Cn * Bsf := by
    have h := (div_le_iff₀ (show 0 < 24 * Cn by positivity)).1
      (show BP / (24 * Cn) ≤ Bsf from (le_max_right _ _).trans (le_max_right _ _))
    exact h.trans_eq (mul_comm _ _)
  have hBpSf' : Bplain ≤ 24 * Cn * Bsf := hBP.trans hBPSf'
  obtain ⟨mF, mwF, hmF, hmwF, aF, haF, haFsmall, hFrames⟩ :=
    retained_scalar_walk_data_of_boundary G hGc hG hconn R.L hL
  obtain ⟨aW, haW, hAverages⟩ := Wf_analyticAt_and_good_of_wide_regular G hGc hconn R.L hL
  let m₀ := max mC (max mF (max mV (max mVP mVL)))
  let e₀ := max eC (max eV (max eVP eVL))
  let mw := max mwC (max mwF (max mwV (max mwVP mwVL)))
  let aw := min aC (min aF (min aV (min aVP (min aVL aW))))
  have haw : 0 < aw := lt_min haC (lt_min haF (lt_min haV (lt_min haVP (lt_min haVL haW))))
  have haw_sf : aw ≤ a_sf := (min_le_left _ _).trans haCsf
  have hδbase' : δ ≤ δ_base := hδmax'.trans (min_le_left _ _)
  have hδσ : δ / 2 ^ (15 : ℕ) ≤ σ₀ :=
    (div_le_iff₀ (by norm_num)).2 (by simpa only [mul_comm] using hδmax'.trans (min_le_right _ _))
  let BG₀ := max (2304 * Cn * Bsf) (max CP CL)
  refine ⟨m₀, e₀, mw, hmC.trans (le_max_left _ _), hmwC.trans (le_max_left _ _),
    aw, δ, Bsf, Cw, BG₀, haw, haw_sf, hδ, hδbase', hBbase.trans hBsfLe, hBsf, hCw, le_max_left _ _, ?_⟩
  intro β₀ hβ₀ hβ₁
  obtain ⟨B₁, _, hB₁, _, hFirst⟩ := scalar_dirichlet_walk_holder_bounds (N := N) R C₁ C₂ Cw
    hC₁ hLip hC₂ hSecond hCw β₀ 1 hβ₀ hβ₁ one_pos
  obtain ⟨B₁₀, _, hB₁₀, _, _⟩ := scalar_dirichlet_walk_holder_bounds (N := N) R C₁ C₂ Cw
    hC₁ hLip hC₂ hSecond hCw 0 1 le_rfl zero_lt_one one_pos
  let Bsf₀ := 4 * B₁₀ / (24 * Cn)
  let Bsfβ := 4 * B₁ / (24 * Cn)
  let Be := Bsf + Bsfβ
  have hBsf₀ : 0 ≤ Bsf₀ := div_nonneg (mul_nonneg (by norm_num) hB₁₀) (by positivity)
  have hBsfβ : 0 ≤ Bsfβ := div_nonneg (mul_nonneg (by norm_num) hB₁) (by positivity)
  have hBe : 0 ≤ Be := add_nonneg hBsf.le hBsfβ
  have hProd : 0 < 24 * Cn := by positivity
  have hBe' : B₁ ≤ 24 * Cn * Be / 4 := by
    apply (le_div_iff₀ (by norm_num)).2
    have h := (div_le_iff₀ hProd).1 (show Bsfβ ≤ Be from le_add_of_nonneg_left hBsf.le)
    exact (le_of_eq (mul_comm B₁ 4)).trans (h.trans_eq (mul_comm _ _))
  obtain ⟨BG₁, _, hBG₁, _, hBG, _, hVectorOne⟩ :=
    hVector β₀ 1 (2304 * Cn * Be) 0 hβ₀ hβ₁ one_pos le_rfl
  let BG := 3 * BG₁
  have hBGdiv : BG / 3 = BG₁ := by dsimp only [BG]; ring
  refine ⟨Bsf₀, Bsfβ, BG, hBsf₀, hBsfβ, ?_⟩
  intro _
  refine ⟨hBG.trans (le_mul_of_one_le_left hBG₁ (by norm_num)), ?_⟩
  intro ε hε hε₁
  obtain ⟨_, B₂, _, hB₂, hMixed⟩ := scalar_dirichlet_walk_holder_bounds (N := N) R C₁ C₂ Cw
    hC₁ hLip hC₂ hSecond hCw β₀ ε hβ₀ hβ₁ hε
  obtain ⟨_, B₂₀, _, hB₂₀, _⟩ := scalar_dirichlet_walk_holder_bounds (N := N) R C₁ C₂ Cw
    hC₁ hLip hC₂ hSecond hCw 0 ε le_rfl zero_lt_one hε
  obtain ⟨Kpoint, hKpoint, hPoint⟩ := exists_scalar_dirichlet_mixed_pointwise_bound (N := N) R C₁ C₂ Cw
    hC₁ hLip hC₂ hSecond hCw ε hε
  let B'sf₀ := max (16 * B₂₀ / (24 * Cn)) (4 * Kpoint / (24 * Cn))
  let B'sfβ := 16 * B₂ / (24 * Cn)
  let Be'₀ := Bsf + Bsf₀ + B'sf₀ + B'sf₀
  let Be' := Be + B'sf₀ + B'sfβ
  let Ce' := Cn * (Be' + Be * Be'₀ / Bsf)
  have hB'sf₀ : 0 ≤ B'sf₀ := (div_nonneg (mul_nonneg (by norm_num) hB₂₀) (by positivity)).trans (le_max_left _ _)
  have hB'sfβ : 0 ≤ B'sfβ := div_nonneg (mul_nonneg (by norm_num) hB₂) (by positivity)
  have hBe'₀ : 0 ≤ Be'₀ := by dsimp only [Be'₀]; positivity
  have hKpoint' : Kpoint ≤ 24 * Cn * Be'₀ / 4 := by
    apply (le_div_iff₀ (by norm_num)).2
    have hB'sf : B'sf₀ ≤ Be'₀ := le_add_of_nonneg_left (by positivity)
    have h := (div_le_iff₀ hProd).1 ((le_max_right (16 * B₂₀ / (24 * Cn)) (4 * Kpoint / (24 * Cn))).trans hB'sf)
    exact (le_of_eq (mul_comm Kpoint 4)).trans (h.trans_eq (mul_comm _ _))
  have hCe : B₂ ≤ 24 * Ce' / 16 := by
    apply (le_div_iff₀ (by norm_num)).2
    have h₁ : 16 * B₂ ≤ Be' * (24 * Cn) := (div_le_iff₀ hProd).1
      (show B'sfβ ≤ Be' from le_add_of_nonneg_left (by positivity))
    have h₂ : Be' ≤ Be' + Be * Be'₀ / Bsf := le_add_of_nonneg_right (by positivity)
    calc
      B₂ * 16 = 16 * B₂ := mul_comm _ _
      _ ≤ Be' * (24 * Cn) := h₁
      _ ≤ (Be' + Be * Be'₀ / Bsf) * (24 * Cn) := mul_le_mul_of_nonneg_right h₂ hProd.le
      _ = 24 * Ce' := by dsimp only [Ce']; ring
  obtain ⟨_, BG'₁, _, hBG'₁, _, hBG', hVector'⟩ :=
    hVector β₀ ε 0 (2304 * Ce') hβ₀ hβ₁ hε hε₁
  let BG' := 3 * BG'₁
  have hBG'div : BG' / 3 = BG'₁ := by dsimp only [BG']; ring
  obtain ⟨BG'₀, hBG'₀, hVecP⟩ := hVectorPoint ε hε hε₁
  refine ⟨B'sf₀, B'sfβ, BG'₀, BG', ?_⟩
  intro _ _ _
  refine ⟨hB'sf₀, hB'sfβ, hBG'₀, hBG'.trans (le_mul_of_one_le_left hBG'₁ (by norm_num)), ?_⟩
  intro S hSL hM hR e m' hme heM hTor he hm he₀ hmw hRe hn hRM ΩD hD hWide
    U₀ α₀ hα₀ hU₀ hReg A hAc α₁ hα₁ hA U hU hSmall V
  simp only [m₀, max_le_iff] at hm
  simp only [e₀, max_le_iff] at he₀
  simp only [mw, max_le_iff] at hmw
  simp only [aw, le_min_iff] at hSmall
  rcases hm with ⟨hmC', hmF', hmV', hmVP', hmVL'⟩
  rcases he₀ with ⟨heC', heV', heVP', heVL'⟩
  rcases hmw with ⟨hmwC', hmwF', hmwV', hmwVP', hmwVL'⟩
  rcases hSmall with ⟨hSmC, hSmF, hSmV, hSmVP, hSmVL, hSmW⟩
  have hR₂₁ : 21 * S.L ≤ S.R := by
    have hpos : 0 < (S.L : ℝ) ^ S.mM := pow_pos (by exact_mod_cast S.Lpos) _
    rw [Nat.cast_mul, Nat.cast_pow] at hRM
    have h := (mul_le_mul_iff_of_pos_right hpos).1
      (show (21 * (S.L : ℝ)) * (S.L : ℝ) ^ S.mM ≤ (S.R : ℝ) * (S.L : ℝ) ^ S.mM from
        by simpa only [mul_assoc] using hRM)
    exact_mod_cast h
  obtain ⟨hV, hAverage⟩ :=
    hAverages S hSL hR₂₁ hn hWide U₀ α₀ hα₀ hU₀ hReg A hAc α₁ hα₁ hA hSmW
  have hW (y) (hy : y ∈ detB S.toDomSeq) := (hAverage y hy).2.2
  have hActual : RetainedWalkSeriesClaims R.L S hG hM hR hme heM hD V δ Bsf Cw :=
    RetainedWalkSeriesClaims.mono_block_coefficient R.L S hG hM hR hme heM hD V hBsfLe
      (hSeries S hSL hM hR hme heM hTor he hmC' heC' hmwC' hRe hn hRM hD hWide
        U₀ α₀ hα₀ hU₀ hReg A hAc α₁ hα₁ hA U hU hSmC)
  have hRate : δ / 2 ≤ 3 / 8 * dsf0 R := by
    have h := hActual.2.1
    have hδR : dsf0 S = dsf0 R := by simp only [dsf0, hSL]
    have hR' := dsf0_pos R
    linarith only [h, hδR, hR']
  obtain ⟨α, hData⟩ := hFrames S hSL hM hR hme heM hTor he hmF' hmwF' hRe hRM hD hWide
    U₀ α₀ hα₀ hU₀ hReg A hAc α₁ hα₁ hA U hU hSmF
  obtain ⟨hStepF, hStepM, hStepT, hStepI, hStepL⟩ := hSteps S hSL α hData.strength_le
  have hExp := scalar_dirichlet_walk_expansion hM hR hme heM hD V (hmwC.trans hmwC') hC₁ hLip hC₂ hSecond
    hCw hData hStepF (by rw [hSL]; exact hActual.1)
  have hSmallA : α₁ ≤ 1 / (32 * (S.L : ℝ)) := by
    rw [hSL]
    exact (le_add_of_nonneg_left (by positivity : 0 ≤ (S.L : ℝ) ^ S.mM * α₀)).trans (hSmF.trans haFsmall)
  have hLp : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have hL₁ : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hPath : 32 * (S.L : ℝ) * α₁ ≤ 1 :=
    (mul_comm (32 * (S.L : ℝ)) α₁).le.trans ((le_div_iff₀ (mul_pos (by norm_num) hLp)).1 hSmallA)
  have hRMS : 3 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    refine le_trans ?_ hData.region_size
    nlinarith only [hL₁, sq_nonneg ((S.L : ℝ) - 1)]
  have hHolderTransfer := retained_walk_holder_transfer S G hWide hRMS U₀ hU₀ A hα₁ hPath hA hData.fine_size
  have hs₁ := hFirst S hSL hM hR hme heM (hmwC.trans hmwC') hD hWide V α hData hStepF hStepM hStepT (δ / 2) hRate
  have hs₂ := hMixed S hSL hM hR hme heM (hmwC.trans hmwC') hD hWide V α hData hStepF hStepM hStepT (δ / 2) hRate
  have hRateS : δ / 2 ≤ 3 / 8 * dsf0 S := by
    have hδR : dsf0 S = dsf0 R := by simp only [dsf0, hSL]
    simpa only [hδR] using hRate
  have hp := hPoint S hSL hM hR hme heM (hmwC.trans hmwC') hD V α hData hStepM (δ / 2) hRateS
  obtain ⟨hValue, hD₁, hLap, hValueL2, hFirstL2, hSecondL2, hSingleL2⟩ :=
    hPlain S hSL α hData.strength_nonneg hData.strength_le
  have hPlain' := scalar_dirichlet_walk_plain_pointwise hM hR hme heM hD V (hmwC.trans hmwC')
    hC₁ hLip hC₂ hSecond hCw hData hStepF hStepT (hValue.trans hBpSf) (hD₁.trans hBpSf')
    (hLap.trans hBpSf') hRateS
  have hTimesL {K : ℝ} (hK : K ≤ Bplain) : K * S.L ≤ 24 * Cn * Bsf := by
    have hLr : (1 : ℝ) ≤ R.L := by exact_mod_cast R.Lpos
    calc
      _ ≤ Bplain * S.L := mul_le_mul_of_nonneg_right hK (Nat.cast_nonneg S.L)
      _ = Bplain * R.L := by rw [hSL]
      _ ≤ BP := by
        have hLL : (R.L : ℝ) ≤ (R.L : ℝ) ^ 2 := by nlinarith only [hLr, sq_nonneg ((R.L : ℝ) - 1)]
        exact (mul_le_mul_of_nonneg_left hLL hBplain).trans_eq (mul_comm _ _)
      _ ≤ _ := hBPSf'
  have hL2 := scalar_dirichlet_walk_plain_L2 hM hR hme heM hD V (hmwC.trans hmwC')
    hC₁ hLip hC₂ hSecond hCw (by positivity) hδ.le hActual.2.1 hData hActual.2.2.1 hStepI hStepL
    (hTimesL hValueL2) (hTimesL hFirstL2) (hTimesL hSecondL2) (hSingleL2.trans hBpSf')
  let rV := δ / 2 ^ (15 : ℕ)
  have hδV := hδσ.trans (min_le_left _ _)
  have hδP := hδσ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδL := hδσ.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hv₁ := hVectorOne S hSL hM hR hme heM hTor he hmV' heV' hmwV' hRe hn hRM hD hWide
    U₀ α₀ hα₀ hU₀ hReg A hAc α₁ hα₁ hA U hU hSmV rV hδV
  have hv₂ := hVector' S hSL hM hR hme heM hTor he hmV' heV' hmwV' hRe hn hRM hD hWide
    U₀ α₀ hα₀ hU₀ hReg A hAc α₁ hα₁ hA U hU hSmV rV hδV
  have hvp := hVecP S hSL hM hR hme heM hTor he hmVP' heVP' hmwVP' hRe hn hRM hD hWide
    U₀ α₀ hα₀ hU₀ hReg A hAc α₁ hα₁ hA U hU hSmVP rV (div_nonneg hδ.le (by norm_num)) hδP
  have hvl := hVectorL2 S hSL hM hR hme heM hTor he hmVL' heVL' hmwVL' hRe hn hRM hD hWide
    U₀ α₀ hα₀ hU₀ hReg A hAc α₁ hα₁ hA U hU hSmVL rV hδL
  refine ⟨hActual, hExp, hPlain', hL2,
    scalar_walk_full_holder_of_local hM hR hme heM hD U₀ V hβ₁ hε hCw.le (by positivity) (by positivity)
      ?_ hHolderTransfer, ?_,
    VectorWalkPointwiseClaims.mono S hG ΩD U₀ V ((le_max_left _ _).trans (le_max_right _ _)) le_rfl hvp,
    VectorWalkL2Claims.mono S hG ΩD V ((le_max_right _ _).trans (le_max_right _ _)) hvl,
    vector_walk_full_holder_of_local S hG ΩD U₀ V hβ₁ (by dsimp only [BG]; positivity)
      (by dsimp only [BG']; positivity) hData.fine_size ?_ hHolderTransfer, hHolderTransfer, hV, hW⟩
  · unfold ScalarWalkHolderClaims at hs₁ hs₂ ⊢
    intro M q l hq hLast β hβ hβ' y p ζ Z₀ Zβ hZ₀ hZβ hζ s κ t ν f A₀ B₀ hA₀ hB₀ hf hfA Dω hDω H G₀ Δ P
    have hone := hs₁ q l hq hLast β hβ hβ' y p ζ hZ₀ hZβ hζ s κ t ν f hA₀ hB₀ hf hfA Dω hDω
    have htwo := hs₂ q l hq hLast β hβ hβ' y p ζ hZ₀ hZβ hζ s κ t ν f hA₀ hB₀ hf hfA Dω hDω
    have hOne : B₁ * aB S y * P * A₀ ≤ (24 * Cn * Be / 4) * aB S y * P * A₀ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hBe' (aB_pos S y).le)
        (by dsimp only [P]; positivity)) hA₀
    refine ⟨fun hLow => (hone.1 hLow).trans hOne, fun hLow => (hone.2.1 hLow).trans hOne,
      fun hLow hMod => (htwo.2.2 hLow hMod).trans ?_⟩
    have hP : 0 ≤ P := by dsimp only [P]; positivity
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCe hP) (by positivity)
  · unfold ScalarWalkMixedPointwiseClaims at hp ⊢
    intro s κ t ν q l y p f γ A₀ B₀ hγ hγ₁ hA₀ hB₀ hf hfA hMod Dω hDω hLow H G₀ Δ
    have hf' (x : Site (SequenceAverages.N0 S)) (hx : S.L ^ S.toDomSeq.sc p.1 ≤ Blocks.dinf x p.1) :
        f x = 0 := hf x (by unfold aB; exact_mod_cast hx)
    have hMod' := (hHolderTransfer p γ (hε.le.trans hγ) hγ₁ f hf').1 A₀ B₀ hA₀ hfA hMod
    refine (hp s κ t ν q l y p f γ hγ hγ₁ hA₀ (add_nonneg hB₀ hA₀) hf hfA hMod' Dω hDω hLow).trans ?_
    have hP : 0 ≤ (Cw / (S.L : ℝ) ^ S.mM) ^ l.length * Real.exp (-(δ / 2 * Dω)) := by positivity
    have hK : 0 ≤ 24 * Cn * Be'₀ / 4 := by positivity
    have hh : B₀ + A₀ + 3 * A₀ ≤ 4 * (B₀ + A₀) := by linarith only [hB₀]
    calc
      _ = Kpoint * ((Cw / (S.L : ℝ) ^ S.mM) ^ l.length * Real.exp (-(δ / 2 * Dω))) *
          (B₀ + A₀ + 3 * A₀) := by ring
      _ ≤ (24 * Cn * Be'₀ / 4) * ((Cw / (S.L : ℝ) ^ S.mM) ^ l.length * Real.exp (-(δ / 2 * Dω))) *
          (4 * (B₀ + A₀)) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hKpoint' hP) hh (by positivity) (mul_nonneg hK hP)
      _ = _ := by
        simp only [one_mul]
        change _ = (24 * Cn * Be'₀) * (Cw / (S.L : ℝ) ^ S.mM) ^ l.length *
          Real.exp (-(δ / 2 * Dω)) * (B₀ + A₀)
        ring
  · rw [hBGdiv, hBG'div]
    unfold VectorWalkHolderClaims at hv₁ hv₂ ⊢
    intro D a P Δ F β hβ hβ' y z b d i κ ν J m hm hJ hJs ζ Z₀ Zβ hZ₀ hZβ hζ
    have hOne := hv₁ β hβ hβ' y z b d i κ ν J m hm hJ hJs ζ Z₀ Zβ hZ₀ hZβ hζ
    have hTwo := hv₂ β hβ hβ' y z b d i κ ν J m hm hJ hJs ζ Z₀ Zβ hZ₀ hZβ hζ
    exact ⟨hOne.1, hOne.2.1, hTwo.2.2⟩

end CoreLean.WalkLocal
