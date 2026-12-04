import CoreLean.PropagatorsCorTheorem
import CoreLean.SFGaugeOps
import CoreLean.SFAssemblyGauge

/-! The small-field hypotheses after removing a gauge-trivial background. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SFBounds SFBox SequenceAverages SmallFieldBlocks WalkBridge
  BlockFormDirichlet.LayerBump SequenceSymmetry SequenceOperators PairConcrete CompressedInverse
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "oneC" => RelativeAverage.oneC (N := N)

set_option maxHeartbeats 900000 in
-- Converting the two layer indices requires unfolding the fine sequence.
/-- Removing the real gauge preserves the perturbation and makes its
differences ordinary. At a layer boundary the preceding layer supplies
the derivative estimate with a factor of `L²`. -/
theorem gauge_trivial_relative_field (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (hG : G.LieInput) (hconn : IsConnected (G.carrier : Set Matˣ))
    (D : Set Fine) (u : Fine → Matˣ) (hu : ∀ x, u x ∈ G.carrier)
    (A : Forms) {α : ℝ} (hα : 0 ≤ α)
    (hAc : ∀ μ x, x ∈ nearD S D → A μ x ∈ G.lieC)
    (hA : RegCovFieldOn S (nearD S D) ((oneC).gauge u) A α) :
    let X := truncD S D (AdF1 (fun x => (u x)⁻¹) A)
    RegFieldOn S D X ((S.L : ℝ) ^ 2 * α) ∧
    (∀ μ x, X μ x ∈ G.lieC) ∧
    (cfgX (truncD S D X)).gauge u = AverageHolo.moveC ((oneC).gauge u) (truncD S D A) := by
  intro X
  let v (x : Fine) := (u x)⁻¹
  let Y := AdF1 v A
  have hv (x : Fine) : v x ∈ G.carrier := G.carrier.inv_mem (hu x)
  have hY := regCovFieldOn_gauge_of_mem hA v hv
  rw [show ((oneC).gauge u).gauge v = oneC from RelativeAverage.gauge_gauge_inv oneC u] at hY
  have hLX : 1 ≤ (S.L : ℝ) := by exact_mod_cast S.Lpos
  have hL : 0 < (S.L : ℝ) := by positivity
  have hRM : 1 ≤ (S.toDomSeq).RM := by
    rw [S.toDomSeq_RM]
    exact_mod_cast Nat.mul_pos (by have := S.one_le_R; omega) (pow_pos S.Lpos _)
  have hPrev (j : ℕ) (μ : Fin 4) (x : Fine) (hx : S.ef x ∈ S.Ω j) :
      S.ef (x + unit _ μ) ∈ S.Ω (j - 1) := by
    apply Transports.mem_prev S.toDomSeq (z := x) hx
    have hd : (Blocks.dinf (x + unit _ μ) x : ℝ) ≤ 1 := by
      exact_mod_cast dinf_add_unit' S x μ
    rw [S.toDomSeq_L]
    exact hd.trans (one_le_mul_of_one_le_of_one_le hRM (one_le_pow₀ hLX))
  have hIdem : truncD S D X = X := by
    funext μ x
    by_cases hx : x ∈ nearD S D
    · exact truncD_of_mem hx
    · rw [truncD_of_not_mem hx]
      exact (truncD_of_not_mem hx).symm
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro i x μ hx hi hi'
      have h := hY.value i μ x hx hi hi'
      change ‖truncD S D Y μ x‖ ≤ _
      rw [truncD_of_mem hx, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hL _), mul_comm]
      exact h.trans (le_mul_of_one_le_left hα (one_le_pow₀ hLX))
    · intro i x μ ν hx hx' hi hi'
      change ‖truncD S D Y μ (x + unit _ ν) - truncD S D Y μ x‖ ≤ _
      rw [truncD_of_mem hx, truncD_of_mem hx']
      cases i with
      | zero =>
        have h0 (z : Fine) : S.ef z ∈ S.Ω 0 := by rw [S.Ω_zero]; trivial
        have h := hY.difference 0 ν μ x hx hx' hi hi' (h0 _) (h0 _)
        simp only [RelativeAverage.oneC, Ad_one, pow_zero, one_pow, one_mul] at h
        simpa using h.trans (le_mul_of_one_le_left hα (one_le_pow₀ hLX (n := 2)))
      | succ i =>
        have hp (z : Fine) (hz : S.ef z ∈ S.Ω (i + 1)) : S.ef (z + unit _ μ) ∈ S.Ω i := by
          simpa only [Nat.add_sub_cancel] using hPrev (i + 1) μ z hz
        have hcorner : S.ef (x + unit _ ν + unit _ μ) ∈ S.Ω i := hp (x + unit _ ν) hi'
        have h := hY.difference i ν μ x hx hx'
          (S.Ω_anti (Nat.le_succ i) hi) (S.Ω_anti (Nat.le_succ i) hi')
          (hp x hi) hcorner
        simp only [RelativeAverage.oneC, Ad_one] at h
        have hpow : (S.L : ℝ) ^ (2 * (i + 1)) = ((S.L : ℝ) ^ i) ^ 2 * (S.L : ℝ) ^ 2 := by
          rw [show 2 * (i + 1) = i * 2 + 2 by omega, pow_add, pow_mul]
        rw [hpow,
          ← div_eq_mul_inv, le_div_iff₀ (mul_pos (pow_pos (pow_pos hL _) _) (pow_pos hL _))]
        have hh := mul_le_mul_of_nonneg_right h (sq_nonneg (S.L : ℝ))
        change ((S.L : ℝ) ^ i) ^ 2 * ‖Y μ (x + unit _ ν) - Y μ x‖ * (S.L : ℝ) ^ 2 ≤ _ at hh
        linarith only [hh]
  · intro μ x
    change truncD S D Y μ x ∈ G.lieC
    by_cases hx : x ∈ nearD S D
    · rw [truncD_of_mem hx]
      exact GaugeGroup.Ad_mem_lieC hG (AverageHolo.carrier_le_complexified G hGc hconn (hv x))
        (hAc μ x hx)
    · rw [truncD_of_not_mem hx]
      exact GaugeGroup.lie_subset_lieC G.zero_mem_lie
  · rw [hIdem]
    have hcfg : cfgX X = AverageHolo.moveC oneC (truncD S D Y) := by
      funext μ x
      simp [X, Y, v, cfgX, AverageHolo.moveC, RelativeAverage.oneC]
    rw [hcfg, truncated_moveC_gauge, show AdF1 u Y = A from AdF1_inv u A]

/-- The three physical operators are invertible under the gauge-trivial
alternative, with the small-field size threshold and no walk cubes. -/
theorem retained_propagator_invertible_of_gauge_trivial
    (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m : ℕ, 2 ≤ m ∧ ∃ a : ℝ, 0 < a ∧
      ∀ S : SeqDom, S.L = L → m ≤ S.mM → 21 * L ≤ S.R →
      ∀ ΩD : Set (Tor (ellT S.L S.mT)), WideDom S (S.ef ⁻¹' ΩD) →
      ∀ u : Site (SequenceAverages.N0 S) → Matˣ, (∀ x, u x ∈ G.carrier) →
      ∀ (A : Form1 N (SequenceAverages.N0 S)) (α : ℝ), 0 ≤ α → α ≤ a →
        (∀ μ x, x ∈ nearD S (S.ef ⁻¹' ΩD) → A μ x ∈ G.lieC) →
        RegCovFieldOn S (nearD S (S.ef ⁻¹' ΩD)) ((oneC).gauge u) A α →
        RetainedPropagatorInvertible hG ΩD
          (AverageHolo.moveC ((oneC).gauge u) (truncD S (S.ef ⁻¹' ΩD) A)) := by
  obtain ⟨m, hm, a, ha, hOps⟩ := ops_exist_sfG G hGc hG (NeZero.pos N) hconn L hL
  have hL₀ : 0 < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  refine ⟨m, hm, a / (L : ℝ) ^ 2, div_pos ha (pow_pos hL₀ _), ?_⟩
  intro S hSL hmS hR ΩD hWide u hu A α hα haα hAc hA
  let D := S.ef ⁻¹' ΩD
  let X := truncD S D (AdF1 (fun x => (u x)⁻¹) A)
  obtain ⟨hX, hXc, hConfig⟩ := gauge_trivial_relative_field G hGc hG hconn D u hu A hα hAc hA
  have hSmall : (S.L : ℝ) ^ 2 * α ≤ a := by
    rw [hSL, mul_comm]
    exact (le_div_iff₀ (pow_pos hL₀ _)).1 haα
  rw [← hConfig]
  exact hOps S hSL hmS hR X _ D hWide.hwide hX (by positivity) hSmall hXc u hu

omit [NeZero N] in
private theorem gauge_trivial_regWide (G : GaugeGroup N)
    (u : Fine → Matˣ) (hu : ∀ x, u x ∈ G.carrier) (E : Set Fine) :
    S.toDomSeq.RegWide G S.mM ((oneC).gauge u) 0 E := by
  refine regWide_gauge_of_mem (U := oneC) ?_ u hu
  intro j hj c size hc hE
  refine ⟨fun _ => 1, 0, fun _ _ => G.carrier.one_mem, ?_, ?_, ?_⟩
  · intro μ z hz hz'
    simp [RelativeAverage.oneC, G.zero_mem_lie]
  · intros
    simp
  · intro h
    cases h

private theorem small_field_averaging_grid (hm : 2 ≤ S.mM) :
    ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l := by
  have hL := S.three_le_L
  have hL₂ : S.L + 1 ≤ S.L ^ 2 := by nlinarith
  have hTor : S.L + 1 ≤ S.L ^ S.mT :=
    hL₂.trans (Nat.pow_le_pow_right S.Lpos (hm.trans S.mM_le))
  intro l
  rw [MultiscaleAverages.nn, ← SequenceAverages.L_eq S]
  have hp : S.L ^ S.mT ≤ S.L ^ (S.mT + (S.k - l)) :=
    Nat.pow_le_pow_right S.Lpos (by omega)
  have h := SequenceAverages.L_eq S
  omega

set_option maxHeartbeats 1900000 in
-- The averaging analyticity is available without the walk-size condition.
/-- Invertibility, holomorphy and covariance in the gauge-trivial branch
at a single small-field threshold. -/
theorem retained_propagator_operators_of_gauge_trivial
    (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m : ℕ, 2 ≤ m ∧ ∃ a : ℝ, 0 < a ∧
      ∀ S : SeqDom, S.L = L → m ≤ S.mM → 21 * L ≤ S.R →
      ∀ ΩD : Set (Tor (ellT S.L S.mT)), WideDom S (S.ef ⁻¹' ΩD) →
      ∀ u : Site (SequenceAverages.N0 S) → Matˣ, (∀ x, u x ∈ G.carrier) →
      ∀ (A : Form1 N (SequenceAverages.N0 S)) (α : ℝ), 0 ≤ α → α ≤ a →
        (∀ μ x, x ∈ nearD S (S.ef ⁻¹' ΩD) → A μ x ∈ G.lieC) →
        RegCovFieldOn S (nearD S (S.ef ⁻¹' ΩD)) ((oneC).gauge u) A α →
        let U := (oneC).gauge u
        let V := AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) A)
        RetainedPropagatorInvertible hG ΩD V ∧
        RetainedPropagatorAnalyticity hG ΩD U A ∧ RetainedPropagatorCovariance hG ΩD V := by
  obtain ⟨m, hm, aU, haU, hUnits⟩ := retained_propagator_invertible_of_gauge_trivial G hGc hG hconn L hL
  obtain ⟨aW, haW, hScalar⟩ := Wf_analyticAt_of_wide_regular G hGc hconn L hL
  obtain ⟨aQ, haQ, hVector⟩ := Qseq_analyticAt_of_wide_regular G hGc L hL
  obtain ⟨aC, haC, hCov⟩ := retained_propagators_covariant_of_wide_regular G hGc hG hconn L hL
  let a := min aU (min aW (min aQ aC))
  refine ⟨m, hm, a, lt_min haU (lt_min haW (lt_min haQ haC)), ?_⟩
  intro S hSL hmS hR ΩD hWide u hu A α hα hSmall hAc hA U V
  have hR' : 21 * S.L ≤ S.R := by rwa [hSL]
  have hn := small_field_averaging_grid (hm.trans hmS)
  have hReg : S.toDomSeq.RegWide G S.mM U 0 (dirichletRegularSites S ΩD) :=
    gauge_trivial_regWide G u hu _
  have hU : LatticeKappa.IsGField G U := by
    intro i x
    change u x * oneC i x * (u (x + unit _ i))⁻¹ ∈ G.carrier
    simp only [RelativeAverage.oneC, mul_one]
    exact G.carrier.mul_mem (hu x) (G.carrier.inv_mem (hu _))
  have hUα : α ≤ aU := hSmall.trans (min_le_left _ _)
  have hWα : α ≤ aW := hSmall.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hQα : α ≤ aQ := hSmall.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hCα : α ≤ aC := hSmall.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hInv := hUnits S hSL hmS hR ΩD hWide u hu A α hα hUα hAc hA
  have hW := hScalar S hSL hR' hn hWide U 0 le_rfl hU hReg A hAc α hα hA (by simpa using hWα)
  have hQ := hVector S hSL hR' hn hWide U 0 le_rfl hU hReg A α hα hA (by simpa using hQα)
  have hAnalytic : RetainedPropagatorAnalyticity hG ΩD U A :=
    retained_propagators_analyticAt_of_averages S hG (S.ef ⁻¹' ΩD)
      (truncated_moveC_analyticAt S (S.ef ⁻¹' ΩD) U A) hW hQ hInv.1 hInv.2.1 hInv.2.2
  exact ⟨hInv, hAnalytic, hCov S hSL hR' hn hWide U 0 le_rfl hU hReg A hAc α hα hA
    (by simpa using hCα)⟩

set_option maxHeartbeats 1500000 in
-- Combine real scalar positivity with the small-field vector form on pullback data.
/-- Symmetry and positivity at a gauge-trivial real field on the retained spaces. -/
theorem retained_propagator_positivity_of_gauge_trivial
    (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m : ℕ, 2 ≤ m ∧
      ∀ S : SeqDom, S.L = L → m ≤ S.mM → 21 * L ≤ S.R →
      ∀ ΩD : Set (Tor (ellT S.L S.mT)), WideDom S (S.ef ⁻¹' ΩD) →
      ∀ u : Site (SequenceAverages.N0 S) → Matˣ, (∀ x, u x ∈ G.carrier) →
      RetainedPropagatorPositivity hG ΩD ((oneC).gauge u) := by
  obtain ⟨mK, hmK, aK, haK, hInv⟩ := retained_propagator_invertible_of_gauge_trivial G hGc hG hconn L hL
  obtain ⟨mV, _, aV, haV, hVec⟩ := DeltaA_Gs_pos_sfG G hGc hG (NeZero.pos N) hconn L hL
  obtain ⟨c, hc, hTransports⟩ := Wf_mem_G_of_scaled_plaquettes ((L - 1) / 2) (by omega) G hGc
  refine ⟨max mK mV, hmK.trans (le_max_left _ _), ?_⟩
  intro S hSL hm hR ΩD hWide u hu
  have hmK' := (le_max_left mK mV).trans hm
  have hmV' := (le_max_right mK mV).trans hm
  let D := S.ef ⁻¹' ΩD
  let U := (oneC).gauge u
  let X : Form1 N (SequenceAverages.N0 S) := 0
  have hTrunc : truncD S D X = 0 := by funext i z; simp [truncD, X]
  have hMoved : AverageHolo.moveC U (truncD S D X) = U := by
    rw [hTrunc]
    funext i z
    simp [AverageHolo.moveC]
  have hCfg : (cfgX (truncD S D X)).gauge u = U := by
    rw [hTrunc]
    congr 1
    funext i z
    simp [cfgX, RelativeAverage.oneC]
  have hXc (i : Fin 4) (x : Site (SequenceAverages.N0 S)) : X i x ∈ G.lieC :=
    GaugeGroup.lie_subset_lieC G.zero_mem_lie
  have hXcov : RegCovFieldOn S (nearD S D) U X 0 := by constructor <;> intros <;> simp [X, Ad]
  have hX : RegFieldOn S D X 0 := by constructor <;> intros <;> simp [X]
  have hXreal : ∀ i x, truncD S D X i x ∈ G.lie := by
    rw [hTrunc]
    exact fun _ _ => G.zero_mem_lie
  have h := hInv S hSL hmK' hR ΩD hWide u hu X 0 le_rfl haK.le (fun i z _ => hXc i z) hXcov
  rw [hMoved] at h
  obtain ⟨hK, hM, hG'⟩ := h
  have hU : LatticeKappa.IsGField G U := by
    intro i x
    change u x * oneC i x * (u (x + unit _ i))⁻¹ ∈ G.carrier
    simp only [RelativeAverage.oneC, mul_one]
    exact G.carrier.mul_mem (hu x) (G.carrier.inv_mem (hu _))
  have hHalf : hS S = (L - 1) / 2 := by simp only [hS, hSL]
  have hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    exact_mod_cast (show 2 * S.L ≤ S.R * S.L ^ S.mM from
      (show 2 * S.L ≤ S.R by omega).trans (Nat.le_mul_of_pos_right _ (pow_pos S.Lpos _)))
  have hPlaq (j : ℕ) (_ : j ≤ S.k) :
      BlockHolonomies.PlaqBoundHS U (S.toDomSeq.Ω j) (0 * (a0 S / sp S.L S.k j) ^ 2) := by
    intro i k x _
    simp [U, plaq_gauge, LevelsBridge.plaq_oneC, RegularAverages.hs_zero']
  have hTrans := hTransports S hHalf hRM (small_field_averaging_grid (hmK.trans hmK')) U hU
    0 le_rfl (by simpa using hc.le) hPlaq
  have hW := fun y hy x (_ : x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y) =>
    G.unitary _ (hTrans y hy x)
  let d : Data S N := ⟨fun _ => True, fun W => LogM (W : Mat), U, 0, 1, D⟩
  refine ⟨fun f g => ⟨DeltaP_symm S d f g, Gp_symm S hG d hK f g⟩, Mop_symm S hG d hK,
    fun f g hf hg => ⟨DAD_symm S hG d hK hM f g hf hg, GsD_symm S hG d hK hM hG' f g⟩,
    retained_scalar_real_positive hG U D hU.gauge hW hK,
    retained_scalar_block_real_positive hG U D hU.gauge hW hK hM, ?_⟩
  intro f hf hfR hf0
  let v (z : Site (SequenceAverages.N0 S)) := (u z)⁻¹
  let g := AdF1 v f
  have hv (z : Site (SequenceAverages.N0 S)) : v z ∈ G.carrier := G.carrier.inv_mem (hu z)
  have hgR : ∀ i z, g i z ∈ G.lie := fun i z => G.Ad_mem_lie (hv z) (hfR i z)
  have hfg : AdF1 u g = f := AdF1_inv u f
  have hg0 : g ≠ 0 := by
    intro h
    apply hf0
    rw [← hfg, h]
    funext i z
    simp [AdF1, Ad]
  have hg : piF1 hG D g = g := by
    have hComm := piF1_AdL1 S hG D v (fun z => AverageHolo.carrier_le_complexified G hGc hconn (hv z))
    have h := LinearMap.congr_fun hComm f
    simp only [mul_apply_eq_comp, SFCov.AdL1_apply] at h
    rw [show piF1 hG D f = f from hf] at h
    exact h
  have h := hVec S hSL hmV' hR X 0 D hWide.hwide hX le_rfl haV.le hXc u hu hXreal g hgR hg hg0
  rw [hCfg, hfg] at h
  exact ⟨h.2.2.2, h.1.2⟩

/-- Clauses (i)–(iii) for the gauge-trivial alternative under a single
small-field threshold. These are the qualitative fields of
`RetainedPropagatorConclusion`. -/
theorem retained_propagators_qualitative_of_gauge_trivial
    (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m : ℕ, 2 ≤ m ∧ ∃ a : ℝ, 0 < a ∧
      ∀ S : SeqDom, S.L = L → m ≤ S.mM → 21 * L ≤ S.R →
      ∀ ΩD : Set (Tor (ellT S.L S.mT)), WideDom S (S.ef ⁻¹' ΩD) →
      ∀ u : Site (SequenceAverages.N0 S) → Matˣ, (∀ x, u x ∈ G.carrier) →
      ∀ (A : Form1 N (SequenceAverages.N0 S)) (α : ℝ), 0 ≤ α → α ≤ a →
        (∀ μ x, x ∈ nearD S (S.ef ⁻¹' ΩD) → A μ x ∈ G.lieC) →
        RegCovFieldOn S (nearD S (S.ef ⁻¹' ΩD)) ((oneC).gauge u) A α →
        let U := (oneC).gauge u
        let V := AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) A)
        RetainedPropagatorInvertible hG ΩD V ∧
        RetainedPropagatorPositivity hG ΩD U ∧
        RetainedPropagatorAnalyticity hG ΩD U A ∧ RetainedPropagatorCovariance hG ΩD V := by
  obtain ⟨mO, hmO, a, ha, hOps⟩ := retained_propagator_operators_of_gauge_trivial G hGc hG hconn L hL
  obtain ⟨mP, _, hPos⟩ := retained_propagator_positivity_of_gauge_trivial G hGc hG hconn L hL
  refine ⟨max mO mP, hmO.trans (le_max_left _ _), a, ha, ?_⟩
  intro S hSL hm hR ΩD hWide u hu A α hα hSmall hAc hA U V
  obtain ⟨hInv, hAn, hCov⟩ :=
    hOps S hSL ((le_max_left _ _).trans hm) hR ΩD hWide u hu A α hα hSmall hAc hA
  exact ⟨hInv, hPos S hSL ((le_max_right _ _).trans hm) hR ΩD hWide u hu, hAn, hCov⟩

end CoreLean.WalkLocal
