module

public import CoreLean.WilsonLoop.Core.SupportLandau
public import CoreLean.RetainedSupportMovedMinimiserTheorem
public import CoreLean.P3B20

/-!
# The moved minimiser of a critical field on a support

Core, `thm:background-field`(ii) on a support, in the form in which the proof of `lem:component-weight`(iv) uses it ("The configurations of the walks at the
pair"): at a critical gauge field `U` with regular data `V₀` there are a form `𝒜(B)` and a transformation `w(B)`, holomorphic in the deviation `B` of the data,
which vanish respectively are `1` at `B = 0`, have bounds of the order `‖B‖`, and for which `(e^{ia₀𝒜(B)}U)^{w(B)}` has the data `e^{iB}V₀`, is in the axial
gauge of `U`, and is the minimal configuration at real `B`.
-/

@[expose] public section

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge WalkLocal SupportCont LatticePaths PairConcrete BlockHolonomies MultiscaleAverages
  SequenceOperators BlockFormDirichlet BlockFormDirichlet.LayerBump SFBounds

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The moved minimiser at a critical field** (see the module documentation). -/
theorem exists_moved_of_critical (R : SeqDom) {G : GaugeGroup N} (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Mat)ˣ)) (mMin : ℕ) :
    ∃ (m₁ R₂ : ℕ) (ϱ c C : ℝ), mMin ≤ m₁ ∧ 0 < c ∧ 0 < C ∧
    ∀ (S : SeqDom), S.L = R.L → ∀ hm : m₁ ≤ S.mM, S.L * R₂ * S.L ^ m₁ ≤ S.L ^ S.mM → 27 ≤ S.R → ϱ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
      10 * S.L ^ S.mM < S.L ^ S.mT → 2 * S.L ≤ S.R * S.L ^ S.mM →
    let T := retainedBaseReblock S m₁ hm (retained_base_cells hm)
    ∀ W : Set (Tor (ellT S.L S.mT)), RetainedSupportWideCollar S m₁ R₂ W → SupportCollar T (T.ef ⁻¹' W) →
    ∀ Z : Set (Site (SequenceAverages.N0 T)), T.ef ⁻¹' W = Z →
    ∀ (U : SupportedConfig T Z N) (V₀ : LBond T → (Mat)ˣ) (α : ℝ), 0 < α → α ≤ c → (∀ b, V₀ b ∈ G.carrier) → SupportedRegularData T Z V₀ α →
      U ∈ SupportedDataFibre T Z V₀ → SupportedRegularField T hG Z U α → SupportedCriticalField T hG Z U →
    ∀ U' : Config N (SequenceAverages.N0 T), supportedConfigValue T Z U = U' →
    ∃ (𝒜 : (LBond T → Mat) → Form1 N (SequenceAverages.N0 T)) (w : (LBond T → Mat) → Site (SequenceAverages.N0 T) → (Mat)ˣ),
      𝒜 0 = 0 ∧ w 0 = (fun _ => 1) ∧ ∀ B : LBond T → Mat, ‖B‖ < c → (∀ b, B b ∈ G.lieC) →
        AnalyticAt ℂ 𝒜 B ∧ (∀ x, AnalyticAt ℂ (fun B => (w B x : Mat)) B) ∧ (∀ μ x, 𝒜 B μ x ∈ G.lieC) ∧ (∀ x, w B x ∈ G.complexified) ∧
        (∀ x, ‖(w B x : Mat) - 1‖ ≤ C * ‖B‖) ∧
        (∀ μ x, vectorBlockSpacing T x * ‖𝒜 B μ x‖ ≤ C * ‖B‖ ∧ (∀ ν, vectorBlockSpacing T x ^ 2 * ‖Dfw (aC T) U' ν (𝒜 B μ) x‖ ≤ C * ‖B‖) ∧
          vectorBlockSpacing T x ^ 3 * ‖Ds2 (aC T) U' (D1 (aC T) U' (𝒜 B)) μ x‖ ≤ C * ‖B‖) ∧
        InAxialGauge T .mean U' ((AverageHolo.moveC U' (aC T • 𝒜 B)).gauge (w B)) ∧
        (∀ b ∈ retainedLayerBonds T (T.ef '' Z), layerData T ((AverageHolo.moveC U' (aC T • 𝒜 B)).gauge (w B)) b = retainedBackgroundMovedData V₀ B b) ∧
        ((∀ b, B b ∈ G.lie) → (∀ μ x, 𝒜 B μ x ∈ G.lie) ∧ (∀ x, w B x ∈ G.carrier) ∧ (∀ b, retainedBackgroundMovedData V₀ B b ∈ G.carrier) ∧
          let X := restrictSupport T Z ((AverageHolo.moveC U' (aC T • 𝒜 B)).gauge (w B))
          X ∈ SupportedDataFibre T Z (retainedBackgroundMovedData V₀ B) ∧ SupportedCriticalField T hG Z X ∧
          ∀ ε : ℝ, α ≤ ε → ‖B‖ ≤ ε → ε ≤ c → SupportedRegularField T hG Z X (C * ε)) := by
  have hL := R.three_le_L
  obtain ⟨m₁, R₁, R₂, aV0, aV1, B₃, _, hmMin, _, _, _, haV0, haV1, hB₃, _, hOrbit, _, hU⟩ :=
    retained_support_moved_minimiser R hG hGc hconn mMin (C_d := 1) (C_d' := 1) le_rfl one_pos (βb := 1 / 2) (by norm_num) (by norm_num)
  obtain ⟨aV1', Cmm, B₆, B₆', δ, ϱ, haV1', haV1'', hB₆, _, hCmm, _, _, hUniform⟩ := hU
  have hh : 1 ≤ (R.L - 1) / 2 := by omega
  obtain ⟨rd, Cd, hrd, hCd, hData⟩ := retained_background_moved_supported_regular G hGc R.L
  obtain ⟨rw, Cw, hrw, hCw, hTwo⟩ := retained_two_moves_principal_gauge_bound G hGc _ hh
  have hLp : (0 : ℝ) < R.L := by exact_mod_cast R.Lpos
  have hCmm0 : 0 ≤ Cmm := hB₆.trans hCmm
  have hCd0 : 0 < Cd := by linarith only [hCd]
  set c : ℝ := min (min (min aV1' aV0) (min rd (aV1 / Cd))) (min (2 * rw / (R.L : ℝ) ^ 2) (rw / 2 / (R.L * Cmm + 1))) with hc
  have hc0 : 0 < c := lt_min (lt_min (lt_min haV1' haV0) (lt_min hrd (by positivity))) (lt_min (by positivity) (by positivity))
  refine ⟨m₁, R₂, ϱ, c, Cw * (R.L * Cmm) + Cmm + 1 + B₃ * Cd, hmMin, hc0, by positivity, ?_⟩
  rintro S hSL hm hMR h27 hϱ hTor hRM T W hW hcol _ rfl U V₀ α hα hαc hV₀ hVr hUV hUr hUc _ rfl
  have hLS : (S.L : ℝ) = R.L := by exact_mod_cast hSL
  have hprod : T.R * T.L ^ T.mM = S.R * S.L ^ S.mM := retained_plaquette_reblock_product S hm (retained_base_cells hm)
  have hRT : R₂ ≤ T.R := by
    refine Nat.le_of_mul_le_mul_right (c := S.L ^ m₁) ?_ (pow_pos S.Lpos _)
    calc R₂ * S.L ^ m₁ ≤ S.L * (R₂ * S.L ^ m₁) := Nat.le_mul_of_pos_left _ S.Lpos
      _ = S.L * R₂ * S.L ^ m₁ := (mul_assoc _ _ _).symm
      _ ≤ S.L ^ S.mM := hMR
      _ ≤ S.R * S.L ^ S.mM := Nat.le_mul_of_pos_left _ (by omega)
      _ = T.R * S.L ^ m₁ := hprod.symm
  have hTor₁ : 10 * T.L ^ T.mM < T.L ^ T.mT := lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right S.Lpos hm)) hTor
  have hRM₂ : 2 * T.L ≤ T.R * T.L ^ T.mM := by rw [hprod]; exact hRM
  -- the field is minimal
  have hα1 : α ≤ aV1' := hαc.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hαa : α ≤ aV0 := hαc.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hmin : SupportedMinimalField T hG (T.ef ⁻¹' W) aV0 V₀ U :=
    (hOrbit T hSL rfl hRT hTor₁ W hW V₀ α hα.le (hα1.trans haV1'') hV₀ hVr).minimum_of_critical U hUV
      ⟨hUr.1, fun j hj => ⟨fun i k x hx => ((hUr.2 j hj).1 i k x hx).trans (mul_le_mul_of_nonneg_right hαa (sq_nonneg _)),
        fun i x hx hy hs => ((hUr.2 j hj).2 i x hx hy hs).trans (div_le_div_of_nonneg_right hαa (pow_nonneg (Lattices.sp_pos T.Lpos j).le _))⟩⟩ hUc
  have hVr' : SupportedRegularData T (T.ef ⁻¹' W) V₀ aV1' := fun j μ ν x hx hy => (hVr j μ ν x hx hy).trans hα1
  obtain ⟨hΩ, D, F₀, ⟨h0, hu0, hAll⟩, _, _, _⟩ := hUniform S hSL hm hMR h27 hϱ hTor W hW aV1' haV1'.le (one_mul _).le V₀ U hV₀ hVr' hmin
  set F := supportedConfigValue T (T.ef ⁻¹' W) U with hF
  set 𝒜 := retainedSupportMovedForm (S := T) hG (T.ef ⁻¹' W) (retainedSupportInner S m₁ R₁ W) hΩ F V₀ D F₀ with h𝒜
  refine ⟨𝒜, fun B => principalAdmissibleTransformation T .mean F (AverageHolo.moveC F (aC T • 𝒜 B)), h0, hu0, fun B hB hBl => ?_⟩
  obtain ⟨hA, hAl, hw, _, _, hb, hax, hdat, hreal, _⟩ := hAll B (by rw [one_mul]; exact hB.trans_le ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))) hBl
  have hB0 := norm_nonneg B
  replace hb : landauFieldNorm F (fun _ => 1) (𝒜 B) + landauValueNorm (S := T) (fun _ => 1) (-3) (Ds2 (aC T) F (D1 (aC T) F (𝒜 B))) +
      landauValueNorm (S := T) (fun _ => 1) (-3) (fun i => Lap (aC T) F (𝒜 B i)) ≤ Cmm * ‖B‖ := hb
  -- the bounds of the form at the points
  have hpt : ∀ μ x, vectorBlockSpacing T x * ‖𝒜 B μ x‖ ≤ Cmm * ‖B‖ ∧ (∀ ν, vectorBlockSpacing T x ^ 2 * ‖Dfw (aC T) F ν (𝒜 B μ) x‖ ≤ Cmm * ‖B‖) ∧
      vectorBlockSpacing T x ^ 3 * ‖Ds2 (aC T) F (D1 (aC T) F (𝒜 B)) μ x‖ ≤ Cmm * ‖B‖ := fun μ x => by
    have h1 := RetainedSmallField.le_landauValueNorm (S := T) (fun _ => 1) (-1) (𝒜 B) μ x
    have h2 := fun ν => RetainedSmallField.le_landauValueNorm (S := T) (fun _ => 1) (-2) (fun p : Fin 4 × Fin 4 => Dfw (aC T) F p.1 (𝒜 B p.2)) (ν, μ) x
    have h3 := RetainedSmallField.le_landauValueNorm (S := T) (fun _ => 1) (-3) (Ds2 (aC T) F (D1 (aC T) F (𝒜 B))) μ x
    have e3 : vectorBlockSpacing T x ^ (3 : ℝ) = vectorBlockSpacing T x ^ 3 := by exact_mod_cast Real.rpow_natCast (vectorBlockSpacing T x) 3
    have hw1 : landauSiteWeight (S := T) (fun _ => 1) x = 1 := rfl
    rw [hw1, one_mul, neg_neg, Real.rpow_one] at h1
    rw [hw1, one_mul, neg_neg, e3] at h3
    have hn₁ := RetainedSmallField.landauValueNorm_nonneg (S := T) (-3) (Ds2 (aC T) F (D1 (aC T) F (𝒜 B)))
    have hn₂ := RetainedSmallField.landauValueNorm_nonneg (S := T) (-3) (fun i => Lap (aC T) F (𝒜 B i))
    have hF1 : landauValueNorm (S := T) (fun _ => 1) (-1) (𝒜 B) ≤ landauFieldNorm F (fun _ => 1) (𝒜 B) := le_max_left _ _
    have hF2 : landauValueNorm (S := T) (fun _ => 1) (-2) (fun p : Fin 4 × Fin 4 => Dfw (aC T) F p.1 (𝒜 B p.2)) ≤ landauFieldNorm F (fun _ => 1) (𝒜 B) :=
      le_max_right _ _
    have hL0 : 0 ≤ landauFieldNorm F (fun _ => 1) (𝒜 B) := (RetainedSmallField.landauValueNorm_nonneg (S := T) (-1) (𝒜 B)).trans hF1
    refine ⟨by linarith only [h1, hF1, hn₁, hn₂, hb], fun ν => ?_, by linarith only [h3, hL0, hn₂, hb]⟩
    have h2 := h2 ν
    rw [hw1, one_mul, neg_neg, Real.rpow_two] at h2
    linarith only [h2, hF2, hn₁, hn₂, hb]
  have hBC : 0 ≤ B₃ * Cd * ‖B‖ := by positivity
  have hCB : Cmm * ‖B‖ ≤ (Cw * (R.L * Cmm) + Cmm + 1 + B₃ * Cd) * ‖B‖ := by
    have h1 : 0 ≤ Cw * (R.L * Cmm) * ‖B‖ := by positivity
    linarith only [h1, hB0, hBC]
  refine ⟨hA, fun x => (hw x).1, fun μ x => hAl μ x, fun x => (hw x).2, fun x => ?_,
    fun μ x => ⟨(hpt μ x).1.trans hCB, fun ν => ((hpt μ x).2.1 ν).trans hCB, (hpt μ x).2.2.trans hCB⟩, hax, hdat, fun hBr => ?_⟩
  swap
  · obtain ⟨h1, h2, -, h3⟩ := hreal hBr
    have hcD : c ≤ rd := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hcV : c ≤ aV1 / Cd := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have hWw : T.IsWide W := by
      have hSub := retained_support_inner_subset S m₁ R₁ W
      rcases hΩ with h | h
      · exact Or.inl (Set.eq_univ_of_forall fun x => hSub (by rw [h]; exact Set.mem_univ x))
      · exact Or.inr fun x hx => hSub (h x hx)
    have hO : ∀ ε : ℝ, α ≤ ε → ‖B‖ ≤ ε → ε ≤ c → (∀ b, retainedBackgroundMovedData V₀ B b ∈ G.carrier) ∧
        RetainedSupportedMinimalOrbitAt hG T (T.ef ⁻¹' W) (retainedBackgroundMovedData V₀ B) aV0 (B₃ * (Cd * ε)) := fun ε hαε hBε hεc => by
      have hε0 : 0 ≤ ε := hα.le.trans hαε
      obtain ⟨g1, g2⟩ := hData T hSL hRM₂ W hWw V₀ ε hε0 (hεc.trans hcD) (fun j μ ν x hx hy => (hVr j μ ν x hx hy).trans hαε) hV₀ B
        hBε hBr
      refine ⟨g1, hOrbit T hSL rfl hRT hTor₁ W hW _ (Cd * ε) (by positivity) ?_ g1 g2⟩
      rw [mul_comm]
      exact (le_div_iff₀ hCd0).1 (hεc.trans hcV)
    have hcr := (hO c hαc hB.le le_rfl).2
    have hcrit : SupportedCriticalField T hG (T.ef ⁻¹' W) (restrictSupport T (T.ef ⁻¹' W) ((AverageHolo.moveC F (aC T • 𝒜 B)).gauge
        (principalAdmissibleTransformation T .mean F (AverageHolo.moveC F (aC T • 𝒜 B))))) := by
      obtain ⟨_, _, _, _, h⟩ := hcr
      exact h _ h3
    refine ⟨fun μ x => h1 μ x, h2, (hO c hαc hB.le le_rfl).1, h3.1, hcrit, fun ε hαε hBε hεc => ?_⟩
    have hε0 : 0 ≤ ε := hα.le.trans hαε
    have h5 := (hO ε hαε hBε hεc).2.regular_of_critical (AverageHolo.carrier_le_complexified G hGc hconn) _ h3.1 h3.2.1 hcrit
    have h6 : B₃ * (Cd * ε) ≤ (Cw * (R.L * Cmm) + Cmm + 1 + B₃ * Cd) * ε := by
      have h7 : 0 ≤ (Cw * (R.L * Cmm) + Cmm + 1) * ε := by positivity
      linarith only [h7]
    exact ⟨h5.1, fun j hj => ⟨fun i k x hx => ((h5.2 j hj).1 i k x hx).trans (mul_le_mul_of_nonneg_right h6 (sq_nonneg _)),
      fun i x hx hy hs => ((h5.2 j hj).2 i x hx hy hs).trans (div_le_div_of_nonneg_right h6 (pow_nonneg (Lattices.sp_pos T.Lpos j).le _))⟩⟩
  -- the transformation
  have k : ∀ {y z : ℝ}, 0 < z → c ≤ y / z → ∀ {t : ℝ}, t ≤ c → z * t ≤ y := fun hz h t ht => by rw [mul_comm]; exact (le_div_iff₀ hz).1 (ht.trans h)
  have k1 : (R.L : ℝ) ^ 2 * α ≤ 2 * rw := k (by positivity) ((min_le_right _ _).trans (min_le_left _ _)) hαc
  have k2 : (R.L * Cmm + 1) * ‖B‖ ≤ rw / 2 := k (by positivity) ((min_le_right _ _).trans (min_le_right _ _)) hB.le
  have hRMℝ : 2 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) := by exact_mod_cast hRM₂
  have hFg : LatticeKappa.IsGField G F := supportedConfigValue_isGField T G (T.ef ⁻¹' W) U hUr.1
  have hPla : ∀ p : BPt T, 1 ≤ p.val.1 → DeterminingBlockPlaquetteChart T p F α := fun p hp =>
    CoreLean.WalkFamilies.blockCharts_of_supported hG hcol hRMℝ hα.le hUr p hp
  have hLT : (T.L : ℝ) = R.L := hLS
  have hη : (0 : ℝ) ≤ R.L * (Cmm * ‖B‖) := by positivity
  have hηr : R.L * (Cmm * ‖B‖) ≤ rw / 2 := le_trans (by linarith only [hB0]) k2
  have hw0 : principalAdmissibleTransformation T .mean F (AverageHolo.moveC F (aC T • (0 : Form1 N (SequenceAverages.N0 T)))) = fun _ => 1 := by
    rw [smul_zero, AverageHolo.moveC_zero, principalAdmissibleTransformation_self]
  obtain ⟨h1, -⟩ := hTwo T (show (T.L - 1) / 2 = (R.L - 1) / 2 by rw [show T.L = R.L from hSL]) F α hα.le (by rw [hLT]; exact k1) hFg hPla
    (determiningBlockOfFine T x) 0 (𝒜 B) (R.L * (Cmm * ‖B‖)) hη (fun i z hz _ => by
      have h2 : sp T.L T.k (determiningBlockOfFine T x).val.1 * ‖𝒜 B i z‖ ≤ R.L * (Cmm * ‖B‖) := by
        rw [← RetainedGauge.determiningBlock_local_spacing T _ z hz]
        refine (hpt i z).1.trans (le_mul_of_one_le_left (mul_nonneg hCmm0 hB0) ?_)
        exact_mod_cast R.Lpos
      refine ⟨?_, h2.trans hηr, by rwa [sub_zero]⟩
      rw [Pi.zero_apply, Pi.zero_apply, norm_zero, mul_zero]
      positivity) x (mem_determiningBlockOfFine T x)
  rw [hw0] at h1
  simp only [retainedTwoMovesGauge, _root_.inv_one, mul_one] at h1
  refine h1.trans ?_
  have h2 : 0 ≤ Cmm * ‖B‖ := by positivity
  linarith only [h2, hB0, hBC]

end CoreLean.RetainedVariational

end
