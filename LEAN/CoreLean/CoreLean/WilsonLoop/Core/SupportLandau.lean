module

public import CoreLean.WilsonLoop.Core.RetainedSupportUniv
public import CoreLean.AverageHoloLogRel
public import CoreLean.P3B4
public import CoreLean.RetainedTwoMovesGauge
public import CoreLean.WilsonLoop.Core.EffectiveTerms
public import CoreLean.WilsonLoop.Core.SupportGlue
public import Mathlib.Tactic.Monotonicity.Lemmas
public import CoreLean.RetainedBondProjection
public import CoreLean.WilsonLoop.Lattice.PlaqIn
public import HaarChartDensity
public import HaarChartDensity.ChangeOfVariables
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.GroupTheory.GroupAction.Blocks
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.RingTheory.Etale.Weakly
public import Mathlib.RingTheory.PicardGroup

@[expose] public section

/-!
# The Landau representation of a field close to a regular field, on a support

Core `lem:component-weight`, proof of (iv), `eq:minimiser-of-averages`. Let `U` and `X` be regular fields on a support `W`, `X` in the axial gauge relative
to `U`, with averages on the layers of `W` which differ by at most `α`. Then `X = (e^{ia₀A}U)^w` on the bonds of the inner domain of `W`, where `A` has values
in `𝔤` and `A`, `∇_U A`, `D^*_U D_U A` are of the order `α` in the units of the layers, and `w`, with values in `G`, is of the order `α` close to the identity.
The core obtains this from the critical configuration near `U` (`lem:nearby-critical`); here it follows from the Landau gauge on the support
(`lem:plaquette-fields`(ii)), applied to the field which is `X` on the inner domain and `U` elsewhere, so that neither field needs to be critical.
-/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge WalkLocal SupportCont LatticePaths PairConcrete BlockHolonomies MultiscaleAverages
  SequenceOperators BlockFormDirichlet BlockFormDirichlet.LayerBump SFBounds

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The Landau representation of a close field** (see the module documentation). -/
theorem exists_landau_of_close (R : SeqDom) {G : GaugeGroup N} (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Mat)ˣ)) (mMin : ℕ) :
    ∃ (m₁ R₁ R₂ : ℕ) (ϱ c C : ℝ), mMin ≤ m₁ ∧ 2 ≤ m₁ ∧ 21 * R.L ≤ R₁ ∧ R.L * (20 + 5 * R₁) + 6 ≤ R₂ ∧ 0 < c ∧ 0 < C ∧
    ∀ (S : SeqDom), S.L = R.L → ∀ hm : m₁ ≤ S.mM, ϱ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) → 10 * S.L ^ m₁ < S.L ^ S.mT →
    let T := retainedBaseReblock S m₁ hm (retained_base_cells hm)
    ∀ W : Set (Tor (ellT T.L T.mT)), RetainedSupportWideCollar T m₁ R₂ W →
    ∀ Z : Set (Site (SequenceAverages.N0 T)), T.ef ⁻¹' W = Z →
    ∀ (U X : SupportedConfig T Z N) (α : ℝ), 0 < α → α ≤ c →
      SupportedRegularField T hG Z U α → SupportedRegularField T hG Z X α →
    ∀ U' X' : Config N (SequenceAverages.N0 T), supportedConfigValue T Z U = U' → supportedConfigValue T Z X = X' →
      InAxialGauge T .mean U' X' →
      (∀ b ∈ retainedLayerBonds T (T.ef '' Z), ‖((layerData T X' b *
        (layerData T U' b)⁻¹ : (Mat)ˣ) : Mat) - 1‖ ≤ α) →
    let Ω := retainedSupportInner T m₁ R₁ W
    ∃ (A : Form1 N (SequenceAverages.N0 T)) (w : Site (SequenceAverages.N0 T) → (Mat)ˣ),
      (∀ μ x, A μ x ∈ G.lie) ∧ (∀ x, w x ∈ G.carrier) ∧ (∀ x, ‖(w x : Mat) - 1‖ ≤ C * α) ∧
      (∀ μ x, vectorBlockSpacing T x * ‖A μ x‖ ≤ C * α) ∧
      (∀ j ≤ T.k, ∀ μ x, T.ef x ∈ T.Ω j → x ∈ bondsOf (T.ef ⁻¹' Ω) μ →
        (∀ ν, sp T.L T.k j ^ 2 * ‖Dfw (aC T) U' ν (A μ) x‖ ≤ C * α) ∧
          sp T.L T.k j ^ 3 * ‖Ds2 (aC T) U' (D1 (aC T) U' A) μ x‖ ≤ C * α) ∧
      ∀ μ x, x ∈ bondsOf (T.ef ⁻¹' Ω) μ →
        X' μ x = (AverageHolo.moveC U' (aC T • A)).gauge w μ x := by
  classical
  have hL := R.three_le_L
  obtain ⟨m₁, R₁, ϱs, cBox, BBox, hmMin, hm₁, hR₁, -, hcBox, hBBox, -, hP36⟩ := retained_plaquette_fields R hG hGc hconn mMin
  obtain ⟨c₅, B₂, _, _, _, _, _, hc₅, hB₂, -, -, -, -, -, hCrit⟩ := hP36
  set h := (R.L - 1) / 2 with hhdef
  have hh : 1 ≤ h := by omega
  obtain ⟨rw, Cw, hrw, hCw, hTwo⟩ := retained_two_moves_principal_gauge_bound G hGc h hh
  obtain ⟨cNear, t, hcNear, ht, hNearby⟩ := retained_critical_nearby_chart_of_local_plaquettes hG hGc R.L hL
  set Cpf := retainedPlaquetteCoefficient R.L R₁ BBox with hCpfdef
  have hCpf : 1 ≤ Cpf := le_max_left _ _
  have hLp : (0 : ℝ) < R.L := by exact_mod_cast R.Lpos
  have hNp : (1 : ℝ) ≤ N := by exact_mod_cast NeZero.one_le
  -- the bound of the two fields which enter the Landau gauge
  set q : ℝ := 48 * N with hq
  have hq1 : 1 ≤ q := by rw [hq]; linarith only [hNp]
  set bBox := (20 * (R.L : ℝ) + 3 * R₁) * (R.L : ℝ) ^ m₁ * (R.L : ℝ) ^ 3 with hbBox
  have hbBox0 : 0 < bBox := by positivity
  set B := B₂ * (Cpf * q + 1) with hB
  have hB0 : 0 ≤ B := by positivity
  set bD := ((R.L : ℝ) ^ m₁ + 1) * (Cpf * q) + 1 with hbD
  have hbD0 : 0 < bD := by positivity
  set c := min (cBox / (bBox * q)) (min (c₅ / bD) (min (2 * rw / (R.L : ℝ) ^ 2) (min (cNear / (R.L : ℝ) ^ 2)
    (min (rw / 2 / (R.L * B + 1)) (t / (B + 1)))))) with hc
  have hc0 : 0 < c := by
    refine lt_min ?_ (lt_min ?_ (lt_min ?_ (lt_min ?_ (lt_min ?_ ?_)))) <;> positivity
  set ϱ : ℝ := max (max ϱs (6 * (R.L : ℝ) * R₁ * (R.L : ℝ) ^ m₁)) ((20 + 5 * (R₁ : ℝ)) * (R.L : ℝ) ^ m₁ * R.L) with hϱdef
  refine ⟨m₁, R₁, R.L * (20 + 5 * R₁) + 6, ϱ, c, B + Cw * (R.L * B) + 1, hmMin, hm₁, hR₁, le_rfl, hc0, by positivity, ?_⟩
  rintro S hSL hm hϱ hTor T W hW _ rfl U X α hα hαc hU hX F _ hFdef rfl hAx hD Ω
  subst hFdef
  set F := supportedConfigValue T (T.ef ⁻¹' W) U with hFdef
  have hLS : (S.L : ℝ) = R.L := by exact_mod_cast hSL
  -- the numbers
  have k : ∀ {y z : ℝ}, 0 < z → c ≤ y / z → z * α ≤ y := fun hz h => by rw [mul_comm]; exact (le_div_iff₀ hz).1 (hαc.trans h)
  have k1 : bBox * (q * α) ≤ cBox := by rw [← mul_assoc]; exact k (by positivity) (min_le_left _ _)
  have k2 : bD * α ≤ c₅ := k hbD0 ((min_le_right _ _).trans (min_le_left _ _))
  have k3 : (R.L : ℝ) ^ 2 * α ≤ 2 * rw := k (by positivity) ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have k4 : (R.L : ℝ) ^ 2 * α ≤ cNear :=
    k (by positivity) ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have k5 : (R.L * B + 1) * α ≤ rw / 2 := k (by positivity)
    ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
  have k6 : (B + 1) * α ≤ t := k (by positivity)
    ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))
  -- the geometry
  have hprod : T.R * T.L ^ T.mM = S.R * S.L ^ S.mM := retained_plaquette_reblock_product S hm (retained_base_cells hm)
  have hSep : (20 + 5 * (R₁ : ℝ)) * (S.L : ℝ) ^ m₁ * S.L ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by rw [hLS]; exact (le_max_right _ _).trans hϱ
  have hSep₆ : max ϱs (6 * (R.L : ℝ) * R₁ * (R.L : ℝ) ^ m₁) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := (le_max_left _ _).trans hϱ
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hRM₂ : 2 * T.L ≤ T.R * T.L ^ T.mM := by
    rw [hprod]
    have h1 : (2 : ℝ) * S.L ≤ (20 + 5 * (R₁ : ℝ)) * (S.L : ℝ) ^ m₁ * S.L := by
      have h2 : (1 : ℝ) ≤ (S.L : ℝ) ^ m₁ := one_le_pow₀ hL1
      have h3 : (2 : ℝ) ≤ (20 + 5 * (R₁ : ℝ)) * (S.L : ℝ) ^ m₁ := by
        calc (2 : ℝ) ≤ (20 + 5 * (R₁ : ℝ)) * 1 := by have : (0 : ℝ) ≤ R₁ := Nat.cast_nonneg _; linarith only [this]
          _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
      exact mul_le_mul_of_nonneg_right h3 (by positivity)
    exact_mod_cast h1.trans hSep
  have hRMℝ : 2 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) := by exact_mod_cast hRM₂
  have hLpow : (4 : ℝ) < (S.L : ℝ) ^ m₁ := by
    have hL' : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
    have h := (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) hL' 2).trans (pow_le_pow_right₀ hL1 hm₁)
    norm_num at h
    linarith only [h]
  have hR₂ : S.L * (20 + 5 * R₁) + 6 ≤ R.L * (20 + 5 * R₁) + 6 := by rw [hSL]
  obtain ⟨hΩT, hΩC, hGrid, hNbd⟩ := retained_support_inner_reblocked_of_spacing S m₁ R₁ (R.L * (20 + 5 * R₁) + 6) (by omega) hm
    (mul_lt_mul_of_pos_right hLpow (a0_pos S)) hR₂ hSep W hW
  have hΩW : Ω ⊆ W := retained_support_inner_subset T m₁ R₁ W
  have hZcol : SupportCollar T (T.ef ⁻¹' W) := retained_support_test_collar T m₁ (R.L * (20 + 5 * R₁) + 6) hW (by
    have := Nat.mul_le_mul_left R.L (show 1 ≤ 20 + 5 * R₁ by omega); omega)
  -- the two fields and the glued field
  set Y := supportedConfigValue T (T.ef ⁻¹' W) X with hYdef
  have hFg : LatticeKappa.IsGField G F := supportedConfigValue_isGField T G (T.ef ⁻¹' W) U hU.1
  have hYg : LatticeKappa.IsGField G Y := supportedConfigValue_isGField T G (T.ef ⁻¹' W) X hX.1
  have hsubL : ∀ b, b ∈ retainedLayerBonds T Ω → b ∈ retainedLayerBonds T (T.ef '' (T.ef ⁻¹' W)) := fun b hb => by
    rw [image_preimage_eq_inter_range]
    exact ⟨⟨hΩW hb.1, TL_subset_range_ef T _ b.2.2.1⟩, hΩW hb.2, TL_subset_range_ef T _ (T.bend_mem b.2.2.1 _)⟩
  have hclose : ∀ i y, y ∈ bondsOf (T.ef ⁻¹' W) i → y ∉ T.toDomSeq.Ω 1 → y + unit _ i ∉ T.toDomSeq.Ω 1 →
      ‖((Y i y * (F i y)⁻¹ : (Mat)ˣ) : Mat) - 1‖ ≤ α := fun i y hy h1 h2 => by
    have ho : (i, y) ∉ supportInteriorBonds T := fun h => h.elim h1 h2
    have hb : supportZeroBond T i y ho ∈ retainedLayerBonds T (T.ef '' (T.ef ⁻¹' W)) := (support_zero_row_retained T _ rfl).mpr (by
      change (i, initialFine T (supportZeroBond T i y ho)) ∈ supportBondSet T (T.ef ⁻¹' W)
      rw [show initialFine T (supportZeroBond T i y ho) = y from crd_zero_emb T y]
      exact hy)
    have h4 := hD _ hb
    rwa [support_layerData_exterior T Y i y ho, support_layerData_exterior T F i y ho] at h4
  obtain ⟨hVg, hVb⟩ := glueField_bounds hG hΩT hYg hFg hα.le hα.le hX.2 hU.2 hclose
  set V := glueField (S := T) Ω Y F with hVdef
  have hqα : 24 * N * (α + α) = q * α := by rw [hq]; ring
  rw [hqα] at hVb
  have hmono : ∀ {V' : Config N (SequenceAverages.N0 T)} {a b : ℝ}, a ≤ b → RetainedBaseFieldBounds (S := T) hG (T.ef ⁻¹' W) V' a →
      RetainedBaseFieldBounds (S := T) hG (T.ef ⁻¹' W) V' b := fun {V' a b} hab h j hj =>
    ⟨fun i k x hx => ((h j hj).1 i k x hx).trans (mul_le_mul_of_nonneg_right hab (sq_nonneg _)),
      fun i x hx hy hs => ((h j hj).2 i x hx hy hs).trans (div_le_div_of_nonneg_right hab (pow_nonneg (Lattices.sp_pos T.Lpos j).le _))⟩
  have hqα0 : 0 < q * α := by positivity
  have hFb : RetainedBaseFieldBounds (S := T) hG (T.ef ⁻¹' W) F (q * α) := hmono (le_mul_of_one_le_left hα.le hq1) hU.2
  have hF0 : ∀ i x, ¬ (x ∈ T.ef ⁻¹' W ∧ x + unit _ i ∈ T.ef ⁻¹' W) → F i x = 1 := fun i x hx => by
    change supportedConfigValue T (T.ef ⁻¹' W) U i x = 1
    unfold supportedConfigValue
    exact dite_eq_right (show (i, x) ∉ supportBondSet T (T.ef ⁻¹' W) from hx)
  have hcanF : retainedBaseGaugeExtension (S := T) (T.ef ⁻¹' W) F = F := by
    funext i x
    by_cases hx : x ∈ (T.ef ⁻¹' W) ∧ x + unit _ i ∈ (T.ef ⁻¹' W)
    · exact ite_eq_left hx
    · exact (ite_eq_right hx).trans (hF0 i x hx).symm
  have hcanV : retainedBaseGaugeExtension (S := T) (T.ef ⁻¹' W) V = V := by
    funext i x
    by_cases hx : x ∈ (T.ef ⁻¹' W) ∧ x + unit _ i ∈ (T.ef ⁻¹' W)
    · exact ite_eq_left hx
    · have h1 : x ∉ bondsOf (T.ef ⁻¹' Ω) i := fun h => hx ⟨hΩW h.1, hΩW h.2⟩
      refine (ite_eq_right hx).trans ?_
      rw [hVdef, glueField_of_notMem Y F h1]
      exact (hF0 i x hx).symm
  have hcanFS : retainedBaseGaugeExtension (S := S) (T.ef ⁻¹' W) F = F := hcanF
  have hcanVS : retainedBaseGaugeExtension (S := S) (T.ef ⁻¹' W) V = V := hcanV
  obtain ⟨-, -, hInner⟩ := hCrit S hSL hm hSep₆ hTor
  have hLan := (hInner Ω (T.ef ⁻¹' W) hΩT hΩC hGrid hNbd F (q * α) hqα0 k1 (fun i x _ => hFg i x) hFb).2.1 V α hα.le (fun i x _ => hVg i x)
    (hmono (le_mul_of_one_le_left hqα0.le hCpf) hVb) (fun i x _ hx => glueField_of_notMem Y F hx)
    (by rw [hcanFS, hcanVS]; exact glueField_axial hΩT hRM₂ hAx)
    (fun b => by rw [hcanFS, hcanVS, hVdef, glueField_layerData (S := T) (Ω := Ω) hΩT hRM₂ Y F b.property]; exact hD _ (hsubL _ b.property))
    (le_trans (le_of_eq (by rw [hbD]; ring)) k2)
  rw [hcanFS, hcanVS] at hLan
  obtain ⟨u, A, hu, -, hAdm, hAr, hAoff, hMove, -, hReg, -⟩ := hLan
  have hBα : B₂ * (Cpf * (q * α) + α) = B * α := by rw [hB]; ring
  rw [hBα] at hReg
  have hv : ∀ μ x, vectorBlockSpacing T x * ‖A μ x‖ ≤ B * α := fun μ x => by
    by_cases hx : x ∈ bondsOf (T.ef ⁻¹' Ω) μ
    · have h1 := (hReg (T.toDomSeq.sc x) (T.toDomSeq.sc_le x) μ x (T.ef_mem_sc x) hx).1
      rwa [show vectorBlockSpacing T x = sp T.L T.k (T.toDomSeq.sc x) by simp only [vectorBlockSpacing, sp, a0, mul_comm]]
    · rw [hAoff μ x hx, norm_zero, mul_zero]
      positivity
  have hBα0 : 0 ≤ B * α := by positivity
  -- the principal transformation carries `e^{ia₀A}U` to `X` on the bonds of `Ω`
  have hPla : ∀ p : BPt T, 1 ≤ p.val.1 → DeterminingBlockPlaquetteChart T p F α := fun p hp =>
    CoreLean.WalkFamilies.blockCharts_of_supported hG hZcol hRMℝ hα.le hU p hp
  have hLT : (T.L : ℝ) = R.L := hLS
  have hWide := (retained_landau_wide_domain_conditions Ω hΩT).1
  have hnear := hNearby T hSL hRM₂ (nearby_level_size T hm₁ hTor) F α hα.le (by rw [hLT]; exact k4) hFg (T.ef ⁻¹' Ω)
    (by rw [← hcanF]; exact retained_plaquette_admissibility_region (S := T) hG Ω (T.ef ⁻¹' W) hNbd hWide hRMℝ F α hU.2) hPla
  have hAt : landauValueNorm (S := T) (fun _ => 1) (-1) A < t := by
    refine lt_of_le_of_lt (landauValueNorm_le _ _ _ fun μ x => ?_) (lt_of_lt_of_le (by linarith only [hα] : B * α < (B + 1) * α) k6)
    simpa only [landauSiteWeight, one_mul, neg_neg, Real.rpow_one] using hv μ x
  obtain ⟨hwG, -, huniq⟩ := hnear.representative A hAr hAt
  set w := principalAdmissibleTransformation T .mean F (AverageHolo.moveC F (aC T • A)) with hw
  have hVu : ∀ μ x, x ∈ bondsOf (T.ef ⁻¹' Ω) μ → V μ x = (AverageHolo.moveC F (aC T • A)).gauge u μ x := fun μ x hx => by
    have h1 := hMove μ x hx
    change (u x)⁻¹ * V μ x * ((u (x + unit _ μ))⁻¹)⁻¹ = AverageHolo.moveC F (aC T • A) μ x at h1
    change V μ x = u x * AverageHolo.moveC F (aC T • A) μ x * (u (x + unit _ μ))⁻¹
    rw [← h1, inv_inv, mul_assoc (u x)⁻¹, mul_inv_cancel_left, mul_inv_cancel_right]
  have hch := huniq u hu hAdm (retained_support_axial_congr (T.ef ⁻¹' Ω) hΩC hRM₂ F F V _ rfl (funext fun b => hVu b.val.1 b.val.2 b.property)
    (glueField_axial hΩT hRM₂ hAx))
  have hBC : B * α ≤ (B + Cw * (R.L * B) + 1) * α := by
    have h3 : 0 ≤ Cw * (R.L * B) * α := by positivity
    linarith only [h3, hα]
  refine ⟨A, w, hAr, hwG, fun x => ?_, fun μ x => (hv μ x).trans hBC, fun j hj μ x hx hxb => ⟨fun ν => ((hReg j hj μ x hx hxb).2.1 ν).trans hBC,
    (hReg j hj μ x hx hxb).2.2.1.trans hBC⟩, fun μ x hx => ?_⟩
  · have hxp := mem_determiningBlockOfFine T x
    have hη : (0 : ℝ) ≤ R.L * (B * α) := by positivity
    have hηr : R.L * (B * α) ≤ rw / 2 := le_trans (by linarith only [hα]) k5
    have hw0 : principalAdmissibleTransformation T .mean F (AverageHolo.moveC F (aC T • (0 : Form1 N (SequenceAverages.N0 T)))) = fun _ => 1 := by
      rw [smul_zero, AverageHolo.moveC_zero, principalAdmissibleTransformation_self]
    obtain ⟨h1, -⟩ := hTwo T (show (T.L - 1) / 2 = (R.L - 1) / 2 by rw [show T.L = R.L from hSL]) F α hα.le (by rw [hLT]; exact k3) hFg hPla
      (determiningBlockOfFine T x) 0 A (R.L * (B * α)) hη (fun i z hz _ => by
        have h2 : sp T.L T.k (determiningBlockOfFine T x).val.1 * ‖A i z‖ ≤ R.L * (B * α) := by
          rw [← RetainedGauge.determiningBlock_local_spacing T _ z hz]
          refine (hv i z).trans (le_mul_of_one_le_left hBα0 ?_)
          rw [← hLT]; exact hL1
        refine ⟨?_, h2.trans hηr, by rwa [sub_zero]⟩
        rw [Pi.zero_apply, Pi.zero_apply, norm_zero, mul_zero]
        positivity) x hxp
    rw [hw0] at h1
    simp only [retainedTwoMovesGauge, _root_.inv_one, mul_one] at h1
    refine h1.trans ?_
    linarith only [hBα0, hα]
  · refine (glueField_of_mem Y F hx).symm.trans ((hVu μ x hx).trans ?_)
    exact (congrFun (congrFun hch μ) x).symm

end CoreLean.RetainedVariational

end
