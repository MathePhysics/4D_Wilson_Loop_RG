module

public import CoreLean.NearConj
public import CoreLean.WilsonLoop.Core.ComparisonAverages

@[expose] public section

/-!
# The form and the transformation between two critical fields of nested sequences

Core (`BALABAN_CORE.tex`), `prop:comparison` with `lem:localised-background`(i)–(iii) for the averages of the base as data: a critical field of a sequence with smaller domains, whose data differ from the
averages of a critical field `U` by `e^{iB}`, is `(e^{ia₀A}U)^w` on its support, with a form `A` with values in `𝔤` and a gauge transformation `w` with values in `G`, both of the size of `B` with a factor
which decays in the distance from the support of `B`.

* `exists_gauged_move_sub_one_le`: the transformation of a gauged move is near `1` where the form is small.
* `exists_comparison_form`: the form, the transformation, and the averages.
-/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages LatticePaths RelativeAverage RetainedGauge RetainedUnit AverageHolo
  PairConcrete RetainedAdmissiblePair WalkLocal RetainedVariational

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "Fine[" S "]" => Site (SequenceAverages.N0 S)
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "Forms[" S "]" => Form1 N (SequenceAverages.N0 S)

local notation "Level[" S "," n "]" => Site (nn (hS S) (SeqDom.mT S) (SeqDom.k S) n)

/-- **The transformation of a gauged move** (Core, `lem:gauged-bound`): if the form `A` is at most `t` in the unit of the layer on the determining block of `x`, the transformation `w` of `(e^{ia₀A}U₀)^w`
is within `C t` of `1` at `x`. -/
theorem exists_gauged_move_sub_one_le [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (hGc : IsClosed G.mats) (h : ℕ) (hh : 1 ≤ h) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (S : SeqDom), hS S = h → 2 * S.L ≤ S.R * S.L ^ S.mM → ∀ (W : Set Fine[S]), SupportCollar S W →
      ∀ (U₀ : Cfg[S]) (α : ℝ), LatticeKappa.IsGField G U₀ → 0 ≤ α → (S.L : ℝ) ^ 2 * α ≤ c → RetainedBaseFieldBounds hG W U₀ α →
      ∀ (A : Forms[S]), (∀ μ x, vectorBlockSpacing S x * ‖A μ x‖ ≤ c) →
      ∀ (x : Fine[S]) (t : ℝ), 0 ≤ t → t ≤ c →
        (∀ ρ z, SmallFieldBlocks.bc S.toDomSeq z = SmallFieldBlocks.bc S.toDomSeq x → vectorBlockSpacing S z * ‖A ρ z‖ ≤ t) →
        ‖((principalAdmissibleTransformation S .mean U₀ (moveC U₀ (aC S • A)) x : GLN) : Mat) - 1‖ ≤ C * t := by
  obtain ⟨c₄, c₄', cSmall, C₁, C₂, hc₄, -, hcS, hC₁, hC₂, -, -, -, hPair⟩ :=
    retained_admissible_pair_small_fields_of_block_charts G hGc h hh one_pos
  set P := pairSizeConstant c₄ C₁ C₂ with hPdef
  have hP0 : 0 < P := lt_of_lt_of_le (by positivity : 0 < 32 * C₁ + 4 * C₂) (le_max_left _ _)
  refine ⟨min (cSmall / 2) (1 / P), 12 * C₁, lt_min (by positivity) (by positivity), by positivity, ?_⟩
  intro S hSh hRM W hW U₀ α hU₀ hα hαc hB A hA x t ht htc hAt
  have h0 : moveC U₀ (aC S • (0 : Forms[S])) = U₀ := by
    funext ρ x
    simp only [moveC, smul_zero, Pi.zero_apply, expU_zero, one_mul]
  have hPA := (hPair S hSh U₀ 0 A α hα (hαc.trans ((min_le_left _ _).trans (by linarith only [hcS]))) hU₀
    (determiningBlockPlaquetteChart_of_support hG hRM hW hα hB) fun ρ x =>
      ⟨by rw [Pi.zero_apply, Pi.zero_apply, norm_zero, mul_zero]; positivity, (hA ρ x).trans (min_le_left _ _)⟩).1
  have hprin : principalAdmissibleTransformation S .mean U₀ (moveC U₀ (aC S • A)) x = pairTransformation S U₀ 0 A x := by
    have h1 := hPA.principal x
    simp only [h0] at h1
    exact h1
  rw [hprin]
  have hC₁t : 0 ≤ C₁ * t := by positivity
  set p := determiningBlockOfFine S x
  have hxp := mem_determiningBlockOfFine S x
  rcases Nat.eq_zero_or_pos p.val.1 with hp | hp
  · rw [hPA.scale_zero p hp x hxp, Units.val_one, sub_self, norm_zero]
    linarith only [hC₁t]
  · obtain ⟨y, -, -, hbc⟩ := determiningBlock_fine_centre S p
    have s1 : admissibleBlockFieldSize S p A ≤ t := admissibleBlockFieldSize_le ht fun ρ z hz _ => by
      rw [← determiningBlock_local_spacing S p z hz]
      exact hAt ρ z ((hbc z hz).trans (hbc x hxp).symm)
    have s2 : admissibleBlockFieldSize S p (0 : Forms[S]) ≤ 0 := admissibleBlockFieldSize_le le_rfl fun ρ z _ _ => by
      rw [Pi.zero_apply, Pi.zero_apply, norm_zero, mul_zero]
    have hPt : P * admissibleBlockFieldSize S p A ≤ 1 := by
      have := (le_div_iff₀ hP0).1 ((s1.trans htc).trans (min_le_right _ _)); linarith only [this]
    obtain ⟨h1, -, -⟩ := hPA.size p hp hPt ((mul_nonpos_of_nonneg_of_nonpos hP0.le s2).trans zero_le_one) x hxp
    exact h1.trans (mul_le_mul_of_nonneg_left s1 (by positivity))

/-- **`prop:comparison` and `lem:localised-background`(i)–(iii), for the averages of the base as data**, in the setting of `exists_comparison_averages`: the critical field `X` of the sequence `T` on the smaller
support is `(e^{ia₀A}U)^w` on the bonds of the support, with `A` in `𝔤` and `w` in `G`. At a site at a weighted distance of at least `d` from the support of `B`, the form with its covariant differences and
`D^*_U D_U A`, in the units of the layer, and `w - 1` are at most `C e^{-½δ d} ‖B‖`; and so is the difference of the averages at a bond whose blocks lie at this distance. -/
theorem exists_comparison_form [NeZero N] (R : SeqDom) {G : GaugeGroup N} (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set GLN)) (mMin : ℕ) :
    ∃ (m₁ R₁ R₂ : ℕ) (a₀ εMax B₃ r δ ϱ C : ℝ), mMin ≤ m₁ ∧ 2 ≤ m₁ ∧ 21 * R.L ≤ R₁ ∧ R.L * (20 + 5 * R₁) + 6 ≤ R₂ ∧
      0 < a₀ ∧ 0 < εMax ∧ 1 ≤ B₃ ∧ 0 < r ∧ 0 < δ ∧ 0 < C ∧
    ∀ (S T : SeqDom), T.L = R.L → (hL : S.L = T.L) → (hk : S.k = T.k) → (hT : S.mT = T.mT) →
      T.mM = m₁ → R₂ ≤ T.R → 10 * T.L ^ T.mM < T.L ^ T.mT → ϱ ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) →
    ∀ (W₁ : Set Fine[S]) (W₀ : Set (Tor (ellT T.L T.mT))), RetainedSupportWideCollar T m₁ R₂ W₀ →
      SupportCollar S W₁ → 2 * S.L ≤ S.R * S.L ^ S.mM →
      (∃ C : Set (Tor (ellT T.L T.mT)), C ⊆ Lat (ellT T.L T.mT) (sM T 0) ∧ W₀ = ⋃ x ∈ C, cell (sM T 0) x) →
    ∀ U : SupportedConfig S W₁ N, SupportedRegularField S hG W₁ U a₀ → SupportedCriticalField S hG W₁ U →
    let e := retained_comparison_lattice_size S T hL hk hT
    let W := T.ef ⁻¹' W₀
    let U' : Cfg[T] := e ▸ supportedConfigValue S W₁ U
    let V₀ := layerData T U'
    (∀ j (x : Fine[S]), T.ef (e ▸ x) ∈ T.Ω j → S.ef x ∈ S.Ω j) →
    (∀ x : Fine[T], x ∈ W → (e.symm ▸ x : Fine[S]) ∈ W₁) →
    ∀ ε : ℝ, 0 ≤ ε → ε ≤ εMax → SupportedRegularData T W V₀ ε →
    ∀ B : LBond T → Mat, (∀ c, B c ∈ G.lie) → ‖B‖ ≤ r →
    ∀ X : SupportedConfig T W N, X ∈ SupportedDataFibre T W (retainedBackgroundMovedData V₀ B) →
      SupportedRegularField T hG W X a₀ → SupportedCriticalField T hG W X →
      InAxialGauge T .mean U' (supportedConfigValue T W X) →
    ∃ (A : Forms[T]) (w : Fine[T] → GLN), (∀ μ x, A μ x ∈ G.lie) ∧ (∀ x, w x ∈ G.carrier) ∧
      (∀ μ x, x ∈ W → x + unit _ μ ∈ W → supportedConfigValue T W X μ x = (moveC U' (aC T • A)).gauge w μ x) ∧
      (∀ (x : Fine[T]) (d : ℝ), 0 ≤ d → (∀ c, B c ≠ 0 → d ≤ T.dF (SmallFieldBlocks.bc T.toDomSeq x) (BlockFormDirichlet.LayerBump.initialFine T c)) →
        (∀ μ, vectorBlockSpacing T x * ‖A μ x‖ ≤ C * (Real.exp (-(δ / 2) * d) * ‖B‖)) ∧
        (∀ i, vectorBlockSpacing T x ^ 2 * ‖retainedBackgroundGradient U' A i x‖ ≤ C * (Real.exp (-(δ / 2) * d) * ‖B‖)) ∧
        (∀ μ, vectorBlockSpacing T x ^ 3 * ‖Ds2 (aC T) U' (D1 (aC T) U' A) μ x‖ ≤ C * (Real.exp (-(δ / 2) * d) * ‖B‖)) ∧
        ‖((w x : GLN) : Mat) - 1‖ ≤ C * (Real.exp (-(δ / 2) * d) * ‖B‖)) ∧
      ∀ (n : ℕ) (p₁ p₂ : BPt T) (μ : Fin 4) (y : Level[T, n]), n ≤ p₁.val.1 → n ≤ p₂.val.1 → twoBlocks T p₁ p₂ ⊆ W →
        (∀ x ∈ blockN T n y, T.ef x ∈ T.Δy p₁.val) → (∀ x ∈ blockN T n (y + unit _ μ), T.ef x ∈ T.Δy p₂.val) →
      ∀ d : ℝ, 0 ≤ d →
        (∀ x ∈ twoBlocks T p₁ p₂, ∀ c, B c ≠ 0 → d ≤ T.dF (SmallFieldBlocks.bc T.toDomSeq x) (BlockFormDirichlet.LayerBump.initialFine T c)) →
        ‖((averaged T (supportedConfigValue T W X) n μ y * (averaged T U' n μ y)⁻¹ : GLN) : Mat) - 1‖ ≤ C * (Real.exp (-(δ / 2) * d) * ‖B‖) := by
  classical
  have hh : 1 ≤ hS R := by
    change 1 ≤ (R.L - 1) / 2
    have := R.three_le_L; omega
  obtain ⟨m₁, R₁, R₂, aV0, εMax, ε', B₃, r, δ, B₆, ϱ, Ctm, hm₁, hm₂, hR₁, hR₂, haV0, -,
      hεMax, -, hB₃, hr, hδ,
    hB₆, -, hCmp⟩ := retained_minimiser_comparison_and_two_moves R hG hGc hconn mMin le_rfl one_pos
  obtain ⟨cV, CV, hcV, hCV, hAvg⟩ := exists_averaged_gauged_move hG hGc (hS R) hh
  obtain ⟨cW, CW, hcW, hCW, hGau⟩ := exists_gauged_move_sub_one_le hG hGc (hS R) hh
  set cA := min cV cW with hcAdef
  have hcA : 0 < cA := lt_min hcV hcW
  obtain ⟨cX, hcX, hAx⟩ := retained_support_axial_chart G hG hGc (hS R) hh
  have hLp : (0 : ℝ) < R.L := by exact_mod_cast R.Lpos
  have hB₃p : 0 < B₃ := zero_lt_one.trans_le hB₃
  set K := 16 * (B₆ + 48 * Real.exp (4 * δ)) * (R.toContSeq).c1 (1 / 2) δ with hK
  have hc1 : 0 < (R.toContSeq).c1 (1 / 2) δ := by
    unfold Summation.ContSeq.c1
    have : (0 : ℝ) < R.toContSeq.L := hLp
    positivity
  have hK0 : 0 < K := by positivity
  set a₀ := min aV0 (min cX cA / (R.L : ℝ) ^ 2) with ha₀
  have ha₀0 : 0 < a₀ := lt_min haV0 (div_pos (lt_min hcX hcA) (by positivity))
  have ha₀c : (R.L : ℝ) ^ 2 * a₀ ≤ min cX cA := by
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < (R.L : ℝ) ^ 2)).1 (min_le_right aV0 (min cX cA / (R.L : ℝ) ^ 2))
    rw [mul_comm]; exact this
  refine ⟨m₁, R₁, R₂, a₀, min εMax (a₀ / B₃), B₃, min r (cA / K), δ, ϱ, (1 + CV + CW) * K, hm₁, hm₂, hR₁, hR₂, ha₀0,
    lt_min hεMax (by positivity), hB₃, lt_min hr (by positivity), hδ, by positivity, ?_⟩
  intro S T hTL hL hk hT hM hRT hLarge hϱ W₁ W₀ hW hW₁ hRM₁ hGrid U hReg hCrit e W U' V₀ hNest hSub ε hε hεMax' hData B hBlie hBr
    X hXdata hXreg hXcrit hXax
  have hhT : hS T = hS R := by unfold hS; rw [hTL]
  obtain ⟨Ω, Z, U₀, hΩ, D, F₀, -, -, hC, -, -, hOrb⟩ := hCmp S T hTL hL hk hT hM hRT hLarge hϱ W₁ W₀
      hW hW₁ hRM₁ hGrid U
    (retained_supported_regularField_mono hG S W₁ U (min_le_left _ _) hReg) hCrit hNest hSub ε hε (hεMax'.trans (min_le_left _ _)) hData
  replace hOrb := hOrb B (hBr.trans (min_le_left _ _)) hBlie
  obtain ⟨hAlie, hwG⟩ := hOrb.2.2
  replace hOrb := hOrb.2.1
  obtain ⟨-, hU'reg, hU₀, hMove⟩ := hC
  subst hU₀
  obtain ⟨-, -, hDecay, hReal⟩ := hMove B (fun c => G.lie_subset_lieC (hBlie c)) (hBr.trans (min_le_left _ _))
  obtain ⟨hCmin, hCax⟩ := hReal hBlie
  have hRgeom : T.L * (20 + 5 * R₁) + 6 ≤ R₂ := by rwa [hTL]
  have hR2 : 2 * T.L ≤ T.R := by
    have : 2 * T.L ≤ T.L * (20 + 5 * R₁) := by rw [Nat.mul_comm 2]; exact Nat.mul_le_mul_left _ (by omega)
    omega
  have hRM : 2 * T.L ≤ T.R * T.L ^ T.mM := hR2.trans (Nat.le_mul_of_pos_right _ (pow_pos T.Lpos _))
  have hcol : SupportCollar T W := fun x z hz hx => by
    by_contra hxW
    refine absurd (hx.trans ?_) (not_le.2 (hW (T.ef x) hxW z hz))
    refine mul_le_mul_of_nonneg_right ?_ (Lattices.sp_pos T.Lpos _).le
    have h1 : 2 ≤ R₂ * T.L ^ m₁ := (by omega : 2 ≤ R₂).trans (Nat.le_mul_of_pos_right _ (pow_pos T.Lpos _))
    exact_mod_cast h1
  have hmT : 2 ≤ T.mT := by
    have h1 : T.L ^ T.mM < T.L ^ T.mT := lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by norm_num)) hLarge
    have h2 := (Nat.pow_lt_pow_iff_right (by have := T.three_le_L; omega)).1 h1
    omega
  -- the base
  have hU'G : LatticeKappa.IsGField G U' := fun i x => by
    have h1 := supportedConfigValue_isGField S G W₁ U hReg.1 i (e.symm ▸ x)
    rwa [← comparison_cast_config_apply e (supportedConfigValue S W₁ U) i x] at h1
  have hαb : B₃ * ε ≤ a₀ := by
    have := (le_div_iff₀ hB₃p).1 (hεMax'.trans (min_le_right _ _)); linarith only [this]
  have hU'reg' := retained_supported_regularField_mono hG T W _ hαb hU'reg
  have hbounds := retained_support_bounds_of_restriction hG T W U' hU'reg'
  have hTc : (T.L : ℝ) ^ 2 * a₀ ≤ min cX cA := by rw [hTL]; exact ha₀c
  -- `X` is the moved field
  set A := retainedSupportMovedForm hG W Ω hΩ U' V₀ D F₀ B with hA
  set Y := moveC U' (aC T • A) with hYdef
  set F := Y.gauge (principalAdmissibleTransformation T .mean U' Y) with hFdef
  set P := supportedConfigValue T W (restrictSupport T W U') with hP
  have hXmin := hOrb.minimum_of_critical X hXdata (retained_supported_regularField_mono hG T W X (min_le_left _ _) hXreg) hXcrit
  have hXX : restrictSupport T W (supportedConfigValue T W X) = X := support_config_restrict T W X
  have hEq : restrictSupport T W (supportedConfigValue T W X) = restrictSupport T W F := by
    refine hOrb.axial_minimum_unique W hcol hRM P (supportedConfigValue T W X) F
      (hAx T hhT hRM W hcol _ a₀ ha₀0.le (hTc.trans (min_le_left _ _)) hU'reg') ?_ ?_ hCmin ?_ ?_
    · rw [hXX]
      exact hAx T hhT hRM W hcol X a₀ ha₀0.le (hTc.trans (min_le_left _ _)) hXreg
    · rw [hXX]; exact hXmin
    · exact retained_support_axial_congr W hcol hRM U' P _ _ (support_config_restrict T W _).symm rfl hXax
    · exact retained_support_axial_congr W hcol hRM U' P _ _ (support_config_restrict T W _).symm rfl hCax
  -- the size of the form
  have hform : ∀ ρ x (s : ℝ), 0 ≤ s → (∀ c, B c ≠ 0 → s ≤ T.dF (SmallFieldBlocks.bc T.toDomSeq x) (BlockFormDirichlet.LayerBump.initialFine T c)) →
      vectorBlockSpacing T x * ‖A ρ x‖ ≤ K * (Real.exp (-(δ / 2) * s) * ‖B‖) ∧ (∀ i, vectorBlockSpacing T x ^ 2 * ‖retainedBackgroundGradient U' A i x‖ ≤ K * (Real.exp (-(δ / 2) * s) * ‖B‖)) ∧
        vectorBlockSpacing T x ^ 3 * ‖Ds2 (aC T) U' (D1 (aC T) U' A) ρ x‖ ≤ K * (Real.exp (-(δ / 2) * s) * ‖B‖) := by
    intro ρ x s hs hsd
    obtain ⟨h1, h2⟩ := hDecay ⟨SmallFieldBlocks.bc T.toDomSeq x, Finset.mem_image.2 ⟨x, Finset.mem_univ _, rfl⟩⟩ x rfl
    have hva : vectorBlockSpacing T x = sp T.L T.k (T.toDomSeq.sc (SmallFieldBlocks.bc T.toDomSeq x)) := by
      rw [SmallFieldBlocks.sc_bc, vectorBlockSpacing]
      simp [sp, a0, mul_comm]
    rw [hva]
    have ha : 0 < sp T.L T.k (T.toDomSeq.sc (SmallFieldBlocks.bc T.toDomSeq x)) := Lattices.sp_pos T.Lpos _
    have h7 : 2 * (B₆ + 48 * Real.exp (4 * δ)) * retainedComparisonMoment T δ (Finset.univ.filter fun c => B c ≠ 0) B
        ⟨SmallFieldBlocks.bc T.toDomSeq x, Finset.mem_image.2 ⟨x, Finset.mem_univ _, rfl⟩⟩ ≤ K * (Real.exp (-(δ / 2) * s) * ‖B‖) := by
      refine h2.trans ?_
      rw [SFBounds.c1_congr hTL, mul_assoc, ← hK]
      refine mul_le_mul_of_nonneg_left ?_ hK0.le
      by_cases hB0 : ∃ c, B c ≠ 0
      · refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (norm_nonneg _)
        have h5 : s ≤ retainedDirectionDistance T (Finset.univ.filter fun c => B c ≠ 0) (SmallFieldBlocks.bc T.toDomSeq x) := by
          obtain ⟨c, hc⟩ := hB0
          refine le_csInf ⟨_, c, by simpa using hc, rfl⟩ ?_
          rintro _ ⟨c', hc', rfl⟩
          exact hsd c' (by simpa using hc')
        have h6 := mul_le_mul_of_nonneg_left h5 (half_pos hδ).le
        linarith only [h6]
      · have h5 : B = 0 := funext fun c => by_contra fun hc => hB0 ⟨c, hc⟩
        rw [h5, norm_zero, mul_zero, mul_zero]
    have p1 := mul_nonneg ha.le (norm_nonneg fun i => A i x)
    have p2 := mul_nonneg (pow_pos ha 2).le (norm_nonneg fun i => retainedBackgroundGradient U' A i x)
    have p3 := mul_nonneg (pow_pos ha 3).le (norm_nonneg fun i => Ds2 (aC T) U' (D1 (aC T) U' A) i x)
    have p4 := mul_nonneg (pow_pos ha 3).le (norm_nonneg fun i => Lap (aC T) U' (A i) x)
    have h8 := h1.trans h7
    refine ⟨(mul_le_mul_of_nonneg_left (norm_le_pi_norm (fun i => A i x) ρ) ha.le).trans ?_, fun i =>
      (mul_le_mul_of_nonneg_left (norm_le_pi_norm (fun i => retainedBackgroundGradient U' A i x) i) (pow_pos ha 2).le).trans ?_,
      (mul_le_mul_of_nonneg_left (norm_le_pi_norm (fun i => Ds2 (aC T) U' (D1 (aC T) U' A) i x) ρ) (pow_pos ha 3).le).trans ?_⟩
    · linarith only [h8, p2, p3, p4]
    · linarith only [h8, p1, p3, p4]
    · linarith only [h8, p1, p2, p4]
  have hsmall : ∀ s : ℝ, 0 ≤ s → K * (Real.exp (-(δ / 2) * s) * ‖B‖) ≤ cA := fun s hs => by
    have h1 : Real.exp (-(δ / 2) * s) ≤ 1 := Real.exp_le_one_iff.2 (by have := mul_nonneg (half_pos hδ).le hs; linarith only [this])
    have h2 := (le_div_iff₀ hK0).1 (hBr.trans (min_le_right _ _))
    have h3 := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg B) h1) hK0.le
    linarith only [h2, h3]
  have hcV' : cA ≤ cV := min_le_left _ _
  have hcW' : cA ≤ cW := min_le_right _ _
  have hAc : ∀ ρ x, vectorBlockSpacing T x * ‖A ρ x‖ ≤ cA := fun ρ x => (hform ρ x 0 le_rfl fun c _ => T.dF_nonneg _ _).1.trans (hsmall 0 le_rfl)
  have hTcA : (T.L : ℝ) ^ 2 * a₀ ≤ cA := hTc.trans (min_le_right _ _)
  -- the constants
  have hE : ∀ s : ℝ, 0 ≤ K * (Real.exp (-(δ / 2) * s) * ‖B‖) := fun s => by positivity
  have k1 : ∀ s : ℝ, K * (Real.exp (-(δ / 2) * s) * ‖B‖) ≤ (1 + CV + CW) * K * (Real.exp (-(δ / 2) * s) * ‖B‖) := fun s => by
    rw [mul_assoc (1 + CV + CW) K]; exact le_mul_of_one_le_left (hE s) (by linarith only [hCV, hCW])
  have k2 : ∀ s : ℝ, CV * (K * (Real.exp (-(δ / 2) * s) * ‖B‖)) ≤ (1 + CV + CW) * K * (Real.exp (-(δ / 2) * s) * ‖B‖) := fun s => by
    rw [mul_assoc (1 + CV + CW) K]; exact mul_le_mul_of_nonneg_right (by linarith only [hCW]) (hE s)
  have k3 : ∀ s : ℝ, CW * (K * (Real.exp (-(δ / 2) * s) * ‖B‖)) ≤ (1 + CV + CW) * K * (Real.exp (-(δ / 2) * s) * ‖B‖) := fun s => by
    rw [mul_assoc (1 + CV + CW) K]; exact mul_le_mul_of_nonneg_right (by linarith only [hCV]) (hE s)
  refine ⟨A, principalAdmissibleTransformation T .mean U' Y, hAlie, hwG, fun μ x h1 h2 => congrFun hEq ⟨(μ, x), h1, h2⟩, fun x d hd hdist => ?_, ?_⟩
  · refine ⟨fun μ => ((hform μ x d hd hdist).1).trans (k1 d), fun i => ((hform 0 x d hd hdist).2.1 i).trans (k1 d), fun μ => ((hform μ x d hd hdist).2.2).trans (k1 d), ?_⟩
    exact (hGau T hhT hRM W hcol U' a₀ hU'G ha₀0.le (hTcA.trans hcW') hbounds A (fun ρ x => (hAc ρ x).trans hcW') x _ (hE d) ((hsmall d hd).trans hcW')
      fun ρ z hz => (hform ρ z d hd (by rw [hz]; exact hdist)).1).trans (k3 d)
  · intro n p₁ p₂ μ y hn₁ hn₂ hQW hy hy' d hd hdist
    have hav : averaged T (supportedConfigValue T W X) n μ y = averaged T F n μ y :=
      averaged_congr_of_blocks T hmT (hn₁.trans p₁.property.1) (Q := twoBlocks T p₁ p₂) (fun x hx => Or.inl (hy x hx))
        (fun x hx => Or.inr (hy' x hx)) fun ρ x h1 h2 => congrFun hEq ⟨(ρ, x), hQW h1, hQW h2⟩
    rw [hav]
    exact (hAvg T hhT hRM W hcol U' a₀ hU'G ha₀0.le (hTcA.trans hcV') hbounds A (fun ρ x => (hAc ρ x).trans hcV') n p₁ p₂ μ y hn₁ hn₂ hQW hy hy' _ (hE d)
      ((hsmall d hd).trans hcV') fun ρ x hx => (hform ρ x d hd (hdist x hx)).1).trans (k2 d)

end CoreLean.WilsonLoop
