module

public import CoreLean.RetainedInteriorAveragesComplete
public import CoreLean.RetainedLandauConstraintDataBound
public import CoreLean.RetainedPlaquetteFieldsReblock
public import CoreLean.WilsonLoop.Core.FirstOrderLandauInduction
public import CoreLean.WilsonLoop.Core.HolderLandauApriori

/-!
# Landau gauge for a field with Hölder continuous curvature

## Main results

* `ParentAveragingChart.of_plaquettes` and `exists_landauPrefixData` give the interior
  averages using only plaquettes, axial gauge and the bounds on the data.
* `exists_landauInductionConstraint` recovers the constraint after a small correction.
* `holder_landau` gives the admissible transformation, the first-order estimates and
  the exact relative average on a wide Dirichlet domain.

## Implementation notes

The correction and the a priori estimate have independent constants. We choose their
common scale and rate before the Hölder exponent. The estimate uses the background
current, so we need no Hölder bound on the background.

## References

* Supplement, `S-lem:holder-landau`, `S-eq:holder-curvature`.
* Core, `C-thm:landau-gauge`, `C-lem:interior-averages`, `C-lem:landau-constraint`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex PairConcrete WalkLocal WalkBridge SFBounds
  RetainedGauge RetainedInteriorAverages RetainedInteriorAveragesTruncation
  RetainedStraddlingRegularity RetainedRegionalRegularAverages

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Cfg[" T "]" => Config N (SequenceAverages.N0 T)

/-- The parent chart of `C-lem:interior-averages` under the plaquette hypothesis of
`S-lem:holder-landau`. Only plaquettes on the preceding region are needed. -/
theorem _root_.CoreLean.RetainedStraddlingRegularity.ParentAveragingChart.of_plaquettes
    (S : SeqDom) (hG : G.LieInput) (U : Cfg[S]) {ε α₀ : ℝ}
    (hRegional : RegionalAveragesAt G (hS S) ε) (hU : PlaquetteRegular S G U α₀)
    (hα₀ : 0 ≤ α₀) (hαε : (S.L : ℝ) ^ 2 * α₀ ≤ ε)
    (hRM : 4 * S.L ≤ S.R * S.L ^ S.mM) : ParentAveragingChart S G U α₀ := by
  refine ⟨hU.1, ?_⟩
  intro j e hje he y μ v hv hdist
  have hj : j < S.k := lt_of_lt_of_le (Nat.lt_of_succ_le hje) he
  refine retained_parent_region_regular_at_scale_of_local_plaquettes S hG U hRegional
    hU.1 hα₀ hαε hj y μ (by omega : j ≤ e - 1) (S.ef ⁻¹' S.Ω (e - 1)) ?_
    (hU.2 _ ((Nat.sub_le _ _).trans he))
  intro x hx
  have hnear := (parentRegionSite_distance S hj μ y x hx).trans
    (mul_le_mul_of_nonneg_left (S.sp_mono hje) (by norm_num))
  have ht := (dist_triangle (S.ef (parentRegionSite S j y x)) (levelPoint S (j + 1) y) v).trans
    (add_le_add hnear hdist)
  exact S.layer_bonds_i_four hRM he hv (by linarith only [ht])

/-- The data radii of `C-lem:interior-averages` in `S-lem:holder-landau`. Both fields
need only plaquette regularity. At full depth we keep the original radius exactly. -/
theorem exists_landauPrefixData (R : SeqDom) (G : GaugeGroup N) (hG : G.LieInput)
    (hGc : IsClosed G.mats) :
    ∃ c K : ℝ, 0 < c ∧ 0 ≤ K ∧ ∀ S : SeqDom, S.L = R.L → 5 * S.L ≤ S.R * S.L ^ S.mM →
    ∀ (U₀ U : Cfg[S]) (α₀ α₁ : ℝ), 0 ≤ α₀ → 0 ≤ α₁ →
      PlaquetteRegular S G U₀ α₀ → PlaquetteRegular S G U α₀ → InAxialGauge S .mean U₀ U →
      (∀ c : LBond S, ‖((layerData S U c * (layerData S U₀ c)⁻¹ : Matˣ) : Mat) - 1‖ ≤ α₁) →
      α₀ + α₁ ≤ c →
      ∃ α : ℕ → ℝ, α S.k = α₁ ∧ (∀ m, α₁ ≤ α m ∧ α₀ + α m ≤ K * (α₀ + α₁)) ∧
        ∀ m ≤ S.k, ∀ c : LBond (S.truncate m),
          ‖((layerData (S.truncate m) U c * (layerData (S.truncate m) U₀ c)⁻¹ : Matˣ) :
            Mat) - 1‖ ≤ α m := by
  obtain ⟨ε, c₂, cax, ρ, hc₂, hcax, hρ, hRegional, hε, hInterior⟩ :=
    retained_interior_averages_data G hGc (hS R) (one_le_hS R R.three_le_L)
  let L := (R.L : ℝ)
  let K := 2 + 48 * Real.pi * L + 5 * L ^ 2 * (59 * Real.sqrt N)
  have hL : 0 < L := by unfold L; exact_mod_cast R.Lpos
  have hN : 0 < Real.sqrt N := Real.sqrt_pos.2 (by exact_mod_cast NeZero.pos N)
  have hK : 0 ≤ K := by unfold K; positivity
  obtain ⟨d, hd, hax⟩ := exists_pos_mul_lt hcax (2 * L ^ 2 + K)
  refine ⟨min (min c₂ d) (min (ρ / (200 * Real.sqrt N * L ^ 2) / 2)
    (ρ / (24 * Real.pi * L))), K, by positivity, hK, ?_⟩
  intro S hSL hRM U₀ U α₀ α₁ h₀ h₁ hU₀ hU hAx hData hsmall
  simp only [le_min_iff] at hsmall
  obtain ⟨⟨hc, hd'⟩, hp, hr⟩ := hsmall
  have hseq : hS S = hS R := by rw [hS, hS, hSL]
  have hL' : (S.L : ℝ) = L := by rw [hSL]
  have hc' := (le_add_of_nonneg_right h₁).trans hc
  have hbound : (S.L : ℝ) ^ 2 * α₀ ≤ ε := by
    rw [mul_comm, L_eq S, hseq]
    exact (mul_le_mul_of_nonneg_right hc' (sq_nonneg _)).trans hε
  have hRM' : 4 * S.L ≤ S.R * S.L ^ S.mM := by omega
  have hchart := ParentAveragingChart.of_plaquettes S hG U (hseq.symm ▸ hRegional)
    hU h₀ hbound hRM'
  have hchart₀ := ParentAveragingChart.of_plaquettes S hG U₀ (hseq.symm ▸ hRegional)
    hU₀ h₀ hbound hRM'
  let a := interiorRadius S N α₀ α₁
  have hlow : α₁ ≤ a :=
    (le_mul_of_one_le_left h₁ (le_add_of_nonneg_right (by positivity))).trans
      (le_add_of_nonneg_right (by positivity))
  have hhigh : α₀ + a ≤ K * (α₀ + α₁) := by
    have h := add_nonneg (mul_nonneg (show 0 ≤ 1 + 48 * Real.pi * L by positivity) h₀)
      (mul_nonneg (show 0 ≤ 1 + 5 * L ^ 2 * (59 * Real.sqrt N) by positivity) h₁)
    unfold a interiorRadius K
    rw [hL']
    linarith only [h]
  have hI := hInterior S hseq U₀ U α₀ α₁ hRM hchart₀ hchart hAx hData h₀ h₁ hc'
    (by rw [hL']; linarith only [hp, h₁])
    (by rw [hL']; exact (le_add_of_nonneg_left h₀).trans hr)
    (by
      rw [hL']
      have h := (mul_le_mul_of_nonneg_left hd' (by positivity : 0 ≤ 2 * L ^ 2 + K)).trans hax.le
      change 2 * L ^ 2 * α₀ + a ≤ _
      linarith only [h, hhigh, h₀, mul_nonneg (sq_nonneg L) h₁])
  refine ⟨fun m ↦ if m = S.k then α₁ else a, ite_eq_left rfl, fun m ↦ ?_, fun m hm ↦ ?_⟩
  · dsimp only
    split
    · exact ⟨le_rfl, (add_le_add_right hlow _).trans hhigh⟩
    · exact ⟨hlow, hhigh⟩
  · dsimp only
    split
    · subst m
      let close (T : SeqDom) (V₀ V : Cfg[T]) := ∀ c : LBond T,
        ‖((layerData T V c * (layerData T V₀ c)⁻¹ : Matˣ) : Mat) - 1‖ ≤ α₁
      change close (S.truncate S.k) U₀ U
      change close S U₀ U at hData
      convert! hData using 1
      apply Iff.of_eq
      congr 1
      exact S.truncate_full
    · exact hI.truncated m hm

/-- Uniform smallness for the constraint step in `S-lem:holder-landau`.
The row version of `C-lem:landau-constraint` avoids a current bound on `U`. -/
theorem exists_landauInductionConstraint (R : SeqDom) (G : GaugeGroup N)
    (hG : G.LieInput) (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set Matˣ)) :
    ∃ c : ℝ, 0 < c ∧ ∀ S : SeqDom, S.L = R.L → 2 ≤ S.mM → 21 * S.L ≤ S.R →
    ∀ (U₀ U : Cfg[S]) (α₀ α₁ α₂ : ℝ), 0 ≤ α₀ → 0 ≤ α₁ → 0 ≤ α₂ →
      RegularField S hG U₀ α₀ → S.toDomSeq.RegWide G S.mM U₀ α₀ Set.univ →
      PlaquetteRegular S G U α₀ → InAxialGauge S .mean U₀ U →
      (∀ c : LBond S, ‖((layerData S U c * (layerData S U₀ c)⁻¹ : Matˣ) : Mat) - 1‖ ≤ α₁) →
      (S.L : ℝ) ^ S.mM * α₀ ≤ c → α₁ ≤ c → α₂ ≤ c →
      LandauInductionConstraint S G U₀ U α₁ α₂ := by
  have hh := one_le_hS R R.three_le_L
  obtain ⟨ρ, cRep, hρ, hcRep, hRecover⟩ :=
    retained_layerRepresentative_constraint_of_row_plaquettes G hGc (hS R) hh
  obtain ⟨c₀, cR, C, hc₀, hcR, hC, hRows⟩ := gauge_apriori_layer_data G hGc hconn (hS R) hh
  obtain ⟨t, ht, htρ⟩ := exists_pos_mul_lt hρ (R.L : ℝ)
  obtain ⟨d, hd, hdlog⟩ :=
    exists_pos_mul_lt (Real.log_pos (by norm_num : (1 : ℝ) < 2)) (2 * R.L + C)
  refine ⟨min (min c₀ (min ρ cRep)) (min (t / 2) (min cR (min 1 d))), by positivity, ?_⟩
  intro S hSL hm hR U₀ U α₀ α₁ α₂ h₀ h₁ h₂ hU₀ hWide hU hAx hData hM hα₁ hα₂
  have hseq : hS S = hS R := by rw [hS, hS, hSL]
  have hRM : 2 * S.L ≤ S.R * S.L ^ S.mM :=
    (show 2 * S.L ≤ S.R by omega).trans (Nat.le_mul_of_pos_right _ (pow_pos S.Lpos _))
  simp only [le_min_iff] at hM hα₁ hα₂
  obtain ⟨⟨hM₀, hMρ, hMr⟩, -⟩ := hM
  obtain ⟨⟨-, -, hα₁r⟩, -⟩ := hα₁
  obtain ⟨-, ht₂, hR₂, hOne, hd₂⟩ := hα₂
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hαρ := (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL hm) h₀).trans hMρ
  have hαr := (le_mul_of_one_le_left h₀ (one_le_pow₀ hL)).trans hMr
  have hn := hn_of_mM S hm
  obtain ⟨hLocal, hRem⟩ := hRows S hseq hR hn Set.univ (fun _ _ _ _ ↦ Set.mem_univ _)
    U₀ α₀ h₀ hU₀.1 (retained_landau_regWide_restrict Set.univ U₀ α₀ hWide) hM₀
  intro u A hu hA hadm hmove hval
  have hrestore : (AverageHolo.moveC U₀ (aC S • A)).gauge u = U := by
    rw [← hmove]
    simpa only [inv_inv] using RelativeAverage.gauge_gauge_inv U (fun x ↦ (u x)⁻¹)
  have hreal (μ : Fin 4) (x : Site (SequenceAverages.N0 S)) :
      vectorBlockSpacing S x * ‖A μ x‖ < t := by
    simpa only [vectorBlockSpacing, sp, mul_comm] using
      (hval (S.toDomSeq.sc x) (S.toDomSeq.sc_le x) μ x (S.ef_mem_sc x)).trans_lt
        (ht₂.trans_lt (half_lt_self ht))
  have hlog (c : LBond S) : ‖(c.ac : ℂ) • relativeAverage S U₀ A c‖ < Real.log 2 := by
    have hs := gauge_relative_average_scaled_bound S (by exact_mod_cast hRM) h₂ hLocal
      A hval (hRem A α₂ h₂ hR₂ hval) c
    apply hs.trans_lt
    rw [hSL]
    calc
      _ ≤ (2 * R.L + C) * α₂ := by
        rw [add_mul]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (sq_le h₂ hOne) hC)
      _ < _ := (mul_le_mul_of_nonneg_left hd₂ (by positivity)).trans_lt hdlog
  have h := hRecover S hseq hn hRM U₀ α₀ α₁ t h₀ hαρ hαr h₁ hα₁r ht.le
    (by rw [hSL]; exact htρ.le) hU₀.1 (LayerConstraintRowPlaquettes.of_layers S U₀ α₀
      hU₀.plaquetteRegular.2) Set.univ (AdmissibilityPlaquettesOn.of_regular hG S U₀ α₀ hU₀)
    A hreal hA u hu hadm
  dsimp only at h
  rw [hrestore] at h
  obtain ⟨heq, havg, -⟩ := h hU.1 (LayerConstraintRowPlaquettes.of_layers S U α₀ hU.2)
    hAx hData hlog
  refine ⟨heq, fun c ↦ ?_⟩
  simpa only [norm_smul, Complex.norm_real, Real.norm_of_nonneg c.ac_pos.le] using havg c

/-- Increase the loss allowed in the correction of `C-prop:landau-steps`(ii)
to use a common coefficient in the induction of `S-lem:holder-landau`. -/
theorem _root_.CoreLean.RetainedGauge.RetainedLandauCorrectionAt.mono
    {S : SeqDom} {hG : G.LieInput} {ΩD : Set (Tor (ellT S.L S.mT))}
    {U₀ : Cfg[S]} {m : ℕ} {c C C' : ℝ} (h : RetainedLandauCorrectionAt S hG ΩD U₀ m c C)
    (hC : C ≤ C') : RetainedLandauCorrectionAt S hG ΩD U₀ m c C' := by
  intro A u b hb hbc hA hu hreg hadm hax
  obtain ⟨lam, B, hl, hB, hv, hmove, hg, hlb, hdl, hval⟩ := h A u b hb hbc hA hu hreg hadm hax
  have hle := mul_le_mul_of_nonneg_right hC hb
  exact ⟨lam, B, hl, hB, hv, hmove, hg, fun x ↦ (hlb x).trans hle,
    fun μ x ↦ (hdl μ x).trans hle, fun μ x ↦ (hval μ x).trans hle⟩

/-- **The Landau gauge for a field with Hölder continuous curvature**
(`S-lem:holder-landau`). The background requires only its Core regularity.
The thresholds `mW` and `r` are uniform in the exponent, and the exterior contribution
on a wide domain is included in the first-order bounds. -/
theorem holder_landau (R : SeqDom) (G : GaugeGroup N)
    (hG : G.LieInput) (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set Matˣ)) :
    ∃ mW : ℕ, ∃ r : ℝ, 0 < r ∧ ∀ β : ℝ, 0 < β → β < 1 → ∃ c₅ B₂ : ℝ, 0 < c₅ ∧ 0 ≤ B₂ ∧
    ∀ S : SeqDom, S.L = R.L → mW ≤ S.mM → 21 * S.L ≤ S.R →
      10 * S.L ^ S.mM < S.L ^ S.mT →
      (∀ m ≤ S.k, (S.truncate m).toContSeq.r1 (1 / 2) (r / 2) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) →
      32 * Real.log S.L / r ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
    ∀ ΩD : Set (Tor (ellT S.L S.mT)), S.IsWide ΩD →
      (∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R), GridDirichlet S hM hR ΩD) →
    ∀ (U₀ U : Cfg[S]) (α₀ α₁ : ℝ), 0 ≤ α₀ → 0 ≤ α₁ →
      RegularField S hG U₀ α₀ →
      (∀ m ≤ S.k, (S.truncate m).toDomSeq.RegWide G S.mM U₀ α₀ Set.univ) →
      PlaquetteRegular S G U α₀ → HolderCurvature S hG U β α₀ →
      InAxialGauge S .mean U₀ U →
      (∀ c : LBond S, ‖((layerData S U c * (layerData S U₀ c)⁻¹ : Matˣ) : Mat) - 1‖ ≤ α₁) →
      ((S.L : ℝ) ^ S.mM + 1) * α₀ + α₁ ≤ c₅ →
      FirstOrderLandauGaugeAt S hG ΩD U₀ U (B₂ * (α₀ + α₁)) := by
  obtain ⟨mS, rS, cS, CS, _, hmS, hrS, hcS, hCS, -, hSteps⟩ :=
    retained_landau_steps R G hG hGc hconn
  obtain ⟨mA, rA, cA, CA, -, hrA, hcA, -, hApriori⟩ :=
    exists_holderLandauAprioriAt R G hG hGc hconn
  obtain ⟨r₀, hr₀, hInitial⟩ := retained_landau_initial G hG hGc
  obtain ⟨cI, K, hcI, hK, hInterior⟩ := exists_landauPrefixData R G hG hGc
  obtain ⟨cD, hcD, hConstraint⟩ := exists_landauInductionConstraint R G hG hGc hconn
  let r := min rS rA
  have hr : 0 < r := lt_min hrS hrA
  refine ⟨max mS mA, r, hr, fun β hβ hβ₁ ↦ ?_⟩
  obtain ⟨B, hB, hAp⟩ := hApriori β hβ hβ₁
  -- One cutoff for all prefixes, including the quadratic condition in (i').
  let B₂ := max B (18 * Real.pi)
  let C := max CS CA
  have hB₂ : 0 ≤ B₂ := hB.trans (le_max_left _ _)
  have hC : 0 ≤ C := hCS.trans (le_max_left _ _)
  let η := min (min cS cA) (min cD r₀)
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨p, hp, hlin⟩ := exists_pos_mul_lt hη (max 1 (max B₂ (C * B₂)) * K)
  obtain ⟨q, hq, hquad⟩ := exists_pos_mul_lt (one_pos : (0 : ℝ) < 1)
    (C * (1 + C * B₂ * K) * (C * B₂ * K))
  refine ⟨min (min η cI) (min p q), B₂, by positivity, hB₂, ?_⟩
  intro S hSL hm hR hTor hSum hLog ΩD hWide hGrid U₀ U α₀ α₁ h₀ h₁ hU₀ hReg hU hH hAx hData hSize
  obtain ⟨hms, hma⟩ := max_le_iff.mp hm
  have hMη := (le_add_of_nonneg_right h₁).trans <|
    hSize.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hε := (add_le_add_left (le_mul_of_one_le_left h₀
    (le_add_of_nonneg_left (by positivity : 0 ≤ (S.L : ℝ) ^ S.mM))) α₁).trans hSize
  simp only [le_min_iff] at hε
  obtain ⟨⟨-, hi⟩, hεp, hεq⟩ := hε
  have hRM : 5 * S.L ≤ S.R * S.L ^ S.mM :=
    (show 5 * S.L ≤ S.R by omega).trans (Nat.le_mul_of_pos_right _ (pow_pos S.Lpos _))
  obtain ⟨α, hlast, ha, hdata⟩ :=
    hInterior S hSL hRM U₀ U α₀ α₁ h₀ h₁ hU₀.plaquetteRegular hU hAx hData hi
  have hbudget (m : ℕ) :=
    landau_induction_budgets (c := η) h₀ h₁ (h₁.trans (ha (m - 1)).1) (ha m).1 hK hB₂ hC
      (ha (m - 1)).2 (ha m).2
      (by rw [← mul_assoc]; exact (mul_le_mul_of_nonneg_left hεp (by positivity)).trans hlin.le)
      ((mul_le_mul_of_nonneg_left hεq (by positivity)).trans hquad.le)
  -- Both estimates apply at the common rate, with the same background on each prefix.
  have hsum (m : ℕ) (hm : m ≤ S.k) {δ : ℝ} (hδ : r ≤ δ) :
      (S.truncate m).toContSeq.r1 (1 / 2) (δ / 2) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) :=
    (WalkFamilies.r1_anti _ (by norm_num) (by positivity) (by gcongr)).trans (hSum m hm)
  have hlog {δ : ℝ} (hδ : r ≤ δ) :
      32 * Real.log S.L / δ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) :=
    (div_le_div_of_nonneg_left (mul_nonneg (by norm_num)
      (Real.log_nonneg (by exact_mod_cast S.Lpos))) hr hδ).trans hLog
  have hw := RetainedVariational.plaquette_wide_truncate S ΩD hWide
  have hreg (m : ℕ) (hm : m ≤ S.k) :=
    retained_landau_regWide_restrict (S := S.truncate m) ΩD U₀ α₀ (hReg m hm)
  have hs (m : ℕ) (hm : m ≤ S.k) :=
    hSteps S hSL hms hR hTor m hm (hsum m hm (min_le_left _ _)) (hlog (min_le_left _ _))
      ΩD (hw m) (retainedFluctuation_wideDom_of_isWide (hw m)) (fun a b ↦ hGrid a b)
      U₀ α₀ h₀ (regularField_truncate S hG U₀ hU₀ m) (hreg m hm)
      (hMη.trans ((min_le_left _ _).trans (min_le_left _ _)))
  let P (m : ℕ) (V : Cfg[S]) := PlaquetteRegular (S.truncate m) G V α₀ ∧
    HolderCurvature (S.truncate m) hG V β α₀
  obtain ⟨ha₀, -, -, ha₀c, -⟩ := hbudget 0
  have hbase := hInitial S ΩD U₀ U (α 0) (retainedFluctuation_wideDom_of_isWide (hw 0))
    (hs 0 (Nat.zero_le _)).1 hU₀.1 hU.1 ha₀
    (ha₀c.trans ((min_le_right _ _).trans (min_le_right _ _)))
    (hdata 0 (Nat.zero_le _))
  rw [← hlast]
  refine firstOrderLandauGaugeAt_of_prefixes (c := cS) (C := C) α (fun m ↦ B₂ * (α₀ + α m))
    P (hbase.firstOrder.mono (mul_le_mul (le_max_right _ _) (le_add_of_nonneg_left h₀)
      ha₀ hB₂)) ?_ (fun m hm hp ↦ ((hs m hm).2.2 hp).mono (le_max_left _ _))
    (fun m _ _ ↦ axialGauge_truncate S .mean U₀ U hAx m) ?_ ?_ ?_
  · intro m _ _
    obtain ⟨-, hb, hbc, -⟩ := hbudget m
    exact ⟨hb, hbc.trans ((min_le_left _ _).trans (min_le_left _ _))⟩
  · intro m hm _
    obtain ⟨ha₁, hb, -, ha₁c, ha₂c, -⟩ := hbudget m
    have hd : η ≤ cD := (min_le_right _ _).trans (min_le_left _ _)
    exact hConstraint (S.truncate m) hSL (hmS.trans hms) hR U₀ U α₀ (α m) _ h₀ ha₁
      (mul_nonneg hC hb) (regularField_truncate S hG U₀ hU₀ m) (hReg m hm) (hU.truncate m)
      (axialGauge_truncate S .mean U₀ U hAx m) (hdata m hm)
      ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) h₀).trans (hMη.trans hd))
      (ha₁c.trans hd) (ha₂c.trans hd)
  · exact fun m _ _ u hu ↦
      ⟨(hU.truncate m).gauge hu, (HolderCurvature.truncate hH hβ.le m).gauge hu⟩
  · intro m hm _ A hA hP hg hv havg
    obtain ⟨ha₁, hb, -, ha₁c, ha₂c, hq'⟩ := hbudget m
    have hc : η ≤ cA := (min_le_left _ _).trans (min_le_right _ _)
    have hap := hAp (S.truncate m) hSL hma hR hTor (hsum m hm (min_le_right _ _))
      (hlog (min_le_right _ _)) ΩD (hw m) (fun a b ↦ hGrid a b) U₀ α₀ h₀
      (regularField_truncate S hG U₀ hU₀ m) (hreg m hm) (hMη.trans hc)
    apply FirstOrderRegionalBounds.mono (hap A _ _ ha₁ (mul_nonneg hC hb)
      (ha₁c.trans hc) (ha₂c.trans hc) hA hP hg hv havg ?_)
    · exact mul_le_mul_of_nonneg_right (le_max_left _ _) (add_nonneg h₀ ha₁)
    · exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right CS CA)
        (add_nonneg h₀ (mul_nonneg hC hb))) (mul_nonneg hC hb)).trans hq'

end CoreLean.WilsonLoop
