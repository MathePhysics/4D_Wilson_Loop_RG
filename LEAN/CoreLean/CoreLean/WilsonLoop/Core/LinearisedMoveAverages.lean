module

public import CoreLean.WilsonLoop.Core.StationaryTest
public import CoreLean.WilsonLoop.Core.MinimiserComparisonDefs
public import CoreLean.WilsonLoop.GaugeGroup.LieSubspace

/-!
# The averages of the linearised move

Let `U(B) = (e^{ia₀φ(B)}U₀)^{w(B)}` be a family of moves of a field `U₀` with the data `e^{iB}V₀`,
as in `prop:comparison`(ii), (iii).  The first order `K = Dφ(0)[b]` of the forms has averages: the
relative average of `φ(B)` is the constraint field of the data `e^{iB}V₀` relative to `V₀`, and
`Q(U₀)` is its derivative at `0`.  The constraint field at a bond `c` of the layers reads the rows
at `c` and at the bonds in the blocks of the end of `c` outside its layer.  So `(Q(U₀)K)(c) = 0`
where these rows vanish.

## Main statements

* `CoreLean.RetainedVariational.exists_hasDerivAt_constraintField`: the averages of the linearised
  move are the first order of the constraint field.
* `CoreLean.RetainedVariational.exists_Qseq_fderiv_eq_zero`: the averages of the linearised move
  vanish at the bonds of the layers which read no row.

## Implementation notes

* The gauge transformations `w(B)` do not enter the first order of the forms, although the data are
  those of the gauged field: the identity of the relative average and the constraint field holds for
  every admissible representative.
* For rows of `𝔤` the identity is that of the real chart; the first order is complex linear in the
  rows, so the statement for rows of `𝔤^c = 𝔤 ⊕ i𝔤` follows.

## References

* Core, `prop:comparison`(ii), `lem:landau-constraint`(i), `eq:constraint-field`,
  `prop:relative-average-order`(i), `prop:wilson-local-complex`, Step A.
-/

@[expose] public section

open Filter
open scoped Topology ComplexStarModule Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.RetainedVariational

open Lattices SequenceIndex SequenceAverages RetainedGauge PairConcrete WalkLocal
  BlockFormDirichlet SFBounds

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "logM" => fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ ↦ LogM (W : Matrix (Fin N) (Fin N) ℂ)

/-- The bonds of the layers in a set of the torus are those in its fine sites. -/
theorem retainedLayerBonds_image_preimage (S : SeqDom) (X : Set (Tor (ellT S.L S.mT))) :
    retainedLayerBonds S (S.ef '' (S.ef ⁻¹' X)) = retainedLayerBonds S X := by
  have h {j : ℕ} {y : Tor (ellT S.L S.mT)} (hy : y ∈ S.TL j) :
      y ∈ S.ef '' (S.ef ⁻¹' X) ↔ y ∈ X := by
    refine ⟨fun h ↦ Set.image_preimage_subset _ _ h, fun h ↦ ?_⟩
    have hyx := BlockFormDirichlet.LayerBump.ef_crd0 S (T_zero_of_mem S hy)
    exact ⟨_, Set.mem_preimage.2 (hyx.symm ▸ h), hyx⟩
  exact Set.ext fun c ↦ and_congr (h c.2.2.1) (h (S.bend_mem c.2.2.1 _))

/-- **The averages of the linearised move are the first order of the constraint field** (Core,
`thm:background-field`(i), `eq:constraint-field`): there is a number `ε > 0`, depending on `L` and
`G` only, with the following property.  Let `U` be a field with values in `G` on the fine sites
`W` of a set `X` of the torus which contains the points within `5a₁` of `Ω₁`, with plaquettes at
most `α (a₀/a_j)²` in `Ω_j`, `L²α ≤ ε`.  Let `(φ, w)` be a family of moves of `U` on the polydisc of
a radius `r > 0` with the data `e^{iB}V₀` at the bonds of the layers in `W`, with `φ(B)` in `𝔤` for
rows `B` of `𝔤`.  Then

`d/dt 𝔟(e^{itb}V, V)(c)|_{t=0} = (Q(U) Dφ(0)[b])(c)`

for the averages `V` of `U`, the rows `b` of `𝔤`, and the bonds `c` of the layers in `W`. -/
theorem exists_hasDerivAt_constraintField (hG : G.LieInput) (hGc : IsClosed G.mats) {L : ℕ}
    (hL : 3 ≤ L) :
    ∃ ε > 0, ∀ S : SeqDom, S.L = L → 2 ≤ S.mM → 2 * S.L ≤ S.R * S.L ^ S.mM →
      ∀ X : Set (Tor (ellT S.L S.mT)), S.IsWide X →
      ∀ W : Set (Site (SequenceAverages.N0 S)), S.ef ⁻¹' X = W →
      ∀ U : SupportedConfig S W N, (∀ b, U b ∈ G.carrier) →
      ∀ α : ℝ, 0 ≤ α → (S.L : ℝ) ^ 2 * α ≤ ε → SupportedChartPlaquettes S W U α →
      ∀ Ω : Set (Tor (ellT S.L S.mT)), ∀ r > 0,
      ∀ (φ : (LBond S → Mat) → Form1 N (SequenceAverages.N0 S))
        (w : (LBond S → Mat) → Site (SequenceAverages.N0 S) → GLN),
      IsLandauMoveFamilyOn S hG Ω (supportedConfigValue S W U) r φ w →
      (∀ B ∈ rowPolydisc G (LBond S) r, ∀ μ x, φ B μ x ∈ G.lie) →
      ∀ V₀ : LBond S → GLN,
      (∀ B ∈ rowPolydiscC G (LBond S) r, ∀ c ∈ retainedLayerBonds S (S.ef '' W),
        layerData S ((AverageHolo.moveC (supportedConfigValue S W U) (aC S • φ B)).gauge (w B)) c =
          retainedBackgroundMovedData V₀ B c) →
      ∀ b : LBond S → Mat, (∀ c, b c ∈ G.lie) → ∀ c ∈ retainedLayerBonds S (S.ef '' W),
      HasDerivAt (fun t : ℝ ↦ constraintField S .mean
          (retainedBackgroundMovedData (layerData S (supportedConfigValue S W U)) (t • b))
          (layerData S (supportedConfigValue S W U)) c)
        (Qseq S (fun _ ↦ True) logM (supportedConfigValue S W U) (fderiv ℂ φ 0 b) c) 0 := by
  classical
  have hh : 1 ≤ (L - 1) / 2 := by omega
  obtain ⟨δ₁, hδ₁, hChart⟩ :=
    retained_layerConstraintChart_of_positive_row_plaquettes G hGc ((L - 1) / 2) hh
  obtain ⟨δ₂, hδ₂, hDom⟩ :=
    admissibleFactors_and_domains_of_real_of_local_plaquettes G hGc ((L - 1) / 2) hh
  obtain ⟨δ₃, hδ₃, hRows⟩ :=
    retained_relativeAverage_rows_at_zero_of_row_plaquettes G hGc ((L - 1) / 2) hh
  refine ⟨min δ₁ (min δ₂ δ₃), by positivity, ?_⟩
  intro S hSL hmM hRM X hWide W hWeq U hU α hα hαε hP Ω r hr φ w hφ hφlie V₀ hdata b hb c hc
  obtain rfl : S.L = L := hSL
  have hS : hS S = (S.L - 1) / 2 := rfl
  have hUG := supportedConfigValue_isGField S G W U hU
  have hWX : retainedLayerBonds S (S.ef '' W) = retainedLayerBonds S X :=
    hWeq ▸ retainedLayerBonds_image_preimage S X
  obtain ⟨hWide', hcol⟩ := retained_landau_wide_domain_conditions _ hWide
  have hcollar : SupportCollar S W := fun x y hy hxy ↦ by
    rw [← hWeq]
    exact hcol y hy _ hxy
  have hn := hn_of_mM S hmM
  have hRM' : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by exact_mod_cast hRM
  have hLpos : (0 : ℝ) < S.L := Nat.cast_pos.2 S.Lpos
  have hrow := support_row_chart_plaquettes S hcollar hRM U hP
  set U₀ := supportedConfigValue S W U with hU₀
  have hadm : AdmissibilityPlaquettesOn S U₀ W α := by
    refine ⟨fun hj y hy z hz ↦ ?_, hP⟩
    rw [← hWeq]
    exact positive_average_region_retained hWide' hRM' hj hy z hz
  -- the relative average near `0`
  obtain ⟨-, hX⟩ := relativeAverage_expansion_at_zero_of_rows S U₀
    (fun c ↦ (hRows S hS hRM U₀ α hα (hαε.trans ((min_le_right _ _).trans (min_le_right _ _))) hUG
      c (hrow c)).1)
    fun c ↦ (hRows S hS hRM U₀ α hα (hαε.trans ((min_le_right _ _).trans (min_le_right _ _))) hUG
      c (hrow c)).2
  have h0C := zero_mem_rowPolydiscC (G := G) (ι := LBond S) hr.le
  have han := hφ.analyticOnNhd 0 h0C
  -- the identity with the constraint field for small rows of `𝔤`
  have hid : ∀ᶠ B in 𝓝 (0 : LBond S → Mat), (∀ c, B c ∈ G.lie) →
      relativeAverage S U₀ (φ B) c = constraintField S .mean
        (layerData S ((AverageHolo.moveC U₀ (aC S • φ B)).gauge (w B))) (layerData S U₀) c := by
    set t : ℝ := min δ₁ (min δ₂ δ₃) / S.L with ht
    have ht0 : 0 < t := by positivity
    have hLt : (S.L : ℝ) * t = min δ₁ (min δ₂ δ₃) := by rw [ht]; field_simp
    have hsmall : ∀ᶠ B in 𝓝 (0 : LBond S → Mat), ∀ μ x,
        vectorBlockSpacing S x * ‖φ B μ x‖ < t := by
      refine eventually_all.2 fun μ ↦ eventually_all.2 fun x ↦ ?_
      have h1 : ContinuousAt (fun B ↦ vectorBlockSpacing S x * ‖φ B μ x‖) 0 :=
        ((continuousAt_pi.1 (continuousAt_pi.1 han.continuousAt μ) x).norm).const_mul _
      refine h1.eventually_lt continuousAt_const ?_
      simpa [hφ.map_zero] using ht0
    have hlog : ∀ᶠ B in 𝓝 (0 : LBond S → Mat),
        ‖(c.ac : ℂ) • relativeAverage S U₀ (φ B) c‖ < Real.log 2 := by
      have h1 : ContinuousAt (fun B ↦ relativeAverage S U₀ (φ B)) 0 :=
        ContinuousAt.comp (g := relativeAverage S U₀) (f := φ)
          (by rw [hφ.map_zero]; exact hX.continuousAt) han.continuousAt
      have h2 : ContinuousAt (fun B ↦ ‖(c.ac : ℂ) • relativeAverage S U₀ (φ B) c‖) 0 :=
        ((continuousAt_pi.1 h1 c).const_smul (c.ac : ℂ)).norm
      refine h2.eventually_lt continuousAt_const ?_
      simpa [hφ.map_zero, relativeAverage_zero] using Real.log_pos one_lt_two
    filter_upwards [hsmall, hlog, eventually_mem_rowPolydisc (G := G) (ι := LBond S) hr]
      with B h1 h2 h3 hB
    have hBr := h3 hB
    have hBC := rowPolydisc_subset_rowPolydiscC hBr
    obtain ⟨base, hbase, hlev⟩ := hChart S hS (fun l _ ↦ hn l) hRM U₀ α t hα
      (hαε.trans (min_le_left _ _)) hUG ht0.le (hLt.le.trans (min_le_left _ _)) (φ B) h1 c
      fun _ ↦ hrow c
    exact (retained_layerConstraintIdentityAt_of_chart S G U₀ (φ B) (w B) c base hRM
      (fun l _ ↦ hn l) (hφ.admissible B hBr) (hφ.inAxialGauge B hBC)
      ((hDom S hS hn hRM' U₀ α t hα (hαε.trans ((min_le_right _ _).trans (min_le_left _ _))) hUG W
        hadm ht0.le (hLt.le.trans ((min_le_right _ _).trans (min_le_left _ _))) (φ B) h1
        (hφlie B hBr)).2 (w B) (hφ.gauge_mem_carrier B hBr)) hbase hlev).2 h2
  have hline : Tendsto (fun t : ℝ ↦ t • b) (𝓝 0) (𝓝 0) := by
    have : Continuous fun t : ℝ ↦ t • b := by fun_prop
    simpa using this.tendsto 0
  have htb : ∀ (t : ℝ) c, (t • b) c ∈ G.lie := fun t c ↦ G.smul_mem_lie (hb c) t
  have hV : ∀ c' ∈ retainedLayerBonds S (S.ef '' W), layerData S U₀ c' = V₀ c' := fun c' hc' ↦ by
    have h := hdata 0 h0C c' hc'
    have h1 : (AverageHolo.moveC U₀ (aC S • φ 0)).gauge (w 0) = U₀ := by
      funext μ x
      refine Units.ext ?_
      simp [hφ.map_zero, hφ.gauge_zero, Config.gauge, AverageHolo.moveC]
    rw [h1] at h
    exact h.trans (by simp [retainedBackgroundMovedData])
  have hcongr : (fun t : ℝ ↦ constraintField S .mean
      (retainedBackgroundMovedData (layerData S U₀) (t • b)) (layerData S U₀) c) =ᶠ[𝓝 0]
      fun t : ℝ ↦ relativeAverage S U₀ (φ (t • b)) c := by
    filter_upwards [hline.eventually hid,
      hline.eventually (eventually_mem_rowPolydisc (G := G) (ι := LBond S) hr)] with t h1 h2
    rw [h1 (htb t)]
    refine critical_regular_constraint_local S _ _ _ c fun c' hc' ↦ ?_
    have hc'W := hWX.ge (retained_support_constraint_reads_inside _ hWide hRM c c' (hWX.le hc) hc')
    rw [hdata _ (rowPolydisc_subset_rowPolydiscC (h2 (htb t))) c' hc'W]
    simp only [retainedBackgroundMovedData, hV c' hc'W]
  have hd : HasDerivAt (fun t : ℝ ↦ relativeAverage S U₀ (φ (t • b)))
      (Qseq S (fun _ ↦ True) logM U₀ (fderiv ℂ φ 0 b)) 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ t • b) b 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const b
    have h2 := han.differentiableAt.hasFDerivAt.restrictScalars ℝ
    have h3 : HasDerivAt (fun t : ℝ ↦ φ (t • b)) (fderiv ℂ φ 0 b) 0 :=
      HasFDerivAt.comp_hasDerivAt (l := φ) (l' := (fderiv ℂ φ 0).restrictScalars ℝ)
        (f := fun t : ℝ ↦ t • b) (0 : ℝ)
        (by rw [zero_smul]; exact h2) h1
    exact HasFDerivAt.comp_hasDerivAt (l := relativeAverage S U₀)
      (f := fun t : ℝ ↦ φ (t • b)) (0 : ℝ)
      (by rw [zero_smul, hφ.map_zero]; exact hX.restrictScalars ℝ) h3
  exact (hasDerivAt_pi.1 hd c).congr_of_eventuallyEq hcongr

/-- **The averages of the linearised move vanish where the rows vanish** (Core,
`prop:comparison`(ii) with `eq:constraint-field`): there is a number `ε > 0`, depending on `L` and
`G` only, with the following property.  Let `U` be a field with values in `G` on the fine sites
`W` of a set `X` of the torus which contains the points within `5a₁` of `Ω₁`, with plaquettes at
most `α (a₀/a_j)²` in `Ω_j`, `L²α ≤ ε`.  Let `(φ, w)` be a family of moves of `U` on the polydisc of
a radius `r > 0` with the data `e^{iB}V₀` at the bonds of the layers in `W`, with `φ(B)` in `𝔤` for
rows `B` of `𝔤`.  Then

`Q(U) Dφ(0)[b] = 0` at `c`

for the rows `b` of `𝔤^c` and the bonds `c` of the layers in `W` such that `b` vanishes at the bonds
which the constraint field reads at `c`. -/
theorem exists_Qseq_fderiv_eq_zero (hG : G.LieInput) (hGc : IsClosed G.mats) {L : ℕ}
    (hL : 3 ≤ L) :
    ∃ ε > 0, ∀ S : SeqDom, S.L = L → 2 ≤ S.mM → 2 * S.L ≤ S.R * S.L ^ S.mM →
      ∀ X : Set (Tor (ellT S.L S.mT)), S.IsWide X →
      ∀ W : Set (Site (SequenceAverages.N0 S)), S.ef ⁻¹' X = W →
      ∀ U : SupportedConfig S W N, (∀ b, U b ∈ G.carrier) →
      ∀ α : ℝ, 0 ≤ α → (S.L : ℝ) ^ 2 * α ≤ ε → SupportedChartPlaquettes S W U α →
      ∀ Ω : Set (Tor (ellT S.L S.mT)), ∀ r > 0,
      ∀ (φ : (LBond S → Mat) → Form1 N (SequenceAverages.N0 S))
        (w : (LBond S → Mat) → Site (SequenceAverages.N0 S) → GLN),
      IsLandauMoveFamilyOn S hG Ω (supportedConfigValue S W U) r φ w →
      (∀ B ∈ rowPolydisc G (LBond S) r, ∀ μ x, φ B μ x ∈ G.lie) →
      ∀ V₀ : LBond S → GLN,
      (∀ B ∈ rowPolydiscC G (LBond S) r, ∀ c ∈ retainedLayerBonds S (S.ef '' W),
        layerData S ((AverageHolo.moveC (supportedConfigValue S W U) (aC S • φ B)).gauge (w B)) c =
          retainedBackgroundMovedData V₀ B c) →
      ∀ b : LBond S → Mat, (∀ c, b c ∈ G.lieC) → ∀ c ∈ retainedLayerBonds S (S.ef '' W),
      (∀ c', criticalRegularConstraintUses S c c' → b c' = 0) →
      Qseq S (fun _ ↦ True) logM (supportedConfigValue S W U) (fderiv ℂ φ 0 b) c = 0 := by
  obtain ⟨ε, hε, H⟩ := exists_hasDerivAt_constraintField hG hGc hL
  refine ⟨ε, hε, ?_⟩
  intro S hSL hmM hRM X hWide W hWeq U hU α hα hαε hP Ω r hr φ w hφ hφlie V₀ hdata b hb c hc hread
  -- the statement for rows of `𝔤`
  have hreal : ∀ b : LBond S → Mat, (∀ c, b c ∈ G.lie) →
      (∀ c', criticalRegularConstraintUses S c c' → b c' = 0) →
      Qseq S (fun _ ↦ True) logM (supportedConfigValue S W U) (fderiv ℂ φ 0 b) c = 0 := by
    intro b hb hread
    refine (H S hSL hmM hRM X hWide W hWeq U hU α hα hαε hP Ω r hr φ w hφ hφlie V₀ hdata b hb c
      hc).unique ?_
    refine (hasDerivAt_const (0 : ℝ) (constraintField S .mean
      (layerData S (supportedConfigValue S W U)) (layerData S (supportedConfigValue S W U))
        c)).congr_of_eventuallyEq
        (Eventually.of_forall fun t ↦ critical_regular_constraint_local S _ _ _ c fun c' hc' ↦ ?_)
    simp [retainedBackgroundMovedData, hread c' hc']
  -- the complex rows
  have hbdec : b = (fun c ↦ (ℜ (b c) : Mat)) + Complex.I • fun c ↦ (ℑ (b c) : Mat) :=
    funext fun c ↦ (realPart_add_I_smul_imaginaryPart (b c)).symm
  rw [hbdec, map_add, map_smul, map_add, map_smul, Pi.add_apply, Pi.smul_apply,
    hreal _ (fun c ↦ G.realPart_mem_lie (hb c)) fun c' hc' ↦ by simp [hread c' hc'],
    hreal _ (fun c ↦ G.imaginaryPart_mem_lie (hb c)) fun c' hc' ↦ by simp [hread c' hc'], smul_zero,
    add_zero]

end CoreLean.RetainedVariational
