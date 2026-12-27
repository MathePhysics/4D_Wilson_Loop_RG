module

public import CoreLean.WilsonLoop.Core.CascadeRoom
public import CoreLean.WilsonLoop.Core.ChainCollars
public import CoreLean.WilsonLoop.Core.CubeComparison
public import CoreLean.WilsonLoop.Core.StageNewBackground
public import CoreLean.WilsonLoop.Core.StepLayerIncrement
public import CoreLean.WilsonLoop.Core.StepPlaquettes

/-!
# The functions of the cascade at a stage — `prop:preparatory-tests`(i)

Where the factors of the stage `m` do not vanish, `U^{(m)}_{n,X}` is defined and `χ^{(m)}_X = 1`
(Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, `prop:preparatory-tests`(i)).  The first
assertion is a part of `Label.IsSmallOld.StageNewBackground`.  For the second, `U^{(m)}_{n,X}` and
`Û = U^{(m+1)}_{n,X}` are critical for the same sequence, for data which differ on `𝖻(D_j)` only,
`j = h + m`, by a multiple of `δ'_j`.  By `lem:two-minimisers`(ii) the plaquettes of the first
exceed those of the second by a number which decays by `L^{-16}` from a layer to the next
(`eq:preparatory-plaquettes`), and this is at most the room between the thresholds `T_{m+1}(p)` and
`T_m(p)` (`Core/CascadeRoom.lean`).

## Main statements

* `Label.cascadeInterior_subset_minimalDomain`,
  `Label.IsSmallOld.mem_stageLocalSeq_Ω_iff`: in `X^{∼-1}` the localised sequence of a stage has the
  domains of the sequence of the stage.
* `Label.IsSmallOld.le_sc_of_mem_stageFineBonds`: the ends of the bonds of `𝖻(D_j)` lie in
  the domain `j` of the localised sequence.
* `Label.IsSmallOld.StageNewBackground.plaqDev_stageMinimiser_le`: `eq:preparatory-plaquettes`.
* `Label.IsSmallOld.StageNewBackground.cascadeFunction_eq_one`: `χ^{(m)}_X = 1`.

## Implementation notes

* **The comparison** is `MinimiserConstants.TwoMinimisersComparison.stepPlaquettes`, the same
  consequence of `lem:two-minimisers`(ii) as in `lem:step-plaquettes`, with `𝖻(D_j)` for the bonds
  where the data differ.
* **The thresholds.**  The proof uses `ε_{i+1} ≤ 2 ε_i` for `h ≤ i ≤ j` and
  `2560 C_c L² ν ≤ β ε_j`, where `ν` is the bound of the deviation of the data; the Core has
  `ε_j ≤ √2 max {1, (j-i)^{1/2}} ε_i` and the first condition of `eq:preparatory-conditions`.

## References

* Core, `prop:preparatory-tests`(i), `eq:preparatory-plaquettes`, `lem:two-minimisers`(ii),
  `lem:distance`(ii), `def:minimal-sequence`, `def:cascade`.
-/

@[expose] public section

noncomputable section

open Finset
open scoped Matrix.Norms.L2Operator ENNReal

namespace CoreLean.WilsonLoop

open GaugeGroup Blocks

variable {N : ℕ} {G : GaugeGroup N}

/-! ### The decay and the numbers -/

/-- `4^{j-l} λ_{j-i} ≤ 16` for `i ≤ l`, with the decay `λ_{j-i} = L^{-16 max {j-i-2, 0}}` of
`lem:step-plaquettes` (`oldLayerDecay`), for `L ≥ 2` (Core, the proof of
`prop:preparatory-tests`(i), the supremum over `s ≥ 0`). -/
theorem four_pow_mul_oldLayerDecay_le {L : ℕ} (hL : 2 ≤ L) {i l : ℕ} (hil : i ≤ l) (j : ℕ) :
    4 ^ (j - l) * oldLayerDecay L j i ≤ 16 := by
  have hL' : (4 : ℝ) ≤ (L : ℝ) ^ 16 := by
    calc (4 : ℝ) ≤ 2 ^ 16 := by norm_num
      _ ≤ (L : ℝ) ^ 16 := by gcongr; exact_mod_cast hL
  rw [oldLayerDecay, ← div_eq_mul_inv, div_le_iff₀ (by positivity), pow_mul]
  calc (4 : ℝ) ^ (j - l) ≤ 4 ^ (2 + (j - i - 2)) := pow_le_pow_right₀ (by norm_num) (by omega)
    _ = 16 * 4 ^ (j - i - 2) := by rw [pow_add]; norm_num
    _ ≤ 16 * ((L : ℝ) ^ 16) ^ (j - i - 2) := by gcongr

/-- **The change of a plaquette is at most the room** (Core, the proof of
`prop:preparatory-tests`(i)): for `L ≥ 2`, numbers `ε_{q+1} ≤ 2 ε_q` between the layer `l` and the
scale `j`, `2560 c L² ≤ β ε_j`, and a layer `i ≤ l ≤ i + 1`,
`40 c λ_{j-i} (a₀/a_i)² ≤ ¼β 2^{-(j-l)} ε_l (a₀/a_l)²`. -/
theorem CubeSystem.ofReal_le_cascadeNumber {C : CubeSystem} {ε : ℕ → ℝ≥0∞} {β c : ℝ} {i l j : ℕ}
    (hL2 : 2 ≤ C.L) (hc : 0 ≤ c) (hβ : 0 ≤ β) (hil : i ≤ l) (hli : l ≤ i + 1) (hlj : l ≤ j)
    (hε : ∀ q, l ≤ q → q < j → ε (q + 1) ≤ 2 * ε q)
    (hcε : ENNReal.ofReal (2560 * c * (C.L : ℝ) ^ 2) ≤ ENNReal.ofReal β * ε j) :
    ENNReal.ofReal (40 * c * oldLayerDecay C.L j i * (C.spacing 0 / C.spacing i) ^ 2) ≤
      C.cascadeNumber ε (β / 4 * 2⁻¹ ^ (j - l)) l := by
  have hεj : ε j ≤ ENNReal.ofReal (2 ^ (j - l)) * ε l := by
    clear hcε
    induction j, hlj using Nat.le_induction with
    | base => simp
    | succ q hq ih =>
      have hq' := ih (fun q' h₁ h₂ ↦ hε q' h₁ (h₂.trans q.lt_succ_self))
      refine (hε q hq q.lt_succ_self).trans ((mul_le_mul_right hq' 2).trans_eq ?_)
      rw [Nat.succ_sub hq, pow_succ', ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat,
        mul_assoc]
  have hL : (0 : ℝ) < C.L := by exact_mod_cast C.L_pos
  have hdec := oldLayerDecay_nonneg C.L j i
  have hs : (C.spacing 0 / C.spacing i) ^ 2 ≤
      (C.L : ℝ) ^ 2 * (C.spacing 0 / C.spacing l) ^ 2 := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
      (C.toScales.antitone_spacing_div_sq hli) (by positivity))
    have := (C.spacing_pos i).ne'
    simp only [C.spacing_succ]
    field_simp
  calc ENNReal.ofReal (40 * c * oldLayerDecay C.L j i * (C.spacing 0 / C.spacing i) ^ 2)
      ≤ ENNReal.ofReal (2560 * c * (C.L : ℝ) ^ 2 *
          (oldLayerDecay C.L j i * (C.spacing 0 / C.spacing l) ^ 2 / 64)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        calc _ ≤ 40 * c * oldLayerDecay C.L j i *
              ((C.L : ℝ) ^ 2 * (C.spacing 0 / C.spacing l) ^ 2) := by gcongr
          _ = _ := by ring
    _ ≤ ENNReal.ofReal β * (ENNReal.ofReal (2 ^ (j - l)) * ε l) *
          ENNReal.ofReal (oldLayerDecay C.L j i * (C.spacing 0 / C.spacing l) ^ 2 / 64) := by
        rw [ENNReal.ofReal_mul (by positivity)]
        gcongr
        exact hcε.trans (by gcongr)
    _ = ENNReal.ofReal (β * 2 ^ (j - l) * oldLayerDecay C.L j i / 64) * ε l *
          ENNReal.ofReal ((C.spacing 0 / C.spacing l) ^ 2) := by
        rw [mul_div_right_comm, ENNReal.ofReal_mul (by positivity), mul_div_assoc,
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hβ]
        ring
    _ ≤ C.cascadeNumber ε (β / 4 * 2⁻¹ ^ (j - l)) l := by
        rw [cascadeNumber]
        gcongr
        have h2 : (0 : ℝ) < 2 ^ (j - l) := by positivity
        have h := four_pow_mul_oldLayerDecay_le hL2 hil j
        rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow] at h
        rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ h2]
        nlinarith

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n}

/-! ### The localised sequence of a stage near the plaquettes of the cascade -/

section Geometry

variable {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}

/-- **`X^{∼-1}` lies in the domains of the minimal sequence of `X`** (Core, the remark after
`def:minimal-sequence`): its points are at a distance of more than `M R_n a_n` from the complement
of `X`. -/
theorem cascadeInterior_subset_minimalDomain (hL : 28 ≤ C.L)
    {eMc M₁ : ℕ} (hM₁ : M₁ ≤ C.L ^ eMc) (heMc : eMc + 2 ≤ C.eM) {i : ℕ} (hi : i ≤ n) :
    ℓ.cascadeInterior X ⊆
      minimalDomain C.toScales eMc M₁ ((C.pi n ℓ.ord_le).unionSites X) i := by
  intro x hx
  refine C.mem_minimalDomain_of_le_dinf (by omega) hM₁ heMc ℓ.ord_le (fun z hz ↦ ?_)
    (y := x) (by simp) hi
  have h := CubeGrid.distGE_unionSites_shrink (C.r n ℓ.ord_le)
    ((C.r n ℓ.ord_le).inner ((C.pi n ℓ.ord_le).unionSites X)) 1 x hx z
      (mem_compl.2 fun h ↦ hz (CubeGrid.unionSites_inner_subset _ h))
  have hM : C.M * C.L ^ n ≤ (C.r n ℓ.ord_le).side := by
    rw [← C.pi_side ℓ.ord_le]
    exact Nat.le_of_dvd (C.r n ℓ.ord_le).side_pos (C.pi_side_dvd_r _)
  have hM' : 4 * C.L ^ eMc + 2 ≤ C.M := by
    refine le_trans ?_ (Nat.pow_le_pow_right C.L_pos heMc)
    have : 1 ≤ C.L ^ eMc := Nat.one_le_pow _ _ C.L_pos
    rw [pow_add]
    nlinarith [Nat.mul_le_mul hL hL]
  have hpos : 0 < (C.r n ℓ.ord_le).side := (C.r n ℓ.ord_le).side_pos
  have := Nat.mul_le_mul_right (C.L ^ n) hM'
  rw [dinf_comm]
  omega

namespace IsSmallOld

variable (hX : ℓ.IsSmallOld P X)

include hX in
/-- **In `X^{∼-1}` the localised sequence of the stage `m` has the domains of the `m`-th sequence**
(Core, the proof of `prop:preparatory-tests`, "The new background"). -/
theorem mem_stageLocalSeq_Ω_iff (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G) (m : ℕ) {i : ℕ} (hi : i ≤ n)
    {x : Site C.size} (hx : x ∈ ℓ.cascadeInterior X) :
    x ∈ (hX.stageLocalSeq hL 𝔫 m).Ω i ↔ x ∈ ℓ.stageΩ P X m i := by
  simp only [stageLocalSeq, DomainSeq.localisedSeq_Ω, stageSeq_Ω, minimalΩ_of_le hi, mem_inter,
    ℓ.cascadeInterior_subset_minimalDomain hL 𝔫.M₁_le 𝔫.eMc_add_two_le hi hx, and_true]

/-- **The ends of the bonds of `𝖻(D_j)` lie in the domain of the index `j`** of the localised
sequence of the stage `m`, `j = h + m` (Core, `lem:reduced-regions`(iii),
`lem:preparatory-geometry`(iv)). -/
theorem le_sc_of_mem_stageFineBonds (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G) {m : ℕ}
    (hm : P.oldOrder n + m < n) {b : Fin 4 × Site (C.cellNum (P.oldOrder n + m))}
    (hb : b ∈ ℓ.stageFineBonds P X (P.oldOrder n + m) hm)
    {y : Site (C.cellNum (P.oldOrder n + m))} (hy : y ∈ bondEnds b) :
    P.oldOrder n + m ≤ (hX.stageLocalSeq hL 𝔫 m).toDomSeq.sc
      ((C.cells _ (hm.trans_le ℓ.ord_le).le).centre y) := by
  have hb' := (mem_stageFineBonds.1 hb).1
  have hmin := Scales.mem_bondsWithin.1 (hX.bondsMeeting_stageDomain_subset_minimalDomain hL
    𝔫.M₁_le 𝔫.eMc_add_two_le (hm.trans_le ℓ.ord_le).le (Nat.le_add_right _ _) hm le_rfl hb')
  refine ((hX.stageLocalSeq hL 𝔫 m).toDomSeq.mem_iff _ _).1 ((DomainSeq.mem_toDomSeq_Ω _).2 ?_)
  have hy' : y = b.2 ∨ y = b.2 + unit _ b.1 := by simpa [bondEnds] using hy
  simp only [stageLocalSeq, DomainSeq.localisedSeq_Ω, stageSeq_Ω, minimalΩ_of_le hm.le,
    stageΩ_of_le le_rfl, mem_inter]
  refine ⟨?_, minimalDomain_succ_subset _ (by rcases hy' with rfl | rfl; exacts [hmin.1, hmin.2])⟩
  rcases Nat.eq_zero_or_pos (P.oldOrder n + m) with h0 | h1
  · have h : ℓ.reducedΩ P X (P.oldOrder n + m) = univ := by
      rw [reducedΩ_of_le_oldOrder (by omega), h0]
      exact ℓ.toDomainSeq.Ω_zero
    exact h ▸ mem_univ _
  · by_contra hyΩ
    obtain ⟨w, hw, hyw⟩ : ∃ w ∈ ℓ.stageDomain P X (P.oldOrder n + m),
        dinf ((C.cells _ (hm.trans_le ℓ.ord_le).le).centre y) w ≤ C.L ^ (P.oldOrder n + m) := by
      have hd := (C.cells _ (hm.trans_le ℓ.ord_le).le).dinf_centre_add_unit_le b.2 b.1
      have hd' := dinf_comm ((C.cells _ (hm.trans_le ℓ.ord_le).le).centre b.2)
        ((C.cells _ (hm.trans_le ℓ.ord_le).le).centre (b.2 + unit _ b.1))
      rcases Scales.mem_bondsMeeting.1 hb' with hw | hw <;> refine ⟨_, hw, ?_⟩ <;>
        rcases hy' with rfl | rfl
      · exact (dinf_self _).trans_le (Nat.zero_le _)
      · exact hd'.symm.trans_le hd
      · exact hd
      · exact (dinf_self _).trans_le (Nat.zero_le _)
    have hw' := (mem_sdiff.1 (mem_inter.1 hw).2).1
    refine (hX.distGE_reducedΩ hL h1 (hm.trans_le ℓ.ord_le)).notMem_of_dinf_le hw'
      (fun h ↦ mem_compl.1 h (hX.reducedΩ_succ_subset _ hw')) (hyw.trans ?_) (mem_compl.2 hyΩ)
    have : 0 < C.L ^ C.eM := pow_pos C.L_pos _
    nlinarith [pow_pos C.L_pos (P.oldOrder n + m)]

end IsSmallOld

end Geometry

/-! ### The cascade -/

namespace IsSmallOld

variable [CompactSpace G.carrier] [NeZero N] {r : ℝ} {L eMc : ℕ} {K : MinimiserConstants G r L}
  {hr : G.IsLogRadius r} {hG : G.LieInput} {Kd : BackgroundFieldNumbers}
  {Q : LocalisedBackgroundConstants} {Cs cs α ν : ℝ} {𝔫 : StageNumbers C G} {P : ROperationParams}
  {X : Finset (C.pi n ℓ.ord_le).Idx} {hX : ℓ.IsSmallOld P.toOperationParams X} {hL : 28 ≤ C.L}
  {m : ℕ} {hm : P.oldOrder n + m < n} {W : Data G C.toScales}

/-- **The plaquettes of `U^{(m)}_{n,X}` and of `Û`** (Core, `eq:preparatory-plaquettes`): let
`Û = U^{(m+1)}_{n,X}` have the properties `StageNewBackground` with the bounds `α` of its plaquettes
and `ν` of the deviation of the data, small as in `lem:cube-comparison`
(`MinimiserConstants.IsCubeComparisonSmall`).  Then for a plaquette `p` of `X` with corners in the
layers `i` and `i + 1` of the localised sequence of the stage `m`, `j = h + m`,

`|U^{(m)}_{n,X}(∂p) - 1| ≤ |Û(∂p) - 1| + 40 C_c ν L^{-16 max {j-i-2, 0}} (a₀/a_i)²`.

The hypothesis `h` is `lem:two-minimisers`(ii), `hs` says that `C_s`, `c_s` are the numbers of
`cor:axial-straight`, and `32 log L ≤ 27 δ₂ M_c` is a condition on the block size. -/
theorem StageNewBackground.plaqDev_stageMinimiser_le (hU : hX.StageNewBackground hL 𝔫 α ν m hm W)
    (hS : 𝔫.MinimiserSetting K hr hG eMc) (h : K.TwoMinimisersComparison hr hG eMc Kd Q)
    (hδ : 32 * Real.log L ≤ 27 * Q.δ₂ * (L : ℝ) ^ eMc)
    (hs : IsAxialStraightConstants hr hG Cs cs)
    (hsm : K.IsCubeComparisonSmall Kd eMc Q Cs cs α (2 * ν)) {i : ℕ} (hi : i ≤ C.k)
    {p : Site C.size × Fin 4 × Fin 4} (hp : p ∈ plaquettesIn ((C.pi n ℓ.ord_le).unionSites X))
    (hcor : ∀ z ∈ plaqCorners p.1 p.2.1 p.2.2,
      i ≤ (hX.stageLocalSeq hL 𝔫 m).toDomSeq.sc z ∧
        (hX.stageLocalSeq hL 𝔫 m).toDomSeq.sc z ≤ i + 1) :
    (plaqDev ((hX.stageMinimiser hL 𝔫 m W).extend 1) p : ℝ) ≤
      plaqDev (hX.stageNewField hL 𝔫 m hm W) p + 40 * (Q.Cc * ν) *
        oldLayerDecay C.L (P.oldOrder n + m) i * (C.spacing 0 / C.spacing i) ^ 2 := by
  obtain rfl := hS.L_eq
  obtain rfl := hS.r_eq
  obtain rfl := hS.eMc_eq
  have hpX := (mem_plaquettesIn.1 hp).2
  -- `U^{(m)}_{n,X}` is critical for its data
  have H := hS.minimiserHyp_stageLocalSeq hX hL m
  have hcrit := H.minimalOrbit.isCritical_of_isMinimal H.a₁v_nonneg le_rfl hU.isStageRegular
    (H.isMinimal_axialMinimiser 𝔫.𝔱 hU.isStageRegular)
  rw [← hX.stageMinimiser_eq hL 𝔫 H.toMinimiserUniquenessHyp W, hS.a₀v_eq] at hcrit
  have hcrit₁ := hU.isCritical_averages
  rw [hS.a₀v_eq] at hcrit₁
  -- the comparison
  have hν : 0 ≤ ν := by linarith [hsm.ν_nonneg]
  have hCsα : 0 ≤ Cs * α := mul_nonneg (zero_le_one.trans hs.one_le) hsm.α_nonneg
  have hÛ := hU.plaqDev_le i hi p.1 p.2.1 p.2.2 (subset_inter hpX fun z hz ↦
    hX.stageLocalSeq_Ω_subset_succ hL 𝔫 m i
      ((DomainSeq.mem_toDomSeq_Ω _).1 ((DomSeq.mem_iff _ z i).2 (hcor z hz).1)))
  rw [C.le_mul_spacing_zero_div_sq_iff'] at hÛ
  have hÛe : SupportField.extend
      (Data.averages 𝔫.cubeTest.hr (hX.stageNewField hL 𝔫 m hm W)).background
      (SupportField.restrict (hS.stageSupport hX hL m).sites (hX.stageNewField hL 𝔫 m hm W)) =
        hX.stageNewField hL 𝔫 m hm W := SupportField.extend_restrict _
  have key := h.stepPlaquettes hδ rfl (hS.stageSupport hX hL m)
    (K.fits_of_le rfl hS.eMc_le_mT hS.R₂_mul_M₁_le (by norm_num) le_rfl _) le_rfl le_rfl
    hcrit₁ hcrit (hU.isRegularData_averages.mono hsm.le_εStar) (n := P.oldOrder n + m)
    (fun i ↦ {b | (⟨i, b⟩ : C.toScales.Bond) ∈
      ℓ.stageVariableBonds P.toOperationParams X (P.oldOrder n + m) hm})
    (fun q hq b _ hbO y hy ↦ by
      obtain ⟨b, hb', ⟨⟩⟩ := hbO
      exact hX.le_sc_of_mem_stageFineBonds hL 𝔫 hm hb' hy)
    (fun q hq b hb hbO hb₁ hb₂ ↦ hU.apply_eq_averages q hq b hb
      (Scales.mem_bondsWithin.2 ⟨hb₁, hb₂⟩) hbO)
    (C₁₂ := 1) (ε := ν) (by linarith)
    (fun q hq b hb hbO ↦ by
      obtain ⟨b, hb', ⟨⟩⟩ := hbO
      obtain ⟨hb₁, hb₂⟩ := Scales.mem_bondsWithin.1
        (hX.stageFineBonds_subset_bondsWithin _ hm hb')
      rw [one_mul, bondDeviation_comm]
      exact hU.deviationOnLayersLe _ hq _ hb hb₁ hb₂)
    (by linarith [hsm.le_r]) (by linarith [hsm.le_aCirc]) hpX hcor
    ((congrArg (fun V ↦ ((C.L : ℝ) ^ i) ^ 2 * (plaqDev V (p.1, p.2.1, p.2.2) : ℝ)) hÛe).trans_le
      (hÛ.trans hsm.le_twoMinimisersThreshold))
  replace key := key.trans_eq (congrArg (fun V ↦ ((C.L : ℝ) ^ i) ^ 2 * (plaqDev V p : ℝ) +
    40 * Q.Cc * 1 * oldLayerDecay C.L (P.oldOrder n + m) i * ν) hÛe)
  rw [SupportField.plaqDev_extend_congr 1 (hX.stageLocalData hL 𝔫 m W).background _ hp,
    ← sub_le_iff_le_add', C.le_mul_spacing_zero_div_sq_iff', mul_sub]
  exact sub_le_iff_le_add'.2 (key.trans_eq (by ring))

/-- **`χ^{(m)}_X = 1`** (Core, `prop:preparatory-tests`(i)): let `Û = U^{(m+1)}_{n,X}` be as in
`StageNewBackground.plaqDev_stageMinimiser_le`, `ε_{i+1} ≤ 2 ε_i` for `h ≤ i ≤ j`, `j = h + m`, and
`2560 C_c L² ν ≤ β ε_j`.  If `χ^{(m+1)}_X` does not vanish at `V^{(m+1)}`, then `χ^{(m)}_X = 1` at
`V^{(m)}`. -/
theorem StageNewBackground.cascadeFunction_eq_one (hU : hX.StageNewBackground hL 𝔫 α ν m hm W)
    (hS : 𝔫.MinimiserSetting K hr hG eMc) (h : K.TwoMinimisersComparison hr hG eMc Kd Q)
    (hδ : 32 * Real.log L ≤ 27 * Q.δ₂ * (L : ℝ) ^ eMc)
    (hs : IsAxialStraightConstants hr hG Cs cs)
    (hsm : K.IsCubeComparisonSmall Kd eMc Q Cs cs α (2 * ν)) (hκ : 0 < 𝔫.κs)
    (hε : ∀ i, P.oldOrder n ≤ i → i ≤ P.oldOrder n + m → 𝔫.ε (i + 1) ≤ 2 * 𝔫.ε i)
    (hνε : ENNReal.ofReal (2560 * (Q.Cc * ν) * (C.L : ℝ) ^ 2) ≤
      ENNReal.ofReal P.β * 𝔫.ε (P.oldOrder n + m))
    (hχ : hX.cascadeFunction hL 𝔫 (m + 1)
      (ℓ.stageNext P.toOperationParams X 𝔫.cubeTest.hr (P.oldOrder n + m) hm W) ≠ 0) :
    hX.cascadeFunction hL 𝔫 m W = 1 := by
  refine hX.cascadeFunction_eq_one_of_succ_ne_zero hL hκ hm (hε _ (Nat.le_add_right _ _) le_rfl)
    hχ hU.isStageRegular fun p hp _ x hx l h₁ h₂ h₃ h₄ ↦ ?_
  have hpX := (mem_plaquettesIn.1 hp).2
  set D := hX.stageLocalSeq hL 𝔫 m
  have hsc {z : Site C.size} {i : ℕ} : i ≤ D.toDomSeq.sc z ↔ z ∈ D.Ω i :=
    ((D.toDomSeq.mem_iff z i).symm).trans (D.mem_toDomSeq_Ω)
  -- the lowest layer `i` of the corners, `i ≤ l ≤ i + 1`
  obtain ⟨z₀, hz₀, hmin⟩ := exists_min_image (plaqCorners p.1 p.2.1 p.2.2) D.toDomSeq.sc ⟨x, hx⟩
  set i := D.toDomSeq.sc z₀
  have hRM : 1 ≤ D.toDomSeq.RM := by
    rw [DomainSeq.toDomSeq_RM]
    exact_mod_cast Nat.mul_pos (by norm_num) (pow_pos C.L_pos _)
  have hnear {z : Site C.size} (hz : z ∈ plaqCorners p.1 p.2.1 p.2.2) :
      i ≤ D.toDomSeq.sc z ∧ D.toDomSeq.sc z ≤ i + 1 :=
    ⟨hmin z hz, D.toDomSeq.sc_le_succ_of_mem_plaqCorners hRM (mem_plaquettesIn.1 hp).1.ne hz₀ hz⟩
  have hxl : D.toDomSeq.sc x = l := by
    refine le_antisymm (not_lt.1 fun hlt ↦ h₄ ?_) (hsc.2 ?_)
    · exact (hX.mem_stageLocalSeq_Ω_iff hL 𝔫 m (by omega) (hpX hx)).1 (hsc.1 hlt)
    · exact (hX.mem_stageLocalSeq_Ω_iff hL 𝔫 m (by omega) (hpX hx)).2 h₃
  have hil := hxl ▸ hnear hx
  have hik : i ≤ C.k := by have := ℓ.ord_le; omega
  have hν : 0 ≤ ν := by linarith [hsm.ν_nonneg]
  have hp' : p ∈ plaquettesIn ((C.pi n ℓ.ord_le).unionSites X) :=
    mem_plaquettesIn.2 ⟨(mem_plaquettesIn.1 hp).1, hpX.trans (CubeGrid.shrinkSites_subset _ _)⟩
  have key := hU.plaqDev_stageMinimiser_le hS h hδ hs hsm hik hp' fun z hz ↦ hnear hz
  have hroom := CubeSystem.ofReal_le_cascadeNumber (C := C) (ε := 𝔫.ε) (j := P.oldOrder n + m)
    (by omega) (mul_nonneg Q.Cc_nonneg hν) P.β_pos.le hil.1 hil.2 h₂
    (fun q hq hq' ↦ hε q (h₁.trans hq) hq'.le) hνε
  have hÛp : plaqDev (hX.stageNewField hL 𝔫 m hm W) p = plaqDev ((hX.stageMinimiser hL 𝔫 (m + 1)
      (ℓ.stageNext P.toOperationParams X 𝔫.cubeTest.hr (P.oldOrder n + m) hm W)).extend 1) p :=
    SupportField.plaqDev_extend_congr _ 1 _ hp'
  rw [← hÛp]
  refine le_trans ?_ (add_le_add_right hroom _)
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal (p := plaqDev _ p),
    ← ENNReal.ofReal_add (NNReal.coe_nonneg _) (by
      have := oldLayerDecay_nonneg C.L (P.oldOrder n + m) i
      have := mul_nonneg Q.Cc_nonneg hν
      positivity)]
  exact ENNReal.ofReal_le_ofReal key

end IsSmallOld

end Label

end CoreLean.WilsonLoop
