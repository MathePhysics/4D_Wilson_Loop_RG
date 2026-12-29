module

public import CoreLean.WilsonLoop.Core.CubeComparison
public import CoreLean.WilsonLoop.Core.StepFieldLocality
public import CoreLean.WilsonLoop.Core.StepRegionDistance
public import CoreLean.WilsonLoop.Core.TwoAverages

/-!
# The averages of the minimiser of a cube — `lem:cube-comparison` with `lem:two-averages`

In the setting of `lem:cube-comparison` the minimiser `U_{i,□}(V)` of a cube `□` of `𝗌_i`,
`i = n + 1`, and a critical configuration `Û` with `V = e^{iB} M^i(Û)` in `□^{∼4}` have data which
differ by `B` on the top layer and by a field of the size of the plaquettes of `Û` on the lower
layers.  The lower layers are at the weighted distance `M₂ R_i` from the bonds `(□^{∼2})^*` of the
deviation test, so by `lem:two-averages` the averages of order `n` of the two configurations are
near each other there (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, the proof of
`prop:preparatory-tests`(v), `eq:preparatory-eta1`, where `B = 0`).

## Main statements

* `MinimiserConstants.TwoAveragesComparison.bondDeviation_le_of_cubeComparison`: the bound of the
  deviation of the two averages at the bonds `(□^{∼2})^*`.
* `MinimiserConstants.CubeComparison.exists_isTwoMinimisersSetting`: the two configurations are in
  the setting of `lem:two-minimisers`(ii).

## References

* Core, `lem:cube-comparison`, `lem:two-averages`, `prop:preparatory-tests`(v),
  `eq:preparatory-eta1`.
-/

@[expose] public section

noncomputable section

open Finset
open scoped Matrix.Norms.L2Operator ENNReal

namespace CoreLean.WilsonLoop

open GaugeGroup Cubes

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier]

/-- **The points within `a_i` of `□^{∼l}`, `l ≤ 3`, lie in the top domain of the minimal sequence of
`□^{∼4}`** (Core, the remark after `def:minimal-sequence`), for `L ≥ 11`, `M₁ ≤ M_c ≤ M₂` and
`R_i ≥ 8`: they are more than `4 M_c a_i` away from the complement of `□^{∼4}`. -/
theorem siteNbhd_cubeSupport_subset_cubeSeq_Ω {C : CubeSystem} (hL : 11 ≤ C.L) {eMc M₁ : ℕ}
    {heMc : eMc ≤ C.mT} (hM₁ : M₁ ≤ C.L ^ eMc) (hM₂ : eMc ≤ C.eM₂) {i : ℕ} {hi : i ≤ C.k}
    (hR : 8 ≤ C.R i) (c : (C.s i hi).Idx) {l : ℕ} (hl : l ≤ 3) :
    siteNbhd (cubeSupport C i hi c l) (C.L ^ i) ⊆ (cubeSeq C eMc M₁ heMc i hi c).Ω i := by
  have h := (C.m i hi).distGE_unionSites_enlargeIter
    (CubeGrid.refine (C.m i hi) (C.s i hi) {c}) 3 1
  rw [C.m_side, one_mul] at h
  refine subset_minimalSeq_Ω_of_distGE le_rfl
    ((h.mono ?_ (cubeSupport_mono C i hi c hl) subset_rfl).siteNbhd.symm)
  have hpow := Nat.mul_le_mul_right (C.L ^ i) (CubeSystem.four_mul_pow_add_two_le hR hM₂)
  have hd := minimalDepth_le_four_mul (S := C.toScales) hL hM₁ i
  rw [add_mul] at hpow
  omega

/-- The ends of the bonds of `(□^{∼2})^*`, for a cube `□` of `𝗌_{n+1}`, are within `a_n` of
`□^{∼2}`. -/
theorem centre_mem_siteNbhd_of_mem_deviationBonds {C : CubeSystem} {n : ℕ} {hk : n < C.k}
    {c : (C.s (n + 1) hk).Idx} {b : Fin 4 × Site (C.cellNum n)} (hb : b ∈ deviationBonds n hk c)
    {z : Site (C.cellNum n)} (hz : z ∈ bondEnds b) :
    (C.cells n hk.le).centre z ∈ siteNbhd (cubeSupport C (n + 1) hk c 2) (C.L ^ n) :=
  Scales.centre_mem_siteNbhd_of_mem_bondsMeeting (C.stepStarBonds_subset _ _ _ hb) hz

variable [NeZero N] {r : ℝ} {L eMc : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r}
  {hG : G.LieInput} {Kd : BackgroundFieldNumbers} {Q : LocalisedBackgroundConstants}

/-- **The minimiser of a cube and the critical configuration are a pair of
`lem:two-minimisers`(ii)** (Core, the proofs of `lem:cube-comparison` and
`prop:preparatory-tests`(v)): with the conclusions `CubeComparison` of `lem:cube-comparison`, the
restriction of `Û` to `Y = □^{∼4}` and `U_{i,□}(V)`, with the data `(M^l(Û))_l` and `e^{iB'}` times
it, are in the setting `IsTwoMinimisersSetting` on the minimal sequence of `Y`, where `S₂` is the
set of the bonds of the lower layers, `b₁ = ν` and `b₂ = 2 (C_s α + ν)`. -/
theorem MinimiserConstants.CubeComparison.exists_isTwoMinimisersSetting
    {C : CubeSystem} {K : MinimiserConstants G r C.L} {Cs cs α ν : ℝ}
    {𝔱 : TransportRule G C.toScales} {heMc : eMc ≤ C.mT} (hMc : K.R₂ * K.M₁ ≤ C.L ^ eMc)
    (hM₂ : eMc ≤ C.eM₂) (hsm : K.IsCubeComparisonSmall Kd eMc Q Cs cs α ν) (hCs : 0 ≤ Cs)
    {i : ℕ} {hi : i ≤ C.k} {c : (C.s i hi).Idx} {Û : GField G C.size}
    {V : GField G (C.cellNum i)}
    {B : Fin 4 × Site (C.cellNum i) → LieSpace hG} {U : SupportField G (cubeSupport C i hi c 4)}
    (hU : K.CubeComparison hr hG Q Cs α ν 𝔱 heMc hi c Û V B U)
    (hB : ∀ b ∈ C.bondsWithin i hi (cubeSupport C i hi c 4), ‖LieSpace.val (B b)‖ ≤ ν)
    {heM₁ : K.eM₁ ≤ C.mT + C.k} :
    ∃ B', K.IsTwoMinimisersSetting hr hG eMc Kd
      (cubeSeqSupport C (heMc := heMc) (hj := hi) (c := c) (heM₁ := heM₁) K.R₂_pos hMc hM₂)
      (Data.averages hr Û) (cubeData C hr i hi V) (SupportField.restrict _ Û) U B'
      (fun l ↦ {_b | l ≠ i}) ν (2 * (Cs * α + ν)) := by
  classical
  have hα₀ := hsm.α_nonneg
  have hν := hsm.ν_nonneg
  have hb₂ : 0 ≤ 2 * (Cs * α + ν) := by positivity
  obtain ⟨B', hEq, hBtop, hBlow⟩ := hU.exists_eqOnLayers_expMul
  -- `B'`, taken `0` at the bonds of the top layer which are not in `Y`
  let P : (l : ℕ) → Fin 4 × Site (C.cellNum l) → Prop := fun l b ↦
    ∀ hl : l ≤ C.k, l = i → b ∈ C.bondsWithin l hl (cubeSupport C i hi c 4)
  exact ⟨fun l b ↦ if P l b then B' l b else 0,
    { fits := fits_cubeSeq rfl hMc
      eMc_le := le_rfl
      twentySeven_le := le_rfl
      isCritical_left := hU.isCritical_restrict
      isCritical_right := hU.isCritical
      isRegularData := hU.isRegularData.mono hsm.le_εStar
      b₁_nonneg := hν
      b₂_nonneg := hb₂
      eqOnLayers := hEq.expMul_mask P fun l hl b _ h₁ h₂ hP ↦
        absurd (fun _ _ ↦ Scales.mem_bondsWithin.2 ⟨h₁, h₂⟩) hP
      norm_le_of_notMem := fun l hl b hb hli ↦ by
        obtain rfl : l = i := not_not.1 hli
        by_cases hP : P l b
        · rw [ite_eq_left hP, hBtop b (hP hl rfl)]
          exact hB b (hP hl rfl)
        · simpa [hP] using hν
      norm_le_of_mem := fun l hl b hb hli ↦ by
        by_cases hP : P l b
        · simpa [hP] using hBlow l hl hli b hb
        · simpa [hP] using hb₂ }⟩

/-- **`eq:preparatory-eta1`** (Core, the proof of `prop:preparatory-tests`(v)), with a field `B`:
let `Û`, the cube `□` of `𝗌_{n+1}` and `V = e^{iB} M^{n+1}(Û)`, `‖B‖ ≤ ν`, be as in
`lem:cube-comparison`, with its conclusions `CubeComparison` for the mean transports, and let
`α ≤ c` and `2 C_c (ν + 2 (C_s α + ν)) < c` for the threshold `c` of `lem:two-averages`.  Then the
averages of order `n` of the minimiser `U_{n+1,□}(V)` and of `Û` have

`‖M^n(U_{n+1,□}(V))(b) M^n(Û)(b)⁻¹ - 1‖ ≤ 2 K₃ C_c (ν + 2 e^{-½ δ₂ M₂ R_{n+1}} (C_s α + ν))`

at the bonds `b` of `(□^{∼2})^*`. -/
theorem MinimiserConstants.TwoAveragesComparison.bondDeviation_le_of_cubeComparison
    {C : CubeSystem} {cA Cs cs α ν : ℝ} (h : K.TwoAveragesComparison hr hG eMc Kd Q cA)
    (hCL : C.L = L) (hL : 11 ≤ C.L) {heMc : eMc ≤ C.mT} (hMc : K.R₂ * K.M₁ ≤ C.L ^ eMc)
    (hM₂ : eMc ≤ C.eM₂)
    (hsm : K.IsCubeComparisonSmall Kd eMc Q Cs cs α ν) (hCs : 0 ≤ Cs) (hα : α ≤ cA)
    (hαν : 2 * Q.Cc * (ν + 2 * (Cs * α + ν)) < cA) {n : ℕ} {hk : n < C.k} (hR : 8 ≤ C.R (n + 1))
    {c : (C.s (n + 1) hk).Idx} {Û : GField G C.size} {V : GField G (C.cellNum (n + 1))}
    {B : Fin 4 × Site (C.cellNum (n + 1)) → LieSpace hG}
    {U : SupportField G (cubeSupport C (n + 1) hk c 4)}
    (hU : K.CubeComparison hr hG Q Cs α ν (TransportRule.mean C.toScales hr hG) heMc hk c Û V B U)
    (hB : ∀ b ∈ C.bondsWithin (n + 1) hk (cubeSupport C (n + 1) hk c 4), ‖LieSpace.val (B b)‖ ≤ ν)
    (hp : ∀ x μ ρ, plaqCorners x μ ρ ⊆ cubeSupport C (n + 1) hk c 4 →
      (plaqDev Û (x, μ, ρ) : ℝ) ≤ α * (C.spacing 0 / C.spacing (n + 1)) ^ 2)
    {b : Fin 4 × Site (C.cellNum n)} (hb : b ∈ deviationBonds n hk c) :
    bondDeviation
        (fieldAverage C.toScales hr n hk.le (U.extend (cubeData C hr (n + 1) hk V).background))
        (fieldAverage C.toScales hr n hk.le Û) b ≤
      ENNReal.ofReal (2 * Q.K₃ * Q.Cc *
        (ν + Real.exp (-(Q.δ₂ / 2 * (C.M₂ * C.R (n + 1)))) * (2 * (Cs * α + ν)))) := by
  subst hCL
  have hM₁ : K.M₁ ≤ C.L ^ eMc := (Nat.le_mul_of_pos_left _ K.R₂_pos).trans hMc
  have hbY := Scales.mem_bondsWithin.1 (deviationBonds_subset_bondsWithin c hb)
  have hcells : C.bondCells hk.le b ⊆ cubeSupport C (n + 1) hk c 4 :=
    C.bondCells_subset hk.le ((isUnion_cubeSupport C (n + 1) hk c 4).of_dvd
      (Scales.cells_side_dvd_cells hk.le hk n.le_succ)) hbY.1 hbY.2
  have hnear : ∀ z ∈ bondEnds b, (C.cells n hk.le).centre z ∈
      siteNbhd (cubeSupport C (n + 1) hk c 2) (C.L ^ (n + 1)) := fun z hz ↦
    siteNbhd_mono subset_rfl (Nat.pow_le_pow_right C.L_pos n.le_succ)
      (centre_mem_siteNbhd_of_mem_deviationBonds hb hz)
  obtain ⟨B', hset⟩ := hU.exists_isTwoMinimisersSetting hMc hM₂ hsm hCs hB
    (heM₁ := (K.eM₁_le_of_mul_le hMc).trans (heMc.trans (Nat.le_add_right ..)))
  have h' := h _ hset hU.isAxialGaugeOn_restrict hU.isAxialGaugeOn n hk.le b α (C.M₂ * C.R (n + 1))
    ⟨hα, by linarith [hsm.le_aCirc], hαν⟩ hcells
    (fun p hp' ↦ ?_) (fun z hz ↦ ?_) fun z hz l hl b' hb' hli y hy ↦ by
      simpa using CubeSystem.mul_le_siteDist_of_mem_siteNbhd_cubeSupport hk
        (cubeSeq_Ω_succ C eMc K.M₁ heMc (n + 1) hk c) hR hM₂ (s := 1) rfl (hnear z hz)
        (hU.mem_siteNbhd l hl hli b' hb' y hy)
  · rwa [Data.background_averages, SupportField.extend_restrict] at h'
  · obtain ⟨x, μ, ρ⟩ := p
    rw [Data.background_averages, SupportField.extend_restrict]
    exact (hp x μ ρ ((mem_plaquettesIn.1 hp').2.trans hcells)).trans
      (mul_le_mul_of_nonneg_left (C.toScales.antitone_spacing_div_sq n.le_succ) hsm.α_nonneg)
  · refine Nat.le_of_succ_le ((DomainSeq.toDomSeq _ |>.mem_iff _ (n + 1)).1 ?_)
    exact DomainSeq.mem_toDomSeq_Ω _ |>.2
      (siteNbhd_cubeSupport_subset_cubeSeq_Ω hL hM₁ hM₂ hR c (by norm_num) (hnear z hz))

end CoreLean.WilsonLoop
