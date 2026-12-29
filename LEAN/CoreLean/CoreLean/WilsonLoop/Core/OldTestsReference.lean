module

public import CoreLean.WilsonLoop.Core.OldTestsHolds
public import CoreLean.WilsonLoop.Core.OldTestsSmallData
public import CoreLean.WilsonLoop.Core.NewDataConstantBounds
public import CoreLean.WilsonLoop.Core.LocalisedBackgroundStep
public import CoreLean.WilsonLoop.Core.MinimiserLocality
public import CoreLean.WilsonLoop.Core.NewDataConstant
public import CoreLean.WilsonLoop.Core.OldTestsParts
public import CoreLean.WilsonLoop.Core.SmallerSupportExistence

/-!
# `lem:old-tests`(iii): the reference fields of the cubes in the new region

Core `lem:old-tests`(iii) (`Continuum Limit Drafts/BALABAN_CORE.tex`) bounds, for a cube `□'` of
`𝗌_{n+1}` with `□'^{∼4} ⊂ Ω_{n+1}`, the deviation of the field `V^{(n)} = M^n(U_{n+1})` of the new
sequence of a step from the reference field `V^{(n)}_{□'} = M^n(U_{n+1,□'}(V_{n+1}))` of the cube
on the bonds of `(□'^{∼2})^*`:
`‖V^{(n)}(b) V^{(n)}_{□'}(b)⁻¹ - 1‖ ≤ C₁₂ e^{-¼ δ₂ M₂ R_{n+1}} ε̂`.  The Core's proof is
`lem:localised-background`(iii) "with `Y = W' = □'^{∼4}` and the minimal sequence of `W'` of the
order `n + 1`".  This file carries that proof out, from the lemma
(`MinimiserConstants.IsLocalisedBackgroundConstants.bondDeviation_fieldAverage_le`,
`Core/SmallerSupport.lean`), and gives part (iii) of `lem:old-tests`
(`OldTestsConstants.ReferenceFieldHolds`, `Core/OldTestsParts.lean`) at all small numbers.

## Main statements

* `MinimiserConstants.isLocalisedBackgroundSetting_minimalSeq`: a sequence of the order `n + 1`
  and the minimal sequence of a set `X ⊆ Ω_{n+1}`, with a support in `X`, form a setting of
  `lem:localised-background`.
* `isDeep_cubeSeq_of_mem_deviationBonds`: the ends of the bonds of `(□'^{∼2})^*` are points of
  `lem:localised-background`(ii) for the minimal sequence of `□'^{∼4}`, with
  `d'(y, S) ≥ M₂ R_{n+1}`.
* `MinimiserConstants.IsLocalisedBackgroundConstants.bondDeviation_cubeMinimiser_le`: the bound of
  `lem:localised-background`(iii) between the background of a sequence of the order `n + 1` and
  the minimiser of a cube `□'` with `□'^{∼4} ⊆ Ω_{n+1}`, at the numbers of `thm:minimiser`.
* `MinimiserConstants.IsLocalisedBackgroundConstants.bondDeviation_cubeReferenceField_le`: the
  same at a step, for the tests of a history.
* `MinimiserConstants.IsLocalisedBackgroundConstants.referenceFieldHolds`: part (iii) of
  `lem:old-tests` at numbers `O` with `10 B₃ L² c₈ ≤ a^v_1`, `3 L² c₈ ≤ a_∘`,
  `δ₂(O) ≤ 2 δ₂` and `C₁₂ ≥ 10 K₃ C_c C_s B₃ L²`.
* `MinimiserConstants.IsMinimalOrbit.eventually_referenceFieldHolds`: part (iii) holds at all small
  numbers with a rate at most twice that of numbers of `prop:comparison`, for every large block
  size `M_c`.

## Implementation notes

* **The distance.**  The Core takes the ends of the bonds of `(□'^{∼2})^*` at the weighted distance
  `2 M₂ R_{n+1} - 20 M_c - 3 ≥ M₂ R_{n+1}` from the set `S` of the lemma.  Here `□'^{∼2}` is at the
  `ℓ^∞`-distance `2 M₂ R_{n+1} a_{n+1}` from the complement of `□'^{∼4}`
  (`CubeGrid.distGE_unionSites_enlargeIter`), the ends of the bonds within `a_n` of `□'^{∼2}`, and
  `(M₂ R_{n+1} + 20 M_c + 2) a_{n+1} + a_n ≤ 2 M₂ R_{n+1} a_{n+1}` by `M_c ≤ M₂` and
  `R_{n+1} ≥ 50`.
* **The numbers.**  `ε' = 2 L² (1 + κ_s) ε̂ ≤ (5/2) L² ε̂` by `κ_s ≤ ¼`, so that the bound
  `4 K₃ C_c C_s B₃ ε' e^{-½ δ₂ M₂ R_{n+1}}` of `eq:localised-background` is at most
  `C₁₂ e^{-¼ δ₂(O) M₂ R_{n+1}} ε̂` for `C₁₂ ≥ 10 K₃ C_c C_s B₃ L²` (the Core:
  `C₁₂ ≥ 8 K₃ C_c C_s B₃ L² (1 + κ_s)`) and `δ₂(O) ≤ 2 δ₂`.
* **The tests of `def:step-regions`(i)** are a hypothesis of the part as the Core states it, and
  are not used: the regularity of the data of `U_{W'}` comes from `lem:localised-background`
  (`IsLocalisedBackgroundConstants.mixedDataRegular`).

## References

* Core, `lem:old-tests` and its proof of (iii), `lem:localised-background`,
  `def:minimal-sequence` and the remark after it, `def:localised-sequence`,
  `def:cube-minimiser`, `def:step-regions`(iii).
-/

@[expose] public section

open Filter (atTop eventually_ge_atTop)

open Finset

open scoped ENNReal Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Blocks Cubes CubeGrid GaugeGroup

variable {N : ℕ}

/-! ### The minimal sequence of a set in `Ω_{n+1}` as a setting of the lemma -/

namespace MinimiserConstants

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {L : ℕ}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ}

section MinimalSeq

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} {D : DomainSeq S e he R}
  {heMc : eMc ≤ S.mT} {M₁ : ℕ} {X : Finset (Site S.size)} {n : ℕ} {hn : n + 1 ≤ S.k}
  {heM₁ : K.eM₁ ≤ S.mT + S.k} {W : D.Support K.eM₁ heM₁ K.R₂}
  {Y : (minimalSeq S eMc M₁ X heMc (n + 1) hn).Support K.eM₁ heM₁ K.R₂} {V : Data G S}
  {V' : GField G (S.cellNum (n + 1))} {Vn : GField G (S.cellNum n)} {ε : ℝ}

/-- **The minimal sequence of a set in `Ω_{n+1}` is a second sequence of
`lem:localised-background`** (Core, the proof of `lem:old-tests`(iii)): a sequence `D` of the
order `n + 1` with a support `W` and data regular on `W`, and the minimal sequence of the order
`n + 1` of a set `X ⊆ Ω_{n+1}` with a support `Y ⊆ X ∩ W`, form a setting of the lemma
(`IsLocalisedBackgroundSetting`), for `M₁ ≤ M_c`.

* The domains of the minimal sequence "are contained in `X ⊂ Ω_{n+1}` and hence in those of the
  new sequence": it is the sequence localised to `X` (`DomainSeq.localisedSeq_eq_minimalSeq`).
* The first property: "its top layer consists of bonds of the layer `n + 1` of the new sequence,
  and the bonds of its lower layers have an end within the distance `20 M_c a_{n+1}` of the
  complement" (`DomainSeq.layerBonds_localisedSeq_sdiff_subset`).
* "The second property of the lemma holds because `X ⊂ Ω_{n+1}`." -/
theorem isLocalisedBackgroundSetting_minimalSeq (hD : K.Fits D)
    (hD' : K.Fits (minimalSeq S eMc M₁ X heMc (n + 1) hn)) (heMc_le : eMc ≤ e) (hR : 27 ≤ R)
    (hΩ : D.Ω (n + 2) = ∅) (hM₁ : M₁ ≤ S.L ^ eMc) (hXΩ : X ⊆ D.Ω (n + 1)) (hYX : Y.sites ⊆ X)
    (hYW : Y.sites ⊆ W.sites) (hV : IsRegularData hr D W.sites V ε) (hε : 0 ≤ ε)
    (h4 : 4 * K.B₃ * ε ≤ K.a₁v) (hV' : D.EqOnLayer W.sites (n + 1) hn (V (n + 1)) V')
    (hVn : D.EqOnLayer W.sites n (Nat.le_of_succ_le hn) (V n) Vn) :
    K.IsLocalisedBackgroundSetting hr eMc D (minimalSeq S eMc M₁ X heMc (n + 1) hn) W Y hn V V'
      Vn ε := by
  have hloc : D.localisedSeq eMc M₁ X heMc heMc_le hR (n + 1) hn =
      minimalSeq S eMc M₁ X heMc (n + 1) hn := DomainSeq.localisedSeq_eq_minimalSeq hXΩ
  exact
    { fits := hD
      fits' := hD'
      eMc_le := heMc_le
      twentySeven_le := hR
      Ω_eq_empty := hΩ
      Y_subset := fun x hx ↦ mem_inter.2 ⟨hYW hx, D.Ω_anti n.le_succ (hXΩ (hYX hx))⟩
      Ω_subset := fun i ↦ hloc ▸ DomainSeq.localisedSeq_Ω_subset i
      layerBonds_sdiff_subset := fun i hi ↦ by
        have h := D.layerBonds_localisedSeq_sdiff_subset eMc M₁ X (heMc := heMc)
          (heMc_le := heMc_le) (hR := hR) (hp := hn) hM₁ hΩ i hi
        rw [hloc] at h
        exact h.trans (Scales.bondsMeeting_mono
          (siteNbhd_mono (compl_subset_compl.2 hYX) le_rfl))
      mem_or_le_dinf := fun x hx _ ↦ .inl (hXΩ (hYX hx))
      isRegularData := hV
      ε_nonneg := hε
      four_mul_B₃_mul_le := h4
      eqOnLayer_succ := hV'
      eqOnLayer := hVn }

end MinimalSeq

end MinimiserConstants

/-! ### The bonds of `(□'^{∼2})^*` deep in `□'^{∼4}` -/

/-- **The ends of the bonds of `(□'^{∼2})^*` are points of `lem:localised-background`(ii) with
`d'(y, S) ≥ M₂ R_{n+1}`** (Core, the proof of `lem:old-tests`(iii): "a bond `b` of `(□'^{∼2})^*`
has its ends within `a_n` of `□'^{∼2}` [...] at a weighted distance of at least
`2 M₂ R_{n+1} - 20 M_c - 3 ≥ M₂ R_{n+1}` from the ends of the bonds of the set `S` of the
lemma"): for a cube `□'` of `𝗌_{n+1}`, `M₁ ≤ M_c ≤ M₂` and `R_{n+1} ≥ 50`, the ends of a bond of
`(□'^{∼2})^*` lie in `□'^{∼4}`, in the domain of the order `n` of its minimal sequence of the
order `n + 1`, and at the weighted distance `M₂ R_{n+1}` from the bonds of its layers within
`20 M_c a_{n+1}` of the complement of `□'^{∼4}` (`DomainSeq.IsDeep`).  The set `□'^{∼2}` is at
the `ℓ^∞`-distance `2 M₂ R_{n+1} a_{n+1}` from the complement of `□'^{∼4}`, two layers of cubes of
`𝗆_{n+1}` (`CubeGrid.distGE_unionSites_enlargeIter`), and
`(M₂ R_{n+1} + 20 M_c + 2) a_{n+1} + a_n ≤ 2 M₂ R_{n+1} a_{n+1}`. -/
theorem isDeep_cubeSeq_of_mem_deviationBonds {C : CubeSystem} {eMc M₁ : ℕ} {heMc : eMc ≤ C.mT}
    (hM₁ : M₁ ≤ C.L ^ eMc) (hM₂ : eMc ≤ C.eM₂) {n : ℕ} {hk : n < C.k}
    (hR : 50 ≤ C.R (n + 1)) {c : (C.s (n + 1) hk).Idx} {b : Fin 4 × Site (C.cellNum n)}
    (hb : b ∈ deviationBonds n hk c) {y : Site (C.cellNum n)} (hy : y ∈ bondEnds b) :
    (cubeSeq C eMc M₁ heMc (n + 1) hk c).IsDeep (cubeSupport C (n + 1) hk c 4)
      (20 * C.L ^ eMc * C.L ^ (n + 1)) n ((C.M₂ * C.R (n + 1) : ℕ) : ℝ)
      ((C.cells n hk.le).centre y) := by
  have hpos : 0 < C.L ^ (n + 1) := pow_pos C.L_pos _
  have hn : C.L ^ n ≤ C.L ^ (n + 1) := Nat.pow_le_pow_right C.L_pos n.le_succ
  have hMc : C.L ^ eMc ≤ C.M₂ := Nat.pow_le_pow_right C.L_pos hM₂
  have hMc1 : 1 ≤ C.L ^ eMc := pow_pos C.L_pos _
  have hMR : 50 * C.L ^ eMc ≤ C.M₂ * C.R (n + 1) := by
    rw [Nat.mul_comm 50]
    exact Nat.mul_le_mul hMc hR
  -- `□'^{∼2}` is two layers of cubes of `𝗆_{n+1}` from the complement of `□'^{∼4}`
  have h₀ : DistGE (2 * (C.m (n + 1) hk).side) (cubeSupport C (n + 1) hk c 2)
      (cubeSupport C (n + 1) hk c 4)ᶜ :=
    (C.m (n + 1) hk).distGE_unionSites_enlargeIter _ 2 2
  have hside : C.M₂ * C.R (n + 1) * C.L ^ (n + 1) + 20 * C.L ^ eMc * C.L ^ (n + 1) +
      2 * C.L ^ (n + 1) + C.L ^ n ≤ 2 * (C.m (n + 1) hk).side := by
    have hm : (C.m (n + 1) hk).side = C.M₂ * C.R (n + 1) * C.L ^ (n + 1) := C.m_side hk
    have h := Nat.mul_le_mul_right (C.L ^ (n + 1)) (show 20 * C.L ^ eMc + 3 ≤
      C.M₂ * C.R (n + 1) by omega)
    rw [hm]
    nlinarith
  have hdist : DistGE (C.M₂ * C.R (n + 1) * C.L ^ (n + 1) + 20 * C.L ^ eMc * C.L ^ (n + 1) +
      2 * C.L ^ (n + 1)) (cubeSupport C (n + 1) hk c 4)ᶜ {(C.cells n hk.le).centre y} :=
    ((h₀.mono hside Subset.rfl Subset.rfl).siteNbhd.mono le_rfl
      (singleton_subset_iff.2 (Scales.centre_mem_siteNbhd_of_mem_bondsMeeting
        (Scales.stepStarBonds_subset _ _ _ hb) hy)) Subset.rfl).symm
  have hmem : (C.cells n hk.le).centre y ∈ cubeSupport C (n + 1) hk c 4 := by
    by_contra hxY
    exact disjoint_left.1 (hdist.disjoint (by omega)) (mem_compl.2 hxY) (mem_singleton_self _)
  refine DomainSeq.IsDeep.of_distGE (cubeSeq_Ω_succ C eMc M₁ heMc (n + 1) hk c) hmem ?_ hdist
  rw [cubeSeq, minimalSeq_Ω, minimalΩ_of_le n.le_succ]
  refine mem_minimalDomain_of_distGE (by have := C.eM₂_add_two_le; have := C.eM_le_mT; omega)
    (hdist.mono ?_ Subset.rfl Subset.rfl)
  have hdepth := minimalDepth_le_twenty_mul (S := C.toScales) (eMc := eMc) hM₁ n
  have hle : 20 * C.L ^ eMc * C.L ^ n ≤ 20 * C.L ^ eMc * C.L ^ (n + 1) :=
    Nat.mul_le_mul_left _ hn
  exact hdepth.trans (hle.trans (by omega))

/-! ### `lem:localised-background`(iii) with `Y = □'^{∼4}` -/

namespace MinimiserConstants

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {L : ℕ}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ}
  {Q : LocalisedBackgroundConstants} {C : CubeSystem}

/-- **`lem:localised-background`(iii) with `Y = □'^{∼4}`** (Core, the proof of `lem:old-tests`(iii),
`eq:localised-background` with `d = M₂ R_{n+1}`): at numbers `Q` of the lemma, for a sequence of
domains `D` of the order `n + 1` of a cube system with a support `W` and data regular on `W` with
a constant `ε'`, `4 B₃ ε' ≤ a^v_1` and `ε' ≤ a_∘`, whose layers `n + 1` and `n` in `W` are
`V_{n+1}` and `V_n`, and for a cube `□'` of `𝗌_{n+1}` with `□'^{∼4} ⊆ W ∩ Ω_{n+1}`,
`‖M^n(U_{n+1})(b) M^n(U')(b)⁻¹ - 1‖ ≤ K₃ ρ(M₂ R_{n+1})`, `ρ(d) = 4 C_c C_s B₃ ε' e^{-δ₂ d/2}`, at
the bonds `b ∈ (□'^{∼2})^*`.  Here `U_{n+1}` is the minimal configuration of the sequence on `W`
and `U' = U_{n+1,□'}(V_{n+1})` that of the cube, in the axial gauge of the mean transports, for
`R₂ M₁ ≤ M_c ≤ M₂` and `R_{n+1} ≥ 50`.

The sequence and the minimal sequence of `□'^{∼4}` form a setting of the lemma
(`isLocalisedBackgroundSetting_minimalSeq`), the minimiser `U_Y` of the lemma is `U'`
(`axialMinimiser_mixedData_eq_of_subset`), and the ends of the bonds are points of its part (ii)
(`isDeep_cubeSeq_of_mem_deviationBonds`). -/
theorem IsLocalisedBackgroundConstants.bondDeviation_cubeMinimiser_le
    (hQ : K.IsLocalisedBackgroundConstants hr hG eMc Q) (hL : C.L = L) {heMc : eMc ≤ C.mT}
    (hMc : K.R₂ * K.M₁ ≤ C.L ^ eMc) (hM₂ : eMc ≤ C.eM₂) {e : ℕ} {he : e ≤ C.mT} {R : ℕ}
    {D : DomainSeq C.toScales e he R} (hfits : K.Fits D) (heMc_le : eMc ≤ e)
    (hR : 27 ≤ R) {heM₁ : K.eM₁ ≤ C.mT + C.k} {W : D.Support K.eM₁ heM₁ K.R₂} {n : ℕ}
    {hk : n < C.k} (hD : D.Ω (n + 2) = ∅) (hR50 : 50 ≤ C.R (n + 1)) {V : Data G C.toScales}
    {V' : GField G (C.cellNum (n + 1))} {Vn : GField G (C.cellNum n)} {ε : ℝ}
    (hV : IsRegularData hr D W.sites V ε) (hε : 0 ≤ ε) (h4 : 4 * K.B₃ * ε ≤ K.a₁v)
    (hεQ : ε ≤ Q.aCirc) (hV' : D.EqOnLayer W.sites (n + 1) hk (V (n + 1)) V')
    (hVn : D.EqOnLayer W.sites n hk.le (V n) Vn) {𝔱 : TransportRule G C.toScales}
    (h𝔱 : 𝔱 = TransportRule.mean C.toScales hr hG) {c : (C.s (n + 1) hk).Idx}
    (hcW : cubeSupport C (n + 1) hk c 4 ⊆ W.sites)
    (hcΩ : cubeSupport C (n + 1) hk c 4 ⊆ D.Ω (n + 1)) {b : Fin 4 × Site (C.cellNum n)}
    (hb : b ∈ deviationBonds n hk c) :
    bondDeviation (evaluationField hr D W.sites hG 𝔱 K.a₀v K.a₁v n hk V)
        (evaluationField hr (cubeSeq C eMc K.M₁ heMc (n + 1) hk c)
          (cubeSupport C (n + 1) hk c 4) hG 𝔱 K.a₀v K.a₁v n hk (cubeData C hr (n + 1) hk V')) b ≤
      ENNReal.ofReal (Q.K₃ * Q.ρ (K.B₃ * ε) ((C.M₂ * C.R (n + 1) : ℕ) : ℝ)) := by
  have : NeZero R := ⟨by omega⟩
  have hM₁ : K.M₁ ≤ C.L ^ eMc := (Nat.le_mul_of_pos_left _ K.R₂_pos).trans hMc
  have hfits' := fits_cubeSeq (K := K) (heMc := heMc) (hj := hk) (c := c) hL hMc
  subst hL
  have hMc' : K.R₂ * C.L ^ K.eM₁ ≤ C.L ^ eMc := hMc
  have hX := isLocalisedBackgroundSetting_minimalSeq
    (Y := cubeSeqSupport C (heMc := heMc) (hj := hk) (c := c) (heM₁ := heM₁) K.R₂_pos hMc' hM₂)
    hfits hfits' heMc_le hR hD hM₁ hcΩ Subset.rfl hcW hV hε h4 hV' hVn
  rw [bondDeviation_comm]
  exact hQ.bondDeviation_fieldAverage_le h𝔱 hX hεQ
    ((SupportField.restrict_extend _ _).trans (axialMinimiser_mixedData_eq_of_subset hcΩ
      (isUnion_cubeSupport C (n + 1) hk c 4) minimalSeq_Ω_one_subset
      (cubeSeq_Ω_succ C eMc K.M₁ heMc (n + 1) hk c)).symm)
    fun z hz ↦ isDeep_cubeSeq_of_mem_deviationBonds hM₁ hM₂ hR50 hb hz

/-! ### Part (iii) of `lem:old-tests` -/

variable {H : HistoryTests C G} {O : OldTestsConstants} {n : ℕ} {ℓ : Label C n} {hk : n < C.k}
  {σ : ℓ.StepChoice hk} {hLR : 27 < 8 * C.L * C.R (n + 1)} {Vn : GField G (C.cellNum n)}
  {V : Data G C.toScales} {heM₁ : K.eM₁ ≤ C.mT + C.k}
  {W : (ℓ.step σ hLR).toDomainSeq.Support K.eM₁ heM₁ K.R₂} {ε : ℝ}

/-- **`lem:localised-background`(iii) at a cube of the new region of a step** (Core, the proof of
`lem:old-tests`(iii), `eq:localised-background` with `d = M₂ R_{n+1}`): at numbers `Q` of
`lem:localised-background`, for the tests of a cube system with the numbers `K` and the block
size `M_c`, `R₂ M₁ ≤ M_c`, at a step under the hypotheses of `lem:old-tests` on the numbers and
the regularity of the new data with `ε' = 2 L² (1 + κ_s) ε̂` on `W` (`OldTestsNewRegular`), with
`4 B₃ ε' ≤ a^v_1` and `ε' ≤ a_∘`: for a cube `□'` of `𝗌_{n+1}` with `□'^{∼4} ⊆ Ω_{n+1}` and
`b ∈ (□'^{∼2})^*`, `‖V^{(n)}(b) V^{(n)}_{□'}(b)⁻¹ - 1‖ ≤ K₃ ρ(M₂ R_{n+1})`,
`ρ(d) = 4 C_c C_s B₃ ε' e^{-δ₂ d/2}`.  It is
`IsLocalisedBackgroundConstants.bondDeviation_cubeMinimiser_le` for the new sequence of the step,
whose domain `Ω_{n+1}` is the region of the choice and whose support contains `Ω^∼_{n+1}`, with
its data `V_n` and `V_{n+1} = M(V_n)` (`Data.afterStep`); the rule of the tests is the rule `m`
(`OldTestsParams.usesMeanTransports`). -/
theorem IsLocalisedBackgroundConstants.bondDeviation_cubeReferenceField_le
    (hQ : K.IsLocalisedBackgroundConstants hr hG eMc Q)
    (hU : H.UsesMinimiserConstants K hr hG eMc) (hMc : K.R₂ * K.M₁ ≤ C.L ^ eMc)
    (hnum : H.OldTestsNumbers O n) (hreg : H.OldTestsNewRegular O ℓ σ hLR Vn V W ε)
    (h4 : 4 * K.B₃ * H.newDataConstant ε ≤ K.a₁v) (hεQ : H.newDataConstant ε ≤ Q.aCirc)
    {c : (C.s (n + 1) hk).Idx}
    (hc : cubeSupport C (n + 1) hk c 4 ⊆ (C.r (n + 1) hk).unionSites σ.region)
    {b : Fin 4 × Site (C.cellNum n)} (hb : b ∈ deviationBonds n hk c) :
    bondDeviation (H.stepEvaluationField ℓ σ hLR W.sites V Vn)
        (H.cubeTest.cubeReferenceField H.𝔱 n hk c
          (stepAverage C.toScales H.cubeTest.hr n hk Vn)) b ≤
      ENNReal.ofReal (Q.K₃ * Q.ρ (K.B₃ * H.newDataConstant ε) ((C.M₂ * C.R (n + 1) : ℕ) : ℝ)) := by
  have hM₂ : eMc ≤ C.eM₂ := hU.eMc_eq ▸ hnum.eMc_le_eM₂
  have h𝔱 := hU.𝔱_eq hreg.usesMeanTransports
  have hL := hU.L_eq
  have heMc := hU.eMc_le_mT
  have heM : eMc ≤ C.eM := hM₂.trans ((Nat.le_add_right _ 2).trans C.eM₂_add_two_le)
  have hΩ : (ℓ.step σ hLR).Ω (n + 1) = (C.r (n + 1) hk).unionSites σ.region :=
    Label.step_Ω_succ σ hLR
  have hcW : cubeSupport C (n + 1) hk c 4 ⊆ W.sites :=
    (hc.trans (CubeGrid.unionSites_mono (Cubes.subset_enlarge _))).trans hreg.enlarge_subset
  have hV := hreg.isRegularData
  rw [HistoryTests.stepEvaluationField, h𝔱]
  -- the radius of the tests is in the types of `hr'` and `hV`, which are rewritten with the goal
  generalize_proofs _ hr' at hV ⊢
  revert hr' hV
  rw [hU.cubeTest_eq]
  exact fun _ hV ↦ hQ.bondDeviation_cubeMinimiser_le hL hMc hM₂
    (fits_of_le hL heMc hMc (by norm_num) heM _) heM le_rfl
    ((ℓ.step σ hLR).Ω_of_lt _ (by omega)) hnum.fifty_le_R hV
    (H.newDataConstant_nonneg (by linarith only [hnum.κs_pos]) (hreg.toOldTestsParams.pos hnum).le) h4 hεQ
    (by rw [Data.afterStep_succ]) (by rw [Data.afterStep_self]) rfl hcW (hc.trans hΩ.superset) hb

/-- **`lem:old-tests`(iii), first claim, at small numbers** (Core, the proof of (iii)): at
numbers `Q` of `lem:localised-background` for the numbers `K` and the block size `M_c`, part (iii)
of `lem:old-tests` holds at numbers `O` with `10 B₃ L² c₈ ≤ a^v_1`, `3 L² c₈ ≤ a_∘`, a rate
`δ₂(O) ≤ 2 δ₂` and `C₁₂ ≥ 10 K₃ C_c C_s B₃ L²`, for the tests of every cube system with the
numbers `K` and `M_c`, `R₂ M₁ ≤ M_c`.

"The constant `ε'` satisfies `4 B₃ ε' ≤ a^v_1` by the choice of `c₈` [...], and
`ε' ≤ 3 L² c₈ ≤ a_∘` for `c₈` small" (`IsC₈Choice.four_mul_B₃_mul_newDataConstant_le`,
`OldTestsParams.newDataConstant_le`); "`eq:localised-background` with `d = M₂ R_{n+1}` gives
`‖V^{(n)}(b) V^{(n)}_{□'}(b)⁻¹ - 1‖ ≤ 4 K₃ C_c C_s B₃ ε' e^{-½ δ₂ M₂ R_{n+1}}
≤ C₁₂ e^{-¼ δ₂ M₂ R_{n+1}} ε̂` [...] for `C₁₂ ≥ 8 K₃ C_c C_s B₃ L² (1 + κ_s)`"
(`bondDeviation_cubeReferenceField_le`), with `1 + κ_s ≤ 5/4`.  The tests of
`def:step-regions`(i) are not used. -/
theorem IsLocalisedBackgroundConstants.referenceFieldHolds
    (hQ : K.IsLocalisedBackgroundConstants hr hG eMc Q)
    (h10 : 10 * K.B₃ * L ^ 2 * O.c₈ ≤ K.a₁v) (h3 : 3 * (L : ℝ) ^ 2 * O.c₈ ≤ Q.aCirc)
    (hδ : O.δ₂ ≤ 2 * Q.δ₂) (hC : 10 * Q.K₃ * Q.Cc * Q.Cs * K.B₃ * L ^ 2 ≤ O.C₁₂)
    (hU : H.UsesMinimiserConstants K hr hG eMc) (hMc : K.R₂ * K.M₁ ≤ C.L ^ eMc) :
    O.ReferenceFieldHolds H K.eM₁ K.R₂ := by
  refine ⟨fun n hk ℓ σ hLR Vn V heM₁ W ε hnum _ hreg c hc b hb ↦ ?_⟩
  have hO : K.IsC₈Choice hr hG eMc O := ⟨h10, Q, hQ, h3⟩
  have hLR' : (C.L : ℝ) = L := by exact_mod_cast hU.L_eq
  have hε₀ : 0 ≤ ε := (hreg.toOldTestsParams.pos hnum).le
  have hB : 0 ≤ K.B₃ := K.B₃_nonneg
  have hCB : 0 ≤ Q.K₃ * (4 * Q.Cc * Q.Cs * K.B₃) :=
    mul_nonneg Q.K₃_nonneg (mul_nonneg Q.four_mul_Cc_mul_Cs_nonneg hB)
  -- `ε' ≤ (5/2) L² ε̂`, by `κ_s ≤ ¼`
  have hε' : H.newDataConstant ε ≤ 5 / 2 * (L : ℝ) ^ 2 * ε := by
    have hκ := hnum.κs_le
    have h0 : 0 ≤ (L : ℝ) ^ 2 * ε := by positivity
    rw [HistoryTests.newDataConstant, hLR']
    nlinarith [mul_le_mul_of_nonneg_left hκ h0]
  refine (hQ.bondDeviation_cubeReferenceField_le hU hMc hnum hreg
    (hO.four_mul_B₃_mul_newDataConstant_le hU.L_eq hnum hreg.toOldTestsParams)
    ((hreg.toOldTestsParams.newDataConstant_le hnum).trans (hLR' ▸ h3)) hc hb).trans
    (ENNReal.ofReal_le_ofReal ?_)
  have hMR : (0 : ℝ) ≤ C.M₂ * C.R (n + 1) := by positivity
  have hexp : Real.exp (-(Q.δ₂ / 2 * ((C.M₂ * C.R (n + 1) : ℕ) : ℝ))) ≤
      Real.exp (-(O.δ₂ * C.M₂ * C.R (n + 1)) / 4) := by
    refine Real.exp_le_exp.2 ?_
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right hδ hMR]
  rw [LocalisedBackgroundConstants.ρ, OldTestsConstants.tailBound]
  calc Q.K₃ * (4 * Q.Cc * Q.Cs * (K.B₃ * H.newDataConstant ε) *
        Real.exp (-(Q.δ₂ / 2 * ((C.M₂ * C.R (n + 1) : ℕ) : ℝ))))
      = Q.K₃ * (4 * Q.Cc * Q.Cs * K.B₃) * H.newDataConstant ε *
        Real.exp (-(Q.δ₂ / 2 * ((C.M₂ * C.R (n + 1) : ℕ) : ℝ))) := by ring
    _ ≤ Q.K₃ * (4 * Q.Cc * Q.Cs * K.B₃) * (5 / 2 * (L : ℝ) ^ 2 * ε) *
        Real.exp (-(O.δ₂ * C.M₂ * C.R (n + 1)) / 4) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hε' hCB) hexp (Real.exp_pos _).le
        (mul_nonneg hCB (by positivity))
    _ = 10 * Q.K₃ * Q.Cc * Q.Cs * K.B₃ * (L : ℝ) ^ 2 *
        Real.exp (-(O.δ₂ * C.M₂ * C.R (n + 1)) / 4) * ε := by ring
    _ ≤ O.C₁₂ * Real.exp (-(O.δ₂ * C.M₂ * C.R (n + 1)) / 4) * ε :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC (Real.exp_pos _).le) hε₀

/-- **`lem:old-tests`(iii), first claim** (Core): for a compact connected group `G`, numbers `K` at
which `thm:minimiser` holds and numbers `Q` at which `prop:comparison` holds at the block size and
the width of `K` (`ComparisonConstants.ComparesAt`), for every large block size `M_c = L^{eMc}`,
part (iii) of the lemma (`OldTestsConstants.ReferenceFieldHolds`) holds at all small numbers `O` (a
small `c₈`, a large `C₁₂`) with a rate `δ₂ ≤ 2 δ₂(Q)` for the tests of every cube system with the
numbers `K` and `M_c`.

The numbers are those with `10 B₃ L² c₈ ≤ a^v_1`, `3 L² c₈ ≤ a_∘`, `10 K₃ C_c C_s B₃ L² ≤ C₁₂` and a
rate at most twice the rate `δ₂` of numbers of `lem:localised-background`, which is that of `Q`
(`exists_isLocalisedBackgroundConstants_of_comparesAt`,
`IsLocalisedBackgroundConstants.referenceFieldHolds`); the bound on `M_c` is that of these numbers,
and `R₂ M₁ ≤ M_c` (`R₂_mul_M₁_le_pow`). -/
theorem IsMinimalOrbit.eventually_referenceFieldHolds [ConnectedSpace G.carrier]
    (hK : K.IsMinimalOrbit hr hG) {Q : ComparisonConstants}
    (hQ : Q.ComparesAt hG hr L K.eM₁ K.R₂) :
    ∀ᶠ eMc : ℕ in atTop, ∀ᶠ O in OldTestsConstants.atSmallLE (2 * Q.δ₂),
      ∀ (C : CubeSystem) (H : HistoryTests C G), H.UsesMinimiserConstants K hr hG eMc →
        O.ReferenceFieldHolds H K.eM₁ K.R₂ := by
  obtain ⟨Q', e₀, hδ, h₀⟩ := hK.exists_isLocalisedBackgroundConstants_of_comparesAt hQ
  filter_upwards [eventually_ge_atTop e₀, eventually_ge_atTop (K.eM₁ + K.R₂)] with eMc he₀ he
  rw [OldTestsConstants.eventually_atSmallLE_iff]
  filter_upwards [OldTestsConstants.eventually_mul_c₈_le (10 * K.B₃ * L ^ 2) K.a₁v_pos,
    OldTestsConstants.eventually_mul_c₈_le (3 * L ^ 2) Q'.aCirc_pos,
    OldTestsConstants.eventually_le_C₁₂ (10 * Q'.K₃ * Q'.Cc * Q'.Cs * K.B₃ * (L : ℝ) ^ 2)]
    with O hB hQc hC₁₂ hδ₂ C H hU
  exact (h₀ eMc he₀).referenceFieldHolds hB hQc (by rwa [hδ]) hC₁₂ hU
    (hU.L_eq ▸ K.R₂_mul_M₁_le_pow he)

end MinimiserConstants

end WilsonLoop

end CoreLean

end
