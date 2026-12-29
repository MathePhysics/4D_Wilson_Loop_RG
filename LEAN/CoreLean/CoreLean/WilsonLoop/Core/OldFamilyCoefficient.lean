module

public import CoreLean.WilsonLoop.Core.ChainTorusSides
public import CoreLean.WilsonLoop.Core.OldFamilyChain
public import CoreLean.WilsonLoop.Core.RegularTermsChain
public import CoreLean.WilsonLoop.Core.StepMomentDilation

/-!
# The reference coefficients of the old families — `def:reference-coefficient`

The counterterms of the potentials of the step `j + 1` have the coefficients `β_{i+1}`, `i < j`, of
the earlier steps, which in infinite volume are the limits of the moments of the families along the
chain ([WL] `eq:beta-definition`, `ZeroCouplingSetting.HasLimitCoefficients`).  The bounds of the
marginal parts of the old terms ask that they are coefficients of the old families in the sense of
Core `def:reference-coefficient` (upstream's `Cover.IsRefCoefficient`, a hypothesis of
`KCube_bound`).  This file proves it for the old families of a step
(`ZeroCouplingSetting.IsOldFamilyChain`), with the reference length `ℓ_𝕋/2`, on every torus of the
chain ([WL] `lem:infinite-volume`(ii), Core `cor:infinite-volume-coefficient`).

## Main statements

* `ZeroCouplingSetting.IsFamilyOf.eventually_eq_polPhi_changeLevel`: a family of the order `i + 1`
  in the pair setting of another level which gives a function of the unit fields of the level
  `i + 1` gives it as upstream's `Φ` in that setting, for every chart.
* `ZeroCouplingSetting.exists_isRefCoefficient_isOldFamilyChain`: **`β_{i+1}/N` is a coefficient of
  the old family of the order `i + 1`** with the reference length `ℓ_𝕋/2`.

## Implementation notes

* **Where the rate comes from.**  `HasLimitCoefficients` says that `β_{i+1}` is the limit of the
  moments and nothing on the rate.  The rate is that of Core `cor:infinite-volume-coefficient`: the
  comparison of the moments of two consecutive tori (`lem:polarisation-covering`) for the old
  families, summed along the chain.  It needs the families of the levels below `j + 1` on all the
  later tori, which are the hypothesis of the induction on the level, and nothing on the family of
  the level `j + 1`.
* Upstream's coefficient is that of the trace form `Tr XY`, ours that of `N⁻¹ Tr XY`; hence the
  factor `1/N` (`KCube_bound` has the weights `β_w = N β`).
* The numbers `a₆, C₂₀, δ, C_t, C_*` depend on `L`, `G` and the derived constants `P₀` only.  They
  are chosen before the other numbers of `K`, since upstream's `small_field_step` (Core
  `thm:small-field-step`) takes them before the numbers `ν` of the walks and `κ`, and before the
  setting and the constants `α₀`, `α₁`, `E₀`.

## References

* Core `def:reference-coefficient`, `cor:infinite-volume-coefficient`, `lem:polarisation-covering`,
  `def:old-terms`, `def:polarisation`.
* [WL] `lem:infinite-volume`(ii), `eq:beta-definition`.
-/

@[expose] public section

open Set Filter
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages RetainedSmallField
  RetainedVariational RetainedGauge GaugeGroup Cover

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

namespace ZeroCouplingSetting

variable {P : ZeroCouplingSetting G L} {K : RegularFamilyNumbers G L}
  {hM : K.A.blockThreshold ≤ L ^ P.e} {n m : ℕ} {α₀ α₁ E₀ : ℝ}

/-- **An old family gives a function as upstream's `Φ ∘ ι + const` in the setting of the later
level** (Core `def:polarisation`, `def:old-terms`): let a family of regular terms of the order
`i + 1` in the pair setting of the level `j + 1` give the function `f` of the unit fields of the
level `i + 1` (`IsFamilyOf`).  Then `f = Φ ∘ ι + const` near `0`, for every chart `c` at the trivial
pair of that setting.  The zone of a chart at the trivial pair reads the order only, so `c` is a
chart of the level `i + 1`; and at small radii the family is one of the level `i + 1`
(`exists_pairSpace₂_levelPairSetting_eq`), for which this is `IsFamilyOf.eventually_eq_polPhi`.  The
statement is on the functions near `0`, so nothing is assumed on the radii `α₀`, `α₁`. -/
theorem IsFamilyOf.eventually_eq_polPhi_changeLevel [ConnectedSpace G.carrier] {i : Fin (n + 1)}
    {j : ℕ} {hj : j ≤ n} (hα₀ : 0 < α₀) (hα₁ : 0 < α₁)
    {f : (Fin 4 × Site ((P.chainScales n m).cellNum (i + 1)) →
      GaugeGroup.LieSpace G.lieInput_of_compactSpace) → ℝ}
    {T : RegularTerms (P.levelPairSetting K.A hM n m j hj) (i + 1) α₀ α₁ E₀ K.κ} {const : ℂ}
    (hT : IsFamilyOf (j := i) f T.E const)
    (c : ZoneChart (P.levelSeqDom n m j hj) (P.levelPairSetting K.A hM n m j hj) univ (i + 1)
      (Nat.succ_le_succ i.is_le)) :
    ∀ᶠ B in 𝓝 0, (f B : ℂ) =
      polPhi _ c T.E (zoneField _ (P.levelPairSetting K.A hM n m j hj) (Nat.succ_le_succ i.is_le)
        (P.nn_levelSeqDom i.is_le) B) + const := by
  obtain ⟨a, ha, hc⟩ :=
    exists_eventually_currentPair_levelPairSetting_mem P.odd_L K.isAdmissible
  obtain ⟨s, hs, hspace⟩ := exists_pairSpace₂_levelPairSetting_eq (G := G) K P.odd_L
    (le_trans (by decide : 28 ≤ 49) P.fortyNine_le_L)
  -- radii at which the pair spaces of the two levels are equal
  have hLe : (0 : ℝ) < (L : ℝ) ^ P.e := pow_pos (Nat.cast_pos.2 P.odd_L.pos) _
  obtain ⟨r, hr, hr'⟩ : ∃ r > (0 : ℝ), (L : ℝ) ^ P.e * (r + r) ≤ s :=
    ⟨s / (2 * (L : ℝ) ^ P.e), by positivity, by field_simp; norm_num⟩
  have hsmall : (L : ℝ) ^ P.e * (min (min α₀ r) a + min (min α₁ r) a) ≤ s :=
    (mul_le_mul_of_nonneg_left (add_le_add ((min_le_left _ _).trans (min_le_right _ _))
      ((min_le_left _ _).trans (min_le_right _ _))) hLe.le).trans hr'
  have h₀ : 0 < min α₀ r := lt_min hα₀ hr
  have h₁ : 0 < min α₁ r := lt_min hα₁ hr
  -- the family and the chart in the setting of the level `i + 1`
  obtain ⟨T', hT'⟩ := DomainSeq.exists_regularTerms_of_pairSpace₂_eq
    (D := P.levelTorus n m j hj) (D' := P.levelTorus n m i i.is_le)
    (fun X ↦ (hspace P hM _ _ (lt_min h₀ ha) (lt_min h₁ ha) hsmall n m i j i.is_le hj X).symm)
    (T.mono ((min_le_left _ _).trans (min_le_left _ _)) ((min_le_left _ _).trans (min_le_left _ _)))
  have h := IsFamilyOf.eventually_eq_polPhi (T := T') (hT' ▸ hT)
    (R₀ := refSeqDom L P.odd_L K.A.three_le_L) rfl K.isAdmissible.good
    (.refl _) K.isAdmissible.ϱ_le
    (K.A.two_mul_pow_mc_le_pow_mM (P.levelSeqDom n m i i.is_le) hM)
    ⟨c.hΩ, c.D, c.F₀, c.move, c.inner, c.cont, c.cov⟩
    ((hc P hM h₀ h₁ _).mono fun _ hB X _ ↦ hB X)
  rw [hT'] at h
  exact h

/-- **The coefficients of the earlier steps are reference coefficients of the old families** (Core
`def:reference-coefficient`, `cor:infinite-volume-coefficient`; [WL] `lem:infinite-volume`(ii)): for
good constants `P₀` and `𝔤` simple there are positive numbers `a₆`, `C₂₀`, `δ`, `C_t` and `C_* ≥ 1`
of `prop:polarisation` (`Cover.PolarisationProperty`) and `lem:polarisation-covering` with the
following property for all numbers `K` with the constants `P₀`.  Let `T` be old families of the step
`j + 1` along the chain (`IsOldFamilyChain`), with any constants `α₀, α₁, E₀ > 0`, and let `β_1, …,
β_j` be the limits of the moments of the earlier steps (`HasLimitCoefficients`).  Then on every
torus `𝕋_{m+l}`, for every `i < j` and every chart at the trivial pair, `β_{i+1}/N` is a coefficient
of the family `T i l` with the reference length `ℓ_𝕋/2`.

The moments of the families converge at the rate of `cor:infinite-volume-coefficient`, by the
agreement of consecutive tori (`RegularTermsChain.exists_isRefCoefficient`), and the limit is
`β_{i+1}`, as the moments of a level are those of the step in its own chain
(`tendsto_levelStepMoment`). -/
theorem exists_isRefCoefficient_isOldFamilyChain [ConnectedSpace G.carrier] (hL : Odd L)
    (h3 : 3 ≤ L) (hsimple : G.IsSimple) {P₀ : DerivedConstants G.lieInput_of_compactSpace L}
    (hP₀ : P₀.Good) :
    ∃ a₆ C₂₀ δ Ct Cs : ℝ, 0 < a₆ ∧ 0 < C₂₀ ∧ 0 < δ ∧ 0 < Ct ∧ 1 ≤ Cs ∧
      PolarisationProperty G G.lieInput_of_compactSpace (refSeqDom L hL h3) P₀ a₆ C₂₀ δ Ct ∧
      ∀ {K : RegularFamilyNumbers G L}, K.P₀ = P₀ →
      ∀ {P : ZeroCouplingSetting G L} {hM : K.A.blockThreshold ≤ L ^ P.e} {n m : ℕ}
        {j : Fin (n + 1)} {α₀ α₁ E₀ ρ : ℝ} {ϑ g β : ℕ → ℝ}
        {T : ∀ (i : Fin j) (l : ℕ),
          RegularTerms (P.levelPairSetting K.A hM n (m + l) j j.is_le) (i + 1) α₀ α₁ E₀ K.κ},
        0 < α₀ → 0 < α₁ → 0 < E₀ → IsOldFamilyChain ρ g β (stepCutoff ϑ) T →
        P.HasLimitCoefficients ϑ g β j →
          ∀ (i : Fin j) (l : ℕ) (c : ZoneChart (P.levelSeqDom n (m + l) j j.is_le)
              (P.levelPairSetting K.A hM n (m + l) j j.is_le) univ (i + 1)
              (Nat.succ_le_succ (i.is_lt.le.trans j.is_le))),
            IsRefCoefficient a₆ C₂₀ δ Ct Cs (P.levelSeqDom n (m + l) j j.is_le)
              (P.levelPairSetting K.A hM n (m + l) j j.is_le)
              (Nat.succ_le_succ (i.is_lt.le.trans j.is_le)) c (T i l).toOldFamily (β (i + 1) / N)
              (ellT L (P.e + (m + l) + 1) / 2) := by
  classical
  obtain ⟨a₆, C₂₀, δ, Ct, Cs, ha₆, hC₂₀, hδ, hCt, hCs, hpol, hinf⟩ :=
    RegularTermsChain.exists_isRefCoefficient G.lieInput_of_compactSpace G.isClosed_mats
      G.isConnected_carrier hsimple (refSeqDom L hL h3) P₀ hP₀
  refine ⟨a₆, C₂₀, δ, Ct, Cs, ha₆, hC₂₀, hδ, hCt, hCs, hpol, ?_⟩
  rintro K rfl P hM n m j α₀ α₁ E₀ ρ ϑ g β T hα₀ hα₁ hE₀ hT hβ i l c
  obtain ⟨C, -, hinf⟩ := hinf P.e hα₀ hα₁ hE₀ K.le_κ
  have hMc (l : ℕ) := K.A.two_mul_pow_mc_le_pow_mM (P.levelSeqDom n (m + l) j j.is_le) hM
  -- charts on all the tori, the given one on `𝕋_{m+l}`
  let c' : ∀ l, ZoneChart (P.levelSeqDom n (m + l) j j.is_le)
      (P.levelPairSetting K.A hM n (m + l) j j.is_le) univ (i + 1)
      (Nat.succ_le_succ (i.is_lt.le.trans j.is_le)) :=
    Function.update (fun l ↦ (zone_chart_univ _ G.isClosed_mats (refSeqDom L hL K.A.three_le_L) K.P₀
      K.isAdmissible.good (P.levelSeqDom n (m + l) j j.is_le)
      (P.levelPairSetting K.A hM n (m + l) j j.is_le) rfl (.refl _) K.isAdmissible.ϱ_le (hMc l)
      (Nat.succ_pos i) (Nat.succ_le_succ (i.is_lt.le.trans j.is_le))).some) l c
  -- the families of the order `i + 1` along the chain give the step functionals of the level
  choose const hconst using hT.isFamilyOf i
  let r : RegularTermsChain G.lieInput_of_compactSpace (refSeqDom L hL K.A.three_le_L) K.P₀ P.e
      α₀ α₁ E₀ K.κ (i + 1) fun l ↦
        P.levelStepFunctional g β (stepCutoff ϑ) n (m + l) (i.castLE j.isLt.le) :=
    { rep := fun l ↦
        { S := P.levelSeqDom n (m + l) j j.is_le
          Q := P.levelPairSetting K.A hM n (m + l) j j.is_le
          L_eq := rfl
          mM_eq := rfl
          sameNumbers := .refl _
          ϱ_le := K.isAdmissible.ϱ_le
          blockSize_le := hMc l
          βd_le := K.isAdmissible.βd_le
          one_le := Nat.succ_pos i
          le_k := Nat.succ_le_succ (i.is_lt.le.trans j.is_le)
          nn_eq := P.nn_levelSeqDom (i.is_lt.le.trans j.is_le)
          chart := c' l
          terms := T i l
          const := const l
          eventuallyEq := (hconst l).eventually_eq_polPhi_changeLevel hα₀ hα₁ (c' l) }
      isCover := fun l ↦ P.isCover_levelSeqDom n (m + l) j j.is_le
      thirtyTwo_le := P.thirtyTwo_mul_pow_mul_sp_le_ellT _ (i.is_lt.le.trans j.is_le)
      agree := hT.agree i }
  obtain ⟨b, hrate, href⟩ := hinf r
  -- the limit of the moments is `β_{i+1}`
  have hlim : Tendsto (fun l ↦ P.levelStepMoment ϑ g β n (m + l) (i.castLE j.isLt.le)) atTop
      (𝓝 (β (i + 1))) :=
    (P.tendsto_levelStepMoment (i.castLE j.isLt.le) (hβ i i.is_lt)).comp
      (tendsto_atTop_mono (fun l ↦ Nat.le_add_left l m) tendsto_id)
  obtain rfl : β (i + 1) = b := by
    have hδ₄ : 0 < min δ (((refSeqDom L hL K.A.three_le_L).L : ℝ) ^ P.e)⁻¹ / 4 :=
      div_pos (lt_min hδ (inv_pos.2 (pow_pos (Nat.cast_pos.2 hL.pos) _))) four_pos
    have hside : Tendsto (fun l ↦ ((P.chainScales n (m + l)).cellNum (i + 1) : ℝ)) atTop atTop :=
      (tendsto_natCast_atTop_atTop.comp (Scales.tendsto_cellNum_torusChain (i + 1))).comp
        (tendsto_atTop_mono (fun l ↦ Nat.le_add_left l m) tendsto_id)
    refine tendsto_nhds_unique hlim (tendsto_iff_norm_sub_tendsto_zero.2
      (squeeze_zero (fun _ ↦ norm_nonneg _) hrate ?_))
    simpa using (Real.tendsto_exp_atBot.comp ((hside.const_mul_atTop_of_neg
      (neg_neg_of_pos hδ₄)).atBot_div_const four_pos)).const_mul C
  have h := href l
  simp only [r, c', Function.update_self] at h
  exact h

end ZeroCouplingSetting

end CoreLean.WilsonLoop
