module

public import CoreLean.StepNumbers
public import CoreLean.WilsonLoop.Core.OldFamilyChain
public import CoreLean.WilsonLoop.Core.OldTermData
public import CoreLean.WilsonLoop.Core.StepDataBridge
public import CoreLean.WilsonLoop.Core.StepDataMonoClass
public import CoreLean.WilsonLoop.Core.StepSettingNumbers

/-!
# A level of the chain as a step on the torus — `def:step-setting`, `def:old-terms`

Upstream's `small_field_step` (Core `thm:small-field-step`) speaks of a step: a sequence of domains
with a pair setting, the data `V` with their minimal configuration, and the index set of the old
terms (`RetainedUnit.StepGeometry`); the coupling `g`, the old families and their coefficients
(`RetainedUnit.StepCouplings`); and the cut-offs (`WalkFamilies.StepCut`).  This file gives these
objects for the step `j → j + 1` on a torus `𝕋_m` of the chain, where all the domains are the torus.

## Main definitions

* `leastScale`: the least integer `N_t` with `L^{-N_t} ≤ 𝗆`.
* `ZeroCouplingSetting.levelStepGeometry`: the step on the torus, for any data `D` of the step.
* `ZeroCouplingSetting.levelStepCouplings`: the coupling `g_j`, the old families
  (`oldRegularTerms`) and their coefficients `β_1, …, β_j`, with the reference length `32 M a_j`.
* `IsStepCutoff.toStepCut`: a cut-off of the step as upstream's, the same at every bond.

## Main statements

* `ZeroCouplingSetting.isTorus_levelStepGeometry`: it is a step on the torus.
* `ZeroCouplingSetting.eventually_exists_stepData_one`: the trivial data `V = 1`, `ε₁ = 0` exist in
  the regime.
* `ZeroCouplingSetting.cont_levelStepCouplings`: couplings, coefficients and old families which are
  continuous in a parameter satisfy the hypotheses of `thm:small-field-step`(v)
  (`RetainedUnit.Couplings.Cont`).

## Implementation notes

* **The data are an argument.**  The families are formed with the trivial data, and the identity on
  the torus (`thm:small-field-step`(iii)) is read at other data `D'`; the two steps differ in the
  data only (`levelStepGeometry_withD`, `levelStepCouplings_withD`, by definition).
* The hypothesis `10 M < L^{m_𝕋}` of the walk expansions holds on every torus of the chain, as
  `m_𝕋 = e + m + 1` and `L ≥ 49` (`ten_mul_pow_lt_pow`).

## References

* Core `def:step-setting`, `def:old-terms`, `def:reference-coefficient`, `thm:small-field-step`.
-/

@[expose] public section

open Set Filter
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WalkFamilies

/-- Upstream's cut-offs of a step are determined by their functions. -/
@[ext]
theorem StepCut.ext {Bn : Type*} {εf : ℝ} :
    ∀ {c c' : StepCut Bn εf}, (∀ b, c.χ b = c'.χ b) → c = c'
  | ⟨_, _, _, _, _, _⟩, ⟨_, _, _, _, _, _⟩, h => by
    obtain rfl := funext h
    rfl

end CoreLean.WalkFamilies

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages RetainedSmallField
  RetainedVariational RetainedGauge RetainedUnit WalkFamilies Cover

/-! ### The number of scales of the marginal terms -/

/-- **The least integer `N_t` with `L^{-N_t} ≤ 𝗆`** (Core `def:old-terms`), for `L ≥ 2` and
`𝗆 > 0` (`isLeast_leastScale`). -/
def leastScale (L : ℕ) (mm : ℝ) : ℕ :=
  sInf {i : ℕ | ((L : ℝ) ^ i)⁻¹ ≤ mm}

theorem isLeast_leastScale {L : ℕ} (hL : 1 < L) {mm : ℝ} (hmm : 0 < mm) :
    IsLeast {i : ℕ | ((L : ℝ) ^ i)⁻¹ ≤ mm} (leastScale L mm) := by
  obtain ⟨i, hi⟩ := pow_unbounded_of_one_lt mm⁻¹ (Nat.one_lt_cast.2 hL : (1 : ℝ) < L)
  exact ⟨Nat.sInf_mem ⟨i, inv_le_of_inv_le₀ hmm hi.le⟩, fun _ hi ↦ Nat.sInf_le hi⟩

/-! ### The cut-offs -/

/-- **A cut-off of the step as upstream's cut-offs**: the same function at every bond (Core
`thm:small-field-step`, `thm:fluctuation-integral`), if it has its values in `[0, 1]` on all of
`ℝ`. -/
@[simps]
def IsStepCutoff.toStepCut {χ : ℝ → ℝ} {t : ℝ} (h : IsStepCutoff χ t)
    (h01 : ∀ s, χ s ∈ Set.Icc 0 1) (Bn : Type*) : StepCut Bn t where
  χ _ := χ
  meas _ := h.measurable
  nonneg _ s := (h01 s).1
  le_one _ s := (h01 s).2
  one _ s hs hst := h.eq_one s hs (by linarith)
  zero _ s hs := h.eq_zero s hs

namespace ZeroCouplingSetting

/-- The cut-off of the construction has its values in `[0, 1]`. -/
theorem stepCutoff_mem_Icc (ϑ : ℕ → ℝ) (j : ℕ) (s : ℝ) : stepCutoff ϑ j s ∈ Set.Icc 0 1 :=
  ⟨Set.indicator_nonneg (fun _ _ ↦ zero_le_one) s,
    Set.indicator_apply_le' (fun _ ↦ le_rfl) fun _ ↦ zero_le_one⟩

/-- **The cut-off of the construction is continuous off one point**, its threshold: the hypothesis
on the cut-offs in `thm:small-field-step`(v). -/
theorem continuousAt_stepCutoff {ϑ : ℕ → ℝ} {j : ℕ} {s : ℝ} (hs : s ≠ ϑ j) :
    ContinuousAt (stepCutoff ϑ j) s := by
  rcases hs.lt_or_gt with h | h
  · exact continuousAt_const.congr (Filter.eventually_of_mem (Iio_mem_nhds h) fun x hx ↦
      (Set.indicator_of_mem hx (1 : ℝ → ℝ)).symm)
  · exact continuousAt_const.congr (Filter.eventually_of_mem (Ioi_mem_nhds h) fun x hx ↦
      (Set.indicator_of_notMem (notMem_Iio.2 (le_of_lt hx)) (1 : ℝ → ℝ)).symm)

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L)

/-! ### The geometry -/

/-- **`10 M < L^{m_𝕋}` on the tori of the chain**, as `m_𝕋 = e + m + 1` and `L ≥ 49`: the standing
assumption `20 M a_k < ℓ_𝕋` of the walk expansions (Core, before `thm:walks`). -/
theorem ten_mul_pow_lt_pow (m : ℕ) : 10 * L ^ P.e < L ^ (P.e + m + 1) := by
  have h49 := P.fortyNine_le_L
  calc 10 * L ^ P.e < L * L ^ P.e :=
        Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos (by omega) _)
    _ = L ^ (P.e + 1) := (pow_succ' _ _).symm
    _ ≤ L ^ (P.e + m + 1) := Nat.pow_le_pow_right (by omega) (by omega)

/-- The side `32 M a_j` is at most `ℓ_𝕋` on the tori of the chain. -/
theorem thirtyTwo_mul_gridSide_le_ellT (n m j : ℕ) (hj : j ≤ n) :
    32 * gridSide (P.levelSeqDom n m j hj) (L ^ P.e) j ≤ ellT L (P.e + m + 1) := by
  have h := P.thirtyTwo_mul_gridSide_le_ellT_div_two m hj hj
  have h0 : 0 < gridSide (P.levelSeqDom n m j hj) (L ^ P.e) j :=
    gridSide_pos (P.levelSeqDom n m j hj) P.e j
  linarith

variable {K : RegularFamilyNumbers G L} {ν : SettingNumbers}
  {mm aV0 aV1 B₃ εBF cloc α₀ α₁ E₀ : ℝ} {ρ : RefNumbers}

/-- **The step `j → j + 1` on the torus `𝕋_m` of the chain as upstream's step** (Core
`def:step-setting`, `def:old-terms`), for data `D` of the step with `B₃ ε₁ ≤ c_loc`: the sequence of
the level `j + 1` with its pair setting for the numbers `K`, the old terms on the torus with the
least `N_t` such that `L^{-N_t} ≤ 𝗆`, the region `Λ = 𝕋` and the bonds `𝖻^*(𝕋)`.  The Dirichlet
domain of the walks and the supports of the minimisers and of the pairs are the whole torus. -/
def levelStepGeometry (hν : K.A.HasNumbers ν K.κ) (hM : K.A.blockThreshold ≤ L ^ P.e)
    (hmm : 0 < mm) (n m j : ℕ) (hj : j ≤ n)
    (D : StepData G.lieInput_of_compactSpace (P.levelSeqDom n m j hj) aV0 aV1 B₃ εBF)
    (hD : B₃ * D.ε₁ ≤ cloc) :
    StepGeometry G.lieInput_of_compactSpace (refSeqDom L P.odd_L K.A.three_le_L) K.P₀ ν K.κ mm
      aV0 aV1 B₃ εBF cloc (n + 1) j P.e where
  S := P.levelSeqDom n m j hj
  L_eq := rfl
  k_eq := rfl
  mM_eq := rfl
  step := (P.levelTorus n m j hj).isStepSequence_toSeqDom (Nat.succ_le_succ hj)
    (DomainSeq.torus_Ω_of_lt (by omega))
    (hν.mc_eq ▸ Nat.pow_le_pow_right P.odd_L.pos (K.A.mc_lt_of_blockThreshold_le hM).le)
    P.twentySeven_le_R
  torus := P.thirtyTwo_mul_gridSide_le_ellT n m j hj
  wide := P.ten_mul_pow_lt_pow m
  Q := P.levelPairSetting K.A hM n m j hj
  numbers := P.hasNumbers_levelPairSetting hν hM n m j hj
  ΩD := univ
  isWide := Or.inl rfl
  grid _ _ _ _ := Or.inl rfl
  W := univ
  Wp := univ
  Wp_sub := subset_rfl
  support := WalkFamilies.isWalkSupport_univ _ _ ν.mw ν.RW univ
  near_one _ _ _ _ := mem_univ _
  D := D
  small := hD
  OD := P.levelOldTermData n m j hj (leastScale L mm)
  Nt_least := isLeast_leastScale (L := L) (by have := P.three_le_L; omega) hmm
  Λ := univ
  bs := bStarO (P.levelSeqDom n m j hj) j
  region := .inr ⟨((P.levelSeqDom_Ω n m j hj (j + 1)).trans (ite_eq_left le_rfl)).symm, rfl⟩

section Geometry

variable (hν : K.A.HasNumbers ν K.κ) (hM : K.A.blockThreshold ≤ L ^ P.e) (hmm : 0 < mm)
  (n m j : ℕ) (hj : j ≤ n)
  (D : StepData G.lieInput_of_compactSpace (P.levelSeqDom n m j hj) aV0 aV1 B₃ εBF)
  (hD : B₃ * D.ε₁ ≤ cloc)

/-- **It is a step on the torus** (upstream's `StepGeometry.IsTorus`). -/
theorem isTorus_levelStepGeometry : (P.levelStepGeometry hν hM hmm n m j hj D hD).IsTorus where
  Ω i hi := (P.levelSeqDom_Ω n m j hj i).trans (ite_eq_left hi)
  Λ := rfl
  bs := rfl
  OD := P.isTorus_levelOldTermData n m j hj _

/-- The step with other data is the step for these data. -/
theorem levelStepGeometry_withD
    (D' : StepData G.lieInput_of_compactSpace (P.levelSeqDom n m j hj) aV0 aV1 B₃ εBF)
    (hD' : B₃ * D'.ε₁ ≤ cloc) :
    (P.levelStepGeometry hν hM hmm n m j hj D hD).withD D' hD' =
      P.levelStepGeometry hν hM hmm n m j hj D' hD' :=
  rfl

end Geometry

/-! ### The trivial data -/

/-- **The trivial data exist on the tori of the chain** (Core `thm:small-field-step`: the family is
formed in the torus setting with the trivial data): for numbers at which the data of a step exist
(`RetainedUnit.StepDataExist`), in the regime there are at every level of every torus data of the
step with `V = 1` and `ε₁ = 0`. -/
theorem eventually_exists_stepData_one
    (hData : StepDataExist G.lieInput_of_compactSpace L aV0 aV1 B₃ εBF) :
    ∀ᶠ P : ZeroCouplingSetting G L in regime G L, ∀ (n m j : ℕ) (hj : j ≤ n),
      ∃ D : StepData G.lieInput_of_compactSpace (P.levelSeqDom n m j hj) aV0 aV1 B₃ εBF,
        D.V = 1 ∧ D.ε₁ = 0 := by
  obtain ⟨m₀, a, ha, h⟩ := hData.exists_forall_le_mM
  filter_upwards [eventually_le_pow_e G L (L ^ m₀)] with P hP n m j hj
  have hL : 1 < L := by have := P.three_le_L; omega
  exact h (P.levelSeqDom n m j hj) rfl ((Nat.pow_le_pow_iff_right hL).1 hP)
    (P.ten_mul_pow_lt_pow m) 1 0 (fun _ ↦ G.carrier.one_mem) le_rfl ha.le (regularData_one _ le_rfl)

/-! ### The couplings and the old families -/

/-- **The coupling, the old families and their coefficients at the step `j → j + 1`** (Core
`def:old-terms`, `def:reference-coefficient`): the coupling `g_j`, the families `T` of the orders
`1, …, j` in the pair setting of the level (`oldRegularTerms`), and the coefficients `β`, with the
reference length `32 M a_j`.  That the `β_i/N` are coefficients of the families is a hypothesis
(`HasRefCoefficients`); `exists_hasRefCoefficients` gives it for the old families along the
chain. -/
def levelStepCouplings (hν : K.A.HasNumbers ν K.κ) (hM : K.A.blockThreshold ≤ L ^ P.e)
    (hmm : 0 < mm) (n m j : ℕ) (hj : j ≤ n)
    (D : StepData G.lieInput_of_compactSpace (P.levelSeqDom n m j hj) aV0 aV1 B₃ εBF)
    (hD : B₃ * D.ε₁ ≤ cloc) {g β : ℕ → ℝ} (hg : 0 < g j) (hE₀ : 0 ≤ E₀)
    (T : ∀ i : Fin j, RegularTerms (P.levelPairSetting K.A hM n m j hj) (i + 1) α₀ α₁ E₀ K.κ)
    (href : P.HasRefCoefficients ρ hE₀ T β) :
    StepCouplings ρ (P.levelStepGeometry hν hM hmm n m j hj D hD) α₀ α₁ E₀ where
  g := g j
  g_pos := hg
  T i := (oldRegularTerms hE₀ T i).toOldFamily
  β := β
  ℓr := 32 * gridSide (P.levelSeqDom n m j hj) (L ^ P.e) j
  ℓr_ge := le_rfl
  ref i h1 hij hi :=
    let ⟨c⟩ := zone_chart_univ G.lieInput_of_compactSpace G.isClosed_mats
      (refSeqDom L P.odd_L K.A.three_le_L) K.P₀ K.isAdmissible.good (P.levelSeqDom n m j hj)
      (P.levelPairSetting K.A hM n m j hj) rfl (.refl _) K.isAdmissible.ϱ_le
      (K.A.two_mul_pow_mc_le_pow_mM (P.levelSeqDom n m j hj) hM) h1 hi
    ⟨c, href i h1 hij hi c⟩

/-- The couplings of the step with other data are the couplings for these data. -/
theorem levelStepCouplings_withD (hν : K.A.HasNumbers ν K.κ) (hM : K.A.blockThreshold ≤ L ^ P.e)
    (hmm : 0 < mm) (n m j : ℕ) (hj : j ≤ n)
    (D D' : StepData G.lieInput_of_compactSpace (P.levelSeqDom n m j hj) aV0 aV1 B₃ εBF)
    (hD : B₃ * D.ε₁ ≤ cloc) (hD' : B₃ * D'.ε₁ ≤ cloc) {g β : ℕ → ℝ} (hg : 0 < g j) (hE₀ : 0 ≤ E₀)
    (T : ∀ i : Fin j, RegularTerms (P.levelPairSetting K.A hM n m j hj) (i + 1) α₀ α₁ E₀ K.κ)
    (href : P.HasRefCoefficients ρ hE₀ T β) :
    (P.levelStepCouplings hν hM hmm n m j hj D hD hg hE₀ T href).withD D' hD' =
      P.levelStepCouplings hν hM hmm n m j hj D' hD' hg hE₀ T href :=
  rfl

/-- **Continuity in the couplings** (Core `thm:small-field-step`(v), its hypothesis; upstream's
`Couplings.Cont`): if the coupling `g_j(h)`, the coefficients `β_i(h)`, `1 ≤ i ≤ j`, and the old
families `T_h` at the real pairs (`ContinuousAtRealPairs`) are continuous in a parameter `h`, then
so are the couplings of the step. -/
theorem cont_levelStepCouplings (hν : K.A.HasNumbers ν K.κ) (hM : K.A.blockThreshold ≤ L ^ P.e)
    (hmm : 0 < mm) (n m j : ℕ) (hj : j ≤ n)
    (D : StepData G.lieInput_of_compactSpace (P.levelSeqDom n m j hj) aV0 aV1 B₃ εBF)
    (hD : B₃ * D.ε₁ ≤ cloc) {Pm : Type} [TopologicalSpace Pm] {g β : Pm → ℕ → ℝ}
    (hg : ∀ h, 0 < g h j) (hE₀ : 0 ≤ E₀)
    (T : Pm → ∀ i : Fin j,
      RegularTerms (P.levelPairSetting K.A hM n m j hj) (i + 1) α₀ α₁ E₀ K.κ)
    (href : ∀ h, P.HasRefCoefficients ρ hE₀ (T h) (β h))
    (hgc : Continuous fun h ↦ g h j) (hβc : ∀ i ≤ j, 1 ≤ i → Continuous fun h ↦ β h i)
    (hT : ∀ i : Fin j, ContinuousAtRealPairs (P.levelPairSetting K.A hM n m j hj) (i + 1) α₀ α₁
      fun h ↦ (T h i).E) :
    Couplings.Cont (P.levelStepGeometry hν hM hmm n m j hj D hD) fun h ↦
      P.levelStepCouplings hν hM hmm n m j hj D hD (hg h) hE₀ (T h) (href h) := by
  refine ⟨hgc, fun i h1 hij ↦ hβc i hij h1, fun i h1 hij X hX z hz q hq hq₁ hq₂ ↦ ?_,
    fun _ _ _ ↦ rfl⟩
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.1 h1)
  -- the class of the families is the whole space, at every parameter
  refine continuous_iff_continuousAt.2 fun h₀ ↦ ?_
  have h := hT ⟨i, hij⟩ X hX z hz q (hq h₀) hq₁ hq₂
  refine (h.congr fun h ↦ ?_).continuousAt
  exact congrArg (fun T' : RegularTerms (P.levelPairSetting K.A hM n m j hj) (i + 1) α₀ α₁ E₀ K.κ ↦
    T'.E X q z) (oldRegularTerms_succ (hE₀ := hE₀) (T := T h) ⟨i, hij⟩).symm

end ZeroCouplingSetting

end CoreLean.WilsonLoop

end
