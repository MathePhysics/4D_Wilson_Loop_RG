module

public import CoreLean.WilsonLoop.Core.LevelFamilyIdentity
public import CoreLean.WilsonLoop.Core.LogNormalisation
public import CoreLean.WilsonLoop.Core.StepGaussianCoordinates
public import CoreLean.WilsonLoop.Core.StepUnitFormSetting

/-!
# The order-zero sum of a step is the logarithm of the normalisation of its level

## Main result

`ZeroCouplingSetting.exists_levelNormalisationStep` gives one threshold for all levels
and tori of a chain. Its conclusion `LevelNormalisationStep.total` gives the clause of
`IsNormalisationFamilyOn` with `levelZeroConstant` at one configuration.

## Proof

On the regular minimal configurations the setting of the step casts to the setting of
the level. The projected quadratic form is therefore the form of the level even when
the logarithm radii in the two settings differ. The Euclidean change of variables has
factor one. The additive constant comes entirely from the reference Gaussian of the
determinant expansion and the scaling of the central determinants: the logarithm of the
normalisation is that of the Gaussian integral plus `3 d N_c log L + Σ_c 𝗓_c`
(`IsRealUnitAverage.log_centralFactor_eq`), with the numbers `𝗓_c` of the step
(`FluctStep.sum_zJ_eq_sum_realJacobianTerm`).

## References

[WL] `eq:gaussian-normalisation`, `lem:zero-coupling-family`, `eq:zero-coupling-family`.
Core `eq:unit-form`, `lem:jacobian-factor`.
-/

@[expose] public section

open Set MeasureTheory
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SequenceIndex SequenceAverages MultiscaleAverages RetainedGauge RetainedUnit
  GaugeGroup WalkFamilies

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

omit [NeZero N] [CompactSpace G.carrier] in
private lemma loops_of_castsTo {S : SeqDom} {j m : ℕ} [NeZero (S.L * m)]
    {em : nn (hS S) S.mT S.k (j + 1) = m} {e : nn (hS S) S.mT S.k j = S.L * m}
    {r r₀ : ℝ} {σ : CoordSetting G r₀ (hS S) S.mT S.k j}
    {sets : CoordinateSets S.L m} {V : Config N (S.L * m)}
    (H : σ.CastsTo em e sets V) (hj : j < S.k) (hr : G.IsLogRadius r)
    (hV : IsCoordinateSetting G r sets V V) :
    ∀ c ∈ σ.cset, (σ.Vref.cast (S.nn_eq_L_mul hj)).AvgLoopsLtAt r S.L c.1 c.2 := by
  have h := fun c hc ↦ H.avgLoopsLtAt (c := c) hr hV hc
  obtain ⟨-, -, rfl⟩ := H
  subst em
  exact h

/-- **The form in the Gaussian of a step** (Core `eq:unit-form`).
The two-block and layer equalities use regularity of the fine field. For the logarithms
one uses the loops in our coordinate setting, so the radius of `σ` can be arbitrary. -/
theorem DomainSeq.unitRealForm_eq_of_castsTo
    {S : Scales} {p : ℕ} {hp : p ≤ S.mT} {R : ℕ} [NeZero R] (D : DomainSeq S p hp R)
    {r rM α : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput) (hRM : 2 * S.L ≤ R * S.L ^ p)
    (hα : 0 ≤ α) (hc : α ≤ regAvgSmallConst G r S.L)
    {j : ℕ} (hj : j + 1 ≤ S.k) {U : GField G S.size}
    (hU : ∀ i ≤ j, D.HasSmallPlaquettes i U α)
    {σ : CoordSetting G (r0 (hS D.toSeqDom) rM) (hS D.toSeqDom) D.toSeqDom.mT D.toSeqDom.k j}
    (hO : ∀ z, z ∈ stepO D.toSeqDom j)
    (hcs : ∀ c, c ∈ σ.cset ↔ c ∈ cO D.toSeqDom j)
    (href : σ.Vref = averaged D.toSeqDom (U.toConfig.cast D.size_eq_N0) j)
    {V : Config N (S.L * S.cellNum (j + 1))}
    (H : σ.CastsTo (D.cellNum_eq_nn hj).symm (D.nn_toSeqDom_eq_L_mul_cellNum hj)
      (D.stepCoordinateSets j hj) V)
    (hV : IsCoordinateSetting G r (D.stepCoordinateSets j hj) V V)
    (J : Form1 N S.size) (he : (D.stepData r j hj U.toConfig J).config = V)
    (B : Form1 N (nn (hS D.toSeqDom) D.toSeqDom.mT D.toSeqDom.k j))
    (A : (D.stepCoordinateSets j hj).starBonds → LieSpace hG)
    (hB : Form1.cast (D.nn_toSeqDom_eq_L_mul_cellNum hj) B =
      lieForm hG (D.stepCoordinateSets j hj).starBonds A) :
    (RetainedUnit.unitForm hG D.toSeqDom j univ (U.toConfig.cast D.size_eq_N0)
      (Form1.cast (D.size_eq_N0_oldSeq j) J) σ (σ.Cmap B)).re =
      unitRealForm hG (D.stepData r j hj U.toConfig J) (D.stepCoordinateSets j hj).starBonds A := by
  have hσ : σ.IsUnitFormSetting hj r (U.toConfig.cast (D.size_eq_N0_oldSeq j))
      ((D.stepCoordinateSets j hj).cast D.toSeqDom_L.symm (D.cellNum_eq_nn hj)) := by
    refine ⟨?_, ?_, Finset.ext fun c ↦ (hcs c).trans
      (D.mem_coarse_cast_stepCoordinateSets hj).symm, fun _ _ ↦ Or.inl (hO _),
      loops_of_castsTo H hj hr hV⟩
    · intro c h b hb
      rw [href]
      exact (D.Mpow_eq_averaged_of_inBc hr hRM hα hc (hU j le_rfl) hj ((hcs c).1 h) hb).symm
    · intro y hy b hb
      rw [href]
      exact (D.Mpow_eq_averaged_of_bm hr hα hc (hU j le_rfl) hj hy hb).symm
  have hagree := D.stepData_pair_agreesWithHolomorphic_of_hasSmallPlaquettes hr hRM hα hc hU hj J
  have hf := D.unitForm_stepData_cast_eq_unitForm hG (hagree.blockOperator_torus hG rfl rfl).symm
    (hagree.H1_torus hG rfl rfl).symm hσ (X := σ.Cmap B)
    (fun _ h ↦ (h (Or.inl (hO _))).elim)
  rw [← hf, unitRealForm_apply, UnitFormData.proj, he]
  erw [H.cast_Cmap_eq_unitProj_lieForm hj hr hV hB]
  rfl

namespace ZeroCouplingSetting

open RetainedSmallField SeqDom RetainedVariational

variable {L : ℕ} (P : ZeroCouplingSetting G L)

/-- **The constant of [WL] `eq:zero-coupling-family`**, `3 d N_c log L + (N/2) log(2π/γ_r)`, with
`d = dim 𝔤`, `N_c` the number of the coarse bonds and `N = d · #𝖻'^*` the dimension of the free
field. At fixed reference precision `γ_r` it depends only on the torus and the level. The sign
convention is `Σ_z E₀ = log Z - const`. -/
def levelZeroConstant (n m j : ℕ) (hj : j ≤ n) (γr : ℝ) : ℝ :=
  3 * Module.finrank ℝ (LieSpace G.lieInput_of_compactSpace) * (P.levelSets n m j hj).coarse.card *
      Real.log L +
    ((Module.finrank ℝ (LieSpace G.lieInput_of_compactSpace) *
      (P.levelSets n m j hj).starBonds.card : ℕ) : ℝ) / 2 * Real.log (2 * Real.pi / γr)

/-- The comparison at a single regular configuration ([WL] `lem:zero-coupling-family`).
The integral is written in the free variables of `gaussianNormalisation_eq`, with quadratic form
`C* Δ C`. -/
structure LevelNormalisationStep (n m j : ℕ) (hj : j ≤ n) (U : GField G (P.chainScales n m).size)
    (E : TermFamily (N := N) (P.levelSeqDom n m j hj)) (γr gauss : ℝ) : Prop where
  /-- No volume factor is lost in passing to functions on the free bonds. -/
  gaussian : gauss = ∫ A, Real.exp (-unitRealForm G.lieInput_of_compactSpace
    (P.levelUnitData n m j hj U.toConfig) (P.levelSets n m j hj).starBonds A / 2)
  /-- The normalisation is positive. -/
  pos : 0 < P.levelNormalisation n m j hj U.toConfig
  /-- The clause of `IsNormalisationFamilyOn` at `U`. -/
  total : P.levelTotal n m j hj E U.toConfig =
    (Real.log (P.levelNormalisation n m j hj U.toConfig) : ℂ) - P.levelZeroConstant n m j hj γr

private theorem exists_levelStepSetting (hRM : 2 * L ≤ P.R * L ^ P.e) :
    ∃ β > (0 : ℝ),
      ∀ {n m j : ℕ} (hj : j ≤ n) {α : ℝ}, 0 ≤ α → α ≤ β →
      ∀ U ∈ P.chainRegularLevel n m α (j + 1) (Nat.succ_le_succ hj),
      let T := P.levelTorus n m j hj
      let hj' : j + 1 ≤ (P.chainScales n m).k := Nat.succ_le_succ hj
      let d := P.levelUnitData n m j hj U.toConfig
      let sets := P.levelSets n m j hj
      ∀ {rM : ℝ} {σ : CoordSetting G (r0 (hS T.toSeqDom) rM) (hS T.toSeqDom)
        T.toSeqDom.mT T.toSeqDom.k j} {A₀ : Config N (SequenceAverages.N0 T.toSeqDom)},
        A₀ = U.toConfig.cast T.size_eq_N0 → (∀ z, z ∈ stepO T.toSeqDom j) →
        (∀ c, c ∈ σ.cset ↔ c ∈ cO T.toSeqDom j) →
        (∀ b, b ∈ σ.bset ↔ b ∈ bOext T.toSeqDom j) →
        σ.Vref = averaged T.toSeqDom A₀ j →
        σ.CastsTo (T.cellNum_eq_nn hj').symm (T.nn_toSeqDom_eq_L_mul_cellNum hj')
          sets d.config ∧ IsRealCoordinateSetting G P.r sets d.config d.config ∧
        ∀ B A, Form1.cast (T.nn_toSeqDom_eq_L_mul_cellNum hj') B =
            lieForm G.lieInput_of_compactSpace sets.starBonds A →
          (RetainedUnit.unitForm G.lieInput_of_compactSpace T.toSeqDom j univ A₀
            (current (PairConcrete.aC (oldSeq T.toSeqDom j)) G.lieInput_of_compactSpace A₀)
            σ (σ.Cmap B)).re =
            unitRealForm G.lieInput_of_compactSpace d sets.starBonds A := by
  obtain ⟨β, hβ, hcast⟩ := exists_castsTo_torusReference G.lieInput_of_compactSpace
    P.isLogRadius L
  refine ⟨min β (regAvgSmallConst G P.r L),
    lt_min hβ (regAvgSmallConst_pos G P.isLogRadius.pos P.odd_L.pos), ?_⟩
  intro n m j hj α hα hαβ U hU
  let T := P.levelTorus n m j hj
  have hj' : j + 1 ≤ (P.chainScales n m).k := Nat.succ_le_succ hj
  dsimp only
  intro rM σ A₀ hbg hO hcs hbs href
  subst A₀
  obtain ⟨hV, hσ⟩ := hcast (S := P.chainScales n m) rfl hRM hα
    (hαβ.trans (min_le_left _ _)) hj' U hU
  have hb : ∀ b, b ∈ σ.bset ↔ b ∈ bO T.toSeqDom j :=
    fun b ↦ ⟨fun _ ↦ Or.inl (hO _), fun h ↦ (hbs b).2 (Or.inl h)⟩
  have H := hσ hcs hb href
  have hreal := IsRealCoordinateSetting.of_gField hV
  rw [torusReference_fieldAverage hj' hU.1] at hV H hreal
  let hG := G.lieInput_of_compactSpace
  let J := current ((P.chainScales n m).spacing 0 : ℂ) hG U.toConfig
  have he := T.config_stepData_toConfig P.isLogRadius j hj' U J
  have hsmall : ∀ i ≤ j, T.HasSmallPlaquettes i U α := fun i hi ↦
    DomainSeq.HasSmallPlaquettes.of_restrict_mem_regularFields_univ hG hα hU.2
      (hi.trans (Nat.le_of_succ_le hj'))
  have hf := T.unitRealForm_eq_of_castsTo P.isLogRadius hG hRM hα
    (hαβ.trans (min_le_right _ _)) hj' hsmall hO hcs href H hV J he
  rw [← he] at H hreal
  refine ⟨H, hreal, ?_⟩
  rw [aC_oldSeq]
  erw [← T.cast_current_spacing_zero hG j U.toConfig]
  intro B A hB
  unfold levelUnitData torusUnitData levelSets
  rw [← hf B A hB]
  rfl

private lemma levelNormalisationStep_of_factors {n m j : ℕ} {hj : j ≤ n}
    {U : GField G (P.chainScales n m).size} {E : TermFamily (N := N) (P.levelSeqDom n m j hj)}
    {γr gauss : ℝ} {Nf : ℕ}
    (hreal : IsRealCoordinateSetting G P.r (P.levelSets n m j hj)
      (P.levelUnitData n m j hj U.toConfig).config (P.levelUnitData n m j hj U.toConfig).config)
    (hpos : 0 < gauss)
    (hdim : Nf = Module.finrank ℝ (LieSpace G.lieInput_of_compactSpace) *
      (P.levelSets n m j hj).starBonds.card)
    (hg : gauss = ∫ A, Real.exp (-unitRealForm G.lieInput_of_compactSpace
      (P.levelUnitData n m j hj U.toConfig) (P.levelSets n m j hj).starBonds A / 2))
    (ht : P.levelTotal n m j hj E U.toConfig =
      ((Real.log gauss - Nf / 2 * Real.log (2 * Real.pi / γr) : ℝ) : ℂ) +
        ((∑ c ∈ (P.levelSets n m j hj).coarse, realJacobianTerm G.lieInput_of_compactSpace P.r
          (P.chainScales n m).L (P.levelUnitData n m j hj U.toConfig).config c : ℝ) : ℂ)) :
    P.LevelNormalisationStep n m j hj U E γr gauss := by
  have hm := (P.chainScales n m).three_le_cellNum_succ
    (show j + 1 ≤ (P.chainScales n m).k from Nat.succ_le_succ hj)
  have hV := hreal.isRealUnitAverage G.lieInput_of_compactSpace P.isLogRadius
    P.odd_L (le_trans (by norm_num) hm)
  have hZ : P.levelNormalisation n m j hj U.toConfig =
      centralFactor G.lieInput_of_compactSpace P.r (P.chainScales n m).L
        (P.levelUnitData n m j hj U.toConfig).config (P.levelSets n m j hj).coarse * gauss := by
    have h := gaussianNormalisation_eq (r := P.r) (hG := G.lieInput_of_compactSpace)
      (S := P.chainScales n m) (e := P.e) (he := Scales.le_mT_torusChain) (R := P.R) (n := j)
      (hn := Nat.succ_le_succ hj) (U := U.toConfig) hV
    rw [hg, levelNormalisation, h, ← P.levelUnitData_sets n m j hj U.toConfig, levelUnitData]
  have hc := hV.centralFactor_pos G.lieInput_of_compactSpace
  have hlog := hV.log_centralFactor_eq G.lieInput_of_compactSpace P.odd_L.pos.ne'
  change _ = 3 * _ * _ * Real.log L + _ at hlog
  refine ⟨hg, hZ ▸ mul_pos hc hpos, ?_⟩
  rw [ht, hZ, Real.log_mul hc.ne' hpos.ne', hlog, hdim, levelZeroConstant]
  push_cast
  ring

/-- **Comparison of a torus step with the normalisation of its level** ([WL]
`lem:zero-coupling-family`). One regularity threshold works for the entire chain.
We derive `CastsTo` from the identification of the sequence and the background, so no
separate agreement of the reference fields or of logarithm radii is required. -/
theorem exists_levelNormalisationStep [ConnectedSpace G.carrier] :
    ∃ β > (0 : ℝ),
      ∀ {n m j : ℕ} (hj : j ≤ n) {α : ℝ}, 0 ≤ α → α ≤ β →
      ∀ U ∈ P.chainRegularLevel n m α (j + 1) (Nat.succ_le_succ hj),
      ∀ {hG : G.LieInput} {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L}
        {ν : SettingNumbers} {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k mM : ℕ} {ρ : RefNumbers}
        {α₀ α₁ E₀ : ℝ} {𝔫 : FluctNums}
        {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k j mM}
        {𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀} (X : FluctStep 𝔫 𝒢 𝒞)
        (eS : 𝒢.S = P.levelSeqDom n m j hj), 𝒢.Λ = univ → 𝒢.ΩD = univ →
        𝒢.D.U = U.toConfig.cast ((P.size_eq_N0_levelSeqDom hj).trans
          (congrArg SequenceAverages.N0 eS.symm)) →
        ∀ E : TermFamily (N := N) (P.levelSeqDom n m j hj),
          X.ZeroIdentity (eS.symm ▸ E) →
            P.LevelNormalisationStep n m j hj U E 𝔫.F.γr X.gauss := by
  have hRM : 2 * L ≤ P.R * L ^ P.e :=
    (le_trans (by have := P.K.twentyOne_mul_le_R₂; omega : 2 * L ≤ P.K.R₂)
      (Nat.le_mul_of_pos_right _ (pow_pos P.odd_L.pos _))).trans P.R₂_mul_le
  obtain ⟨β, hβ, hstep⟩ := P.exists_levelStepSetting hRM
  refine ⟨β, hβ, ?_⟩
  intro n m j hj α hα hαβ U hU hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k mM ρ α₀ α₁ E₀ 𝔫
    𝒢 𝒞 X eS hΛ hΩ hbg E hid
  have eh : hG = G.lieInput_of_compactSpace := Subsingleton.elim _ _
  subst hG
  obtain ⟨S, _, _, _, _, _, _, _, _, ΩD, _⟩ := 𝒢
  change S = _ at eS
  change ΩD = univ at hΩ
  subst S hΩ
  have hO : ∀ z, z ∈ stepO (P.levelSeqDom n m j hj) j :=
    fun z ↦ X.inner.sub (Set.eq_univ_iff_forall.1 hΛ z)
  obtain ⟨H, hreal, hf⟩ := hstep hj hα hαβ U hU hbg hO X.bg.st.2.1 X.bg.st.2.2 X.Vref_eq_avg
  have hT := H.mem_bStar_iff (Nat.succ_le_succ hj)
  have hdim := X.dim_eq_card_star hΛ _ _ hT
  have hg := X.gauss_eq_integral hΛ _ _ hT
    (unitRealForm G.lieInput_of_compactSpace (P.levelUnitData n m j hj U.toConfig)
      (P.levelSets n m j hj).starBonds)
    (fun B A hB ↦ by rw [← hf B A hB])
  refine P.levelNormalisationStep_of_factors hreal hid.pos hdim hg ?_
  refine Eq.trans ?_ (congrArg (_ + ·) (X.sum_zJ_eq_sum_realJacobianTerm hΛ P.isLogRadius H hreal))
  rw [levelTotal]
  erw [← hbg]
  exact hid.total

end ZeroCouplingSetting

end CoreLean.WilsonLoop
