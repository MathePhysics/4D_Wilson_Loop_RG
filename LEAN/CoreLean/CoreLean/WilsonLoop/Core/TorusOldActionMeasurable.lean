module

public import CoreLean.WilsonLoop.Core.TorusStepMeasurable

/-!
# The old action of a torus is Borel along chains of data

The fluctuation integral of the step `n → n + 1` on a torus (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`, `thm:small-field-step`(iii), `eq:step-torus-identity`)
reads the old action `E_n` at the moved minimisers `U_n(A)`, and its integrand must be Borel in
`A`.  The old action of the Lean (`torusOldAction`) is the sum of the step functionals of the
earlier levels at the averages of the configuration,
`E_j(U) = Σ_{i < j} (F_{i+1}(M^{i+1} U) - β_{i+1} A(U))`, each `F_{i+1}` the logarithm of a
Gaussian normalisation and of a fluctuation integral whose integrand reads `E_i` again.  So its
measurability is an induction on the levels, along sets `𝒲_i` of data of the levels which the
moves of the fluctuations and the backgrounds map into each other (`IsOldActionMeasurableChain`),
on which the objects of the steps are meaningful.  The fluctuation integrals are integrals of
jointly Borel functions against the Gaussian measures of a Borel family of forms
(`Measurable.integral_gaussianOfForm`).

## Main definitions

* `torusAveragesIn`: the configurations whose averages of the levels `1, …, j` lie in given sets of
  data.
* `IsOldActionMeasurableChain`: sets `𝒲_i` of data of the levels `i ≤ n` at which the reference
  field of the step is a setting of the coordinates, the average of the step is real, the form `Γ`
  is Borel, and which the backgrounds and the moved minimisers of the fluctuations map into the
  configurations with averages in the earlier sets; with the minimisers of the levels Borel.

## Main statements

* `measurable_gaussianNormalisation_torusBackground`: `Z^{(n)}(U_{n+1}(W))` is Borel along a Borel
  family of fields at which the average of the step is real and `Γ` is Borel.
* `IsOldActionMeasurableChain.measurable_torusOldAction`: **the old action of every level is Borel
  on the configurations whose averages lie in the chain**.
* `IsOldActionMeasurableChain.measurable_torusLevelFunctional`: the step functionals are Borel on
  the sets of the chain.
* `IsOldActionMeasurableChain.measurable_domRestrict_torusMovedExponent`: the moved exponent
  `𝐏 + E_j(U_j(A))` of a datum of the chain is Borel on the set `g_j ‖A(b)‖ ≤ t_j`.

## Implementation notes

* **Sets of data.**  The step functional `F_{i+1}` is a function of the data `W` of the level
  `i + 1`; its integrand reads `E_i` at the moved minimisers `U_i(A)` and at the background
  `U_{i+1}(W)`, which read `F_{i'}` at their averages of the levels `i' ≤ i`.  The chain is
  therefore a family of sets of data, and the old action is Borel on the configurations all of
  whose averages lie in it (`torusAveragesIn`), a set decreasing in the level.
* **The form `Γ`** is asked to be Borel jointly in the datum of the chain and the fluctuation; the
  Gaussian normalisation is then Borel (`gaussianNormalisation_eq`), the average being real.

## References

* Core `thm:small-field-step`(iii), `eq:step-torus-identity`, `eq:localised-action`,
  `def:old-terms`, `def:regular-terms`, `thm:fluctuation-integral`.
* [WL] `eq:gaussian-normalisation`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ}

open _root_.CoreLean.GaugeGroup

section Torus

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r}
  {hG : G.LieInput} {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] {a₀v a₁v : ℝ}

/-! ### The Gaussian normalisation -/

/-- **The Gaussian normalisation `Z^{(n)}(U_{n+1}(W))` is Borel along a Borel family of fields**
([WL] `eq:gaussian-normalisation`) at which the reference field is a setting of the coordinates,
the average of the step is real, and the form `Γ` is Borel jointly in the parameter and the
fluctuation: there `Z^{(n)} = z^{(n)} ∫ e^{-⟨A, Γ A⟩/2} dA` (`gaussianNormalisation_eq`), the
factor `z^{(n)}` of the central bonds is Borel (`measurable_centralFactor`) and so is the integral
of a jointly Borel function (`StronglyMeasurable.integral_prod_right`). -/
theorem measurable_gaussianNormalisation_torusBackground {n : ℕ} {hn : n + 1 ≤ S.k}
    {α : Type*} [MeasurableSpace α] {W : α → GField G (S.cellNum (n + 1))}
    (hU : Measurable fun x ↦ torusBackground hr hG S e he R a₀v a₁v (n + 1) hn (W x))
    (hset : ∀ x, IsCoordinateSetting G r (torusStepSets S e he R n hn)
      (torusReference hr hG S e he R a₀v a₁v n hn (W x)).toConfig
      (torusReference hr hG S e he R a₀v a₁v n hn (W x)).toConfig)
    (hreal : ∀ x, IsRealUnitAverage G r S.L (torusUnitData hG S e he R r n hn
        (torusBackground hr hG S e he R a₀v a₁v (n + 1) hn (W x)).toConfig).config
      (torusStepSets S e he R n hn).coarse)
    (hΓ : Measurable fun p : α × TorusFluct hG S e he R n hn ↦
      torusGaussForm hr hG S e he R a₀v a₁v n hn (W p.1) p.2) :
    Measurable fun x ↦ gaussianNormalisation hG S e he R r n hn
      (torusBackground hr hG S e he R a₀v a₁v (n + 1) hn (W x)).toConfig := by
  have hm : 2 ≤ S.cellNum (n + 1) := Nat.le_of_succ_le (S.three_le_cellNum_succ hn)
  -- the configuration of the data of the step is the reference field
  have hconf : ∀ x, (torusUnitData hG S e he R r n hn
      (torusBackground hr hG S e he R a₀v a₁v (n + 1) hn (W x)).toConfig).config =
      (torusReference hr hG S e he R a₀v a₁v n hn (W x)).toConfig := fun x ↦ by
    rw [torusUnitData, DomainSeq.config_stepData_toConfig (hr := hr),
      torusReference_eq_fieldAverage]
  have hmem : ∀ x, torusReference hr hG S e he R a₀v a₁v n hn (W x) ∈
      {V : GField G (S.L * S.cellNum (n + 1)) |
        ∀ c ∈ (torusStepSets S e he R n hn).coarse, V.toConfig.AvgLoopsLtAt r S.L c.1 c.2} :=
    fun x c hc ↦ by
      obtain ⟨u, A, h⟩ := (hset x).near c hc
      exact h.avgLoopsLtAt hr S.odd_L hm (unitNearRadius_le_unitRadius hr.pos S.odd_L.pos)
  have hcf := (measurable_centralFactor hG S.odd_L hr.lt_one.le
    (torusStepSets S e he R n hn).coarse).comp
    ((measurable_torusReference_comp hr hG S e he R a₀v a₁v n hn hU).subtype_mk (h := hmem))
  have hI : Measurable fun x ↦ ∫ y, Real.exp
      (-torusGaussForm hr hG S e he R a₀v a₁v n hn (W x) y / 2) :=
    (StronglyMeasurable.integral_prod_right
      (f := fun x y ↦ Real.exp (-torusGaussForm hr hG S e he R a₀v a₁v n hn (W x) y / 2))
      (Real.measurable_exp.comp (hΓ.neg.div_const 2)).stronglyMeasurable).measurable
  have key : (fun x ↦ gaussianNormalisation hG S e he R r n hn
      (torusBackground hr hG S e he R a₀v a₁v (n + 1) hn (W x)).toConfig) = fun x ↦
      centralFactor hG r S.L (torusReference hr hG S e he R a₀v a₁v n hn (W x)).toConfig
        (torusStepSets S e he R n hn).coarse *
      ∫ y, Real.exp (-torusGaussForm hr hG S e he R a₀v a₁v n hn (W x) y / 2) :=
    funext fun x ↦ by
      rw [gaussianNormalisation_eq (hreal x), hconf]
      rfl
  rw [key]
  exact (hcf :).mul hI

/-- **The form `Γ` is Borel jointly in a datum of a set and the fluctuation** where it is continuous
in the configuration and the fluctuation on a set `𝒰` of configurations which contains the minimal
configurations `U_{n+1}(W)` of the data of the set, these being Borel functions of the data. -/
theorem measurable_torusGaussForm_of_continuousOn {n : ℕ} {hn : n + 1 ≤ S.k}
    {𝒲 : Set (GField G (S.cellNum (n + 1)))} {𝒰 : Set (GField G S.size)}
    (hΓ : ContinuousOn (fun q : GField G S.size × TorusFluct hG S e he R n hn ↦
      unitRealForm hG (torusUnitData hG S e he R r n hn q.1.toConfig)
        (torusStepSets S e he R n hn).starBonds q.2) (𝒰 ×ˢ univ))
    (hU : Measurable (torusBackground hr hG S e he R a₀v a₁v (n + 1) hn))
    (h𝒰 : ∀ W ∈ 𝒲, torusBackground hr hG S e he R a₀v a₁v (n + 1) hn W ∈ 𝒰) :
    Measurable fun p : 𝒲 × TorusFluct hG S e he R n hn ↦
      torusGaussForm hr hG S e he R a₀v a₁v n hn p.1 p.2 := by
  have h := hΓ.domRestrict.measurable.comp
    (((hU.comp (measurable_subtype_coe.comp measurable_fst)).prodMk measurable_snd).subtype_mk
      (h := fun p : 𝒲 × TorusFluct hG S e he R n hn ↦ Set.mk_mem_prod (h𝒰 _ p.1.2) (mem_univ _)))
  dsimp only [Function.comp_def, Set.domRestrict_apply] at h
  with_reducible simpa only [torusGaussForm_eq_unitRealForm] using h

/-! ### Chains of data for the measurability of the old action -/

variable (hr S) in
/-- **The configurations whose averages of the levels `1, …, j` lie in given sets of data**
`𝒲_i` of the levels: `M^{i+1} U ∈ 𝒲_{i+1}` for `i + 1 ≤ j`.  The old action of the level `j`
reads the step functionals of these levels at these averages (`torusOldAction`). -/
def torusAveragesIn (𝒲 : (i : ℕ) → Set (GField G (S.cellNum i))) (j : ℕ) :
    Set (GField G S.size) :=
  {U | ∀ i (hi : i + 1 ≤ S.k), i + 1 ≤ j → fieldAverage S hr (i + 1) hi U ∈ 𝒲 (i + 1)}

omit [NeZero N] in
/-- The configurations with averages in the sets decrease with the level. -/
theorem torusAveragesIn_anti {𝒲 : (i : ℕ) → Set (GField G (S.cellNum i))} {j j' : ℕ}
    (h : j ≤ j') : torusAveragesIn hr S 𝒲 j' ⊆ torusAveragesIn hr S 𝒲 j :=
  fun _ hU i hi hij ↦ hU i hi (hij.trans h)

omit [NeZero N] in
/-- The average of the level `j + 1` of a configuration with averages in the sets up to the level
`j + 1` lies in `𝒲_{j+1}`. -/
theorem fieldAverage_mem_of_mem_torusAveragesIn {𝒲 : (i : ℕ) → Set (GField G (S.cellNum i))}
    {j : ℕ} (hj : j + 1 ≤ S.k) {U : GField G S.size} (hU : U ∈ torusAveragesIn hr S 𝒲 (j + 1)) :
    fieldAverage S hr (j + 1) hj U ∈ 𝒲 (j + 1) :=
  hU j hj le_rfl

variable (hr hG S e he R a₀v a₁v) in
/-- **A chain of data for the measurability of the old action** up to the level `n` of a torus
(Core, `thm:small-field-step`(iii), `def:regular-terms`): sets `𝒲_i` of data of the levels such
that the minimal configurations `U_j` of the levels `j ≤ n` are Borel functions of their data,
and for every step `j → j + 1` with `j + 1 ≤ n` and every datum `W ∈ 𝒲_{j+1}`:

* the reference field `V^{(j)}` of `W` is a setting of the coordinates
  (`thm:fluctuation-coordinates`), and the average of the step at `U_{j+1}(W)` is real;
* the form `Γ` of the step is Borel jointly in `W ∈ 𝒲_{j+1}` and the fluctuation;
* the averages of the levels `1, …, j` of the background `U_{j+1}(W)` and of the moved minimisers
  `U_j(A)` of the fluctuations with `g_j ‖A(b)‖ ≤ t_j` lie in the sets `𝒲_1, …, 𝒲_j`
  (`torusAveragesIn`).

These are the properties which the induction on the levels reads
(`IsOldActionMeasurableChain.measurable_torusOldAction`).  The Core's sets are those of the pairs
of `def:pair-space`, at whose configurations the old terms are analytic (`def:regular-terms`). -/
structure IsOldActionMeasurableChain (n : ℕ) (hnk : n ≤ S.k) (g t : ℕ → ℝ)
    (𝒲 : (i : ℕ) → Set (GField G (S.cellNum i))) : Prop where
  /-- The minimal configurations of the levels are Borel functions of their data. -/
  measurable_torusBackground {j : ℕ} (hj : j ≤ n) :
    Measurable (torusBackground hr hG S e he R a₀v a₁v j (hj.trans hnk))
  /-- The reference field of the step is a setting of the coordinates. -/
  isCoordinateSetting {j : ℕ} (hj : j + 1 ≤ n) {W : GField G (S.cellNum (j + 1))}
    (hW : W ∈ 𝒲 (j + 1)) :
    IsCoordinateSetting G r (torusStepSets S e he R j (hj.trans hnk))
      (torusReference hr hG S e he R a₀v a₁v j (hj.trans hnk) W).toConfig
      (torusReference hr hG S e he R a₀v a₁v j (hj.trans hnk) W).toConfig
  /-- The average of the step at the background is real and invertible. -/
  isRealUnitAverage {j : ℕ} (hj : j + 1 ≤ n) {W : GField G (S.cellNum (j + 1))}
    (hW : W ∈ 𝒲 (j + 1)) :
    IsRealUnitAverage G r S.L (torusUnitData hG S e he R r j (hj.trans hnk)
        (torusBackground hr hG S e he R a₀v a₁v (j + 1) (hj.trans hnk) W).toConfig).config
      (torusStepSets S e he R j (hj.trans hnk)).coarse
  /-- The form `Γ` of the step is Borel jointly in the datum and the fluctuation. -/
  measurable_torusGaussForm {j : ℕ} (hj : j + 1 ≤ n) :
    Measurable fun p : 𝒲 (j + 1) × TorusFluct hG S e he R j (hj.trans hnk) ↦
      torusGaussForm hr hG S e he R a₀v a₁v j (hj.trans hnk) p.1 p.2
  /-- The averages of the background lie in the earlier sets. -/
  mem_torusAveragesIn_background {j : ℕ} (hj : j + 1 ≤ n) {W : GField G (S.cellNum (j + 1))}
    (hW : W ∈ 𝒲 (j + 1)) :
    torusBackground hr hG S e he R a₀v a₁v (j + 1) (hj.trans hnk) W ∈ torusAveragesIn hr S 𝒲 j
  /-- The averages of the moved minimisers lie in the earlier sets. -/
  mem_torusAveragesIn_moved {j : ℕ} (hj : j + 1 ≤ n) {W : GField G (S.cellNum (j + 1))}
    (hW : W ∈ 𝒲 (j + 1)) {A : TorusFluct hG S e he R j (hj.trans hnk)}
    (hA : A ∈ fluctDomain hG (g j) (t j)) :
    torusBackground hr hG S e he R a₀v a₁v j ((Nat.le_succ j).trans (hj.trans hnk))
        (torusMovedField hr hG S e he R a₀v a₁v j (hj.trans hnk) (g j) W A) ∈
      torusAveragesIn hr S 𝒲 j

namespace IsOldActionMeasurableChain

variable {n : ℕ} {hnk : n ≤ S.k} {g β t : ℕ → ℝ} {χ : ℕ → ℝ → ℝ}
  {𝒲 : (i : ℕ) → Set (GField G (S.cellNum i))}
  (h𝒲 : IsOldActionMeasurableChain hr hG S e he R a₀v a₁v n hnk g t 𝒲)
include h𝒲

/-- **The moved exponent `𝐏 + E_j(U_j(A))` is Borel along a chart family of data of the chain**
(Core, `eq:localised-action`), when the old action `E_j` is Borel on the configurations with
averages in the chain and the form `Γ` is Borel along the family: the remainder is
(`IsChartFamily.measurable_torusRemainder`), and the moved minimisers are Borel and have their
averages in the chain. -/
theorem measurable_torusMovedExponent {j : ℕ} (hj : j + 1 ≤ n)
    (hE : Measurable ((torusAveragesIn hr S 𝒲 j).domRestrict
      (torusOldAction hr hG S e he R a₀v a₁v g β χ j))) {α : Type*} [MeasurableSpace α]
    {W : α → GField G (S.cellNum (j + 1))} {A : α → TorusFluct hG S e he R j (hj.trans hnk)}
    (hWA : IsChartFamily hr a₀v a₁v (g j) (fluctCoordRadius r S.L) W A)
    (hW : ∀ x, W x ∈ 𝒲 (j + 1)) (hA : ∀ x, A x ∈ fluctDomain hG (g j) (t j))
    (hΓ : Measurable fun x ↦ torusGaussForm hr hG S e he R a₀v a₁v j (hj.trans hnk) (W x) (A x)) :
    Measurable fun x ↦ torusMovedExponent hr hG S e he R a₀v a₁v j (hj.trans hnk) (g j)
      (torusOldAction hr hG S e he R a₀v a₁v g β χ j) (W x) (A x) := by
  have ha₈ := mul_fluctCoordRadius_le hr.pos S.L_pos
  have hmov := (h𝒲.measurable_torusBackground (Nat.le_of_succ_le hj)).comp
    (hWA.measurable_torusMovedField ha₈)
  simp only [torusMovedExponent_eq]
  exact (hWA.measurable_torusRemainder ha₈
    (h𝒲.measurable_torusBackground (Nat.le_of_succ_le hj)) hΓ).add
    (hE.comp (hmov.subtype_mk (h := fun x ↦ h𝒲.mem_torusAveragesIn_moved hj (hW x) (hA x))))

/-- **The step functional of the level `j + 1` is Borel on `𝒲_{j+1}`** (Core,
`thm:small-field-step`(iii), `thm:fluctuation-integral`), when the old action `E_j` is Borel on
the configurations with averages in the chain: the Gaussian normalisation is
(`measurable_gaussianNormalisation_torusBackground`), and the fluctuation integral is the integral
against the Gaussian measures of the Borel family of forms `Γ` of an integrand Borel jointly in the
datum and the fluctuation (`Measurable.integral_gaussianOfForm`): it vanishes off the set
`g_j ‖A(b)‖ ≤ t_j` (`UnitFluctData.measurable_integral`), and its exponent is Borel on it
(`measurable_torusMovedExponent`). -/
theorem measurable_torusLevelFunctional {j : ℕ} (hj : j + 1 ≤ n)
    (hE : Measurable ((torusAveragesIn hr S 𝒲 j).domRestrict
      (torusOldAction hr hG S e he R a₀v a₁v g β χ j)))
    (hg : 0 ≤ g j) (ht : 0 ≤ t j ∧ t j ≤ fluctCoordRadius r S.L)
    (hχ : IsStepCutoff (χ j) (t j)) :
    Measurable ((𝒲 (j + 1)).domRestrict
      (torusLevelFunctional hr hG S e he R a₀v a₁v j (hj.trans hnk) g β χ)) := by
  set D := fluctDomain hG (β := (torusStepSets S e he R j (hj.trans hnk)).starBonds) (g j) (t j)
  have hU : Measurable fun W : 𝒲 (j + 1) ↦
      torusBackground hr hG S e he R a₀v a₁v (j + 1) (hj.trans hnk) W :=
    (h𝒲.measurable_torusBackground hj).comp measurable_subtype_coe
  have hΓ := h𝒲.measurable_torusGaussForm hj
  -- the exponent, on the set `g_j ‖A(b)‖ ≤ t_j`
  set s : Set (𝒲 (j + 1) × TorusFluct hG S e he R j (hj.trans hnk)) := Prod.snd ⁻¹' D
  have hs : Measurable (Subtype.val : s → 𝒲 (j + 1) × TorusFluct hG S e he R j (hj.trans hnk)) :=
    measurable_subtype_coe
  have hUs : Measurable fun p : s ↦ torusBackground hr hG S e he R a₀v a₁v (j + 1) (hj.trans hnk)
      p.1.1.1 :=
    (hU.comp (measurable_fst.comp hs) :)
  have hAs : Measurable fun p : s ↦ p.1.2 := (measurable_snd.comp hs :)
  have hWA : IsChartFamily hr a₀v a₁v (g j) (fluctCoordRadius r S.L)
      (fun p : s ↦ p.1.1.1)
      (fun p : s ↦ p.1.2) :=
    IsChartFamily.of_mem_fluctDomain ht.1 ht.2 hg hUs hAs
      (fun p ↦ h𝒲.isCoordinateSetting hj p.1.1.2) fun p ↦ p.2
  have hexp := h𝒲.measurable_torusMovedExponent hj hE hWA (fun p ↦ p.1.1.2) (fun p ↦ p.2)
    (hΓ.comp hs)
  have hEU := hE.comp (hU.subtype_mk (h := fun W ↦ h𝒲.mem_torusAveragesIn_background hj W.2))
  have hF : Measurable (s.domRestrict fun p ↦ torusExponent hr hG S e he R a₀v a₁v j
      (hj.trans hnk) (g j) (torusOldAction hr hG S e he R a₀v a₁v g β χ j)
      p.1.1 p.2) := by
    have key : (s.domRestrict fun p ↦ torusExponent hr hG S e he R a₀v a₁v j
        (hj.trans hnk) (g j) (torusOldAction hr hG S e he R a₀v a₁v g β χ j)
        p.1.1 p.2) = fun p : s ↦
        torusMovedExponent hr hG S e he R a₀v a₁v j (hj.trans hnk) (g j)
          (torusOldAction hr hG S e he R a₀v a₁v g β χ j)
          p.1.1.1 p.1.2 -
        torusOldAction hr hG S e he R a₀v a₁v g β χ j
          (torusBackground hr hG S e he R a₀v a₁v (j + 1) (hj.trans hnk)
            p.1.1.1) :=
      funext fun p ↦ torusExponent_eq_sub hr hG S e he R a₀v a₁v j _ _ _ _ _
    rw [key]
    exact hexp.sub (hEU.comp (measurable_fst.comp hs))
  have hZ := measurable_gaussianNormalisation_torusBackground hU
    (fun W ↦ h𝒲.isCoordinateSetting hj W.2) (fun W ↦ h𝒲.isRealUnitAverage hj W.2) hΓ
  have hI : Measurable fun W : 𝒲 (j + 1) ↦ torusFluctIntegral hr hG S e he R a₀v a₁v j
      (hj.trans hnk) (g j) (χ j) (torusOldAction hr hG S e he R a₀v a₁v g β χ j) W := by
    simp_rw [torusFluctIntegral_eq_unitFluctData]
    refine UnitFluctData.measurable_integral hG _
      (T := (torusStepSets S e he R j (hj.trans hnk)).starBonds) (g := g j)
      (fun _ ↦ rfl) (fun _ ↦ rfl) hχ ?_ hF
    with_reducible simpa only [torusUnitFluctData_d, torusGaussForm_eq_unitRealForm] using hΓ
  exact (Real.measurable_log.comp hZ).add (Real.measurable_log.comp hI)

/-- **The old action of every level is Borel on the configurations whose averages lie in the
chain** (Core, `thm:small-field-step`(iii) at the earlier steps, `def:regular-terms`), for couplings
`g_j ≥ 0`, cut-offs `χ_j` of the thresholds `t_j` and `0 ≤ t_j ≤ a₈`: by induction on the levels,
`E_{j+1}(U) = E_j(U) + F_{j+1}(M^{j+1} U) - β_{j+1} A(U)` (`torusOldAction_succ`), with `F_{j+1}`
Borel on `𝒲_{j+1}` (`measurable_torusLevelFunctional`). -/
theorem measurable_torusOldAction (hg : ∀ j < n, 0 ≤ g j)
    (ht : ∀ j < n, 0 ≤ t j ∧ t j ≤ fluctCoordRadius r S.L)
    (hχ : ∀ j < n, IsStepCutoff (χ j) (t j)) :
    ∀ j ≤ n, Measurable ((torusAveragesIn hr S 𝒲 j).domRestrict
      (torusOldAction hr hG S e he R a₀v a₁v g β χ j)) := by
  intro j
  induction j with
  | zero => exact fun _ ↦ measurable_const
  | succ j ih =>
    intro hj
    have hE := ih (by omega)
    have hjk : j + 1 ≤ S.k := hj.trans hnk
    have hF := h𝒲.measurable_torusLevelFunctional hj hE (hg j (by omega)) (ht j (by omega))
      (hχ j (by omega))
    have hsub : Measurable fun U : torusAveragesIn hr S 𝒲 (j + 1) ↦
        (⟨U, torusAveragesIn_anti (Nat.le_succ j) U.2⟩ : torusAveragesIn hr S 𝒲 j) :=
      measurable_subtype_coe.subtype_mk
    have hav : Measurable fun U : torusAveragesIn hr S 𝒲 (j + 1) ↦
        (⟨fieldAverage S hr (j + 1) hjk U, fieldAverage_mem_of_mem_torusAveragesIn hjk U.2⟩ :
          𝒲 (j + 1)) :=
      ((measurable_fieldAverage S hr (j + 1) hjk).comp measurable_subtype_coe).subtype_mk
    have hre : Measurable fun U : torusAveragesIn hr S 𝒲 (j + 1) ↦
        (CoreLean.action (U : GField G S.size).toConfig).re :=
      Complex.measurable_re.comp ((CoreLean.continuous_action.comp
        GField.continuous_toConfig).measurable.comp measurable_subtype_coe)
    have key : (torusAveragesIn hr S 𝒲 (j + 1)).domRestrict
        (torusOldAction hr hG S e he R a₀v a₁v g β χ (j + 1)) =
        (torusAveragesIn hr S 𝒲 j).domRestrict (torusOldAction hr hG S e he R a₀v a₁v g β χ j) ∘
          (fun U : torusAveragesIn hr S 𝒲 (j + 1) ↦
            (⟨U, torusAveragesIn_anti (Nat.le_succ j) U.2⟩ : torusAveragesIn hr S 𝒲 j)) +
        (𝒲 (j + 1)).domRestrict (torusLevelFunctional hr hG S e he R a₀v a₁v j hjk g β χ) ∘
          (fun U : torusAveragesIn hr S 𝒲 (j + 1) ↦
            (⟨fieldAverage S hr (j + 1) hjk U, fieldAverage_mem_of_mem_torusAveragesIn hjk U.2⟩ :
              𝒲 (j + 1))) -
        fun U : torusAveragesIn hr S 𝒲 (j + 1) ↦
          β (j + 1) * (CoreLean.action (U : GField G S.size).toConfig).re :=
      funext fun U ↦ torusOldAction_succ hr hG S e he R a₀v a₁v g β χ hjk U
    rw [key]
    exact ((hE.comp hsub).add (hF.comp hav)).sub (measurable_const.mul hre)

/-- **The moved exponent of a datum of the chain is Borel on the set `g_j ‖A(b)‖ ≤ t_j`** (Core,
`thm:small-field-step`(iii), `def:regular-terms`): the old action of the level `j` is Borel on the
configurations with averages in the chain (`measurable_torusOldAction`), and the moved exponent
along the fluctuations of the set (`measurable_torusMovedExponent`), `Γ` being continuous. -/
theorem measurable_domRestrict_torusMovedExponent (hg : ∀ j < n, 0 ≤ g j)
    (ht : ∀ j < n, 0 ≤ t j ∧ t j ≤ fluctCoordRadius r S.L)
    (hχ : ∀ j < n, IsStepCutoff (χ j) (t j)) {j : ℕ} (hj : j + 1 ≤ n)
    {W : GField G (S.cellNum (j + 1))} (hW : W ∈ 𝒲 (j + 1)) :
    Measurable ((fluctDomain hG (g j) (t j)).domRestrict
      (torusMovedExponent hr hG S e he R a₀v a₁v j (hj.trans hnk) (g j)
        (torusOldAction hr hG S e he R a₀v a₁v g β χ j) W)) :=
  h𝒲.measurable_torusMovedExponent hj
    (h𝒲.measurable_torusOldAction hg ht hχ j (Nat.le_of_succ_le hj))
    (IsChartFamily.of_mem_fluctDomain (W := fun _ : fluctDomain hG (g j) (t j) ↦ W)
      (ht j (by omega)).1 (ht j (by omega)).2 (hg j (by omega)) measurable_const
      measurable_subtype_coe (fun _ ↦ h𝒲.isCoordinateSetting hj hW) fun A ↦ A.2)
    (fun _ ↦ hW) (fun A ↦ A.2)
    ((QuadraticMap.continuous_of_finiteDimensional _).measurable.comp measurable_subtype_coe)

end IsOldActionMeasurableChain

end Torus

end CoreLean.WilsonLoop
