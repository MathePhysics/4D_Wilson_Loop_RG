module

public import CoreLean.WilsonLoop.Core.BoxTests
public import CoreLean.WilsonLoop.Core.DensityStep
public import CoreLean.WilsonLoop.Core.StepComponents

/-!
# The tests of `lem:box-tests` which the new terms of a step carry

Core `lem:box-tests` (`Continuum Limit Drafts/BALABAN_CORE.tex`) starts from a term of a fresh
density: "the function under the operation of a term of a fresh density contains the factor
`χ̄(f_□(V_n)/ε_n)` of every cube `□` of `𝗌_n` in `X \ W_{n-1}^{∼4}`", for the small and old
components `X`, the cubes in `Ω_n` as factors of `χ_n(Ω_n)` and those of `X \ Ω_n = W_{n-1}^{∼8}`
outside `W_{n-1}^{∼4}` as factors of the weight `ζ(Ω^c_n)` (`def:step-weights`(i)) of the step which
formed the term.  This file names these tests and shows that the weight carries them:

* the cubes of the tests outside the test function `χ_n(Ω_n)` (`Label.freshTestCubes`) of a label
  formed by a step lie in `D₁` outside `Ω_{n+1}` and in none of the sets `𝖯` of the pairs
  `(𝖯, 𝖰)` with `Ω(𝖯, 𝖰) = Ω_{n+1}` (`Label.mem_refine_D₁_of_mem_freshTestCubes_step`), so every
  term of `ζ(Ω^c_{n+1})` carries their factors
  (`HistoryTests.exists_stepZeta_le_mul_regionTest_freshTestRegion`);
* the qualitative form of the tests, that the integrand vanishes where one of them does, is
  `CoreTerm.HasBoxTests`, which the new terms of a step have (`CoreTerm.hasBoxTests_newStepTerm`).

## Main definitions

* `Label.freshTestCubes`, `Label.freshTestRegion`: the cubes of `𝗌_n` in `X \ W_{n-1}^{∼4}`, over
  the small and old components `X` of a label, which are not cubes of `χ_n(Ω_n)`, and their union.
* `CoreTerm.HasBoxTests`: the integrand carries the tests of the cubes of `𝗌_n` in
  `X \ W_{n-1}^{∼4}` for the small and old components `X`, the premise of `lem:box-tests`.

## Main statements

* `HistoryTests.exists_stepZeta_le_mul_regionTest`,
  `HistoryTests.exists_stepZeta_le_mul_regionTest_freshTestRegion`: `ζ(Ω^c_{n+1})` carries the
  tests of the cubes which no set `𝖯` contains and which lie in `D₁` off `Ω_{n+1}`
  (`def:step-weights`(i), `lem:box-tests`), with the geometric input
  `Label.mem_refine_D₁_of_mem_freshTestCubes_step`.
* `HistoryTests.regionTest_freshTestRegion_ne_zero`: where `ζ(Ω^c_{n+1})` does not vanish, neither
  do these tests; `HistoryTests.regionTest_sdiff_oldNbhd_ne_zero`: the tests of the cubes of
  `X \ W_{n-1}^{∼4}` do not vanish where `χ_n(Ω_n)` and these tests do not.
* `HistoryTests.StepIdentitySetting.regionTest_ne_zero_and_exists_stepZeta_ne_zero`: where the
  integrand of a new term does not vanish at a fibre, neither does `χ_{n+1}(Ω_{n+1})`, nor
  `ζ(Ω^c_{n+1})` at some field `V_n`, both at the block field.
* `CoreTerm.hasBoxTests_newStepTerm`, `Density.hasBoxTests_term_step`: the new terms of a step carry
  the tests of `lem:box-tests`.

## Implementation notes

The cubes of `X \ W_{n-1}^{∼4}` in `Ω_n` are tested by `χ_n(Ω_n)` and are left out of
`freshTestCubes`, so that no cube is tested twice.  The quantitative form of the tests, the
domination of the integrand by them, is `CoreTerm.StepFactorHyp.hasFreshTests_newStepTerm`
(`Core/IntegrandTestBound.lean`).

## References

* Core `lem:box-tests`, `def:step-weights`(i), `eq:soft-term`, `def:step-regions`(i),
  `def:treated-components`, `eq:old-component`, `eq:new-omega`.
-/

@[expose] public section

open Finset MeasureTheory

open scoped ENNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

open CubeGrid

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier] {n : ℕ}

/-! ### The soft products over fewer cubes -/

section SoftProduct

variable {ι : Type*} [DecidableEq ι] {κ : ℝ} {t : ℝ≥0∞} {f : ι → ℝ≥0∞}

omit [DecidableEq ι] in
/-- **The product of the soft tests is antitone in the set of cubes**: its factors lie in
`[0, 1]`. -/
theorem softProduct_anti {s s' : Finset ι} (h : s ⊆ s') :
    softProduct κ t f s' ≤ softProduct κ t f s :=
  prod_le_prod_of_subset_of_le_one₀ h (fun _ _ ↦ softChi_nonneg κ _) fun _ _ _ ↦ softChi_le_one κ _

/-- **A term of `χ(s \ 𝖯) χ^c(𝖯)` is at most the product of the soft tests of the cubes of `s`
outside `𝖯`**, and so of any set `B` of them. -/
theorem softTerm_le_softProduct {s P B : Finset ι} (hB : B ⊆ s \ P) :
    softTerm κ t f s P ≤ softProduct κ t f B :=
  (mul_le_of_le_one_right (prod_nonneg fun _ _ ↦ softChi_nonneg κ _)
    (prod_le_one₀ (fun _ _ ↦ sub_nonneg.2 (softChi_le_one κ _)) fun _ _ ↦
      sub_le_self _ (softChi_nonneg κ _))).trans (softProduct_anti hB)

end SoftProduct

/-! ### The region of the tests which a term of a fresh density carries -/

namespace Label

variable [NeZero N] (ℓ : Label C n)

/-- **The cubes of the tests of `lem:box-tests` outside `χ_n(Ω_n)`** (Core, `lem:box-tests`), for
the parameters `P` of the operation: the cubes of `𝗌_n` in `X \ W_{n-1}^{∼4}` for the small and
old components `X` of the label, but for the cubes of the test function `χ_n(Ω_n)`
(`densityTestRegion`), so that no cube is tested twice.  For a label formed by a step these are the
cubes outside `Ω_n` (`densityTestRegion_step`), which carry the factors `χ̄(f_□/ε_n)` in
`ζ(Ω^c_n)`.  The difference is taken on the cubes: a cube of `X \ W_{n-1}^{∼4}` which meets the
region of `χ_n(Ω_n)` without lying in it is tested here. -/
def freshTestCubes (P : OperationParams) : Finset (C.s n ℓ.ord_le).Idx :=
  ((ℓ.smallOldComponents P).biUnion fun X ↦
    (C.s n ℓ.ord_le).inner ((C.pi n ℓ.ord_le).unionSites X \ ℓ.oldNbhd X (n - 1) 4)) \
      (C.s n ℓ.ord_le).inner ℓ.densityTestRegion

/-- **The region of the tests of `lem:box-tests` outside `χ_n(Ω_n)`** (Core, `lem:box-tests`): the
union of the cubes `freshTestCubes`. -/
def freshTestRegion (P : OperationParams) : Finset (Site C.size) :=
  (C.s n ℓ.ord_le).unionSites (ℓ.freshTestCubes P)

/-- The cubes of the region of the tests of `lem:box-tests` are the cubes `freshTestCubes`. -/
@[simp]
theorem inner_freshTestRegion (P : OperationParams) :
    (C.s n ℓ.ord_le).inner (ℓ.freshTestRegion P) = ℓ.freshTestCubes P :=
  inner_unionSites _

variable {ℓ} in
/-- A cube of the tests of `lem:box-tests` lies in `X \ W_{n-1}^{∼4}` for a small and old component
`X` and is not a cube of the test function `χ_n(Ω_n)`. -/
theorem mem_freshTestCubes {P : OperationParams} {c : (C.s n ℓ.ord_le).Idx} :
    c ∈ ℓ.freshTestCubes P ↔ (∃ X ∈ ℓ.smallOldComponents P,
      c ∈ (C.s n ℓ.ord_le).inner ((C.pi n ℓ.ord_le).unionSites X \ ℓ.oldNbhd X (n - 1) 4)) ∧
        c ∉ (C.s n ℓ.ord_le).inner ℓ.densityTestRegion := by
  simp only [freshTestCubes, Finset.mem_sdiff, Finset.mem_biUnion]



end Label

/-! ### The weight `ζ(Ω^c_{n+1})` carries the tests of `lem:box-tests` -/

namespace HistoryTests

variable (H : HistoryTests C G) (ℓ : Label C n) (hk : n < C.k) (g : ℝ)
  (Ω : Finset (C.r (n + 1) hk).Idx)

/-- **`ζ(Ω^c_{n+1})` carries the tests of the cubes outside `Ω_{n+1}` and the sets `𝖯`** (Core,
`def:step-weights`(i), `eq:soft-term`): if every cube of `𝗌_{n+1}` in `A` lies in `D₁` outside
`Ω_{n+1}` and in none of the sets `𝖯` of the pairs `(𝖯, 𝖰)` of the region, then every term of
`ζ(Ω^c_{n+1})` has the factor `χ̄(f_□(V_{n+1})/ε_{n+1})` of each of these cubes, and its other
factors are at most `1` but for the constant `z_n^{-(L⁴-1)#(𝖯¹ \ Ω_{n+1})}`; so
`ζ(Ω^c_{n+1})(V_n, V_{n+1}) ≤ K χ_{n+1}(A)(V_{n+1})`. -/
theorem exists_stepZeta_le_mul_regionTest {A : Finset (Site C.size)}
    (hA : ∀ c ∈ (C.s (n + 1) hk).inner A,
      ∀ P ⊆ refine (C.s (n + 1) hk) (C.r (n + 1) hk) (ℓ.D₁ hk),
      ∀ Q ⊆ refine (C.s (n + 1) hk) (C.r (n + 1) hk) (ℓ.D₃ hk P), ℓ.newΩ hk P Q = Ω →
        c ∈ refine (C.s (n + 1) hk) (C.r (n + 1) hk) (ℓ.D₁ hk) \
          refine (C.s (n + 1) hk) (C.r (n + 1) hk) Ω ∧ c ∉ P) :
    ∃ K, ∀ V W, H.stepZeta ℓ hk g Ω V W ≤ K * H.regionTest (n + 1) hk A W := by
  refine ⟨∑ P ∈ (refine (C.s (n + 1) hk) (C.r (n + 1) hk) (ℓ.D₁ hk)).powerset,
    ∑ Q ∈ (refine (C.s (n + 1) hk) (C.r (n + 1) hk) (ℓ.D₃ hk P)).powerset.filter
      (fun Q ↦ ℓ.newΩ hk P Q = Ω),
    (gaugeNormalisation G g (H.ε n).toReal ^
      ((C.L ^ 4 - 1) * #(ℓ.gaugePointsOff hk P Ω)))⁻¹, fun V W ↦ ?_⟩
  rw [regionTest_of_ne_zero _ n.succ_ne_zero, CubeTestParams.testProduct_eq_softProduct, sum_mul]
  refine sum_le_sum fun P hP ↦ ?_
  rw [sum_mul]
  refine sum_le_sum fun Q hQ ↦ ?_
  obtain ⟨hQ, hPQ⟩ := mem_filter.1 hQ
  have h₁ := softTerm_le_softProduct (κ := H.κs) (t := H.ε (n + 1))
    (f := fun c ↦ H.cubeTest.test (n + 1) hk c W) (P := P \ refine (C.s (n + 1) hk)
      (C.r (n + 1) hk) Ω) (B := (C.s (n + 1) hk).inner A) fun c hc ↦ by
    obtain ⟨hcD, hcP⟩ := hA c hc P (mem_powerset.1 hP) Q (mem_powerset.1 hQ) hPQ
    exact mem_sdiff.2 ⟨hcD, fun h ↦ hcP (mem_sdiff.1 h).1⟩
  have h₂ := softTerm_le_one H.κs (2 * H.ϑ n) (fun c ↦ H.deviation n hk c V)
    (refine (C.s (n + 1) hk) (C.r (n + 1) hk) (ℓ.D₃ hk P) \ refine (C.s (n + 1) hk)
      (C.r (n + 1) hk) Ω) (Q \ refine (C.s (n + 1) hk) (C.r (n + 1) hk) Ω)
  have hz := inv_nonneg.2 (pow_nonneg (gaugeNormalisation_nonneg G g (H.ε n).toReal)
    ((C.L ^ 4 - 1) * #(ℓ.gaugePointsOff hk P Ω)))
  have hax := H.𝔱.axialCutoff_le_one n hk (H.ε n).toReal (ℓ.gaugePointsOff hk P Ω) V
  have hax₀ := H.𝔱.axialCutoff_nonneg n hk (H.ε n).toReal (ℓ.gaugePointsOff hk P Ω) V
  have hex : Real.exp (-(1 / g ^ 2) * H.𝔱.gaugeFixingFunction n hk (ℓ.gaugePointsOff hk P Ω) V)
      ≤ 1 := Real.exp_le_one_iff.2 (by
    rw [neg_mul]
    exact neg_nonpos.2 (mul_nonneg (by positivity) (H.𝔱.gaugeFixingFunction_nonneg ..)))
  have hs₁ := softTerm_nonneg H.κs (H.ε (n + 1)) (fun c ↦ H.cubeTest.test (n + 1) hk c W)
    (refine (C.s (n + 1) hk) (C.r (n + 1) hk) (ℓ.D₁ hk) \ refine (C.s (n + 1) hk)
      (C.r (n + 1) hk) Ω) (P \ refine (C.s (n + 1) hk) (C.r (n + 1) hk) Ω)
  have hs₂ := softTerm_nonneg H.κs (2 * H.ϑ n) (fun c ↦ H.deviation n hk c V)
    (refine (C.s (n + 1) hk) (C.r (n + 1) hk) (ℓ.D₃ hk P) \ refine (C.s (n + 1) hk)
      (C.r (n + 1) hk) Ω) (Q \ refine (C.s (n + 1) hk) (C.r (n + 1) hk) Ω)
  dsimp only [zetaTerm]
  calc _ ≤ softProduct H.κs (H.ε (n + 1)) (fun c ↦ H.cubeTest.test (n + 1) hk c W)
          ((C.s (n + 1) hk).inner A) * 1 *
          (gaugeNormalisation G g (H.ε n).toReal ^
            ((C.L ^ 4 - 1) * #(ℓ.gaugePointsOff hk P Ω)))⁻¹ * 1 * 1 := by
          have hsp := (softProduct_mem_Icc H.κs (H.ε (n + 1))
            (fun c ↦ H.cubeTest.test (n + 1) hk c W) ((C.s (n + 1) hk).inner A)).1
          gcongr
    _ = _ := by ring

end HistoryTests

namespace Label

variable [NeZero N] {ℓ : Label C n} {hk : n < C.k}

/-- **The cubes of the region of `lem:box-tests` of a new label lie in `D₁` outside `Ω_{n+1}` and
the sets `𝖯`** (Core, the proof of `lem:box-tests`): a cube `□` of `freshTestCubes` of the new
label lies, for a small and old component `X` of the new label, in `X \ W_n^{∼4}`, and not in
`Ω_{n+1}` (`densityTestRegion_step`).  The step `n → n + 1` has `D₁ ∩ X = X \ W_n^{∼4}`
(`def:step-regions`(i), `def:treated-components`(iii), (v):
`IsSmallOld.cubeOf_notMem_enlargeIter_meet_largeCubes`), so `□` lies in `D₁`.  And
`X \ Ω_{n+1} = W_n^{∼8}` (`eq:old-component`) holds only when no cube of `𝖯` contributes in `X`
(`eq:new-omega`): were `□` a cube of a set `𝖯` with `Ω_{n+1} = Ω(𝖯, 𝖰)`, the cubes of `𝗋_{n+1}`
within `4` of the cube of `□` would lie outside `Ω_{n+1}`, and one of them lies in `X ∩ Ω_{n+1}`
(`IsSmallOld.exists_near_sites_subset_inter_Ω`, which needs `X` not to wrap around the torus,
`IsSmallOld.inShortBox`: our reading of `def:treated-components`(i), ledger #481, tentative).
The sets `𝖯`, `𝖰` need not be admissible (`𝖯 ⊂ D₁`, `𝖰 ⊂ D₃`). -/
theorem mem_refine_D₁_of_mem_freshTestCubes_step (σ : ℓ.StepChoice hk)
    (hLR : 27 < 8 * C.L * C.R (n + 1)) (P : OperationParams) {c : (C.s (n + 1) hk).Idx}
    (hc : c ∈ (ℓ.step σ hLR).freshTestCubes P)
    {P' Q' : Finset (C.s (n + 1) hk).Idx} (hPQ : ℓ.newΩ hk P' Q' = σ.region) :
    c ∈ refine (C.s (n + 1) hk) (C.r (n + 1) hk) (ℓ.D₁ hk) \
      refine (C.s (n + 1) hk) (C.r (n + 1) hk) σ.region ∧ c ∉ P' := by
  have hsr := C.s_side_dvd_r hk
  obtain ⟨⟨X, hX, hcX⟩, hcΩ⟩ := mem_freshTestCubes.1 hc
  have hX := mem_smallOldComponents.1 hX
  simp only [Nat.add_sub_cancel] at hcX
  -- the centre of `□`, a site of `X \ W_n^{∼4}` in the cube `parent □` of `𝗋_{n+1}`
  have hx := mem_inner.1 hcX (mem_sites.2 (cubeOf_centre c))
  have hpar : (C.r (n + 1) hk).cubeOf ((C.s (n + 1) hk).centre c) =
      parent (C.s (n + 1) hk) (C.r (n + 1) hk) c := cubeOf_centre_eq_parent hsr c
  rw [densityTestRegion_step, inner_unionSites_of_dvd hsr] at hcΩ
  refine ⟨mem_sdiff.2 ⟨mem_refine.2 ?_, hcΩ⟩, fun hcP ↦ ?_⟩
  · -- `D₁ ∩ X = X \ W_n^{∼4}`
    have h := hX.cubeOf_notMem_enlargeIter_meet_largeCubes hx
    rw [hpar, step_largeCubes_of_ne σ hLR _ (by omega)] at h
    rwa [D₁, mem_compl, Zp]
  · -- a cube of `𝖯` would put a cube of `X ∩ Ω_{n+1}` outside `Ω_{n+1}`
    obtain ⟨q, hpq, hq⟩ := hX.exists_near_sites_subset_inter_Ω hx
    rw [hpar] at hpq
    have hqΩ : q ∈ (σ.region : Finset (C.r (n + 1) hk).Idx) := by
      have := (inter_subset_right.trans_eq (step_Ω_succ σ hLR)) (hq (mem_sites.2
        (cubeOf_centre q)))
      rwa [mem_unionSites, cubeOf_centre] at this
    rw [← hPQ, newΩ, mem_compl, mem_union, not_or] at hqΩ
    have hD₂ : Cubes.enlarge (meet (C.s (n + 1) hk) (C.r (n + 1) hk) P') ⊆ (ℓ.D₂ hk P')ᶜ := by
      rw [D₂, compl_compl]
      exact subset_union_left
    refine hqΩ.2 (Cubes.enlargeIter_mono hD₂ 3 ?_)
    rw [← Cubes.enlargeIter_one, Cubes.enlargeIter_enlargeIter 1 3]
    exact Cubes.mem_enlargeIter.2 ⟨_, cover_subset_meet _ (mem_cover.2 ⟨c, hcP, rfl⟩), hpq⟩

end Label

namespace HistoryTests

variable [NeZero N] (H : HistoryTests C G) {ℓ : Label C n} {hk : n < C.k}

omit [NeZero N] in
/-- **`ζ(Ω^c_{n+1})` carries the tests of `lem:box-tests` of the new label** (Core, `lem:box-tests`,
`def:step-weights`(i)): `ζ(Ω^c_{n+1})(V_n, V_{n+1}) ≤ K χ_{n+1}(A)(V_{n+1})` for the region `A` of
these tests outside `Ω_{n+1}` (`Label.freshTestRegion`), by `exists_stepZeta_le_mul_regionTest`
and `Label.mem_refine_D₁_of_mem_freshTestCubes_step`. -/
theorem exists_stepZeta_le_mul_regionTest_freshTestRegion (σ : ℓ.StepChoice hk)
    (hLR : 27 < 8 * C.L * C.R (n + 1)) (P : OperationParams) (g : ℝ) :
    ∃ K, ∀ V W, H.stepZeta ℓ hk g σ.region V W ≤
      K * H.regionTest (n + 1) hk ((ℓ.step σ hLR).freshTestRegion P) W :=
  H.exists_stepZeta_le_mul_regionTest ℓ hk g σ.region fun _ hc _ _ _ _ hPQ ↦
    Label.mem_refine_D₁_of_mem_freshTestCubes_step σ hLR P
      ((ℓ.step σ hLR).inner_freshTestRegion P ▸ hc) hPQ

omit [NeZero N] in
/-- **Where `ζ(Ω^c_{n+1})` does not vanish, neither do the tests of `lem:box-tests` of the new label
outside `Ω_{n+1}`** (`exists_stepZeta_le_mul_regionTest_freshTestRegion`). -/
theorem regionTest_freshTestRegion_ne_zero (σ : ℓ.StepChoice hk)
    (hLR : 27 < 8 * C.L * C.R (n + 1)) (P : OperationParams) {g : ℝ}
    {V : GField G (C.cellNum n)} {W : GField G (C.cellNum (n + 1))}
    (h : H.stepZeta ℓ hk g σ.region V W ≠ 0) :
    H.regionTest (n + 1) hk ((ℓ.step σ hLR).freshTestRegion P) W ≠ 0 := fun h0 ↦ by
  obtain ⟨K, hK⟩ := H.exists_stepZeta_le_mul_regionTest_freshTestRegion σ hLR P g
  have := hK V W
  rw [h0, mul_zero] at this
  exact h (this.antisymm (H.stepZeta_nonneg ℓ hk g σ.region V W))

omit [NeZero N] in
/-- **The tests of `lem:box-tests` do not vanish where those of a fresh density do not** (Core,
`lem:box-tests`: the factors of the cubes of `X \ W_{n-1}^{∼4}` are those of `χ_n(Ω_n)` and those
of `ζ(Ω^c_n)`): a cube of `𝗌_n` in `X \ W_{n-1}^{∼4}`, for a small and old component `X`, is a cube
of the test function `χ_n(Ω_n)` of the label or one of `Label.freshTestCubes`, so the test function
of `X \ W_{n-1}^{∼4}` does not vanish where `χ_n(Ω_n)` and the test function of
`Label.freshTestRegion` do not (`regionTest_ne_zero_of_forall`). -/
theorem regionTest_sdiff_oldNbhd_ne_zero {ℓ : Label C n} {P : OperationParams}
    {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P X) {V : GField G (C.cellNum n)}
    (hℓ : H.labelTest ℓ V ≠ 0) (hf : H.regionTest n ℓ.ord_le (ℓ.freshTestRegion P) V ≠ 0) :
    H.regionTest n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X \ ℓ.oldNbhd X (n - 1) 4) V ≠ 0 :=
  H.regionTest_ne_zero_of_forall fun c hc ↦ by
    by_cases hcΩ : c ∈ (C.s n ℓ.ord_le).inner ℓ.densityTestRegion
    · exact ⟨_, V, hcΩ, .refl _ _, hℓ⟩
    · refine ⟨_, V, ?_, .refl _ _, hf⟩
      rw [ℓ.inner_freshTestRegion]
      exact Label.mem_freshTestCubes.2 ⟨⟨X, Label.mem_smallOldComponents.2 hX, hc⟩, hcΩ⟩

end HistoryTests

/-! ### The tests at a fibre of the new terms -/

namespace HistoryTests.StepIdentitySetting

variable {H : HistoryTests C G} [NeZero N] {r : ℝ} {L : ℕ} {O : OldTestsConstants}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ}
  {ℓ : Label C n} {hk : n < C.k} (T : H.StepIdentitySetting O K hr hG eMc ℓ hk)
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Where the integrand of a new term does not vanish, neither does `χ_{n+1}(Ω_{n+1})`, nor
`ζ(Ω^c_{n+1})` at some field `V_n`**, both at the field `(W, M(V^{out}_n))` of `T^{(n+1)}` (Core,
the proof of `lem:box-tests`: `ζ(Ω^c_{n+1})` and `χ_{n+1}(Ω_{n+1})` are factors of the integrand
of the new term): the integrand is `χ_{n+1}(Ω_{n+1}) e^{E₀} z^{(n)}` times the outer factor times
an integral over the inner variable of `ζ χ_n e^{-g_n⁻² 𝐆} (𝒥/𝒥|_{A=0}) Φ` and the tests of the
fluctuation (`stepTermIntegrand_of_mem`), and an integral which does not vanish has an integrand
which does not vanish somewhere. -/
theorem regionTest_ne_zero_and_exists_stepZeta_ne_zero {Ω : ℓ.newRegions hk}
    {R : Finset (C.s (n + 1) hk).Idx} {t' : ℝ≥0∞} {Λ : Finset (C.r (n + 1) hk).Idx}
    {Φ : GField G (C.cellNum n) → E} {w : (ℓ.stepCoordinateSets T.hLR Ω).coarse → G.carrier}
    {Vout : ℓ.stepOutBonds Ω → G.carrier}
    {Aout : (Label.StepChoice.ofCascade Ω R Λ).outerBonds Λ → GaugeGroup.LieSpace H.cubeTest.hG}
    (h : T.stepTermIntegrand Ω R t' Λ Φ w Vout Aout ≠ 0) :
    H.regionTest (n + 1) hk ((C.r (n + 1) hk).unionSites Ω)
        (H.stepNewField ℓ T.hLR Ω w (T.outField Ω Vout)) ≠ 0 ∧
      ∃ V, H.stepZeta ℓ hk T.g Ω V (H.stepNewField ℓ T.hLR Ω w (T.outField Ω Vout)) ≠ 0 := by
  by_cases hw : w ∈ T.regularSet Ω Vout
  swap
  · exact absurd (stepTermIntegrand_of_notMem_regularSet hw) h
  by_cases hA : Aout ∈ (T.fibreStep (.ofCascade Ω R Λ) w Vout).outerPreDomain Λ
  swap
  · exact absurd (stepTermIntegrand_of_notMem_outerPreDomain hA) h
  rw [stepTermIntegrand_of_mem hw hA] at h
  obtain ⟨hc, hI⟩ := smul_ne_zero_iff.1 h
  refine ⟨?_, ?_⟩
  · exact regionTest_ne_zero_of_stepOuterWeight_ne_zero (left_ne_zero_of_mul hc)
  · obtain ⟨Ain, hAin⟩ := exists_ne_zero_of_integral_ne_zero hI
    obtain ⟨-, hF⟩ := Set.indicator_apply_ne_zero.1 (smul_ne_zero_iff.1 hAin).2
    exact ⟨_, stepZeta_ne_zero_of_stepFieldWeight_ne_zero
      (left_ne_zero_of_mul (smul_ne_zero_iff.1 (Function.mem_support.1 hF)).1)⟩

end HistoryTests.StepIdentitySetting

/-! ### The tests of the cubes outside `W_{n-1}^{∼4}`: the premise of `lem:box-tests` -/

namespace CoreTerm

variable [NeZero N] (t : CoreTerm C G n) (c : DensityConstants C G) (P : OperationParams)


/-- **The integrand of a term carries the tests of the cubes outside `W_{n-1}^{∼4}` in its small and
old components** (Core, `lem:box-tests`, its premise: "the function under the operation of a term
of a fresh density contains the factor `χ̄(f_□(V_n)/ε_n)` of every cube `□` of `𝗌_n` in
`X \ W_{n-1}^{∼4}`"): at every field at which the integrand does not vanish, the test function of
the cubes of `𝗌_n` in `X \ W_{n-1}^{∼4}` does not vanish at the block field, for every small and
old component `X` of the label.  The Core takes the factors of the cubes in `Ω_n` from
`χ_n(Ω_n)` and those of the cubes in `X \ Ω_n = W_{n-1}^{∼8}` from the weight `ζ(Ω^c_n)` of the
step which formed the term (`hasBoxTests_newStepTerm`); a term which has passed through an
operation of its order need not carry them.  The operation `𝐑` needs them to carry the new terms
by their test function
(`DensityTerm.ComponentForm.ROperationData.hasHistorySupport_rCoreTerm`). -/
def HasBoxTests : Prop :=
  ∀ x, t.integrand x ≠ 0 → ∀ X, t.label.IsSmallOld P X →
    c.historyTests.regionTest n t.label.ord_le
      ((C.pi n t.label.ord_le).unionSites X \ t.label.oldNbhd X (n - 1) 4) (t.toBlock x) ≠ 0

variable {t c P}

/-- Multiplying the integrand keeps the tests of `lem:box-tests`. -/
theorem HasBoxTests.mulIntegrand (h : t.HasBoxTests c P) (W : t.Field → ℂ) (hW : Measurable W) :
    (t.mulIntegrand W hW).HasBoxTests c P := fun x hx ↦
  h x (left_ne_zero_of_mul (show t.integrand x * W x ≠ 0 from hx))

/-- At the order `0` every term has the tests of `lem:box-tests`: the test functions are `1`. -/
theorem hasBoxTests_of_ord_zero (t : CoreTerm C G 0) : t.HasBoxTests c P := fun _ _ _ _ ↦ by
  rw [HistoryTests.regionTest_zero]
  exact one_ne_zero

variable (t c) {r : ℝ} {L : ℕ} {O : OldTestsConstants} {K : MinimiserConstants G r L}
  {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ} {hk : n < C.k}

/-- **The new terms of a step carry the tests of `lem:box-tests`** (Core, `lem:box-tests` and its
proof, for the terms of a fresh density): for a small and old component `X` of the new label of the
order `n + 1`, the step `n → n + 1` has `D₁ ∩ X = X \ W_n^{∼4}` (`def:step-regions`(i),
`def:treated-components`(iii)), and `X \ Ω_{n+1} = W_n^{∼8}` (`eq:old-component`) holds exactly
when no cube of `𝖯` or `𝖰` contributes in `X` (`eq:new-omega`; with `X` not wrapping around the
torus, our reading of `def:treated-components`(i), ledger #481, tentative).  So in every term of
`ζ(Ω^c_{n+1})` (`HistoryTests.zetaTerm`) the cubes of `𝗌_{n+1}` in `X \ W_n^{∼4}` outside
`Ω_{n+1}` carry the factor `χ̄(f_□(V_{n+1})/ε_{n+1})`, and those in `Ω_{n+1}` carry it in
`χ_{n+1}(Ω_{n+1})`, both factors of the integrand of the new term (`stepTermIntegrand`), for every
data of the operation.  Both are read at the block field of the new term: the integrand evaluates
`ζ(V, W)` (`stepFieldWeight`) at `V` the field `eq:step-field` of the inner variable `A` and at
`W = (W, M(V^{out}_n))` (`stepNewField`), which does not depend on `A` and is the block field
`stepTermToBlock`; the plaquette tests of `ζ` read `W`, only its deviation tests read `V`.  So a
nonzero integral over `A` has a nonzero term of `ζ` at some `A`, whose plaquette tests are those
of the claim at the block field
(`HistoryTests.StepIdentitySetting.regionTest_ne_zero_and_exists_stepZeta_ne_zero`,
`HistoryTests.regionTest_freshTestRegion_ne_zero`, `HistoryTests.regionTest_sdiff_oldNbhd_ne_zero`).
-/
theorem hasBoxTests_newStepTerm (f : t.ComponentForm)
    (T : c.historyTests.StepIdentitySetting O K hr hG eMc t.label hk)
    (hT : T.HasReferenceFamilies) (Ω : t.label.newRegions hk) (R : Finset (C.s (n + 1) hk).Idx)
    (t' : ℝ≥0∞) (Λ : Finset (C.r (n + 1) hk).Idx) (P : OperationParams) :
    (t.newStepTerm c f T hT Ω R t' Λ).HasBoxTests c P := by
  intro y hy X hX
  by_cases hm : Measurable (t.stepTermIntegrand c f T hT Ω R t' Λ)
  swap
  · exact absurd (integrand_newStepTerm_of_not_measurable hm y) hy
  rw [integrand_newStepTerm_of_measurable hm] at hy
  obtain ⟨hχ, V, hζ⟩ :=
    (T.componentFibre hT f (stepTermFibre y)).regionTest_ne_zero_and_exists_stepZeta_ne_zero hy
  refine c.historyTests.regionTest_sdiff_oldNbhd_ne_zero hX ?_
    (c.historyTests.regionTest_freshTestRegion_ne_zero (.ofCascade Ω R Λ) T.hLR P hζ)
  rw [HistoryTests.labelTest, label_newStepTerm, Label.densityTestRegion_step]
  exact hχ

end CoreTerm

namespace Density

variable [NeZero N] {ϱ : Density C G n} {c : DensityConstants C G} {hk : n < C.k}

/-- **The terms of `T ϱ` carry the tests of `lem:box-tests`** (`CoreTerm.hasBoxTests_newStepTerm`).
-/
theorem hasBoxTests_term_step (σ : ϱ.StepData c hk) (P : OperationParams) (p : (ϱ.step σ).Index) :
    ((ϱ.step σ).term p).HasBoxTests c P :=
  CoreTerm.hasBoxTests_newStepTerm _ _ _ _ _ _ _ _ _ P

end Density

end WilsonLoop

end CoreLean
