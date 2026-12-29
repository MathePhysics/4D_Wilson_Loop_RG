module

public import CoreLean.WilsonLoop.Core.StepTermSum
public import CoreLean.WilsonLoop.Core.TestFactorisation

/-!
# The tests of `Ω^{∼2}_{n+1}` pass where the step's integrand does not vanish — `lem:old-tests`(i)

The proof of `thm:step-identity` (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, "The grouping
by the new region" and "The old test functions") removes the factor `χ_n(Ω^∼_{n+1})` of
`χ_n(Ω_n) = χ_n(Ω_n \ Ω^∼_{n+1}) χ_n(Ω^∼_{n+1})` by `lem:old-tests`(i): where the integrand does
not vanish, the factors of the tests of `def:step-regions`(i) and (iii) for the cubes of
`Ω^{∼2}_{n+1}` do not vanish (`HistoryTests.StepTestsPass`), and then `χ_n(Ω^∼_{n+1}) = 1`.

The Lean integrand of a term `(Ω_{n+1}, 𝖱)` carries the tests in three places, and this file
collects them.

* **The plaquette tests (i)** of the cubes of `Ω^{∼2}` are factors of `χ_{n+1}(Ω) ζ(Ω^c)`
  (`regionTest_mul_stepZeta_eq_zero`, `Core/StepTermSum.lean`).
* **The deviation tests (iii)** of the cubes of `Ω^{∼2}` are split along the Core's three sets:
  * on the cubes of `Ω^{∼2} \ Ω` they are factors of every term of `ζ(Ω^c)`
    (`stepZeta_eq_zero_of_deviationTestProduct_eq_zero`): by `eq:new-omega` such a cube lies in
    `D₃` and not in `𝖰` (`Label.enlargeIter_two_newΩ_subset_D₃`,
    `Label.disjoint_meet_enlargeIter_two_newΩ`);
  * on the cubes of `S_{n+1} = (Ω \ Ω^{∼-1}) ∪ 𝖱` they are the factor `χ'_n(S_{n+1})` of
    `stepFluctWeight`;
  * on the cubes of `Ω^{∼-1} \ 𝖱` they follow from the tests of the fluctuation by
    `lem:old-tests`(iii) (`OldTestsConstants.Holds.deviation_le_two_mul`), for magnitudes which
    bound the deviation of `V_n` from `V^{(n)}`.

## Main statements

* `Label.enlargeIter_two_newΩ_subset_D₃`, `Label.disjoint_meet_enlargeIter_two_newΩ`: the cubes of
  `𝗋_{n+1}` within two cubes of `Ω(𝖯, 𝖰)` lie in `D₃` and off `𝖰'`;
  `Label.notMem_of_parent_mem_enlargeIter_two_newΩ`: a cube of `𝗌_{n+1}` in `Ω(𝖯, 𝖰)^{∼2}` is not
  a cube of `𝖰`; `Label.notMem_of_parent_mem_D₂`: a cube of `𝗌_{n+1}` in `D₂` is not a cube of
  `𝖯`; `Label.empty_mem_newRegions`: the empty set is a region of every step.
* `Label.StepChoice.inner_newS`: the cubes of `S_{n+1}`.
* `HistoryTests.stepZeta_eq_zero_of_deviationTestProduct_eq_zero`: the deviation tests of the
  cubes of `Ω^{∼2} \ Ω` are factors of `ζ(Ω^c)`;
  `HistoryTests.stepTestsPass_of_deviationTestProduct_ne_zero`: the tests of the step pass where
  `χ_{n+1}(Ω) ζ(Ω^c)` and `χ'_n(Ω)` do not vanish.
* `sharpProduct_ne_zero_iff`: the product of the sharp test functions does not vanish iff every
  test passes.
* `OldTestsConstants.Holds.deviationTestProduct_newS_eq`: `χ'_n(S_{n+1}) = χ'_n(Ω_{n+1})` where the
  tests of the fluctuation pass off `𝖱`.
* `OldTestsConstants.Holds.deviationTestProduct_ne_zero`, `OldTestsConstants.Holds.stepTestsPass`:
  where `χ_{n+1}(Ω) ζ(Ω^c)` and the factors `χ^{(n)}(Ω^{∼-1} \ 𝖱) χ^{(n)c}(𝖱) χ'_n(S_{n+1})` do
  not vanish, the tests of the step pass, under the regularity of the new data and for magnitudes
  which bound the deviation from `V^{(n)}`.
* `OldTestsConstants.Holds.regionTest_unionSites_enlarge_eq_one`,
  `OldTestsConstants.Holds.labelTest_eq_regionTest_sdiff`: under `StepTestsPass`,
  `χ_n(Ω^∼_{n+1}) = 1` and `χ_n(Ω_n) = χ_n(Ω_n \ Ω^∼_{n+1})` (`lem:old-tests`(i)).
* `HistoryTests.bondDeviation_stepField_le`: at the field `eq:step-field` the magnitudes
  `g_n ‖A(b)‖` bound the deviation from `V^{(n)}_W` on the bonds `𝖳`.
* `HistoryTests.StepIdentitySetting.stepTestsPass_stepField` gives the tests at the field
  of `eq:step-field` over `W ∈ 𝒲` when `χ_{n+1}(Ω_{n+1})` and the integrand over `A` do not vanish.

## Implementation notes

* **Which hypotheses serve which tests.**  The plaquette tests and the deviation tests off
  `Ω^{∼-1} \ 𝖱` read only the factors of the integrand.  The deviation tests of `Ω^{∼-1} \ 𝖱` need
  `lem:old-tests`(iii): its conclusion (`Holds`), the hypotheses on the numbers (`OldTestsNumbers`)
  and the regularity of the new data (`OldTestsNewRegular`).  The removal of `χ_n(Ω^∼_{n+1})`
  needs `lem:old-tests`(i): `Holds` and `OldTestsNumbers`.
* **The magnitudes.**  `lem:old-tests`(iii) is stated for any magnitudes `a(b)` which bound
  `‖V_n(b) V^{(n)}(b)⁻¹ - 1‖` on the bonds `(□'^{∼2})^*`; at the field `eq:step-field` the
  magnitudes `g_n ‖A(b)‖` of the fluctuation do (`bondDeviation_stepField_le`).

## References

* Core, `thm:step-identity` and its proof ("The grouping by the new region", "The old test
  functions"), `lem:old-tests`(i), (iii), `def:step-regions`(i), (iii), (v), `eq:new-omega`,
  `eq:new-s`, `def:step-weights`, `def:history`(ii)(c).
-/

@[expose] public section

open Finset

open scoped ENNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid GaugeGroup GaugeGroup.LieSpace

variable {N : ℕ}

/-! ### The geometry of `Ω^{∼2}_{n+1}` -/

namespace Label

variable {C : CubeSystem} {ord : ℕ} (ℓ : Label C ord) (hk : ord < C.k)
  {P Q : Finset (C.s (ord + 1) hk).Idx}

/-- **`Ω^{∼2}_{n+1} ⊆ D₃`** (Core, the proof of `thm:step-identity`, "The grouping by the new
region"): `Ω_{n+1} = Ω(𝖯, 𝖰)` keeps a distance of three cubes of `𝗋_{n+1}` from the complement of
`D₂` (`eq:new-omega`), so the cubes within two cubes of it lie in `D₃ = D₂^{∼-1}`. -/
theorem enlargeIter_two_newΩ_subset_D₃ : enlargeIter 2 (ℓ.newΩ hk P Q) ⊆ ℓ.D₃ hk P := by
  rw [enlargeIter_subset_iff, D₃, shrink_shrink]
  exact ℓ.newΩ_subset_shrink_three hk

/-- **`Ω^{∼2}_{n+1}` misses `𝖰'`** (Core, the proof of `thm:step-identity`, "The grouping by the
new region"): `Ω_{n+1} = Ω(𝖯, 𝖰)` keeps a distance of two cubes of `𝗋_{n+1}` from `𝖰'`
(`eq:new-omega`). -/
theorem disjoint_meet_enlargeIter_two_newΩ :
    Disjoint (meet (C.s (ord + 1) hk) (C.r (ord + 1) hk) Q) (enlargeIter 2 (ℓ.newΩ hk P Q)) := by
  refine disjoint_left.2 fun c hc hc' ↦ ?_
  obtain ⟨d, hd, hdc⟩ := mem_enlargeIter.1 hc'
  exact (mem_compl.1 hd) (mem_union_left _ (mem_enlargeIter.2 ⟨c, hc, hdc.symm⟩))

variable {ℓ hk}

/-- **A cube of `𝗌_{n+1}` in `Ω^{∼2}_{n+1}` is not a cube of `𝖰`**
(`disjoint_meet_enlargeIter_two_newΩ`). -/
theorem notMem_of_parent_mem_enlargeIter_two_newΩ {c : (C.s (ord + 1) hk).Idx}
    (hc : parent (C.s (ord + 1) hk) (C.r (ord + 1) hk) c ∈ enlargeIter 2 (ℓ.newΩ hk P Q)) :
    c ∉ Q := fun hcQ ↦
  disjoint_left.1 (ℓ.disjoint_meet_enlargeIter_two_newΩ hk)
    (mem_refine.1 (subset_refine_meet Q hcQ)) hc

/-- **A cube of `𝗌_{n+1}` in `D₂` is not a cube of `𝖯`**: `D₂` misses `𝖯'^∼`
(`def:step-regions`(ii)). -/
theorem notMem_of_parent_mem_D₂ {c : (C.s (ord + 1) hk).Idx}
    (hc : parent (C.s (ord + 1) hk) (C.r (ord + 1) hk) c ∈ ℓ.D₂ hk P) : c ∉ P := fun hcP ↦ by
  rw [D₂, mem_compl] at hc
  exact hc (mem_union_left _ (subset_enlarge _ (mem_refine.1 (subset_refine_meet P hcP))))

variable (ℓ hk) in
/-- **The empty set is a region of every step** (Core, `def:step-regions`, `eq:new-omega`): that of
the pair `(𝖯, 𝖰)` with every cube of `𝗌_{n+1}` in `D₁` in `𝖯`, for which `D₂ = ∅`. -/
theorem empty_mem_newRegions : ∅ ∈ ℓ.newRegions hk := by
  refine mem_newRegions.2
    ⟨_, Subset.rfl, ∅, empty_subset _, eq_empty_of_forall_notMem fun R hR ↦ ?_⟩
  -- the cube of `𝗌_{n+1}` at the centre of a cube `R` of the region lies in `D₁`, so it is in `𝖯`
  have hR₂ := ℓ.newΩ_subset_D₂ hk hR
  have hc : parent (C.s (ord + 1) hk) (C.r (ord + 1) hk)
      ((C.s (ord + 1) hk).cubeOf ((C.r (ord + 1) hk).centre R)) = R := by
    rw [parent_cubeOf (C.s_side_dvd_r hk), cubeOf_centre]
  exact notMem_of_parent_mem_D₂ (hc.symm ▸ hR₂)
    (mem_refine.2 (hc.symm ▸ ℓ.D₂_subset_D₁ hk hR₂))

namespace StepChoice

variable (σ : ℓ.StepChoice hk)

/-- **The cubes of `𝗌_{n+1}` in `S_{n+1} = (Ω_{n+1} \ Ω^{∼-1}_{n+1}) ∪ 𝖱`** (`eq:new-s`): those of
`Ω_{n+1} \ Ω^{∼-1}_{n+1}` and those of `𝖱`. -/
theorem inner_newS : (C.s (ord + 1) hk).inner σ.newS =
    refine (C.s (ord + 1) hk) (C.r (ord + 1) hk) (↑σ.region \ shrink 1 ↑σ.region) ∪ σ.R := by
  rw [newS, ((isUnion_unionSites _).of_dvd (C.s_side_dvd_r hk)).inner_union,
    inner_unionSites_of_dvd (C.s_side_dvd_r hk), inner_unionSites]

end StepChoice

end Label

namespace HistoryTests

variable {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} (H : HistoryTests C G)

/-! ### The deviation tests of `Ω^{∼2} \ Ω` are factors of `ζ(Ω^c)` -/

/-- **The deviation tests of `def:step-regions`(iii) for the cubes of `Ω^{∼2} \ Ω` are factors of
`ζ(Ω^c)`**, for every set `Ω` of cubes of `𝗋_{n+1}` (Core, the proof of `thm:step-identity`, "The
grouping by the new region": "every cube of `𝗌_{n+1}` in `Ω^{∼2}_{n+1}` lies in `D₃ ⊂ D₁` and in
neither `𝖯` nor `𝖰`", so that the factors of the cubes off `Ω_{n+1}` are among those of
`ζ(Ω^c_{n+1})`): if the deviation tests of `Ω^{∼2} \ Ω` vanish at `V_n`, so does `ζ(Ω^c)`, at
every field `V_{n+1}`.  For every pair `(𝖯, 𝖰)` with `Ω(𝖯, 𝖰) = Ω` such a cube lies in `D₃`
(`Label.enlargeIter_two_newΩ_subset_D₃`) and not in `𝖰`
(`Label.notMem_of_parent_mem_enlargeIter_two_newΩ`), so that its factor `χ̄(f'/2ϑ_n)` is one of
the term of `(𝖯, 𝖰)`.  The companion of `regionTest_mul_stepZeta_eq_zero` (the plaquette tests);
the cubes of `Ω^{∼2}` in `Ω` carry no factor of `ζ(Ω^c)`. -/
theorem stepZeta_eq_zero_of_deviationTestProduct_eq_zero {n : ℕ} (ℓ : Label C n)
    {hk : n < C.k} (Ω : Finset (C.r (n + 1) hk).Idx) (g : ℝ) {Vn : GField G (C.cellNum n)}
    (Vn' : GField G (C.cellNum (n + 1)))
    (h : H.deviationTestProduct n hk ((C.r (n + 1) hk).unionSites (enlargeIter 2 Ω \ Ω)) Vn = 0) :
    H.stepZeta ℓ hk g Ω Vn Vn' = 0 := by
  rw [deviationTestProduct, softProduct, inner_unionSites_of_dvd (C.s_side_dvd_r hk),
    Finset.prod_eq_zero_iff] at h
  obtain ⟨c, hc, hc0⟩ := h
  rw [mem_refine, mem_sdiff] at hc
  rw [stepZeta]
  refine Finset.sum_eq_zero fun P _ ↦ Finset.sum_eq_zero fun Q hQ ↦ ?_
  obtain ⟨-, rfl⟩ := Finset.mem_filter.1 hQ
  have h0 : softTerm H.κs (2 * H.ϑ n) (fun c ↦ H.deviation n hk c Vn)
      (refine (C.s (n + 1) hk) (C.r (n + 1) hk) (ℓ.D₃ hk P) \
        refine (C.s (n + 1) hk) (C.r (n + 1) hk) (ℓ.newΩ hk P Q))
      (Q \ refine (C.s (n + 1) hk) (C.r (n + 1) hk) (ℓ.newΩ hk P Q)) = 0 := by
    rw [softTerm]
    refine mul_eq_zero_of_left (Finset.prod_eq_zero (i := c) ?_ hc0) _
    simp only [mem_sdiff, mem_refine]
    exact ⟨⟨ℓ.enlargeIter_two_newΩ_subset_D₃ hk hc.1, hc.2⟩,
      fun h ↦ Label.notMem_of_parent_mem_enlargeIter_two_newΩ hc.1 h.1⟩
  simp only [zetaTerm, h0, mul_zero, zero_mul]

variable {H} {n : ℕ} {ℓ : Label C n} {hk : n < C.k}

/-- **The deviation tests of `Ω^{∼2}` do not vanish where `ζ(Ω^c)` and `χ'_n(Ω)` do not** (Core, the
proof of `thm:step-identity`, "The grouping by the new region"), for a region `Ω` of the step:
the tests of the cubes of `Ω^{∼2} \ Ω` are factors of `ζ(Ω^c)`
(`stepZeta_eq_zero_of_deviationTestProduct_eq_zero`), the others are those of `χ'_n(Ω)`. -/
theorem deviationTestProduct_stepTestRegion_ne_zero {Ω : ℓ.newRegions hk} {g : ℝ}
    {Vn : GField G (C.cellNum n)} {Vn' : GField G (C.cellNum (n + 1))}
    (hζ : H.stepZeta ℓ hk g Ω Vn Vn' ≠ 0)
    (hχ : H.deviationTestProduct n hk ((C.r (n + 1) hk).unionSites Ω) Vn ≠ 0) :
    H.deviationTestProduct n hk (ℓ.stepTestRegion Ω) Vn ≠ 0 := by
  have hζ' := mt (H.stepZeta_eq_zero_of_deviationTestProduct_eq_zero ℓ Ω g Vn') hζ
  rw [← ne_eq, deviationTestProduct_ne_zero_iff] at hζ'
  rw [deviationTestProduct_ne_zero_iff] at hχ ⊢
  simp only [Label.stepTestRegion, inner_unionSites_of_dvd (C.s_side_dvd_r hk), mem_refine,
    mem_sdiff] at hζ' hχ ⊢
  exact fun c hc ↦ (em _).elim (hχ c) fun hcΩ ↦ hζ' c ⟨hc, hcΩ⟩

/-- **The tests of the step pass where the factors of the region do not vanish** (Core, the proof
of `thm:step-identity`, "The grouping by the new region": "where these factors do not vanish, the
factors of the test functions of Definition `def:step-regions`(i) and (iii) for the cubes of
`Ω^{∼2}_{n+1}` do not vanish, which is the hypothesis of Lemma `lem:old-tests`"): if
`χ_{n+1}(Ω) ζ(Ω^c)` at `M(V_n)` and `χ'_n(Ω)` do not vanish, then `StepTestsPass`
(`regionTest_mul_stepZeta_eq_zero`, `deviationTestProduct_stepTestRegion_ne_zero`).  For the
factors after the insertion of the tests of the fluctuation, where `χ'_n(S_{n+1})` replaces
`χ'_n(Ω_{n+1})`, see `OldTestsConstants.Holds.stepTestsPass`. -/
theorem stepTestsPass_of_deviationTestProduct_ne_zero {σ : ℓ.StepChoice hk}
    {Vn : GField G (C.cellNum n)} {g : ℝ}
    (hζ : H.regionTest (n + 1) hk ((C.r (n + 1) hk).unionSites σ.region)
        (stepAverage C.toScales H.cubeTest.hr n hk Vn) *
      H.stepZeta ℓ hk g σ.region Vn (stepAverage C.toScales H.cubeTest.hr n hk Vn) ≠ 0)
    (hχ : H.deviationTestProduct n hk ((C.r (n + 1) hk).unionSites σ.region) Vn ≠ 0) :
    H.StepTestsPass ℓ σ Vn :=
  ⟨mt (H.regionTest_mul_stepZeta_eq_zero ℓ σ.region g) hζ,
    deviationTestProduct_stepTestRegion_ne_zero (right_ne_zero_of_mul hζ) hχ⟩

end HistoryTests

/-! ### The tests of `Ω^{∼2}_{n+1}` pass -/

/-- **The product of the sharp test functions does not vanish iff every test passes**:
`∏_{□ ∈ s} 1_{f_□ < t} ≠ 0` iff `f_□ < t` for every `□ ∈ s`. -/
theorem sharpProduct_ne_zero_iff {ι : Type*} {t : ℝ≥0∞} {f : ι → ℝ≥0∞} {s : Finset ι} :
    sharpProduct t f s ≠ 0 ↔ ∀ i ∈ s, f i < t := by
  rw [sharpProduct, prod_ne_zero_iff]
  exact forall₂_congr fun i _ ↦ by split_ifs with h <;> simp [h]

namespace OldTestsConstants.Holds

variable {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {H : HistoryTests C G}
  {O : OldTestsConstants} {eM₁ R₂ : ℕ} {B₃ : ℝ} {n : ℕ} {hk : n < C.k} {ℓ : Label C n}
  {σ : ℓ.StepChoice hk} {Vn : GField G (C.cellNum n)}

/-- **`χ'_n(S_{n+1}) = χ'_n(Ω_{n+1})` where the tests of the fluctuation pass off `𝖱`** (Core, the
proof of `thm:step-identity`, "The fluctuation", `lem:old-tests`(iii)), at a field `V_n` and
magnitudes `a`, for a set `𝖱` of cubes of `Ω^{∼-1}_{n+1}` and `S_{n+1} = (Ω \ Ω^{∼-1}) ∪ 𝖱`: if
`χ^{(n)}(Ω^{∼-1}_{n+1} \ 𝖱)` does not vanish and `a(b)` bounds `‖V_n(b) V^{(n)}(b)⁻¹ - 1‖` on the
bonds `(□'^{∼2})^*` of the cubes `□'` of `Ω^{∼-1} \ 𝖱`.  The cubes of `Ω_{n+1}` which are not in
`S_{n+1}` are those of `Ω^{∼-1} \ 𝖱`; they have `f'' < ϑ_n`, hence `f' ≤ 2ϑ_n`
(`deviation_le_two_mul`) and a factor one in `χ'_n(Ω_{n+1})`.  Only these cubes need the lemma, its
hypotheses on the numbers, the regularity of the new data and the plaquette tests of `Ω^{∼2}`
(which make the reference fields defined).  The set `𝖱` need not be that of the choice `σ`, whose
new data are the regular ones. -/
theorem deviationTestProduct_newS_eq (h : O.Holds H eM₁ R₂ B₃) (hnum : H.OldTestsNumbers O n)
    {hLR : 27 < 8 * C.L * C.R (n + 1)} {V : Data G C.toScales} {heM₁ : eM₁ ≤ C.mT + C.k}
    {W : (ℓ.step σ hLR).toDomainSeq.Support eM₁ heM₁ R₂} {ε : ℝ}
    (hreg : H.OldTestsNewRegular O ℓ σ hLR Vn V W ε)
    (hP : H.plaquetteTestProduct n hk (ℓ.stepTestRegion σ.region) Vn ≠ 0)
    {R : Finset (C.s (n + 1) hk).Idx} (hR : R ⊆ C.innerCubes hk σ.region)
    {a : Fin 4 × Site (C.cellNum n) → ℝ≥0∞}
    (hpass : fluctPassProduct hk (H.ϑ n) a (C.innerCubes hk σ.region \ R) ≠ 0)
    (ha : ∀ c ∈ C.innerCubes hk σ.region \ R, ∀ b ∈ deviationBonds n hk c,
      bondDeviation Vn (H.stepEvaluationField ℓ σ hLR W.sites V Vn) b ≤ a b) :
    H.deviationTestProduct n hk ((C.r (n + 1) hk).unionSites
        (↑σ.region \ shrink 1 ↑σ.region) ∪ (C.s (n + 1) hk).unionSites R) Vn =
      H.deviationTestProduct n hk ((C.r (n + 1) hk).unionSites σ.region) Vn := by
  rw [← Label.StepChoice.newS_setR σ hR]
  refine prod_subset ((C.s (n + 1) hk).inner_mono (σ.setR R).newS_subset_region)
    fun c hc hcS ↦ ?_
  rw [inner_unionSites_of_dvd (C.s_side_dvd_r hk), mem_refine] at hc
  rw [Label.StepChoice.inner_newS, Label.StepChoice.setR_R σ hR, Label.StepChoice.region_setR,
    mem_union, not_or, mem_refine, mem_sdiff, not_and, not_not] at hcS
  have hc' : c ∈ C.innerCubes hk σ.region \ R :=
    mem_sdiff.2 ⟨CubeSystem.mem_innerCubes.2 (hcS.1 hc), hcS.2⟩
  exact softChi_eq_one hnum.κs_pos (ENNReal.div_le_of_le_mul (by
    rw [one_mul]
    exact h.deviation_le_two_mul hnum hP hreg (mem_sdiff.1 hc').1 (ha c hc')
      (sharpProduct_ne_zero_iff.1 hpass c hc')))

/-- **The deviation tests of `Ω^{∼2}_{n+1}` pass where the factors of the step do not vanish**
(Core, the proof of `thm:step-identity`, "The grouping by the new region", with
`lem:old-tests`(iii)), at a field `V_n` and magnitudes `a`: if `ζ(Ω^c)` (at any field `V_{n+1}`)
and the factors `χ^{(n)}(Ω^{∼-1} \ 𝖱) χ^{(n)c}(𝖱) χ'_n(S_{n+1})` (`stepFluctWeight`) do not vanish,
and `a(b)` bounds `‖V_n(b) V^{(n)}(b)⁻¹ - 1‖` on the bonds `(□'^{∼2})^*` of the cubes `□'` of
`Ω^{∼-1} \ 𝖱`, then no factor `χ̄(f'_{□'}(V_n)/2ϑ_n)` of the deviation tests of
`def:step-regions`(iii) (threshold `2ϑ_n`) of the cubes of `Ω^{∼2}` vanishes.  The
cubes of `Ω^{∼2} \ Ω` carry factors of `ζ(Ω^c)`
(`HistoryTests.deviationTestProduct_stepTestRegion_ne_zero`), and `χ'_n(Ω)` is `χ'_n(S_{n+1})`, a
factor of `stepFluctWeight`, by `lem:old-tests`(iii) (`deviationTestProduct_newS_eq`). -/
theorem deviationTestProduct_ne_zero (h : O.Holds H eM₁ R₂ B₃) (hnum : H.OldTestsNumbers O n)
    {hLR : 27 < 8 * C.L * C.R (n + 1)} {V : Data G C.toScales} {heM₁ : eM₁ ≤ C.mT + C.k}
    {W : (ℓ.step σ hLR).toDomainSeq.Support eM₁ heM₁ R₂} {ε : ℝ}
    (hreg : H.OldTestsNewRegular O ℓ σ hLR Vn V W ε)
    (hP : H.plaquetteTestProduct n hk (ℓ.stepTestRegion σ.region) Vn ≠ 0) {g : ℝ}
    {Vn' : GField G (C.cellNum (n + 1))} (hζ : H.stepZeta ℓ hk g σ.region Vn Vn' ≠ 0)
    {a : Fin 4 × Site (C.cellNum n) → ℝ≥0∞} (hχ : H.stepFluctWeight σ.region σ.R a Vn ≠ 0)
    (ha : ∀ c ∈ C.innerCubes hk σ.region \ σ.R, ∀ b ∈ deviationBonds n hk c,
      bondDeviation Vn (H.stepEvaluationField ℓ σ hLR W.sites V Vn) b ≤ a b) :
    H.deviationTestProduct n hk (ℓ.stepTestRegion σ.region) Vn ≠ 0 := by
  rw [HistoryTests.stepFluctWeight, mul_ne_zero_iff, mul_ne_zero_iff] at hχ
  obtain ⟨⟨hpass, -⟩, hS⟩ := hχ
  refine HistoryTests.deviationTestProduct_stepTestRegion_ne_zero hζ ?_
  rwa [← h.deviationTestProduct_newS_eq hnum hreg hP σ.R_subset hpass ha]

/-- **The tests of the step pass where its factors do not vanish** (Core, the proof of
`thm:step-identity`, "The grouping by the new region": "where these factors do not vanish, the
factors of the test functions of Definition `def:step-regions`(i) and (iii) for the cubes of
`Ω^{∼2}_{n+1}` do not vanish, which is the hypothesis of Lemma `lem:old-tests`"), at a field `V_n`
and magnitudes `a`: if `χ_{n+1}(Ω) ζ(Ω^c)` at `V_{n+1} = M(V_n)` and the factors
`χ^{(n)}(Ω^{∼-1} \ 𝖱) χ^{(n)c}(𝖱) χ'_n(S_{n+1})` do not vanish, and `a(b)` bounds
`‖V_n(b) V^{(n)}(b)⁻¹ - 1‖` on the bonds `(□'^{∼2})^*` of the cubes of `Ω^{∼-1} \ 𝖱`, then
`StepTestsPass`.  The plaquette tests come from `regionTest_mul_stepZeta_eq_zero`, the deviation
tests from `deviationTestProduct_ne_zero`.  The Core inserts the factor `χ'_n(Ω_{n+1})` of all the
cubes of `Ω_{n+1}`; in the terms of `eq:step-identity` it is `χ'_n(S_{n+1})` and the tests of the
fluctuation, which give the deviation tests of `Ω^{∼-1} \ 𝖱` by `lem:old-tests`(iii). -/
theorem stepTestsPass (h : O.Holds H eM₁ R₂ B₃) (hnum : H.OldTestsNumbers O n)
    {hLR : 27 < 8 * C.L * C.R (n + 1)} {V : Data G C.toScales} {heM₁ : eM₁ ≤ C.mT + C.k}
    {W : (ℓ.step σ hLR).toDomainSeq.Support eM₁ heM₁ R₂} {ε : ℝ}
    (hreg : H.OldTestsNewRegular O ℓ σ hLR Vn V W ε) {g : ℝ}
    (hζ : H.regionTest (n + 1) hk ((C.r (n + 1) hk).unionSites σ.region)
        (stepAverage C.toScales H.cubeTest.hr n hk Vn) *
      H.stepZeta ℓ hk g σ.region Vn (stepAverage C.toScales H.cubeTest.hr n hk Vn) ≠ 0)
    {a : Fin 4 × Site (C.cellNum n) → ℝ≥0∞} (hχ : H.stepFluctWeight σ.region σ.R a Vn ≠ 0)
    (ha : ∀ c ∈ C.innerCubes hk σ.region \ σ.R, ∀ b ∈ deviationBonds n hk c,
      bondDeviation Vn (H.stepEvaluationField ℓ σ hLR W.sites V Vn) b ≤ a b) :
    H.StepTestsPass ℓ σ Vn := by
  have hP : H.plaquetteTestProduct n hk (ℓ.stepTestRegion σ.region) Vn ≠ 0 :=
    mt (H.regionTest_mul_stepZeta_eq_zero ℓ σ.region g) hζ
  exact ⟨hP, h.deviationTestProduct_ne_zero hnum hreg hP (right_ne_zero_of_mul hζ) hχ ha⟩

/-! ### The old test functions go -/

/-- **`lem:old-tests`(i): `χ_n(Ω^∼_{n+1}) = 1`** where the tests of the step pass (Core, the proof
of `thm:step-identity`, "The old test functions": "`f_□(V_n) ≤ ε_n` for the cubes `□` of `𝗌_n` in
`Ω^∼_{n+1}`, so that `χ_n(Ω^∼_{n+1}) = 1`, since `χ̄ = 1` on `[0, 1]`"): every factor is one
(`softChi_plaquetteTest_eq_one`); for `n = 0`, `χ₀ = 1`. -/
theorem regionTest_unionSites_enlarge_eq_one (h : O.Holds H eM₁ R₂ B₃)
    (hnum : H.OldTestsNumbers O n) (hT : H.StepTestsPass ℓ σ Vn) :
    H.regionTest n hk.le ((C.r (n + 1) hk).unionSites (enlarge ↑σ.region)) Vn = 1 := by
  obtain rfl | hn := eq_or_ne n 0
  · exact H.regionTest_zero ..
  rw [H.regionTest_of_ne_zero hn, CubeTestParams.testProduct_eq_softProduct, softProduct]
  exact prod_eq_one fun c hc ↦ h.softChi_plaquetteTest_eq_one hn hnum hT hc

/-- **The old test function of the label is `χ_n(Ω_n \ Ω^∼_{n+1})`** where the tests of the step
pass (Core, the proof of `thm:step-identity`, "The old test functions"): `χ_n(Ω_n) =
χ_n(Ω_n \ Ω^∼_{n+1}) χ_n(Ω^∼_{n+1})` (`labelTest_eq_regionTest_sdiff_mul_regionTest`) and
`χ_n(Ω^∼_{n+1}) = 1` by `lem:old-tests`(i) (`regionTest_unionSites_enlarge_eq_one`).  Both test
functions are those of `def:density`, which omit the cubes of the sets `Y^{∼-6}` of the relic
regions `(Y, n)`; the right side is the factor of `stepFieldWeight`. -/
theorem labelTest_eq_regionTest_sdiff (h : O.Holds H eM₁ R₂ B₃) (hnum : H.OldTestsNumbers O n)
    (hT : H.StepTestsPass ℓ σ Vn) :
    H.labelTest ℓ Vn =
      H.regionTest n hk.le
        (ℓ.densityTestRegion \ (C.r (n + 1) hk).unionSites (enlarge ↑σ.region)) Vn := by
  obtain ⟨P, -, Q, -, hPQ⟩ := Label.mem_newRegions.1 σ.region.2
  rw [H.labelTest_eq_regionTest_sdiff_mul_regionTest ℓ hk P Q, hPQ,
    h.regionTest_unionSites_enlarge_eq_one hnum hT, mul_one]

end OldTestsConstants.Holds

/-! ### The tests at the field `eq:step-field` -/

namespace HistoryTests

variable {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} (H : HistoryTests C G)
  {n : ℕ} {ℓ : Label C n} {hk : n < C.k} {hLR : 27 < 8 * C.L * C.R (n + 1)}
  {Ω : ℓ.newRegions hk} {W : Finset (Site C.size)} {V : Data G C.toScales} {g : ℝ}
  {A : ℓ.regionUnitBonds Ω → LieSpace H.cubeTest.hG}
  {w : (ℓ.stepCoordinateSets hLR Ω).coarse → G.carrier} {Vo : GField G (C.cellNum n)}

/-- **At the field `eq:step-field` the magnitudes of the fluctuation bound the deviation from
`V^{(n)}_W`** on the bonds `𝖳` of the tests of the fluctuation (Core, the proof of
`lem:old-tests`(iii): "`‖V_n(b) V^{(n)}(b)⁻¹ - 1‖ ≤ g_n ‖A(b)‖`"), for `g_n ≥ 0`: these bonds lie
in `𝖻^*(Ω_{n+1})` (`CubeSystem.fluctTestBonds_subset_stepStarBonds`), where the field is
`e^{i g_n A(b)} V^{(n)}_W(b)` (`stepField_apply_of_mem_regionUnitBonds`). -/
theorem bondDeviation_stepField_le (hg : 0 ≤ g) {b : Fin 4 × Site (C.cellNum n)}
    (hb : b ∈ C.fluctTestBonds hk Ω) :
    bondDeviation (H.stepField ℓ hLR Ω W V g A w Vo) (H.stepEvaluationFieldAt ℓ hLR Ω W V w Vo)
      b ≤ fluctMagnitude g (ℓ.regionFluct Ω A) b := by
  have hb' : C.unitBond n hk b ∈ ℓ.regionUnitBonds Ω :=
    Scales.mem_unitStarBonds.2 (CubeSystem.fluctTestBonds_subset_stepStarBonds hb)
  rw [fluctMagnitude, Label.regionFluct_apply, Scales.fluctOnBonds_of_mem _ hb']
  refine (bondDeviation_le_of_apply_eq_expChart_mul
    (H.stepField_apply_of_mem_regionUnitBonds hb')).trans_eq ?_
  rw [abs_of_nonneg hg]

namespace StepIdentitySetting

variable {H} [NeZero N] {r : ℝ} {L : ℕ} {O : OldTestsConstants} {K : MinimiserConstants G r L}
  {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ} {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] (T : H.StepIdentitySetting O K hr hG eMc ℓ hk)

/-- **In the setting, at the field `eq:step-field`, the magnitudes `g_n ‖A(b)‖` bound the deviation
of `V_n` from `V^{(n)}`** on the bonds `(□'^{∼2})^*` of the cubes `□'` of `Ω^{∼-1}_{n+1}`, for
`W ∈ 𝒲` and a fluctuation `A` of the domain: the hypothesis on the magnitudes of the consequences of
`lem:old-tests`(iii) (`HistoryTests.bondDeviation_stepField_le`, with
`V^{(n)} = V^{(n)}_W`, `stepEvaluationField_stepField`). -/
theorem bondDeviation_stepField_le (σ : ℓ.StepChoice hk)
    {Vout : ℓ.stepOutBonds σ.region → G.carrier}
    {w : (ℓ.stepCoordinateSets T.hLR σ.region).coarse → G.carrier}
    (hw : w ∈ T.regularSet σ.region Vout) {A : ℓ.regionUnitBonds σ.region → LieSpace H.cubeTest.hG}
    (hA : A ∈ fluctDomain H.cubeTest.hG T.g (H.stepRadius O n)) {c : (C.s (n + 1) hk).Idx}
    (hc : c ∈ C.innerCubes hk σ.region) {b : Fin 4 × Site (C.cellNum n)}
    (hb : b ∈ deviationBonds n hk c) :
    bondDeviation (H.stepField ℓ T.hLR σ.region (T.W σ.region).sites T.V T.g A w
        (T.outField σ.region Vout))
      (H.stepEvaluationField ℓ σ T.hLR (T.support σ).sites T.V
        (H.stepField ℓ T.hLR σ.region (T.W σ.region).sites T.V T.g A w
          (T.outField σ.region Vout))) b ≤
      fluctMagnitude T.g (ℓ.regionFluct σ.region A) b := by
  rw [support_sites, H.stepEvaluationField_stepField σ (T.W σ.region) K.R₂_pos
    (T.isStepCoordinatePoint_stepRadius hw) (T.norm_lieForm_stepScaledFluct_le σ.region hA)]
  exact H.bondDeviation_stepField_le T.hyp.g_pos.le
    (CubeSystem.deviationBonds_subset_fluctTestBonds hc hb)

/-- **The tests of the step pass at the field `eq:step-field` where the integrand does not
vanish** (Core, the proof of `thm:step-identity`, "The grouping by the new region": "where these
factors do not vanish, the factors of the test functions of Definition `def:step-regions`(i)
and (iii) for the cubes of `Ω^{∼2}_{n+1}` do not vanish"), in the setting, at a choice `σ`, a field
`V^{out}_n`, a field `W ∈ 𝒲` and a fluctuation `A` of the domain: if `χ_{n+1}(Ω_{n+1})` at
`(W, M(V^{out}_n))` and the integrand over `A` of the term of `(Ω_{n+1}, 𝖱)` do not vanish, then
`StepTestsPass` at the field `V_n` of `eq:step-field` (`OldTestsConstants.Holds.stepTestsPass`):
`M(V_n) = (W, M(V^{out}_n))` (`stepAverage_stepField`), the new data are regular
(`oldTestsNewRegular_stepField`), and the magnitudes `g_n ‖A‖` bound the deviation of `V_n` from
`V^{(n)} = V^{(n)}_W` (`bondDeviation_stepField_le`, `stepEvaluationField_stepField`). -/
theorem stepTestsPass_stepField (σ : ℓ.StepChoice hk) {Vout : ℓ.stepOutBonds σ.region → G.carrier}
    {w : (ℓ.stepCoordinateSets T.hLR σ.region).coarse → G.carrier}
    (hw : w ∈ T.regularSet σ.region Vout) {A : ℓ.regionUnitBonds σ.region → LieSpace H.cubeTest.hG}
    (hA : A ∈ fluctDomain H.cubeTest.hG T.g (H.stepRadius O n))
    {Φ : GField G (C.cellNum n) → E}
    (hχ : H.regionTest (n + 1) hk ((C.r (n + 1) hk).unionSites σ.region)
      (H.stepNewField ℓ T.hLR σ.region w (T.outField σ.region Vout)) ≠ 0)
    (hF : T.fluctIntegrand σ.region σ.R Φ A w (T.outField σ.region Vout) ≠ 0) :
    H.StepTestsPass ℓ σ (H.stepField ℓ T.hLR σ.region (T.W σ.region).sites T.V T.g A w
      (T.outField σ.region Vout)) := by
  have hM := H.stepAverage_stepField (T.isStepCoordinatePoint_stepRadius hw)
    (T.norm_lieForm_stepScaledFluct_le σ.region hA)
  rw [fluctIntegrand, stepFluctIntegrand, smul_ne_zero_iff, stepFluctFactor, smul_ne_zero_iff]
    at hF
  obtain ⟨hχ', hW, -⟩ := hF
  have hζ := mt stepFieldWeight_eq_zero_of_stepZeta_eq_zero (left_ne_zero_of_mul hW)
  rw [← hM] at hχ hζ
  refine T.holds.stepTestsPass T.hyp.numbers (T.oldTestsNewRegular_stepField σ hw hA)
    (mul_ne_zero hχ hζ) hχ' fun c hc b ↦ T.bondDeviation_stepField_le σ hw hA (mem_sdiff.1 hc).1

end StepIdentitySetting

end HistoryTests

end WilsonLoop

end CoreLean
