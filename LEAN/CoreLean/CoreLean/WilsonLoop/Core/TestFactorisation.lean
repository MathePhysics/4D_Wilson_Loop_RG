module

public import CoreLean.WilsonLoop.Core.History

@[expose] public section

/-!
# The factorisation of test functions along unions of cubes

The test function `χ_j(X)` of the step `j` on a set `X` of sites (Core
(`Continuum Limit Drafts/BALABAN_CORE.tex`), `def:soft-test`) is the product of the soft test
functions `χ̄(f_□(V_j) / t)` of the cubes `□` of `𝗌_j` in `X`.  A cube of `𝗌_j` in `X` lies in a
union `Y` of cubes of `𝗌_j` or misses it, so `χ_j(X)` is the product of `χ_j(X ∩ Y)` and of
`χ_j(X \ Y)`.  The grids of a cube system are nested: `𝗌_j` is finer than `𝗋_i` for `j ≤ i`, so a
union of cubes of `𝗋_i` is such a `Y`.

The proof of `thm:step-identity` begins: "We write
`χ_n(Ω_n) = χ_n(Ω_n \ Ω^∼_{n+1}) χ_n(Ω^∼_{n+1})`", `Ω^∼_{n+1}` a union of cubes of `𝗋_{n+1}`.
With the convention of `def:density` the test function `χ_n(Ω_n)` of a label omits the cubes of
`𝗌_n` in the sets `Y^{∼-6}` of its relic regions `(Y, n)` (`HistoryTests.labelTest`,
`Label.densityTestRegion`); these sets lie in `Ω_n \ Ω^∼_{n+1}`, and the split holds with
`χ_n(Ω_n)` and `χ_n(Ω_n \ Ω^∼_{n+1})` read with this convention.

## Main statements

* `CoreLean.WilsonLoop.CubeTestParams.testProduct_inter_mul_testProduct_sdiff`,
  `CoreLean.WilsonLoop.HistoryTests.regionTest_inter_mul_regionTest_sdiff`: for a union `Y` of
  cubes of `𝗌_j`, `χ_j(X ∩ Y) χ_j(X \ Y) = χ_j(X)` (`def:soft-test`); for `Y ⊆ X`,
  `χ_j(X \ Y) χ_j(Y) = χ_j(X)` (`testProduct_sdiff_mul_testProduct`,
  `regionTest_sdiff_mul_regionTest`).
* `CoreLean.WilsonLoop.CubeSystem.s_side_dvd_r_of_le`: the grid `𝗌_j` is finer than `𝗋_i` for
  `j ≤ i`.
* `CoreLean.WilsonLoop.HistoryTests.labelTest_eq_regionTest_sdiff_mul_regionTest`: the split
  `χ_n(Ω_n) = χ_n(Ω_n \ Ω^∼_{n+1}) χ_n(Ω^∼_{n+1})` of the proof of `thm:step-identity`, with
  `χ_n(Ω_n)` and `χ_n(Ω_n \ Ω^∼_{n+1})` those of `def:density`.

## References

Core, `def:soft-test`, `def:parameters`(i), `def:density`, `thm:step-identity` (its proof, "The
old test functions").
-/

open Finset

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid

variable {N : ℕ}

namespace CubeSystem

variable {C : CubeSystem} {j : ℕ}

/-- **The grid `𝗌_j` is finer than `𝗋_i` for `j ≤ i`** (Core, `def:parameters`(i)): the side
`L M₂ R_j a_j` divides `M R_i a_i`, since `L M₂ ≤ M` and `R_j a_j ≤ R_i a_i`. -/
theorem s_side_dvd_r_of_le {i : ℕ} (hji : j ≤ i) (hi : i ≤ C.k) :
    (C.s j (hji.trans hi)).side ∣ (C.r i hi).side :=
  (s_side_dvd_r _).trans (r_side_dvd_r_of_le hji hi)

end CubeSystem

namespace CubeTestParams

variable {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} (P : CubeTestParams C G)

/-- **The test function on a set split by a union of cubes** (Core, `def:soft-test`): for a union
`Y` of cubes of `𝗌_j`, `χ_j(X ∩ Y) χ_j(X \ Y) = χ_j(X)`, since a cube of `𝗌_j` in `X` lies in `Y`
or misses it. -/
theorem testProduct_inter_mul_testProduct_sdiff {j : ℕ} {hj : j ≤ C.k} {Y : Finset (Site C.size)}
    (hY : (C.s j hj).IsUnion Y) (κ : ℝ) (t : ENNReal) (X : Finset (Site C.size))
    (V : GField G (C.cellNum j)) :
    P.testProduct j hj κ t (X ∩ Y) V * P.testProduct j hj κ t (X \ Y) V =
      P.testProduct j hj κ t X V := by
  simp only [testProduct_eq_softProduct, softProduct, inner_inter, hY.inner_sdiff,
    prod_inter_mul_prod_sdiff]

/-- **The test function on a set and on a union of cubes inside it** (Core, `def:soft-test`): for a
union `Y ⊆ X` of cubes of `𝗌_j`, `χ_j(X \ Y) χ_j(Y) = χ_j(X)`, as `Finset.prod_sdiff`. -/
theorem testProduct_sdiff_mul_testProduct {j : ℕ} {hj : j ≤ C.k} {X Y : Finset (Site C.size)}
    (hY : (C.s j hj).IsUnion Y) (hYX : Y ⊆ X) (κ : ℝ) (t : ENNReal)
    (V : GField G (C.cellNum j)) :
    P.testProduct j hj κ t (X \ Y) V * P.testProduct j hj κ t Y V =
      P.testProduct j hj κ t X V := by
  rw [mul_comm, ← P.testProduct_inter_mul_testProduct_sdiff hY κ t X V, inter_eq_right.2 hYX]

end CubeTestParams

namespace HistoryTests

variable {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier] (H : HistoryTests C G)

/-- **The test function `χ_j(X)` on a set split by a union of cubes** (Core, `def:soft-test`):
for a union `Y` of cubes of `𝗌_j`, `χ_j(X ∩ Y) χ_j(X \ Y) = χ_j(X)`; for `j = 0` all three are
`1`. -/
theorem regionTest_inter_mul_regionTest_sdiff {j : ℕ} {hj : j ≤ C.k} {Y : Finset (Site C.size)}
    (hY : (C.s j hj).IsUnion Y) (X : Finset (Site C.size)) (V : GField G (C.cellNum j)) :
    H.regionTest j hj (X ∩ Y) V * H.regionTest j hj (X \ Y) V = H.regionTest j hj X V := by
  unfold regionTest
  split_ifs
  · exact one_mul 1
  · exact H.cubeTest.testProduct_inter_mul_testProduct_sdiff hY ..

/-- **The test function `χ_j(X)` on a set and on a union of cubes inside it** (Core,
`def:soft-test`): for a union `Y ⊆ X` of cubes of `𝗌_j`, `χ_j(X \ Y) χ_j(Y) = χ_j(X)`, as
`Finset.prod_sdiff`. -/
theorem regionTest_sdiff_mul_regionTest {j : ℕ} {hj : j ≤ C.k} {X Y : Finset (Site C.size)}
    (hY : (C.s j hj).IsUnion Y) (hYX : Y ⊆ X) (V : GField G (C.cellNum j)) :
    H.regionTest j hj (X \ Y) V * H.regionTest j hj Y V = H.regionTest j hj X V := by
  rw [mul_comm, ← H.regionTest_inter_mul_regionTest_sdiff hY X V, inter_eq_right.2 hYX]

/-- **The split of the test function of a label along `Ω^∼_{n+1}`** (Core, the proof of
`thm:step-identity`, "The old test functions": "We write
`χ_n(Ω_n) = χ_n(Ω_n \ Ω^∼_{n+1}) χ_n(Ω^∼_{n+1})`"): for a step `(𝖯, 𝖰)` with the region
`Ω_{n+1}`, the test function `χ_n(Ω_n)` of the label is the product of the factor
`χ_n(Ω_n \ Ω^∼_{n+1})` of `eq:step-identity` and of the test function of the cubes of `𝗌_n` in
`Ω^∼_{n+1}`, which the step removes by `lem:old-tests`(i).

Here `χ_n(Ω_n)` and `χ_n(Ω_n \ Ω^∼_{n+1})` are those of `def:density`: they omit the cubes of `𝗌_n`
in the sets `Y^{∼-6}` of the relic regions `(Y, n)` of the label (`labelTest`, the region
`Label.densityTestRegion`, as in `stepFieldWeight`).  These sets lie in `Ω_n \ Ω^∼_{n+1}`
(`Label.unionSites_enlarge_newΩ_subset_densityTestRegion`), so the factor `χ_n(Ω^∼_{n+1})` is the
test function of all the cubes of `𝗌_n` in `Ω^∼_{n+1}`, a union of cubes of `𝗋_{n+1}` and hence of
`𝗌_n`.  This is the reading under which the Core's split holds; with the test function of
`def:soft-test` on all the cubes of `𝗌_n` in `Ω_n` on the left the identity fails by the factor
`∏_{□ ⊂ Y^{∼-6}} χ̄(f_□ / ε_n)`. -/
theorem labelTest_eq_regionTest_sdiff_mul_regionTest {ord : ℕ} (ℓ : Label C ord)
    (hk : ord < C.k) (P Q : Finset (C.s (ord + 1) hk).Idx) (V : GField G (C.cellNum ord)) :
    H.labelTest ℓ V =
      H.regionTest ord ℓ.ord_le
          (ℓ.densityTestRegion \ (C.r (ord + 1) hk).unionSites (enlarge (ℓ.newΩ hk P Q))) V *
        H.regionTest ord ℓ.ord_le ((C.r (ord + 1) hk).unionSites (enlarge (ℓ.newΩ hk P Q))) V := by
  have hY : (C.s ord ℓ.ord_le).IsUnion
      ((C.r (ord + 1) hk).unionSites (enlarge (ℓ.newΩ hk P Q))) :=
    (isUnion_unionSites _).of_dvd (C.s_side_dvd_r_of_le (Nat.le_succ ord) hk)
  rw [labelTest]
  exact (H.regionTest_sdiff_mul_regionTest hY
    (ℓ.unionSites_enlarge_newΩ_subset_densityTestRegion hk) V).symm

end HistoryTests

end WilsonLoop

end CoreLean
