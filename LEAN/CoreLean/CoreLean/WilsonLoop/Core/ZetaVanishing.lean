module

public import CoreLean.WilsonLoop.Core.StepRegularSet
public import CoreLean.WilsonLoop.Core.StepZetaFactors

@[expose] public section

/-!
# The factors of `ζ(Ω^c_{n+1})` vanish where a plaquette test near `Ω_{n+1}` fails

Where `χ_{n+1}(Ω_{n+1})` does not vanish and the factor of a cube `□` of `𝗌_{n+1}` in `Ω^{∼2}_{n+1}` in the plaquette tests does, the local factor of
`ζ(Ω^c_{n+1})` of the component which contains `□` vanishes: in each of its pairs `(𝖯, 𝖰)` the cube `□` lies in `D₁ ∖ 𝖯` (Core, the proof of
`thm:step-identity`, "The grouping by the new region", for the factors of the components in `thm:step-density`).

* `Label.zetaPart_eq_zero`: the term of a pair of a component vanishes.
* `CoreTerm.LocalWeights.prod_zeta_eq_zero`: the product of the local factors vanishes.
-/

open Finset MeasureTheory

open scoped ENNReal NNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid GaugeGroup GaugeGroup.LieSpace

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {hk : n < C.k} {Ω X : Finset (C.r (n + 1) hk).Idx}

/-- **The term of a pair of a component vanishes** if the factor of a cube of the component in `Ω^{∼2}_{n+1} ∖ Ω_{n+1}` vanishes. -/
theorem zetaPart_eq_zero (hΩ : Ω ∈ ℓ.newRegions hk) {d : (C.s (n + 1) hk).Idx} (hd2 : sCube hk d ∈ enlargeIter 2 Ω) (hdΩ : sCube hk d ∉ Ω) (hdX : sCube hk d ∈ X)
    {κs : ℝ} {s s' : ℝ≥0∞} {f f' : (C.s (n + 1) hk).Idx → ℝ≥0∞} {θ : (C.cells (n + 1) hk).Idx → ℝ} (hf : softChi κs (f d / s) = 0)
    {p : Finset (C.s (n + 1) hk).Idx × Finset (C.s (n + 1) hk).Idx} (hp : p ∈ ℓ.zetaPairs hk Ω X) : ℓ.zetaPart hk Ω κs s s' f f' θ X p.1 p.2 = 0 := by
  classical
  obtain ⟨-, -, h4, -, hreg⟩ := mem_zetaPairs.1 hp
  obtain ⟨P₀, -, Q₀, -, hPQ⟩ := mem_newRegions.1 hΩ
  obtain ⟨e, he, hed⟩ := mem_enlargeIter.1 hd2
  have hD₁ : sCube hk d ∈ ℓ.D₁ hk := mem_compl.2 fun h => by
    obtain ⟨z, hz, hzd⟩ := mem_enlargeIter.1 h
    rw [← hPQ] at he
    exact ℓ.not_near_eight hk he hz ((hed.trans hzd.symm).mono (by norm_num))
  have hdP : d ∉ p.1 := fun h => by
    have hm : sCube hk d ∈ meet _ (C.r (n + 1) hk) p.1 := mem_refine.1 (subset_refine_meet p.1 h)
    have he4 : e ∈ enlargeIter 4 (meet _ (C.r (n + 1) hk) p.1) := mem_enlargeIter.2 ⟨_, hm, hed.symm.mono (by norm_num)⟩
    exact notMem_newΩ_iff.2 (.inr (.inl he4)) ((hreg e (h4 he4)).2 he)
  unfold zetaPart
  refine mul_eq_zero_of_left (mul_eq_zero_of_left ?_ _) _
  rw [softTerm]
  refine mul_eq_zero_of_left (Finset.prod_eq_zero (i := d) ?_ hf) _
  simp only [mem_sdiff, mem_filter, mem_refine]
  exact ⟨⟨⟨hD₁, hdΩ⟩, hdX⟩, fun h => hdP h.1.1⟩

end Label

variable {N : ℕ} [NeZero N] {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier]

namespace CoreTerm

open DensityTerm.ComponentForm HistoryTests

variable {n : ℕ} {t : CoreTerm C G n} {c : DensityConstants C G} {f : t.ComponentForm} {r : ℝ} {L : ℕ} {O : OldTestsConstants}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ} {hk : n < C.k}
  {T : c.historyTests.StepIdentitySetting O K hr hG eMc t.label hk} {Ω : t.label.newRegions hk} {R : Finset (C.s (n + 1) hk).Idx}
  {Λ : Finset (C.r (n + 1) hk).Idx}

/-- **The product of the local factors of `ζ(Ω^c_{n+1})` vanishes where the plaquette tests of `Ω^{∼2}_{n+1}` fail and `χ_{n+1}(Ω_{n+1})` does not
vanish.** -/
theorem LocalWeights.prod_zeta_eq_zero (hM : (C.L + 9) * C.M₂ ≤ C.M) (hΛ : (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).newΛ = Λ)
    {V : GField G (C.cellNum (n + 1))} {φ : f.Fields} {v : t.label.stepOutBonds Ω → G.carrier}
    {A : (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).outerBonds Λ → LieSpace c.historyTests.cubeTest.hG}
    (hχ : c.historyTests.regionTest (n + 1) hk ((C.r (n + 1) hk).unionSites Ω) V ≠ 0) {Vn : GField G (C.cellNum n)}
    (hV : stepAverage C.toScales c.historyTests.cubeTest.hr n hk Vn = V)
    (hP : c.historyTests.plaquetteTestProduct n hk (t.label.stepTestRegion Ω) Vn = 0) :
    ∏ X, (zeta (T := T) (f := f) hM hΛ).val X V φ v A = 0 := by
  rw [plaquetteTestProduct, hV, Label.stepTestRegion, CubeTestParams.testProduct_eq_softProduct, softProduct, inner_unionSites_of_dvd (C.s_side_dvd_r hk),
    Finset.prod_eq_zero_iff] at hP
  obtain ⟨d, hd, hd0⟩ := hP
  have hd2 : Label.sCube hk d ∈ enlargeIter 2 (Ω : Finset _) := mem_refine.1 hd
  have hdΩ : Label.sCube hk d ∉ (Ω : Finset _) := fun h => by
    rw [HistoryTests.regionTest_of_ne_zero _ n.succ_ne_zero, CubeTestParams.testProduct_eq_softProduct, softProduct,
      inner_unionSites_of_dvd (C.s_side_dvd_r hk)] at hχ
    exact hχ (Finset.prod_eq_zero (mem_refine.2 h) hd0)
  -- the component of the cube
  have hz : (C.r (n + 1) hk).centre (Label.sCube hk d) ∈ (stepLabel T Ω R Λ).Z (n + 1) :=
    Label.mem_step_Z_of_notMem_region (.ofCascade Ω R Λ) T.hLR fun h => hdΩ (by
      have h1 := mem_unionSites.1 h
      rwa [cubeOf_centre] at h1)
  have hX := Label.compAt_mem_largeComponents hz
  have hdX : Label.sCube hk d ∈ Label.compCubes (.ofCascade Ω R Λ) T.hLR ((stepLabel T Ω R Λ).compAt ((C.r (n + 1) hk).centre (Label.sCube hk d))) := by
    have h1 := (Label.cubeOf_mem_compCubes_iff hX hz).2 rfl
    rwa [cubeOf_centre] at h1
  refine Finset.prod_eq_zero (mem_univ ⟨_, hX⟩) ?_
  have h0 : zetaVal T R Λ ((stepLabel T Ω R Λ).compAt ((C.r (n + 1) hk).centre (Label.sCube hk d))) V φ v A = 0 :=
    sum_eq_zero fun p hp => Label.zetaPart_eq_zero Ω.2 hd2 hdΩ hdX hd0 hp
  exact (congrArg Real.toNNReal h0).trans Real.toNNReal_zero

end CoreTerm

end WilsonLoop

end CoreLean

end
