module

public import CoreLean.P3B22a

@[expose] public section

/-! # `lem:layer-pair`(i), P3B22b: the bounds of `𝓗` at every site, in the units of the chart

For every chart `d` at a deviation `B` with values in `𝔤^c`, the chart's `move` gives, at every site `z` of the
reblocked sequence `T` with its unit `ℓ(z)`: `ℓ‖𝓗(z)‖ ≤ C_mm‖B‖`, `ℓ²‖D_ν𝓗_μ(z)‖ ≤ C_mm‖B‖`,
`ℓ³‖(D^*D𝓗)_μ(z)‖ ≤ C_mm‖B‖`, and `𝓗` takes values in `𝔤^c`.
* `chart_field_bounds`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge MultiscaleAverages Logarithm BlockFormDirichlet BlockPaths WalkLocal
  LatticeKappa WalkFamilies

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The bounds of `𝓗` in the units of the chart.** -/
theorem chart_field_bounds {hG : G.LieInput} {Q : SeqDom} {P : DerivedConstants hG Q.L} {hm : P.m₁ ≤ Q.mM}
    {Y : Set (Tor (ellT Q.L Q.mT))}
    {U V : SupportedConfig (retainedBaseReblock Q P.m₁ hm (retained_base_cells hm))
      (SeqDom.ef (retainedBaseReblock Q P.m₁ hm (retained_base_cells hm)) ⁻¹' Y) N}
    (d : SupportChart hG Q P hm Y U V) (hBlie : ∀ c, supportDeviation hG Q P hm Y U V c ∈ G.lieC) :
    let T := retainedBaseReblock Q P.m₁ hm (retained_base_cells hm)
    let U₀ := supportedConfigValue T (SeqDom.ef T ⁻¹' Y) d.U₀
    (∀ i z, d.field i z ∈ G.lieC) ∧
    ∀ (z : Site (SequenceAverages.N0 T)) (i ν : Fin 4),
      vectorBlockSpacing T z * ‖d.field i z‖ ≤ P.Cmm * ‖supportDeviation hG Q P hm Y U V‖ ∧
      vectorBlockSpacing T z ^ 2 * ‖Dfw (aC T) U₀ ν (d.field i) z‖ ≤
        P.Cmm * ‖supportDeviation hG Q P hm Y U V‖ ∧
      vectorBlockSpacing T z ^ 3 * ‖Ds2 (aC T) U₀ (D1 (aC T) U₀ d.field) i z‖ ≤
        P.Cmm * ‖supportDeviation hG Q P hm Y U V‖ := by
  intro T U₀
  obtain ⟨-, -, hAll⟩ := d.move
  obtain ⟨-, hlie, -, -, -, hBound, -⟩ := hAll (supportDeviation hG Q P hm Y U V) d.small hBlie
  refine ⟨hlie, fun z i ν => ?_⟩
  set A := d.field with hA
  have h1 := le_landauValueNorm (S := T) (fun _ => 1) (-1) A i z
  have h2 := le_landauValueNorm (S := T) (fun _ => 1) (-2)
    (fun p : Fin 4 × Fin 4 => Dfw (aC T) U₀ p.1 (A p.2)) (ν, i) z
  have h3 := le_landauValueNorm (S := T) (fun _ => 1) (-3) (Ds2 (aC T) U₀ (D1 (aC T) U₀ A)) i z
  have hw : landauSiteWeight (S := T) (fun _ => 1) z = 1 := rfl
  rw [hw, one_mul, neg_neg, Real.rpow_one] at h1
  rw [hw, one_mul, neg_neg, Real.rpow_two] at h2
  have e3 : vectorBlockSpacing T z ^ (3 : ℝ) = vectorBlockSpacing T z ^ 3 := by
    exact_mod_cast Real.rpow_natCast (vectorBlockSpacing T z) 3
  rw [hw, one_mul, neg_neg, e3] at h3
  simp only at h2
  have hn₁ := landauValueNorm_nonneg (S := T) (-3) (Ds2 (aC T) U₀ (D1 (aC T) U₀ A))
  have hn₂ := landauValueNorm_nonneg (S := T) (-3) (fun i => Lap (aC T) U₀ (A i))
  have hF1 : landauValueNorm (S := T) (fun _ => 1) (-1) A ≤ landauFieldNorm U₀ (fun _ => 1) A := le_max_left _ _
  have hF2 : landauValueNorm (S := T) (fun _ => 1) (-2)
      (fun p : Fin 4 × Fin 4 => Dfw (aC T) U₀ p.1 (A p.2)) ≤ landauFieldNorm U₀ (fun _ => 1) A :=
    le_max_right _ _
  have hL0 : 0 ≤ landauFieldNorm U₀ (fun _ => 1) A := (landauValueNorm_nonneg (S := T) (-1) A).trans hF1
  have hB' : landauFieldNorm U₀ (fun _ => 1) A +
      landauValueNorm (S := T) (fun _ => 1) (-3) (Ds2 (aC T) U₀ (D1 (aC T) U₀ A)) +
      landauValueNorm (S := T) (fun _ => 1) (-3) (fun i => Lap (aC T) U₀ (A i)) ≤
      P.Cmm * ‖supportDeviation hG Q P hm Y U V‖ := hBound
  refine ⟨by linarith, by linarith, by linarith⟩

end CoreLean.RetainedSmallField

end
