module

public import CoreLean.P3B20
public import CoreLean.LP5e

@[expose] public section

/-! # `lem:layer-pair`(v), LP5f: values in `𝔤^c` from real points; the field at every `B`

* `lieC_of_real_rows`: a function of the rows, holomorphic at the points of `𝔤^c` of a polydisc and with values in `𝔤`
  at its real points, has values in `𝔤^c` at its points of `𝔤^c` (`lem:real-points`(ii) on the polydisc, through the
  projection `π` onto `𝔤^c`: `F − πF` vanishes at the real points).
* `chart_fieldB_bounds`: the bounds of `chart_field_bounds` for the form `𝒜_B` at every `B` of the polydisc of the
  chart (the bound of `lem:support-moved-minimiser` with `‖B‖_∞` in place of the deviation). -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge MultiscaleAverages Logarithm BlockFormDirichlet BlockPaths WalkLocal

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **Values in `𝔤^c` from real points** (see the module documentation). -/
theorem lieC_of_real_rows (hG : G.LieInput) (hGc : IsClosed G.mats) {S : SeqDom} {r : ℝ} (hr : 0 < r)
    (F : (LBond S → Mat) → Mat) (hF : ∀ B : LBond S → Mat, ‖B‖ < r → (∀ c, B c ∈ G.lieC) → AnalyticAt ℂ F B)
    (hReal : ∀ B : LBond S → Mat, ‖B‖ < r → (∀ c, B c ∈ G.lie) → F B ∈ G.lie) :
    ∀ B : LBond S → Mat, ‖B‖ < r → (∀ c, B c ∈ G.lieC) → F B ∈ G.lieC := by
  have h := retained_background_extend_real_lie_identity (S := S) hG hGc hr
    (fun B => F B - RelativeAverage.piL hG (F B)) (fun _ => 0)
    (fun B hB hl => (hF B hB hl).sub ((RelativeAverage.piL hG).analyticAt _ |>.comp (hF B hB hl)))
    (fun _ _ _ => analyticAt_const)
    (fun B hB hl => by
      change F B - piProj hG (F B) = 0
      rw [RelativeAverage.piProj_self hG (GaugeGroup.lie_subset_lieC (hReal B hB hl)), sub_self])
  intro B hB hl
  have e : F B = RelativeAverage.piL hG (F B) := sub_eq_zero.1 (h B hB hl)
  rw [e]
  exact proj_mem hG _

variable {hG : G.LieInput} {Q : SeqDom} {P : DerivedConstants hG Q.L} {hm : P.m₁ ≤ Q.mM}
  {Y : Set (Tor (ellT Q.L Q.mT))}

local notation "T" => retainedBaseReblock Q P.m₁ hm (retained_base_cells hm)
local notation "Yf" => SeqDom.ef T ⁻¹' Y
local notation "Ωi" => retainedSupportInner Q P.m₁ P.R₁ Y

/-- The form `𝒜_B` of a chart. -/
abbrev SupportChart.formB {U V : SupportedConfig T Yf N} (d : SupportChart hG Q P hm Y U V)
    (B : LBond T → Mat) : Form1 N (SequenceAverages.N0 T) :=
  retainedSupportMovedForm hG Yf Ωi d.hΩ (supportedConfigValue T Yf d.U₀) (supportData hG Q P hm Y U) d.D d.F₀ B

/-- **The bounds of `𝒜_B`** (see the module documentation). -/
theorem chart_fieldB_bounds {U V : SupportedConfig T Yf N} (d : SupportChart hG Q P hm Y U V)
    (B : LBond T → Mat) (hB : ‖B‖ < P.C_d * d.ε₁) (hBl : ∀ c, B c ∈ G.lieC) :
    (∀ i z, d.formB B i z ∈ G.lieC) ∧
    ∀ (z : Site (SequenceAverages.N0 T)) (i ν : Fin 4),
      vectorBlockSpacing T z * ‖d.formB B i z‖ ≤ P.Cmm * ‖B‖ ∧
      vectorBlockSpacing T z ^ 2 *
          ‖Dfw (aC T) (supportedConfigValue T Yf d.U₀) ν (d.formB B i) z‖ ≤ P.Cmm * ‖B‖ ∧
      vectorBlockSpacing T z ^ 3 * ‖Ds2 (aC T) (supportedConfigValue T Yf d.U₀)
          (D1 (aC T) (supportedConfigValue T Yf d.U₀) (d.formB B)) i z‖ ≤ P.Cmm * ‖B‖ := by
  set U₀ := supportedConfigValue T Yf d.U₀ with hU₀
  obtain ⟨-, -, hAll⟩ := d.move
  obtain ⟨-, hlie, -, -, -, hBound, -⟩ := hAll B hB hBl
  refine ⟨hlie, fun z i ν => ?_⟩
  set A := d.formB B with hA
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
      landauValueNorm (S := T) (fun _ => 1) (-3) (fun i => Lap (aC T) U₀ (A i)) ≤ P.Cmm * ‖B‖ := hBound
  refine ⟨by linarith, by linarith, by linarith⟩

end RetainedSmallField
end CoreLean

end
