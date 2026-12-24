module

public import CoreLean.LP5f
public import CoreLean.P3B23

@[expose] public section

/-! # `lem:layer-pair`(v), LP5g: the bound of `u_B` at every `B` of the polydisc

`chart_wB_bound` with the form `𝒜_B` (`chart_fieldB_bounds`) in place of the field of the chart's configuration:
`‖u_B(x) − id‖ ≤ C·L·C_mm‖B‖_∞` (`retained_two_moves_principal_gauge_bound` with the moves `0` and `𝒜_B`).
* `chart_uB_bound`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge MultiscaleAverages Logarithm BlockFormDirichlet BlockPaths WalkLocal

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The bound of `u_B`** (see the module documentation). -/
theorem chart_uB_bound (G : GaugeGroup N) (hGc : IsClosed G.mats) (h : ℕ) (hh : 1 ≤ h) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ {hG : G.LieInput} {Q : SeqDom} {P : DerivedConstants hG Q.L}
      {hm : P.m₁ ≤ Q.mM} {Y : Set (Tor (ellT Q.L Q.mT))}
      {U V : SupportedConfig (retainedBaseReblock Q P.m₁ hm (retained_base_cells hm))
        (SeqDom.ef (retainedBaseReblock Q P.m₁ hm (retained_base_cells hm)) ⁻¹' Y) N}
      (d : SupportChart hG Q P hm Y U V),
      let T := retainedBaseReblock Q P.m₁ hm (retained_base_cells hm)
      let Yf := SeqDom.ef T ⁻¹' Y
      hS T = h → SupportCollar T Yf → 2 * T.L ≤ T.R * T.L ^ T.mM →
      ∀ {α : ℝ}, 0 ≤ α → (T.L : ℝ) ^ 2 * α ≤ 2 * r → SupportedRegularField T hG Yf d.U₀ α →
      ∀ B : LBond T → Mat, ‖B‖ < P.C_d * d.ε₁ → (∀ c, B c ∈ G.lieC) →
      (T.L : ℝ) * (P.Cmm * ‖B‖) ≤ r / 2 →
      ∀ x, ‖(principalAdmissibleTransformation T .mean (supportedConfigValue T Yf d.U₀)
          (AverageHolo.moveC (supportedConfigValue T Yf d.U₀) (aC T • d.formB B)) x : Mat) - 1‖ ≤
        C * ((T.L : ℝ) * (P.Cmm * ‖B‖)) := by
  obtain ⟨r, C, hr, hC, hTwo⟩ := retained_two_moves_principal_gauge_bound G hGc h hh
  refine ⟨r, C, hr, hC, ?_⟩
  intro hG Q P hm Y U V d T Yf hTh hcol hRM α hα hαr hreg B hB hBl hsmall x
  set ρ := P.Cmm * ‖B‖ with hρdef
  let U₀ := supportedConfigValue T Yf d.U₀
  have hU0 : LatticeKappa.IsGField G U₀ := by
    intro ρ' z
    change supportedConfigValue T Yf d.U₀ ρ' z ∈ G.carrier
    unfold supportedConfigValue
    split_ifs
    · exact hreg.1 _
    · exact G.carrier.one_mem
  have hRM' : 2 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) := by exact_mod_cast hRM
  have hPla : ∀ p : BPt T, 1 ≤ p.val.1 → DeterminingBlockPlaquetteChart T p U₀ α :=
    fun p hp => WalkFamilies.blockCharts_of_supported hG hcol hRM' hα hreg p hp
  obtain ⟨-, hFB⟩ := chart_fieldB_bounds d B hB hBl
  have hL : (0 : ℝ) ≤ T.L := by positivity
  let p := determiningBlockOfFine T x
  have hxp : T.ef x ∈ T.Δy p.val := mem_determiningBlockOfFine T x
  have hK : ∀ i z, T.ef z ∈ T.Δy p.val → T.ef (z + unit _ i) ∈ T.Δy p.val →
      let a := sp T.L T.k p.val.1
      a * ‖(0 : Form1 N (SequenceAverages.N0 T)) i z‖ ≤ r / 2 ∧ a * ‖d.formB B i z‖ ≤ r / 2 ∧
        a * ‖(d.formB B - 0) i z‖ ≤ (T.L : ℝ) * ρ := by
    intro i z hz _ a
    have hb : a * ‖d.formB B i z‖ ≤ (T.L : ℝ) * ρ := by
      have h1 := vectorBlockSpacing_ge_of_block T hRM p z hz
      have h2 := (hFB z i i).1
      calc a * ‖d.formB B i z‖ ≤ (T.L * vectorBlockSpacing T z) * ‖d.formB B i z‖ :=
            mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
        _ = T.L * (vectorBlockSpacing T z * ‖d.formB B i z‖) := by ring
        _ ≤ T.L * ρ := mul_le_mul_of_nonneg_left h2 hL
    refine ⟨?_, hb.trans hsmall, ?_⟩
    · simp only [Pi.zero_apply, norm_zero, mul_zero]; positivity
    · simpa only [sub_zero] using hb
  have hρ0 : 0 ≤ (T.L : ℝ) * ρ := by
    have hCmm : 0 ≤ P.Cmm := P.B₆_nonneg.trans P.B₆_le
    positivity
  obtain ⟨hw, -⟩ := hTwo T hTh U₀ α hα hαr hU0 hPla p 0 (d.formB B) ((T.L : ℝ) * ρ) hρ0 hK x hxp
  have hw1 : principalAdmissibleTransformation T .mean U₀ (AverageHolo.moveC U₀ (aC T • (0 : Form1 N _))) =
      fun _ => 1 := by
    rw [smul_zero, AverageHolo.moveC_zero, principalAdmissibleTransformation_self]
  have hwB : principalAdmissibleTransformation T .mean U₀ (AverageHolo.moveC U₀ (aC T • d.formB B)) x =
      retainedTwoMovesGauge (S := T)
        (principalAdmissibleTransformation T .mean U₀ (AverageHolo.moveC U₀ (aC T • (0 : Form1 N _))))
        (principalAdmissibleTransformation T .mean U₀ (AverageHolo.moveC U₀ (aC T • d.formB B))) x := by
    rw [hw1]
    simp only [retainedTwoMovesGauge, inv_one, mul_one]
  rw [hwB]
  exact hw

end RetainedSmallField
end CoreLean

end
