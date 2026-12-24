module

public import CoreLean.P3B23
public import CoreLean.P3B26c
public import CoreLean.P3B27c
public import CoreLean.P3B28a

@[expose] public section

/-! # `lem:layer-pair`(i), P3B28b: `w_B` and `T = w_B⁻¹W` are holomorphic in `A'`

`w_B(A'')(x)` is the principal gauge at `U₀` of the move `𝓗(B(A''))`, holomorphic in the move at `𝓗(B(A'))` by
`principal_gauge_analytic`, the move satisfying `a_p‖𝓗‖ ≤ L C_mm‖B‖ ≤ r/2` on the determining block of `x` (as in
`chart_wB_bound`); `A'' ↦ 𝓗(B(A''))` is holomorphic at `A'` (the chart's `move`, P3B26c). With `W(y, x)` holomorphic
(P3B27c) and the inverse holomorphic on the units (`analyticAt_inverse`), so is `T(x) = w_B(x)⁻¹W(y, x)`. For a real
move, `w_B(x) ∈ G`.
* `chart_field_analyticAt`, `chart_wB_analyticAt`, `chart_transport_analyticAt`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge MultiscaleAverages Logarithm BlockFormDirichlet BlockPaths WalkLocal
  LatticeKappa WalkFamilies

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

open Classical in
/-- `𝓗(B(A''))` is holomorphic in `A''` at `A'`. -/
theorem chart_field_analyticAt {hG : G.LieInput} {Q : SeqDom} {P : DerivedConstants hG Q.L}
    {hm : P.m₁ ≤ Q.mM} {Y : Set (Tor (ellT Q.L Q.mT))}
    {U V : SupportedConfig (retainedBaseReblock Q P.m₁ hm (retained_base_cells hm))
      (SeqDom.ef (retainedBaseReblock Q P.m₁ hm (retained_base_cells hm)) ⁻¹' Y) N}
    (d : SupportChart hG Q P hm Y U V)
    (A' : supportBondSet (retainedBaseReblock Q P.m₁ hm (retained_base_cells hm))
      (SeqDom.ef (retainedBaseReblock Q P.m₁ hm (retained_base_cells hm)) ⁻¹' Y) → Mat)
    (hV : V = supportMove U A')
    (hBlie : ∀ c, supportDeviation hG Q P hm Y U V c ∈ G.lieC)
    (hB : AnalyticAt ℂ (fun A'' => supportDeviation hG Q P hm Y U (supportMove U A'')) A') :
    AnalyticAt ℂ (fun A'' => d.fieldAt (supportMove U A'')) A' := by
  obtain ⟨-, -, hAll⟩ := d.move
  obtain ⟨hAan, -⟩ := hAll (supportDeviation hG Q P hm Y U V) d.small hBlie
  have hB' : supportDeviation hG Q P hm Y U (supportMove U A') = supportDeviation hG Q P hm Y U V := by rw [hV]
  rw [← hB'] at hAan
  unfold SupportChart.fieldAt
  exact AnalyticAt.comp_of_eq (f := fun A'' => supportDeviation hG Q P hm Y U (supportMove U A'')) hAan hB rfl

open Classical in
/-- **`w_B` and `T = w_B⁻¹W` are holomorphic in `A'`; `w_B ∈ G` for a real move** (see the module documentation). -/
theorem chart_transport_analyticAt (G : GaugeGroup N) (hGc : IsClosed G.mats) (h : ℕ) (hh : 1 ≤ h) :
    ∃ r : ℝ, 0 < r ∧ ∀ {hG : G.LieInput} {Q : SeqDom} {P : DerivedConstants hG Q.L}
      {hm : P.m₁ ≤ Q.mM} {Y : Set (Tor (ellT Q.L Q.mT))}
      {U V : SupportedConfig (retainedBaseReblock Q P.m₁ hm (retained_base_cells hm))
        (SeqDom.ef (retainedBaseReblock Q P.m₁ hm (retained_base_cells hm)) ⁻¹' Y) N}
      (d : SupportChart hG Q P hm Y U V),
      let T := retainedBaseReblock Q P.m₁ hm (retained_base_cells hm)
      let Yf := SeqDom.ef T ⁻¹' Y
      hS T = h → SupportCollar T Yf → 2 * T.L ≤ T.R * T.L ^ T.mM →
      ∀ {α : ℝ}, 0 ≤ α → (T.L : ℝ) ^ 2 * α ≤ 2 * r → SupportedRegularField T hG Yf d.U₀ α →
      (∀ c, supportDeviation hG Q P hm Y U V c ∈ G.lieC) →
      (T.L : ℝ) * (P.Cmm * ‖supportDeviation hG Q P hm Y U V‖) ≤ r / 2 →
      ∀ (A' : supportBondSet T Yf → Mat), V = supportMove U A' →
      AnalyticAt ℂ (fun A'' => supportDeviation hG Q P hm Y U (supportMove U A'')) A' →
      (∀ x, AnalyticAt ℂ (fun A'' : supportBondSet T Yf → Mat =>
        ((blockChainTransport T (supportedConfigValue T Yf (supportMove U A'')) x : Matˣ) : Mat)) A') →
      ∀ x, AnalyticAt ℂ (fun A'' => (d.wBAt (supportMove U A'') x : Mat)) A' ∧
        AnalyticAt ℂ (fun A'' => (d.transportAt (supportMove U A'') x : Mat)) A' ∧
        ((∀ μ z, d.field μ z ∈ G.lie) → d.wB x ∈ G.carrier) := by
  obtain ⟨r, hr, hPG⟩ := principal_gauge_analytic G hGc h hh
  refine ⟨r, hr, ?_⟩
  intro hG Q P hm Y U V d T Yf hTh hcol hRM α hα hαr hreg hBlie hsmall A' hV hB hW x
  set ρ := P.Cmm * ‖supportDeviation hG Q P hm Y U V‖ with hρdef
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
    fun p hp => blockCharts_of_supported hG hcol hRM' hα hreg p hp
  obtain ⟨-, hFB⟩ := chart_field_bounds d hBlie
  have hL : (0 : ℝ) ≤ T.L := by positivity
  let p := determiningBlockOfFine T x
  have hxp : T.ef x ∈ T.Δy p.val := mem_determiningBlockOfFine T x
  have hK : ∀ i z, T.ef z ∈ T.Δy p.val → T.ef (z + unit _ i) ∈ T.Δy p.val →
      sp T.L T.k p.val.1 * ‖d.field i z‖ ≤ r / 2 := by
    intro i z hz _
    have h1 := vectorBlockSpacing_ge_of_block T hRM p z hz
    have h2 := (hFB z i i).1
    calc sp T.L T.k p.val.1 * ‖d.field i z‖ ≤ (T.L * vectorBlockSpacing T z) * ‖d.field i z‖ :=
          mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _ = T.L * (vectorBlockSpacing T z * ‖d.field i z‖) := by ring
      _ ≤ T.L * ρ := mul_le_mul_of_nonneg_left h2 hL
      _ ≤ r / 2 := hsmall
  obtain ⟨hAn, hReal⟩ := hPG T hTh U₀ α hα hαr hU0 hPla p d.field hK x hxp
  have hF := chart_field_analyticAt d A' hV hBlie hB
  have hFV : d.fieldAt (supportMove U A') = d.field := by rw [← hV]; rfl
  have hwB : AnalyticAt ℂ (fun A'' => (d.wBAt (supportMove U A'') x : Mat)) A' := by
    unfold SupportChart.wBAt SupportChart.criticalAt
    exact AnalyticAt.comp_of_eq (f := fun A'' => d.fieldAt (supportMove U A''))
      (g := fun K' => (principalAdmissibleTransformation T .mean U₀ (AverageHolo.moveC U₀ (aC T • K')) x : Mat))
      hAn hF hFV
  refine ⟨hwB, ?_, hReal⟩
  have hInv : AnalyticAt ℂ (fun A'' => (((d.wBAt (supportMove U A'') x)⁻¹ : Matˣ) : Mat)) A' := by
    have hI := analyticAt_inverse (𝕜 := ℂ) (d.wBAt (supportMove U A') x)
    have e : (fun A'' => (((d.wBAt (supportMove U A'') x)⁻¹ : Matˣ) : Mat)) =
        fun A'' => Ring.inverse ((d.wBAt (supportMove U A'') x : Matˣ) : Mat) := by
      funext A''; rw [Ring.inverse_unit]
    rw [e]
    exact AnalyticAt.comp_of_eq (g := Ring.inverse) hI hwB rfl
  unfold SupportChart.transportAt
  simp only [Units.val_mul]
  exact hInv.mul (hW x)

end CoreLean.RetainedSmallField

end
