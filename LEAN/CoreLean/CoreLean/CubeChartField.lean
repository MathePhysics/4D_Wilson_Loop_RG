module

public import CoreLean.CubeData
public import CoreLean.CubeFieldNorm

@[expose] public section

/-! # `prop:cube-gauge`, CG4c: `‖𝔥‖_{∞,*} ≤ C_mm‖B''‖`

Proof of `prop:cube-gauge`, "The data and the form": "So Theorem `thm:background-field` [...] at the trivial pair,
defines `𝔥 ≔ 𝓗(𝔟_{B''})` [...] By part (ii) of that theorem `‖𝔥‖_{∞,*} ≤ B₆ε` in the units of `𝖲`". A chart `d` of the
configurations of `def:derived-minimiser` at the base `U` and the configuration `V` carries the moved minimiser of
`lem:support-moved-minimiser` with the constant `C_mm` (the clause `move`): for every `B` with `‖B‖_∞ < C_dε₁` and values
in `𝔤^c`, the form `𝒜_B` satisfies `‖𝒜_B‖_{∞,*} + n₃(D^*D𝒜_B) + n₃(Δ𝒜_B) ≤ C_mm‖B‖_∞`, the norm taken at the base `U₀`
of the chart; the last two terms are nonnegative (`landauValueNorm_nonneg`). The form of the chart is `𝒜_{B''}` at the
deviation `B''` of `V` (`chart_field_bound`). At the trivial base the base `U₀` of the chart is trivial
(`chart_base_one`), the norm is read in the units of the minimal sequence `𝖲` (whose domains the reblocking keeps), and
`‖𝔥‖_{∞,*} ≤ C_mm‖B''‖_∞` (`cube_field_bound`).
* `chart_field_bound`, `cube_field_bound`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge WalkLocal StepCubes

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

section Chart

variable {hG : G.LieInput} {Q : SeqDom} {P : DerivedConstants hG Q.L} {hm : P.m₁ ≤ Q.mM}
  {Y : Set (Tor (ellT Q.L Q.mT))}

local notation "T" => retainedBaseReblock Q P.m₁ hm (retained_base_cells hm)
local notation "Yf" => SeqDom.ef T ⁻¹' Y

/-- **The form of a chart is bounded by its deviation.** -/
theorem chart_field_bound {U V : SupportedConfig T Yf N} (d : SupportChart hG Q P hm Y U V)
    (hB : ∀ c, supportDeviation hG Q P hm Y U V c ∈ G.lieC) :
    landauFieldNorm (S := T) (supportedConfigValue T Yf d.U₀) (fun _ => 1) d.field ≤
      P.Cmm * ‖supportDeviation hG Q P hm Y U V‖ := by
  obtain ⟨-, -, hAll⟩ := d.move
  obtain ⟨-, -, -, -, -, hnorm, -⟩ := hAll (supportDeviation hG Q P hm Y U V) d.small hB
  have h1 := landauValueNorm_nonneg (S := T) (-3)
    (Ds2 (aC T) (supportedConfigValue T Yf d.U₀) (D1 (aC T) (supportedConfigValue T Yf d.U₀) d.field))
  have h2 := landauValueNorm_nonneg (S := T) (-3)
    (fun i => Lap (aC T) (supportedConfigValue T Yf d.U₀) (d.field i))
  have hle : landauFieldNorm (S := T) (supportedConfigValue T Yf d.U₀) (fun _ => 1) d.field +
      landauValueNorm (S := T) (fun _ => 1) (-3)
        (Ds2 (aC T) (supportedConfigValue T Yf d.U₀) (D1 (aC T) (supportedConfigValue T Yf d.U₀) d.field)) +
      landauValueNorm (S := T) (fun _ => 1) (-3)
        (fun i => Lap (aC T) (supportedConfigValue T Yf d.U₀) (d.field i)) ≤
      P.Cmm * ‖supportDeviation hG Q P hm Y U V‖ := hnorm
  linarith only [h1, h2, hle]

end Chart

variable (S : SeqDom)

/-- **`‖𝔥‖_{∞,*} ≤ C_mm‖B''‖_∞`** at the trivial base, in the units of the minimal sequence of `□₀`. -/
theorem cube_field_bound {hG : G.LieInput} (Q : PairSetting hG S) {n : ℕ} (hn : n + 1 ≤ S.k)
    (k : Fin 4 → Fin (stepQ S n))
    {V : SupportedConfig (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k) N}
    (d : SupportChart hG (derivedSeq S hG Q.P Q.mc (n + 1) hn Q.mc_le (cube0 S n k)) Q.P Q.m₁_le (cube0 S n k)
      (cubeOne S Q n hn k) V)
    (hU₀ : d.U₀ = cubeOne S Q n hn k)
    (hB : ∀ c, supportDeviation hG (derivedSeq S hG Q.P Q.mc (n + 1) hn Q.mc_le (cube0 S n k)) Q.P Q.m₁_le
      (cube0 S n k) (cubeOne S Q n hn k) V c ∈ G.lieC) :
    landauFieldNorm (S := derivedSeq S hG Q.P Q.mc (n + 1) hn Q.mc_le (cube0 S n k)) (fun _ _ => 1) (fun _ => 1)
        d.field ≤
      Q.P.Cmm * ‖supportDeviation hG (derivedSeq S hG Q.P Q.mc (n + 1) hn Q.mc_le (cube0 S n k)) Q.P Q.m₁_le
        (cube0 S n k) (cubeOne S Q n hn k) V‖ := by
  have h := chart_field_bound d hB
  have e : supportedConfigValue (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k) d.U₀ =
      RelativeAverage.oneC := by
    rw [hU₀]
    exact supportedConfigValue_baseOne _ _
  rw [e] at h
  exact h

end RetainedSmallField
end CoreLean

end
