module

public import CoreLean.CubeRealIdentity
public import CoreLean.LIIk

@[expose] public section

/-! # `prop:cube-gauge`, CG6d: minimality and transport data of `𝐔₀` and `𝐔₀^u` at a real representative

Proof of `prop:cube-gauge`, "The transformation": "Let `A' ∈ 𝒜` have values in `𝔤`. Then `𝐔` is a gauge field, `𝐔₀` is its
minimal configuration for `D(𝐔)` in the axial gauge of the minimiser of `D(U)` (Theorem `thm:background-field`(iii)), and
`𝐔₀^u` is a critical configuration of `𝖲` on `□₀` for the data `D(𝐔)^u = D(𝐔^u)`". At a real deviation `B` the chart's
configuration `U(B) = 𝐔₀` is minimal for the moved data `e^{iB}D(U) = D(𝐔)` (the real clause of the move, `exp_deviation`,
`supportedMinimal_congr`: `cubeDerived_minimal`); for `u` with values in `G`, `𝐔₀^u` is minimal for `D(𝐔)^u`
(`minimal_gauge_any`), which are its own data (`layerData_gauge`, locality: `cubeGauge_minimal`). With orbits of small
constants for the two data, both are regular with these constants (`regular_of_orbit_min`), and so have the transport
data of `lem:axial-representative` (`cube_real_hyps`).
* `cubeDerived_minimal`, `cubeGauge_minimal`, `cube_real_hyps`. -/

open Set
open NormedSpace
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge WalkLocal StepCubes BlockFormDirichlet Transports RetainedAxialRepresentative

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ

variable {S : SeqDom} {hG : G.LieInput}

/-- **`𝐔₀` is minimal for `D(𝐔)` at a real deviation.** -/
theorem cubeDerived_minimal (Q : PairSetting hG S) (n : ℕ) (hn : n + 1 ≤ S.k) (k : Fin 4 → Fin (stepQ S n))
    (q : PairOn (N := N) S (cube0 S n k)) (U : SupportedConfig S (fineSet S (cube0 S n k)) N)
    (hD : Nonempty (DerivedChart S hG Q.P Q.mc (n + 1) hn Q.mc_le Q.m₁_le (cube0 S n k)
      (restrictSupport (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
        (supportedConfigValue S (fineSet S (cube0 S n k)) U))
      (restrictSupport (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k) (pairConfig S q))))
    (hBr : ∀ c, supportDeviation hG (cubeDQ S Q n hn k) Q.P Q.m₁_le (cube0 S n k)
      (restrictSupport (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
        (supportedConfigValue S (fineSet S (cube0 S n k)) U))
      (restrictSupport (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k) (pairConfig S q)) c ∈
        G.lie) :
    SupportedMinimalField (cubeT S Q n hn k) hG (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k) Q.P.aV0
      (layerData (cubeT S Q n hn k) (supportedConfigValue (cubeT S Q n hn k)
        (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
        (restrictSupport (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k) (pairConfig S q))))
      (restrictSupport (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
        (cubeDerived (S := S) Q n hn k q U)) := by
  rw [cubeDerived_eq_moved Q n hn k q U hD]
  set d := (Classical.choice hD).toSupport
  obtain ⟨-, -, hAll⟩ := d.move
  obtain ⟨-, -, -, -, -, -, -, -, hR, -⟩ := hAll _ d.small (fun c => GaugeGroup.lie_subset_lieC (hBr c))
  obtain ⟨-, -, -, hmin⟩ := hR hBr
  refine (supportedMinimal_congr (fun c hc => ?_) _).1 hmin
  refine Units.ext ?_
  have h2 := exp_deviation d.defined c hc
  rw [← h2]
  simp only [retainedBackgroundMovedData, Units.val_mul, expU_val]

/-- **`𝐔₀^u` is minimal for its own data** when `u` has its values in `G`. -/
theorem cubeGauge_minimal (Q : PairSetting hG S) (n : ℕ) (hn : n + 1 ≤ S.k) (k : Fin 4 → Fin (stepQ S n))
    (q : PairOn (N := N) S (cube0 S n k)) (U : SupportedConfig S (fineSet S (cube0 S n k)) N)
    (hComplex : G.carrier ≤ G.complexified)
    (hD : Nonempty (DerivedChart S hG Q.P Q.mc (n + 1) hn Q.mc_le Q.m₁_le (cube0 S n k)
      (restrictSupport (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
        (supportedConfigValue S (fineSet S (cube0 S n k)) U))
      (restrictSupport (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k) (pairConfig S q))))
    (hBl : ∀ c, supportDeviation hG (cubeDQ S Q n hn k) Q.P Q.m₁_le (cube0 S n k)
      (restrictSupport (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
        (supportedConfigValue S (fineSet S (cube0 S n k)) U))
      (restrictSupport (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k) (pairConfig S q)) c ∈
        G.lie)
    (hcol : SupportCollar (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k))
    (hRM : 2 * (cubeT S Q n hn k).L ≤ (cubeT S Q n hn k).R * (cubeT S Q n hn k).L ^ (cubeT S Q n hn k).mM)
    (hu : ∀ x, cubeU S n k q x ∈ G.carrier) :
    SupportedMinimalField (cubeT S Q n hn k) hG (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k) Q.P.aV0
      (layerData (cubeT S Q n hn k) (supportedConfigValue (cubeT S Q n hn k)
        (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
        (restrictSupport (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
          ((cubeDerived (S := S) Q n hn k q U).gauge (cubeU S n k q)))))
      (restrictSupport (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
        ((cubeDerived (S := S) Q n hn k q U).gauge (cubeU S n k q))) := by
  have hmin0 := cubeDerived_minimal Q n hn k q U hD hBl
  have hg := minimal_gauge_any hComplex (cubeT S Q n hn k) _ hcol hRM (cubeU S n k q) hu _ _ hmin0
  have e : gaugeSupportedConfig (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k) (cubeU S n k q)
      (restrictSupport (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
        (cubeDerived (S := S) Q n hn k q U)) =
      restrictSupport (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
        ((cubeDerived (S := S) Q n hn k q U).gauge (cubeU S n k q)) :=
    supportGauge_restrict (cubeT S Q n hn k) _ (cubeDerived (S := S) Q n hn k q U) (cubeU S n k q)
  rw [e] at hg
  have hBl' := fun c => GaugeGroup.lie_subset_lieC (hBl c)
  refine (supportedMinimal_congr (fun c hc => ?_) _).1 hg
  have hloc : ∀ F : Config N (SequenceAverages.N0 S),
      layerData (cubeT S Q n hn k) (supportedConfigValue (cubeT S Q n hn k)
        (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
        (restrictSupport (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k) F)) c =
      layerData (cubeT S Q n hn k) F c := fun F =>
    support_layerData_local (cubeT S Q n hn k) hcol hRM _ F
      (fun i x hx => support_config_value_on (cubeT S Q n hn k) _ _ i x hx) c hc
  have hd := cubeDerived_data Q n hn k q U hD hBl' hcol hRM c hc
  have h1 := congrFun (layerData_gauge (cubeT S Q n hn k) (cubeDerived (S := S) Q n hn k q U) (cubeU S n k q)) c
  rw [hloc]
  refine Eq.trans ?_ h1.symm
  unfold gaugeLayerData
  rw [hloc]
  congr 2
  exact hd.symm

/-- **The transport data of `𝐔₀` and of `𝐔₀^u`** (see the module documentation). -/
theorem cube_real_hyps (Q : PairSetting hG S) (n : ℕ) (hn : n + 1 ≤ S.k) (k : Fin 4 → Fin (stepQ S n))
    (q : PairOn (N := N) S (cube0 S n k)) (U : SupportedConfig S (fineSet S (cube0 S n k)) N)
    (hComplex : G.carrier ≤ G.complexified) {cax : ℝ}
    (hAxC : ∀ (X : SupportedConfig (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k) N) (α : ℝ),
      0 ≤ α → (((cubeT S Q n hn k).L : ℕ) : ℝ) ^ 2 * α ≤ cax →
      SupportedRegularField (cubeT S Q n hn k) hG (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k) X α →
      AxialTransportData G (cubeT S Q n hn k) .mean
        (supportedConfigValue (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k) X))
    (hD : Nonempty (DerivedChart S hG Q.P Q.mc (n + 1) hn Q.mc_le Q.m₁_le (cube0 S n k)
      (restrictSupport (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
        (supportedConfigValue S (fineSet S (cube0 S n k)) U))
      (restrictSupport (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k) (pairConfig S q))))
    (hBl : ∀ c, supportDeviation hG (cubeDQ S Q n hn k) Q.P Q.m₁_le (cube0 S n k)
      (restrictSupport (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
        (supportedConfigValue S (fineSet S (cube0 S n k)) U))
      (restrictSupport (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k) (pairConfig S q)) c ∈
        G.lie)
    (hcol : SupportCollar (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k))
    (hRM : 2 * (cubeT S Q n hn k).L ≤ (cubeT S Q n hn k).R * (cubeT S Q n hn k).L ^ (cubeT S Q n hn k).mM)
    (hu : ∀ x, cubeU S n k q x ∈ G.carrier)
    {α₁ α₂ : ℝ} (hα₁ : 0 ≤ α₁) (hα₁c : (((cubeT S Q n hn k).L : ℕ) : ℝ) ^ 2 * α₁ ≤ cax)
    (hα₂ : 0 ≤ α₂) (hα₂c : (((cubeT S Q n hn k).L : ℕ) : ℝ) ^ 2 * α₂ ≤ cax)
    (hOrbU : RetainedSupportedMinimalOrbitAt hG (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
      (layerData (cubeT S Q n hn k) (supportedConfigValue (cubeT S Q n hn k)
        (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
        (restrictSupport (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k) (pairConfig S q))))
      Q.P.aV0 α₁)
    (hOrbV : RetainedSupportedMinimalOrbitAt hG (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
      (layerData (cubeT S Q n hn k) (supportedConfigValue (cubeT S Q n hn k)
        (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
        (restrictSupport (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
          ((cubeDerived (S := S) Q n hn k q U).gauge (cubeU S n k q))))) Q.P.aV0 α₂) :
    AxialTransportData G (cubeT S Q n hn k) .mean
        (supportedConfigValue (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
          (restrictSupport (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
            (cubeDerived (S := S) Q n hn k q U))) ∧
      AxialTransportData G (cubeT S Q n hn k) .mean
        (supportedConfigValue (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
          (restrictSupport (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
            ((cubeDerived (S := S) Q n hn k q U).gauge (cubeU S n k q)))) := by
  have hmin0 := cubeDerived_minimal Q n hn k q U hD hBl
  have hminV := cubeGauge_minimal Q n hn k q U hComplex hD hBl hcol hRM hu
  exact ⟨hAxC _ α₁ hα₁ hα₁c (regular_of_orbit_min hComplex hOrbU _ hmin0),
    hAxC _ α₂ hα₂ hα₂c (regular_of_orbit_min hComplex hOrbV _ hminV)⟩

end RetainedSmallField
end CoreLean

end
