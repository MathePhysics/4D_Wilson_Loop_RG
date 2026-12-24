module

public import CoreLean.CubeDerivedAxial
public import CoreLean.LP5l
public import CoreLean.LIIh
public import CoreLean.LIIi
public import CoreLean.LP3e

@[expose] public section

/-! # `prop:cube-gauge`, CG6c-2: the data of `𝐔₀^u`

Proof of `prop:cube-gauge`, "The transformation": "`𝐔₀^u` is a critical configuration of `𝖲` on `□₀` for the data
`D(𝐔)^u = D(𝐔^u) = e^{iB''}`". The data of a configuration on the layer bonds of the support are read from its bonds on
the support (`support_layerData_local`), and transform under a gauge transformation `u` by the values of `u` at the ends
of the layer bonds (`layerData_gauge`). The derived minimiser `𝐔₀ = U(B)` has the moved data `e^{iB}D(U)`, which are the
data `D(𝐔)` of the representative (the move clause and `exp_deviation`); so `D(𝐔₀^u) = D(𝐔)^u = D(𝐔^u)`, and on the
bonds of `□₀` the configuration `𝐔^u` is `e^{ia₀X}` (`supportMove_cubeXT`): the data of `𝐔₀^u` and of `e^{ia₀X}` agree on
the layer bonds of `□₀` (`cube_data_eq`), and so do their deviations from the trivial data (`supportDeviation_congr`).
* `supportDeviation_congr`, `supportDeviationDefined_congr`, `cubeDerived_data`, `supportMove_X`, `cube_data_eq`. -/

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

section Congr

variable {hG : G.LieInput} {Q : SeqDom} {P : DerivedConstants hG Q.L} {hm : P.m₁ ≤ Q.mM}
  {Y : Set (Tor (ellT Q.L Q.mT))}

local notation "T" => retainedBaseReblock Q P.m₁ hm (retained_base_cells hm)
local notation "Yf" => SeqDom.ef T ⁻¹' Y

/-- The deviation depends only on the data of the configuration on the layer bonds of the support. -/
theorem supportDeviation_congr {U V V' : SupportedConfig T Yf N}
    (h : ∀ c ∈ retainedLayerBonds T ((T).ef '' Yf),
      layerData T (supportedConfigValue T Yf V) c = layerData T (supportedConfigValue T Yf V') c) :
    supportDeviation hG Q P hm Y U V = supportDeviation hG Q P hm Y U V' := by
  classical
  funext c
  unfold supportDeviation supportDeviationMatrix
  split_ifs with hc
  · rw [h c hc]
  · rfl

theorem supportDeviationDefined_congr {U V V' : SupportedConfig T Yf N}
    (h : ∀ c ∈ retainedLayerBonds T ((T).ef '' Yf),
      layerData T (supportedConfigValue T Yf V) c = layerData T (supportedConfigValue T Yf V') c) :
    SupportDeviationDefined hG Q P hm Y U V ↔ SupportDeviationDefined hG Q P hm Y U V' := by
  unfold SupportDeviationDefined supportDeviationMatrix
  constructor
  · intro hd c hc; rw [← h c hc]; exact hd c hc
  · intro hd c hc; rw [h c hc]; exact hd c hc

end Congr

variable {S : SeqDom} {hG : G.LieInput}

/-- **The data of the derived minimiser are those of the representative** on the layer bonds of `□₀`. -/
theorem cubeDerived_data (Q : PairSetting hG S) (n : ℕ) (hn : n + 1 ≤ S.k) (k : Fin 4 → Fin (stepQ S n))
    (q : PairOn (N := N) S (cube0 S n k)) (U : SupportedConfig S (fineSet S (cube0 S n k)) N)
    (hD : Nonempty (DerivedChart S hG Q.P Q.mc (n + 1) hn Q.mc_le Q.m₁_le (cube0 S n k)
      (restrictSupport (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
        (supportedConfigValue S (fineSet S (cube0 S n k)) U))
      (restrictSupport (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k) (pairConfig S q))))
    (hBl : ∀ c, supportDeviation hG (cubeDQ S Q n hn k) Q.P Q.m₁_le (cube0 S n k)
      (restrictSupport (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
        (supportedConfigValue S (fineSet S (cube0 S n k)) U))
      (restrictSupport (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k) (pairConfig S q)) c ∈
        G.lieC)
    (hcol : SupportCollar (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k))
    (hRM : 2 * (cubeT S Q n hn k).L ≤ (cubeT S Q n hn k).R * (cubeT S Q n hn k).L ^ (cubeT S Q n hn k).mM)
    (c : LBond (cubeT S Q n hn k))
    (hc : c ∈ retainedLayerBonds (cubeT S Q n hn k) ((cubeT S Q n hn k).ef '' (SeqDom.ef (cubeT S Q n hn k) ⁻¹'
      cube0 S n k))) :
    layerData (cubeT S Q n hn k) (cubeDerived (S := S) Q n hn k q U) c =
      layerData (cubeT S Q n hn k) (pairConfig S q) c := by
  rw [cubeDerived_eq_moved Q n hn k q U hD]
  set d := (Classical.choice hD).toSupport
  obtain ⟨-, -, hAll⟩ := d.move
  obtain ⟨-, -, -, -, -, -, -, hdat, -⟩ := hAll _ d.small hBl
  refine Units.ext ?_
  have h1 := hdat c hc
  have h2 := exp_deviation d.defined c hc
  have h3 := support_layerData_local (cubeT S Q n hn k) hcol hRM
    (supportedConfigValue (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
      (restrictSupport (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k) (pairConfig S q)))
    (pairConfig S q) (fun i x hx => support_config_value_on (cubeT S Q n hn k) _ _ i x hx) c hc
  rw [← h3, ← h2]
  change ((d.moved _ |> layerData (cubeT S Q n hn k)) c : Mat) = _
  rw [show layerData (cubeT S Q n hn k) (d.moved _) c = _ from h1]
  simp only [retainedBackgroundMovedData, Units.val_mul, expU_val]

/-- **`e^{ia₀X(q)} = 𝐔^u`** on the bonds of `□₀`, where `‖𝐔^u − id‖ < 1`. -/
theorem supportMove_X (Q : PairSetting hG S) (n : ℕ) (hn : n + 1 ≤ S.k) (k : Fin 4 → Fin (stepQ S n))
    (q : PairOn (N := N) S (cube0 S n k))
    (hW : ∀ b : supportBondSet (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k),
      ‖(((pairConfig S q).gauge (cubeU S n k q) b.val.1 b.val.2 : GLN) : Mat) - 1‖ < 1) :
    supportMove (cubeOne S Q n hn k) (CubeChart.X Q n hn k q) =
      restrictSupport (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
        ((pairConfig S q).gauge (cubeU S n k q)) := by
  have ha := a0_pos S
  have hIa : Complex.I * aC S ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.2 ha.ne')
  funext b
  refine Units.ext ?_
  change NormedSpace.exp ((Complex.I * aC S) • ((Complex.I * aC S)⁻¹ •
      LogM (((pairConfig S q).gauge (cubeU S n k q) b.val.1 b.val.2 : GLN) : Mat))) * ((1 : GLN) : Mat) =
    (((pairConfig S q).gauge (cubeU S n k q) b.val.1 b.val.2 : GLN) : Mat)
  rw [Units.val_one, mul_one, smul_smul, mul_inv_cancel₀ hIa, one_smul]
  exact exp_LogM (hW b)

/-- **The data of `𝐔₀^u` and of `e^{ia₀X}` agree on the layer bonds of `□₀`.** -/
theorem cube_data_eq (Q : PairSetting hG S) (n : ℕ) (hn : n + 1 ≤ S.k) (k : Fin 4 → Fin (stepQ S n))
    (q : PairOn (N := N) S (cube0 S n k)) (U : SupportedConfig S (fineSet S (cube0 S n k)) N)
    (hD : Nonempty (DerivedChart S hG Q.P Q.mc (n + 1) hn Q.mc_le Q.m₁_le (cube0 S n k)
      (restrictSupport (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
        (supportedConfigValue S (fineSet S (cube0 S n k)) U))
      (restrictSupport (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k) (pairConfig S q))))
    (hBl : ∀ c, supportDeviation hG (cubeDQ S Q n hn k) Q.P Q.m₁_le (cube0 S n k)
      (restrictSupport (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
        (supportedConfigValue S (fineSet S (cube0 S n k)) U))
      (restrictSupport (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k) (pairConfig S q)) c ∈
        G.lieC)
    (hcol : SupportCollar (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k))
    (hRM : 2 * (cubeT S Q n hn k).L ≤ (cubeT S Q n hn k).R * (cubeT S Q n hn k).L ^ (cubeT S Q n hn k).mM)
    (hW : ∀ b : supportBondSet (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k),
      ‖(((pairConfig S q).gauge (cubeU S n k q) b.val.1 b.val.2 : GLN) : Mat) - 1‖ < 1)
    (c : LBond (cubeT S Q n hn k))
    (hc : c ∈ retainedLayerBonds (cubeT S Q n hn k) ((cubeT S Q n hn k).ef '' (SeqDom.ef (cubeT S Q n hn k) ⁻¹'
      cube0 S n k))) :
    layerData (cubeT S Q n hn k) (supportedConfigValue (cubeT S Q n hn k)
        (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
        (restrictSupport (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
          ((cubeDerived (S := S) Q n hn k q U).gauge (cubeU S n k q)))) c =
      layerData (cubeT S Q n hn k) (supportedConfigValue (cubeT S Q n hn k)
        (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
        (supportMove (cubeOne S Q n hn k) (CubeChart.X Q n hn k q))) c := by
  rw [supportMove_X Q n hn k q hW]
  have hloc : ∀ F : Config N (SequenceAverages.N0 S),
      layerData (cubeT S Q n hn k) (supportedConfigValue (cubeT S Q n hn k)
        (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
        (restrictSupport (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k) F)) c =
      layerData (cubeT S Q n hn k) F c := fun F =>
    support_layerData_local (cubeT S Q n hn k) hcol hRM _ F
      (fun i x hx => support_config_value_on (cubeT S Q n hn k) _ _ i x hx) c hc
  rw [hloc, hloc]
  have h1 := congrFun (layerData_gauge (cubeT S Q n hn k) (cubeDerived (S := S) Q n hn k q U) (cubeU S n k q)) c
  have h2 := congrFun (layerData_gauge (cubeT S Q n hn k) (pairConfig S q) (cubeU S n k q)) c
  have hd := cubeDerived_data Q n hn k q U hD hBl hcol hRM c hc
  have key : gaugeLayerData (cubeT S Q n hn k) (layerData (cubeT S Q n hn k) (cubeDerived (S := S) Q n hn k q U))
      (cubeU S n k q) c =
      gaugeLayerData (cubeT S Q n hn k) (layerData (cubeT S Q n hn k) (pairConfig S q)) (cubeU S n k q) c := by
    unfold gaugeLayerData
    congr 2
  exact h1.trans (key.trans h2.symm)

end RetainedSmallField
end CoreLean

end
