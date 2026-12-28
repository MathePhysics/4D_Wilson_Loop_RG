module

public import CoreLean.LayerPairMainStatement
public import CoreLean.LP5b

@[expose] public section

/-! # `lem:layer-pair`(v), LP5e: the transformation `v` between two charts

Let `d` and `d'` be charts at `U` and `U'` and one configuration `𝐔`, with `(𝐔^Y)^{w_B} = (𝐔'^Y)^{w'}` on the bonds of
the support (`derived_real_part_chart`), and `v = w'⁻¹w_B`. Then, as in the proof of (v):
* `𝐔'^Y = (𝐔^Y)^v` on the bonds of the support and `J(𝐔'^Y) = Ad_v J(𝐔^Y)` at its interior bonds
  (`eq:current-covariance`, `v` having its values in `G^c`), `chart_v_config`, `chart_v_current`;
* `T' = vT`, since `W(y, x)` is formed from `𝐔` alone, and `A^{T'} = Ad_v A^T`, `chart_v_transport`;
* `‖v − id‖ ≤ 3C_dlα₁` from `‖w_B − id‖, ‖w' − id‖ ≤ C_dlα₁ ≤ 1/8`, `chart_v_bound`;
* `v ∈ G` when `w_B` and `w'` are, `chart_v_real`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge MultiscaleAverages Logarithm BlockFormDirichlet BlockPaths WalkLocal

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {hG : G.LieInput} {Q : SeqDom} {P : DerivedConstants hG Q.L} {hm : P.m₁ ≤ Q.mM}
  {Y : Set (Tor (ellT Q.L Q.mT))}

local notation "T" => retainedBaseReblock Q P.m₁ hm (retained_base_cells hm)
local notation "Yf" => SeqDom.ef T ⁻¹' Y

/-- `U(B) = (𝐔^Y)^{w_B}` at the deviation `B` of the chart's configuration. -/
theorem chart_moved_self {U V : SupportedConfig T Yf N} (d : SupportChart hG Q P hm Y U V) :
    d.moved (supportDeviation hG Q P hm Y U V) = d.critical.gauge d.wB := rfl

/-- **`𝐔'^Y = (𝐔^Y)^v` on the bonds of the support.** -/
theorem chart_v_config {U U' V : SupportedConfig T Yf N} (d : SupportChart hG Q P hm Y U V)
    (d' : SupportChart hG Q P hm Y U' V)
    (hEq : restrictSupport T Yf (d'.moved (supportDeviation hG Q P hm Y U' V)) =
      restrictSupport T Yf (d.moved (supportDeviation hG Q P hm Y U V))) (b : supportBondSet T Yf) :
    d'.critical b.val.1 b.val.2 = (d.critical.gauge fun x => (d'.wB x)⁻¹ * d.wB x) b.val.1 b.val.2 := by
  have h := congrFun hEq b
  simp only [restrictSupport, chart_moved_self, Config.gauge] at h
  simp only [Config.gauge]
  have e : d'.critical b.val.1 b.val.2 = (d'.wB b.val.2)⁻¹ *
      (d'.wB b.val.2 * d'.critical b.val.1 b.val.2 * (d'.wB (b.val.2 + unit _ b.val.1))⁻¹) *
        d'.wB (b.val.2 + unit _ b.val.1) := by group
  rw [e, h]
  group

/-- The six plaquettes of an interior bond have their bonds in the support. -/
theorem six_of_interior {T' : SeqDom} {W : Set (Site (SequenceAverages.N0 T'))}
    {U₁ U₂ : Config N (SequenceAverages.N0 T')}
    (h : ∀ μ x, x ∈ bondsOf W μ → U₁ μ x = U₂ μ x) {μ : Fin 4} {x : Site (SequenceAverages.N0 T')}
    (hb : IsInteriorBond T' W μ x) : SupportCont.Six (SupportCont.BondsAgree U₁ U₂) μ x := by
  intro ν hν
  obtain ⟨hP1, hP2⟩ := hb.2 ν hν
  have bonds : ∀ y, PlaqIn W μ ν y → SupportCont.BondsAgree U₁ U₂ ν μ y := by
    intro y hy
    obtain ⟨h0, hμ, hν', hμν⟩ := hy
    have hνμ : y + unit _ ν + unit _ μ ∈ W := by rwa [add_right_comm]
    exact ⟨h ν y ⟨h0, hν'⟩, h μ (y + unit _ ν) ⟨hν', hνμ⟩, h ν (y + unit _ μ) ⟨hμ, hμν⟩, h μ y ⟨h0, hμ⟩⟩
  exact ⟨bonds x hP1, bonds (x - unit _ ν) hP2⟩

/-- **`J(𝐔'^Y) = Ad_v J(𝐔^Y)` at the interior bonds of the support.** -/
theorem chart_v_current {U U' V : SupportedConfig T Yf N} (d : SupportChart hG Q P hm Y U V)
    (d' : SupportChart hG Q P hm Y U' V)
    (hEq : restrictSupport T Yf (d'.moved (supportDeviation hG Q P hm Y U' V)) =
      restrictSupport T Yf (d.moved (supportDeviation hG Q P hm Y U V)))
    (hwc : ∀ x, d.wB x ∈ G.complexified) (hwc' : ∀ x, d'.wB x ∈ G.complexified) (μ : Fin 4)
    (x : Site (SequenceAverages.N0 T)) (hb : IsInteriorBond T Yf μ x) :
    current (aC T) hG d'.critical μ x = Ad ((d'.wB x)⁻¹ * d.wB x) (current (aC T) hG d.critical μ x) := by
  have hv : ∀ z, (d'.wB z)⁻¹ * d.wB z ∈ G.complexified := fun z =>
    G.complexified.mul_mem (G.complexified.inv_mem (hwc' z)) (hwc z)
  have hagree : ∀ ν z, z ∈ bondsOf Yf ν →
      d'.critical ν z = (d.critical.gauge fun y => (d'.wB y)⁻¹ * d.wB y) ν z :=
    fun ν z hz => chart_v_config d d' hEq ⟨(ν, z), hz⟩
  rw [SupportCont.current_local (aC T) hG _ _ μ x (six_of_interior hagree hb), CoreLean.current_gauge (aC T) hG _ hv]
  rfl

/-- **`T' = vT`** and **`A^{T'} = Ad_v A^T`**. -/
theorem chart_v_transport {U U' V : SupportedConfig T Yf N} (d : SupportChart hG Q P hm Y U V)
    (d' : SupportChart hG Q P hm Y U' V) :
    (∀ x, d'.transport x = ((d'.wB x)⁻¹ * d.wB x) * d.transport x) ∧
      ∀ A : Form1 N (SequenceAverages.N0 T), transportForm d'.transport A =
        fun μ x => Ad ((d'.wB x)⁻¹ * d.wB x) (transportForm d.transport A μ x) := by
  have h1 : ∀ x, d'.transport x = ((d'.wB x)⁻¹ * d.wB x) * d.transport x := by
    intro x
    simp only [SupportChart.transport, SupportChart.transportAt, SupportChart.wB]
    group
  refine ⟨h1, fun A => ?_⟩
  funext μ x
  simp only [transportForm, h1 x, Ad_mul]

/-- **`‖v − id‖ ≤ 3C_dlα₁`.** -/
theorem chart_v_bound {w w' : Matˣ} {t : ℝ} (ht : t ≤ 1 / 8) (hw : ‖(w : Mat) - 1‖ ≤ t)
    (hw' : ‖(w' : Mat) - 1‖ ≤ t) : ‖((w'⁻¹ * w : Matˣ) : Mat) - 1‖ ≤ 3 * t := by
  have h0 : 0 ≤ t := (norm_nonneg _).trans hw
  have hinv := RetainedUnit.norm_inv_le_of_near_one (by linarith : t < 1) hw'
  have e : ((w'⁻¹ * w : Matˣ) : Mat) - 1 = ((w'⁻¹ : Matˣ) : Mat) * ((w : Mat) - (w' : Mat)) := by
    rw [mul_sub, Units.val_mul, ← Units.val_mul w'⁻¹ w', inv_mul_cancel, Units.val_one]
  have hd : ‖(w : Mat) - (w' : Mat)‖ ≤ 2 * t := by
    have : (w : Mat) - (w' : Mat) = ((w : Mat) - 1) - ((w' : Mat) - 1) := by abel
    rw [this]
    calc _ ≤ ‖(w : Mat) - 1‖ + ‖(w' : Mat) - 1‖ := norm_sub_le _ _
      _ ≤ 2 * t := by linarith
  have h87 : (1 - t)⁻¹ ≤ 8 / 7 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  rw [e]
  calc ‖((w'⁻¹ : Matˣ) : Mat) * ((w : Mat) - (w' : Mat))‖
      ≤ ‖((w'⁻¹ : Matˣ) : Mat)‖ * ‖(w : Mat) - (w' : Mat)‖ := norm_mul_le _ _
    _ ≤ 8 / 7 * (2 * t) := mul_le_mul (hinv.trans h87) hd (norm_nonneg _) (by norm_num)
    _ ≤ 3 * t := by linarith

/-- `v ∈ G` when `w_B, w' ∈ G`. -/
theorem chart_v_real {w w' : Matˣ} (hw : w ∈ G.carrier) (hw' : w' ∈ G.carrier) : w'⁻¹ * w ∈ G.carrier :=
  G.carrier.mul_mem (G.carrier.inv_mem hw') hw

end RetainedSmallField
end CoreLean

end
