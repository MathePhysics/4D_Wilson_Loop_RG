module

public import CoreLean.P3B10
public import Mathlib.Tactic.Monotonicity.Lemmas
public import CoreLean.RetainedBondProjection
public import Mathlib.Topology.Algebra.Star.Unitary

@[expose] public section

/-! # `lem:layer-pair`(ii), LIIq: the transformed move, its plaquettes, and the units of the bonds

* `adK`, `supportGauge_apply`, `supportGauge_supportMove`: `(e^{ia₀A''}U)^k = e^{ia₀Ad_kA''}U^k` on a support.
* `supportGauge_plaq_hs`: the plaquettes of `U^k` inside the support have the Hilbert–Schmidt distances to `id` of
  those of `U`, for `k ∈ G` at the corner.
* `vbs_le_of_layers`: a bound `a_i‖A(b)‖ ≤ α` on the bonds of the layers `Ω_i` of the support gives
  `a(x)‖A(b)‖ ≤ Lα` with the unit `a(x)` of the first end (the scales of the two ends differ by at most one).
* `sp_le_vbs_of_mem`: on the bonds of `Ω_i`, `a_i ≤ a(x)`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge MultiscaleAverages Logarithm BlockFormDirichlet BlockPaths WalkLocal

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ
local notation "Fine[" T "]" => Site (SequenceAverages.N0 T)

/-- `Ad_kA''` on the bonds of a support, conjugated at the first end. -/
def adK (T : SeqDom) {W : Set Fine[T]} (k : Fine[T] → GLN) (A'' : supportBondSet T W → Mat) :
    supportBondSet T W → Mat :=
  fun b => Ad (k b.val.2) (A'' b)

open Classical in
theorem adK_analyticAt (T : SeqDom) {W : Set Fine[T]} (k : Fine[T] → GLN) (A'' : supportBondSet T W → Mat) :
    AnalyticAt ℂ (adK T k) A'' := by
  rw [analyticAt_pi_iff]
  intro b
  have h : AnalyticAt ℂ (fun z : supportBondSet T W → Mat => z b) A'' :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : supportBondSet T W => Mat) b).analyticAt A''
  exact (analyticAt_const.mul h).mul analyticAt_const

theorem supportGauge_apply (T : SeqDom) {W : Set Fine[T]} (X : SupportedConfig T W N) (k : Fine[T] → GLN)
    (b : supportBondSet T W) :
    supportGauge X k b = k b.val.2 * X b * (k (b.val.2 + unit _ b.val.1))⁻¹ := by
  unfold supportGauge restrictSupport
  simp only [Config.gauge]
  rw [supportedConfigValue, dif_pos b.property]

/-- **`(e^{ia₀A''}U)^k = e^{ia₀Ad_kA''}U^k`.** -/
theorem supportGauge_supportMove (T : SeqDom) {W : Set Fine[T]} (U : SupportedConfig T W N)
    (A'' : supportBondSet T W → Mat) (k : Fine[T] → GLN) :
    supportGauge (supportMove U A'') k = supportMove (supportGauge U k) (adK T k A'') := by
  funext b
  rw [supportGauge_apply, supportMove, supportMove, supportGauge_apply, adK, ← Ad_smul, ← expU_conj]
  group

/-- The plaquettes of `U^k` inside the support. -/
theorem supportGauge_plaq_hs (T : SeqDom) {W W' : Set Fine[T]} (hW' : W' ⊆ W) (U : SupportedConfig T W N)
    (k : Fine[T] → GLN) {μ ν : Fin 4} {x : Fine[T]} (hP : PlaqIn W' μ ν x) (hk : k x ∈ G.carrier) :
    hs ((plaq (supportedConfigValue T W (supportGauge U k)) μ ν x : Mat) - 1) =
      hs ((plaq (supportedConfigValue T W U) μ ν x : Mat) - 1) := by
  obtain ⟨h1, h2, h3, h4⟩ := hP
  have h4' : x + unit _ ν + unit _ μ ∈ W' := by rw [add_right_comm]; exact h4
  have e : plaq (supportedConfigValue T W (supportGauge U k)) μ ν x =
      plaq ((supportedConfigValue T W U).gauge k) μ ν x := by
    unfold supportGauge
    apply SmallPlaquettes.plaq_congr
    · exact support_config_value_on T W _ μ x ⟨hW' h1, hW' h2⟩
    · exact support_config_value_on T W _ ν _ ⟨hW' h2, hW' h4⟩
    · exact support_config_value_on T W _ μ _ ⟨hW' h3, hW' h4'⟩
    · exact support_config_value_on T W _ ν x ⟨hW' h1, hW' h3⟩
  rw [e, plaq_gauge]
  have : (((k x * plaq (supportedConfigValue T W U) μ ν x * (k x)⁻¹ : GLN) : Mat) - 1) =
      Ad (k x) (((plaq (supportedConfigValue T W U) μ ν x : GLN) : Mat) - 1) := by
    unfold Ad
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, ← Units.val_mul, Units.mul_inv, Units.val_mul,
      Units.val_mul]
  rw [this, GaugeGroup.hs_Ad hk]

/-- On the bonds of `Ω_i`, `a_i ≤ a(x)`. -/
theorem sp_le_vbs_of_mem (T : SeqDom) {W : Set Fine[T]} {i : ℕ} {b : Fin 4 × Fine[T]}
    (hb : b ∈ supportBondSet T (T.ef ⁻¹' T.Ω i ∩ W)) : sp T.L T.k i ≤ vectorBlockSpacing T b.2 := by
  have hx : b.2 ∈ T.toDomSeq.Ω i := hb.1.1
  have hi : i ≤ T.toDomSeq.sc b.2 := (T.toDomSeq.mem_iff b.2 i).1 hx
  have hL1 : (1 : ℝ) ≤ T.L := by exact_mod_cast T.Lpos
  calc sp T.L T.k i = (T.L : ℝ) ^ i * eta T.L T.k := rfl
    _ ≤ (T.L : ℝ) ^ T.toDomSeq.sc b.2 * eta T.L T.k :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL1 hi) (eta_pos (k := T.k) T.Lpos).le
    _ = vectorBlockSpacing T b.2 := by unfold vectorBlockSpacing; rw [mul_comm]

/-- **`a(x)‖A(b)‖ ≤ Lα` from the bounds on the layers.** -/
theorem vbs_le_of_layers (T : SeqDom) (hRM : 1 ≤ T.R * T.L ^ T.mM) {W : Set Fine[T]}
    {A : supportBondSet T W → Mat} {α : ℝ}
    (hA : ∀ i (b : supportBondSet T W), b.val ∈ supportBondSet T (T.ef ⁻¹' T.Ω i ∩ W) → sp T.L T.k i * ‖A b‖ ≤ α)
    (b : supportBondSet T W) : vectorBlockSpacing T b.val.2 * ‖A b‖ ≤ T.L * α := by
  set x := b.val.2
  set μ := b.val.1
  set j := T.toDomSeq.sc x
  have hsc := (T.sc_sub_le hRM x μ).1
  have hx : x ∈ T.toDomSeq.Ω (j - 1) := (T.toDomSeq.mem_iff x (j - 1)).2 (Nat.sub_le _ _)
  have hx' : x + unit _ μ ∈ T.toDomSeq.Ω (j - 1) := (T.toDomSeq.mem_iff _ (j - 1)).2 (by omega)
  have hbW : x ∈ W ∧ x + unit _ μ ∈ W := b.property
  have hb : b.val ∈ supportBondSet T (T.ef ⁻¹' T.Ω (j - 1) ∩ W) := ⟨⟨hx, hbW.1⟩, ⟨hx', hbW.2⟩⟩
  have h := hA (j - 1) b hb
  have hL1 : (1 : ℝ) ≤ T.L := by exact_mod_cast T.Lpos
  have hpow : (T.L : ℝ) ^ j ≤ T.L * (T.L : ℝ) ^ (j - 1) := by
    rw [← pow_succ']
    exact pow_le_pow_right₀ hL1 (by omega)
  have he := (eta_pos (k := T.k) T.Lpos).le
  calc vectorBlockSpacing T x * ‖A b‖ = eta T.L T.k * (T.L : ℝ) ^ j * ‖A b‖ := rfl
    _ ≤ eta T.L T.k * (T.L * (T.L : ℝ) ^ (j - 1)) * ‖A b‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow he) (norm_nonneg _)
    _ = T.L * (sp T.L T.k (j - 1) * ‖A b‖) := by unfold sp; ring
    _ ≤ T.L * α := mul_le_mul_of_nonneg_left h (by positivity)

end RetainedSmallField
end CoreLean

end
