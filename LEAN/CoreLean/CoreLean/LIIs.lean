module

public import CoreLean.LP5h
public import CoreLean.LIIr

@[expose] public section

/-! # `lem:layer-pair`(ii) repaired, LIIs: the clauses for two charts

For a chart `d` at `(U, 𝐔)` and a chart `dk` at `(U^k, 𝐔^k)`, `k` with values in `G`, from the identity
`U_k(B_k) = U(B)^{k̄}` on the support and `W(𝐔^k) = k̄W(𝐔)k⁻¹`: the transformation `u = w_{B_k}⁻¹k̄w_B` carries the critical
pair and the transports of `d` to those of `dk`, and `u = k̄e^{iμ}` with `μ ∈ 𝔤^c` small; for a gauge field `𝐔`,
`u ∈ G`.
* `chart_ii_config`, `chart_ii_clauses`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge MultiscaleAverages Logarithm BlockFormDirichlet BlockPaths WalkLocal
  RetainedAxialRepresentative

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ

variable {hG : G.LieInput} {Q : SeqDom} {P : DerivedConstants hG Q.L} {hm : P.m₁ ≤ Q.mM}
  {Y : Set (Tor (ellT Q.L Q.mT))}

local notation "T" => retainedBaseReblock Q P.m₁ hm (retained_base_cells hm)
local notation "Yf" => SeqDom.ef T ⁻¹' Y

/-- **`𝐔_k^Y = (𝐔^Y)^u` on the bonds of the support.** -/
theorem chart_ii_config {U V : SupportedConfig T Yf N} (k : Site (SequenceAverages.N0 T) → GLN)
    (d : SupportChart hG Q P hm Y U V) (dk : SupportChart hG Q P hm Y (supportGauge U k) (supportGauge V k))
    (hEq : restrictSupport T Yf (dk.moved (supportDeviation hG Q P hm Y (supportGauge U k) (supportGauge V k))) =
      gaugeSupportedConfig T Yf (blockConst T k) (restrictSupport T Yf (d.moved (supportDeviation hG Q P hm Y U V))))
    (b : supportBondSet T Yf) :
    dk.critical b.val.1 b.val.2 =
      (d.critical.gauge fun x => (dk.wB x)⁻¹ * blockConst T k x * d.wB x) b.val.1 b.val.2 := by
  have h := congrFun hEq b
  change (dk.moved (supportDeviation hG Q P hm Y (supportGauge U k) (supportGauge V k))) b.val.1 b.val.2 =
    ((supportedConfigValue T Yf (restrictSupport T Yf (d.moved (supportDeviation hG Q P hm Y U V)))).gauge
      (blockConst T k)) b.val.1 b.val.2 at h
  simp only [Config.gauge] at h
  rw [support_config_value_on T Yf _ b.val.1 b.val.2 b.property] at h
  simp only [chart_moved_self, Config.gauge] at h
  simp only [Config.gauge]
  have e : dk.critical b.val.1 b.val.2 = (dk.wB b.val.2)⁻¹ *
      (dk.wB b.val.2 * dk.critical b.val.1 b.val.2 * (dk.wB (b.val.2 + unit _ b.val.1))⁻¹) *
        dk.wB (b.val.2 + unit _ b.val.1) := by group
  rw [e, h]
  group

/-- **The clauses of repaired (ii)** (see the module documentation). -/
theorem chart_ii_clauses (hComplex : G.carrier ≤ G.complexified) {U V : SupportedConfig T Yf N}
    (k : Site (SequenceAverages.N0 T) → GLN) (hk : ∀ x, k x ∈ G.carrier)
    (d : SupportChart hG Q P hm Y U V) (dk : SupportChart hG Q P hm Y (supportGauge U k) (supportGauge V k))
    (hEq : restrictSupport T Yf (dk.moved (supportDeviation hG Q P hm Y (supportGauge U k) (supportGauge V k))) =
      gaugeSupportedConfig T Yf (blockConst T k) (restrictSupport T Yf (d.moved (supportDeviation hG Q P hm Y U V))))
    (hW : ∀ x, blockChainTransport T (supportedConfigValue T Yf (supportGauge V k)) x =
      blockConst T k x * blockChainTransport T (supportedConfigValue T Yf V) x * (k x)⁻¹)
    {t : ℝ} (ht : t ≤ 1 / 128) (hw : ∀ x, ‖((d.wB x : GLN) : Mat) - 1‖ ≤ t)
    (hwk : ∀ x, ‖((dk.wB x : GLN) : Mat) - 1‖ ≤ t)
    (hl : ∀ x, (-Complex.I) • LogM ((d.wB x : GLN) : Mat) ∈ G.lieC)
    (hlk : ∀ x, (-Complex.I) • LogM ((dk.wB x : GLN) : Mat) ∈ G.lieC)
    (hwc : ∀ x, d.wB x ∈ G.complexified) (hwck : ∀ x, dk.wB x ∈ G.complexified)
    (hreal : (∀ b, V b ∈ G.carrier) → (∀ x, d.wB x ∈ G.carrier) ∧ ∀ x, dk.wB x ∈ G.carrier) :
    let u : Site (SequenceAverages.N0 T) → GLN := fun x => (dk.wB x)⁻¹ * blockConst T k x * d.wB x
    (∀ b : supportBondSet T Yf, dk.critical b.val.1 b.val.2 = (d.critical.gauge u) b.val.1 b.val.2) ∧
    (∀ μ x, IsInteriorBond T Yf μ x →
      current (aC T) hG dk.critical μ x = Ad (u x) (current (aC T) hG d.critical μ x)) ∧
    (∀ x, dk.transport x = u x * d.transport x * (k x)⁻¹) ∧
    (∀ A : Form1 N (SequenceAverages.N0 T), transportForm dk.transport (fun μ x => Ad (k x) (A μ x)) =
      fun μ x => Ad (u x) (transportForm d.transport A μ x)) ∧
    (∃ μk : Site (SequenceAverages.N0 T) → Mat,
      ∀ x, μk x ∈ G.lieC ∧ ‖μk x‖ ≤ 6 * t ∧ u x = blockConst T k x * expU (Complex.I • μk x)) ∧
    ((∀ b, V b ∈ G.carrier) → ∀ x, u x ∈ G.carrier) := by
  intro u
  have hkb : ∀ x, blockConst T k x ∈ G.carrier := fun x => hk _
  have h1 : ∀ b : supportBondSet T Yf, dk.critical b.val.1 b.val.2 = (d.critical.gauge u) b.val.1 b.val.2 :=
    chart_ii_config k d dk hEq
  have hv : ∀ z, u z ∈ G.complexified := fun z =>
    G.complexified.mul_mem (G.complexified.mul_mem (G.complexified.inv_mem (hwck z)) (hComplex (hkb z))) (hwc z)
  have h2 : ∀ μ x, IsInteriorBond T Yf μ x →
      current (aC T) hG dk.critical μ x = Ad (u x) (current (aC T) hG d.critical μ x) := by
    intro μ x hb
    have hagree : ∀ ν z, z ∈ bondsOf Yf ν → dk.critical ν z = (d.critical.gauge u) ν z :=
      fun ν z hz => h1 ⟨(ν, z), hz⟩
    rw [SupportCont.current_local (aC T) hG _ _ μ x (six_of_interior hagree hb),
      CoreLean.current_gauge (aC T) hG _ hv]
    rfl
  have h3 : ∀ x, dk.transport x = u x * d.transport x * (k x)⁻¹ := by
    intro x
    simp only [SupportChart.transport, SupportChart.transportAt, SupportChart.wB, u]
    rw [hW x]
    group
  have h4 : ∀ A : Form1 N (SequenceAverages.N0 T), transportForm dk.transport (fun μ x => Ad (k x) (A μ x)) =
      fun μ x => Ad (u x) (transportForm d.transport A μ x) := by
    intro A
    funext μ x
    simp only [transportForm]
    rw [h3 x, Ad_mul, ← Ad_mul (k x)⁻¹ (k x), inv_mul_cancel, Ad_one, Ad_mul]
  have h5 : ∀ x, ∃ μ : Mat, μ ∈ G.lieC ∧ ‖μ‖ ≤ 6 * t ∧ u x = blockConst T k x * expU (Complex.I • μ) := by
    intro x
    set kb := blockConst T k x with hkbdef
    have hkbi : kb⁻¹ ∈ G.carrier := G.carrier.inv_mem (hkb x)
    set w' : GLN := kb⁻¹ * dk.wB x * kb with hw'def
    have hw'val : ((w' : GLN) : Mat) = Ad kb⁻¹ ((dk.wB x : GLN) : Mat) := by
      simp only [w', Ad, Units.val_mul, inv_inv]
    have hw' : ‖((w' : GLN) : Mat) - 1‖ ≤ t := by
      rw [hw'val, Ad_sub_one, GaugeGroup.opNorm_Ad hkbi]
      exact hwk x
    have hl' : (-Complex.I) • LogM ((w' : GLN) : Mat) ∈ G.lieC := by
      rw [hw'val, LogM_Ad, ← Ad_smul]
      exact GaugeGroup.Ad_mem_lieC hG (hComplex hkbi) (hlk x)
    obtain ⟨μ, hμ, hμn, hμe⟩ := chart_v_exp hG ht (hw x) hw' (hl x) hl'
    refine ⟨μ, hμ, hμn, ?_⟩
    rw [← hμe]
    simp only [u, w', hkbdef]
    group
  choose μk hμk using h5
  refine ⟨h1, h2, h3, h4, ⟨μk, hμk⟩, fun hV x => ?_⟩
  obtain ⟨hd, hdk⟩ := hreal hV
  exact G.carrier.mul_mem (G.carrier.mul_mem (G.carrier.inv_mem (hdk x)) (hkb x)) (hd x)

end RetainedSmallField
end CoreLean

end
