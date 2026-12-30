module

public import CoreLean.ActionCoefficient3
public import CoreLean.WilsonLoop.Core.ActionTorusTotal
public import CoreLean.WilsonLoop.Core.CoefficientOfForm
public import CoreLean.WilsonLoop.Core.FamilyTorusTotal

/-!
# The coefficient of the action at the minimal configurations of the torus

Core (`BALABAN_CORE.tex`), `lem:action-coefficient` with `def:polarisation`: the coefficient `β` of the function `B ↦ A(U_j(e^{iB}))` of the real data of the torus is one, up to an error which is exponentially small in the number of the points of the torus. The action at the minimal configuration is that at the configuration of the chart, since the two are related by a gauge transformation; the second moments of the polarisation of the latter are those of `lem:action-coefficient`.

* `eventually_action_torusMovedMinimiser_eq_actPhi`: the action at the minimal configurations is the function of the polarisation of the action.
* `exists_norm_polarisationBeta_action_sub_one_le`: the coefficient.
-/

@[expose] public section

open Set Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages RetainedSmallField RetainedGauge RetainedVariational Polarisation _root_.CoreLean.GaugeGroup

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] [ConnectedSpace G.carrier] {C : CubeSystem} {P : PairSpaceParams N C G} {n : ℕ} {hn : n + 1 ≤ C.k} {r : ℝ} {hr : G.IsLogRadius r} {K : MinimiserConstants G r C.L} {e : ℕ} {he : e ≤ C.mT} {R : ℕ} [NeZero R]

/-- **The action at the minimal configurations is the function of the polarisation of the action at the real data near `0`** (Core `def:polarisation`). -/
theorem eventually_action_torusMovedMinimiser_eq_actPhi (H : K.IsMinimalOrbit hr P.setting.hG) (hK : K.Fits (DomainSeq.torus C.toScales e he R (n + 1) hn)) (hR : 27 ≤ R) (hLe : C.L ≤ C.L ^ e) (R₀ : SeqDom) (hR₀ : C.L = R₀.L) (P₀ : DerivedConstants P.setting.hG R₀.L) (hP₀ : P₀.Good) (hP : P.setting.consts.SameNumbers P₀) (hL : 28 ≤ C.L) (c : ZoneChart C.seqDom P.setting.pair univ (n + 1) hn) :
    ∀ᶠ B in 𝓝 (0 : Fin 4 × Site (C.cellNum (n + 1)) → LieSpace P.setting.hG),
      action (torusMovedMinimiser hr P.setting.hG C.toScales e he R K.a₀v K.a₁v n hn B) = actPhi C.seqDom P.setting.pair hn c (zoneField _ P.setting.pair hn (C.pairSeq.cellNum_eq_nn hn).symm B) := by
  have hcast : ∀ {m m' : ℕ} [NeZero m] [NeZero m'] (h : m = m') (U : Config N m), action (U.cast h) = action U := by
    intro m m' _ _ h U
    subst h
    rfl
  filter_upwards [eventually_torusMovedMinimiser_eq_gauge_zoneE (D := C.pairSeq) H hK hR hLe R₀ hR₀ P₀ hP₀ P.setting.pair hP P.setting.layer_ϱb.ge (P.setting.pair.two_mul_mul_pow_mc_le (by rw [C.seqDom_L]; omega)) c] with B hB
  obtain ⟨w, -, hU⟩ := hB
  exact (hcast C.pairSeq.size_eq_N0 _).symm.trans ((congrArg action hU).trans (CoreLean.action_gauge _ _))

/-- **The coefficient of the action at the minimal configurations of the torus is one**, up to an error which is exponentially small in the number of the points of the torus (Core `lem:action-coefficient`). -/
theorem exists_norm_polarisationBeta_action_sub_one_le (hsimple : G.IsSimple) {L : ℕ} (hL : 28 ≤ L) {hG : G.LieInput} (P₀ : DerivedConstants hG L) (hP₀ : P₀.Good) :
    ∃ Cac δac : ℝ, 0 < Cac ∧ 0 < δac ∧ δac ≤ 1 ∧ ∀ (C : CubeSystem) (hCL : C.L = L) (P : PairSpaceParams N C G), P.setting.consts.SameNumbers P₀ → P.βd ≤ P₀.βb → ∀ {r : ℝ} (hr : G.IsLogRadius r) (K : MinimiserConstants G r C.L) {n : ℕ} (hn : n + 1 ≤ C.k) {e : ℕ} (he : e ≤ C.mT) (R : ℕ) [NeZero R],
      K.IsMinimalOrbit hr P.setting.hG → K.Fits (DomainSeq.torus C.toScales e he R (n + 1) hn) → 27 ≤ R → C.L ≤ C.L ^ e →
      ‖polarisationBeta (d := 2) (fun B ↦ action (torusMovedMinimiser hr P.setting.hG C.toScales e he R K.a₀v K.a₁v n hn B)) - 1‖ ≤ Cac * Real.exp (-(δac * (ellT C.seqDom.L C.seqDom.mT / (4 * sp C.seqDom.L C.seqDom.k (n + 1))))) := by
  classical
  by_cases hT : ∃ R₀ : SeqDom, R₀.L = L
  · obtain ⟨R₀, rfl⟩ := hT
    obtain ⟨Cac, δac, h1, h2, h3, h4⟩ := action_coefficient G hG G.isClosed_mats (isConnected_iff_connectedSpace.2 inferInstance) R₀ P₀ hP₀ (hsimple.simpleLie hG)
    refine ⟨Cac, δac, h1, h2, h3, fun C hCL P hP hβ r hr K n hn e he R _ H hK hR hLe ↦ ?_⟩
    have hL' : 28 ≤ C.L := hCL ▸ hL
    have hM := P.setting.pair.two_mul_mul_pow_mc_le (by rw [C.seqDom_L]; omega)
    have hβ' : P.setting.pair.βd ≤ P.setting.pair.P.βb := by
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h⟩ := hP
      exact hβ.trans h.ge
    obtain ⟨c⟩ := zone_chart_univ hG G.isClosed_mats R₀ P₀ hP₀ C.seqDom P.setting.pair hCL hP P.setting.layer_ϱb.ge hM (Nat.le_add_left 1 n) hn
    obtain ⟨-, Pa, hPa, -, -, -, -, -, -, -, hmom, -⟩ := h4 C.seqDom P.setting.pair hCL hP P.setting.layer_ϱb.ge hM hβ' (Nat.le_add_left 1 n) hn c
    have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
    have hΦ : ContDiffAt ℂ 2 (actPhi C.seqDom P.setting.pair hn c) 0 := (actPhi_analyticAt C.seqDom P.setting.pair hn c (C_d_mul_cubeEps_pos P.setting.pair)).contDiffAt
    have hform : ∀ B₁ B₂ : LBond (zoneT C.seqDom P.setting.pair univ (n + 1) hn) → G.lieCSubmodule P.setting.hG, iteratedFDeriv ℂ 2 (actPhi C.seqDom P.setting.pair hn c) 0 ![B₁, B₂] = ∑ b, ∑ b', ((N : ℂ)⁻¹ * Pa b b') * Matrix.trace ((B₁ b : Matrix (Fin N) (Fin N) ℂ) * (B₂ b' : Matrix (Fin N) (Fin N) ℂ)) := fun B₁ B₂ ↦ (hPa B₁ B₂).trans <| Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun b' _ ↦ by
      rw [ntr]
      ring
    have h5 := polarisationBeta_eq_mul hsimple (C.pairSeq.cellNum_eq_nn hn).symm hΦ (eventually_action_torusMovedMinimiser_eq_actPhi (hr := hr) (he := he) H hK hR hLe R₀ hCL P₀ hP₀ hP hL' c) hform
    have h6 : (N : ℂ) * ∑ x, polK C.seqDom P.setting.pair hn (fun b b' ↦ (N : ℂ)⁻¹ * Pa b b') 0 1 x * ((nc x 0 : ℂ) * (nc x 1 : ℂ)) = ∑ x, polK C.seqDom P.setting.pair hn Pa 0 1 x * ((nc x 0 : ℂ) * (nc x 1 : ℂ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp only [polK]
      rw [← mul_assoc, mul_inv_cancel_left₀ hN]
    have h7 : ((invTensor 0 1 0 1 : ℝ) : ℂ) = 1 := by simp [invTensor]
    have h8 := hmom 0 1 0 1
    rw [h7] at h8
    exact (congrArg (fun z : ℂ ↦ ‖z - 1‖) (h5.trans h6)).le.trans h8
  · exact ⟨1, 1, one_pos, one_pos, le_rfl, fun C hCL ↦ (hT ⟨C.seqDom, hCL⟩).elim⟩

end CoreLean.WilsonLoop

end
