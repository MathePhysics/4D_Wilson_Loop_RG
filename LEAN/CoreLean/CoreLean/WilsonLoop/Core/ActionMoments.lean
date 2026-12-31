module

public import CoreLean.ActionCoefficient3
public import CoreLean.WilsonLoop.Core.ActionFamily
public import CoreLean.WilsonLoop.Core.FamilyPolarisation
public import CoreLean.WilsonLoop.Core.SameNumbers
public import CoreLean.WilsonLoop.Core.ZeroCouplingCovariance
public import CoreLean.WilsonLoop.Lattice.ConfigCast

/-!
# The second moments of the action at the minimal configurations — Core `lem:action-coefficient`

Core `lem:action-coefficient`(iii) (`Continuum Limit Drafts/BALABAN_CORE.tex`): the second moments
of the polarisation `Π^a` of `B ↦ A(U_j(e^{iB}))` are `δ_{μκ}δ_{νλ} + δ_{μλ}δ_{νκ} − 2δ_{μν}δ_{κλ}`
up to an exponentially small error.  Upstream proves it for the configurations of a chart of
`thm:background-field`(iii) (`RetainedSmallField.action_coefficient`).  This file states it for the
minimal configurations of our torus, which are gauge transforms of those of the chart.  With it the
counterterm of `lem:cell-energy` cancels the second moments of the family.

## Main statements

* `RegularFamily.torusTotal_subAction_eq_add`: the total of a family less its counterterm is the
  total of the family less `β` times the action, as functions (upstream's pointwise
  `RegularFamily.torusTotal_subAction` asks `NeZero N`).  The invariance of the action at the
  minimal configurations is upstream's `action_torusMovedMinimiser_fieldEquiv`.
* `exists_norm_polarisationMoment_action_sub_le`: **Core `lem:action-coefficient`(iii)**, the second
  moments.

## References

* Core `lem:action-coefficient`, `eq:action-polarisation`, `lem:cell-energy`.
-/

@[expose] public section

open Filter Set
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open RetainedSmallField MultiscaleAverages SequenceAverages Lattices
  SequenceIndex Polarisation RetainedGauge

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

omit [NeZero N] in
/-- **The total of a family less its counterterm** (Core `eq:base-point-partition`): as
`∑_z h_z = 1`, it is the total of the family less `β` times the action. -/
theorem RegularFamily.torusTotal_subAction_eq_add {n p : ℕ} [NeZero n] {π c : CubeGrid n}
    (E : RegularFamily N π c) (β : ℂ) (hπ : c.side ≤ π.side) (hc : 2 ≤ c.num) (a : ℂ)
    (hG : G.LieInput) {V : Type*} (U : (Fin 4 × Site p → V) → Config N n) :
    (E.subAction β).torusTotal a hG U = E.torusTotal a hG U + fun B ↦ -β * action (U B) := by
  funext B
  rw [Pi.add_apply, ← weightedAction_one, CubeGrid.weightedAction_eq_sum_hat hc]
  simp only [torusTotal, E.sumIn_subAction β hπ a hG (Finset.subset_univ _), sub_eq_add_neg,
    Finset.sum_add_distrib, Finset.mul_sum, one_mul, neg_mul, Finset.sum_neg_distrib]

/-- **Core `lem:action-coefficient`(iii), the second moments**: for a simple group there are numbers
`C_ac` and `δ_ac > 0`, which depend on the numbers `P₀` and the group only, such that
`B ↦ A(U_{j+1}(e^{iB}))` is of class `C²` at `0` and the second moments of its polarisation are
`δ_{μκ}δ_{νλ} + δ_{μλ}δ_{νκ} − 2δ_{μν}δ_{κλ}` up to `C_ac e^{−δ_ac ℓ_𝕋/(4a_{j+1})}`. -/
theorem exists_norm_polarisationMoment_action_sub_le [CompactSpace G.carrier]
    [ConnectedSpace G.carrier] (hsimple : G.IsSimple) (hG : G.LieInput) (R₀ : SeqDom)
    (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ Cac δac : ℝ, 0 < Cac ∧ 0 < δac ∧ ∀ {C : CubeSystem} (P : PairSpaceParams N C G),
      C.L = R₀.L → P.setting.consts.SameNumbers P₀ → 28 ≤ C.L → P.βd ≤ P₀.βb →
      ∀ {r : ℝ} {hr : G.IsLogRadius r} {L : ℕ} {K : MinimiserConstants G r L} {e : ℕ}
        {he : e ≤ C.mT} {R : ℕ} [NeZero R] {j : ℕ} {hj : j + 1 ≤ C.k},
        K.IsMinimalOrbit hr hG → K.Fits (DomainSeq.torus C.toScales e he R (j + 1) hj) →
        27 ≤ R → C.L ≤ C.L ^ e →
      ContDiffAt ℝ 2 (fun B ↦ action
          (torusMovedMinimiser hr hG C.toScales e he R K.a₀v K.a₁v j hj B)) 0 ∧
      ∀ μ ν κ l : Fin 4, ‖polarisationMoment (fun B ↦ action
          (torusMovedMinimiser hr hG C.toScales e he R K.a₀v K.a₁v j hj B)) μ ν κ l -
            polarisationTensor μ ν κ l‖ ≤ Cac * Real.exp (-(δac * C.cellNum (j + 1) / 4)) := by
  have := hsimple.nontrivial_lieSpace hG
  obtain ⟨Cac, δac, hCac, hδac, -, H⟩ := action_coefficient G hG G.isClosed_mats
    G.isConnected_carrier R₀ P₀ hP₀ (hsimple.simpleLie hG)
  refine ⟨Cac, δac, hCac, hδac, ?_⟩
  intro C P hCL hP h28 hβ r hr L K e he R _ j hj hK hKF hR hLe
  have hM := P.setting.pair.two_mul_mul_pow_mc_le (by rw [C.seqDom_L]; omega)
  obtain ⟨c⟩ := zone_chart_univ hG G.isClosed_mats R₀ P₀ hP₀ C.seqDom P.setting.pair hCL hP
    P.setting.layer_ϱb.ge hM (Nat.succ_pos j) hj
  obtain ⟨-, Pa, hform, -, -, -, -, -, -, -, h2, -⟩ := H C.seqDom P.setting.pair hCL hP
    P.setting.layer_ϱb.ge hM (hβ.trans_eq hP.βb_eq.symm)
    (Nat.succ_pos j) hj c
  have hrad : 0 < P.setting.pair.P.C_d * cubeEps C.seqDom P.setting.pair := by
    have := P.setting.pair.P.one_le_C_d
    have := P.setting.pair.P.C_d'_pos
    have := P.setting.pair.P.aV1'_pos
    unfold cubeEps
    positivity
  have hΦ : ContDiffAt ℂ 2 (actPhi C.seqDom P.setting.pair hj c) 0 :=
    (actPhi_analyticAt C.seqDom P.setting.pair hj c hrad).contDiffAt
  have hn := (C.toScales.cellNum_eq_nn hj).symm
  have hF : ∀ᶠ B in 𝓝 0, action (torusMovedMinimiser hr hG C.toScales e he R K.a₀v K.a₁v j hj B) =
      actPhi C.seqDom P.setting.pair hj c (zoneField C.seqDom P.setting.pair hj hn B) := by
    have key : ∀ {L₀ : ℕ} {P₁ : DerivedConstants hG L₀}, C.L = L₀ → P₁.Good →
        P.setting.consts.SameNumbers P₁ → _ := fun {L₀ P₁} hL h₁ h₂ ↦ by
      subst hL
      exact eventually_torusMovedMinimiser_eq_gauge_cast_zoneE h₁ h₂ h28 hK hKF hR hLe c
    filter_upwards [key hCL hP₀ hP] with B ⟨w, _, hU⟩
    rw [hU, action_gauge, action_cast]
    rfl
  have hcoeff := polarisationCoeff_eq_of_comp_zoneField hΦ hn hF
    (T := fun b b' ↦ (N : ℂ)⁻¹ * Pa b b') fun B₁ B₂ ↦ (hform B₁ B₂).trans <|
      Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun b' _ ↦ by rw [ntr]; ring
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  refine ⟨?_, fun μ ν κ l ↦ ?_⟩
  · have key := contDiffAt_real_of_eventuallyEq_comp (F := fun B ↦ action
      (torusMovedMinimiser hr hG C.toScales e he R K.a₀v K.a₁v j hj B))
      (zoneField C.seqDom P.setting.pair hj hn) hΦ
    exact key (hF.mono fun _ hB ↦ hB)
  · rw [polarisationMoment_eq_sum_polK (S := C.seqDom) (Q := P.setting.pair) (hj := hj) hn (T := Pa)
      (fun b b' ↦ by
      rw [hcoeff, mul_inv_cancel_left₀ hN])]
    refine (h2 μ ν κ l).trans_eq ?_
    have := nn_eq_ell C.seqDom hj
    rw [show ((nn (hS C.seqDom) C.seqDom.mT C.seqDom.k (j + 1) : ℕ) : ℝ) = C.cellNum (j + 1) by
      exact_mod_cast hn] at this
    rw [this]
    congr 3
    field_simp

end WilsonLoop

end CoreLean
