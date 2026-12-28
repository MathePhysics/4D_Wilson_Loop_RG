module

public import CoreLean.StepTorus
public import CoreLean.WilsonLoop.Core.JacobianFactor
public import CoreLean.WilsonLoop.Core.JacobianLink

@[expose] public section

/-!
# The numbers `𝗓_c` of the central bonds in the two layers

Core, `eq:jacobian-term`, `lem:jacobian-factor`(iv): at a real setting the number `𝗓_c` is `-log(L^{3d}|det(Lq_c)|)`, the determinant that of the real linear map
`Lq_c` of `𝔤`. So the numbers `zJ` of the step at the average of its background are the numbers `realJacobianTerm`.

* `det_restrR_eq`: the determinant of the restriction to `𝔤` is that of the compression.
* `FluctStep.zJ_avg_eq`: the equality at the bonds of `𝖼(Ω_{n+1})`.
-/

open Set
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages RetainedGauge
  RetainedUnit SequenceOperators CompressedInverse ConcretePairing RetainedSmallField ComplexGauss ConjAlgebra ActStep JacReal
open CoreLean.WilsonLoop

variable {N : ℕ} [NeZero N]

omit [NeZero N] in
/-- **The determinant of the restriction to `𝔤`** is that of the compression, for a map which preserves `𝔤`. -/
theorem det_restrR_eq {G : GaugeGroup N} (hG : G.LieInput) (T : Matrix (Fin N) (Fin N) ℂ →L[ℂ] Matrix (Fin N) (Fin N) ℂ) (hT : ∀ A ∈ G.lie, T A ∈ G.lie) :
    LinearMap.det (restrR hG T hT) = LinearMap.det (GaugeGroup.LieSpace.compress hG (T.toLinearMap.restrictScalars ℝ)) := by
  rw [← LinearMap.det_conj (GaugeGroup.LieSpace.compress hG (T.toLinearMap.restrictScalars ℝ)) (GaugeGroup.LieSpace.equivLieSubmodule hG)]
  refine congrArg LinearMap.det (LinearMap.ext fun X => Subtype.ext ?_)
  have h1 := GaugeGroup.LieSpace.val_compress_of_mapsTo (hG := hG) (T := T.toLinearMap.restrictScalars ℝ) hT ((GaugeGroup.LieSpace.equivLieSubmodule hG).symm X)
  exact ((GaugeGroup.LieSpace.coe_equivLieSubmodule_apply _).trans (h1.trans (congrArg T (GaugeGroup.LieSpace.val_equivLieSubmodule_symm_apply X)))).symm

namespace FluctStep

variable {G : GaugeGroup N} {hG : G.LieInput} {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L} {ν : SettingNumbers}
  {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ} {ρ : RefNumbers} {α₀ α₁ E₀ : ℝ} {𝔫 : FluctNums}
  {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM} {𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀} (X : FluctStep 𝔫 𝒢 𝒞)

/-- The maps `Lq_c` of the two layers agree at the average of the background. -/
theorem smul_unitQc_avg {r rM : ℝ} (hr : G.IsLogRadius r) {S : SeqDom} {n : ℕ} (hn : n < S.k) (hrM : rM = avgHoloRadius r S.L)
    (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n) {c : Fin 4 × Site (nn (hS S) S.mT S.k (n + 1))} (hc : c ∈ σ.cset) :
    (S.L : ℂ) • unitQc r S.L (σ.Vref.cast (S.nn_eq_L_mul hn)) c = JacF.Lq σ.Vref (RetainedUnit.cm (hS S) S.mT S.k n c) c.1 (hS S) := by
  subst hrM
  obtain ⟨u, A, H⟩ := σ.exists_isNearTrivialWith hn hc
  have hV := H.avgLoopsLtAt hr S.L_odd (two_le_nn (hS S) S.mT S.k (n + 1)) (unitNearRadius_le_unitRadius hr.pos S.L_odd.pos)
  rw [natCast_smul_unitQc_eq_smul_qc S.L_odd hV, scaleSite_eq_cast_up hn (S.nn_eq_L_mul hn), ← hS_eq_div_two, qc_cast]
  rfl

/-- **The numbers `𝗓_c` of the two layers agree** at the average of the background of a step, for a bond of `𝖼(Ω_{n+1})`. -/
theorem zJ_avg_eq (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) {r : ℝ} (hr : G.IsLogRadius r)
    (hrr : 𝔫.rM = avgHoloRadius r 𝒢.S.L) {c : Bd 𝒢.S (n + 1)} (hc : c ∈ cO 𝒢.S n) :
    JacF.zJ hG X.avg (X.bot c) c.1 (hS 𝒢.S) =
      ((realJacobianTerm hG r 𝒢.S.L (X.avg.cast (𝒢.S.nn_eq_L_mul 𝒢.step.lt_k)) c : ℝ) : ℂ) := by
  have hj : n < 𝒢.S.k := 𝒢.step.lt_k
  obtain ⟨hreal, hrM, r', hr', hrMG⟩ := X.real
  have hLog : ∀ W : (Matrix (Fin N) (Fin N) ℂ)ˣ, W ∈ G.carrier → ‖(W : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ r' →
      (1 / Complex.I : ℂ) • LogM (W : Matrix (Fin N) (Fin N) ℂ) ∈ G.lie := fun W hW h => by
    obtain ⟨A, hA, -, -, h1, -⟩ := hr'.chart W hW h
    rw [h1, smul_smul, one_div_mul_cancel Complex.I_ne_zero, one_smul]
    exact hA
  obtain ⟨hV, hcs, -⟩ := X.bg.st
  have hcO : c ∈ X.σ.cset := (hcs c).2 hc
  have hU : X.qBg.U = 𝒢.D.U := congrArg Quad.U (pt_bgW (T := walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC) hG 𝒢.D.U_G)
  have hV' : X.σ.Vref = X.avg := hV.trans (congrArg (fun V => RetainedUnit.Vq (hS 𝒢.S) 𝒢.S.mT 𝒢.S.k V n) hU)
  have hh : 1 ≤ hS 𝒢.S := by have := SequenceAverages.L_eq 𝒢.S; have := X.L49; omega
  have hm : 1 ≤ 𝒢.S.mT := le_trans (by norm_num) (X.pset 1 le_rfl).two_le_mT
  have hB := coordBondHyp X.σ hh hm hj hcO
  rw [hV'] at hB
  have hq : ∀ B ∈ G.lie, qc X.avg (X.bot c) c.1 (hS 𝒢.S) B ∈ G.lie := fun B hB' =>
    qc_mem_lie hB hG hGc hLog hrM hrMG (fun _ _ hb => coord_A_mem_lie X.σ hreal hLog hrM hrMG hcO hb) hB'
  obtain ⟨h1, h2, h3⟩ := JacF.zJ_real hG hconn (fun Y hY => qc_mem_lieC hB hG hGc hr'.pos hLog hrM hY) hq
    (hB.u_G _ (Or.inl (zc_Bm hB.hn (X.bot c) c.1)))
    ((JacF.norm_Emap_bond hG hB hGc hr'.pos hLog hrM).trans (by norm_num))
  have h4 := h3 1 one_pos
  have hL : (2 * (hS 𝒢.S : ℝ) + 1) = (𝒢.S.L : ℝ) := by rw [SequenceAverages.L_eq 𝒢.S]; push_cast; ring
  have hL0 : (0 : ℝ) < 𝒢.S.L := Nat.cast_pos.2 𝒢.S.Lpos
  have h5 := smul_unitQc_avg hr hj hrr X.σ hcO
  rw [hV'] at h5
  have hd : Module.finrank ℝ (GaugeGroup.LieSpace hG) = Module.finrank ℝ (VR hG) := (GaugeGroup.LieSpace.equivLieSubmodule hG).finrank_eq
  rw [hL, one_mul, Real.log_one, sub_zero, det_restrR_eq] at h4
  rw [det_restrR_eq] at h2
  refine Complex.ext ?_ (by rw [h1, Complex.ofReal_im])
  rw [Complex.ofReal_re]
  unfold realJacobianTerm unitQcLie
  rw [h5, hd, Real.log_mul (pow_pos hL0 _).ne' (abs_pos.2 h2.ne').ne', Real.log_pow]
  push_cast
  linarith only [h4]

end FluctStep

end WalkFamilies

end CoreLean

end
