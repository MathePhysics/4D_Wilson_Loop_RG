import CoreLean.PairDirichletFirstOrderBound
import CoreLean.DirichletWeightedFieldNorm
import CoreLean.PairWeightedInverse

/-! The supported perturbed inverse from the first-order contraction. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SmallFieldBlocks SFBounds SequenceAverages SequenceOperators VecUnits CompressedInverse
open PairConcrete
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "a₀" => SequenceAverages.a0 S
local notation "RM" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)
local notation "spacing[" p "]" => (a₀ * aB S p)
local notation "weight[" ρ "," p "," z "]" => Real.exp (ρ * dB S p z)
set_option quotPrecheck false in
local notation "block[" p "]" => Blk S.toDomSeq (S.toDomSeq.sc (p : Bp S).1) p.1
local notation "Green[" hG "," V "," ΩD "]" =>
  GsD S hG (fun _ => True) (fun W => LogM (W : Mat)) V 1 (S.ef ⁻¹' ΩD) (PairConcrete.aC_ne S)

private theorem mul_spacing_le_of_order {a w u M : ℝ} (ha : 0 < a) (k : ℕ)
    (h : w * u ≤ a ^ (-(k : ℝ)) * M) : w * a^k * u ≤ M := by
  rw [Real.rpow_neg_natCast, zpow_neg, zpow_natCast] at h
  calc
    _ = a^k * (w * u) := by ring
    _ ≤ a^k * ((a^k)⁻¹ * M) := mul_le_mul_of_nonneg_left h (pow_nonneg ha.le _)
    _ = M := by rw [← mul_assoc, mul_inv_cancel₀ (pow_pos ha _).ne', one_mul]

private theorem order_le_of_mul_spacing {a w u M : ℝ} (ha : 0 < a) (k : ℕ)
    (h : w * a^k * u ≤ M) : w * u ≤ a ^ (-(k : ℤ)) * M := by
  rw [zpow_neg, zpow_natCast]
  apply (le_inv_mul_iff₀ (pow_pos ha _)).mpr
  exact (le_of_eq (by ring : a^k * (w*u) = w*a^k*u)).trans h

set_option maxHeartbeats 2500000 in
-- Evaluate the two pointwise orders in the same weighted field norm.
/-- The supported first-order Green correction in the weighted field norm. -/
theorem retained_dirichlet_first_order_contraction {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT S.L S.mT))} {U V : Config N (SequenceAverages.N0 S)}
    {r ρ β₀ ε B₀ Bβ B'₀ B'β c C γ α : ℝ}
    (hPBounds : PhysicalPropagatorBounds hG ΩD U V r β₀ ε B₀ Bβ B'₀ B'β)
    (hUnit : RetainedPropagatorInvertible hG ΩD V)
    (hr : 0 ≤ r) (hρ : 0 ≤ ρ) (hρr : ρ ≤ (r / 2) / 8)
    (hScale : 4 * Real.log S.L ≤ ((r / 2) / 8) * RM)
    (hSum : ∀ y : Bp S, (∑ p : Bp S, Real.exp (-((r / 2 - 2 * ((r / 2) / 8)) * dB S y p))) ≤ c)
    (hRM : 8 * (S.L : ℝ)^2 ≤ RM) (hTrans : ∀ p : Bp S, VectorBlockTransports S V p C)
    (hC : 1 ≤ C) (hB₀ : 0 ≤ B₀) (hBβ : 0 ≤ Bβ) (hB'₀ : 0 ≤ B'₀)
    (hε : 0 ≤ ε) (hε₀ : ε ≤ β₀) (hε₁ : ε ≤ 1)
    (hWide : WideDom S (S.ef ⁻¹' ΩD)) (hU : LatticeKappa.IsGField G U)
    (X : Forms) (hα : 0 ≤ α) (hαs : 32 * (S.L : ℝ) * α ≤ 1)
    (hReg : RegCovFieldOn S (nearD S (S.ef ⁻¹' ΩD)) U X α)
    (hMove : V = AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) X))
    (J : Forms) (hγ : 0 ≤ γ) (hV : ∀ i x, V i x ∈ G.complexified)
    (hJ : ∀ i x, J i x ∈ G.lieC) (base : Bp S)
    (hJw : ∀ (p : Bp S) i x, x ∈ block[p] → spacing[p]^3 * ‖J i x‖ ≤ γ)
    :
    let d : Data S N := ⟨fun _ => True, fun W => LogM (W : Mat), V, J, 1, S.ef ⁻¹' ΩD⟩
    let q := dirichletFirstOrderCoefficient S ρ α C B₀ Bβ B'₀ c * γ
    ∀ A : Forms, piF1 hG d.ΩD A = A →
      dirichletWeightedFieldNorm V ρ base (Green[hG,V,ΩD] (dirichletDeltaPi S hG d A)) ≤
        q * dirichletWeightedFieldNorm V ρ base A := by
  intro d q A hP
  let size := dirichletWeightedFieldNorm V ρ base
  have ha (p : Bp S) : 0 < spacing[p] := mul_pos (a0_pos S) (aB_pos S p)
  have hLie (i : Fin 4) (x : Fine) : A i x ∈ G.lieC := by
    rw [← hP]
    exact QLieC.piF1_mem hG d.ΩD A i x
  let M := size A
  have hM : 0 ≤ M := dirichletWeightedFieldNorm_nonneg V ρ base A
  have hA := (dirichletWeightedFieldNorm_le_iff V ρ base A).mp (show size A ≤ M from le_rfl)
  have hForward (p : Bp S) (i : Fin 4) (x : Fine) (hx : x ∈ block[p]) :
      weight[ρ,p,base] * ‖Dfw (a₀ : ℂ) V i (A i) x‖ ≤ spacing[p] ^ (-2 : ℤ) * M := by
    have h := hA.2 p true i i x hx
    have hd : vectorSignedDiff true (a₀ : ℂ) V i A i x = Dfw (a₀ : ℂ) V i (A i) x := by
      rw [vectorSignedDiff_apply]
      rfl
    rw [hd] at h
    exact order_le_of_mul_spacing (ha p) 2 h
  have hAt (p : Bp S) (x : Fine) (hx : x ∈ block[p]) (i : Fin 4) :=
    retained_dirichlet_first_order_pointwise hG hPBounds hUnit hr hρ hρr hScale hSum
      hRM hTrans hC hB₀ hBβ hB'₀ hε hε₀ hε₁ hWide hU X hα hαs hReg hMove A J hM hγ hV
      hLie hJ base hA.1 hForward hJw p x hx i
  apply (dirichletWeightedFieldNorm_le_iff V ρ base _).mpr
  constructor
  · intro p i x hx
    have h := (hAt p x hx i).1
    change weight[ρ,p,base] * ‖Green[hG,V,ΩD] (dirichletDeltaPi S hG d A) i x‖ ≤ spacing[p] ^ (-1 : ℝ) * (q * M) at h
    rw [Real.rpow_neg_one] at h
    calc
      _ = spacing[p] * (weight[ρ,p,base] * ‖Green[hG,V,ΩD] (dirichletDeltaPi S hG d A) i x‖) := by ring
      _ ≤ spacing[p] * (spacing[p]⁻¹ * (q * M)) := mul_le_mul_of_nonneg_left h (ha p).le
      _ = _ := by rw [← mul_assoc, mul_inv_cancel₀ (ha p).ne', one_mul]
  · intro p b i κ x hx
    exact mul_spacing_le_of_order (ha p) 2 ((hAt p x hx i).2 b κ)

set_option maxHeartbeats 3600000 in
-- The kernel of the compressed problem lies in the range on which the field contraction holds.
/-- Existence of the supported first-order perturbed inverse and its
weighted value and signed-gradient bounds for a sufficiently small
current without a divergence or scalar-gradient part. -/
theorem retained_dirichlet_Gpi_of_small_current {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT S.L S.mT))} {U V : Config N (SequenceAverages.N0 S)}
    {r ρ β₀ ε B₀ Bβ B'₀ B'β c C γ α : ℝ}
    (hPBounds : PhysicalPropagatorBounds hG ΩD U V r β₀ ε B₀ Bβ B'₀ B'β)
    (hUnit : RetainedPropagatorInvertible hG ΩD V)
    (hr : 0 ≤ r) (hρ : 0 ≤ ρ) (hρr : ρ ≤ (r / 2) / 8)
    (hScale : 4 * Real.log S.L ≤ ((r / 2) / 8) * RM)
    (hSum : ∀ y : Bp S, (∑ p : Bp S, Real.exp (-((r / 2 - 2 * ((r / 2) / 8)) * dB S y p))) ≤ c)
    (hRM : 8 * (S.L : ℝ)^2 ≤ RM) (hTrans : ∀ p : Bp S, VectorBlockTransports S V p C)
    (hC : 1 ≤ C) (hB₀ : 0 ≤ B₀) (hBβ : 0 ≤ Bβ) (hB'₀ : 0 ≤ B'₀)
    (hε : 0 ≤ ε) (hε₀ : ε ≤ β₀) (hε₁ : ε ≤ 1)
    (hWide : WideDom S (S.ef ⁻¹' ΩD)) (hU : LatticeKappa.IsGField G U)
    (X : Forms) (hα : 0 ≤ α) (hαs : 32 * (S.L : ℝ) * α ≤ 1)
    (hReg : RegCovFieldOn S (nearD S (S.ef ⁻¹' ΩD)) U X α)
    (hMove : V = AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) X))
    (J : Forms) (hγ : 0 ≤ γ) (hV : ∀ i x, V i x ∈ G.complexified)
    (hJ : ∀ i x, J i x ∈ G.lieC) (base : Bp S)
    (hJw : ∀ (p : Bp S) i x, x ∈ block[p] → spacing[p]^3 * ‖J i x‖ ≤ γ)
    (hSmall : dirichletFirstOrderCoefficient S ρ α C B₀ Bβ B'₀ c * γ ≤ 1 / 2) :
    let d : Data S N := ⟨fun _ => True, fun W => LogM (W : Mat), V, J, 1, S.ef ⁻¹' ΩD⟩
    let T := DeltaAD S hG d.inN d.log d.U d.aa d.ΩD (aC_ne S)
    let q := dirichletFirstOrderCoefficient S ρ α C B₀ Bβ B'₀ c * γ
    let B := (S.L : ℝ) ^ (4 : ℝ) * B₀ * c
    IsUnit (ckern (piF1 hG d.ΩD) (T - dirichletDeltaPi S hG d)) ∧
      ∀ (F : Forms) (M : ℝ), 0 ≤ M →
        (∀ (p : Bp S) i x, x ∈ block[p] → weight[ρ,p,base] * ‖F i x‖ ≤ spacing[p] ^ (-3 : ℝ) * M) →
        dirichletWeightedFieldNorm V ρ base (dirichletGpi S hG d F) ≤ 2 * B * M ∧
        dirichletWeightedFieldNorm V ρ base
          (dirichletGpi S hG d F - Green[hG,V,ΩD] F) ≤ (2 * q * B) * M := by
  intro d T q B
  let P := piF1 hG d.ΩD
  let D := dirichletDeltaPi S hG d
  let size := dirichletWeightedFieldNorm V ρ base
  let center (x : Fine) : Bp S := ⟨bc S.toDomSeq x, bc_mem_detB S x⟩
  have hc : 0 ≤ c := (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le).trans (hSum (center 0))
  have hq : 0 ≤ q := mul_nonneg
    (dirichletFirstOrderCoefficient_nonneg S hα (zero_le_one.trans hC) hB₀ hBβ hB'₀ hc) hγ
  have ha (p : Bp S) : 0 < spacing[p] := mul_pos (a0_pos S) (aB_pos S p)
  have hcontract (A : Forms) (hP : P A = A) : size (cinv P T (D A)) ≤ q * size A :=
    retained_dirichlet_first_order_contraction hG hPBounds hUnit hr hρ hρr hScale hSum hRM hTrans hC hB₀ hBβ hB'₀
      hε hε₀ hε₁ hWide hU X hα hαs hReg hMove J hγ hV hJ base hJw A hP
  have hρ' : ρ ≤ r / 8 := hρr.trans (by linarith)
  have hScale' : 4 * Real.log S.L ≤ (r / 8) * RM := hScale.trans
    (mul_le_mul_of_nonneg_right (by linarith) S.RMS_pos.le)
  have hSum' (p : Bp S) : (∑ z : Bp S, Real.exp (-((r - 2 * (r / 8)) * dB S p z))) ≤ c := by
    refine (Finset.sum_le_sum fun z _ => ?_).trans (hSum p)
    exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (by linarith) (dB_nonneg S p z)))
  have hBase (F : Forms) (M : ℝ) (hM : 0 ≤ M)
      (hF : ∀ (p : Bp S) i x, x ∈ block[p] → weight[ρ,p,base] * ‖F i x‖ ≤ spacing[p] ^ (-3 : ℝ) * M) :
      size (cinv P T F) ≤ B * M := by
    have hAt (p : Bp S) (x : Fine) (hx : x ∈ block[p]) (i : Fin 4) :=
      retained_vector_plain_weighted_pointwise hG hPBounds.vector hρ hρ' hScale'
        (by norm_num : |(-3 : ℝ)| ≤ 4) hB₀ p base x hx (hSum' p) F hM hF i
    apply (dirichletWeightedFieldNorm_le_iff V ρ base _).mpr
    constructor
    · intro p i x hx
      have h := (hAt p x hx i).1
      rw [show (-3 : ℝ) + 2 = -(1 : ℝ) by norm_num] at h
      have h' : weight[ρ,p,base] * ‖cinv P T F i x‖ ≤ spacing[p] ^ (-(↑(1 : ℕ)) : ℝ) * (B * M) :=
        h.trans_eq (by simp only [Nat.cast_one, B]; ring)
      simpa only [pow_one] using mul_spacing_le_of_order (ha p) 1 h'
    · intro p b i κ x hx
      have h := (hAt p x hx i).2 b κ
      rw [show (-3 : ℝ) + 1 = -(2 : ℝ) by norm_num] at h
      have h' : weight[ρ,p,base] * ‖vectorSignedDiff b (a₀ : ℂ) V κ (cinv P T F) i x‖ ≤
          spacing[p] ^ (-(↑(2 : ℕ)) : ℝ) * (B * M) :=
        h.trans_eq (by simp only [Nat.cast_ofNat, B]; ring)
      exact mul_spacing_le_of_order (ha p) 2 h'
  obtain ⟨hUD, hInverse⟩ := compressed_inverse_of_size_contraction P T D
    (piF1_idem hG d.ΩD) hUnit.2.2 size (dirichletWeightedFieldNorm_nonneg V ρ base)
    (eq_zero_of_dirichletWeightedFieldNorm_eq_zero V ρ base)
    (dirichletWeightedFieldNorm_add_le V ρ base) hq hSmall hcontract
  refine ⟨hUD, fun F M hM hF => ?_⟩
  have hf := hBase F M hM hF
  obtain ⟨hGπ, hDiff⟩ := hInverse F
  exact ⟨(hGπ.trans (mul_le_mul_of_nonneg_left hf (by norm_num))).trans_eq (by ring),
    (hDiff.trans (mul_le_mul_of_nonneg_left hf (by positivity))).trans_eq (by ring)⟩

set_option maxHeartbeats 1800000 in
-- The positive fine spacing compares the weighted field norm with the uniform norm.
/-- The actual supported perturbed inverse is the sum of the
first-order Neumann series for a small current. -/
theorem retained_dirichlet_Gpi_hasSum_of_small_current {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT S.L S.mT))} {U V : Config N (SequenceAverages.N0 S)}
    {r ρ β₀ ε B₀ Bβ B'₀ B'β c C γ α : ℝ}
    (hPBounds : PhysicalPropagatorBounds hG ΩD U V r β₀ ε B₀ Bβ B'₀ B'β)
    (hUnit : RetainedPropagatorInvertible hG ΩD V)
    (hr : 0 ≤ r) (hρ : 0 ≤ ρ) (hρr : ρ ≤ (r / 2) / 8)
    (hScale : 4 * Real.log S.L ≤ ((r / 2) / 8) * RM)
    (hSum : ∀ y : Bp S, (∑ p : Bp S, Real.exp (-((r / 2 - 2 * ((r / 2) / 8)) * dB S y p))) ≤ c)
    (hRM : 8 * (S.L : ℝ)^2 ≤ RM) (hTrans : ∀ p : Bp S, VectorBlockTransports S V p C)
    (hC : 1 ≤ C) (hB₀ : 0 ≤ B₀) (hBβ : 0 ≤ Bβ) (hB'₀ : 0 ≤ B'₀)
    (hε : 0 ≤ ε) (hε₀ : ε ≤ β₀) (hε₁ : ε ≤ 1)
    (hWide : WideDom S (S.ef ⁻¹' ΩD)) (hU : LatticeKappa.IsGField G U)
    (X : Forms) (hα : 0 ≤ α) (hαs : 32 * (S.L : ℝ) * α ≤ 1)
    (hReg : RegCovFieldOn S (nearD S (S.ef ⁻¹' ΩD)) U X α)
    (hMove : V = AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) X))
    (J : Forms) (hγ : 0 ≤ γ) (hV : ∀ i x, V i x ∈ G.complexified)
    (hJ : ∀ i x, J i x ∈ G.lieC) (base : Bp S)
    (hJw : ∀ (p : Bp S) i x, x ∈ block[p] → spacing[p]^3 * ‖J i x‖ ≤ γ)
    (hSmall : dirichletFirstOrderCoefficient S ρ α C B₀ Bβ B'₀ c * γ ≤ 1 / 2) (F : Forms) :
    let d : Data S N := ⟨fun _ => True, fun W => LogM (W : Mat), V, J, 1, S.ef ⁻¹' ΩD⟩
    HasSum (fun n : ℕ => ((Green[hG,V,ΩD] * dirichletDeltaPi S hG d)^n) (Green[hG,V,ΩD] F))
      (dirichletGpi S hG d F) := by
  intro d
  let P := piF1 hG d.ΩD
  let T := DeltaAD S hG d.inN d.log d.U d.aa d.ΩD (aC_ne S)
  let D := dirichletDeltaPi S hG d
  let q := dirichletFirstOrderCoefficient S ρ α C B₀ Bβ B'₀ c * γ
  let center : Bp S := ⟨bc S.toDomSeq 0, bc_mem_detB S 0⟩
  have hc : 0 ≤ c := (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le).trans (hSum center)
  have hq : 0 ≤ q := mul_nonneg
    (dirichletFirstOrderCoefficient_nonneg S hα (zero_le_one.trans hC) hB₀ hBβ hB'₀ hc) hγ
  have hContr := retained_dirichlet_first_order_contraction hG hPBounds hUnit hr hρ hρr hScale hSum hRM hTrans hC hB₀ hBβ hB'₀
      hε hε₀ hε₁ hWide hU X hα hαs hReg hMove J hγ hV hJ base hJw
  have hInv := (retained_dirichlet_Gpi_of_small_current hG hPBounds hUnit hr hρ hρr hScale hSum hRM hTrans hC hB₀ hBβ hB'₀
      hε hε₀ hε₁ hWide hU X hα hαs hReg hMove J hγ hV hJ base hJw hSmall).1
  refine compressed_inverse_hasSum_of_size_contraction P T D (piF1_idem hG d.ΩD) hUnit.2.2 hInv
    (dirichletWeightedFieldNorm V ρ base) (C := a₀⁻¹) (inv_nonneg.mpr (a0_pos S).le) hq
    (lt_of_le_of_lt hSmall (by norm_num)) ?_ hContr F
  intro A
  simpa only [div_eq_mul_inv, mul_comm] using norm_le_dirichletWeightedFieldNorm_div_spacing V ρ hρ base A

end

end CoreLean.WalkLocal
