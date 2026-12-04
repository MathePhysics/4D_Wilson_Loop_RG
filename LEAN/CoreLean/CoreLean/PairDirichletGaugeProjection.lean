import CoreLean.PairDirichletFirstOrderInverse
import CoreLean.SequenceSymmetry

/-! Gauge projections for the supported quadratic correction. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SmallFieldBlocks SFBounds SequenceAverages SequenceOperators
  ConcretePairing PairConcrete SequenceSymmetry
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "a₀" => SequenceAverages.a0 S
local notation "RM" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)
local notation "spacing[" y "]" => (a₀ * aB S y)
local notation "weight[" ρ "," y "," p "]" => Real.exp (ρ * dB S y p)
set_option quotPrecheck false in
local notation "block[" y "]" => Blk S.toDomSeq (S.toDomSeq.sc (y : Bp S).1) y.1
set_option quotPrecheck false in
local notation "data[" V "," J "," ΩD "]" =>
  (⟨fun _ => True, fun W => LogM (W : Mat), V, J, 1, S.ef ⁻¹' ΩD⟩ : Data S N)

/-- Remove the gradient of the supported Dirichlet gauge function. -/
def dirichletPcal {G : GaugeGroup N} (hG : G.LieInput) (d : Data S N) : Module.End ℂ Forms :=
  1 - D0L (aC S) d.U ∘ₗ dirichletGaugeFunction S hG d

/-- The transpose of the supported gauge projection, with the reversed
order of the scalar Green and remainder operators. -/
def dirichletPcalT {G : GaugeGroup N} (hG : G.LieInput) (d : Data S N) : Module.End ℂ Forms :=
  1 - D0L (aC S) d.U ∘ₗ RsD S hG d.inN d.log d.U d.aa d.ΩD ∘ₗ
    Gp S hG d.inN d.log d.U d.aa d.ΩD ∘ₗ Ds1L (aC S) d.U

theorem dirichletPcalT_transpose {G : GaugeGroup N} (hG : G.LieInput) (d : Data S N)
    (hK0 : UnitG' S hG d) (hKD : UnitMD S hG d) (A B : Forms) :
    pairForm1 (aC S) (dirichletPcalT hG d A) B =
      pairForm1 (aC S) A (dirichletPcal hG d B) := by
  let R := RsD S hG d.inN d.log d.U d.aa d.ΩD
  let F := Gp S hG d.inN d.log d.U d.aa d.ΩD
  let D := D0L (aC S) d.U
  let Ds := Ds1L (aC S) d.U
  have h : pairForm1 (aC S) (D (R (F (Ds A)))) B =
      pairForm1 (aC S) A (D (F (R (Ds B)))) := by
    calc
      _ = pairForm0 (aC S) (R (F (Ds A))) (Ds B) := D0L_transpose _ _ _ _
      _ = pairForm0 (aC S) (F (Ds A)) (R (Ds B)) := RsD_symm S hG d hK0 hKD _ _
      _ = pairForm0 (aC S) (Ds A) (F (R (Ds B))) := Gp_symm S hG d hK0 _ _
      _ = pairForm0 (aC S) (F (R (Ds B))) (Ds A) := pairForm0_symm _ _ _
      _ = pairForm1 (aC S) (D (F (R (Ds B)))) A := (D0L_transpose _ _ _ _).symm
      _ = _ := pairForm1_symm _ _ _
  change pairForm1 (aC S) (A - D (R (F (Ds A)))) B =
    pairForm1 (aC S) A (B - D (F (R (Ds B))))
  rw [map_sub, LinearMap.sub_apply, map_sub, h]

set_option maxHeartbeats 1800000 in
-- Match the weighted signed differences to the scalar divergence stencil.
/-- The forward gauge projection preserves the weighted order-minus-one
value bound on supported inputs with the weighted signed gradient bound. -/
theorem retained_dirichlet_Pcal_weighted_value {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT S.L S.mT))} {U V : Config N (SequenceAverages.N0 S)}
    {r ρ β₀ ε B₀ Bβ B'₀ B'β c C M : ℝ}
    (hP : PhysicalPropagatorBounds hG ΩD U V r β₀ ε B₀ Bβ B'₀ B'β)
    (hr : 0 ≤ r) (hρ : 0 ≤ ρ) (hρr : ρ ≤ (r / 2) / 8)
    (hScale : 4 * Real.log S.L ≤ ((r / 2) / 8) * RM)
    (hSum : ∀ y : Bp S, (∑ p : Bp S, Real.exp (-((r / 2 - 2 * ((r / 2) / 8)) * dB S y p))) ≤ c)
    (hTrans : ∀ p : Bp S, VectorBlockTransports S V p C) (hC : 1 ≤ C) (hB₀ : 0 ≤ B₀)
    (hV : ∀ i x, V i x ∈ G.complexified) (base : Bp S) (A J : Forms) (hM : 0 ≤ M)
    (hLie : ∀ i x, A i x ∈ G.lieC) (hA : dirichletWeightedFieldNorm V ρ base A ≤ M)
    (y : Bp S) (i : Fin 4) (x : Fine) (hx : x ∈ block[y]) :
    let B := (S.L : ℝ) ^ (4 : ℝ) * B₀ * c
    let K := 4 * C * (S.L : ℝ)^2 * Real.exp ((2 * (Real.log S.L / RM) + ρ) * (S.L + 4))
    weight[ρ,y,base] * spacing[y] * ‖dirichletPcal hG data[V,J,ΩD] A i x‖ ≤
      (1 + B * (1 + B) * K) * M := by
  intro B K
  let d := data[V,J,ΩD]
  let gaugeA := dirichletGaugeFunction S hG d A
  have h := (dirichletWeightedFieldNorm_le_iff V ρ base A).mp hA
  have hs (p : Bp S) : 0 < spacing[p] := mul_pos (a0_pos S) (aB_pos S p)
  have hForward (p : Bp S) (k : Fin 4) (z : Fine) (hz : z ∈ block[p]) :
      weight[ρ,p,base] * ‖Dfw (a₀ : ℂ) V k (A k) z‖ ≤ spacing[p] ^ (-2 : ℤ) * M := by
    have hGrad := h.2 p true k k z hz
    have hDiff : vectorSignedDiff true (a₀ : ℂ) V k A k z = Dfw (a₀ : ℂ) V k (A k) z := by
      rw [vectorSignedDiff_apply]
      rfl
    rw [hDiff] at hGrad
    rw [zpow_neg]
    apply (le_inv_mul_iff₀ (pow_pos (hs p) 2)).mpr
    calc
      _ = weight[ρ,p,base] * spacing[p]^2 * ‖Dfw (a₀ : ℂ) V k (A k) z‖ := by ring
      _ ≤ M := hGrad
  obtain ⟨hD, hDw⟩ :=
    retained_dirichlet_divergence_of_forward_bounds hG V base A hρ hC hM hTrans hV hLie hForward
  have hGauge := (retained_dirichlet_gauge_weighted_pointwise hG hP hr hρ hρr hScale hSum
    hB₀ y base x hx A J (by dsimp only [K]; positivity : 0 ≤ K * M) hD hDw).2 true i
  change weight[ρ,y,base] * ‖physicalScalarDifference S V true i gaugeA x‖ ≤
    spacing[y] ^ (-1 : ℤ) * (B * (1 + B) * (K * M)) at hGauge
  simp only [physicalScalarDifference_apply, ite_eq_left rfl, zpow_neg_one] at hGauge
  have hGaugeVal : weight[ρ,y,base] * spacing[y] * ‖Dfw (a₀ : ℂ) V i gaugeA x‖ ≤
      B * (1 + B) * (K * M) := by
    calc
      _ = spacing[y] * (weight[ρ,y,base] * ‖Dfw (a₀ : ℂ) V i gaugeA x‖) := by ring
      _ ≤ spacing[y] * (spacing[y]⁻¹ * (B * (1 + B) * (K * M))) :=
        mul_le_mul_of_nonneg_left hGauge (hs y).le
      _ = _ := by rw [← mul_assoc, mul_inv_cancel₀ (hs y).ne', one_mul]
  change weight[ρ,y,base] * spacing[y] * ‖A i x - Dfw (a₀ : ℂ) V i gaugeA x‖ ≤ _
  calc
    _ ≤ weight[ρ,y,base] * spacing[y] * (‖A i x‖ + ‖Dfw (a₀ : ℂ) V i gaugeA x‖) :=
      mul_le_mul_of_nonneg_left (norm_sub_le _ _) (mul_nonneg (Real.exp_pos _).le (hs y).le)
    _ = weight[ρ,y,base] * spacing[y] * ‖A i x‖ +
        weight[ρ,y,base] * spacing[y] * ‖Dfw (a₀ : ℂ) V i gaugeA x‖ := by ring
    _ ≤ M + B * (1 + B) * (K * M) := add_le_add (h.1 y i x hx) hGaugeVal
    _ = _ := by ring

local notation "Green[" hG "," V "," ΩD "]" =>
  GsD S hG (fun _ => True) (fun W => LogM (W : Mat)) V 1 (S.ef ⁻¹' ΩD) (aC_ne S)

theorem dirichletWeightedFieldNorm_of_pointwise {V : Config N (SequenceAverages.N0 S)}
    {ρ B : ℝ} {base : Bp S} {F : Forms}
    (hF : ∀ (y : Bp S) i x, x ∈ block[y] →
      (weight[ρ,y,base] * ‖F i x‖ ≤ spacing[y] ^ (-1 : ℝ) * B) ∧
      ∀ b κ, weight[ρ,y,base] * ‖vectorSignedDiff b (a₀ : ℂ) V κ F i x‖ ≤
        spacing[y] ^ (-2 : ℝ) * B) :
    dirichletWeightedFieldNorm V ρ base F ≤ B := by
  have hOrder {a w n : ℝ} (ha : 0 < a) (k : ℕ) (h : w * n ≤ a ^ (-(k : ℝ)) * B) :
      w * a^k * n ≤ B := by
    rw [Real.rpow_neg_natCast, zpow_neg, zpow_natCast] at h
    calc
      _ = a^k * (w * n) := by ring
      _ ≤ a^k * ((a^k)⁻¹ * B) := mul_le_mul_of_nonneg_left h (pow_nonneg ha.le _)
      _ = B := by rw [← mul_assoc, mul_inv_cancel₀ (pow_pos ha _).ne', one_mul]
  have hs (y : Bp S) : 0 < spacing[y] := mul_pos (a0_pos S) (aB_pos S y)
  refine (dirichletWeightedFieldNorm_le_iff V ρ base F).2 ⟨?_, ?_⟩
  · intro y i x hx
    simpa only [pow_one] using hOrder (hs y) 1 (by simpa only [Nat.cast_one] using (hF y i x hx).1)
  · intro y b i κ x hx
    exact hOrder (hs y) 2 (by simpa only [Nat.cast_ofNat] using (hF y i x hx).2 b κ)

/-- The triangle inequality for subtraction in the physical field norm. -/
theorem dirichletWeightedFieldNorm_sub_le (V : Config N (SequenceAverages.N0 S)) (ρ : ℝ)
    (base : Bp S) (A B : Forms) :
    dirichletWeightedFieldNorm V ρ base (A - B) ≤
      dirichletWeightedFieldNorm V ρ base A + dirichletWeightedFieldNorm V ρ base B := by
  have hA := (dirichletWeightedFieldNorm_le_iff V ρ base A).mp le_rfl
  have hB := (dirichletWeightedFieldNorm_le_iff V ρ base B).mp le_rfl
  have hSub (w : ℝ) (hw : 0 ≤ w) (X Y : Mat) :
      w * ‖X - Y‖ ≤ w * ‖X‖ + w * ‖Y‖ := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_sub_le X Y) hw
  refine (dirichletWeightedFieldNorm_le_iff V ρ base (A - B)).mpr ⟨?_, ?_⟩
  · intro p i x hx
    change weight[ρ,p,base] * spacing[p] * ‖A i x - B i x‖ ≤ _
    exact (hSub _ (mul_nonneg (Real.exp_pos _).le (mul_nonneg (a0_pos S).le (aB_pos S p).le))
      _ _).trans (add_le_add (hA.1 p i x hx) (hB.1 p i x hx))
  · intro p b i κ x hx
    rw [map_sub, Pi.sub_apply, Pi.sub_apply]
    exact (hSub _ (mul_nonneg (Real.exp_pos _).le (sq_nonneg _)) _ _).trans
      (add_le_add (hA.2 p b i κ x hx) (hB.2 p b i κ x hx))

set_option maxHeartbeats 3500000 in
-- The scalar divergence response enters the vector estimate with the same cutoff as the first-order vertex.
/-- The Green response to the transposed supported projection maps
order-minus-three data to the weighted value-and-gradient field norm. -/
theorem retained_dirichlet_G_PcalT_weighted {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT S.L S.mT))} {U V : Config N (SequenceAverages.N0 S)}
    {r ρ β₀ ε B₀ Bβ B'₀ B'β c C M α : ℝ}
    (hP : PhysicalPropagatorBounds hG ΩD U V r β₀ ε B₀ Bβ B'₀ B'β)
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
    (base : Bp S) (A J : Forms) (hM : 0 ≤ M)
    (hLie : ∀ i x, A i x ∈ G.lieC)
    (hA : ∀ (p : Bp S) i x, x ∈ block[p] →
      weight[ρ,p,base] * ‖A i x‖ ≤ spacing[p] ^ (-3 : ℤ) * M) :
    let B := (S.L : ℝ) ^ (4 : ℝ) * B₀ * c
    let Zβ := 2 ^ 15 * (S.L : ℝ)^2
    let Bcut := (1 + C * Zβ) * (S.L : ℝ)^2 + C^2 * (S.L : ℝ)^3
    let H := (S.L : ℝ) ^ (4 : ℝ) * (Bβ * (1 + Zβ)) * c
    let Kψ := (1 + 12 * (S.L : ℝ) * α) * (Real.exp (ρ * (8 * S.L + 2)) * Bcut * B^2 + H)
    let Cg := (S.L : ℝ) ^ (4 : ℝ) * max (768 * Bβ * (1 + Zβ)) (2 * B'₀) * c
    dirichletWeightedFieldNorm V ρ base (Green[hG,V,ΩD] (dirichletPcalT hG data[V,J,ΩD] A)) ≤
      (B + Cg * Kψ) * M := by
  intro B Zβ Bcut H Kψ Cg
  let d := data[V,J,ΩD]
  let ψ := RsD S hG d.inN d.log d.U d.aa d.ΩD
    (Gp S hG d.inN d.log d.U d.aa d.ΩD (Ds1L (a₀ : ℂ) V A))
  let G₀ := Green[hG,V,ΩD]
  let u := G₀ A
  let v := G₀ (D0L (a₀ : ℂ) V ψ)
  have hL : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
  have hRM' : 3 * (S.L : ℝ) ≤ RM := by nlinarith only [hRM, hL]
  have hc : 0 ≤ c := (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le).trans (hSum base)
  have hC₀ : 0 ≤ C := zero_le_one.trans hC
  have hKψ : 0 ≤ Kψ := by dsimp only [Kψ, H, Bcut, Zβ]; positivity
  have hρr' : ρ ≤ r / 8 := hρr.trans (by linarith)
  have hScale' : 4 * Real.log S.L ≤ (r / 8) * RM := hScale.trans
    (mul_le_mul_of_nonneg_right (by linarith) S.RMS_pos.le)
  have hSum' (p : Bp S) : (∑ q : Bp S, Real.exp (-((r - 2 * (r / 8)) * dB S p q))) ≤ c := by
    refine (Finset.sum_le_sum fun q _ => ?_).trans (hSum p)
    exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (by linarith) (dB_nonneg S p q)))
  have hψ (p : Bp S) : weight[ρ,p,base] * scalarCutoffNorm U p ε (determiningCutoff p) ψ ≤
      spacing[p] ^ (-2 : ℝ) * (Kψ * M) := by
    have hζ := determiningCutoff_holder hRM p hε hε₁
    have hScalar := retained_dirichlet_scalar_response_weighted_holder hG hP hr hρ hρr hScale hSum
      hRM hTrans hC hB₀ hBβ hε hε₀ hε₁ p base (determiningCutoff p) zero_le_one
      (show 0 ≤ Zβ by dsimp only [Zβ]; positivity) hζ 0 A (M₀ := 0) le_rfl hM
      (fun _ => (GaugeGroup.lieCSubmodule hG).zero_mem) hLie
      (fun q i hi => by simp) hA
    let F := 1 + 12 * (S.L : ℝ) * α
    let w := weight[ρ,p,base]
    have hw : 0 < w := Real.exp_pos _
    have hCompare := scalarCutoffNorm_background_le G hWide hRM' U hU X hα hαs hReg p hε₁
      (determiningCutoff p) hζ ψ
    rw [← hMove] at hCompare
    change scalarCutoffNorm U p ε (determiningCutoff p) ψ ≤
      F * scalarCutoffNorm V p ε (determiningCutoff p) ψ at hCompare
    have h' : scalarCutoffNorm V p ε (determiningCutoff p) ψ ≤
        (spacing[p] ^ (-2 : ℤ) / w) * ((Real.exp (ρ * (8 * S.L + 2)) * Bcut * B^2 + H) * M) := by
      have hs : scalarCutoffNorm V p ε (determiningCutoff p) ψ ≤
          (spacing[p] ^ (-2 : ℤ) / w) *
            (Real.exp (ρ * (8 * S.L + 2)) * Bcut * (B * 0 + B^2 * (0 + M)) + H * M) := by
        simpa only [zero_add, mul_zero, LinearMap.zero_apply, one_mul] using hScalar
      exact hs.trans_eq (by ring)
    calc
      _ ≤ w * (F * scalarCutoffNorm V p ε (determiningCutoff p) ψ) :=
        mul_le_mul_of_nonneg_left hCompare hw.le
      _ ≤ w * (F * ((spacing[p] ^ (-2 : ℤ) / w) *
          ((Real.exp (ρ * (8 * S.L + 2)) * Bcut * B^2 + H) * M))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h' (by dsimp only [F]; positivity)) hw.le
      _ = _ := by
        have hPower : spacing[p] ^ (-2 : ℝ) = spacing[p] ^ (-2 : ℤ) := by
          rw [← Real.rpow_intCast]
          norm_num
        rw [hPower]
        dsimp only [Kψ, F]
        field_simp [hw.ne']
        <;> ring
  have hUbound : dirichletWeightedFieldNorm V ρ base u ≤ B * M := by
    apply dirichletWeightedFieldNorm_of_pointwise
    intro p i x hx
    have hh := retained_vector_plain_weighted_pointwise hG hP.vector hρ hρr' hScale'
      (σ := -3) (by norm_num) hB₀ p base x hx (hSum' p) A hM
      (fun q k y hy => by simpa [← Real.rpow_intCast] using hA q k y hy) i
    rw [show (-3 : ℝ) + 2 = -1 by norm_num, show (-3 : ℝ) + 1 = -2 by norm_num] at hh
    exact ⟨hh.1.trans_eq (by dsimp only [B]; ring),
      fun b κ => (hh.2 b κ).trans_eq (by dsimp only [B]; ring)⟩
  have hVbound : dirichletWeightedFieldNorm V ρ base v ≤ Cg * (Kψ * M) := by
    apply dirichletWeightedFieldNorm_of_pointwise
    intro p i x hx
    have hh := retained_vector_scalar_gradient_weighted hG hP.vector hρ hρr' hScale' hRM
      (hε.trans hε₀) hBβ hB'₀ p base x hx (hSum' p) ψ (mul_nonneg hKψ hM) hψ i
    have hC₁ : (S.L : ℝ) ^ (4 : ℝ) * (768 * Bβ * (1 + Zβ)) * c ≤ Cg := by
      dsimp only [Cg]
      gcongr
      exact le_max_left _ _
    have hC₂ : (S.L : ℝ) ^ (4 : ℝ) * (2 * B'₀) * c ≤ Cg := by
      dsimp only [Cg]
      gcongr
      exact le_max_right _ _
    have hMul (Q a : ℝ) (ha : 0 ≤ a) (hQ : (S.L : ℝ) ^ (4 : ℝ) * Q * c ≤ Cg) :
        (S.L : ℝ) ^ (4 : ℝ) * Q * c * a * (Kψ * M) ≤ a * (Cg * (Kψ * M)) := by
      calc
        _ = a * (((S.L : ℝ) ^ (4 : ℝ) * Q * c) * (Kψ * M)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hQ (mul_nonneg hKψ hM)) ha
    have hs : 0 ≤ spacing[p] := mul_nonneg (a0_pos S).le (aB_pos S p).le
    exact ⟨hh.1.trans (hMul _ _ (Real.rpow_nonneg hs _) hC₁),
      fun b κ => (hh.2 b κ).trans (hMul _ _ (Real.rpow_nonneg hs _) hC₂)⟩
  have hSplit : G₀ (dirichletPcalT hG d A) = u - v := by
    change G₀ (A - D0L (a₀ : ℂ) V ψ) = _
    rw [map_sub]
  change dirichletWeightedFieldNorm V ρ base (G₀ (dirichletPcalT hG d A)) ≤ _
  rw [hSplit]
  exact (dirichletWeightedFieldNorm_sub_le V ρ base u v).trans
    ((add_le_add hUbound hVbound).trans_eq (by ring))

/-- The forward gauge projection preserves complexified Lie-algebra values. -/
theorem dirichletPcal_mem_lieC {G : GaugeGroup N} (hG : G.LieInput) (d : Data S N)
    (hU : ∀ i x, d.U i x ∈ G.complexified) (A : Forms)
    (hA : ∀ i x, A i x ∈ G.lieC) (i : Fin 4) (x : Fine) :
    dirichletPcal hG d A i x ∈ G.lieC := by
  let L := GaugeGroup.lieCSubmodule hG
  let f := RsD S hG d.inN d.log d.U d.aa d.ΩD (Ds1L (aC S) d.U A)
  let v := Gp S hG d.inN d.log d.U d.aa d.ΩD f
  have hv (z : Fine) : v z ∈ G.lieC := by
    have h := (Gp_supp S hG d.U d.aa d.ΩD d.inN d.log f).1
    change piF0 hG d.ΩD v = v at h
    rw [← h]
    by_cases hz : z ∈ d.ΩD
    · rw [show piF0 hG d.ΩD v z = piProj hG (v z) by simp [piF0, hz]]
      exact proj_mem hG _
    · rw [show piF0 hG d.ΩD v z = 0 by simp [piF0, hz]]
      exact L.zero_mem
  change A i x - Dfw (aC S) d.U i v x ∈ L
  exact L.sub_mem (hA i x)
    (L.smul_mem _ (L.sub_mem (GaugeGroup.Ad_mem_lieC hG (hU i x) (hv _)) (hv x)))

set_option maxHeartbeats 2400000 in
-- Use the supported Green and projection transposes to compress the source.
theorem dirichlet_G_PcalT_compress_source {G : GaugeGroup N} (hG : G.LieInput) (d : Data S N)
    (hK0 : UnitG' S hG d) (hKD : UnitMD S hG d)
    (hKG : IsUnit (CompressedInverse.ckern (piF1 hG d.ΩD)
      (DeltaAD S hG d.inN d.log d.U d.aa d.ΩD (aC_ne S))))
    (hU : ∀ i x, d.U i x ∈ G.complexified) (A : Forms) :
    let F := GsD S hG d.inN d.log d.U d.aa d.ΩD (aC_ne S)
    F (dirichletPcalT hG d (piF1 hG Set.univ A)) = F (dirichletPcalT hG d A) := by
  intro F
  let P : Module.End ℂ Forms := piF1 hG Set.univ
  have hF : ∀ B C, pairForm1 (aC S) (F B) C = pairForm1 (aC S) B (F C) :=
    GsD_symm S hG d hK0 hKD hKG
  have hFix (B : Forms) : P (dirichletPcal hG d (F B)) = dirichletPcal hG d (F B) := by
    have hFB : piF1 hG d.ΩD (F B) = F B :=
      CompressedInverse.P_cinv (piF1_idem hG d.ΩD) B
    have hLie (i : Fin 4) (x : Fine) : F B i x ∈ G.lieC := by
      rw [← hFB]
      exact QLieC.piF1_mem hG d.ΩD _ i x
    funext i x
    change piF1 hG Set.univ (dirichletPcal hG d (F B)) i x = _
    have hm := dirichletPcal_mem_lieC hG d hU (F B) hLie i x
    simp [piF1, bondsOf, RelativeAverage.piProj_self hG hm]
  apply sub_eq_zero.mp
  apply (pairForm1_nondegenerate (N := N) (n := SequenceAverages.N0 S) (a0_pos S)).1
  intro B
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero]
  simp only [hF, dirichletPcalT_transpose hG d hK0 hKD]
  rw [CriticalSequence.piF1_symm hG Set.univ, hFix]

end

end CoreLean.WalkLocal
