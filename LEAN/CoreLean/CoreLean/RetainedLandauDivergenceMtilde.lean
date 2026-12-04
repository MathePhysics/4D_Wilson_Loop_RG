import CoreLean.RetainedLandauDivergenceK

/-! The actual order-minus-three value term of the divergence-form vertex. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceOperators SFBounds SmallFieldBlocks
  PairConcrete Transports
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Scalars" => Form0 N (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "TwoForms" => Form2 N (SequenceAverages.N0 S)
local notation "RM" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)
local notation "spacing[" x "]" => vectorBlockSpacing S x
local notation "logM" => fun W : Matˣ => LogM (W : Mat)

/-- The unweighted order-minus-two local norm controls a component
evaluated at any fine site. -/
theorem landauLocalHolder_unit_site_value {ι : Type*} [Finite ι]
    (V : Config N (SequenceAverages.N0 S)) (f : ι → Scalars) {β γ : ℝ}
    (hF : landauLocalHolderNorm V (fun _ => 1) β (-2) f ≤ γ) (i : ι) (x : Fine) :
    ‖f i x‖ ≤ γ / spacing[x]^2 := by
  let y : Bp S := ⟨bc S.toDomSeq x, bc_mem_detB S x⟩
  have hx : Blocks.dinf x y.1 < S.L^S.toDomSeq.sc y.1 := by
    have h := dinf_lt_of_blk S (mem_blk_bc S x)
    exact_mod_cast h
  have he : a0 S * aB S y = spacing[x] := by unfold aB vectorBlockSpacing y; rw [sc_bc]
  simpa only [he] using (landauLocalHolder_unit_inputs V f y hF).1 i x hx

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3400000 in
-- Evaluate the local vertex estimate with the actual source and gauge bounds.
/-- The order-minus-three bound of clause (iii) for the actual local
value part of the supported divergence-form vertex. -/
theorem retained_landau_mTilde_weighted {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT S.L S.mT))} {U V : Config N (SequenceAverages.N0 S)}
    {r β₀ ε β B₀ Bβ B'₀ B'β c γ : ℝ} (hr : 0 < r) (hγ : 0 ≤ γ)
    (hProp : PhysicalPropagatorBounds hG ΩD U V r β₀ ε B₀ Bβ B'₀ B'β)
    (hScale : 4 * Real.log S.L ≤ (r / 8) * RM) (hRM : 8 * (S.L : ℝ)^2 ≤ RM)
    (hB₀ : 0 ≤ B₀) (hc : 0 ≤ c)
    (hSum : ∀ y : Bp S, (∑ p : Bp S, Real.exp (-((r / 2 - 2 * (r / 8)) * dB S y p))) ≤ c)
    (w : Bp S → ℝ) (hw : landauWeightOfRate (r / 8) w)
    (hTrans : ∀ y : Bp S, VectorBlockTransports S V y 2)
    (hV : ∀ μ x, V μ x ∈ G.complexified)
    (A : Forms) (hA : ∀ μ x, A μ x ∈ G.lieC)
    (K : TwoForms) (ψ : Scalars) (p : Forms)
    (hK : landauLocalHolderNorm V (fun _ => 1) β (-2) (fun i : Fin 4 × Fin 4 => K i.1 i.2) ≤ γ)
    (hψ : landauLocalHolderNorm V (fun _ => 1) β (-2) (fun (_ : Unit) => ψ) ≤ γ)
    (hp : landauValueNorm (fun _ => 1) (-3) p ≤ γ) :
    let J := landauDivergenceCurrent V K ψ p
    let d : Data S N := ⟨fun _ => True, logM, V, J, 1, S.ef ⁻¹' ΩD⟩
    let lam := dirichletGaugeFunction S hG d A
    let EL := (S.L : ℝ)^10 * Real.exp (r * (S.L : ℝ)^4)
    let Bg := (S.L : ℝ)^(4 : ℝ) * B₀ * c
    let LR := 8 * EL * (1 + Bg)
    let Θ := EL^3 * (1 + Bg) * (1 + LR)
    landauValueNorm w (-3) (mTilde (aC S) V K ψ p J lam) ≤
      3 * 400 * Θ * γ * landauFieldNorm V w A := by
  intro J d lam EL Bg LR Θ
  let n := landauFieldNorm V w A
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hEL : 1 ≤ EL := by
    dsimp only [EL]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hL)
      (Real.one_le_exp (by positivity))
  have hEL2 : (S.L : ℝ)^2 ≤ EL := by
    dsimp only [EL]
    exact (pow_le_pow_right₀ hL (by norm_num)).trans
      (le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity)))
  have hBg : 0 ≤ Bg := by dsimp only [Bg]; positivity
  have hLR : 0 ≤ LR := by dsimp only [LR]; positivity
  have hN : 0 ≤ n := by
    have h := landauValue_sample_le w (-1) A 0 0
    exact ((mul_nonneg (mul_nonneg (hw.1 _).le
      (Real.rpow_nonneg (vectorBlockSpacing_pos S 0).le _)) (norm_nonneg _)).trans h).trans
        (le_max_left _ _)
  have hTransport (i : Fin 4) (x : Fine) (b : Bool) (Z : Mat) :
      ‖Ad (V.val ⟨x, i, b⟩) Z‖ ≤ 2 * ‖Z‖ := by
    let y : Bp S := ⟨bc S.toDomSeq x, bc_mem_detB S x⟩
    have hx : Blocks.dinf x y.1 < S.L^S.toDomSeq.sc y.1 := by
      have h := dinf_lt_of_blk S (mem_blk_bc S x)
      exact_mod_cast h
    have hLen : ([⟨x, i, b⟩] : List (Bond (SequenceAverages.N0 S))).length ≤
        S.L^S.toDomSeq.sc y.1 := by
      simp only [List.length_singleton]
      exact pow_pos S.Lpos _
    simpa [Config.hol] using hTrans y x [⟨x, i, b⟩] (Or.inl hx) ⟨rfl, trivial⟩ hLen Z
  have hGauge := retained_landau_gauge_weighted_envelopes hG hr hProp hScale hRM hB₀ hc hSum
    w hw hTrans hV A J hA
  have hInput {u : Mat} (x z : Fine) (hz : Blocks.d1 x z ≤ 2)
      (hu : ‖u‖ ≤ γ / spacing[z]^2) : ‖u‖ ≤ EL * γ * spacing[x]⁻¹^2 := by
    have hx := vectorBlockSpacing_pos S x
    have hz' := vectorBlockSpacing_pos S z
    have hs := (landau_near_weight_spacing (by positivity : 0 ≤ r / 8) hRM w hw x z hz).2
    have ht : spacing[z]⁻¹ ≤ (S.L : ℝ) * spacing[x]⁻¹ := by
      rw [← div_eq_mul_inv]
      apply (le_div_iff₀ hx).mpr
      calc
        _ ≤ spacing[z]⁻¹ * ((S.L : ℝ) * spacing[z]) :=
          mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hz'.le)
        _ = _ := by rw [mul_left_comm, inv_mul_cancel₀ hz'.ne', mul_one]
    calc
      _ ≤ γ / spacing[z]^2 := hu
      _ = γ * spacing[z]⁻¹^2 := by rw [div_eq_mul_inv, inv_pow]
      _ ≤ γ * ((S.L : ℝ) * spacing[x]⁻¹)^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_nonneg.mpr hz'.le) ht _) hγ
      _ = (S.L : ℝ)^2 * γ * spacing[x]⁻¹^2 := by rw [mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hEL2 hγ) (sq_nonneg _)
  refine landauMtilde_weighted_of_envelopes V K ψ p lam w hw.1 hEL hBg hLR hγ hN hTransport ?_
  intro x
  have hx := vectorBlockSpacing_pos S x
  have hwx : 0 < landauSiteWeight w x := hw.1 _
  have hF : 0 ≤ Bg * LR * n := by positivity
  have he : Bg * LR * n ≤ EL * Bg * LR * n := by
    have h := le_mul_of_one_le_left hF hEL
    exact h.trans_eq (by ring)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i
    have h := (landauValue_sample_le (fun _ => 1) (-3) p i x).trans hp
    change 1 * spacing[x]^(-(-3 : ℝ)) * ‖p i x‖ ≤ γ at h
    rw [one_mul, neg_neg, show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast] at h
    have hPow := pow_pos hx 3
    have hh := (le_inv_mul_iff₀ hPow).mpr h
    rw [← inv_pow] at hh
    calc
      _ ≤ spacing[x]⁻¹^3 * γ := hh
      _ = γ * spacing[x]⁻¹^3 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hγ hEL)
        (pow_nonneg (inv_nonneg.mpr hx.le) _)
  · intro ν μ
    exact ⟨hInput x x (by rw [d1_self]; norm_num)
      (landauLocalHolder_unit_site_value V _ hK (ν, μ) x),
      hInput x (x - unit _ ν) ((d1_sub_unit_le x ν).trans (by norm_num))
        (landauLocalHolder_unit_site_value V _ hK (ν, μ) (x - unit _ ν))⟩
  · intro μ
    exact ⟨hInput x x (by rw [d1_self]; norm_num)
      (landauLocalHolder_unit_site_value V _ hψ () x),
      hInput x (x + unit _ μ) ((d1_add_unit_le x μ).trans (by norm_num))
        (landauLocalHolder_unit_site_value V _ hψ () (x + unit _ μ))⟩
  · exact (le_div_iff₀ hwx).mpr (by
      rw [mul_comm]
      exact ((hGauge x).2.2.1).trans he)
  · intro i
    have hGrad (b : Bool) : ‖physicalScalarDifference S V b i lam x‖ ≤
        EL * Bg * LR * n / landauSiteWeight w x * spacing[x]⁻¹ := by
      rw [← div_eq_mul_inv]
      apply (le_div_iff₀ hx).mpr
      apply (le_div_iff₀ hwx).mpr
      calc
        _ = landauSiteWeight w x * spacing[x] * ‖physicalScalarDifference S V b i lam x‖ := by ring
        _ ≤ _ := ((hGauge x).2.2.2.1 b i).trans he
    exact ⟨by simpa only [physicalScalarDifference_apply, ite_true] using hGrad true,
      by simpa only [physicalScalarDifference_apply, Bool.false_eq_true, ite_false] using hGrad false⟩

end

end CoreLean.WalkLocal
