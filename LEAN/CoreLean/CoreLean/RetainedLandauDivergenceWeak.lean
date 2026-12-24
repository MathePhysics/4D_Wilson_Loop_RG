module

public import CoreLean.RetainedLandauDivergenceCurvature
public import CoreLean.RetainedLandauDivergenceLap
public import CoreLean.RetainedLandauDivergenceMtilde
public import CoreLean.RetainedLandauDivergenceWeakLie
public import CoreLean.RetainedLandauDivergenceWeakSizes

@[expose] public section

/-! Quantitative weak sources from the manuscript's fields and wide-domain bounds. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceOperators SequenceSymmetry SFBounds SmallFieldBlocks
  PairConcrete Transports LatticePaths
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
-- Transfer the weighted gauge and source data to the two-site neighborhood of each vertex.
/-- The actual two weak sources of the supported Landau vertex satisfy
the local orders needed for the scalar response. Only the order-minus-four
source is compressed, since the Green inverse already uses that compression. -/
theorem retained_landau_weak_sources_weighted_positive {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT S.L S.mT))} {U V : Config N (SequenceAverages.N0 S)}
    {r β₀ ε β B₀ Bβ B'₀ B'β c γ : ℝ} (hr : 0 < r) (hγ : 0 ≤ γ)
    (hProp : PhysicalPropagatorBounds hG ΩD U V r β₀ ε B₀ Bβ B'₀ B'β)
    (hUnit : RetainedPropagatorInvertible hG ΩD V)
    (hScale : 4 * Real.log S.L ≤ (r / 8) * RM) (hRM : 8 * (S.L : ℝ)^2 ≤ RM)
    (hB₀ : 0 ≤ B₀) (hc : 0 ≤ c)
    (hSum : ∀ y : Bp S, (∑ p : Bp S, Real.exp (-((r / 2 - 2 * (r / 8)) * dB S y p))) ≤ c)
    (w : Bp S → ℝ) (hw : landauWeightOfRate (r / 8) w)
    (hTrans : ∀ y, VectorBlockTransports S V y 2)
    (hV : ∀ μ x, V μ x ∈ G.complexified)
    (hQ : ∀ f : Scalars, piF0 hG (S.ef ⁻¹' ΩD) f = f →
      piB S hG (S.ef ⁻¹' ΩD) (Qpseq S (fun _ => True) logM V f) = Qpseq S (fun _ => True) logM V f)
    (hPlaq : ∀ j, 0 < j → j ≤ S.k → PlaqBound V (S.toDomSeq.Ω j) ((1 / 4 : ℝ) * (a0 S / sp S.L S.k j)^2))
    (A : Forms) (hA : ∀ μ x, A μ x ∈ G.lieC)
    (K : TwoForms) (ψ : Scalars) (p : Forms)
    (hKLie : ∀ μ ν x, K μ ν x ∈ G.lieC) (hψLie : ∀ x, ψ x ∈ G.lieC)
    (hpLie : ∀ μ x, p μ x ∈ G.lieC)
    (hK : landauLocalHolderNorm V (fun _ => 1) β (-2) (fun i : Fin 4 × Fin 4 => K i.1 i.2) ≤ γ)
    (hψ : landauLocalHolderNorm V (fun _ => 1) β (-2) (fun (_ : Unit) => ψ) ≤ γ)
    (hp : landauValueNorm (fun _ => 1) (-3) p ≤ γ) :
    let J := landauDivergenceCurrent V K ψ p
    let d : Data S N := ⟨fun _ => True, logM, V, J, 1, S.ef ⁻¹' ΩD⟩
    let lam := dirichletGaugeFunction S hG d A
    let k₀ := k0V (aC S) V A lam K ψ p
    let k₁ := kV (aC S) V A lam K ψ p
    let EL := (S.L : ℝ)^10 * Real.exp (r * (S.L : ℝ)^4)
    let Bg := (S.L : ℝ)^(4 : ℝ) * B₀ * c
    let LR := 8 * EL * (1 + Bg)
    let Θ := EL^3 * (1 + Bg) * (1 + LR)
    let M := 3 * 400 * (Θ * γ) * landauFieldNorm V w A
    (∀ i x, k₁ i x ∈ G.lieC) ∧
    landauValueNorm w (-3) k₁ ≤ M ∧
    landauValueNorm w (-4) (fun (_ : Unit) => piF0 hG d.ΩD k₀) ≤ M := by
  intro J d lam k₀ k₁ EL Bg LR Θ M
  let n := landauFieldNorm V w A
  let ρ := r / 8
  have hρ : 0 ≤ ρ := by dsimp only [ρ]; positivity
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hL3 : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
  have hEL : 1 ≤ EL := by
    dsimp only [EL]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hL) (Real.one_le_exp (by positivity))
  have hBg : 0 ≤ Bg := by dsimp only [Bg]; positivity
  have hLR : 0 ≤ LR := by dsimp only [LR]; positivity
  have hN : 0 ≤ n := by
    have h := landauValue_sample_le w (-1) A 0 0
    exact ((mul_nonneg (mul_nonneg (hw.1 _).le
      (Real.rpow_nonneg (vectorBlockSpacing_pos S 0).le _)) (norm_nonneg _)).trans h).trans
        (le_max_left _ _)
  have hPower : (8 : ℝ) * (S.L : ℝ)^2 ≤ (S.L : ℝ)^10 := by
    rw [show 10 = 8 + 2 by norm_num, pow_add]
    have h2 : (S.L : ℝ)^2 ≤ (S.L : ℝ)^8 := pow_le_pow_right₀ hL (by norm_num)
    exact mul_le_mul_of_nonneg_right (by nlinarith only [h2, hL3, sq_nonneg ((S.L : ℝ) - 3)]) (sq_nonneg _)
  have hEL2 : 8 * (S.L : ℝ)^2 ≤ EL :=
    hPower.trans (le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity)))
  have hE : 2 * (S.L : ℝ)^2 * Real.exp (6 * ρ) ≤ EL := by
    dsimp only [EL]
    have hRate : 6 * ρ ≤ r * (S.L : ℝ)^4 := by
      have hm : (1 : ℝ) ≤ (S.L : ℝ)^4 := one_le_pow₀ hL
      dsimp only [ρ]
      linarith only [hr, mul_le_mul_of_nonneg_left hm hr.le]
    exact mul_le_mul ((by linarith only [sq_nonneg (S.L : ℝ)] :
      2 * (S.L : ℝ)^2 ≤ 8 * (S.L : ℝ)^2).trans hPower)
      (Real.exp_le_exp.mpr hRate) (Real.exp_pos _).le (by positivity)
  have hTransfer (k : ℕ) (hk : k ≤ 2) (x z : Fine) (hz : Blocks.d1 x z ≤ 2)
      {u m : ℝ} (hu : 0 ≤ u)
      (hm : landauSiteWeight w z * spacing[z]^k * u ≤ m) :
      u ≤ ((EL / 2) * (m / landauSiteWeight w x)) * spacing[x]⁻¹^k := by
    obtain ⟨hWt, hSp⟩ := landau_near_weight_spacing hρ hRM w hw x z hz
    have hEL' : Real.exp (6 * ρ) * (S.L : ℝ)^k ≤ EL / 2 := by
      have h := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL hk) (Real.exp_pos (6 * ρ)).le
      nlinarith only [h, hE]
    have hX := vectorBlockSpacing_pos S x
    have hZ := vectorBlockSpacing_pos S z
    have hwx : 0 < landauSiteWeight w x := hw.1 _
    have hwz : 0 < landauSiteWeight w z := hw.1 _
    have hsum :
        landauSiteWeight w x * spacing[x]^k * u ≤ (EL / 2) * m := by
      calc
        _ ≤ (Real.exp (6 * ρ) * landauSiteWeight w z) * ((S.L : ℝ) * spacing[z])^k * u := by
          refine mul_le_mul_of_nonneg_right ?_ hu
          exact mul_le_mul hWt (pow_le_pow_left₀ hX.le hSp _) (pow_nonneg hX.le _)
            (mul_nonneg (Real.exp_pos _).le hwz.le)
        _ = (Real.exp (6 * ρ) * (S.L : ℝ)^k) * (landauSiteWeight w z * spacing[z]^k * u) := by
          rw [mul_pow]; ring
        _ ≤ (EL / 2) * (landauSiteWeight w z * spacing[z]^k * u) :=
          mul_le_mul_of_nonneg_right hEL' (mul_nonneg (mul_nonneg hwz.le (pow_nonneg hZ.le _)) hu)
        _ ≤ _ := mul_le_mul_of_nonneg_left hm (by positivity)
    calc
      _ ≤ (EL / 2) * m / (landauSiteWeight w x * spacing[x]^k) :=
        (le_div_iff₀ (mul_pos hwx (pow_pos hX _))).mpr (by
          exact (le_of_eq (by ring)).trans hsum)
      _ = _ := by rw [div_eq_mul_inv, mul_inv, inv_pow, div_eq_mul_inv]; ring
  have hInput {u : Mat} (x z : Fine) (hz : Blocks.d1 x z ≤ 2)
      (hu : ‖u‖ ≤ γ / spacing[z]^2) : ‖u‖ ≤ EL * γ * spacing[x]⁻¹^2 := by
    have hx := vectorBlockSpacing_pos S x
    have hz' := vectorBlockSpacing_pos S z
    have hs := (landau_near_weight_spacing hρ hRM w hw x z hz).2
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
      _ ≤ _ := by
        have hP : (S.L : ℝ)^2 ≤ EL :=
          (le_mul_of_one_le_left (sq_nonneg (S.L : ℝ)) (by norm_num : (1 : ℝ) ≤ 8)).trans hEL2
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hP hγ) (sq_nonneg _)
  have hTr (i : Fin 4) (x : Fine) (b : Bool) (X : Mat) :
      ‖Ad (V.val ⟨x, i, b⟩) X‖ ≤ 2 * ‖X‖ := by
    let y : Bp S := ⟨bc S.toDomSeq x, bc_mem_detB S x⟩
    have hx : Blocks.dinf x y.1 < S.L^S.toDomSeq.sc y.1 := by
      have h := dinf_lt_of_blk S (mem_blk_bc S x)
      exact_mod_cast h
    have hLen : ([⟨x, i, b⟩] : List (Bond (SequenceAverages.N0 S))).length ≤
        S.L^S.toDomSeq.sc y.1 := by
      simp only [List.length_singleton]
      exact pow_pos S.Lpos _
    simpa [Config.hol] using hTrans y x [⟨x, i, b⟩] (Or.inl hx) ⟨rfl, trivial⟩ hLen X
  have hTr' (μ : Fin 4) (x : Fine) (Z : Mat) :
      ‖Ad (V μ x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (V μ x)⁻¹ Z‖ ≤ 2 * ‖Z‖ := by
    constructor
    · exact hTr μ x true Z
    · let e : Fine := unit (SequenceAverages.N0 S) μ
      have he : V.val ⟨x + e, μ, false⟩ = (V μ x)⁻¹ := by
        change (V μ (x + e - e))⁻¹ = (V μ x)⁻¹
        rw [add_sub_cancel_right]
      have h := hTr μ (x + e) false Z
      rw [he] at h
      exact h
  have hGauge := retained_landau_gauge_weighted_envelopes hG hr hProp hScale hRM hB₀ hc hSum
    w hw hTrans hV A J hA
  have hlamLie (x : Fine) : lam x ∈ G.lieC := by
    have h := congrFun (dirichletGaugeFunction_supported hG d A) x
    change d.ΩD.indicator (fun z => piProj hG (lam z)) x = lam x at h
    by_cases hx : x ∈ d.ΩD
    · rw [Set.indicator_of_mem hx] at h
      exact h ▸ proj_mem hG (lam x)
    · rw [Set.indicator_of_notMem hx] at h
      exact h ▸ (G.lieCSubmodule hG).zero_mem
  obtain ⟨hk₀Lie, hk₁Lie⟩ := retained_landau_weak_sources_mem_lieC hG V hV A lam K ψ p hA
    hlamLie hKLie hψLie hpLie
  let P (x : Fine) := EL * γ * spacing[x]⁻¹^3
  let Kb (x : Fine) := EL * γ * spacing[x]⁻¹^2
  let Z (x : Fine) := n / landauSiteWeight w x
  let ΛA (x : Fine) := EL * Z x * spacing[x]⁻¹
  let Λ₀ (x : Fine) := EL * Bg * LR * Z x
  let Λ₁ (x : Fine) := Λ₀ x * spacing[x]⁻¹
  let ΛdA (x : Fine) := EL * Z x * spacing[x]⁻¹^2
  let ΛR (x : Fine) := EL * LR * Z x * spacing[x]⁻¹^2
  let Φ (x : Fine) := EL * spacing[x]⁻¹^2
  have hX (x : Fine) : 0 ≤ spacing[x]⁻¹ := inv_nonneg.mpr (vectorBlockSpacing_pos S x).le
  have hZ (x : Fine) : 0 ≤ Z x := div_nonneg hN (hw.1 _).le
  have hHalf : EL / 2 ≤ EL := by linarith only [hEL]
  have hSelf (x : Fine) : Blocks.d1 x x ≤ 2 := by rw [d1_self]; norm_num
  have hPlus (x : Fine) (i : Fin 4) : Blocks.d1 x (x + unit _ i) ≤ 2 :=
    (d1_add_unit_le x i).trans (by norm_num)
  have hMinus (x : Fine) (i : Fin 4) : Blocks.d1 x (x - unit _ i) ≤ 2 :=
    (d1_sub_unit_le x i).trans (by norm_num)
  have hNear (x z : Fine) (h : near1 x z) : Blocks.d1 x z ≤ 2 := by
    rcases h with rfl | ⟨i, rfl | rfl⟩
    · exact hSelf _
    · exact hPlus x i
    · exact hMinus x i
  have hPlus₂ (x : Fine) (i j : Fin 4) : Blocks.d1 x (x + unit _ i + unit _ j) ≤ 2 :=
    (d1_triangle _ (x + unit _ i) _).trans
      (Nat.add_le_add (d1_add_unit_le x i) (d1_add_unit_le (x + unit _ i) j))
  have hMinus₂ (x : Fine) (i j : Fin 4) : Blocks.d1 x (x - unit _ i - unit _ j) ≤ 2 :=
    (d1_triangle _ (x - unit _ i) _).trans
      (Nat.add_le_add (d1_sub_unit_le x i) (d1_sub_unit_le (x - unit _ i) j))
  have hTransfer' (k : ℕ) (hk : k ≤ 2) (x z : Fine) (hz : Blocks.d1 x z ≤ 2)
      {u B : ℝ} (hu : 0 ≤ u) (hB : 0 ≤ B)
      (hm : landauSiteWeight w z * spacing[z]^k * u ≤ B * n) :
      u ≤ EL * B * Z x * spacing[x]⁻¹^k := by
    refine (hTransfer k hk x z hz hu hm).trans ?_
    calc
      _ = (EL / 2) * (B * Z x * spacing[x]⁻¹^k) := by
        dsimp only [Z]; simp only [div_eq_mul_inv]; ring
      _ ≤ EL * (B * Z x * spacing[x]⁻¹^k) :=
        mul_le_mul_of_nonneg_right hHalf
          (mul_nonneg (mul_nonneg hB (hZ x)) (pow_nonneg (hX x) _))
      _ = _ := by ring
  have hP (x : Fine) (i : Fin 4) : ‖p i x‖ ≤ P x := by
    have h := (landauValue_sample_le (fun _ : Bp S => 1) (-3) p i x).trans hp
    rw [show -(-3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast] at h
    change 1 * spacing[x]^3 * ‖p i x‖ ≤ γ at h
    rw [one_mul] at h
    have hv := (le_inv_mul_iff₀ (pow_pos (vectorBlockSpacing_pos S x) 3)).mpr h
    rw [← inv_pow] at hv
    exact hv.trans (by
      dsimp only [P]
      rw [mul_comm (spacing[x]⁻¹^3) γ]
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hγ hEL) (pow_nonneg (hX x) 3))
  have hAval (x z : Fine) (hz : Blocks.d1 x z ≤ 2) (i : Fin 4) : ‖A i z‖ ≤ ΛA x := by
    have h : landauSiteWeight w z * spacing[z]^(-(-1 : ℝ)) * ‖A i z‖ ≤ n :=
      (landauValue_sample_le w (-1) A i z).trans (le_max_left _ _)
    rw [neg_neg, Real.rpow_one] at h
    have he : landauSiteWeight w z * spacing[z]^1 * ‖A i z‖ ≤ 1 * n := by
      simpa only [pow_one, one_mul] using h
    simpa only [ΛA, pow_one, mul_one] using
      hTransfer' 1 (by norm_num) x z hz (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1) he
  have hDfwA (i j : Fin 4) (z : Fine) :
      landauSiteWeight w z * spacing[z]^2 * ‖Dfw (aC S) V i (A j) z‖ ≤ n := by
    have h : landauSiteWeight w z * spacing[z]^(-(-2 : ℝ)) * ‖Dfw (aC S) V i (A j) z‖ ≤ n :=
      (landauValue_sample_le w (-2)
      (fun q : Fin 4 × Fin 4 => Dfw (aC S) V q.1 (A q.2)) (i, j) z).trans (le_max_right _ _)
    rw [show -(-2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast] at h
    exact h
  have hGradA (x : Fine) (i j : Fin 4) :
      ‖Dfw (aC S) V i (A j) x‖ ≤ ΛdA x ∧ ‖Dbw (aC S) V i (A j) x‖ ≤ ΛdA x := by
    constructor
    · simpa only [ΛdA, mul_one] using hTransfer' 2 le_rfl x x (hSelf x) (norm_nonneg _)
        (by norm_num : (0 : ℝ) ≤ 1) (by rw [one_mul]; exact hDfwA i j x)
    · rw [Dbw_eq_neg_Ad_Dfw, norm_neg]
      let z := x - unit _ i
      refine (hTr i x false (Dfw (aC S) V i (A j) z)).trans ?_
      have h := hTransfer 2 le_rfl x z (hMinus x i) (norm_nonneg _) (hDfwA i j z)
      exact (mul_le_mul_of_nonneg_left h (by norm_num)).trans_eq (by dsimp only [ΛdA, Z]; ring)
  have hlamVal (x z : Fine) (hz : Blocks.d1 x z ≤ 2) : ‖lam z‖ ≤ Λ₀ x := by
    have hv : landauSiteWeight w z * spacing[z]^0 * ‖lam z‖ ≤ (Bg * LR) * n := by
      simpa only [pow_zero, mul_one] using (hGauge z).2.2.1
    exact (hTransfer' 0 (by norm_num) x z hz (norm_nonneg _) (mul_nonneg hBg hLR) hv).trans_eq
      (by dsimp only [Λ₀]; rw [pow_zero, mul_one, mul_assoc EL Bg LR])
  have hlamGrad (x z : Fine) (hz : Blocks.d1 x z ≤ 2) (b : Bool) (i : Fin 4) :
      ‖physicalScalarDifference S V b i lam z‖ ≤ Λ₁ x := by
    have hv : landauSiteWeight w z * spacing[z]^1 * ‖physicalScalarDifference S V b i lam z‖ ≤
        (Bg * LR) * n := by simpa only [pow_one] using (hGauge z).2.2.2.1 b i
    exact (hTransfer' 1 (by norm_num) x z hz (norm_nonneg _) (mul_nonneg hBg hLR) hv).trans_eq
      (by dsimp only [Λ₁, Λ₀]; rw [pow_one, mul_assoc EL Bg LR])
  have hCurvature (x : Fine) (i j : Fin 4) :
      ‖D1 (aC S) V (D0 (aC S) V lam) i j x‖ ≤ Φ x * Λ₀ x := by
    refine (retained_landau_vertex_curvature_positive hRM hPlaq hTr' lam x i j).1.trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_right hEL2 (sq_nonneg _))
      (hlamVal x _ (hPlus₂ x i j)) (norm_nonneg _)
      (mul_nonneg (by linarith only [hEL]) (sq_nonneg _))
  have hTorsion (x : Fine) (i j : Fin 4) (f : Scalars) :
      ‖kappaT (aC S) V i j f x‖ ≤ Φ x * ‖f (x - unit _ i - unit _ j)‖ :=
    (retained_landau_vertex_curvature_positive hRM hPlaq hTr' f x i j).2.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hEL2 (sq_nonneg _)) (norm_nonneg _))
  have hEnv (x : Fine) (lapSize : ℝ) (hLap : ‖Lap (aC S) V lam x‖ ≤ lapSize) :
      VWHyp (aC S) V A lam K ψ p x (P x) (Kb x) (Kb x) (ΛA x) (Λ₀ x) (Λ₁ x)
        (ΛdA x) lapSize (Φ x) := by
    refine ⟨hP x, ?_, ?_, ?_, ?_, ?_, hGradA x, hLap, hCurvature x, hTorsion x, ?_, hTr'⟩
    · intro i j z hz
      exact hInput x z (hNear x z hz) (landauLocalHolder_unit_site_value V _ hK (i, j) z)
    · intro z hz
      exact hInput x z (hNear x z hz) (landauLocalHolder_unit_site_value V _ hψ () z)
    · intro i z hz
      exact hAval x z (hNear x z hz) i
    · intro z hz
      exact hlamVal x z (hNear x z hz)
    · intro i z hz
      exact ⟨by simpa only [physicalScalarDifference_apply, ite_true] using
          hlamGrad x z (hNear x z hz) true i,
        by simpa only [physicalScalarDifference_apply, Bool.false_eq_true, ite_false] using
          hlamGrad x z (hNear x z hz) false i⟩
    · intro i j
      refine ⟨hlamVal x _ (hMinus₂ x i j), fun m k => ?_⟩
      exact hInput x _ (hMinus₂ x i j) (landauLocalHolder_unit_site_value V _ hK (m, k) _)
  have hLap (x : Fine) (hx : x ∈ d.ΩD) : ‖Lap (aC S) V lam x‖ ≤ ΛR x := by
    have he : Lap (aC S) V lam x = RsD S hG d.inN d.log V 1 d.ΩD (Ds1L (aC S) V A) x :=
      dirichletGaugeFunction_lap_on_domain hG d hUnit.1 hUnit.2.1 hQ hV A x hx
    rw [he]
    exact hTransfer' 2 le_rfl x x (hSelf x) (norm_nonneg _) hLR (hGauge x).2.1
  refine ⟨hk₁Lie, ?_⟩
  have h := retained_landau_weak_source_sizes_of_envelopes hG d.ΩD V A K ψ p lam w hw.1 hEL hBg hLR
    hγ hN (fun x => ⟨ΛdA x, ‖Lap (aC S) V lam x‖, Φ x, hEnv x _ le_rfl⟩)
    (fun x hx => hEnv x _ (hLap x hx)) (fun x _ => hk₀Lie x)
  simpa only [M, Θ, n, mul_assoc] using h

/-- The weak source estimates under the original whole-sequence plaquette assumption. -/
theorem retained_landau_weak_sources_weighted {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT S.L S.mT))} {U V : Config N (SequenceAverages.N0 S)}
    {r β₀ ε β B₀ Bβ B'₀ B'β c γ : ℝ} (hr : 0 < r) (hγ : 0 ≤ γ)
    (hProp : PhysicalPropagatorBounds hG ΩD U V r β₀ ε B₀ Bβ B'₀ B'β)
    (hUnit : RetainedPropagatorInvertible hG ΩD V)
    (hScale : 4 * Real.log S.L ≤ (r / 8) * RM) (hRM : 8 * (S.L : ℝ)^2 ≤ RM)
    (hB₀ : 0 ≤ B₀) (hc : 0 ≤ c)
    (hSum : ∀ y : Bp S, (∑ p : Bp S, Real.exp (-((r / 2 - 2 * (r / 8)) * dB S y p))) ≤ c)
    (w : Bp S → ℝ) (hw : landauWeightOfRate (r / 8) w)
    (hTrans : ∀ y, VectorBlockTransports S V y 2)
    (hV : ∀ μ x, V μ x ∈ G.complexified)
    (hQ : ∀ f : Scalars, piF0 hG (S.ef ⁻¹' ΩD) f = f →
      piB S hG (S.ef ⁻¹' ΩD) (Qpseq S (fun _ => True) logM V f) = Qpseq S (fun _ => True) logM V f)
    (hPlaq : ∀ j ≤ S.k, PlaqBound V (S.toDomSeq.Ω j) ((1 / 4 : ℝ) * (a0 S / sp S.L S.k j)^2))
    (A : Forms) (hA : ∀ μ x, A μ x ∈ G.lieC)
    (K : TwoForms) (ψ : Scalars) (p : Forms)
    (hKLie : ∀ μ ν x, K μ ν x ∈ G.lieC) (hψLie : ∀ x, ψ x ∈ G.lieC)
    (hpLie : ∀ μ x, p μ x ∈ G.lieC)
    (hK : landauLocalHolderNorm V (fun _ => 1) β (-2) (fun i : Fin 4 × Fin 4 => K i.1 i.2) ≤ γ)
    (hψ : landauLocalHolderNorm V (fun _ => 1) β (-2) (fun (_ : Unit) => ψ) ≤ γ)
    (hp : landauValueNorm (fun _ => 1) (-3) p ≤ γ) :
    let J := landauDivergenceCurrent V K ψ p
    let d : Data S N := ⟨fun _ => True, logM, V, J, 1, S.ef ⁻¹' ΩD⟩
    let lam := dirichletGaugeFunction S hG d A
    let k₀ := k0V (aC S) V A lam K ψ p
    let k₁ := kV (aC S) V A lam K ψ p
    let EL := (S.L : ℝ)^10 * Real.exp (r * (S.L : ℝ)^4)
    let Bg := (S.L : ℝ)^(4 : ℝ) * B₀ * c
    let LR := 8 * EL * (1 + Bg)
    let Θ := EL^3 * (1 + Bg) * (1 + LR)
    let M := 3 * 400 * (Θ * γ) * landauFieldNorm V w A
    (∀ i x, k₁ i x ∈ G.lieC) ∧
    landauValueNorm w (-3) k₁ ≤ M ∧
    landauValueNorm w (-4) (fun (_ : Unit) => piF0 hG d.ΩD k₀) ≤ M :=
  retained_landau_weak_sources_weighted_positive hG hr hγ hProp hUnit hScale hRM hB₀ hc hSum
    w hw hTrans hV hQ (fun j _ hj => hPlaq j hj) A hA K ψ p hKLie hψLie hpLie hK hψ hp

end

end CoreLean.WalkLocal
