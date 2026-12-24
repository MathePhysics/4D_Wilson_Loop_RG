module

public import CoreLean.RetainedConstraintRemainderDerivative
public import CoreLean.RelativeAverageKernelsRemainder

@[expose] public section

/-! Physical derivative kernels of the nonlinear layer remainder. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceIndex PairConcrete
  RelativeAverage RegularAverages MultiscaleAverages BoxGeometry
  AxialStraightLattice BlockFormDirichlet BlockFormDirichlet.LayerBump
  SFBounds LatticePaths AverageHolo
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "logUnit" => (fun U : GLN => LogM (U : Mat))
local notation "Nₗ[" S "]" => nn (hS S) (SeqDom.mT S) (SeqDom.k S)

theorem constraintLayerFirst_top (U : Cfg) (c : LBond S) (B : Forms) :
    layerLineFirst S U B c.scale c.val.2.2 (layerChartBase S c c.scale) =
      RemainderLink.Lseq S (fun _ => True) logUnit U c B := by
  have hBase := crd_ef S c.property.1 (initialFine_inLat S c)
  rw [ef_initialFine] at hBase
  change crd S c.scale c.val.2.1 = layerChartBase S c c.scale at hBase
  rw [RemainderLink.Lseq_apply, RemainderLink.ac_eq, Qseq_apply]
  change _ = ((↑(2 * hS S + 1) : ℂ) ^ c.scale * aC S) •
    Qcomp (hS S) S.mT S.k (fun _ => True) logUnit U c.scale B
      c.val.2.2 (crd S c.scale c.val.2.1)
  rw [hBase]
  simp only [layerLineFirst, Pi.smul_apply, map_smul, smul_smul]

private theorem constraintLayerFirst_single_le (U : Cfg) (c : LBond S)
    (i : Fin 4) (x : Fine) (Z : Mat) :
    ell1 (hS S) c.scale c.val.2.2 0
      (fun v ν => ‖layerLineFirst S U (sgl S i x Z) 0 ν
        (img (hS S) (layerChartBase S c 0) 0 v)‖) ≤
      if (x,i) ∈ layerAverageSupport S c then a0 S * ‖Z‖ else 0 := by
  let F := sgl S i x Z
  let base := layerChartBase S c
  let y₀ := initialFine S c
  have hBase₀ : base 0 = y₀ := baseOf_zero S (initialFine_inLat S c)
  have hq := rowIndex_mem S c
  change (c.scale, y₀, c.val.2.2) ∈ QB S at hq
  have hSum := ell1_le_Bq S hq (fun ν z => ‖(aC S • F) ν z‖)
    (fun _ _ => norm_nonneg _)
  have hF (b : Fine × Fin 4) : ‖(aC S • F) b.2 b.1‖ =
      if b = (x, i) then a0 S * ‖Z‖ else 0 := by
    obtain ⟨z, k⟩ := b
    by_cases hk : k = i <;> by_cases hz : z = x <;>
      simp [F, sgl, hk, hz, norm_smul, aC, Complex.norm_real, abs_of_pos (a0_pos S)]
  have hs : (∑ b ∈ Bq S c.scale y₀ c.val.2.2, ‖(aC S • F) b.2 b.1‖) =
      if (x,i) ∈ layerAverageSupport S c then a0 S * ‖Z‖ else 0 := by
    rw [Finset.sum_congr rfl (fun b _ => hF b), Finset.sum_ite_eq']
    rfl
  have hImg (z : Fin 4 → ℤ) : img (hS S) (base 0) 0 z = y₀ +
      fun σ => (z σ : ZMod (SequenceAverages.N0 S)) := by rw [hBase₀, img_zero]
  change ell1 (hS S) c.scale c.val.2.2 0
    (fun v ν => ‖layerLineFirst S U F 0 ν (img (hS S) (base 0) 0 v)‖) ≤ _
  simp only [layerLineFirst, pow_zero, one_smul, Qcomp_zero, LinearMap.id_apply, hImg]
  exact hSum.trans_eq hs

-- Transfer the physical first variation into the two multiscale kernel
-- estimates with a single common cutoff.
/-- The derivative has a local supremum bound and a single-bond kernel
bound, with the exact fine-to-layer volume factor. -/
theorem constraintRemainder_row_kernel (h : ℕ) (hh : 1 ≤ h) :
    ∃ ε C_R C_K : ℝ, 0 < ε ∧ 0 ≤ C_R ∧ 0 ≤ C_K ∧ ∀ (S : SeqDom), hS S = h →
      ∀ (U : Config N (SequenceAverages.N0 S)) (c : LBond S),
      (∀ l, 4 * hS S + 4 ≤ Nₗ[S] l) →
      ∀ e : ℝ, 0 ≤ e → e ≤ ε → LayerAverageLevelData S U c e →
      ∀ (A : Form1 N (SequenceAverages.N0 S)) (t : ℝ), 0 ≤ t → t ≤ ε →
      (∀ b ∈ layerAverageSupport S c, c.ac * ‖A b.2 b.1‖ ≤ t) →
      (∀ (B : Form1 N (SequenceAverages.N0 S)) (m : ℝ), 0 ≤ m →
        (∀ b ∈ layerAverageSupport S c, ‖B b.2 b.1‖ ≤ m) →
        ‖fderiv ℂ (RemainderLink.Cseq S (fun _ => True) logUnit U c) A B‖ ≤ C_R * t * c.ac * m) ∧
      (∀ (i : Fin 4) (x : Site (SequenceAverages.N0 S)) (Z : Mat),
        ‖fderiv ℂ (RemainderLink.Cseq S (fun _ => True) logUnit U c) A (sgl S i x Z)‖ ≤
          if (x,i) ∈ layerAverageSupport S c then C_K * t * c.ac * ((a0 S)^4 / c.ac^4) * ‖Z‖ else 0) := by
  obtain ⟨εA, hεA, hAnalytic⟩ := constraintRemainder_row_analytic (N := N) h hh
  obtain ⟨εD, hεD, hVariation⟩ := constraintLayerVariation_top (N := N) h hh
  obtain ⟨cD, CD, C₃D, hcD, hCD, hC₃D, hDeriv⟩ := order_iii_deriv (N := N) h hh
  obtain ⟨cK, CK, C₃K, hcK, hCK, hC₃K, hKernel⟩ := remainder_kernel (N := N) h hh
  let L : ℝ := ((2 * h + 1 : ℕ) : ℝ)
  let P := 1 + 3 * CD + 3 * CK + 2 * C₃D + L^3 * (8 * CK + 16 * C₃K)
  let ε := min (min εA εD) (min (cD / 4) (min (cK / 4) P⁻¹))
  have hP : 0 < P := by dsimp only [P]; positivity
  refine ⟨ε, 4 * C₃D, 32 * L^3 * C₃K, lt_min (lt_min hεA hεD) (lt_min (by positivity)
    (lt_min (by positivity) (inv_pos.mpr hP))),
    by positivity, by positivity, ?_⟩
  intro S hSame U c hn e he heε d A t ht htε hA
  subst h
  let j := c.scale
  let μ := c.val.2.2
  let base := layerChartBase S c
  let V := fun l => moveC (d.reference l) (d.relative l)
  let Bf := constraintLayerForm U A
  have hεA' : ε ≤ εA := (min_le_left _ _).trans (min_le_left _ _)
  have hεD' : ε ≤ εD := (min_le_left _ _).trans (min_le_right _ _)
  have hεcD : ε ≤ cD / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hεcK : ε ≤ cK / 4 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεP : ε ≤ P⁻¹ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hε₀ : 0 ≤ ε := he.trans heε
  have hPε : P * ε ≤ 1 := by
    simpa [hP.ne'] using mul_le_mul_of_nonneg_left hεP hP.le
  have hSmallD : CD * (e + 2 * t) ≤ 1 := by
    calc
      _ ≤ CD * (ε + 2 * ε) := mul_le_mul_of_nonneg_left
        (add_le_add heε (mul_le_mul_of_nonneg_left htε (by norm_num))) hCD
      _ = (3 * CD) * ε := by ring
      _ ≤ P * ε := mul_le_mul_of_nonneg_right (by
        have h : 0 ≤ L^3 * (8 * CK + 16 * C₃K) := by positivity
        dsimp only [P]
        linarith only [h, hCK, hC₃D]) hε₀
      _ ≤ _ := hPε
  have hSmallD' : CD * e + 2 * C₃D * t ≤ 1 := by
    calc
      _ ≤ CD * ε + 2 * C₃D * ε := add_le_add
        (mul_le_mul_of_nonneg_left heε hCD) (mul_le_mul_of_nonneg_left htε (by positivity))
      _ = (CD + 2 * C₃D) * ε := by ring
      _ ≤ P * ε := mul_le_mul_of_nonneg_right (by
        have h : 0 ≤ L^3 * (8 * CK + 16 * C₃K) := by positivity
        dsimp only [P]
        linarith only [h, hCD, hCK]) hε₀
      _ ≤ _ := hPε
  have hSmallK : CK * (e + 2 * t) ≤ 1 := by
    have hExtra : 0 ≤ 1 + 3 * CD + 2 * C₃D + L^3 * (8 * CK + 16 * C₃K) := by positivity
    have hP' : 3 * CK ≤ P := by dsimp only [P]; linarith only [hExtra]
    calc
      _ ≤ CK * (ε + 2 * ε) := mul_le_mul_of_nonneg_left
        (add_le_add heε (mul_le_mul_of_nonneg_left htε (by norm_num))) hCK
      _ = (3 * CK) * ε := by ring
      _ ≤ P * ε := mul_le_mul_of_nonneg_right hP' hε₀
      _ ≤ _ := hPε
  have hSmallK' : L^3 * (8 * CK * e + 16 * C₃K * t) ≤ 1 := by
    calc
      _ ≤ L^3 * (8 * CK * ε + 16 * C₃K * ε) := mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left heε (by positivity))
          (mul_le_mul_of_nonneg_left htε (by positivity))) (by positivity)
      _ = (L^3 * (8 * CK + 16 * C₃K)) * ε := by ring
      _ ≤ P * ε := mul_le_mul_of_nonneg_right
        (by dsimp only [P]; linarith only [hCD, hCK, hC₃D]) hε₀
      _ ≤ _ := hPε
  have hEq (B : Form1 N (SequenceAverages.N0 S)) :
      fderiv ℂ (RemainderLink.Cseq S (fun _ => True) logUnit U c) A B =
        constraintLayerVariation U A B j μ (base j) - layerLineFirst S U B j μ (base j) := by
    have h := hAnalytic S rfl U c hn e he (heε.trans hεA') d A t ht (htε.trans hεA') hA
    have hRem : AnalyticAt ℂ (remMap S (fun _ => True) logUnit U c) A := by
      have heq : remMap S (fun _ => True) logUnit U c =
          fun F => RemainderLink.Cseq S (fun _ => True) logUnit U c F +
            RemainderLink.Lseq S (fun _ => True) logUnit U c F := by
        funext F
        simp [RemainderLink.Cseq]
      rw [heq]
      exact h.add ((RemainderLink.Lseq S (fun _ => True) logUnit U c).analyticAt A)
    rw [show RemainderLink.Cseq S (fun _ => True) logUnit U c = fun A =>
      remMap S (fun _ => True) logUnit U c A - RemainderLink.Lseq S (fun _ => True) logUnit U c A from rfl,
      fderiv_fun_sub hRem.differentiableAt (RemainderLink.Lseq S (fun _ => True) logUnit U c).differentiableAt,
      ContinuousLinearMap.sub_apply, ContinuousLinearMap.fderiv,
      hVariation S rfl U c hn e he (heε.trans hεD') d A B t ht (htε.trans hεD') hA,
      constraintLayerFirst_top U c B]
  have hLc : 0 < L := by positivity
  have hL : 1 ≤ L := by dsimp only [L]; exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
  have hAc : c.ac = a0 S * L ^ j := by
    dsimp only [L, j]
    rw [Lr_hS S]
    simp only [LBond.ac, LBond.scale, sp, mul_comm]
  have hRec (B : Form1 N (SequenceAverages.N0 S)) l (hl : l < j) ρ v
      (hv : RB (hS S) j μ (l + 1) v ρ) :
      Bf (l + 1) ρ (img (hS S) (base (l + 1)) (l + 1) v) =
        relLog (V l) (Bf l) (img (hS S) (base l) l v) ρ (hS S) ∧
      constraintLayerVariation U A B (l + 1) ρ (img (hS S) (base (l + 1)) (l + 1) v) =
        (((2 * hS S + 1 : ℕ) : ℂ)) • Qlin (V l) (img (hS S) (base l) l v) ρ (hS S)
          (constraintLayerVariation U A B l) +
        fderiv ℂ (fun B' => Crem (V l) B' (img (hS S) (base l) l v) ρ (hS S)) (Bf l)
          (constraintLayerVariation U A B l) ∧
      layerLineFirst S U B (l + 1) ρ (img (hS S) (base (l + 1)) (l + 1) v) =
        (((2 * hS S + 1 : ℕ) : ℂ)) • Qlin (V l) (img (hS S) (base l) l v) ρ (hS S)
          (layerLineFirst S U B l) :=
    ⟨constraintLayerForm_step U c hn d A hl hv, constraintLayerVariation_step U c hn d A B hl hv,
      layerLineFirst_rec S U c hn d B hl hv⟩
  refine ⟨?_, ?_⟩
  · intro B m hm hB
    have hBound := hDeriv j μ (Nₗ[S]) hn base d.reference V d.relative Bf
      (constraintLayerVariation U A B) (layerLineFirst S U B) d.curvature d.size t e (a0 S * m)
      d.isGaugeField (fun _ _ _ _ _ _ _ => rfl)
      (fun l hl ρ v hv h₁ h₂ => d.boxBounds l hl ρ v ⟨hv, h₁, h₂⟩)
      d.small (fun l hl ρ v hv h₁ h₂ => hRec B l hl ρ v ⟨hv, h₁, h₂⟩)
      ht he (mul_nonneg (a0_pos S).le hm) (by linarith only [heε.trans hεcD, hcD])
      (by linarith only [htε.trans hεcD, hcD])
      hSmallD hSmallD' (fun ν v hv h₁ h₂ => by
        refine ⟨constraintLayerForm_initial U c A hA ⟨hv, h₁, h₂⟩, by
          simp [constraintLayerVariation, layerLineFirst, Qcomp_zero], ?_⟩
        let y := initialFine S c + fun σ => (v σ : ZMod (SequenceAverages.N0 S))
        have hBase : base 0 = initialFine S c := baseOf_zero S (initialFine_inLat S c)
        have hb : (y,ν) ∈ layerAverageSupport S c := layer_chart_bond_mem S c v ν ⟨hv,h₁,h₂⟩
        simp only [constraintLayerVariation, hBase, img_zero, Pi.smul_apply, norm_smul, aC,
          Complex.norm_real, Real.norm_of_nonneg (a0_pos S).le]
        exact mul_le_mul_of_nonneg_left (hB (y,ν) hb) (a0_pos S).le)
      μ 0 (RB_top S j μ).1 (RB_top S j μ).2.1 (RB_top S j μ).2.2
    rw [img_top S j (base j)] at hBound
    rw [hEq]
    change _ ≤ 4 * C₃D * t * c.ac * m
    refine hBound.trans ?_
    rw [hAc, div_eq_mul_inv]
    have hInv := inv_le_one_of_one_le₀ hL
    have h := mul_le_mul_of_nonneg_left hInv (show 0 ≤ L ^ j by positivity)
    have hk := mul_le_mul_of_nonneg_left h (mul_nonneg (show 0 ≤ 4 * C₃D * t by positivity)
      (mul_nonneg (a0_pos S).le hm))
    nlinarith only [hk]
  · intro i x Z
    let B := sgl S i x Z
    have hBound := hKernel j μ (Nₗ[S]) hn base d.reference V d.relative Bf
      (constraintLayerVariation U A B) (layerLineFirst S U B) d.curvature d.size t e
      d.isGaugeField (fun _ _ _ _ _ _ _ => rfl)
      (fun l hl ρ v hv h₁ h₂ => d.boxBounds l hl ρ v ⟨hv, h₁, h₂⟩)
      d.small (fun l hl ρ v hv h₁ h₂ => hRec B l hl ρ v ⟨hv, h₁, h₂⟩)
      ht he (by linarith only [heε.trans hεcK, hcK]) (by linarith only [htε.trans hεcK, hcK])
      hSmallK hSmallK' (fun ν v hv h₁ h₂ => ⟨constraintLayerForm_initial U c A hA ⟨hv,h₁,h₂⟩, by
        simp [constraintLayerVariation, layerLineFirst, Qcomp_zero]⟩)
    have hPoint := le_ell1
      (f := fun v ν => ‖constraintLayerVariation U A B j ν (img (hS S) (base j) j v) -
        layerLineFirst S U B j ν (img (hS S) (base j) j v)‖)
      (fun _ _ => norm_nonneg _) (RB_top S j μ)
    rw [img_top S j (base j)] at hPoint
    have hInput := constraintLayerFirst_single_le U c i x Z
    have hCoef : 0 ≤ 32 * L ^ 3 * C₃K * t * ((L ^ 3)⁻¹) ^ j := by positivity
    rw [hEq]
    change _ ≤ if (x,i) ∈ layerAverageSupport S c then
      32 * L ^ 3 * C₃K * t * c.ac * ((a0 S)^4 / c.ac^4) * ‖Z‖ else 0
    refine (hPoint.trans (hBound.trans (mul_le_mul_of_nonneg_left hInput hCoef))).trans_eq ?_
    split_ifs
    · rw [hAc, inv_pow, ← pow_mul, show (3 * j : ℕ) = j * 3 by omega, pow_mul]
      dsimp only [B, j]
      field_simp [(pow_pos hLc c.scale).ne', (a0_pos S).ne']
      ring
    · ring

end

end CoreLean.WalkLocal
