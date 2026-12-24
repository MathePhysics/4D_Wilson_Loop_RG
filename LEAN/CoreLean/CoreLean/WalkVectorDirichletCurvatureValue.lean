module

public import CoreLean.WalkVectorDirichletElliptic
public import CoreLean.WalkVectorDirichletScaledWeight

@[expose] public section

/-! The curvature operators on a weighted order-two Green value. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SFBounds SmallFieldBlocks
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
/-- The mixed curvature and the Hessian curvature cancel the two spacings
in a weighted Green value profile. -/
theorem vector_curvature_weighted_value_profile (S : SeqDom) {G : GaugeGroup N} (hG : G.LieInput)
    (U : Config N (SequenceAverages.N0 S)) (hFine : 1 < SequenceAverages.N0 S)
    (hRM : 18 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    {ω₂ σ m : ℝ} (hω₂ : 0 ≤ ω₂) (hσ : 0 ≤ σ) (hm : 0 ≤ m)
    (hAd : ∀ j x (Z : Mat), ‖Ad (U j x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (U j x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (p : Bp S) (A : Form1 N (SequenceAverages.N0 S))
    (hA : ∀ j z, ‖A j z‖ ≤ m * (vectorBlockSpacing S z) ^ 2 *
      Real.exp (-(σ * S.dF (bc S.toDomSeq z) p.1)))
    (i : Fin 4) (x : Site (SequenceAverages.N0 S))
    (hP : ∀ μ ν y, Contains μ ν y i x →
      ‖((plaq U μ ν y : Matˣ) : Mat) - 1‖ ≤ 1 / 48 ∧
      ‖((plaq U μ ν y : Matˣ) : Mat) - 1‖ ≤ ω₂ * (((S.L : ℝ) ^ S.toDomSeq.sc x)⁻¹) ^ 2) :
    let a := (SequenceAverages.a0 S : ℂ)
    ‖Kop a U A i x‖ + ‖hessOp' a hG U A i x‖ ≤
      ((60 + 252 * ((N : ℝ) * Real.sqrt N)) * ω₂ * (S.L : ℝ) ^ 2 *
        Real.exp (σ * (16 * S.L + 4))) * Real.exp (-(σ * S.dF (bc S.toDomSeq x) p.1)) * m := by
  let a := SequenceAverages.a0 S
  let t := (S.L : ℝ) ^ S.toDomSeq.sc x
  let L := (S.L : ℝ)
  let E := Real.exp (σ * (16 * L + 4)) * Real.exp (-(σ * S.dF (bc S.toDomSeq x) p.1))
  let F := a ^ 2 * L ^ 2 * t ^ 2 * E * m
  let ω := min (1 / 48) (ω₂ * t⁻¹ ^ 2)
  have ha : 0 < a := SequenceAverages.a0_pos S
  have hl : 0 < L := by dsimp only [L]; exact_mod_cast S.Lpos
  have hl₁ : 1 ≤ L := by dsimp only [L]; exact_mod_cast S.Lpos
  have ht : 0 < t := pow_pos hl _
  have hF : 0 ≤ F := by dsimp only [F, E]; positivity
  have hOmega : ω ≤ 1 / 48 := min_le_left _ _
  have hOmega' : ω ≤ ω₂ * t⁻¹ ^ 2 := min_le_right _ _
  have hPω (μ ν y) (hy : Contains μ ν y i x) :
      ‖((plaq U μ ν y : Matˣ) : Mat) - 1‖ ≤ ω := le_min (hP μ ν y hy).1 (hP μ ν y hy).2
  have hNear (j : Fin 4) (z : Site (SequenceAverages.N0 S))
      (hz : Blocks.dinf z x ≤ 2) : ‖A j z‖ ≤ F := by
    have hGeo := elliptic_stencil_scale_distance S hRM x z i (Or.inl hz)
    have hSp : vectorBlockSpacing S z ≤ a * (L * t) := by
      refine mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ hl₁ hGeo.1).trans_eq ?_) ha.le
      dsimp only [t, L]
      rw [pow_succ']
    have hDist : S.dF (bc S.toDomSeq x) p.1 ≤
        S.dF (bc S.toDomSeq z) p.1 + (16 * L + 4) := by
      have hx := dF_bc_le S x
      rw [S.dF_comm] at hx
      have hz' := dF_bc_le S z
      dsimp only [L]
      linarith only [hx, hz', hGeo.2, S.dF_triangle (bc S.toDomSeq x) x (bc S.toDomSeq z),
        S.dF_triangle x z (bc S.toDomSeq z),
        S.dF_triangle (bc S.toDomSeq x) (bc S.toDomSeq z) p.1]
    have hExp : Real.exp (-(σ * S.dF (bc S.toDomSeq z) p.1)) ≤ E := by
      dsimp only [E]
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left hDist hσ])
    have hP := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (vectorBlockSpacing_pos S z).le hSp 2) hm
    exact (hA j z).trans ((mul_le_mul hP hExp (Real.exp_pos _).le (by positivity)).trans_eq
      (by dsimp only [F]; ring))
  have hY (μ ν y) (hy : Contains μ ν y i x) : Blocks.dinf y x ≤ 1 := by
    rcases hy with ⟨_, rfl | he⟩ | ⟨_, he | rfl⟩
    · rw [dinf_self'' S]; omega
    · rw [← he, Blocks.dinf_comm]
      exact dinf_add_unit _ _
    · rw [← he, Blocks.dinf_comm]
      exact dinf_add_unit _ _
    · rw [dinf_self'' S]; omega
  have hK := norm_Kop_le (a : ℂ) U A i x
    (fun j _ => hPω j i (x - unit _ j) (Or.inr ⟨rfl, Or.inl (sub_add_cancel _ _)⟩))
    hOmega
    (fun j _ Z => (hAd j (x - unit _ j) Z).2)
    (fun j _ Z => (hAd i (x - unit _ j) Z).1)
    (fun j _ => hNear j (x + unit _ i - unit _ j) (by
      have he := Blocks.dinf_triangle (x + unit _ i - unit _ j) (x + unit _ i) x
      have h1 := dinf_sub_unit (x + unit _ i) j
      have h2 := dinf_add_unit x i
      omega))
  have hH := norm_hessOp'_le (a : ℂ) hG (Complex.ofReal_ne_zero.2 ha.ne') hFine U A i x
    (fun μ ν y _ hp => ⟨(hPω μ ν y hp).trans (hOmega.trans (by norm_num)),
      (hs_le_opNorm (NeZero.pos N) _).trans (hPω μ ν y hp)⟩)
    (fun μ ν y _ _ Z => ⟨(hAd μ y Z).1, (hAd ν y Z).1⟩)
    (fun μ ν y _ hp => by
      have hy := hY μ ν y hp
      refine ⟨hNear μ y (by omega), hNear ν _ ?_, hNear μ _ ?_, hNear ν y (by omega)⟩
      · exact (dinf_add_unit_le S y x μ).trans (by omega)
      · exact (dinf_add_unit_le S y x ν).trans (by omega))
  have hna : ‖(a : ℂ)‖ = a := by rw [Complex.norm_real, Real.norm_of_nonneg ha.le]
  rw [hna, inv_pow] at hK
  rw [hna] at hH
  let K := 60 + 252 * ((N : ℝ) * Real.sqrt N)
  have hK₀ : 0 ≤ K := by dsimp only [K]; positivity
  have hCa : (a ^ 2)⁻¹ * a ^ 2 = 1 := inv_mul_cancel₀ (pow_ne_zero _ ha.ne')
  have hCt : t⁻¹ ^ 2 * t ^ 2 = 1 := by rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero _ ht.ne')]
  dsimp only
  calc
    _ ≤ 60 * (a ^ 2)⁻¹ * ω * F + 252 * ((N : ℝ) * Real.sqrt N) * (a ^ 2)⁻¹ * ω * F :=
      add_le_add hK hH
    _ = K * (a ^ 2)⁻¹ * ω * F := by dsimp only [K]; ring
    _ ≤ K * (a ^ 2)⁻¹ * (ω₂ * t⁻¹ ^ 2) * F :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hOmega' (by positivity)) hF
    _ = ((a ^ 2)⁻¹ * a ^ 2) * (t⁻¹ ^ 2 * t ^ 2) * (K * ω₂ * L ^ 2 * E * m) := by
      dsimp only [F]
      ring
    _ = _ := by
      rw [hCa, hCt, one_mul, one_mul]
      dsimp only [K, L, E]
      ring

end CoreLean.WalkLocal
