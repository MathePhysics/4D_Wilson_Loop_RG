module

public import CoreLean.RetainedMinimiserRegularStatement
public import CoreLean.RetainedLandauBoxStencil

@[expose] public section

/-! Restriction and rescaling of the three physical box bounds. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages RelativeAverage RetainedGauge
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)

/-- The same gauge restricts to a smaller set of covering sites and a
finer physical spacing. -/
theorem minimiser_cover_gauge_restrict (S : SeqDom) (U : Cfg[S]) (B B' : CoverGridBox)
    (w w' j j' : ℕ) {K K' : ℝ} (A : Fin 4 → CoverSite → Mat) (u : CoverSite → GLN)
    (hSub : B.fineSites w 0 ⊆ B'.fineSites w' 0)
    (ha : sp S.L S.k j ≤ sp S.L S.k j') (hK : K' ≤ K)
    (hGauge : MinimalOrbitCubeGauge (G := G) S U B' w' j' K' A u) :
    MinimalOrbitCubeGauge (G := G) S U B w j K A u := by
  obtain ⟨hu,hA,hU,hB⟩ := hGauge
  refine ⟨fun x hx => hu x (hSub hx),hA,fun i x hx hx' => hU i x (hSub hx) (hSub hx'),?_⟩
  intro μ x hx
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hB μ x (hSub hx)
  have hPow (p : ℕ) : (sp S.L S.k j)^p ≤ (sp S.L S.k j')^p :=
    pow_le_pow_left₀ (Lattices.sp_pos S.Lpos _).le ha _
  exact ⟨((mul_le_mul_of_nonneg_right ha (norm_nonneg _)).trans h₁).trans hK,
    fun ν => ((mul_le_mul_of_nonneg_right (hPow 2) (norm_nonneg _)).trans (h₂ ν)).trans hK,
    ((mul_le_mul_of_nonneg_right (hPow 3) (norm_nonneg _)).trans h₃).trans hK,
    ((mul_le_mul_of_nonneg_right (hPow 3) (norm_nonneg _)).trans h₄).trans hK⟩

private theorem minimiser_flat_forward (a : ℂ) (ha : a ≠ 0)
    (A : Fin 4 → CoverSite → Mat) (μ ν : Fin 4) (z : CoverSite) :
    A μ (z + coverUnit ν) - A μ z = a • Dfw a oneC ν (coverStencil A z μ) 0 := by
  rw [show Dfw a oneC ν (coverStencil A z μ) 0 = a⁻¹ • (A μ (z + coverUnit ν) - A μ z) by
    simp only [Dfw,RelativeAverage.oneC,Ad_one,zero_add,coverStencil_unit,coverStencil_zero]]
  rw [smul_smul,mul_inv_cancel₀ ha,one_smul]

private theorem minimiser_flat_second (a : ℂ) (ha : a ≠ 0)
    (A : Fin 4 → CoverSite → Mat) (μ : Fin 4) (z : CoverSite) :
    Blocks.DomSeq.DsDA A μ z = a^2 • Ds2 a oneC (D1 a oneC (coverStencil A z)) μ 0 := by
  unfold Blocks.DomSeq.DsDA Ds2
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  by_cases h : ν = μ
  · subst ν
    simp only [Blocks.DomSeq.DA,sub_self,ne_self_iff_false,ite_false,smul_zero]
  · simp only [if_pos h,Dbw,Config.val,RelativeAverage.oneC,Bool.false_eq_true,ite_false,
      _root_.inv_one,Ad_one,zero_sub,D1,Dfw,zero_add,coverStencil_unit,coverStencil_zero,
      coverStencil_minus_add,coverStencil_minus_unit,← smul_sub]
    change _ = a^2 • (a⁻¹ • (a⁻¹ •
      (Blocks.DomSeq.DA A ν μ (z - Blocks.DomSeq.ez ν) - Blocks.DomSeq.DA A ν μ z)))
    rw [smul_smul,smul_smul,show a^2 * a⁻¹ * a⁻¹ = 1 by field_simp [ha],one_smul]

private theorem minimiser_scaled_second (a : ℂ) (A : Fin 4 → CoverSite → Mat) (μ : Fin 4)
    (z : CoverSite) :
    Blocks.DomSeq.DsDA (fun i x => a • A i x) μ z = a • Blocks.DomSeq.DsDA A μ z := by
  simp only [Blocks.DomSeq.DsDA,Blocks.DomSeq.DA,← smul_sub,Finset.smul_sum]

private theorem minimiser_fine_bound (S : SeqDom) (j p : ℕ) {b K : ℝ}
    (h : (sp S.L S.k j)^p * b ≤ K) :
    (a0 S)^p * b ≤ K / (S.L : ℝ)^(j*p) := by
  have hL : 0 < (S.L : ℝ) := by exact_mod_cast S.Lpos
  apply (le_div_iff₀ (pow_pos hL _)).2
  calc
    (a0 S)^p * b * (S.L : ℝ)^(j*p) = (sp S.L S.k j)^p * b := by
      rw [pow_mul]
      change (a0 S)^p * b * ((S.L : ℝ)^j)^p = ((S.L : ℝ)^j * a0 S)^p * b
      rw [mul_pow]
      ring
    _ ≤ K := h

/-- Rescale the physical form by the fine spacing to match the
existing covering regularity convention. No stencil is changed. -/
theorem minimiser_cover_gauge_regularity (S : SeqDom) (U : Cfg[S]) (B : CoverGridBox)
    (w j : ℕ) (c : CoverSite) (s : ℕ) {α : ℝ}
    (hBox : B.fineSites w 0 = Blocks.Box c s)
    (hGauge : ∃ (u : CoverSite → GLN) (A : Fin 4 → CoverSite → Mat),
      MinimalOrbitCubeGauge (G := G) S U B w j (((s : ℝ) / (S.L : ℝ)^j) * α) A u) :
    RetainedMinimiserRegularOnCube G S U j c s α := by
  obtain ⟨u,A,hu,hA,hU,hBounds⟩ := hGauge
  let a := a0 S
  let A' (i : Fin 4) (x : CoverSite) : Mat := (a : ℂ) • A i x
  let K := ((s : ℝ) / (S.L : ℝ)^j) * α
  have ha : 0 < a := a0_pos S
  have haC : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  refine ⟨u,A',fun x hx => hu x (hBox.symm ▸ hx),?_,?_,?_⟩
  · intro μ x hx hxμ
    have hx₁ : x ∈ B.fineSites w 0 := hBox.symm ▸ hx
    have hx₂ : x + coverUnit μ ∈ B.fineSites w 0 := hBox.symm ▸ hxμ
    refine ⟨G.smul_mem_lie (hA μ x) a, hU μ x hx₁ hx₂, ?_⟩
    have h := minimiser_fine_bound S j 1 (by simpa only [pow_one] using (hBounds μ x hx₁).1)
    simpa only [A',norm_smul,Complex.norm_real,Real.norm_of_nonneg ha.le,pow_one,Nat.mul_one,K] using h
  · intro μ ν x hx _ _ _
    have hx₁ : x ∈ B.fineSites w 0 := hBox.symm ▸ hx
    have h := minimiser_fine_bound S j 2 ((hBounds ν x hx₁).2.1 μ)
    change ‖(a : ℂ) • A ν (x + coverUnit μ) - (a : ℂ) • A ν x‖ ≤ _
    rw [← smul_sub,minimiser_flat_forward (a : ℂ) haC,smul_smul,← pow_two,
      norm_smul,norm_pow,Complex.norm_real,Real.norm_of_nonneg ha.le]
    simpa only [Nat.mul_comm j 2,K,a] using h
  · intro μ x hx
    have hx₀ : x ∈ Blocks.Box c s := hx x (by simp [Blocks.supZ])
    have hx₁ : x ∈ B.fineSites w 0 := hBox.symm ▸ hx₀
    have h := minimiser_fine_bound S j 3 ((hBounds μ x hx₁).2.2.1)
    change ‖Blocks.DomSeq.DsDA (fun i z => (a : ℂ) • A i z) μ x‖ ≤ _
    rw [minimiser_scaled_second,minimiser_flat_second (a : ℂ) haC,smul_smul,← pow_succ',
      norm_smul,norm_pow,Complex.norm_real,Real.norm_of_nonneg ha.le]
    simpa only [Nat.mul_comm j 3,K,a] using h

end

end CoreLean.RetainedVariational
