module

public import CoreLean.RetainedBackgroundUniformTriple
public import CoreLean.RetainedPlaquetteFieldsReblock

@[expose] public section

/-! Uniform choice of the small physical background radii. -/
namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge WalkLocal PairConcrete
open scoped Matrix.Norms.L2Operator

noncomputable section

/-- All the positive bounds can be imposed at one positive scale. -/
theorem retained_background_choose_scales {n : ℕ} [NeZero n] (coeff caps : Fin n → ℝ)
    (hc : ∀ i, 0 ≤ coeff i) (hp : ∀ i, 0 < caps i) :
    ∃ r : ℝ, 0 < r ∧ ∀ t : ℝ, t ≤ r → ∀ i, coeff i * t ≤ caps i := by
  let radii (i : Fin n) := caps i / (1 + coeff i)
  have hRadius (i : Fin n) : 0 < radii i := div_pos (hp i) (by linarith only [hc i])
  let r := Finset.univ.inf' Finset.univ_nonempty radii
  have hr : 0 < r := (Finset.lt_inf'_iff _).2 fun i _ => hRadius i
  refine ⟨r, hr, ?_⟩
  intro t ht i
  calc
    coeff i * t ≤ coeff i * r := mul_le_mul_of_nonneg_left ht (hc i)
    _ ≤ (1 + coeff i) * r := mul_le_mul_of_nonneg_right (by linarith) hr.le
    _ ≤ caps i := by
      rw [mul_comm]
      exact (le_div_iff₀ (by linarith only [hc i] : 0 < 1 + coeff i)).1
        (Finset.inf'_le radii (Finset.mem_univ i))

/-- The larger physical block size gives the required separation
after reblocking at the fixed operator scale. -/
theorem retained_background_reblocked_separation (S : SeqDom) {m R : ℕ}
    (hm : m ≤ S.mM) (hBox : S.L * R * S.L^m ≤ S.L^S.mM) :
    R ≤ (retainedBaseReblock S m hm (retained_base_cells hm)).R := by
  let T := retainedBaseReblock S m hm (retained_base_cells hm)
  have hProd : T.R * S.L^m = S.R * S.L^S.mM := retained_plaquette_reblock_product S hm (retained_base_cells hm)
  apply Nat.le_of_mul_le_mul_right _ (pow_pos S.Lpos m)
  rw [hProd]
  calc
    R * S.L^m ≤ (S.L * R) * S.L^m :=
      Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ S.Lpos)
    _ ≤ S.L^S.mM := hBox
    _ ≤ S.R * S.L^S.mM := Nat.le_mul_of_pos_left _ S.one_le_R

/-- Choose the analytic data neighborhoods and the retained data cutoff
from the same positive physical bounds, before choosing the sequence. -/
theorem retained_background_select_data_radii (N L m₁ R₁ : ℕ) [NeZero N]
    {C₇ Ccf Cpf B₃ B_H rCf RF sMax η rData a₅ a₄ aV1 εCf εReg cRef αMax rQ rM Rcur cMove cAdm cBox cTri : ℝ}
    (hC₇ : 1 ≤ C₇) (hCcf : 0 < Ccf) (hCpf : 1 ≤ Cpf) (hB₃ : 1 ≤ B₃) (hBH : 0 < B_H)
    (hrCf : 0 < rCf) (hRF : 0 < RF) (hsMax : 0 < sMax) (hη : 0 < η) (hrData : 0 < rData)
    (ha₅ : 0 < a₅) (ha₄ : 0 < a₄) (haV1 : 0 < aV1) (hεCf : 0 < εCf) (hεReg : 0 < εReg)
    (hcRef : 0 < cRef) (hαMax : 0 < αMax) (hrQ : 0 < rQ) (hrM : 0 < rM) (hRcur : 0 < Rcur)
    (hcMove : 0 < cMove) (hcAdm : 0 < cAdm) (hcBox : 0 < cBox) (hcTri : 0 < cTri) :
    ∃ r₀ r₁ r aV1' : ℝ, 0 < r₀ ∧ 0 < r₁ ∧ 0 < r ∧ 0 < aV1' ∧ aV1' ≤ aV1 ∧
      r ≤ r₁ ∧ r₁ ≤ r₀ ∧ Real.sqrt N * r ≤ r₁ ∧ Real.sqrt N * r₁ ≤ r₀ ∧
      r₀ ≤ rCf ∧ C₇ * (Ccf * r₀) ≤ RF ∧ (Cpf * B₃ + Ccf) * r₀ ≤ sMax ∧
      Ccf * r₀ ≤ η ∧ Ccf * r₀ ≤ rData ∧ Ccf * r₀ ≤ a₅ ∧ B_H * (Ccf * r₀) ≤ a₄ ∧
      ∀ ε : ℝ, ε ≤ aV1' →
      ε ≤ εCf ∧ ε ≤ εReg ∧ ε ≤ r / 2 ∧
      B₃ * ε ≤ min cRef (min αMax (min rQ (min rM Rcur))) ∧
      (L : ℝ)^2 * (B₃ * ε) ≤ min cMove cAdm ∧
      (20 * (L : ℝ) + 3 * R₁) * (L : ℝ)^m₁ * (L : ℝ)^3 * (B₃ * ε) ≤ cBox ∧
      ((L : ℝ)^m₁ + 1) * Cpf * (B₃ * ε) ≤ a₅ ∧ (L : ℝ)^m₁ * (Cpf * (B₃ * ε)) ≤ cTri := by
  have hN : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast NeZero.pos N)
  let rcoeff : Fin 7 → ℝ := ![1, C₇ * Ccf, Cpf * B₃ + Ccf, Ccf, Ccf, Ccf, B_H * Ccf]
  let rcap : Fin 7 → ℝ := ![rCf, RF, sMax, η, rData, a₅, a₄]
  obtain ⟨r₀,hr₀,hrCut⟩ := retained_background_choose_scales rcoeff rcap
    (by intro i; fin_cases i <;> norm_num [rcoeff] <;> positivity)
    (by intro i; fin_cases i <;> norm_num [rcap] <;> positivity)
  have hrCf₀ : r₀ ≤ rCf := by simpa [rcoeff, rcap] using hrCut r₀ le_rfl 0
  have hField₀ : C₇ * (Ccf * r₀) ≤ RF := by simpa [rcoeff, rcap, mul_assoc] using hrCut r₀ le_rfl 1
  have hs₀ : (Cpf * B₃ + Ccf) * r₀ ≤ sMax := by simpa [rcoeff, rcap] using hrCut r₀ le_rfl 2
  have hη₁ : Ccf * r₀ ≤ η := by simpa [rcoeff, rcap] using hrCut r₀ le_rfl 3
  have hrData₀ : Ccf * r₀ ≤ rData := by simpa [rcoeff, rcap] using hrCut r₀ le_rfl 4
  have ha₅₀ : Ccf * r₀ ≤ a₅ := by simpa [rcoeff, rcap] using hrCut r₀ le_rfl 5
  have ha₄₀ : B_H * (Ccf * r₀) ≤ a₄ := by simpa [rcoeff, rcap, mul_assoc] using hrCut r₀ le_rfl 6
  let g := Real.sqrt N + 1
  let r₁ := r₀ / g
  let r := r₁ / g
  have hg : 1 ≤ g := by unfold g; linarith only [hN.le]
  have hgp := zero_lt_one.trans_le hg
  have hr₁ := div_pos hr₀ hgp
  have hr := div_pos hr₁ hgp
  have hr' : r ≤ r₁ := div_le_self hr₁.le hg
  have hr₁' : r₁ ≤ r₀ := div_le_self hr₀.le hg
  have hProj : Real.sqrt N * r ≤ r₁ := by
    calc
      _ ≤ g * r := mul_le_mul_of_nonneg_right (by unfold g; linarith) hr.le
      _ = _ := by unfold r; field_simp
  have hProj₁ : Real.sqrt N * r₁ ≤ r₀ := by
    calc
      _ ≤ g * r₁ := mul_le_mul_of_nonneg_right (by unfold g; linarith) hr₁.le
      _ = _ := by unfold r₁; field_simp
  let acoeff : Fin 9 → ℝ := ![1,1,1,1,B₃,(L : ℝ)^2 * B₃,
    (20 * (L : ℝ) + 3 * R₁) * (L : ℝ)^m₁ * (L : ℝ)^3 * B₃,
    ((L : ℝ)^m₁ + 1) * Cpf * B₃, (L : ℝ)^m₁ * Cpf * B₃]
  let acap : Fin 9 → ℝ := ![aV1,εCf,εReg,r/2,min cRef (min αMax (min rQ (min rM Rcur))),
    min cMove cAdm,cBox,a₅,cTri]
  obtain ⟨aV1',haV1',hεCut⟩ := retained_background_choose_scales acoeff acap
    (by intro i; fin_cases i <;> norm_num [acoeff] <;> positivity)
    (by intro i; fin_cases i <;> norm_num [acap] <;> first | positivity | exact ⟨hcRef,hαMax,hrQ,hrM,hRcur⟩ | exact ⟨hcMove,hcAdm⟩)
  have haV1'' : aV1' ≤ aV1 := by simpa [acoeff, acap] using hεCut aV1' le_rfl 0
  refine ⟨r₀,r₁,r,aV1',hr₀,hr₁,hr,haV1',haV1'',hr',hr₁',hProj,hProj₁,hrCf₀,hField₀,hs₀,
    hη₁,hrData₀,ha₅₀,ha₄₀,?_⟩
  intro ε hε
  have hE (j : Fin 9) := hεCut ε hε j
  exact ⟨by simpa [acoeff,acap] using hE 1, by simpa [acoeff,acap] using hE 2,
    by simpa [acoeff,acap] using hE 3, by simpa [acoeff,acap] using hE 4,
    by simpa [acoeff,acap,mul_assoc] using hE 5, by simpa [acoeff,acap,mul_assoc] using hE 6,
    by simpa [acoeff,acap,mul_assoc] using hE 7, by simpa [acoeff,acap,mul_assoc] using hE 8⟩

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The background constraint controls the layer norm of the nearby
real-data theorem with its original physical units. -/
theorem retained_background_nearby_layer_norm (S : SeqDom) (V₀ : LBond S → Matˣ)
    {r Ccf : ℝ} (hCcf : 0 ≤ Ccf) (hChart : RetainedBackgroundConstraintAt V₀ r Ccf)
    (B : LBond S → Mat) (hB : ‖B‖ ≤ r) :
    nearbyCriticalLayerNorm S (retainedBackgroundConstraint V₀ B) ≤ Ccf * ‖B‖ := by
  unfold nearbyCriticalLayerNorm
  apply Real.sSup_le _ (mul_nonneg hCcf (norm_nonneg B))
  rintro z ⟨c, rfl⟩
  exact (hChart.2.1 B hB).2.2 c

end

end CoreLean.RetainedVariational
