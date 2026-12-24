module

public import CoreLean.RetainedComplexCurrentLocalTest

@[expose] public section

/-! Summing the curvature pairings of the transported test fields. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex LatticePaths
  ConcretePairing PairConcrete BlockFormDirichlet LayerBump BlockHolonomies
  WalkLocal SmallFieldBlocks
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (S : SeqDom)
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Form" => Form1 N (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Layer" => LBond S → Mat

/-- The physical current tested against the transported field of layer data. -/
def complexCurrent_test_pair (hG : G.LieInput) (U V : Cfg) (ν : Layer) : ℂ :=
  pairForm1 (aC S) (complexCurrentTestField S U ν) (current (aC S) hG V)

private theorem complexCurrent_one_bump_pair_formula (hG : G.LieInput)
    (U V : Cfg) (c : LBond S) (Z : Mat) :
    pairForm1 (aC S) (singleBump S U c Z) (current (aC S) hG V) =
      ∑ i : Fin 4, ∑ κ : Fin 4, if κ ≠ i then
        ∑ x : Fine, (aC S)^4 * ntr
          (complexCurrent_test_gradient S U V c i κ x Z * curv (aC S) hG V κ i x)
      else 0 := by
  rw [pairForm1_apply]
  unfold pair1 current Ds2
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show (fun x => ∑ κ, if κ ≠ i then Dbw (aC S) V κ (curv (aC S) hG V κ i) x else 0) =
      (fun x => ∑ κ, (if κ ≠ i then Dbw (aC S) V κ (curv (aC S) hG V κ i)
        else fun _ => 0) x) from by
    funext x
    exact Finset.sum_congr rfl fun κ _ => by split_ifs <;> rfl]
  rw [pair0_sum_right]
  refine Finset.sum_congr rfl fun κ _ => ?_
  split_ifs
  · exact (pair0_Dfw (aC S) V κ (singleBump S U c Z i) (curv (aC S) hG V κ i)).symm
  · simp [pair0, ntr]

private theorem complexCurrent_gradient_zero_off_bump (U V : Cfg)
    (c : LBond S) (i κ : Fin 4) (x : Fine) (Z : Mat)
    (hx : (i, x) ∉ bumpTests S c κ) :
    complexCurrent_test_gradient S U V c i κ x Z = 0 := by
  have hl : ¬(coefficient S c i x ≠ 0 ∨ coefficient S c i (x + unit _ κ) ≠ 0) :=
    fun he => hx ((mem_bumpTests c κ i x).mpr he)
  obtain ⟨h₀, h₁⟩ := not_or.mp hl
  simp [complexCurrent_test_gradient, singleBump, Dfw, not_not.mp h₀, not_not.mp h₁, Ad]

private theorem complexCurrent_bump_integrand_sum
    (c : LBond S) (Z : Mat) (f : Fin 4 → Fin 4 → Fine → ℂ)
    {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ i κ x, (i, x) ∈ bumpTests S c κ → ‖f i κ x‖ ≤ M * (c.ac⁻¹)^3 * ‖Z‖)
    (hf₀ : ∀ i κ x, (i, x) ∉ bumpTests S c κ → f i κ x = 0) :
    ‖∑ i : Fin 4, ∑ κ : Fin 4, if κ ≠ i then ∑ x : Fine, (aC S)^4 * f i κ x else 0‖ ≤
      32 * M * (c.ac * ‖Z‖) := by
  classical
  have domain (i κ : Fin 4) :
      ‖∑ x : Fine, (aC S)^4 * f i κ x‖ ≤ 2 * M * (c.ac * ‖Z‖) := by
    let T := Finset.univ.filter fun x : Fine => (i, x) ∈ bumpTests S c κ
    have hT : T.card ≤ 2 * (S.L ^ c.scale)^4 := by
      have hi : Function.Injective (fun x : Fine => (i, x)) := fun _ _ h => congrArg Prod.snd h
      rw [← Finset.card_image_of_injective _ hi]
      refine (Finset.card_le_card ?_).trans (bumpTests_card c κ)
      rintro b hb
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hb
      exact (Finset.mem_filter.mp hx).2
    let K := a0 S ^ 4 * (M * (c.ac⁻¹)^3 * ‖Z‖)
    have hK : 0 ≤ K := by dsimp [K]; positivity [c.ac_pos]
    calc
      _ ≤ ∑ x : Fine, ‖(aC S)^4 * f i κ x‖ := norm_sum_le _ _
      _ = ∑ x ∈ T, ‖(aC S)^4 * f i κ x‖ := by
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro x _ hx
        rw [hf₀ i κ x (fun h => hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)), mul_zero, norm_zero]
      _ ≤ ∑ _ ∈ T, K := by
        refine Finset.sum_le_sum fun x hx => ?_
        rw [norm_mul, norm_pow, aC, Complex.norm_of_nonneg (a0_pos S).le]
        exact mul_le_mul_of_nonneg_left (hf i κ x (Finset.mem_filter.mp hx).2) (by positivity)
      _ ≤ (2 * ((S.L : ℝ)^c.scale)^4) * K := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hT) hK
      _ = _ := by
        have hc : c.ac = (S.L : ℝ)^c.scale * a0 S := rfl
        dsimp [K]
        rw [hc]
        field_simp [(a0_pos S).ne', (show 0 < (S.L : ℝ) from Nat.cast_pos.mpr S.Lpos).ne']
        <;> ring
  have hPos : 0 ≤ 2 * M * (c.ac * ‖Z‖) := by positivity [c.ac_pos]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => norm_sum_le _ _).trans ?_)
  calc
    _ ≤ ∑ i : Fin 4, ∑ κ : Fin 4, 2 * M * (c.ac * ‖Z‖) := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun κ _ => ?_
      split_ifs
      · exact domain i κ
      · rwa [norm_zero]
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

private theorem complexCurrent_one_bump_pair_bound (hG : G.LieInput)
    (U V : Cfg) (c : LBond S) (Z : Mat) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ i κ x, (i, x) ∈ bumpTests S c κ →
      ‖ntr (complexCurrent_test_gradient S U V c i κ x Z * curv (aC S) hG V κ i x)‖ ≤
        M * (c.ac⁻¹)^3 * ‖Z‖) :
    ‖pairForm1 (aC S) (singleBump S U c Z) (current (aC S) hG V)‖ ≤ 32 * M * (c.ac * ‖Z‖) := by
  rw [complexCurrent_one_bump_pair_formula S hG U V c Z]
  refine complexCurrent_bump_integrand_sum S c Z _ hM h fun i κ x hx => ?_
  rw [complexCurrent_gradient_zero_off_bump S U V c i κ x Z hx, Matrix.zero_mul]
  simp [ntr]

private theorem complexCurrent_one_bump_pair_sub_bound (hG : G.LieInput)
    (U V V' : Cfg) (c : LBond S) (Z : Mat) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ i κ x, (i, x) ∈ bumpTests S c κ →
      ‖ntr (complexCurrent_test_gradient S U V' c i κ x Z * curv (aC S) hG V' κ i x -
        complexCurrent_test_gradient S U V c i κ x Z * curv (aC S) hG V κ i x)‖ ≤
        M * (c.ac⁻¹)^3 * ‖Z‖) :
    ‖pairForm1 (aC S) (singleBump S U c Z) (current (aC S) hG V') -
      pairForm1 (aC S) (singleBump S U c Z) (current (aC S) hG V)‖ ≤
        32 * M * (c.ac * ‖Z‖) := by
  rw [complexCurrent_one_bump_pair_formula S hG U V' c Z, complexCurrent_one_bump_pair_formula S hG U V c Z]
  let J (V : Cfg) (i κ : Fin 4) (x : Fine) :=
    complexCurrent_test_gradient S U V c i κ x Z * curv (aC S) hG V κ i x
  have he :
      (∑ i : Fin 4, ∑ κ : Fin 4, if κ ≠ i then ∑ x : Fine, (aC S)^4 * ntr (J V' i κ x) else 0) -
        (∑ i : Fin 4, ∑ κ : Fin 4, if κ ≠ i then ∑ x : Fine, (aC S)^4 * ntr (J V i κ x) else 0) =
      ∑ i : Fin 4, ∑ κ : Fin 4, if κ ≠ i then
        ∑ x : Fine, (aC S)^4 * ntr (J V' i κ x - J V i κ x) else 0 := by
    simp only [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun κ _ => ?_
    split_ifs
    · rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun x _ => by rw [ntr_sub, mul_sub]
    · exact sub_self _
  change ‖_ - _‖ ≤ _
  rw [he]
  refine complexCurrent_bump_integrand_sum S c Z _ hM h fun i κ x hx => ?_
  simp [J, complexCurrent_gradient_zero_off_bump S U V c i κ x Z hx,
    complexCurrent_gradient_zero_off_bump S U V' c i κ x Z hx, ntr]

private theorem complexCurrent_test_pair_sum (hG : G.LieInput) (U V : Cfg) (ν : Layer) :
    complexCurrent_test_pair S hG U V ν =
      ∑ c, pairForm1 (aC S) (singleBump S U c (ν c)) (current (aC S) hG V) := by
  have hF : complexCurrentTestField S U ν = ∑ c, singleBump S U c (ν c) := by
    funext i x
    simp only [complexCurrentTestField, field, singleBump, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply]
  rw [complexCurrent_test_pair, hF, map_sum, LinearMap.sum_apply]

/-- The transported test pairing and its variation in the physical
weighted sum norms, under the plaquette and field-norm hypotheses. -/
theorem complexCurrent_test_pair_bounds_of_local
    (hG : G.LieInput) (hRM : 4 * S.L ≤ S.R * S.L ^ S.mM) (U : Cfg)
    (hU : LatticeKappa.IsGField G U) {ε δ : ℝ} (hε : 0 ≤ ε)
    (hεs : Real.sqrt N * ((S.L : ℝ)^2 * ε) ≤ 1 / 512) (hδ : 0 ≤ δ)
    {w : Bp S → ℝ} (hw : RetainedAverageWeight S δ w) (A A' : Form) (ν : Layer)
    (R : Set (LBond S)) (hν : ∀ c ∉ R, ν c = 0)
    (hP : ∀ c ∈ R, ∀ κ i x, (i,x) ∈ bumpTests S c κ →
      hs ((plaq U κ i x : Mat)-1) ≤ ((S.L : ℝ)^2*ε)*(a0 S/c.ac)^2)
    (hGrad : ∀ c ∈ R, ∀ i κ x, hs (gradientTerm S U c i κ x (ν c)) ≤ 2*1280*c.ac⁻¹*hs (ν c)) :
    let B := (S.L : ℝ)^2 * Real.exp ((δ / 8) * (8 * S.L + 7))
    B * landauFieldNorm U (fun _ => 1) A ≤ 1 / 4096 →
    B * landauFieldNorm U (fun _ => 1) A' ≤ 1 / 4096 →
    let V := AverageHolo.moveC U (aC S • A)
    let V' := AverageHolo.moveC U (aC S • A')
    ‖complexCurrent_test_pair S hG U V' ν‖ ≤ 128000 * currentDataNorm ν ∧
    ‖complexCurrent_test_pair S hG U V' ν - complexCurrent_test_pair S hG U V ν‖ ≤
      12800000 * B * landauFieldNorm U w (A' - A) *
        complexCurrentWeightedDataNorm S (fun y => (w y)⁻¹) ν := by
  intro B hA hA' V V'
  let M := landauFieldNorm U w (A' - A)
  have hM : 0 ≤ M := landauFieldNorm_nonneg _ _ (fun y => (hw.1 y).le) _
  have hp (c : LBond S) (i κ : Fin 4) (x : Fine) (hx : (i,x) ∈ bumpTests S c κ) :
      ‖ntr (complexCurrent_test_gradient S U V' c i κ x (ν c) * curv (aC S) hG V' κ i x)‖ ≤
        4000*(c.ac⁻¹)^3*‖ν c‖ ∧
      ‖ntr (complexCurrent_test_gradient S U V' c i κ x (ν c) * curv (aC S) hG V' κ i x -
        complexCurrent_test_gradient S U V c i κ x (ν c) * curv (aC S) hG V κ i x)‖ ≤
        400000*B*M/w (layerInitialCenter c)*(c.ac⁻¹)^3*‖ν c‖ := by
    by_cases hc : c ∈ R
    · exact complexCurrent_bump_integrands_of_base S hG hRM U hU hε hεs hδ hw A A' c κ i x (ν c)
        hx (hP c hc κ i x hx) (hGrad c hc i κ x) hA hA'
    · simp [hν c hc,complexCurrent_test_gradient,singleBump,Dfw,Ad,ntr]
  rw [complexCurrent_test_pair_sum S hG U V' ν, complexCurrent_test_pair_sum S hG U V ν]
  constructor
  · refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun c _ =>
      complexCurrent_one_bump_pair_bound S hG U V' c (ν c) (by norm_num)
        (fun i κ x hx => (hp c i κ x hx).1)).trans_eq ?_)
    unfold currentDataNorm
    norm_num [Finset.mul_sum]
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun c _ =>
    complexCurrent_one_bump_pair_sub_bound S hG U V V' c (ν c)
      (M := 400000 * B * M / w (layerInitialCenter c))
      (by have := (hw.1 (layerInitialCenter c)).le; dsimp [B]; positivity)
      (fun i κ x hx => (hp c i κ x hx).2)).trans_eq ?_)
  unfold complexCurrentWeightedDataNorm
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  ring

theorem complexCurrent_test_pair_bounds
    (hG : G.LieInput) (hRM : 4 * S.L ≤ S.R * S.L ^ S.mM) (U : Cfg)
    (hU : LatticeKappa.IsGField G U) {ε δ : ℝ} (hε : 0 ≤ ε)
    (hεs : Real.sqrt N * ((S.L : ℝ)^2 * ε) ≤ 1 / 512) (hδ : 0 ≤ δ)
    (hP : ∀ j ≤ S.k, PlaqBoundHS U (S.toDomSeq.Ω j) (ε * (a0 S / sp S.L S.k j)^2))
    {w : Bp S → ℝ} (hw : RetainedAverageWeight S δ w) (A A' : Form) (ν : Layer) :
    let B := (S.L : ℝ)^2 * Real.exp ((δ / 8) * (8 * S.L + 7))
    B * landauFieldNorm U (fun _ => 1) A ≤ 1 / 4096 →
    B * landauFieldNorm U (fun _ => 1) A' ≤ 1 / 4096 →
    let V := AverageHolo.moveC U (aC S • A)
    let V' := AverageHolo.moveC U (aC S • A')
    ‖complexCurrent_test_pair S hG U V' ν‖ ≤ 128000 * currentDataNorm ν ∧
    ‖complexCurrent_test_pair S hG U V' ν - complexCurrent_test_pair S hG U V ν‖ ≤
      12800000 * B * landauFieldNorm U w (A' - A) *
        complexCurrentWeightedDataNorm S (fun y => (w y)⁻¹) ν := by
  have hP' (c : LBond S) (κ i : Fin 4) (x : Fine) (hx : (i,x) ∈ bumpTests S c κ) :
      hs ((plaq U κ i x : Mat)-1) ≤ ((S.L : ℝ)^2*ε)*(a0 S/c.ac)^2 :=
    complexCurrent_bump_base_plaquette S hRM U hε hP c κ i x hx
  have hsmall : 18*Real.sqrt N*(S.L : ℝ)^2*ε ≤ 1 := by
    calc
      _ = 18*(Real.sqrt N*((S.L : ℝ)^2*ε)) := by ring
      _ ≤ 18*(1/512) := mul_le_mul_of_nonneg_left hεs (by norm_num)
      _ ≤ _ := by norm_num
  exact complexCurrent_test_pair_bounds_of_local S hG hRM U hU hε hεs hδ hw A A' ν Set.univ
    (by simp) (fun c _ κ i x hx => hP' c κ i x hx)
    (fun c _ i κ x => gradientTerm_bound S hRM U hU hε hsmall hP c i κ x (ν c))
end

end CoreLean.RetainedVariational
