module

public import CoreLean.RetainedCriticalCurrentInverse
public import CoreLean.CurrentPlaquettes
public import CoreLean.RetainedFluctuationPropagatorRealCurrent

@[expose] public section

/-! The curvature pairing of the transported test field and a supported current. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators
open BlockFormDirichlet LayerBump ConcretePairing PairConcrete
open LatticePaths BlockHolonomies SFBounds RegularAverages
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "a" => a0 S

private theorem four_site_bound (x : Fine) (μ : Fin 4) :
    dist (S.ef (x + unit _ μ)) (S.ef x) ≤ a := by
  rw [ef_add_unit, dist_comm]
  simpa only [sp, pow_zero, one_mul] using (S.dist_bend 0 (S.ef x) μ)

/-- The plaquettes meeting the two translates of a bump belong to its previous layer. -/
theorem bump_plaquette_in_previous (hRM : 4 * S.L ≤ S.R * S.L ^ S.mM)
    (c : LBond S) (μ ν : Fin 4) (x : Fine)
    (h : coefficient S c ν x ≠ 0 ∨ coefficient S c ν (x + unit _ μ) ≠ 0) :
    PlaqIn (S.toDomSeq.Ω (c.scale - 1)) μ ν x := by
  by_cases hc : c.scale = 0
  · have hu : S.toDomSeq.Ω (c.scale - 1) = Set.univ := by
      ext y
      rw [hc, Nat.zero_sub, S.mem_toDomSeq_Ω, S.Ω_zero]
      simp
    rw [hu]
    exact ⟨trivial, trivial, trivial, trivial⟩
  have ha : 3 * a ≤ c.ac := by
    have hL : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
    have hL1 : (1 : ℝ) ≤ S.L := by linarith
    have hp : (S.L : ℝ) ≤ (S.L : ℝ) ^ c.scale := by
      simpa only [pow_one] using pow_le_pow_right₀ hL1 (Nat.one_le_iff_ne_zero.mpr hc)
    exact mul_le_mul_of_nonneg_right (hL.trans hp) (a0_pos S).le
  have hx : dist (S.ef x) (center S c) ≤ a + c.ac / 2 := by
    rcases h with h | h
    · have e := S.mem_Δ_dist (coefficient_center_block S c h).2
      change dist (S.ef x) (center S c) ≤ c.ac / 2 at e
      exact e.trans (by linarith [(a0_pos S).le])
    · have h₀ := four_site_bound (S := S) x μ
      have h₁ := S.mem_Δ_dist (coefficient_center_block S c h).2
      change dist (S.ef (x + unit _ μ)) (center S c) ≤ c.ac / 2 at h₁
      exact (dist_triangle _ (S.ef (x + unit _ μ)) _).trans (by rw [dist_comm (S.ef x)] ; linarith)
  have hnear (y : Fine) (hy : dist (S.ef y) (S.ef x) ≤ 2 * a) :
      y ∈ S.toDomSeq.Ω (c.scale - 1) := by
    apply S.mem_toDomSeq_Ω.mpr
    apply S.layer_bonds_i_four hRM c.property.1 (center_mem_layer S c)
    change dist (S.ef y) (center S c) ≤ 3 * c.ac
    exact (dist_triangle _ (S.ef x) _).trans (by linarith [c.ac_pos.le])
  refine ⟨hnear x (by rw [dist_self]; exact mul_nonneg (by norm_num) (a0_pos S).le),
    hnear _ ((four_site_bound x μ).trans (by linarith [(a0_pos S).le])),
    hnear _ ((four_site_bound x ν).trans (by linarith [(a0_pos S).le])), ?_⟩
  exact hnear _ ((dist_triangle _ (S.ef (x + unit _ μ)) _).trans
    (by linarith [four_site_bound (x + unit _ μ) ν, four_site_bound x μ]))

private theorem supportCurvature_hs_at (hG : G.LieInput) (W : Set Fine) (U : Cfg)
    (hU : LatticeKappa.IsGField G U) (μ ν : Fin 4) (x : Fine) (C : ℝ) (hC : 0 ≤ C)
    (h : PlaqIn W μ ν x → hs ((plaq U μ ν x : Mat) - 1) ≤ a ^ 2 * C) :
    hs (supportCurvature S hG W U μ ν x) ≤ C := by
  classical
  by_cases hx : PlaqIn W μ ν x
  · simp only [supportCurvature, ite_eq_left hx, curv, aC]
    rw [RegularAverages.hs_smul, norm_inv, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (a0_pos S).le, ← inv_pow]
    refine (mul_le_mul_of_nonneg_left ((hs_proj_le hG _).trans
      ((hs_imW_le (LatticePaths.hol_isU (fun i y => G.unitary _ (hU i y)) _)).trans
        (h hx))) (by positivity)).trans_eq ?_
    field_simp [(a0_pos S).ne']
  · simpa [supportCurvature, hx, CoreLean.SupportCont.hs_zero] using hC

private theorem supportCurvature_of_bump (hG : G.LieInput) (W : Set Fine) (U : Cfg)
    (hU : LatticeKappa.IsGField G U)
    (hRM : 4 * S.L ≤ S.R * S.L ^ S.mM) {εp : ℝ} (hεp : 0 ≤ εp)
    (hP : ∀ j ≤ S.k, PlaqBoundHS U (W ∩ S.toDomSeq.Ω j)
      (εp * (a / sp S.L S.k j) ^ 2))
    (c : LBond S) (μ ν : Fin 4) (x : Fine)
    (h : coefficient S c ν x ≠ 0 ∨ coefficient S c ν (x + unit _ μ) ≠ 0) :
    hs (supportCurvature S hG W U μ ν x) ≤ (S.L : ℝ) ^ 2 * εp / c.ac ^ 2 := by
  apply supportCurvature_hs_at _ _ _ hU _ _ _ _ (by positivity)
  intro hW
  have hprev := bump_plaquette_in_previous hRM c μ ν x h
  have hb := hP _ ((Nat.sub_le _ _).trans c.property.1) μ ν x
    ⟨⟨hW.1, hprev.1⟩, ⟨hW.2.1, hprev.2.1⟩,
      ⟨hW.2.2.1, hprev.2.2.1⟩, ⟨hW.2.2.2, hprev.2.2.2⟩⟩
  have ha : 0 < a := a0_pos S
  have hsp : 0 < sp S.L S.k (c.scale - 1) := Lattices.sp_pos S.Lpos _
  have hscale : c.ac ≤ (S.L : ℝ) * sp S.L S.k (c.scale - 1) := by
    by_cases hc : c.scale = 0
    · have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
      change sp S.L S.k c.scale ≤ _
      rw [hc, Nat.zero_sub]
      exact le_mul_of_one_le_left (Lattices.sp_pos S.Lpos _).le hL
    · change sp S.L S.k c.scale ≤ _
      rw [← SeqDom.sp_succ, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hc)]
  have hrat : a / sp S.L S.k (c.scale - 1) ≤ (S.L : ℝ) * a / c.ac := by
    apply (le_div_iff₀ c.ac_pos).2
    calc
      _ ≤ (a / sp S.L S.k (c.scale - 1)) *
          ((S.L : ℝ) * sp S.L S.k (c.scale - 1)) := by gcongr
      _ = _ := by field_simp
  refine hb.trans ((mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) hrat 2) hεp).trans_eq ?_)
  ring

/-- The two translated supports read by the forward difference of one bump. -/
def bumpTests (S : SeqDom) (c : LBond S) (κ : Fin 4) :
    Finset (Fin 4 × Site (SequenceAverages.N0 S)) := by
  classical
  exact
  bumpSupport S c ∪ (bumpSupport S c).image (fun b => (b.1, b.2 - unit _ κ))

theorem mem_bumpTests (c : LBond S) (κ ν : Fin 4) (x : Fine) :
    (ν, x) ∈ bumpTests S c κ ↔
      coefficient S c ν x ≠ 0 ∨ coefficient S c ν (x + unit _ κ) ≠ 0 := by
  classical
  simp only [bumpTests, Finset.mem_union, mem_bumpSupport, Finset.mem_image]
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨⟨ν', x'⟩, hb, he⟩
    have hi := congrArg Prod.fst he
    have hx := congrArg Prod.snd he
    change ν' = ν at hi
    change x' - unit _ κ = x at hx
    rw [← hi, ← sub_eq_iff_eq_add.mp hx]
    exact hb
  · intro h
    exact ⟨(ν, x + unit _ κ), h,
      Prod.ext rfl (add_sub_cancel_right _ _)⟩

theorem bumpTests_card (c : LBond S) (κ : Fin 4) :
    (bumpTests S c κ).card ≤ 2 * (S.L ^ c.scale) ^ 4 := by
  unfold bumpTests
  have h₀ := bumpSupport_card S c
  have h₁ := (Finset.card_image_le (f := fun b : Fin 4 × Fine => (b.1, b.2 - unit _ κ))
    (s := bumpSupport S c)).trans h₀
  exact (Finset.card_union_le _ _).trans (by omega)

-- Only the two translated supports contribute to a directional derivative.
private theorem test_direction_pair_bound (hG : G.LieInput) (W : Set Fine) (U : Cfg)
    (hU : LatticeKappa.IsGField G U)
    (hRM : 4 * S.L ≤ S.R * S.L ^ S.mM)
    {εp : ℝ} (hεp : 0 ≤ εp)
    (hP : ∀ j ≤ S.k, PlaqBoundHS U (W ∩ S.toDomSeq.Ω j)
      (εp * (a / sp S.L S.k j) ^ 2))
    (v : LBond S → Mat) (κ i : Fin 4)
    (hGrad : ∀ c x, PlaqIn W κ i x →
      hs (gradientTerm S U c i κ x (v c)) ≤ 2 * 1280 * c.ac⁻¹ * ‖v c‖) :
    ‖pair0 (aC S) (Dfw (aC S) U κ (field S U v i)) (supportCurvature S hG W U κ i)‖ ≤
      4 * 1280 * (S.L : ℝ) ^ 2 * εp * currentDataNorm v := by
  classical
  let T (c : LBond S) := (Finset.univ : Finset Fine).filter (fun x => (i, x) ∈ bumpTests S c κ)
  let Φ (c : LBond S) (x : Fine) :=
    (aC S)^4 * ntr (gradientTerm S U c i κ x (v c) * supportCurvature S hG W U κ i x)
  have ha : 0 < a := a0_pos S
  have hcard (c : LBond S) : (T c).card ≤ 2 * (S.L ^ c.scale) ^ 4 := by
    have hinj : Function.Injective (fun x : Fine => (i, x)) :=
      fun _ _ h => congrArg Prod.snd h
    rw [← Finset.card_image_of_injective _ hinj]
    refine (Finset.card_le_card ?_).trans (bumpTests_card c κ)
    intro b hb
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hb
    exact (Finset.mem_filter.mp hx).2
  have hExp (x : Fine) : Dfw (aC S) U κ (field S U v i) x =
      ∑ c, gradientTerm S U c i κ x (v c) := by
    unfold Dfw field gradientTerm
    rw [← RelativeAverage.AdL_apply, map_sum, ← Finset.sum_sub_distrib, Finset.smul_sum]
    simp only [RelativeAverage.AdL_apply, Dfw]
  have hApply (c : LBond S) :
      ‖∑ x, Φ c x‖ ≤ (4 * 1280 * (S.L : ℝ) ^ 2 * εp) * (c.ac * ‖v c‖) := by
    let K := a ^ 4 * (2 * 1280 * c.ac⁻¹ * ‖v c‖) * ((S.L : ℝ) ^ 2 * εp / c.ac ^ 2)
    have hK : 0 ≤ K := by dsimp only [K]; positivity [c.ac_pos]
    have hΦ0 (x : Fine) (hx : x ∉ T c) : Φ c x = 0 := by
      have hn : (i, x) ∉ bumpTests S c κ := fun he => hx
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩)
      have hh : ¬(coefficient S c i x ≠ 0 ∨ coefficient S c i (x + unit _ κ) ≠ 0) :=
        fun he => hn ((mem_bumpTests c κ i x).mpr he)
      have h₁ := not_not.mp (not_or.mp hh).1
      have h₂ := not_not.mp (not_or.mp hh).2
      simp [Φ, gradientTerm, Dfw, h₁, h₂, Ad, ntr]
    calc
      _ ≤ ∑ x, ‖Φ c x‖ := norm_sum_le _ _
      _ = ∑ x ∈ T c, ‖Φ c x‖ := by
        symm
        exact Finset.sum_subset (Finset.filter_subset _ _) fun x _ hx => by rw [hΦ0 x hx, norm_zero]
      _ ≤ ∑ x ∈ T c, K := by
        refine Finset.sum_le_sum fun x hx => ?_
        by_cases hW : PlaqIn W κ i x
        · have hx' := (mem_bumpTests c κ i x).mp (Finset.mem_filter.mp hx).2
          have hh := supportCurvature_of_bump hG W U hU hRM hεp hP c κ i x hx'
          unfold Φ
          rw [norm_mul, norm_pow, aC, Complex.norm_of_nonneg ha.le]
          unfold K
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left ((norm_ntr_mul_le _ _).trans
            (mul_le_mul (hGrad c x hW) hh (hs_nonneg _) (by positivity [c.ac_pos])))
            (pow_nonneg ha.le 4)
        · simp [Φ, supportCurvature, hW, ntr, hK]
      _ ≤ (2 * ((S.L : ℝ) ^ c.scale) ^ 4) * K := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard c) hK
      _ = _ := by
        have hc : c.ac = (S.L : ℝ) ^ c.scale * a := rfl
        have hp : (S.L : ℝ) ^ c.scale ≠ 0 := (pow_pos (by exact_mod_cast S.Lpos) _).ne'
        dsimp only [K]
        rw [hc]
        field_simp [ha.ne', hp]
        ring
  unfold pair0
  simp only [hExp, Finset.sum_mul, ntr_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  change ‖∑ c, ∑ x, Φ c x‖ ≤ _
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun c _ => hApply c).trans_eq
    (by simp only [currentDataNorm, Finset.mul_sum]))

-- Test the backward difference by the forward difference in each direction.
/-- The supported curvature pairing of a transported test field is bounded
in the physical weighted sum norm of its layer data. -/
theorem supportCurrent_pair_of_gradient (hG : G.LieInput) (W : Set Fine) (U : Cfg)
    (hU : LatticeKappa.IsGField G U)
    (hRM : 4 * S.L ≤ S.R * S.L ^ S.mM)
    {εp : ℝ} (hεp : 0 ≤ εp)
    (hP : ∀ j ≤ S.k, PlaqBoundHS U (W ∩ S.toDomSeq.Ω j)
      (εp * (a / sp S.L S.k j) ^ 2))
    (v : LBond S → Mat)
    (hGrad : ∀ c i κ x, PlaqIn W κ i x →
      hs (gradientTerm S U c i κ x (v c)) ≤ 2 * 1280 * c.ac⁻¹ * ‖v c‖) :
    ‖pairForm1 (aC S) (field S U v) (supportCurrent S hG W U)‖ ≤
      64 * 1280 * (S.L : ℝ) ^ 2 * εp * currentDataNorm v := by
  classical
  let B := 4 * 1280 * (S.L : ℝ) ^ 2 * εp * currentDataNorm v
  have hB : 0 ≤ B := by
    dsimp only [B]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun b _ =>
      mul_nonneg b.ac_pos.le (norm_nonneg _))
  have h (κ i : Fin 4) :
      ‖pair0 (aC S) (Dfw (aC S) U κ (field S U v i)) (supportCurvature S hG W U κ i)‖ ≤ B :=
    test_direction_pair_bound hG W U hU hRM hεp hP v κ i (fun c x => hGrad c i κ x)
  have heq :
      pairForm1 (aC S) (field S U v) (supportCurrent S hG W U) =
        ∑ i : Fin 4, ∑ κ : Fin 4, if κ ≠ i then
          pair0 (aC S) (Dfw (aC S) U κ (field S U v i)) (supportCurvature S hG W U κ i)
          else 0 := by
    rw [pairForm1_apply]
    unfold pair1 supportCurrent Ds2
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show (fun x => ∑ κ, if κ ≠ i then Dbw (aC S) U κ (supportCurvature S hG W U κ i) x else 0) =
        (fun x => ∑ κ, (if κ ≠ i then Dbw (aC S) U κ (supportCurvature S hG W U κ i)
          else fun _ => 0) x) from by
      funext x
      refine Finset.sum_congr rfl fun κ _ => ?_
      split_ifs <;> rfl]
    rw [pair0_sum_right]
    refine Finset.sum_congr rfl fun κ _ => ?_
    split_ifs
    · exact (pair0_Dfw (aC S) U κ (field S U v i) (supportCurvature S hG W U κ i)).symm
    · simp [pair0, ntr]
  rw [heq]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => norm_sum_le _ _).trans ?_)
  calc
    _ ≤ ∑ _ : Fin 4, ∑ _ : Fin 4, B := by
      gcongr with i _ κ _
      split_ifs
      · exact h κ i
      · simp [hB]
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, B]
                ring

end

end CoreLean.RetainedVariational
