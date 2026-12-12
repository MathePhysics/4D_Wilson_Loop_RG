import CoreLean.RetainedStraddlingRegularity
import CoreLean.RegionalPlaqAverages

/-! # `lem:layer-pair`(i), P3B7: the plaquettes of the averages from local plaquette bounds

`prop:regular-averages`(ii) on a sequence: the plaquette `p'_{μν}(y)` of the averages `M^J(U)` at a site `y` of the
level `J` is bounded by `2L²α₀` if the plaquettes of `U` on a set `Z` are bounded by `α₀(a₀/a_d)²`, `d + 1 ≥ J`, and `Z`
contains the sites of the blocks of order `J` of the corners of `p'` (`RegionalPlaqAveragesAt`, the region `Rq` of a
plaquette, read on the sequence as in `retained_parent_region_regular_at_scale_of_local_plaquettes`); these sites lie
within `(3/2)a_J` of `y`.
* `offset_bound_plaqRegion`, `plaq_region_distance`, `averaged_plaq_of_local`. -/

open Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.RetainedStraddlingRegularity

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages LevelsBridge
  LatticePaths LatticeKappa BlockPaths RelativeAverage RegularAverages AxialReference
  AxialStraightLattice BoxGeometry RetainedGauge RetainedAxialSmallness
  RetainedInteriorStraddling RetainedRegionalRegularAverages RetainedCloseTransports

variable {N : ℕ}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ
local notation "Level[" S "," j "]" => Site (nn (hS S) (SeqDom.mT S) (SeqDom.k S) j)
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)

theorem base_same_point' (S : SeqDom) (c : Fin 4 → ℤ) {nl : ℕ}
    (hnl : nl ≤ S.k) {l : ℕ} (hl : l ≤ nl) :
    levelPoint S l (baseOf (hS S) S.mT S.k c nl l) =
      levelPoint S nl (baseOf (hS S) S.mT S.k c nl nl) := by
  refine Nat.decreasingInduction' (motive := fun q =>
    levelPoint S q (baseOf (hS S) S.mT S.k c nl q) =
      levelPoint S nl (baseOf (hS S) S.mT S.k c nl nl)) ?_ hl rfl
  intro q hq _ ih
  rw [← base_up (hS S) S.mT S.k c nl q hq (hq.trans_le hnl),
    levelPoint_up S (hq.trans_le hnl), ih]

theorem offset_bound_plaqRegion {h nl : ℕ} {μ ν : Fin 4} {x : Fin 4 → ℤ}
    (hx : RegularAverages.InR h nl μ ν 0 x) (σ : Fin 4) :
    |(x σ : ℝ)| ≤ 3 / 2 * ((Lz h : ℤ) : ℝ) ^ nl := by
  have hPow₀ : 0 ≤ Lz h ^ nl := pow_nonneg (Lz_pos h).le _
  have hPow : 0 ≤ ((Lz h : ℤ) : ℝ) ^ nl := by exact_mod_cast hPow₀
  have hH₀ : 2 * Hw h nl 0 = Lz h ^ nl - 1 := by simpa using two_Hw h nl 0
  have hH : 2 * (Hw h nl 0 : ℝ) = ((Lz h : ℤ) : ℝ) ^ nl - 1 := by exact_mod_cast hH₀
  have hLow : -(Hw h nl 0) ≤ x σ := (hx σ).1
  have hUp : x σ ≤ Lz h ^ nl + Hw h nl 0 := by
    have hσ := (hx σ).2
    split_ifs at hσ <;> linarith only [hσ, hPow₀]
  have hLow' : -(Hw h nl 0 : ℝ) ≤ (x σ : ℝ) := by exact_mod_cast hLow
  have hUp' : (x σ : ℝ) ≤ ((Lz h : ℤ) : ℝ) ^ nl + (Hw h nl 0 : ℝ) := by exact_mod_cast hUp
  rw [abs_le]
  constructor <;> linarith only [hH, hLow', hUp', hPow]

/-- The sites of the region of a plaquette of the level `J` lie within `(3/2)a_J` of its first corner. -/
theorem plaq_region_distance (S : SeqDom) {J : ℕ} (hJ : J ≤ S.k) (μ ν : Fin 4) (y : Level[S,J])
    (c : Fin 4 → ℤ) (hc : baseOf (hS S) S.mT S.k c J J = y)
    (x : Fin 4 → ℤ) (hx : RegularAverages.InR (hS S) J μ ν 0 x) :
    dist (S.ef (img (hS S) (baseOf (hS S) S.mT S.k c J 0) 0 x)) (levelPoint S J y) ≤
      3 / 2 * sp S.L S.k J := by
  let base := baseOf (hS S) S.mT S.k c J
  have hBase : levelPoint S 0 (base 0) = levelPoint S J y := by
    rw [base_same_point' S c hJ (Nat.zero_le _), hc]
  have hImg : img (hS S) (base 0) 0 x = ofs (base 0) x := by
    unfold img qt
    simp
  change dist (levelPoint S 0 (img (hS S) (base 0) 0 x)) (levelPoint S J y) ≤ _
  rw [hImg, levelPoint_ofs S (Nat.zero_le _), hBase, dist_eq_norm, add_sub_cancel_left]
  refine (pi_norm_le_iff_of_nonneg (by
    exact mul_nonneg (by norm_num : 0 ≤ (3 / 2 : ℝ)) (Lattices.sp_pos S.Lpos _).le)).2 ?_
  intro σ
  have hL : ((Lz (hS S) : ℤ) : ℝ) = S.L := by
    simp only [Lz, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]
    exact_mod_cast (L_eq S).symm
  have hσ := offset_bound_plaqRegion hx σ
  rw [hL] at hσ
  have hs₀ := Lattices.sp_pos (k := S.k) S.Lpos 0
  refine (Lattices.norm_coe_le _).trans ?_
  rw [abs_mul, abs_of_pos hs₀]
  have H := mul_le_mul_of_nonneg_right hσ hs₀.le
  simpa only [Lattices.sp, pow_zero, one_mul, mul_assoc] using H

theorem fine_ratio_sq' (S : SeqDom) (j : ℕ) :
    (a0 S / sp S.L S.k j) ^ 2 = (((S.L : ℝ) ^ 2)⁻¹) ^ j := by
  have hsp : a0 S / sp S.L S.k j = ((S.L : ℝ) ^ j)⁻¹ := by
    change eta S.L S.k / ((S.L : ℝ) ^ j * eta S.L S.k) = _
    field_simp [(eta_pos (k := S.k) S.Lpos).ne']
  rw [hsp, ← inv_pow, ← inv_pow, ← pow_mul, ← pow_mul, Nat.mul_comm j 2]

/-- **The plaquette of the averages from the local plaquette bounds** (see the module documentation). -/
theorem averaged_plaq_of_local [NeZero N] {G : GaugeGroup N} (S : SeqDom) (U : Cfg[S]) {ε α₀ : ℝ}
    (hRegional : RegionalPlaqAveragesAt G (hS S) ε) (hU : LatticeKappa.IsGField G U)
    (hα₀ : 0 ≤ α₀) (hαε : (S.L : ℝ) ^ 2 * α₀ ≤ ε)
    {J : ℕ} (hJ : J ≤ S.k) (y : Level[S,J]) {μ ν : Fin 4} (hμν : μ ≠ ν)
    {d : ℕ} (hJd : J ≤ d + 1) (Z : Set (Site (SequenceAverages.N0 S)))
    (hReg : ∀ x, RegularAverages.InR (hS S) J μ ν 0 x →
      img (hS S) (baseOf (hS S) S.mT S.k (fun σ => (y σ).val) J 0) 0 x ∈ Z)
    (hPlaquettes : ∀ ν' κ x, ν' ≠ κ → PlaqIn Z ν' κ x →
      hs ((plaq U ν' κ x : Mat) - 1) ≤ α₀ * (a0 S / sp S.L S.k d) ^ 2) :
    hs ((plaq (averaged S U J) μ ν y : Mat) - 1) ≤ 2 * ((S.L : ℝ) ^ 2 * α₀) := by
  let h := hS S
  let c : Fin 4 → ℤ := fun σ => (y σ).val
  let base := baseOf h S.mT S.k c J
  let K : ℝ := (((2 * h + 1 : ℕ) : ℝ) ^ 2)⁻¹
  let α : ℝ := (S.L : ℝ) ^ 2 * α₀ * K ^ (d + 1 - J)
  have hTop : base J = y := by
    funext σ
    simp [base, baseOf, c]
  have hSize : ∀ l < J, 4 * h + 4 ≤ nn h S.mT S.k l := by
    intro l hl
    have hExp : 2 ≤ S.mT + (S.k - l) := by have := S.one_le_mT; omega
    have hPow := Nat.pow_le_pow_right S.Lpos hExp
    have hL := L_eq S
    have h3 := S.three_le_L
    change 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l
    rw [nn, ← L_eq]
    nlinarith only [hL, h3, hPow]
  have hK : K = (((S.L : ℝ)) ^ 2)⁻¹ := by
    change (((2 * hS S + 1 : ℕ) : ℝ) ^ 2)⁻¹ = _
    rw [← L_eq]
  have hLpos : 0 < (S.L : ℝ) := by exact_mod_cast S.Lpos
  have hK₀ : 0 ≤ K := by positivity
  have hK₁ : K ≤ 1 := by
    rw [hK]; exact inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast (Nat.one_le_of_lt S.Lpos)))
  have hα : 0 ≤ α := by positivity
  have hαle : α ≤ (S.L : ℝ) ^ 2 * α₀ :=
    mul_le_of_le_one_right (by positivity) (pow_le_one₀ hK₀ hK₁)
  have hαc : α ≤ ε := hαle.trans hαε
  have hScale : α * K ^ J = α₀ * (a0 S / sp S.L S.k d) ^ 2 := by
    have hCancel : (S.L : ℝ) ^ 2 * K = 1 := by
      rw [hK, mul_inv_cancel₀ (pow_ne_zero 2 hLpos.ne')]
    rw [fine_ratio_sq' S d, ← hK]
    dsimp only [α]
    calc (S.L : ℝ) ^ 2 * α₀ * K ^ (d + 1 - J) * K ^ J = α₀ * ((S.L : ℝ) ^ 2 * K) * K ^ d := by
          rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hJd, pow_succ]; ring
      _ = α₀ * K ^ d := by rw [hCancel, mul_one]
  have hShift0 (x : Fin 4 → ℤ) (σ : Fin 4) : img h (base 0) 0 (x + Pi.single σ 1) =
      img h (base 0) 0 x + unit _ σ := by
    simpa only [pow_zero, one_smul] using (img_unit (base 0) (AxialRegular.lat_zero' x) σ).symm
  have hBase : ∀ ν' κ x, Lat (Lz h) 0 x → RegularAverages.InR h J μ ν 0 x →
      RegularAverages.InR h J μ ν 0 (x + Pi.single ν' 1) → RegularAverages.InR h J μ ν 0 (x + Pi.single κ 1) →
      RegularAverages.InR h J μ ν 0 (x + Pi.single ν' 1 + Pi.single κ 1) →
      hs (((plaq U ν' κ (img h (base 0) 0 x) : GLN) : Mat) - 1) ≤ α * K ^ J := by
    intro ν' κ x _ r₀ r₁ r₂ r₃
    by_cases hνκ : ν' = κ
    · subst κ; rw [plaq_self, Units.val_one, sub_self, hs_zero']
      positivity
    · rw [hScale]
      apply hPlaquettes ν' κ (img h (base 0) 0 x) hνκ
      refine ⟨hReg x r₀, ?_, ?_, ?_⟩
      · rw [← hShift0 x ν']; exact hReg _ r₁
      · rw [← hShift0 x κ]; exact hReg _ r₂
      · rw [← hShift0 x ν', ← hShift0 (x + Pi.single ν' 1) κ]; exact hReg _ r₃
  obtain ⟨-, hPlaq⟩ := hRegional S.mT S.k J μ ν hJ hSize c U α hU hα hαc hBase J le_rfl
  have hPow : 0 ≤ Lz h ^ J := pow_nonneg (Lz_pos h).le _
  have hReg0 (v : Fin 4 → ℤ) (hv : ∀ σ, 0 ≤ v σ ∧ v σ ≤ (if σ = μ ∨ σ = ν then Lz h ^ J else 0)) :
      RegularAverages.InR h J μ ν J v := by
    intro σ
    rw [Hw_self]
    have := hv σ
    constructor <;> linarith [this.1, this.2]
  have hz (σ : Fin 4) : 0 ≤ (0 : Fin 4 → ℤ) σ ∧ (0 : Fin 4 → ℤ) σ ≤ (if σ = μ ∨ σ = ν then Lz h ^ J else 0) := by
    simp only [Pi.zero_apply, le_refl, true_and]; split_ifs <;> simp [hPow]
  have h1 (σ : Fin 4) : 0 ≤ (0 + Lz h ^ J • Pi.single μ 1 : Fin 4 → ℤ) σ ∧
      (0 + Lz h ^ J • Pi.single μ 1 : Fin 4 → ℤ) σ ≤ (if σ = μ ∨ σ = ν then Lz h ^ J else 0) := by
    by_cases hσ : σ = μ
    · subst σ; simp [hPow]
    · simp [Pi.single_eq_of_ne hσ, hσ]; split_ifs <;> simp [hPow]
  have h2 (σ : Fin 4) : 0 ≤ (0 + Lz h ^ J • Pi.single ν 1 : Fin 4 → ℤ) σ ∧
      (0 + Lz h ^ J • Pi.single ν 1 : Fin 4 → ℤ) σ ≤ (if σ = μ ∨ σ = ν then Lz h ^ J else 0) := by
    by_cases hσ : σ = ν
    · subst σ; simp [hPow]
    · simp [Pi.single_eq_of_ne hσ, hσ]; split_ifs <;> simp [hPow]
  have h3 (σ : Fin 4) : 0 ≤ (0 + Lz h ^ J • Pi.single μ 1 + Lz h ^ J • Pi.single ν 1 : Fin 4 → ℤ) σ ∧
      (0 + Lz h ^ J • Pi.single μ 1 + Lz h ^ J • Pi.single ν 1 : Fin 4 → ℤ) σ ≤
        (if σ = μ ∨ σ = ν then Lz h ^ J else 0) := by
    by_cases hσ : σ = μ
    · subst σ; simp [hPow, Pi.single_eq_of_ne hμν]
    · by_cases hσ' : σ = ν
      · subst σ; simp [hPow, Pi.single_eq_of_ne hσ]
      · simp [Pi.single_eq_of_ne hσ, Pi.single_eq_of_ne hσ', hσ, hσ']
  have HP := hPlaq μ ν 0 (fun σ => dvd_zero _) (hReg0 0 hz) (hReg0 _ h1) (hReg0 _ h2) (hReg0 _ h3)
  have he : img h (base J) J 0 = y := by
    have hz0 : qt h J 0 = 0 := by funext σ; simp [qt]
    rw [img, hz0, ofs_zero, hTop]
  rw [he, Nat.sub_self, pow_zero, mul_one] at HP
  calc hs ((plaq (averaged S U J) μ ν y : Mat) - 1) ≤ 2 * α := by simpa only [averaged] using HP
    _ ≤ 2 * ((S.L : ℝ) ^ 2 * α₀) := by linarith

end CoreLean.RetainedStraddlingRegularity

end
