import CoreLean.RegionalPlaqAverages
import CoreLean.RetainedStraddlingRegularity

/-! # The plaquettes of `V^{(n)} = M^n(U)` at an arbitrary plaquette of `T^{(n)}`

`prop:regular-averages`(ii) with `i = 0`, `j = n`, for the actual averages: if the plaquettes of `U` with corners in
the blocks of order `n` of the four corners of a plaquette `p'` of `T^{(n)}` are at most `α₀(a₀/a_n)²`, then
`|V^{(n)}(∂p') − 1| ≤ 2α₀` (`RegionalPlaqAveragesAt` at its top level). -/

open Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.RetainedStraddlingRegularity

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages LevelsBridge
  LatticePaths LatticeKappa BlockPaths RelativeAverage RegularAverages AxialReference
  AxialStraightLattice BoxGeometry RetainedGauge RetainedAxialSmallness
  RetainedInteriorStraddling RetainedRegionalRegularAverages

variable {N : ℕ}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ
local notation "Level[" S "," j "]" => Site (nn (hS S) (SeqDom.mT S) (SeqDom.k S) j)
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)

/-- The fine site of the point `x` of the region of the plaquette at `y` (level `n`). -/
def plaqRegionSite (S : SeqDom) (n : ℕ) (y : Level[S,n]) (x : Fin 4 → ℤ) : Site (SequenceAverages.N0 S) :=
  img (hS S) (baseOf (hS S) S.mT S.k (fun ν => (y ν).val) n 0) 0 x

lemma ratio_sq_eq (S : SeqDom) (j : ℕ) : (a0 S / sp S.L S.k j) ^ 2 = (((S.L : ℝ) ^ 2)⁻¹) ^ j := by
  have hL : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have heta : 0 < eta S.L S.k := eta_pos S.Lpos
  change (eta S.L S.k / ((S.L : ℝ) ^ j * eta S.L S.k)) ^ 2 = _
  rw [div_mul_cancel_right₀ heta.ne', inv_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm]

/-- **`prop:regular-averages`(ii) at a plaquette of `T^{(n)}`**: the plaquette `p_{μν}(y)` of `M^n(U)` is at most
`2α₀` when the plaquettes of `U` in a set `Z` containing the blocks of order `n` of its corners are at most
`α₀(a₀/a_n)²`. -/
theorem plaq_average_at [NeZero N] {G : GaugeGroup N} (S : SeqDom) (U : Cfg[S]) {ε α₀ : ℝ}
    (hRegional : RegionalPlaqAveragesAt G (hS S) ε) (hU : LatticeKappa.IsGField G U)
    (hα₀ : 0 ≤ α₀) (hαε : α₀ ≤ ε) {n : ℕ} (hn : n ≤ S.k) (y : Level[S,n]) (μ ν : Fin 4)
    (Z : Set (Site (SequenceAverages.N0 S)))
    (hReg : ∀ x, Rq (hS S) n μ ν 0 x → plaqRegionSite S n y x ∈ Z)
    (hPlaquettes : ∀ ν' κ x, ν' ≠ κ → PlaqIn Z ν' κ x →
      hs ((plaq U ν' κ x : Mat) - 1) ≤ α₀ * (a0 S / sp S.L S.k n) ^ 2) :
    hs ((plaq (averaged S U n) μ ν y : Mat) - 1) ≤ 2 * α₀ := by
  by_cases hμν : μ = ν
  · subst hμν
    rw [plaq_self, Units.val_one, sub_self, hs_zero']
    positivity
  let h := hS S
  let c : Fin 4 → ℤ := fun ν => (y ν).val
  let base := baseOf h S.mT S.k c n
  let K : ℝ := (((2 * h + 1 : ℕ) : ℝ) ^ 2)⁻¹
  have hTop : base n = y := by
    funext ν
    simp [base, baseOf, c]
  have hSize : ∀ l < n, 4 * h + 4 ≤ nn h S.mT S.k l := by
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
  have hScale : α₀ * K ^ n = α₀ * (a0 S / sp S.L S.k n) ^ 2 := by rw [ratio_sq_eq, hK]
  have hShift0 (x : Fin 4 → ℤ) (ν : Fin 4) : img h (base 0) 0 (x + Pi.single ν 1) =
      img h (base 0) 0 x + unit _ ν := by
    simpa only [pow_zero, one_smul] using (img_unit (base 0) (AxialRegular.lat_zero' x) ν).symm
  have hBase : ∀ ν' κ x, Lat (Lz h) 0 x → Rq h n μ ν 0 x →
      Rq h n μ ν 0 (x + Pi.single ν' 1) → Rq h n μ ν 0 (x + Pi.single κ 1) →
      Rq h n μ ν 0 (x + Pi.single ν' 1 + Pi.single κ 1) →
      hs (((plaq U ν' κ (img h (base 0) 0 x) : GLN) : Mat) - 1) ≤ α₀ * K ^ n := by
    intro ν' κ x hx r₀ r₁ r₂ r₃
    by_cases hνκ : ν' = κ
    · subst κ; rw [plaq_self, Units.val_one, sub_self, hs_zero']
      positivity
    · rw [hScale]
      apply hPlaquettes ν' κ (img h (base 0) 0 x) hνκ
      refine ⟨hReg x r₀, ?_, ?_, ?_⟩
      · rw [← hShift0 x ν']; exact hReg _ r₁
      · rw [← hShift0 x κ]; exact hReg _ r₂
      · rw [← hShift0 x ν', ← hShift0 (x + Pi.single ν' 1) κ]; exact hReg _ r₃
  obtain ⟨-, hPlaq⟩ := hRegional S.mT S.k n μ ν hn hSize c U α₀ hU hα₀ hαε hBase n le_rfl
  have corner : ∀ a b : ℤ, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 →
      Rq h n μ ν n (Lz h ^ n • Pi.single μ a + Lz h ^ n • Pi.single ν b) :=
    fun a b ha0 ha1 hb0 hb1 => inR_corner hμν ha0 ha1 hb0 hb1
  have e00 : (0 : Fin 4 → ℤ) = Lz h ^ n • Pi.single μ 0 + Lz h ^ n • Pi.single ν 0 := by simp
  have e10 : (0 : Fin 4 → ℤ) + Lz h ^ n • Pi.single μ 1 = Lz h ^ n • Pi.single μ 1 + Lz h ^ n • Pi.single ν 0 := by
    simp
  have e01 : (0 : Fin 4 → ℤ) + Lz h ^ n • Pi.single ν 1 = Lz h ^ n • Pi.single μ 0 + Lz h ^ n • Pi.single ν 1 := by
    simp
  have e11 : (0 : Fin 4 → ℤ) + Lz h ^ n • Pi.single μ 1 + Lz h ^ n • Pi.single ν 1 =
      Lz h ^ n • Pi.single μ 1 + Lz h ^ n • Pi.single ν 1 := by simp
  have H := hPlaq μ ν 0 (fun σ => dvd_zero _)
    (by rw [e00]; exact corner 0 0 le_rfl zero_le_one le_rfl zero_le_one)
    (by rw [e10]; exact corner 1 0 zero_le_one le_rfl le_rfl zero_le_one)
    (by rw [e01]; exact corner 0 1 le_rfl zero_le_one zero_le_one le_rfl)
    (by rw [e11]; exact corner 1 1 zero_le_one le_rfl zero_le_one le_rfl)
  have he : img h (base n) n 0 = y := by
    have hz : qt h n 0 = 0 := by funext ν; simp [qt]
    rw [img, hz, ofs_zero, hTop]
  rw [he, Nat.sub_self, pow_zero, mul_one] at H
  exact H

lemma base_same_point_q (S : SeqDom) (c : Fin 4 → ℤ) {nl : ℕ}
    (hnl : nl ≤ S.k) {l : ℕ} (hl : l ≤ nl) :
    levelPoint S l (baseOf (hS S) S.mT S.k c nl l) =
      levelPoint S nl (baseOf (hS S) S.mT S.k c nl nl) := by
  refine Nat.decreasingInduction' (motive := fun q =>
    levelPoint S q (baseOf (hS S) S.mT S.k c nl q) =
      levelPoint S nl (baseOf (hS S) S.mT S.k c nl nl)) ?_ hl rfl
  intro q hq _ ih
  rw [← base_up (hS S) S.mT S.k c nl q hq (hq.trans_le hnl),
    RetainedGauge.levelPoint_up S (hq.trans_le hnl), ih]

lemma offset_bound_q {h nl : ℕ} {μ ν : Fin 4} {x : Fin 4 → ℤ}
    (hx : Rq h nl μ ν 0 x) (σ : Fin 4) :
    |(x σ : ℝ)| ≤ 3 / 2 * ((Lz h : ℤ) : ℝ) ^ nl := by
  have hPow₀ : 0 ≤ Lz h ^ nl := pow_nonneg (Lz_pos h).le _
  have hPow : 0 ≤ ((Lz h : ℤ) : ℝ) ^ nl := by exact_mod_cast hPow₀
  have hH₀ : 2 * Hw h nl 0 = Lz h ^ nl - 1 := by simpa using two_Hw h nl 0
  have hH : 2 * (Hw h nl 0 : ℝ) = ((Lz h : ℤ) : ℝ) ^ nl - 1 := by exact_mod_cast hH₀
  have hLow : -(Hw h nl 0) ≤ x σ := (hx σ).1
  have hUp : x σ ≤ Lz h ^ nl + Hw h nl 0 := by
    have hσ := (hx σ).2
    split_ifs at hσ
    · exact hσ
    · linarith only [hσ, hPow₀]
  have hLow' : -(Hw h nl 0 : ℝ) ≤ (x σ : ℝ) := by exact_mod_cast hLow
  have hUp' : (x σ : ℝ) ≤ ((Lz h : ℤ) : ℝ) ^ nl + (Hw h nl 0 : ℝ) := by
    exact_mod_cast hUp
  rw [abs_le]
  constructor <;> linarith only [hH, hLow', hUp', hPow]

/-- The fine sites of the region of a plaquette of the level `n` are within `(3/2)a_n` of its level point. -/
theorem plaqRegion_dist (S : SeqDom) {n : ℕ} (hn : n ≤ S.k) (y : Level[S,n]) {μ ν : Fin 4} (x : Fin 4 → ℤ)
    (hx : Rq (hS S) n μ ν 0 x) :
    dist (S.ef (plaqRegionSite S n y x)) (levelPoint S n y) ≤ 3 / 2 * sp S.L S.k n := by
  let base := baseOf (hS S) S.mT S.k (fun ν => (y ν).val) n
  have hTop : base n = y := by funext ν; simp [base, baseOf]
  have hBase : levelPoint S 0 (base 0) = levelPoint S n y := by
    rw [base_same_point_q S _ hn (Nat.zero_le _)]
    exact congrArg (levelPoint S n) hTop
  have hImg : img (hS S) (base 0) 0 x = ofs (base 0) x := by
    unfold img qt
    simp
  change dist (levelPoint S 0 (img (hS S) (base 0) 0 x)) (levelPoint S n y) ≤ _
  rw [hImg, RetainedGauge.levelPoint_ofs S (Nat.zero_le _), hBase, dist_eq_norm, add_sub_cancel_left]
  refine (pi_norm_le_iff_of_nonneg (by
    exact mul_nonneg (by norm_num : 0 ≤ (3 / 2 : ℝ)) (Lattices.sp_pos S.Lpos _).le)).2 ?_
  intro σ
  have hL : ((Lz (hS S) : ℤ) : ℝ) = S.L := by
    simp only [Lz, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]
    exact_mod_cast (L_eq S).symm
  have hσ := offset_bound_q hx σ
  rw [hL] at hσ
  have hs₀ := Lattices.sp_pos (k := S.k) S.Lpos 0
  refine (Lattices.norm_coe_le _).trans ?_
  rw [abs_mul, abs_of_pos hs₀]
  have H := mul_le_mul_of_nonneg_right hσ hs₀.le
  simpa only [Lattices.sp, pow_zero, one_mul, mul_assoc] using H

end CoreLean.RetainedStraddlingRegularity

