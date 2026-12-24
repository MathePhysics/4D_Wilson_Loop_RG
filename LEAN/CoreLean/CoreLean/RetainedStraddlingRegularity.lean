module

public import CoreLean.RetainedRegionalRegularAverages
public import CoreLean.RetainedInteriorStraddling

@[expose] public section

/-! The fine regularity hypotheses imply the two level inputs of the straddling estimate. -/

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

theorem base_same_point (S : SeqDom) (c : Fin 4 → ℤ) {nl : ℕ}
    (hnl : nl ≤ S.k) {l : ℕ} (hl : l ≤ nl) :
    levelPoint S l (baseOf (hS S) S.mT S.k c nl l) =
      levelPoint S nl (baseOf (hS S) S.mT S.k c nl nl) := by
  refine Nat.decreasingInduction' (motive := fun q =>
    levelPoint S q (baseOf (hS S) S.mT S.k c nl q) =
      levelPoint S nl (baseOf (hS S) S.mT S.k c nl nl)) ?_ hl rfl
  intro q hq _ ih
  rw [← base_up (hS S) S.mT S.k c nl q hq (hq.trans_le hnl),
    levelPoint_up S (hq.trans_le hnl), ih]

private theorem offset_bound_at_zero {h nl : ℕ} {μ : Fin 4} {x : Fin 4 → ℤ}
    (hx : Rg h nl μ 0 x) (ν : Fin 4) :
    |(x ν : ℝ)| ≤ 3 / 2 * ((Lz h : ℤ) : ℝ) ^ nl := by
  have hPow₀ : 0 ≤ Lz h ^ nl := pow_nonneg (Lz_pos h).le _
  have hPow : 0 ≤ ((Lz h : ℤ) : ℝ) ^ nl := by exact_mod_cast hPow₀
  have hH₀ : 2 * Hw h nl 0 = Lz h ^ nl - 1 := by simpa using two_Hw h nl 0
  have hH : 2 * (Hw h nl 0 : ℝ) = ((Lz h : ℤ) : ℝ) ^ nl - 1 := by exact_mod_cast hH₀
  have hLow : -(Hw h nl 0) ≤ x ν := (hx ν).1
  have hUp : x ν ≤ Lz h ^ nl + Hw h nl 0 := by
    have hν := (hx ν).2
    by_cases he : ν = μ
    · simpa [he] using hν
    · simp [he] at hν
      linarith only [hν, hPow₀]
  have hLow' : -(Hw h nl 0 : ℝ) ≤ (x ν : ℝ) := by exact_mod_cast hLow
  have hUp' : (x ν : ℝ) ≤ ((Lz h : ℤ) : ℝ) ^ nl + (Hw h nl 0 : ℝ) := by
    exact_mod_cast hUp
  rw [abs_le]
  constructor <;> linarith only [hH, hLow', hUp', hPow]

private theorem penultimate_region {h j : ℕ} {μ : Fin 4} {v : Fin 4 → ℤ}
    (hv : LatticePaths.InBox (loB h) (hiB h μ) v) :
    Rg h (j + 1) μ j (Lz h ^ j • v) := by
  intro ν
  have hW : Hw h (j + 1) j = Lz h ^ j * h := by rw [Hw_step, Hw_self, zero_add]
  have hp : 0 ≤ Lz h ^ j := pow_nonneg (Lz_pos h).le _
  change -Hw h (j + 1) j ≤ Lz h ^ j * v ν ∧
    Lz h ^ j * v ν ≤ (if ν = μ ∨ ν = μ then Lz h ^ (j + 1) else 0) + Hw h (j + 1) j
  have hvν := hv ν
  rw [hW]
  constructor
  · have h := mul_le_mul_of_nonneg_left hvν.1 hp
    simpa only [loB, mul_neg] using h
  · by_cases hν : ν = μ
    · subst ν
      have hV : v μ ≤ 3 * (h : ℤ) + 1 := by simpa [hiB] using hvν.2
      simp only [or_self, ↓reduceIte, pow_succ]
      rw [← mul_add, show Lz h + (h : ℤ) = 3 * (h : ℤ) + 1 by simp [Lz]; ring]
      exact mul_le_mul_of_nonneg_left hV hp
    · have hV : v ν ≤ (h : ℤ) := by simpa [hiB, hν] using hvν.2
      simpa only [hν, or_self, ↓reduceIte, zero_add] using mul_le_mul_of_nonneg_left hV hp

private theorem offset_stays_in_box {n : ℕ} [NeZero n] {h : ℕ} (hn : 4 * h + 4 ≤ n)
    {z : Site n} {μ : Fin 4} {v : Fin 4 → ℤ}
    (hv : ∀ ν, -(h : ℤ) - 1 ≤ v ν ∧ v ν ≤ 3 * h + 2)
    (hBox : ofs z v ∈ twoBlocks z h μ) : LatticePaths.InBox (loB h) (hiB h μ) v := by
  obtain ⟨w, hw, he⟩ := hBox
  have hwb (ν : Fin 4) : -(h : ℤ) - 1 ≤ w ν ∧ w ν ≤ 3 * h + 2 := by
    have hν := hw ν
    change -(h : ℤ) ≤ w ν ∧ w ν ≤ (if ν = μ then 3 * (h : ℤ) + 1 else h) at hν
    split_ifs at hν <;> omega
  exact (ofs_inj hn z hv hwb he).symm ▸ hw

private theorem parent_region_distance (S : SeqDom)
    {j : ℕ} (hj : j < S.k) (μ : Fin 4) (y : Level[S,j + 1])
    (c : Fin 4 → ℤ)
    (hc : baseOf (hS S) S.mT S.k c (j + 1) (j + 1) = y)
    (x : Fin 4 → ℤ) (hx : Rg (hS S) (j + 1) μ 0 x) :
    dist (S.ef (img (hS S) (baseOf (hS S) S.mT S.k c (j + 1) 0) 0 x))
      (levelPoint S (j + 1) y) ≤ 3 / 2 * sp S.L S.k (j + 1) := by
  have hj' : j + 1 ≤ S.k := Nat.succ_le_of_lt hj
  let base := baseOf (hS S) S.mT S.k c (j + 1)
  have hBase : levelPoint S 0 (base 0) = levelPoint S (j + 1) y := by
    rw [base_same_point S c hj' (Nat.zero_le _), hc]
  have hImg : img (hS S) (base 0) 0 x = ofs (base 0) x := by
    unfold img qt
    simp
  change dist (levelPoint S 0 (img (hS S) (base 0) 0 x)) (levelPoint S (j + 1) y) ≤ _
  rw [hImg, levelPoint_ofs S (Nat.zero_le _), hBase, dist_eq_norm, add_sub_cancel_left]
  refine (pi_norm_le_iff_of_nonneg (by
    exact mul_nonneg (by norm_num : 0 ≤ (3 / 2 : ℝ)) (Lattices.sp_pos S.Lpos _).le)).2 ?_
  intro ν
  have hL : ((Lz (hS S) : ℤ) : ℝ) = S.L := by
    simp only [Lz, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]
    exact_mod_cast (L_eq S).symm
  have hν := offset_bound_at_zero hx ν
  rw [hL] at hν
  have hs₀ := Lattices.sp_pos (k := S.k) S.Lpos 0
  refine (Lattices.norm_coe_le _).trans ?_
  rw [abs_mul, abs_of_pos hs₀]
  have H := mul_le_mul_of_nonneg_right hν hs₀.le
  simpa only [Lattices.sp, pow_zero, one_mul, mul_assoc] using H

theorem fine_ratio_sq (S : SeqDom) (j : ℕ) :
    (a0 S / sp S.L S.k j) ^ 2 = (((S.L : ℝ) ^ 2)⁻¹) ^ j := by
  have hsp : a0 S / sp S.L S.k j = ((S.L : ℝ) ^ j)⁻¹ := by
    change eta S.L S.k / ((S.L : ℝ) ^ j * eta S.L S.k) = _
    field_simp [(eta_pos (k := S.k) S.Lpos).ne']
  rw [hsp, ← inv_pow, ← inv_pow, ← pow_mul, ← pow_mul, Nat.mul_comm j 2]

/-- Fine lattice coordinates in a parent bond's averaging region. -/
def parentRegionSite (S : SeqDom) (j : ℕ) (y : Level[S,j + 1]) (x : Fin 4 → ℤ) :
    Site (SequenceAverages.N0 S) :=
  img (hS S) (baseOf (hS S) S.mT S.k (fun ν => (y ν).val) (j + 1) 0) 0 x

theorem parentRegionSite_distance (S : SeqDom) {j : ℕ} (hj : j < S.k)
    (μ : Fin 4) (y : Level[S,j + 1]) (x : Fin 4 → ℤ) (hx : Rg (hS S) (j + 1) μ 0 x) :
    dist (S.ef (parentRegionSite S j y x)) (levelPoint S (j + 1) y) ≤
      3 / 2 * sp S.L S.k (j + 1) :=
  parent_region_distance S hj μ y (fun ν => (y ν).val)
    (by funext ν; simp [baseOf]) x hx


/-- Apply the regional regular-averaging estimate on the two child blocks
using only the fine plaquettes of the parent averaging region. -/
theorem retained_parent_region_regular_at_scale_of_local_plaquettes [NeZero N] {G : GaugeGroup N}
    (S : SeqDom) (hG : G.LieInput) (U : Cfg[S]) {ε α₀ : ℝ}
    (hRegional : RegionalAveragesAt G (hS S) ε)
    (hU : LatticeKappa.IsGField G U)
    (hα₀ : 0 ≤ α₀) (hαε : (S.L : ℝ) ^ 2 * α₀ ≤ ε)
    {j : ℕ} (hj : j < S.k) (y : Level[S,j + 1]) (μ : Fin 4)
    {d : ℕ} (hjd : j ≤ d) (Z : Set (Site (SequenceAverages.N0 S)))
    (hReg : ∀ x, Rg (hS S) (j + 1) μ 0 x → parentRegionSite S j y x ∈ Z)
    (hPlaquettes : ∀ ν κ x, ν ≠ κ → PlaqIn Z ν κ x →
      hs ((plaq U ν κ x : Mat) - 1) ≤ α₀ * (a0 S / sp S.L S.k d) ^ 2) :
    let z := up (hS S) S.mT S.k j y
    let B := twoBlocks z (hS S) μ
    averaged S U (j + 1) μ y ∈ G.carrier ∧
    LocalGaugeField G B (averaged S U j) ∧
      BlockHolonomies.PlaqBoundHS (averaged S U j) B
        (2 * α₀ * (((S.L : ℝ) ^ 2)⁻¹) ^ (d - j)) := by
  intro z B
  let h := hS S
  let c : Fin 4 → ℤ := fun ν => (y ν).val
  let base := baseOf h S.mT S.k c (j + 1)
  let K : ℝ := (((2 * h + 1 : ℕ) : ℝ) ^ 2)⁻¹
  let αj : ℝ := α₀ * K ^ (d - j)
  let α : ℝ := (S.L : ℝ) ^ 2 * αj
  let V := averaged S U j
  have hTop : base (j + 1) = y := by
    funext ν
    simp [base, baseOf, c]
  have hLevel : base j = z := by
    change _ = up h S.mT S.k j y
    rw [← hTop]
    exact (base_up h S.mT S.k c (j + 1) j (by omega) hj).symm
  have hSize : ∀ l < j + 1, 4 * h + 4 ≤ nn h S.mT S.k l := by
    intro l hl
    have hExp : 2 ≤ S.mT + (S.k - l) := by have := S.one_le_mT; omega
    have hPow := Nat.pow_le_pow_right S.Lpos hExp
    have hL := L_eq S
    have h3 := S.three_le_L
    change 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l
    rw [nn, ← L_eq]
    nlinarith only [hL, h3, hPow]
  have hSizej := hSize j (Nat.lt_succ_self j)
  have hK : K = (((S.L : ℝ)) ^ 2)⁻¹ := by
    change (((2 * hS S + 1 : ℕ) : ℝ) ^ 2)⁻¹ = _
    rw [← L_eq]
  have hLpos : 0 < (S.L : ℝ) := by exact_mod_cast S.Lpos
  have hαj : 0 ≤ αj := by positivity
  have hαc : α ≤ ε := by
    have hK₁ : K ≤ 1 := by
      rw [hK]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast (Nat.one_le_of_lt S.Lpos)))
    have hJ : αj ≤ α₀ := mul_le_of_le_one_right hα₀
      (pow_le_one₀ (by positivity : 0 ≤ K) hK₁)
    exact (mul_le_mul_of_nonneg_left hJ (by positivity : 0 ≤ (S.L : ℝ) ^ 2)).trans hαε
  have hScale : α * K ^ (j + 1) = α₀ * (a0 S / sp S.L S.k d) ^ 2 := by
    have hCancel : (S.L : ℝ) ^ 2 * K = 1 := by
      rw [hK, mul_inv_cancel₀ (pow_ne_zero 2 hLpos.ne')]
    rw [fine_ratio_sq S d, ← hK, pow_succ]
    dsimp only [α]
    calc (S.L : ℝ) ^ 2 * αj * (K ^ j * K) =
        αj * K ^ j * ((S.L : ℝ) ^ 2 * K) := by ring
      _ = αj * K ^ j := by rw [hCancel, mul_one]
      _ = α₀ * K ^ d := by dsimp only [αj]; rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hjd]
  have hRoom (x : Fin 4 → ℤ) (hx : Rg h (j + 1) μ 0 x) :
      img h (base 0) 0 x ∈ Z := hReg x hx
  have hShift0 (x : Fin 4 → ℤ) (ν : Fin 4) : img h (base 0) 0 (x + Pi.single ν 1) =
      img h (base 0) 0 x + unit _ ν := by
    simpa only [pow_zero, one_smul] using (img_unit (base 0) (AxialRegular.lat_zero' x) ν).symm
  have hBase : ∀ ν κ x, Lat (Lz h) 0 x → Rg h (j + 1) μ 0 x →
      Rg h (j + 1) μ 0 (x + Pi.single ν 1) → Rg h (j + 1) μ 0 (x + Pi.single κ 1) →
      Rg h (j + 1) μ 0 (x + Pi.single ν 1 + Pi.single κ 1) →
      hs (((plaq U ν κ (img h (base 0) 0 x) : GLN) : Mat) - 1) ≤ α * K ^ (j + 1) := by
    intro ν κ x hx r₀ r₁ r₂ r₃
    by_cases hνκ : ν = κ
    · subst κ; rw [plaq_self, Units.val_one, sub_self, CoreLean.SupportCont.hs_zero]
      positivity
    · rw [hScale]
      apply hPlaquettes ν κ (img h (base 0) 0 x) hνκ
      refine ⟨hRoom x r₀, ?_, ?_, ?_⟩
      · rw [← hShift0 x ν]; exact hRoom _ r₁
      · rw [← hShift0 x κ]; exact hRoom _ r₂
      · rw [← hShift0 x ν, ← hShift0 (x + Pi.single ν 1) κ]; exact hRoom _ r₃
  obtain ⟨hReal, hPlaq⟩ := hRegional S.mT S.k (j + 1) μ (Nat.succ_le_of_lt hj) hSize
    c U α hU (by positivity) hαc hBase j (Nat.le_succ _)
  have hParentG : averaged S U (j + 1) μ y ∈ G.carrier := by
    obtain ⟨hParentReal, _⟩ := hRegional S.mT S.k (j + 1) μ (Nat.succ_le_of_lt hj) hSize
      c U α hU (by positivity) hαc hBase (j + 1) le_rfl
    have hPow : 0 ≤ Lz h ^ (j + 1) := pow_nonneg (Lz_pos h).le _
    have hZero : Rg h (j + 1) μ (j + 1) (0 : Fin 4 → ℤ) := by
      intro ν
      change -Hw h (j + 1) (j + 1) ≤ 0 ∧
        (0 : ℤ) ≤ (if ν = μ ∨ ν = μ then Lz h ^ (j + 1) else 0) + Hw h (j + 1) (j + 1)
      rw [Hw_self]
      split_ifs <;> simp [hPow]
    have hEnd : Rg h (j + 1) μ (j + 1) (0 + Lz h ^ (j + 1) • Pi.single μ 1) := by
      intro ν
      change -Hw h (j + 1) (j + 1) ≤
        (0 + Lz h ^ (j + 1) • Pi.single μ 1 : Fin 4 → ℤ) ν ∧
        (0 + Lz h ^ (j + 1) • Pi.single μ 1 : Fin 4 → ℤ) ν ≤
          (if ν = μ ∨ ν = μ then Lz h ^ (j + 1) else 0) + Hw h (j + 1) (j + 1)
      rw [Hw_self]
      by_cases hν : ν = μ
      · subst ν
        simp [Pi.smul_apply, smul_eq_mul, hPow]
      · simp [Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne hν, hν]
    have H := hParentReal μ 0 (fun ν => dvd_zero _) hZero hEnd
    change averaged S U (j + 1) μ (img h (base (j + 1)) (j + 1) 0) ∈ G.carrier at H
    have he : img h (base (j + 1)) (j + 1) 0 = y := by
      have hz : qt h (j + 1) 0 = 0 := by funext ν; simp [qt]
      rw [img, hz, ofs_zero, hTop]
    rwa [he] at H
  have hImg (v : Fin 4 → ℤ) : img h (base j) j (Lz h ^ j • v) = ofs z v := by
    rw [img, qt_eq rfl, hLevel]
  have hBoxStep (v d : Fin 4 → ℤ) (hv : LatticePaths.InBox (loB h) (hiB h μ) v)
      (hd : ∀ ν, 0 ≤ d ν ∧ d ν ≤ 1) (hIn : ofs z (v + d) ∈ B) :
      LatticePaths.InBox (loB h) (hiB h μ) (v + d) := by
    apply offset_stays_in_box hSizej _ hIn
    intro ν
    have H := hv ν
    change -(h : ℤ) ≤ v ν ∧ v ν ≤ (if ν = μ then 3 * (h : ℤ) + 1 else h) at H
    have hdν := hd ν
    simp only [Pi.add_apply]
    split_ifs at H <;> omega
  have hStep01 (ν κ : Fin 4) (hνκ : ν ≠ κ) (τ : Fin 4) :
      0 ≤ (Pi.single ν 1 + Pi.single κ 1 : Fin 4 → ℤ) τ ∧
        (Pi.single ν 1 + Pi.single κ 1 : Fin 4 → ℤ) τ ≤ 1 := by
    by_cases hτ : τ = ν
    · subst τ; simp [Pi.add_apply, Pi.single_eq_of_ne hνκ]
    · by_cases hτ' : τ = κ
      · subst τ; simp [Pi.add_apply, Pi.single_eq_of_ne hτ]
      · simp [Pi.add_apply, Pi.single_eq_of_ne hτ, Pi.single_eq_of_ne hτ']
  have hStep0 (ν τ : Fin 4) :
      0 ≤ (Pi.single ν 1 : Fin 4 → ℤ) τ ∧ (Pi.single ν 1 : Fin 4 → ℤ) τ ≤ 1 := by
    by_cases H : τ = ν
    · subst τ; simp
    · simp [Pi.single_eq_of_ne H]
  have hPos (x : Level[S,j]) (ν : Fin 4) (hx : x ∈ B) (hx' : x + unit _ ν ∈ B) :
      V ν x ∈ G.carrier := by
    obtain ⟨v, hv, rfl⟩ := hx
    have hv' : LatticePaths.InBox (loB h) (hiB h μ) (v + Pi.single ν 1) := by
      apply hBoxStep v (Pi.single ν 1) hv (hStep0 ν)
      rwa [ofs1]
    have hM := hReal ν (Lz h ^ j • v) (lat_smul v) (penultimate_region hv)
      (by rw [← smul_add]; exact penultimate_region hv')
    rw [hImg] at hM
    exact hM
  refine ⟨hParentG, ?_, ?_⟩
  · rintro ⟨x, ν, p⟩ hx hx'
    cases p with
    | true => exact hPos x ν hx hx'
    | false =>
      have hx'' : x - unit _ ν + unit _ ν ∈ B := by
        simpa only [sub_add_cancel] using hx
      exact G.carrier.inv_mem (hPos (x - unit _ ν) ν hx' hx'')
  · intro ν κ x hx
    by_cases hνκ : ν = κ
    · subst κ
      rw [plaq_self, Units.val_one, sub_self, CoreLean.SupportCont.hs_zero]
      positivity
    · obtain ⟨v, hv, rfl⟩ := hx.1
      have h1 : LatticePaths.InBox (loB h) (hiB h μ) (v + Pi.single ν 1) := by
        apply hBoxStep v (Pi.single ν 1) hv (hStep0 ν)
        rw [ofs1]
        exact hx.2.1
      have h2 : LatticePaths.InBox (loB h) (hiB h μ) (v + Pi.single κ 1) := by
        apply hBoxStep v (Pi.single κ 1) hv (hStep0 κ)
        rw [ofs1]
        exact hx.2.2.1
      have h3 : LatticePaths.InBox (loB h) (hiB h μ) (v + Pi.single ν 1 + Pi.single κ 1) := by
        rw [add_assoc]
        apply hBoxStep v _ hv (hStep01 ν κ hνκ)
        rw [← add_assoc, ofs1, ofs1]
        exact hx.2.2.2
      have HP := hPlaq ν κ (Lz h ^ j • v) (lat_smul v) (penultimate_region hv)
        (by rw [← smul_add]; exact penultimate_region h1)
        (by rw [← smul_add]; exact penultimate_region h2)
        (by rw [← smul_add, ← smul_add]; exact penultimate_region h3)
      have he : 2 * α * K ^ (j + 1 - j) = 2 * αj := by
        rw [show j + 1 - j = 1 by omega, pow_one, hK]
        dsimp only [α]
        field_simp [hLpos.ne']
      rw [hImg, he] at HP
      simpa only [αj, hK, ← mul_assoc, averaged] using HP

/-- The parent averaging estimate on a whole layer. -/
theorem retained_parent_region_regular_at_scale [NeZero N] {G : GaugeGroup N}
    (S : SeqDom) (hG : G.LieInput) (U : Cfg[S]) {ε α₀ : ℝ}
    (hRegional : RegionalAveragesAt G (hS S) ε)
    (hU : RegularField S hG U α₀)
    (hα₀ : 0 ≤ α₀) (hαε : (S.L : ℝ) ^ 2 * α₀ ≤ ε)
    {j : ℕ} (hj : j < S.k) (y : Level[S,j + 1]) (μ : Fin 4)
    {d : ℕ} (hjd : j ≤ d) (hd : d ≤ S.k)
    (hReg : ∀ x, Rg (hS S) (j + 1) μ 0 x → S.ef (parentRegionSite S j y x) ∈ S.Ω d) :
    let z := up (hS S) S.mT S.k j y
    let B := twoBlocks z (hS S) μ
    averaged S U (j + 1) μ y ∈ G.carrier ∧
    LocalGaugeField G B (averaged S U j) ∧
      BlockHolonomies.PlaqBoundHS (averaged S U j) B
        (2 * α₀ * (((S.L : ℝ) ^ 2)⁻¹) ^ (d - j)) :=
  retained_parent_region_regular_at_scale_of_local_plaquettes S hG U hRegional hU.1 hα₀ hαε
    hj y μ hjd (S.ef ⁻¹' S.Ω d) hReg (hU.2 d hd).1

/-- The averaged configurations and plaquettes used by the interior
parent chain, with an anchor in one of its positive domains. -/
structure ParentAveragingChart (S : SeqDom) (G : GaugeGroup N) (U : Cfg[S]) (α₀ : ℝ) : Prop where
  gauge : LatticeKappa.IsGField G U
  regular : ∀ {j e : ℕ}, j + 1 ≤ e → e ≤ S.k → ∀ (y : Level[S,j + 1]) (μ : Fin 4)
    (v : Tor (ellT S.L S.mT)), v ∈ S.Ω e →
    dist (levelPoint S (j + 1) y) v ≤ 3 / 2 * sp S.L S.k e →
    let z := up (hS S) S.mT S.k j y
    let B := twoBlocks z (hS S) μ
    averaged S U (j + 1) μ y ∈ G.carrier ∧
      LocalGaugeField G B (averaged S U j) ∧
      BlockHolonomies.PlaqBoundHS (averaged S U j) B (2 * α₀ * (((S.L : ℝ)^2)⁻¹)^(e - 1 - j))

/-- Whole-torus regularity supplies the same parent observations. -/
theorem ParentAveragingChart.ofRegular [NeZero N] {G : GaugeGroup N} (S : SeqDom) (hG : G.LieInput)
    (U : Cfg[S]) {ε α₀ : ℝ} (hRegional : RegionalAveragesAt G (hS S) ε)
    (hU : RegularField S hG U α₀) (hα₀ : 0 ≤ α₀) (hαε : (S.L : ℝ)^2*α₀ ≤ ε)
    (hRM : 4 * S.L ≤ S.R * S.L^S.mM) : ParentAveragingChart S G U α₀ := by
  refine ⟨hU.1,?_⟩
  intro j e hje he y μ v hv hvDist
  have hj : j < S.k := lt_of_lt_of_le (Nat.lt_of_succ_le hje) he
  refine retained_parent_region_regular_at_scale S hG U hRegional hU hα₀ hαε hj y μ
    (by omega : j ≤ e - 1) ((Nat.sub_le _ _).trans he) ?_
  intro x hx
  have hNear := (parentRegionSite_distance S hj μ y x hx).trans
    (mul_le_mul_of_nonneg_left (S.sp_mono hje) (by norm_num))
  have hTriangle := (dist_triangle (S.ef (parentRegionSite S j y x)) (levelPoint S (j + 1) y) v).trans
    (add_le_add hNear hvDist)
  exact S.layer_bonds_i_four hRM he hv (by linarith only [hTriangle])

/-- Both endpoint blocks are regular when either endpoint of their
parent bond is in the positive domain. -/
theorem ParentAveragingChart.endpoints {G : GaugeGroup N} {S : SeqDom} {U : Cfg[S]} {α₀ : ℝ}
    (H : ParentAveragingChart S G U α₀) {j : ℕ} (hj : j < S.k)
    (y : Level[S,j + 1]) (μ : Fin 4)
    (hIn : levelPoint S (j + 1) y ∈ S.Ω (j + 1) ∨ levelPoint S (j + 1) (y + unit _ μ) ∈ S.Ω (j + 1)) :
    let z := up (hS S) S.mT S.k j y
    let B := twoBlocks z (hS S) μ
    averaged S U (j + 1) μ y ∈ G.carrier ∧
      LocalGaugeField G B (averaged S U j) ∧ BlockHolonomies.PlaqBoundHS (averaged S U j) B (2 * α₀) := by
  have hSp := Lattices.sp_pos (k := S.k) S.Lpos (j + 1)
  obtain ⟨v,hv,hDist⟩ : ∃ v ∈ S.Ω (j + 1),
      dist (levelPoint S (j + 1) y) v ≤ 3 / 2 * sp S.L S.k (j + 1) := by
    rcases hIn with hIn | hIn
    · exact ⟨levelPoint S (j+1) y,hIn,by rw [dist_self]; positivity⟩
    · refine ⟨levelPoint S (j + 1) (y + unit _ μ),hIn,?_⟩
      have hBend : levelPoint S (j + 1) (y + unit _ μ) = S.bend (j + 1) (levelPoint S (j + 1) y) μ := by
        rw [levelPoint_step S (Nat.succ_le_of_lt hj) y μ,SeqDom.bend]
        congr 1
        funext ν
        simp [SequenceIndex.step,Pi.single_apply]
      rw [hBend]
      exact (S.dist_bend (j+1) (levelPoint S (j+1) y) μ).trans (by linarith only [hSp])
  have h := H.regular (e := j + 1) le_rfl (Nat.succ_le_of_lt hj) y μ v hv hDist
  simpa only [Nat.add_sub_cancel,Nat.sub_self,pow_zero,mul_one] using h

/-- Each oriented group-valued level can be read using the local
endpoint observations of the positive layers. -/
theorem ParentAveragingChart.bond {G : GaugeGroup N} {S : SeqDom} {U : Cfg[S]} {α₀ : ℝ}
    (H : ParentAveragingChart S G U α₀) {j : ℕ} (hj : j ≤ S.k)
    (x : Level[S,j]) (μ : Fin 4)
    (hIn : levelPoint S j x ∈ S.Ω j ∨ levelPoint S j (x + unit _ μ) ∈ S.Ω j) :
    averaged S U j μ x ∈ G.carrier := by
  cases j with
  | zero => exact H.gauge μ x
  | succ j => exact (H.endpoints hj x μ hIn).1

/-- Regularity on the finer endpoint blocks with the scale of the
containing domain carried explicitly. -/
theorem retained_parent_box_regular_at_scale [NeZero N] {G : GaugeGroup N}
    (S : SeqDom) (hG : G.LieInput) (U : Cfg[S]) {ε α₀ : ℝ}
    (hRegional : RegionalAveragesAt G (hS S) ε)
    (hU : RegularField S hG U α₀)
    (hα₀ : 0 ≤ α₀) (hαε : (S.L : ℝ) ^ 2 * α₀ ≤ ε)
    {j : ℕ} (hj : j < S.k) (y : Level[S,j + 1]) (μ : Fin 4)
    {d : ℕ} (hjd : j ≤ d) (hd : d ≤ S.k)
    (hReg : ∀ x, Rg (hS S) (j + 1) μ 0 x → S.ef (parentRegionSite S j y x) ∈ S.Ω d) :
    let z := up (hS S) S.mT S.k j y
    let B := twoBlocks z (hS S) μ
    LocalGaugeField G B (averaged S U j) ∧
      BlockHolonomies.PlaqBoundHS (averaged S U j) B
        (2 * α₀ * (((S.L : ℝ) ^ 2)⁻¹) ^ (d - j)) :=
  (retained_parent_region_regular_at_scale S hG U hRegional hU hα₀ hαε hj y μ hjd hd hReg).2

/-- On each positive level bond with an end in the domain at that level,
the canonical average is a gauge-group value. -/
theorem retained_average_mem_G_on_domain_bond [NeZero N] {G : GaugeGroup N}
    (S : SeqDom) (hG : G.LieInput) (U : Cfg[S]) {ε α₀ : ℝ}
    (hRegional : RegionalAveragesAt G (hS S) ε)
    (hU : RegularField S hG U α₀) (hα₀ : 0 ≤ α₀) (hαε : (S.L : ℝ) ^ 2 * α₀ ≤ ε)
    (hRM : 4 * S.L ≤ S.R * S.L ^ S.mM) {j : ℕ} (hj : j ≤ S.k)
    (x : Level[S,j]) (μ : Fin 4)
    (hIn : levelPoint S j x ∈ S.Ω j ∨ levelPoint S j (x + unit _ μ) ∈ S.Ω j) :
    averaged S U j μ x ∈ G.carrier := by
  cases j with
  | zero => exact hU.1 μ x
  | succ j =>
    have hj' : j < S.k := hj
    have hStep := levelPoint_step S hj x μ
    have hNear : dist (levelPoint S (j + 1) x) (levelPoint S (j + 1) (x + unit _ μ)) ≤
        sp S.L S.k (j + 1) := by
      rw [hStep]
      have hEq : levelPoint S (j + 1) x + SequenceIndex.step S (j + 1) μ =
          S.bend (j + 1) (levelPoint S (j + 1) x) μ := by
        unfold SequenceIndex.step SeqDom.bend
        congr 1
        funext ν
        simp [Pi.single_apply]
      rw [hEq]
      exact S.dist_bend (j + 1) (levelPoint S (j + 1) x) μ
    have hLocal (v : Fin 4 → ℤ) (hv : Rg (hS S) (j + 1) μ 0 v) :
        S.ef (parentRegionSite S j x v) ∈ S.Ω j := by
      have hDist := parentRegionSite_distance S hj' μ x v hv
      have hPos := Lattices.sp_pos (k := S.k) S.Lpos (j + 1)
      rcases hIn with hIn | hIn
      · exact S.layer_bonds_i_four hRM hj hIn (by linarith only [hDist, hPos])
      · have H := (dist_triangle _ (levelPoint S (j + 1) x)
          (levelPoint S (j + 1) (x + unit _ μ))).trans (add_le_add hDist hNear)
        exact S.layer_bonds_i_four hRM hj hIn (by linarith only [H, hPos])
    exact (retained_parent_region_regular_at_scale S hG U hRegional hU
      hα₀ hαε hj' x μ le_rfl hj'.le hLocal).1

/-- Regularity in the next domain bounds the averaged fields on the two
endpoint blocks of the parent bond. -/
theorem retained_parent_box_regular [NeZero N] {G : GaugeGroup N}
    (S : SeqDom) (hG : G.LieInput) (U : Cfg[S]) {ε α₀ : ℝ}
    (hRegional : RegionalAveragesAt G (hS S) ε)
    (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM) (hU : RegularField S hG U α₀)
    (hα₀ : 0 ≤ α₀) (hαε : (S.L : ℝ) ^ 2 * α₀ ≤ ε)
    {j : ℕ} (hj : j < S.k) (y : Level[S,j + 1]) (μ : Fin 4)
    (hy : levelPoint S (j + 1) y ∈ S.Ω (j + 1)) :
    let z := up (hS S) S.mT S.k j y
    let B := twoBlocks z (hS S) μ
    LocalGaugeField G B (averaged S U j) ∧
      BlockHolonomies.PlaqBoundHS (averaged S U j) B (2 * α₀) := by
  have H := retained_parent_box_regular_at_scale S hG U hRegional hU hα₀ hαε hj y μ le_rfl hj.le
    (fun x hx => S.layer_bonds_i_two hRM (Nat.succ_le_of_lt hj) hy
      (parentRegionSite_distance S hj μ y x hx))
  simpa only [Nat.sub_self, pow_zero, mul_one] using H

/-- The retained straddling inequality from the two observed parent blocks. -/
theorem retained_interior_straddling_from_parent [NeZero N] {G : GaugeGroup N}
    (S : SeqDom) (U₀ U : Cfg[S]) {cax ρG α₀ α₁ : ℝ}
    (hLocal : InteriorStraddlingAt G (hS S) cax ρG)
    (hRM : 5 * S.L ≤ S.R * S.L ^ S.mM) (hAx : InAxialGauge S .mean U₀ U)
    (hU₀ : ParentAveragingChart S G U₀ α₀) (hU : ParentAveragingChart S G U α₀)
    (hData : ∀ c : LBond S,
      ‖((layerData S U c * (layerData S U₀ c)⁻¹ : GLN) : Mat) - 1‖ ≤ α₁)
    {j : ℕ} (hj : j < S.k) (y : Level[S,j + 1]) (μ : Fin 4)
    (hIn : levelPoint S (j + 1) y ∈ S.Ω (j + 1))
    (hOut : levelPoint S (j + 1) (y + unit _ μ) ∉ S.Ω (j + 1)) :
    let z := up (hS S) S.mT S.k j y
    let V₀ := averaged S U₀ j
    let V := averaged S U j
    0 ≤ α₀ →
    2 * (S.L : ℝ) ^ 2 * α₀ + α₁ ≤ cax →
    2 * α₀ ≤ ρG / (200 * Real.sqrt N * (S.L : ℝ) ^ 2) →
    α₁ ≤ ρG / (24 * Real.pi * (S.L : ℝ)) →
    ∀ b : Bond (nn (hS S) S.mT S.k j),
      b.site ∈ block z (hS S) → b.plus ∈ block (nextCentre z (hS S) μ) (hS S) →
      ‖((V.val b * (V₀.val b)⁻¹ : GLN) : Mat) - 1‖ ≤
        (1 + 48 * Real.pi * (S.L : ℝ)) * α₁ + 2 * (S.L : ℝ) ^ 2 * (59 * Real.sqrt N) * α₀ := by
  intro z V₀ V hα₀ hSmall hPlaq hα₁ b hb₁ hb₂
  obtain ⟨_, hG₀, hP₀⟩ := hU₀.endpoints hj y μ (Or.inl hIn)
  obtain ⟨_, hG', hP'⟩ := hU.endpoints hj y μ (Or.inl hIn)
  exact retained_interior_straddling_of_level_plaquettes S U₀ U hLocal hRM hAx hData hj y μ hIn hOut
    hG₀ hG' hα₀ hSmall hPlaq hα₁ hP₀ hP' b hb₁ hb₂

/-- The retained straddling inequality from fine regularity and the prescribed layer data. -/
theorem retained_interior_straddling_from_regular [NeZero N] {G : GaugeGroup N}
    (S : SeqDom) (hG : G.LieInput) (U₀ U : Cfg[S]) {ε cax ρG α₀ α₁ : ℝ}
    (hRegional : RegionalAveragesAt G (hS S) ε)
    (hLocal : InteriorStraddlingAt G (hS S) cax ρG)
    (hRM : 5 * S.L ≤ S.R * S.L ^ S.mM) (hAx : InAxialGauge S .mean U₀ U)
    (hU₀ : RegularField S hG U₀ α₀) (hU : RegularField S hG U α₀)
    (hData : ∀ c : LBond S,
      ‖((layerData S U c * (layerData S U₀ c)⁻¹ : GLN) : Mat) - 1‖ ≤ α₁)
    {j : ℕ} (hj : j < S.k) (y : Level[S,j + 1]) (μ : Fin 4)
    (hIn : levelPoint S (j + 1) y ∈ S.Ω (j + 1))
    (hOut : levelPoint S (j + 1) (y + unit _ μ) ∉ S.Ω (j + 1)) :
    let z := up (hS S) S.mT S.k j y
    let V₀ := averaged S U₀ j
    let V := averaged S U j
    0 ≤ α₀ → (S.L : ℝ) ^ 2 * α₀ ≤ ε →
    2 * (S.L : ℝ) ^ 2 * α₀ + α₁ ≤ cax →
    2 * α₀ ≤ ρG / (200 * Real.sqrt N * (S.L : ℝ) ^ 2) →
    α₁ ≤ ρG / (24 * Real.pi * (S.L : ℝ)) →
    ∀ b : Bond (nn (hS S) S.mT S.k j),
      b.site ∈ block z (hS S) → b.plus ∈ block (nextCentre z (hS S) μ) (hS S) →
      ‖((V.val b * (V₀.val b)⁻¹ : GLN) : Mat) - 1‖ ≤
        (1 + 48 * Real.pi * (S.L : ℝ)) * α₁ + 2 * (S.L : ℝ) ^ 2 * (59 * Real.sqrt N) * α₀ := by
  intro z V₀ V hα₀ hαε
  have hRM₄ : 4 * S.L ≤ S.R * S.L^S.mM := by omega
  exact retained_interior_straddling_from_parent S U₀ U hLocal hRM hAx
    (ParentAveragingChart.ofRegular S hG U₀ hRegional hU₀ hα₀ hαε hRM₄)
    (ParentAveragingChart.ofRegular S hG U hRegional hU hα₀ hαε hRM₄) hData hj y μ hIn hOut hα₀

end CoreLean.RetainedStraddlingRegularity
