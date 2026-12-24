module

public import CoreLean.NC7a

@[expose] public section

/-! # `lem:near-cancellation`, Step 7 (part 2): the second differences of the data

Proof of `lem:near-cancellation`, Step 7: "The function `∂^{γ'}δB_μ` vanishes unless `y` lies within the
`ℓ¹`-distance two of `Q₂`, at at most `(2R + 5)⁴` points, and there it is a second difference of `δB` at bonds of `Q`,
at most `h^{2+β}α'`. The function `∂_+^{γ''}B_ν(w)` is at most `h^{2+β}α` if the four bonds which enter it are bonds of
`Q`, and at most `4hα` otherwise. In the second case an end of one of these bonds, a point within the `ℓ^∞`-distance
`3` of `w = y + z`, lies outside `Q`, at an `ℓ^∞`-distance of at least `4R` from the centre, while `y` lies within the
`ℓ^∞`-distance `R + 2` of the centre; hence `|z|₁ ≥ |z|_∞ ≥ 3R − 5 ≥ R − 1`, since `R ≥ 2`."

`boxQ2 q R` is the set of the points of `ℤ⁴` within the `ℓ^∞`-distance `R + 2` of the centre, with at most `(2R + 5)⁴`
points (`card_boxQ2`). A point within the `ℓ^∞`-distance `2` of a point of `Q₂` is the first end of a bond of `Q` of
every direction (`inCube_near`). The backward second difference of `δB_μ` (zero at the bonds whose first end is not in
`Q₂`) is at most `h^{2+β}α'` and vanishes outside `boxQ2` (`D2_dB`); the forward one of `B_ν` at `y + z`, `y ∈ boxQ2`,
is at most `h^{2+β}α + 4hα·1[|z|₁ ≥ R − 1]` (`D2_B`).
* `boxQ2`, `mem_boxQ2`, `card_boxQ2`, `Bz_norm`, `inCube_near`, `far_of_not_inCube`, `single_bounds`,
  `single_add_bounds`, `zero_bounds`, `offset_near`, `D2_dB`, `D2_B`. -/

open Metric Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedNear

open NearCancellationR VanishingMoments

/-- The points of `ℤ⁴` within the `ℓ^∞`-distance `R + 2` of `q`. -/
def boxQ2 (q : P) (R : ℝ) : Finset Z4 :=
  Fintype.piFinset fun i => Finset.Icc ⌈q i - R - 2⌉ ⌊q i + R + 2⌋

lemma mem_boxQ2 {q : P} {R : ℝ} {y : Z4} : y ∈ boxQ2 q R ↔ ∀ i, |(y i : ℝ) - q i| ≤ R + 2 := by
  rw [boxQ2, Fintype.mem_piFinset]
  refine forall_congr' fun i => ?_
  rw [Finset.mem_Icc, Int.ceil_le, Int.le_floor, abs_le]
  constructor
  · rintro ⟨h1, h2⟩; constructor <;> linarith
  · rintro ⟨h1, h2⟩; constructor <;> linarith

lemma card_boxQ2 (q : P) {R : ℝ} (hR : 0 ≤ R) : ((boxQ2 q R).card : ℝ) ≤ (2 * R + 5) ^ 4 := by
  rw [boxQ2, Fintype.card_piFinset, Nat.cast_prod]
  have h : ∀ i, (((Finset.Icc ⌈q i - R - 2⌉ ⌊q i + R + 2⌋).card : ℕ) : ℝ) ≤ 2 * R + 5 := fun i => by
    rw [Int.card_Icc]
    have h1 := Int.ceil_le_floor_add_one (q i - R - 2)
    have h2 : (⌈q i - R - 2⌉ : ℝ) ≥ q i - R - 2 := Int.le_ceil _
    have h3 : (⌊q i + R + 2⌋ : ℝ) ≤ q i + R + 2 := Int.floor_le _
    rcases le_or_gt 0 (⌊q i + R + 2⌋ + 1 - ⌈q i - R - 2⌉) with h4 | h4
    · rw [show ((Int.toNat (⌊q i + R + 2⌋ + 1 - ⌈q i - R - 2⌉) : ℕ) : ℝ) =
          ((⌊q i + R + 2⌋ + 1 - ⌈q i - R - 2⌉ : ℤ) : ℝ) by exact_mod_cast Int.toNat_of_nonneg h4]
      push_cast
      linarith
    · rw [Int.toNat_of_nonpos h4.le]; simp; linarith
  calc ∏ i, (((Finset.Icc ⌈q i - R - 2⌉ ⌊q i + R + 2⌋).card : ℕ) : ℝ) ≤ ∏ _i : Fin 4, (2 * R + 5) :=
        Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ => h i
    _ = (2 * R + 5) ^ 4 := by simp

variable {N : ℕ} {G : GaugeGroup N} {hG : G.LieInput} {q : P} {R : ℝ} {Ed : Type*}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable (Γ : NCGraph q R Ed)

lemma Bz_norm {h α β : ℝ} {B : V hG Ed} (hB : DataBounds Γ h α β B) (hha : 0 ≤ h * α) (w : Z4) (ν : Fin 4) :
    ‖Bz Γ B w ν‖ ≤ h * α := by
  classical
  by_cases hw : InCube q (4 * R) (w, ν)
  · exact hB.first w ν hw
  · unfold Bz; rw [dite_eq_right_of_eq_false (eq_false hw), norm_zero]; exact hha

omit Γ in
/-- **A point near `Q₂` is the first end of a bond of `Q`.** -/
lemma inCube_near (hR : 1 ≤ R) {p p' : Z4} (hp : lpt p ∈ cube q R) (h : ∀ i, |((p' i : ℝ) - p i)| ≤ 2) (μ : Fin 4) :
    InCube q (4 * R) (p', μ) := by
  have hev : ∀ i, |((ev μ) i : ℝ)| ≤ 1 := fun i => by rw [ev_apply]; split_ifs <;> simp
  constructor
  · intro i
    have h1 := hp i
    have h2 := h i
    simp only [lpt_apply] at h1 ⊢
    rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith
  · intro i
    have h1 := hp i
    have h2 := h i
    have h3 := hev i
    simp only [lpt_apply, Pi.add_apply, Int.cast_add] at h1 ⊢
    rw [abs_le] at h1 h2 h3 ⊢
    constructor <;> linarith

omit Γ in
/-- **A bond which is not a bond of `Q`, near `y + z` with `y ∈ boxQ2`, has `|z|₁ ≥ R − 1`.** -/
lemma far_of_not_inCube (hR : 2 ≤ R) {y z o : Z4} (hy : y ∈ boxQ2 q R) (ho : ∀ i, 0 ≤ o i ∧ o i ≤ 2) {ν : Fin 4}
    (h : ¬ InCube q (4 * R) (y + z + o, ν)) : R - 1 ≤ n1 z := by
  rw [mem_boxQ2] at hy
  have key : ∀ w : Z4, (∀ i, 0 ≤ (w i : ℝ) ∧ (w i : ℝ) ≤ 3) → lpt (y + z + w) ∉ cube q (4 * R) → R - 1 ≤ n1 z := by
    intro w hw hc
    simp only [cube, Set.mem_ofPred_eq, not_forall, not_le] at hc
    obtain ⟨i, hi⟩ := hc
    have h1 := hy i
    have h2 := hw i
    simp only [lpt_apply, Pi.add_apply, Int.cast_add] at hi
    have hzi : |(z i : ℝ)| ≤ n1 z :=
      Finset.single_le_sum (f := fun j => |(z j : ℝ)|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
    rw [abs_le] at h1
    rcases lt_abs.mp hi with hi | hi
    · have : R - 1 ≤ (z i : ℝ) := by linarith only [hi, h1, h2.2, hR]
      exact this.trans ((le_abs_self _).trans hzi)
    · have : R - 1 ≤ -(z i : ℝ) := by linarith only [hi, h1, h2.1, hR]
      exact this.trans ((neg_le_abs _).trans hzi)
  by_cases h1 : lpt (y + z + o) ∈ cube q (4 * R)
  · refine key (o + ev ν) (fun i => ?_) (fun h2 => h ⟨h1, by
      show lpt (y + z + o + ev ν) ∈ cube q (4 * R)
      rwa [add_assoc (y + z)]⟩)
    have h0' : (0 : ℝ) ≤ o i := by exact_mod_cast (ho i).1
    have h2' : (o i : ℝ) ≤ 2 := by exact_mod_cast (ho i).2
    rw [Pi.add_apply, Int.cast_add, ev_apply]
    split_ifs <;> push_cast <;> constructor <;> linarith
  · exact key o (fun i => ⟨by exact_mod_cast (ho i).1, by have := (ho i).2; exact_mod_cast this.trans (by norm_num)⟩)
      h1


omit Γ in
lemma single_bounds (κ : Fin 4) : ∀ i, 0 ≤ (Pi.single κ 1 : Z4) i ∧ (Pi.single κ 1 : Z4) i ≤ 2 := fun i => by
  by_cases h : i = κ
  · subst h; simp
  · rw [Pi.single_eq_of_ne h]; simp

omit Γ in
lemma single_add_bounds (κ κ' : Fin 4) :
    ∀ i, 0 ≤ (Pi.single κ 1 + Pi.single κ' 1 : Z4) i ∧ (Pi.single κ 1 + Pi.single κ' 1 : Z4) i ≤ 2 := fun i => by
  have h1 := single_bounds κ i
  have h2 := single_bounds κ' i
  have h1' : (Pi.single κ 1 : Z4) i ≤ 1 := by
    by_cases h : i = κ
    · subst h; simp
    · rw [Pi.single_eq_of_ne h]; simp
  have h2' : (Pi.single κ' 1 : Z4) i ≤ 1 := by
    by_cases h : i = κ'
    · subst h; simp
    · rw [Pi.single_eq_of_ne h]; simp
  rw [Pi.add_apply]; omega

omit Γ in
lemma zero_bounds : ∀ i, 0 ≤ (0 : Z4) i ∧ (0 : Z4) i ≤ 2 := fun i => by simp

omit Γ in
/-- Two points `y − a`, `y − a'` with offsets in `[0, 2]` are within the `ℓ^∞`-distance `2`. -/
lemma offset_near {y a a' : Z4} (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 2) (ha' : ∀ i, 0 ≤ a' i ∧ a' i ≤ 2) :
    ∀ i, |(((y - a') i : ℤ) : ℝ) - ((y - a) i : ℤ)| ≤ 2 := fun i => by
  have a1 : (0 : ℝ) ≤ a i := by exact_mod_cast (ha i).1
  have a2 : ((a i : ℤ) : ℝ) ≤ 2 := by exact_mod_cast (ha i).2
  have a3 : (0 : ℝ) ≤ a' i := by exact_mod_cast (ha' i).1
  have a4 : ((a' i : ℤ) : ℝ) ≤ 2 := by exact_mod_cast (ha' i).2
  rw [abs_le]
  simp only [Pi.sub_apply, Int.cast_sub]
  constructor <;> linarith

/-- **The second differences of `δB`.** -/
theorem D2_dB (hR : 2 ≤ R) {h α' β : ℝ} {δB : V hG Ed} (hδB : DataBounds Γ h α' β δB) (hpos : 0 ≤ h ^ (2 + β) * α')
    (hQ2 : ∀ b : BondQ q R, lpt b.1.1 ∉ cube q R → δB (Γ.bond b) = 0) (μ κ0 κ1 : Fin 4) (y : Z4) :
    ‖dk κ1 (dk κ0 (fun w => Bz Γ δB w μ)) y‖ ≤ h ^ (2 + β) * α' ∧
      (y ∉ boxQ2 q R → dk κ1 (dk κ0 (fun w => Bz Γ δB w μ)) y = 0) := by
  classical
  have hR1 : 1 ≤ R := by linarith only [hR]
  -- the values at the points outside `Q₂` vanish
  have hzero : ∀ p : Z4, lpt p ∉ cube q R → Bz Γ δB p μ = 0 := fun p hp => by
    unfold Bz
    split_ifs with hc
    · rw [hQ2 ⟨(p, μ), hc⟩ hp]; rfl
    · rfl
  have hexp : dk κ1 (dk κ0 (fun w => Bz Γ δB w μ)) y = Bz Γ δB (y - 0) μ - Bz Γ δB (y - Pi.single κ0 1) μ -
      Bz Γ δB (y - Pi.single κ1 1) μ + Bz Γ δB (y - (Pi.single κ1 1 + Pi.single κ0 1)) μ := by
    simp only [VanishingMoments.dk, sub_zero, sub_sub]
    abel
  -- one of the four points in `Q₂` puts all four in `Q`
  by_cases hany : ∃ a : Z4, (∀ i, 0 ≤ a i ∧ a i ≤ 2) ∧ (a = 0 ∨ a = Pi.single κ0 1 ∨ a = Pi.single κ1 1 ∨
      a = Pi.single κ1 1 + Pi.single κ0 1) ∧ lpt (y - a) ∈ cube q R
  · obtain ⟨a, ha, _, hya⟩ := hany
    have hall : ∀ a' : Z4, (∀ i, 0 ≤ a' i ∧ a' i ≤ 2) → InCube q (4 * R) (y - a', μ) := fun a' ha' =>
      inCube_near hR1 hya (offset_near ha ha') μ
    set P3 := y - (Pi.single κ1 1 + Pi.single κ0 1) with hP3
    have e0 : P3 + ev κ0 = y - Pi.single κ1 1 := by rw [hP3]; abel
    have e1 : P3 + ev κ1 = y - Pi.single κ0 1 := by rw [hP3]; abel
    have e2 : P3 + ev κ0 + ev κ1 = y - 0 := by rw [hP3]; abel
    have hd := hδB.diff2 P3 μ κ0 κ1 (hall _ (single_add_bounds κ1 κ0))
      (by rw [e0]; exact hall _ (single_bounds κ1)) (by rw [e1]; exact hall _ (single_bounds κ0))
      (by rw [e2]; exact hall _ zero_bounds)
    rw [e2, e0, e1] at hd
    refine ⟨?_, fun hy => ?_⟩
    · rw [hexp]
      calc _ = ‖Bz Γ δB (y - 0) μ - Bz Γ δB (y - Pi.single κ1 1) μ - Bz Γ δB (y - Pi.single κ0 1) μ +
            Bz Γ δB P3 μ‖ := by congr 1; abel
        _ ≤ _ := hd
    · exfalso
      rw [mem_boxQ2] at hy
      push Not at hy
      obtain ⟨i, hi⟩ := hy
      have h1 := hya i
      have h2 := ha i
      simp only [lpt_apply, Pi.sub_apply, Int.cast_sub] at h1
      have h2' : (0 : ℝ) ≤ a i := by exact_mod_cast h2.1
      have h2'' : ((a i : ℤ) : ℝ) ≤ 2 := by exact_mod_cast h2.2
      rw [abs_le] at h1
      rcases lt_abs.mp hi with hi | hi <;> linarith
  · push Not at hany
    have hz : ∀ a : Z4, (∀ i, 0 ≤ a i ∧ a i ≤ 2) → (a = 0 ∨ a = Pi.single κ0 1 ∨ a = Pi.single κ1 1 ∨
        a = Pi.single κ1 1 + Pi.single κ0 1) → Bz Γ δB (y - a) μ = 0 := fun a ha ha' =>
      hzero _ (hany a ha ha')
    have hval : dk κ1 (dk κ0 (fun w => Bz Γ δB w μ)) y = 0 := by
      rw [hexp, hz 0 zero_bounds (Or.inl rfl), hz _ (single_bounds κ0) (Or.inr (Or.inl rfl)),
        hz _ (single_bounds κ1) (Or.inr (Or.inr (Or.inl rfl))),
        hz _ (single_add_bounds κ1 κ0) (Or.inr (Or.inr (Or.inr rfl)))]
      simp
    exact ⟨by rw [hval, norm_zero]; exact hpos, fun _ => hval⟩

/-- **The second differences of `B`.** -/
theorem D2_B (hR : 2 ≤ R) {h α β : ℝ} {B : V hG Ed} (hB : DataBounds Γ h α β B) (hha : 0 ≤ h * α)
    (hpos : 0 ≤ h ^ (2 + β) * α) (ν κ2 κ3 : Fin 4) {y : Z4} (hy : y ∈ boxQ2 q R) (z : Z4) :
    ‖fdM κ3 (fdM κ2 (fun w => Bz Γ B w ν)) (y + z)‖ ≤
      h ^ (2 + β) * α + 4 * (h * α) * (if R - 1 ≤ n1 z then 1 else 0) := by
  have hexp : fdM κ3 (fdM κ2 (fun w => Bz Γ B w ν)) (y + z) = Bz Γ B (y + z + ev κ2 + ev κ3) ν -
      Bz Γ B (y + z + ev κ2) ν - Bz Γ B (y + z + ev κ3) ν + Bz Γ B (y + z) ν := by
    simp only [fdM]
    rw [show y + z + ek κ3 + ek κ2 = y + z + ev κ2 + ev κ3 by abel]
    abel
  rw [hexp]
  by_cases hall : InCube q (4 * R) (y + z, ν) ∧ InCube q (4 * R) (y + z + ev κ2, ν) ∧
      InCube q (4 * R) (y + z + ev κ3, ν) ∧ InCube q (4 * R) (y + z + ev κ2 + ev κ3, ν)
  · have hd := hB.diff2 (y + z) ν κ2 κ3 hall.1 hall.2.1 hall.2.2.1 hall.2.2.2
    have h4 : 0 ≤ 4 * (h * α) * (if R - 1 ≤ n1 z then 1 else 0) := by
      have := hha; split_ifs <;> positivity
    linarith only [hd, h4]
  · have hfar : R - 1 ≤ n1 z := by
      by_cases h1 : InCube q (4 * R) (y + z + 0, ν)
      · rw [add_zero] at h1
        by_cases h2 : InCube q (4 * R) (y + z + ev κ2, ν)
        · by_cases h3 : InCube q (4 * R) (y + z + ev κ3, ν)
          · have h4 : ¬ InCube q (4 * R) (y + z + (Pi.single κ2 1 + Pi.single κ3 1), ν) := by
              rw [← add_assoc]; exact fun h4 => hall ⟨h1, h2, h3, h4⟩
            exact far_of_not_inCube hR hy (single_add_bounds κ2 κ3) h4
          · exact far_of_not_inCube hR hy (single_bounds κ3) h3
        · exact far_of_not_inCube hR hy (single_bounds κ2) h2
      · exact far_of_not_inCube hR hy zero_bounds h1
    rw [ite_eq_left hfar, mul_one]
    have b1 := Bz_norm Γ hB hha (y + z + ev κ2 + ev κ3) ν
    have b2 := Bz_norm Γ hB hha (y + z + ev κ2) ν
    have b3 := Bz_norm Γ hB hha (y + z + ev κ3) ν
    have b4 := Bz_norm Γ hB hha (y + z) ν
    have n1' := norm_add_le (Bz Γ B (y + z + ev κ2 + ev κ3) ν - Bz Γ B (y + z + ev κ2) ν -
      Bz Γ B (y + z + ev κ3) ν) (Bz Γ B (y + z) ν)
    have n2 := norm_sub_le (Bz Γ B (y + z + ev κ2 + ev κ3) ν - Bz Γ B (y + z + ev κ2) ν) (Bz Γ B (y + z + ev κ3) ν)
    have n3 := norm_sub_le (Bz Γ B (y + z + ev κ2 + ev κ3) ν) (Bz Γ B (y + z + ev κ2) ν)
    linarith only [b1, b2, b3, b4, n1', n2, n3, hpos]

end RetainedNear
end CoreLean

end
