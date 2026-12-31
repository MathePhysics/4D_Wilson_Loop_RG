module

public import CoreLean.WilsonLoop.Core.ZoneCutoff

/-!
# Third differences of the transition cut-off

Core `prop:third-pair`, `eq:third-zone-field`. Average the twofold
cut-off once more. The two widths are chosen so that the first three
differences in the layer unit are at most one in a band of six units.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks LatticePaths

variable {n : ℕ} [NeZero n] {S : Scales} {h : ℕ}

/-- The second forward difference without division by the mesh. -/
def zoneDouble (φ : Site n → ℝ) (μ ν : Fin 4) (x : Site n) : ℝ :=
  (φ (x + unit _ μ + unit _ ν) - φ (x + unit _ μ)) - (φ (x + unit _ ν) - φ x)

/-- The extra modulus for the transition in `prop:third-pair`. -/
structure ZoneHolderCutoff (S : Scales) (h : ℕ) (κ : ℝ) (χ : Site S.size → ℝ) : Prop
    extends IsUnitCutoff S h (κ / 2) χ where
  third : ∀ x ι μ ν, ((S.L : ℝ) ^ h) ^ 3 *
    |zoneDouble χ μ ν (x + unit _ ι) - zoneDouble χ μ ν x| ≤ κ

/-- A band of width `6 p a_h`. With `p = 1` this fits the two margins
of four units in the annulus of width `M_c ≥ 14`. -/
theorem exists_zoneHolderCutoff (S : Scales) (h r : ℕ) {p : ℕ} (hp : 1 ≤ p)
    (W : Finset (Site S.size)) :
    ∃ χ, ZoneHolderCutoff S h (p : ℝ)⁻¹ χ ∧ (∀ x ∈ siteNbhd W r, χ x = 1) ∧
      ∀ x ∉ siteNbhd W (r + 6 * (p * S.L ^ h)), χ x = 0 := by
  let m := p * S.L ^ h
  let f := siteCutoff W (r + m) (2 * m)
  let χ := translationMean m (signedUnits S.size) f
  have hm : m ≠ 0 := (Nat.mul_pos hp (pow_pos S.L_pos h)).ne'
  have h2m : 2 * m ≠ 0 := by positivity
  have hL : 0 < (S.L : ℝ) ^ h := pow_pos (by exact_mod_cast S.L_pos) _
  have hpm : (S.L : ℝ) ^ h * (m : ℝ)⁻¹ = (p : ℝ)⁻¹ := by
    unfold m
    push_cast
    rw [mul_inv, mul_left_comm, mul_inv_cancel₀ hL.ne', mul_one]
  have hle : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hp)
  have hdiff (μ) (x : Site S.size) :
      |χ (x + unit _ μ) - χ x| ≤ ((2 * m : ℕ) : ℝ)⁻¹ := by
    simpa only [translationMean_sub, translationMean_comp_add, χ, f] using
      abs_translationMean_le (l := signedUnits S.size) (f := fun y ↦ f (y + unit _ μ) - f y)
        hm (fun y ↦ abs_siteCutoff_add_sub_le (A := W) (r := r + m) h2m y μ) x
  have hsecond (μ ν) (x : Site S.size) :
      |zoneDouble f μ ν x| ≤ 2 * ((2 * m : ℕ) : ℝ)⁻¹ ^ 2 :=
    abs_siteCutoff_second_diff_le (A := W) (r := r + m) h2m x μ ν
  have he (μ ν) (x : Site S.size) :
      zoneDouble χ μ ν x = translationMean m (signedUnits S.size) (zoneDouble f μ ν) x := by
    unfold zoneDouble
    simp only [χ, translationMean_sub, translationMean_comp_add]
    rw [translationMean_comp_add (f := fun z ↦ f (z + unit _ ν)) (v := unit _ μ),
      translationMean_comp_add]
  have hhalf : (S.L : ℝ) ^ h * ((2 * m : ℕ) : ℝ)⁻¹ = (p : ℝ)⁻¹ / 2 := by
    push_cast
    rw [mul_inv, mul_left_comm, hpm]
    ring
  refine ⟨χ, ⟨⟨fun x ↦ translationMean_mem_Icc hm (fun _ _ ↦ siteCutoff_mem_Icc h2m _),
    fun x μ ↦ ?_, fun x μ ν ↦ ?_⟩, fun x ι μ ν ↦ ?_⟩, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · exact (mul_le_mul_of_nonneg_left (hdiff μ x) hL.le).trans_eq hhalf
  · change _ * |zoneDouble χ μ ν x| ≤ _
    rw [he]
    refine (mul_le_mul_of_nonneg_left (abs_translationMean_le hm (hsecond μ ν) x)
      (sq_nonneg _)).trans ?_
    rw [mul_left_comm, ← mul_pow, hhalf]
    linarith only [pow_le_of_le_one (inv_nonneg.2 (Nat.cast_nonneg p)) hle (by decide : 2 ≠ 0)]
  · rw [he, he]
    have hd (z y) : |zoneDouble f μ ν z - zoneDouble f μ ν y| ≤
        4 * ((2 * m : ℕ) : ℝ)⁻¹ ^ 2 := (abs_sub _ _).trans
          ((add_le_add (hsecond μ ν z) (hsecond μ ν y)).trans_eq (by ring))
    refine (mul_le_mul_of_nonneg_left (abs_translationMean_add_sub_le hm hd
      (Or.inr (neg_unit_mem_signedUnits ι)) x) (pow_pos hL 3).le).trans ?_
    calc
      _ = ((S.L : ℝ) ^ h * (m : ℝ)⁻¹) *
          (4 * ((S.L : ℝ) ^ h * ((2 * m : ℕ) : ℝ)⁻¹) ^ 2) := by ring
      _ = ((p : ℝ)⁻¹) ^ 3 := by rw [hpm, hhalf]; ring
      _ ≤ _ := pow_le_of_le_one (by positivity) hle (by decide)
  · refine translationMean_eq_of_forall hm fun v hv ↦ siteCutoff_eq_one h2m ?_
    obtain ⟨y,hy,hxy⟩ : ∃ y ∈ W, dinf x y ≤ r := mem_siteNbhd.1 hx
    have hd : dinf x (x + v) ≤ m - 1 := dinf_add_translationShifts_le hv x
    exact mem_siteNbhd.2 ⟨y,hy,(dinf_triangle _ x _).trans (by rw [Blocks.dinf_comm]; omega)⟩
  · refine translationMean_eq_of_forall hm fun v hv ↦ siteCutoff_eq_zero h2m fun h ↦ hx ?_
    obtain ⟨y,hy,hxy⟩ : ∃ y ∈ W, dinf (x + v) y ≤ r + m + 2 * (2 * m) := mem_siteNbhd.1 h
    have hd : dinf x (x + v) ≤ m - 1 := dinf_add_translationShifts_le hv x
    exact mem_siteNbhd.2 ⟨y,hy,(dinf_triangle _ (x + v) _).trans (by change _ ≤ r + 6 * m; omega)⟩

/-- The modulus of the second differences in the layer unit. -/
theorem ZoneHolderCutoff.zoneDouble_le {κ : ℝ} {χ : Site S.size → ℝ}
    (H : ZoneHolderCutoff S h κ χ) (x z : Site S.size) (μ ν : Fin 4) :
    |zoneDouble χ μ ν x - zoneDouble χ μ ν z| ≤
      κ * ((d1 x z : ℝ) / ((S.L : ℝ) ^ h) ^ 3) := by
  have hL : 0 < ((S.L : ℝ) ^ h) ^ 3 := pow_pos (pow_pos (by exact_mod_cast S.L_pos) _) _
  rw [mul_div_assoc', mul_div_right_comm]
  exact LipSteps.lip_of_steps (zoneDouble χ μ ν) (fun y ι ↦
    (le_div_iff₀' hL).2 (H.third y ι μ ν)) x z

/-- The cut-off contribution to the mixed difference in `eq:third-zone-field`. -/
theorem ZoneHolderCutoff.zoneThirdDiff {κ q ω : ℝ} {χ : Site S.size → ℝ}
    (H : ZoneHolderCutoff S h κ χ) {x z : Site S.size} (hq : q = 1 / (S.L : ℝ) ^ h)
    (hd : d1 x z * q ≤ ω) (μ ν : Fin 4) :
    let d := fun p ↦ χ (p + unit _ ν) - χ p
    |(d (z + unit _ μ) - d z) - (d (x + unit _ μ) - d x)| ≤ q ^ 2 * ω * κ := by
  intro d
  rw [abs_sub_comm]
  have hk : 0 ≤ κ := by linarith only [H.toIsUnitCutoff.nonneg]
  refine (H.zoneDouble_le x z μ ν).trans ?_
  calc
    _ = q ^ 2 * (d1 x z * q) * κ := by rw [hq]; ring
    _ ≤ _ := by gcongr

/-- The two cut-offs of `prop:third-pair` with a common bound `1/p`
on their first two differences. The outer cut-off uses a band of
width `3p` in place of `2p`, retaining the three four-unit margins. -/
theorem exists_zoneHolderBand (S : Scales) (h r : ℕ) {w : ℕ}
    (hw : 32 ≤ w) (W : Finset (Site S.size)) :
    ∃ t p θ χ, w ≤ 12 * p ∧ 2 ≤ p ∧
      ZoneCutoff S h (r + 4 * S.L ^ h) p W θ ∧
      ZoneHolderCutoff S h (2 * (p : ℝ)⁻¹) χ ∧
      IsUnitCutoff S h (p : ℝ)⁻¹ χ ∧
      (∀ x ∈ siteNbhd W t, χ x = 1) ∧
      (∀ x ∉ siteNbhd W (t + 3 * (p * S.L ^ h)), χ x = 0) ∧
      r + 4 * S.L ^ h + 2 * (p * S.L ^ h) + 4 * S.L ^ h ≤ t ∧
      t + 3 * (p * S.L ^ h) + 4 * S.L ^ h ≤ r + w * S.L ^ h := by
  let k := (w + 23) / 24
  let p := 2 * k
  let t := r + 4 * S.L ^ h + 2 * (p * S.L ^ h) + 4 * S.L ^ h
  have hk : 1 ≤ k := by unfold k; omega
  have hp : 2 ≤ p := by unfold p; omega
  have hw' : w ≤ 12 * p := by unfold p k; omega
  have hl : 12 + 5 * p ≤ w := by unfold p k; omega
  obtain ⟨θ, χ₀, hθ, _, _⟩ : ∃ θ χ₀, ZoneCutoff S h (r + 4 * S.L ^ h) p W θ ∧
      ZoneCutoff S h t p W χ₀ ∧ ∀ x, θ x ≠ 0 → ∀ y ∈ siteNbhd {x} (4 * S.L ^ h), χ₀ y = 1 :=
    exists_zoneCutoffs S h (r + 4 * S.L ^ h) (4 * S.L ^ h) hp W
  obtain ⟨χ, hχ, ho, hz⟩ : ∃ χ, ZoneHolderCutoff S h (k : ℝ)⁻¹ χ ∧
      (∀ x ∈ siteNbhd W t, χ x = 1) ∧ ∀ x ∉ siteNbhd W (t + 6 * (k * S.L ^ h)), χ x = 0 :=
    exists_zoneHolderCutoff S h t hk W
  have eq : 2 * (p : ℝ)⁻¹ = (k : ℝ)⁻¹ := by
    unfold p
    push_cast
    rw [mul_inv, mul_inv_cancel_left₀ (by norm_num : (2 : ℝ) ≠ 0)]
  refine ⟨t,p,θ,χ,hw',hp,hθ,by rwa [eq],?_,ho,?_,le_rfl,?_⟩
  · have he : (k : ℝ)⁻¹ / 2 = (p : ℝ)⁻¹ := by rw [← eq]; ring
    rw [← he]
    exact hχ.toIsUnitCutoff
  · rw [show 3 * (p * S.L ^ h) = 6 * (k * S.L ^ h) by unfold p; ring]
    exact hz
  · have bound : (12 + 5 * p) * S.L ^ h ≤ w * S.L ^ h :=
      Nat.mul_le_mul_right _ hl
    rw [add_mul, mul_assoc] at bound
    unfold t
    omega

end CoreLean.WilsonLoop
