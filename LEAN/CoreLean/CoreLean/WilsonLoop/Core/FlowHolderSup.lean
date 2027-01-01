module

public import CoreLean.ShortestExists
public import CoreLean.WilsonLoop.Core.FlowBaseFamily
public import CoreLean.WilsonLoop.Core.FlowDistance

/-!
# The Hölder supremum at the unit of a field which is small near the boundary of the support

Let `E` be a form which vanishes on the bonds of `X` which are not bonds of `Y'`, with the bound `C(b/a)^β(x)ℓ(x)` at the
sites of `Y'` and with the modulus `(r/b)^β` of its first differences for `r ≤ b(x)`.  Then the seminorm `[E]_β(x)`, which
is formed with the distances up to the unit `a(x)`, is at most `C` times every number `m` which bounds `ℓ` at the sites `x'`
of `Y'` with `|x' - x|₁ ≤ a(x)`, and at the sites `w` next to the boundary described below.

For `r > b(x)` the increment is at most the sum of the two values, and the spacing at `z` is at most `L r`.  If `z` is not a
site of `Y'`, the differences at `z` read the values of `E` at the neighbours `w ∈ Y'` of `z`, where the spacing is `a₀`.  These
neighbours can have the distance `a(x) + a₀` from `x`; so the theorem supposes that `E` vanishes at such a `w` or `ℓ(w) ≤ m`.

## Main statements

* `CoreLean.WilsonLoop.LocalisedSetting.unitHolder_add_le_of_hasModulusAt`

## References

* Core `lem:collar-flow`, "(ii), the Hölder supremum", `eq:flow-closeness`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.LocalisedSetting

open Blocks Transports LatticeKappa

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ}

omit [NeZero N] in
/-- **The Hölder supremum** (Core, `lem:collar-flow`, (ii), the second bound of `eq:flow-closeness`). -/
theorem unitHolder_add_le_of_hasModulusAt [NeZero R'] (𝔖 : LocalisedSetting he R he' R') (hRM : S.L ≤ R * S.L ^ e)
    (hRM' : S.L ≤ R' * S.L ^ e') (hXn : ∀ x ∈ 𝔖.Y, ∀ y, d1 x y ≤ S.L ^ 𝔖.D.toDomSeq.sc x + 2 → y ∈ 𝔖.X)
    (hsc : ∀ x ∈ 𝔖.Y, ∀ p, d1 x p ≤ S.L ^ 𝔖.D'.toDomSeq.sc x → p ∉ 𝔖.Y → 𝔖.D'.toDomSeq.sc x = 0)
    {U : Config N S.size} (hU : IsGField G U) {β C : ℝ} (hβ : 0 < β) (hβ₁ : β ≤ 1) (hC : 0 ≤ C)
    {H E : Form1 N S.size} {ℓ : Site S.size → ℝ} (hℓ : ∀ z, 0 ≤ ℓ z)
    (hE0 : ∀ b ∈ bondsIn 𝔖.X, b ∉ bondsIn 𝔖.Y → E b.1 b.2 = 0)
    (hE : ∀ z ∈ 𝔖.Y, HasModulusAt β U E (𝔖.D.spacingAt z) (S.L ^ 𝔖.D'.toDomSeq.sc z) z
      (C * ((𝔖.D'.spacingAt z / 𝔖.D.spacingAt z) ^ β * ℓ z))) {x : Site S.size} (hx : x ∈ 𝔖.Y)
    (hH : 𝔖.unitHolder β U H x ≤ ℓ x) {m : ℝ}
    (hm : ∀ x' ∈ 𝔖.Y, d1 x' x ≤ S.L ^ 𝔖.D.toDomSeq.sc x → ℓ x' ≤ m)
    (hedge : ∀ w ∈ 𝔖.Y, ∀ z ∉ 𝔖.Y, d1 z w ≤ 1 → d1 x z ≤ S.L ^ 𝔖.D.toDomSeq.sc x → ∀ μ, E μ w = 0 ∨ ℓ w ≤ m) :
    𝔖.unitHolder β U (H + E) x ≤ (1 + 3 * (S.L : ℝ) ^ 6 * C) * m := by
  have hs₀ := S.spacing_pos 0
  have hL₁ : (1 : ℝ) ≤ S.L := by exact_mod_cast S.L_pos
  have hL₀ : (0 : ℝ) < S.L := by linarith only [hL₁]
  have hxm : ℓ x ≤ m := hm x hx (by rw [d1_self]; exact Nat.zero_le _)
  have hm₀ : 0 ≤ m := (hℓ x).trans hxm
  -- the units
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = (S.L : ℝ) ^ 𝔖.D.toDomSeq.sc x := ⟨_, rfl⟩
  have hn₀ : 0 < n := by rw [hn]; positivity
  have han : 𝔖.D.spacingAt x = n * S.spacing 0 := by rw [hn]; exact S.spacing_eq_pow_mul _
  have hbn (v : Site S.size) : 𝔖.D'.spacingAt v = (S.L : ℝ) ^ 𝔖.D'.toDomSeq.sc v * S.spacing 0 :=
    S.spacing_eq_pow_mul _
  have ha₀ := 𝔖.D.spacingAt_pos x
  -- the power of `b/a` against that of `r/a`
  have hpow {v : Site S.size} {d : ℝ} (hd : 0 ≤ d) (hav : 𝔖.D.spacingAt x ≤ (S.L : ℝ) ^ 2 * 𝔖.D.spacingAt v)
      {j : ℕ} (hj : j ≤ 1) (hbv : 𝔖.D'.spacingAt v ≤ (S.L : ℝ) ^ j * (d * S.spacing 0)) :
      (𝔖.D'.spacingAt v / 𝔖.D.spacingAt v) ^ β ≤ (S.L : ℝ) ^ (j + 2) * (d / n) ^ β := by
    have hq : 𝔖.D'.spacingAt v / 𝔖.D.spacingAt v ≤ (S.L : ℝ) ^ (j + 2) * (d / n) := by
      rw [div_le_iff₀ (𝔖.D.spacingAt_pos v)]
      refine hbv.trans ?_
      have h₁ : d * S.spacing 0 = d / n * 𝔖.D.spacingAt x := by rw [han]; field_simp
      have h₂ := mul_le_mul_of_nonneg_left hav (by positivity : 0 ≤ (S.L : ℝ) ^ j * (d / n))
      rw [h₁]
      refine (le_of_eq ?_).trans (h₂.trans (le_of_eq ?_)) <;> ring
    have h₁ : (1 : ℝ) ≤ (S.L : ℝ) ^ (j + 2) := one_le_pow₀ hL₁
    refine (Real.rpow_le_rpow (div_nonneg (𝔖.D'.spacingAt_pos v).le (𝔖.D.spacingAt_pos v).le) hq hβ.le).trans ?_
    rw [Real.mul_rpow (zero_le_one.trans h₁) (by positivity)]
    exact mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le h₁ hβ₁).trans_eq (Real.rpow_one _))
      (Real.rpow_nonneg (by positivity) β)
  -- the differences at a site of `Y'`
  have hval {v : Site S.size} (hv : v ∈ 𝔖.Y) (i : Fin 4 × Fin 4) :
      𝔖.D.spacingAt v ^ 2 * ‖gradU (S.spacing 0 : ℂ) U E i v‖ ≤
        C * ((𝔖.D'.spacingAt v / 𝔖.D.spacingAt v) ^ β * ℓ v) :=
    (sq_mul_norm_gradU_le_unitNorm (𝔖.D.spacingAt_pos v).le i).trans (hE v hv).1
  rw [unitHolder_le_iff (by positivity)]
  intro z hzX γ hne hd hγ
  rw [← hn]
  obtain ⟨d, hdd⟩ : ∃ d : ℝ, d = (d1 x z : ℝ) := ⟨_, rfl⟩
  rw [← hdd]
  have hd1 : 1 ≤ d1 x z := Nat.one_le_iff_ne_zero.2 fun h ↦
    hne (dinf_eq_zero.1 (Nat.le_zero.1 ((dinf_le_d1 x z).trans h.le)))
  have hd₁ : 1 ≤ d := by rw [hdd]; exact_mod_cast hd1
  obtain ⟨w₀, hw₀⟩ : ∃ w₀ : ℝ, w₀ = (d / n) ^ β := ⟨_, rfl⟩
  have hw₀₀ : 0 ≤ w₀ := by rw [hw₀]; positivity
  have hHi : 𝔖.D.spacingAt x ^ 2 * gradIncrement U H x z γ ≤ m * w₀ := by
    have h₁ := gradIncrement_le_unitHolder (𝔖 := 𝔖) (β := β) (U := U) (c := H) hzX hne hd hγ
    rw [← hn, ← hdd, ← hw₀] at h₁
    exact h₁.trans (mul_le_mul_of_nonneg_right (hH.trans hxm) hw₀₀)
  have hL₆ : (1 : ℝ) ≤ (S.L : ℝ) ^ 6 := one_le_pow₀ hL₁
  have hEi : 𝔖.D.spacingAt x ^ 2 * gradIncrement U E x z γ ≤ 3 * (S.L : ℝ) ^ 6 * C * m * w₀ := by
    have hCm : 0 ≤ C * m * w₀ := by positivity
    have hCL : C * m * w₀ ≤ (S.L : ℝ) ^ 6 * (C * m * w₀) := le_mul_of_one_le_left hCm hL₆
    rcases le_or_gt (d1 x z) (S.L ^ 𝔖.D'.toDomSeq.sc x) with hnear | hfar
    · -- within the spacing of `x`
      have h₁ := (hE x hx).2 z γ hγ hnear
      have h₂ : (𝔖.D'.spacingAt x / 𝔖.D.spacingAt x) ^ β *
          ((d1 x z : ℝ) / (S.L ^ 𝔖.D'.toDomSeq.sc x : ℕ)) ^ β = w₀ := by
        rw [← Real.mul_rpow (div_nonneg (𝔖.D'.spacingAt_pos x).le ha₀.le) (by positivity), hw₀, hbn x, han, ← hdd]
        congr 1
        push_cast
        field_simp
      have h₃ : C * ((𝔖.D'.spacingAt x / 𝔖.D.spacingAt x) ^ β * ℓ x) *
          ((d1 x z : ℝ) / (S.L ^ 𝔖.D'.toDomSeq.sc x : ℕ)) ^ β = C * ℓ x * w₀ := by rw [← h₂]; ring
      rw [h₃] at h₁
      have h₄ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hxm hC) hw₀₀
      linarith only [h₁, h₄, hCL, hCm]
    -- the two values
    have hsum : gradIncrement U E x z γ ≤ ‖fun i ↦ gradU (S.spacing 0 : ℂ) U E i z‖ +
        ‖fun i ↦ gradU (S.spacing 0 : ℂ) U E i x‖ := by
      unfold gradIncrement
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ (norm_sub_le _ _).trans ?_
      have h₁ : ‖Ad (U.hol γ) (gradU (S.spacing 0 : ℂ) U E i z)‖ = _ :=
        SmallPlaquettes.norm_Ad_unitary G (hU.hol_mem γ) _
      rw [h₁]
      exact add_le_add (norm_le_pi_norm (fun i ↦ gradU (S.spacing 0 : ℂ) U E i z) i)
        (norm_le_pi_norm (fun i ↦ gradU (S.spacing 0 : ℂ) U E i x) i)
    have hpi {v : Site S.size} {q : ℝ} (hq : 0 ≤ q)
        (h : ∀ i, 𝔖.D.spacingAt x ^ 2 * ‖gradU (S.spacing 0 : ℂ) U E i v‖ ≤ q) :
        𝔖.D.spacingAt x ^ 2 * ‖fun i ↦ gradU (S.spacing 0 : ℂ) U E i v‖ ≤ q := by
      have ha₂ : 0 < 𝔖.D.spacingAt x ^ 2 := pow_pos ha₀ 2
      rw [← le_div_iff₀' ha₂]
      exact (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ (le_div_iff₀' ha₂).2 (h i)
    have hfarR : (S.L : ℝ) ^ 𝔖.D'.toDomSeq.sc x ≤ d := by rw [hdd]; exact_mod_cast hfar.le
    have hxv : 𝔖.D.spacingAt x ^ 2 * ‖fun i ↦ gradU (S.spacing 0 : ℂ) U E i x‖ ≤ (S.L : ℝ) ^ 6 * (C * m * w₀) := by
      refine hpi (by positivity) fun i ↦ (hval hx i).trans ?_
      have h₁ : (𝔖.D'.spacingAt x / 𝔖.D.spacingAt x) ^ β ≤ w₀ := by
        rw [hw₀]
        refine Real.rpow_le_rpow (div_nonneg (𝔖.D'.spacingAt_pos x).le ha₀.le) ?_ hβ.le
        rw [hbn x, han, mul_div_mul_right _ _ hs₀.ne']
        exact div_le_div_of_nonneg_right hfarR hn₀.le
      have h₂ := mul_le_mul_of_nonneg_left (mul_le_mul h₁ hxm (hℓ x) hw₀₀) hC
      linarith only [h₂, hCL]
    have hzx : dinf z x ≤ S.L ^ 𝔖.D.toDomSeq.sc x := (dinf_comm z x).trans_le ((dinf_le_d1 x z).trans hd)
    have haz : 𝔖.D.spacingAt x ≤ S.L * 𝔖.D.spacingAt z := 𝔖.D.spacingAt_le_mul_spacingAt hRM hzx
    have hL₂ : (S.L : ℝ) ≤ (S.L : ℝ) ^ 2 := le_self_pow₀ hL₁ two_ne_zero
    have hzv : 𝔖.D.spacingAt x ^ 2 * ‖fun i ↦ gradU (S.spacing 0 : ℂ) U E i z‖ ≤
        2 * ((S.L : ℝ) ^ 6 * (C * m * w₀)) := by
      by_cases hzY : z ∈ 𝔖.Y
      · -- the spacing at `z` is at most `L r`
        have hbz : 𝔖.D'.spacingAt z ≤ (S.L : ℝ) ^ 1 * (d * S.spacing 0) := by
          by_contra! h
          rw [hbn z, pow_one, ← mul_assoc, mul_lt_mul_iff_left₀ hs₀] at h
          have h₁ : d ≤ (S.L : ℝ) ^ 𝔖.D'.toDomSeq.sc z := (le_mul_of_one_le_left (by linarith only [hd₁]) hL₁).trans h.le
          have h₂ : dinf x z ≤ S.L ^ 𝔖.D'.toDomSeq.sc z := (dinf_le_d1 x z).trans (by rw [hdd] at h₁; exact_mod_cast h₁)
          have h₃ := 𝔖.D'.spacingAt_le_mul_spacingAt hRM' h₂
          rw [hbn z, hbn x, ← mul_assoc, mul_le_mul_iff_left₀ hs₀] at h₃
          have h₄ := mul_le_mul_of_nonneg_left hfarR hL₀.le
          linarith only [h, h₃, h₄]
        have h₁ := hpow (v := z) (by linarith only [hd₁] : 0 ≤ d)
          (haz.trans (mul_le_mul_of_nonneg_right hL₂ (𝔖.D.spacingAt_pos z).le)) (le_refl 1) hbz
        rw [← hw₀, show 1 + 2 = 3 from rfl] at h₁
        have h₂ : ℓ z ≤ m := hm z hzY ((d1_comm z x).trans_le hd)
        refine hpi (by positivity) fun i ↦ ?_
        have h₃ := mul_le_mul_of_nonneg_left (mul_le_mul h₁ h₂ (hℓ z) (by positivity)) hC
        have h₄ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha₀.le haz 2)
          (norm_nonneg (gradU (S.spacing 0 : ℂ) U E i z))
        have h₅ := mul_le_mul_of_nonneg_left ((hval hzY i).trans h₃) (sq_nonneg (S.L : ℝ))
        have h₆ : (S.L : ℝ) ^ 5 * (C * m * w₀) ≤ (S.L : ℝ) ^ 6 * (C * m * w₀) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL₁ (by norm_num)) hCm
        have h₇ : 0 ≤ (S.L : ℝ) ^ 6 * (C * m * w₀) := by positivity
        linarith only [h₄, h₅, h₆, h₇]
      · -- the differences at `z` read the field at the neighbours of `z` in `Y'`
        refine hpi (by positivity) fun i ↦ ?_
        have hz₀ : E i.2 z = 0 := by
          have h₀ : d1 x (z + unit S.size i.2) ≤ S.L ^ 𝔖.D.toDomSeq.sc x + 2 := by
            have h₁ := Transports.d1_triangle x z (z + unit S.size i.2)
            have h₂ := WalkLocal.d1_add_unit_le z i.2
            omega
          exact hE0 (i.2, z) (mem_bondsIn.2 ⟨hzX, hXn x hx _ h₀⟩) fun h ↦ hzY (mem_bondsIn.1 h).1
        obtain ⟨w, hw⟩ : ∃ w : Site S.size, w = z + unit S.size i.1 := ⟨_, rfl⟩
        have hzw : d1 z w ≤ 1 := by rw [hw]; exact WalkLocal.d1_add_unit_le z i.1
        have hxw : d1 x w ≤ S.L ^ 𝔖.D.toDomSeq.sc x + 1 := by
          have h₁ := Transports.d1_triangle x z w
          omega
        by_cases hwm : w ∈ 𝔖.Y ∧ ℓ w ≤ m
        · obtain ⟨hwY, h₆⟩ := hwm
          have hscw : 𝔖.D'.toDomSeq.sc w = 0 :=
            hsc w hwY z ((d1_comm w z).trans_le (hzw.trans (Nat.one_le_pow _ _ S.L_pos))) hzY
          obtain ⟨γ', hγ'⟩ := Transports.exists_shortest w z
          have hne' : w ≠ z := fun h ↦ hzY (h ▸ hwY)
          have hwz : d1 w z = 1 := by
            have h₁ : 1 ≤ d1 w z := Nat.one_le_iff_ne_zero.2 fun h ↦
              hne' (dinf_eq_zero.1 (Nat.le_zero.1 ((dinf_le_d1 w z).trans h.le)))
            have h₂ : d1 w z ≤ 1 := (d1_comm w z).trans_le hzw
            omega
          have h₁ := (hE w hwY).2 z γ' hγ' (by rw [hwz]; exact Nat.one_le_pow _ _ S.L_pos)
          rw [hwz, hscw, pow_zero, Nat.cast_one, div_one, Real.one_rpow, mul_one] at h₁
          have h₂ := hval hwY i
          have h₃ : ‖gradU (S.spacing 0 : ℂ) U E i z‖ ≤
              gradIncrement U E w z γ' + ‖gradU (S.spacing 0 : ℂ) U E i w‖ := by
            have h₄ : ‖Ad (U.hol γ') (gradU (S.spacing 0 : ℂ) U E i z)‖ = _ :=
              SmallPlaquettes.norm_Ad_unitary G (hU.hol_mem γ') _
            rw [← h₄]
            refine (norm_le_norm_sub_add _ (gradU (S.spacing 0 : ℂ) U E i w)).trans (add_le_add ?_ le_rfl)
            exact norm_le_pi_norm (fun i ↦ Ad (U.hol γ') (gradU (S.spacing 0 : ℂ) U E i z) -
              gradU (S.spacing 0 : ℂ) U E i w) i
          have h₄ := mul_le_mul_of_nonneg_left h₃ (sq_nonneg (𝔖.D.spacingAt w))
          have hzw' : 𝔖.D.spacingAt z ≤ S.L * 𝔖.D.spacingAt w := 𝔖.D.spacingAt_le_mul_spacingAt hRM
            ((dinf_comm w z).trans_le ((dinf_le_d1 z w).trans (hzw.trans (Nat.one_le_pow _ _ S.L_pos))))
          have haw : 𝔖.D.spacingAt x ≤ (S.L : ℝ) ^ 2 * 𝔖.D.spacingAt w := by
            have h₅ := mul_le_mul_of_nonneg_left hzw' hL₀.le
            linarith only [haz, h₅]
          have h₅ := hpow (v := w) (d := d) (by linarith only [hd₁]) haw (Nat.zero_le 1) (by
            rw [hbn w, hscw, pow_zero, one_mul, one_mul]
            exact le_mul_of_one_le_left hs₀.le hd₁)
          rw [← hw₀, zero_add] at h₅
          have h₇ := mul_le_mul_of_nonneg_left (mul_le_mul h₅ h₆ (hℓ w) (by positivity)) hC
          have h₈ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha₀.le haw 2)
            (norm_nonneg (gradU (S.spacing 0 : ℂ) U E i z))
          have h₉ : 𝔖.D.spacingAt w ^ 2 * ‖gradU (S.spacing 0 : ℂ) U E i z‖ ≤
              2 * ((S.L : ℝ) ^ 2 * (C * m * w₀)) := by linarith only [h₁, h₂, h₄, h₇]
          have h₁₀ := mul_le_mul_of_nonneg_left h₉ (by positivity : 0 ≤ (S.L : ℝ) ^ 4)
          linarith only [h₈, h₁₀]
        · have hw₁ : E i.2 w = 0 := by
            have h₀ : d1 x (w + unit S.size i.2) ≤ S.L ^ 𝔖.D.toDomSeq.sc x + 2 := by
              have h₁ := Transports.d1_triangle x w (w + unit S.size i.2)
              have h₂ := WalkLocal.d1_add_unit_le w i.2
              omega
            by_cases hwY : w ∈ 𝔖.Y
            · exact (hedge w hwY z hzY hzw hd i.2).resolve_right fun h ↦ hwm ⟨hwY, h⟩
            exact hE0 (i.2, w) (mem_bondsIn.2 ⟨hXn x hx w (hxw.trans (Nat.le_succ _)), hXn x hx _ h₀⟩)
              fun h ↦ hwY (mem_bondsIn.1 h).1
          have h₁ : gradU (S.spacing 0 : ℂ) U E i z = 0 := by
            rw [gradU, Dfw, ← hw, hw₁, hz₀, BlockAverageTransports.Ad_zero, sub_zero, smul_zero]
          rw [h₁, norm_zero, mul_zero]
          positivity
    have h₁ := mul_le_mul_of_nonneg_left hsum (sq_nonneg (𝔖.D.spacingAt x))
    linarith only [h₁, hxv, hzv]
  have h₁ := mul_le_mul_of_nonneg_left (gradIncrement_add_le (U := U) (c := H) (c' := E) (x := x) (z := z) (γ := γ))
    (sq_nonneg (𝔖.D.spacingAt x))
  rw [← hw₀]
  linarith only [h₁, hHi, hEi]

end CoreLean.WilsonLoop.LocalisedSetting

end

end
