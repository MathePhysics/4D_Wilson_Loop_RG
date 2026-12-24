module

public import CoreLean.RetainedStepSetting
public import CoreLean.LocalLevels

@[expose] public section

/-!
# The central bonds and the decoupling of the fixed-point equation

BALABAN_CORE.tex (`1936e8b411ec`), the proof of `prop:unit-linearising`(ii): "A central bond `b₀(c')` has its ends in
`B¹(c'₋)` and `B¹(c'₊)`, so that it is a bond of `B¹(c)` only for `c' = c`."

On `T^{(j)} = Site (nn h m k j)` with `nn h m k j = L · nn h m k (j + 1)` (`j < k`) and `nn h m k (j + 1) ≥ 3`
(`h ≥ 1`, `m ≥ 1`), the offsets from `c₋ = Ly` are integers determined modulo `L · nn(j+1)`, and the offsets of the two
ends of `b₀(c')` are `L(y' - y) + he_{μ'}` and `L(y' - y) + (h + 1)e_{μ'}`. The coordinates of the offsets of the
points of `B¹(c)` lie in `[-h, h]`, except the coordinate `μ`, which lies in `[-h, 3h + 1]`.

* `central_bond_unique`: if `b₀(c')` is a bond of `B¹(c)`, then `c' = c`;
* `cb_injective`: the central bonds of different bonds are different.
-/

open Matrix

noncomputable section

namespace CoreLean
namespace RetainedUnit

open LatticePaths AxialReference MultiscaleAverages

variable {n : ℕ} [NeZero n] {h : ℕ}

lemma inBc_rep_ne {y x : Site n} {μ σ : Fin 4} (hx : InBc y h μ x) (hσ : σ ≠ μ) :
    -(h : ℤ) ≤ rep y h x σ ∧ rep y h x σ ≤ h := by
  rcases hx with hm | hp
  · exact hm σ
  · exact (hp σ).1 hσ

lemma inBc_rep_eq {y x : Site n} {μ : Fin 4} (hx : InBc y h μ x) :
    -(h : ℤ) ≤ rep y h x μ ∧ rep y h x μ ≤ 3 * h + 1 := by
  rcases hx with hm | hp
  · exact ⟨(hm μ).1, by linarith [(hm μ).2]⟩
  · exact ⟨by linarith [((hp μ).2 rfl).1], ((hp μ).2 rfl).2⟩

/-- A multiple of `L = 2h + 1` in `[-2h, 2h]` is zero. -/
lemma mul_L_eq_zero {s : ℤ} (h1 : -(2 * (h : ℤ)) ≤ (2 * h + 1) * s) (h2 : (2 * h + 1) * s ≤ 2 * h) : s = 0 := by
  rcases lt_trichotomy s 0 with hs | hs | hs
  · nlinarith
  · exact hs
  · nlinarith

lemma val_sub_eq_zero {n' : ℕ} [NeZero n'] {a b : ZMod n'} {t : ℤ}
    (he : ((a.val : ℤ) - b.val) = n' * t) : a = b := by
  have ha := ZMod.val_lt a
  have hb := ZMod.val_lt b
  have ht : t = 0 := by
    rcases lt_trichotomy t 0 with h' | h' | h'
    · nlinarith
    · exact h'
    · nlinarith
  rw [ht, mul_zero, sub_eq_zero] at he
  exact ZMod.val_injective _ (by exact_mod_cast he)

variable {m k j : ℕ}

lemma nn_succ_ge (hh : 1 ≤ h) (hm : 1 ≤ m) : 3 ≤ nn h m k (j + 1) := by
  unfold nn
  have : 2 * h + 1 ≤ (2 * h + 1) ^ (m + (k - (j + 1))) :=
    Nat.le_self_pow (by omega) _
  omega

/-- The offset from `Ly` of a point `x` is congruent to the integer `L(y' - y) + e` whenever `x - Ly` is its cast. -/
lemma offset_congr (hj : j < k) {y y' : CoarseL h m k j} {x : FineL h m k j} (σ : Fin 4) (e : ℤ)
    (hx : x σ - up h m k j y σ = (((2 * h + 1 : ℕ) : ℤ) * (((y' σ).val : ℤ) - (y σ).val) + e : ℤ)) :
    ∃ t : ℤ, ((2 * h + 1 : ℕ) : ℤ) * (((y' σ).val : ℤ) - (y σ).val) + e - rep (up h m k j y) h x σ =
      ((2 * h + 1 : ℕ) : ℤ) * (nn h m k (j + 1) : ℤ) * t := by
  have hc := rep_cast (up h m k j y) h x σ
  rw [hx] at hc
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 hc
  obtain ⟨t, ht⟩ := hd
  refine ⟨t, ?_⟩
  rw [ht, nn_succ h m k j hj]
  push_cast; ring

/-! ### Three congruences -/

/-- Coordinates other than `μ` and `μ'`: `L D - a ≡ 0` modulo `Ln'` with `|a| ≤ h` forces `D ≡ 0` modulo `n'`. -/
lemma arith_off {n' D t a : ℤ} (ht : (2 * (h : ℤ) + 1) * D + 0 - a = (2 * (h : ℤ) + 1) * n' * t)
    (ha : -(h : ℤ) ≤ a ∧ a ≤ h) : D = n' * t := by
  have e : (2 * (h : ℤ) + 1) * (D - n' * t) = a := by linear_combination ht
  have hs := mul_L_eq_zero (h := h) (s := D - n' * t) (by rw [e]; linarith) (by rw [e]; linarith)
  linarith

/-- The coordinate `μ'` for `μ' ≠ μ`: the offsets `a ≡ LD + h` and `b ≡ LD + h + 1` cannot both lie in `[-h, h]`. -/
lemma arith_ne {n' D t t' a b : ℤ} (hn : 3 ≤ n')
    (ht : (2 * (h : ℤ) + 1) * D + h - a = (2 * (h : ℤ) + 1) * n' * t)
    (ht' : (2 * (h : ℤ) + 1) * D + (h + 1) - b = (2 * (h : ℤ) + 1) * n' * t')
    (ha : -(h : ℤ) ≤ a ∧ a ≤ h) (hb : -(h : ℤ) ≤ b ∧ b ≤ h) : False := by
  have e : (2 * (h : ℤ) + 1) * (D - n' * t) = a - h := by linear_combination ht
  have hs := mul_L_eq_zero (h := h) (s := D - n' * t) (by rw [e]; linarith) (by rw [e]; linarith)
  have e' : (2 * (h : ℤ) + 1) * (D - n' * t' + 1) = b + h := by linear_combination ht'
  have hs' := mul_L_eq_zero (h := h) (s := D - n' * t' + 1) (by rw [e']; linarith) (by rw [e']; linarith)
  have hdvd : n' ∣ 1 := ⟨t' - t, by linarith⟩
  have := Int.le_of_dvd one_pos hdvd
  linarith

/-- The coordinate `μ = μ'`: the offsets `a ≡ LD + h` and `b ≡ LD + h + 1` in `[-h, 3h + 1]` force `D ≡ 0` modulo
`n'` (the alternative `a = 3h + 1` would put `b ≡ 3h + 2` outside, since `Ln' ≥ 3L`). -/
lemma arith_eq {n' D t t' a b : ℤ} (hn : 3 ≤ n')
    (ht : (2 * (h : ℤ) + 1) * D + h - a = (2 * (h : ℤ) + 1) * n' * t)
    (ht' : (2 * (h : ℤ) + 1) * D + (h + 1) - b = (2 * (h : ℤ) + 1) * n' * t')
    (ha : -(h : ℤ) ≤ a ∧ a ≤ 3 * h + 1) (hb : -(h : ℤ) ≤ b ∧ b ≤ 3 * h + 1) : D = n' * t := by
  have e : (2 * (h : ℤ) + 1) * (D - n' * t) = a - h := by linear_combination ht
  have hdiff : b - a - 1 = (2 * (h : ℤ) + 1) * n' * (t - t') := by linear_combination ht - ht'
  have hP : 3 * (2 * (h : ℤ) + 1) ≤ (2 * (h : ℤ) + 1) * n' := by nlinarith
  rcases (by omega : D - n' * t ≤ -1 ∨ D - n' * t = 0 ∨ D - n' * t = 1 ∨ 2 ≤ D - n' * t) with hs | hs | hs | hs
  · nlinarith
  · linarith
  · exfalso
    have ha3 : a = 3 * h + 1 := by rw [hs, mul_one] at e; linarith
    rcases (by omega : t - t' ≤ -1 ∨ t - t' = 0 ∨ 1 ≤ t - t') with hd | hd | hd
    · have := mul_le_mul_of_nonneg_left hd (by nlinarith : (0 : ℤ) ≤ (2 * (h : ℤ) + 1) * n')
      linarith
    · rw [hd, mul_zero] at hdiff; linarith
    · have := mul_le_mul_of_nonneg_left hd (by nlinarith : (0 : ℤ) ≤ (2 * (h : ℤ) + 1) * n')
      linarith
  · nlinarith

/-- **The central bond of `c'` is a bond of `B¹(c)` only for `c' = c`.** -/
theorem central_bond_unique (hh : 1 ≤ h) (hm : 1 ≤ m) (hj : j < k) {c c' : Fin 4 × CoarseL h m k j}
    (hb : BondBc (cm h m k j c) h c.1 (cb h m k j c').1 (cb h m k j c').2) : c' = c := by
  obtain ⟨μ, y⟩ := c
  obtain ⟨μ', y'⟩ := c'
  have hn3 : (3 : ℤ) ≤ (nn h m k (j + 1) : ℤ) := by exact_mod_cast nn_succ_ge (k := k) (j := j) hh hm
  set z' : FineL h m k j := (cb h m k j (μ', y')).2 with hz'
  obtain ⟨h1, h2⟩ := hb
  change InBc (up h m k j y) h μ z' at h1
  change InBc (up h m k j y) h μ (z' + unit (nn h m k j) μ') at h2
  -- the casts of the offsets of the two ends
  have e1 : ∀ σ, z' σ - up h m k j y σ = ((((2 * h + 1 : ℕ) : ℤ) * (((y' σ).val : ℤ) - (y σ).val) +
      Pi.single (M := fun _ => ℤ) μ' (h : ℤ) σ : ℤ) : ZMod _) := by
    intro σ
    simp only [hz', cb, cm, bZero, ofs, up, Pi.add_apply]
    push_cast; ring
  have e2 : ∀ σ, (z' + unit (nn h m k j) μ') σ - up h m k j y σ =
      ((((2 * h + 1 : ℕ) : ℤ) * (((y' σ).val : ℤ) - (y σ).val) + (Pi.single (M := fun _ => ℤ) μ' (h : ℤ) σ +
        Pi.single (M := fun _ => ℤ) μ' (1 : ℤ) σ) : ℤ) : ZMod _) := by
    intro σ
    simp only [hz', cb, cm, bZero, ofs, up, unit, Pi.add_apply]
    by_cases hσ : σ = μ'
    · subst hσ; simp only [Pi.single_eq_same]; push_cast; ring
    · simp only [Pi.single_eq_of_ne hσ]; push_cast; ring
  -- the direction
  have hμ : μ' = μ := by
    by_contra hne
    obtain ⟨t, ht⟩ := offset_congr hj μ' _ (e1 μ')
    obtain ⟨t', ht'⟩ := offset_congr hj μ' _ (e2 μ')
    simp only [Pi.single_eq_same] at ht ht'
    push_cast at ht ht'
    exact arith_ne hn3 ht ht' (inBc_rep_ne h1 hne) (inBc_rep_ne h2 hne)
  subst hμ
  -- the coordinates
  have hy : ∀ σ, y' σ = y σ := by
    intro σ
    by_cases hσ : σ = μ'
    · subst hσ
      obtain ⟨t, ht⟩ := offset_congr hj σ _ (e1 σ)
      obtain ⟨t', ht'⟩ := offset_congr hj σ _ (e2 σ)
      simp only [Pi.single_eq_same] at ht ht'
      push_cast at ht ht'
      exact val_sub_eq_zero (arith_eq hn3 ht ht' (inBc_rep_eq h1) (inBc_rep_eq h2))
    · obtain ⟨t, ht⟩ := offset_congr hj σ _ (e1 σ)
      simp only [Pi.single_eq_of_ne hσ] at ht
      push_cast at ht
      exact val_sub_eq_zero (arith_off ht (inBc_rep_ne h1 hσ))
  rw [funext hy]

/-- The central bonds of different bonds are different. -/
theorem cb_injective (hj : j < k) {c c' : Fin 4 × CoarseL h m k j} (he : cb h m k j c = cb h m k j c') : c = c' := by
  obtain ⟨μ, y⟩ := c
  obtain ⟨μ', y'⟩ := c'
  simp only [cb, cm, bZero, Prod.mk.injEq] at he
  obtain ⟨rfl, he2⟩ := he
  have : up h m k j y = up h m k j y' := by
    have := congrArg (fun x => x - fun σ => ((Pi.single (M := fun _ => ℤ) μ (h : ℤ) σ : ℤ) : ZMod (nn h m k j))) he2
    simpa [ofs] using this
  rw [up_injective h m k j hj this]

end RetainedUnit
end CoreLean

end
