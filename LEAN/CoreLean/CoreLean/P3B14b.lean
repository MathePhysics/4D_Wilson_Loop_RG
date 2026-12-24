module

public import CoreLean.P3B14a

@[expose] public section

/-! # `lem:layer-pair`, P3B14b: the layers of the localised sequence at the points of `Y^{∼-1}`

The first paragraph of the proof of `lem:layer-pair` ("The sequence"): a point of `Y^{∼-1}` lies in `Ω_i ∩ Ω_i(Y)`
exactly when it lies in `Ω_i`, `1 ≤ i ≤ n + 1`. A point at a distance greater than `D_i` from `Yᶜ` lies in `Ω_i(Y)`
(`minimalDomain_deep`), with `D_1 = M_ca_1 + M₁a₀` and `D_{i+1} = D_i + M_ca_{i+1} + 28M_ca_i`, and
`D_i + M_ca_i < Ma_n` for `i ≤ n + 1` and `M ≥ 2(27 + L)M_c` (`minDepth_bound`: `(L - 1)(D_i - M₁a₀) ≤
M_ca₀(L^{i+1} + 28L^i)` and `2L² + 28L - 1 < (L - 1)(54 + 2L)`). A point of `Y^{∼-1}` is at a distance of at least
`Ma_n` from `Yᶜ` (`tildeNeg_far`); so the cube of `π^{M_c}_i` of `Ω_i` containing it lies in `Ω_i(Y)`.
* `cell_dist_le`, `minimalFirst_deep`, `minimalNext_deep`, `minDepth`, `minimalDomain_deep`, `minDepth_bound`,
  `localised_layer_of_tildeNeg`. -/

open Set

noncomputable section

namespace CoreLean.RetainedSmallField

open Lattices SeqDom SequenceAverages RetainedVariational

variable (S : SeqDom)
local notation "Torus" => Tor (ellT S.L S.mT)

theorem cell_dist_le {s : ℝ} {c x z : Torus} (hx : x ∈ cell s c) (hz : z ∈ cell s c) : dist x z ≤ s := by
  have h1 : dist x c ≤ s / 2 := by rw [dist_eq_norm]; exact mem_cell.1 hx
  have h2 : dist c z ≤ s / 2 := by rw [dist_comm, dist_eq_norm]; exact mem_cell.1 hz
  linarith [dist_triangle x c z]

theorem le_setDist_of_forall {A B : Set Torus} {d : ℝ} (hA : A.Nonempty) (hB : B.Nonempty)
    (h : ∀ a ∈ A, ∀ b ∈ B, d ≤ dist a b) : d ≤ setDist A B := by
  obtain ⟨a, ha⟩ := hA
  obtain ⟨b, hb⟩ := hB
  refine le_csInf ⟨dist a b, a, ha, b, hb, rfl⟩ ?_
  rintro _ ⟨a', ha', b', hb', rfl⟩
  exact h a' ha' b' hb'

/-- Points deep in `X` lie in `Ω₁(X)`. -/
theorem minimalFirst_deep (m₁ mc : ℕ) (X : Set Torus) {x : Torus}
    (hx : ∀ w ∉ X, gridSide S (S.L ^ mc) 1 + (S.L : ℝ) ^ m₁ * a0 S < dist x w) :
    x ∈ minimalFirst S m₁ mc X := by
  have hs := gridSide_pos S mc 1
  have hm : 0 < (S.L : ℝ) ^ m₁ * a0 S := mul_pos (pow_pos (by exact_mod_cast S.Lpos) _) (a0_pos S)
  obtain ⟨c, hcL, hxc⟩ := cells_cover (p := ellT S.L S.mT) hs x
  refine mem_iUnion₂.2 ⟨c, ⟨hcL, fun z hz => ?_, fun hne => ?_⟩, hxc⟩
  · by_contra hzX
    have h1 := hx z hzX
    have h2 := cell_dist_le S hxc hz
    linarith
  · refine le_setDist_of_forall S hne ⟨c, mem_cell.2 (by simp; positivity)⟩ fun w hw z hz => ?_
    have h1 := hx w hw
    have h2 := cell_dist_le S hxc hz
    have h3 := dist_triangle x z w
    rw [dist_comm z w] at h3
    linarith

/-- Points deep in `Ω` lie in the next domain. -/
theorem minimalNext_deep (mc n : ℕ) (Ω : Set Torus) {x : Torus}
    (hx : ∀ w ∉ Ω, gridSide S (S.L ^ mc) (n + 1) + 28 * gridSide S (S.L ^ mc) n < dist x w) :
    x ∈ minimalNext S mc n Ω := by
  have hs := gridSide_pos S mc (n + 1)
  have hsn := gridSide_pos S mc n
  obtain ⟨c, hcL, hxc⟩ := cells_cover (p := ellT S.L S.mT) hs x
  refine mem_iUnion₂.2 ⟨c, ⟨hcL, fun z hz => ?_, fun hne => ?_⟩, hxc⟩
  · by_contra hzX
    have h1 := hx z hzX
    have h2 := cell_dist_le S hxc hz
    linarith
  · have hle : 28 * gridSide S (S.L ^ mc) n ≤ setDist Ωᶜ (cell (gridSide S (S.L ^ mc) (n + 1)) c) := by
      refine le_setDist_of_forall S hne ⟨c, mem_cell.2 (by simp; positivity)⟩ fun w hw z hz => ?_
      have h1 := hx w hw
      have h2 := cell_dist_le S hxc hz
      have h3 := dist_triangle x z w
      rw [dist_comm z w] at h3
      linarith
    linarith

/-- The depths `D_i`. -/
def minDepth (m₁ mc : ℕ) : ℕ → ℝ
  | 0 => 0
  | 1 => gridSide S (S.L ^ mc) 1 + (S.L : ℝ) ^ m₁ * a0 S
  | i + 2 => minDepth m₁ mc (i + 1) + gridSide S (S.L ^ mc) (i + 2) + 28 * gridSide S (S.L ^ mc) (i + 1)

/-- **Points deeper than `D_i` in `X` lie in `Ω_i(X)`.** -/
theorem minimalDomain_deep (m₁ mc : ℕ) (X : Set Torus) :
    ∀ i, 1 ≤ i → ∀ x : Torus, (∀ w ∉ X, minDepth S m₁ mc i < dist x w) → x ∈ minimalDomain S m₁ mc X i := by
  intro i hi
  induction i with
  | zero => omega
  | succ i ih =>
    intro x hx
    rcases Nat.eq_zero_or_pos i with h0 | hpos
    · subst h0
      exact minimalFirst_deep S m₁ mc X hx
    · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      change x ∈ minimalNext S mc (i' + 1) (minimalDomain S m₁ mc X (i' + 1))
      refine minimalNext_deep S mc (i' + 1) _ fun w hw => ?_
      have hw' : ¬ ∀ w' ∉ X, minDepth S m₁ mc (i' + 1) < dist w w' := fun h => hw (ih (by omega) w h)
      push_neg at hw'
      obtain ⟨w', hw'X, hd⟩ := hw'
      have h1 := hx w' hw'X
      have h3 := dist_triangle x w w'
      change minDepth S m₁ mc (i' + 1) + gridSide S (S.L ^ mc) (i' + 2) + 28 * gridSide S (S.L ^ mc) (i' + 1) <
        dist x w' at h1
      linarith

/-- The invariant of the depths. -/
theorem minDepth_inv (m₁ mc : ℕ) :
    ∀ i, 1 ≤ i → ((S.L : ℝ) - 1) * (minDepth S m₁ mc i - (S.L : ℝ) ^ m₁ * a0 S) ≤
      (S.L : ℝ) ^ mc * a0 S * ((S.L : ℝ) ^ (i + 1) + 28 * (S.L : ℝ) ^ i) := by
  have hsp (j : ℕ) : gridSide S (S.L ^ mc) j = (S.L : ℝ) ^ mc * a0 S * (S.L : ℝ) ^ j := by
    unfold gridSide sp a0; push_cast; ring
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hX : 0 ≤ (S.L : ℝ) ^ mc * a0 S := mul_nonneg (by positivity) (a0_pos S).le
  intro i hi
  induction i with
  | zero => omega
  | succ i ih =>
    rcases Nat.eq_zero_or_pos i with h0 | hpos
    · subst h0
      change ((S.L : ℝ) - 1) * (gridSide S (S.L ^ mc) 1 + (S.L : ℝ) ^ m₁ * a0 S - (S.L : ℝ) ^ m₁ * a0 S) ≤ _
      rw [hsp, add_sub_cancel_right]
      have hp : 0 ≤ (S.L : ℝ) ^ mc * a0 S * (S.L : ℝ) ^ 1 := by positivity
      have e1 : ((S.L : ℝ) - 1) * ((S.L : ℝ) ^ mc * a0 S * (S.L : ℝ) ^ 1) =
          (S.L : ℝ) ^ mc * a0 S * ((S.L : ℝ) ^ (0 + 1 + 1) + 28 * (S.L : ℝ) ^ (0 + 1)) -
            29 * ((S.L : ℝ) ^ mc * a0 S * (S.L : ℝ) ^ 1) := by ring
      rw [e1]
      linarith
    · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      have IH := ih (by omega)
      change ((S.L : ℝ) - 1) * (minDepth S m₁ mc (i' + 1) + gridSide S (S.L ^ mc) (i' + 2) +
        28 * gridSide S (S.L ^ mc) (i' + 1) - (S.L : ℝ) ^ m₁ * a0 S) ≤ _
      rw [hsp, hsp]
      have e : ((S.L : ℝ) - 1) * (minDepth S m₁ mc (i' + 1) + (S.L : ℝ) ^ mc * a0 S * (S.L : ℝ) ^ (i' + 2) +
          28 * ((S.L : ℝ) ^ mc * a0 S * (S.L : ℝ) ^ (i' + 1)) - (S.L : ℝ) ^ m₁ * a0 S) =
          ((S.L : ℝ) - 1) * (minDepth S m₁ mc (i' + 1) - (S.L : ℝ) ^ m₁ * a0 S) +
            ((S.L : ℝ) - 1) * ((S.L : ℝ) ^ mc * a0 S * ((S.L : ℝ) ^ (i' + 2) + 28 * (S.L : ℝ) ^ (i' + 1))) := by
        ring
      rw [e]
      have e2 : (S.L : ℝ) ^ mc * a0 S * ((S.L : ℝ) ^ (i' + 1 + 1 + 1) + 28 * (S.L : ℝ) ^ (i' + 1 + 1)) =
          (S.L : ℝ) ^ mc * a0 S * ((S.L : ℝ) ^ (i' + 1 + 1) + 28 * (S.L : ℝ) ^ (i' + 1)) +
            ((S.L : ℝ) - 1) * ((S.L : ℝ) ^ mc * a0 S * ((S.L : ℝ) ^ (i' + 2) + 28 * (S.L : ℝ) ^ (i' + 1))) := by
        ring
      rw [e2]
      linarith

/-- **`D_i + M_ca_i < Ma_n`** for `1 ≤ i ≤ n + 1`, `m₁ ≤ m_c`, and `2(27 + L)M_c ≤ M`. -/
theorem minDepth_bound {m₁ mc mM n : ℕ} (hm : m₁ ≤ mc) (hM : 2 * (27 + S.L) * S.L ^ mc ≤ S.L ^ mM)
    {i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n + 1) :
    minDepth S m₁ mc i + gridSide S (S.L ^ mc) i < gridSide S (S.L ^ mM) n := by
  have hL3 : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
  have hL1 : (1 : ℝ) ≤ S.L := by linarith
  have ha := a0_pos S
  let X : ℝ := (S.L : ℝ) ^ mc * a0 S * (S.L : ℝ) ^ n
  have hX : 0 < X := by positivity
  have hsp (j : ℕ) : gridSide S (S.L ^ mc) j = (S.L : ℝ) ^ mc * a0 S * (S.L : ℝ) ^ j := by
    unfold gridSide sp a0; push_cast; ring
  have hspM : gridSide S (S.L ^ mM) n = (S.L : ℝ) ^ mM * a0 S * (S.L : ℝ) ^ n := by
    unfold gridSide sp a0; push_cast; ring
  have hMr : 2 * (27 + (S.L : ℝ)) * (S.L : ℝ) ^ mc ≤ (S.L : ℝ) ^ mM := by exact_mod_cast hM
  have hinv := minDepth_inv S m₁ mc i hi1
  have hm₁ : (S.L : ℝ) ^ m₁ * a0 S ≤ X := by
    have h1 : (S.L : ℝ) ^ m₁ ≤ (S.L : ℝ) ^ mc := pow_le_pow_right₀ hL1 hm
    have h2 : (1 : ℝ) ≤ (S.L : ℝ) ^ n := one_le_pow₀ hL1
    have h3 : (S.L : ℝ) ^ mc * a0 S ≤ X := le_mul_of_one_le_right (by positivity) h2
    exact (mul_le_mul_of_nonneg_right h1 ha.le).trans h3
  have hpi : (S.L : ℝ) ^ i ≤ (S.L : ℝ) ^ n * S.L := by
    rw [← pow_succ]; exact pow_le_pow_right₀ hL1 hin
  have hpi1 : (S.L : ℝ) ^ (i + 1) ≤ (S.L : ℝ) ^ n * S.L * S.L := by
    rw [pow_succ]; exact mul_le_mul_of_nonneg_right hpi (by linarith)
  have hA : (S.L : ℝ) ^ mc * a0 S * ((S.L : ℝ) ^ (i + 1) + 28 * (S.L : ℝ) ^ i) ≤
      X * ((S.L : ℝ) ^ 2 + 28 * S.L) := by
    have hc : 0 ≤ (S.L : ℝ) ^ mc * a0 S := by positivity
    calc (S.L : ℝ) ^ mc * a0 S * ((S.L : ℝ) ^ (i + 1) + 28 * (S.L : ℝ) ^ i)
        ≤ (S.L : ℝ) ^ mc * a0 S * ((S.L : ℝ) ^ n * S.L * S.L + 28 * ((S.L : ℝ) ^ n * S.L)) :=
          mul_le_mul_of_nonneg_left (add_le_add hpi1 (by linarith)) hc
      _ = X * ((S.L : ℝ) ^ 2 + 28 * S.L) := by ring
  have hB : ((S.L : ℝ) - 1) * gridSide S (S.L ^ mc) i ≤ ((S.L : ℝ) - 1) * (X * S.L) := by
    rw [hsp]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    calc (S.L : ℝ) ^ mc * a0 S * (S.L : ℝ) ^ i ≤ (S.L : ℝ) ^ mc * a0 S * ((S.L : ℝ) ^ n * S.L) :=
          mul_le_mul_of_nonneg_left hpi (by positivity)
      _ = X * S.L := by ring
  have hC : X * (2 * (27 + (S.L : ℝ))) ≤ gridSide S (S.L ^ mM) n := by
    rw [hspM]
    calc X * (2 * (27 + (S.L : ℝ))) = 2 * (27 + (S.L : ℝ)) * (S.L : ℝ) ^ mc * (a0 S * (S.L : ℝ) ^ n) := by ring
      _ ≤ (S.L : ℝ) ^ mM * (a0 S * (S.L : ℝ) ^ n) := mul_le_mul_of_nonneg_right hMr (by positivity)
      _ = (S.L : ℝ) ^ mM * a0 S * (S.L : ℝ) ^ n := by ring
  -- `(L - 1)(D_i + s_i) ≤ X(2L² + 28L - 1) < (L - 1)·2(27 + L)X`
  have hkey : ((S.L : ℝ) - 1) * (minDepth S m₁ mc i + gridSide S (S.L ^ mc) i) <
      ((S.L : ℝ) - 1) * (X * (2 * (27 + (S.L : ℝ)))) := by
    have e : ((S.L : ℝ) - 1) * (minDepth S m₁ mc i + gridSide S (S.L ^ mc) i) =
        ((S.L : ℝ) - 1) * (minDepth S m₁ mc i - (S.L : ℝ) ^ m₁ * a0 S) +
          ((S.L : ℝ) - 1) * ((S.L : ℝ) ^ m₁ * a0 S) + ((S.L : ℝ) - 1) * gridSide S (S.L ^ mc) i := by ring
    rw [e]
    have h1 : ((S.L : ℝ) - 1) * ((S.L : ℝ) ^ m₁ * a0 S) ≤ ((S.L : ℝ) - 1) * X :=
      mul_le_mul_of_nonneg_left hm₁ (by linarith)
    have h2 : X * ((S.L : ℝ) ^ 2 + 28 * S.L) + ((S.L : ℝ) - 1) * X + ((S.L : ℝ) - 1) * (X * S.L) <
        ((S.L : ℝ) - 1) * (X * (2 * (27 + (S.L : ℝ)))) := by
      have e2 : ((S.L : ℝ) - 1) * (X * (2 * (27 + (S.L : ℝ)))) -
          (X * ((S.L : ℝ) ^ 2 + 28 * S.L) + ((S.L : ℝ) - 1) * X + ((S.L : ℝ) - 1) * (X * S.L)) =
          X * (24 * S.L - 53) := by ring
      have : 0 < X * (24 * (S.L : ℝ) - 53) := mul_pos hX (by linarith)
      linarith
    linarith [hinv.trans hA]
  have hpos : 0 < (S.L : ℝ) - 1 := by linarith
  have h := lt_of_mul_lt_mul_left hkey hpos.le
  linarith

/-- **The layers of `𝖲_Y` at the points of `Y^{∼-1}`** (see the module documentation). -/
theorem localised_layer_of_tildeNeg {n m₁ mc : ℕ} (hnk : n < S.k) (hm : m₁ ≤ mc) (hmcM : mc ≤ S.mM)
    (hM : 2 * (27 + S.L) * S.L ^ mc ≤ S.L ^ S.mM) {Y : Set Torus} {x : Torus}
    (hx : x ∈ tildeNeg S (gridSide S (S.L ^ S.mM) n) 1 Y) {i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n + 1)
    (hxΩ : x ∈ S.Ω i) : x ∈ localisedDomain S m₁ mc (n + 1) Y i := by
  have hik : i ≤ S.k := by omega
  have hs := gridSide_pos S mc i
  have hsM := gridSide_pos S S.mM n
  have hfar : ∀ w ∉ Y, gridSide S (S.L ^ S.mM) n ≤ dist x w := fun w hw =>
    tildeNeg_far S hsM (by have := S.Lpos; positivity : 0 < 2 * S.L ^ (S.mT + S.k - (S.mM + n)))
      (ellT_eq_gridSide S (by have := S.mM_le; omega)) hx hw
  obtain ⟨C, hC, hΩ⟩ := seq_isCubeUnion S hmcM hi1 hik
  rw [hΩ] at hxΩ
  obtain ⟨c, hcC, hxc⟩ := mem_iUnion₂.1 hxΩ
  have hcΩ : cell (gridSide S (S.L ^ mc) i) c ⊆ S.Ω i := by
    rw [hΩ]; exact subset_biUnion_of_mem (u := fun c => cell (gridSide S (S.L ^ mc) i) c) hcC
  have hbound := minDepth_bound S hm hM hi1 hin
  have hcY : cell (gridSide S (S.L ^ mc) i) c ⊆ minimalDomain S m₁ mc Y i := by
    intro z hz
    refine minimalDomain_deep S m₁ mc Y i hi1 z fun w hw => ?_
    have h1 := hfar w hw
    have h2 := cell_dist_le S hxc hz
    have h3 := dist_triangle x z w
    linarith
  unfold localisedDomain
  rw [if_neg (by omega), if_pos hin]
  exact mem_iUnion₂.2 ⟨c, ⟨⟨hC hcC, hcΩ⟩, ⟨hC hcC, hcY⟩⟩, hxc⟩

end CoreLean.RetainedSmallField

end
