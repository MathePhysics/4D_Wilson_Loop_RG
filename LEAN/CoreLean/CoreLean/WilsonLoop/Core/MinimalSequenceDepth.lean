module

public import CoreLean.WilsonLoop.Core.MinimalSequence

@[expose] public section

/-!
# The depth of the domains of a minimal sequence — the remark after `def:minimal-sequence`

The domains `Ω_m(X)` of the minimal sequences of the Core
(`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:minimal-sequence`) are cut out of `X` layer by
layer: `Ω₁(X)` keeps the cubes of `π^{M_c}_1` at the distance `M₁ a₀` from `Xᶜ`, and `Ω_{m+1}(X)`
the cubes of `π^{M_c}_{m+1}` at a distance greater than `27 M_c a_m` from `Ω_m(X)ᶜ`.  So `Ω_m(X)`
contains every point of `X` deep enough in `X`.  This file proves this *depth estimate*, with the
explicit depth of the proof of `prop:near-derivatives`,
`t₁ = M₁ a₀ + M_c a₁`, `t_{m+1} = t_m + 27 M_c a_m + M_c a_{m+1}`,
and its closed form, which gives the bound `2 (27 + L) M_c a_{m-1}` of the remark after
`def:minimal-sequence`.

## Main definitions

* `CoreLean.WilsonLoop.minimalDepth`: the depth `t_m` (in units of `a₀`) at which the points of
  `X` lie in `Ω_m(X)`.

## Main statements

* `CoreLean.WilsonLoop.subset_minimalDomain_of_distGE`: **the depth estimate**, a set at the
  distance `t_m` from `Xᶜ` lies in `Ω_m(X)` (the proof of `prop:near-derivatives`).
* `CoreLean.WilsonLoop.sub_one_mul_minimalDepth_le`, `minimalDepth_le_two_mul`: for `M₁ ≤ M_c`,
  `(L - 1) t_m ≤ M_c (L + 27) a_m`, and `t_m ≤ 2 (27 + L) M_c a_{m-1}`; so
  `subset_minimalSeq_Ω_of_distGE_two_mul` (and `subset_minimalDomain_of_distGE_two_mul`): `Ω_m(X)`
  contains every point of `X` at a distance of at least `2 (27 + L) M_c a_{m-1}` from `Xᶜ` (the
  remark after `def:minimal-sequence`).
* `CoreLean.WilsonLoop.minimalDepth_add_pow_le`: `t_m + a_m ≤ 2 L² M_c a_m`, the margin which a
  step of the Core leaves between the boundary of its new domain and `Λ_{n+1}`
  (`Label.distGE_step_Ω_sdiff_boundarySeq`).

## Implementation notes

* Distances are those of the closed unions of cells (`CoreLean.WilsonLoop.DistGE`), in units of
  `a₀ = 1`, so that `a_m = L^m` and `M_c a_m = L^{eMc + m}`.  "The point `x` is at the distance
  `D` from `Xᶜ`" is `DistGE D Xᶜ {x}`.
* The estimate holds for every set `X`, not only for the unions of cubes of `π^{M_c}_j` of
  `def:minimal-sequence`, and with the domains `minimalDomain` before the truncation at the order.
  It needs the grid `π^{M_c}_m` to fit into the torus (`eMc + m ≤ m_𝕋 + k`); otherwise
  `Ω_m(X) = ∅`.
* The induction rests on two general lemmas: the points deep in `X` lie in deep cubes
  (`CoreLean.WilsonLoop.CubeGrid.subset_deep_of_distGE`), and a set deep in `X` is deep in every
  set which contains the deep points of `X`
  (`CoreLean.WilsonLoop.DistGE.compl_of_forall_distGE_mem`).

## References

* Core, `def:minimal-sequence` and the remark after it; the proof of `prop:near-derivatives`.
-/

open Finset

namespace CoreLean

namespace WilsonLoop

open Blocks

section MinimalSequence

variable {S : Scales} {eMc M₁ : ℕ} {X : Finset (Site S.size)}

/-! ### The depth estimate -/

variable (S eMc M₁) in
/-- **The depth of the domains of the minimal sequences** (Core, the proof of
`prop:near-derivatives`): `t₀ = 0`, `t₁ = M₁ a₀ + M_c a₁` and
`t_{m+1} = t_m + 27 M_c a_m + M_c a_{m+1}`, in units of `a₀`, with `M_c = L^{eMc}` and
`a_m = L^m`.  A point of `X` at the distance `t_m` from `Xᶜ` lies in `Ω_m(X)`
(`subset_minimalDomain_of_distGE`). -/
def minimalDepth : ℕ → ℕ
  | 0 => 0
  | 1 => M₁ + S.L ^ (eMc + 1)
  | m + 2 => minimalDepth (m + 1) + 27 * S.L ^ eMc * S.L ^ (m + 1) + S.L ^ (eMc + (m + 2))

@[simp]
theorem minimalDepth_zero : minimalDepth S eMc M₁ 0 = 0 :=
  rfl

theorem minimalDepth_one : minimalDepth S eMc M₁ 1 = M₁ + S.L ^ (eMc + 1) :=
  rfl

theorem minimalDepth_add_two (m : ℕ) :
    minimalDepth S eMc M₁ (m + 2) =
      minimalDepth S eMc M₁ (m + 1) + 27 * S.L ^ eMc * S.L ^ (m + 1) + S.L ^ (eMc + (m + 2)) :=
  rfl

/-- **The depth estimate for the minimal sequences** (Core, the proof of `prop:near-derivatives`,
"every point at an `ℓ^∞`-distance of at least `t_l` from the complement of `Z` lies in
`Ω_l(Z)`"): if the grid `π^{M_c}_m` fits into the torus, every set at the distance `t_m` from
`Xᶜ` lies in `Ω_m(X)`.  By induction on `m`: the cube of `π^{M_c}_{m+1}` of a point at the
distance `t_{m+1}` from `Xᶜ` has its points at the distance `t_m + 27 M_c a_m` from `Xᶜ`, so in
`Ω_m(X)` and at a distance greater than `27 M_c a_m` from its complement, which lies within the
distance `t_m` of `Xᶜ`.  The statement holds for every set `X`. -/
theorem subset_minimalDomain_of_distGE {m : ℕ} (hm : eMc + m ≤ S.mT + S.k)
    {A : Finset (Site S.size)} (h : DistGE (minimalDepth S eMc M₁ m) Xᶜ A) :
    A ⊆ minimalDomain S eMc M₁ X m := by
  induction m generalizing A with
  | zero => exact subset_univ _
  | succ m ih =>
    obtain _ | m := m
    · rw [minimalDomain_one hm]
      have := pow_pos S.L_pos (eMc + 1)
      exact CubeGrid.subset_deep_of_distGE (D := M₁ + S.L ^ (eMc + 1))
        (by rw [Scales.grid_side]; omega) (by omega) h
    · rw [minimalDomain_add_two hm]
      have h' : DistGE (27 * S.L ^ eMc * S.L ^ (m + 1) + S.L ^ (eMc + (m + 2)))
          (minimalDomain S eMc M₁ X (m + 1))ᶜ A := by
        refine DistGE.compl_of_forall_distGE_mem (D := minimalDepth S eMc M₁ (m + 1))
          (fun w hw ↦ ih (by omega) hw (mem_singleton_self w)) ?_
        simpa only [minimalDepth_add_two, add_assoc] using h
      have := pow_pos S.L_pos (eMc + (m + 2))
      exact CubeGrid.subset_deep_of_distGE (by rw [Scales.grid_side]; omega) (by omega) h'

/-- A point at the distance `t_m` from `Xᶜ` lies in `Ω_m(X)`
(`subset_minimalDomain_of_distGE`). -/
theorem mem_minimalDomain_of_distGE {m : ℕ} (hm : eMc + m ≤ S.mT + S.k) {x : Site S.size}
    (h : DistGE (minimalDepth S eMc M₁ m) Xᶜ {x}) : x ∈ minimalDomain S eMc M₁ X m :=
  subset_minimalDomain_of_distGE hm h (mem_singleton_self x)

/-- Up to the order `n`, the domains of the minimal sequence of the order `n` contain the sets at
the distance `t_m` from `Xᶜ` (`subset_minimalDomain_of_distGE`). -/
theorem subset_minimalSeq_Ω_of_distGE {heMc : eMc ≤ S.mT} {n : ℕ} {hn : n ≤ S.k} {m : ℕ}
    (hmn : m ≤ n) {A : Finset (Site S.size)} (h : DistGE (minimalDepth S eMc M₁ m) Xᶜ A) :
    A ⊆ (minimalSeq S eMc M₁ X heMc n hn).Ω m := by
  rw [minimalSeq_Ω_of_le hmn]
  exact subset_minimalDomain_of_distGE (by omega) h

/-! ### The size of the depth -/

/-- **The closed form of the depth**: for `m ≥ 1`,
`(L - 1) t_m + 28 M_c a₁ = (L - 1) M₁ + M_c a_{m+1} + 27 M_c a_m`, the geometric sums of
`t_m = M₁ + M_c (a₁ + ⋯ + a_m) + 27 M_c (a₁ + ⋯ + a_{m-1})` summed. -/
theorem sub_one_mul_minimalDepth_add {m : ℕ} (hm : 1 ≤ m) :
    (S.L - 1) * minimalDepth S eMc M₁ m + 28 * S.L ^ (eMc + 1) =
      (S.L - 1) * M₁ + S.L ^ (eMc + m + 1) + 27 * S.L ^ (eMc + m) := by
  obtain ⟨l, hl⟩ : ∃ l, S.L = l + 1 := ⟨S.L - 1, by have := S.L_pos; omega⟩
  rw [hl, Nat.add_sub_cancel]
  induction m, hm using Nat.le_induction with
  | base => rw [minimalDepth_one, hl]; ring
  | succ m hm ih =>
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [minimalDepth_add_two, hl]
    set p := (l + 1) ^ (eMc + (m + 1)) with hp
    have e1 : (l + 1) ^ (eMc + (m + 1) + 1) = (l + 1) * p := by rw [hp]; ring
    have e2 : (l + 1) ^ (eMc + (m + 2)) = (l + 1) * p := by rw [hp]; ring
    have e3 : (l + 1) ^ (eMc + (m + 2) + 1) = (l + 1) * ((l + 1) * p) := by rw [hp]; ring
    have e4 : 27 * (l + 1) ^ eMc * (l + 1) ^ (m + 1) = 27 * p := by rw [hp]; ring
    rw [e1] at ih
    rw [show eMc + (m + 1 + 1) = eMc + (m + 2) by ring, e3, e2, e4]
    linarith [ih]

/-- **The depth is of the size of a block of the order `m`**: for `M₁ ≤ M_c`,
`(L - 1) t_m ≤ M_c a_{m+1} + 27 M_c a_m`. -/
theorem sub_one_mul_minimalDepth_le (hM₁ : M₁ ≤ S.L ^ eMc) (m : ℕ) :
    (S.L - 1) * minimalDepth S eMc M₁ m ≤ S.L ^ (eMc + m + 1) + 27 * S.L ^ (eMc + m) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have h := sub_one_mul_minimalDepth_add (S := S) (eMc := eMc) (M₁ := M₁) hm
  have h1 : (S.L - 1) * M₁ ≤ 28 * S.L ^ (eMc + 1) := by
    rw [pow_succ]
    calc (S.L - 1) * M₁ ≤ S.L * S.L ^ eMc := Nat.mul_le_mul (Nat.sub_le _ _) hM₁
      _ ≤ 28 * (S.L ^ eMc * S.L) := by rw [mul_comm S.L]; omega
  omega

/-- **The depth of the remark after `def:minimal-sequence`**: for `M₁ ≤ M_c`,
`t_m ≤ 2 (27 + L) M_c a_{m-1}` (for `m = 0`, `t₀ = 0`).  The condition `M₁ ≤ M_c` follows from
the first condition `M_c ≥ L R₂ M₁` of `eq:layer-condition`; it is stronger than needed, since
`M₁ ≤ (L + 54) M_c` suffices for this bound. -/
theorem minimalDepth_le_two_mul (hM₁ : M₁ ≤ S.L ^ eMc) (m : ℕ) :
    minimalDepth S eMc M₁ m ≤ 2 * (27 + S.L) * S.L ^ eMc * S.L ^ (m - 1) := by
  obtain _ | m := m
  · simp
  have h := sub_one_mul_minimalDepth_le (S := S) (eMc := eMc) (M₁ := M₁) hM₁ (m + 1)
  have h3 := S.three_le_L
  set u := S.L ^ eMc * S.L ^ m with hu
  have e1 : S.L ^ (eMc + (m + 1) + 1) = S.L * S.L * u := by rw [hu]; ring
  have e2 : S.L ^ (eMc + (m + 1)) = S.L * u := by rw [hu]; ring
  rw [e1, e2] at h
  rw [Nat.add_sub_cancel, mul_assoc _ (S.L ^ eMc), ← hu]
  have hlt : 0 < S.L - 1 := by omega
  refine Nat.le_of_mul_le_mul_left (h.trans ?_) hlt
  obtain ⟨l, hl⟩ : ∃ l, S.L = l + 3 := ⟨S.L - 3, by omega⟩
  rw [hl, show l + 3 - 1 = l + 2 by omega]
  nlinarith [Nat.zero_le u, Nat.zero_le (l * u)]

/-- **The remark after `def:minimal-sequence`**, for the domains before the truncation: for
`M₁ ≤ M_c` and the grid `π^{M_c}_m` in the torus, `Ω_m(X)` contains every point of `X` at a
distance of at least `2 (27 + L) M_c a_{m-1}` from the complement of `X`.  Stated for every set
`X`. -/
theorem subset_minimalDomain_of_distGE_two_mul (hM₁ : M₁ ≤ S.L ^ eMc) {m : ℕ}
    (hfit : eMc + m ≤ S.mT + S.k) {A : Finset (Site S.size)}
    (h : DistGE (2 * (27 + S.L) * S.L ^ eMc * S.L ^ (m - 1)) Xᶜ A) :
    A ⊆ minimalDomain S eMc M₁ X m :=
  subset_minimalDomain_of_distGE hfit (h.mono (minimalDepth_le_two_mul hM₁ m) Subset.rfl
    Subset.rfl)

/-- **The remark after `def:minimal-sequence`**: for `M₁ ≤ M_c`, the domain `Ω_m(X)` of the
minimal sequence of the order `n ≥ m` contains every point of `X` at a distance of at least
`2 (27 + L) M_c a_{m-1}` from the complement of `X`.  Stated for every set `X`. -/
theorem subset_minimalSeq_Ω_of_distGE_two_mul (hM₁ : M₁ ≤ S.L ^ eMc) {heMc : eMc ≤ S.mT}
    {n : ℕ} {hn : n ≤ S.k} {m : ℕ} (hmn : m ≤ n) {A : Finset (Site S.size)}
    (h : DistGE (2 * (27 + S.L) * S.L ^ eMc * S.L ^ (m - 1)) Xᶜ A) :
    A ⊆ (minimalSeq S eMc M₁ X heMc n hn).Ω m :=
  subset_minimalSeq_Ω_of_distGE hmn (h.mono (minimalDepth_le_two_mul hM₁ m) Subset.rfl
    Subset.rfl)

/-- **The margin of a step**: for `M₁ ≤ M_c`, `t_m + a_m ≤ 2 L² M_c a_m`.  In a step of the Core
the boundary of the new domain `Ω_{n+1}` lies at the distance `2 M R_{n+1} a_{n+1}` from
`Λ_{n+1}`, and `M ≥ L² M_c` (`eq:block-size`): this is what makes the domain `Ω_{n+1}(𝖸)` of the
localised sequence reach the boundary of `Ω_{n+1}` with the margin `a_{n+1}`
(`Label.distGE_step_Ω_sdiff_boundarySeq`).  The condition `M₁ ≤ M_c` follows from the first
condition `M_c ≥ L R₂ M₁` of `eq:layer-condition`, and is stronger than needed. -/
theorem minimalDepth_add_pow_le (hM₁ : M₁ ≤ S.L ^ eMc) (m : ℕ) :
    minimalDepth S eMc M₁ m + S.L ^ m ≤ 2 * S.L ^ (eMc + 2) * S.L ^ m := by
  have h := sub_one_mul_minimalDepth_le (S := S) (eMc := eMc) (M₁ := M₁) hM₁ m
  have h3 := S.three_le_L
  set u := S.L ^ eMc * S.L ^ m with hu
  have hpu : S.L ^ m ≤ u := Nat.le_mul_of_pos_left _ (pow_pos S.L_pos _)
  have e1 : S.L ^ (eMc + m + 1) = S.L * u := by rw [hu]; ring
  have e2 : S.L ^ (eMc + m) = u := by rw [hu]; ring
  have e3 : 2 * S.L ^ (eMc + 2) * S.L ^ m = 2 * S.L * S.L * u := by rw [hu]; ring
  rw [e1, e2] at h
  rw [e3]
  have hlt : 0 < S.L - 1 := by omega
  refine Nat.le_of_mul_le_mul_left ?_ hlt
  obtain ⟨l, hl⟩ : ∃ l, S.L = l + 3 := ⟨S.L - 3, by omega⟩
  rw [hl, show l + 3 - 1 = l + 2 by omega] at h ⊢
  rw [hl] at hpu
  nlinarith [Nat.zero_le u, Nat.zero_le (l * u), Nat.zero_le (l * l * u)]

/-- **The depth and one block are at most the side of a cube of `𝗋_m`**: with `M_c L² ≤ M = L^{eM}` and `27 < 8 L R`,
`t_m + a_m ≤ M R a_m`. -/
theorem minimalDepth_add_pow_le_mul {eM Rn : ℕ} (hM₁ : M₁ ≤ S.L ^ eMc) (heM : eMc + 2 ≤ eM) (m : ℕ) (hLR : 27 < 8 * S.L * Rn) :
    minimalDepth S eMc M₁ m + S.L ^ m ≤ S.L ^ eM * Rn * S.L ^ m := by
  have h := sub_one_mul_minimalDepth_le (S := S) (eMc := eMc) (M₁ := M₁) hM₁ m
  have h3 := S.three_le_L
  obtain ⟨u, hu⟩ : ∃ u, u = S.L ^ eMc * S.L ^ m := ⟨_, rfl⟩
  have hpu : S.L ^ m ≤ u := hu ▸ Nat.le_mul_of_pos_left _ (pow_pos S.L_pos _)
  have e1 : S.L ^ (eMc + m + 1) = S.L * u := by rw [hu]; ring
  have e2 : S.L ^ (eMc + m) = u := by rw [hu]; ring
  have e3 : S.L * S.L * Rn * u ≤ S.L ^ eM * Rn * S.L ^ m := by
    have h4 : S.L ^ (eMc + 2) ≤ S.L ^ eM := Nat.pow_le_pow_right S.L_pos heM
    calc S.L * S.L * Rn * u = S.L ^ (eMc + 2) * Rn * S.L ^ m := by rw [hu]; ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h4)
  refine le_trans ?_ e3
  rw [e1, e2] at h
  refine Nat.le_of_mul_le_mul_left (c := S.L - 1) ?_ (by omega)
  -- `(L - 1)(t + a_m) ≤ (2 L + 26) u ≤ (L - 1) L² R u`
  have h5 : (S.L - 1) * S.L ^ m ≤ (S.L - 1) * u := Nat.mul_le_mul_left _ hpu
  have h6 : S.L + 27 + (S.L - 1) ≤ (S.L - 1) * (S.L * S.L * Rn) := by
    have h7 : 4 ≤ S.L * Rn := by
      have e : 8 * S.L * Rn = 8 * (S.L * Rn) := Nat.mul_assoc _ _ _
      omega
    have h8 : S.L * 4 ≤ S.L * S.L * Rn := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ h7
    rcases Nat.lt_or_ge S.L 4 with hL | hL
    · obtain hL' : S.L = 3 := by omega
      rw [hL'] at hLR ⊢
      omega
    · calc S.L + 27 + (S.L - 1) ≤ 3 * (S.L * 4) := by omega
        _ ≤ (S.L - 1) * (S.L * S.L * Rn) := Nat.mul_le_mul (by omega) h8
  calc (S.L - 1) * (minimalDepth S eMc M₁ m + S.L ^ m) = (S.L - 1) * minimalDepth S eMc M₁ m + (S.L - 1) * S.L ^ m := Nat.mul_add _ _ _
    _ ≤ (S.L * u + 27 * u) + (S.L - 1) * u := Nat.add_le_add h h5
    _ = (S.L + 27 + (S.L - 1)) * u := by ring
    _ ≤ ((S.L - 1) * (S.L * S.L * Rn)) * u := Nat.mul_le_mul_right _ h6
    _ = _ := Nat.mul_assoc _ _ _

end MinimalSequence

end WilsonLoop

end CoreLean
