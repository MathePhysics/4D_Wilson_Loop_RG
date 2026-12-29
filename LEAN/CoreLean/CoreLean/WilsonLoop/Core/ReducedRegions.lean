module

public import CoreLean.WilsonLoop.Core.SmallOldComponents

/-!
# The reduced regions and the box of a small and old component

The operation `𝐑` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `sec:r-operation`)
passes, in a small and old component `X` of a label of the order `n`, from the sequence of domains
of the label to a sequence `{Ω''_j}` in which `X`, except for a set `Z''_n` inside its box `Λ_X`,
has joined the layer `n`; its stages do so one scale at a time (`def:successive-sequences`).  This
file defines these regions (`def:reduced-regions`), proves their geometry (`lem:reduced-regions`),
in particular that `{Ω''_j}` is a sequence of domains; the successive sequences between the two
are in `Core/SuccessiveSequences.lean`.

## The definitions of the Core

Let `X` be small and old, `h = n - N`, `n₀ = n - N₀`, and `W_j` as in `def:treated-components`.
With the operations of `𝗋_j` in the first line and of `𝗋_{n₀+1} = π_n` in the second,
`Z''_j := Z_j ∩ X` (`j ≤ h`), `Z''_j := W_{j-1}^{∼3}` (`h < j ≤ n₀`), `Z''_{n₀+1} := W_{n₀}^{∼1}`,
`Z''_n := W_{n₀}^{∼3}`, and for `n₀ + 1 < j < n`, in decreasing order, `Z''_j` is the union of the
cubes of `π_{j+1}` in `Z''_{j+1}` which touch no cube of `π_{j+1}` outside `Z''_{j+1}`.  Further
`Ω''_j := Ω_j` for `j ≤ h`, `Ω''_j := (Ω_j \ X) ∪ (X \ Z''_j)` for `h < j ≤ n`, the box
`Λ_X := W_{n₀}^{∼4}` (operations of `π_n`) and `Λ°_X := Λ_X \ W_h^{∼1}` (operations of `𝗋_{h+1}`).

## Main definitions

* `CoreLean.WilsonLoop.Label.reducedRegion`: `Z''_j`; `Label.shrunkRegion`: the sets `Z''_{n-t}`
  of the decreasing recursion.
* `CoreLean.WilsonLoop.Label.reducedΩ`: `Ω''_j`.
* `CoreLean.WilsonLoop.Label.treatedBox`, `CoreLean.WilsonLoop.Label.treatedBoxShell`: `Λ_X` and
  `Λ°_X`.
* `CoreLean.WilsonLoop.Label.IsSmallOld.reducedSeq`: `{Ω''_j}` as a sequence of domains.

## Main results (`lem:reduced-regions`)

* (i) `IsSmallOld.reducedRegion_mono`: `Z''_h ⊂ Z''_{h+1} ⊂ ⋯ ⊂ Z''_n`;
  `IsSmallOld.reducedRegion_self_subset_treatedBox`, `IsSmallOld.treatedBox_subset_unionSites`:
  `Z''_n ⊂ Λ_X ⊂ X`; `IsSmallOld.inShortBox_treatedBox`: `Λ_X` does not wrap around the torus,
  as `X` does not (`IsSmallOld.inShortBox`); `IsSmallOld.isBox_reducedRegion`,
  `IsSmallOld.isBox_treatedBox`: these sets are products of intervals.
* (ii) `IsSmallOld.isUnion_treatedBox`, `IsSmallOld.inCube_treatedBox`,
  `IsSmallOld.distGE_treatedBox_compl_inter_Z`, `IsSmallOld.distGE_treatedBox_Ω`,
  `IsSmallOld.distGE_treatedBox_compl`: `Λ_X` is a union of cubes of `π_n` in a cube of side
  `100 M a_n`, at the distances `6 M a_n` from the complement of `Z_{n₀+1} ∩ X`, `4 M a_n` from
  `Ω_n`, and `10 M R_n a_n` from the complement of `X`.
* (iii) `IsSmallOld.distGE_reducedΩ` and `IsSmallOld.reducedSeq`: `{Ω''_j}` is a sequence of
  domains with the block size `M` and the separation `27`; `reducedΩ_of_le_oldOrder`,
  `reducedΩ_inter_compl`, `IsSmallOld.Ω_subset_reducedΩ`: it agrees with `{Ω_j}` for `j ≤ h` and
  outside `X`, and contains it. `reducedΩ_inter_unionSites` gives its restriction to `X` above
  the old order.

## Implementation notes

* For `j > n` we put `Z''_j := X`, so that `Ω''_j = (Ω_j \ X) ∪ (X \ Z''_j) = ∅` for all `j > h`
  past `n` as well; the Core continues the sequence by empty sets.
* The definitions are total: for a component which is not small and old they are sets of no
  meaning, and every statement about them assumes `IsSmallOld`.
* The separation (iii) needs the standing assumption `L ≥ 28` of `sec:r-operation`.
-/

@[expose] public section

open Finset

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid

namespace Label

variable {C : CubeSystem} {n : ℕ} (ℓ : Label C n) (P : OperationParams)
  (X : Finset (C.pi n ℓ.ord_le).Idx)

/-! ### The definitions -/

/-- **The sets `Z''_{n-t}`, `n₀ + 1 < n - t ≤ n`** (Core, `def:reduced-regions`), in decreasing
order of the scale: `Z''_n = W_{n₀}^{∼3}`, and `Z''_{j}` is the union of the cubes of `π_{j+1}` in
`Z''_{j+1}` which touch no cube of `π_{j+1}` outside it. -/
noncomputable def shrunkRegion : ℕ → Finset (Site C.size)
  | 0 => ℓ.oldNbhd X (P.baseOrder C n) 3
  | t + 1 => (C.pi (n - t) ((Nat.sub_le n t).trans ℓ.ord_le)).unionSites
      (shrink 1 ((C.pi (n - t) ((Nat.sub_le n t).trans ℓ.ord_le)).inner (shrunkRegion t)))

/-- **The reduced regions `Z''_j`** of a small and old component `X` (Core, `def:reduced-regions`,
`eq:reduced-regions`); `X` for `j > n`. -/
noncomputable def reducedRegion (j : ℕ) : Finset (Site C.size) :=
  if j ≤ P.oldOrder n then ℓ.Z j ∩ (C.pi n ℓ.ord_le).unionSites X
  else if n < j then (C.pi n ℓ.ord_le).unionSites X
  else if j ≤ P.baseOrder C n then ℓ.oldNbhd X (j - 1) 3
  else if j = P.baseOrder C n + 1 then ℓ.oldNbhd X (P.baseOrder C n) 1
  else ℓ.shrunkRegion P X (n - j)

/-- **The reduced domains `Ω''_j`** (Core, `def:reduced-regions`, `eq:reduced-domains`): `Ω_j` for
`j ≤ h`, and `(Ω_j \ X) ∪ (X \ Z''_j)` for `j > h`. -/
noncomputable def reducedΩ (j : ℕ) : Finset (Site C.size) :=
  if j ≤ P.oldOrder n then ℓ.Ω j
  else (ℓ.Ω j \ (C.pi n ℓ.ord_le).unionSites X) ∪
    ((C.pi n ℓ.ord_le).unionSites X \ ℓ.reducedRegion P X j)

/-- **The box `Λ_X = W_{n₀}^{∼4}`** of a small and old component (Core, `def:reduced-regions`,
`eq:reduced-domains`), with the operations of `𝗋_{n₀+1} = π_n`. -/
noncomputable def treatedBox : Finset (Site C.size) := ℓ.oldNbhd X (P.baseOrder C n) 4

/-- **The set `Λ°_X = Λ_X \ W_h^{∼1}`** (Core, `def:reduced-regions`, `eq:reduced-domains`), with
the operations of `𝗋_{h+1}`: the box without the old region and the layer of cubes about it. -/
noncomputable def treatedBoxShell : Finset (Site C.size) :=
  ℓ.treatedBox P X \ ℓ.oldNbhd X (P.oldOrder n) 1

/-! ### The cases of the definitions -/

variable {ℓ P X}

theorem reducedRegion_of_le_oldOrder {j : ℕ} (hj : j ≤ P.oldOrder n) :
    ℓ.reducedRegion P X j = ℓ.Z j ∩ (C.pi n ℓ.ord_le).unionSites X := by
  simp [reducedRegion, hj]

theorem reducedRegion_of_le_baseOrder {j : ℕ} (hj : P.oldOrder n < j)
    (hj' : j ≤ P.baseOrder C n) (hjn : j ≤ n) : ℓ.reducedRegion P X j = ℓ.oldNbhd X (j - 1) 3 := by
  simp [reducedRegion, hj', not_le.2 hj, not_lt.2 hjn]

theorem reducedRegion_of_gt {j : ℕ} (hj : n < j) :
    ℓ.reducedRegion P X j = (C.pi n ℓ.ord_le).unionSites X := by
  have : P.oldOrder n < j := by unfold OperationParams.oldOrder; omega
  simp [reducedRegion, not_le.2 this, hj]

theorem reducedΩ_of_le_oldOrder {j : ℕ} (hj : j ≤ P.oldOrder n) :
    ℓ.reducedΩ P X j = ℓ.Ω j := by
  simp [reducedΩ, hj]

theorem reducedΩ_of_oldOrder_lt {j : ℕ} (hj : P.oldOrder n < j) :
    ℓ.reducedΩ P X j = (ℓ.Ω j \ (C.pi n ℓ.ord_le).unionSites X) ∪
      ((C.pi n ℓ.ord_le).unionSites X \ ℓ.reducedRegion P X j) := by
  simp [reducedΩ, not_le.2 hj]

/-- Above the old order, the reduced domain inside the component is the complement there
of the reduced region (Core, `eq:reduced-domains` and the remark after `def:box-fluctuation`). -/
theorem reducedΩ_inter_unionSites {i : ℕ} (hi : P.oldOrder n < i) :
    ℓ.reducedΩ P X i ∩ (C.pi n ℓ.ord_le).unionSites X =
      (C.pi n ℓ.ord_le).unionSites X \ ℓ.reducedRegion P X i := by
  ext x
  by_cases hx : x ∈ (C.pi n ℓ.ord_le).unionSites X <;> simp [reducedΩ_of_oldOrder_lt hi, hx]

/-- Pointwise form of `reducedΩ_inter_unionSites` (Core, `eq:reduced-domains`). -/
theorem mem_reducedΩ_iff_of_mem_unionSites {i : ℕ} (hi : P.oldOrder n < i) {x : Site C.size}
    (hx : x ∈ (C.pi n ℓ.ord_le).unionSites X) :
    x ∈ ℓ.reducedΩ P X i ↔ x ∉ ℓ.reducedRegion P X i := by
  simpa [hx] using (Finset.ext_iff.mp (reducedΩ_inter_unionSites (ℓ := ℓ) (X := X) hi) x)

/-- `Ω''_j = ∅` for `j > n`. -/
theorem reducedΩ_of_gt {j : ℕ} (hj : n < j) : ℓ.reducedΩ P X j = ∅ := by
  have : P.oldOrder n < j := by unfold OperationParams.oldOrder; omega
  rw [reducedΩ_of_oldOrder_lt this, reducedRegion_of_gt hj, ℓ.Ω_of_lt j hj]
  simp

/-- **Outside `X` the reduced domains are those of the label** (Core,
`lem:reduced-regions`(iii)). -/
theorem reducedΩ_inter_compl (j : ℕ) :
    ℓ.reducedΩ P X j ∩ ((C.pi n ℓ.ord_le).unionSites X)ᶜ =
      ℓ.Ω j ∩ ((C.pi n ℓ.ord_le).unionSites X)ᶜ := by
  unfold reducedΩ
  split_ifs
  · rfl
  · ext x
    simp only [mem_inter, mem_union, mem_sdiff, mem_compl]
    tauto

/-- `Z''_{n-t-1}` lies in `Z''_{n-t}`. -/
theorem shrunkRegion_succ_subset (t : ℕ) :
    ℓ.shrunkRegion P X (t + 1) ⊆ ℓ.shrunkRegion P X t :=
  (unionSites_mono (shrink_subset 1 _)).trans (unionSites_inner_subset _)

/-- `Z''_j`, `j = n - t`, is formed with the grid `π_{j+1}` from `Z''_{j+1}`. -/
theorem shrunkRegion_succ_of_eq {t j : ℕ} (htj : n - t = j) (hj : j ≤ C.k) :
    ℓ.shrunkRegion P X (t + 1) =
      (C.pi j hj).unionSites (shrink 1 ((C.pi j hj).inner (ℓ.shrunkRegion P X t))) := by
  subst htj
  rfl

/-! ### The geometry of the reduced regions -/

namespace IsSmallOld

variable (hX : ℓ.IsSmallOld P X)
include hX

/-- `M R_{n₀+1} a_{n₀+1} = M a_n`. -/
theorem M_mul_R_mul_pow_baseOrder_succ_eq :
    C.M * C.R (P.baseOrder C n + 1) * C.L ^ (P.baseOrder C n + 1) = C.M * C.L ^ n := by
  have := hX.isActive.r_side_baseOrder ℓ.ord_le
  rwa [CubeSystem.r_side, CubeSystem.pi_side] at this

theorem reducedRegion_baseOrder_add_one :
    ℓ.reducedRegion P X (P.baseOrder C n + 1) = ℓ.oldNbhd X (P.baseOrder C n) 1 := by
  have h1 := hX.isActive.oldOrder_lt_baseOrder
  have h2 := hX.isActive.baseOrder_add_one_lt
  unfold reducedRegion
  split_ifs <;> first | (exfalso; omega) | rfl

theorem reducedRegion_of_baseOrder_lt {j : ℕ} (hj : P.baseOrder C n + 1 < j) (hjn : j ≤ n) :
    ℓ.reducedRegion P X j = ℓ.shrunkRegion P X (n - j) := by
  have h1 := hX.isActive.oldOrder_lt_baseOrder
  unfold reducedRegion
  split_ifs <;> first | (exfalso; omega) | rfl

/-- `Z''_n = W_{n₀}^{∼3}`. -/
theorem reducedRegion_self : ℓ.reducedRegion P X n = ℓ.oldNbhd X (P.baseOrder C n) 3 := by
  rw [hX.reducedRegion_of_baseOrder_lt hX.isActive.baseOrder_add_one_lt le_rfl, Nat.sub_self]
  rfl

/-- `W_j^{∼k} ⊂ X` for `h ≤ j < n` and `k ≤ 10`. -/
theorem oldNbhd_subset_unionSites {j k : ℕ} (hj : P.oldOrder n ≤ j) (hjn : j < n)
    (hk : k ≤ 10) : ℓ.oldNbhd X j k ⊆ (C.pi n ℓ.ord_le).unionSites X := by
  refine (oldNbhd_mono hk).trans ?_
  rw [← hX.Z_inter j hj hjn]
  exact inter_subset_right

/-- `W_j^{∼k} ⊂ W_{j+1}` for `h ≤ j`, `j + 1 < n` and `k ≤ 10`: `W_j^{∼10} = Z_{j+1} ∩ X`. -/
theorem oldNbhd_subset_oldNbhd_succ {j k : ℕ} (hj : P.oldOrder n ≤ j) (hjn : j + 1 < n)
    (hk : k ≤ 10) : ℓ.oldNbhd X j k ⊆ ℓ.oldNbhd X (j + 1) 0 := by
  refine (oldNbhd_mono hk).trans ?_
  rw [← hX.Z_inter j hj (by omega)]
  exact inter_Z_subset_oldNbhd hjn 0

/-- `W_j^{∼k} ⊂ W_{j'}` for `h ≤ j < j' < n` and `k ≤ 10`. -/
theorem oldNbhd_subset_oldNbhd {j j' k : ℕ} (hj : P.oldOrder n ≤ j) (hjj' : j < j')
    (hj' : j' < n) (hk : k ≤ 10) : ℓ.oldNbhd X j k ⊆ ℓ.oldNbhd X j' 0 := by
  obtain ⟨d, rfl⟩ : ∃ d, j' = j + 1 + d := ⟨j' - (j + 1), by omega⟩
  induction d with
  | zero => exact hX.oldNbhd_subset_oldNbhd_succ hj hj' hk
  | succ d ih =>
    exact (ih (by omega) (by omega)).trans
      (hX.oldNbhd_subset_oldNbhd_succ (by omega) (by omega) (Nat.zero_le _))

/-- `Z''_j ⊂ W_j` for `h ≤ j ≤ n₀`. -/
theorem reducedRegion_subset_oldNbhd {j : ℕ} (hj : P.oldOrder n ≤ j)
    (hj' : j ≤ P.baseOrder C n) : ℓ.reducedRegion P X j ⊆ ℓ.oldNbhd X j 0 := by
  have h2 := hX.isActive.baseOrder_add_one_lt
  rcases hj.eq_or_lt with rfl | hlt
  · rw [reducedRegion_of_le_oldOrder le_rfl]
    exact inter_Z_subset_oldNbhd (by omega) 0
  · rw [reducedRegion_of_le_baseOrder hlt hj' (by omega)]
    have := hX.oldNbhd_subset_oldNbhd_succ (j := j - 1) (k := 3) (by omega) (by omega) (by omega)
    rwa [Nat.sub_add_cancel (by omega)] at this

/-- `X \ Ω_h ⊂ W_h`. -/
theorem sdiff_Ω_oldOrder_subset :
    (C.pi n ℓ.ord_le).unionSites X \ ℓ.Ω (P.oldOrder n) ⊆ ℓ.oldNbhd X (P.oldOrder n) 0 := by
  refine Subset.trans (fun x hx ↦ ?_) (inter_Z_subset_oldNbhd hX.oldOrder_lt 0)
  rw [mem_sdiff] at hx
  exact mem_inter.2 ⟨ℓ.compl_Ω_subset_Z _ (mem_compl.2 hx.2), hx.1⟩

/-- `W_j^{∼1} ⊂ Z''_{j+1}` for `h ≤ j ≤ n₀`. -/
theorem oldNbhd_one_subset_reducedRegion_succ {j : ℕ} (hj : P.oldOrder n ≤ j)
    (hj' : j ≤ P.baseOrder C n) : ℓ.oldNbhd X j 1 ⊆ ℓ.reducedRegion P X (j + 1) := by
  have h2 := hX.isActive.baseOrder_add_one_lt
  rcases hj'.lt_or_eq with hlt | rfl
  · rw [reducedRegion_of_le_baseOrder (by omega) hlt (by omega), Nat.succ_sub_one]
    exact oldNbhd_mono (by norm_num)
  · rw [hX.reducedRegion_baseOrder_add_one]

/-- One layer of cubes of `𝗋_{j+1}` separates `W_j` from the complement of `Z''_{j+1}`,
`h ≤ j ≤ n₀`. -/
theorem distGE_oldNbhd_reducedRegion_succ {j : ℕ} (hj : P.oldOrder n ≤ j)
    (hj' : j ≤ P.baseOrder C n) :
    DistGE (C.M * C.R (j + 1) * C.L ^ (j + 1)) (ℓ.oldNbhd X j 0)
      (ℓ.reducedRegion P X (j + 1))ᶜ := by
  have h2 := hX.isActive.baseOrder_add_one_lt
  have := distGE_oldNbhd (ℓ := ℓ) (X := X) (j := j) (by omega) 0 1
  rw [one_mul] at this
  exact this.mono le_rfl Subset.rfl
    (compl_subset_compl.2 (hX.oldNbhd_one_subset_reducedRegion_succ hj hj'))

/-- The sets `Z''_{n-t}` are unions of cubes of `π_{n-t}`. -/
theorem isUnion_shrunkRegion (t : ℕ) :
    (C.pi (n - t) ((Nat.sub_le n t).trans ℓ.ord_le)).IsUnion (ℓ.shrunkRegion P X t) := by
  cases t with
  | zero =>
    have h2 := hX.isActive.baseOrder_add_one_lt
    refine (isUnion_oldNbhd (by omega) 3).of_dvd (dvd_of_eq ?_)
    rw [hX.isActive.r_side_baseOrder ℓ.ord_le, CubeSystem.pi_side, CubeSystem.pi_side,
      Nat.sub_zero]
  | succ t =>
    exact (isUnion_unionSites _).of_dvd (C.pi_side_dvd_pi_of_le (by omega) _)

/-- **The layers removed below `Z''_n`** (Core, the proof of `lem:reduced-regions`(i)): with
`b = M a_n`, `Z''_{n₀+1} = W_{n₀}^{∼1}` is at every distance `d` with
`(L - 1) d ≤ (L - 2) b + M a_{n-t} L` from the complement of `Z''_{n-t}`, `n₀ + 2 ≤ n - t`.  The
layers removed have the widths `M a_n, …, M a_{n-t+1}`, whose sum is less than
`b L / (L - 1)`. -/
theorem distGE_shrunkRegion {t : ℕ} (ht : P.baseOrder C n + 2 + t ≤ n) {d : ℕ}
    (hd : (C.L - 1) * d ≤ (C.L - 2) * (C.M * C.L ^ n) + C.M * C.L ^ (n - t + 1)) :
    DistGE d (ℓ.oldNbhd X (P.baseOrder C n) 1) (ℓ.shrunkRegion P X t)ᶜ := by
  obtain ⟨q, hq⟩ : ∃ q, C.L = q + 2 := ⟨C.L - 2, by have := C.three_le_L; omega⟩
  induction t generalizing d with
  | zero =>
    have key := distGE_oldNbhd (ℓ := ℓ) (X := X) (j := P.baseOrder C n) (by omega) 1 2
    rw [hX.M_mul_R_mul_pow_baseOrder_succ_eq] at key
    refine key.mono ?_ Subset.rfl Subset.rfl
    have hb : C.M * C.L ^ (n - 0 + 1) = C.L * (C.M * C.L ^ n) := by
      rw [Nat.sub_zero, pow_succ]
      ring
    rw [hb] at hd
    generalize C.M * C.L ^ n = b at hd ⊢
    rw [hq] at hd
    simp only [show q + 2 - 1 = q + 1 by omega, show q + 2 - 2 = q by omega] at hd
    have : (q + 1) * d ≤ (q + 1) * (2 * b) := by nlinarith
    exact Nat.le_of_mul_le_mul_left this (by omega)
  | succ t ih =>
    rw [shrunkRegion_succ_of_eq (j := n - t) rfl ((Nat.sub_le n t).trans ℓ.ord_le)]
    refine DistGE.symm (DistGE.compl_unionSites_shrink_inner (hX.isUnion_shrunkRegion t) ?_)
    refine DistGE.symm (ih (by omega) ?_)
    rw [CubeSystem.pi_side]
    rw [show n - (t + 1) + 1 = n - t by omega] at hd
    have ha : C.M * C.L ^ (n - t + 1) = C.L * (C.M * C.L ^ (n - t)) := by
      rw [pow_succ]
      ring
    rw [ha]
    generalize C.M * C.L ^ (n - t) = a at hd ⊢
    generalize C.M * C.L ^ n = b at hd ⊢
    rw [hq] at hd ⊢
    simp only [show q + 2 - 1 = q + 1 by omega, show q + 2 - 2 = q by omega] at hd ⊢
    nlinarith

/-- **The reduced regions increase** (Core, `lem:reduced-regions`(i)): `Z''_j ⊂ Z''_{j+1}` for
`j ≥ h`. -/
theorem reducedRegion_subset_succ {j : ℕ} (hj : P.oldOrder n ≤ j) :
    ℓ.reducedRegion P X j ⊆ ℓ.reducedRegion P X (j + 1) := by
  have h1 := hX.isActive.oldOrder_lt_baseOrder
  have h2 := hX.isActive.baseOrder_add_one_lt
  rcases le_or_gt j (P.baseOrder C n) with hj' | hj'
  · exact (hX.reducedRegion_subset_oldNbhd hj hj').trans
      ((oldNbhd_mono (Nat.zero_le 1)).trans (hX.oldNbhd_one_subset_reducedRegion_succ hj hj'))
  rcases (Nat.succ_le_of_lt hj').eq_or_lt with h' | h'
  · rw [← h', hX.reducedRegion_baseOrder_add_one,
      hX.reducedRegion_of_baseOrder_lt (by omega) (by omega)]
    have hM : 0 < C.M := pow_pos C.L_pos C.eM
    have hd := hX.distGE_shrunkRegion (t := n - (P.baseOrder C n + 1 + 1)) (by omega) (d := 1)
      (by
        have := C.three_le_L
        calc (C.L - 1) * 1 = (C.L - 2) * 1 + 1 := by omega
          _ ≤ _ := add_le_add (Nat.mul_le_mul_left _ (Nat.mul_pos hM (pow_pos C.L_pos _)))
              (Nat.mul_pos hM (pow_pos C.L_pos _)))
    intro x hx
    by_contra hy
    exact disjoint_left.1 (hd.disjoint one_pos) hx (mem_compl.2 hy)
  rcases lt_trichotomy j n with hjn | rfl | hjn
  · rw [hX.reducedRegion_of_baseOrder_lt h' hjn.le,
      hX.reducedRegion_of_baseOrder_lt (by omega) hjn, show n - j = n - (j + 1) + 1 by omega]
    exact shrunkRegion_succ_subset _
  · rw [hX.reducedRegion_self, reducedRegion_of_gt (Nat.lt_succ_self _)]
    exact hX.oldNbhd_subset_unionSites (by omega) (by omega) (by norm_num)
  · rw [reducedRegion_of_gt hjn, reducedRegion_of_gt (by omega)]

/-- **The reduced regions increase** (Core, `lem:reduced-regions`(i)):
`Z''_h ⊂ Z''_{h+1} ⊂ ⋯ ⊂ Z''_n`. -/
theorem reducedRegion_mono {i j : ℕ} (hi : P.oldOrder n ≤ i) (hij : i ≤ j) :
    ℓ.reducedRegion P X i ⊆ ℓ.reducedRegion P X j := by
  induction j, hij using Nat.le_induction with
  | base => exact Subset.rfl
  | succ j hij ih => exact ih.trans (hX.reducedRegion_subset_succ (hi.trans hij))

/-- The reduced regions lie in `X`. -/
theorem reducedRegion_subset_unionSites (j : ℕ) :
    ℓ.reducedRegion P X j ⊆ (C.pi n ℓ.ord_le).unionSites X := by
  rcases le_or_gt j (P.oldOrder n) with hj | hj
  · rw [reducedRegion_of_le_oldOrder hj]
    exact inter_subset_right
  · have := hX.reducedRegion_mono hj.le (Nat.le_add_right j (n + 1))
    rwa [reducedRegion_of_gt (j := j + (n + 1)) (by omega)] at this

/-- `Z''_j ⊂ W_{n-1}` for `h ≤ j < n`. -/
theorem reducedRegion_subset_oldNbhd_last {j : ℕ} (hj : P.oldOrder n ≤ j) (hjn : j < n) :
    ℓ.reducedRegion P X j ⊆ ℓ.oldNbhd X (n - 1) 0 := by
  have h1 := hX.isActive.oldOrder_lt_baseOrder
  have h2 := hX.isActive.baseOrder_add_one_lt
  rcases le_or_gt j (P.baseOrder C n) with hj' | hj'
  · exact (hX.reducedRegion_subset_oldNbhd hj hj').trans
      (hX.oldNbhd_subset_oldNbhd hj (by omega) (by omega) (Nat.zero_le _))
  · refine (hX.reducedRegion_mono hj hjn.le).trans ?_
    rw [hX.reducedRegion_self]
    exact hX.oldNbhd_subset_oldNbhd (by omega) (by omega) (by omega) (by norm_num)

/-- `W_{n-1}` is at the distance `10 M R_n a_n` from the complement of `X = W_{n-1}^{∼10}`. -/
theorem distGE_oldNbhd_last_compl :
    DistGE (10 * (C.M * C.R n * C.L ^ n)) (ℓ.oldNbhd X (n - 1) 0)
      ((C.pi n ℓ.ord_le).unionSites X)ᶜ := by
  have h := hX.oldOrder_lt
  have key := distGE_oldNbhd (ℓ := ℓ) (X := X) (j := n - 1) (by omega) 0 10
  rwa [zero_add, ← hX.unionSites_eq_oldNbhd, Nat.sub_add_cancel (by omega)] at key

/-- `Z''_j ⊂ X \ Ω_j` for `j > h`. -/
theorem reducedRegion_subset_sdiff_Ω {j : ℕ} (hj : P.oldOrder n < j) :
    ℓ.reducedRegion P X j ⊆ (C.pi n ℓ.ord_le).unionSites X \ ℓ.Ω j := by
  have h1 := hX.isActive.oldOrder_lt_baseOrder
  have h2 := hX.isActive.baseOrder_add_one_lt
  rcases le_or_gt j n with hjn | hjn
  · rcases le_or_gt j (P.baseOrder C n) with hj' | hj'
    · rw [reducedRegion_of_le_baseOrder hj hj' hjn]
      have := hX.sdiff_Ω (j - 1) (by omega) (by omega)
      rw [Nat.sub_add_cancel (by omega)] at this
      rw [this]
      exact oldNbhd_mono (by norm_num)
    · refine (hX.reducedRegion_mono hj.le hjn).trans ?_
      rw [hX.reducedRegion_self]
      refine (oldNbhd_mono (by norm_num : 3 ≤ 8)).trans ?_
      rw [← hX.sdiff_Ω (P.baseOrder C n) (by omega) (by omega)]
      exact sdiff_subset_sdiff Subset.rfl (ℓ.toDomainSeq.Ω_anti (by omega))
  · rw [reducedRegion_of_gt hjn, ℓ.Ω_of_lt j hjn, sdiff_empty]

/-- **The reduced domains contain the domains of the label** (Core, `lem:reduced-regions`(iii)). -/
theorem Ω_subset_reducedΩ (j : ℕ) : ℓ.Ω j ⊆ ℓ.reducedΩ P X j := by
  rcases le_or_gt j (P.oldOrder n) with hj | hj
  · rw [reducedΩ_of_le_oldOrder hj]
  · rw [reducedΩ_of_oldOrder_lt hj]
    intro x hx
    by_cases hxX : x ∈ (C.pi n ℓ.ord_le).unionSites X
    · exact mem_union_right _ (mem_sdiff.2 ⟨hxX, fun hz ↦
        (mem_sdiff.1 (hX.reducedRegion_subset_sdiff_Ω hj hz)).2 hx⟩)
    · exact mem_union_left _ (mem_sdiff.2 ⟨hx, hxX⟩)

/-- The reduced regions `Z''_j`, `h < j ≤ n`, are unions of cubes of `π_j`. -/
theorem isUnion_reducedRegion {j : ℕ} (hj : P.oldOrder n < j) (hjn : j ≤ n) :
    (C.pi j (hjn.trans ℓ.ord_le)).IsUnion (ℓ.reducedRegion P X j) := by
  have h2 := hX.isActive.baseOrder_add_one_lt
  rcases le_or_gt j (P.baseOrder C n) with hj' | hj'
  · rw [reducedRegion_of_le_baseOrder hj hj' hjn]
    exact (isUnion_oldNbhd (by omega) 3).of_dvd (C.pi_side_dvd_r_of_le (by omega) _)
  rcases (Nat.succ_le_of_lt hj').eq_or_lt with h' | h'
  · subst h'
    rw [hX.reducedRegion_baseOrder_add_one]
    exact (isUnion_oldNbhd (by omega) 1).of_dvd (C.pi_side_dvd_r_of_le le_rfl _)
  · rw [hX.reducedRegion_of_baseOrder_lt h' hjn]
    refine (hX.isUnion_shrunkRegion (n - j)).of_dvd (dvd_of_eq ?_)
    rw [CubeSystem.pi_side, CubeSystem.pi_side, Nat.sub_sub_self hjn]

/-- **The complement of `Z''_{j+1}` is far from `Z''_j`**, `h < j < n` (Core, the proof of
`lem:reduced-regions`(iii)): by `27 M a_j`, for `L ≥ 28`. -/
theorem distGE_reducedRegion_succ (hL : 28 ≤ C.L) {j : ℕ} (hj : P.oldOrder n < j) (hjn : j < n) :
    DistGE (27 * C.M * C.L ^ j + 1) (ℓ.reducedRegion P X j) (ℓ.reducedRegion P X (j + 1))ᶜ := by
  have h2 := hX.isActive.baseOrder_add_one_lt
  have hM : 0 < C.M := pow_pos C.L_pos C.eM
  rcases le_or_gt j (P.baseOrder C n) with hj' | hj'
  · exact (hX.distGE_oldNbhd_reducedRegion_succ hj.le hj').mono
      (C.mul_M_mul_pow_lt_M_mul_R_mul_pow (C.lt_L_mul_R_of_le_L hL _) (Nat.lt_succ_self j))
      (hX.reducedRegion_subset_oldNbhd hj.le hj') Subset.rfl
  rcases (show P.baseOrder C n + 1 ≤ j by omega).eq_or_lt with h' | h'
  · -- `j = n₀ + 1`: the layers removed below `Z''_n`
    subst h'
    rw [hX.reducedRegion_baseOrder_add_one, hX.reducedRegion_of_baseOrder_lt (by omega) (by omega)]
    refine hX.distGE_shrunkRegion (by omega) ?_
    rw [show n - (n - (P.baseOrder C n + 1 + 1)) + 1 = (P.baseOrder C n + 1) + 2 by omega]
    have ha : 1 ≤ C.M * C.L ^ (P.baseOrder C n + 1) := Nat.mul_pos hM (pow_pos C.L_pos _)
    calc (C.L - 1) * (27 * C.M * C.L ^ (P.baseOrder C n + 1) + 1)
        ≤ C.L * (28 * (C.M * C.L ^ (P.baseOrder C n + 1))) := by
          refine Nat.mul_le_mul (Nat.sub_le _ _) ?_
          rw [mul_assoc]
          omega
      _ ≤ C.L * (C.L * (C.M * C.L ^ (P.baseOrder C n + 1))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hL)
      _ = C.M * C.L ^ (P.baseOrder C n + 1 + 2) := by ring
      _ ≤ _ := Nat.le_add_left _ _
  · -- `n₀ + 1 < j < n`: one layer of cubes of `π_{j+1}`
    rw [hX.reducedRegion_of_baseOrder_lt h' hjn.le, hX.reducedRegion_of_baseOrder_lt (by omega) hjn,
      show n - j = n - (j + 1) + 1 by omega,
      shrunkRegion_succ_of_eq (j := j + 1) (by omega) (hjn.trans_le ℓ.ord_le)]
    have hU : (C.pi (j + 1) (hjn.trans_le ℓ.ord_le)).IsUnion (ℓ.shrunkRegion P X (n - (j + 1))) :=
      (hX.isUnion_shrunkRegion _).of_dvd (dvd_of_eq (by
        rw [CubeSystem.pi_side, CubeSystem.pi_side, Nat.sub_sub_self hjn]))
    have key := distGE_unionSites_shrink (C.pi (j + 1) (hjn.trans_le ℓ.ord_le))
      ((C.pi (j + 1) (hjn.trans_le ℓ.ord_le)).inner (ℓ.shrunkRegion P X (n - (j + 1)))) 1
    rw [hU.unionSites_inner, one_mul, CubeSystem.pi_side] at key
    refine key.mono ?_ Subset.rfl Subset.rfl
    have ha : 1 ≤ C.M * C.L ^ j := Nat.mul_pos hM (pow_pos C.L_pos _)
    rw [pow_succ]
    nlinarith

/-- `{Ω''_j}` decreases. -/
theorem reducedΩ_succ_subset (j : ℕ) : ℓ.reducedΩ P X (j + 1) ⊆ ℓ.reducedΩ P X j := by
  rcases lt_trichotomy j (P.oldOrder n) with hj | rfl | hj
  · rw [reducedΩ_of_le_oldOrder hj, reducedΩ_of_le_oldOrder hj.le]
    exact ℓ.Ω_succ_subset j
  · rw [reducedΩ_of_oldOrder_lt (Nat.lt_succ_self _), reducedΩ_of_le_oldOrder le_rfl]
    refine union_subset (sdiff_subset.trans (ℓ.Ω_succ_subset _)) fun x hx ↦ ?_
    by_contra hxΩ
    have hsub := (hX.sdiff_Ω_oldOrder_subset.trans (oldNbhd_mono (Nat.zero_le 1))).trans
      (hX.oldNbhd_one_subset_reducedRegion_succ le_rfl hX.isActive.oldOrder_lt_baseOrder.le)
    exact (mem_sdiff.1 hx).2 (hsub (mem_sdiff.2 ⟨(mem_sdiff.1 hx).1, hxΩ⟩))
  · rw [reducedΩ_of_oldOrder_lt (by omega), reducedΩ_of_oldOrder_lt hj]
    exact union_subset_union (sdiff_subset_sdiff (ℓ.Ω_succ_subset j) Subset.rfl)
      (sdiff_subset_sdiff Subset.rfl (hX.reducedRegion_subset_succ hj.le))

/-- `Ω''_j` is a union of cubes of `π_j`. -/
theorem isUnion_reducedΩ {j : ℕ} (hjk : j ≤ C.k) :
    (C.pi j hjk).IsUnion (ℓ.reducedΩ P X j) := by
  rcases le_or_gt j (P.oldOrder n) with hj | hj
  · rw [reducedΩ_of_le_oldOrder hj]
    exact ℓ.toDomainSeq.isUnion j hjk
  rcases le_or_gt j n with hjn | hjn
  · rw [reducedΩ_of_oldOrder_lt hj]
    have hXs : (C.pi j hjk).IsUnion ((C.pi n ℓ.ord_le).unionSites X) :=
      (isUnion_unionSites X).of_dvd (C.pi_side_dvd_pi_of_le hjn ℓ.ord_le)
    exact ((ℓ.toDomainSeq.isUnion j hjk).sdiff hXs).union
      (hXs.sdiff (hX.isUnion_reducedRegion hj hjn))
  · rw [reducedΩ_of_gt hjn]
    exact isUnion_empty

/-- **The separation of the reduced domains** (Core, `lem:reduced-regions`(iii)): for
`1 ≤ j < k`, `dist((Ω''_j)ᶜ, Ω''_{j+1}) > 27 M a_j`, with `L ≥ 28`.  Inside `X` the complement
of `Ω''_j` is `Z''_j` (`X \ Ω_h` for `j = h`), which lies in `W_{n-1}`, at the distance
`10 M R_n a_n` from the complement of `X`, and which is separated from the complement of `Z''_{j+1}`
by layers of `𝗋_{j+1}` (`j ≤ n₀`), by the layers removed below `Z''_n` (`j = n₀ + 1`), or by a
layer of `π_{j+1}` (`n₀ + 1 < j < n`); outside `X` the label's separation applies, and `X` is far
from the rest of `Z_n` (`IsSmallOld.distGE_Z_sdiff`).  The Core's proof treats only the pairs
inside `X`; the pairs across the boundary of `X` need the freeness (v) and the distance of `Z''_j`
from the complement of `X`. -/
theorem distGE_reducedΩ (hL : 28 ≤ C.L) {j : ℕ} (hj1 : 1 ≤ j) (hjk : j < C.k) :
    DistGE (27 * C.L ^ C.eM * C.L ^ j + 1) (ℓ.reducedΩ P X j)ᶜ (ℓ.reducedΩ P X (j + 1)) := by
  have hLR := C.lt_L_mul_R_of_le_L hL
  have h1 := hX.isActive.oldOrder_lt_baseOrder
  have h2 := hX.isActive.baseOrder_add_one_lt
  have hM : 0 < C.M := pow_pos C.L_pos C.eM
  rcases lt_or_ge j (P.oldOrder n) with hj | hj
  · rw [reducedΩ_of_le_oldOrder hj.le, reducedΩ_of_le_oldOrder hj]
    exact ℓ.toDomainSeq.sep j hj1 hjk
  rcases le_or_gt n j with hjn | hjn
  · rw [reducedΩ_of_gt (j := j + 1) (by omega)]
    exact distGE_empty_right _ _
  -- the distances, with `C.M = L^{e_M}`
  have hD : 27 * C.L ^ C.eM * C.L ^ j + 1 ≤ C.M * C.R n * C.L ^ n :=
    C.mul_M_mul_pow_lt_M_mul_R_mul_pow (hLR n) hjn
  have hD10 : 27 * C.L ^ C.eM * C.L ^ j + 1 ≤ 10 * (C.M * C.R n * C.L ^ n) := by omega
  -- the part of the complement of `Ω''_j` in `X`
  obtain ⟨K, hΩ, hKW, hKK⟩ : ∃ K, ℓ.reducedΩ P X j =
      (ℓ.Ω j \ (C.pi n ℓ.ord_le).unionSites X) ∪ ((C.pi n ℓ.ord_le).unionSites X \ K) ∧
      K ⊆ ℓ.oldNbhd X (n - 1) 0 ∧
      DistGE (27 * C.L ^ C.eM * C.L ^ j + 1) K (ℓ.reducedRegion P X (j + 1))ᶜ := by
    rcases hj.eq_or_lt with rfl | hj
    · refine ⟨(C.pi n ℓ.ord_le).unionSites X \ ℓ.Ω (P.oldOrder n), ?_, ?_, ?_⟩
      · rw [reducedΩ_of_le_oldOrder le_rfl]
        ext x
        simp only [mem_union, mem_sdiff]
        tauto
      · exact hX.sdiff_Ω_oldOrder_subset.trans
          (hX.oldNbhd_subset_oldNbhd le_rfl (by omega) (by omega) (Nat.zero_le _))
      · exact (hX.distGE_oldNbhd_reducedRegion_succ le_rfl h1.le).mono
          (C.mul_M_mul_pow_lt_M_mul_R_mul_pow (hLR _) (Nat.lt_succ_self _))
          hX.sdiff_Ω_oldOrder_subset Subset.rfl
    refine ⟨ℓ.reducedRegion P X j, reducedΩ_of_oldOrder_lt hj,
      hX.reducedRegion_subset_oldNbhd_last hj.le hjn, ?_⟩
    exact hX.distGE_reducedRegion_succ hL hj hjn
  rw [hΩ, reducedΩ_of_oldOrder_lt (by omega)]
  refine DistGE.sdiff_union_sdiff (ℓ.toDomainSeq.sep j hj1 hjk) ?_ ?_ hKK
  · refine (hX.distGE_Z_sdiff.symm.mono hD ?_ Subset.rfl)
    exact sdiff_subset_sdiff ((ℓ.compl_Ω_subset_Z j).trans (ℓ.Z_mono hjn.le)) Subset.rfl
  · exact hX.distGE_oldNbhd_last_compl.mono hD10 hKW Subset.rfl

/-- **The reduced domains form a sequence of domains** with the block size `M` and the separation
`27` (Core, `lem:reduced-regions`(iii)), under the standing assumption `L ≥ 28` of
`sec:r-operation`. -/
noncomputable def reducedSeq (hL : 28 ≤ C.L) : DomainSeq C.toScales C.eM C.eM_le_mT 27 where
  Ω := ℓ.reducedΩ P X
  Ω_zero := by rw [reducedΩ_of_le_oldOrder (Nat.zero_le _), ℓ.Ω_zero]
  Ω_succ_subset := hX.reducedΩ_succ_subset
  Ω_eq_empty j hj := reducedΩ_of_gt (by have := ℓ.ord_le; omega)
  isUnion j hj := hX.isUnion_reducedΩ hj
  sep _ hj1 hjk := hX.distGE_reducedΩ hL hj1 hjk

@[simp]
theorem reducedSeq_Ω (hL : 28 ≤ C.L) : (hX.reducedSeq hL).Ω = ℓ.reducedΩ P X := rfl

/-! ### The box (`lem:reduced-regions`(ii)) -/

/-- **`Z''_n ⊂ Λ_X`** (Core, `lem:reduced-regions`(i)). -/
theorem reducedRegion_self_subset_treatedBox : ℓ.reducedRegion P X n ⊆ ℓ.treatedBox P X := by
  rw [hX.reducedRegion_self]
  exact oldNbhd_mono (by norm_num)

/-- **`Λ_X ⊂ Z_{n₀+1} ∩ X`**. -/
theorem treatedBox_subset_inter_Z :
    ℓ.treatedBox P X ⊆ ℓ.Z (P.baseOrder C n + 1) ∩ (C.pi n ℓ.ord_le).unionSites X := by
  have h1 := hX.isActive.oldOrder_lt_baseOrder
  have h2 := hX.isActive.baseOrder_add_one_lt
  rw [hX.Z_inter _ h1.le (by omega)]
  exact oldNbhd_mono (by norm_num)

/-- **`Λ_X ⊂ X`** (Core, `lem:reduced-regions`(i)). -/
theorem treatedBox_subset_unionSites : ℓ.treatedBox P X ⊆ (C.pi n ℓ.ord_le).unionSites X :=
  hX.treatedBox_subset_inter_Z.trans inter_subset_right

/-- **`Λ_X` does not wrap around the torus**, since `X` does not (our reading of
`def:treated-components`(i), `IsSmallOld.inShortBox`; ledger #481) and `Λ_X ⊂ X`. -/
theorem inShortBox_treatedBox : Cubes.InShortBox (ℓ.treatedBox P X) :=
  hX.inShortBox.mono hX.treatedBox_subset_unionSites

/-- **`Λ_X` is a union of cubes of `π_n`** (Core, `lem:reduced-regions`(ii)). -/
theorem isUnion_treatedBox : (C.pi n ℓ.ord_le).IsUnion (ℓ.treatedBox P X) :=
  (isUnion_oldNbhd (by have := hX.isActive.baseOrder_add_one_lt; omega) 4).of_dvd
    (dvd_of_eq (hX.isActive.r_side_baseOrder ℓ.ord_le).symm)

/-- **`Λ_X` lies in a cube of side `100 M a_n = 100 M R_{n₀+1} a_{n₀+1}`** which is a union of
cubes of `𝗋_{n₀+1} = π_n` (Core, `lem:reduced-regions`(ii)). -/
theorem inCube_treatedBox : C.InCube (P.baseOrder C n + 1) 100 (ℓ.treatedBox P X) := by
  have h1 := hX.isActive.oldOrder_lt_baseOrder
  have h2 := hX.isActive.baseOrder_add_one_lt
  exact (hX.inCube_inter _ (by omega) (by omega)).mono hX.treatedBox_subset_inter_Z

/-- **`Λ_X` is at the distance `6 M a_n` from the complement of `Z_{n₀+1} ∩ X`** (Core,
`lem:reduced-regions`(ii)). -/
theorem distGE_treatedBox_compl_inter_Z :
    DistGE (6 * (C.M * C.L ^ n)) (ℓ.treatedBox P X)
      (ℓ.Z (P.baseOrder C n + 1) ∩ (C.pi n ℓ.ord_le).unionSites X)ᶜ := by
  have h1 := hX.isActive.oldOrder_lt_baseOrder
  have h2 := hX.isActive.baseOrder_add_one_lt
  have := distGE_oldNbhd (ℓ := ℓ) (X := X) (j := P.baseOrder C n) (by omega) 4 6
  rwa [hX.M_mul_R_mul_pow_baseOrder_succ_eq, ← hX.Z_inter _ h1.le (by omega)] at this

/-- **`Λ_X` is at the distance `10 M R_n a_n` from the complement of `X`** (Core,
`lem:reduced-regions`(ii)). -/
theorem distGE_treatedBox_compl :
    DistGE (10 * (C.M * C.R n * C.L ^ n)) (ℓ.treatedBox P X) ((C.pi n ℓ.ord_le).unionSites X)ᶜ := by
  have h1 := hX.isActive.oldOrder_lt_baseOrder
  have h2 := hX.isActive.baseOrder_add_one_lt
  exact hX.distGE_oldNbhd_last_compl.mono le_rfl
    (hX.oldNbhd_subset_oldNbhd h1.le (by omega) (by omega) (by norm_num)) Subset.rfl

/-- **`Λ_X` is at the distance `4 M a_n` from `Ω_n`** (Core, `lem:reduced-regions`(ii)): in `X`,
`Ω_n ⊂ Ω_{n₀+1}` misses `W_{n₀}^{∼8} = X \ Ω_{n₀+1}`. -/
theorem distGE_treatedBox_Ω : DistGE (4 * (C.M * C.L ^ n)) (ℓ.treatedBox P X) (ℓ.Ω n) := by
  have h1 := hX.isActive.oldOrder_lt_baseOrder
  have h2 := hX.isActive.baseOrder_add_one_lt
  intro x hx y hy
  by_cases hyX : y ∈ (C.pi n ℓ.ord_le).unionSites X
  · have key := distGE_oldNbhd (ℓ := ℓ) (X := X) (j := P.baseOrder C n) (by omega) 4 4
    rw [hX.M_mul_R_mul_pow_baseOrder_succ_eq] at key
    refine key x hx y (mem_compl.2 fun hy8 ↦ ?_)
    rw [show 4 + 4 = 8 from rfl, ← hX.sdiff_Ω _ h1.le (by omega)] at hy8
    exact (mem_sdiff.1 hy8).2 (ℓ.toDomainSeq.Ω_anti (by omega) hy)
  · have hR : 4 * (C.M * C.L ^ n) ≤ 10 * (C.M * C.R n * C.L ^ n) := by
      have : 1 ≤ C.R n := Nat.one_le_pow _ _ C.L_pos
      nlinarith [Nat.zero_le (C.M * C.L ^ n)]
    exact hX.distGE_treatedBox_compl.mono hR Subset.rfl Subset.rfl x hx y (mem_compl.2 hyX)

/-- **`W_j^{∼k}` is a product of intervals**, `h ≤ j < n` (Core, the proof of
`lem:reduced-regions`(i)): `Z_j ∩ X` is one by `def:treated-components`(ii), and the cubes of a
coarser grid which meet a box, and the enlargements of a box, are boxes. -/
theorem isBox_oldNbhd {j : ℕ} (hj : P.oldOrder n ≤ j) (hjn : j < n) (k : ℕ) :
    IsBox (ℓ.oldNbhd X j k) := by
  rw [oldNbhd_of_lt hjn]
  refine isBox_unionSites_of_isBox (IsBox.enlargeIter (IsBox.meet
    (C.pi_side_dvd_r_succ (hjn.trans_le ℓ.ord_le)) (isBox_of_isBox_unionSites ?_)) k)
  rw [unionSites_largeCubes_inter_refine hjn.le]
  exact hX.isBox_inter j hj hjn.le

/-- The sets `Z''_{n-t}` are products of intervals: the inner part of a box is a box. -/
theorem isBox_shrunkRegion (t : ℕ) : IsBox (ℓ.shrunkRegion P X t) := by
  have h1 := hX.isActive.oldOrder_lt_baseOrder
  have h2 := hX.isActive.baseOrder_add_one_lt
  induction t with
  | zero => exact hX.isBox_oldNbhd h1.le (by omega) 3
  | succ t ih =>
    rw [shrunkRegion_succ_of_eq rfl ((Nat.sub_le n t).trans ℓ.ord_le)]
    exact isBox_unionSites_of_isBox (isBox_of_isBox_unionSites
      (by rwa [(hX.isUnion_shrunkRegion t).unionSites_inner])).shrink

/-- **The reduced regions above `h` are products of intervals** (Core, `lem:reduced-regions`(i)):
enlargements, the cubes of a coarser grid which meet them, and inner parts of products of
intervals are products of intervals. -/
theorem isBox_reducedRegion {j : ℕ} (hj : P.oldOrder n < j) (hjn : j ≤ n) :
    IsBox (ℓ.reducedRegion P X j) := by
  have h2 := hX.isActive.baseOrder_add_one_lt
  rcases le_or_gt j (P.baseOrder C n) with hj' | hj'
  · rw [reducedRegion_of_le_baseOrder hj hj' hjn]
    exact hX.isBox_oldNbhd (by omega) (by omega) 3
  rcases (show P.baseOrder C n + 1 ≤ j by omega).eq_or_lt with h' | h'
  · subst h'
    rw [hX.reducedRegion_baseOrder_add_one]
    exact hX.isBox_oldNbhd (by omega) (by omega) 1
  · rw [hX.reducedRegion_of_baseOrder_lt h' hjn]
    exact hX.isBox_shrunkRegion _

/-- **The box `Λ_X = W_{n₀}^{∼4}` is a product of intervals** (Core, `def:reduced-regions` and the
proof of `lem:reduced-regions`). -/
theorem isBox_treatedBox : IsBox (ℓ.treatedBox P X) :=
  hX.isBox_oldNbhd hX.isActive.oldOrder_lt_baseOrder.le
    (by have := hX.isActive.baseOrder_add_one_lt; omega) 4

end IsSmallOld

end Label

end WilsonLoop

end CoreLean
