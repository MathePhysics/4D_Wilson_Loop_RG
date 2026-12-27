module

public import CoreLean.WilsonLoop.Core.AdmissibleParams
public import CoreLean.WilsonLoop.Core.CubeBoxCard
public import CoreLean.WilsonLoop.Core.SmallOldComponents
public import CoreLean.WilsonLoop.Lattice.WeightedAction

/-!
# The coupling function in a treated component — `lem:treated-coupling`

The coupling function `g''(·)` of a term (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`,
`def:density`(i), `eq:coupling-function`) is the coupling `g_n` in the regions of small fields and
one of a lower scale in the regions of large fields.  In a small and old component `X`, with the
depth `N` and `h = n - N`, it is controlled on the layers of the label, which the bound of the
integral over `X` uses (Core, `sec:component-integral`).

## Main definitions

* `CoreLean.WilsonLoop.oldCouplingBound`: the number `w_j = 2 (N + 1) (h - j + 1) g_n⁻²`.
* `CoreLean.WilsonLoop.oldLayerDecay`: the number `λ_j = L^{-16 max {h - j - 2, 0}}`.
* `CoreLean.WilsonLoop.Label.oldLayerPoints`: the sites of `Y_h = W_h^{∼3}` of the layer `j` in the
  unit `a_j`.

## Main statements

* `Label.Separated.Ω_succ_subset_innerΛ`: `Ω_{j+1} ⊂ Λ_j^{∼-1}` for a separated label.
* `invCouplingSq_congr`: the coupling function of the order `n` depends on `g_0, …, g_n` only.
* `invCouplingSq_eq_of_forall_eq_zero`, `Label.AreCutoffs.invCouplingSq_eq_of_notMem_Ω`: off
  `Ω_{m+1}` the coupling function of the order `n` is that of the order `m ≤ n`.
* `invCouplingSq_congr`: the coupling function of the order `n` depends on `g_i`, `i ≤ n`, only.
* `Label.Separated.invCouplingSq_nonneg`: the coupling function is nonnegative.
* `Label.invCouplingSq_eq_of_mem_layer`, `Label.invCouplingSq_mem_uIcc_of_mem_layer`,
  `Label.invCouplingSq_le_oldCouplingBound`: `lem:treated-coupling`(i).
* `Label.IsSmallOld.sum_card_oldLayerPoints_mul_le`: `lem:treated-coupling`(ii).
* `Label.IsSmallOld.abs_invCouplingSq_sub_le`: `lem:treated-coupling`(iii).

## Implementation notes

* The layer `j` of the label is `Ω_j ∖ Ω_{j+1}`.  At `j = 0` the Core's `g_{j-1}` has no meaning;
  the subtraction of natural numbers makes it `g_0`, and `g''(x)⁻² = g_0⁻²` there.
* The Core reads `Ω_{j+1} ⊂ Λ_j^{∼-1}` from the formation of the label (`eq:new-omega`).  It follows
  from the separation of the label (`Label.Separated`), which steps and operations keep
  (`Label.IsSpaced`), so this is the hypothesis here.
* The cut-off functions are functions of the sites, as in `Label.AreCutoffs`.
* Of the admissibility of the parameters (`def:admissible`) only (ii) is used.
* (iii) is stated with any bound `β` of the decrements in the place of the largest one; for the
  densities of the construction it is the number `b̄` of `thm:inductive`.

## References

* Core, `lem:treated-coupling`, `eq:coupling-function`, `def:treated-components`,
  `def:admissible`(ii), `lem:labels-separated`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Blocks Cubes CubeGrid

/-! ### The numbers of the layers -/

/-- **The number `w_j = 2 (N + 1) (h - j + 1) g_n⁻²`** which bounds the coupling function of a term
on the layer `j ≤ h` of a small and old component (Core, `lem:treated-coupling`(i)). -/
def oldCouplingBound (g : ℝ) (N h j : ℕ) : ℝ := 2 * (N + 1) * ((h - j : ℕ) + 1) * (g ^ 2)⁻¹

/-- **The number `λ_j = L^{-16 max {h - j - 2, 0}}`** (Core, `lem:treated-coupling`(ii)).  It is the
first factor of the terms of the sum after `lem:step-plaquettes`, upstream's
`StepPlaquettesArith.term` at `s = h - j`. -/
def oldLayerDecay (L h j : ℕ) : ℝ := ((L : ℝ) ^ (16 * (h - j - 2)))⁻¹

theorem oldCouplingBound_nonneg (g : ℝ) (N h j : ℕ) : 0 ≤ oldCouplingBound g N h j := by
  unfold oldCouplingBound
  positivity

theorem oldLayerDecay_nonneg (L h j : ℕ) : 0 ≤ oldLayerDecay L h j := by
  unfold oldLayerDecay
  positivity

/-- `λ_j` decreases with the order `h`. -/
theorem oldLayerDecay_anti (L j : ℕ) : Antitone fun h ↦ oldLayerDecay L h j := fun _ _ hh ↦ by
  simp only [oldLayerDecay, ← inv_pow]
  exact pow_le_pow_of_le_one (by positivity) (Nat.cast_inv_le_one L) (by omega)

/-- The number of the points of a layer pays for its decay: `L^{4d} λ_{h-d} ≤ 4 L⁸ 2^{-d}`. -/
theorem pow_mul_oldLayerDecay_le {L : ℕ} (hL : 2 ≤ L) (h d : ℕ) (hd : d ≤ h) :
    (L : ℝ) ^ (4 * d) * oldLayerDecay L h (h - d) ≤ 4 * (L : ℝ) ^ 8 * (1 / 2) ^ d := by
  have hL' : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hL1 : (1 : ℝ) ≤ L := by linarith
  have hL0 : (0 : ℝ) < L := by linarith
  rw [oldLayerDecay, show h - (h - d) - 2 = d - 2 by omega]
  match d with
  | 0 => simpa using (one_le_pow₀ hL1 (n := 8)).trans (by linarith [pow_pos hL0 8])
  | 1 =>
    have := pow_le_pow_right₀ hL1 (show 4 ≤ 8 by norm_num)
    norm_num
    linarith [pow_pos hL0 8]
  | d + 2 =>
    have h₂ : (2 : ℝ) ^ d ≤ (L : ℝ) ^ (12 * d) :=
      (pow_le_pow_left₀ (by norm_num) hL' d).trans (pow_le_pow_right₀ hL1 (by omega))
    rw [show 4 * (d + 2) = 8 + 4 * d by ring, show 16 * (d + 2 - 2) = 4 * d + 12 * d by
      rw [Nat.add_sub_cancel]; ring, pow_add, pow_add, mul_inv]
    have h₃ : ((L : ℝ) ^ (12 * d))⁻¹ ≤ (1 / 2) ^ d := by
      rw [one_div, inv_pow]
      exact inv_anti₀ (by positivity) h₂
    calc (L : ℝ) ^ 8 * (L : ℝ) ^ (4 * d) * (((L : ℝ) ^ (4 * d))⁻¹ * ((L : ℝ) ^ (12 * d))⁻¹)
        = (L : ℝ) ^ 8 * ((L : ℝ) ^ (12 * d))⁻¹ := by field_simp
      _ ≤ (L : ℝ) ^ 8 * (1 / 2) ^ d := by gcongr
      _ = 4 * (L : ℝ) ^ 8 * (1 / 2) ^ (d + 2) := by ring

/-- **The decay across the layers** (Core, the proof of `lem:old-region-configuration`:
"`e^{-½δ₂·27M_c} ≤ L^{-16}`"): `e^{-κ(h-j-1)} ≤ λ_j` if `κ ≥ 16 log L`. -/
theorem exp_neg_mul_le_oldLayerDecay {L : ℕ} (hL : 1 ≤ L) {κ : ℝ} (hκ : 16 * Real.log L ≤ κ)
    (h j : ℕ) : Real.exp (-(κ * ((h - j - 1 : ℕ) : ℝ))) ≤ oldLayerDecay L h j := by
  have hL₀ : (0 : ℝ) < L := by exact_mod_cast hL
  have hlog : 0 ≤ Real.log L := Real.log_nonneg (by exact_mod_cast hL)
  have hle : ((h - j - 2 : ℕ) : ℝ) ≤ ((h - j - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : h - j - 2 ≤ h - j - 1)
  have hκ₀ : 0 ≤ κ := (mul_nonneg (by norm_num) hlog).trans hκ
  rw [oldLayerDecay, ← Real.exp_log (pow_pos hL₀ (16 * (h - j - 2))), ← Real.exp_neg, Real.log_pow,
    Real.exp_le_exp, neg_le_neg_iff]
  push_cast
  calc 16 * ((h - j - 2 : ℕ) : ℝ) * Real.log L = 16 * Real.log L * ((h - j - 2 : ℕ) : ℝ) := by ring
    _ ≤ κ * ((h - j - 1 : ℕ) : ℝ) := by gcongr

/-- `∑_{d ≤ h} (d + 1) 2^{-d} ≤ 4`. -/
private theorem sum_succ_mul_half_pow_le (h : ℕ) :
    ∑ d ∈ range (h + 1), ((d : ℝ) + 1) * (1 / 2) ^ d ≤ 4 := by
  have key := hasSum_choose_mul_geometric_of_norm_lt_one 1 (r := (1 / 2 : ℝ)) (by norm_num)
  norm_num at key
  simpa using sum_le_hasSum (range (h + 1)) (fun d _ ↦ by positivity) key

/-- **The position-dependent coupling reads the couplings up to its order** (Core,
`eq:coupling-function`). -/
theorem invCouplingSq_congr {N n : ℕ} {g g' : ℕ → ℝ} (h : ∀ i ≤ n, g i = g' i)
    (φ : ℕ → Site N → ℝ) (x : Site N) : invCouplingSq g φ n x = invCouplingSq g' φ n x := by
  rw [invCouplingSq_eq, invCouplingSq_eq, h n le_rfl]
  refine congrArg _ (sum_congr rfl fun j hj ↦ ?_)
  have := mem_range.1 hj
  rw [h j (by omega), h (j + 1) (by omega)]

/-- **The coupling function of the order `n` is that of the order `m ≤ n`** at a site at which the
cut-off functions `φ_i`, `m < i ≤ n`, vanish (Core, `eq:coupling-function`, `def:density`(i)). -/
theorem invCouplingSq_eq_of_forall_eq_zero {N m n : ℕ} {g : ℕ → ℝ} {φ : ℕ → Site N → ℝ}
    {x : Site N} (hmn : m ≤ n) (h : ∀ i, m < i → i ≤ n → φ i x = 0) :
    invCouplingSq g φ n x = invCouplingSq g φ m x := by
  induction n, hmn using Nat.le_induction with
  | base => rfl
  | succ n hmn ih =>
    rw [invCouplingSq_succ, ih fun i hi hin ↦ h i hi (hin.trans n.le_succ),
      h (n + 1) (Nat.lt_succ_of_le hmn) le_rfl, mul_zero, sub_zero]

/-- The position-dependent coupling at the order `n` depends on the couplings `g_i`, `i ≤ n`,
only. -/
theorem invCouplingSq_congr {m : ℕ} {g g' : ℕ → ℝ} (φ : ℕ → Site m → ℝ) {n : ℕ}
    (h : ∀ i ≤ n, g i = g' i) : invCouplingSq g φ n = invCouplingSq g' φ n := by
  induction n with
  | zero =>
    funext x
    rw [invCouplingSq_zero, invCouplingSq_zero, h 0 le_rfl]
  | succ n ih =>
    funext x
    rw [invCouplingSq_succ, invCouplingSq_succ, ih fun i hi ↦ h i (hi.trans n.le_succ),
      h n n.le_succ, h (n + 1) le_rfl]

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n}

/-! ### The coupling function on the layers of a label -/

/-- **`Ω_{j+1} ⊂ Λ_j^{∼-1}` for a separated label**, with the operation of `𝗋_j` (Core,
`eq:new-omega`: "the complement of `Ω_{i+1}` contains `Z'^{∼8}_i`"). -/
theorem Separated.Ω_succ_subset_innerΛ (h : ℓ.Separated) {j : ℕ} (hj1 : 1 ≤ j) (hj : j < n) :
    ℓ.Ω (j + 1) ⊆ ℓ.innerΛ j (hj.le.trans ℓ.ord_le) := fun x hx ↦ by
  have hside : (C.r j (hj.le.trans ℓ.ord_le)).side ≤ C.M * C.R (j + 1) * C.L ^ (j + 1) := by
    rw [C.r_side]
    exact C.M_mul_R_mul_pow_le j.le_succ (hj.trans_le ℓ.ord_le)
  refine mem_unionSites.2 (mem_shrink.2 fun Q hQ ↦ mem_inner.2 fun y hy ↦ by_contra fun hyΛ ↦ ?_)
  have h₁ := h j hj1 hj x hx y (mem_compl.2 hyΛ)
  have h₂ := near_cubeOf_iff_dinf_centre_le.1 hQ
  have h₃ := dinf_triangle x ((C.r j (hj.le.trans ℓ.ord_le)).centre Q) y
  have h₄ : dinf ((C.r j (hj.le.trans ℓ.ord_le)).centre Q) y ≤
      ((C.r j (hj.le.trans ℓ.ord_le)).side - 1) / 2 := by
    rw [dinf_comm]
    simpa using near_cubeOf_iff_dinf_centre_le.1 (show Near 0 ((C.r j _).cubeOf y) Q from
      (mem_sites.1 hy) ▸ near_refl 0 _)
  have h₅ : 8 * C.M * C.R (j + 1) * C.L ^ (j + 1) = 8 * (C.M * C.R (j + 1) * C.L ^ (j + 1)) := by
    ring
  have h₆ := (C.r j (hj.le.trans ℓ.ord_le)).side_pos
  omega

variable {φ : ℕ → Site C.size → ℝ} {j : ℕ} {x : Site C.size}

/-- **The coupling function above an order `m`** (Core, `def:density`(i)): at a site which does not
lie in `Ω_{m+1}` the functions `φ_i`, `m < i ≤ n`, vanish, so that the coupling function of the
order `n` is there that of the order `m`. -/
theorem AreCutoffs.invCouplingSq_eq_of_notMem_Ω (hφ : ℓ.AreCutoffs φ) (g : ℕ → ℝ) {m : ℕ}
    (hm : m ≤ n) (hx : x ∉ ℓ.Ω (m + 1)) : invCouplingSq g φ n x = invCouplingSq g φ m x :=
  invCouplingSq_eq_of_forall_eq_zero hm fun i hmi hin ↦
    (hφ i (hin.trans ℓ.ord_le) (by omega) hin).eq_zero x fun hx' ↦
      hx (ℓ.toDomainSeq.Ω_anti (Nat.succ_le_of_lt hmi) (ℓ.Λ_subset_Ω _ hx'))

/-- **The coupling function on the layer `j` of the label** (Core, `lem:treated-coupling`(i)):
`g''(x)⁻² = g_{j-1}⁻² - (g_{j-1}⁻² - g_j⁻²) φ_j(x)` for `x ∈ Ω_j ∖ Ω_{j+1}`. -/
theorem invCouplingSq_eq_of_mem_layer (h : ℓ.Separated)
    (hφ : ℓ.AreCutoffs φ) (g : ℕ → ℝ) (hj : j ≤ n)
    (hx : x ∈ ℓ.Ω j) (hx' : x ∉ ℓ.Ω (j + 1)) : invCouplingSq g φ n x =
      (g (j - 1) ^ 2)⁻¹ - ((g (j - 1) ^ 2)⁻¹ - (g j ^ 2)⁻¹) * φ j x := by
  rw [hφ.invCouplingSq_eq_of_notMem_Ω g hj hx']
  obtain _ | j := j
  · simp
  -- those below are one
  rw [invCouplingSq_succ, invCouplingSq_of_forall_eq_one, Nat.add_sub_cancel]
  intro i hi
  have hi := mem_range.1 hi
  exact (hφ (i + 1) (by have := ℓ.ord_le; omega) (by omega) (by omega)).eq_one x
    (h.Ω_succ_subset_innerΛ (by omega) (by omega) (ℓ.toDomainSeq.Ω_anti (by omega) hx))

/-- **`lem:treated-coupling`(i)** (Core), the first statement: on the layer `j` of the label
`g''(x)⁻²` lies between `g_{j-1}⁻²` and `g_j⁻²`. -/
theorem invCouplingSq_mem_uIcc_of_mem_layer (h : ℓ.Separated)
    (hφ : ℓ.AreCutoffs φ) (g : ℕ → ℝ) (hj : j ≤ n)
    (hx : x ∈ ℓ.Ω j) (hx' : x ∉ ℓ.Ω (j + 1)) :
    invCouplingSq g φ n x ∈ Set.uIcc (g (j - 1) ^ 2)⁻¹ (g j ^ 2)⁻¹ := by
  rw [invCouplingSq_eq_of_mem_layer h hφ g hj hx hx']
  obtain rfl | hj1 := Nat.eq_zero_or_pos j
  · simp
  have hc := hφ j (hj.trans ℓ.ord_le) hj1 hj
  rw [← segment_eq_uIcc]
  exact ⟨1 - φ j x, φ j x, sub_nonneg.2 (hc.le_one x), hc.nonneg x, by ring, by
    simp only [smul_eq_mul]; ring⟩

/-- **The coupling function of a separated label is nonnegative**, whatever the couplings are: on
each layer it lies between two of the numbers `g_i⁻²` (`lem:treated-coupling`(i)). -/
theorem Separated.invCouplingSq_nonneg (h : ℓ.Separated) (hφ : ℓ.AreCutoffs φ) (g : ℕ → ℝ)
    (x : Site C.size) : 0 ≤ invCouplingSq g φ n x := by
  obtain ⟨j, hj, hx, hx'⟩ : ∃ j ≤ n, x ∈ ℓ.Ω j ∧ x ∉ ℓ.Ω (j + 1) := by
    by_contra! H
    have key : ∀ j ≤ n + 1, x ∈ ℓ.Ω j := fun j ↦ Nat.rec
      (fun _ ↦ by rw [ℓ.Ω_zero]; exact mem_univ x) (fun j ih hj ↦ H j (by omega) (ih (by omega))) j
    have := key (n + 1) le_rfl
    rw [ℓ.Ω_of_lt (n + 1) n.lt_succ_self] at this
    exact absurd this (notMem_empty x)
  exact (le_inf (by positivity) (by positivity)).trans
    (invCouplingSq_mem_uIcc_of_mem_layer h hφ g hj hx hx').1

/-- **`lem:treated-coupling`(i)** (Core), the second statement: on the layer `j ≤ h = n - N` of the
label `g''(x)⁻² ≤ w_j`, for an admissible system of parameters. -/
theorem invCouplingSq_le_oldCouplingBound (h : ℓ.Separated)
    (hφ : ℓ.AreCutoffs φ) {s : StepNumbers}
    {D : ThresholdData} (hs : s.IsAdmissible D C) {N : ℕ} (hN : 1 ≤ N) (hNn : N ≤ n)
    (hj : j ≤ n - N) (hx : x ∈ ℓ.Ω j) (hx' : x ∉ ℓ.Ω (j + 1)) :
    invCouplingSq s.g φ n x ≤ oldCouplingBound (s.g n) N (n - N) j := by
  have hgpos : ∀ m ≤ n, 0 < s.g m := fun m hm ↦
    (hs.ĝ_pos m (hm.trans ℓ.ord_le)).trans_le (hs.ĝ_le_g m (hm.trans ℓ.ord_le))
  have hβ : (1 + D.β₀) ^ 2 ≤ 2 := by
    have := D.β₀_le
    calc (1 + D.β₀) ^ 2 ≤ Real.sqrt 2 ^ 2 := by
          have := D.β₀_pos
          gcongr
          linarith
      _ = 2 := Real.sq_sqrt (by norm_num)
  have key : ∀ m < n, j - 1 ≤ m → (s.g m ^ 2)⁻¹ ≤ oldCouplingBound (s.g n) N (n - N) j := by
    intro m hm hjm
    have hgm := hgpos m hm.le
    have hgn := hgpos n le_rfl
    have hmn : (0 : ℝ) ≤ (n : ℝ) - m := sub_nonneg.2 (by exact_mod_cast hm.le)
    have h₁ : s.g n ^ 2 ≤ 2 * ((n : ℝ) - m) * s.g m ^ 2 := by
      calc s.g n ^ 2 ≤ ((1 + D.β₀) * Real.sqrt ((n : ℝ) - m) * s.g m) ^ 2 := by
            have := hs.g_growth m n hm ℓ.ord_le
            gcongr
        _ = (1 + D.β₀) ^ 2 * ((n : ℝ) - m) * s.g m ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt hmn]
        _ ≤ _ := by gcongr
    have h₂ : (n : ℝ) - m ≤ ((N : ℝ) + 1) * ((n - N - j : ℕ) + 1) := by
      have : n ≤ m + (N + 1) * (n - N - j + 1) := by
        have h : n = N + j + (n - N - j) := by omega
        have : (N + 1) * (n - N - j + 1) = N * (n - N - j) + (n - N - j) + N + 1 := by ring
        omega
      have : (n : ℝ) ≤ m + (N + 1) * ((n - N - j : ℕ) + 1) := by exact_mod_cast this
      linarith
    rw [oldCouplingBound, ← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀
      (by positivity)]
    calc s.g n ^ 2 ≤ 2 * ((n : ℝ) - m) * s.g m ^ 2 := h₁
      _ ≤ 2 * (((N : ℝ) + 1) * ((n - N - j : ℕ) + 1)) * s.g m ^ 2 := by gcongr
      _ = _ := by ring
  exact (invCouplingSq_mem_uIcc_of_mem_layer h hφ s.g (by omega) hx hx').2.trans
    (max_le (key _ (by omega) le_rfl) (key _ (by omega) (by omega)))

/-! ### The sites of the layers near the old region -/

variable {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}

/-- The scales `j ≤ h` are scales of the lattice. -/
theorem fin_oldOrder_le_k (ℓ : Label C n) (P : OperationParams) (j : Fin (P.oldOrder n + 1)) :
    (j : ℕ) ≤ C.k :=
  ((Nat.lt_succ_iff.1 j.2).trans (Nat.sub_le _ _)).trans ℓ.ord_le

variable (ℓ) in
/-- **The sites of `Y_h = W_h^{∼3}` of the layer `j ≤ h`, in the unit `a_j`** (Core,
`lem:treated-coupling`(ii)): the points of `T^{(j)}` in `W_h^{∼3} ∩ (Ω_j ∖ Ω_{j+1})`.  Their number
is `N_j`. -/
def oldLayerPoints (P : OperationParams) (X : Finset (C.pi n ℓ.ord_le).Idx)
    (j : Fin (P.oldOrder n + 1)) : Finset (C.cells j (ℓ.fin_oldOrder_le_k P j)).Idx :=
  (C.cells j (ℓ.fin_oldOrder_le_k P j)).pointsIn
    (ℓ.oldNbhd X (P.oldOrder n) 3 ∩ (ℓ.Ω j \ ℓ.Ω (j + 1)))

/-- `N_j ≤ (100 L M R_{h+1})⁴ L^{4(h-j)}` (Core, the proof of `lem:treated-coupling`(ii), which
has `106` in the place of `100`). -/
theorem IsSmallOld.card_oldLayerPoints_le (hX : ℓ.IsSmallOld P X) (j : Fin (P.oldOrder n + 1)) :
    #(ℓ.oldLayerPoints P X j) ≤
      (100 * (C.L * C.M * C.R (P.oldOrder n + 1))) ^ 4 * C.L ^ (4 * (P.oldOrder n - j)) := by
  have hjk := ℓ.fin_oldOrder_le_k P j
  have hj : (j : ℕ) ≤ P.oldOrder n := Nat.lt_succ_iff.1 j.2
  have hh := hX.oldOrder_lt
  obtain ⟨hk, c, hc⟩ := hX.inCube_inter (P.oldOrder n + 1) (by omega) hh
  rw [hX.Z_inter _ le_rfl hh] at hc
  have hdvd : (C.cells j hjk).side ∣ (C.r (P.oldOrder n + 1) hk).side :=
    (C.cells_side_dvd_r hjk).trans (C.r_side_dvd_r_of_le (by omega) hk)
  have hquot : (C.r (P.oldOrder n + 1) hk).side / (C.cells j hjk).side =
      C.L * C.M * C.R (P.oldOrder n + 1) * C.L ^ (P.oldOrder n - j) := by
    refine Nat.div_eq_of_eq_mul_left (C.cells j hjk).side_pos ?_
    rw [C.r_side, Scales.cells_side]
    have e : C.L ^ (P.oldOrder n + 1) = C.L * (C.L ^ (P.oldOrder n - j) * C.L ^ (j : ℕ)) := by
      rw [← pow_add, Nat.sub_add_cancel hj, pow_succ']
    rw [e]
    ring
  calc #(ℓ.oldLayerPoints P X j)
      ≤ #((C.cells j hjk).pointsIn ((C.r (P.oldOrder n + 1) hk).unionSites
          (box c fun _ ↦ 100))) := card_le_card fun z hz ↦ mem_pointsIn.2
        (hc (oldNbhd_mono (by norm_num) (mem_inter.1 (mem_pointsIn.1 hz)).1))
    _ = #(box c fun _ ↦ 100) * (C.L * C.M * C.R (P.oldOrder n + 1) *
          C.L ^ (P.oldOrder n - j)) ^ 4 := by rw [card_pointsIn_unionSites hdvd, hquot]
    _ ≤ 100 ^ 4 * (C.L * C.M * C.R (P.oldOrder n + 1) * C.L ^ (P.oldOrder n - j)) ^ 4 := by
        gcongr
        simpa using card_box_le c fun _ ↦ 100
    _ = _ := by rw [mul_comm 4, pow_mul]; ring

/-- **The count of the proof of `lem:treated-coupling`(ii)** (Core):
`∑_{j ≤ h} N_j λ_j (h - j + 1) ≤ C (L M R_{h+1})⁴`, with a number `C` which depends on `L` only. -/
theorem IsSmallOld.sum_card_oldLayerPoints_mul_succ_le (hX : ℓ.IsSmallOld P X) :
    ∑ j : Fin (P.oldOrder n + 1), (#(ℓ.oldLayerPoints P X j) : ℝ) *
      oldLayerDecay C.L (P.oldOrder n) j * ((P.oldOrder n - j : ℕ) + 1) ≤
      16 * 100 ^ 4 * (C.L : ℝ) ^ 8 * (C.L * C.M * C.R (P.oldOrder n + 1) : ℝ) ^ 4 := by
  set h := P.oldOrder n with hh
  set A : ℝ := (C.L * C.M * C.R (h + 1) : ℝ) ^ 4 with hA
  -- the bound of one summand, for `j = h - d`
  have key : ∀ j : Fin (h + 1), (#(ℓ.oldLayerPoints P X j) : ℝ) * oldLayerDecay C.L h j *
      ((h - j : ℕ) + 1) ≤ 100 ^ 4 * A * (4 * (C.L : ℝ) ^ 8) *
        (((h - j : ℕ) + 1) * (1 / 2) ^ (h - j : ℕ)) := by
    intro j
    have h₁ : (#(ℓ.oldLayerPoints P X j) : ℝ) ≤ 100 ^ 4 * A * (C.L : ℝ) ^ (4 * (h - j)) := by
      have := hX.card_oldLayerPoints_le j
      rw [hA, ← mul_pow]
      exact_mod_cast this
    have h₂ := pow_mul_oldLayerDecay_le (Nat.le_of_succ_le C.three_le_L) h (h - j) (Nat.sub_le _ _)
    rw [Nat.sub_sub_self (Nat.lt_succ_iff.1 j.2)] at h₂
    calc _ ≤ 100 ^ 4 * A * (C.L : ℝ) ^ (4 * (h - j)) * oldLayerDecay C.L h j *
          ((h - j : ℕ) + 1) := by
          have := oldLayerDecay_nonneg C.L h j
          gcongr
      _ = 100 ^ 4 * A * ((h - j : ℕ) + 1) *
          ((C.L : ℝ) ^ (4 * (h - j)) * oldLayerDecay C.L h j) := by ring
      _ ≤ 100 ^ 4 * A * ((h - j : ℕ) + 1) *
          (4 * (C.L : ℝ) ^ 8 * (1 / 2) ^ (h - j : ℕ)) := by gcongr
      _ = _ := by ring
  calc _ ≤ ∑ j : Fin (h + 1), 100 ^ 4 * A * (4 * (C.L : ℝ) ^ 8) *
          (((h - j : ℕ) + 1) * (1 / 2) ^ (h - j : ℕ)) := sum_le_sum fun j _ ↦ key j
    _ = 100 ^ 4 * A * (4 * (C.L : ℝ) ^ 8) *
          ∑ d ∈ range (h + 1), ((d : ℝ) + 1) * (1 / 2) ^ d := by
        rw [← mul_sum, Fin.sum_univ_eq_sum_range
          fun j ↦ (((h - j : ℕ) : ℝ) + 1) * (1 / 2) ^ (h - j : ℕ),
          ← sum_range_reflect fun d ↦ ((d : ℝ) + 1) * (1 / 2) ^ d]
        simp only [Nat.add_sub_cancel]
    _ ≤ 100 ^ 4 * A * (4 * (C.L : ℝ) ^ 8) * 4 := by gcongr; exact sum_succ_mul_half_pow_le h
    _ = _ := by ring

/-- `∑_{j ≤ h} N_j λ_j ≤ C (L M R_{h+1})⁴` (Core, the proof of `lem:old-region-configuration`: "by
the count of its proof"). -/
theorem IsSmallOld.sum_card_oldLayerPoints_mul_decay_le (hX : ℓ.IsSmallOld P X) :
    ∑ j : Fin (P.oldOrder n + 1), (#(ℓ.oldLayerPoints P X j) : ℝ) *
      oldLayerDecay C.L (P.oldOrder n) j ≤
      16 * 100 ^ 4 * (C.L : ℝ) ^ 8 * (C.L * C.M * C.R (P.oldOrder n + 1) : ℝ) ^ 4 :=
  (sum_le_sum fun _ _ ↦ le_mul_of_one_le_right
    (mul_nonneg (Nat.cast_nonneg _) (oldLayerDecay_nonneg _ _ _))
    (le_add_of_nonneg_left (Nat.cast_nonneg _))).trans hX.sum_card_oldLayerPoints_mul_succ_le

/-- **The constant `C_cp`** of `lem:treated-coupling`(ii) (Core), a number which depends on `L`
only. -/
def treatedCouplingConst (L : ℕ) : ℝ := 64 * 100 ^ 4 * (L : ℝ) ^ 8

/-- **`lem:treated-coupling`(ii)** (Core):
`∑_{j ≤ h} N_j λ_j w_j ≤ C_cp N g_n⁻² (L M R_{h+1})⁴`. -/
theorem IsSmallOld.sum_card_oldLayerPoints_mul_le (hX : ℓ.IsSmallOld P X) (g : ℝ) :
    ∑ j : Fin (P.oldOrder n + 1), (#(ℓ.oldLayerPoints P X j) : ℝ) *
      oldLayerDecay C.L (P.oldOrder n) j * oldCouplingBound g P.depth (P.oldOrder n) j ≤
      treatedCouplingConst C.L * P.depth * (g ^ 2)⁻¹ *
        (C.L * C.M * C.R (P.oldOrder n + 1) : ℝ) ^ 4 := by
  have hN : (1 : ℝ) ≤ P.depth := by exact_mod_cast P.one_le_depth
  calc _ = 2 * (P.depth + 1) * (g ^ 2)⁻¹ *
        ∑ j : Fin (P.oldOrder n + 1), (#(ℓ.oldLayerPoints P X j) : ℝ) *
          oldLayerDecay C.L (P.oldOrder n) j * ((P.oldOrder n - j : ℕ) + 1) := by
        rw [mul_sum]
        refine sum_congr rfl fun j _ ↦ ?_
        rw [oldCouplingBound]
        ring
    _ ≤ 4 * P.depth * (g ^ 2)⁻¹ * (16 * 100 ^ 4 * (C.L : ℝ) ^ 8 *
          (C.L * C.M * C.R (P.oldOrder n + 1) : ℝ) ^ 4) := by
        refine mul_le_mul ?_ hX.sum_card_oldLayerPoints_mul_succ_le
          (sum_nonneg fun _ _ ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
            (oldLayerDecay_nonneg _ _ _)) (by positivity)) (by positivity)
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by rw [treatedCouplingConst]; ring

/-! ### The coupling function outside the old region -/

/-- **`lem:treated-coupling`(iii)** (Core): at the points of `X` outside `W_h`,
`|g''(x)⁻² - g_n⁻²| ≤ (N + 1) β`, if the decrements `|g_{i-1}⁻² - g_i⁻²|`, `h ≤ i ≤ n`, are at most
`β`. -/
theorem IsSmallOld.abs_invCouplingSq_sub_le (hX : ℓ.IsSmallOld P X) (h : ℓ.Separated)
    (hφ : ℓ.AreCutoffs φ) {g : ℕ → ℝ} {β : ℝ}
    (hβ : ∀ i, P.oldOrder n ≤ i → i ≤ n → |(g (i - 1) ^ 2)⁻¹ - (g i ^ 2)⁻¹| ≤ β)
    (hx : x ∈ (C.pi n ℓ.ord_le).unionSites X) (hxW : x ∉ ℓ.oldNbhd X (P.oldOrder n) 0) :
    |invCouplingSq g φ n x - (g n ^ 2)⁻¹| ≤ (P.depth + 1) * β := by
  have hN := hX.isActive.depth_lt
  have h1 := P.one_le_depth
  have hh1 := hX.isActive.one_le_oldOrder
  have hhn : P.oldOrder n + P.depth = n := by unfold OperationParams.oldOrder; omega
  -- `x` lies in `Λ_h`
  have hxΛ : x ∈ ℓ.Λ (P.oldOrder n) := by_contra fun hx' ↦
    hxW (inter_Z_subset_oldNbhd (by omega) 0 (mem_inter.2 ⟨mem_compl.2 hx', hx⟩))
  have hterm : ∀ i ∈ range n, |((g i ^ 2)⁻¹ - (g (i + 1) ^ 2)⁻¹) * (1 - φ (i + 1) x)| ≤
      if P.oldOrder n ≤ i + 1 then β else 0 := by
    intro i hi
    have hi := mem_range.1 hi
    have hc := hφ (i + 1) (hi.trans_le ℓ.ord_le) (by omega) hi
    split_ifs with hhi
    · have h₁ := hβ (i + 1) hhi hi
      rw [Nat.add_sub_cancel] at h₁
      rw [abs_mul]
      have h₂ : |1 - φ (i + 1) x| ≤ 1 :=
        abs_le.2 ⟨by linarith [hc.le_one x], by linarith [hc.nonneg x]⟩
      calc _ ≤ β * 1 := mul_le_mul h₁ h₂ (abs_nonneg _) ((abs_nonneg _).trans h₁)
        _ = β := mul_one β
    · have hin : i + 1 < n := by omega
      have hxi : x ∈ ℓ.Ω (i + 1 + 1) :=
        ℓ.toDomainSeq.Ω_anti (show i + 1 + 1 ≤ P.oldOrder n by omega) (ℓ.Λ_subset_Ω _ hxΛ)
      have h₁ : φ (i + 1) x = 1 :=
        hc.eq_one x (h.Ω_succ_subset_innerΛ (by omega) hin hxi)
      simp [h₁]
  rw [invCouplingSq_eq, add_sub_cancel_left]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hterm).trans (le_of_eq ?_))
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  congr 1
  have : (range n).filter (fun i ↦ P.oldOrder n ≤ i + 1) = Ico (P.oldOrder n - 1) n := by
    ext i
    simp only [mem_filter, mem_range, mem_Ico]
    omega
  rw [this, Nat.card_Ico, show n - (P.oldOrder n - 1) = P.depth + 1 by omega]
  push_cast
  rfl

end Label

end WilsonLoop

end CoreLean
