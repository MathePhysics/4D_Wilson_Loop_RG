module

public import CoreLean.WilsonLoop.Core.StepTermIndex
public import CoreLean.WilsonLoop.Core.StepTermIdentity
public import CoreLean.WilsonLoop.Core.CubeRadii
public import CoreLean.WilsonLoop.Core.CubeUnionTwoGrids
public import CoreLean.WilsonLoop.Core.LocalDensity
public import CoreLean.WilsonLoop.Core.StepGluing

/-!
# The marks of a step in the indices of the terms

Preparations for `lem:step-gluing` and `prop:step-locality` (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`).

A density `ϱ_n` whose terms are indexed by histories (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:local-density`) gives an index to the terms of
`T ϱ_n`: the index of the old term, and at the cubes of `𝗌_{n+1}` the marks of the step, whether the
cube lies in `Ω_{n+1}`, in `𝖱`, and in `Λ_{n+1}`.

## Main definitions

* `CoreLean.WilsonLoop.Density.StepMarks`: the marks of a step among the marks of the indices.
* `CoreLean.WilsonLoop.Density.HistoryIndexing.stepIndex`: the index of a term of `T ϱ_n`.
* `CoreLean.WilsonLoop.CubeSystem.stepWidth`: the width `max {⌈c ρ_n⌉, 10} + 2` of
  `prop:step-locality`.
* `CoreLean.WilsonLoop.operationWidth`: the width `max {3c + 3, 101}` after an operation.

## Main statements

* `CubeSystem.stepWidth_of_R_eq`, `stepWidth_of_R_eq_mul`, `stepWidth_le_of_R_eq`: the widths after
  an ordinary and after a rare step (`CubeSystem.freshWidth`, `Core/RunWidths.lean`).
* `CubeSystem.width_le`: the widths of the densities of the construction are at most `312`, and
  those of the fresh densities at most `103`, and `31` after an ordinary step;
  `CubeSystem.le_stepWidth_of_R_eq_mul`, `CubeSystem.stepWidth_le_stepWidth_succ`: at a rare step
  the width of the fresh density does not decrease.
* `HistoryIndexing.stepIndex_last_eq_iff`: two new indices agree at a cube of `𝗌_{n+1}` if and only
  if the three sets of the step agree there.

## References

* Core, `lem:step-gluing`, `prop:step-locality`, `def:local-density`, `lem:step-term`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid GaugeGroup

variable {N : ℕ}

/-! ### The widths -/

namespace CubeSystem

variable {C : CubeSystem} {n : ℕ}

/-- **The ratio `ρ_n = R_n / (L R_{n+1})`** of the sides of the cubes of `𝗋_n` and of `𝗋_{n+1}`
(Core, `prop:step-locality`). -/
def sideRatio (C : CubeSystem) (n : ℕ) : ℝ :=
  C.R n / (C.L * C.R (n + 1))

/-- `ρ_n` is the ratio of the sides of the cubes of `𝗋_n` and of `𝗋_{n+1}`. -/
theorem sideRatio_eq (hk : n < C.k) :
    C.sideRatio n = (C.r n hk.le).side / (C.r (n + 1) hk).side := by
  have hpos : ∀ j, (C.L ^ j : ℝ) ≠ 0 := fun j ↦ pow_ne_zero j (by exact_mod_cast C.L_pos.ne')
  have hL : (C.L : ℝ) ≠ 0 := by simpa using hpos 1
  have hM : (C.M : ℝ) ≠ 0 := by exact_mod_cast (pow_pos C.L_pos _).ne'
  have hR : (C.R (n + 1) : ℝ) ≠ 0 := by exact_mod_cast (pow_pos C.L_pos _).ne'
  rw [sideRatio, r_side, r_side]
  push_cast
  rw [pow_succ, div_eq_div_iff (mul_ne_zero hL hR)
    (mul_ne_zero (mul_ne_zero hM hR) (mul_ne_zero (hpos n) hL))]
  ring

theorem sideRatio_pos : 0 < C.sideRatio n := by
  have hL : (0 : ℝ) < C.L := by exact_mod_cast C.L_pos
  have hR : ∀ j, (0 : ℝ) < C.R j := fun j ↦ by exact_mod_cast pow_pos C.L_pos _
  exact div_pos (hR n) (mul_pos hL (hR _))

theorem sideRatio_le_one (hk : n < C.k) : C.sideRatio n ≤ 1 := by
  have h := Nat.le_of_dvd (C.r (n + 1) hk).side_pos (C.r_side_dvd_r_of_le n.le_succ hk)
  rw [sideRatio_eq hk]
  exact div_le_one_of_le₀ (by exact_mod_cast h) (Nat.cast_nonneg _)

/-- `w` layers of cubes of `𝗋_n` are at most as wide as `⌈w ρ_n⌉` layers of cubes of `𝗋_{n+1}`. -/
theorem mul_side_le_ceil_mul_side (hk : n < C.k) (w : ℕ) :
    w * (C.r n hk.le).side ≤ ⌈(w : ℝ) * C.sideRatio n⌉₊ * (C.r (n + 1) hk).side := by
  have hS : (0 : ℝ) < (C.r (n + 1) hk).side := by exact_mod_cast (C.r (n + 1) hk).side_pos
  have h := Nat.le_ceil ((w : ℝ) * C.sideRatio n)
  rw [sideRatio_eq hk, ← mul_div_assoc, div_le_iff₀ hS] at h
  rw [sideRatio_eq hk, ← mul_div_assoc]
  exact_mod_cast h

/-- `⌈w ρ_n⌉ - 1` layers of cubes of `𝗋_{n+1}` are at most as wide as `w - 1` layers of cubes of
`𝗋_n`, whose side divides that of `𝗋_{n+1}`. -/
theorem ceil_sub_one_mul_side_le (hk : n < C.k) (w : ℕ) :
    (⌈(w : ℝ) * C.sideRatio n⌉₊ - 1) * (C.r (n + 1) hk).side ≤ (w - 1) * (C.r n hk.le).side := by
  obtain ⟨D, hD⟩ := C.r_side_dvd_r_of_le n.le_succ hk
  have hS : (0 : ℝ) < (C.r (n + 1) hk).side := by exact_mod_cast (C.r (n + 1) hk).side_pos
  set q := ⌈(w : ℝ) * C.sideRatio n⌉₊ with hq
  rcases Nat.eq_zero_or_pos (q - 1) with h0 | h0
  · simp [h0]
  have h : ((q - 1 : ℕ) : ℝ) < (w : ℝ) * C.sideRatio n := by
    rw [← Nat.lt_ceil]
    omega
  rw [sideRatio_eq hk, ← mul_div_assoc, lt_div_iff₀ hS] at h
  have h' : (q - 1) * (C.r (n + 1) hk).side < w * (C.r n hk.le).side := by exact_mod_cast h
  rw [hD, mul_left_comm, mul_comm w] at h'
  rw [hD, mul_left_comm, mul_comm (w - 1)]
  exact Nat.mul_le_mul_left _ (Nat.le_sub_one_of_lt (Nat.lt_of_mul_lt_mul_left h'))

/-- `⌈w ρ_n⌉ ≤ w`. -/
theorem ceil_mul_sideRatio_le (hk : n < C.k) (w : ℕ) : ⌈(w : ℝ) * C.sideRatio n⌉₊ ≤ w :=
  Nat.ceil_le.2 (mul_le_of_le_one_right (Nat.cast_nonneg w) (sideRatio_le_one hk))

/-- **The width of the density after a step** (Core, `prop:step-locality`):
`c' = max {⌈c ρ_n⌉, 10} + 2`. -/
def stepWidth (C : CubeSystem) (n c : ℕ) : ℕ :=
  max ⌈(c : ℝ) * C.sideRatio n⌉₊ 10 + 2

/-- **The width after an ordinary step** (Core, the remark after `prop:step-locality`): for
`R_{n+1} = R_n` it is `max {⌈c / L⌉, 10} + 2`. -/
theorem stepWidth_of_R_eq (h : C.R (n + 1) = C.R n) (c : ℕ) :
    C.stepWidth n c = max ⌈(c : ℝ) / C.L⌉₊ 10 + 2 := by
  have hR : (C.R n : ℝ) ≠ 0 := by exact_mod_cast (pow_pos C.L_pos _).ne'
  rw [stepWidth, sideRatio, h, div_mul_cancel_right₀ hR, div_eq_mul_inv]

/-- **The width after a rare step** (Core, the remark after `prop:step-locality`): for
`R_n = L R_{n+1}` it is `max {c, 10} + 2`. -/
theorem stepWidth_of_R_eq_mul (h : C.R n = C.L * C.R (n + 1)) (c : ℕ) :
    C.stepWidth n c = max c 10 + 2 := by
  have hR : (C.R n : ℝ) ≠ 0 := by exact_mod_cast (pow_pos C.L_pos _).ne'
  rw [stepWidth, sideRatio, ← Nat.cast_mul, ← h, div_self hR, mul_one, Nat.ceil_natCast]

/-- A width of at most `312` becomes one of at most `31` at an ordinary step, for `L ≥ 11` (Core,
the remark after `prop:step-locality`). -/
theorem stepWidth_le_of_R_eq (h : C.R (n + 1) = C.R n) (hL : 11 ≤ C.L) {c : ℕ} (hc : c ≤ 312) :
    C.stepWidth n c ≤ 31 := by
  have hL' : (11 : ℝ) ≤ C.L := by exact_mod_cast hL
  have hc' : (c : ℝ) ≤ 312 := by exact_mod_cast hc
  have : ⌈(c : ℝ) / C.L⌉₊ ≤ 29 := Nat.ceil_le.2 <| by
    rw [div_le_iff₀ (by linarith)]
    push_cast
    linarith
  rw [stepWidth_of_R_eq h]
  omega

end CubeSystem

/-! ### The widths of the densities of the construction -/

/-- **The width of the density after an operation** on a density of the width `c` (Core,
`prop:operation-locality`). -/
def operationWidth (c : ℕ) : ℕ := max (3 * c + 3) 101

/-- **A rare step does not decrease the width**, `R_n = L R_{n+1}` (Core, the remark after
`prop:step-locality`, for the step from the order `0`, whose density is fresh). -/
theorem CubeSystem.le_stepWidth_of_R_eq_mul (C : CubeSystem) {n : ℕ}
    (h : C.R n = C.L * C.R (n + 1)) (c : ℕ) : c ≤ C.stepWidth n c := by
  rw [C.stepWidth_of_R_eq_mul h]
  omega

/-- **The width of the fresh density does not decrease at a rare step**, `c_{n+2} ≥ c_{n+1}` for
`R_{n+1} = L R_{n+2}` (Core, the remark after `prop:step-locality`, "as
`prop:large-field-factors` supposes"): `c_{n+1}` is the width after the step from the order `n`, and
`c_{n+2}` that after the operation of the order `n + 1` and the step from the order `n + 1`. -/
theorem CubeSystem.stepWidth_le_stepWidth_succ (C : CubeSystem) {n : ℕ}
    (h : C.R (n + 1) = C.L * C.R (n + 2)) (c : ℕ) :
    C.stepWidth n c ≤ C.stepWidth (n + 1) (operationWidth (C.stepWidth n c)) :=
  le_trans (by rw [operationWidth]; omega) (C.le_stepWidth_of_R_eq_mul h _)

/-- **The widths of the densities of the construction stay bounded** (Core, the remark after
`prop:step-locality`): the density `ϱ₀` has the width `3`, a step and an operation change the widths
by `CubeSystem.stepWidth` and `operationWidth`, and no two consecutive steps are rare
(Core `lem:component-sizes`(i)). Then the density of the order `n` has a
width of at most `312`, and the fresh density of the order `n + 1` one of at most `103`, and of at
most `31` after an ordinary step.  That the widths of the fresh densities do not decrease at a rare
step is `CubeSystem.le_stepWidth_of_R_eq_mul` at the order `0` and
`CubeSystem.stepWidth_le_stepWidth_succ` at the others. -/
theorem CubeSystem.width_le (C : CubeSystem) (hL : 11 ≤ C.L) {w : ℕ → ℕ} (h0 : w 0 = 3)
    (hw : ∀ n < C.k, w (n + 1) = operationWidth (C.stepWidth n (w n)))
    (hrare : C.NoConsecutiveRareFrom 0 C.k) :
    (∀ n ≤ C.k, w n ≤ 312) ∧ (∀ n < C.k, C.stepWidth n (w n) ≤ 103) ∧
      ∀ n < C.k, C.R (n + 1) = C.R n → C.stepWidth n (w n) ≤ 31 := by
  rw [C.noConsecutiveRareFrom_iff le_rfl] at hrare
  -- before a rare step the width is at most `101`
  have key : ∀ n ≤ C.k, w n ≤ 312 ∧ (n < C.k → C.R (n + 1) ≠ C.R n → w n ≤ 101) := by
    intro n
    induction n with
    | zero => exact fun _ ↦ ⟨by omega, fun _ _ ↦ by omega⟩
    | succ n ih =>
      intro hn
      obtain ⟨h₁, h₂⟩ := ih (by omega)
      rw [hw n (by omega), operationWidth]
      by_cases h : C.R (n + 1) = C.R n
      · have := C.stepWidth_le_of_R_eq h hL h₁
        omega
      · have hr := (C.R_succ_eq_or (j := n) (by omega)).resolve_left h
        have := h₂ (by omega) h
        rw [C.stepWidth_of_R_eq_mul hr]
        exact ⟨by omega, fun hn' h' ↦ absurd ((hrare n (Nat.zero_le n) hn').resolve_left h) h'⟩
  have hord : ∀ n < C.k, C.R (n + 1) = C.R n → C.stepWidth n (w n) ≤ 31 :=
    fun n hn h ↦ C.stepWidth_le_of_R_eq h hL (key n hn.le).1
  refine ⟨fun n hn ↦ (key n hn).1, fun n hn ↦ ?_, hord⟩
  by_cases h : C.R (n + 1) = C.R n
  · exact (hord n hn h).trans (by norm_num)
  · have := (key n hn.le).2 hn h
    rw [C.stepWidth_of_R_eq_mul ((C.R_succ_eq_or hn).resolve_left h)]
    omega

/-! ### The gluing of the regions of large fields -/

namespace Label

variable {C : CubeSystem} {ord : ℕ} {hk : ord < C.k} {ℓ ℓ₁ ℓ₂ : Label C ord}
  {K : Finset (C.r (ord + 1) hk).Idx}

private theorem mem_largeCubes_iff_of_agreeIn {ℓ ℓ' : Label C ord}
    (h : ℓ.AgreeIn ℓ' ((C.r (ord + 1) hk).unionSites K)) {c : (C.pi ord hk.le).Idx}
    (hc : c ∈ refine (C.pi ord hk.le) (C.r (ord + 1) hk) K) :
    c ∈ ℓ.largeCubes ord hk.le ↔ c ∈ ℓ'.largeCubes ord hk.le :=
  h.mem_largeCubes_iff ((sites_subset_unionSites_iff (C.pi_side_dvd_r_succ hk)).2 (mem_refine.1 hc))

/-- **The region `Z'_n` of a glued label**: a label which agrees with `ℓ₁` in `K` and with `ℓ₂`
outside has the glued region of large fields, if the regions of `ℓ₁` and `ℓ₂` have no cube about the
boundary of `K`. -/
theorem Zp_eq_glueOn (h₁ : ℓ.AgreeIn ℓ₁ ((C.r (ord + 1) hk).unionSites K))
    (h₂ : ℓ.AgreeIn ℓ₂ ((C.r (ord + 1) hk).unionSites Kᶜ))
    (hK₁ : HasFreeCollar K (ℓ₁.Zp hk)) (hK₂ : HasFreeCollar K (ℓ₂.Zp hk)) :
    ℓ.Zp hk = glueOn K (ℓ₁.Zp hk) (ℓ₂.Zp hk) := by
  have h : ℓ.largeCubes ord hk.le = glueOn (refine (C.pi ord hk.le) (C.r (ord + 1) hk) K)
      (ℓ₁.largeCubes ord hk.le) (ℓ₂.largeCubes ord hk.le) :=
    eq_glueOn (fun c hc ↦ mem_largeCubes_iff_of_agreeIn h₁ hc) fun c hc ↦
      mem_largeCubes_iff_of_agreeIn h₂ (by rwa [refine_compl, mem_compl])
  rw [Zp, h]
  exact HasFreeCollar.meet_glue (C.pi_side_dvd_r_succ hk) hK₁ hK₂

namespace StepTermIndex

/-- `Λ_{n+1} ⊆ Ω_{n+1}^{∼-2}` for every index. -/
theorem enlargeIter_two_compl_region_subset (q : ℓ.StepTermIndex hk) :
    enlargeIter 2 (q.region : Finset (C.r (ord + 1) hk).Idx)ᶜ ⊆ q.newΛᶜ :=
  (CubeSystem.subset_compl_of_mem_cascadeRegions q.newΛ_mem_cascadeRegions).1

/-- **The glued index of a step** (Core, `lem:step-gluing`): for a label which agrees with `ℓ₁` in
`K` and with `ℓ₂` outside, and two indices whose regions `Λ` contain the cubes about the boundary of
`K`, the sets which equal those of the first index in `K` and those of the second outside form an
index. -/
theorem exists_glueOn (h₁ : ℓ.AgreeIn ℓ₁ ((C.r (ord + 1) hk).unionSites K))
    (h₂ : ℓ.AgreeIn ℓ₂ ((C.r (ord + 1) hk).unionSites Kᶜ)) (q₁ : ℓ₁.StepTermIndex hk)
    (q₂ : ℓ₂.StepTermIndex hk) (hK₁ : HasFreeCollar K q₁.newΛᶜ) (hK₂ : HasFreeCollar K q₂.newΛᶜ) :
    ∃ q : ℓ.StepTermIndex hk,
      (q.region : Finset (C.r (ord + 1) hk).Idx) = glueOn K q₁.region q₂.region ∧
      q.R = glueOn (refine (C.s (ord + 1) hk) (C.r (ord + 1) hk) K) q₁.R q₂.R ∧
      q.newΛ = glueOn K q₁.newΛ q₂.newΛ := by
  have hΩ₁ := hK₁.mono q₁.enlargeIter_two_compl_region_subset
  have hΩ₂ := hK₂.mono q₂.enlargeIter_two_compl_region_subset
  have hZ : ∀ {ℓ : Label C ord} (q : ℓ.StepTermIndex hk),
      ℓ.Zp hk ⊆ (q.region : Finset (C.r (ord + 1) hk).Idx)ᶜ := fun q ↦
    (subset_enlargeIter 8 _).trans (enlargeIter_eight_Zp_subset_compl q.region.2)
  have hΩ : glueOn K (q₁.region : Finset (C.r (ord + 1) hk).Idx) q₂.region ∈ ℓ.newRegions hk :=
    glue_mem_newRegions
      (Zp_eq_glueOn h₁ h₂ (hΩ₁.mono ((hZ q₁).trans (subset_enlargeIter 2 _)))
        (hΩ₂.mono ((hZ q₂).trans (subset_enlargeIter 2 _))))
      q₁.region.2 q₂.region.2 (hΩ₁.mono (subset_enlargeIter 2 _))
      (hΩ₂.mono (subset_enlargeIter 2 _))
  have hR := CubeSystem.glue_subset_innerCubes q₁.R_subset q₂.R_subset
    (hΩ₁.mono (enlargeIter_mono_left one_le_two _)) (hΩ₂.mono (enlargeIter_mono_left one_le_two _))
  exact ⟨⟨⟨_, hΩ⟩, ⟨_, mem_powerset.2 hR⟩, ⟨_, CubeSystem.glue_mem_cascadeRegions
    q₁.newΛ_mem_cascadeRegions q₂.newΛ_mem_cascadeRegions hK₁ hK₂⟩⟩, rfl, rfl, rfl⟩

end StepTermIndex

end Label

/-! ### The indexing of the density after a step -/

namespace Density

variable {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {C : CubeSystem} {n : ℕ}

/-- **The marks of a step** (Core, `def:local-density`) among the marks `A` with the trivial mark
`a₀`: whether a cube of `𝗌_{n+1}` lies in `Ω_{n+1}`, in `𝖱`, and in `Λ_{n+1}`; the trivial mark is
that of a cube which lies in `Ω_{n+1}` and in `Λ_{n+1}` and not in `𝖱`. -/
structure StepMarks (A : Type) (a₀ : A) where
  /-- The mark of the answers to `□ ⊆ Ω_{n+1}`, `□ ∈ 𝖱`, `□ ⊆ Λ_{n+1}`. -/
  mark : Bool × Bool × Bool ↪ A
  /-- The trivial mark. -/
  mark_trivial : mark (true, false, true) = a₀

end Density

namespace Label.StepTermIndex

variable {C : CubeSystem} {n : ℕ} {hk : n < C.k} {ℓ : Label C n} {A : Type} {a₀ : A}
  (p : ℓ.StepTermIndex hk) (m : Density.StepMarks A a₀) (𝔥 : C.HistorySlot n hk.le → A)

/-- **The index of the term after a step** (Core, `def:local-density`) which the term with the index
`𝔥` and the sets `Ω_{n+1}`, `𝖱`, `Λ_{n+1}` give: `𝔥` at the cubes of `𝗌_i`, `i ≤ n`, and the marks
of the step at those of `𝗌_{n+1}`. -/
def index : C.HistorySlot (n + 1) hk → A := fun q ↦
  Fin.lastCases (motive := fun i : Fin (n + 1) ↦
      (C.s ((i : ℕ) + 1) (by have := i.isLt; omega)).Idx → A)
    (fun b ↦ m.mark (p.answers b)) (fun i b ↦ 𝔥 ⟨i, b⟩) q.1 q.2

@[simp]
theorem index_castSucc (q : C.HistorySlot n hk.le) : p.index m 𝔥 q.castSucc = 𝔥 q := by
  simp [index, CubeSystem.HistorySlot.castSucc]

@[simp]
theorem index_last (b : (C.s (n + 1) hk).Idx) :
    p.index m 𝔥 (.last hk b) = m.mark (p.answers b) := by
  simp [index, CubeSystem.HistorySlot.last]

end Label.StepTermIndex

namespace Density

variable {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {C : CubeSystem} {n : ℕ}

namespace HistoryIndexing

variable {ϱ : Density C G n} {hk : n < C.k} {A : Type}

variable (I : ϱ.HistoryIndexing hk.le A) (m : StepMarks A I.trivialMark)

section StepIndex

omit [CompactSpace G.carrier] [NeZero N]

/-- The index of the term `(t, Ω_{n+1}, 𝖱, Λ_{n+1})` of `T ϱ_n`. -/
def stepIndex (t : ϱ.Index) (p : (ϱ.term t).label.StepTermIndex hk) :
    C.HistorySlot (n + 1) hk → A := p.index m (I.index t)

@[simp]
theorem stepIndex_castSucc (t : ϱ.Index) (p : (ϱ.term t).label.StepTermIndex hk)
    (q : C.HistorySlot n hk.le) : I.stepIndex m t p q.castSucc = I.index t q :=
  p.index_castSucc m _ q

@[simp]
theorem stepIndex_last (t : ϱ.Index) (p : (ϱ.term t).label.StepTermIndex hk)
    (b : (C.s (n + 1) hk).Idx) : I.stepIndex m t p (.last hk b) = m.mark (p.answers b) :=
  p.index_last m _ b

/-- Two new indices agree at a cube of `𝗌_{n+1}` iff the three sets agree there. -/
theorem stepIndex_last_eq_iff {t t' : ϱ.Index} {p : (ϱ.term t).label.StepTermIndex hk}
    {p' : (ϱ.term t').label.StepTermIndex hk} {b : (C.s (n + 1) hk).Idx} :
    I.stepIndex m t p (.last hk b) = I.stepIndex m t' p' (.last hk b) ↔
      (parent (C.s (n + 1) hk) (C.r (n + 1) hk) b ∈ (p.region : Finset (C.r (n + 1) hk).Idx) ↔
        parent (C.s (n + 1) hk) (C.r (n + 1) hk) b ∈ (p'.region : Finset (C.r (n + 1) hk).Idx)) ∧
      (b ∈ p.R ↔ b ∈ p'.R) ∧ (parent (C.s (n + 1) hk) (C.r (n + 1) hk) b ∈ p.newΛ ↔
        parent (C.s (n + 1) hk) (C.r (n + 1) hk) b ∈ p'.newΛ) := by
  rw [stepIndex_last, stepIndex_last, m.mark.injective.eq_iff]
  simp only [Label.StepTermIndex.answers, Prod.mk.injEq, decide_eq_decide]

end StepIndex

end HistoryIndexing

end Density

end WilsonLoop

end CoreLean
