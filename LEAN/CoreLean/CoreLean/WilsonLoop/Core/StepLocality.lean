module

public import CoreLean.WilsonLoop.Core.CubeRadii
public import CoreLean.WilsonLoop.Core.CubeUnionTwoGrids
public import CoreLean.WilsonLoop.Core.DensityStep
public import CoreLean.WilsonLoop.Core.LocalDensity
public import CoreLean.WilsonLoop.Core.StepGluing

/-!
# The density after a step is indexed by histories and local

`lem:step-gluing` and `prop:step-locality` (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`).

A density `ϱ_n` whose terms are indexed by histories (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:local-density`) gives an indexing of the terms of
`T ϱ_n`: the index of the old term, and at the cubes of `𝗌_{n+1}` the marks of the step, whether the
cube lies in `Ω_{n+1}`, in `𝖱`, and in `Λ_{n+1}`.

## Main definitions

* `CoreLean.WilsonLoop.Density.StepMarks`: the marks of a step among the marks of the indices.
* `CoreLean.WilsonLoop.Density.HistoryIndexing.step`: the indexing of `T ϱ_n`.
* `CoreLean.WilsonLoop.CubeSystem.stepWidth`: the width `max {⌈c ρ_n⌉, 10} + 2` of
  `prop:step-locality`.
* `CoreLean.WilsonLoop.operationWidth`: the width `max {3c + 3, 101}` after an operation.

## Main statements

* `CubeSystem.stepWidth_of_R_eq`, `stepWidth_of_R_eq_mul`, `stepWidth_le_of_R_eq`: the widths after
  an ordinary and after a rare step, the widths of the operation of a run (`RunNumbers.width`).
* `CubeSystem.width_le`: the widths of the densities of the construction are at most `312`, and
  those of the fresh densities at most `103`, and `31` after an ordinary step;
  `CubeSystem.le_stepWidth_of_R_eq_mul`, `CubeSystem.stepWidth_le_stepWidth_succ`: at a rare step
  the width of the fresh density does not decrease.
* `HistoryIndexing.glues_step`: `lem:step-gluing`, (G₀) for `T ϱ_n`.
* `HistoryIndexing.labelsLocal_step`: the clause of (L) on the labels
  (`HistoryIndexing.LabelsLocal`) for `T ϱ_n`.
* `HistoryIndexing.labelsLocal_initialIndexing`: the clause for `ϱ₀`.
* `HistoryIndexing.glues_and_labelsLocal_step`, `IsLocal.glues_and_labelsLocal_step`: the two, with
  the width of `prop:step-locality`.

## Implementation notes

* **`lem:step-gluing` reads the labels.**  The Core states the lemma with (G₀) for `ϱ_n` only; its
  proof uses that the region of large fields of the glued term equals that of the first term in `K`
  and that of the second outside.  An indexing which satisfies (G₀) alone does not give this: the
  label is a function of the whole index.  The clause of (L) on the sets of the labels, with a width
  `c`, gives it, and holds in `prop:step-locality`; it is a hypothesis here.
* **The parts of (L) which are missing.**  `prop:step-locality` is stated for (G₀) and for the
  clause of (L) on the sets of the labels.  The other clauses (measures of the components,
  `𝐑`-terms, boundary and relic terms, `Ẽ`) read the action and the measures of the new terms: the
  condition (L) of `def:local-density` is partial in the library, and the action of a new term is
  still that of the old one.
* **The width in `lem:step-gluing`.**  The Core asks `c' ≥ max {c, 10}`, but `prop:step-locality`
  uses the lemma with `c' = max {⌈c ρ_n⌉, 10} + 2`, which is less than `c` for `ρ_n = 1/L` and a
  large `c`.  What the proof needs is that the collar of `c'` layers of cubes of `𝗋_{n+1}` contains
  the collar of `c` layers of cubes of `𝗋_n`, which is `c' ≥ ⌈c ρ_n⌉`: so it is stated here.
  This and the hypothesis on the labels are filed as `MathePhysics/4D_Wilson_Loop_RG#48`.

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
  {c : DensityConstants C G} (σ : ϱ.StepData c hk)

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

/-- **The indexing of the density after a step** (Core, `lem:step-gluing`, `def:local-density`): the
index of the term of `T ϱ_n` formed from the term `t` with `Ω_{n+1}`, `𝖱` and `Λ_{n+1}` is the index
of `t` at the cubes of `𝗌_i`, `i ≤ n`, and the marks of the step at those of `𝗌_{n+1}`. -/
def step : (ϱ.step σ).HistoryIndexing hk A where
  trivialMark := I.trivialMark
  index p := I.stepIndex m p.1 p.2
  injective_index := by
    rintro ⟨t, p⟩ ⟨t', p'⟩ h
    have hq := fun q ↦ congrFun h q
    obtain ⟨h₁, h₂⟩ := CubeSystem.HistorySlot.forall_succ_iff.1 hq
    obtain rfl : t = t' := I.injective_index (funext fun q ↦ by simpa using h₁ q)
    have h₂ := fun b ↦ (I.stepIndex_last_eq_iff m).1 (h₂ b)
    have hs := C.s_side_dvd_r hk
    refine congrArg _ (Label.StepTermIndex.ext (refine_injective hs ?_) (Finset.ext fun b ↦
      (h₂ b).2.1) (refine_injective hs ?_)) <;> ext b <;> rw [mem_refine, mem_refine]
    exacts [(h₂ b).1, (h₂ b).2.2]

@[simp]
theorem trivialMark_step : (I.step m σ).trivialMark = I.trivialMark := rfl

theorem index_step (t : ϱ.Index) (p : (ϱ.term t).label.StepTermIndex hk) :
    (I.step m σ).index ⟨t, p⟩ = I.stepIndex m t p := rfl

variable {I}

/-- The refinement to `𝗋_n` of a union of cubes of `𝗋_{n+1}`. -/
local notation "rn" => refine (C.r n hk.le) (C.r (n + 1) hk)

/-- An enlargement in the grid `𝗋_n` of a union of cubes of `𝗋_{n+1}` lies in one of `𝗋_{n+1}`. -/
private theorem enlarge_subset {w w' : ℕ} (hw : ⌈(w : ℝ) * C.sideRatio n⌉₊ ≤ w')
    (K : Finset (C.r (n + 1) hk).Idx) :
    (C.r n hk.le).unionSites (enlargeIter w (rn K)) ⊆
      (C.r (n + 1) hk).unionSites (enlargeIter w' K) :=
  unionSites_enlargeIter_refine_subset (C.r_side_dvd_r_of_le n.le_succ hk)
    ((C.mul_side_le_ceil_mul_side hk w).trans (Nat.mul_le_mul_right _ hw)) K

omit [CompactSpace G.carrier] [NeZero N] in
/-- The label of a term whose index is that of `t₁` in `K` and trivial on the collar outside agrees
with the label of `t₁` in `K`. -/
private theorem agreeIn_of_agree {w w' : ℕ} (hL : I.LabelsLocal w)
    (hw : ⌈(w : ℝ) * C.sideRatio n⌉₊ ≤ w') {K : Finset (C.r (n + 1) hk).Idx} {t t₁ : ϱ.Index}
    (hin : ∀ q : C.HistorySlot n hk.le, q.sites ⊆ (C.r (n + 1) hk).unionSites K →
      I.index t q = I.index t₁ q)
    (hout : ∀ q : C.HistorySlot n hk.le,
      q.sites ⊆ (C.r (n + 1) hk).unionSites (enlargeIter w' K \ K) →
        I.index t q = I.trivialMark ∧ I.index t₁ q = I.trivialMark) :
    (ϱ.term t).label.AgreeIn (ϱ.term t₁).label ((C.r (n + 1) hk).unionSites K) := by
  have hK := unionSites_refine (C.r_side_dvd_r_of_le n.le_succ hk) K
  rw [← hK] at hin ⊢
  refine hL.agreeIn hin fun q hq ↦ hout q (hq.trans ?_)
  rw [unionSites_sdiff, unionSites_sdiff, hK]
  exact sdiff_subset_sdiff (enlarge_subset hw K) Subset.rfl

/-- **`lem:step-gluing`** (Core): if the terms of `ϱ_n` are indexed by histories, (G₀) holds with
the width `w ≥ 1` and the sets of the labels are local with the width `w`, then the indices of
`T ϱ_n`, the index of the term of `ϱ_n` with the marks of the step, satisfy (G₀) with every width
`w' ≥ ⌈w ρ_n⌉`, so that the collar of `w'` layers of cubes of `𝗋_{n+1}` contains that of `w` layers
of cubes of `𝗋_n`.  The Core asks `w' ≥ max {w, 10}` (`glues_step_of_le`), and the hypothesis on the
labels, a clause of the condition (L), is used in its proof; see the implementation notes. -/
theorem glues_step {w w' : ℕ} (hG : I.Glues w) (hL : I.LabelsLocal w) (hw1 : 1 ≤ w)
    (hw : ⌈(w : ℝ) * C.sideRatio n⌉₊ ≤ w') : (I.step m σ).Glues w' := by
  classical
  rintro ⟨t₁, p₁⟩ ⟨t₂, p₂⟩ K htriv
  have hw' : 1 ≤ w' := (Nat.one_le_ceil_iff.2 (mul_pos (by exact_mod_cast hw1)
    CubeSystem.sideRatio_pos)).trans hw
  have hdvd := C.r_side_dvd_r_of_le n.le_succ hk
  have hs := C.s_side_dvd_r hk
  simp only [index_step, trivialMark_step] at htriv ⊢
  obtain ⟨hold, hnew⟩ := CubeSystem.HistorySlot.forall_succ_iff.1 htriv
  simp only [stepIndex_castSucc] at hold
  -- the old term with the glued index
  obtain ⟨t, ht⟩ := hG t₁ t₂ (rn K) fun q hq ↦ hold q (hq.trans fun x hx ↦ by
    rw [unionSites_sdiff, mem_sdiff] at hx ⊢
    refine ⟨enlarge_subset hw K hx.1, fun h ↦ hx.2 ?_⟩
    have h' : x ∉ (C.r n hk.le).unionSites (enlargeIter w (rn Kᶜ)) := fun hc ↦ by
      have := enlarge_subset hw Kᶜ hc
      rw [← compl_shrink, unionSites_compl, mem_compl] at this
      exact this h
    rwa [refine_compl, ← compl_shrink, unionSites_compl, mem_compl, not_not] at h')
  rw [unionSites_refine hdvd] at ht
  -- its label agrees with the first one in `K` and with the second one outside
  have hcol : ∀ q : C.HistorySlot n hk.le,
      (q.sites ⊆ (C.r (n + 1) hk).unionSites (enlargeIter w' K \ K) ∨
        q.sites ⊆ (C.r (n + 1) hk).unionSites (enlargeIter w' Kᶜ \ Kᶜ)) →
      I.index t₁ q = I.trivialMark ∧ I.index t₂ q = I.trivialMark := fun q hq ↦ by
    refine hold q (hq.elim (fun h ↦ h.trans (unionSites_mono ?_))
      fun h ↦ h.trans (unionSites_mono ?_))
    · exact sdiff_subset_sdiff Subset.rfl (shrink_subset _ _)
    · intro c hc
      obtain ⟨hc, hcK⟩ := mem_sdiff.1 hc
      rw [← compl_shrink, mem_compl] at hc
      exact mem_sdiff.2 ⟨subset_enlargeIter _ _ (by simpa using hcK), hc⟩
  have htq : ∀ q : C.HistorySlot n hk.le,
      I.index t q = I.trivialMark ∨ I.index t q = I.index t₁ q ∨ I.index t q = I.index t₂ q :=
    fun q ↦ by rw [ht]; dsimp only; split_ifs <;> simp
  have h₁ : (ϱ.term t).label.AgreeIn (ϱ.term t₁).label ((C.r (n + 1) hk).unionSites K) :=
    agreeIn_of_agree hL hw (fun q hq ↦ by rw [ht]; exact ite_eq_left hq) fun q hq ↦ by
      obtain ⟨a, b⟩ := hcol q (.inl hq)
      exact ⟨by rcases htq q with h | h | h <;> simp [h, a, b], a⟩
  have h₂ : (ϱ.term t).label.AgreeIn (ϱ.term t₂).label ((C.r (n + 1) hk).unionSites Kᶜ) :=
    agreeIn_of_agree hL hw (fun q hq ↦ by
      rw [ht]
      refine ite_eq_right ?_
      have hd := q.side_dvd.trans hdvd
      rw [CubeSystem.HistorySlot.sites, sites_subset_unionSites_iff hd] at hq ⊢
      exact mem_compl.1 hq) fun q hq ↦ by
      obtain ⟨a, b⟩ := hcol q (.inr hq)
      exact ⟨by rcases htq q with h | h | h <;> simp [h, a, b], b⟩
  -- the collar lies in the two regions `Λ`
  have hfree : ∀ (t : ϱ.Index) (p : (ϱ.term t).label.StepTermIndex hk),
      (∀ b, (CubeSystem.HistorySlot.last hk b).sites ⊆
        (C.r (n + 1) hk).unionSites (enlargeIter w' K \ shrink w' K) →
          I.stepIndex m t p (.last hk b) = I.trivialMark) → HasFreeCollar K p.newΛᶜ := by
    refine fun t p h ↦ disjoint_right.2 fun Q hQ ↦ ?_
    obtain ⟨b, rfl⟩ := parent_surjective hs Q
    obtain ⟨hb, hb'⟩ := mem_sdiff.1 hQ
    have hb := h b (CubeSystem.HistorySlot.sites_subset_iff.2 (mem_sdiff.2
      ⟨enlargeIter_mono_left hw' K hb, fun h ↦ hb' (shrink_anti_left hw' K h)⟩))
    rw [stepIndex_last] at hb
    simpa using (Prod.mk.inj (Prod.mk.inj (m.mark.injective (hb.trans m.mark_trivial.symm))).2).2
  obtain ⟨p, hΩ, hR, hΛ⟩ := Label.StepTermIndex.exists_glueOn h₁ h₂ p₁ p₂
    (hfree t₁ p₁ fun b hb ↦ (hnew b hb).1) (hfree t₂ p₂ fun b hb ↦ (hnew b hb).2)
  refine ⟨⟨t, p⟩, funext (CubeSystem.HistorySlot.forall_succ_iff.2 ⟨fun q ↦ ?_, fun b ↦ ?_⟩)⟩
  · rw [index_step, stepIndex_castSucc, stepIndex_castSucc, stepIndex_castSucc, ht]
    rfl
  · have hiff : (CubeSystem.HistorySlot.last hk b).sites ⊆ (C.r (n + 1) hk).unionSites K ↔
        parent (C.s (n + 1) hk) (C.r (n + 1) hk) b ∈ K := CubeSystem.HistorySlot.sites_subset_iff
    rw [index_step]
    by_cases hb : parent (C.s (n + 1) hk) (C.r (n + 1) hk) b ∈ K
    · rw [ite_eq_left (hiff.2 hb), stepIndex_last_eq_iff, hΩ, hR, hΛ, mem_glueOn_of_mem hb,
        mem_glueOn_of_mem hb, mem_glueOn_of_mem (mem_refine.2 hb)]
      simp
    · rw [ite_eq_right (mt hiff.1 hb), stepIndex_last_eq_iff, hΩ, hR, hΛ, mem_glueOn_of_notMem hb,
        mem_glueOn_of_notMem hb, mem_glueOn_of_notMem (mt mem_refine.1 hb)]
      simp

/-- **`lem:step-gluing`** (Core) for the widths `w' ≥ w`.  The Core asks `w' ≥ max {w, 10}`; the
bound `10` is not needed, since the regions of the step are glued along one layer of cubes of
`𝗋_{n+1}` on either side of the boundary of `K` (`Cubes.HasFreeCollar`). -/
theorem glues_step_of_le {w w' : ℕ} (hG : I.Glues w) (hL : I.LabelsLocal w) (hw1 : 1 ≤ w)
    (hw : w ≤ w') : (I.step m σ).Glues w' :=
  glues_step m σ hG hL hw1 ((C.ceil_mul_sideRatio_le hk w).trans hw)

/-! ### The labels after a step -/

/-- **The sets of the labels after a step are local** (Core, `prop:step-locality`, the clause of the
condition (L) on the sets of the labels): if the clause holds for `ϱ_n` with the width `w ≥ 1`, it
holds for `T ϱ_n` with the width `max {⌈w ρ_n⌉, 10} + 2`. -/
theorem labelsLocal_step {w : ℕ} (hL : I.LabelsLocal w) (hw : 1 ≤ w) :
    (I.step m σ).LabelsLocal (C.stepWidth n w) := by
  rintro K ⟨t, p⟩ ⟨t', p'⟩ h
  have hs := C.s_side_dvd_r hk
  set q := ⌈(w : ℝ) * C.sideRatio n⌉₊ with hqdef
  set w' := C.stepWidth n w with hw'
  have hqw : q + 2 ≤ w' := by
    rw [hw', CubeSystem.stepWidth]
    exact Nat.add_le_add_right (le_max_left _ _) 2
  obtain ⟨h₁, h₂⟩ := CubeSystem.HistorySlot.forall_succ_iff
    (p := fun q ↦ q.sites ⊆ (C.r (n + 1) hk).unionSites (enlargeIter w' K) →
      I.stepIndex m t p q = I.stepIndex m t' p' q) |>.1 fun q hq ↦ h (Set.mem_ofPred.2 hq)
  -- the old sets
  have hdvd := C.r_side_dvd_r_of_le n.le_succ hk
  have hq1 : 1 ≤ q :=
    Nat.one_le_ceil_iff.2 (mul_pos (by exact_mod_cast hw) CubeSystem.sideRatio_pos)
  have hup := enlarge_subset (hk := hk) (w := w) le_rfl (enlargeIter (w' - q) K)
  have hlow := unionSites_enlargeIter_subset_refine hdvd (C.ceil_sub_one_mul_side_le hk w)
    (enlargeIter (w' - q) K)
  have hold : (ϱ.term t).label.AgreeIn (ϱ.term t').label
      ((C.r (n + 1) hk).unionSites (enlargeIter (w' - 1) K)) := by
    refine (hL _ t t' fun b hb ↦ ?_).mono ((unionSites_mono ?_).trans hlow)
    · have := h₁ b ((Set.mem_ofPred.1 hb).trans (hup.trans (unionSites_mono ?_)))
      · simpa using this
      · rw [enlargeIter_enlargeIter, ← hqdef, Nat.sub_add_cancel (by omega)]
    · rw [enlargeIter_enlargeIter, ← hqdef]
      exact enlargeIter_mono_left (by omega) K
  -- the sets of the step agree in `K^{∼w'}`
  have hnew := fun b (hb : parent (C.s (n + 1) hk) (C.r (n + 1) hk) b ∈ enlargeIter w' K) ↦
    (I.stepIndex_last_eq_iff m).1 (h₂ b (CubeSystem.HistorySlot.sites_subset_iff.2 hb))
  have hΩ : ∀ Q ∈ enlargeIter w' K, (Q ∈ (p.region : Finset (C.r (n + 1) hk).Idx) ↔
      Q ∈ (p'.region : Finset (C.r (n + 1) hk).Idx)) := fun Q hQ ↦ by
    obtain ⟨b, rfl⟩ := parent_surjective hs Q
    exact (hnew b hQ).1
  have hΛ : ∀ Q ∈ enlargeIter w' K, (Q ∈ p.newΛ ↔ Q ∈ p'.newΛ) := fun Q hQ ↦ by
    obtain ⟨b, rfl⟩ := parent_surjective hs Q
    exact (hnew b hQ).2.2
  have hR : ∀ b, parent (C.s (n + 1) hk) (C.r (n + 1) hk) b ∈ enlargeIter w' K →
      (b ∈ p.R ↔ b ∈ p'.R) := fun b hb ↦ (hnew b hb).2.1
  have hsub : enlargeIter (w' - 1) K ⊆ enlargeIter w' K := enlargeIter_mono_left (by omega) K
  have hshrink : ∀ Q ∈ enlargeIter (w' - 1) K,
      (Q ∈ shrink 1 (p.region : Finset (C.r (n + 1) hk).Idx) ↔
        Q ∈ shrink 1 (p'.region : Finset (C.r (n + 1) hk).Idx)) := fun Q hQ ↦ by
    rw [mem_shrink, mem_shrink]
    refine forall₂_congr fun Q' hQ' ↦ hΩ Q' ?_
    rw [show w' = w' - 1 + 1 by omega, enlargeIter_succ]
    exact mem_enlarge.2 ⟨Q, hQ, hQ'⟩
  intro j
  rw [label_term_step, label_term_step]
  by_cases hj : j = n + 1
  · subst hj
    simp only [Label.step_Ω_succ, Label.step_Λ_succ, Label.step_S_succ, Label.StepChoice.newS,
      Label.StepTermIndex.newΛ_choice, Label.StepTermIndex.R_choice,
      Label.StepChoice.ofCascade_region]
    refine ⟨?_, ?_, ?_⟩ <;> ext x <;>
      simp only [mem_inter, mem_unionSites, mem_union, mem_sdiff] <;>
      refine and_congr_left fun hx ↦ ?_
    · exact hΩ _ (hsub hx)
    · exact hΛ _ (hsub hx)
    · rw [hΩ _ (hsub hx), hshrink _ hx, hR _ (by rw [parent_cubeOf hs]; exact hsub hx)]
  · rw [Label.step_Ω_of_ne _ _ hj, Label.step_Ω_of_ne _ _ hj, Label.step_Λ_of_ne _ _ hj,
      Label.step_Λ_of_ne _ _ hj]
    have hS : ∀ {t : ϱ.Index} (p : (ϱ.term t).label.StepTermIndex hk),
        ((ϱ.term t).label.step p.choice (σ.setting t).hLR).S j = (ϱ.term t).label.S j :=
      fun p ↦ Function.update_of_ne hj ..
    rw [hS, hS]
    exact hold j

/-- **`prop:step-locality`** (Core), for the condition (G₀) and the clause of the condition (L) on
the sets of the labels: if they hold for `ϱ_n` with the width `w ≥ 1`, they hold for `T ϱ_n`,
indexed as in `lem:step-gluing`, with the width `max {⌈w ρ_n⌉, 10} + 2`. -/
theorem glues_and_labelsLocal_step {w : ℕ} (hG : I.Glues w) (hL : I.LabelsLocal w) (hw : 1 ≤ w) :
    (I.step m σ).Glues (C.stepWidth n w) ∧ (I.step m σ).LabelsLocal (C.stepWidth n w) :=
  ⟨glues_step m σ hG hL hw ((le_max_left _ _).trans (Nat.le_add_right _ 2)),
    labelsLocal_step m σ hL hw⟩

/-- **`prop:step-locality`** (Core) from the locality of `ϱ_n` (`IsLocal`), for the same two
conditions on `T ϱ_n`; the other clauses of (L) for `T ϱ_n` are not proved here. -/
theorem IsLocal.glues_and_labelsLocal_step {c' : DensityConstants C G}
    {f : ∀ t, (ϱ.term t).ComponentForm} {w : ℕ} (h : I.IsLocal c' f w) :
    (I.step m σ).Glues (C.stepWidth n w) ∧ (I.step m σ).LabelsLocal (C.stepWidth n w) :=
  HistoryIndexing.glues_and_labelsLocal_step m σ h.2.2 h.2.1.labelsLocal h.1

omit [NeZero N] in
/-- The sets of the label of `ϱ₀`, which has one term, are local with every width; with
`Density.glues_initialIndexing` this is the start of the induction over the orders. -/
theorem labelsLocal_initialIndexing (g : ℕ → ℝ) (A : Type) (a : A) (w : ℕ) :
    (initialIndexing (C := C) (G := G) g A a).LabelsLocal w :=
  fun _ _ _ _ ↦ Label.AgreeIn.refl _ _

end HistoryIndexing

end Density

end WilsonLoop

end CoreLean
