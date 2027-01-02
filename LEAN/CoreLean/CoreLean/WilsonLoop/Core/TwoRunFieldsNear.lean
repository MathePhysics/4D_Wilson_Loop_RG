module

public import CoreLean.WilsonLoop.Core.FieldBlockInterpolation
public import CoreLean.WilsonLoop.Core.SourceMapBounds
public import CoreLean.WilsonLoop.Core.TwoRunWalkSetting
import CoreLean.WilsonLoop.Core.FirstRemainderLocal
import CoreLean.WilsonLoop.Core.RegularAverageField

/-!
# A field of run B near a site of run A

The block norms of `Q₁u` and `Q'₁u` at a point `y` of run A are bounded from the block norms of `u`
at the points of run B near `y` (Supplement `lem:two-run-calculus`, the constant `C_Π`).  This file
has what the two bounds share: the pointwise bounds of a field near a site from its block norms, and
the data of a gauge field and a field near `y` with their consequences.

## Main definitions

* `SeqDom.IsLocalShift.IsNearData`: the torus setting, a gauge field of run B with small plaquettes
  near a site of run A, and a field with `k` components whose block norms near it are at most `M`.

## Main statements

* `SeqDom.IsFull.norm_apply_le_of_blockNorm`, `SeqDom.IsFull.norm_Dfw_le_of_blockNorm`,
  `SeqDom.IsFull.norm_Ad_Dfw_sub_le_of_blockNorm`: the values, the covariant differences and their
  Hölder quotients near a site, from the block norms.
* `SeqDom.IsLocalShift.IsNearData.of_dist_le`: the data from bounds within `2a_n` and `3a_n`.
* `SeqDom.IsLocalShift.IsNearData.holderBoundOn`: the Hölder quotients on run B near `y`.
* `SeqDom.IsLocalShift.IsNearData.norm_Ad_sub_cast_le`: the Hölder quotients on `Δ̃(y)` of run A
  from a Hölder bound on the lattice of one step.

## Implementation notes

* The bounds of Supplement `lem:regular-averages`(ii) are used on boxes of sites of the size `a_n`,
  and not on the domains of `IsRegularAverageSetting`: those are unions of cubes of the side
  `M_w a_n`, and the block norm at `y` may use the field within `3a_n` of `y` only.
* The pairs of sites of `Δ̃(y)` are at most `8a_n` apart in `|·|₁`, so the Hölder quotients are
  compared at the scale `8a_n`; pairs beyond `a_n` are bounded by the two values on run B, where the
  configuration is a gauge field on the whole torus.

## References

Supplement `lem:two-run-calculus`, `lem:regular-averages`. Core `def:block-bounds`(ii),
`eq:local-holder-norm`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator Pointwise

noncomputable section

namespace CoreLean

open Lattices SeqDom SequenceAverages WalkLocal WalkFamilies Transports Blocks LatticePaths
  WilsonLoop MultiscaleAverages BlockHolonomies

variable {N : ℕ}

/-! ### Boxes of pairs -/

/-- The box of cells of a pair of sites within `r` of `y` lies within `r + 2` of `y`, if the cells
have offsets in `[0, 2]` and the torus is large (Core `def:local-divergence-form`). -/
theorem WilsonLoop.dinf_ofs_le_of_mem_boxHull {n : ℕ} [NeZero n] {y x x' : Site n} {r : ℕ}
    (hn : 4 * r < n) (hx : dinf x y ≤ r) (hx' : dinf x' y ≤ r) {cell : Set (Fin 4 → ℤ)}
    (hcell : ∀ o ∈ cell, ∀ ν, o ν ∈ Set.Icc 0 2) {z : Fin 4 → ℤ}
    (hz : z ∈ boxHull (cell ∪ (displacement x x' +ᵥ cell))) : dinf (ofs x z) y ≤ r + 2 := by
  set p := displacement y x with hp
  set p' := displacement y x' with hp'
  have hpν (ν : Fin 4) : (p ν).natAbs ≤ r := (natAbs_displacement y x ν).trans_le
    ((cd_le_dinf y x ν).trans ((dinf_comm _ _).trans_le hx))
  have hpν' (ν : Fin 4) : (p' ν).natAbs ≤ r := (natAbs_displacement y x' ν).trans_le
    ((cd_le_dinf y x' ν).trans ((dinf_comm _ _).trans_le hx'))
  have hxp : x = ofs y p := (ofs_displacement y x).symm
  have hd : displacement x x' = p' - p := by
    have e : x' = ofs x (p' - p) := by
      conv_lhs => rw [← ofs_displacement y x']
      rw [hxp, ofs_ofs, add_sub_cancel]
    rw [e]
    refine displacement_ofs x fun ν ↦ ?_
    have := hpν ν
    have := hpν' ν
    change 2 * |p' ν - p ν| < _
    rcases abs_cases (p' ν - p ν) with h | h <;> omega
  rw [hxp, ofs_ofs]
  refine GridMaps.dinf_ofs_self_le y fun ν ↦ ?_
  have hb (o : Fin 4 → ℤ) (ho : o ∈ cell ∪ (displacement x x' +ᵥ cell)) :
      -(r : ℤ) ≤ p ν + o ν ∧ p ν + o ν ≤ r + 2 := by
    have := hpν ν
    have := hpν' ν
    rcases ho with ho | ⟨o, ho, rfl⟩
    · have := hcell o ho ν
      rw [Set.mem_Icc] at this
      omega
    · have := hcell o ho ν
      rw [Set.mem_Icc] at this
      have e : displacement x x' ν = p' ν - p ν := congrFun hd ν
      change -(r : ℤ) ≤ p ν + (displacement x x' ν + o ν) ∧
        p ν + (displacement x x' ν + o ν) ≤ r + 2
      omega
  obtain ⟨o, ho, o', ho', h₁, h₂⟩ := hz ν
  have := hb o ho
  have := hb o' ho'
  rw [Pi.add_apply, abs_le]
  push_cast
  omega

/-! ### The data of a field near a point -/

namespace Lattices.SeqDom.IsFull

variable {S : SeqDom} {n : ℕ} [NeZero N] {k : ℕ} {U : Config N (SequenceAverages.N0 S)}
  {β M : ℝ} {y : Site (SequenceAverages.N0 S)} {ρ : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)

/-- The block of a site near `y` is near `y`. -/
private theorem dinf_blockPoint_le (h : S.IsFull n) {x : Fine} (hx : dinf x y ≤ ρ) :
    dinf (blockPoint x).1 y ≤ ρ + S.L ^ n := by
  have h₁ := h.two_mul_dinf_blockPoint_lt x
  have h₂ := dinf_triangle (blockPoint x).1 x y
  rw [dinf_comm] at h₁
  omega

/-- **The values of a field near a point, from its block norms** (Supplement
`lem:two-run-calculus`). -/
theorem norm_apply_le_of_blockNorm (h : S.IsFull n) {u : Fin k → Fine → Mat}
    (hM : ∀ z : Bp S, dinf z.1 y ≤ ρ + S.L ^ n → retainedBlockNorm U β (.field k) u z ≤ M)
    {x : Fine} (hx : dinf x y ≤ ρ) (i : Fin k) : ‖u i x‖ ≤ a0 S * (S.L : ℝ) ^ n * M := by
  refine ((norm_le_pi_norm (fun i ↦ u i x) i).trans
    (norm_le_retainedBlockNorm_field U β u (mem_blockOf_blockPoint x))).trans ?_
  rw [h.aB_eq]
  have := a0_pos S
  exact mul_le_mul_of_nonneg_left (hM _ (h.dinf_blockPoint_le hx)) (by positivity)

/-- **The covariant differences of a field near a point, from its block norms** (Supplement
`lem:two-run-calculus`). -/
theorem norm_Dfw_le_of_blockNorm (h : S.IsFull n) {u : Fin k → Fine → Mat}
    (hM : ∀ z : Bp S, dinf z.1 y ≤ ρ + S.L ^ n → retainedBlockNorm U β (.field k) u z ≤ M)
    {x : Fine} (hx : dinf x y ≤ ρ) (i : Fin k) (μ : Fin 4) :
    ‖Dfw (a0 S : ℂ) U μ (u i) x‖ ≤ M :=
  (norm_Dfw_le_retainedBlockNorm_field (mem_blockOf_blockPoint x) i μ).trans
    (hM _ (h.dinf_blockPoint_le hx))

/-- **The Hölder quotients of a field near a point, from its block norms** (Supplement
`lem:two-run-calculus`), for all pairs of sites near the point and not only those of one enlarged
block: a pair at a distance of at least `Lⁿ` is bounded by the two values. -/
theorem norm_Ad_Dfw_sub_le_of_blockNorm (h : S.IsFull n) (hU : U.IsGaugeField) (hβ : 0 ≤ β)
    {u : Fin k → Fine → Mat}
    (hM : ∀ z : Bp S, dinf z.1 y ≤ ρ + S.L ^ n → retainedBlockNorm U β (.field k) u z ≤ M)
    {x x' : Fine} (hx : dinf x y ≤ ρ) (hx' : dinf x' y ≤ ρ) (hne : x ≠ x')
    {γ : List (Bond (SequenceAverages.N0 S))} (hγ : IsShortest x x' γ) (i : Fin k) (μ : Fin 4) :
    ‖Ad (U.hol γ) (Dfw (a0 S : ℂ) U μ (u i) x') - Dfw (a0 S : ℂ) U μ (u i) x‖ ≤
      2 * M * ((d1 x x' : ℝ) / (S.L : ℝ) ^ n) ^ β := by
  have hL : (0 : ℝ) < (S.L : ℝ) ^ n := by have := S.Lpos; positivity
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans (h.norm_Dfw_le_of_blockNorm hM hx i μ)
  rcases lt_or_ge (d1 x x') (S.L ^ n) with hd | hd
  · obtain ⟨z, hz, hz'⟩ := h.exists_mem_blockTilde ((dinf_le_d1 x x').trans_lt hd)
    have hzy : dinf z.1 y ≤ ρ + S.L ^ n := by
      have h₁ := h.mem_blockTilde_iff.1 hz
      have h₂ := dinf_triangle z.1 x y
      rw [dinf_comm] at h₁
      omega
    refine (norm_Ad_Dfw_sub_le_retainedBlockNorm_field (β := β) (u := u) hz hz' hne hγ i μ).trans ?_
    rw [h.aB_eq]
    exact mul_le_mul_of_nonneg_right ((hM z hzy).trans (by linarith)) (by positivity)
  · have h₁ : 1 ≤ ((d1 x x' : ℝ) / (S.L : ℝ) ^ n) ^ β :=
      Real.one_le_rpow ((one_le_div₀ hL).2 (by exact_mod_cast hd)) hβ
    refine ((norm_sub_le _ _).trans ?_).trans (le_mul_of_one_le_right (by positivity) h₁)
    rw [SupportCont.opNorm_Ad_unitary (hol_isU hU γ)]
    linarith [h.norm_Dfw_le_of_blockNorm hM hx i μ, h.norm_Dfw_le_of_blockNorm hM hx' i μ]

/-- **The oscillation of the covariant differences along one bond near a point, from the block
norms of the field** (Supplement `lem:two-run-calculus`): at most `2M (a_0/a_n)^β`. -/
theorem norm_Ad_Dfw_add_unit_sub_le_of_blockNorm (h : S.IsFull n) (hU : U.IsGaugeField)
    (hβ : 0 ≤ β) {u : Fin k → Fine → Mat}
    (hM : ∀ z : Bp S, dinf z.1 y ≤ ρ + S.L ^ n → retainedBlockNorm U β (.field k) u z ≤ M)
    {x : Fine} (hx : dinf x y + 1 ≤ ρ) (i : Fin k) (μ κ : Fin 4) :
    ‖Ad (U κ x) (Dfw (a0 S : ℂ) U μ (u i) (x + unit _ κ)) - Dfw (a0 S : ℂ) U μ (u i) x‖ ≤
      2 * M * ((S.L : ℝ) ^ n)⁻¹ ^ β := by
  have hγ := isShortest_seg x κ (i := 1)
    (by have := h.two_mul_pow_lt_N0; have := Nat.pow_pos (n := n) S.Lpos; omega)
  rw [one_smul] at hγ
  have hd : d1 x (x + unit _ κ) = 1 := hγ.2.2.symm
  have hne : x ≠ x + unit _ κ := fun e ↦ by rw [← e, d1_self] at hd; omega
  have hx' : dinf (x + unit _ κ) y ≤ ρ := by
    have h₁ := dinf_triangle (x + unit _ κ) x y
    have h₂ := (dinf_le_d1 x (x + unit _ κ)).trans_eq hd
    rw [dinf_comm] at h₂
    omega
  have key := h.norm_Ad_Dfw_sub_le_of_blockNorm hU hβ hM (Nat.le_of_succ_le hx) hx' hne hγ i μ
  have hs : U.hol (seg κ true x 1) = U κ x := by simp [seg, Config.hol, Config.val]
  rwa [hs, hd, Nat.cast_one, one_div] at key

end Lattices.SeqDom.IsFull

/-! ### The data near a site of run A -/

namespace Lattices.SeqDom.IsLocalShift

local notation "Coarse[" A "]" => nn (hS A) (SeqDom.mT A) (SeqDom.k A + 1) 1
local notation "toA[" A "]" => nn_succ_succ (hS A) (SeqDom.mT A) (SeqDom.k A) 0
local notation "avg[" A "]" => Mcfg (hS A) (SeqDom.mT A) (SeqDom.k A + 1) (fun _ ↦ True)
  (fun W ↦ LogM (W : Matrix (Fin N) (Fin N) ℂ)) 0

section

variable {A : SeqDom} (sh : A.IsLocalShift) {n : ℕ}

/-- The data near a site `y` of run A from which the block norms of `Q₁u` and `Q'₁u` at `y` are
bounded (Supplement `lem:two-run-calculus`, `lem:regular-averages`): in the torus setting, a gauge
field whose plaquettes near `y` are at most `ω ≤ (a_{-1}/a_n)²`, and a field with `k` components
whose block norms near `y` are at most `M`. -/
structure IsNearData (G : GaugeGroup N) (n : ℕ) (b ω M : ℝ) {k : ℕ}
    (U : Config N (SequenceAverages.N0 sh.fine)) (u : Fin k → Form0 N (SequenceAverages.N0 sh.fine))
    (y : Site Coarse[A]) : Prop where
  torus : sh.IsTorusStep n
  le_L : 28 ≤ A.L
  nonneg_exp : 0 ≤ b
  exp_le_one : b ≤ 1
  isGField : LatticeKappa.IsGField G U
  nonneg : 0 ≤ ω
  mul_sq_le : ω * ((A.L : ℝ) * (A.L : ℝ) ^ n) ^ 2 ≤ 1
  plaq_le : PlaqBoundHS U
    {z | dinf z (up (hS A) A.mT (A.k + 1) 0 y) ≤ A.L * (A.L ^ n + 7)} ω
  blk_le : ∀ z : Bp sh.fine, dinf z.1 (up (hS A) A.mT (A.k + 1) 0 y) ≤
    A.L * (A.L ^ n + 7) + 1 + sh.fine.L ^ (n + 1) → retainedBlockNorm U b (.field k) u z ≤ M

namespace IsNearData

variable {sh} {G : GaugeGroup N} {b ω M C : ℝ} {k : ℕ}
  {U : Config N (SequenceAverages.N0 sh.fine)}
  {u : Fin k → Form0 N (SequenceAverages.N0 sh.fine)}
  {y : Site (nn (hS A) A.mT (A.k + 1) 1)}

/-- The average of `U` near `y` is regular: the sites of run A within `Lⁿ + 1` of `y` read the sites
of run B within `L(Lⁿ + 7)` of `y`. -/
theorem isRegularAverage (D : IsNearData sh G n b ω M U u y) :
    IsRegularAverage (h := hS A) (m := A.mT) (k := A.k + 1) (j := 0) G U (avg[A] U)
      (siteBox y (A.L ^ n + 1)) (siteBox (up (hS A) A.mT (A.k + 1) 0 y) (A.L * (A.L ^ n + 7)))
      ω where
  isGField := D.isGField
  nonneg := D.nonneg
  plaq_le := D.plaq_le.mono (fun _ hz ↦ mem_siteBox.1 (Finset.mem_coe.1 hz)) le_rfl
  collar z hz x hx := by
    have h₁ := dinf_triangle x (up (hS A) A.mT (A.k + 1) 0 z) (up (hS A) A.mT (A.k + 1) 0 y)
    have h₂ := dinf_up_le (h := hS A) (m := A.mT) A.k.succ_pos z y
    have h₃ := Nat.mul_le_mul_left (2 * hS A + 1) (mem_siteBox.1 hz)
    rw [← L_eq A] at *
    refine mem_siteBox.2 (h₁.trans ((Nat.add_le_add hx (h₂.trans h₃)).trans_eq ?_))
    ring
  avg_eq _ _ _ _ := Mcfg_LogM ..

/-- `1 ≤ Lⁿ`. -/
theorem one_le_pow : (1 : ℝ) ≤ (A.L : ℝ) ^ n :=
  one_le_pow₀ (by exact_mod_cast A.Lpos)

/-- `ω L^{2n} ≤ 1`. -/
theorem mul_pow_mul_pow_le (D : IsNearData sh G n b ω M U u y) :
    ω * (A.L : ℝ) ^ n * (A.L : ℝ) ^ n ≤ 1 := by
  refine le_trans ?_ D.mul_sq_le
  have hL : (1 : ℝ) ≤ (A.L : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast A.Lpos)
  have := D.nonneg
  calc _ = ω * ((A.L : ℝ) ^ n * (A.L : ℝ) ^ n) * 1 := by ring
    _ ≤ ω * ((A.L : ℝ) ^ n * (A.L : ℝ) ^ n) * (A.L : ℝ) ^ 2 := by gcongr
    _ = _ := by ring

/-- `ω Lⁿ ≤ 1`. -/
theorem mul_pow_le (D : IsNearData sh G n b ω M U u y) : ω * (A.L : ℝ) ^ n ≤ 1 :=
  (le_mul_of_one_le_right (mul_nonneg D.nonneg (by positivity)) one_le_pow).trans
    D.mul_pow_mul_pow_le

/-- `ω ≤ 1`. -/
theorem le_one (D : IsNearData sh G n b ω M U u y) : ω ≤ 1 :=
  (le_mul_of_one_le_right D.nonneg one_le_pow).trans D.mul_pow_le

/-- The torus of run B is large against the boxes which the averages read. -/
theorem two_mul_add_two_le (D : IsNearData sh G n b ω M U u y) :
    2 * (6 * ((2 * hS A + 1 : ℕ) : ℤ)) + 2 ≤ nn (hS A) A.mT (A.k + 1) 0 :=
  sh.two_mul_add_two_le_N0 (by
    have := A.one_le_mT; have := D.torus.one_le; have := D.torus.le; omega)

/-- The boxes which the averages read embed in the torus of run B. -/
theorem two_mul_add_two_le_nat (D : IsNearData sh G n b ω M U u y) :
    2 * (6 * (2 * hS A + 1)) + 2 ≤ nn (hS A) A.mT (A.k + 1) 0 := by
  exact_mod_cast D.two_mul_add_two_le

/-- The torus of run A is large against the pairs of sites of `Δ̃(y)`. -/
theorem four_mul_lt (D : IsNearData sh G n b ω M U u y) :
    4 * (8 * A.L ^ n) < Coarse[A] := by
  have h₁ : A.L * A.L ^ n ≤ A.L ^ (A.mT + A.k) := by
    rw [← pow_succ']
    exact Nat.pow_le_pow_right A.Lpos (by have := A.one_le_mT; have := D.torus.le; omega)
  have h₂ : Coarse[A] = 2 * A.L ^ (A.mT + A.k) :=
    (nn_succ_succ (hS A) A.mT A.k 0).trans (SequenceAverages.N0_eq A)
  have h₃ := Nat.mul_le_mul_right (A.L ^ n) D.le_L
  have h₄ : 0 < A.L ^ n := Nat.pow_pos A.Lpos
  rw [h₂]
  omega

/-- The box which the average at a site near `y` reads. -/
theorem mem_siteBox_of_mem_boxR (D : IsNearData sh G n b ω M U u y)
    {w : Site Coarse[A]} (hw : dinf w y ≤ A.L ^ n + 1)
    {z : Site (SequenceAverages.N0 sh.fine)}
    (hz : z ∈ boxR (up (hS A) A.mT (A.k + 1) 0 w) (fun _ ↦ -(6 * ((2 * hS A + 1 : ℕ) : ℤ)))
      fun _ ↦ 6 * ((2 * hS A + 1 : ℕ) : ℤ)) :
    z ∈ siteBox (up (hS A) A.mT (A.k + 1) 0 y) (A.L * (A.L ^ n + 7)) :=
  D.isRegularAverage.collar w (mem_siteBox.2 hw) z (dinf_le_of_mem_boxR_of_bounds hz fun _ ↦ by
    constructor <;> push_cast <;> omega)

/-- The plaquettes in that box are small. -/
theorem plaqBoundHS_boxR (D : IsNearData sh G n b ω M U u y)
    {w : Site Coarse[A]} (hw : dinf w y ≤ A.L ^ n + 1) :
    PlaqBoundHS U (boxR (up (hS A) A.mT (A.k + 1) 0 w)
      (fun _ ↦ -(6 * ((2 * hS A + 1 : ℕ) : ℤ))) fun _ ↦ 6 * ((2 * hS A + 1 : ℕ) : ℤ)) ω :=
  D.isRegularAverage.plaq_le.mono (fun _ ↦ D.mem_siteBox_of_mem_boxR hw) le_rfl

/-- The Hölder quotients on `Δ̃(y)` of run A from a Hölder bound near `y`: the box of each pair of
sites of `Δ̃(y)` lies near `y`. -/
theorem norm_Ad_sub_cast_le (D : IsNearData sh G n b ω M U u y) (hC : 0 ≤ C) {ι : Type*}
    {cell : ι → Set (Fin 4 → ℤ)} (hcell : ∀ i, ∀ o ∈ cell i, ∀ ν, o ν ∈ Set.Icc 0 2)
    {f : ι → Form0 N Coarse[A]}
    (hB : HolderBoundOn (avg[A] U) (siteBox y (A.L ^ n + 1)) (siteBox y (A.L ^ n + 1))
      (8 * A.L ^ n) cell f C b)
    {y' : Bp A} (hy : y.cast toA[A] = y'.1) {x x' : Site (SequenceAverages.N0 A)}
    (hx : x ∈ blockTilde y') (hx' : x' ∈ blockTilde y') (hne : x ≠ x')
    {γ : List (Bond (SequenceAverages.N0 A))} (hγ : IsShortest x x' γ) (i : ι) :
    ‖Ad ((sh.averageMap U).hol γ) (f i (x'.cast toA[A].symm)) - f i (x.cast toA[A].symm)‖ ≤
      C * ((d1 x x' : ℝ) / aB A y') ^ b := by
  have hfull := D.torus.isFull
  have hyx := hfull.mem_blockTilde_iff.1 hx
  have hyx' := hfull.mem_blockTilde_iff.1 hx'
  have hbig : 4 * (A.L ^ n - 1) < SequenceAverages.N0 A := by
    have : _ < SequenceAverages.N0 A := D.four_mul_lt.trans_eq (nn_succ_succ (hS A) A.mT A.k 0)
    omega
  have hmem {w : Site (SequenceAverages.N0 A)} (hw : dinf w y'.1 ≤ A.L ^ n + 1) :
      w ∈ (siteBox y (A.L ^ n + 1)).map (Site.castEquiv toA[A]).toEmbedding := by
    obtain ⟨w, rfl⟩ := Site.cast_surjective toA[A] w
    rw [← hy, dinf_cast] at hw
    exact Finset.mem_map_of_mem _ (mem_siteBox.2 hw)
  have hd : d1 x x' ≤ 8 * A.L ^ n := by
    have h₁ := Blocks.d1_le_four_dinf x x'
    have h₂ := dinf_triangle x y'.1 x'
    rw [dinf_comm y'.1 x'] at h₂
    omega
  have hH := hB.cast toA[A] i x x' γ (hmem (by omega)) (hmem (by omega)) hγ (d1_pos hne) hd
    fun z hz ↦ hmem ((dinf_ofs_le_of_mem_boxHull hbig (by omega) (by omega)
      (hcell i) hz).trans (by omega))
  refine hH.trans (mul_le_mul_of_nonneg_left ?_ hC)
  have hK : 0 < A.L ^ n := Nat.pow_pos A.Lpos
  rw [hfull.aB_eq, ← Nat.cast_pow]
  refine Real.rpow_le_rpow (by positivity) ?_ D.nonneg_exp
  refine div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast hK) ?_
  exact_mod_cast (by omega : A.L ^ n ≤ 8 * A.L ^ n)

variable [NeZero N]

/-- `‖u‖ ≤ a_n M` near `y`. -/
theorem norm_le (D : IsNearData sh G n b ω M U u y)
    {z : Site (SequenceAverages.N0 sh.fine)}
    (hz : z ∈ siteBox (up (hS A) A.mT (A.k + 1) 0 y) (A.L * (A.L ^ n + 7))) (i : Fin k) :
    ‖u i z‖ ≤ a0 A * (A.L : ℝ) ^ n * M := by
  refine (D.torus.isFull_fine.norm_apply_le_of_blockNorm D.blk_le
    (Nat.le_succ_of_le (mem_siteBox.1 hz)) i).trans_eq ?_
  rw [sh.a0_eq_mul_a0_fine, show sh.fine.L = A.L from rfl, pow_succ]
  ring

/-- `‖∇u‖ ≤ M` near `y`. -/
theorem norm_Dfw_le (D : IsNearData sh G n b ω M U u y)
    {z : Site (SequenceAverages.N0 sh.fine)}
    (hz : z ∈ siteBox (up (hS A) A.mT (A.k + 1) 0 y) (A.L * (A.L ^ n + 7))) (i : Fin k)
    (μ : Fin 4) : ‖Dfw (a0 sh.fine : ℂ) U μ (u i) z‖ ≤ M :=
  D.torus.isFull_fine.norm_Dfw_le_of_blockNorm D.blk_le
    (Nat.le_succ_of_le (mem_siteBox.1 hz)) i μ

/-- The bound `M` is nonnegative. -/
theorem nonneg_M [NeZero k] (D : IsNearData sh G n b ω M U u y) : 0 ≤ M :=
  (norm_nonneg _).trans (D.norm_Dfw_le (mem_siteBox.2 (by rw [dinf_self]; omega)) 0 0)

/-- The bound of the values is nonnegative. -/
theorem nonneg_value [NeZero k] (D : IsNearData sh G n b ω M U u y) :
    0 ≤ a0 A * (A.L : ℝ) ^ n * M :=
  mul_nonneg (mul_nonneg (a0_pos A).le (by positivity)) D.nonneg_M

/-- The Hölder quotients of `∇u` near `y`, at the scale `8a_n` of the pairs of `Δ̃(y)`. -/
theorem holderBoundOn [NeZero k] (D : IsNearData sh G n b ω M U u y) {ι : Type*}
    (cell : ι → Set (Fin 4 → ℤ)) (μ : ι → Fin 4) (ν : ι → Fin k) :
    HolderBoundOn U (siteBox (up (hS A) A.mT (A.k + 1) 0 y) (A.L * (A.L ^ n + 7)))
      (siteBox (up (hS A) A.mT (A.k + 1) 0 y) (A.L * (A.L ^ n + 7)))
      ((2 * hS A + 1) * (8 * A.L ^ n)) cell
      (fun i ↦ Dfw (a0 sh.fine : ℂ) U (μ i) (u (ν i))) (16 * M) b := by
  intro i x x' γ hx hx' hγ h0 _ _
  have hne : x ≠ x' := fun e ↦ by rw [e, d1_self] at h0; exact h0.false
  have hL : (0 : ℝ) < A.L := by exact_mod_cast A.Lpos
  refine (D.torus.isFull_fine.norm_Ad_Dfw_sub_le_of_blockNorm D.isGField.gauge D.nonneg_exp
    D.blk_le (Nat.le_succ_of_le (mem_siteBox.1 hx)) (Nat.le_succ_of_le (mem_siteBox.1 hx')) hne hγ
    (ν i) (μ i)).trans ?_
  have e : (d1 x x' : ℝ) / (sh.fine.L : ℝ) ^ (n + 1) =
      8 * ((d1 x x' : ℝ) / (((2 * hS A + 1) * (8 * A.L ^ n) : ℕ) : ℝ)) := by
    rw [← L_eq A, show sh.fine.L = A.L from rfl, pow_succ']
    push_cast
    field_simp
  rw [e, Real.mul_rpow (by norm_num) (by positivity), ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have h8 : (8 : ℝ) ^ b ≤ 8 := (Real.rpow_le_rpow_of_exponent_le (by norm_num)
    D.exp_le_one).trans_eq (Real.rpow_one 8)
  calc 2 * M * 8 ^ b ≤ 2 * M * 8 :=
        mul_le_mul_of_nonneg_left h8 (mul_nonneg zero_le_two D.nonneg_M)
    _ = 16 * M := by ring

/-- The oscillation of `∇u` along one bond near `y` is at most `2M (a₀/a_n)^b`. -/
theorem norm_Ad_Dfw_add_unit_sub_le [NeZero k] (D : IsNearData sh G n b ω M U u y)
    {z : Site (SequenceAverages.N0 sh.fine)}
    (hz : z ∈ siteBox (up (hS A) A.mT (A.k + 1) 0 y) (A.L * (A.L ^ n + 7))) (i : Fin k)
    (μ κ : Fin 4) :
    ‖Ad (U κ z) (Dfw (a0 sh.fine : ℂ) U μ (u i) (z + unit _ κ)) -
        Dfw (a0 sh.fine : ℂ) U μ (u i) z‖ ≤ 2 * M * ((A.L : ℝ) ^ n)⁻¹ ^ b := by
  refine (D.torus.isFull_fine.norm_Ad_Dfw_add_unit_sub_le_of_blockNorm D.isGField.gauge
    D.nonneg_exp D.blk_le (Nat.succ_le_succ (mem_siteBox.1 hz)) i μ κ).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) ?_ D.nonneg_exp)
      (mul_nonneg zero_le_two D.nonneg_M))
  have hL : (1 : ℝ) ≤ A.L := by exact_mod_cast A.Lpos
  exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hL (Nat.le_succ n))

omit [NeZero N] in
/-- `ω ≤ (a₀/a_n)^b`. -/
theorem le_inv_rpow (D : IsNearData sh G n b ω M U u y) :
    ω ≤ ((A.L : ℝ) ^ n)⁻¹ ^ b := by
  have hK := one_le_pow (A := A) (n := n)
  refine le_trans ?_ (Real.self_le_rpow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hK)
    D.exp_le_one)
  rw [← one_div, le_div_iff₀ (by positivity)]
  exact D.mul_pow_le

end IsNearData

/-- `α (a_{-1}/a_n)² ≤ α`. -/
theorem curvature_le {α : ℝ} (hα : 0 ≤ α) :
    α * (a0 sh.fine / sp A.L A.k n) ^ 2 ≤ α := by
  have hL : (1 : ℝ) ≤ A.L := by exact_mod_cast A.Lpos
  rw [sh.curvature_eq]
  exact div_le_self hα (one_le_pow₀ (one_le_pow₀ hL))

/-- The data near a site of run A from the plaquettes within `2a_n` and the block norms within
`3a_n` of it. -/
theorem IsNearData.of_dist_le {G : GaugeGroup N} {k : ℕ} (hL28 : 28 ≤ A.L) (hT : sh.IsTorusStep n)
    {U : Config N (SequenceAverages.N0 sh.fine)} (hU : LatticeKappa.IsGField G U) {y : Bp A}
    {y₀ : Site Coarse[A]} (hy₀ : y₀.cast toA[A] = y.1) {α : ℝ} (hα : 0 ≤ α) (hα₁ : α ≤ 1)
    (hP : PlaqBoundHS U {z | dist (sh.fine.ef z) (A.ef y.1) ≤ 2 * sp A.L A.k n}
      (α * (a0 sh.fine / sp A.L A.k n) ^ 2))
    {b : ℝ} (hb : 0 ≤ b) (hb₁ : b ≤ 1) {u : Fin k → Form0 N (SequenceAverages.N0 sh.fine)} {M : ℝ}
    (hM : ∀ z : Bp sh.fine, dist (sh.fine.ef z.1) (A.ef y.1) ≤ 3 * sp A.L A.k n →
      retainedBlockNorm U b (.field k) u z ≤ M) :
    IsNearData sh G n b (α * (a0 sh.fine / sp A.L A.k n) ^ 2) M U u y₀ := by
  have hL : (0 : ℝ) < A.L := by exact_mod_cast A.Lpos
  have hdist {m : ℕ} {z : Site (SequenceAverages.N0 sh.fine)}
      (hz : dinf z (up (hS A) A.mT (A.k + 1) 0 y₀) ≤ m * A.L ^ (n + 1)) :
      dist (sh.fine.ef z) (A.ef y.1) ≤ m * sp A.L A.k n := by
    rw [← hy₀, sh.dist_fine_ef_ef_cast, ← A.sp_shift n]
    have : (dinf z (up (hS A) A.mT (A.k + 1) 0 y₀) : ℝ) ≤ m * (A.L : ℝ) ^ (n + 1) := by
      exact_mod_cast hz
    exact (mul_le_mul_of_nonneg_right this (a0_pos sh.fine).le).trans_eq (mul_assoc _ _ _)
  have hr : A.L * (A.L ^ n + 7) + 1 ≤ 2 * A.L ^ (n + 1) := by
    have : A.L ≤ A.L ^ n := Nat.le_self_pow (by have := hT.one_le; omega) _
    rw [pow_succ']
    nlinarith
  exact { torus := hT, le_L := hL28, nonneg_exp := hb, exp_le_one := hb₁, isGField := hU
          nonneg := by positivity
          mul_sq_le := by
            rw [sh.curvature_eq, pow_succ' (A.L : ℝ) n, div_mul_cancel₀ _ (by positivity)]
            exact hα₁
          plaq_le := hP.mono (fun z hz ↦ hdist (m := 2) (le_trans hz (by omega))) le_rfl
          blk_le := fun z hz ↦ hM z (hdist (m := 3) (hz.trans (by
            rw [show sh.fine.L = A.L from rfl]; omega))) }

/-- A site of the block `Δ(y)` of run A is a site within `Lⁿ + 1` of `y`. -/
theorem _root_.CoreLean.Lattices.SeqDom.IsFull.exists_cast_eq_of_mem_blockOf
    (h : A.IsFull n) {y : Bp A} {y₀ : Site Coarse[A]} (hy₀ : y₀.cast toA[A] = y.1)
    {x : Site (SequenceAverages.N0 A)} (hx : x ∈ blockOf y) :
    ∃ w : Site Coarse[A], w.cast toA[A] = x ∧ dinf w y₀ ≤ A.L ^ n + 1 := by
  obtain ⟨w, rfl⟩ := Site.cast_surjective toA[A] x
  have := h.mem_blockTilde_iff.1 (h.mem_blockTilde_of_mem_blockOf hx)
  rw [← hy₀, dinf_cast] at this
  exact ⟨w, rfl, by omega⟩

end

end Lattices.SeqDom.IsLocalShift

end CoreLean
