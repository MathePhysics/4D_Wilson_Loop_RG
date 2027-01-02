module

public import CoreLean.WilsonLoop.Core.TwoRunFieldsNear
import CoreLean.WilsonLoop.Core.GradientMeanAverage
import CoreLean.WilsonLoop.Core.RegularAverageField
import CoreLean.WilsonLoop.Core.RegularAverageFieldHolder
import CoreLean.WilsonLoop.Core.TwoRunPlaquettesNear

/-!
# The block norms of the fields of two runs

The comparison of two runs (Supplement `lem:two-run-calculus`, `lem:two-run-one-cube`) uses two
facts on the block norms `N_y` of the fields: the map `Π = Q₁` is bounded in them with a constant
`C_Π`, and a field which is bounded with the exponent `β₀` and small in the supremum norm is small
with the exponent `β < β₀`.  The map `Π = Q'₁` on `0`-forms is in
`Core/TwoRunScalarBlockNorms.lean`.

## Main statements

* `SeqDom.IsLocalShift.exists_retainedBlockNorm_firstQ_le`: the block norm of `Q₁u` at a point of
  run A from the block norms of `u` near it, for a gauge field with small plaquettes there.
* `WilsonLoop.exists_fieldMap_blockNorm_le`: the map `Π` on the `1`-forms, uniformly on two runs,
  with a constant which depends on `L` and `N` only.
* `WilsonLoop.exists_fieldNorm_interpolation`: the interpolation at the exponents of two runs.

## Implementation notes

* The gauge group enters neither the map nor the norms, so the bounds for a closed gauge group are
  used for `U(N)`, and no property of `G` is assumed.

## References

* Supplement `lem:two-run-calculus`, `lem:two-run-one-cube`(e), `lem:regular-averages`(ii),
  `def:two-run-families`.
* Core `def:block-bounds`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator Pointwise

noncomputable section

namespace CoreLean

open Lattices SeqDom SequenceAverages WalkLocal WalkFamilies Transports Blocks LatticePaths
  WilsonLoop MultiscaleAverages BlockHolonomies

variable {N : ℕ}

/-! ### The block norm of the average of a field -/

namespace Lattices.SeqDom.IsLocalShift

local notation "Coarse[" A "]" => nn (hS A) (SeqDom.mT A) (SeqDom.k A + 1) 1
local notation "toA[" A "]" => nn_succ_succ (hS A) (SeqDom.mT A) (SeqDom.k A) 0
local notation "avg[" A "]" => Mcfg (hS A) (SeqDom.mT A) (SeqDom.k A + 1) (fun _ ↦ True)
  (fun W ↦ LogM (W : Matrix (Fin N) (Fin N) ℂ)) 0

section

variable {A : SeqDom} (sh : A.IsLocalShift) {n : ℕ}

/-- The covariant differences of `Q₁u` with the transports of `M(U)` at the spacing of run A are
those of the average `Q(U)u` at the spacing `L a_{-1}` (Supplement `lem:regular-averages`(ii)). -/
private theorem Dfw_fieldMap (U : Config N (SequenceAverages.N0 sh.fine))
    (u : Form1 N (SequenceAverages.N0 sh.fine)) (i μ : Fin 4) (x : Site Coarse[A]) :
    Dfw (a0 A : ℂ) (sh.averageMap U) μ (sh.fieldMap U u i) (x.cast toA[A]) =
      Dfw (((2 * hS A + 1 : ℕ) : ℂ) * (a0 sh.fine : ℂ)) (avg[A] U) μ
        (Qstep (hS A) A.mT (A.k + 1) 0 U u i) x := by
  have e : ((2 * hS A + 1 : ℕ) : ℂ) * (a0 sh.fine : ℂ) = (a0 A : ℂ) := by
    rw [← L_eq A, ← sh.L_mul_a0_fine]
    push_cast
    rfl
  rw [e]
  exact Dfw_cast toA[A] (a0 A : ℂ) (avg[A] U) (Qstep (hS A) A.mT (A.k + 1) 0 U u) μ i x

namespace IsNearData

variable {sh} {G : GaugeGroup N} {b ω M C : ℝ} {k : ℕ}
  {U : Config N (SequenceAverages.N0 sh.fine)}
  {u : Fin k → Form0 N (SequenceAverages.N0 sh.fine)}
  {y : Site (nn (hS A) A.mT (A.k + 1) 1)}

/-- The Hölder quotients on `Δ̃(y)` of the covariant differences of `Q₁v` from a Hölder bound near
`y`. -/
private theorem norm_Ad_Dfw_fieldMap_sub_le (D : IsNearData sh G n b ω M U u y) (hC : 0 ≤ C)
    {v : Form1 N (SequenceAverages.N0 sh.fine)}
    (hB : HolderBoundOn (avg[A] U) (siteBox y (A.L ^ n + 1)) (siteBox y (A.L ^ n + 1))
      (8 * A.L ^ n) (fun i : Fin 4 × Fin 4 ↦ plaqCell i.1 i.2)
      (fun i ↦ Dfw (((2 * hS A + 1 : ℕ) : ℂ) * (a0 sh.fine : ℂ)) (avg[A] U) i.1
        (Qstep (hS A) A.mT (A.k + 1) 0 U v i.2)) C b)
    {y' : Bp A} (hy : y.cast toA[A] = y'.1) {x x' : Site (SequenceAverages.N0 A)}
    (hx : x ∈ blockTilde y') (hx' : x' ∈ blockTilde y') (hne : x ≠ x')
    {γ : List (Bond (SequenceAverages.N0 A))} (hγ : IsShortest x x' γ) (i μ : Fin 4) :
    ‖Ad ((sh.averageMap U).hol γ) (Dfw (a0 A : ℂ) (sh.averageMap U) μ (sh.fieldMap U v i) x') -
        Dfw (a0 A : ℂ) (sh.averageMap U) μ (sh.fieldMap U v i) x‖ ≤
      C * ((d1 x x' : ℝ) / aB A y') ^ b := by
  have h := D.norm_Ad_sub_cast_le hC (fun _ _ ho ν ↦ mem_Icc_of_mem_plaqCell ho ν) hB hy hx hx'
    hne hγ (μ, i)
  simpa only [← sh.Dfw_fieldMap, Site.cast_cast_symm] using h

variable [NeZero N]

/-- **The values of `Q₁u` near `y`** (Supplement `lem:regular-averages`(ii), the first bound). -/
private theorem exists_norm_fieldMap_le (G : GaugeGroup N) (hG : IsClosed G.mats) (L : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ {A : SeqDom} {sh : A.IsLocalShift} {n : ℕ} {b ω M : ℝ}
      {U : Config N (SequenceAverages.N0 sh.fine)} {u : Form1 N (SequenceAverages.N0 sh.fine)}
      {y : Site Coarse[A]}, IsNearData sh G n b ω M U u y → A.L = L → ω ≤ c →
      ∀ {w : Site Coarse[A]}, dinf w y ≤ A.L ^ n + 1 → ∀ i,
        ‖sh.fieldMap U u i (w.cast toA[A])‖ ≤ a0 A * (A.L : ℝ) ^ n * ((1 + C) * M) := by
  obtain ⟨c, C, hc, hC, h⟩ := exists_norm_Qstep_le_of_plaqBoundHS G hG ((L - 1) / 2)
  refine ⟨c, C, hc, hC, ?_⟩
  rintro A sh n b ω M U u y D rfl hωc w hw i
  have hv := D.nonneg_value
  change ‖firstQ U u i (w.cast toA[A])‖ ≤ _
  rw [sh.firstQ_apply_cast]
  refine (h A.k.succ_pos D.two_mul_add_two_le (fun ρ z hz _ ↦ ⟨D.isGField ρ z,
    D.norm_le (D.mem_siteBox_of_mem_boxR hw hz) ρ⟩) D.nonneg hωc hv (D.plaqBoundHS_boxR hw)
    i).trans ?_
  have : C * ω * (a0 A * (A.L : ℝ) ^ n * M) ≤ C * (a0 A * (A.L : ℝ) ^ n * M) :=
    mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hC D.le_one) hv
  linarith

/-- **The covariant differences of `Q₁u` near `y`** (Supplement `lem:regular-averages`(ii), the
second bound). -/
private theorem exists_norm_Dfw_fieldMap_le (G : GaugeGroup N) (hG : IsClosed G.mats) (L : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ {A : SeqDom} {sh : A.IsLocalShift} {n : ℕ} {b ω M : ℝ}
      {U : Config N (SequenceAverages.N0 sh.fine)} {u : Form1 N (SequenceAverages.N0 sh.fine)}
      {y : Site Coarse[A]}, IsNearData sh G n b ω M U u y → A.L = L → ω ≤ c →
      ∀ {w : Site Coarse[A]}, dinf w y ≤ A.L ^ n + 1 → ∀ i μ,
        ‖Dfw (a0 A : ℂ) (sh.averageMap U) μ (sh.fieldMap U u i) (w.cast toA[A])‖ ≤
          (1 + C) * M := by
  obtain ⟨c, C, hc, hC, h⟩ := exists_norm_Dfw_Qstep_le_of_plaqBoundHS G hG ((L - 1) / 2)
  refine ⟨c, C, hc, hC, ?_⟩
  rintro A sh n b ω M U u y D rfl hωc w hw i μ
  have ha := a0_pos A
  refine (sh.norm_gradU_firstQ_le (μ := μ) (ν := i) (K := M)
    (h A.k.succ_pos D.two_mul_add_two_le (fun ρ z hz _ ↦ ⟨D.isGField ρ z,
      D.norm_le (D.mem_siteBox_of_mem_boxR hw hz) ρ⟩) D.nonneg hωc D.nonneg_value
      (D.plaqBoundHS_boxR hw) (Mcfg_LogM ..) fun z hz ↦ ?_)).trans ?_
  · refine (congrArg norm (Dfw_one_eq (aC_ne_zero (S := sh.fine)) U μ (u i) z)).trans_le ?_
    rw [norm_aC_smul]
    exact mul_le_mul_of_nonneg_left (D.norm_Dfw_le (D.mem_siteBox_of_mem_boxR hw hz.1) i μ)
      (a0_pos sh.fine).le
  · have e : C * ω * (a0 A * (A.L : ℝ) ^ n * M) / a0 A = C * M * (ω * (A.L : ℝ) ^ n) := by
      field_simp
    have := mul_le_of_le_one_right (mul_nonneg hC D.nonneg_M) D.mul_pow_le
    rw [e]
    linarith

/-- **The Hölder quotients of the covariant differences of `Q₁u` near `y`** (Supplement
`lem:regular-averages`(ii), the third bound). -/
private theorem exists_holderBoundOn_fieldMap (G : GaugeGroup N) (hG : IsClosed G.mats) (L : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ {A : SeqDom} {sh : A.IsLocalShift} {n : ℕ} {b ω M : ℝ}
      {U : Config N (SequenceAverages.N0 sh.fine)} {u : Form1 N (SequenceAverages.N0 sh.fine)}
      {y : Site Coarse[A]}, IsNearData sh G n b ω M U u y → A.L = L → ω ≤ c →
      HolderBoundOn (avg[A] U) (siteBox y (A.L ^ n + 1)) (siteBox y (A.L ^ n + 1)) (8 * A.L ^ n)
        (fun i : Fin 4 × Fin 4 ↦ plaqCell i.1 i.2)
        (fun i ↦ Dfw (((2 * hS A + 1 : ℕ) : ℂ) * (a0 sh.fine : ℂ)) (avg[A] U) i.1
          (Qstep (hS A) A.mT (A.k + 1) 0 U u i.2)) ((16 + C) * M) b := by
  have := RetainedUnit.compactSpace_carrier G hG
  obtain ⟨c₁, C, hc₁, hC, h⟩ := exists_holderBoundOn_Dfw_Qstep G ((L - 1) / 2)
  obtain ⟨r, hr⟩ := GaugeGroup.exists_isLogRadius_of_isClosed hG
  have hC₀ := averageConst_nonneg N ((L - 1) / 2)
  have hN : 0 < Real.sqrt N := Real.sqrt_pos.2 (by exact_mod_cast NeZero.pos N)
  have hr₀ := hr.pos
  refine ⟨min c₁ (r / (Real.sqrt N * (4 * (2 * ((L - 1) / 2) + 1 : ℕ) ^ 2))),
    8 * averageConst N ((L - 1) / 2) + 16 * C, by positivity, by positivity, ?_⟩
  rintro A sh n b ω M U u y D rfl hωc
  rw [show (A.L - 1) / 2 = hS A from rfl] at h hC₀ hωc ⊢
  have hM := D.nonneg_M
  have hω := D.nonneg
  have ha := a0_pos sh.fine
  have hL : (0 : ℝ) < A.L := by exact_mod_cast A.Lpos
  have hωr : Real.sqrt N * (4 * (2 * hS A + 1 : ℕ) ^ 2 * ω) ≤ r := by
    rw [← mul_assoc, mul_comm]
    exact (le_div_iff₀ (by positivity)).1 (hωc.trans (min_le_right _ _))
  have hcell (i : Fin 4 × Fin 4) (x : Site (SequenceAverages.N0 sh.fine))
      (hx : ∀ v ∈ plaqCell i.1 i.2, ofs x v ∈
        siteBox (up (hS A) A.mT (A.k + 1) 0 y) (A.L * (A.L ^ n + 7))) :
      x ∈ siteBox (up (hS A) A.mT (A.k + 1) 0 y) (A.L * (A.L ^ n + 7)) := by
    have := hx 0 (zero_mem_plaqCell i.1 i.2)
    rwa [LatticePaths.ofs_zero] at this
  refine (h A.k.succ_pos D.two_mul_add_two_le D.isRegularAverage hr hωr
    (hωc.trans (min_le_left _ _)) (by exact_mod_cast ha.ne') D.nonneg_exp D.exp_le_one
    D.four_mul_lt D.nonneg_value (D.holderBoundOn _ Prod.fst Prod.snd)
    (fun p hp ↦ D.norm_le (mem_bondsIn.1 hp).1 p.1)
    fun i x hx ↦ D.norm_Dfw_le (hcell i x hx) i.2 i.1).mono_const ?_
  -- the two errors, with `ω Lⁿ ≤ 1` and `ω L^{2n} ≤ 1`
  have hs₁ : (1 : ℝ) ≤ ((8 * A.L ^ n : ℕ) : ℝ) := by
    push_cast
    linarith [one_le_pow (A := A) (n := n)]
  have hsb : ((8 * A.L ^ n : ℕ) : ℝ) ^ b ≤ ((8 * A.L ^ n : ℕ) : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le hs₁ D.exp_le_one).trans_eq (Real.rpow_one _)
  have h₁ : averageConst N (hS A) * ((8 * A.L ^ n : ℕ) : ℝ) * ω * M ≤
      8 * averageConst N (hS A) * M := by
    calc _ = 8 * averageConst N (hS A) * M * (ω * (A.L : ℝ) ^ n) := by push_cast; ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) D.mul_pow_le
  have h₂ : 2 * (C * ω * (a0 A * (A.L : ℝ) ^ n * M) / ((2 * hS A + 1 : ℕ) *
      ‖(a0 sh.fine : ℂ)‖)) * ((8 * A.L ^ n : ℕ) : ℝ) ^ b ≤ 16 * C * M := by
    have e : C * ω * (a0 A * (A.L : ℝ) ^ n * M) / ((2 * hS A + 1 : ℕ) * ‖(a0 sh.fine : ℂ)‖) =
        C * ω * (A.L : ℝ) ^ n * M := by
      rw [Complex.norm_real, Real.norm_of_nonneg ha.le, ← L_eq A, sh.a0_eq_mul_a0_fine]
      field_simp
    rw [e]
    calc _ ≤ 2 * (C * ω * (A.L : ℝ) ^ n * M) * ((8 * A.L ^ n : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hsb (by positivity)
      _ = 16 * C * M * (ω * (A.L : ℝ) ^ n * (A.L : ℝ) ^ n) := by push_cast; ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) D.mul_pow_mul_pow_le
  linarith

end IsNearData

end

/-- **The block norm of `Q₁u`** (Supplement `lem:two-run-calculus`, the constant `C_Π`;
`lem:regular-averages`(ii)), in the torus setting: if the plaquettes of `U` within `2a_n` of `y` are
at most `α (a_{-1}/a_n)²`, `α ≤ c`, and the block norms of `u` at the points of run B within `3a_n`
of `y` are at most `M`, then the block norm of `Q₁u` at `y`, formed with `M(U)`, is at most `C M`.
The numbers `c` and `C` depend on `G` and `L` only, and not on the exponent. -/
theorem exists_retainedBlockNorm_firstQ_le [NeZero N] (G : GaugeGroup N) (hG : IsClosed G.mats)
    (L : ℕ) (hL28 : 28 ≤ L) :
    ∃ c > 0, ∃ C > 0, ∀ {A : SeqDom} (sh : A.IsLocalShift), A.L = L →
      ∀ {n : ℕ}, sh.IsTorusStep n →
      ∀ {U : Config N (SequenceAverages.N0 sh.fine)}, LatticeKappa.IsGField G U →
      ∀ {y : Bp A} {α : ℝ}, 0 ≤ α → α ≤ c →
        PlaqBoundHS U {z | dist (sh.fine.ef z) (A.ef y.1) ≤ 2 * sp A.L A.k n}
          (α * (a0 sh.fine / sp A.L A.k n) ^ 2) →
      ∀ {b : ℝ}, 0 ≤ b → b ≤ 1 → ∀ {u : Form1 N (SequenceAverages.N0 sh.fine)} {M : ℝ},
        (∀ z : Bp sh.fine, dist (sh.fine.ef z.1) (A.ef y.1) ≤ 3 * sp A.L A.k n →
          retainedBlockNorm U b (.field 4) u z ≤ M) →
        retainedBlockNorm (sh.averageMap U) b (.field 4) (sh.fieldMap U u) y ≤ C * M := by
  obtain ⟨c₁, C₁, hc₁, hC₁, hval⟩ := IsNearData.exists_norm_fieldMap_le G hG L
  obtain ⟨c₂, C₂, hc₂, hC₂, hgrad⟩ := IsNearData.exists_norm_Dfw_fieldMap_le G hG L
  obtain ⟨c₃, C₃, hc₃, hC₃, hhol⟩ := IsNearData.exists_holderBoundOn_fieldMap G hG L
  refine ⟨min 1 (min c₁ (min c₂ c₃)), by positivity, (1 + C₁) + (1 + C₂) + (16 + C₃),
    by positivity, ?_⟩
  rintro A sh rfl n hT U hU y α hα hαc hP b hb hb₁ u M hM
  simp only [le_min_iff] at hαc
  obtain ⟨hα₀, hα₁, hα₂, hα₃⟩ := hαc
  obtain ⟨y₀, hy₀⟩ := Site.cast_surjective toA[A] y.1
  have hωα := sh.curvature_le (n := n) hα
  have D := IsNearData.of_dist_le sh hL28 hT hU hy₀ hα hα₀ hP hb hb₁ hM
  have hM₀ := D.nonneg_M
  refine (retainedBlockNorm_field_le (M₀ := (1 + C₁) * M) (M₁ := (1 + C₂) * M)
    (M₂ := (16 + C₃) * M) (by positivity) (by positivity) (by positivity)
    (fun i x hx ↦ ?_) (fun i μ x hx ↦ ?_) fun i μ x hx x' hx' hne γ hγ ↦ ?_).trans_eq (by ring)
  · obtain ⟨w, rfl, hw⟩ := hT.isFull.exists_cast_eq_of_mem_blockOf hy₀ hx
    rw [hT.isFull.aB_eq]
    exact hval D rfl (hωα.trans hα₁) hw i
  · obtain ⟨w, rfl, hw⟩ := hT.isFull.exists_cast_eq_of_mem_blockOf hy₀ hx
    exact hgrad D rfl (hωα.trans hα₂) hw i μ
  · exact D.norm_Ad_Dfw_fieldMap_sub_le (by positivity) (hhol D rfl (hωα.trans hα₃)) hy₀ hx hx'
      hne hγ i μ

end Lattices.SeqDom.IsLocalShift

/-! ### The maps on the torus setting of two runs -/

namespace WilsonLoop

variable [NeZero N] {G : GaugeGroup N}

/-- **The map `Π = Q₁` in the block norms of the fields which are `1`-forms** (Supplement
`lem:two-run-calculus`, the constant `C_Π`), at every exponent `b`.  The constant precedes the
exponents, the block size of the walks and the runs: it depends on `L` and `N` only.  The cube `q'`
is the cube `q` in run B, and it is its enlargement in run B which has to lie in `Y`, as in
`HasDefectBounds`: the quadruple of run B is admissible only on the cubes whose sites of run B lie
in `Y`. -/
theorem exists_fieldMap_blockNorm_le (G : GaugeGroup N) (L : ℕ) (hL : 28 ≤ L) :
    ∃ C > 0, ∀ β : ℝ, UniformlyOnTwoRuns G L (200 * L) (50 * L) β fun W _ _ _ ↦
      ∀ b : ℝ, 0 ≤ b → b ≤ 1 →
      ∀ (q : DCube W.hD) (q' : DCube W.hD'), IsSameCube W.sh q.1 q'.1 →
      ∀ r : ℕ, enl q'.1 (r + 9) ⊆ W.sh.fine.ef ⁻¹' W.Y →
      ∀ (u : Form1 N (SequenceAverages.N0 W.sh.fine)) (y : Bp W.A), y.1 ∈ enl q.1 (r + 5) →
      ∀ M : ℝ, (∀ z : Bp W.sh.fine, dist (W.sh.fine.ef z.1) (W.A.ef y.1) ≤
          3 * sp W.A.L W.A.k W.n → (fieldKind1 b).blk W.Φ.U u z ≤ M) →
      (fieldKind1 b).blk W.ΦA.U (W.sh.fieldMap W.Φ.U u) y ≤ C * M := by
  obtain ⟨c, hc, C, hC, h⟩ := IsLocalShift.exists_retainedBlockNorm_firstQ_le
    (RetainedUnit.unitaryGauge (N := N)) RetainedUnit.unitaryGauge_isClosed L hL
  have hN : 0 < Real.sqrt N := Real.sqrt_pos.2 (by exact_mod_cast NeZero.pos N)
  refine ⟨C, hC, fun β ↦ ⟨0, 0, 0, min (1 / (5120 * Real.sqrt N)) (c / 10), 1, by positivity,
    one_pos, fun mM _ ↦ ⟨1, one_pos, 1, one_pos, ?_⟩⟩⟩
  intro cc cE γ hcc₀ hcc _ _ _ _ W hW b hb hb' q q' hq r hY u y hy M hM
  exact h W.sh hW.L_eq W.torus hW.gauge.gauge (by positivity)
    (by linarith [hcc.trans (min_le_right _ _)])
    (hW.plaqBoundHS_two_mul_sp (hcc.trans (min_le_left _ _)) hq hY hy) hb hb' hM

/-- **The interpolation in the block norm of a `1`-form** (Supplement `lem:two-run-one-cube`(e)),
with the exponents `β` and `β₀ = ½(1 + β)`, where all blocks have the scale `n`.  The constant is
absolute. -/
theorem exists_fieldNorm_interpolation (β : ℝ) (hβ : 0 < β) (hβ' : β < 1) :
    ∃ C > 0, ∀ (S : SeqDom) (n : ℕ), (∀ j ≤ n, S.Ω j = Set.univ) → S.Ω (n + 1) = ∅ →
      ∀ (U : Config N (SequenceAverages.N0 S)) (u v : Form1 N (SequenceAverages.N0 S)) (y : Bp S)
        (b τ : ℝ), LatticeKappa.IsGField G U → 0 ≤ b → 0 ≤ τ → τ ≤ 1 →
        (∀ z : Bp S, Blocks.dinf z.1 y.1 ≤ 2 * S.L ^ n → (fieldKind1 (upperExp β)).blk U u z ≤ b ∧
          (fieldKind1 (upperExp β)).blk U v z ≤ b) →
        (∀ μ x, Blocks.dinf x y.1 ≤ 3 * S.L ^ n → ‖u μ x - v μ x‖ ≤ τ * sp S.L S.k n * b) →
        (fieldKind1 β).blk U (u - v) y ≤
          C * τ ^ ((upperExp β - β) / (1 + upperExp β)) * b := by
  refine ⟨19, by norm_num, fun S n hΩ hΩ' U u v y b τ hU hb hτ hτ₁ huv hdiff ↦ ?_⟩
  exact (isFull_of_eq_univ hΩ hΩ').retainedBlockNorm_field_sub_le_interp hU.gauge hβ
    (by rw [upperExp]; linarith) hτ hτ₁ hb (fun z hz ↦ (huv z hz).1) (fun z hz ↦ (huv z hz).2)
    hdiff

end WilsonLoop

end CoreLean
