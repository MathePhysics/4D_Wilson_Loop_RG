module

public import CoreLean.WilsonLoop.Core.TwoRunFieldsNear
import CoreLean.WilsonLoop.Core.LiftNearSite
import CoreLean.WilsonLoop.Core.TwoRunLiftComparison
import CoreLean.WilsonLoop.Core.TwoRunPlaquettesNear

/-!
# The block average in the block norms of the `0`-forms of two runs

The comparison map `Π` of two runs is the block average `Q'₁` on fields which are `0`-forms.  It is
bounded in their block norms with a constant `C_Π` which depends on `L` and the gauge group only
(Supplement `lem:two-run-calculus`).  The same bound for `Q₁` on `1`-forms is in
`Core/TwoRunBlockNorms.lean`.

## Main statements

* `SeqDom.IsLocalShift.exists_retainedBlockNorm_firstQp_le`: the block norm of `Q'₁l` at a point of
  run A from the block norms of `l` near it, for a gauge field with small plaquettes there.
* `WilsonLoop.exists_scalarMap_blockNorm_le`: the map `Π` on the `0`-forms, uniformly on two runs.

## Implementation notes

`D Q'₁l = Q₁(Dl)`, and `Q₁(Dl)` at a site is the value of `Dl` at the centre of its block up to the
oscillation of `Dl` within `6a₀` and the plaquettes (`exists_norm_averages_sub_centre_le`), which is
at most `C M (a₀/a_n)^b`.  Distinct sites of run A are at least `a₀` apart, so this error is part of
the Hölder quotient; the values at the centres are compared along the fine path
(`IsRegularAverage.norm_Ad_mul_sub_Ad_le`).

## References

Supplement `lem:two-run-calculus`, `def:two-run-families`, `lem:two-run-averages`(ii),
`lem:regular-averages`. Core `def:block-bounds`(ii).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator Pointwise

noncomputable section

namespace CoreLean

open Lattices SeqDom SequenceAverages WalkLocal WalkFamilies Transports Blocks LatticePaths
  WilsonLoop MultiscaleAverages BlockHolonomies

variable {N : ℕ}

/-! ### The block norm of the block average -/

namespace Lattices.SeqDom.IsLocalShift

local notation "Coarse[" A "]" => nn (hS A) (SeqDom.mT A) (SeqDom.k A + 1) 1
local notation "toA[" A "]" => nn_succ_succ (hS A) (SeqDom.mT A) (SeqDom.k A) 0
local notation "avg[" A "]" => Mcfg (hS A) (SeqDom.mT A) (SeqDom.k A + 1) (fun _ ↦ True)
  (fun W ↦ LogM (W : Matrix (Fin N) (Fin N) ℂ)) 0

section

variable {A : SeqDom} {sh : A.IsLocalShift} {n : ℕ}

namespace IsNearData

variable {G : GaugeGroup N} {b ω M : ℝ} {k : ℕ}
  {U : Config N (SequenceAverages.N0 sh.fine)}
  {u : Fin k → Form0 N (SequenceAverages.N0 sh.fine)}
  {y : Site (nn (hS A) A.mT (A.k + 1) 1)}

/-- `D Q'₁l = Q₁(Dl)` near `y` (Supplement `lem:two-run-averages`(ii)), at the spacings `a₀` and
`a_{-1}`. -/
private theorem Dfw_scalarMap {l : Form0 N (SequenceAverages.N0 sh.fine)}
    (D : IsNearData sh G n b ω M U u y)
    (hω : 4096 * Real.sqrt N * (2 * hS A + 1) ^ 2 * ω ≤ 1)
    {w : Site Coarse[A]} (hw : dinf w y ≤ A.L ^ n + 1) (μ : Fin 4) :
    Dfw (a0 A : ℂ) (sh.averageMap U) μ (sh.scalarMap U l) (w.cast toA[A]) =
      Qstep (hS A) A.mT (A.k + 1) 0 U (fun μ ↦ Dfw (a0 sh.fine : ℂ) U μ l) μ w := by
  have hP := D.plaqBoundHS_boxR hw
  have h₁ : RegB (up (hS A) A.mT (A.k + 1) 0 w) (hS A) ⊆ boxR (up (hS A) A.mT (A.k + 1) 0 w)
      (fun _ ↦ -(6 * ((2 * hS A + 1 : ℕ) : ℤ))) fun _ ↦ 6 * ((2 * hS A + 1 : ℕ) : ℤ) := by
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨v, fun σ ↦ by have := hv σ; push_cast; omega, rfl⟩
  have h₂ : RegB (RelativeAverage.cPlus (up (hS A) A.mT (A.k + 1) 0 w) μ (hS A)) (hS A) ⊆
      boxR (up (hS A) A.mT (A.k + 1) 0 w)
      (fun _ ↦ -(6 * ((2 * hS A + 1 : ℕ) : ℤ))) fun _ ↦ 6 * ((2 * hS A + 1 : ℕ) : ℤ) := by
    rintro _ ⟨v, hv, rfl⟩
    rw [RelativeAverage.cPlus, ofs_ofs]
    refine ⟨_, fun σ ↦ ?_, rfl⟩
    have := hv σ
    rw [Pi.add_apply, Pi.single_apply]
    push_cast
    split_ifs <;> omega
  have hs : 0 ≤ Real.sqrt N * (2 * hS A + 1) ^ 2 * ω :=
    mul_nonneg (by positivity) D.nonneg
  have key := SequenceOperators.firstQ_D0L_apply (h := hS A) (m := A.mT) (k := A.k)
    (inN := fun _ ↦ True) (log := fun W ↦ LogM (W : Matrix (Fin N) (Fin N) ℂ)) (κ := μ)
    (RelativeAverage.goodAt_of_plaqBoundHS D.isGField.gauge (hP.mono h₁ le_rfl) hω)
    (by
      rw [← MultiscaleAverages.cPlus_up A.k.succ_pos]
      exact RelativeAverage.goodAt_of_plaqBoundHS D.isGField.gauge (hP.mono h₂ le_rfl) hω)
    (RelativeAverage.loopsGood_of_plaqBoundHS D.isGField.gauge
      (hP.mono (Set.union_subset h₁ h₂) le_rfl) (by nlinarith))
    RelativeAverage.loopsIn_true (fun _ _ ↦ rfl) (a0 sh.fine : ℂ) l
  have e : (a0 sh.fine : ℂ) * ((2 * hS A + 1 : ℕ) : ℂ) = (a0 A : ℂ) := by
    rw [← L_eq A, mul_comm, ← sh.L_mul_a0_fine]
    push_cast
    rfl
  rw [e] at key
  refine Eq.trans ?_ (sh.fieldMap_apply_cast U w (fun μ ↦ Dfw (a0 sh.fine : ℂ) U μ l) μ)
  exact key.symm

variable [NeZero N]

/-- **The values of `Q'₁l` near `y`** (Supplement `lem:regular-averages`(i), the first bound). -/
private theorem exists_norm_scalarMap_le (G : GaugeGroup N) (hG : IsClosed G.mats) (L : ℕ) :
    ∃ c > 0, ∀ {A : SeqDom} {sh : A.IsLocalShift} {n : ℕ} {b ω M : ℝ}
      {U : Config N (SequenceAverages.N0 sh.fine)} {l : Form0 N (SequenceAverages.N0 sh.fine)}
      {y : Site Coarse[A]}, IsNearData sh G n b ω M U (fun _ : Fin 1 ↦ l) y → A.L = L → ω ≤ c →
      ∀ {w : Site Coarse[A]}, dinf w y ≤ A.L ^ n + 1 →
        ‖sh.scalarMap U l (w.cast toA[A])‖ ≤ a0 A * (A.L : ℝ) ^ n * M := by
  have := RetainedUnit.compactSpace_carrier G hG
  obtain ⟨r, hr⟩ := GaugeGroup.exists_isLogRadius_of_isClosed hG
  have hr₀ := GaugeGroup.meanRadiusOf_pos hr.pos
  have hN : 0 < Real.sqrt N := Real.sqrt_pos.2 (by exact_mod_cast NeZero.pos N)
  refine ⟨GaugeGroup.meanRadiusOf r / (Real.sqrt N * (4 * (2 * ((L - 1) / 2) + 1 : ℕ) ^ 2)),
    by positivity, ?_⟩
  rintro A sh n b ω M U l y D rfl hωc w hw
  rw [show (A.L - 1) / 2 = hS A from rfl, le_div_iff₀ (by positivity)] at hωc
  rw [sh.scalarMap_apply_cast]
  exact D.isRegularAverage.norm_QpStep_apply_le (GaugeGroup.lieInput_of_isClosed hG) hr
    (by linarith) (fun z hz ↦ D.norm_le hz 0) (mem_siteBox.2 hw)

/-- **The covariant differences of `Q'₁l` near `y`** (Supplement `lem:two-run-calculus`, the map
`Q'₁`): at a site of run A they are those of `l` at the centre of its block, up to
`C M (a₀/a_n)^b`. -/
private theorem exists_norm_Dfw_scalarMap_sub_le (G : GaugeGroup N) (L : ℕ) :
    ∃ c > 0, ∃ C > 0, ∀ {A : SeqDom} {sh : A.IsLocalShift} {n : ℕ} {b ω M : ℝ}
      {U : Config N (SequenceAverages.N0 sh.fine)} {l : Form0 N (SequenceAverages.N0 sh.fine)}
      {y : Site Coarse[A]}, IsNearData sh G n b ω M U (fun _ : Fin 1 ↦ l) y → A.L = L → ω ≤ c →
      ∀ {w : Site Coarse[A]}, dinf w y ≤ A.L ^ n + 1 → ∀ μ,
        ‖Dfw (a0 A : ℂ) (sh.averageMap U) μ (sh.scalarMap U l) (w.cast toA[A]) -
            Dfw (a0 sh.fine : ℂ) U μ l (up (hS A) A.mT (A.k + 1) 0 w)‖ ≤
          C * M * ((A.L : ℝ) ^ n)⁻¹ ^ b := by
  obtain ⟨c, hc, C, hC, h⟩ := exists_norm_averages_sub_centre_le G ((L - 1) / 2)
  have hN : 0 < Real.sqrt N := Real.sqrt_pos.2 (by exact_mod_cast NeZero.pos N)
  refine ⟨min c (1 / (4096 * Real.sqrt N * (2 * ((L - 1) / 2 : ℕ) + 1) ^ 2)), by positivity,
    3 * C, by positivity, ?_⟩
  rintro A sh n b ω M U l y D rfl hωc w hw μ
  rw [show (A.L - 1) / 2 = hS A from rfl] at h hωc
  have hω : 4096 * Real.sqrt N * (2 * hS A + 1) ^ 2 * ω ≤ 1 := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).1 (hωc.trans (min_le_right _ _))
  have hbox {z : Site (SequenceAverages.N0 sh.fine)}
      (hz : z ∈ siteBox (up (hS A) A.mT (A.k + 1) 0 w) (6 * (2 * hS A + 1))) :=
    D.isRegularAverage.collar w (mem_siteBox.2 hw) z (mem_siteBox.1 hz)
  rw [D.Dfw_scalarMap hω hw]
  refine (h A.k.succ_pos (Nat.lt_of_succ_le D.two_mul_add_two_le_nat) D.nonneg
    (hωc.trans (min_le_left _ _)) D.isGField (D.plaq_le.mono (fun z hz ↦ mem_siteBox.1 (hbox hz))
      le_rfl) (w := fun μ ↦ Dfw (a0 sh.fine : ℂ) U μ l)
    (fun μ z hz ↦ D.norm_Dfw_le (hbox hz) 0 μ)
    (fun μ κ z hz ↦ D.norm_Ad_Dfw_add_unit_sub_le (hbox hz) 0 μ κ) μ).2.1.trans ?_
  have := mul_le_mul_of_nonneg_right D.le_inv_rpow D.nonneg_M
  calc _ ≤ C * (2 * M * ((A.L : ℝ) ^ n)⁻¹ ^ b + ((A.L : ℝ) ^ n)⁻¹ ^ b * M) := by gcongr
    _ = _ := by ring

/-- **The Hölder quotients of `∇l` at the centres of the blocks near `y`**, with the transports of
`M(U)` (Supplement `lem:regular-averages`, `eq:translated-transports`), and these transports are
unitary. -/
private theorem exists_norm_Ad_Dfw_up_sub_le (G : GaugeGroup N) (hG : IsClosed G.mats) (L : ℕ) :
    ∃ c > 0, ∃ C > 0, ∀ {A : SeqDom} {sh : A.IsLocalShift} {n : ℕ} {b ω M : ℝ}
      {U : Config N (SequenceAverages.N0 sh.fine)} {l : Form0 N (SequenceAverages.N0 sh.fine)}
      {y : Site Coarse[A]}, IsNearData sh G n b ω M U (fun _ : Fin 1 ↦ l) y → A.L = L → ω ≤ c →
      ∀ {w w' : Site Coarse[A]} {γ : List (Bond Coarse[A])}, IsShortest w w' γ → 0 < d1 w w' →
        d1 w w' ≤ 8 * A.L ^ n →
        (∀ z ∈ boxHull (siteCell ∪ (displacement w w' +ᵥ siteCell)),
          ofs w z ∈ siteBox y (A.L ^ n + 1)) → ∀ μ,
        IsU ((avg[A] U).hol γ) ∧
        ‖Ad ((avg[A] U).hol γ) (Dfw (a0 sh.fine : ℂ) U μ l (up (hS A) A.mT (A.k + 1) 0 w')) -
            Dfw (a0 sh.fine : ℂ) U μ l (up (hS A) A.mT (A.k + 1) 0 w)‖ ≤
          C * M * ((d1 w w' : ℝ) / (8 * A.L ^ n : ℕ)) ^ b := by
  have := RetainedUnit.compactSpace_carrier G hG
  have hG' := GaugeGroup.lieInput_of_isClosed hG
  obtain ⟨r, hr⟩ := GaugeGroup.exists_isLogRadius_of_isClosed hG
  have hC₀ := averageConst_nonneg N ((L - 1) / 2)
  have hN : 0 < Real.sqrt N := Real.sqrt_pos.2 (by exact_mod_cast NeZero.pos N)
  have hr₀ := hr.pos
  refine ⟨r / (Real.sqrt N * (4 * (2 * ((L - 1) / 2) + 1 : ℕ) ^ 2)), by positivity,
    16 + 8 * averageConst N ((L - 1) / 2), by positivity, ?_⟩
  rintro A sh n b ω M U l y D rfl hωc w w' γ hγ hd₀ hds hX μ
  rw [show (A.L - 1) / 2 = hS A from rfl] at hC₀ hωc ⊢
  rw [le_div_iff₀ (by positivity)] at hωc
  have H := D.isRegularAverage
  have hM := D.nonneg_M
  have hω := D.nonneg
  have hωr : Real.sqrt N * (4 * (2 * hS A + 1 : ℕ) ^ 2 * ω) ≤ r := by linarith
  have hγX : ∀ b ∈ γ, b.site ∈ siteBox y (A.L ^ n + 1) ∧ b.plus ∈ siteBox y (A.L ^ n + 1) :=
    hγ.mem_of_forall_boxHull (by have := D.four_mul_lt; omega) (Or.inl zero_mem_siteCell)
      (Or.inr ⟨0, zero_mem_siteCell, by simp⟩) hX
  refine ⟨(H.norm_hol_sub_hol_finePath_le A.k.succ_pos hG' hr hωr γ hγX).1, ?_⟩
  have h₀ : ‖((1 : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - U.hol []‖ ≤
      12 * Real.sqrt N * (2 * hS A + 1 : ℕ) ^ 2 * ω := by
    have : 0 ≤ 12 * Real.sqrt N * (2 * hS A + 1 : ℕ) ^ 2 * ω := by positivity
    simpa [Config.hol] using this
  have h := H.norm_Ad_mul_sub_Ad_le A.k.succ_pos hG' hr hωr
    (fun _ : Fin 4 ↦ zero_mem_siteCell) (fun _ _ ho ν ↦ mem_Icc_of_mem_siteCell ho ν) D.exp_le_one
    (D.holderBoundOn (fun _ : Fin 4 ↦ siteCell) id fun _ ↦ 0) (M := M)
    (fun i x hx ↦ D.norm_Dfw_le (by
      have h := hx 0 zero_mem_siteCell
      rw [ofs_zero] at h
      exact h) 0 i) μ hγ hd₀ hds
    D.four_mul_lt hX (π := []) trivial (Nat.zero_le _) (w := 0) (by simp) (ofs_zero _).symm
    (W := 1) (W' := 1) IsU.one IsU.one h₀ h₀
  simp only [Ad_one, ofs_zero, id] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  have h₁ : averageConst N (hS A) * ((8 * A.L ^ n : ℕ) : ℝ) * ω * M ≤
      8 * averageConst N (hS A) * M := by
    calc _ = 8 * averageConst N (hS A) * M * (ω * (A.L : ℝ) ^ n) := by push_cast; ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) D.mul_pow_le
  linarith

/-- **The Hölder quotients of the covariant differences of `Q'₁l` near `y`** (Supplement
`lem:two-run-calculus`, the map `Q'₁`). -/
private theorem exists_holderBoundOn_scalarMap (G : GaugeGroup N) (hG : IsClosed G.mats) (L : ℕ) :
    ∃ c > 0, ∃ C > 0, ∀ {A : SeqDom} {sh : A.IsLocalShift} {n : ℕ} {b ω M : ℝ}
      {U : Config N (SequenceAverages.N0 sh.fine)} {l : Form0 N (SequenceAverages.N0 sh.fine)}
      {y : Site Coarse[A]}, IsNearData sh G n b ω M U (fun _ : Fin 1 ↦ l) y → A.L = L → ω ≤ c →
      HolderBoundOn (avg[A] U) (siteBox y (A.L ^ n + 1)) (siteBox y (A.L ^ n + 1)) (8 * A.L ^ n)
        (fun _ : Fin 4 ↦ siteCell)
        (fun μ w ↦ Dfw (a0 A : ℂ) (sh.averageMap U) μ (sh.scalarMap U l) (w.cast toA[A]))
        (C * M) b := by
  obtain ⟨c₁, hc₁, C₁, hC₁, h₁⟩ := exists_norm_Dfw_scalarMap_sub_le G L
  obtain ⟨c₂, hc₂, C₂, hC₂, h₂⟩ := exists_norm_Ad_Dfw_up_sub_le G hG L
  refine ⟨min c₁ c₂, by positivity, C₂ + 16 * C₁, by positivity, ?_⟩
  rintro A sh n b ω M U l y D hL hωc μ w w' γ hw hw' hγ hd₀ hds hX
  obtain ⟨hu, h⟩ := h₂ D hL (hωc.trans (min_le_right _ _)) hγ hd₀ hds hX μ
  have e := h₁ D hL (hωc.trans (min_le_left _ _)) (mem_siteBox.1 hw) μ
  have e' := h₁ D hL (hωc.trans (min_le_left _ _)) (mem_siteBox.1 hw') μ
  set t : ℝ := (d1 w w' : ℝ) / (8 * A.L ^ n : ℕ) with ht
  have hM := D.nonneg_M
  have ht₀ : 0 ≤ t := by positivity
  -- the sites of run A are at least `a₀` apart
  have hK : ((A.L : ℝ) ^ n)⁻¹ ^ b ≤ 8 * t ^ b := by
    have hK₀ : (0 : ℝ) < (A.L : ℝ) ^ n := by linarith [one_le_pow (A := A) (n := n)]
    have hle : ((A.L : ℝ) ^ n)⁻¹ ≤ 8 * t := by
      have hd : (1 : ℝ) ≤ d1 w w' := by exact_mod_cast hd₀
      rw [ht, ← one_div]
      push_cast
      rw [show 8 * ((d1 w w' : ℝ) / (8 * (A.L : ℝ) ^ n)) = d1 w w' / (A.L : ℝ) ^ n by field_simp]
      gcongr
    calc _ ≤ (8 * t) ^ b := Real.rpow_le_rpow (by positivity) hle D.nonneg_exp
      _ = 8 ^ b * t ^ b := Real.mul_rpow (by norm_num) ht₀
      _ ≤ 8 * t ^ b := mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le
          (by norm_num) D.exp_le_one).trans_eq (Real.rpow_one 8)) (by positivity)
  have hE := mul_le_mul_of_nonneg_left hK (mul_nonneg hC₁.le hM)
  set F := fun w : Site Coarse[A] ↦
    Dfw (a0 A : ℂ) (sh.averageMap U) μ (sh.scalarMap U l) (w.cast toA[A])
  set f := fun w : Site Coarse[A] ↦ Dfw (a0 sh.fine : ℂ) U μ l (up (hS A) A.mT (A.k + 1) 0 w)
  have hsplit : Ad ((avg[A] U).hol γ) (F w') - F w = Ad ((avg[A] U).hol γ) (F w' - f w') +
      (Ad ((avg[A] U).hol γ) (f w') - f w) - (F w - f w) := by
    rw [Ad_sub]
    abel
  change ‖Ad ((avg[A] U).hol γ) (F w') - F w‖ ≤ _
  rw [hsplit]
  refine (norm_sub_le _ _).trans ((add_le_add_left (norm_add_le _ _) _).trans ?_)
  rw [SupportCont.opNorm_Ad_unitary hu]
  calc _ ≤ C₁ * M * (8 * t ^ b) + C₂ * M * t ^ b + C₁ * M * (8 * t ^ b) :=
        add_le_add (add_le_add (e'.trans hE) h) (e.trans hE)
    _ = _ := by ring


end IsNearData

end

/-- **The block norm of `Q'₁l`** (Supplement `lem:two-run-calculus`, the constant `C_Π`), in the
torus setting: `exists_retainedBlockNorm_firstQ_le` for a `0`-form `l` and the block average `Q'₁`.
The numbers `c` and `C` depend on `G` and `L` only, and not on the exponent. -/
theorem exists_retainedBlockNorm_firstQp_le [NeZero N] (G : GaugeGroup N) (hG : IsClosed G.mats)
    (L : ℕ) (hL28 : 28 ≤ L) :
    ∃ c > 0, ∃ C > 0, ∀ {A : SeqDom} (sh : A.IsLocalShift), A.L = L →
      ∀ {n : ℕ}, sh.IsTorusStep n →
      ∀ {U : Config N (SequenceAverages.N0 sh.fine)}, LatticeKappa.IsGField G U →
      ∀ {y : Bp A} {α : ℝ}, 0 ≤ α → α ≤ c →
        PlaqBoundHS U {z | dist (sh.fine.ef z) (A.ef y.1) ≤ 2 * sp A.L A.k n}
          (α * (a0 sh.fine / sp A.L A.k n) ^ 2) →
      ∀ {b : ℝ}, 0 ≤ b → b ≤ 1 → ∀ {l : Form0 N (SequenceAverages.N0 sh.fine)} {M : ℝ},
        (∀ z : Bp sh.fine, dist (sh.fine.ef z.1) (A.ef y.1) ≤ 3 * sp A.L A.k n →
          retainedBlockNorm U b (.field 1) (fun _ ↦ l) z ≤ M) →
        retainedBlockNorm (sh.averageMap U) b (.field 1) (fun _ ↦ sh.scalarMap U l) y ≤ C * M := by
  obtain ⟨c₁, hc₁, hval⟩ := IsNearData.exists_norm_scalarMap_le G hG L
  obtain ⟨c₂, hc₂, C₂, hC₂, hgrad⟩ := IsNearData.exists_norm_Dfw_scalarMap_sub_le G L
  obtain ⟨c₃, hc₃, C₃, hC₃, hhol⟩ := IsNearData.exists_holderBoundOn_scalarMap G hG L
  refine ⟨min 1 (min c₁ (min c₂ c₃)), by positivity, 1 + (1 + C₂) + C₃, by positivity, ?_⟩
  rintro A sh rfl n hT U hU y α hα hαc hP b hb hb₁ l M hM
  simp only [le_min_iff] at hαc
  obtain ⟨hα₀, hα₁, hα₂, hα₃⟩ := hαc
  obtain ⟨y₀, hy₀⟩ := Site.cast_surjective toA[A] y.1
  have hωα := sh.curvature_le (n := n) hα
  have D := IsNearData.of_dist_le sh hL28 hT hU hy₀ hα hα₀ hP hb hb₁ hM
  have hM₀ := D.nonneg_M
  refine (retainedBlockNorm_field_le (M₀ := M) (M₁ := (1 + C₂) * M) (M₂ := C₃ * M) hM₀
    (by positivity) (by positivity) (fun _ x hx ↦ ?_) (fun _ μ x hx ↦ ?_)
    fun _ μ x hx x' hx' hne γ hγ ↦ ?_).trans_eq (by ring)
  · obtain ⟨w, rfl, hw⟩ := hT.isFull.exists_cast_eq_of_mem_blockOf hy₀ hx
    rw [hT.isFull.aB_eq]
    exact hval D rfl (hωα.trans hα₁) hw
  · obtain ⟨w, rfl, hw⟩ := hT.isFull.exists_cast_eq_of_mem_blockOf hy₀ hx
    have h₁ := hgrad D rfl (hωα.trans hα₂) hw μ
    have h₂ := D.norm_Dfw_le (D.isRegularAverage.collar w (mem_siteBox.2 hw) _
      (by rw [dinf_self]; omega)) 0 μ
    have h₃ : ((A.L : ℝ) ^ n)⁻¹ ^ b ≤ 1 := Real.rpow_le_one (by positivity)
      (inv_le_one_of_one_le₀ IsNearData.one_le_pow) hb
    have h₄ := mul_le_of_le_one_right (mul_nonneg hC₂.le hM₀) h₃
    refine (norm_le_norm_add_norm_sub' _ _).trans ((add_le_add h₂ (h₁.trans h₄)).trans_eq ?_)
    ring
  · have h := D.norm_Ad_sub_cast_le (by positivity)
      (fun _ _ ho ν ↦ mem_Icc_of_mem_siteCell ho ν) (hhol D rfl (hωα.trans hα₃)) hy₀ hx hx' hne hγ μ
    simpa only [Site.cast_cast_symm] using h


end Lattices.SeqDom.IsLocalShift

/-! ### The map on the torus setting of two runs -/

namespace WilsonLoop

variable [NeZero N]

/-- **The map `Π = Q'₁` in the block norms of the fields which are `0`-forms** (Supplement
`lem:two-run-calculus`, the constant `C_Π`): `exists_fieldMap_blockNorm_le` for the kind
`fieldKind`, with the same order of the constants. -/
theorem exists_scalarMap_blockNorm_le (G : GaugeGroup N) (L : ℕ) (hL : 28 ≤ L) :
    ∃ C > 0, ∀ β : ℝ, UniformlyOnTwoRuns G L (200 * L) (50 * L) β fun W _ _ _ ↦
      ∀ b : ℝ, 0 ≤ b → b ≤ 1 →
      ∀ (q : DCube W.hD) (q' : DCube W.hD'), IsSameCube W.sh q.1 q'.1 →
      ∀ r : ℕ, enl q'.1 (r + 9) ⊆ W.sh.fine.ef ⁻¹' W.Y →
      ∀ (l : Form0 N (SequenceAverages.N0 W.sh.fine)) (y : Bp W.A), y.1 ∈ enl q.1 (r + 5) →
      ∀ M : ℝ, (∀ z : Bp W.sh.fine, dist (W.sh.fine.ef z.1) (W.A.ef y.1) ≤
          3 * sp W.A.L W.A.k W.n → (fieldKind b).blk W.Φ.U l z ≤ M) →
      (fieldKind b).blk W.ΦA.U (W.sh.scalarMap W.Φ.U l) y ≤ C * M := by
  obtain ⟨c, hc, C, hC, h⟩ := IsLocalShift.exists_retainedBlockNorm_firstQp_le
    (RetainedUnit.unitaryGauge (N := N)) RetainedUnit.unitaryGauge_isClosed L hL
  have hN : 0 < Real.sqrt N := Real.sqrt_pos.2 (by exact_mod_cast NeZero.pos N)
  refine ⟨C, hC, fun β ↦ ⟨0, 0, 0, min (1 / (5120 * Real.sqrt N)) (c / 10), 1, by positivity,
    one_pos, fun mM _ ↦ ⟨1, one_pos, 1, one_pos, ?_⟩⟩⟩
  intro cc cE γ hcc₀ hcc _ _ _ _ W hW b hb hb' q q' hq r hY l y hy M hM
  exact h W.sh hW.L_eq W.torus hW.gauge.gauge (by positivity)
    (by linarith [hcc.trans (min_le_right _ _)])
    (hW.plaqBoundHS_two_mul_sp (hcc.trans (min_le_left _ _)) hq hY hy) hb hb' hM

end WilsonLoop

end CoreLean
