module

public import CoreLean.WilsonLoop.Core.TwoRunBlockNorms
public import CoreLean.WilsonLoop.Core.TwoRunFineBase
import CoreLean.LocalUnitsProof
import CoreLean.WilsonLoop.Core.ConeAveragesCongr
import CoreLean.WilsonLoop.Core.FirstRemainderLocal
import CoreLean.WilsonLoop.Core.LiftNearSite
import CoreLean.WilsonLoop.Core.RegularAverageSource
import CoreLean.WilsonLoop.Core.SourceMapLocality
import CoreLean.WilsonLoop.Core.TwoRunLiftComparison

/-!
# The maps between two runs near one cube

The comparison of the local factors of two runs (Supplement `lem:two-run-one-cube`(b), (i)) needs
three facts on the maps `Π = Q₁, Q'₁, 𝓛ᵀ` at a site `x` of run A, and the partition functions of a
cube near `x`.

## Main statements

* `SeqDom.IsLocalShift.fieldMap_congr`, `scalarMap_congr`, `formMap_congr`: `Πw(x)` reads `w` within
  `5a₀` of `x`.
* `SeqDom.IsLocalShift.exists_norm_maps_sub_centre_le`: `Πw(x)` is the value of `w` at `x` up to the
  oscillation of `w` and the curvature.
* `SeqDom.IsLocalShift.exists_norm_maps_le`, `exists_norm_maps_commutator_le`: the supremum bound of
  `Π`, and the bound of the commutator `[Π, φ]` by the oscillation of `φ`.

## Implementation notes

* The centre `L x` of the block of `x` is `sh.fineBase x`.
* All three maps are treated together; a `0`-form `l` is the `1`-form `fun _ ↦ l`.

## References

* Supplement `lem:two-run-one-cube`(b), (i), `def:two-run-families`, `def:two-local-sequences`(iv).
* Core `def:relative-average-order`, `eq:block-average`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

open Lattices SeqDom SequenceAverages WalkLocal WalkFamilies WilsonLoop MultiscaleAverages
  BlockHolonomies RelativeAverage LatticePaths Blocks BlockPaths RegularAverages StraightExtension

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

namespace Lattices.SeqDom.IsLocalShift

variable {A : SeqDom} (sh : A.IsLocalShift)

/-! ### Locality -/

/-- **`Q'₁` is local**: its value at a site `x` of run A reads the `0`-form within `5a₀` of `x`
(Core `eq:block-average`). -/
theorem scalarMap_congr (U : Config N (SequenceAverages.N0 sh.fine))
    {l l' : Form0 N (SequenceAverages.N0 sh.fine)} {x : Site (SequenceAverages.N0 A)}
    (h : ∀ z, dist (sh.fine.ef z) (A.ef x) ≤ 5 * a0 A → l z = l' z) :
    sh.scalarMap U l x = sh.scalarMap U l' x :=
  (sh.sourceMap_congr U (𝔰 := (0, l, 0)) (𝔰' := (0, l', 0))
    fun z hz ↦ ⟨fun _ _ ↦ rfl, h z hz, fun _ ↦ rfl⟩).2.1

/-- **`𝓛ᵀ` is local**: its value at a site `x` of run A reads the `1`-form within `5a₀` of `x`
(Supplement `lem:form-lift`(ii), (iv)). -/
theorem formMap_congr (U : Config N (SequenceAverages.N0 sh.fine))
    {w w' : Form1 N (SequenceAverages.N0 sh.fine)} {x : Site (SequenceAverages.N0 A)}
    (h : ∀ z, dist (sh.fine.ef z) (A.ef x) ≤ 5 * a0 A → ∀ μ, w μ z = w' μ z) (μ : Fin 4) :
    sh.formMap U w μ x = sh.formMap U w' μ x :=
  (sh.sourceMap_congr U (𝔰 := (0, 0, w)) (𝔰' := (0, 0, w'))
    fun z hz ↦ ⟨fun _ _ ↦ rfl, rfl, h z hz⟩).2.2 μ

/-- **`Q₁` is local**: its value at a site `x` of run A reads the `1`-form within `5a₀` of `x`
(Core `prop:relative-average`(i)). -/
theorem fieldMap_congr (U : Config N (SequenceAverages.N0 sh.fine))
    {w w' : Form1 N (SequenceAverages.N0 sh.fine)} {x : Site (SequenceAverages.N0 A)}
    (h : ∀ z, dist (sh.fine.ef z) (A.ef x) ≤ 5 * a0 A → ∀ μ, w μ z = w' μ z) (μ : Fin 4) :
    sh.fieldMap U w μ x = sh.fieldMap U w' μ x := by
  obtain ⟨y, rfl⟩ := Site.cast_surjective (nn_succ_succ (hS A) A.mT A.k 0) x
  rw [fieldMap_apply_cast, fieldMap_apply_cast]
  change Qlin U (up (hS A) A.mT (A.k + 1) 0 y) μ (hS A) w =
    Qlin U (up (hS A) A.mT (A.k + 1) 0 y) μ (hS A) w'
  refine Qlin_congr (four_mul_add_two_le_nn (hS A) A.mT (A.k + 1) 0 (Nat.succ_pos _))
    (fun _ _ _ ↦ rfl) fun ρ z hz ↦ h z ?_ ρ
  have hz' := inBox_of_bmp hz.1
  have hd : dinf z (up (hS A) A.mT (A.k + 1) 0 y) ≤ 5 * (2 * hS A + 1) := by
    refine dinf_le_of_mem_boxR_of_bounds ⟨_, hz', (ofs_rep _ _ _).symm⟩ fun ν ↦ ?_
    unfold loD hiD
    exact ⟨by push_cast; omega, by split_ifs <;> push_cast <;> omega⟩
  have := sh.mul_dist_fine_ef_le_of_mul_dinf_up_le (m := 1) (j := 5) ((one_mul _).trans_le hd)
  rwa [Nat.cast_one, one_mul] at this

/-! ### The value at the centre -/

variable [NeZero N]

/-- **The maps `Π` at one site** (Supplement `lem:two-run-one-cube`(b), (i)): if the plaquettes of
`U` within `6a₀` of a site `x` of run A are at most `ω`, and there `‖w‖ ≤ M` and the covariant
differences of `w` along the bonds are at most `o`, then `𝓛ᵀw`, `Q₁w` and `Q'₁w_μ` at `x` are within
`C(o + ωM)` of the value of `w_μ` at the point `x`. -/
theorem exists_norm_maps_sub_centre_le (G : GaugeGroup N) (L : ℕ) (hL : 7 ≤ L) :
    ∃ c > 0, ∃ C > 0, ∀ {A : SeqDom} (sh : A.IsLocalShift), A.L = L →
      ∀ {U : Config N (SequenceAverages.N0 sh.fine)} {x : Site (SequenceAverages.N0 A)} {ω M o : ℝ}
        {w : Form1 N (SequenceAverages.N0 sh.fine)}, 0 ≤ ω → ω ≤ c → LatticeKappa.IsGField G U →
      PlaqBoundHS U {z | dist (sh.fine.ef z) (A.ef x) ≤ 6 * a0 A} ω →
      (∀ z, dist (sh.fine.ef z) (A.ef x) ≤ 6 * a0 A → ∀ μ, ‖w μ z‖ ≤ M ∧
        ∀ κ, ‖Ad (U κ z) (w μ (z + unit _ κ)) - w μ z‖ ≤ o) → ∀ μ,
      ‖sh.formMap U w μ x - w μ (sh.fineBase x)‖ ≤ C * (o + ω * M) ∧
      ‖sh.fieldMap U w μ x - w μ (sh.fineBase x)‖ ≤ C * (o + ω * M) ∧
      ‖sh.scalarMap U (w μ) x - w μ (sh.fineBase x)‖ ≤ C * (o + ω * M) := by
  obtain ⟨c, hc, C, hC, H⟩ := exists_norm_averages_sub_centre_le G ((L - 1) / 2)
  refine ⟨c, hc, C, hC, ?_⟩
  rintro A sh rfl U x ω M o w hω hωc hU hP hw μ
  rw [show (A.L - 1) / 2 = hS A from rfl] at H
  obtain ⟨y, rfl⟩ := Site.cast_surjective (nn_succ_succ (hS A) A.mT A.k 0) x
  have hbox {z : Site (SequenceAverages.N0 sh.fine)}
      (hz : z ∈ siteBox (up (hS A) A.mT (A.k + 1) 0 y) (6 * (2 * hS A + 1))) :=
    sh.dist_le_six_mul_a0 (mem_siteBox.1 hz)
  have hn : 2 * (6 * (2 * hS A + 1)) + 1 < nn (hS A) A.mT (A.k + 1) 0 := by
    have h₁ : A.L ^ 2 ≤ A.L ^ (A.mT + (A.k + 1 - 0)) :=
      Nat.pow_le_pow_right (by omega) (by have := A.one_le_mT; omega)
    have h₂ : nn (hS A) A.mT (A.k + 1) 0 = 2 * A.L ^ (A.mT + (A.k + 1 - 0)) := by
      rw [nn, ← L_eq A]
    rw [h₂, ← L_eq A]
    nlinarith
  rw [formMap_apply_cast, scalarMap_apply_cast, fieldMap_apply_cast, fineBase_cast]
  exact H (m := A.mT) (k := A.k + 1) (j := 0) (Nat.succ_pos _) hn hω hωc hU
    (hP.mono (fun z hz ↦ hbox hz) le_rfl) (w := w)
    (fun μ z hz ↦ (hw z (hbox hz) μ).1) (fun μ κ z hz ↦ (hw z (hbox hz) μ).2 κ) μ

/-- **The maps `Π` in the supremum norm near one site** (Supplement `lem:two-run-calculus`, the
constant `C_Π`): if the plaquettes of `U` within `6a₀` of `x` are at most `c`, and `‖w‖ ≤ M` within
`7a₀`, then `𝓛ᵀw`, `Q₁w` and `Q'₁w_μ` are at most `C M` at `x`. -/
theorem exists_norm_maps_le (G : GaugeGroup N) (L : ℕ) (hL : 7 ≤ L) :
    ∃ c > 0, ∃ C > 0, ∀ {A : SeqDom} (sh : A.IsLocalShift), A.L = L →
      ∀ {U : Config N (SequenceAverages.N0 sh.fine)} {x : Site (SequenceAverages.N0 A)} {M : ℝ}
        {w : Form1 N (SequenceAverages.N0 sh.fine)}, LatticeKappa.IsGField G U →
      PlaqBoundHS U {z | dist (sh.fine.ef z) (A.ef x) ≤ 6 * a0 A} c →
      (∀ z, dist (sh.fine.ef z) (A.ef x) ≤ 7 * a0 A → ∀ μ, ‖w μ z‖ ≤ M) → ∀ μ,
      ‖sh.formMap U w μ x‖ ≤ C * M ∧ ‖sh.fieldMap U w μ x‖ ≤ C * M ∧
      ‖sh.scalarMap U (w μ) x‖ ≤ C * M := by
  obtain ⟨c, hc, C, hC, H⟩ := exists_norm_maps_sub_centre_le G L hL
  refine ⟨c, hc, C * (2 + c) + 1, by positivity, ?_⟩
  intro A sh hA U x M w hU hP hw μ
  have ha := a0_pos A
  have hz₀ : dist (sh.fine.ef (sh.fineBase x)) (A.ef x) ≤ 7 * a0 A := by
    rw [ef_fineBase, dist_self]; positivity
  have h := H sh hA (M := M) (o := 2 * M) hc.le le_rfl hU hP (w := w) (fun z hz μ ↦
    ⟨hw z (hz.trans (by linarith)) μ, fun κ ↦ ?_⟩) μ
  · have both {X : Mat} (hX : ‖X - w μ (sh.fineBase x)‖ ≤ C * (2 * M + c * M)) :
        ‖X‖ ≤ (C * (2 + c) + 1) * M := by
      have h₁ := norm_le_norm_sub_add X (w μ (sh.fineBase x))
      have h₂ := hw _ hz₀ μ
      linarith
    exact ⟨both h.1, both h.2.1, both h.2.2⟩
  · refine (norm_sub_le _ _).trans ?_
    rw [G.opNorm_Ad (hU κ z), two_mul]
    refine add_le_add (hw _ ?_ μ) (hw z (hz.trans (by linarith)) μ)
    have h₁ := dist_triangle (sh.fine.ef (z + unit _ κ)) (sh.fine.ef z) (A.ef x)
    have h₂ : dist (sh.fine.ef (z + unit _ κ)) (sh.fine.ef z) ≤ a0 sh.fine :=
      dist_ef_add_unit z κ
    linarith [sh.a0_fine_le_a0]

/-- **The commutator of `Π` with a function** (Supplement `eq:one-cube-commutator-bound`, in the
proof of `lem:two-run-one-cube`(b)): if the
plaquettes of `U` within `6a₀` of `x` are at most `c`, and within `7a₀` the function `φ` differs by
at most `τ` from its value at `x` and `‖w‖ ≤ M`, then `Π(φw) - φ(x) Πw` is at most `C τ M` at
`x`, for each of the three maps. -/
theorem exists_norm_maps_commutator_le (G : GaugeGroup N) (L : ℕ) (hL : 7 ≤ L) :
    ∃ c > 0, ∃ C > 0, ∀ {A : SeqDom} (sh : A.IsLocalShift), A.L = L →
      ∀ {U : Config N (SequenceAverages.N0 sh.fine)} {x : Site (SequenceAverages.N0 A)} {M τ : ℝ}
        {w : Form1 N (SequenceAverages.N0 sh.fine)} {φ : Site (SequenceAverages.N0 sh.fine) → ℝ},
      LatticeKappa.IsGField G U →
      PlaqBoundHS U {z | dist (sh.fine.ef z) (A.ef x) ≤ 6 * a0 A} c →
      (∀ z, dist (sh.fine.ef z) (A.ef x) ≤ 7 * a0 A → |φ z - φ (sh.fineBase x)| ≤ τ) →
      (∀ z, dist (sh.fine.ef z) (A.ef x) ≤ 7 * a0 A → ∀ μ, ‖w μ z‖ ≤ M) → ∀ μ,
      ‖sh.formMap U (HL φ w) μ x - (φ (sh.fineBase x) : ℂ) • sh.formMap U w μ x‖ ≤ C * (τ * M) ∧
      ‖sh.fieldMap U (HL φ w) μ x - (φ (sh.fineBase x) : ℂ) • sh.fieldMap U w μ x‖ ≤
        C * (τ * M) ∧
      ‖sh.scalarMap U (hmul φ (w μ)) x - (φ (sh.fineBase x) : ℂ) • sh.scalarMap U (w μ) x‖ ≤
        C * (τ * M) := by
  obtain ⟨c, hc, C, hC, H⟩ := exists_norm_maps_le G L hL
  refine ⟨c, hc, C, hC, ?_⟩
  intro A sh hA U x M τ w φ hU hP hφ hw μ
  have h := H sh hA (M := τ * M) (w := HL φ w - (φ (sh.fineBase x) : ℂ) • w) hU hP
    (fun z hz μ ↦ ?_) μ
  · have e : (HL φ w - (φ (sh.fineBase x) : ℂ) • w) μ =
      hmul φ (w μ) - (φ (sh.fineBase x) : ℂ) • w μ := rfl
    rw [e] at h
    simpa only [map_sub, map_smul, Pi.sub_apply, Pi.smul_apply] using h
  · have e : (HL φ w - (φ (sh.fineBase x) : ℂ) • w) μ z =
        ((φ z - φ (sh.fineBase x) : ℝ) : ℂ) • w μ z := by
      simp only [HL_apply, hmul, Pi.sub_apply, Pi.smul_apply, Complex.ofReal_sub, sub_smul]
    rw [e, norm_smul, Complex.norm_real]
    exact mul_le_mul (hφ z hz) (hw z hz μ) (norm_nonneg _) ((abs_nonneg _).trans (hφ z hz))

end Lattices.SeqDom.IsLocalShift

end CoreLean
