module

public import CoreLean.LB1
public import CoreLean.WilsonLoop.Core.TwoRunGeometry
import CoreLean.ParamBackground

/-!
# The plaquettes of an admissible configuration

A quadruple which is admissible on a union `Y` of cubes of `π_n` for the local domains of the
operators with parameters is small on each walk cube `□̃⁹ ⊆ Y`.  In the torus setting, where the
layer is `Γ_n` and `n ≥ 1`, each plaquette with its corners in `Y` has its corners in such a cube,
also when it crosses from one cube of `π_n` to another and when it lies at the boundary of `Y`.
So the plaquettes of the configuration in `Y` are at most `10 c_□ (a₀/a_n)²`.

## Main statements

* `WalkFamilies.plaqBoundHS_of_smallCfg`: the plaquettes of a configuration which is small on `Q`.
* `SeqDom.exists_cube_of_plaqIn`: each plaquette in `Y` lies in a walk cube `□̃⁹ ⊆ Y`.
* `WalkFamilies.plaqBoundHS_of_admissible`: the bound for an admissible quadruple.

## Implementation notes

The faces of the cubes of `π_n` and the centres of the walk cubes of the scale `n` lie at the
half-odd multiples of `M_w a_n`, since `M/M_w` is an odd number.  So a cube `□̃⁹`, of side
`20 M_w a_n`, can be placed in each coordinate against a face of a cube of `π_n`, or with its centre
on the face which the plaquette crosses.

## References

* Supplement `def:two-run-step`.
* Core `def:walk-cubes`, `def:parameter-operators`, `cor:moved-plaquette`, `prop:parameter-field`.
-/

public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal WalkFamilies LatticePaths
  BlockHolonomies

/-! ### The plaquettes of a small configuration -/

namespace WalkFamilies

variable {N : ℕ} {S : SeqDom}

/-- **The plaquettes of a configuration which is small on `Q`** (Core `def:walk-cubes`(iv),
`cor:moved-plaquette`): if `𝐔 = e^{ia₀A''}U₀` on the bonds of `Q` with the numbers `(α, α₁)` at the
scale `j` and `α + α₁ ≤ 1/(5120√N)`, then the plaquettes of `𝐔` with corners in `Q` are at most
`10(α + α₁)(a₀/a_j)²`. -/
theorem plaqBoundHS_of_smallCfg [NeZero N] {G : GaugeGroup N} {j : ℕ}
    {Q : Set (Site (SequenceAverages.N0 S))} {V : Config N (SequenceAverages.N0 S)} {α α₁ : ℝ}
    (hα : 0 ≤ α) (hα₁ : 0 ≤ α₁) (hsm : α + α₁ ≤ 1 / (5120 * Real.sqrt N))
    (hV : smallCfg G j Q V α α₁) :
    PlaqBoundHS V Q (10 * (α + α₁) * (a0 S / sp S.L S.k j) ^ 2) := by
  obtain ⟨U₀, B, hVU, hS⟩ := hV
  intro μ ν x hx
  have hx' := hx
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hx'
  have hN : 1 ≤ Real.sqrt N := Real.one_le_sqrt.2 (by exact_mod_cast NeZero.pos N)
  have hsN : (α + α₁) * (5120 * Real.sqrt N) ≤ 1 := (le_div_iff₀ (by positivity)).1 hsm
  have hs₀ : α + α₁ ≤ 1 / 5120 :=
    hsm.trans (one_div_le_one_div_of_le (by norm_num) (by linarith))
  have hP₀ := plaq_U0_le hS hα (by linarith) h₁ h₂ h₃ h₄
  obtain ⟨A, v, hv, hA, -, hgauge, hsmall, hdiff⟩ := hS
  have h₄' : x + unit _ ν + unit _ μ ∈ Q := by rwa [add_right_comm]
  have ha := a0_pos S
  have hsp : sp S.L S.k j = (S.L : ℝ) ^ j * a0 S := rfl
  have hspa : sp S.L S.k j * (a0 S)⁻¹ = (S.L : ℝ) ^ j := by
    rw [hsp, mul_assoc, mul_inv_cancel₀ ha.ne', mul_one]
  -- a gauge field on the whole lattice which agrees with `U₀` on the bonds of `Q`
  set W : Config N (SequenceAverages.N0 S) :=
    fun ρ z ↦ (v z)⁻¹ * expU (Complex.I • A ρ z) * v (z + unit _ ρ) with hWdef
  have hW : LatticeKappa.IsGField G W := fun ρ z ↦
    G.carrier.mul_mem (G.carrier.mul_mem (G.carrier.inv_mem (hv z))
      (RelativeAverage.exp_mem_of_lie G (hA ρ z))) (hv _)
  have hWU (ρ z) (hz : z ∈ Q) (hz' : z + unit _ ρ ∈ Q) : W ρ z = U₀ ρ z := by
    rw [hWdef]
    dsimp only
    rw [← hgauge ρ z hz hz']
    simp only [Config.gauge]
    group
  -- the field in the unit `a₀`
  set X : Form1 N (SequenceAverages.N0 S) := fun ρ z ↦ ((a0 S : ℂ))⁻¹ • B ρ z with hX
  have hVW (ρ z) (hz : z ∈ Q) (hz' : z + unit _ ρ ∈ Q) :
      V ρ z = MovedPlaquette.move W X (a0 S) ρ z := by
    rw [hVU ρ z hz hz', AverageHolo.moveC, MovedPlaquette.move, hWU ρ z hz hz', hX]
    simp only [smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 ha.ne'), one_smul]
  have hplaqV : plaq V μ ν x = plaq (MovedPlaquette.move W X (a0 S)) μ ν x := by
    rw [plaq_eq, plaq_eq, hVW μ x h₁ h₂, hVW ν _ h₂ h₄, hVW μ _ h₃ h₄', hVW ν x h₁ h₃]
  have hplaqW : plaq W μ ν x = plaq U₀ μ ν x := by
    rw [plaq_eq, plaq_eq, hWU μ x h₁ h₂, hWU ν _ h₂ h₄, hWU μ _ h₃ h₄', hWU ν x h₁ h₃]
  have hXle (ρ z) (hz : z ∈ Q) (hz' : z + unit _ ρ ∈ Q) : sp S.L S.k j * ‖X ρ z‖ ≤ α₁ := by
    rw [hX]
    dsimp only
    rw [norm_inv_a0_smul, ← mul_assoc, hspa]
    exact (hsmall ρ z hz hz').2
  have hD (ρ τ) (hρ : x + unit _ ρ ∈ Q) (hτ : x + unit _ τ ∈ Q)
      (hρτ : x + unit _ ρ + unit _ τ ∈ Q) :
      sp S.L S.k j ^ 2 * ‖MovedPlaquette.Dcov W X (a0 S) ρ τ x‖ ≤ α₁ := by
    have hn : ‖MovedPlaquette.Dcov W X (a0 S) ρ τ x‖ =
        (a0 S)⁻¹ ^ 2 * ‖Ad (U₀ ρ x) (B τ (x + unit _ ρ)) - B τ x‖ := by
      simp only [MovedPlaquette.Dcov, hX, hWU ρ x h₁ hρ, Ad_smul, ← smul_sub, norm_inv_a0_smul]
      ring
    rw [hn, ← mul_assoc, ← mul_pow, hspa]
    exact (le_add_of_nonneg_left (by positivity)).trans (hdiff τ ρ τ x h₁ hτ hτ hρ hρτ).2
  have hmove := MovedPlaquette.moved_plaquette G (NeZero.pos N) W hW X μ ν x (ρ := α₁)
    (α₀ := 10 * α) ha
    (by rw [hsp]; exact le_mul_of_one_le_left ha.le (one_le_pow₀ (by exact_mod_cast S.Lpos)))
    (by positivity) hα₁ (by rw [hplaqW]; exact hP₀) (hXle μ x h₁ h₂) (hXle ν _ h₂ h₄)
    (hXle μ _ h₃ h₄') (hXle ν x h₁ h₃) (hD μ ν h₂ h₃ h₄) (hD ν μ h₃ h₂ h₄')
    (by nlinarith [mul_nonneg hα₁ (Real.sqrt_nonneg N)]) (by linarith)
  rw [← hplaqV, hplaqW] at hmove
  rw [← sub_add_sub_cancel _ ((plaq U₀ μ ν x : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
    Matrix (Fin N) (Fin N) ℂ)]
  refine (hs_add_le _ _).trans ((add_le_add (hmove.1.trans hmove.2) hP₀).trans_eq ?_)
  ring

end WalkFamilies

/-! ### The cubes of the walks in a union of cubes of `π_n` -/

/-- **The placing of a window in one coordinate.**  Let the line be cut into intervals of the length
`P = ws`, `w` odd and at least `20`, with the centres `rP`.  For `0 ≤ δ ≤ s` the points `t` and
`t + δ` lie in a window of the length `20s` centred at a half-odd multiple of `s`, each point of
which lies in the interval of `t` or in that of `t + δ`. -/
theorem exists_window_of_odd {s P t δ : ℝ} {w : ℕ} (hs : 0 < s) (hw : Odd w) (hw' : 20 ≤ w)
    (hP : P = w * s) (hδ : 0 ≤ δ) (hδs : δ ≤ s) :
    ∃ z : ℤ, |t - s * (z + 1 / 2)| ≤ 10 * s ∧ |t + δ - s * (z + 1 / 2)| ≤ 10 * s ∧
      ∀ y, |y - s * (z + 1 / 2)| ≤ 10 * s →
        ∃ r : ℤ, |y - r * P| ≤ P / 2 ∧ (|t - r * P| ≤ P / 2 ∨ |t + δ - r * P| ≤ P / 2) := by
  obtain ⟨h, hh⟩ := hw
  have hwR : (w : ℝ) = 2 * h + 1 := by exact_mod_cast hh
  have hh' : (10 : ℝ) ≤ h := by exact_mod_cast (show 10 ≤ h by omega)
  have hP₀ : 0 < P := by rw [hP, hwR]; positivity
  have hP₂ : 20 * s ≤ P := by rw [hP, hwR]; nlinarith
  have hPh : P = 2 * (h * s) + s := by rw [hP, hwR]; ring
  have hhs : 10 * s ≤ h * s := mul_le_mul_of_nonneg_right hh' hs.le
  -- the interval of `t`, and the position `u` of `t` in it
  obtain ⟨r, hr⟩ : ∃ r : ℤ, |t - r * P| ≤ P / 2 := by
    refine ⟨round (t / P), ?_⟩
    have e : t - round (t / P) * P = (t / P - round (t / P)) * P := by field_simp
    rw [e, abs_mul, abs_of_pos hP₀]
    nlinarith [abs_sub_round (t / P)]
  have hr' := abs_le.1 hr
  have hcen (k : ℤ) : s * (((r * (2 * h + 1) - h - 1 + k : ℤ) : ℝ) + 1 / 2) =
      r * P - P / 2 + k * s := by
    rw [hPh]; push_cast; ring
  rcases le_or_gt (t + δ) (r * P + P / 2) with hin | hout
  · -- both points lie in the interval `r`
    obtain ⟨k, hk₁, hk₂, hk₃, hk₄⟩ : ∃ k : ℤ, (10 : ℝ) ≤ k ∧ k ≤ 2 * (h : ℝ) + 1 - 10 ∧
        |t - (r * P - P / 2 + k * s)| ≤ 10 * s ∧ |t + δ - (r * P - P / 2 + k * s)| ≤ 10 * s := by
      rcases le_or_gt t (r * P - P / 2 + 10 * s) with h₁ | h₁
      · refine ⟨10, by norm_num, by push_cast; linarith, ?_, ?_⟩ <;> rw [abs_le] <;> push_cast <;>
          constructor <;> linarith
      rcases le_or_gt (r * P + P / 2 - 10 * s) t with h₂ | h₂
      · refine ⟨2 * h + 1 - 10, by push_cast; linarith, by push_cast; linarith, ?_, ?_⟩ <;>
          rw [abs_le] <;> push_cast <;> constructor <;> linarith
      · set u := (t - (r * P - P / 2)) / s with hu
        have hus : u * s = t - (r * P - P / 2) := by rw [hu]; field_simp
        have hf₁ := mul_le_mul_of_nonneg_right (Int.floor_le u) hs.le
        have hf₂ := mul_lt_mul_of_pos_right (Int.lt_floor_add_one u) hs
        refine ⟨⌊u⌋, ?_, ?_, ?_, ?_⟩
        · have : (10 : ℤ) ≤ ⌊u⌋ := Int.le_floor.2 (by
            rw [hu, le_div_iff₀ hs]; push_cast; linarith)
          exact_mod_cast this
        · refine (Int.floor_le u).trans ?_
          rw [hu, div_le_iff₀ hs]
          nlinarith
        · rw [abs_le]; constructor <;> linarith
        · rw [abs_le]; constructor <;> linarith
    refine ⟨r * (2 * h + 1) - h - 1 + k, ?_⟩
    rw [hcen k]
    refine ⟨hk₃, hk₄, fun y hy ↦ ⟨r, ?_, Or.inl hr⟩⟩
    have hy' := abs_le.1 hy
    have h₁ := mul_le_mul_of_nonneg_right hk₁ hs.le
    have h₂ := mul_le_mul_of_nonneg_right hk₂ hs.le
    rw [abs_le]; constructor <;> nlinarith
  · -- the face between the intervals `r` and `r + 1` lies between the points
    have hnext : |t + δ - ((r + 1 : ℤ) : ℝ) * P| ≤ P / 2 := by
      rw [abs_le]; push_cast; constructor <;> linarith
    refine ⟨r * (2 * h + 1) - h - 1 + (2 * h + 1), ?_⟩
    have hface : r * P - P / 2 + ((2 * h + 1 : ℤ) : ℝ) * s = r * P + P / 2 := by
      push_cast; linarith
    rw [hcen (2 * h + 1), hface]
    refine ⟨?_, ?_, fun y hy ↦ ?_⟩
    · rw [abs_le]; constructor <;> linarith
    · rw [abs_le]; constructor <;> linarith
    have hy' := abs_le.1 hy
    rcases le_or_gt y (r * P + P / 2) with h₁ | h₁
    · exact ⟨r, abs_le.2 ⟨by linarith, by linarith⟩, Or.inl hr⟩
    · refine ⟨r + 1, abs_le.2 ⟨?_, ?_⟩, Or.inr hnext⟩ <;> push_cast <;> linarith

namespace Lattices.SeqDom

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}

/-- **Each half-odd multiple of `M_w a_n` is a coordinate of centres of walk cubes** of the scale
`n` (Core `def:walk-cubes`(i)). -/
theorem exists_cube_center_eq {n : ℕ} (hn : n ≤ S.k) (z : Fin 4 → ℤ) :
    ∃ q : Cube S hM hR, (q.1 : ℕ) = n ∧
      ∀ i, cubeC hM hR (q := q) i = ((sM S n * (z i + 1 / 2) : ℝ) : AddCircle (ellT S.L S.mT)) := by
  refine ⟨⟨⟨n, Nat.lt_succ_of_le hn⟩, fun i ↦ (z i : ZMod _)⟩, rfl, fun i ↦ ?_⟩
  set P := (toScales S hM hR).P n
  have hP : ellT S.L S.mT = P * sM S n := ((toScales S hM hR).hP n hn).2
  have : NeZero P := ⟨by have := ((toScales S hM hR).hP n hn).1; omega⟩
  change ((sM S n * ((((z i : ZMod P)).val : ℝ) + 1 / 2) : ℝ) : AddCircle (ellT S.L S.mT)) = _
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  have hval : (((z i : ZMod P)).val : ℤ) = z i % P := ZMod.val_intCast _
  have hdiv : (((z i : ZMod P)).val : ℝ) = z i - P * (z i / P : ℤ) := by
    have h := Int.emod_add_mul_ediv (z i) P
    have h' : (((z i : ZMod P)).val : ℤ) = z i - P * (z i / P) := by rw [hval]; linarith
    exact_mod_cast h'
  refine ⟨-(z i / P), ?_⟩
  rw [hdiv, hP, zsmul_eq_mul]
  push_cast
  ring

/-- **Each walk cube of the scale of the layer is a cube of `𝒟`** (Core `def:walk-cubes`(i)), when
the layer `Γ_n` is the torus and `n ≥ 1`.  The Dirichlet domain restricts the cubes of the scale
zero only. -/
theorem inD_of_layer_eq_univ {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
    {n : ℕ} (hn : 1 ≤ n) (hΩ : S.Ω n = Set.univ) (hΩ' : S.Ω (n + 1) = ∅) {q : Cube S hM hR}
    (hq : (q.1 : ℕ) = n) : (toDomainsDirichlet S hM hR hD).InD q := by
  refine ⟨fun _ ↦ true, fun y _ ↦ ?_, fun h ↦ ?_, fun h ↦ by omega⟩
  · change qT (ellT S.L S.mT) y ∈ S.Ω (q.1 : ℕ)
    rw [hq, hΩ]
    trivial
  · have hmem : qT (ellT S.L S.mT) _ ∈ S.Ω ((q.1 : ℕ) + 1) :=
      h (PartitionUnity.mem_gcube_self (toScales S hM hR) _ _)
    rw [hq, hΩ'] at hmem
    exact hmem

/-- The corner of the plaquette `p_{μν}(x)` which is moved from `x` in the direction `μ` if `a`, and
in the direction `ν` if `b`. -/
private def corner (x : Site (SequenceAverages.N0 S)) (μ ν : Fin 4) (a b : Bool) :
    Site (SequenceAverages.N0 S) :=
  x + (if a then unit _ μ else 0) + if b then unit _ ν else 0

private theorem plaqIn_iff_corner {R : Set (Site (SequenceAverages.N0 S))} {μ ν : Fin 4}
    {x : Site (SequenceAverages.N0 S)} : PlaqIn R μ ν x ↔ ∀ a b, corner x μ ν a b ∈ R := by
  simp [corner, PlaqIn, and_assoc, and_left_comm]

/-- The coordinates of a corner, with their lifts to the line. -/
private theorem ef_corner {μ ν : Fin 4} (hμν : μ ≠ ν) (x : Site (SequenceAverages.N0 S))
    (a b : Bool) (i : Fin 4) :
    S.ef (corner x μ ν a b) i = (((x i).val * a0 S +
      if (if i = μ then a else b) then (if i = μ ∨ i = ν then a0 S else 0) else 0 : ℝ) :
        AddCircle (ellT S.L S.mT)) := by
  have hunit (c : Bool) (y : Site (SequenceAverages.N0 S)) (ρ : Fin 4) :
      S.ef (y + if c then unit _ ρ else 0) i =
        S.ef y i + ((if c ∧ i = ρ then a0 S else 0 : ℝ) : AddCircle (ellT S.L S.mT)) := by
    cases c
    · simp
    · rw [ite_eq_left rfl, ef_add_unit S y ρ i]
      rw [Int.cast_add, add_mul, AddCircle.coe_add, Int.cast_natCast]
      refine congrArg (fun t : ℝ ↦ S.ef y i + (t : AddCircle (ellT S.L S.mT))) ?_
      by_cases h : i = ρ <;> simp [h, a0]
  have hx₀ : S.ef x i = (((x i).val * a0 S : ℝ) : AddCircle (ellT S.L S.mT)) := rfl
  rw [corner, hunit, hunit, hx₀, ← AddCircle.coe_add, ← AddCircle.coe_add, add_assoc]
  congr 2
  by_cases hi : i = μ
  · subst hi; cases a <;> simp [hμν]
  · by_cases hi' : i = ν
    · subst hi'; cases b <;> simp [hi]
    · simp [hi, hi']

/-- **Each plaquette in a union `Y` of cubes of `π_n` lies in a cube `□̃⁹ ⊆ Y` of the walks** (Core
`def:walk-cubes`(i), `def:parameter-operators`(i)), when the block size `M = L^m` of `π_n` is at
least `20 M_w`.  The plaquette may cross from one cube of `π_n` to another, and it may lie at the
boundary of `Y`. -/
theorem exists_cube_of_plaqIn {m n : ℕ} (hn : n ≤ S.k) (hmn : m + n ≤ S.mT + S.k)
    (hM₂₀ : 20 * S.L ^ S.mM ≤ S.L ^ m) {Y : Set (Tor (ellT S.L S.mT))}
    (hY : WilsonLoop.IsCellUnion S m n Y) {μ ν : Fin 4} (hμν : μ ≠ ν)
    {x : Site (SequenceAverages.N0 S)} (hx : PlaqIn (S.ef ⁻¹' Y) μ ν x) :
    ∃ q : Cube S hM hR, (q.1 : ℕ) = n ∧ enl q 9 ⊆ S.ef ⁻¹' Y ∧ PlaqIn (enl q 9) μ ν x := by
  classical
  have ha := a0_pos S
  have hsp := Lattices.sp_pos (k := S.k) S.Lpos n
  have hMw : 1 ≤ S.L ^ S.mM := Nat.one_le_pow _ _ S.Lpos
  have hs : 0 < sM S n := mul_pos (by exact_mod_cast hMw) hsp
  have has : a0 S ≤ sM S n := by
    have h₁ : a0 S ≤ sp S.L S.k n := by
      change a0 S ≤ (S.L : ℝ) ^ n * a0 S
      exact le_mul_of_one_le_left ha.le (one_le_pow₀ (by exact_mod_cast S.Lpos))
    exact h₁.trans (le_mul_of_one_le_left hsp.le (by exact_mod_cast hMw))
  have hw : S.mM ≤ m := (Nat.pow_le_pow_iff_right (by have := S.three_le_L; omega)).1
    (le_trans (by omega) hM₂₀)
  have hpow : S.L ^ m = S.L ^ (m - S.mM) * S.L ^ S.mM := by
    rw [← pow_add, Nat.sub_add_cancel hw]
  have hP : piSide (S := S) m n = ((S.L ^ (m - S.mM) : ℕ) : ℝ) * sM S n := by
    change ((S.L ^ m : ℕ) : ℝ) * sp S.L S.k n = _ * (((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k n)
    rw [hpow]; push_cast; ring
  have hw₂₀ : 20 ≤ S.L ^ (m - S.mM) := by
    rw [hpow] at hM₂₀
    exact Nat.le_of_mul_le_mul_right hM₂₀ hMw
  set δ : Fin 4 → ℝ := fun i ↦ if i = μ ∨ i = ν then a0 S else 0 with hδ
  have hδ₀ (i) : 0 ≤ δ i := by rw [hδ]; dsimp only; split_ifs <;> linarith
  have hδs (i) : δ i ≤ sM S n := by rw [hδ]; dsimp only; split_ifs <;> linarith
  choose z hz₁ hz₂ hz using fun i ↦ exists_window_of_odd (t := (x i).val * a0 S) hs
    (S.L_odd.pow (n := m - S.mM)) hw₂₀ hP (hδ₀ i) (hδs i)
  obtain ⟨q, hq, hc⟩ := exists_cube_center_eq (hM := hM) (hR := hR) hn z
  have hrad : ((9 : ℕ) + 1 : ℝ) * sM S q.1 = 10 * sM S n := by rw [hq]; norm_num
  refine ⟨q, hq, fun y hy ↦ ?_, ?_⟩
  · -- a site of the cube lies in the cube of `π_n` of a corner
    have hy' : dist (S.ef y) (cubeC hM hR (q := q)) ≤ 10 * sM S n := hrad ▸ hy
    have hlift (i : Fin 4) : ∃ t : ℝ, S.ef y i = (t : AddCircle (ellT S.L S.mT)) ∧
        |t - sM S n * (z i + 1 / 2)| ≤ 10 * sM S n := by
      have h := (norm_le_pi_norm (S.ef y - cubeC hM hR (q := q)) i).trans
        ((dist_eq_norm _ _).symm.trans_le hy')
      have e : (S.ef y - cubeC hM hR (q := q)) i =
          (((y i).val * a0 S - sM S n * (z i + 1 / 2) : ℝ) : AddCircle (ellT S.L S.mT)) := by
        rw [Pi.sub_apply, hc i, AddCircle.coe_sub]
        rfl
      rw [e, AddCircle.norm_eq] at h
      refine ⟨(y i).val * a0 S - round ((ellT S.L S.mT)⁻¹ *
        ((y i).val * a0 S - sM S n * (z i + 1 / 2))) * ellT S.L S.mT, ?_, ?_⟩
      · have hper (k : ℤ) : ((k * ellT S.L S.mT : ℝ) : AddCircle (ellT S.L S.mT)) = 0 := by
          rw [AddCircle.coe_eq_zero_iff]
          exact ⟨k, zsmul_eq_mul _ _⟩
        rw [AddCircle.coe_sub, hper, sub_zero]
        rfl
      · rwa [sub_right_comm]
    choose t ht ht' using hlift
    choose r hr hr' using fun i ↦ hz i (t i) (ht' i)
    -- the corner which in each direction is the end in the interval `r i`
    let e (i : Fin 4) : Bool :=
      !decide (|(x i).val * a0 S - r i * piSide (S := S) m n| ≤ piSide (S := S) m n / 2)
    have hy'Y := plaqIn_iff_corner.1 hx (e μ) (e ν)
    have hy'e (i : Fin 4) := ef_corner hμν x (e μ) (e ν) i
    set y' := corner x μ ν (e μ) (e ν)
    set c : Tor (ellT S.L S.mT) := fun i ↦ ((r i * piSide (S := S) m n : ℝ) : AddCircle _)
    have hcL : c ∈ Lat (ellT S.L S.mT) (piSide (S := S) m n) := fun i ↦ ⟨r i, rfl⟩
    have hside := (half_pos (piSide_pos (S := S) m n)).le
    have hyc : S.ef y ∈ cell (piSide (S := S) m n) c := by
      refine mem_cell.2 ((pi_norm_le_iff_of_nonneg hside).2 fun i ↦ ?_)
      rw [Pi.sub_apply, ht i, ← AddCircle.coe_sub]
      exact (norm_coe_le _).trans (hr i)
    have hy'c : S.ef y' ∈ cell (piSide (S := S) m n) c := by
      refine mem_cell.2 ((pi_norm_le_iff_of_nonneg hside).2 fun i ↦ ?_)
      rw [Pi.sub_apply, hy'e i, ← AddCircle.coe_sub]
      refine (norm_coe_le _).trans ?_
      have h := hr' i
      by_cases hi : i = μ ∨ i = ν
      · have hei : (if i = μ then e μ else e ν) = e i := by
          split_ifs with h₁
          · rw [h₁]
          · rw [hi.resolve_left h₁]
        rw [hei]
        by_cases h₁ : |(x i).val * a0 S - r i * piSide (S := S) m n| ≤ piSide (S := S) m n / 2
        · have he : e i = false := by simpa [e] using h₁
          simpa [he] using h₁
        · have he : e i = true := by simpa [e] using h₁
          simpa [he, hδ, hi] using h.resolve_left h₁
      · simpa [hδ, hi] using h
    obtain ⟨C, hC, rfl⟩ := hY
    obtain ⟨c', hc', hy'c'⟩ := Set.mem_iUnion₂.1 hy'Y
    obtain rfl := cell_unique hmn hcL (hC hc') hy'c hy'c'
    exact Set.mem_biUnion hc' hyc
  · -- the corners lie in the cube
    refine plaqIn_iff_corner.2 fun a b ↦ ?_
    change dist (S.ef _) (cubeC hM hR (q := q)) ≤ ((9 : ℕ) + 1 : ℝ) * sM S q.1
    rw [hrad, dist_eq_norm]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_
    rw [Pi.sub_apply, ef_corner hμν, hc i, ← AddCircle.coe_sub]
    refine (norm_coe_le _).trans ?_
    generalize (if i = μ then a else b) = d
    cases d
    · simpa using hz₁ i
    · simpa using hz₂ i

end Lattices.SeqDom

/-! ### The plaquettes of an admissible quadruple -/

/-- **The plaquettes of an admissible quadruple in the torus setting** (Core `prop:parameter-field`,
`cor:moved-plaquette`; Supplement `def:two-run-step`(ii)): let the layer `Γ_n`, `n ≥ 1`, be the
torus, let `Y` be a union of cubes of `π_n` of the block size `M ≥ 20 M_w`, and let a quadruple be
admissible on `Y` for the domains `𝔔_X` with the cube constant `c_□ ≤ 1/(5120√N)`.  Then the
plaquettes of its configuration with corners in `Y` are at most `10 c_□ (a₀/a_n)²`. -/
theorem WalkFamilies.plaqBoundHS_of_admissible {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : SeqDom}
    {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R} {ΩD : Set (Tor (ellT S.L S.mT))}
    {hD : GridDirichlet S hM hR ΩD} {m n RW RX : ℕ} {ccube cE γ β : ℝ} (hn : 1 ≤ n) (hnk : n ≤ S.k)
    (hΩ : S.Ω n = Set.univ) (hΩ' : S.Ω (n + 1) = ∅) (hmn : m + n ≤ S.mT + S.k)
    (hM₂₀ : 20 * S.L ^ S.mM ≤ S.L ^ m) (hc₀ : 0 ≤ ccube)
    (hc : ccube ≤ 1 / (5120 * Real.sqrt N)) {Y : Set (Tor (ellT S.L S.mT))}
    (hY : WilsonLoop.IsCellUnion S m n Y) {Φ : Quad S N}
    (hΦ : Admissible hD RW (QXT (hM := hM) (hR := hR) G ccube cE RX γ β) (S.ef ⁻¹' Y) Φ) :
    PlaqBoundHS Φ.U (S.ef ⁻¹' Y) (10 * ccube * (a0 S / sp S.L S.k n) ^ 2) := by
  intro μ ν x hx
  have hb : 0 ≤ 10 * ccube * (a0 S / sp S.L S.k n) ^ 2 := by positivity
  rcases eq_or_ne μ ν with rfl | hμν
  · rw [plaq_self, Units.val_one, sub_self, SupportCont.hs_zero]
    exact hb
  obtain ⟨q, hq, hqY, hqx⟩ := SeqDom.exists_cube_of_plaqIn (hM := hM) (hR := hR) hnk hmn hM₂₀ hY hμν
    hx
  have hmem : Φ ∈ QSmall G ccube 9 q := by
    have h := (hΦ q 0 (SeqDom.inD_of_layer_eq_univ hD hn hΩ hΩ' hq) (Nat.zero_le _) hqY).1
    rw [QY, ite_eq_left rfl] at h
    exact h.1
  obtain ⟨α, α₁, hα, hα₁, hlt, hsm⟩ := hmem
  refine (plaqBoundHS_of_smallCfg hα hα₁ (hlt.le.trans hc) hsm μ ν x hqx).trans ?_
  rw [hq]
  gcongr

end CoreLean
