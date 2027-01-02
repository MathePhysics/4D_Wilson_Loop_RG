module

public import CoreLean.WilsonLoop.Core.TwoRunWalkSetting
import CoreLean.CoverGeom
import CoreLean.WilsonLoop.Core.AdmissiblePlaquettes

/-!
# The plaquettes near a point of a cube of a walk

The estimates of the terms of one cube (Supplement `lem:two-run-one-cube`) use the gauge field near
the points of `□̃^{r+5}`, and a quadruple is admissible on a set `Y` which contains `□̃^{r+9}`.  The
smallness of the configuration is a condition on the cubes `□̃⁹ ⊆ Y` only.  This file finds such a
cube around each point of `□̃^{r+5}`, and so bounds the plaquettes near the point.

## Main statements

* `WalkFamilies.exists_cube_enl_nine_subset`: a cube `□̃'⁹ ⊆ □̃^{r+9}` around a point of `□̃^{r+5}`.
* `WalkFamilies.plaqBoundHS_near_of_admissible`: the plaquettes near the point.
* `WilsonLoop.TwoRunWalkSetting.IsAdmissible.plaqBoundHS_near`: the same for the quadruple of run B
  in the setting of two runs; `WilsonLoop.TwoRunWalkSetting.IsAdmissible.plaqBoundHS_two_mul_sp`
  within `2a_n`.

## Implementation notes

`WalkFamilies.plaqBoundHS_of_admissible` bounds the plaquettes in all of `Y`, for a union `Y` of
cubes of `π_n`.  Here `Y` is any set, as in `TwoRunWalkSetting`.

## References

* Supplement `lem:two-run-one-cube`, `def:two-run-step`.
* Core `def:walk-cubes`(i), (iv), `cor:moved-plaquette`.
-/

public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

open Lattices SeqDom SequenceAverages WalkLocal WalkFamilies BlockHolonomies WilsonLoop

variable {N : ℕ}

namespace WalkFamilies

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}

/-- An integer within `6` of a real number `t` and at most `r` in modulus, if `|t| ≤ r + 6`. -/
private theorem exists_int_near {t : ℝ} {r : ℕ} (ht : |t| ≤ r + 6) :
    ∃ k : ℤ, |(k : ℝ)| ≤ r ∧ |k - t| ≤ 6 := by
  obtain ⟨h₁, h₂⟩ := abs_le.1 ht
  rcases le_or_gt (r : ℝ) t with h | h
  · exact ⟨r, by simp, by rw [abs_le]; push_cast; constructor <;> linarith⟩
  rcases le_or_gt t (-r) with h' | h'
  · exact ⟨-r, by simp, by rw [abs_le]; push_cast; constructor <;> linarith⟩
  · have h₃ := Int.floor_le t
    have h₄ := Int.lt_floor_add_one t
    have h₅ : (-r : ℤ) ≤ ⌊t⌋ := Int.le_floor.2 (by push_cast; exact h'.le)
    have h₅' : (-r : ℝ) ≤ ⌊t⌋ := by exact_mod_cast h₅
    exact ⟨⌊t⌋, abs_le.2 ⟨h₅', by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩

/-- **A cube of a walk near a point of a larger cube** (Core `def:walk-cubes`(i)): for a point `w`
of `□̃^{r+5}` there is a cube `□'` of the same scale with `□̃'⁹ ⊆ □̃^{r+9}` such that `□̃'⁹`
contains the sites within `4 M_w a_n` of `w`. -/
theorem exists_cube_enl_nine_subset (q : Cube S hM hR) {r : ℕ} {w : Tor (ellT S.L S.mT)}
    (hw : dist w (cubeC hM hR (q := q)) ≤ ((r + 5 : ℕ) + 1 : ℝ) * sM S q.1) :
    ∃ q' : Cube S hM hR, (q'.1 : ℕ) = q.1 ∧ enl q' 9 ⊆ enl q (r + 9) ∧
      ∀ x, dist (S.ef x) w ≤ 4 * sM S q.1 → x ∈ enl q' 9 := by
  have hs : 0 < sM S q.1 := (WalkBridge.toScales S hM hR).s_pos q.1
  set s := sM S q.1
  have hq (i : Fin 4) : cubeC hM hR (q := q) i =
    ((s * (((q.2 i).val : ℝ) + 1 / 2) : ℝ) : AddCircle (ellT S.L S.mT)) := rfl
  -- the coordinates of `w` relative to the centre of the cube
  have hlift (i : Fin 4) : ∃ t : ℝ, w i - cubeC hM hR (q := q) i =
      ((s * t : ℝ) : AddCircle (ellT S.L S.mT)) ∧ |t| ≤ r + 6 := by
    have h := (norm_le_pi_norm (w - cubeC hM hR (q := q)) i).trans
      ((dist_eq_norm _ _).symm.trans_le hw)
    obtain ⟨t, ht, ht'⟩ := Cover.exists_rep_near (s * (((q.2 i).val : ℝ) + 1 / 2)) (w i)
    rw [← hq] at ht'
    refine ⟨t / s, ?_, ?_⟩
    · rw [mul_div_cancel₀ _ hs.ne', ht, AddCircle.coe_add, hq, add_sub_cancel_left]
    · rw [abs_div, abs_of_pos hs, div_le_iff₀ hs, ht']
      refine h.trans_eq ?_
      push_cast
      ring
  choose t ht ht' using hlift
  choose k hk hk' using fun i ↦ exists_int_near (ht' i)
  obtain ⟨q', hq', hc'⟩ := SeqDom.exists_cube_center_eq (hM := hM) (hR := hR)
    (Nat.le_of_lt_succ q.1.2) fun i ↦ ((q.2 i).val : ℤ) + k i
  have hcc (i : Fin 4) : cubeC hM hR (q := q') i - cubeC hM hR (q := q) i =
      ((s * k i : ℝ) : AddCircle (ellT S.L S.mT)) := by
    rw [hc' i, hq, ← AddCircle.coe_sub]
    congr 1
    push_cast
    ring
  have hd : dist (cubeC hM hR (q := q')) (cubeC hM hR (q := q)) ≤ r * s := by
    rw [dist_eq_norm]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_
    rw [Pi.sub_apply, hcc]
    refine (norm_coe_le _).trans ?_
    rw [abs_mul, abs_of_pos hs, mul_comm]
    exact mul_le_mul_of_nonneg_right (hk i) hs.le
  have hd' : dist (cubeC hM hR (q := q')) w ≤ 6 * s := by
    rw [dist_eq_norm]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_
    have e : (cubeC hM hR (q := q') - w) i =
        ((s * (k i - t i) : ℝ) : AddCircle (ellT S.L S.mT)) := by
      rw [mul_sub, AddCircle.coe_sub, ← hcc, ← ht, Pi.sub_apply]
      abel
    rw [e]
    refine (norm_coe_le _).trans ?_
    rw [abs_mul, abs_of_pos hs, mul_comm]
    exact mul_le_mul_of_nonneg_right (hk' i) hs.le
  refine ⟨q', hq', fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hx' : dist (S.ef x) (cubeC hM hR (q := q')) ≤ ((9 : ℕ) + 1 : ℝ) * sM S q'.1 := hx
    rw [hq'] at hx'
    change dist (S.ef x) (cubeC hM hR (q := q)) ≤ ((r + 9 : ℕ) + 1 : ℝ) * s
    refine (dist_triangle _ _ _).trans ((add_le_add hx' hd).trans_eq ?_)
    push_cast
    ring
  · change dist (S.ef x) (cubeC hM hR (q := q')) ≤ ((9 : ℕ) + 1 : ℝ) * sM S q'.1
    rw [hq']
    refine (dist_triangle _ w _).trans ((add_le_add hx ((dist_comm _ _).trans_le hd')).trans_eq ?_)
    push_cast
    ring

/-- **The plaquettes near a point of a cube of a walk** (Supplement `lem:two-run-one-cube`; Core
`def:walk-cubes`(iv), `cor:moved-plaquette`): in the torus setting, for a quadruple which is
admissible on `Y` and a cube with `□̃^{r+9} ⊆ Y`, the plaquettes within `4 M_w a_n` of a point of
`□̃^{r+5}` are at most `10 c_□ (a₀/a_n)²`.  The set `Y` need not be a union of cubes. -/
theorem plaqBoundHS_near_of_admissible [NeZero N] {G : GaugeGroup N}
    {ΩD : Set (Tor (ellT S.L S.mT))} {hD : WalkBridge.GridDirichlet S hM hR ΩD} {n RW RX : ℕ}
    {ccube cE γ β : ℝ} (hn : 1 ≤ n) (hΩ : S.Ω n = Set.univ) (hΩ' : S.Ω (n + 1) = ∅)
    (hc : ccube ≤ 1 / (5120 * Real.sqrt N)) {Y : Set (Site (SequenceAverages.N0 S))} {Φ : Quad S N}
    (hΦ : Admissible hD RW (QXT (hM := hM) (hR := hR) G ccube cE RX γ β) Y Φ)
    {q : Cube S hM hR} (hq : (q.1 : ℕ) = n) {r : ℕ} (hY : enl q (r + 9) ⊆ Y)
    {w : Tor (ellT S.L S.mT)}
    (hw : dist w (cubeC hM hR (q := q)) ≤ ((r + 5 : ℕ) + 1 : ℝ) * sM S q.1) :
    PlaqBoundHS Φ.U {x | dist (S.ef x) w ≤ 4 * sM S n}
      (10 * ccube * (a0 S / sp S.L S.k n) ^ 2) := by
  obtain ⟨q', hq', hsub, hnear⟩ := exists_cube_enl_nine_subset q hw
  have hmem : Φ ∈ QSmall G ccube 9 q' := by
    have h := (hΦ q' 0 (SeqDom.inD_of_layer_eq_univ hD hn hΩ hΩ' (hq'.trans hq)) (Nat.zero_le _)
      (hsub.trans hY)).1
    rw [QY, ite_eq_left rfl] at h
    exact h.1
  obtain ⟨α, α₁, hα, hα₁, hlt, hsm⟩ := hmem
  have h := plaqBoundHS_of_smallCfg hα hα₁ (hlt.le.trans hc) hsm
  rw [hq', hq] at h
  rw [hq] at hnear
  refine h.mono hnear ?_
  gcongr

end WalkFamilies

namespace WilsonLoop

variable [NeZero N] {G : GaugeGroup N}

/-- **The plaquettes of run B near a point of a cube of run A** (Supplement
`lem:two-run-one-cube`), for an admissible setting: within `4 M_w a_n` of a site of `□̃^{r+5}` they
are at most `10 c_□ (a_{-1}/a_n)²`, if the cube `□̃^{r+9}` of run B lies in `Y`. -/
theorem TwoRunWalkSetting.IsAdmissible.plaqBoundHS_near {W : TwoRunWalkSetting N}
    {L RW RX m₀ e₀ mM : ℕ} {β cc cE γ : ℝ} (hW : W.IsAdmissible G L RW RX m₀ e₀ mM β cc cE γ)
    (hcc : cc ≤ 1 / (5120 * Real.sqrt N)) {q : DCube W.hD} {q' : DCube W.hD'}
    (hq : IsSameCube W.sh q.1 q'.1) {r : ℕ} (hY : enl q'.1 (r + 9) ⊆ W.sh.fine.ef ⁻¹' W.Y)
    {y : Site (SequenceAverages.N0 W.A)} (hy : y ∈ enl q.1 (r + 5)) :
    PlaqBoundHS W.Φ.U {x | dist (W.sh.fine.ef x) (W.A.ef y) ≤ 4 * sM W.A W.n}
      (10 * cc * (a0 W.sh.fine / sp W.A.L W.A.k W.n) ^ 2) := by
  have hs : sM W.sh.fine (W.n + 1) = sM W.A W.n :=
    congrArg (((W.A.L ^ W.A.mM : ℕ) : ℝ) * ·) (W.A.sp_shift W.n)
  have hsp : sp W.sh.fine.L W.sh.fine.k (W.n + 1) = sp W.A.L W.A.k W.n := W.A.sp_shift W.n
  have hscale := W.torus.scale_fine_eq q'.2
  have hy' : dist (W.A.ef y) (cubeC (S := W.sh.fine) W.hM' W.hR' (q := q'.1)) ≤
      ((r + 5 : ℕ) + 1 : ℝ) * sM W.sh.fine q'.1.1 := by
    rw [hscale, hs, hq.2, ← W.torus.scale_eq q.2]
    exact hy
  have h := plaqBoundHS_near_of_admissible (S := W.sh.fine) (Nat.succ_pos _)
    (W.torus.isFull_fine.Ω_eq_univ_of_le le_rfl)
    (W.torus.isFull_fine.Ω_eq_empty_of_lt (Nat.lt_succ_self _)) hcc
    (hW.admB β (Or.inl rfl)) hscale hY hy'
  rwa [hs, hsp] at h

/-- The plaquettes of run B within `2a_n` of a point of a cube of run A, for an admissible setting
(Supplement `lem:two-run-calculus`). -/
theorem TwoRunWalkSetting.IsAdmissible.plaqBoundHS_two_mul_sp {W : TwoRunWalkSetting N}
    {L RW RX m₀ e₀ mM : ℕ} {β cc cE γ : ℝ} (hW : W.IsAdmissible G L RW RX m₀ e₀ mM β cc cE γ)
    (hcc : cc ≤ 1 / (5120 * Real.sqrt N)) {q : DCube W.hD} {q' : DCube W.hD'}
    (hq : IsSameCube W.sh q.1 q'.1) {r : ℕ} (hY : enl q'.1 (r + 9) ⊆ W.sh.fine.ef ⁻¹' W.Y)
    {y : Site (SequenceAverages.N0 W.A)} (hy : y ∈ enl q.1 (r + 5)) :
    PlaqBoundHS W.Φ.U {z | dist (W.sh.fine.ef z) (W.A.ef y) ≤ 2 * sp W.A.L W.A.k W.n}
      (10 * cc * (a0 W.sh.fine / sp W.A.L W.A.k W.n) ^ 2) := by
  refine (hW.plaqBoundHS_near hcc hq hY hy).mono (Set.ofPred_subset_ofPred.2 fun z hz ↦
    hz.trans ?_) le_rfl
  have h12 : (12 : ℝ) ≤ ((W.A.L ^ W.A.mM : ℕ) : ℝ) := by exact_mod_cast W.hM
  have hsp := SeqDom.sp_pos (k := W.A.k) W.A.Lpos W.n
  rw [sM]
  nlinarith

end WilsonLoop

end CoreLean
