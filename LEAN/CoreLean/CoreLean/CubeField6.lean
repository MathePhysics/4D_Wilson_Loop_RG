module

public import CoreLean.NearGeom
public import CoreLean.NearGraph
public import CoreLean.TermGeometry2
public import CoreLean.CubeField5

@[expose] public section

/-! # `lem:cube-field`: the two functions

BALABAN_CORE.tex (`959793639893`), proof of `lem:cube-field`, "The two functions": "The function `ζ_□` vanishes outside
the cube of the radius `⅔Ma_n` about `y_□`, and `ζ̃_□` outside that of the radius `(4 + ⅔)Ma_n`, while `□^{∼4}` has the
radius `5Ma_n` and `⅓Ma_n ⩾ 2a_n`; `ζ̃_□ = 1` where `|x_μ − y_{□,μ}| ⩽ (4 + ⅓)Ma_n` for all `μ`, in particular on
`□^{∼3}` … so their partial derivatives of the first and the second order are at most `5/(Ma_n)` and `25/(Ma_n)²`, and
the three bounds hold with `c_ζ = 25` in the unit `a_n`, as `M ⩾ 1`."

* `fwp_zeta_bounds`: a function `F_w` of `FwP` with values in `[0, 1]` on the torus of the cubes of the step (side
  `s = Ma_n`, `M ⩾ 6`) satisfies the last three bounds of `eq:direct-field` in the unit `a_n` (`ZetaBounds`) with a
  number `c_ζ` depending on `ζ₀` only, by `FwP_bounds` and `path_step`, `path_d2`; the core's `25` is impossible for
  the bound of `ζ₀''` (FINDINGS, `def:step-cubes`), and `c_ζ` takes its place.
* `stepZeta_bounds`, `outerZeta_bounds`: `ζ_□` and `ζ̃_□` (`outerZeta_eq`, `q ⩾ 12`) are such functions.
* `stepZeta_deep`, `outerZeta_deep`: where they do not vanish, the points within `2a_n` lie in `□^{∼4}`;
  `outerZeta_one`: `ζ̃_□ = 1` on `□^{∼3}`. -/

open Set
open scoped BigOperators

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex StepCubes

/-- **The bounds of `ζ` for a function `F_w` of the cubes of the step** (see the module documentation). -/
theorem fwp_zeta_bounds : ∃ cζ : ℝ, 0 < cζ ∧ ∀ (S : SeqDom) {n : ℕ}, n ≤ S.k → 6 ≤ S.L ^ S.mM →
    ∀ (w : (Fin 4 → Fin (stepQ S n)) → ℝ), (∀ k, 0 ≤ w k) → (∀ k, w k ≤ 1) →
    (∀ x : Site (SequenceAverages.N0 S), 0 ≤ FwP (ellT S.L S.mT) (stepSide S n) w (S.ef x) ∧
      FwP (ellT S.L S.mT) (stepSide S n) w (S.ef x) ≤ 1) →
    ∀ X, ZetaBounds S X n cζ (fun x => FwP (ellT S.L S.mT) (stepSide S n) w (S.ef x)) := by
  obtain ⟨K₁, K₂, hK₁0, hK₂0, hK₁, hK₂⟩ := zeta0_diff_bounds
  set A₀ : ℝ := 2 * K₁ + 6 with hA₀
  set B₀ : ℝ := max (2 * K₂ + 24 * K₁ + 72) ((2 * K₁ + 6) ^ 2) with hB₀
  have hA₀0 : 0 < A₀ := by rw [hA₀]; linarith
  have hB₀0 : 0 ≤ B₀ := le_trans (by positivity) (le_max_right _ _)
  refine ⟨A₀ + B₀, by linarith, ?_⟩
  intro S n hn hM w hw0 hw1 hF X
  have hs := stepSide_pos S n
  have hp := ellT_eq_stepQ S hn
  have hq := two_le_stepQ S n
  have ha := a0_pos S
  obtain ⟨hstep, hd2⟩ := FwP_bounds hq hs hp hK₁0 hK₂0 hK₁ hK₂ w hw0 hw1
  set F := FwP (ellT S.L S.mT) (stepSide S n) w with hFdef
  -- the sizes: `s = Ma_n`, `a_n = L^na₀`
  have hspn := Lattices.sp_pos (k := S.k) S.Lpos n
  have hsp : sp S.L S.k n = (S.L : ℝ) ^ n * a0 S := WalkFamilies.sp_eq_a0 n
  have hsM : stepSide S n = (S.L : ℝ) ^ S.mM * sp S.L S.k n := rfl
  have hM6 : (6 : ℝ) ≤ (S.L : ℝ) ^ S.mM := by exact_mod_cast hM
  have hLn : (1 : ℝ) ≤ (S.L : ℝ) ^ n := one_le_pow₀ (by exact_mod_cast S.Lpos)
  have hLn0 : (0 : ℝ) < (S.L : ℝ) ^ n := by linarith only [hLn]
  have hspn_s : sp S.L S.k n ≤ stepSide S n := by rw [hsM]; nlinarith only [hM6, hspn]
  have ha_s : (S.L : ℝ) ^ n * a0 S ≤ stepSide S n := by rw [← hsp]; exact hspn_s
  have ha6 : a0 S ≤ stepSide S n / 6 := by
    have : a0 S ≤ sp S.L S.k n := by rw [hsp]; nlinarith only [hLn, ha]
    rw [hsM]; nlinarith only [this, hM6, hspn]
  have b1 := path_step F (A := A₀ / stepSide S n) hstep
  have b3 : ∀ μ, ∀ y y' : Tor (ellT S.L S.mT),
      |F (shiftG y' μ (a0 S)) - F y' - (F (shiftG y μ (a0 S)) - F y)| ≤
        B₀ / stepSide S n ^ 2 * |a0 S| * l1T (y' - y) := fun μ =>
    path_d2 F μ (a0 S) (fun y ν δ => hd2 μ (a0 S) (by rw [abs_of_pos ha]; exact ha6) y ν δ)
  have hl := fun y y' : Site (SequenceAverages.N0 S) => l1T_ef (S := S) y y'
  refine ⟨fun y _ => hF y, fun y _ y' _ => ?_, fun μ y y' _ _ _ _ => ?_, fun μ y _ _ => ?_⟩
  · -- `|ζ(y') − ζ(y)| ⩽ (A₀/s)a₀d₁ ⩽ c_ζd₁/L^n`
    refine (b1 (S.ef y) (S.ef y')).trans ?_
    rw [hl, d1_comm']
    have hd : (0 : ℝ) ≤ Blocks.d1 y y' := Nat.cast_nonneg _
    rw [div_mul_eq_mul_div, div_le_iff₀ hs]
    calc A₀ * (Blocks.d1 y y' * a0 S) ≤ (A₀ + B₀) * (Blocks.d1 y y' * a0 S) := by
          gcongr; linarith only [hB₀0]
      _ = (A₀ + B₀) * ((Blocks.d1 y y' : ℝ) / (S.L : ℝ) ^ n) * ((S.L : ℝ) ^ n * a0 S) := by
          field_simp
      _ ≤ (A₀ + B₀) * ((Blocks.d1 y y' : ℝ) / (S.L : ℝ) ^ n) * stepSide S n := by
          gcongr
  · -- the second differences
    unfold dZeta
    have h := b3 μ (S.ef y) (S.ef y')
    rw [← ef_add_unit_shift, ← ef_add_unit_shift, hl, d1_comm', abs_of_pos ha] at h
    have e : (F (S.ef (y' + unit _ μ)) - F (S.ef y')) / a0 S - (F (S.ef (y + unit _ μ)) - F (S.ef y)) / a0 S =
        (a0 S)⁻¹ * (F (S.ef (y' + unit _ μ)) - F (S.ef y') - (F (S.ef (y + unit _ μ)) - F (S.ef y))) := by
      field_simp
    rw [e, abs_mul, abs_inv, abs_of_pos ha]
    have hd : (0 : ℝ) ≤ Blocks.d1 y y' := Nat.cast_nonneg _
    calc (a0 S)⁻¹ * |F (S.ef (y' + unit _ μ)) - F (S.ef y') - (F (S.ef (y + unit _ μ)) - F (S.ef y))|
        ≤ (a0 S)⁻¹ * (B₀ / stepSide S n ^ 2 * a0 S * (Blocks.d1 y y' * a0 S)) :=
          mul_le_mul_of_nonneg_left h (inv_nonneg.2 ha.le)
      _ = B₀ * (Blocks.d1 y y' * a0 S) / stepSide S n ^ 2 := by field_simp
      _ ≤ (A₀ + B₀) * ((Blocks.d1 y y' : ℝ) / (S.L : ℝ) ^ n) / sp S.L S.k n := by
          rw [div_le_div_iff₀ (by positivity) hspn]
          have k1 : B₀ ≤ A₀ + B₀ := by linarith only [hA₀0]
          have k2 : (S.L : ℝ) ^ n * a0 S * sp S.L S.k n ≤ stepSide S n ^ 2 := by
            have := mul_le_mul ha_s hspn_s hspn.le hs.le
            nlinarith only [this]
          have e2 : (A₀ + B₀) * ((Blocks.d1 y y' : ℝ) / (S.L : ℝ) ^ n) * stepSide S n ^ 2 =
              (A₀ + B₀) * (Blocks.d1 y y') * (stepSide S n ^ 2 / (S.L : ℝ) ^ n) := by ring
          rw [e2]
          have k3 : a0 S * sp S.L S.k n ≤ stepSide S n ^ 2 / (S.L : ℝ) ^ n := by
            rw [le_div_iff₀ hLn0]; nlinarith only [k2]
          have := mul_le_mul k1 (mul_le_mul_of_nonneg_left k3 hd) (by positivity) (by linarith only [hA₀0, hB₀0])
          nlinarith only [this]
  · -- the first differences
    unfold dZeta
    have h := hstep (S.ef y) μ (a0 S)
    rw [← ef_add_unit_shift, abs_of_pos ha] at h
    rw [abs_div, abs_of_pos ha, div_le_iff₀ ha]
    calc |F (S.ef (y + unit _ μ)) - F (S.ef y)| ≤ A₀ / stepSide S n * a0 S := h
      _ ≤ (A₀ + B₀) / sp S.L S.k n * a0 S := by
          gcongr
          linarith only [hB₀0]

variable (S : SeqDom)

/-- **`ζ_□` satisfies the bounds of `ζ`.** -/
theorem stepZeta_bounds : ∃ cζ : ℝ, 0 < cζ ∧ ∀ (S : SeqDom) {n : ℕ}, n ≤ S.k → 6 ≤ S.L ^ S.mM →
    ∀ (k : Fin 4 → Fin (stepQ S n)) X, ZetaBounds S X n cζ (stepZeta S n k) := by
  obtain ⟨cζ, hcζ, h⟩ := fwp_zeta_bounds
  refine ⟨cζ, hcζ, fun S n hn hM k X => ?_⟩
  have e : stepZeta S n k = fun x => FwP (ellT S.L S.mT) (stepSide S n) (fun k' => if k' = k then 1 else 0)
      (S.ef x) := funext fun x => scaleZeta_eq (S := S) n k (S.ef x)
  rw [e]
  refine h S hn hM _ (fun _ => by split_ifs <;> norm_num) (fun _ => by split_ifs <;> norm_num) (fun x => ?_) X
  rw [← scaleZeta_eq]
  exact ⟨cubeZeta_nonneg _ _ _ _, cubeZeta_le_one _ _ _ _⟩

/-- **`ζ̃_□` satisfies the bounds of `ζ`**, for `q ⩾ 12`. -/
theorem outerZeta_bounds : ∃ cζ : ℝ, 0 < cζ ∧ ∀ (S : SeqDom) {n : ℕ}, n ≤ S.k → 6 ≤ S.L ^ S.mM → 12 ≤ stepQ S n →
    ∀ (k : Fin 4 → Fin (stepQ S n)) X, ZetaBounds S X n cζ (outerZeta S n k) := by
  obtain ⟨cζ, hcζ, h⟩ := fwp_zeta_bounds
  refine ⟨cζ, hcζ, fun S n hn hM hq k X => ?_⟩
  have e : outerZeta S n k = fun x => FwP (ellT S.L S.mT) (stepSide S n) (nbWeight S n k) (S.ef x) :=
    funext fun x => outerZeta_eq S hn hq k x
  have h01 : ∀ x, 0 ≤ outerZeta S n k x ∧ outerZeta S n k x ≤ 1 := fun x =>
    ⟨Finset.prod_nonneg fun _ _ => zeta0_nonneg _,
      Finset.prod_le_one₀ (fun _ _ => zeta0_nonneg _) fun _ _ => zeta0_le_one _⟩
  have hw : ∀ k', 0 ≤ nbWeight S n k k' ∧ nbWeight S n k k' ≤ 1 := fun k' =>
    ⟨Finset.prod_nonneg fun _ _ => by split_ifs <;> norm_num,
      Finset.prod_le_one₀ (fun _ _ => by split_ifs <;> norm_num) fun _ _ => by split_ifs <;> norm_num⟩
  rw [e]
  exact h S hn hM _ (fun k' => (hw k').1) (fun k' => (hw k').2) (fun x => by rw [← outerZeta_eq S hn hq]; exact h01 x) X

/-- The coordinates of a point relative to the corner, on the circle. -/
theorem norm_sub_cornerPt_le {n : ℕ} (k : Fin 4 → Fin (stepQ S n)) (z : Tor (ellT S.L S.mT)) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ ν, |rep (ellT S.L S.mT) (z ν - ((stepSide S n * (((k ν : ℕ) : ℝ) + 1 / 2) : ℝ) :
      AddCircle (ellT S.L S.mT)))| ≤ r) :
    ‖z - cornerPt S n k‖ ≤ r := by
  refine (pi_norm_le_iff_of_nonneg hr).2 fun ν => ?_
  rw [Pi.sub_apply, norm_eq_abs_rep]
  exact h ν

/-- **Where `ζ_□ ≠ 0`, the points within `2a_n` lie in `□^{∼4}`.** -/
theorem stepZeta_deep {n : ℕ} (hn : n ≤ S.k) (k : Fin 4 → Fin (stepQ S n)) {x : Site (SequenceAverages.N0 S)}
    (hz : stepZeta S n k x ≠ 0) (p : Tor (ellT S.L S.mT)) (hp : dist p (S.ef x) ≤ 2 * sp S.L S.k n) :
    p ∈ cube4 S n k := by
  have hs := stepSide_pos S n
  have hsupp := cubeZeta_support (ellT S.L S.mT) (stepSide S n) hs k (S.ef x) hz
  have h1 : ‖S.ef x - cornerPt S n k‖ ≤ 2 / 3 * stepSide S n :=
    norm_sub_cornerPt_le S k (S.ef x) (by positivity) fun ν => (hsupp ν).le
  have hspn : sp S.L S.k n ≤ stepSide S n := by
    have hM : (1 : ℝ) ≤ (S.L : ℝ) ^ S.mM := one_le_pow₀ (by exact_mod_cast S.Lpos)
    have := Lattices.sp_pos (k := S.k) S.Lpos n
    show _ ≤ (S.L : ℝ) ^ S.mM * sp S.L S.k n
    nlinarith only [hM, this]
  refine cube4_ball hn k ?_
  have e : p - cornerPt S n k = (p - S.ef x) + (S.ef x - cornerPt S n k) := by abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [← dist_eq_norm]
  linarith only [hp, h1, hspn, hs]

/-- **Where `ζ̃_□ ≠ 0`, the points within `2a_n` lie in `□^{∼4}`**, for `M ⩾ 6`. -/
theorem outerZeta_deep {n : ℕ} (hn : n ≤ S.k) (hM : 6 ≤ S.L ^ S.mM) (k : Fin 4 → Fin (stepQ S n))
    {x : Site (SequenceAverages.N0 S)} (hz : outerZeta S n k x ≠ 0) (p : Tor (ellT S.L S.mT))
    (hp : dist p (S.ef x) ≤ 2 * sp S.L S.k n) : p ∈ cube4 S n k := by
  have hs := stepSide_pos S n
  have hcoord : ∀ ν, |rep (ellT S.L S.mT) (S.ef x ν - ((stepSide S n * (((k ν : ℕ) : ℝ) + 1 / 2) : ℝ) :
      AddCircle (ellT S.L S.mT)))| ≤ (4 + 2 / 3) * stepSide S n := fun ν => by
    by_contra hlt
    push Not at hlt
    apply hz
    refine Finset.prod_eq_zero (Finset.mem_univ ν) (zeta0_eq_zero ?_)
    rw [abs_of_nonneg (le_max_left _ _)]
    refine le_trans ?_ (le_max_right _ _)
    rw [le_sub_iff_add_le, le_div_iff₀ hs]
    linarith only [hlt]
  have h1 := norm_sub_cornerPt_le S k (S.ef x) (by positivity) hcoord
  have hM6 : (6 : ℝ) ≤ (S.L : ℝ) ^ S.mM := by exact_mod_cast hM
  have hspn := Lattices.sp_pos (k := S.k) S.Lpos n
  have h2 : 2 * sp S.L S.k n ≤ stepSide S n / 3 := by
    show _ ≤ (S.L : ℝ) ^ S.mM * sp S.L S.k n / 3
    nlinarith only [hM6, hspn]
  refine cube4_ball hn k ?_
  have e : p - cornerPt S n k = (p - S.ef x) + (S.ef x - cornerPt S n k) := by abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [← dist_eq_norm]
  linarith only [hp, h1, h2]

/-- **`ζ̃_□ = 1` on `□^{∼3}`.** -/
theorem outerZeta_one {n : ℕ} (hn : n ≤ S.k) (k : Fin 4 → Fin (stepQ S n)) {x : Site (SequenceAverages.N0 S)}
    (hx : S.ef x ∈ cube3 S n k) : outerZeta S n k x = 1 := by
  have hs := stepSide_pos S n
  have h3 : cube3 S n k = cell (2 * (((1 + 3 : ℕ) : ℝ) * stepSide S n)) (cornerPt S n k) :=
    tildeIter_stepCube S hn k 3
  rw [h3, mem_cell] at hx
  push_cast at hx
  refine Finset.prod_eq_one fun ν _ => zeta0_eq_one ?_
  have hν : ‖(S.ef x - cornerPt S n k) ν‖ ≤ 4 * stepSide S n := by
    refine (norm_le_pi_norm (S.ef x - cornerPt S n k) ν).trans ?_
    linarith only [hx]
  rw [Pi.sub_apply, norm_eq_abs_rep] at hν
  have hc : cornerPt S n k ν = ((stepSide S n * (((k ν : ℕ) : ℝ) + 1 / 2) : ℝ) : AddCircle (ellT S.L S.mT)) := rfl
  rw [hc] at hν
  have : |rep (ellT S.L S.mT) (S.ef x ν - ((stepSide S n * (((k ν : ℕ) : ℝ) + 1 / 2) : ℝ) :
      AddCircle (ellT S.L S.mT)))| / stepSide S n - 4 ≤ 0 := by
    rw [sub_nonpos, div_le_iff₀ hs]; linarith only [hν]
  rw [max_eq_left this, abs_zero]
  norm_num

end RetainedSmallField
end CoreLean

end
