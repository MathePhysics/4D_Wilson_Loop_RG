module

public import CoreLean.WilsonLoop.Core.CutoffForms
public import CoreLean.WilsonLoop.Core.MeanTransport
public import CoreLean.WilsonLoop.Core.TranslatedTransports
public import CoreLean.SequenceOperators
public import CoreLean.WilsonLoop.GaugeGroup.AdUnitary

/-!
# The averages at a regular gauge field

Let `U` be a gauge field of `T^{(j)}` with small plaquettes and `V = M(U)` its average. The averages
`Q'(U)` of `0`-forms and `Q^{(2)}(U)` of `2`-forms are means of values transported by `U`; the norms
of the averaged forms use the transports of `V`. By `eq:translated-transports`
(`Core/TranslatedTransports.lean`) the averages keep the supremum and the Hölder quotient of a form,
up to the plaquettes of `U` times the supremum (Supplement,
`Continuum Limit Manuscripts/BALABAN_SUPPLEMENT.tex`, `lem:regular-averages`(i)).

## Main statements

In the setting `IsRegularAverage G U V X Y ω`:

* `IsRegularAverage.norm_Ad_mul_sub_Ad_le`: the Hölder quotient of values transported along a path
  of at most `4L` bonds and along its translate, for transports near those of the paths. It is the
  common step of the averages, stated for a family `f` of components with any cells of extent `2`.
* `IsRegularAverage.norm_QpStep_apply_le`, `IsRegularAverage.holderBoundOn_QpStep`: the bounds of
  `Q'(U)ψ` of `lem:regular-averages`(i).
* `IsRegularAverage.norm_Q2step_apply_le`, `IsRegularAverage.holderBoundOn_Q2step`: the bounds of
  `Q^{(2)}(U)K`.

## Implementation notes

* **The normalisation.** The Hölder bounds are `CoreLean.WilsonLoop.HolderBoundOn`, at the scale
  `s = a_j/a_0` on `T^{(0)}` and `L s = a_j/a_{-1}` on `T^{(-1)}`. The plaquettes are at most
  `ω = α_r (a_{-1}/a_j)² = α_r/(L s)²`, and the error `C s ω M` is then `C L⁻² α_r (a_0/a_j) M`
  (`averageConst_mul_eq`).
* **The constants** are explicit: `C = averageConst N h = 2 (2π + 28) √N L²`, below the number
  `2 (C_M + 80 √N) L²` of the source. The smallness is `4 √N L² ω ≤ ϱ_m`, with the radius `ϱ_m` of
  the mean transports, or `≤ r_G` where only the average of the field is formed.
* **The size of the torus.** `4 s < |T^{(0)}|` (sites in a direction) makes the shortest paths run
  in the box of their ends, as elsewhere for these Hölder bounds.

## References

* Supplement, `lem:regular-averages`(i), `eq:translated-transports`, `eq:two-form-average`.
* Core, `eq:block-average`, `def:group-mean`, `lem:moved-transports`(iii),
  `def:local-divergence-form`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator Matrix Pointwise

noncomputable section

namespace CoreLean.MultiscaleAverages

open RegularAverages (uG ofs_sq)

open SequenceOperators LatticePaths Transports Blocks BlockHolonomies RelativeAverage
  AxialReference BlockPaths WilsonLoop MeanTransports

variable {N h m k j : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "Fine" => nn h m k j
local notation "Coarse" => nn h m k (j + 1)

/-! ### Pairs of sites of the two lattices -/

/-- A point of the box of two cells of `T^{(j)}` at the displacement `L δ` is near a point of the
box of the displacement `δ` of `T^{(j+1)}`. -/
theorem exists_near_of_mem_boxHull {C : Set (Fin 4 → ℤ)} (hC : ∀ v ∈ C, ∀ σ, 0 ≤ v σ ∧ v σ ≤ 2)
    {δ z : Fin 4 → ℤ}
    (hz : z ∈ boxHull (C ∪ ((fun ν ↦ ((2 * h + 1 : ℕ) : ℤ) * δ ν) +ᵥ C))) :
    ∃ q ∈ Set.uIcc 0 δ, ∀ ν, (z ν - ((2 * h + 1 : ℕ) : ℤ) * q ν).natAbs ≤ 2 * h + 2 := by
  set L : ℤ := ((2 * h + 1 : ℕ) : ℤ) with hL
  have hL₀ : 1 ≤ L := by omega
  have hb (ν) : min 0 (L * δ ν) ≤ z ν ∧ z ν ≤ max 0 (L * δ ν) + 2 := by
    obtain ⟨p, hp, p', hp', h₁, h₂⟩ := hz ν
    have key : ∀ p ∈ C ∪ ((fun ν ↦ L * δ ν) +ᵥ C), min 0 (L * δ ν) ≤ p ν ∧
        p ν ≤ max 0 (L * δ ν) + 2 := by
      rintro p (hp | ⟨p, hp, rfl⟩)
      · have := hC p hp ν
        omega
      · have := hC p hp ν
        simp only [vadd_eq_add, Pi.add_apply]
        omega
    exact ⟨(key p hp).1.trans h₁, h₂.trans (key p' hp').2⟩
  have hq (ν) : ∃ q, min 0 (δ ν) ≤ q ∧ q ≤ max 0 (δ ν) ∧ (z ν - L * q).natAbs ≤ 2 * h + 2 := by
    obtain ⟨h₁, h₂⟩ := hb ν
    have hd := Int.emod_add_mul_ediv (z ν) L
    have hm₀ := Int.emod_nonneg (z ν) (by omega : L ≠ 0)
    have hm₁ := Int.emod_lt_of_pos (z ν) (by omega : 0 < L)
    by_cases hc : z ν / L ≤ max 0 (δ ν)
    · refine ⟨z ν / L, ?_, hc, by omega⟩
      rcases le_total 0 (δ ν) with hδ | hδ
      · have : 0 ≤ L * δ ν := by positivity
        rw [min_eq_left this] at h₁
        rw [min_eq_left hδ]
        exact Int.ediv_nonneg h₁ (by omega)
      · have : L * δ ν ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by omega) hδ
        rw [min_eq_right this] at h₁
        rw [min_eq_right hδ, Int.le_ediv_iff_mul_le (by omega), mul_comm]
        exact h₁
    · refine ⟨max 0 (δ ν), by omega, le_rfl, ?_⟩
      have hle : L * (max 0 (δ ν)) ≤ z ν :=
        (mul_le_mul_of_nonneg_left (not_le.1 hc).le (by omega)).trans (by omega)
      have hmax : L * max 0 (δ ν) = max 0 (L * δ ν) := by
        rw [mul_max_of_nonneg _ _ (by omega), mul_zero]
      omega
  choose q hq₁ hq₂ hq₃ using hq
  exact ⟨q, ⟨fun ν ↦ by simpa using hq₁ ν, fun ν ↦ by simpa using hq₂ ν⟩, hq₃⟩

/-! ### The transports of the averages -/

/-- **The mean transport against the transport along the first path** (Supplement, the proof of
`lem:regular-averages`(i); Core, the proof of `lem:moved-transports`(iii)): for a field with
plaquettes at most `ω` on the block `B¹(y)`, `‖U(y, x) - U(Γ_0)‖ ≤ 12 √N L² ω`. -/
theorem norm_trans_sub_holG_le {n : ℕ} [NeZero n] {U : Config N n} (hU : U.IsGaugeField)
    {y : Site n} {ω : ℝ} (hP : PlaqBoundHS U (RegB y h) ω) (hω₀ : 0 ≤ ω)
    (hω : Real.sqrt N * (4 * (2 * h + 1 : ℕ) ^ 2 * ω) ≤ 1 / 1024) (x : Pts h) :
    ‖(trans U y h x : Mat) - holG U y h x (firstG h x)‖ ≤
      12 * Real.sqrt N * (2 * h + 1 : ℕ) ^ 2 * ω := by
  set q : ℝ := Real.sqrt N * (6 * h ^ 2 * ω) with hq
  have hqL : 8 * q ≤ 12 * Real.sqrt N * (2 * h + 1 : ℕ) ^ 2 * ω := by
    have : 0 ≤ Real.sqrt N * ω := mul_nonneg (Real.sqrt_nonneg _) hω₀
    have h₀ : (0 : ℝ) ≤ h := Nat.cast_nonneg h
    push_cast
    nlinarith [mul_nonneg this h₀]
  have hq₁ : q ≤ 1 / 1024 := by
    have : 0 ≤ q := by positivity
    linarith
  have hY (i) : ‖expsG U y h x i‖ ≤ 2 * q :=
    have h₁ := norm_quotG_sub_one_le_of_plaqBoundHS hU hP hω₀ x i
    (norm_expsG_apply_le (h₁.trans (by linarith))).trans (by linarith)
  have hZ := norm_meanV_le (card_ords_pos _) (fun i ↦ (hY i).trans (by linarith)) _ hY
  have e : (trans U y h x : Mat) - holG U y h x (firstG h x) =
      (NormedSpace.exp (Complex.I • meanV (expsG U y h x)) - 1) * holG U y h x (firstG h x) := by
    rw [RelativeAverage.trans, mean, Units.val_mul, expU_val, sub_mul, one_mul]
  rw [e, CStarRing.norm_mul_mem_unitary _ (show IsU (holG U y h x (firstG h x)) from hol_isU hU _)]
  have hn : ‖Complex.I • meanV (expsG U y h x)‖ ≤ 4 * q := by
    rw [norm_smul, Complex.norm_I, one_mul]
    linarith
  refine (BakerCampbellHausdorff.norm_exp_sub_one_le ℂ _).trans ((le_abs_self _).trans
    ((Real.abs_exp_sub_one_le ?_).trans ?_)) <;> rw [abs_norm] <;> linarith

/-- Two products of transports, replaced by near ones: `v p' ≈ p t` gives `v w' ≈ w t` for `w' ≈ p'`
and `w ≈ p`. -/
theorem norm_mul_sub_mul_le_of_near {v w w' p p' t : GLN} (hv : IsU v) (hp' : IsU p')
    (ht : IsU t) : ‖((v * w' : GLN) : Mat) - (w * t : GLN)‖ ≤
      ‖(w' : Mat) - p'‖ + ‖((v * p' : GLN) : Mat) - (p * t : GLN)‖ + ‖(w : Mat) - p‖ := by
  have h₁ := norm_mul_sub_mul_le_of_isU (a := v) (a' := v) (b := w') (b' := p') hv hp'
  have h₂ : ‖((p * t : GLN) : Mat) - (w * t : GLN)‖ = ‖(w : Mat) - p‖ := by
    rw [Units.val_mul, Units.val_mul, ← sub_mul, CStarRing.norm_mul_mem_unitary _ ht, norm_sub_rev]
  rw [sub_self, norm_zero, zero_add] at h₁
  have h₃ := norm_sub_le_norm_sub_add_norm_sub ((v * w' : GLN) : Mat) (v * p' : GLN) (w * t : GLN)
  have h₄ := norm_sub_le_norm_sub_add_norm_sub ((v * p' : GLN) : Mat) (p * t : GLN) (w * t : GLN)
  linarith

/-- The representative of an offset from `-h` on is at most every integer from `-h` on with the
same residue. -/
theorem rep_ofs_le {n : ℕ} [NeZero n] (y : Site n) {v : Fin 4 → ℤ} {σ : Fin 4}
    (hv : -(h : ℤ) ≤ v σ) : AxialReference.rep y h (ofs y v) σ ≤ v σ := by
  have hn : (0 : ℤ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have h₁ := (AxialReference.rep_range y h (ofs y v) σ).2
  have h₂ : ((v σ : ℤ) : ZMod n) = (AxialReference.rep y h (ofs y v) σ : ℤ) := by
    rw [AxialReference.rep_cast]
    simp [ofs]
  obtain ⟨t, ht⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h₂
  by_contra! hlt
  have : 0 < t := by
    by_contra! ht'
    nlinarith
  nlinarith

/-- The representative of an offset does not depend on the base point. -/
theorem rep_ofs_eq_rep_ofs {n : ℕ} [NeZero n] (y y' : Site n) (v : Fin 4 → ℤ) :
    AxialReference.rep y' h (ofs y' v) = AxialReference.rep y h (ofs y v) := by
  funext σ
  simp only [AxialReference.rep, ofs, Pi.add_apply, add_sub_cancel_left]

/-- A mean over the points of a block is at most a bound of its terms. -/
theorem norm_mean_pts_le {F : Pts h → Mat} {B : ℝ} (hF : ∀ x, ‖F x‖ ≤ B) :
    ‖(((2 * h + 1 : ℕ) : ℂ) ^ 4)⁻¹ • ∑ x, F x‖ ≤ B := by
  rw [norm_smul, norm_inv, norm_pow, Complex.norm_natCast, inv_mul_le_iff₀ (by positivity)]
  refine (norm_sum_le_of_le _ fun x _ ↦ hF x).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, card_pts, nsmul_eq_mul]
  push_cast
  ring

/-- The offset of a term of the average of a `2`-form, a path of at most `4L` bonds. -/
theorem sum_natAbs_rep_le {n : ℕ} [NeZero n] (y : Site n) (μ ν : Fin 4) {v : Fin 4 → ℤ}
    (hv : AxialReference.InM h v) {p q : ℕ} (hp : p < 2 * h + 1) (hq : q < 2 * h + 1) :
    ∑ σ, (AxialReference.rep y h (ofs y (v + Pi.single μ (p : ℤ) + Pi.single ν (q : ℤ)))
      σ).natAbs ≤ 4 * (2 * h + 1) := by
  have h₁ (σ) := rep_ofs_le (h := h) y (v := v + Pi.single μ (p : ℤ) + Pi.single ν (q : ℤ))
    (σ := σ) (by
      have := hv σ
      simp only [Pi.add_apply, Pi.single_apply]
      split_ifs <;> omega)
  have h₂ (σ) := (AxialReference.rep_range y h
    (ofs y (v + Pi.single μ (p : ℤ) + Pi.single ν (q : ℤ))) σ).1
  have h₃ (σ) : (AxialReference.rep y h (ofs y (v + Pi.single μ (p : ℤ) + Pi.single ν (q : ℤ)))
      σ).natAbs ≤ h + (if σ = μ then p else 0) + (if σ = ν then q else 0) := by
    have := hv σ
    have h₁ := h₁ σ
    have h₂ := h₂ σ
    simp only [Pi.add_apply, Pi.single_apply] at h₁
    split_ifs at h₁ ⊢ <;> omega
  refine (Finset.sum_le_sum fun σ _ ↦ h₃ σ).trans ?_
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  omega

/-- The transport of a term of the average of a `2`-form, along the staircase of its offset. -/
theorem uG_eq_hol_stair {n : ℕ} [NeZero n] (U : Config N n) (y y' : Site n) (v : Fin 4 → ℤ) :
    uG U y' h (ofs y' v) =
      U.hol (stair y' (AxialReference.rep y h (ofs y v)) [0, 1, 2, 3] 0) := by
  rw [uG, rep_ofs_eq_rep_ofs y y']

/-- The number `C_ra L²` of the averages of `0`- and `2`-forms (Supplement,
`lem:regular-averages`(i)): twice the sum of `(2π + 4) √N L²` (`eq:translated-transports`) and of
the distances `12 √N L²` of the transports of the average from those along paths. -/
def averageConst (N h : ℕ) : ℝ :=
  2 * (translateConst N h + 24 * Real.sqrt N * (2 * h + 1 : ℕ) ^ 2)

theorem averageConst_nonneg (N h : ℕ) : 0 ≤ averageConst N h := by
  have := translateConst_nonneg N h
  rw [averageConst]
  positivity

/-- The error of the averages in the units of the source: for `ω = α_r/(L s)²`, `s = a_j/a_0`, it is
`C L⁻² α_r (a_0/a_j) M`. -/
theorem averageConst_mul_eq {s : ℕ} (hs : 0 < s) (α M : ℝ) :
    averageConst N h * s * (α / ((2 * h + 1 : ℕ) * s) ^ 2) * M =
      averageConst N h / (2 * h + 1 : ℕ) ^ 2 * (α / s) * M := by
  have : (s : ℝ) ≠ 0 := by exact_mod_cast hs.ne'
  field_simp

/-- The arithmetic of `lem:regular-averages`(i): `δ ≤ s (δ/s)^β` and `1 ≤ δ` for the distance `δ` of
two sites. -/
theorem error_le_mul_rpow {ω M β : ℝ} (hω : 0 ≤ ω) (hM : 0 ≤ M) (hβ : β ≤ 1) {d s : ℕ}
    (hd₀ : 0 < d) (hds : d ≤ s) :
    2 * (12 * Real.sqrt N * (2 * h + 1 : ℕ) ^ 2 * ω + d * (translateConst N h * ω) +
        12 * Real.sqrt N * (2 * h + 1 : ℕ) ^ 2 * ω) * M ≤
      averageConst N h * s * ω * M * ((d : ℝ) / s) ^ β := by
  have hs : (0 : ℝ) < s := by exact_mod_cast hd₀.trans_le hds
  have hd₁ : (1 : ℝ) ≤ d := by exact_mod_cast hd₀
  have hδ : (d : ℝ) ≤ s * ((d : ℝ) / s) ^ β := by
    have := Real.self_le_rpow_of_le_one (x := (d : ℝ) / s) (by positivity)
      ((div_le_one hs).2 (by exact_mod_cast hds)) hβ
    rwa [div_le_iff₀' hs] at this
  have hB : 0 ≤ averageConst N h * ω * M :=
    mul_nonneg (mul_nonneg (averageConst_nonneg N h) hω) hM
  have h₁ := mul_le_mul_of_nonneg_right hδ hB
  have h₂ : 48 * Real.sqrt N * (2 * h + 1 : ℕ) ^ 2 * ω * M ≤
      d * (48 * Real.sqrt N * (2 * h + 1 : ℕ) ^ 2 * ω * M) :=
    le_mul_of_one_le_left (by positivity) hd₁
  rw [averageConst] at h₁ ⊢
  linarith

/-- The radius of the mean is at most that of the logarithm. -/
theorem _root_.CoreLean.GaugeGroup.IsLogRadius.meanRadiusOf_le {G : GaugeGroup N} {r : ℝ}
    (hr : G.IsLogRadius r) :
    GaugeGroup.meanRadiusOf r ≤ r :=
  (GaugeGroup.meanRadiusOf_le_div_eight r).trans (by linarith [hr.pos])

/-- If the box of two cells of base sites `y` and `y'` lies in `X`, so does the box of `y, y'`. -/
theorem ofs_mem_of_mem_uIcc {n : ℕ} {X : Finset (Site n)} {C : Set (Fin 4 → ℤ)} (hC₀ : 0 ∈ C)
    {y y' : Site n} (hX : ∀ z ∈ boxHull (C ∪ (displacement y y' +ᵥ C)), ofs y z ∈ X) :
    ∀ z ∈ Set.uIcc 0 (displacement y y'), ofs y z ∈ X := fun z hz ↦ by
  refine hX z (boxHull_mono (P := {0, displacement y y'}) ?_ (by rwa [boxHull_pair]))
  simp only [Set.insert_subset_iff, Set.singleton_subset_iff]
  exact ⟨Or.inl hC₀, Or.inr ⟨0, hC₀, by simp⟩⟩

namespace IsRegularAverage

variable {G : GaugeGroup N} {U : Config N (nn h m k j)} {V : Config N (nn h m k (j + 1))}
  {X : Finset (Site (nn h m k (j + 1)))} {Y : Finset (Site (nn h m k j))} {ω r : ℝ}

/-- **The Hölder quotient at a translated pair** (Supplement, the proof of
`lem:regular-averages`(i)): a pair `y, y'` of `X` whose box lies in `X`, moved by an offset `w` of
at most `4L`, is a pair of `Y` whose box lies in `Y`, at the same distance relative to the scale. -/
theorem norm_Ad_hol_finePath_sub_le (H : IsRegularAverage G U V X Y ω) (hj : j < k) {ι : Type*}
    {C : ι → Set (Fin 4 → ℤ)} (hC₀ : ∀ i, 0 ∈ C i)
    (hC : ∀ i, ∀ v ∈ C i, ∀ σ, 0 ≤ v σ ∧ v σ ≤ 2) {f : ι → Form0 N Fine} {c β : ℝ} {s : ℕ}
    (hf : HolderBoundOn U Y Y ((2 * h + 1) * s) C f c β) (i : ι) {y y' : Site Coarse}
    {γ : List (Bond Coarse)} (hγ : IsShortest y y' γ) (hd₀ : 0 < d1 y y') (hds : d1 y y' ≤ s)
    (hX : ∀ z ∈ boxHull (C i ∪ (displacement y y' +ᵥ C i)), ofs y z ∈ X) {w : Fin 4 → ℤ}
    (hw : ∀ σ, (w σ).natAbs ≤ 4 * (2 * h + 1)) :
    ‖Ad (U.hol ((finePath γ).map (Bond.shift · (ofs (up h m k j y) w - up h m k j y))))
        (f i (ofs (up h m k j y') w)) - f i (ofs (up h m k j y) w)‖ ≤
      c * ((d1 y y' : ℝ) / s) ^ β := by
  set v : Site Fine := fun σ ↦ (w σ : ZMod Fine) with hv
  have e (z : Site Coarse) : ofs (up h m k j z) w = up h m k j z + v := rfl
  have hsub : ofs (up h m k j y) w - up h m k j y = v := by rw [e, add_sub_cancel_left]
  have hdist := d1_up_add hj y y' v
  have huIcc := ofs_mem_of_mem_uIcc (hC₀ i) hX
  have hy : y ∈ X := by simpa [ofs_zero] using huIcc _ Set.left_mem_uIcc
  have hy' : y' ∈ X := by simpa using huIcc _ Set.right_mem_uIcc
  have := hf i _ _ _ (H.ofs_mem hy (v := w) fun σ ↦ (hw σ).trans (by omega))
    (H.ofs_mem hy' (v := w) fun σ ↦ (hw σ).trans (by omega))
    (isShortest_finePath_shift hj hγ v) (by rw [e, e, hdist]; positivity)
    (by rw [e, e, hdist]; exact Nat.mul_le_mul_left _ hds) fun z hz ↦ by
      rw [e, e, displacement_up_add hj] at hz
      obtain ⟨q, hq, hzq⟩ := exists_near_of_mem_boxHull (hC i) hz
      have e' : ofs (ofs (up h m k j y) w) z = ofs (up h m k j (ofs y q))
          (w + (z - fun ν ↦ ((2 * h + 1 : ℕ) : ℤ) * q ν)) := by
        rw [LevelsBridge.up_ofs h m k j hj, ofs_ofs, ofs_ofs]
        congr 1
        funext ν
        simp only [AxialStraightLattice.Lz, Pi.add_apply, Pi.sub_apply]
        push_cast
        ring
      rw [e']
      refine H.ofs_mem (huIcc q hq) fun σ ↦ (Int.natAbs_add_le _ _).trans ?_
      have h₁ := hw σ
      have h₂ := hzq σ
      simp only [Pi.sub_apply]
      omega
  rw [hsub, e, e]
  rw [e, e, hdist] at this
  refine this.trans_eq ?_
  push_cast
  rw [mul_div_mul_left _ _ (by positivity)]

/-- **The Hölder quotient of transported values** (Supplement, the proof of
`lem:regular-averages`(i)): let `π` be a path of at most `4L` bonds from the centre `y` to the
offset `w`, and let `W`, `W'` be unitary, within `12 √N L² ω` of the transports along `π` and along
its translate to `y'`. The values of `f` at the two ends, transported by `W` and `W'`, have the
Hölder quotient of `f` up to `C s ω M`, `M` a bound of `f` on the cells in `Y`. With
`ω = α_r (a_{-1}/a_j)²` and `s = a_j/a_0` this is the error `C L⁻² α_r (a_0/a_j) M`. -/
theorem norm_Ad_mul_sub_Ad_le (H : IsRegularAverage G U V X Y ω) [CompactSpace G.carrier]
    (hj : j < k) (hG : G.LieInput) (hr : G.IsLogRadius r)
    (hω : Real.sqrt N * (4 * (2 * h + 1 : ℕ) ^ 2 * ω) ≤ r) {ι : Type*}
    {C : ι → Set (Fin 4 → ℤ)} (hC₀ : ∀ i, 0 ∈ C i)
    (hC : ∀ i, ∀ v ∈ C i, ∀ σ, 0 ≤ v σ ∧ v σ ≤ 2) {f : ι → Form0 N Fine} {c β M : ℝ} {s : ℕ}
    (hβ : β ≤ 1) (hf : HolderBoundOn U Y Y ((2 * h + 1) * s) C f c β)
    (hM : ∀ i, ∀ x, (∀ v ∈ C i, ofs x v ∈ Y) → ‖f i x‖ ≤ M) (i : ι) {y y' : Site Coarse}
    {γ : List (Bond Coarse)} (hγ : IsShortest y y' γ) (hd₀ : 0 < d1 y y') (hds : d1 y y' ≤ s)
    (hs : 4 * s < Coarse) (hX : ∀ z ∈ boxHull (C i ∪ (displacement y y' +ᵥ C i)), ofs y z ∈ X)
    {π : List (Bond Fine)} (hπ : Chain (up h m k j y) π) (hπL : π.length ≤ 4 * (2 * h + 1))
    {w : Fin 4 → ℤ} (hw : ∀ σ, (w σ).natAbs ≤ 4 * (2 * h + 1))
    (hwe : endpt (up h m k j y) π = ofs (up h m k j y) w) {W W' : GLN} (hW : IsU W) (hW' : IsU W')
    (h₁ : ‖(W : Mat) - U.hol π‖ ≤ 12 * Real.sqrt N * (2 * h + 1 : ℕ) ^ 2 * ω)
    (h₂ : ‖(W' : Mat) - U.hol (π.map (Bond.shift · (up h m k j y' - up h m k j y)))‖ ≤
      12 * Real.sqrt N * (2 * h + 1 : ℕ) ^ 2 * ω) :
    ‖Ad (V.hol γ) (Ad W' (f i (ofs (up h m k j y') w))) - Ad W (f i (ofs (up h m k j y) w))‖ ≤
      (c + averageConst N h * s * ω * M) * ((d1 y y' : ℝ) / s) ^ β := by
  have hU := H.isGField.gauge
  have huIcc := ofs_mem_of_mem_uIcc (hC₀ i) hX
  have hγX : ∀ b ∈ γ, b.site ∈ X ∧ b.plus ∈ X :=
    hγ.mem_of_forall_boxHull (by omega) (Or.inl (hC₀ i)) (Or.inr ⟨0, hC₀ i, by simp⟩) hX
  have hy' : y' ∈ X := by simpa using huIcc _ Set.right_mem_uIcc
  have hu := (H.norm_hol_sub_hol_finePath_le hj hG hr hω γ hγX).1
  have hT := H.norm_hol_mul_hol_sub_le hj hG hr hω hγ hγX hπ hπL
  have hD := H.norm_Ad_hol_finePath_sub_le hj hC₀ hC hf i hγ hd₀ hds hX hw
  rw [hwe] at hT
  set z' := ofs (up h m k j y') w
  set π' := π.map (Bond.shift · (up h m k j y' - up h m k j y))
  set T := U.hol ((finePath γ).map (Bond.shift · (ofs (up h m k j y) w - up h m k j y)))
  have hfz : ‖f i z'‖ ≤ M := hM i _ fun v hv ↦ by
    rw [ofs_ofs]
    refine H.ofs_mem hy' fun σ ↦ (Int.natAbs_add_le _ _).trans ?_
    have := hw σ
    have := hC i v hv σ
    omega
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans hfz
  set e : ℝ := 12 * Real.sqrt N * (2 * h + 1 : ℕ) ^ 2 * ω with he
  -- the difference of the transports
  have hWW : ‖((V.hol γ * W' : GLN) : Mat) - (W * T : GLN)‖ ≤
      e + d1 y y' * (translateConst N h * ω) + e :=
    (norm_mul_sub_mul_le_of_near hu (hol_isU hU _) (hol_isU hU _)).trans
      (add_le_add (add_le_add h₂ hT) h₁)
  have hsplit : Ad (V.hol γ) (Ad W' (f i z')) - Ad W (f i (ofs (up h m k j y) w)) =
      (Ad (V.hol γ * W') (f i z') - Ad (W * T) (f i z')) +
        Ad W (Ad T (f i z') - f i (ofs (up h m k j y) w)) := by
    rw [Ad_sub, ← Ad_mul, ← Ad_mul]
    abel
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  rw [SupportCont.opNorm_Ad_unitary hW]
  have hA := (norm_Ad_sub_Ad_le (hu.mul hW') (hW.mul (hol_isU hU _)) (f i z')).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left hWW zero_le_two) hfz (norm_nonneg _) (by
      linarith [(norm_nonneg _).trans hWW]))
  rw [add_mul, add_comm]
  exact add_le_add hD
    (hA.trans (error_le_mul_rpow H.nonneg (hfz.trans' (norm_nonneg _)) hβ hd₀ hds))

/-- `norm_Ad_mul_sub_Ad_le` for the staircases `π` and `π'` with the offsets `w` in an order `l`. -/
theorem norm_Ad_mul_sub_Ad_stair_le (H : IsRegularAverage G U V X Y ω) [CompactSpace G.carrier]
    (hj : j < k) (hG : G.LieInput) (hr : G.IsLogRadius r)
    (hω : Real.sqrt N * (4 * (2 * h + 1 : ℕ) ^ 2 * ω) ≤ r) {ι : Type*}
    {C : ι → Set (Fin 4 → ℤ)} (hC₀ : ∀ i, 0 ∈ C i)
    (hC : ∀ i, ∀ v ∈ C i, ∀ σ, 0 ≤ v σ ∧ v σ ≤ 2) {f : ι → Form0 N Fine} {c β M : ℝ} {s : ℕ}
    (hβ : β ≤ 1) (hf : HolderBoundOn U Y Y ((2 * h + 1) * s) C f c β)
    (hM : ∀ i, ∀ x, (∀ v ∈ C i, ofs x v ∈ Y) → ‖f i x‖ ≤ M) (i : ι) {y y' : Site Coarse}
    {γ : List (Bond Coarse)} (hγ : IsShortest y y' γ) (hd₀ : 0 < d1 y y') (hds : d1 y y' ≤ s)
    (hs : 4 * s < Coarse) (hX : ∀ z ∈ boxHull (C i ∪ (displacement y y' +ᵥ C i)), ofs y z ∈ X)
    {l : List (Fin 4)} (hl : l.Perm [0, 1, 2, 3]) {w : Fin 4 → ℤ}
    (hw : ∑ σ, (w σ).natAbs ≤ 4 * (2 * h + 1)) {W W' : GLN} (hW : IsU W) (hW' : IsU W')
    (h₁ : ‖(W : Mat) - U.hol (stair (up h m k j y) w l 0)‖ ≤
      12 * Real.sqrt N * (2 * h + 1 : ℕ) ^ 2 * ω)
    (h₂ : ‖(W' : Mat) - U.hol (stair (up h m k j y') w l 0)‖ ≤
      12 * Real.sqrt N * (2 * h + 1 : ℕ) ^ 2 * ω) :
    ‖Ad (V.hol γ) (Ad W' (f i (ofs (up h m k j y') w))) - Ad W (f i (ofs (up h m k j y) w))‖ ≤
      (c + averageConst N h * s * ω * M) * ((d1 y y' : ℝ) / s) ^ β := by
  obtain ⟨hc, he⟩ := chain_endpt_stair (up h m k j y) w l 0
  rw [ofs_zero] at hc he
  refine H.norm_Ad_mul_sub_Ad_le hj hG hr hω hC₀ hC hβ hf hM i hγ hd₀ hds hs hX hc ?_
    (fun σ ↦ (Finset.single_le_sum (f := fun σ ↦ (w σ).natAbs) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ σ)).trans hw) (by rw [he, zero_add, offs_perm w hl]) hW hW' h₁ ?_
  · rw [length_stair, (hl.map _).sum_eq]
    simpa [Fin.sum_univ_four, add_assoc] using hw
  · rwa [← StraightExtension.stair_translate, add_sub_cancel]

/-! ### The averages of `0`-forms -/

/-- The blocks of the sites of `X` lie in `Y`. -/
theorem plaqBoundHS_regB (H : IsRegularAverage G U V X Y ω) {y : Site Coarse} (hy : y ∈ X) :
    PlaqBoundHS U (RegB (up h m k j y) h) ω := by
  refine H.plaq_le.mono ?_ le_rfl
  rintro _ ⟨v, hv, rfl⟩
  exact H.ofs_mem hy fun σ ↦ by have := hv σ; omega

/-- The mean transports of a block of `X` are unitary. -/
theorem isU_trans (H : IsRegularAverage G U V X Y ω) [CompactSpace G.carrier]
    (hG : G.LieInput) (hr : G.IsLogRadius r)
    (hω : Real.sqrt N * (4 * (2 * h + 1 : ℕ) ^ 2 * ω) ≤ GaugeGroup.meanRadiusOf r)
    {y : Site Coarse} (hy : y ∈ X) (x : Pts h) : IsU (trans U (up h m k j y) h x) := by
  refine G.unitary _ (hr.trans_mem_of_norm_quotG_sub_one_le hG H.isGField fun i ↦
    (norm_quotG_sub_one_le_of_plaqBoundHS H.isGField.gauge (H.plaqBoundHS_regB hy) H.nonneg
      x i).trans (le_trans ?_ hω))
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ H.nonneg) (Real.sqrt_nonneg _)
  push_cast
  nlinarith [(Nat.cast_nonneg h : (0 : ℝ) ≤ h)]

/-- **The average of a `0`-form does not increase the supremum** (Supplement,
`lem:regular-averages`(i), the first bound). -/
theorem norm_QpStep_apply_le (H : IsRegularAverage G U V X Y ω) [CompactSpace G.carrier]
    (hG : G.LieInput) (hr : G.IsLogRadius r)
    (hω : Real.sqrt N * (4 * (2 * h + 1 : ℕ) ^ 2 * ω) ≤ GaugeGroup.meanRadiusOf r)
    {ψ : Form0 N Fine} {M : ℝ} (hψ : ∀ x ∈ Y, ‖ψ x‖ ≤ M) {y : Site Coarse} (hy : y ∈ X) :
    ‖QpStep h m k j U ψ y‖ ≤ M := by
  rw [QpStep_apply, blockAvg]
  refine norm_mean_pts_le fun x ↦ ?_
  rw [SupportCont.opNorm_Ad_unitary (H.isU_trans hG hr hω hy x)]
  exact hψ _ (H.ofs_mem hy fun σ ↦ by have := offP_inM h x σ; omega)

/-- **The Hölder bound of the average of a `0`-form** (Supplement, `lem:regular-averages`(i)):
`‖Q'_1 ψ‖_β ≤ ‖ψ‖_β + C s ω ‖ψ‖_∞` for the transports of `V = M(U)` on `X` and those of `U` on
`Y`. With `ω = α_r (a_{-1}/a_j)²` and `s = a_j/a_0`, `C s ω = C L⁻² α_r a_0/a_j`. -/
theorem holderBoundOn_QpStep (H : IsRegularAverage G U V X Y ω) [CompactSpace G.carrier]
    (hj : j < k) (hG : G.LieInput) (hr : G.IsLogRadius r)
    (hω : Real.sqrt N * (4 * (2 * h + 1 : ℕ) ^ 2 * ω) ≤ GaugeGroup.meanRadiusOf r)
    {ψ : Form0 N Fine} {c β M : ℝ} {s : ℕ} (hβ : β ≤ 1) (hs : 4 * s < Coarse)
    (hf : HolderBoundOn U Y Y ((2 * h + 1) * s) (fun _ : Unit ↦ siteCell) (fun _ ↦ ψ) c β)
    (hψ : ∀ x ∈ Y, ‖ψ x‖ ≤ M) :
    HolderBoundOn V X X s (fun _ : Unit ↦ siteCell) (fun _ ↦ QpStep h m k j U ψ)
      (c + averageConst N h * s * ω * M) β := fun i y y' γ hy hy' hγ hd₀ hds hX ↦ by
  have hω' := hω.trans hr.meanRadiusOf_le
  have hω'' := hω.trans (GaugeGroup.meanRadiusOf_le_inv_1024 r)
  have hU := H.isGField.gauge
  change ‖Ad (V.hol γ) (QpStep h m k j U ψ y') - QpStep h m k j U ψ y‖ ≤ _
  rw [QpStep_apply, QpStep_apply, blockAvg, blockAvg, Ad_smul, Ad_sum, ← smul_sub,
    ← Finset.sum_sub_distrib]
  refine norm_mean_pts_le fun x ↦ ?_
  refine H.norm_Ad_mul_sub_Ad_stair_le hj hG hr hω' (fun _ ↦ zero_mem_siteCell) ?_ hβ hf
    (fun _ x hx ↦ hψ x (by simpa [ofs_zero] using hx 0 zero_mem_siteCell)) i hγ hd₀ hds hs hX
    (ordG_perm h x (firstG h x)) ?_ (H.isU_trans hG hr hω hy x) (H.isU_trans hG hr hω hy' x)
    (norm_trans_sub_holG_le hU (H.plaqBoundHS_regB hy) H.nonneg hω'' x)
    (norm_trans_sub_holG_le hU (H.plaqBoundHS_regB hy') H.nonneg hω'' x)
  · rintro _ v rfl σ
    simp
  · refine (Finset.sum_le_card_nsmul _ _ h fun σ _ ↦ ?_).trans (by simp; omega)
    have := offP_inM h x σ
    omega

/-! ### The averages of `2`-forms -/

/-- **The average of a `2`-form does not increase the supremum** (Supplement,
`lem:regular-averages`(i), the second bound), for all components and the supremum over the
plaquettes with their corners in `Y`; `CoreLean.MultiscaleAverages.norm_Q2step_apply_le` is the case
`μ ≠ ν` with the box of the plaquette in the place of `Y`. -/
theorem norm_Q2step_apply_le (H : IsRegularAverage G U V X Y ω) {K : Form2 N Fine} {M : ℝ}
    {μ ν : Fin 4} (hK : ∀ x, (∀ v ∈ plaqCell μ ν, ofs x v ∈ Y) → ‖K μ ν x‖ ≤ M)
    {y : Site Coarse} (hy : y ∈ X) : ‖Q2step h m k j U K μ ν y‖ ≤ M := by
  have key (x : Pts h) (p : ℕ) (hp : p < 2 * h + 1) (q : ℕ) (hq : q < 2 * h + 1) :
      ‖Ad (uG U (up h m k j y) h (ofs (up h m k j y) (offP h x) + p • unit _ μ + q • unit _ ν))
        (K μ ν (ofs (up h m k j y) (offP h x) + p • unit _ μ + q • unit _ ν))‖ ≤ M := by
    rw [uG, SupportCont.opNorm_Ad_unitary (hol_isU H.isGField.gauge _), ← ofs_sq]
    refine hK _ fun v hv ↦ ?_
    rw [ofs_ofs]
    refine H.ofs_mem hy fun σ ↦ ?_
    have h₁ := offP_inM h x σ
    have h₂ := mem_Icc_of_mem_plaqCell hv σ
    simp only [Set.mem_Icc] at h₂
    simp only [Pi.add_apply, Pi.single_apply]
    split_ifs <;> omega
  have hM := (norm_nonneg _).trans (key (fun _ ↦ 0) 0 (by omega) 0 (by omega))
  rw [Q2step_apply, norm_smul, norm_inv, norm_pow, Complex.norm_natCast,
    inv_mul_le_iff₀ (by positivity)]
  exact norm_card_inv_smul_sum_le hM key

/-- **The Hölder bound of the average of a `2`-form** (Supplement, `lem:regular-averages`(i)):
`‖Q^{(2)}_1 K‖_β ≤ ‖K‖_β + C s ω ‖K‖_∞`, as in `holderBoundOn_QpStep`. The supremum is over the
plaquettes with their corners in `Y`. -/
theorem holderBoundOn_Q2step (H : IsRegularAverage G U V X Y ω) [CompactSpace G.carrier]
    (hj : j < k) (hG : G.LieInput) (hr : G.IsLogRadius r)
    (hω : Real.sqrt N * (4 * (2 * h + 1 : ℕ) ^ 2 * ω) ≤ r)
    {K : Form2 N Fine} {c β M : ℝ} {s : ℕ} (hβ : β ≤ 1) (hs : 4 * s < Coarse)
    (hf : HolderBoundOn U Y Y ((2 * h + 1) * s) (fun i : Fin 4 × Fin 4 ↦ plaqCell i.1 i.2)
      (fun i ↦ K i.1 i.2) c β)
    (hK : ∀ μ ν x, (∀ v ∈ plaqCell μ ν, ofs x v ∈ Y) → ‖K μ ν x‖ ≤ M) :
    HolderBoundOn V X X s (fun i : Fin 4 × Fin 4 ↦ plaqCell i.1 i.2)
      (fun i ↦ Q2step h m k j U K i.1 i.2) (c + averageConst N h * s * ω * M) β := by
  rintro ⟨μ, ν⟩ y y' γ hy hy' hγ hd₀ hds hX
  have hU := H.isGField.gauge
  have hconst : 0 ≤ 12 * Real.sqrt N * (2 * h + 1 : ℕ) ^ 2 * ω := by
    have := H.nonneg
    positivity
  have key (x : Pts h) (p : ℕ) (hp : p < 2 * h + 1) (q : ℕ) (hq : q < 2 * h + 1) :
      ‖Ad (V.hol γ) (Ad (uG U (up h m k j y') h
          (ofs (up h m k j y') (offP h x) + p • unit _ μ + q • unit _ ν))
          (K μ ν (ofs (up h m k j y') (offP h x) + p • unit _ μ + q • unit _ ν))) -
        Ad (uG U (up h m k j y) h (ofs (up h m k j y) (offP h x) + p • unit _ μ + q • unit _ ν))
          (K μ ν (ofs (up h m k j y) (offP h x) + p • unit _ μ + q • unit _ ν))‖ ≤
      (c + averageConst N h * s * ω * M) * ((d1 y y' : ℝ) / s) ^ β := by
    have hw := sum_natAbs_rep_le (up h m k j y) μ ν (offP_inM h x) hp hq
    rw [← ofs_sq, ← ofs_sq, uG_eq_hol_stair U (up h m k j y) (up h m k j y'),
      uG_eq_hol_stair U (up h m k j y) (up h m k j y)]
    set v := offP h x + Pi.single μ (p : ℤ) + Pi.single ν (q : ℤ)
    have e (z : Site Fine) : ofs z v = ofs z (AxialReference.rep (up h m k j y) h
        (ofs (up h m k j y) v)) := by
      rw [← rep_ofs_eq_rep_ofs _ z, StraightExtension.ofs_rep]
    have main := H.norm_Ad_mul_sub_Ad_stair_le hj hG hr hω
      (fun i : Fin 4 × Fin 4 ↦ zero_mem_plaqCell i.1 i.2)
      (fun _ _ hv σ ↦ mem_Icc_of_mem_plaqCell hv σ) hβ hf (fun i ↦ hK i.1 i.2) (μ, ν) hγ hd₀ hds
      hs hX (List.Perm.refl _) hw (hol_isU hU _) (hol_isU hU _)
      (by rwa [sub_self, norm_zero]) (by rwa [sub_self, norm_zero])
    rwa [← e, ← e] at main
  have hB := (norm_nonneg _).trans (key (fun _ ↦ 0) 0 (by omega) 0 (by omega))
  change ‖Ad (V.hol γ) (Q2step h m k j U K μ ν y') - Q2step h m k j U K μ ν y‖ ≤ _
  simp only [Q2step_apply, meanTransport, Ad_smul, Ad_sum, ← smul_sub, ← Finset.sum_sub_distrib]
  rw [norm_smul, norm_inv, norm_pow, Complex.norm_natCast, inv_mul_le_iff₀ (by positivity)]
  exact norm_card_inv_smul_sum_le hB key

end IsRegularAverage

end CoreLean.MultiscaleAverages
