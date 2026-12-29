module

public import CoreLean.RetainedAdmissiblePairChartBounds
public import CoreLean.CubeContourBall
public import CoreLean.WilsonLoop.Core.LoopsInBox
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Ring.UnitsConj

/-!
# The charts of the group mean after a bounded gauge transformation

The conditions under which the average at a bond is defined and covariant, that the transports from
the two ends and the loops of the bond lie in the charts of the group mean (upstream's `GoodAt` and
`LoopsGood`), do not change under a unitary gauge transformation.  A transformation `u` with values
in `GL_N(ℂ)` conjugates the quotients of the transports from a site `y` by `u(y)`, which multiplies
their distances from `1` by at most `‖u(y)‖ ‖u(y)⁻¹‖`.  So for transformations with a bound
`‖u‖ ‖u⁻¹‖ ≤ K` the conditions hold if the loops lie in a ball with a radius small with `1/K`.

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) uses transformations with `K = 16`
(`prop:parameter-field`(vi)).

## Main statements

* `CoreLean.RelativeAverage.goodAt_gauge_of_loopsIn_of_le`: loops in a small ball give the charts of
  the transports and of the loops after a gauge transformation with `‖u‖ ‖u⁻¹‖ ≤ K` at the two ends
  of the bond.

## References

* Core `def:average`, `lem:average-domain`, `def:group-mean`, `lem:group-mean`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The norm of a transport and of its inverse**: at most `c^{|γ|}` if the values on the bonds of
the path and their inverses have norms at most `c`, `c ≥ 1`. -/
theorem Config.norm_hol_le_pow {n : ℕ} [NeZero n] {V : Config N n} {c : ℝ} (hc : 1 ≤ c)
    (γ : List (Bond n))
    (h : ∀ t ∈ γ, ‖(V.val t : Mat)‖ ≤ c ∧ ‖(((V.val t)⁻¹ : GLN) : Mat)‖ ≤ c) :
    ‖(V.hol γ : Mat)‖ ≤ c ^ γ.length ∧ ‖(((V.hol γ)⁻¹ : GLN) : Mat)‖ ≤ c ^ γ.length := by
  induction γ with
  | nil => simpa using norm_one_mat_le (N := N)
  | cons t γ ih =>
    rw [List.forall_mem_cons] at h
    obtain ⟨h₁, h₂⟩ := ih h.2
    rw [Transports.hol_cons, mul_inv_rev, Units.val_mul, Units.val_mul, List.length_cons]
    exact ⟨((norm_mul_le _ _).trans (mul_le_mul h.1.1 h₁ (norm_nonneg _) (by linarith))).trans_eq
        (pow_succ' _ _).symm,
      ((norm_mul_le _ _).trans (mul_le_mul h₂ h.1.2 (norm_nonneg _) (by positivity))).trans_eq
        (pow_succ _ _).symm⟩

namespace RelativeAverage

open LatticePaths BlockPaths AverageHolo AxialReference StraightExtension RegularAverages

variable {n : ℕ} [NeZero n] {h : ℕ} {y : Site n} {μ : Fin 4}

/-- **Loops in a small ball give the open charts after a bounded gauge transformation** (Core,
`def:average`, `lem:average-domain`): if the loops of a bond lie in the ball of radius `ρ`,
`2¹⁴ 4^L K ρ ≤ 1`, the values on the bonds of its two blocks and their inverses have norms at most
`2`, and `‖u‖ ‖u⁻¹‖ ≤ K` at the ends of the bond, the transports of `V^u` from the two ends and the
loops of `V^u` are in the charts of the group mean. -/
theorem goodAt_gauge_of_loopsIn_of_le (hn : 4 * h + 2 ≤ n) {V : Config N n} {ρ K : ℝ}
    (hρ₀ : 0 ≤ ρ) (hK : 1 ≤ K) (hρ : 2 ^ 14 * 4 ^ (2 * h + 1) * (K * ρ) ≤ 1)
    (hV : LoopsIn (Average.InBall ρ) V y μ h)
    (hb : ∀ ν z, BoxBond y h μ ν z →
      ‖(V ν z : Mat)‖ ≤ 2 ∧ ‖(((V ν z)⁻¹ : GLN) : Mat)‖ ≤ 2)
    {u : Site n → GLN} (hu : ‖(u y : Mat)‖ * ‖(((u y)⁻¹ : GLN) : Mat)‖ ≤ K)
    (hu' : ‖(u (cPlus y μ h) : Mat)‖ * ‖(((u (cPlus y μ h))⁻¹ : GLN) : Mat)‖ ≤ K) :
    GoodAt (V.gauge u) y h ∧ GoodAt (V.gauge u) (cPlus y μ h) h ∧ LoopsGood (V.gauge u) y μ h := by
  -- the four factors of a loop
  have hloop (x : Pts h) (Γ Γ' : Ords (offP h x)) :
      V.hol (lpath (ι := Pts h) (P := fun x => Ords (offP h x)) y μ (2 * h + 1) (offP h) (ordG h) x
        Γ Γ') = holG V y h x Γ * V.hol (segZ μ (ofs y (offP h x)) ((2 * h + 1 : ℕ) : ℤ)) *
          (holG V (cPlus y μ h) h x Γ')⁻¹ * (V.hol (segZ μ y ((2 * h + 1 : ℕ) : ℤ)))⁻¹ := by
    simp only [lpath, hol_append, rv, Transports.hol_rev, holG, cPlus]
  set T := V.hol (segZ μ y ((2 * h + 1 : ℕ) : ℤ)) with hT
  -- the quotients of two loops
  have hρ₁ : ρ ≤ 1 / 2 := by
    have : (1 : ℝ) ≤ 4 ^ (2 * h + 1) := one_le_pow₀ (by norm_num)
    nlinarith [mul_nonneg (by linarith : 0 ≤ K - 1) hρ₀]
  have hρ' : (ρ + ρ) / (1 - ρ) ≤ 4 * ρ := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  -- the straight path from `c₋` to `c₊`
  have hbox : ∀ t ∈ segZ μ y ((2 * h + 1 : ℕ) : ℤ),
      (Bm y h t.site ∨ Bp y h μ t.site) ∧ (Bm y h t.plus ∨ Bp y h μ t.plus) := by
    have := (paths_in (y := y) hn μ (inM_zero h) [] List.nodup_nil).2.2
    rwa [ofs_zero] at this
  have hval {t : Bond n} (ht : (Bm y h t.site ∨ Bp y h μ t.site) ∧
      (Bm y h t.plus ∨ Bp y h μ t.plus)) :
      ‖(V.val t : Mat)‖ ≤ 2 ∧ ‖(((V.val t)⁻¹ : GLN) : Mat)‖ ≤ 2 := by
    obtain ⟨z, ν, s⟩ := t
    obtain ⟨h₁, h₂⟩ := ht
    cases s
    · simp only [Bond.plus, Bool.false_eq_true, ↓reduceIte] at h₂
      have := hb ν (z - unit n ν) ⟨h₂, by rwa [sub_add_cancel]⟩
      simpa only [Config.val, Bool.false_eq_true, ↓reduceIte, _root_.inv_inv] using this.symm
    · simp only [Bond.plus, ↓reduceIte] at h₂
      simpa only [Config.val, ↓reduceIte] using hb ν z ⟨h₁, h₂⟩
  have hTn : ‖((T⁻¹ : GLN) : Mat)‖ * ‖((T⁻¹⁻¹ : GLN) : Mat)‖ ≤ 4 ^ (2 * h + 1) := by
    obtain ⟨h₁, h₂⟩ := Config.norm_hol_le_pow one_le_two _ fun t ht ↦ hval (hbox t ht)
    rw [length_segZ, Int.natAbs_natCast, ← hT] at h₁ h₂
    rw [_root_.inv_inv, show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]
    exact mul_le_mul h₂ h₁ (norm_nonneg _) (by positivity)
  have hρ₂ : K * (4 ^ (2 * h + 1) * (4 * ρ)) ≤ 1 / 4096 := by linarith
  have hρ₃ : 4 * ρ ≤ 4 ^ (2 * h + 1) * (4 * ρ) :=
    le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
  -- the quotients of the transports after the transformation
  have hq₁ (x : Pts h) (i) : ‖(quotG V y h x i : Mat) - 1‖ ≤ 4 ^ (2 * h + 1) * (4 * ρ) := by
    refine le_trans ?_ hρ₃
    have e : quotG V y h x i =
        V.hol (lpath (ι := Pts h) (P := fun x => Ords (offP h x)) y μ (2 * h + 1) (offP h) (ordG h)
          x (enumG h x i) (firstG h x)) *
        (V.hol (lpath (ι := Pts h) (P := fun x => Ords (offP h x)) y μ (2 * h + 1) (offP h) (ordG h)
          x (firstG h x) (firstG h x)))⁻¹ := by
      rw [hloop, hloop, quotG]
      group
    rw [e]
    exact (Units.norm_mul_inv_sub_one_le _ _ (hV x _ _) (hV x _ _) (by linarith)).trans hρ'
  have hq₂ (x : Pts h) (i) :
      ‖(quotG V (cPlus y μ h) h x i : Mat) - 1‖ ≤ 4 ^ (2 * h + 1) * (4 * ρ) := by
    have e : quotG V (cPlus y μ h) h x i = T⁻¹ *
        (V.hol (lpath (ι := Pts h) (P := fun x => Ords (offP h x)) y μ (2 * h + 1) (offP h) (ordG h)
          x (firstG h x) (enumG h x i)))⁻¹ *
        V.hol (lpath (ι := Pts h) (P := fun x => Ords (offP h x)) y μ (2 * h + 1) (offP h) (ordG h)
          x (firstG h x) (firstG h x)) * T⁻¹⁻¹ := by
      rw [hloop, hloop, quotG]
      group
    rw [e, mul_assoc T⁻¹]
    exact Units.norm_conj_sub_one_le _ hTn
      ((Units.norm_inv_mul_sub_one_le _ _ (hV x _ _) (hV x _ _) (by linarith)).trans hρ')
  have hgood {w : Site n} (hw : ‖(u w : Mat)‖ * ‖(((u w)⁻¹ : GLN) : Mat)‖ ≤ K)
      (hq : ∀ x i, ‖(quotG V w h x i : Mat) - 1‖ ≤ 4 ^ (2 * h + 1) * (4 * ρ)) :
      GoodAt (V.gauge u) w h := by
    have hq' (x) (i) : ‖(quotG (V.gauge u) w h x i : Mat) - 1‖ ≤ 1 / 4096 := by
      have e : quotG (V.gauge u) w h x i = u w * quotG V w h x i * (u w)⁻¹ := by
        simp only [quotG, holG_gauge]; group
      rw [e]
      exact (Units.norm_conj_sub_one_le _ hw (hq x i)).trans hρ₂
    exact ⟨fun x i ↦ (hq' x i).trans_lt (by norm_num), fun x ↦
      (RetainedAdmissiblePair.expsG_bound_of_quot (by norm_num) le_rfl (hq' x)).trans_lt
        (by norm_num)⟩
  refine ⟨hgood hu hq₁, hgood hu' hq₂, fun x Γ Γ' ↦ ?_⟩
  rw [hol_lpath_gauge]
  refine (Units.norm_conj_sub_one_le _ hu (hV x Γ Γ')).trans_lt ?_
  have : K * ρ ≤ K * (4 ^ (2 * h + 1) * (4 * ρ)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  linarith

end RelativeAverage

end CoreLean
