module

public import CoreLean.SS4e
public import CoreLean.WalkDomDiffGlue
public import CoreLean.WilsonLoop.Core.CurrentRemainderOn
public import CoreLean.WilsonLoop.Core.StepLayerIncrement
public import CoreLean.WilsonLoop.Core.TwoMovesCurl

/-!
# The currents of two moves of a base — `lem:two-moves`

Let `W₀ = e^{ia₀𝐒₀}U` be a base over a reference field `U`, and `𝔶`, `𝔶'` two `1`-forms with values
in `𝔤^c`.  By the expansion `eq:current-expansion` of the two currents over `W₀`

`J(e^{ia₀𝔶}W₀) - J(e^{ia₀𝔶'}W₀) = D^*_U K + p`, `K = D_{W₀}(𝔶 - 𝔶')`,

with `p = (D^*_{W₀} - D^*_U)K + 𝐅(W₀, 𝔶) - 𝐅(W₀, 𝔶')`.  `Core/TwoMovesCurl.lean` bounds `K` and its
increments; this file bounds `p` in the unit `a(x)` and joins the bounds.

## Main statements

* `CoreLean.WilsonLoop.pow_mul_norm_current_sub_sub_le_of_unit`: the bound of `p` in one unit.
* `CoreLean.WilsonLoop.DomainSeq.plaqDev_extend_le_of_mem_plaqCorners`: the plaquettes of a regular
  field in the unit of a corner.
* `CoreLean.WilsonLoop.LocalisedSetting.two_moves_bounds`: `lem:two-moves`.

## References

* Core `lem:two-moves`, `eq:entry-size`, `eq:entry-bounds`, `eq:current-expansion`,
  `eq:current-remainder`, `cor:moved-plaquette`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Transports LatticePaths LatticeKappa SpaceStability

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {G : GaugeGroup N}

/-! ### In a unit -/

variable [NeZero N] {S : Scales} {U : Config N S.size} {A c c' : Form1 N S.size}
  {a τ m t : ℝ} {x : Site S.size} {μ : Fin 4} {D : Finset (Site S.size)}

/-- **The plaquettes of the move `e^{ia₀A}U`** (Core `cor:moved-plaquette`): a plaquette of `U`
which is at most `t (a₀/a)²` is at most `(t + 10τ)(a₀/a)²` for the move, if `N(A; x) ≤ τ`. -/
theorem hs_plaq_expMul_le (hU : IsGField G U) (ha : S.spacing 0 ≤ a) {ν : Fin 4}
    (hA : unitNorm U A a x ≤ τ) (ht : 0 ≤ t)
    (hP : hs (((plaq U μ ν x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat) - 1) ≤
      t * (S.spacing 0 / a) ^ 2)
    (htN : Real.sqrt N * t ≤ 1 / 512) (hτ : τ ≤ 1 / 512) :
    hs (((plaq (expMul (S.spacing 0 : ℂ) A U) μ ν x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat) - 1) ≤
      (t + 10 * τ) * (S.spacing 0 / a) ^ 2 := by
  have h₀ := S.spacing_pos 0
  have ha' := h₀.trans_le ha
  have hv (κ : Fin 4) := (mul_norm_le_unitNorm (U := U) (c := A) ha'.le κ).trans hA
  have hw (κ κ' : Fin 4) := (mul_norm_add_unit_le hU ha κ κ').trans hA
  have hg (i : Fin 4 × Fin 4) := (sq_mul_norm_gradU_le_unitNorm (U := U) (c := A) ha'.le i).trans hA
  have h := MovedPlaquette.moved_plaquette G (Nat.one_le_iff_ne_zero.2 (NeZero.ne N)) U hU A μ ν x
    h₀ ha ht ((unitNorm_nonneg ha'.le).trans hA) hP (hv μ) (hw μ ν) (hw ν μ) (hv ν) (hg (μ, ν))
    (hg (ν, μ)) htN hτ
  have e : MovedPlaquette.move U A (S.spacing 0) = expMul (S.spacing 0 : ℂ) A U := by
    ext1 κ; ext1 y
    simp only [MovedPlaquette.move, expMul, mul_smul]
  rw [e] at h
  calc _ ≤ hs (((plaq U μ ν x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat) - 1) +
        hs (((plaq (expMul (S.spacing 0 : ℂ) A U) μ ν x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat) -
          ((plaq U μ ν x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat)) :=
        le_of_eq_of_le (congrArg hs (by abel)) (hs_add_le _ _)
    _ ≤ _ := (add_le_add hP (h.1.trans h.2)).trans_eq (by ring)

/-- **The remainder of the current over the move `W₀ = e^{ia₀A}U`** (Core `eq:current-remainder`),
in a unit `a`: `a³‖𝐅(W₀, c)(x)‖ ≤ 512N m`, for `N(A; ·) ≤ τ` and `N(c; ·) ≤ m` at the sites `x` and
`x - e_ν`, and plaquettes of `U` there of at most `t (a₀/a)²`, if `t`, `τ` and `m` are small. -/
theorem pow_mul_norm_currentRemainder_expMul_le (hG : G.LieInput) (hGc : G.carrier ≤ G.complexified)
    (hU : IsGField G U) (ha : S.spacing 0 ≤ a) (hAc : ∀ b ∈ bondsIn D, A b.1 b.2 ∈ G.lieC)
    (hcc : ∀ b ∈ bondsIn D, c b.1 b.2 ∈ G.lieC) (hb : (μ, x) ∈ innerBondsIn D)
    (hA : ∀ ν, ν ≠ μ → ∀ y ∈ ({x, x - unit _ ν} : Finset (Site S.size)), unitNorm U A a y ≤ τ)
    (hc : ∀ ν, ν ≠ μ → ∀ y ∈ ({x, x - unit _ ν} : Finset (Site S.size)), unitNorm U c a y ≤ m)
    (hP : ∀ ν, ν ≠ μ → ∀ y ∈ ({x, x - unit _ ν} : Finset (Site S.size)),
      hs (((plaq U ν μ y : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat) - 1) ≤ t * (S.spacing 0 / a) ^ 2)
    (htN : Real.sqrt N * t ≤ 1 / 512) (hτ : τ ≤ 1 / 512)
    (htτ : t + 10 * τ ≤ 1 / (48 * Real.sqrt N)) (hm : m ≤ 1 / (48 * Real.sqrt N)) :
    a ^ 3 * ‖currentRemainder (S.spacing 0 : ℂ) hG (expMul (S.spacing 0 : ℂ) A U) c μ x‖ ≤
      512 * N * m := by
  have h₀ := S.spacing_pos 0
  have ha' := h₀.trans_le ha
  have hn : ‖(S.spacing 0 : ℂ)‖ = S.spacing 0 := by
    rw [Complex.norm_real, Real.norm_of_nonneg h₀.le]
  have hN₁ : (1 : ℝ) ≤ Real.sqrt N := by
    rw [Real.one_le_sqrt]; exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne N)
  have h48 : 1 / (48 * Real.sqrt N) ≤ 1 / 48 := by
    gcongr; linarith
  obtain ⟨ν₀, hν₀⟩ := exists_ne μ
  have hm₀ : 0 ≤ m := (unitNorm_nonneg ha'.le).trans (hc ν₀ hν₀ x (by simp))
  have hτ₀ : 0 ≤ τ := (unitNorm_nonneg ha'.le).trans (hA ν₀ hν₀ x (by simp))
  have ht₀ : 0 ≤ t := nonneg_of_mul_nonneg_left ((Real.sqrt_nonneg _).trans (hP ν₀ hν₀ x (by simp)))
    (by positivity)
  -- the values and the first differences of the two fields at the sites of the star
  have hsmall {κ : Fin 4} {y : Site S.size} (h : unitNorm U A a y ≤ τ) :
      S.spacing 0 * ‖A κ y‖ ≤ 1 / 32 :=
    ((mul_le_mul_of_nonneg_right ha (norm_nonneg _)).trans
      ((mul_norm_le_unitNorm ha'.le κ).trans h)).trans (hτ.trans (by norm_num))
  have hv {κ : Fin 4} {y : Site S.size} (h : unitNorm U c a y ≤ m) : ‖c κ y‖ ≤ m / a :=
    (le_div_iff₀' ha').2 ((mul_norm_le_unitNorm ha'.le κ).trans h)
  have hw {κ κ' : Fin 4} {y : Site S.size} (h : unitNorm U c a y ≤ m) :
      ‖c κ' (y + unit _ κ)‖ ≤ m / a :=
    (le_div_iff₀' ha').2 ((mul_norm_add_unit_le hU ha κ κ').trans h)
  have hd {κ κ' : Fin 4} {y : Site S.size} (h : unitNorm U A a y ≤ τ)
      (h' : unitNorm U c a y ≤ m) :
      ‖Dfw (S.spacing 0 : ℂ) (expMul (S.spacing 0 : ℂ) A U) κ (c κ') y‖ ≤ 2 * m / a ^ 2 := by
    refine (le_div_iff₀' (by positivity)).2 ?_
    refine (sq_mul_norm_gradU_expMul_le hU ha (hτ.trans (by norm_num)) h h' (κ, κ')).trans ?_
    gcongr
    linarith
  have key := norm_currentRemainder_le_on (a := (S.spacing 0 : ℂ))
    (U := expMul (S.spacing 0 : ℂ) A U) (A := c) hG (Complex.ofReal_ne_zero.2 h₀.ne')
    (fun b hb ↦ G.complexified.mul_mem (by
      rw [mul_smul]
      exact Subgroup.subset_closure
        ⟨(S.spacing 0 : ℂ) • A b.1 b.2, (G.lieCSubmodule hG).smul_mem _ (hAc b hb), rfl⟩)
        (hGc (hU _ _))) hcc hb (m₀ := m / a) (m₁ := 2 * m / a ^ 2)
    (h := (t + 10 * τ) * (S.spacing 0 / a) ^ 2) (by positivity) (by positivity)
    ((mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ (by positivity) ((div_le_one ha').2 ha))).trans htτ)
    (by
      rw [hn, mul_div_assoc', div_le_iff₀ ha', mul_comm]
      exact mul_le_mul hm ha h₀.le (by positivity))
    (fun ν hν y hy ↦ hs_plaq_expMul_le hU ha (hA ν hν y hy) ht₀ (hP ν hν y hy) htN hτ)
    (fun ν hν y hy ↦ ⟨hv (hc ν hν y hy), hv (hc ν hν y hy), hw (hc ν hν y hy),
      hw (hc ν hν y hy)⟩)
    (fun ν hν y hy Z ↦ ⟨RetainedSmallField.Ad_moved_le h₀ (hsmall (hA ν hν y hy)) (hU _ _) Z,
      RetainedSmallField.Ad_moved_le h₀ (hsmall (hA ν hν y hy)) (hU _ _) Z⟩)
    (fun ν hν Z ↦ RetainedSmallField.Ad_moved_inv_le h₀ (hsmall (hA ν hν _ (by simp)))
      (hU _ _) Z)
    (fun ν hν y hy ↦ ⟨hd (hA ν hν y hy) (hc ν hν y hy), hd (hA ν hν y hy) (hc ν hν y hy)⟩)
    fun ν hν ↦ hd (hA ν hν _ (by simp)) (hc ν hν _ (by simp))
  rw [hn] at key
  have hq : S.spacing 0 / a ≤ 1 := (div_le_one ha').2 ha
  calc _ ≤ a ^ 3 * (512 * N * ((m / a + S.spacing 0 * (2 * m / a ^ 2)) *
        (2 * m / a ^ 2 + (S.spacing 0)⁻¹ ^ 2 * ((t + 10 * τ) * (S.spacing 0 / a) ^ 2)) +
          (m / a) ^ 3)) := by gcongr
    _ = 512 * N * ((m + S.spacing 0 / a * (2 * m)) * (2 * m + (t + 10 * τ)) + m ^ 3) := by
        field_simp
    _ ≤ 512 * N * ((m + 1 * (2 * m)) * (2 * (1 / 48) + 1 / 48) + m * (1 / 48) ^ 2) := by
        have h₁ := hm.trans h48
        have h₂ := htτ.trans h48
        rw [show m ^ 3 = m * m ^ 2 by ring]
        gcongr
    _ ≤ 512 * N * m := by
        gcongr
        linarith

/-- **The divergences at `e^{ia₀A}U` and at `U`**, in a unit `a`:
`a³‖(D^*_{e^{ia₀A}U} - D^*_U)K(x)‖ ≤ 24τk`, for `a‖A‖ ≤ τ` and `a²‖K‖ ≤ k` at the sites
`x - e_ν`. -/
theorem pow_mul_norm_Ds2_expMul_sub_le (hU : IsGField G U) (ha : S.spacing 0 ≤ a)
    (K : Form2 N S.size) {k : ℝ} (hτ : τ ≤ 1 / 32)
    (hA : ∀ ν, ν ≠ μ → a * ‖A ν (x - unit _ ν)‖ ≤ τ)
    (hK : ∀ ν, ν ≠ μ → a ^ 2 * ‖K ν μ (x - unit _ ν)‖ ≤ k) :
    a ^ 3 * ‖Ds2 (S.spacing 0 : ℂ) (expMul (S.spacing 0 : ℂ) A U) K μ x -
      Ds2 (S.spacing 0 : ℂ) U K μ x‖ ≤ 24 * τ * k := by
  have h₀ := S.spacing_pos 0
  have ha' := h₀.trans_le ha
  obtain ⟨ν₀, hν₀⟩ := exists_ne μ
  have hτ₀ : 0 ≤ τ := (by positivity : (0 : ℝ) ≤ _).trans (hA ν₀ hν₀)
  have hk₀ : 0 ≤ k := (by positivity : (0 : ℝ) ≤ _).trans (hK ν₀ hν₀)
  have key (ν : Fin 4) (hν : ν ≠ μ) :
      a ^ 3 * ‖Dbw (S.spacing 0 : ℂ) (expMul (S.spacing 0 : ℂ) A U) ν (K ν μ) x -
        Dbw (S.spacing 0 : ℂ) U ν (K ν μ) x‖ ≤ 8 * τ * k := by
    have h := RetainedSmallField.dbw_moved_le h₀ (((mul_le_mul_of_nonneg_right ha
      (norm_nonneg _)).trans (hA ν hν)).trans hτ) (hU ν (x - unit _ ν))
      (K ν μ (x - unit _ ν)) (K ν μ x)
    calc _ ≤ a ^ 3 * (8 * ‖A ν (x - unit _ ν)‖ * ‖K ν μ (x - unit _ ν)‖) := by
          gcongr; exact h
      _ = 8 * (a * ‖A ν (x - unit _ ν)‖) * (a ^ 2 * ‖K ν μ (x - unit _ ν)‖) := by ring
      _ ≤ _ := by gcongr; exacts [hA ν hν, hK ν hν]
  have e : Ds2 (S.spacing 0 : ℂ) (expMul (S.spacing 0 : ℂ) A U) K μ x -
      Ds2 (S.spacing 0 : ℂ) U K μ x = ∑ ν ∈ univ.erase μ,
        (Dbw (S.spacing 0 : ℂ) (expMul (S.spacing 0 : ℂ) A U) ν (K ν μ) x -
          Dbw (S.spacing 0 : ℂ) U ν (K ν μ) x) := by
    simp only [Ds2, ← Finset.sum_filter, Finset.sum_sub_distrib, Finset.filter_ne']
  rw [e, ← le_div_iff₀' (by positivity)]
  refine (norm_sum_le_of_le _ fun ν hν ↦ (le_div_iff₀' (by positivity)).2
    (key ν (ne_of_mem_erase hν))).trans_eq ?_
  rw [Finset.sum_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-- **The currents of two moves of `W₀ = e^{ia₀A}U`** (Core `lem:two-moves`), in a unit `a`: the
form `p = J(e^{ia₀c}W₀) - J(e^{ia₀c'}W₀) - D^*_U D_{W₀}(c - c')` satisfies `a³‖p(x)‖ ≤ 1025N m`,
for `N(A; ·) ≤ τ`, `N(c; ·) ≤ m` and `N(c'; ·) ≤ m` at the sites `x` and `x - e_ν`, and plaquettes
of `U` there of at most `t (a₀/a)²`, if `t`, `τ` and `m` are small. -/
theorem pow_mul_norm_current_sub_sub_le_of_unit (hG : G.LieInput) (hGc : G.carrier ≤ G.complexified)
    (hU : IsGField G U) (ha : S.spacing 0 ≤ a) (hAc : ∀ b ∈ bondsIn D, A b.1 b.2 ∈ G.lieC)
    (hcc : ∀ b ∈ bondsIn D, c b.1 b.2 ∈ G.lieC) (hcc' : ∀ b ∈ bondsIn D, c' b.1 b.2 ∈ G.lieC)
    (hb : (μ, x) ∈ innerBondsIn D)
    (hA : ∀ ν, ν ≠ μ → ∀ y ∈ ({x, x - unit _ ν} : Finset (Site S.size)), unitNorm U A a y ≤ τ)
    (hc : ∀ ν, ν ≠ μ → ∀ y ∈ ({x, x - unit _ ν} : Finset (Site S.size)), unitNorm U c a y ≤ m)
    (hc' : ∀ ν, ν ≠ μ → ∀ y ∈ ({x, x - unit _ ν} : Finset (Site S.size)), unitNorm U c' a y ≤ m)
    (hP : ∀ ν, ν ≠ μ → ∀ y ∈ ({x, x - unit _ ν} : Finset (Site S.size)),
      hs (((plaq U ν μ y : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat) - 1) ≤ t * (S.spacing 0 / a) ^ 2)
    (htN : Real.sqrt N * t ≤ 1 / 512) (hτ : τ ≤ 1 / 512)
    (htτ : t + 10 * τ ≤ 1 / (48 * Real.sqrt N)) (hm : m ≤ 1 / (48 * Real.sqrt N)) :
    a ^ 3 * ‖current (S.spacing 0 : ℂ) hG
          (expMul (S.spacing 0 : ℂ) c (expMul (S.spacing 0 : ℂ) A U)) μ x -
        current (S.spacing 0 : ℂ) hG
          (expMul (S.spacing 0 : ℂ) c' (expMul (S.spacing 0 : ℂ) A U)) μ x -
        Ds2 (S.spacing 0 : ℂ) U
          (D1 (S.spacing 0 : ℂ) (expMul (S.spacing 0 : ℂ) A U) (c - c')) μ x‖ ≤
      1025 * N * m := by
  have ha' := (S.spacing_pos 0).trans_le ha
  obtain ⟨ν₀, hν₀⟩ := exists_ne μ
  have hm₀ : 0 ≤ m := (unitNorm_nonneg ha'.le).trans (hc ν₀ hν₀ x (by simp))
  have hτ₀ : 0 ≤ τ := (unitNorm_nonneg ha'.le).trans (hA ν₀ hν₀ x (by simp))
  have hN₁ : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne N)
  have h₁ := pow_mul_norm_currentRemainder_expMul_le hG hGc hU ha hAc hcc hb hA hc hP htN hτ htτ hm
  have h₂ := pow_mul_norm_currentRemainder_expMul_le hG hGc hU ha hAc hcc' hb hA hc' hP htN hτ htτ
    hm
  have h₃ := pow_mul_norm_Ds2_expMul_sub_le (A := A) (τ := τ) (μ := μ) (x := x) hU ha
    (D1 (S.spacing 0 : ℂ) (expMul (S.spacing 0 : ℂ) A U) (c - c')) (k := 6 * m)
    (hτ.trans (by norm_num))
    (fun ν hν ↦ (mul_norm_le_unitNorm ha'.le ν).trans (hA ν hν _ (by simp)))
    fun ν hν ↦ by
      have h := sq_mul_norm_D1_expMul_le (c := c - c') (m := 2 * m) hU ha
        ((hA ν hν (x - unit _ ν) (by simp)).trans (hτ.trans (by norm_num)))
        ((unitNorm_sub_le ha'.le).trans ((add_le_add (hc ν hν _ (by simp))
          (hc' ν hν _ (by simp))).trans_eq (two_mul m).symm))
      refine ((mul_le_mul_of_nonneg_left (norm_le_pi_norm (fun i : Fin 4 × Fin 4 ↦
        D1 (S.spacing 0 : ℂ) (expMul (S.spacing 0 : ℂ) A U) (c - c') i.1 i.2 (x - unit _ ν))
        (ν, μ)) (sq_nonneg a)).trans h).trans_eq (by ring)
  rw [current_expMul, current_expMul (U := expMul (S.spacing 0 : ℂ) A U) (A := c')]
  set W := expMul (S.spacing 0 : ℂ) A U
  have e : (current (S.spacing 0 : ℂ) hG W + Ds2 (S.spacing 0 : ℂ) W (D1 (S.spacing 0 : ℂ) W c) +
        currentRemainder (S.spacing 0 : ℂ) hG W c) μ x -
      (current (S.spacing 0 : ℂ) hG W + Ds2 (S.spacing 0 : ℂ) W (D1 (S.spacing 0 : ℂ) W c') +
        currentRemainder (S.spacing 0 : ℂ) hG W c') μ x -
      Ds2 (S.spacing 0 : ℂ) U (D1 (S.spacing 0 : ℂ) W (c - c')) μ x =
      (Ds2 (S.spacing 0 : ℂ) W (D1 (S.spacing 0 : ℂ) W (c - c')) μ x -
        Ds2 (S.spacing 0 : ℂ) U (D1 (S.spacing 0 : ℂ) W (c - c')) μ x) +
      (currentRemainder (S.spacing 0 : ℂ) hG W c μ x -
        currentRemainder (S.spacing 0 : ℂ) hG W c' μ x) := by
    rw [D1_sub (A := c), Ds2_sub (U := W)]
    simp only [Pi.add_apply, Pi.sub_apply]
    abel
  rw [e]
  refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
    (add_le_add le_rfl (norm_sub_le _ _))) (by positivity)).trans ?_
  rw [mul_add, mul_add]
  have h₄ : 24 * τ * (6 * m) ≤ 1 * m := by
    rw [show 24 * τ * (6 * m) = 144 * τ * m by ring]
    gcongr
    linarith
  have h₅ := mul_le_mul_of_nonneg_right hN₁ hm₀
  linarith

/-! ### In the units of a sequence of domains -/

omit [NeZero N] in
/-- **The plaquettes of a field of `𝔘_X(t)` in the unit of a corner** (Core,
`eq:plaquette-regular`): a plaquette with corners in `X`, one of them `x`, is at most
`L²t (a₀/a(x))²`, as its other corners lie in the layer of `x` or one below it, or above. -/
theorem DomainSeq.plaqDev_extend_le_of_mem_plaqCorners {e R : ℕ} {he : e ≤ S.mT}
    (𝔇 : DomainSeq S e he R) {X : Finset (Site S.size)} (hG : G.LieInput) (ht : 0 ≤ t)
    {V : SupportField G X} (hV : V ∈ regularFields 𝔇 X hG t) (B : GField G S.size)
    (hRM : 1 ≤ R * S.L ^ e) {y : Site S.size} {μ ν : Fin 4} (hne : μ ≠ ν)
    (hy : plaqCorners y μ ν ⊆ X) (hx : x ∈ plaqCorners y μ ν) :
    (plaqDev (V.extend B) (y, μ, ν) : ℝ) ≤
      (S.L : ℝ) ^ 2 * t * (S.spacing 0 / 𝔇.spacingAt x) ^ 2 := by
  set j := 𝔇.toDomSeq.sc x - 1 with hj
  have h₀ := S.spacing_pos 0
  have hjp := S.spacing_pos j
  have hxp := 𝔇.spacingAt_pos x
  have hs : 𝔇.spacingAt x ≤ S.L * S.spacing j := by
    rw [← S.spacing_succ]
    exact S.spacing_monotone (by omega)
  have hq : S.spacing 0 / S.spacing j ≤ S.L * (S.spacing 0 / 𝔇.spacingAt x) := by
    rw [mul_div_assoc', div_le_div_iff₀ hjp hxp]
    calc _ ≤ S.spacing 0 * (S.L * S.spacing j) := by gcongr
      _ = _ := by ring
  refine (plaqDev_extend_le_of_mem_regularFields 𝔇 hG ht hV B (j := j)
    ((Nat.sub_le _ _).trans (𝔇.toDomSeq.sc_le x)) fun p hp ↦ mem_inter.2 ⟨hy hp, ?_⟩).trans ?_
  · have := 𝔇.toDomSeq.sc_le_succ_of_mem_plaqCorners (by rw [𝔇.toDomSeq_RM]; exact_mod_cast hRM)
      hne hp hx
    exact (𝔇.toDomSeq.mem_iff p j).2 (by omega)
  · calc _ ≤ t * (S.L * (S.spacing 0 / 𝔇.spacingAt x)) ^ 2 := by gcongr
      _ = _ := by ring

namespace LocalisedSetting

variable {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ}
  (𝔖 : LocalisedSetting he R he' R') {y y' : Form1 N S.size} {β ν τ₀ : ℝ} {hG : G.LieInput}
  {V : SupportField G 𝔖.X} {W : Config N S.size}

/-- **The bound of `p` in `eq:entry-bounds`** (Core `lem:two-moves`), at a bond `(μ, x)`, `x ∈ Y'`,
which is an interior bond of a set `D ⊆ Y'^∼` on whose bonds `𝔶` and `𝔶'` have their values in
`𝔤^c`; see `two_moves_bounds`. -/
theorem pow_mul_norm_current_sub_sub_le (hGc : G.carrier ≤ G.complexified)
    (hRM : S.L ≤ R * S.L ^ e) (ht : 0 ≤ t) (hV : V ∈ regularFields 𝔖.D 𝔖.X hG t)
    (hW : EqOnBondsIn 𝔖.X W (expMul (S.spacing 0 : ℂ) A (V.extend 1).toConfig))
    (hAc : ∀ b ∈ bondsIn 𝔖.X, A b.1 b.2 ∈ G.lieC) (hβ : 0 ≤ β)
    (hsmall : 512 * (S.L : ℝ) ^ 2 * Real.sqrt N * (t + τ₀ + ν) ≤ 1) (hx : x ∈ 𝔖.Y)
    (hA : ∀ x' ∈ 𝔖.X, d1 x x' ≤ S.L ^ 𝔖.D.toDomSeq.sc x →
      unitNorm (V.extend 1).toConfig A (𝔖.D.spacingAt x') x' ≤ τ₀)
    (hy : unitNorm (V.extend 1).toConfig y (𝔖.D.spacingAt x) x ≤ ν)
    (hy' : unitNorm (V.extend 1).toConfig y' (𝔖.D.spacingAt x) x ≤ ν)
    (hh : 𝔖.unitHolder β (V.extend 1).toConfig y x ≤ ν)
    (hh' : 𝔖.unitHolder β (V.extend 1).toConfig y' x ≤ ν)
    {D : Finset (Site S.size)} (hD : D ⊆ 𝔖.X) (hyc : ∀ b ∈ bondsIn D, y b.1 b.2 ∈ G.lieC)
    (hyc' : ∀ b ∈ bondsIn D, y' b.1 b.2 ∈ G.lieC) (hb : (μ, x) ∈ innerBondsIn D) :
    𝔖.D.spacingAt x ^ 3 * ‖current (S.spacing 0 : ℂ) hG (expMul (S.spacing 0 : ℂ) y W) μ x -
        current (S.spacing 0 : ℂ) hG (expMul (S.spacing 0 : ℂ) y' W) μ x -
        Ds2 (S.spacing 0 : ℂ) (V.extend 1).toConfig (D1 (S.spacing 0 : ℂ) W (y - y')) μ x‖ ≤
      5125 * N * ν := by
  have hU := (V.extend 1).isGField_toConfig
  have ha : S.spacing 0 ≤ 𝔖.D.spacingAt x := S.spacing_monotone (Nat.zero_le _)
  have ha₀ := 𝔖.D.spacingAt_pos x
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.L_pos
  have hL₂ : (1 : ℝ) ≤ (S.L : ℝ) ^ 2 := one_le_pow₀ hL
  have hN₁ : (1 : ℝ) ≤ Real.sqrt N := by
    rw [Real.one_le_sqrt]; exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne N)
  -- the sites of the star are near `x`, and the corners of its plaquettes lie in `X`
  have hnear {κ : Fin 4} {p : Site S.size} (hp : p ∈ ({x, x - unit _ κ} : Finset (Site S.size))) :
      d1 x p ≤ S.L ^ 𝔖.D.toDomSeq.sc x := by
    refine le_trans ?_ (Nat.one_le_iff_ne_zero.2 (pow_pos S.L_pos _).ne')
    rcases Finset.mem_insert.1 hp with rfl | hp
    · simp [d1_self]
    · rw [Finset.mem_singleton.1 hp]
      exact WalkLocal.d1_sub_unit_le x κ
  have hP (κ : Fin 4) (hκ : κ ≠ μ) (p : Site S.size)
      (hp : p ∈ ({x, x - unit _ κ} : Finset (Site S.size))) :
      hs (((plaq (V.extend 1).toConfig κ μ p : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat) - 1) ≤
        (S.L : ℝ) ^ 2 * t * (S.spacing 0 / 𝔖.D.spacingAt x) ^ 2 := by
    refine 𝔖.D.plaqDev_extend_le_of_mem_plaqCorners hG ht hV 1 (S.L_pos.trans_le hRM) hκ
      ((plaqCorners_subset_of_mem_innerBondsIn hb hκ hp).trans hD) ?_
    rcases Finset.mem_insert.1 hp with rfl | hp
    · simp [plaqCorners]
    · rw [Finset.mem_singleton.1 hp]
      simp [plaqCorners]
  have hν : 0 ≤ ν := unitHolder_nonneg.trans hh
  have hτ₀ : 0 ≤ τ₀ := (unitNorm_nonneg ha₀.le).trans (hA x (𝔖.Y_subset_X hx) (by simp [d1_self]))
  have hA' (p : Site S.size) (hp : d1 x p ≤ S.L ^ 𝔖.D.toDomSeq.sc x) :
      unitNorm (V.extend 1).toConfig A (𝔖.D.spacingAt x) p ≤ (S.L : ℝ) ^ 2 * τ₀ :=
    (unitNorm_le_sq_mul ha₀.le (𝔖.D.spacingAt_pos p).le hL (𝔖.D.spacingAt_le_mul_spacingAt hRM
      (((dinf_comm p x).trans_le (dinf_le_d1 x p)).trans hp))).trans
        (mul_le_mul_of_nonneg_left (hA p (𝔖.mem_X_of_d1_le hx hp) hp) (sq_nonneg _))
  -- the numbers
  have hs₀ : 0 < Real.sqrt N := by linarith
  have hsum : (S.L : ℝ) ^ 2 * (t + τ₀ + ν) ≤ 1 / (512 * Real.sqrt N) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have h512 : 1 / (512 * Real.sqrt N) ≤ 1 / 512 := by gcongr; linarith
  have h48 : 10 * (1 / (512 * Real.sqrt N)) ≤ 1 / (48 * Real.sqrt N) := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  have hνL : ν ≤ (S.L : ℝ) ^ 2 * ν := le_mul_of_one_le_left hν hL₂
  have e₁ : 0 ≤ (S.L : ℝ) ^ 2 * t := by positivity
  have e₂ : 0 ≤ (S.L : ℝ) ^ 2 * τ₀ := by positivity
  have hsum' : (S.L : ℝ) ^ 2 * t + (S.L : ℝ) ^ 2 * τ₀ + (S.L : ℝ) ^ 2 * ν ≤
    1 / (512 * Real.sqrt N) := by linarith
  have key := pow_mul_norm_current_sub_sub_le_of_unit (τ := (S.L : ℝ) ^ 2 * τ₀) (m := 5 * ν)
    (t := (S.L : ℝ) ^ 2 * t) hG hGc hU ha
    (fun b hb ↦ hAc b (bondsIn_mono hD hb)) hyc hyc' hb (fun κ _ p hp ↦ hA' p (hnear hp))
    (fun κ _ p hp ↦ 𝔖.unitNorm_le_of_unitHolder_le hU hβ hx hy hh (hnear hp))
    (fun κ _ p hp ↦ 𝔖.unitNorm_le_of_unitHolder_le hU hβ hx hy' hh' (hnear hp)) hP
    (by
      have : Real.sqrt N * ((S.L : ℝ) ^ 2 * t) ≤ Real.sqrt N * (1 / (512 * Real.sqrt N)) := by
        gcongr; linarith
      exact this.trans_eq (by field_simp))
    (by linarith) (by linarith) (by linarith)
  have hWD := hW.mono hD
  rw [current_congr_of_eqOnBondsIn (b := (μ, x)) _ hG (hWD.expMul _ y) hb,
    current_congr_of_eqOnBondsIn (b := (μ, x)) _ hG (hWD.expMul _ y') hb,
    SecondEntryForms.Ds2_congr_K (b := (μ, x)) _ _ (fun p κ κ' hp ↦
      D1_congr_of_eqOnBondsIn _ hWD (.refl _ _) (μ := κ) (ν := κ') hp) hb]
  exact key.trans_eq (by ring)

/-- **The currents of two moves of a base** (Core `lem:two-moves`, `eq:entry-size`,
`eq:entry-bounds`), with `c₂₆ = (512 L²√N)⁻¹` and `C₂₆ = 5125N`.  Let `U` be a reference field with
the constant `t`, `W₀ = e^{ia₀𝐒₀}U` a base with the constant `τ₀`, `𝔶` and `𝔶'` two `1`-forms, and
`x` a site of `Y'` with `N(𝔶; x)`, `N(𝔶'; x)`, `[𝔶]_β(x)`, `[𝔶']_β(x)` at most `ν`.  If
`t + τ₀ + ν ≤ c₂₆`, then with `K = D_{W₀}(𝔶 - 𝔶')` and

`p = J(e^{ia₀𝔶}W₀) - J(e^{ia₀𝔶'}W₀) - D^*_U K`,

which is `eq:entry-size`,

* `a(x)³‖p(x)‖ ≤ 5125N ν` at the interior bonds `(μ, x)` of a set `D ⊆ Y'^∼` on whose bonds `𝔶` and
  `𝔶'` have their values in `𝔤^c`: in the Core `D = Y'`;
* `a(x)²‖K(x)‖ ≤ 6ν`;
* `a(x)²‖Ad_{U(γ)}K(z) - K(x)‖ ≤ 24 (|z - x|₁/a(x))^β ν` for the sites `z` with `|z - x|₁ ≤ a(x)`
  and the shortest paths `γ` from `x` to `z`.

Of the reference field only the plaquettes are used (`IsReferenceField.mem_regularFields`), and of
the base that it is `e^{ia₀𝐒₀}U` on the bonds of `Y'^∼` with `𝐒₀` in `𝔤^c` (`IsBaseRep.eq`,
`IsBaseRep.form_mem`).  As in the other statements on currents, `G ⊆ G^c` is a hypothesis
(`GaugeGroup.carrier_le_complexified` for connected `G`), and `L ≤ RM` is the layer separation which
the Core's proof uses for the units at near sites.  On the condition `hA`, at the sites of `Y'^∼`,
and on those on `𝔶` and `𝔶'`, at `x` only, see `sq_mul_norm_curl_sub_le`. -/
theorem two_moves_bounds (hGc : G.carrier ≤ G.complexified)
    (hRM : S.L ≤ R * S.L ^ e) (ht : 0 ≤ t) (hV : V ∈ regularFields 𝔖.D 𝔖.X hG t)
    (hW : EqOnBondsIn 𝔖.X W (expMul (S.spacing 0 : ℂ) A (V.extend 1).toConfig))
    (hAc : ∀ b ∈ bondsIn 𝔖.X, A b.1 b.2 ∈ G.lieC) (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1)
    (hsmall : 512 * (S.L : ℝ) ^ 2 * Real.sqrt N * (t + τ₀ + ν) ≤ 1) (hx : x ∈ 𝔖.Y)
    (hA : ∀ x' ∈ 𝔖.X, d1 x x' ≤ S.L ^ 𝔖.D.toDomSeq.sc x →
      unitNorm (V.extend 1).toConfig A (𝔖.D.spacingAt x') x' ≤ τ₀)
    (hy : unitNorm (V.extend 1).toConfig y (𝔖.D.spacingAt x) x ≤ ν)
    (hy' : unitNorm (V.extend 1).toConfig y' (𝔖.D.spacingAt x) x ≤ ν)
    (hh : 𝔖.unitHolder β (V.extend 1).toConfig y x ≤ ν)
    (hh' : 𝔖.unitHolder β (V.extend 1).toConfig y' x ≤ ν)
    {D : Finset (Site S.size)} (hD : D ⊆ 𝔖.X) (hyc : ∀ b ∈ bondsIn D, y b.1 b.2 ∈ G.lieC)
    (hyc' : ∀ b ∈ bondsIn D, y' b.1 b.2 ∈ G.lieC) :
    (∀ μ, (μ, x) ∈ innerBondsIn D →
      𝔖.D.spacingAt x ^ 3 * ‖current (S.spacing 0 : ℂ) hG (expMul (S.spacing 0 : ℂ) y W) μ x -
        current (S.spacing 0 : ℂ) hG (expMul (S.spacing 0 : ℂ) y' W) μ x -
        Ds2 (S.spacing 0 : ℂ) (V.extend 1).toConfig (D1 (S.spacing 0 : ℂ) W (y - y')) μ x‖ ≤
      5125 * N * ν) ∧
    𝔖.D.spacingAt x ^ 2 *
      ‖fun i : Fin 4 × Fin 4 ↦ D1 (S.spacing 0 : ℂ) W (y - y') i.1 i.2 x‖ ≤ 6 * ν ∧
    ∀ z, d1 x z ≤ S.L ^ 𝔖.D.toDomSeq.sc x → ∀ γ, IsShortest x z γ →
      𝔖.D.spacingAt x ^ 2 * ‖fun i : Fin 4 × Fin 4 ↦
          Ad ((V.extend 1).toConfig.hol γ) (D1 (S.spacing 0 : ℂ) W (y - y') i.1 i.2 z) -
          D1 (S.spacing 0 : ℂ) W (y - y') i.1 i.2 x‖ ≤
        24 * ((d1 x z : ℝ) / S.L ^ 𝔖.D.toDomSeq.sc x) ^ β * ν := by
  have hN₁ : (1 : ℝ) ≤ Real.sqrt N := by
    rw [Real.one_le_sqrt]; exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne N)
  have hν : 0 ≤ ν := unitHolder_nonneg.trans hh
  have hx₀ : d1 x x ≤ S.L ^ 𝔖.D.toDomSeq.sc x := by simp [d1_self]
  have hτ₀ : 0 ≤ τ₀ := (unitNorm_nonneg (𝔖.D.spacingAt_pos x).le).trans
    (hA x (𝔖.Y_subset_X hx) hx₀)
  have hτ : 32 * (S.L : ℝ) ^ 2 * τ₀ ≤ 1 := by
    refine le_trans ?_ hsmall
    calc 32 * (S.L : ℝ) ^ 2 * τ₀ = 32 * (S.L : ℝ) ^ 2 * 1 * (0 + τ₀ + 0) := by ring
      _ ≤ _ := by gcongr; norm_num
  -- the curl at `W` is that at `e^{ia₀𝐒₀}U`, at the sites near `x`
  have hK {z : Site S.size} (hz : d1 x z ≤ S.L ^ 𝔖.D.toDomSeq.sc x) (i : Fin 4 × Fin 4) :
      D1 (S.spacing 0 : ℂ) W (y - y') i.1 i.2 z =
        D1 (S.spacing 0 : ℂ) (expMul (S.spacing 0 : ℂ) A (V.extend 1).toConfig) (y - y')
          i.1 i.2 z := by
    have hzμ (κ : Fin 4) : z + unit _ κ ∈ 𝔖.X := by
      refine 𝔖.unitCube_subset x hx (DomainSeq.mem_unitCube_of_dinf_le_succ ?_)
      have h₁ := dinf_triangle (z + unit _ κ) z x
      have h₂ := dinf_add_unit z κ
      have h₃ := ((dinf_comm z x).trans_le (dinf_le_d1 x z)).trans hz
      omega
    have hzX := 𝔖.mem_X_of_d1_le hx hz
    simp only [D1, Dfw_congr _ hW _ _ hzX (hzμ _)]
  have h := 𝔖.sq_mul_norm_curl_sub_le (V.extend 1).isGField_toConfig hRM hβ₀ hβ₁ hτ hx hA hy hy'
    hh hh'
  refine ⟨fun μ hb ↦ 𝔖.pow_mul_norm_current_sub_sub_le hGc hRM ht hV hW hAc hβ₀ hsmall hx hA hy hy'
    hh hh' hD hyc hyc' hb, ?_, fun z hz γ hγ ↦ ?_⟩
  · simpa only [hK hx₀] using h.1
  · simpa only [hK hx₀, hK hz] using h.2 z hz γ hγ

end LocalisedSetting

end CoreLean.WilsonLoop
