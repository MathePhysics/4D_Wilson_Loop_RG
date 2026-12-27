module

public import CoreLean.WilsonLoop.Core.ActionFluctuationField
public import CoreLean.WilsonLoop.Core.Minimiser

/-!
# `thm:minimiser` with a smaller number `a^v_0`

The conclusion of `thm:minimiser` (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`) at numbers
`a^v_0`, `a^v_1`, `B₃` holds at every smaller `a^v_0` which is still at least `B₃ a^v_1` for the new
`a^v_1`.  So a result which needs `a^v_0` small is no restriction: the numbers of the theorem can be
replaced by numbers with the same `M₁`, `R₂`, `B₃` and with `a^v_0`, `a^v_1` as small as it needs.

## Main statements

* `MinimalOrbit.mono_a₀v`: the minimal orbit on a support at a smaller `a^v_0`.
* `MinimiserConstants.IsMinimalOrbit.mono_a₀v`: the same for the theorem, with a larger `M₁`, `R₂`,
  `B₃` and a smaller `a^v_1`.
* `MinimiserConstants.IsMinimalOrbit.exists_a₀v_le`: numbers with `a^v_0` below a given bound.

## References

* Core, `thm:minimiser`, `thm:support`, `def:minimal`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r}
  {hG : G.LieInput}

section Support

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R}
  {W : Finset (Site S.size)} {a₀v a₀v' a₁v a₁v' B₃ B₃' : ℝ}

/-- **The critical orbit at a smaller `a^v_0`** (Core, `thm:minimiser`(i), (ii)): for
`B₃ a^v_1' ≤ a^v_0' ≤ a^v_0` and `a^v_1' ≤ a^v_1` the minimiser, which is in `𝔘_W(B₃ε₁)`, and its
orbit lie in the smaller set `𝔘_W(a^v_0')`. -/
theorem CriticalOrbit.mono_a₀v (H : CriticalOrbit hr D W hG a₀v a₁v B₃) (h₀ : a₀v' ≤ a₀v)
    (h₁ : a₁v' ≤ a₁v) (hB₃ : 0 ≤ B₃) (hB : B₃ ≤ B₃') (h : B₃ * a₁v' ≤ a₀v') :
    CriticalOrbit hr D W hG a₀v' a₁v' B₃' := by
  intro V ε₁ hε₀ hε₁ hV
  obtain ⟨U, hU, hmin, horb⟩ := H V ε₁ hε₀ (hε₁.trans h₁) hV
  have hle : B₃ * ε₁ ≤ a₀v' := (mul_le_mul_of_nonneg_left hε₁ hB₃).trans h
  refine ⟨U, regularFields_mono (mul_le_mul_of_nonneg_right hB hε₀) hU,
    hmin.of_mem_regularFields h₀ (regularFields_mono hle hU), Set.Subset.antisymm
      (fun _ hU' ↦ horb.le (IsCritical.mono hU' h₀)) fun U' hU' ↦ ?_⟩
  have hc : IsCritical hr D W hG a₀v V U' := horb.ge hU'
  obtain ⟨g, rfl⟩ := hU'
  exact hc.of_mem_regularFields (regularFields_mono hle (gauge_mem_regularFields hU _))

/-- **The minimal orbit at a smaller `a^v_0`** (Core, `thm:minimiser`(i), (i′), (ii)): the minimiser
of the larger set lies in the smaller one, so a field minimal in the smaller set has its action. -/
theorem MinimalOrbit.mono_a₀v (H : MinimalOrbit hr D W hG a₀v a₁v B₃) (h₀ : a₀v' ≤ a₀v)
    (h₁ : a₁v' ≤ a₁v) (hB₃ : 0 ≤ B₃) (hB : B₃ ≤ B₃') (h : B₃ * a₁v' ≤ a₀v') :
    MinimalOrbit hr D W hG a₀v' a₁v' B₃' := by
  refine ⟨H.criticalOrbit.mono_a₀v h₀ h₁ hB₃ hB h, fun V ε₁ hε₀ hε₁ hV U U' hU hU' ↦ ?_⟩
  obtain ⟨U₀, hU₀, hmin, -⟩ := H.criticalOrbit V ε₁ hε₀ (hε₁.trans h₁) hV
  have hU₀' : U₀ ∈ constraintSet hr D W hG a₀v' V :=
    ⟨regularFields_mono ((mul_le_mul_of_nonneg_left hε₁ hB₃).trans h) hU₀, hmin.1.2⟩
  have key {F : SupportField G W} (hF : IsMinimal hr D W hG a₀v' V F) :
      IsMinimal hr D W hG a₀v V F :=
    ⟨⟨regularFields_mono h₀ hF.1.1, hF.1.2⟩, fun _ hF' ↦ (hF.2 hU₀').trans (hmin.2 hF')⟩
  exact H.isMinimal_orbit V ε₁ hε₀ (hε₁.trans h₁) hV U U' (key hU) (key hU')

end Support

namespace MinimiserConstants

variable [NeZero N] {L : ℕ} {K K' : MinimiserConstants G r L}

/-- **`thm:minimiser` at a smaller `a^v_0`** (Core): the theorem at the numbers `K` holds at numbers
`K'` with a larger `M₁`, `R₂` and `B₃` and with a smaller `a^v_0` and `a^v_1`.  The condition which
the argument needs, `B₃ a^v_1 ≤ a^v_0`, is a field of the numbers `K'`.  `IsMinimalOrbit.mono` is
the case of the same `a^v_0`. -/
theorem IsMinimalOrbit.mono_a₀v (h : K.IsMinimalOrbit hr hG) (he : K.eM₁ ≤ K'.eM₁)
    (hR : K.R₂ ≤ K'.R₂) (ha₀ : K'.a₀v ≤ K.a₀v) (ha₁ : K'.a₁v ≤ K.a₁v) (hB : K.B₃ ≤ K'.B₃) :
    K'.IsMinimalOrbit hr hG := by
  have hle : K.B₃ * K'.a₁v ≤ K'.a₀v := by
    have h₁ := mul_le_mul_of_nonneg_right hB K'.a₁v_pos.le
    have h₂ := K'.two_mul_B₃_mul_a₁v_le
    have h₃ := mul_nonneg K'.B₃_nonneg K'.a₁v_pos.le
    linarith
  rw [IsMinimalOrbit, HoldsOnSupports] at h ⊢
  exact h.mono (fun _ _ H ↦ MinimalOrbit.mono_a₀v H ha₀ ha₁ K.B₃_nonneg hB hle) he hR

/-- **The number `a^v_0` of `thm:minimiser` can be taken small** (Core): for every `a > 0` the
theorem at the numbers `K` holds at numbers with the same `M₁`, `R₂` and `B₃` and with
`a^v_0 ≤ a`. -/
theorem IsMinimalOrbit.exists_a₀v_le (h : K.IsMinimalOrbit hr hG) {a : ℝ} (ha : 0 < a) :
    ∃ K' : MinimiserConstants G r L, K'.IsMinimalOrbit hr hG ∧ K'.eM₁ = K.eM₁ ∧ K'.R₂ = K.R₂ ∧
      K'.B₃ = K.B₃ ∧ K'.a₀v = min K.a₀v a ∧ K'.a₁v ≤ K.a₁v := by
  have hB := K.B₃_pos
  have hmin : 0 < min K.a₀v a := lt_min K.a₀v_pos ha
  let K' : MinimiserConstants G r L :=
    { K with
      a₀v := min K.a₀v a
      a₁v := min K.a₁v (min K.a₀v a / (2 * K.B₃))
      a₀v_pos := hmin
      a₁v_pos := lt_min K.a₁v_pos (by positivity)
      two_mul_B₃_mul_a₁v_le := by
        rw [mul_comm]
        exact (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
      a₀v_le_regAvgSmallConst := (min_le_left _ _).trans K.a₀v_le_regAvgSmallConst
      B₃_mul_a₁v_le_criticalMarginConst :=
        (mul_le_mul_of_nonneg_left (min_le_left _ _) hB.le).trans
          K.B₃_mul_a₁v_le_criticalMarginConst }
  exact ⟨K', h.mono_a₀v le_rfl le_rfl (min_le_left _ _) (min_le_left _ _) le_rfl, rfl, rfl, rfl,
    rfl, min_le_left _ _⟩

end MinimiserConstants

end CoreLean.WilsonLoop
