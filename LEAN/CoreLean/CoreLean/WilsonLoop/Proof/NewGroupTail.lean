module

public import CoreLean.WilsonLoop.Proof.ProductionBound
public import CoreLean.WilsonLoop.Proof.StepGroupCovering

/-!
# The tails of the groups made at a step — [WL] `prop:new-deviation`, `eq:new-tail`

The tail clause `eq:tail-clause` at the step `k + 1` sums, at a traversal `𝔫` of that step, the
weighted coefficients of the groups `𝒢` with `t^{(k+1)}_𝔫(𝒢) ≥ t`, and asks for the tail
`W_t = Σ_{t' ≥ t} w_{t'}` of the tail weights `eq:tail-weights` as the factor.  For the groups made
at the step `k + 1`, the proof of [WL] `prop:new-deviation` ("The tails") obtains it from the
spare exponent `e^{(7/16) ν σ}` of the production bound `cor:production-bound`: a group which
reaches far from `𝔫` has a large domain, so that `e^{-η_w t}` is paid by the spare exponent.

This file proves that comparison for all the groups made at a traversal, before any restriction
to a species, and for every `t`, not only `t ≥ 3`:
`Σ_{𝒢 at 𝔫, t^{(k+1)}_𝔫(𝒢) ≥ t} (weight of 𝒢) ≤ e^ν W_t Σ_{𝒢 at 𝔫} (weight of 𝒢) e^{(7/16) ν σ(𝒢)}`.

## Main statements

* `tailWeight_le_tailSum`, `exp_neg_mul_le_tailWeight`: `e^{-η t} ≤ w_t ≤ W_t`.
* `DressedLoopConstants.tailRate_le`: `η_w ≤ (5/16) ν` for `Λ_* ≥ 1`.
* `InsertionGroup.stepReachIndex_self_le`: at its own step, `t^{(j)}_𝔫(W) ≤ t_𝔫(W) + 1`.
* `InsertionGroup.stepReachIndex_self_le_div_add_two`: for a connected domain,
  `t^{(j)}_𝔫(W) ≤ ⌊#_j(X_W) / C_box⌋ + 2` ([WL] `lem:group-covering`(iv)).
* `tailRate_mul_le_add_mul_size` and `InsertionGroup.mul_le_add_mul_size`:
  `η r ≤ ν + (7/16) ν σ` for `0 ≤ η ≤ (5/16) ν`, first for `σ ≥ 0` and `r ≤ σ + 2`, then
  for the geometric size and `r ≤ #_j(X_W) + 2`.
* `StepGroup.weightedSize_le_ofReal_exp_mul`: moving a part of the size exponent into a factor.
* `StepGroup.tsum_weightedSize_le_mul_tailSum`: **the tail comparison** for the groups made at a
  traversal of the step (`eq:new-tail`, before the coefficient of `eq:new-per-insertion`).
* `StepGroup.tsum_weightedSize_le_tailSum_mul`: with the production bound `eq:size-bound` and the
  rate `η_w` of the constants: the sum is at most `e^ν W_t 6 e^{2ν} R / ν`.

## Implementation notes

* [WL] treats `t ≥ 3` through the reach `t_𝔫(𝒢) ≥ t - 1` and the cases `t = 1, 2` through
  `W_1, W_2 ≥ 1`.  The bound `t^{(k+1)}_𝔫(𝒢) ≤ #_{k+1}(X_𝒢) + 2` covers every `t` at once, with the
  same factor `e^ν` (the sharper `⌊#_{k+1}(X_𝒢) / C_box⌋ + 2` is proved and not needed).
* No condition on `θ`, on `ν_e` or on the factor `S` is needed for the comparison: both sides
  carry the same `θ`, extent and `S`.

## References

* [WL] `eq:tail-weights`, `eq:tail-clause`, `cor:production-bound`, `prop:new-deviation`,
  `eq:new-tail`, `lem:group-covering`(iv), `app:constants`.
-/

@[expose] public section

open Finset
open scoped ENNReal

noncomputable section

namespace CoreLean.WilsonLoop

/-! ### The tail weights -/

/-- **`e^{-η t} ≤ w_t`** ([WL] `eq:tail-weights`, the proof of `prop:new-deviation`). -/
theorem exp_neg_mul_le_tailWeight (η : ℝ) (t : ℕ) : Real.exp (-(η * t)) ≤ tailWeight η t :=
  le_mul_of_one_le_left (Real.exp_pos _).le (one_le_pow₀ (by linarith [t.cast_nonneg (α := ℝ)]))

/-- **`w_t ≤ W_t`** ([WL] `eq:tail-weights`), for a positive rate. -/
theorem tailWeight_le_tailSum {η : ℝ} (hη : 0 < η) (t : ℕ) : tailWeight η t ≤ tailSum η t := by
  rw [tailSum_eq_add_tailSum_succ hη t]
  exact le_add_of_nonneg_right (tailSum_nonneg _ _)

/-- **`η_w ≤ (5/16) ν`** ([WL] `app:constants`, `prop:new-deviation`), for `Λ_* ≥ 1`. -/
theorem DressedLoopConstants.tailRate_le {Λ : ℝ} (c : DressedLoopConstants Λ) (hΛ : 1 ≤ Λ) :
    c.tailRate ≤ 5 / 16 * c.ν := by
  have := c.ν_pos
  rw [tailRate, div_le_iff₀ (by positivity)]
  nlinarith

/-- [WL] `prop:new-deviation`, "The tails". The spare exponent absorbs the tail rate for
any nonnegative real size `σ` with `r ≤ σ + 2`, including an assigned size on a tagged group. -/
theorem tailRate_mul_le_add_mul_size {η ν σ r : ℝ} (hη : 0 ≤ η) (hην : η ≤ 5 / 16 * ν)
    (hσ : 0 ≤ σ) (hr : r ≤ σ + 2) : η * r ≤ ν + 7 / 16 * ν * σ := by
  have hν : 0 ≤ ν := by linarith
  calc
    η * r ≤ η * (σ + 2) := mul_le_mul_of_nonneg_left hr hη
    _ ≤ 5 / 16 * ν * (σ + 2) := mul_le_mul_of_nonneg_right hην (by positivity)
    _ ≤ _ := by linarith [mul_nonneg hν hσ]

/-! ### The reach of a group at its own step -/

namespace InsertionGroup

variable {n : ℕ} [NeZero n] {g : CubeGrid n} {κ : Type*} [DecidableEq κ] {γ : κ → List (Bond n)}
  (W : InsertionGroup g γ)

/-- **The reach at the step of the group** ([WL] `def:dressed-loop`(ii)): at a traversal `𝔫` of
the step of `W` itself, the only traversal of that step which lies in `𝔫` is `𝔫`, and its
comparison region is the ball of radius `R_{t_𝔫(W)+1}`; hence `t^{(j)}_𝔫(W) ≤ t_𝔫(W) + 1`. -/
theorem stepReachIndex_self_le (M R₀ : ℕ) (hs : 0 < g.side / M) (𝔫 : κ × ℕ) :
    W.stepReachIndex M R₀ (g.side / M) 𝔫 ≤ W.reachIndex M R₀ 𝔫 + 1 :=
  Nat.sInf_le ⟨Nat.le_add_left _ _, fun 𝔪 _ h ↦ by
    rw [(TraversalLiesIn.refl hs 𝔪).eq_right h]
    exact subset_rfl⟩

variable {W}

/-- **The reach of a connected group at its own step** ([WL] `lem:group-covering`(iv),
`def:dressed-loop`(ii)): `t^{(j)}_𝔫(W) ≤ ⌊#_j(X_W) / C_box⌋ + 2` at a traversal of an interval,
for a domain connected through touching cubes, on the grid of side `M s`. -/
theorem stepReachIndex_self_le_div_add_two {M s : ℕ} (hg : g.side = M * s)
    (hW : Cubes.IsTouchConn W.domain) {𝔫 : κ × ℕ} (h𝔫 : 𝔫 ∈ W.traversals M) :
    W.stepReachIndex M (boxConstant * M) s 𝔫 ≤ #W.domain / boxConstant + 2 := by
  have hpos : 0 < M * s := hg ▸ g.side_pos
  have hd : g.side / M = s := by
    rw [hg, Nat.mul_div_cancel_left _ (Nat.pos_of_mul_pos_right hpos)]
  have h := W.stepReachIndex_self_le M (boxConstant * M)
    (hd ▸ Nat.pos_of_mul_pos_left hpos) 𝔫
  rw [hd] at h
  have := reachIndex_le_div_add_one hg hW h𝔫
  omega

variable (W)

omit [NeZero n] in
/-- **The tail rate is paid by the spare exponent** ([WL] `prop:new-deviation`, "The tails"):
for `r ≤ #_j(X_W) + 2` and `0 ≤ η ≤ (5/16) ν`, `η r ≤ ν + (7/16) ν σ(W)`. -/
theorem mul_le_add_mul_size (M : ℕ) {η ν : ℝ} (hη : 0 ≤ η) (hην : η ≤ 5 / 16 * ν) {r : ℝ}
    (hr : r ≤ #W.domain + 2) : η * r ≤ ν + 7 / 16 * ν * W.size M :=
  tailRate_mul_le_add_mul_size hη hην (zero_le_one.trans (W.one_le_size M))
    (hr.trans (add_le_add_left (W.card_domain_le_size M) 2))

end InsertionGroup

/-! ### The groups made at a traversal -/

namespace StepGroup

variable {C : CubeSystem} {κ : Type*} [DecidableEq κ] {γ : κ → List (Bond C.size)}
  {k : ℕ} {hk : k + 1 ≤ C.k} {N : ℕ} {G : GaugeGroup N} {t : CoreTerm C G k} {d : κ → ℕ}
  {F : DressedLoopForm t γ (d := d)} {P : Finset (Finset (C.pi (k + 1) hk).Idx)}
  (A : StepGroup hk F P)

section Weight

variable [Finite κ]

/-- **Moving part of the size exponent into a factor** ([WL] `prop:new-deviation`, "The tails"):
if `b σ ≤ x + b' σ`, the weight with the rate `b` is at most `e^x` times the weight with the rate
`b'`, with the same `θ`, extent and factor `S`. -/
theorem weightedSize_le_ofReal_exp_mul {θ b b' νe x : ℝ} (S : ℝ≥0∞)
    (h : b * A.toInsertionGroup.size C.M ≤ x + b' * A.toInsertionGroup.size C.M) :
    A.weightedSize θ b νe S ≤ ENNReal.ofReal (Real.exp x) * A.weightedSize θ b' νe S := by
  unfold weightedSize
  rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← mul_assoc, ← Real.exp_add]
  gcongr ENNReal.ofReal (Real.exp ?_ * _) * _
  linarith

end Weight

variable [Fintype κ] {Λ : ℝ} {π : ∀ c, UnitaryRep G (d c)} {c : DressedLoopConstants Λ}
  {b : DressedLoopBounds} {a : ℂ} {hG : G.LieInput} {m : ℕ} [NeZero m]
  {hm : C.L ^ (k + 1) * m = C.size} {ℓ : κ → Loop m} {q : ℕ}

/-- **The reach of a group made at a traversal** ([WL] `prop:new-deviation`, `lem:group-covering`
(iv)): `t^{(k+1)}_𝔫(𝒢) ≤ ⌊#_{k+1}(X_𝒢) / C_box⌋ + 2` for a group made at the traversal `𝔫` of the
step `k + 1`. -/
theorem stepReachIndex_le_of_isMadeAt (hF : F.IsDressed π c b a hG)
    (hP : ∀ Z ∈ P, Cubes.IsConn Z) (hγ : IsStepLoops γ (C.L ^ (k + 1)) m hm ℓ Λ q)
    {𝔫 : κ × ℕ} (h𝔫 : A.IsMadeAt (.inl 𝔫)) :
    A.toInsertionGroup.stepReachIndex C.M (boxConstant * C.M) (C.L ^ (k + 1)) 𝔫 ≤
      #A.toInsertionGroup.domain / boxConstant + 2 := by
  refine InsertionGroup.stepReachIndex_self_le_div_add_two (C.pi_side hk)
    (A.isTouchConn_domain hF hP hγ) ?_
  rw [InsertionGroup.traversals_eq_traversalsAt, C.pi_side, CubeSystem.M,
    Nat.mul_div_cancel_left _ (pow_pos C.L_pos _)]
  exact h𝔫.2

/-- **The tails of the groups made at a traversal** ([WL] `prop:new-deviation`, `eq:new-tail`,
before the coefficient of `eq:new-per-insertion`; [WL] `eq:tail-clause` at the step `k + 1`).
For a rate `0 < η ≤ (5/16) ν`, the weighted sum over the groups made at the traversal `𝔫` of the
step `k + 1` which reach as far as `r` (`t^{(k+1)}_𝔫(𝒢) ≥ r`) is at most `e^ν W_r` times the
sum over all the groups made at `𝔫` with the further factor `e^{(7/16) ν σ(𝒢)}` of
`cor:production-bound`.  The weights `θ`, the extent rate `ν_e` and the factors `S` are
arbitrary. -/
theorem tsum_weightedSize_le_mul_tailSum (hF : F.IsDressed π c b a hG)
    (hP : ∀ Z ∈ P, Cubes.IsConn Z) (hγ : IsStepLoops γ (C.L ^ (k + 1)) m hm ℓ Λ q)
    (θ : StepGroup hk F P → ℝ) (S : StepGroup hk F P → ℝ≥0∞) (𝔫 : κ × ℕ) (r : ℕ)
    {η ν : ℝ} (νe : ℝ) (hη : 0 < η) (hην : η ≤ 5 / 16 * ν) :
    ∑' A : StepGroup hk F P, {A | A.IsMadeAt (.inl 𝔫) ∧
        r ≤ A.toInsertionGroup.stepReachIndex C.M (boxConstant * C.M) (C.L ^ (k + 1)) 𝔫}.indicator
      (fun A ↦ A.weightedSize (θ A) ν νe (S A)) A ≤
    ENNReal.ofReal (Real.exp ν * tailSum η r) *
      ∑' A : StepGroup hk F P, {A | A.IsMadeAt (.inl 𝔫)}.indicator
        (fun A ↦ A.weightedSize (θ A) ((1 + 7 / 16) * ν) νe (S A)) A := by
  rw [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun A ↦ ?_
  by_cases hA : A ∈ {A : StepGroup hk F P | A.IsMadeAt (.inl 𝔫) ∧
      r ≤ A.toInsertionGroup.stepReachIndex C.M (boxConstant * C.M) (C.L ^ (k + 1)) 𝔫}
  · rw [Set.indicator_of_mem hA, Set.indicator_of_mem
      (show A ∈ {A : StepGroup hk F P | A.IsMadeAt (.inl 𝔫)} from hA.1)]
    have hr : (r : ℝ) ≤ #A.toInsertionGroup.domain + 2 := by
      have := hA.2.trans (A.stepReachIndex_le_of_isMadeAt hF hP hγ hA.1)
      have := Nat.div_le_self (#A.toInsertionGroup.domain) boxConstant
      exact_mod_cast (by omega : r ≤ #A.toInsertionGroup.domain + 2)
    have hexp := A.toInsertionGroup.mul_le_add_mul_size C.M hη.le hην hr
    refine (A.weightedSize_le_ofReal_exp_mul (b' := (1 + 7 / 16) * ν) (x := ν - η * r) (S A)
      (by linarith)).trans ?_
    gcongr
    rw [sub_eq_add_neg, Real.exp_add]
    gcongr
    exact (exp_neg_mul_le_tailWeight η r).trans (tailWeight_le_tailSum hη r)
  · rw [Set.indicator_of_notMem hA]
    exact zero_le

/-- **The tails of the groups made at a traversal, with the production bound** ([WL]
`prop:new-deviation`, `eq:new-tail`, with `cor:production-bound` and `eq:size-bound`): with the
rate `η_w` of the constants, `Λ_* ≥ 1`, the cube estimate `SizeBound` of `thm:size-bound` and
the hypotheses of `cor:production-bound` on `θ` and `S`, the weighted sum over the groups made at
`𝔫` with `t^{(k+1)}_𝔫(𝒢) ≥ r` is at most `e^ν W_r · 6 e^{2ν} R / ν`.  The factor
`C_g / (c_an ᾱ_{k+1})` and `L^{2(k+1)}` of `eq:new-tail` come with the coefficient
`b_𝒢` of `eq:new-per-insertion`. -/
theorem tsum_weightedSize_le_tailSum_mul (hF : F.IsDressed π c b a hG)
    (hP : ∀ Z ∈ P, Cubes.IsConn Z) (hγ : IsStepLoops γ (C.L ^ (k + 1)) m hm ℓ Λ q)
    (hΛ : 1 ≤ Λ) {νe R : ℝ} {B θ : StepGroup hk F P → ℝ} {S : StepGroup hk F P → ℝ≥0∞}
    (hB : SizeBound c.ν νe R B) (𝔫 : κ × ℕ)
    (hθ : ∀ A, A.IsMadeAt (.inl 𝔫) → θ A ≤ c.ν * A.toInsertionGroup.size C.M / 16)
    (hS : ∀ A, A.IsMadeAt (.inl 𝔫) →
      S A ≤ ENNReal.ofReal (3 * Real.exp (c.ν * A.toInsertionGroup.size C.M) * B A))
    (r : ℕ) :
    ∑' A : StepGroup hk F P, {A | A.IsMadeAt (.inl 𝔫) ∧
        r ≤ A.toInsertionGroup.stepReachIndex C.M (boxConstant * C.M) (C.L ^ (k + 1)) 𝔫}.indicator
      (fun A ↦ A.weightedSize (θ A) c.ν νe (S A)) A ≤
    ENNReal.ofReal (Real.exp c.ν * tailSum c.tailRate r *
      (6 * Real.exp (2 * c.ν) / c.ν * R)) := by
  have hν := c.ν_pos
  refine (tsum_weightedSize_le_mul_tailSum hF hP hγ θ S 𝔫 r νe
    (c.tailRate_pos (by linarith)) (c.tailRate_le hΛ)).trans ?_
  rw [ENNReal.ofReal_mul (p := Real.exp c.ν * tailSum c.tailRate r)
    (by have := tailSum_nonneg c.tailRate r; positivity)]
  gcongr
  exact tsum_production_le hγ hB hν.le (by norm_num) (.inl 𝔫) hθ hS

end StepGroup

end CoreLean.WilsonLoop
