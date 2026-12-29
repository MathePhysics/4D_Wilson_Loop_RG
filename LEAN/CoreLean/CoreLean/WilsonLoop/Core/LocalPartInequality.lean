module

public import CoreLean.WilsonLoop.Core.BoxOldAction
public import CoreLean.WilsonLoop.Core.PlaquetteActionOnWeight
public import CoreLean.WilsonLoop.Core.WilsonTail

/-!
# The inequality of the local part — `prop:lumped-real`

The local part `W^loc_X` of the Wilson part of a small and old component `X` is minus the action of
`c^{(0)}_X`, with the coupling function `g''(·)⁻²` near the old region `W_h`, plus `g_n⁻²` times the
action of the configuration `U^r_0` of the box.  In the proof of `prop:lumped-real` it is bounded
above by minus the action `A(g''(·)⁻²χ_{W_h}, U_{h,1/2}(F))` of the old region, up to small numbers.
This file has the part of that proof which is about weights only: the split of `X` into `W_h` and
the rest, step (3), and the arithmetic.  The steps (1), (2), (4), (5), (6) are hypotheses here.
At a real pair, step (1) is `HasSupportMovedMinimiser.exists_action_realLabelConfig_le`
(`Core/LabelConfigAction.lean`), steps (2) and (6) are
`HasSupportMovedMinimiser.exists_norm_oldRegionAction_sub_le` (`Core/OldRegionActionBound.lean`)
and step (5) is `HasSupportMovedMinimiser.exists_norm_outerAction_sub_le`
(`Core/OuterActionComparison.lean`); their assembly into the hypotheses here is still open.

## Main statements

* `CoreLean.WilsonLoop.re_plaquetteActionOn_mono`: the action increases with the weight.
* `CoreLean.WilsonLoop.plaquetteActionOn_eq_plaquetteAction_of_forall`: for a weight which vanishes
  off a support, the action on the support is that of the whole lattice.
* `CoreLean.WilsonLoop.Label.IsSmallOld.re_localWilsonPartInner_le`: the inequality.

## References

* Core, `prop:lumped-real` (the proof, "The local part"), `lem:treated-coupling`(iii),
  `prop:wilson-terms`, `lem:old-region-configuration`, `lem:stage-action`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} {G : GaugeGroup N}

/-- **The real part of the action of a gauge field increases with the weight** (Core,
`def:support`(iii)): a plaquette contributes `|U(∂p) - 1|²/2 ≥ 0`. -/
theorem re_plaquetteActionOn_mono [NeZero N] {m : ℕ} [NeZero m] {W : Finset (Site m)}
    {ζ ζ' : Site m × Fin 4 × Fin 4 → ℝ} (h : ∀ p ∈ plaquettesIn W, ζ p ≤ ζ' p) (U : GField G m) :
    (plaquetteActionOn W ζ U.toConfig).re ≤ (plaquetteActionOn W ζ' U.toConfig).re := by
  rw [re_plaquetteActionOn_eq_sum, re_plaquetteActionOn_eq_sum]
  exact sum_le_sum fun p hp ↦ mul_le_mul_of_nonneg_right (h p hp) (by positivity)

/-- The action on the support `W` is that of the whole lattice, for a weight which vanishes unless
the corners of the plaquette are in `W`.  Beyond `plaquetteActionOn_eq_plaquetteAction` the weight
may be anything at the triples `(x, μ, ν)` with `μ ≥ ν`, which the action does not read. -/
theorem plaquetteActionOn_eq_plaquetteAction_of_forall {m : ℕ} [NeZero m]
    {ζ : Site m × Fin 4 × Fin 4 → ℝ} {W : Finset (Site m)}
    (h : ∀ p, p.2.1 < p.2.2 → ζ p ≠ 0 → plaqCorners p.1 p.2.1 p.2.2 ⊆ W) (U : Config N m) :
    plaquetteActionOn W ζ U = plaquetteAction ζ U := by
  rw [plaquetteActionOn_eq_plaquetteAction_ite]
  refine sum_congr rfl fun x _ ↦ sum_congr rfl fun μ _ ↦ sum_congr rfl fun ν _ ↦ ?_
  split_ifs with hμν
  · by_cases h0 : ζ (x, μ, ν) = 0
    · simp [h0]
    · simp [h _ hμν h0]
  · rfl

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
  {X : Finset (C.pi n ℓ.ord_le).Idx}

/-- **The action with a weight on `W_h` is an action on the support `X`** (Core, `prop:lumped-real`,
"The local part"): the plaquettes based in `W_h` lie in `X`. -/
theorem IsSmallOld.weightedAction_oldNbhd_eq (hX : ℓ.IsSmallOld P X) (w : Site C.size → ℝ)
    (U : Config N C.size) :
    weightedAction ((ℓ.oldNbhd X (P.oldOrder n) 0 : Set (Site C.size)).indicator w) U =
      plaquetteActionOn ((C.pi n ℓ.ord_le).unionSites X)
        (fun p ↦ (ℓ.oldNbhd X (P.oldOrder n) 0 : Set (Site C.size)).indicator w p.1) U := by
  refine (plaquetteActionOn_eq_plaquetteAction_of_forall (fun p hp h z hz ↦ ?_) U).symm
  have h₁ := hX.wilsonInnerWeight_eq_one_of_mem_oldNbhd hp
    (by exact_mod_cast Set.mem_of_indicator_ne_zero h)
  by_contra hzX
  exact one_ne_zero (h₁.symm.trans (wilsonInnerWeight_eq_zero_of_notMem hz hzX))

/-- **The local part of the Wilson part from the steps (1) to (6)** (Core, `prop:lumped-real`, the
proof, "The local part"): the weights and the arithmetic, for any gauge fields `c₀`, `cN`, `U₀`, `V`
in the places of `c^{(0)}_X`, `c^{(N)}_X`, `U^r_0`, `U_{h,1/2}(F)`.  Let

* `|g_{i-1}⁻² - g_i⁻²| ≤ β` for `h ≤ i ≤ n`, and let the plaquettes of `c₀` where `χ_in ≠ 0`, off
  `W_h`, be at most `t (a₀/a_{j(x)})²`, for any function `j` of the sites (`hdev`);
* `A_X(cN) ≤ A_X(c₀)` (`h₁`), and let the actions with the weight `χ_{W_h}` of `c₀` and of `cN`
  differ from that of `V` by at most `ω₁` (`h₂`, `h₂'`);
* `g_n⁻²A(ζ_X, U₀) - g_n⁻²A(ζ, cN) ≤ η`, `ζ = ζ_X(1 - ζ₁)` (`h₄`), and let the actions with the
  weight `1 - ζ_X` of `cN` and `U₀` differ by at most `g_n²ω₅` (`h₅`);
* the actions with the weight `g''(·)⁻²χ_{W_h}` of `c₀` and `V` differ by at most `ω'` (`h₆`).

Then `W^loc_X ≤ -A(g''(·)⁻²χ_{W_h}, V) + η + ω' + 2g_n⁻²ω₁ + ω₅ + 3(N + 1)β 𝒩_𝖻 t²`.  Step (3),
`ζ + (1 - ζ_X) ≤ 1 - χ_{W_h}` on the plaquettes of `X`, is in the proof.  The Core has `6` for
`3`. -/
theorem IsSmallOld.re_localWilsonPartInner_le [NeZero N] (hX : ℓ.IsSmallOld P X)
    (hℓ : ℓ.Separated) {g : ℕ → ℝ} {φ : ℕ → Site C.size → ℝ} (hφ : ℓ.AreCutoffs φ) {β t : ℝ}
    (hβ : ∀ i, P.oldOrder n ≤ i → i ≤ n → |(g (i - 1) ^ 2)⁻¹ - (g i ^ 2)⁻¹| ≤ β)
    (j : Site C.size → ℕ) {c₀ cN U₀ V : GField G C.size} {ω₁ ω' η ω₅ : ℝ}
    (hdev : ∀ p, p.2.1 < p.2.2 → p.1 ∉ ℓ.oldNbhd X (P.oldOrder n) 0 → ℓ.wilsonInnerWeight X p ≠ 0 →
      (plaqDev c₀ p : ℝ) ≤ t * (C.spacing 0 / C.spacing (j p.1)) ^ 2)
    (h₁ : (plaquetteActionOn ((C.pi n ℓ.ord_le).unionSites X) 1 cN.toConfig).re ≤
      (plaquetteActionOn ((C.pi n ℓ.ord_le).unionSites X) 1 c₀.toConfig).re)
    (h₂ : ‖weightedAction ((ℓ.oldNbhd X (P.oldOrder n) 0 : Set (Site C.size)).indicator 1)
        c₀.toConfig - weightedAction ((ℓ.oldNbhd X (P.oldOrder n) 0 : Set (Site C.size)).indicator
          1) V.toConfig‖ ≤ ω₁)
    (h₂' : ‖weightedAction ((ℓ.oldNbhd X (P.oldOrder n) 0 : Set (Site C.size)).indicator 1)
        cN.toConfig - weightedAction ((ℓ.oldNbhd X (P.oldOrder n) 0 : Set (Site C.size)).indicator
          1) V.toConfig‖ ≤ ω₁)
    (h₄ : (g n ^ 2)⁻¹ * (plaquetteActionOn ((C.pi n ℓ.ord_le).unionSites X)
          (ℓ.boxActionWeight X) U₀.toConfig).re -
        (g n ^ 2)⁻¹ * (plaquetteActionOn ((C.pi n ℓ.ord_le).unionSites X)
          (ℓ.boxShellActionWeight P X) cN.toConfig).re ≤ η)
    (h₅ : ‖((g n ^ 2)⁻¹ : ℝ) * (plaquetteActionOn ((C.pi n ℓ.ord_le).unionSites X)
          (1 - ℓ.boxActionWeight X) cN.toConfig -
        plaquetteActionOn ((C.pi n ℓ.ord_le).unionSites X) (1 - ℓ.boxActionWeight X)
          U₀.toConfig)‖ ≤ ω₅)
    (h₆ : ‖weightedAction ((ℓ.oldNbhd X (P.oldOrder n) 0 : Set (Site C.size)).indicator
          (invCouplingSq g φ n)) c₀.toConfig -
        weightedAction ((ℓ.oldNbhd X (P.oldOrder n) 0 : Set (Site C.size)).indicator
          (invCouplingSq g φ n)) V.toConfig‖ ≤ ω') :
    (ℓ.localWilsonPartInner X g φ c₀.toConfig U₀.toConfig).re ≤
      -(weightedAction ((ℓ.oldNbhd X (P.oldOrder n) 0 : Set (Site C.size)).indicator
          (invCouplingSq g φ n)) V.toConfig).re +
        η + ω' + 2 * ((g n ^ 2)⁻¹ * ω₁) + ω₅ +
        3 * (P.depth + 1) * β * ℓ.wilsonCount P X j * t ^ 2 := by
  classical
  set W := (C.pi n ℓ.ord_le).unionSites X
  set γ := (g n ^ 2)⁻¹ with hγ
  have hγ₀ : 0 ≤ γ := by positivity
  let χ : Site C.size × Fin 4 × Fin 4 → ℝ :=
    fun p ↦ (ℓ.oldNbhd X (P.oldOrder n) 0 : Set (Site C.size)).indicator 1 p.1
  let A (w : Site C.size × Fin 4 × Fin 4 → ℝ) (U : GField G C.size) : ℝ :=
    (plaquetteActionOn W w U.toConfig).re
  have hsub (w w' U) : A (w - w') U = A w U - A w' U := by
    simp only [A, plaquetteActionOn_sub_weight, Complex.sub_re]
  have hadd (w w' U) : A (w + w') U = A w U + A w' U := by
    simp only [A, plaquetteActionOn_add_weight, Complex.add_re]
  have hsmul (a : ℝ) (w U) : A (a • w) U = a * A w U := by
    simp only [A, plaquetteActionOn_smul_weight, Complex.re_ofReal_mul]
  rw [hX.weightedAction_oldNbhd_eq, hX.weightedAction_oldNbhd_eq] at h₂ h₂' h₆
  rw [hX.weightedAction_oldNbhd_eq]
  -- the coupling term
  let ψ : Site C.size × Fin 4 × Fin 4 → ℝ :=
    fun p ↦ if p.1 ∉ ℓ.oldNbhd X (P.oldOrder n) 0 then ℓ.wilsonInnerWeight X p else 0
  have hψ (p) (h : ψ p ≠ 0) : p.1 ∉ ℓ.oldNbhd X (P.oldOrder n) 0 ∧ ℓ.wilsonInnerWeight X p ≠ 0 ∧
      plaqCorners p.1 p.2.1 p.2.2 ⊆ W := by
    have hpW : p.1 ∉ ℓ.oldNbhd X (P.oldOrder n) 0 := by_contra fun hn ↦ h (ite_eq_right hn)
    have hi : ℓ.wilsonInnerWeight X p ≠ 0 := fun h' ↦ h ((ite_eq_left hpW).trans h')
    exact ⟨hpW, hi, fun z hz ↦ by_contra fun hzX ↦ hi (wilsonInnerWeight_eq_zero_of_notMem hz hzX)⟩
  have hcoup : ‖plaquetteAction ((fun p ↦ invCouplingSq g φ n p.1 - γ) * ψ) c₀.toConfig‖ ≤
      3 * (P.depth + 1) * β * ℓ.wilsonCount P X j * t ^ 2 := by
    refine hX.norm_plaquetteAction_coupling_le hℓ hφ hβ j ψ c₀ fun p hp hn ↦ ?_
    obtain ⟨hpW, hi, hpX⟩ := hψ p hn
    exact ⟨mem_sdiff.2 ⟨ℓ.unionSites_subset_componentNbhd X (hpX (mem_plaqCorners_self ..)), hpW⟩,
      (ite_eq_left hpW).trans ((ℓ.wilsonInnerWeight_eq_zero_or_one p).resolve_left hi),
      hdev p hp hpW hi⟩
  rw [← plaquetteActionOn_eq_plaquetteAction_of_forall (W := W)
    (ζ := (fun p : Site C.size × Fin 4 × Fin 4 ↦ invCouplingSq g φ n p.1 - γ) * ψ)
    (fun p _ h ↦ (hψ p (right_ne_zero_of_mul h)).2.2) c₀.toConfig] at hcoup
  have e₀ : (ℓ.localWilsonPartInner X g φ c₀.toConfig U₀.toConfig).re =
      -A (fun p ↦ γ + (invCouplingSq g φ n p.1 - γ) * ℓ.wilsonInnerWeight X p) c₀ +
        γ * A 1 U₀ := by
    simp only [localWilsonPartInner, Complex.add_re, Complex.neg_re, Complex.re_ofReal_mul, A, W, γ]
  have e₁ : A (fun p ↦ γ + (invCouplingSq g φ n p.1 - γ) * ℓ.wilsonInnerWeight X p) c₀ =
      A (fun p ↦ (ℓ.oldNbhd X (P.oldOrder n) 0 : Set (Site C.size)).indicator
        (invCouplingSq g φ n) p.1) c₀ + γ * A (1 - χ) c₀ +
        A ((fun p ↦ invCouplingSq g φ n p.1 - γ) * ψ) c₀ := by
    rw [← hsmul, ← hadd, ← hadd]
    refine congrArg Complex.re (sum_congr rfl fun p hp ↦ ?_)
    congr 2
    by_cases hpW : p.1 ∈ ℓ.oldNbhd X (P.oldOrder n) 0
    · have := hX.wilsonInnerWeight_eq_one_of_mem_oldNbhd (mem_plaquettesIn.1 hp).1 hpW
      simp [χ, ψ, hpW, this]
    · simp [χ, ψ, hpW]
  -- step (3)
  have e₃ : A (ℓ.boxShellActionWeight P X) cN + A (1 - ℓ.boxActionWeight X) cN ≤ A (1 - χ) cN := by
    rw [← hadd]
    refine re_plaquetteActionOn_mono (fun p hp ↦ ?_) cN
    have hζ := ℓ.boxShellActionWeight_mem_Icc (P := P) (X := X) (p := p)
    have hadd := hX.boxActionWeight_eq_add (p := p)
    have hOld := ℓ.boxOldActionWeight_mem_Icc (P := P) (X := X) (p := p)
    by_cases hpW : p.1 ∈ ℓ.oldNbhd X (P.oldOrder n) 0
    · have := hX.boxOldActionWeight_eq_one (mem_plaquettesIn.1 hp).1.ne
        (mem_plaqCorners_self ..) (oldNbhd_mono (Nat.zero_le 2) hpW)
      simp [χ, hpW, hadd, this]
    · simp only [Pi.add_apply, Pi.sub_apply, Pi.one_apply, χ, hadd]
      rw [Set.indicator_of_notMem (by exact_mod_cast hpW)]
      linarith [hOld.1]
  have r₂ := (abs_le.1 ((Complex.abs_re_le_norm _).trans h₂)).2
  have r₂' := (abs_le.1 ((Complex.abs_re_le_norm _).trans h₂')).1
  have r₅ := (abs_le.1 ((Complex.abs_re_le_norm _).trans h₅)).1
  have r₆ := (abs_le.1 ((Complex.abs_re_le_norm _).trans h₆)).1
  have rc := (abs_le.1 ((Complex.abs_re_le_norm _).trans hcoup)).1
  simp only [Complex.sub_re, Complex.re_ofReal_mul] at r₂ r₂' r₅ r₆
  change A χ c₀ - A χ V ≤ ω₁ at r₂
  change -ω₁ ≤ A χ cN - A χ V at r₂'
  change A 1 cN ≤ A 1 c₀ at h₁
  change γ * A _ U₀ - γ * A _ cN ≤ η at h₄
  change -ω₅ ≤ γ * (A (1 - _) cN - A (1 - _) U₀) at r₅
  change -ω' ≤ A _ c₀ - A _ V at r₆
  change _ ≤ A _ c₀ at rc
  change _ ≤ -A _ V + η + ω' + _ + ω₅ + _
  rw [e₀, e₁]
  simp only [hsub] at e₃ r₅ ⊢
  have key : A 1 cN - A χ cN - 2 * ω₁ ≤ A 1 c₀ - A χ c₀ := by linarith
  have k₁ := mul_le_mul_of_nonneg_left key hγ₀
  have k₂ := mul_le_mul_of_nonneg_left e₃ hγ₀
  nlinarith

end Label

end CoreLean.WilsonLoop
