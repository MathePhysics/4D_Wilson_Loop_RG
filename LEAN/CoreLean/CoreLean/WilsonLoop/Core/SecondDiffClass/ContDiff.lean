module

public import CoreLean.WilsonLoop.Core.SecondDiffClass
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.ContDiff.VanishingOrder
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.FDeriv.Prod
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.MeanValue

/-!
# The classes `DC(m)` from bounds on derivatives

The bounds of the class `DC(m)` (`SecondDiffClassWith`) on a function `F(ℓ, ξ)` follow from
bounds on its first two derivatives, by the mean value theorem (Balaban supplement, proof of
`lem:infrared`, "Bounds on N").  This gives the members of the classes used in the proof of the
infrared lemma: the functions of class `C²` on compact regions away from `ℓ = 0` (the outer
region), and the functions vanishing to order `n` at `0` (the numerators `N ∈ DC(2)` and
`N_r ∈ DC(3)`).

## Main statements

* `SecondDiffClassWith.of_fderiv`, `SecondDiffClassWith.of_contDiffAt`,
  `SecondDiffClassWith.of_contDiff`: the bounds on the differences from bounds on the first two
  derivatives in the step, on the balls `|v| ≤ |ξ|`.
* `SecondDiffClassWith.of_contDiffAt_uncurry`, `SecondDiffClassWith.of_contDiff_uncurry`: from
  bounds on the first two derivatives in `(ℓ, ξ)`.
* `SecondDiffClass.of_isCompact`: a function of class `C²` is in every `DC(m)` on a compact region
  away from `ℓ = 0`.
* `SecondDiffClass.of_iteratedFDeriv_eq_zero`: a function of class `C^n` whose derivatives of
  order less than `n` vanish at `0` is in `DC(n)` on the inner regions.

## Implementation notes

The bridge from derivatives gives the second difference with the constant `1` where the source
has `2` (`Convex.norm_secondCentralDiff_le_of_lipschitzOnWith`).

## References

* Balaban supplement (`BALABAN_SUPPLEMENT.tex`), proof of `lem:infrared`: "Bounds on N",
  "A calculus of second differences".
-/

@[expose] public section

open Metric

noncomputable section

namespace CoreLean.WilsonLoop

variable {E X V : Type*}

/-! ### From bounds on the derivatives in the step -/

section Step

variable [SeminormedAddCommGroup E] [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V] {C : ℝ} {m : ℤ} {S : Set (E × X)} {F : E → X → V}

namespace SecondDiffClassWith

/-- **The classes `DC(m)` from bounds on the derivatives in the step** (Balaban supplement, proof
of `lem:infrared`, "Bounds on N"): if `|F| ≤ C |ℓ|^m` on the region and, on each ball
`|v| ≤ |ξ|`, `F(ℓ, ·)` is twice differentiable with `|D_ξ F(ℓ, v)| ≤ C |ℓ|^(m-1)` and
`|D²_ξ F(ℓ, v)| ≤ C |ℓ|^(m-2)`, then `F ∈ DC(m)` with the constant `C`, by the mean value
theorem (`Convex.norm_image_sub_le_of_norm_fderiv_le`,
`Convex.norm_secondCentralDiff_le_of_norm_fderiv_fderiv_le`). -/
theorem of_fderiv (hF : ∀ ⦃ℓ ξ⦄, (ℓ, ξ) ∈ S → ‖F ℓ ξ‖ ≤ C * ‖ℓ‖ ^ m)
    (hd : ∀ ⦃ℓ ξ⦄, (ℓ, ξ) ∈ S → ∀ v ∈ closedBall (0 : X) ‖ξ‖, DifferentiableAt ℝ (F ℓ) v)
    (hd' : ∀ ⦃ℓ ξ⦄, (ℓ, ξ) ∈ S → ∀ v ∈ closedBall (0 : X) ‖ξ‖,
      DifferentiableAt ℝ (fderiv ℝ (F ℓ)) v)
    (hD : ∀ ⦃ℓ ξ⦄, (ℓ, ξ) ∈ S → ∀ v ∈ closedBall (0 : X) ‖ξ‖,
      ‖fderiv ℝ (F ℓ) v‖ ≤ C * ‖ℓ‖ ^ (m - 1))
    (hD' : ∀ ⦃ℓ ξ⦄, (ℓ, ξ) ∈ S → ∀ v ∈ closedBall (0 : X) ‖ξ‖,
      ‖fderiv ℝ (fderiv ℝ (F ℓ)) v‖ ≤ C * ‖ℓ‖ ^ (m - 2)) :
    SecondDiffClassWith C m S F := by
  refine ⟨hF, fun ℓ ξ h ↦ ?_, fun ℓ ξ h ↦ ?_⟩
  · have := (convex_closedBall (0 : X) ‖ξ‖).norm_image_sub_le_of_norm_fderiv_le (hd h) (hD h)
      (mem_closedBall_self (norm_nonneg ξ)) (by simp : ξ ∈ closedBall (0 : X) ‖ξ‖)
    rw [sub_zero] at this
    linarith
  · have := (convex_closedBall (0 : X) ‖ξ‖).norm_secondCentralDiff_le_of_norm_fderiv_fderiv_le
      (hd h) (hd' h) (hD' h) (x := 0) (h := ξ) (by simp) (by simp)
    linarith

/-- **The classes `DC(m)` from bounds on the derivatives in the step**, for maps `F(ℓ, ·)` of
class `C²` near each ball `|v| ≤ |ξ|` (Balaban supplement, proof of `lem:infrared`, "Bounds on
N"); see `of_fderiv`. -/
theorem of_contDiffAt (hF : ∀ ⦃ℓ ξ⦄, (ℓ, ξ) ∈ S → ‖F ℓ ξ‖ ≤ C * ‖ℓ‖ ^ m)
    (hc : ∀ ⦃ℓ ξ⦄, (ℓ, ξ) ∈ S → ∀ v ∈ closedBall (0 : X) ‖ξ‖, ContDiffAt ℝ 2 (F ℓ) v)
    (hD : ∀ ⦃ℓ ξ⦄, (ℓ, ξ) ∈ S → ∀ v ∈ closedBall (0 : X) ‖ξ‖,
      ‖fderiv ℝ (F ℓ) v‖ ≤ C * ‖ℓ‖ ^ (m - 1))
    (hD' : ∀ ⦃ℓ ξ⦄, (ℓ, ξ) ∈ S → ∀ v ∈ closedBall (0 : X) ‖ξ‖,
      ‖fderiv ℝ (fderiv ℝ (F ℓ)) v‖ ≤ C * ‖ℓ‖ ^ (m - 2)) :
    SecondDiffClassWith C m S F :=
  of_fderiv hF (fun _ _ h v hv ↦ (hc h v hv).differentiableAt (by norm_num))
    (fun _ _ h v hv ↦ ((hc h v hv).fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by norm_num)) hD hD'

/-- **The classes `DC(m)` from bounds on the derivatives in the step**, for maps `F(ℓ, ·)` of
class `C²`; see `of_contDiffAt`. -/
theorem of_contDiff (hF : ∀ ⦃ℓ ξ⦄, (ℓ, ξ) ∈ S → ‖F ℓ ξ‖ ≤ C * ‖ℓ‖ ^ m)
    (hc : ∀ ⦃ℓ ξ⦄, (ℓ, ξ) ∈ S → ContDiff ℝ 2 (F ℓ))
    (hD : ∀ ⦃ℓ ξ⦄, (ℓ, ξ) ∈ S → ∀ v ∈ closedBall (0 : X) ‖ξ‖,
      ‖fderiv ℝ (F ℓ) v‖ ≤ C * ‖ℓ‖ ^ (m - 1))
    (hD' : ∀ ⦃ℓ ξ⦄, (ℓ, ξ) ∈ S → ∀ v ∈ closedBall (0 : X) ‖ξ‖,
      ‖fderiv ℝ (fderiv ℝ (F ℓ)) v‖ ≤ C * ‖ℓ‖ ^ (m - 2)) :
    SecondDiffClassWith C m S F :=
  of_contDiffAt hF (fun _ _ h _ _ ↦ (hc h).contDiffAt) hD hD'

end SecondDiffClassWith

end Step

/-! ### From bounds on the joint derivatives -/

section Joint

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V] {C : ℝ} {m : ℤ} {S : Set (E × X)} {F : E → X → V}

namespace SecondDiffClassWith

/-- **The classes `DC(m)` from bounds on the joint derivatives** (Balaban supplement, proof of
`lem:infrared`, "Bounds on N"): on a set `S` which contains `(ℓ, v)` with `(ℓ, ξ)` whenever
`|v| ≤ |ξ|`, a function `F` of class `C²` in `(ℓ, ξ)` near each point of `S` with
`|F| ≤ C |ℓ|^m`, `|DF| ≤ C |ℓ|^(m-1)` and `|D²F| ≤ C |ℓ|^(m-2)` on `S` is in `DC(m)` with the
constant `C`: the derivatives in the step are restrictions of the joint derivatives
(`of_contDiffAt`). -/
theorem of_contDiffAt_uncurry
    (hS : ∀ ⦃ℓ ξ⦄, (ℓ, ξ) ∈ S → ∀ v ∈ closedBall (0 : X) ‖ξ‖, (ℓ, v) ∈ S)
    (hc : ∀ x ∈ S, ContDiffAt ℝ 2 (Function.uncurry F) x)
    (hF : ∀ ⦃ℓ ξ⦄, (ℓ, ξ) ∈ S → ‖F ℓ ξ‖ ≤ C * ‖ℓ‖ ^ m)
    (hD : ∀ ⦃ℓ ξ⦄, (ℓ, ξ) ∈ S → ‖fderiv ℝ (Function.uncurry F) (ℓ, ξ)‖ ≤ C * ‖ℓ‖ ^ (m - 1))
    (hD' : ∀ ⦃ℓ ξ⦄, (ℓ, ξ) ∈ S →
      ‖fderiv ℝ (fderiv ℝ (Function.uncurry F)) (ℓ, ξ)‖ ≤ C * ‖ℓ‖ ^ (m - 2)) :
    SecondDiffClassWith C m S F := by
  have hg (ℓ : E) : ContDiff ℝ 2 fun v : X ↦ (ℓ, v) := contDiff_prodMk_right ℓ
  have hg' (ℓ : E) : fderiv ℝ (fun v : X ↦ (ℓ, v)) = fun _ ↦ ContinuousLinearMap.inr ℝ E X :=
    funext fun v ↦ (hasFDerivAt_prodMk_right ℓ v).fderiv
  refine of_contDiffAt hF (fun ℓ ξ h v hv ↦ (hc _ (hS h v hv)).comp v (hg ℓ).contDiffAt)
    (fun ℓ ξ h v hv ↦ ?_) (fun ℓ ξ h v hv ↦ ?_)
  · rw [show F ℓ = fun z ↦ Function.uncurry F (ℓ, z) from rfl,
      ((hc _ (hS h v hv)).differentiableAt (by norm_num)).fderiv_comp_prodMk_right]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
      (mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_inr_le_one ℝ E X)).trans
        (hD (hS h v hv))
  · have hb := hD' (hS h v hv)
    refine ContinuousLinearMap.opNorm_le_bound₂ _
      ((ContinuousLinearMap.opNorm_nonneg _).trans hb) fun u w ↦ ?_
    have := fderiv_fderiv_comp_apply (f := Function.uncurry F) (g := fun v : X ↦ (ℓ, v))
      (hc _ (hS h v hv)) (hg ℓ).contDiffAt (x := v) u w
    rw [hg' ℓ] at this
    simp only [fderiv_fun_const, Pi.zero_apply, zero_apply, map_zero, add_zero,
      ContinuousLinearMap.inr_apply] at this
    change fderiv ℝ (fderiv ℝ (Function.uncurry F ∘ fun v : X ↦ (ℓ, v))) v u w = _ at this
    rw [show F ℓ = Function.uncurry F ∘ fun v : X ↦ (ℓ, v) from rfl, this]
    refine (ContinuousLinearMap.le_opNorm₂ _ _ _).trans ?_
    rw [Prod.norm_mk, Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg u),
      max_eq_right (norm_nonneg w)]
    gcongr

/-- **The classes `DC(m)` from bounds on the joint derivatives**, for `F` of class `C²` in
`(ℓ, ξ)`; see `of_contDiffAt_uncurry`. -/
theorem of_contDiff_uncurry
    (hS : ∀ ⦃ℓ ξ⦄, (ℓ, ξ) ∈ S → ∀ v ∈ closedBall (0 : X) ‖ξ‖, (ℓ, v) ∈ S)
    (hc : ContDiff ℝ 2 (Function.uncurry F))
    (hF : ∀ ⦃ℓ ξ⦄, (ℓ, ξ) ∈ S → ‖F ℓ ξ‖ ≤ C * ‖ℓ‖ ^ m)
    (hD : ∀ ⦃ℓ ξ⦄, (ℓ, ξ) ∈ S → ‖fderiv ℝ (Function.uncurry F) (ℓ, ξ)‖ ≤ C * ‖ℓ‖ ^ (m - 1))
    (hD' : ∀ ⦃ℓ ξ⦄, (ℓ, ξ) ∈ S →
      ‖fderiv ℝ (fderiv ℝ (Function.uncurry F)) (ℓ, ξ)‖ ≤ C * ‖ℓ‖ ^ (m - 2)) :
    SecondDiffClassWith C m S F :=
  of_contDiffAt_uncurry hS (fun _ _ ↦ hc.contDiffAt) hF hD hD'

end SecondDiffClassWith

/-- **Every class `DC(m)` on a compact region away from `ℓ = 0`** (Balaban supplement, proof of
`lem:infrared`, the outer region: "`G ∈ DC(0)`"): on a compact set `S` of pairs with
`|ℓ| ≥ r > 0`, which contains `(ℓ, v)` with `(ℓ, ξ)` whenever `|v| ≤ |ξ|`, a function of class
`C²` in `(ℓ, ξ)` near each point of `S` is in `DC(m)` for every `m`: its derivatives of order at
most `2` are bounded on `S` (`SecondDiffClassWith.of_contDiffAt_uncurry`), and the powers of
`|ℓ|` are bounded above and below there. -/
theorem SecondDiffClass.of_isCompact (hK : IsCompact S)
    (hS : ∀ ⦃ℓ ξ⦄, (ℓ, ξ) ∈ S → ∀ v ∈ closedBall (0 : X) ‖ξ‖, (ℓ, v) ∈ S)
    (hc : ∀ x ∈ S, ContDiffAt ℝ 2 (Function.uncurry F) x) {r : ℝ} (hr : 0 < r)
    (hrS : ∀ ⦃ℓ ξ⦄, (ℓ, ξ) ∈ S → r ≤ ‖ℓ‖) (m : ℤ) : SecondDiffClass m S F := by
  have hreg : IsSecondDiffRegion S :=
    ⟨fun _ _ h ↦ hS h _ (by simp), fun _ _ h ↦ hS h _ (by simp), fun _ _ h ↦ hr.trans_le (hrS h)⟩
  have hc₁ (x) (hx : x ∈ S) := (hc x hx).fderiv_right (m := 1) (by norm_num)
  obtain ⟨M₀, hM₀⟩ := hK.exists_bound_of_continuousOn fun x hx ↦
    (hc x hx).continuousAt.continuousWithinAt
  obtain ⟨M₁, hM₁⟩ := hK.exists_bound_of_continuousOn fun x hx ↦
    (hc₁ x hx).continuousAt.continuousWithinAt
  obtain ⟨M₂, hM₂⟩ := hK.exists_bound_of_continuousOn fun x hx ↦
    ((hc₁ x hx).fderiv_right (m := 0) le_rfl).continuousAt.continuousWithinAt
  obtain ⟨R, hR⟩ := hK.exists_bound_of_continuousOn continuous_fst.continuousOn
  set M := max M₀ (max M₁ M₂)
  set K := 1 + r⁻¹ + r⁻¹ ^ 2
  -- the bounds by the powers `2`, `1`, `0` of `|ℓ|`, from `|ℓ| ≥ r`
  have hK₀ (ℓ : E) (hℓ : r ≤ ‖ℓ‖) :
      1 ≤ K * ‖ℓ‖ ^ 0 ∧ 1 ≤ K * ‖ℓ‖ ^ 1 ∧ 1 ≤ K * ‖ℓ‖ ^ 2 := by
    have h₁ : 1 ≤ r⁻¹ * ‖ℓ‖ := by rw [le_inv_mul_iff₀ hr, mul_one]; exact hℓ
    have hr' : 0 ≤ r⁻¹ := inv_nonneg.2 hr.le
    have hℓ' : 0 ≤ ‖ℓ‖ := norm_nonneg ℓ
    simp only [pow_zero, mul_one, pow_one, K]
    refine ⟨by nlinarith, by nlinarith, by nlinarith⟩
  have hM (ℓ ξ) (h : (ℓ, ξ) ∈ S) {a t : ℝ} (ha : a ≤ M) (ht : 1 ≤ K * t) : a ≤ M * K * t := by
    have hM : 0 ≤ M := (norm_nonneg _).trans ((hM₀ _ h).trans (le_max_left _ _))
    calc a ≤ M * 1 := by rw [mul_one]; exact ha
      _ ≤ M * (K * t) := mul_le_mul_of_nonneg_left ht hM
      _ = _ := by ring
  have h2 : SecondDiffClassWith (M * K) 2 S F := by
    refine SecondDiffClassWith.of_contDiffAt_uncurry hS hc (fun ℓ ξ h ↦ ?_) (fun ℓ ξ h ↦ ?_)
      (fun ℓ ξ h ↦ ?_)
    · exact_mod_cast hM ℓ ξ h ((hM₀ _ h).trans (le_max_left _ _)) (hK₀ ℓ (hrS h)).2.2
    · rw [show (2 : ℤ) - 1 = (1 : ℕ) by norm_num, zpow_natCast]
      exact hM ℓ ξ h ((hM₁ _ h).trans ((le_max_left _ _).trans (le_max_right _ _)))
        (hK₀ ℓ (hrS h)).2.1
    · rw [show (2 : ℤ) - 2 = (0 : ℕ) by norm_num, zpow_natCast]
      exact hM ℓ ξ h ((hM₂ _ h).trans ((le_max_right _ _).trans (le_max_right _ _)))
        (hK₀ ℓ (hrS h)).1
  rcases le_total m 2 with hm | hm
  · exact h2.secondDiffClass.of_le_of_norm_le hreg hm fun ℓ ξ h ↦ (hR _ h).trans' le_rfl
  · exact h2.secondDiffClass.of_le_of_le_norm hreg hm hr hrS

/-- **A function vanishing to order `n ≥ 2` at `0` is in `DC(n)`** on the inner region
`{0 < |ℓ| ≤ R, |ξ| ≤ |ℓ|/2}` (Balaban supplement, proof of `lem:infrared`, "Bounds on N" and "A
calculus of second differences": "`N ∈ DC(2)` and `N_r ∈ DC(3)`"): if `F` is of class `C^n` in
`(ℓ, ξ)` and its derivatives of order less than `n` vanish at `0`, then
`|D^t F(q)| ≤ M |q|^(n-t)` near `0` for `t ≤ 2` (`norm_iteratedFDeriv_le_mul_norm_sub_pow`), and
`|(ℓ, ξ)| = |ℓ|` on the region. -/
theorem SecondDiffClass.of_iteratedFDeriv_eq_zero [ProperSpace E] [ProperSpace X] {n : ℕ}
    (hn : 2 ≤ n)
    (hF : ContDiff ℝ n (Function.uncurry F))
    (h₀ : ∀ j < n, iteratedFDeriv ℝ j (Function.uncurry F) 0 = 0) (R : ℝ) :
    SecondDiffClass n {p : E × X | 0 < ‖p.1‖ ∧ ‖p.1‖ ≤ R ∧ ‖p.2‖ ≤ ‖p.1‖ / 2} F := by
  obtain ⟨M, hM⟩ := exists_norm_iteratedFDeriv_le_mul_norm_sub_pow hF h₀ R
  have hq {ℓ : E} {ξ : X} (h : 0 < ‖ℓ‖ ∧ ‖ℓ‖ ≤ R ∧ ‖ξ‖ ≤ ‖ℓ‖ / 2) :
      (ℓ, ξ) ∈ closedBall (0 : E × X) R ∧ ‖((ℓ, ξ) : E × X) - 0‖ = ‖ℓ‖ := by
    have : ‖((ℓ, ξ) : E × X)‖ = ‖ℓ‖ := by
      rw [Prod.norm_mk, max_eq_left (by linarith [h.1])]
    exact ⟨by rw [mem_closedBall_zero_iff, this]; exact h.2.1, by rw [sub_zero, this]⟩
  refine (SecondDiffClassWith.of_contDiff_uncurry (C := M) (fun ℓ ξ h v hv ↦ ?_) (hF.of_le ?_)
    (fun ℓ ξ h ↦ ?_) (fun ℓ ξ h ↦ ?_) (fun ℓ ξ h ↦ ?_)).secondDiffClass
  · rw [mem_closedBall_zero_iff] at hv
    exact ⟨h.1, h.2.1, hv.trans h.2.2⟩
  · exact_mod_cast hn
  · obtain ⟨hb, hn'⟩ := hq h
    have := hM 0 (Nat.zero_le _) _ hb
    rwa [norm_iteratedFDeriv_zero, hn', Nat.sub_zero, ← zpow_natCast] at this
  · obtain ⟨hb, hn'⟩ := hq h
    have := hM 1 (by omega) _ hb
    rwa [norm_iteratedFDeriv_one, hn', ← zpow_natCast, Nat.cast_sub (by omega),
      Nat.cast_one] at this
  · obtain ⟨hb, hn'⟩ := hq h
    have := hM 2 hn _ hb
    rwa [norm_iteratedFDeriv_two, hn', ← zpow_natCast, Nat.cast_sub hn, Nat.cast_ofNat] at this

end Joint

end CoreLean.WilsonLoop
