module

public import CoreLean.WilsonLoop.Core.BoxFrameField
public import CoreLean.WilsonLoop.Core.ChainSourceFrame
public import CoreLean.WilsonLoop.Core.ChangeOfBackground
public import CoreLean.WilsonLoop.Core.CurrentMove
public import CoreLean.WilsonLoop.Core.ProductForm

/-!
# The excess of a smooth move of a moved base

Let `W₀ = e^{ia₀𝐒₀}U` be a base, `𝐔 = e^{ia₀𝔄}W₀` the configuration of an argument, and `W₂ = e^{ia₀𝔶}W₀`.  Let `c₁` be a smooth move of a gauge transform `W₂^u`, by a form `H` and a transformation `k`.  Then
`c₁ = (e^{ia₀𝔡}𝐔)^{ku}` with `e^{ia₀𝔡} = e^{ia₀Ad_u⁻¹H}e^{ia₀𝔶}e^{-ia₀𝔄}` (Core, the proof of `prop:chain-excess`, "The field").  All statements are at one site `x`, in the unit of the layer of `x`, so that the
excess is bounded by the sizes of the three forms at `x`.

## Main definitions

* `excessForm`: the form `𝔡`.

## Main statements

* `DomainSeq.IsSmoothLayerMove.eq_gauge_excessForm`: `c₁ = (e^{ia₀𝔡}𝐔)^{ku}` at a bond.
* `DomainSeq.IsSmoothLayerMove.unitNorm_excessForm_le`: the size of `𝔡` over the gauge field `U`.
* `DomainSeq.IsCurrentMove.norm_current_sub_le`: the current of `c₁` against that of `W₂`, after the gauge transformation.

## References

* Core `prop:chain-excess`, `eq:chain-excess`, `lem:product`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Transports LatticePaths LatticeKappa AverageHolo

variable {N : ℕ} {G : GaugeGroup N} {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} {D : DomainSeq S e he R} {T : Finset (Site S.size)}

/-- **The form of the excess** (Core, the proof of `prop:chain-excess`): `e^{ia₀𝔡} = e^{ia₀Ad_u⁻¹H}e^{ia₀𝔶}e^{-ia₀𝔄}`. -/
def excessForm (S : Scales) (u : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) (H y 𝔄 : Form1 N S.size) : Form1 N S.size :=
  movedForm (S.spacing 0) (AdF1 (fun x ↦ (u x)⁻¹) H) (movedForm (S.spacing 0) y (-𝔄))

variable {V₂ W₂ W₀ c₁ : Config N S.size} {U : Config N S.size} {t : Site S.size → ℝ} {H y 𝔄 S₀ : Form1 N S.size} {k u : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {x : Site S.size} {M m : ℝ}

namespace DomainSeq

/-- The form of a smooth move of a gauge transform `W^u`, transformed back, is as small over `W`. -/
theorem IsSmoothLayerMove.unitNorm_AdF1_inv_le (h : D.IsSmoothLayerMove G T V₂ t H k c₁) (hx : ∀ ν, (ν, x) ∈ bondsIn T) (hV₂ : ∀ ν, V₂ ν x = W₂.gauge u ν x) (hM : 0 ≤ M)
    (hu : ∀ X, ‖Ad (u x)⁻¹ X‖ ≤ M * ‖X‖) : unitNorm W₂ (AdF1 (fun x ↦ (u x)⁻¹) H) (D.spacingAt x) x ≤ 2 * (M * t x) := by
  have hxT := (mem_bondsIn.1 (hx 0)).1
  have ha := D.spacingAt_pos x
  have ht := h.bound_nonneg hxT
  refine (unitNorm_le_add ha.le (p := M * t x) (q := M * t x) (by positivity) (by positivity) (fun ν ↦ ?_) fun ⟨ν, μ⟩ ↦ ?_).trans_eq (two_mul _).symm
  · have h₁ := (mul_le_mul_of_nonneg_left (norm_le_pi_norm (fun μ ↦ H μ x) ν) ha.le).trans ((le_add_of_nonneg_right (norm_nonneg _)).trans (h.size_le x hxT))
    exact (mul_le_mul_of_nonneg_left (hu (H ν x)) ha.le).trans ((mul_left_comm _ _ _).trans_le (mul_le_mul_of_nonneg_left h₁ hM))
  · have e₁ : gradU (S.spacing 0 : ℂ) W₂ (AdF1 (fun x ↦ (u x)⁻¹) H) (ν, μ) x = Ad (u x)⁻¹ (Dfw (S.spacing 0 : ℂ) V₂ ν (H μ) x) := by
      have e₂ : Dfw (S.spacing 0 : ℂ) V₂ ν (H μ) x = Dfw (S.spacing 0 : ℂ) (W₂.gauge u) ν (H μ) x := by rw [Dfw, Dfw, hV₂]
      have e₃ : AdF0 u (fun x ↦ Ad (u x)⁻¹ (H μ x)) = H μ := funext fun x ↦ by rw [AdF0, ← Ad_mul, mul_inv_cancel, Ad_one]
      have e₄ := congrFun (Dfw_gauge (S.spacing 0 : ℂ) W₂ u ν fun x ↦ Ad (u x)⁻¹ (H μ x)) x
      rw [e₃] at e₄
      rw [e₂, e₄, AdF0, ← Ad_mul, inv_mul_cancel, Ad_one]
      rfl
    rw [e₁]
    exact (mul_le_mul_of_nonneg_left (hu _) (sq_nonneg _)).trans ((mul_left_comm _ _ _).trans_le (mul_le_mul_of_nonneg_left (h.gradient_le ν μ x (hx ν)) hM))

/-- **`c₁ = (e^{ia₀𝔡}𝐔)^{ku}`** (Core, the proof of `prop:chain-excess`) at a bond at which the forms are small. -/
theorem IsSmoothLayerMove.eq_gauge_excessForm (h : D.IsSmoothLayerMove G T V₂ t H k c₁) {μ : Fin 4} (hb : (μ, x) ∈ bondsIn T) (hV₂ : V₂ μ x = (expMul (S.spacing 0 : ℂ) y W₀).gauge u μ x)
    (hH : S.spacing 0 * ‖Ad (u x)⁻¹ (H μ x)‖ < 1 / 4) (hy : S.spacing 0 * ‖y μ x‖ < 1 / 4) (h𝔄 : S.spacing 0 * ‖𝔄 μ x‖ < 1 / 4)
    (hm : S.spacing 0 * ‖movedForm (S.spacing 0) y (-𝔄) μ x‖ < 1 / 4) :
    c₁ μ x = (expMul (S.spacing 0 : ℂ) (excessForm S u H y 𝔄) (expMul (S.spacing 0 : ℂ) 𝔄 W₀)).gauge (fun x ↦ k x * u x) μ x := by
  have e₁ := h.eq_gauge_moveC (μ, x) hb
  have e₂ : expU ((Complex.I * (S.spacing 0 : ℂ)) • excessForm S u H y 𝔄 μ x) = expU ((Complex.I * (S.spacing 0 : ℂ)) • Ad (u x)⁻¹ (H μ x)) *
      (expU ((Complex.I * (S.spacing 0 : ℂ)) • y μ x) * (expU ((Complex.I * (S.spacing 0 : ℂ)) • 𝔄 μ x))⁻¹) := by
    have a₁ := expU_movedForm (A := AdF1 (fun x ↦ (u x)⁻¹) H) (A' := movedForm (S.spacing 0) y (-𝔄)) (μ := μ) (x := x) (by rw [AdF1]; exact hH) hm
    have a₂ := expU_movedForm (A := y) (A' := -𝔄) (μ := μ) (x := x) hy (by rw [Pi.neg_apply, Pi.neg_apply, norm_neg]; exact h𝔄)
    have a₃ : expU ((Complex.I * (S.spacing 0 : ℂ)) • (-𝔄) μ x) = (expU ((Complex.I * (S.spacing 0 : ℂ)) • 𝔄 μ x))⁻¹ := by rw [expU_inv, Pi.neg_apply, Pi.neg_apply, smul_neg]
    rw [a₃] at a₂
    rw [a₂, AdF1] at a₁
    exact a₁
  have e₃ : expU ((Complex.I * (S.spacing 0 : ℂ)) • Ad (u x)⁻¹ (H μ x)) = (u x)⁻¹ * expU ((Complex.I * (S.spacing 0 : ℂ)) • H μ x) * u x := by
    rw [← Ad_smul, ← expU_conj, inv_inv]
  have e₄ : moveC V₂ ((S.spacing 0 : ℂ) • H) μ x = expU ((Complex.I * (S.spacing 0 : ℂ)) • H μ x) * V₂ μ x := by
    rw [moveC, Pi.smul_apply, Pi.smul_apply, mul_smul]
  rw [e₁]
  simp only [Config.gauge, e₄, hV₂, expMul, e₂, e₃, mul_inv_rev]
  group

/-- **The size of the excess** (Core `eq:chain-excess`, the first bound), at a site `x`, over the gauge field `U` of the base and in the unit of the layer of `x`: `N(𝔡; x) ≤ 8(M t(x) + N(𝔶; x) + N(𝔄; x))`. -/
theorem IsSmoothLayerMove.unitNorm_excessForm_le [NeZero N] (h : D.IsSmoothLayerMove G T V₂ t H k c₁) (hU : IsGField G U) (hx : ∀ ν, (ν, x) ∈ bondsIn T) (hV₂ : ∀ ν, V₂ ν x = (expMul (S.spacing 0 : ℂ) y W₀).gauge u ν x)
    (hW₀ : ∀ ν, W₀ ν x = expMul (S.spacing 0 : ℂ) S₀ U ν x) (hM : 0 ≤ M) (hu : ∀ X, ‖Ad (u x)⁻¹ X‖ ≤ M * ‖X‖) (hy : unitNorm U y (D.spacingAt x) x ≤ m) (hS₀ : unitNorm U S₀ (D.spacingAt x) x ≤ m)
    (h𝔄 : unitNorm U 𝔄 (D.spacingAt x) x ≤ m) (hm : m ≤ 1 / 4096) (hMt : M * t x ≤ 1 / 4096) :
    unitNorm U (excessForm S u H y 𝔄) (D.spacingAt x) x ≤ 8 * (M * t x + unitNorm U y (D.spacingAt x) x + unitNorm U 𝔄 (D.spacingAt x) x) := by
  have ha : S.spacing 0 ≤ D.spacingAt x := S.spacing_monotone (Nat.zero_le _)
  have ha₀ := D.spacingAt_pos x
  have ht : 0 ≤ M * t x := mul_nonneg hM (h.bound_nonneg (mem_bondsIn.1 (hx 0)).1)
  -- the two configurations `e^{ia₀𝔶}W₀` and `e^{ia₀𝔰}U` with `e^{ia₀𝔰} = e^{ia₀𝔶}e^{ia₀𝐒₀}` agree at the bonds which start at `x`
  have hs := unitNorm_movedForm_le hU ha (hy.trans (hm.trans (by norm_num))) (hS₀.trans (hm.trans (by norm_num)))
  have small {c : Form1 N S.size} (hc : unitNorm U c (D.spacingAt x) x ≤ m) (ν : Fin 4) : S.spacing 0 * ‖c ν x‖ < 1 / 4 :=
    ((mul_le_mul_of_nonneg_right ha (norm_nonneg _)).trans ((mul_norm_le_unitNorm (U := U) ha₀.le ν).trans (hc.trans hm))).trans_lt (by norm_num)
  have hcfg (ν : Fin 4) : expMul (S.spacing 0 : ℂ) y W₀ ν x = expMul (S.spacing 0 : ℂ) (movedForm (S.spacing 0) y S₀) U ν x := by
    rw [expMul, expMul, expU_movedForm (small hy ν) (small hS₀ ν), hW₀ ν, expMul, mul_assoc]
  have h₁ := h.unitNorm_AdF1_inv_le (W₂ := expMul (S.spacing 0 : ℂ) (movedForm (S.spacing 0) y S₀) U) hx (fun ν ↦ by rw [hV₂ ν, Config.gauge, Config.gauge, hcfg ν]) hM hu
  have h₂ := unitNorm_le_expMul (c := AdF1 (fun x ↦ (u x)⁻¹) H) (A := movedForm (S.spacing 0) y S₀) (τ := 1 / 512) hU ha (by norm_num) fun ν ↦
    (mul_norm_le_unitNorm (U := U) ha₀.le ν).trans (hs.trans (by linarith only [hy, hS₀, hm]))
  have h₃ : unitNorm U (AdF1 (fun x ↦ (u x)⁻¹) H) (D.spacingAt x) x ≤ 3 * (M * t x) := h₂.trans ((mul_le_mul_of_nonneg_left h₁ (by norm_num)).trans (by linarith only [ht]))
  have h₄ := unitNorm_movedForm_le (A := y) (A' := -𝔄) hU ha (hy.trans (hm.trans (by norm_num))) ((unitNorm_neg.trans_le h𝔄).trans (hm.trans (by norm_num)))
  rw [unitNorm_neg] at h₄
  have h₅ := unitNorm_movedForm_le hU ha (h₃.trans (by linarith only [hMt])) (h₄.trans (by linarith only [hy, h𝔄, hm]))
  refine h₅.trans ?_
  have h₆ := unitNorm_nonneg (U := U) (c := y) (x := x) ha₀.le
  have h₇ := unitNorm_nonneg (U := U) (c := 𝔄) (x := x) ha₀.le
  linarith only [h₃, h₄, h₆, h₇, ht]

/-- **The current of `c₁` against that of `W₂`** (Core, the proof of `prop:chain-excess`, "The second entry"), after the gauge transformation `ku`: their difference is as small as the move. -/
theorem IsCurrentMove.norm_current_sub_le [NeZero N] {hG : G.LieInput} (h : D.IsCurrentMove hG T V₂ t H k c₁) (hV₂ : EqOnBondsIn T V₂ (W₂.gauge u)) (huG : ∀ x ∈ T, u x ∈ G.lieCStabilizer) (hM : 0 ≤ M) (hu : ∀ X, ‖Ad (u x)⁻¹ X‖ ≤ M * ‖X‖)
    {μ : Fin 4} (hb : (μ, x) ∈ innerBondsIn T) {s : ℝ} (hx : t x ≤ s) (hs : ∀ ν, ν ≠ μ → t (x - unit _ ν) ≤ s) (hs₄ : t x ≤ 1 / 4) :
    D.spacingAt x ^ 3 * ‖Ad (k x * u x)⁻¹ (current (S.spacing 0 : ℂ) hG c₁ μ x) - current (S.spacing 0 : ℂ) hG W₂ μ x‖ ≤ 2 * M * s := by
  have hxT := (mem_bondsIn.1 (innerBondsIn_subset_bondsIn T hb)).1
  have hk : ‖((k x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ 1 / 4 :=
    ((le_add_of_nonneg_left (mul_nonneg (S.spacing_pos _).le (norm_nonneg _))).trans (h.size_le x hxT)).trans hs₄
  have e₁ : current (S.spacing 0 : ℂ) hG V₂ μ x = Ad (u x) (current (S.spacing 0 : ℂ) hG W₂ μ x) := by
    obtain ⟨v, hv, hvu⟩ := exists_forall_mem_lieCStabilizer_eqOn huG
    rw [current_congr_of_eqOnBondsIn (b := (μ, x)) _ hG (hV₂.trans (EqOnBondsIn.gauge (fun _ _ ↦ rfl) fun z hz ↦ (hvu z hz).symm)) hb, current_gauge_of_mem_lieCStabilizer _ hG _ hv, AdF1, hvu x hxT]
  have e₂ : Ad (k x * u x)⁻¹ (current (S.spacing 0 : ℂ) hG c₁ μ x) - current (S.spacing 0 : ℂ) hG W₂ μ x =
      Ad (u x)⁻¹ (Ad (k x)⁻¹ (current (S.spacing 0 : ℂ) hG c₁ μ x - Ad (k x) (current (S.spacing 0 : ℂ) hG V₂ μ x))) := by
    rw [e₁, Ad_sub, Ad_sub, mul_inv_rev, Ad_mul, ← Ad_mul (k x)⁻¹, inv_mul_cancel, Ad_one, ← Ad_mul (u x)⁻¹ (u x), inv_mul_cancel, Ad_one]
  have h₁ := (norm_Ad_le_two_of_near hk (current (S.spacing 0 : ℂ) hG c₁ μ x - Ad (k x) (current (S.spacing 0 : ℂ) hG V₂ μ x))).2
  have h₂ := h.current_le μ x hb s hx hs
  have ha := pow_pos (D.spacingAt_pos x) 3
  rw [e₂]
  calc _ ≤ D.spacingAt x ^ 3 * (M * (2 * ‖current (S.spacing 0 : ℂ) hG c₁ μ x - Ad (k x) (current (S.spacing 0 : ℂ) hG V₂ μ x)‖)) :=
        mul_le_mul_of_nonneg_left ((hu _).trans (mul_le_mul_of_nonneg_left h₁ hM)) ha.le
    _ = 2 * M * (D.spacingAt x ^ 3 * ‖current (S.spacing 0 : ℂ) hG c₁ μ x - Ad (k x) (current (S.spacing 0 : ℂ) hG V₂ μ x)‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h₂ (by positivity)

end DomainSeq

end CoreLean.WilsonLoop
