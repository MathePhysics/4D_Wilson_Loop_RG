module

public import CoreLean.WilsonLoop.Core.RealFieldFamilies
public import CoreLean.WilsonLoop.Core.TwoRunStep
import CoreLean.ParamBackground
import CoreLean.RetainedTripleSetBounds
import CoreLean.WilsonLoop.Core.TwoRunQuadraticResponse

/-!
# The operator triple of the families with parameters, at a prescribed exponent

The conclusions of Core `prop:parameter-field` contain the bounds of the operators with parameters
at the exponent of the families only.  A step of two runs needs (T1)-(T3) for each run at the
exponents of both.  Here they are proved at every exponent `b` at which the families are walk
families, with a constant which does not depend on `b`.

## Main definitions

* `parameterTripleConstant`: the constant of (T1) and (T3), without the factor `e^{16κ₁}`.

## Main statements

* `ParameterFamilies.operatorBounds_of_areFieldFamilies`: (T1) and (T3).
* `WalkLocal.RetainedTripleSetHessian.mono` enlarges the constant in (T2).
* `ParameterFamilies.exists_isTripleAt`: (T1)-(T3) with a constant `K₀ e^{16κ₁}`.

## Implementation notes

* **The order of the choices.**  The bound `c_s` of the cube constant depends on `N` and `L`, and
  `K₀` on `N`, `L`, `δ`, `R_W` and the constant `B` of the families.  The exponent, the sequence,
  the block size of the parameters and `κ₁` come after them, so one `K₀` serves the two exponents
  and the two runs.
* **The second entries are not restricted.**  (T2) is a property of the configuration and of (T1),
  so the bound `γ` of the second entries and the values of `(K, ψ, p)` do not enter.

## References

* Supplement `lem:two-run-parameter-operators`, `def:two-run-step`.
* Core `prop:parameter-field`, `def:operator-triple`, `def:parameter-operators`.
-/

public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal WalkFamilies

/-- Enlarge the constant in (T2) of Core `def:operator-triple`, as
`WalkLocal.RetainedTripleSetOperatorBounds.mono` does for (T1) and (T3). -/
theorem _root_.CoreLean.WalkLocal.RetainedTripleSetHessian.mono {N : ℕ} [NeZero N]
    {G : GaugeGroup N} {hG : G.LieInput} {S : SeqDom} {Z : Set (Tor (ellT S.L S.mT))}
    {U : Config N (SequenceAverages.N0 S)} {op : RetainedTripleSetOperators (S := S) hG Z}
    {β B B' θ : ℝ} (h : RetainedTripleSetHessian hG Z U op β B θ) (hB : B ≤ B') :
    RetainedTripleSetHessian hG Z U op β B' θ := by
  obtain ⟨F, hF, hF'⟩ := h
  exact ⟨F, hF, fun w hw η hη ↦ (hF' w hw η hη).trans (mul_le_mul_of_nonneg_right hB
    (retainedTripleSetLayerNorm_nonneg Z w (fun y ↦ (hw.1 y).le) η))⟩

/-- **The constant of (T1) and (T3)** for the operators with parameters (Core
`prop:parameter-field`, the step on the triple), without the factor `e^{16κ₁}`, for walk families
with the constant `B`, the rate `δ` and the walk radius `R_W`.  The last factor bounds the
transports in the windows of `Z(σ)` by `e^{16L}`, which holds for `c_□ ≤ 1`. -/
def parameterTripleConstant (L RW : ℕ) (δ B : ℝ) : ℝ :=
  (2 + (L : ℝ) ^ 2 * Real.exp (δ / 4 * (4 * L + 2))) * ((L : ℝ) ^ (3 : ℝ) *
    (2 ^ 21 * (L : ℝ) ^ 8 * Real.exp (2 * (1 / 4 * (δ / 2))) * (1 / 4 * (δ / 2))⁻¹ ^ 4) *
      (countND RW * B) * (Real.exp (16 * L) + 2))

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput}

namespace ParameterFamilies

variable {T : SeqDom} {m n : ℕ} {κ : ℝ}

/-- The block size of the walks is at least `12L²` (the condition under which the windows of `Z(σ)`
lie in the cubes of the walks). -/
private theorem twelve_mul_sq_le (hL : 12 ≤ T.L) (hmM : 3 ≤ T.mM) :
    12 * (T.L : ℝ) ^ 2 ≤ ((T.L ^ T.mM : ℕ) : ℝ) := by
  have h : 12 * T.L ^ 2 ≤ T.L ^ T.mM :=
    (Nat.mul_le_mul_right _ hL).trans ((pow_succ' T.L 2).symm.le.trans
      (Nat.pow_le_pow_right T.Lpos hmM))
  exact_mod_cast h

/-- **(T1) and (T3) for the operators with parameters at a prescribed exponent** `b` (Supplement
`lem:two-run-parameter-operators`, the last statement; Core `prop:parameter-field`, the step on the
triple), when the families are walk families at `b`. -/
theorem operatorBounds_of_areFieldFamilies (E : ParameterFamilies T hG m n κ) {b B δ : ℝ}
    {bH : E.IH → ℝ} {b₀ : E.I₀ → ℝ} {bT : E.IT → ℝ} (hb : 0 ≤ b) (hδ : 0 < δ)
    (hL : 12 ≤ T.L) (hmM : 3 ≤ T.mM) (hΩ : T.Ω (n + 1) = ∅) (hc₀ : 0 ≤ E.ccube)
    (hc₁ : E.ccube ≤ 1) (hsep : 27 * ((20 + 2 * E.RW) * T.L) ≤ T.R)
    (hM : (20 + 2 * E.RW) * T.L * T.L ^ T.mM ≤ T.L ^ m)
    (hlog : 4 * 3 * Real.log T.L ≤ δ / 2 * ((T.R * T.L ^ T.mM : ℕ) : ℝ))
    (hr : T.toContSeq.r1 (1 / 4) (δ / 2) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ))
    (hE : AreFieldFamilies hG b B δ E.ccube E.cE E.γ E.RX E.ωH bH E.KH E.ω₀ b₀ E.K₀ E.ωT bT E.KT)
    {κ₁ : ℝ} (hκ : 0 ≤ κ₁) (hκM : 2 ^ 14 * κ₁ ≤ δ * (T.L : ℝ) ^ m)
    {Yc : Set (Tor (ellT T.L T.mT))} {σ : Finset (Tor (ellT T.L T.mT))}
    {s : Tor (ellT T.L T.mT) → ℂ} {Φ : Quad T N} (hs : ∀ c ∈ σ, ‖s c‖ ≤ Real.exp κ₁)
    (hΦ : WalkFamilies.Admissible E.hD E.RW
      (QXT (hM := E.hM) (hR := E.hR) G E.ccube E.cE E.RX E.γ b) (YSigma (S := T) m n Yc σ) Φ) :
    RetainedTripleSetOperatorBounds hG (ZSigma E.hD m n Yc σ) Φ.U (E.operators Yc σ s Φ) b
      (parameterTripleConstant T.L E.RW δ B * Real.exp (16 * κ₁)) (δ / 4) := by
  have hL₀ : 0 < T.L := T.Lpos
  have h12 := twelve_mul_sq_le hL hmM
  have h10 : 10 < T.L ^ T.mT :=
    (show 10 < T.L by omega).trans_le (Nat.le_self_pow (by have := T.mM_le; omega) _)
  have hRM : 4 * (T.L : ℝ) + 2 < ((T.R * T.L ^ T.mM : ℕ) : ℝ) := by
    have h : 4 * T.L + 2 < T.R * T.L ^ T.mM :=
      (show 4 * T.L + 2 < T.R by nlinarith only [hsep, hL, Nat.zero_le (E.RW * T.L)]).trans_le
        (Nat.le_mul_of_pos_right _ (pow_pos hL₀ _))
    exact_mod_cast h
  -- the parameters, extended by zero off `σ`
  have hs₁ : ∀ c ∈ paramCubes (S := T) m n Yc,
      ‖extendParam σ (fun c ↦ s c) c‖ ≤ Real.exp κ₁ := fun c _ ↦ by
    by_cases hc : c ∈ σ
    · simpa only [extendParam, hc, dite_true] using hs c hc
    · simpa only [extendParam, hc, dite_false, norm_zero] using (Real.exp_pos κ₁).le
  have hs₀ : ∀ c ∈ paramCubes (S := T) m n Yc, c ∉ σ → extendParam σ (fun c ↦ s c) c = 0 :=
    fun c _ hc ↦ by simp only [extendParam, hc, dite_false]
  have hexp : Real.exp (16 * T.L * E.ccube) ≤ Real.exp (16 * T.L) :=
    Real.exp_le_exp.2 (mul_le_of_le_one_right (by positivity) hc₁)
  obtain ⟨op, hH, hH₀, hg, hop⟩ := parameter_triple_of_families hG (by omega) hmM hsep hRM hM hΩ
    E.le_top hκ hs₁ hs₀ Φ hΦ b hb hδ hκM hlog hr (by positivity : 0 ≤ δ / 4) (by linarith)
    hE.famH hE.lieH hE.firstH hE.radiusH hE.fam0 hE.lie0 hE.first0 hE.radius0 hE.famT hE.lieT
    hE.firstT hE.radiusT hE.lastT hE.factor (Real.exp_pos (16 * T.L)).le
    fun y hy x x' γ hx hx' hp Z ↦
      (window_transport E.hD h12 h10 hc₀ hΦ y hy x x' γ hx hx' hp Z).trans
        (mul_le_mul_of_nonneg_right hexp (norm_nonneg Z))
  rw [operators, paramTripleOps_eq hH hH₀ hg]
  refine hop.mono (le_of_eq ?_)
  have hc : T.toContSeq.c1 (1 / 4) (δ / 2) = 2 ^ 21 * (T.L : ℝ) ^ 8 *
    Real.exp (2 * (1 / 4 * (δ / 2))) * (1 / 4 * (δ / 2))⁻¹ ^ 4 := rfl
  rw [hc, parameterTripleConstant]
  ring

/-- **(T1)-(T3) for the operators with parameters, at a prescribed exponent** (Supplement
`lem:two-run-parameter-operators`, the last statement; Core `prop:parameter-field`, the step on the
triple).  The constant is `K₀ e^{16κ₁}`.  The bound `c_s` of the cube constant depends on `N` and
`L` only, and `K₀` precedes the exponent `b`, the sequence, `κ₁` and the block size of the
parameters. -/
theorem exists_isTripleAt (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 12 ≤ L) :
    ∃ cs > 0, ∀ (RW : ℕ) (B δ : ℝ), 0 < δ → ∃ K₀ ≥ 1,
    ∀ {T : SeqDom} {m n : ℕ} {κ : ℝ} (E : ParameterFamilies T hG m n κ) {bH : E.IH → ℝ}
      {b₀ : E.I₀ → ℝ} {bT : E.IT → ℝ} {b : ℝ}, 0 ≤ b → T.L = L → 3 ≤ T.mM → T.Ω (n + 1) = ∅ →
      E.RW = RW → 0 ≤ E.ccube → E.ccube ≤ cs → 27 * ((20 + 2 * RW) * T.L) ≤ T.R →
      (20 + 2 * RW) * T.L * T.L ^ T.mM ≤ T.L ^ m →
      4 * 3 * Real.log T.L ≤ δ / 2 * ((T.R * T.L ^ T.mM : ℕ) : ℝ) →
      T.toContSeq.r1 (1 / 4) (δ / 2) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) →
      AreFieldFamilies hG b B δ E.ccube E.cE E.γ E.RX E.ωH bH E.KH E.ω₀ b₀ E.K₀ E.ωT bT E.KT →
      ∀ κ₁, 0 ≤ κ₁ → 2 ^ 14 * κ₁ ≤ δ * (T.L : ℝ) ^ m →
      ∀ Yc (σ : Finset (Tor (ellT T.L T.mT))) s Φ, (∀ c ∈ σ, ‖s c‖ ≤ Real.exp κ₁) →
        WalkFamilies.Admissible E.hD E.RW (QXT (hM := E.hM) (hR := E.hR) G E.ccube E.cE E.RX E.γ b)
          (YSigma (S := T) m n Yc σ) Φ →
        E.IsTripleAt Yc σ s Φ b (K₀ * Real.exp (16 * κ₁)) (δ / 4) := by
  have hL₀ : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  -- the smallness of the background in (T2) is linear in `c_□`
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D =
    (Real.sqrt N * (10 * (L : ℝ) ^ 2) + 10 * (L : ℝ) ^ 2 * (L : ℝ) ^ 2) * (L : ℝ) ^ 2 := ⟨_, rfl⟩
  have hD₀ : 0 < D := by rw [hD]; positivity
  refine ⟨min (1 / 512) (1 / 512 / D), by positivity, fun RW B δ hδ ↦ ?_⟩
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = 4 * Real.exp (2 * δ) + 252 * (N : ℝ) * Real.sqrt N * L * (1 / 512) *
    ((L : ℝ) ^ 3 * Real.exp (2 * δ * L)) := ⟨_, rfl⟩
  refine ⟨max 1 (max (parameterTripleConstant L RW δ B) (A * parameterTripleConstant L RW δ B)),
    le_max_left _ _, ?_⟩
  intro T m n κ E bH b₀ bT b hb hTL hmM hΩ hRW hc₀ hcs hsep hM hlog hr hE κ₁ hκ hκM Yc σ s Φ hs hΦ
  subst hTL hRW
  have hc₅ : E.ccube ≤ 1 / 512 := hcs.trans (min_le_left _ _)
  have h₁ := E.operatorBounds_of_areFieldFamilies hb hδ hL hmM hΩ hc₀ (hc₅.trans (by norm_num)) hsep
    hM hlog hr hE hκ hκM hs hΦ
  have h12 := twelve_mul_sq_le hL hmM
  have hsmall : Real.sqrt N * (10 * (T.L : ℝ) ^ 2 * E.ccube) +
      10 * (T.L : ℝ) ^ 2 * ((T.L : ℝ) ^ 2 * E.ccube) ≤ 1 / 512 / (T.L : ℝ) ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    calc _ = E.ccube * D := by rw [hD]; ring
      _ ≤ 1 / 512 := (le_div_iff₀ hD₀).1 (hcs.trans (min_le_right _ _))
  have h₂ := retainedTripleSet_hessian_bound hG (AverageHolo.carrier_le_complexified G hGc hconn)
    (ZSigma E.hD m n Yc σ) Φ.U (E.operators Yc σ s Φ) (δ₀ := 2 * δ)
    (Nat.mul_pos (by have := E.hR; omega) (pow_pos T.Lpos _)) (by positivity) (by positivity)
    (by norm_num) le_rfl hsmall (by positivity) (by linarith)
    (triple_background E.hD E.hR h12 hc₅ hΦ False not_false) h₁
  have he := (Real.exp_pos (16 * κ₁)).le
  have hle : ∀ {x : ℝ}, x ≤ max (parameterTripleConstant T.L E.RW δ B)
      (A * parameterTripleConstant T.L E.RW δ B) → x * Real.exp (16 * κ₁) ≤
      max 1 (max (parameterTripleConstant T.L E.RW δ B)
        (A * parameterTripleConstant T.L E.RW δ B)) * Real.exp (16 * κ₁) := fun h ↦
    mul_le_mul_of_nonneg_right (h.trans (le_max_right _ _)) he
  refine ⟨h₁.mono (hle (le_max_left _ _)), h₂.mono ?_⟩
  rw [retainedTripleSetConstant, retainedAverageWeightLoss, ← hA, ← mul_assoc]
  exact hle (le_max_right _ _)

end ParameterFamilies

end CoreLean.WilsonLoop
