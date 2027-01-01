module

public import CoreLean.WilsonLoop.Core.ParameterFamilyGradient
import CoreLean.RetainedTripleSetLinearisingJoint

/-!
# Analyticity of the linearising map on all forms

The gradient of Supplement `eq:gradient-representation` contains the derivative of the linearising
map `𝖣` at a form on the whole lattice.  The map `ParameterFamilies.linearise` is a choice, at each
form, of a solution of `ν = 𝖢(A' - Hν)` of norm at most `a₃`.  This file shows that the choice is
analytic in the ball of radius `a₃`, in all directions and not only in those supported in `Z(σ)`.

## Main statements

* `ParameterFamilies.linearise_eq_of_unique`: if `ν` is the only solution in the ball of radius
  `a₃`, then `𝖣` is `ν`; the uniqueness is a hypothesis.
* `ParameterFamilies.exists_analyticAt_eq_linearise`: on the `𝔤ᶜ`-valued forms of norm at most
  `a₃`, `𝖣` agrees with a function which is analytic on all forms and solves the linearising
  equation near each of them, and it is quadratically small.
* `ParameterFamilies.analyticAt_linearise_of_row_bounds`: `𝖣` is analytic at every form whose
  projection to `𝔤ᶜ` has norm less than `a₃`, with `‖𝖣(A')‖ ≤ 2κ‖A'‖²`.
* `ParameterFamilies.linearise_eq_remainder_unshift_of_row_bounds`: `𝖣(X) = 𝖢(T(X))` there.
* `ParameterFamilies.linearise_eq_of_row_bounds`: `𝖣(X)` is every small solution of the equation.

## Implementation notes

* Upstream's `WalkLocal.retainedTripleSet_linearising_joint_ambient` gives an analytic solution and
  its uniqueness in the ball of radius `a`, for every `a` below the radius of the contraction.  It
  is used at `a = a₃` itself: uniqueness in a smaller ball would not identify the choice, which is
  made in the ball of radius `a₃`.
* The bounds of the rows of `𝖢`, the values of `𝖢` in `𝔤ᶜ`, the bounds of the operators and the two
  conditions on `a₃` are hypotheses here.

## References

* Core `eq:linearising-equation`, `def:operator-triple`, `prop:triple-fixed-points`,
  `prop:parameter-field`.
* Supplement `prop:two-run-gradients`, `prop:two-run-parameter-fields`, `eq:parameter-residual`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop.ParameterFamilies

open Lattices SeqDom SequenceIndex WalkLocal WalkFamilies SequenceOperators

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {T : SeqDom} {m n : ℕ} {κ : ℝ}
  (E : ParameterFamilies T hG m n κ) (Yc : Set (Tor (ellT T.L T.mT)))
  (σ : Finset (Tor (ellT T.L T.mT))) (s : Tor (ellT T.L T.mT) → ℂ) (Φ : Quad T N)

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Form1 N (SequenceAverages.N0 T)
local notation "u[" A "]" => landauValueNorm (S := T) (fun _ ↦ 1) (-1) A

variable {E Yc σ s Φ}

/-- **The linearising map at a form with only one solution**: if `ν` is the only solution of
`ν = 𝖢(A' - Hν)` with values in `𝔤ᶜ` and `‖ν‖ ≤ a₃`, where `A'` is the projection of `X` to `𝔤ᶜ`,
then `𝖣(X) = ν` (Core `eq:linearising-equation`).  The uniqueness is assumed here (expected from
Core `prop:linearising-pair`). -/
theorem linearise_eq_of_unique {X : Fine}
    {ν : retainedTripleSetRows (S := T) (ZSigma E.hD m n Yc σ) → Mat} (hν : ∀ c, ν c ∈ G.lieC)
    (hle : retainedTripleSetLayerNorm (ZSigma E.hD m n Yc σ) (fun _ ↦ 1) ν ≤ E.a₃)
    (heq : ν = retainedTripleSetRemainder (ZSigma E.hD m n Yc σ) Φ.U
      ((retainedLieProjection hG X).val - ((E.operators Yc σ s Φ).H ν).val))
    (huniq : ∀ ν' : retainedTripleSetRows (S := T) (ZSigma E.hD m n Yc σ) → Mat,
      (∀ c, ν' c ∈ G.lieC) →
      retainedTripleSetLayerNorm (ZSigma E.hD m n Yc σ) (fun _ ↦ 1) ν' ≤ E.a₃ →
      ν' = retainedTripleSetRemainder (ZSigma E.hD m n Yc σ) Φ.U
        ((retainedLieProjection hG X).val - ((E.operators Yc σ s Φ).H ν').val) → ν' = ν) :
    E.linearise Yc σ s Φ X = ν := by
  have h : ∃ ν : retainedTripleSetRows (S := T) (ZSigma E.hD m n Yc σ) → Mat,
      (∀ c, ν c ∈ G.lieC) ∧
      retainedTripleSetLayerNorm (ZSigma E.hD m n Yc σ) (fun _ ↦ 1) ν ≤ E.a₃ ∧
      ν = retainedTripleSetRemainder (ZSigma E.hD m n Yc σ) Φ.U
        ((retainedLieProjection hG X).val - ((E.operators Yc σ s Φ).H ν).val) := ⟨ν, hν, hle, heq⟩
  rw [linearise, dite_eq_left h]
  exact huniq _ h.choose_spec.1 h.choose_spec.2.1 h.choose_spec.2.2

/-- The separation of the walk sequence gives `12L ≤ R M_w`. -/
theorem twelve_mul_L_le (E : ParameterFamilies T hG m n κ) :
    12 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) := by
  exact_mod_cast E.hR.trans (Nat.le_mul_of_pos_right _ (pow_pos T.Lpos _))

/-- The separation of the walk sequence gives `2L ≤ R M_w`. -/
theorem two_mul_L_le (E : ParameterFamilies T hG m n κ) :
    2 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) := by
  linarith [E.twelve_mul_L_le, Nat.cast_nonneg (α := ℝ) T.L]

variable {ε C₂ C₃ C_Q C_K β B θ : ℝ}

/-- **The linearising map agrees with a function analytic on all forms**, on the `𝔤ᶜ`-valued forms
of norm at most `a₃`, and there `‖𝖣(A')‖ ≤ 2κ‖A'‖²` with `κ = (C₂ + 1)L²` and
`𝖣(A') = 𝖢(A' - H(s)𝖣(A'))` (Core `eq:linearising-equation`, `prop:triple-fixed-points`).
The function solves the linearising equation near each form of norm at most `a₃`, in all directions,
with the lift `H` read through the projection of the data.  In the ball of radius `a₃` the only
solution with values in `𝔤ᶜ` is `𝖣(A')`.
Assumed here: the bounds of the rows of `𝖢` and its values in `𝔤ᶜ` on the ball `L‖A‖ ≤ ε`, the
bounds of the operators with parameters (expected from Core `prop:parameter-field`), and the two
conditions on the radius `a₃` of the families.
These hold for the radius and constants in the proof of `retained_triple_set`. The selection
`TwoRunStep.exists_twoRunNumbers` requires them for Supplement `lem:two-run-linearising`. -/
theorem exists_analyticAt_eq_linearise (hε : 0 < ε) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃) (hB : 1 ≤ B)
    (hθ : 0 ≤ θ)
    (hrow : ∀ b : retainedTripleSetRows (S := T) (ZSigma E.hD m n Yc σ),
      RetainedTripleSetRemainderRowBounds (S := T) Φ.U b.val ε C₂ C₃ C_Q C_K)
    (hop : RetainedTripleSetOperatorBounds hG (ZSigma E.hD m n Yc σ) Φ.U
      (E.operators Yc σ s Φ) β B θ)
    (hlie : ∀ A : Fine, A ∈ lieForms hG → (T.L : ℝ) * u[A] ≤ ε →
      ∀ b : retainedTripleSetRows (S := T) (ZSigma E.hD m n Yc σ),
        retainedTripleSetRemainder (S := T) (ZSigma E.hD m n Yc σ) Φ.U A b ∈ G.lieC)
    (ha : 0 ≤ E.a₃)
    (hrad : E.a₃ < retainedLinearisingRadius T.L ε ((C₂ + 1) * (T.L : ℝ) ^ 2)
      ((C₃ + 1) * (T.L : ℝ) ^ 2) (B * Real.sqrt N))
    (hsmall : 2 * ((C₂ + 1) * (T.L : ℝ) ^ 2) * E.a₃ ≤ 1) :
    ∃ D : Fine → retainedTripleSetRows (S := T) (ZSigma E.hD m n Yc σ) → Mat,
      (∀ A : Fine, u[A] ≤ E.a₃ → AnalyticAt ℂ D A ∧
        D =ᶠ[𝓝 A] fun X ↦ retainedTripleSetRemainder (S := T) (ZSigma E.hD m n Yc σ) Φ.U
          (X - retainedTripleSetLift hG _ (E.operators Yc σ s Φ) (D X))) ∧
      ∀ X : Fine, u[(retainedLieProjection (S := T) hG X).val] ≤ E.a₃ →
        E.linearise Yc σ s Φ X = D (retainedLieProjection (S := T) hG X).val ∧
        retainedTripleSetLayerNorm (S := T) (ZSigma E.hD m n Yc σ) (fun _ ↦ 1)
            (E.linearise Yc σ s Φ X) ≤
          2 * ((C₂ + 1) * (T.L : ℝ) ^ 2) * u[(retainedLieProjection (S := T) hG X).val] ^ 2 ∧
        E.linearise Yc σ s Φ X = retainedTripleSetRemainder (S := T) (ZSigma E.hD m n Yc σ) Φ.U
          ((retainedLieProjection (S := T) hG X).val -
            ((E.operators Yc σ s Φ).H (E.linearise Yc σ s Φ X)).val) ∧
        ∀ ν : retainedTripleSetRows (S := T) (ZSigma E.hD m n Yc σ) → Mat, (∀ c, ν c ∈ G.lieC) →
          retainedTripleSetLayerNorm (S := T) (ZSigma E.hD m n Yc σ) (fun _ ↦ 1) ν ≤ E.a₃ →
          ν = retainedTripleSetRemainder (S := T) (ZSigma E.hD m n Yc σ) Φ.U
            ((retainedLieProjection (S := T) hG X).val - ((E.operators Yc σ s Φ).H ν).val) →
          E.linearise Yc σ s Φ X = ν := by
  obtain ⟨D, hD⟩ := retainedTripleSet_linearising_joint_ambient (E := ℂ) hG (ZSigma E.hD m n Yc σ)
    (fun _ ↦ Φ.U) (fun _ ↦ E.operators Yc σ s Φ) 0 hε hC₂ hC₃ hB hθ E.two_mul_L_le
    (fun _ ↦ analyticAt_const) (.of_forall fun _ ↦ ⟨hrow, hop, hlie⟩)
    (fun A hA ↦ (retainedTripleSet_remainder_scaled_bounds _ Φ.U hC₂ hC₃ E.two_mul_L_le hrow A
      hA).1.comp_of_eq analyticAt_snd rfl) ha hrad hsmall
  refine ⟨fun A ↦ D (0, A),
    fun A hA ↦ ⟨(hD A hA).1.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl,
      ((Continuous.prodMk_right (0 : ℂ)).continuousAt.eventually (hD A hA).2.1).mono
        fun X hX ↦ hX.1⟩, fun X hX ↦ ?_⟩
  obtain ⟨-, hsol, hle, hquad, huniq⟩ := hD _ hX
  obtain ⟨heq, hmem⟩ := hsol.self_of_nhds
  have hXl := (retainedLieProjection (S := T) hG X).2
  have hDl := hmem hXl
  have hproj : piFun hG (retainedTripleSetRows (S := T) (ZSigma E.hD m n Yc σ))
      (D (0, (retainedLieProjection (S := T) hG X).val)) =
      D (0, (retainedLieProjection (S := T) hG X).val) :=
    funext fun b ↦ RelativeAverage.piProj_self hG (hDl b)
  have hlift : retainedTripleSetLift hG (ZSigma E.hD m n Yc σ) (E.operators Yc σ s Φ)
      (D (0, (retainedLieProjection (S := T) hG X).val)) =
      ((E.operators Yc σ s Φ).H (D (0, (retainedLieProjection (S := T) hG X).val))).val :=
    congrArg (fun ν ↦ ((E.operators Yc σ s Φ).H ν).val) hproj
  rw [hlift] at heq
  have hval := linearise_eq_of_unique hDl hle heq (huniq hXl)
  exact ⟨hval, hval ▸ hquad, hval ▸ heq, fun ν hν hνb hνe ↦
    hval.trans (huniq hXl ν hν hνb hνe).symm⟩

/-- **The linearising map is analytic on all forms** at every form `X` whose projection to `𝔤ᶜ` has
norm less than the radius `a₃` of the families, and `‖𝖣(X)‖ ≤ 2κ‖X‖²` there, with `κ = (C₂ + 1)L²`
and the norm of the projection (Core `eq:linearising-equation`, `prop:triple-fixed-points`).  This
is the analyticity used in the gradient of Supplement `prop:two-run-gradients` and in
`eq:parameter-residual`.  Assumed here: the bounds of the rows of `𝖢` and its values in `𝔤ᶜ` on the
ball `L‖A‖ ≤ ε`, the bounds of the operators with parameters (expected from Core
`prop:parameter-field`), and the two conditions on `a₃`.
These hold for the radius and constants in the proof of `retained_triple_set`. The selection
`TwoRunStep.exists_twoRunNumbers` requires them for Supplement `lem:two-run-linearising`. -/
theorem analyticAt_linearise_of_row_bounds (hε : 0 < ε) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃) (hB : 1 ≤ B)
    (hθ : 0 ≤ θ)
    (hrow : ∀ b : retainedTripleSetRows (S := T) (ZSigma E.hD m n Yc σ),
      RetainedTripleSetRemainderRowBounds (S := T) Φ.U b.val ε C₂ C₃ C_Q C_K)
    (hop : RetainedTripleSetOperatorBounds hG (ZSigma E.hD m n Yc σ) Φ.U
      (E.operators Yc σ s Φ) β B θ)
    (hlie : ∀ A : Fine, A ∈ lieForms hG → (T.L : ℝ) * u[A] ≤ ε →
      ∀ b : retainedTripleSetRows (S := T) (ZSigma E.hD m n Yc σ),
        retainedTripleSetRemainder (S := T) (ZSigma E.hD m n Yc σ) Φ.U A b ∈ G.lieC)
    (hrad : E.a₃ < retainedLinearisingRadius T.L ε ((C₂ + 1) * (T.L : ℝ) ^ 2)
      ((C₃ + 1) * (T.L : ℝ) ^ 2) (B * Real.sqrt N))
    (hsmall : 2 * ((C₂ + 1) * (T.L : ℝ) ^ 2) * E.a₃ ≤ 1) {X : Fine}
    (hX : u[(retainedLieProjection (S := T) hG X).val] < E.a₃) :
    AnalyticAt ℂ (E.linearise Yc σ s Φ) X ∧
    retainedTripleSetLayerNorm (S := T) (ZSigma E.hD m n Yc σ) (fun _ ↦ 1)
        (E.linearise Yc σ s Φ X) ≤
      2 * ((C₂ + 1) * (T.L : ℝ) ^ 2) * u[(retainedLieProjection (S := T) hG X).val] ^ 2 := by
  have ha : 0 ≤ E.a₃ := by
    rw [← retainedLinearisingFineScale_norm] at hX
    exact (norm_nonneg _).trans hX.le
  obtain ⟨D, hD, hval⟩ :=
    exists_analyticAt_eq_linearise hε hC₂ hC₃ hB hθ hrow hop hlie ha hrad hsmall
  let P : Fine →L[ℂ] Fine := (lieForms hG).subtypeL.comp (retainedLieProjection (S := T) hG)
  have hcont : Continuous fun Y : Fine ↦ u[P Y] := by
    simp_rw [← retainedLinearisingFineScale_norm]
    exact ((retainedLinearisingFineScale T).continuous.comp P.continuous).norm
  have hnear : ∀ᶠ Y in 𝓝 X, u[P Y] < E.a₃ := hcont.continuousAt.eventually_lt_const hX
  exact ⟨((hD _ hX.le).1.comp_of_eq (P.analyticAt X) rfl).congr
    (hnear.mono fun Y hY ↦ (hval Y hY.le).1.symm), (hval X hX.le).2.1⟩

/-- **The linearising equation on all forms with values in `𝔤ᶜ`**:
`𝖣(X) = 𝖢(X - H(s)𝖣(X)) = 𝖢(T(X))` for `‖X‖_{∞,(-1)} ≤ a₃`, with no condition on the support of `X`
(Core `eq:linearising-equation`, `def:operator-triple`).  For a form supported in `Z(σ)` see
`IsDefinedAt.linearise_eq_remainder_unshift`.  The hypotheses on the rows of `𝖢`, the operators and
the radius are those of `analyticAt_linearise_of_row_bounds`. -/
theorem linearise_eq_remainder_unshift_of_row_bounds (hε : 0 < ε) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃)
    (hB : 1 ≤ B) (hθ : 0 ≤ θ)
    (hrow : ∀ b : retainedTripleSetRows (S := T) (ZSigma E.hD m n Yc σ),
      RetainedTripleSetRemainderRowBounds (S := T) Φ.U b.val ε C₂ C₃ C_Q C_K)
    (hop : RetainedTripleSetOperatorBounds hG (ZSigma E.hD m n Yc σ) Φ.U
      (E.operators Yc σ s Φ) β B θ)
    (hlie : ∀ A : Fine, A ∈ lieForms hG → (T.L : ℝ) * u[A] ≤ ε →
      ∀ b : retainedTripleSetRows (S := T) (ZSigma E.hD m n Yc σ),
        retainedTripleSetRemainder (S := T) (ZSigma E.hD m n Yc σ) Φ.U A b ∈ G.lieC)
    (hrad : E.a₃ < retainedLinearisingRadius T.L ε ((C₂ + 1) * (T.L : ℝ) ^ 2)
      ((C₃ + 1) * (T.L : ℝ) ^ 2) (B * Real.sqrt N))
    (hsmall : 2 * ((C₂ + 1) * (T.L : ℝ) ^ 2) * E.a₃ ≤ 1) {X : Fine} (hXl : ∀ μ x, X μ x ∈ G.lieC)
    (hX : u[X] ≤ E.a₃) :
    E.linearise Yc σ s Φ X =
      retainedTripleSetRemainder (S := T) (ZSigma E.hD m n Yc σ) Φ.U (E.unshift Yc σ s Φ X) := by
  have ha : 0 ≤ E.a₃ := by
    rw [← retainedLinearisingFineScale_norm] at hX
    exact (norm_nonneg _).trans hX
  obtain ⟨D, -, hval⟩ :=
    exists_analyticAt_eq_linearise hε hC₂ hC₃ hB hθ hrow hop hlie ha hrad hsmall
  have h := hval X
  rw [retainedLieProjection_self (S := T) hG ⟨X, hXl⟩] at h
  exact (h hX).2.2.1

/-- **The solution of the linearising equation is unique on all forms with values in `𝔤ᶜ`** (Core
`eq:linearising-equation`, `prop:triple-fixed-points`): if `ν = 𝖢(X - H(s)ν)` with values in `𝔤ᶜ`
and `‖ν‖_{∞,(-1)} ≤ a₃`, and `‖X‖_{∞,(-1)} ≤ a₃`, then `𝖣(X) = ν`, with no condition on the support
of `X`.  For `X` supported in `Z(σ)` see `IsDefinedAt.linearise_add_H_eq`.  The hypotheses on the
rows of `𝖢`, the operators and the radius are those of `analyticAt_linearise_of_row_bounds`. -/
theorem linearise_eq_of_row_bounds (hε : 0 < ε) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃)
    (hB : 1 ≤ B) (hθ : 0 ≤ θ)
    (hrow : ∀ b : retainedTripleSetRows (S := T) (ZSigma E.hD m n Yc σ),
      RetainedTripleSetRemainderRowBounds (S := T) Φ.U b.val ε C₂ C₃ C_Q C_K)
    (hop : RetainedTripleSetOperatorBounds hG (ZSigma E.hD m n Yc σ) Φ.U
      (E.operators Yc σ s Φ) β B θ)
    (hlie : ∀ A : Fine, A ∈ lieForms hG → (T.L : ℝ) * u[A] ≤ ε →
      ∀ b : retainedTripleSetRows (S := T) (ZSigma E.hD m n Yc σ),
        retainedTripleSetRemainder (S := T) (ZSigma E.hD m n Yc σ) Φ.U A b ∈ G.lieC)
    (hrad : E.a₃ < retainedLinearisingRadius T.L ε ((C₂ + 1) * (T.L : ℝ) ^ 2)
      ((C₃ + 1) * (T.L : ℝ) ^ 2) (B * Real.sqrt N))
    (hsmall : 2 * ((C₂ + 1) * (T.L : ℝ) ^ 2) * E.a₃ ≤ 1) {X : Fine} (hXl : ∀ μ x, X μ x ∈ G.lieC)
    (hX : u[X] ≤ E.a₃) {ν : retainedTripleSetRows (S := T) (ZSigma E.hD m n Yc σ) → Mat}
    (hν : ∀ c, ν c ∈ G.lieC)
    (hνb : retainedTripleSetLayerNorm (S := T) (ZSigma E.hD m n Yc σ) (fun _ ↦ 1) ν ≤ E.a₃)
    (hνe : ν = retainedTripleSetRemainder (S := T) (ZSigma E.hD m n Yc σ) Φ.U
      (X - ((E.operators Yc σ s Φ).H ν).val)) :
    E.linearise Yc σ s Φ X = ν := by
  have ha : 0 ≤ E.a₃ := by
    rw [← retainedLinearisingFineScale_norm] at hX
    exact (norm_nonneg _).trans hX
  obtain ⟨D, -, hval⟩ :=
    exists_analyticAt_eq_linearise hε hC₂ hC₃ hB hθ hrow hop hlie ha hrad hsmall
  have h := hval X
  rw [retainedLieProjection_self (S := T) hG ⟨X, hXl⟩] at h
  exact (h hX).2.2.2 ν hν hνb hνe

end CoreLean.WilsonLoop.ParameterFamilies

end
