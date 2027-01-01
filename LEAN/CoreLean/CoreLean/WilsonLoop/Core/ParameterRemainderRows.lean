module

public import CoreLean.WilsonLoop.Core.TwoRunRowRemainder

/-!
# Uniform remainder rows and the Lie algebra of the shifted correction

## Main definitions

* `ParameterFamilies.HasRemainderRows` states the uniform estimates at given constants.

## Main statements

* `ParameterFamilies.exists_remainder_rows_of_isDefinedAt` supplies the row estimates,
  Lie membership and the quadratic layer bound with common constants for both runs.
* `TwoRunStep.rowsOf_firstRemainderB_mem_lieC_iff` identifies the Lie condition on
  `Qᴬr₁(Tᴮ(X))` with the one on the corrected rows of run A.

## Implementation notes

Choose the cube threshold and the radius before the parameter families. At a parameter
of a step the rows of run B read in run A are Lie-valued. Thus once the equation
of run B holds, `TwoRunStep.shiftedLinearise_eq_remainder` reduces the Lie test to
the remainder at the moved average, to which the first result applies if that average
is small and Lie-valued.

## References

* Core `prop:parameter-field`, `eq:linearising-equation`.
* Supplement `lem:two-run-linearising`, `eq:shifted-argument`, `eq:two-run-linearising`,
  `eq:parameter-residual`.
-/

public section

namespace CoreLean

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal WalkFamilies

variable {N : ℕ}

/-- The row estimates for the averaging remainder in Supplement `lem:two-run-linearising`
hold on every smaller closed ball, with the same constants. -/
theorem WalkLocal.RetainedTripleSetRemainderRowBounds.mono {T : SeqDom}
    {U : Config N (SequenceAverages.N0 T)} {b : LBond T} {ε r C₂ C₃ C_Q C_K : ℝ}
    (h : RetainedTripleSetRemainderRowBounds U b r C₂ C₃ C_Q C_K) (hle : ε ≤ r) :
    RetainedTripleSetRemainderRowBounds U b ε C₂ C₃ C_Q C_K where
  local_value := h.local_value
  analytic_zero := h.analytic_zero
  analytic A t ht hte := h.analytic A t ht (hte.trans hle)
  value A t ht hte := h.value A t ht (hte.trans hle)
  derivative A B t m ht hte := h.derivative A B t m ht (hte.trans hle)
  derivative_single A t ht hte := h.derivative_single A t ht (hte.trans hle)
  quadratic_single := h.quadratic_single

namespace WilsonLoop

variable [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

namespace ParameterFamilies

/-- The two background sizes of Core `prop:parameter-field` can be made small
simultaneously for the row estimates of Supplement `lem:two-run-linearising`. -/
private theorem exists_cube_le_remainder_threshold {L d : ℝ} (hL : 0 < L) (hd : 0 < d) :
    ∃ c > (0 : ℝ), ∀ x ≤ c, x ≤ 1 / 512 ∧
      L ^ 2 * (10 * L ^ 2 * x) ≤ d ∧ L * (L ^ 2 * x) ≤ d := by
  refine ⟨min (1 / 512) (min (d / (L ^ 2 * (10 * L ^ 2))) (d / (L * L ^ 2))),
    by positivity, ?_⟩
  intro x hx
  obtain ⟨h₀, h⟩ := le_min_iff.mp hx
  obtain ⟨h₁, h₂⟩ := le_min_iff.mp h
  rw [le_div_iff₀' (by positivity), mul_assoc] at h₁ h₂
  exact ⟨h₀, h₁, h₂⟩

/-- The uniform remainder estimates used in Supplement `lem:two-run-linearising`.
For the cube threshold `c` of Core `prop:parameter-field`, these are the row bounds,
Lie membership and quadratic layer bound of Core `lem:constraint-remainder` at every
admissible point of every family with `T.L = L`, `3 ≤ T.mM` and `0 ≤ E.ccube ≤ c`. -/
@[expose] def HasRemainderRows (hG : G.LieInput) (L : ℕ) (c ε C₂ C₃ C_Q C_K : ℝ) : Prop :=
  ∀ {T : SeqDom} {m n : ℕ} {κ : ℝ} (E : ParameterFamilies T hG m n κ)
    (Yc : Set (Tor (ellT T.L T.mT))) (σ : Finset (Tor (ellT T.L T.mT)))
    (s : Tor (ellT T.L T.mT) → ℂ) (Φ : Quad T N),
    T.L = L → 3 ≤ T.mM → E.ccube ∈ Set.Icc (0 : ℝ) c → E.IsDefinedAt Yc σ s Φ →
    (∀ b : retainedTripleSetRows (S := T) (ZSigma E.hD m n Yc σ),
      RetainedTripleSetRemainderRowBounds Φ.U b.val ε C₂ C₃ C_Q C_K) ∧
    ∀ A : Form1 N (SequenceAverages.N0 T), A ∈ lieForms hG →
      (T.L : ℝ) * landauValueNorm (S := T) (fun _ ↦ 1) (-1) A ≤ ε →
      (∀ b : retainedTripleSetRows (S := T) (ZSigma E.hD m n Yc σ),
        retainedTripleSetRemainder (S := T) (ZSigma E.hD m n Yc σ) Φ.U A b ∈ G.lieC) ∧
      retainedTripleSetLayerNorm (S := T) (ZSigma E.hD m n Yc σ) (fun _ ↦ 1)
        (retainedTripleSetRemainder (S := T) (ZSigma E.hD m n Yc σ) Φ.U A) ≤
        C₂ * (T.L : ℝ) ^ 2 * landauValueNorm (S := T) (fun _ ↦ 1) (-1) A ^ 2

/-- Uniform input to Supplement `lem:two-run-linearising` from Core `prop:parameter-field`.
For `12 ≤ L`, the row bounds have common nonnegative constants at all admissible points
of families with `T.L = L`, `3 ≤ T.mM` and `0 ≤ E.ccube ≤ c`. At a step, `T.twelve_le_L`,
`T.termsA.three_le` and `T.termsB.three_le` supply the scale and block size bounds.
The upper bound `E.ccube ≤ c` is assumed here (expected from the choice of the cube
constant in Core `prop:parameter-field`). On the ball `L ‖A‖_{∞,(-1)} ≤ ε` of complex
Lie-valued forms the remainder takes values in the complexified Lie algebra and
satisfies the quadratic estimate. -/
theorem exists_remainder_rows_of_isDefinedAt (hG : G.LieInput)
    (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set Matˣ))
    (L : ℕ) (hL : 12 ≤ L) :
    ∃ c ε C₂ C₃ C_Q C_K : ℝ, 0 < c ∧ 0 < ε ∧ 0 ≤ C₂ ∧ 0 ≤ C₃ ∧ 0 ≤ C_Q ∧ 0 ≤ C_K ∧
      HasRemainderRows hG L c ε C₂ C₃ C_Q C_K := by
  have hL₃ : 3 ≤ L := by omega
  obtain ⟨d₁, ε₁, C₂, C₃, C_Q, C_K, hd₁, hε₁, h₂, h₃, hCQ, hCK, hrows⟩ :=
    retainedTripleSet_remainder_row_bounds G hGc hconn L hL₃
  obtain ⟨d₂, ε₂, hd₂, hε₂, hlie⟩ :=
    retainedTripleSet_remainder_lie G hGc hG hconn L hL₃
  obtain ⟨c, hc, hsmall⟩ := exists_cube_le_remainder_threshold
    (Nat.cast_pos.mpr (show 0 < L by omega)) (lt_min hd₁ hd₂)
  refine ⟨c, min ε₁ ε₂, C₂, C₃, C_Q, C_K, hc, lt_min hε₁ hε₂, h₂, h₃, hCQ, hCK, ?_⟩
  intro T m n κ E Yc σ s Φ hTL hm hcube hΦ
  subst L
  have h12 : 12 * (T.L : ℝ) ^ 2 ≤ ((T.L ^ T.mM : ℕ) : ℝ) := by
    exact_mod_cast (calc
      12 * T.L ^ 2 ≤ T.L * T.L ^ 2 := Nat.mul_le_mul_right _ hL
      _ = T.L ^ 3 := (pow_succ' T.L 2).symm
      _ ≤ T.L ^ T.mM := Nat.pow_le_pow_right T.Lpos hm)
  have hRM : 4 * T.L ≤ T.R * T.L ^ T.mM := calc
    4 * T.L ≤ 12 * T.L := Nat.mul_le_mul_right _ (by norm_num)
    _ ≤ T.R := E.hR
    _ ≤ T.R * T.L ^ T.mM := Nat.le_mul_of_pos_right _ (pow_pos T.Lpos _)
  obtain ⟨h₀, hc₁, hc₂⟩ := hsmall E.ccube hcube.2
  obtain ⟨hp₁, hp₂⟩ := le_min_iff.mp hc₁
  obtain ⟨hα₁, hα₂⟩ := le_min_iff.mp hc₂
  have hbg := triple_background E.hD E.hR h12 h₀ hΦ.adm False not_false
  have hα : 0 ≤ (T.L : ℝ) ^ 2 * E.ccube := mul_nonneg (sq_nonneg _) hcube.1
  have hp : 0 ≤ 10 * (T.L : ℝ) ^ 2 * E.ccube :=
    mul_nonneg (by positivity) hcube.1
  have hm₂ : 2 ≤ T.mM := by omega
  have hrow (b : retainedTripleSetRows (S := T) (ZSigma E.hD m n Yc σ)) :=
    (hrows T rfl hm₂ hRM _ Φ.U _ _ False hp hp₁ hα hα₁ hbg b).mono
      (min_le_left ε₁ ε₂)
  refine ⟨hrow, fun A hA hsize ↦ ⟨?_, ?_⟩⟩
  · exact hlie T rfl hm₂ hRM _ Φ.U _ _ False hp hp₂ hα hα₂ hbg A hA
      (hsize.trans (min_le_right _ _))
  · have hRM₂ : 2 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) := by
      exact_mod_cast (show 2 * T.L ≤ T.R * T.L ^ T.mM by omega)
    exact (retainedTripleSet_remainder_scaled_bounds (S := T) _ Φ.U h₂ h₃ hRM₂
      hrow A hsize).2.1

/-- The selected correction of Core `eq:linearising-equation` is Lie-valued on every
row, including when the defining choice defaults to zero. -/
theorem linearise_mem_lieC {hG : G.LieInput} {T : SeqDom} {m n : ℕ} {κ : ℝ}
    (E : ParameterFamilies T hG m n κ) (Yc : Set (Tor (ellT T.L T.mT)))
    (σ : Finset (Tor (ellT T.L T.mT))) (s : Tor (ellT T.L T.mT) → ℂ) (Φ : Quad T N)
    (X : Form1 N (SequenceAverages.N0 T)) (b : retainedTripleSetRows (ZSigma E.hD m n Yc σ)) :
    E.linearise Yc σ s Φ X b ∈ G.lieC := by
  unfold linearise
  split
  · rename_i h
    exact h.choose_spec.1 b
  · exact (G.lieCSubmodule hG).zero_mem

end ParameterFamilies

namespace TwoRunStep

variable {hG : G.LieInput} {ν : TwoRunNumbers} (T : TwoRunStep hG ν)
  (Yc : Set (Tor (ellT T.A.L T.A.mT))) (σ : Finset (Tor (ellT T.A.L T.A.mT)))
  (s : Tor (ellT T.A.L T.A.mT) → ℂ) (X : Form1 N (SequenceAverages.N0 T.shift.fine))

/-- In Supplement `eq:shifted-argument` the rows of `Qᴬr₁(Tᴮ(X))` are Lie-valued
exactly when the candidate `νᴮ - Qᴬr₁(Tᴮ(X))` of `eq:two-run-linearising` is.
This equivalence needs no smallness or fixed-point assumption on `X`. -/
theorem rowsOf_firstRemainderB_mem_lieC_iff (hs : T.IsParameter Yc σ s) :
    (∀ b, rowsOf (T.zA Yc σ) (Qseq T.A (fun _ ↦ True)
      (fun W : Matˣ ↦ LogM (W : Mat)) T.quadA.U (T.firstRemainderB Yc σ s X)) b ∈ G.lieC) ↔
    ∀ b, T.shiftedLinearise Yc σ s X b ∈ G.lieC := by
  refine forall_congr' fun b ↦ ?_
  rw [shiftedLinearise, Pi.sub_apply, T.rowsA_apply Yc σ s hs]
  exact ((G.lieCSubmodule hG).sub_mem_iff_right
    (T.famB.linearise_mem_lieC Yc σ s T.quadB X _)).symm

end TwoRunStep

end WilsonLoop

end CoreLean
