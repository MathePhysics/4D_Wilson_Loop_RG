module

public import CoreLean.WilsonLoop.Core.CentreOuterRadii
public import CoreLean.WilsonLoop.Core.MembershipTwist

/-!
# The explicit conditions under a transformation whose form is bounded separately

Core, `lem:membership-twist`: the transform of a pair by `e^{iλ}` satisfies the explicit conditions over the same gauge field. The numbers of the plaquettes and of the second entry grow by a factor `1 + 2⁹m`, where `m` bounds `λ` and its differences, so that there `m` may be a small constant. The form
of the pair grows by a multiple of the form of the transformation. If this form is bounded in the radii, the transform satisfies the conditions with these radii.

## Main statements

* `explicitConditions_twist_of_form`: the conditions of the transform from the bounds of its form.

## References

* Core `lem:membership-twist`, `def:evaluation-pairs`.
-/

@[expose] public section

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceOperators RetainedSmallField RetainedVariational PairConcrete LatticePaths RetainedGauge

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}

/-- **The explicit conditions of a transform from the bounds of its form** (Core, `lem:membership-twist`(ii)): `m` bounds the function `λ` and its differences near the layers, and enters the numbers of the plaquettes and of the second entry as a factor only. -/
theorem explicitConditions_twist_of_form (hG : G.LieInput) (hComplex : G.carrier ≤ G.complexified) {X : Set (Tor (ellT S.L S.mT))} {h : ℕ} (hX : IsCubeUnion S (((2 * h + 1 : ℕ) : ℝ) * a0 S) X) (hN : 8 < SequenceAverages.N0 S) {βd : ℝ} (hβ0 : 0 ≤ βd) (hβ1 : βd ≤ 1)
    {Ω : ℕ → Set (Tor (ellT S.L S.mT))} (h0 : Ω 0 = Set.univ) {j : ℕ} (hjk : j ≤ S.k) (hanti : ∀ i < j, Ω (i + 1) ⊆ Ω i) {d d' ρ₀ ρ₁ : ℕ → ℝ} {CJ : ℝ} (hd0 : ∀ i, 0 ≤ d i) (hd1 : ∀ i, d i ≤ 1) (hρ₀ : ∀ i, 0 ≤ ρ₀ i) (hρ₁ : ∀ i, 0 ≤ ρ₁ i) (hρ : ∀ i, ρ₁ i ≤ 1 / 64) (hCJ : 0 < CJ)
    {Ub : Config N (SequenceAverages.N0 S)} {J : Form1 N (SequenceAverages.N0 S)} {U : Config N (SequenceAverages.N0 S)} {A' : Form1 N (SequenceAverages.N0 S)} {K : Form2 N (SequenceAverages.N0 S)} {ψ : Form0 N (SequenceAverages.N0 S)} {p : Form1 N (SequenceAverages.N0 S)}
    (hq : ExplicitConditions S G βd Ω j X d ρ₀ ρ₁ CJ Ub J U A' K ψ p) {l : Form0 N (SequenceAverages.N0 S)} (hl : ∀ x, l x ∈ G.lieC) {m : ℕ → ℝ} (hm0 : ∀ i, 0 ≤ m i) (hm : ∀ i, m i ≤ 1 / 2048) (hsize : TwistSize X Ω j U l m)
    (hd' : ∀ i ≤ j, (1 + 2 ^ 9 * m i) * (d i * ρ₀ i) ≤ d' i * ρ₀ i)
    (hsup : ∀ i x, InLayer S Ω j i x → ∀ μ, x ∈ bondsOf (fineSet S X) μ → sp S.L S.k i * ‖RetainedSmallField.movedForm S (twistForm Ub l) A' μ x‖ ≤ d' i * ρ₁ i)
    (hgrad : ∀ i x, InLayer S Ω j i x → ∀ μ ν, PlaqIn (fineSet S X) μ ν x → sp S.L S.k i ^ 2 * ‖Transports.gradU (aC S) U (RetainedSmallField.movedForm S (twistForm Ub l) A') (μ, ν) x‖ ≤ d' i * ρ₁ i) :
    ExplicitConditions S G βd Ω j X d' ρ₀ ρ₁ CJ (Ub.gauge (twistGauge l)) (fun μ x => Ad (twistGauge l x) (J μ x)) U (RetainedSmallField.movedForm S (twistForm Ub l) A')
      (fun μ ν x => Ad (twistGauge l x) (K μ ν x)) (fun x => Ad (twistGauge l x) (ψ x)) (twistRest U l J K ψ) := by
  have h₁ : ExplicitConditions S G βd Ω j X (fun _ => 1) (fun i => (1 + 2 ^ 9 * m i) * (d i * ρ₀ i)) (fun i => d i * ρ₁ i + 2 ^ 9 * m i) CJ (Ub.gauge (twistGauge l)) (fun μ x => Ad (twistGauge l x) (J μ x)) U
      (RetainedSmallField.movedForm S (twistForm Ub l) A') (fun μ ν x => Ad (twistGauge l x) (K μ ν x)) (fun x => Ad (twistGauge l x) (ψ x)) (twistRest U l J K ψ) :=
    explicitConditions_twist (S := S) (G := G) (X := X) (h := h) (βd := βd) (Ω := Ω) (j := j) (d := d) (ρ₀ := ρ₀) (ρ₁ := ρ₁) (CJ := CJ) (Ub := Ub) (J := J) (U := U) (A' := A') (K := K) (ψ := ψ) (p := p) (l := l) (m := m)
      hG hComplex hX hN hβ0 hβ1 h0 hjk hd0 hd1 hρ₀ hρ₁ hρ hCJ hq hl hm0 hm hsize
  -- the bounds of the form are replaced
  have h₂ : ExplicitConditions S G βd Ω j X (fun _ => 1) (fun i => (1 + 2 ^ 9 * m i) * (d i * ρ₀ i)) (fun i => d' i * ρ₁ i) CJ (Ub.gauge (twistGauge l)) (fun μ x => Ad (twistGauge l x) (J μ x)) U
      (RetainedSmallField.movedForm S (twistForm Ub l) A') (fun μ ν x => Ad (twistGauge l x) (K μ ν x)) (fun x => Ad (twistGauge l x) (ψ x)) (twistRest U l J K ψ) :=
    { h₁ with
      form_sup := fun i x hx μ hb => (hsup i x hx μ hb).trans_eq (one_mul _).symm
      form_grad := fun i x hx μ ν hP => (hgrad i x hx μ ν hP).trans_eq (one_mul _).symm }
  exact ExplicitConditions.mono_products (S := S) (G := G) (βd := βd) (Ω := Ω) (j := j) (X' := X) (X := X) (d' := fun _ => 1) (d := d') (ρ₀' := fun i => (1 + 2 ^ 9 * m i) * (d i * ρ₀ i)) (ρ₀ := ρ₀) (ρ₁' := fun i => d' i * ρ₁ i) (ρ₁ := ρ₁) (CJ := CJ)
    hβ0 h0 hanti Subset.rfl (fun i hi => (one_mul _).trans_le (hd' i hi)) (fun i _ => (one_mul _).le) hCJ.le h₂

end CoreLean.WilsonLoop

end
