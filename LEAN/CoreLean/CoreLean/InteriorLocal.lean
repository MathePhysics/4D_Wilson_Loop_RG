module

public import CoreLean.RetainedRegularTerms
public import Mathlib.Analysis.Complex.Liouville

@[expose] public section

/-! # The dependence of the terms on the second entry

BALABAN_CORE.tex, the remark after `def:regular-terms`: a function which is holomorphic and bounded on a space
`𝔘^c_j(X; α₀, α₁)` does not depend on the second entry at the bonds of `X` which are not interior. The space restricts the
second entry only at the interior bonds and by `𝐉 ∈ 𝔤^c`, so that with two pairs which have the same configuration and the same
second entry at the interior bonds it contains the complex line through them, and Liouville's theorem applies.
* `line_mem`: the line lies in the space; `interior_local_of_holo`: the function agrees at the two pairs. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages RetainedVariational

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {S : SeqDom} {Q : PairSetting hG S} {j : ℕ}
  {X : Set (Tor (ellT S.L S.mT))} {a₀ a₁ g₀ : ℝ}

/-- The pair with the second entry `𝐉 + ζ(𝐉' - 𝐉)`. -/
def secondLine (q q' : PairOn (N := N) S X) (ζ : ℂ) : PairOn (N := N) S X := (q.1, fun b => q.2 b + ζ • (q'.2 b - q.2 b))

/-- **The line through two pairs which differ at the bonds which are not interior lies in the space.** -/
lemma line_mem {q q' : PairOn (N := N) S X} (hq : q ∈ pairSpace Q j X a₀ a₁ g₀) (hq' : q' ∈ pairSpace Q j X a₀ a₁ g₀)
    (h : ∀ b : XBonds S X, IsInteriorBond S (fineSet S X) b.val.1 b.val.2 → q.2 b = q'.2 b) (ζ : ℂ) :
    secondLine q q' ζ ∈ pairSpace Q j X a₀ a₁ g₀ := by
  obtain ⟨U, A', r⟩ := hq
  obtain ⟨U', A'', r'⟩ := hq'
  obtain ⟨h0, K, ψ, p, d⟩ := r.second_size
  refine ⟨U, A', { r with second_mem := fun b => ?_, second_size := ⟨h0, K, ψ, p, { d with eq := fun μ x hx => ?_ }⟩ }⟩
  · exact (G.lieCSubmodule hG).add_mem (r.second_mem b)
      ((G.lieCSubmodule hG).smul_mem ζ ((G.lieCSubmodule hG).sub_mem (r'.second_mem b) (r.second_mem b)))
  · refine Eq.trans ?_ (d.eq μ x hx)
    unfold formValue
    split_ifs with hb
    · show q.2 ⟨(μ, x), hb⟩ + ζ • (q'.2 ⟨(μ, x), hb⟩ - q.2 ⟨(μ, x), hb⟩) = _
      rw [h ⟨(μ, x), hb⟩ hx, sub_self, smul_zero, add_zero]
    · rfl

/-- **A holomorphic bounded function on the space does not depend on the second entry at the bonds which are not interior.** -/
theorem interior_local_of_holo {f : PairOn (N := N) S X → ℂ} (hf : HolomorphicOnPairs S G f (pairSpace₂ Q j X a₀ a₁))
    (hman : pairSpace₂ Q j X a₀ a₁ ⊆ PairManifold S G X) {B : ℝ} (hB : ∀ q ∈ pairSpace₂ Q j X a₀ a₁, ‖f q‖ ≤ B)
    {q q' : PairOn (N := N) S X} (hq : q ∈ pairSpace₂ Q j X a₀ a₁) (hq' : q' ∈ pairSpace₂ Q j X a₀ a₁) (h₁ : q.1 = q'.1)
    (h : ∀ b : XBonds S X, IsInteriorBond S (fineSet S X) b.val.1 b.val.2 → q.2 b = q'.2 b) : f q = f q' := by
  have hmem := line_mem hq hq' h
  obtain ⟨O, -, hO, hF⟩ := hf
  have hc : Differentiable ℂ fun ζ => pairCoords S (secondLine q q' ζ) := by
    have h1 : Differentiable ℂ fun ζ : ℂ => fun b : XBonds S X => q.2 b + ζ • (q'.2 b - q.2 b) :=
      differentiable_pi.2 fun b => (differentiable_const _).add (differentiable_id.smul_const _)
    exact (differentiable_const (fun b : XBonds S X => (q.1 b : Matrix (Fin N) (Fin N) ℂ))).prodMk h1
  have hd : Differentiable ℂ fun ζ => f (secondLine q q' ζ) := fun ζ => by
    obtain ⟨F, hFa, hFe⟩ := hF _ (hman (hmem ζ)) (hO _ (hmem ζ))
    refine (hFa.differentiableAt.comp ζ (hc ζ)).congr_of_eventuallyEq ?_
    filter_upwards [(hc ζ).continuousAt.eventually hFe] with ξ hξ
    exact hξ _ (hman (hmem ξ)) rfl
  have e := hd.apply_eq_apply_of_bounded
    (isBounded_iff_forall_norm_le.2 ⟨B, by rintro _ ⟨ζ, rfl⟩; exact hB _ (hmem ζ)⟩) 0 1
  have e0 : secondLine q q' 0 = q := Prod.ext rfl (funext fun b => by
    show q.2 b + (0 : ℂ) • _ = _
    rw [zero_smul, add_zero])
  have e1 : secondLine q q' 1 = q' := Prod.ext h₁ (funext fun b => by
    show q.2 b + (1 : ℂ) • (q'.2 b - q.2 b) = _
    rw [one_smul, add_sub_cancel])
  rwa [e0, e1] at e

end RetainedSmallField
end CoreLean
