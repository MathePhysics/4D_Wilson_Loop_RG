module

public import CoreLean.WilsonLoop.Core.PolarisationConstants
public import CoreLean.WilsonLoop.Core.PolarisationSum

/-!
# The second moments of a function on the pairs of bonds — `lem:cell-energy`, (P)

The polarisation of a function `F` of the unit fields which is invariant under the translations is a
kernel `Π_{μν}(x)`, with the second moments `∑_x Π_{μν}(x) x_κ x_λ` (`polarisationMoment`).  The sum
over the base points of one cell is not invariant, and the proof of Core `lem:cell-energy`
(`Continuum Limit Drafts/BALABAN_CORE.tex`) takes the sum over both bonds,

`M_{μν,κλ}(F) = ∑_{y,x} x_κ x_λ Π(⟨y, y + e_μ⟩, ⟨y + x, y + x + e_ν⟩)`.

This sum does not change if `F` is translated.  So the sums over the cells of a grid, which are
translates of each other, have equal moments, and each has the moment of the total divided by the
number of the cells.  This is how the proof uses (P).

## Main definitions

* `polarisationPairMoment F μ ν κ l`: the moment `M_{μν,κλ}(F)`.

## Main statements

* `polarisationPairMoment_translate`: a translate of `F` has the moments of `F`.
* `polarisationPairMoment_eq_of_translate`: for a function invariant under the translations it is
  the number of the sites times `polarisationMoment`.
* `IsPolarisationDecay.norm_polarisationPairMoment_le`: the bound for a decaying polarisation.
* `norm_polarisationPairMoment_le_of_translates`: the bound for one of the translates of a sum, by
  the moment of the total and the decay of the rest.

## References

* Core `lem:cell-energy`, the proof, (P) and "The moments".
-/

@[expose] public section

open Filter Finset
open scoped Topology

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {d n : ℕ} [NeZero n] {E W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- **The second moments on the pairs of bonds** (Core `lem:cell-energy`, the proof, "The moments"):
`M_{μν,κλ}(F) = ∑_{y,x} x_κ x_λ Π(⟨y, y + e_μ⟩, ⟨y + x, y + x + e_ν⟩)`, the coordinates of the
difference `x` of the sites in `(−n/2, n/2]`. -/
def polarisationPairMoment (F : (Fin d × (Fin d → ZMod n) → E) → W) (μ ν κ l : Fin d) : W :=
  ∑ y : Fin d → ZMod n, ∑ x : Fin d → ZMod n,
    (((x κ).valMinAbs : ℝ) * (x l).valMinAbs) • polarisationCoeff F (μ, y) (ν, y + x)

variable {F F' : (Fin d × (Fin d → ZMod n) → E) → W}

/-- The moments depend on the function near `0` only. -/
theorem polarisationPairMoment_congr (h : F =ᶠ[𝓝 0] F') :
    polarisationPairMoment F = polarisationPairMoment F' := by
  simp only [funext_iff, polarisationPairMoment, polarisationCoeff, polarisation_congr h,
    implies_true]

/-- The moments are additive on the functions of class `C²` at `0`. -/
theorem polarisationPairMoment_add (hF : ContDiffAt ℝ 2 F 0) (hF' : ContDiffAt ℝ 2 F' 0) :
    polarisationPairMoment (F + F') = polarisationPairMoment F + polarisationPairMoment F' := by
  funext μ ν κ l
  simp only [polarisationPairMoment, polarisationCoeff_add hF hF', smul_add, sum_add_distrib,
    Pi.add_apply]

/-- The moments of a finite sum of functions of class `C²` at `0`. -/
theorem polarisationPairMoment_sum {ι : Type*} (s : Finset ι)
    {f : ι → (Fin d × (Fin d → ZMod n) → E) → W} (hf : ∀ i ∈ s, ContDiffAt ℝ 2 (f i) 0)
    (μ ν κ l : Fin d) : polarisationPairMoment (fun B ↦ ∑ i ∈ s, f i B) μ ν κ l =
      ∑ i ∈ s, polarisationPairMoment (f i) μ ν κ l := by
  have key : ∀ b b', polarisationCoeff (fun B ↦ ∑ i ∈ s, f i B) b b' =
      ∑ i ∈ s, polarisationCoeff (f i) b b' := fun b b' ↦ by
    simp only [polarisationCoeff, polarisation_sum s hf, sum_apply]
    rw [sum_comm, smul_sum]
  simp only [polarisationPairMoment, key, smul_sum]
  rw [sum_comm (s := s)]
  exact sum_congr rfl fun y _ ↦ sum_comm

/-- **A translate of a function has the same moments** (Core `lem:cell-energy`, the proof, (P)): if
`F(τ_s B) = F'(B)` for `B` near `0`, `τ_s` the translation by `s`, then `M(F) = M(F')`. -/
theorem polarisationPairMoment_translate {s : Fin d → ZMod n}
    (h : F ∘ permField E (translateBond s) 1 =ᶠ[𝓝 0] F') :
    polarisationPairMoment F = polarisationPairMoment F' := by
  have key : ∀ b b', polarisationCoeff F (translateBond s b) (translateBond s b') =
      polarisationCoeff F' b b' := fun b b' ↦ by
    simp only [polarisationCoeff, ← polarisation_congr h, polarisation_comp_continuousLinearEquiv,
      permField_single, Pi.one_apply, Units.val_one, one_smul]
  funext μ ν κ l
  rw [polarisationPairMoment, ← Equiv.sum_comp (Equiv.addLeft s)]
  refine sum_congr rfl fun y _ ↦ sum_congr rfl fun x _ ↦ ?_
  rw [← key, translateBond_apply, translateBond_apply, Equiv.coe_addLeft, add_assoc]

/-- **The moments of a function invariant under the translations**: the number of the sites times
`∑_x Π_{μν}(x) x_κ x_λ` (`polarisationMoment`, Core `eq:polarisation-moments`). -/
theorem polarisationPairMoment_eq_of_translate
    (hF : ∀ a, F ∘ permField E (translateBond a) 1 =ᶠ[𝓝 0] F) (μ ν κ l : Fin d) :
    polarisationPairMoment F μ ν κ l = ((n : ℝ) ^ d) • polarisationMoment F μ ν κ l := by
  simp only [polarisationPairMoment, polarisationCoeff_translate hF, sum_const, card_univ,
    Fintype.card_fun, ZMod.card, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_pow]
  rfl

/-- **The moments of a function with a decaying polarisation** are at most `n^d C` times a number
which depends on the rate only. -/
theorem IsPolarisationDecay.norm_polarisationPairMoment_le {C δ : ℝ}
    (h : IsPolarisationDecay F C δ) (hδ : 0 < δ) (μ ν κ l : Fin d) :
    ‖polarisationPairMoment F μ ν κ l‖ ≤ (n : ℝ) ^ d * (C * expMoment d 2 δ) := by
  refine (norm_sum_le_of_le _ fun y _ ↦ norm_sum_valMinAbs_mul_valMinAbs_smul_le hδ
    (C := C) (K := fun x ↦ polarisationCoeff F (μ, y) (ν, y + x)) (fun x ↦ ?_) κ l).trans_eq ?_
  · simpa using h (μ, y) (ν, y + x)
  · simp [ZMod.card]

/-- **The moments of one of the translates of a sum** (Core `lem:cell-energy`, the proof, "The
moments", by (P)): let `F = ∑_a f_a + R` near `0`, with a function `F` invariant under the
translations, functions `f_a` which are translates of each other, and a rest whose polarisation is
at most `C e^{−δ|b₋ − b'₋|}`.  Then the moments of `f_a` are at most `n^d/#{a}` times those of `F`
and a multiple of `C`. -/
theorem norm_polarisationPairMoment_le_of_translates {ι : Type*} [Fintype ι]
    {f : ι → (Fin d × (Fin d → ZMod n) → E) → W} {R : (Fin d × (Fin d → ZMod n) → E) → W}
    (hf : ∀ i, ContDiffAt ℝ 2 (f i) 0) (hR : ContDiffAt ℝ 2 R 0)
    (hsum : ∀ᶠ B in 𝓝 0, F B = ∑ i, f i B + R B)
    (hF : ∀ a, F ∘ permField E (translateBond a) 1 =ᶠ[𝓝 0] F)
    (hff : ∀ i i', ∃ s, f i' ∘ permField E (translateBond s) 1 =ᶠ[𝓝 0] f i) {C δ : ℝ}
    (hdec : IsPolarisationDecay R C δ) (hδ : 0 < δ) (i : ι) (μ ν κ l : Fin d) :
    Fintype.card ι * ‖polarisationPairMoment (f i) μ ν κ l‖ ≤
      (n : ℝ) ^ d * (‖polarisationMoment F μ ν κ l‖ + C * expMoment d 2 δ) := by
  have hall : ∀ i', polarisationPairMoment (f i') = polarisationPairMoment (f i) := fun i' ↦
    let ⟨_, hs⟩ := hff i i'
    polarisationPairMoment_translate hs
  have h₁ : polarisationPairMoment F μ ν κ l =
      (Fintype.card ι : ℝ) • polarisationPairMoment (f i) μ ν κ l +
        polarisationPairMoment R μ ν κ l := by
    rw [polarisationPairMoment_congr (F' := (fun B ↦ ∑ i, f i B) + R) hsum,
      polarisationPairMoment_add (ContDiffAt.sum fun i _ ↦ hf i) hR, Pi.add_apply, Pi.add_apply,
      Pi.add_apply, Pi.add_apply, polarisationPairMoment_sum _ fun i _ ↦ hf i]
    simp [hall, ← Nat.cast_smul_eq_nsmul ℝ]
  rw [polarisationPairMoment_eq_of_translate hF] at h₁
  have h₂ := norm_sub_le (((n : ℝ) ^ d) • polarisationMoment F μ ν κ l)
    (polarisationPairMoment R μ ν κ l)
  rw [h₁, add_sub_cancel_right, ← h₁, norm_smul, norm_smul, Real.norm_natCast, norm_pow,
    Real.norm_natCast] at h₂
  rw [mul_add]
  exact h₂.trans (add_le_add_right (hdec.norm_polarisationPairMoment_le hδ μ ν κ l) _)

end WilsonLoop

end CoreLean
