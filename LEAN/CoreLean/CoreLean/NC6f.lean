module

public import CoreLean.NC6e

@[expose] public section

/-! # `lem:near-cancellation`, Step 6 (part 6): the identity at a bond

Proof of `lem:near-cancellation`, Step 6: "By (a), `D²𝔚(0)[η1_b, dλ] = 0` for every `η ∈ 𝔤^c`, so that with
`B̂ = B − dλ + N` the first term of `eq:near-cancellation-expansion` is `D²𝔚(0)[ξ1_b, B] + I_b + II_b`".

By Step 2 (`deriv_gauge`), `D𝔚(B)[ξ1_b] = D𝔚(B̂)[ξ̂1_b]`; with `B̂ = N + B − dλ`, `N = N^in + N^out`,
`ξ̂ = ξ + (ξ̂ − ξ)`, and `D²𝔚(0)[ξ̂1_b, dλ] = D²𝔚(0)[dλ, ξ̂1_b] = 0` (the symmetry of `D²𝔚(0)`, `iteratedFDeriv_perm`,
and (a)),
`D𝔚(B)[ξ1_b] − D²𝔚(0)[ξ1_b, B] = D²𝔚(0)[(ξ̂ − ξ)1_b, B] + D²𝔚(0)[ξ̂1_b, N^in] + D²𝔚(0)[ξ̂1_b, N^out]
  + ½D³𝔚(0)[ξ̂1_b, B̂, B̂] + R₄`, `R₄ = D𝔚(B̂)[ξ̂1_b] − D²𝔚(0)[ξ̂1_b, B̂] − ½D³𝔚(0)[ξ̂1_b, B̂, B̂]` (`bond_identity`).
* `D2_dl_zero`, `bond_identity`. -/

open Metric Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedNear

open NearCancellationR VanishingMoments

variable {N : ℕ} {G : GaugeGroup N} {hG : G.LieInput} {q : P} {R : ℝ} {Ed : Type*} [Fintype Ed] [DecidableEq Ed]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable (Γ : NCGraph q R Ed)

/-- **`D²𝔚(0)[a, dλ] = 0`** for every `a`, by (a) and the symmetry of `D²𝔚(0)`. -/
theorem D2_dl_zero {ι : Type*} [Fintype ι] {δ r CΦ Φ0 ϑ : ℝ} {Xs : ι → Set P} {Wf : ι → V hG Ed → ℂ}
    {Φx : ι → ℝ} (H : NCHyp hG Γ δ r CΦ Φ0 ϑ Xs Wf Φx) (hr : 0 < r) (lam : P → gc hG) (a : V hG Ed) :
    fderiv ℂ (fderiv ℂ (Wsum Wf)) 0 a (dl Γ lam) = 0 := by
  have h := iteratedFDeriv_perm (f := Wsum Wf) isOpen_ball (Wsum_analyticOnNhd Γ H) (x := 0)
    (mem_ball_self (by positivity)) ![dl Γ lam, a] (Equiv.swap 0 1)
  have e : (![dl Γ lam, a] ∘ Equiv.swap 0 1 : Fin 2 → V hG Ed) = ![a, dl Γ lam] := by
    funext i; fin_cases i <;> rfl
  rw [e, H.d2] at h
  rw [iteratedFDeriv_two_apply] at h
  simpa using h

/-- **The identity at a bond.** -/
theorem bond_identity {ι : Type*} [Fintype ι] {δ r CΦ Φ0 ϑ : ℝ} {Xs : ι → Set P} {Wf : ι → V hG Ed → ℂ}
    {Φx : ι → ℝ} (H : NCHyp hG Γ δ r CΦ Φ0 ϑ Xs Wf Φx) (hR : 2 ≤ R) (hr : 0 < r) (hr1 : r ≤ 1) {h α β : ℝ}
    {B : V hG Ed} (hB : DataBounds Γ h α β B) (hha : 0 ≤ h * α) (hsmall : 2 ^ 12 * R * (h * α) ≤ r)
    (b0 : BondQ q R) (hb0 : lpt b0.1.1 ∈ cube q R) (ξ : gc hG) :
    ∃ ξh : gc hG, (ξh : Mat) = xiHat (B (Γ.bond b0)) ξ ∧
      fderiv ℂ (Wsum Wf) B (Pi.single (Γ.bond b0) ξ) - fderiv ℂ (fderiv ℂ (Wsum Wf)) 0 (Pi.single (Γ.bond b0) ξ) B =
        fderiv ℂ (fderiv ℂ (Wsum Wf)) 0 (Pi.single (Γ.bond b0) (ξh - ξ)) B +
        fderiv ℂ (fderiv ℂ (Wsum Wf)) 0 (Pi.single (Γ.bond b0) ξh) (inPart Γ (Nfun Γ B b0.1.1)) +
        iteratedFDeriv ℂ 2 (Wsum Wf) 0 ![Pi.single (Γ.bond b0) ξh, outPart Γ (Nfun Γ B b0.1.1)] +
        iteratedFDeriv ℂ 3 (Wsum Wf) 0 ![Pi.single (Γ.bond b0) ξh, gaugeMap Γ (lamB Γ B b0.1.1) B,
          gaugeMap Γ (lamB Γ B b0.1.1) B] / 2 +
        (fderiv ℂ (Wsum Wf) (gaugeMap Γ (lamB Γ B b0.1.1) B) (Pi.single (Γ.bond b0) ξh) -
          iteratedFDeriv ℂ 2 (Wsum Wf) 0 ![Pi.single (Γ.bond b0) ξh, gaugeMap Γ (lamB Γ B b0.1.1) B] -
          iteratedFDeriv ℂ 3 (Wsum Wf) 0 ![Pi.single (Γ.bond b0) ξh, gaugeMap Γ (lamB Γ B b0.1.1) B,
            gaugeMap Γ (lamB Γ B b0.1.1) B] / 2) := by
  have hd := deriv_gauge Γ H hR hr hr1 hB hha hsmall hb0 b0 rfl ξ
  obtain ⟨ξh, hξh, hd'⟩ : ∃ ξh : gc hG, (ξh : Mat) = xiHat (B (Γ.bond b0)) ξ ∧
      fderiv ℂ (Wsum Wf) B (Pi.single (Γ.bond b0) ξ) =
        fderiv ℂ (Wsum Wf) (gaugeMap Γ (lamB Γ B b0.1.1) B) (Pi.single (Γ.bond b0) ξh) := ⟨_, rfl, hd⟩
  refine ⟨ξh, hξh, ?_⟩
  -- `D²𝔚(0)[ξ̂1_b, B̂]` in the bilinear form
  have h2 : iteratedFDeriv ℂ 2 (Wsum Wf) 0 ![Pi.single (Γ.bond b0) ξh, gaugeMap Γ (lamB Γ B b0.1.1) B] =
      fderiv ℂ (fderiv ℂ (Wsum Wf)) 0 (Pi.single (Γ.bond b0) ξh) (gaugeMap Γ (lamB Γ B b0.1.1) B) := by
    rw [iteratedFDeriv_two_apply]; rfl
  -- `B̂ = N^in + N^out + B − dλ`
  have hBh : gaugeMap Γ (lamB Γ B b0.1.1) B =
      inPart Γ (Nfun Γ B b0.1.1) + outPart Γ (Nfun Γ B b0.1.1) + B - dl Γ (lamB Γ B b0.1.1) := by
    rw [in_add_out]; unfold Nfun; abel
  have h3 : fderiv ℂ (fderiv ℂ (Wsum Wf)) 0 (Pi.single (Γ.bond b0) ξh) (gaugeMap Γ (lamB Γ B b0.1.1) B) =
      fderiv ℂ (fderiv ℂ (Wsum Wf)) 0 (Pi.single (Γ.bond b0) ξh) (inPart Γ (Nfun Γ B b0.1.1)) +
        fderiv ℂ (fderiv ℂ (Wsum Wf)) 0 (Pi.single (Γ.bond b0) ξh) (outPart Γ (Nfun Γ B b0.1.1)) +
        fderiv ℂ (fderiv ℂ (Wsum Wf)) 0 (Pi.single (Γ.bond b0) ξh) B := by
    rw [hBh, map_sub, map_add, map_add, D2_dl_zero Γ H hr, sub_zero]
  have h4 : fderiv ℂ (fderiv ℂ (Wsum Wf)) 0 (Pi.single (Γ.bond b0) ξh) B =
      fderiv ℂ (fderiv ℂ (Wsum Wf)) 0 (Pi.single (Γ.bond b0) ξ) B +
        fderiv ℂ (fderiv ℂ (Wsum Wf)) 0 (Pi.single (Γ.bond b0) (ξh - ξ)) B := by
    rw [← _root_.add_apply, ← map_add, ← Pi.single_add, add_sub_cancel]
  have h5 : iteratedFDeriv ℂ 2 (Wsum Wf) 0 ![Pi.single (Γ.bond b0) ξh, outPart Γ (Nfun Γ B b0.1.1)] =
      fderiv ℂ (fderiv ℂ (Wsum Wf)) 0 (Pi.single (Γ.bond b0) ξh) (outPart Γ (Nfun Γ B b0.1.1)) := by
    rw [iteratedFDeriv_two_apply]; rfl
  rw [hd', h5]
  linear_combination h2 + h3 + h4

end RetainedNear
end CoreLean

end
