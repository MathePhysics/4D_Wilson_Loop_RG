module

public import CoreLean.NC6c

@[expose] public section

/-! # `lem:near-cancellation`, Step 6 (part 4): the term `D²𝔚(0)[ζ1_b, N^in]`

Proof of `lem:near-cancellation`, Step 6, the term `I_b`: "In `I_b` we split `N` into `𝗽_x` on the bonds of `Q`,
which Step 5 bounds by `C(C_Φ/r)²Φ⁰‖ξ‖ε_Rh²α²`; `ρ`, which `eq:near-cancellation-weighted` bounds by
`C(C_Φ/r)²Φ⁰‖ξ‖h^{3+β}α²`".

At a bond `c = c_n` of `Q` of the direction `ν`, `N(c) = 𝗽_x(n, ν) + ρ(c)` with
`𝗽_x(n, ν) = Σ_κn_κa_{νκ} + Σ_{κ,κ'}n_κn_κ'A_{νκκ'}`, `‖a‖, ‖A‖ ≤ 2^{18}h²α²` (`coeff_bounds`), and
`‖ρ(c)‖ ≤ 2^{24}(1 + |n|₁)³h·h^{2+β}α²` (`N_poly`). `moments_rem` gives, for `ζ ∈ 𝔤^c`,
`|D²𝔚(0)[ζ1_b, N^in]| ≤ A‖ζ‖((e^{−δR} + ϑ)·4M²_δ·2^{18}h²α² + 4(1 + ϑ)·2^{24}h·h^{2+β}α²·M_δ(3))`,
`M²_δ = Σ_κm_δ(e_κ) + Σ_{κ,κ'}m_δ(e_κ + e_κ')` (`zeta_Nin_bound`).
* `αN`, `Mc2`, `Mc2_nonneg`, `zeta_Nin_bound`. -/

open Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedNear

open NearCancellationR VanishingMoments

/-- The multi-indices `e_κ` and `e_κ + e_κ'`. -/
def αN : Fin 4 ⊕ (Fin 4 × Fin 4) → (Fin 4 → ℕ)
  | Sum.inl κ => Pi.single κ 1
  | Sum.inr p => Pi.single p.1 1 + Pi.single p.2 1

/-- `M²_δ = Σ_κm_δ(e_κ) + Σ_{κ,κ'}m_δ(e_κ + e_κ')`. -/
def Mc2 (δ : ℝ) : ℝ := ∑ j, momC δ (αN j)

lemma Mc2_nonneg (δ : ℝ) : 0 ≤ Mc2 δ := Finset.sum_nonneg fun _ _ => momC_nonneg _ _

lemma αN_order (j : Fin 4 ⊕ (Fin 4 × Fin 4)) : ∑ i, αN j i < 4 := by
  rcases j with κ | ⟨κ, κ'⟩
  · simp [αN]
  · simp only [αN, Pi.add_apply, Finset.sum_add_distrib]
    simp

variable {N : ℕ} {G : GaugeGroup N} {hG : G.LieInput} {q : P} {R : ℝ} {Ed : Type*} [Fintype Ed] [DecidableEq Ed]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable (Γ : NCGraph q R Ed)

/-- **The term `D²𝔚(0)[ζ1_b, N^in]`.** -/
theorem zeta_Nin_bound (hR : 2 ≤ R) {δ A ϑ : ℝ} (hδ : 0 < δ) (hϑ : 0 ≤ ϑ) {ι : Type*} [Fintype ι]
    {Wf : ι → V hG Ed → ℂ} {K : Fin 4 → Fin 4 → Z4 → ℂ} (hKb : ∀ μ ν z, ‖K μ ν z‖ ≤ A * Real.exp (-δ * n1 z))
    (hKm : ∀ μ ν, VanMom (K μ ν) 4) {ε : BondQ q R → BondQ q R → ℂ} (b : BondQ q R) (hb : lpt b.1.1 ∈ cube q R)
    (hker : ∀ c : BondQ q R, (∀ X' Y' : gc hG,
      fderiv ℂ (fderiv ℂ (Wsum Wf)) 0 (Pi.single (Γ.bond b) X') (Pi.single (Γ.bond c) Y') =
        (K b.1.2 c.1.2 (c.1.1 - b.1.1) + ε b c) * ntr ((X' : Mat) * (Y' : Mat))) ∧
      ‖ε b c‖ ≤ ϑ * A * Real.exp (-δ * n1 (c.1.1 - b.1.1)))
    {h α β : ℝ} {B : V hG Ed} (hB : DataBounds Γ h α β B) (h0 : 0 < h) (h1 : h ≤ 1) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hβ1 : β ≤ 1) (hsmall : 2 ^ 12 * R * (h * α) ≤ 1) (ζ : gc hG) :
    ‖fderiv ℂ (fderiv ℂ (Wsum Wf)) 0 (Pi.single (Γ.bond b) ζ) (inPart Γ (Nfun Γ B b.1.1))‖ ≤
      A * ‖(ζ : Mat)‖ * ((Real.exp (-δ * R) + ϑ) * (4 * Mc2 δ * (2 ^ 18 * (h ^ 2 * α ^ 2))) +
        4 * (1 + ϑ) * (2 ^ 24 * (h * h ^ (2 + β) * α ^ 2)) * momP δ 3) := by
  have hR1 : 1 ≤ R := by linarith only [hR]
  have hha : 0 ≤ h * α := mul_nonneg h0.le hα0
  set x := b.1.1 with hxdef
  -- the coefficients of `𝗽_x(·, ν)`
  let cN : Fin 4 → Fin 4 ⊕ (Fin 4 × Fin 4) → Mat := fun ν j => match j with
    | Sum.inl κ => fderiv ℂ (Rf (Bz Γ B x ν)) 0 (Bz Γ B x κ) + Gd (Bz Γ B x ν) 0 (Dk Γ B ν κ x)
    | Sum.inr p => coeffA1 (Bz Γ B x ν) (Bz Γ B x p.1) (Bz Γ B x p.2) +
        coeffA2 (Bz Γ B x ν) (Bz Γ B x p.1) (Dk Γ B ν p.2 x)
  -- the polynomial `𝗽_x(n, ν)` in the form of `N_poly`
  let pN : Fin 4 → Z4 → Mat := fun ν n =>
    ∑ κ, ((n κ : ℤ) : ℂ) • (fderiv ℂ (Rf (Bz Γ B x ν)) 0 (Bz Γ B x κ) + Gd (Bz Γ B x ν) 0 (Dk Γ B ν κ x)) +
      ∑ κ, ∑ κ', (((n κ : ℤ) : ℂ) * ((n κ' : ℤ) : ℂ)) •
        (coeffA1 (Bz Γ B x ν) (Bz Γ B x κ) (Bz Γ B x κ') + coeffA2 (Bz Γ B x ν) (Bz Γ B x κ) (Dk Γ B ν κ' x))
  have hpoly : ∀ ν n, ∑ j, mono (αN j) n • cN ν j = pN ν n := fun ν n => by
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp only [αN, cN, pN, mono_single, mono_add, ← Complex.coe_smul, Complex.ofReal_mul, Complex.ofReal_intCast]
  have hn : ∀ c : BondQ q R, InCube q (4 * R) (x + (c.1.1 - x), c.1.2) := fun c => by
    rw [add_sub_cancel]; exact c.2
  have key := moments_rem Γ hR1 hδ hϑ hKb hKm b hb hker (Finset.univ.image αN) (qg_order αN_order)
    (fun ν => qg αN (cN ν)) (by positivity : (0 : ℝ) ≤ 2 ^ 24 * (h * h ^ (2 + β) * α ^ 2)) 3
    (fun c => Phi (Bz Γ B x c.1.2) (Lsum (fun κ => Bz Γ B x κ) (c.1.1 - x)) (Bz Γ B c.1.1 c.1.2 - Bz Γ B x c.1.2) -
      pN c.1.2 (c.1.1 - x))
    (fun c => by
      have := N_poly Γ hR hB h0 h1 hα0 hα1 hβ1 hsmall hb (hn c)
      rw [add_sub_cancel] at this
      refine this.trans_eq ?_
      ring)
    (inPart Γ (Nfun Γ B x)) (fun c hc => inPart_out Γ _ c hc)
    (fun c => by
      rw [inPart_bond, Nfun_bond Γ hR hB hha hsmall hb, poly_group, hpoly]
      abel) ζ
  refine key.trans ?_
  have hcf := coeff_bounds Γ hR hB h0 h1 hα0 hα1 hsmall hb
  have hc18 : ∀ ν j, ‖cN ν j‖ ≤ 2 ^ 18 * (h ^ 2 * α ^ 2) := fun ν j => by
    rcases j with κ | ⟨κ, κ'⟩
    · have := (hcf ν).1 κ
      have hp : (0 : ℝ) ≤ h ^ 2 * α ^ 2 := by positivity
      exact this.trans (by linarith only [hp])
    · exact (hcf ν).2 κ κ'
  have hsum : ∑ ν, ∑ α ∈ Finset.univ.image αN, momC δ α * ‖qg αN (cN ν) α‖ ≤
      4 * Mc2 δ * (2 ^ 18 * (h ^ 2 * α ^ 2)) := by
    have hν : ∀ ν, ∑ α ∈ Finset.univ.image αN, momC δ α * ‖qg αN (cN ν) α‖ ≤ Mc2 δ * (2 ^ 18 * (h ^ 2 * α ^ 2)) :=
      fun ν => by
        refine (poly_group_norm δ αN (cN ν)).trans ?_
        rw [Mc2, Finset.sum_mul]
        exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hc18 ν j) (momC_nonneg _ _)
    calc _ ≤ ∑ _ν : Fin 4, Mc2 δ * (2 ^ 18 * (h ^ 2 * α ^ 2)) := Finset.sum_le_sum fun ν _ => hν ν
      _ = 4 * Mc2 δ * (2 ^ 18 * (h ^ 2 * α ^ 2)) := by simp; ring
  have hc : 0 ≤ A * ‖(ζ : Mat)‖ := mul_nonneg (Decay.nonneg (f := K b.1.2 b.1.2) (δ := δ) (hKb _ _)) (norm_nonneg _)
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) hc
  exact mul_le_mul_of_nonneg_left hsum (add_nonneg (Real.exp_pos _).le hϑ)

end RetainedNear
end CoreLean

end
