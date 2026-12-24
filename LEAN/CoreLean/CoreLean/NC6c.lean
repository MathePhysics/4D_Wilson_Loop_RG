module

public import CoreLean.NC6b

@[expose] public section

/-! # `lem:near-cancellation`, Step 6 (part 3): the term `D²𝔚(0)[η1_b, B]`

Proof of `lem:near-cancellation`, Step 6, the term `II_b`: "we write `B = dλ + ℓ + (Δ − ℓ)` on the bonds of `Q` [...]
`ℓ` is a polynomial of the degree one with coefficients at most `h²α`; and `‖Δ − ℓ‖ ≤ (1 + |n|₁)²h^{2+β}α`."

At a bond `c = c_n` of `Q` of the direction `ν`, `B(c) = Y_ν + Σ_κn_κD_κ(x) + (Δ(c) − ℓ(c))`: a polynomial of the
degree at most one in `n` (the constant term `Y_ν` included, whose zeroth moment vanishes as well; so the
decomposition of `dλ` into its parts on and off the bonds of `Q` is not needed), with coefficients at most `hα`, plus
a remainder at most `(1 + |n|₁)²h^{2+β}α` (`delta_ell_bound`). `moments_rem` gives
`|D²𝔚(0)[η1_b, B]| ≤ A‖η‖((e^{−δR} + ϑ)·4M¹_δhα + 4(1 + ϑ)h^{2+β}α·M_δ(2))`, `M¹_δ = m_δ(0) + Σ_κm_δ(e_κ)`
(`eta_B_bound`).
* `αB`, `Mc1`, `Mc1_nonneg`, `B_bond_coe`, `eta_B_bound`. -/

open Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedNear

open NearCancellationR VanishingMoments

/-- The multi-indices `0` and `e_κ`. -/
def αB : Option (Fin 4) → (Fin 4 → ℕ)
  | none => 0
  | some κ => Pi.single κ 1

/-- `M¹_δ = m_δ(0) + Σ_κm_δ(e_κ)`. -/
def Mc1 (δ : ℝ) : ℝ := ∑ j, momC δ (αB j)

lemma Mc1_nonneg (δ : ℝ) : 0 ≤ Mc1 δ := Finset.sum_nonneg fun _ _ => momC_nonneg _ _

variable {N : ℕ} {G : GaugeGroup N} {hG : G.LieInput} {q : P} {R : ℝ} {Ed : Type*} [Fintype Ed] [DecidableEq Ed]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable (Γ : NCGraph q R Ed)

omit [Fintype Ed] [DecidableEq Ed] in
/-- `B(c) = B_z(c₋, ν)` at a bond `c` of `Q`. -/
lemma B_bond_coe (B : V hG Ed) (c : BondQ q R) : ((B (Γ.bond c) : gc hG) : Mat) = Bz Γ B c.1.1 c.1.2 := by
  classical
  unfold Bz
  rw [dite_eq_left_of_eq_true (eq_true c.2)]
  rfl

/-- **The term `D²𝔚(0)[η1_b, B]`.** -/
theorem eta_B_bound (hR : 2 ≤ R) {δ A ϑ : ℝ} (hδ : 0 < δ) (hϑ : 0 ≤ ϑ) {ι : Type*} [Fintype ι]
    {Wf : ι → V hG Ed → ℂ} {K : Fin 4 → Fin 4 → Z4 → ℂ} (hKb : ∀ μ ν z, ‖K μ ν z‖ ≤ A * Real.exp (-δ * n1 z))
    (hKm : ∀ μ ν, VanMom (K μ ν) 4) {ε : BondQ q R → BondQ q R → ℂ} (b : BondQ q R) (hb : lpt b.1.1 ∈ cube q R)
    (hker : ∀ c : BondQ q R, (∀ X' Y' : gc hG,
      fderiv ℂ (fderiv ℂ (Wsum Wf)) 0 (Pi.single (Γ.bond b) X') (Pi.single (Γ.bond c) Y') =
        (K b.1.2 c.1.2 (c.1.1 - b.1.1) + ε b c) * ntr ((X' : Mat) * (Y' : Mat))) ∧
      ‖ε b c‖ ≤ ϑ * A * Real.exp (-δ * n1 (c.1.1 - b.1.1)))
    {h α β : ℝ} {B : V hG Ed} (hB : DataBounds Γ h α β B) (h0 : 0 < h) (h1 : h ≤ 1) (hα0 : 0 ≤ α) (η : gc hG) :
    ‖fderiv ℂ (fderiv ℂ (Wsum Wf)) 0 (Pi.single (Γ.bond b) η) B‖ ≤
      A * ‖(η : Mat)‖ * ((Real.exp (-δ * R) + ϑ) * (4 * Mc1 δ * (h * α)) +
        4 * (1 + ϑ) * (h ^ (2 + β) * α) * momP δ 2) := by
  have hR1 : 1 ≤ R := by linarith only [hR]
  have hha : 0 ≤ h * α := mul_nonneg h0.le hα0
  have hβα : 0 ≤ h ^ (2 + β) * α := mul_nonneg (Real.rpow_nonneg h0.le _) hα0
  -- the coefficients of the polynomial part
  let cB : Fin 4 → Option (Fin 4) → Mat := fun ν j => match j with
    | none => Bz Γ B b.1.1 ν
    | some κ => Dk Γ B ν κ b.1.1
  have hY : ∀ ν, ‖Bz Γ B b.1.1 ν‖ ≤ h * α := fun ν => hB.first _ ν (bond_x_inCube hR hb ν)
  have hD : ∀ ν κ, ‖Dk Γ B ν κ b.1.1‖ ≤ h ^ 2 * α := fun ν κ =>
    hB.diff1 _ ν κ (bond_x_inCube hR hb ν) (bond_xe_inCube hR hb κ ν)
  have hh2 : h ^ 2 * α ≤ h * α := by
    have := mul_le_mul_of_nonneg_right h1 hha
    have e : h ^ 2 * α = h * (h * α) := by ring
    linarith only [this, e]
  -- the transport of a bond `c` to `c_n`, `n = c₋ − x`
  have hn : ∀ c : BondQ q R, InCube q (4 * R) (b.1.1 + (c.1.1 - b.1.1), c.1.2) := fun c => by
    rw [add_sub_cancel]; exact c.2
  have key := moments_rem Γ hR1 hδ hϑ hKb hKm b hb hker (Finset.univ.image αB)
    (qg_order fun j => by cases j <;> simp [αB]) (fun ν => qg αB (cB ν)) hβα 2
    (fun c => Bz Γ B c.1.1 c.1.2 - Bz Γ B b.1.1 c.1.2 - ellSum Γ B c.1.2 b.1.1 (c.1.1 - b.1.1))
    (fun c => by
      have := delta_ell_bound Γ hR hB hb (hn c) hβα
      rw [add_sub_cancel] at this
      refine this.trans ?_
      rw [mul_comm]
      refine mul_le_mul_of_nonneg_left ?_ hβα
      have h0' := n1_nonneg (c.1.1 - b.1.1)
      exact pow_le_pow_left₀ h0' (by linarith only) 2)
    B hB.out (fun c => by
      rw [poly_group, Fintype.sum_option, B_bond_coe]
      simp only [αB, cB, mono_zero, one_smul, mono_single]
      have e : ∑ κ, ((c.1.1 - b.1.1) κ : ℝ) • Dk Γ B c.1.2 κ b.1.1 = ellSum Γ B c.1.2 b.1.1 (c.1.1 - b.1.1) := by
        unfold ellSum
        refine Finset.sum_congr rfl fun κ _ => ?_
        rw [← Complex.coe_smul]
        push_cast
        rfl
      rw [e]
      abel) η
  refine key.trans ?_
  have hpoly : ∑ ν, ∑ α ∈ Finset.univ.image αB, momC δ α * ‖qg αB (cB ν) α‖ ≤ 4 * Mc1 δ * (h * α) := by
    have hν : ∀ ν, ∑ α ∈ Finset.univ.image αB, momC δ α * ‖qg αB (cB ν) α‖ ≤ Mc1 δ * (h * α) := fun ν => by
      refine (poly_group_norm δ αB (cB ν)).trans ?_
      rw [Mc1, Finset.sum_mul]
      refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (momC_nonneg _ _)
      cases j with
      | none => exact hY ν
      | some κ => exact (hD ν κ).trans hh2
    calc _ ≤ ∑ _ν : Fin 4, Mc1 δ * (h * α) := Finset.sum_le_sum fun ν _ => hν ν
      _ = 4 * Mc1 δ * (h * α) := by simp; ring
  have hc : 0 ≤ A * ‖(η : Mat)‖ := mul_nonneg (Decay.nonneg (f := K b.1.2 b.1.2) (δ := δ) (hKb _ _)) (norm_nonneg _)
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) hc
  exact mul_le_mul_of_nonneg_left hpoly (add_nonneg (Real.exp_pos _).le hϑ)

end RetainedNear
end CoreLean

end
