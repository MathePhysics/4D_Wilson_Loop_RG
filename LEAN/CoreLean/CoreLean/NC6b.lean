module

public import CoreLean.NC6a

@[expose] public section

/-! # `lem:near-cancellation`, Step 6 (part 2): grouped polynomials and the function `N`

Proof of `lem:near-cancellation`, Step 6. A polynomial `Σ_j n^{α_j}c_j` with coefficients indexed by a finite set `J` is
`Σ_{α} n^α𝗊_α` with `𝗊_α = Σ_{α_j = α} c_j` (`poly_group`), and `Σ_α m_δ(α)‖𝗊_α‖ ≤ Σ_j m_δ(α_j)‖c_j‖`
(`poly_group_norm`); `n^0 = 1`, `n^{e_κ} = n_κ`, `n^{α+α'} = n^αn^{α'}` (`mono_zero`, `mono_single`, `mono_add`).

"Then `B̂ = B − dλ + N`": `N ≔ B̂ − B + dλ` (`Nfun`), which at a bond `c` of `Q` is `Φ(L_n, Δ(c))` with `n = c₋ − x`
(`Nfun_bond`, from `N_eq_Phi`), and is at most `328Rhα` at the other edges (`Nfun_out`: there `B = 0`,
`‖B̂‖ ≤ 256Rhα`, `‖dλ‖ ≤ 2·36Rhα`). A function `F` on the edges is split into its parts `F^in` on the bonds of `Q`
and `F^out` on the other edges (`inPart`, `outPart`, `in_add_out`).
* `mono_zero`, `mono_single`, `mono_add`, `qg`, `poly_group`, `poly_group_norm`, `qg_order`, `inPart`, `outPart`,
  `in_add_out`, `inPart_bond`, `inPart_out`, `outPart_bond`, `Nfun`, `Nfun_bond`, `Nfun_out`. -/

open Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedNear

open NearCancellationR VanishingMoments

lemma mono_zero (z : Z4) : mono 0 z = 1 := by simp [mono]

lemma mono_add (a a' : Fin 4 → ℕ) (z : Z4) : mono (a + a') z = mono a z * mono a' z := by
  simp only [mono, Pi.add_apply, pow_add, Finset.prod_mul_distrib]

lemma mono_single (κ : Fin 4) (z : Z4) : mono (Pi.single κ 1) z = z κ := by
  unfold mono
  rw [Finset.prod_eq_single κ (fun i _ hi => by rw [Pi.single_eq_of_ne hi, pow_zero]) (by simp)]
  simp

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The coefficient of `n^α` in `Σ_j n^{α_j}c_j`. -/
def qg {J : Type*} [Fintype J] (αf : J → (Fin 4 → ℕ)) (cf : J → Mat) (α : Fin 4 → ℕ) : Mat :=
  ∑ j, if αf j = α then cf j else 0

lemma poly_group {J : Type*} [Fintype J] (αf : J → (Fin 4 → ℕ)) (cf : J → Mat) (n : Z4) :
    ∑ α ∈ Finset.univ.image αf, mono α n • qg αf cf α = ∑ j, mono (αf j) n • cf j := by
  simp only [qg, Finset.smul_sum, smul_ite, smul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_image_of_mem _ (Finset.mem_univ j))]

lemma poly_group_norm {J : Type*} [Fintype J] (δ : ℝ) (αf : J → (Fin 4 → ℕ)) (cf : J → Mat) :
    ∑ α ∈ Finset.univ.image αf, momC δ α * ‖qg αf cf α‖ ≤ ∑ j, momC δ (αf j) * ‖cf j‖ := by
  calc ∑ α ∈ Finset.univ.image αf, momC δ α * ‖qg αf cf α‖ ≤
        ∑ α ∈ Finset.univ.image αf, ∑ j, (if αf j = α then momC δ α * ‖cf j‖ else 0) := by
        refine Finset.sum_le_sum fun α _ => ?_
        have e : ∑ j, (if αf j = α then momC δ α * ‖cf j‖ else 0) =
            momC δ α * ∑ j, ‖if αf j = α then cf j else 0‖ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          split_ifs <;> simp
        rw [e]
        simp only [qg]
        exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (momC_nonneg _ _)
    _ = ∑ j, momC δ (αf j) * ‖cf j‖ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_image_of_mem _ (Finset.mem_univ j))]

lemma qg_order {J : Type*} [Fintype J] {αf : J → (Fin 4 → ℕ)} (h : ∀ j, ∑ i, αf j i < 4) :
    ∀ α ∈ Finset.univ.image αf, ∑ i, α i < 4 := by
  intro α hα
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hα
  exact h j

variable {G : GaugeGroup N} {hG : G.LieInput} {q : P} {R : ℝ} {Ed : Type*}

variable (Γ : NCGraph q R Ed)

open Classical in
/-- The part of `F` on the bonds of `Q`. -/
def inPart (F : V hG Ed) : V hG Ed := fun c => if ∃ b, Γ.bond b = c then F c else 0

open Classical in
/-- The part of `F` on the other edges. -/
def outPart (F : V hG Ed) : V hG Ed := fun c => if ∃ b, Γ.bond b = c then 0 else F c

lemma in_add_out (F : V hG Ed) : inPart Γ F + outPart Γ F = F := by
  funext c
  simp only [inPart, outPart, Pi.add_apply]
  split_ifs <;> simp

lemma inPart_bond (F : V hG Ed) (b : BondQ q R) : inPart Γ F (Γ.bond b) = F (Γ.bond b) := by
  simp only [inPart]
  rw [ite_eq_left ⟨b, rfl⟩]

lemma inPart_out (F : V hG Ed) (c : Ed) (hc : ∀ b, Γ.bond b ≠ c) : inPart Γ F c = 0 := by
  simp only [inPart]
  rw [ite_eq_right fun ⟨b, hb⟩ => hc b hb]

lemma outPart_bond (F : V hG Ed) (b : BondQ q R) : outPart Γ F (Γ.bond b) = 0 := by
  simp only [outPart]
  rw [ite_eq_left ⟨b, rfl⟩]

/-- `N = B̂ − B + dλ`. -/
def Nfun (B : V hG Ed) (x : Z4) : V hG Ed := gaugeMap Γ (lamB Γ B x) B - B + dl Γ (lamB Γ B x)

/-- **`N` at the bonds of `Q`.** -/
theorem Nfun_bond (hR : 2 ≤ R) {h α β : ℝ} {B : V hG Ed} (hB : DataBounds Γ h α β B) (hha : 0 ≤ h * α)
    (hsmall : 2 ^ 12 * R * (h * α) ≤ 1) {x : Z4} (hx : lpt x ∈ cube q R) (c : BondQ q R) :
    ((Nfun Γ B x (Γ.bond c) : gc hG) : Mat) =
      Phi (Bz Γ B x c.1.2) (Lsum (fun κ => Bz Γ B x κ) (c.1.1 - x)) (Bz Γ B c.1.1 c.1.2 - Bz Γ B x c.1.2) := by
  have hn : InCube q (4 * R) (x + (c.1.1 - x), c.1.2) := by rw [add_sub_cancel]; exact c.2
  have e : Γ.bond ⟨(x + (c.1.1 - x), c.1.2), hn⟩ = Γ.bond c :=
    congrArg Γ.bond (Subtype.ext (Prod.ext (add_sub_cancel _ _) rfl))
  have h1 := N_eq_Phi Γ hR hB hha hsmall hx hn
  rw [e, add_sub_cancel] at h1
  rw [← h1]
  simp only [Nfun, Pi.add_apply, Pi.sub_apply, Submodule.coe_add, Submodule.coe_sub]

/-- **`N` at the other edges**: `‖N(c)‖ ≤ 328Rhα`. -/
theorem Nfun_out (hR : 2 ≤ R) {h α β : ℝ} {B : V hG Ed} (hB : DataBounds Γ h α β B) (hha : 0 ≤ h * α)
    (hsmall : 2 ^ 12 * R * (h * α) ≤ 1) {x : Z4} (hx : lpt x ∈ cube q R) (c : Ed) (hc : ∀ b, Γ.bond b ≠ c) :
    ‖((Nfun Γ B x c : gc hG) : Mat)‖ ≤ 328 * R * (h * α) := by
  have h1 := (hatB_norm Γ hR hB hha hsmall hx c).2
  have h2 := lamB_norm Γ hR hB hx (Γ.inside c).1
  have h3 := lamB_norm Γ hR hB hx (Γ.inside c).2
  have h0 : ((B c : gc hG) : Mat) = 0 := by rw [hB.out c hc]; rfl
  simp only [Nfun, dl, Pi.add_apply, Pi.sub_apply, Submodule.coe_add, Submodule.coe_sub, h0, sub_zero]
  refine (norm_add_le _ _).trans ?_
  have h4 := norm_sub_le ((lamB Γ B x (Γ.tgt c) : gc hG) : Mat) ((lamB Γ B x (Γ.src c) : gc hG) : Mat)
  linarith only [h1, h2, h3, h4]

end RetainedNear
end CoreLean

end
