module

public import CoreLean.WilsonLoop.FixedVolumeGap.FluxInvariance
public import CoreLean.WilsonLoop.FixedVolumeGap.SheetMul

/-!
# The lattice Bianchi identity, and the current of the lifted plaquettes

[FV] §4 (upstream's `drafts/FINITE_VOLUME_MASS_GAP.tex`, fv:226): "The transported Bianchi product
on a three-cell is one, so `j` vanishes there if all six plaquettes are unmarked."

The **lattice Bianchi identity** (`TorusField.plaq_bianchi`): in any gauge field, the six plaquettes
of a three-cell, transported to a common corner, multiply to `1`.  For directions `μ, ν, ρ` at `x`
(`P_{μν}(y) = U_μ(y) U_ν(y + e_μ) U_μ(y + e_ν)⁻¹ U_ν(y)⁻¹`),
`P_{μν}(x) = P_{μρ}(x) · g P_{νρ}(x + e_μ) g⁻¹ · U_ρ(x) P_{μν}(x + e_ρ) U_ρ(x)⁻¹
  · g' P_{μρ}(x + e_ν)⁻¹ g'⁻¹ · P_{νρ}(x)⁻¹`
with the transports `g = U_ρ(x) U_μ(x + e_ρ) U_ρ(x + e_μ)⁻¹` and
`g' = U_ρ(x) U_ν(x + e_ρ) U_ρ(x + e_ν)⁻¹`.  It holds in every group.

Applied to a lift `Ũ` of a field to the universal cover, with `Ũ(∂p) = z_p v_p` for `z_p ∈ Γ`
central and `v_p` on the sheet `V_δ`, the `Γ`-parts of the six faces give the coboundary
`(dz)(μνρ, x)` (`TorusCochain.coboundary_triple`), and the identity writes `ι (dz)(μνρ, x)` as a
product of six conjugates of elements of `V_δ` or their inverses.  This lies in `V_{36δ}`
(`UniversalCover.list_prod_mem_sheet`), which meets the kernel only in `1` for small `δ`: the
current `j = dz` vanishes on the three-cell
(`UniversalCover.exists_coboundary_eq_zero_of_mem_sheet`).

## Main statements

* `CoreLean.WilsonLoop.TorusField.plaq_bianchi`: the lattice Bianchi identity.
* `CoreLean.WilsonLoop.TorusCochain.coboundary_triple`: the coboundary of a `2`-cochain on a
  three-cell.
* `CoreLean.GaugeGroup.UniversalCover.exists_coboundary_eq_zero_of_mem_sheet`: for small `δ`, if
  the six lifted plaquettes of a three-cell lie on the sheets `z_p V_δ`, then `dz` vanishes on the
  cell.
-/

@[expose] public section

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {G : GaugeGroup N} {d : ℕ} {n : Fin d → ℕ}

local notation "e" => TorusSite.unit

/-- **The lattice Bianchi identity** ([FV] §4, fv:226: "the transported Bianchi product on a
three-cell is one"): the plaquette `P_{μν}(x)` is the product of the other five plaquettes of the
three-cell spanned by `μ, ν, ρ` at `x`, transported to `x`. -/
theorem TorusField.plaq_bianchi (V : TorusField G n) (μ ν ρ : Fin d) (x : TorusSite n) :
    V.plaq μ ν x = V.plaq μ ρ x *
      ((V ρ x * V μ (x + e ρ) * (V ρ (x + e μ))⁻¹) * V.plaq ν ρ (x + e μ) *
        (V ρ x * V μ (x + e ρ) * (V ρ (x + e μ))⁻¹)⁻¹) *
      (V ρ x * V.plaq μ ν (x + e ρ) * (V ρ x)⁻¹) *
      ((V ρ x * V ν (x + e ρ) * (V ρ (x + e ν))⁻¹) * (V.plaq μ ρ (x + e ν))⁻¹ *
        (V ρ x * V ν (x + e ρ) * (V ρ (x + e ν))⁻¹)⁻¹) *
      (V.plaq ν ρ x)⁻¹ := by
  simp only [plaq, add_right_comm x (e ρ), add_right_comm x (e ν) (e μ)]
  group

namespace TorusCochain

variable {A : Type*} [AddCommGroup A]

/-- The three-cell `{μ, ν, ρ}`, `μ < ν < ρ`, without its first direction. -/
theorem erase_triple_left {μ ν ρ : Fin d} (hμν : μ < ν) (hνρ : ν < ρ) :
    ({μ, ν, ρ} : Finset (Fin d)).erase μ = {ν, ρ} := by
  ext i
  simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
  grind

/-- The three-cell `{μ, ν, ρ}`, `μ < ν < ρ`, without its middle direction. -/
theorem erase_triple_mid {μ ν ρ : Fin d} (hμν : μ < ν) (hνρ : ν < ρ) :
    ({μ, ν, ρ} : Finset (Fin d)).erase ν = {μ, ρ} := by
  ext i
  simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
  grind

/-- The three-cell `{μ, ν, ρ}`, `μ < ν < ρ`, without its last direction. -/
theorem erase_triple_right {μ ν ρ : Fin d} (hμν : μ < ν) (hνρ : ν < ρ) :
    ({μ, ν, ρ} : Finset (Fin d)).erase ρ = {μ, ν} := by
  ext i
  simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
  grind

/-- **The coboundary of a `2`-cochain on a three-cell**: for `μ < ν < ρ`,
`(dz)(μνρ, x) = ∂_μ z_{νρ}(x) - ∂_ν z_{μρ}(x) + ∂_ρ z_{μν}(x)` with the forward differences
`∂_κ f(x) = f(x + e_κ) - f(x)`. -/
theorem coboundary_triple (z : TorusCochain A n) {μ ν ρ : Fin d} (hμν : μ < ν) (hνρ : ν < ρ)
    (x : TorusSite n) :
    coboundary z {μ, ν, ρ} x = (z {ν, ρ} (x + e μ) - z {ν, ρ} x) -
      (z {μ, ρ} (x + e ν) - z {μ, ρ} x) + (z {μ, ν} (x + e ρ) - z {μ, ν} x) := by
  have hμρ := hμν.trans hνρ
  have h₁ : ({μ, ν, ρ} : Finset (Fin d)).filter (· < μ) = ∅ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    grind
  have h₂ : ({μ, ν, ρ} : Finset (Fin d)).filter (· < ν) = {μ} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    grind
  have h₃ : ({μ, ν, ρ} : Finset (Fin d)).filter (· < ρ) = {μ, ν} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    grind
  rw [coboundary_apply, Finset.sum_insert (by simp [hμν.ne, hμρ.ne]),
    Finset.sum_pair hνρ.ne, faceSign, faceSign, faceSign, h₁, h₂, h₃,
    erase_triple_left hμν hνρ, erase_triple_mid hμν hνρ, erase_triple_right hμν hνρ,
    Finset.card_pair hμν.ne]
  simp only [Finset.card_empty, pow_zero, one_smul, Finset.card_singleton, pow_one, neg_smul,
    neg_one_sq]
  abel

end TorusCochain

end WilsonLoop

namespace GaugeGroup.UniversalCover

open WilsonLoop TorusCochain

variable {N : ℕ} {G : GaugeGroup N} (c : G.UniversalCover)

local notation "e" => TorusSite.unit

/-! ### Central factors -/

/-- Conjugation fixes the central factor `ι γ`. -/
theorem mul_ι_mul_mul_inv (γ : c.Γ) (g h : c.cover.carrier) :
    g * (c.ι γ * h) * g⁻¹ = c.ι γ * (g * h * g⁻¹) := by
  rw [← mul_assoc, ← c.ι_mul_comm γ g, mul_assoc, mul_assoc, mul_assoc]

theorem inv_ι_mul (γ : c.Γ) (h : c.cover.carrier) : (c.ι γ * h)⁻¹ = c.ι (-γ) * h⁻¹ := by
  rw [mul_inv_rev, ← c.ι_neg]
  exact (c.ι_mul_comm _ _).symm

theorem ι_mul_mul_ι_mul (γ γ' : c.Γ) (h h' : c.cover.carrier) :
    c.ι γ * h * (c.ι γ' * h') = c.ι (γ + γ') * (h * h') := by
  rw [c.ι_add, mul_assoc, ← mul_assoc h, ← c.ι_mul_comm γ' h, mul_assoc, mul_assoc]

/-! ### The current vanishes on three-cells with six unmarked faces -/

/-- **The current `j = dz` of the lifted plaquettes vanishes on a three-cell whose six lifted
plaquettes lie on the sheets `z_p V_δ`**, for small `δ` ([FV] §4, fv:226: "the transported
Bianchi product on a three-cell is one, so `j` vanishes there if all six plaquettes are
unmarked").  With `Ũ(∂p) = ι(z_p) v_p`, `v_p ∈ V_δ`, the Bianchi identity
(`TorusField.plaq_bianchi`) writes `ι((dz)(μνρ, x))` as a product of six conjugates of the `v_p`
or of their inverses (the factors `ι(z_p)` are central), which lies in `V_{36δ}`
(`list_prod_mem_sheet`); for small `δ` this meets the kernel only in `1`
(`exists_eq_zero_of_ι_mem_sheet`). -/
theorem exists_coboundary_eq_zero_of_mem_sheet :
    ∃ δ₀ > 0, ∀ δ ≤ δ₀, ∀ {d : ℕ} {n : Fin d → ℕ} (Ũ : TorusField c.cover n)
      (z : TorusCochain c.Γ n) {μ ν ρ : Fin d}, μ < ν → ν < ρ → ∀ x : TorusSite n,
      (∀ κ τ y, κ < τ → IsFace {κ, τ} y {μ, ν, ρ} x →
        (c.ι (z {κ, τ} y))⁻¹ * Ũ.plaq κ τ y ∈ c.sheet δ) →
      coboundary z {μ, ν, ρ} x = 0 := by
  obtain ⟨δ₀, hδ₀, h₀⟩ := c.exists_eq_zero_of_ι_mem_sheet
  refine ⟨δ₀ / 36, by positivity, fun δ hδ d n Ũ z μ ν ρ hμν hνρ x h ↦ ?_⟩
  have hμρ := hμν.trans hνρ
  -- the six faces
  have v₁ := h ν ρ (x + e μ) hνρ ⟨μ, by simp, (erase_triple_left hμν hνρ).symm, .inl rfl⟩
  have v₂ := h ν ρ x hνρ ⟨μ, by simp, (erase_triple_left hμν hνρ).symm, .inr rfl⟩
  have v₃ := h μ ρ (x + e ν) hμρ ⟨ν, by simp, (erase_triple_mid hμν hνρ).symm, .inl rfl⟩
  have v₄ := h μ ρ x hμρ ⟨ν, by simp, (erase_triple_mid hμν hνρ).symm, .inr rfl⟩
  have v₅ := h μ ν (x + e ρ) hμν ⟨ρ, by simp, (erase_triple_right hμν hνρ).symm, .inl rfl⟩
  have v₆ := h μ ν x hμν ⟨ρ, by simp, (erase_triple_right hμν hνρ).symm, .inr rfl⟩
  set g := Ũ ρ x * Ũ μ (x + e ρ) * (Ũ ρ (x + e μ))⁻¹
  set g' := Ũ ρ x * Ũ ν (x + e ρ) * (Ũ ρ (x + e ν))⁻¹
  -- `ι (dz)` is a product of six elements of `V_δ`
  have hprod : c.ι (coboundary z {μ, ν, ρ} x) =
      [(c.ι (z {μ, ν} x))⁻¹ * Ũ.plaq μ ν x, (c.ι (z {ν, ρ} x))⁻¹ * Ũ.plaq ν ρ x,
        g' * ((c.ι (z {μ, ρ} (x + e ν)))⁻¹ * Ũ.plaq μ ρ (x + e ν)) * g'⁻¹,
        Ũ ρ x * ((c.ι (z {μ, ν} (x + e ρ)))⁻¹ * Ũ.plaq μ ν (x + e ρ))⁻¹ * (Ũ ρ x)⁻¹,
        g * ((c.ι (z {ν, ρ} (x + e μ)))⁻¹ * Ũ.plaq ν ρ (x + e μ))⁻¹ * g⁻¹,
        ((c.ι (z {μ, ρ} x))⁻¹ * Ũ.plaq μ ρ x)⁻¹].prod := by
    simp only [List.prod_cons, List.prod_nil, mul_one, ← c.ι_neg, inv_ι_mul, mul_ι_mul_mul_inv,
      ι_mul_mul_ι_mul]
    rw [← mul_one (c.ι (coboundary z {μ, ν, ρ} x))]
    congr 1
    · rw [coboundary_triple z hμν hνρ]
      congr 1
      abel
    · rw [TorusField.plaq_bianchi Ũ μ ν ρ x]
      simp only [g, g']
      group
  refine h₀ (36 * δ) (by linarith) _ ?_
  rw [hprod]
  convert c.list_prod_mem_sheet (δ := δ) (List.cons_ne_nil _ _) ?_ using 2
  · norm_num
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro _ (rfl | rfl | rfl | rfl | rfl | rfl)
  exacts [v₆, v₂, c.mul_mul_inv_mem_sheet g' v₃, c.mul_mul_inv_mem_sheet _ (c.inv_mem_sheet v₅),
    c.mul_mul_inv_mem_sheet g (c.inv_mem_sheet v₁), c.inv_mem_sheet v₄]

end GaugeGroup.UniversalCover

end CoreLean
