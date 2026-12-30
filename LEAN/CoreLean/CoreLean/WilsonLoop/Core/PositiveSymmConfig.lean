module

public import CoreLean.WilsonLoop.Core.FormPullback

/-!
# Configurations moved by a symmetry which keeps the orientations

A translation or a permutation of the coordinates maps the positive bonds onto positive bonds, so that the configuration `h_*U`, `(h_*U)(b) = U(h⁻¹b)`, is `U` with its bonds relabelled (Core `def:grid-maps`(ii), (iii)).
Exponentials of fields and gauge transformations are moved in the same way.

* `LatticeSymm.act_inv_of_sign`: the values of `h_*U`.
* `LatticeSymm.act_inv_expMul_of_sign`: `h_*(e^{iaA}U) = e^{ia h_*A} h_*U`.
* `LatticeSymm.act_inv_gauge_of_sign`: `h_*(U^u) = (h_*U)^{u ∘ h⁻¹}`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

namespace LatticeSymm

variable {N n : ℕ} {h : LatticeSymm n}

/-- The values of the moved configuration, for a symmetry which keeps the orientations. -/
theorem act_inv_of_sign (hs : ∀ μ, h.sign μ = true) (U : Config N n) (μ : Fin 4) (x : Site n) :
    AverageHolo.act h⁻¹.bond U μ x = U (h.preBond (μ, x)).1 (h.preBond (μ, x)).2 := by
  have h1 := h⁻¹.act_bond_apply U (μ, x)
  rw [LatticeSymm.sign_inv, hs, imageBond_inv] at h1
  simpa using h1

/-- `h_*(e^{iaA}U) = e^{ia h_*A} h_*U` for a symmetry which keeps the orientations. -/
theorem act_inv_expMul_of_sign (hs : ∀ μ, h.sign μ = true) (a : ℂ) (A : Form1 N n) (U : Config N n) :
    AverageHolo.act h⁻¹.bond (expMul a A U) = expMul a (fun μ x ↦ A (h.preBond (μ, x)).1 (h.preBond (μ, x)).2) (AverageHolo.act h⁻¹.bond U) := by
  funext μ x
  rw [act_inv_of_sign hs, expMul, expMul, act_inv_of_sign hs]

/-- `h_*(U^u) = (h_*U)^{u ∘ h⁻¹}` for a symmetry which keeps the orientations. -/
theorem act_inv_gauge_of_sign (hs : ∀ μ, h.sign μ = true) (U : Config N n) (u : Site n → (Matrix (Fin N) (Fin N) ℂ)ˣ) :
    AverageHolo.act h⁻¹.bond (U.gauge u) = (AverageHolo.act h⁻¹.bond U).gauge fun x ↦ u (h.invSite x) := by
  funext μ x
  have h1 := h.invSite_snd (μ, x)
  have h2 := h.invSite_add_unit (μ, x)
  rw [if_pos (hs _)] at h1 h2
  rw [act_inv_of_sign hs, Config.gauge, Config.gauge, act_inv_of_sign hs]
  simp only [h1, h2, preBond_fst]

end LatticeSymm

end WilsonLoop

end CoreLean

end
