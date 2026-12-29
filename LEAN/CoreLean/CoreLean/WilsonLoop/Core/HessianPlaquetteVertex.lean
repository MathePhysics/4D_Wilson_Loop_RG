module

public import CoreLean.WilsonLoop.Core.HessianPlaquetteDeriv

/-!
# The vertex of first order of the level Hessian at `U = 1`

Core `def:hessian`; Supplement `S-eq:vertex-symbols`, `S-lem:naive-continuum`
("Trigonometric polynomials").  The level Hessian `b ↦ 𝐇(e^{ib})` is a bond-local stencil whose
coefficients are the operators `C_{kl}(e^{iβ})` of the plaquettes (`plaqHessOp`,
`levelHessianCoeff`).  To first order in the field `β` on the bonds of a plaquette, each of them
is a multiple of the bracket: in the direction `X` on the bond `m`,

`d/dt C_{kl}(e^{itX e_m})|_{t=0} = c_{klm} ⁅X, ·⁆`

(`fderiv_plaqHessOp_plaqExpChart_zero_single`), with the real numbers `c_{klm}`
(`plaqHessDerivCoeff`) read off the summand
`q(u; α, α') = tr(F' F) + tr(½ (F F' + F' F)(Re U_p - 1)) + i tr(C_p(α, α') Im U_p)`
of the quadratic form (`plaqHessForm`):

* the curvature `F = Ad(u₀) α₁ - α₃ - Ad(u₃) α₂ + α₀` (`plaqD1`) is twisted by the field on the
  bonds `0` and `3`, which gives `ε_k a_{ml} - ε_l a_{mk}`, with the orientations
  `ε = (1, 1, -1, -1)` of the bonds in the boundary of the plaquette (`plaqOrientation`) and the
  signs `a_{m j}` of the twists (`plaqTransportSign`);
* `Re U_p - 1` vanishes to second order;
* `Im U_p = ε_m X` to first order, and the symmetrised commutator form `C_p` of the exponents
  (`commPBil`) gives `½ ε_k ε_l ε_m σ(l, k)`, with the sign `σ` of the order `2 < 3 < 0 < 1` of
  `plaqPairs` (`plaqPairSign`).

Summed over the stencil, the vertex of first order of the level Hessian at the plane waves is
`s₁(p', p)_ν[X] = H(p', p)_ν ⊗ ⁅X, ·⁆`, with the matrix `H(p', p)_ν` on the components of the sum
over the plaquettes `p_{μμ'}`, `μ < μ'`, and their bonds `k`, `l`, `m` with `dir_m = ν` of
`e^{ip'·(o_l - o_k)} e^{ip·(o_m - o_k)} c_{klm}` into the entry `(dir_k, dir_l)`
(`levelHessianVertexMatrix`, `bondStencilVertexSymbol_levelHessianCoeff`).

## Main definitions

* `plaqOrientation`, `plaqTransportSign`, `plaqPairSign`: the signs of a plaquette.
* `plaqHessDerivCoeff k l m`: the coefficient `c_{klm}`.
* `levelHessianVertexMatrix p' p ν`: the matrix of the vertex of first order of the level Hessian.

## Main statements

* `plaqHessFormDeriv_single`: the derivative of the form `q` at `u = 1` on single bonds,
  `c_{klm} tr(w [a, v])`; `commPBil_single_single`: `C_p(p e_l, q e_k) = ½ σ(l, k) [p, q]`.
* `fderiv_plaqHessOp_plaqExpChart_zero_single`: `∂_{X e_m} C_{kl}(1) = c_{klm} ⁅X, ·⁆`, from the
  derivative of `q` along curves through `u = 1` (`HessianPlaquetteDeriv.lean`);
  `fderiv_plaqHessOp_plaqExpChart_zero_apply`: `D C_{kl}(1)[β] = Σ_m c_{klm} ⁅β_m, ·⁆`.
* `extendHom_fderiv_levelHessianCoeff_zero_single`: the derivatives of the coefficients of the
  stencil.
* `bondStencilVertexSymbol_levelHessianCoeff`: `s₁(p', p)_ν[X] = H(p', p)_ν ⊗ ⁅X, ·⁆`.

## Implementation notes

The coefficients `c_{klm}` were also checked numerically against the Lean definitions of
`plaqHessOp` (at random `X`, `Y` in `𝔲(2)` and `𝔲(3)`;
`~/git/YM/worklog/numerics/vector-vertex/lean_transcription_check.py`), and the matrix
`H(p', p)_ν` against the closed form of the vertex of the Feynman gauge family
(`~/git/YM/worklog/numerics/vector-vertex/`, `vcc-check1.py`, `vcc-check2.py`).

## References

* Core `def:hessian`, `eq:hessian-form`.
* Supplement `S-eq:vertex-symbols`, `S-lem:naive-continuum`.
-/

@[expose] public section

open Representation

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup

/-! ### The signs of a plaquette -/

section Signs

/-- **The orientations of the bonds of a plaquette** in its boundary, in the order of `plaqDir`:
`ε = (1, 1, -1, -1)`, the holonomy being `U(∂p) = u₀ u₁ u₂⁻¹ u₃⁻¹` (`plaqHol`). -/
def plaqOrientation : Fin 4 → ℝ := ![1, 1, -1, -1]

/-- **The twists of the curvature of a plaquette**: in the curvature
`F = Ad(u₀) α₁ - α₃ - Ad(u₃) α₂ + α₀` (`plaqD1`), the field on the bond `m` twists the value on
the bond `j` with the sign `a_{mj}`: `a₀₁ = 1` (`Ad(u₀)` on `α₁`), `a₃₂ = -1` (`-Ad(u₃)` on `α₂`),
and `0` otherwise. -/
def plaqTransportSign (m j : Fin 4) : ℝ :=
  if m = 0 ∧ j = 1 then 1 else if m = 3 ∧ j = 2 then -1 else 0

/-- **The sign of the order of the bonds in the commutator form**: `σ(l, k) = 1` if `(l, k)` is
one of the ordered pairs of `plaqPairs` (the order `2 < 3 < 0 < 1`), `-1` if `(k, l)` is, and `0`
if `l = k`. -/
def plaqPairSign (l k : Fin 4) : ℝ :=
  if (l, k) ∈ plaqPairs then 1 else if (k, l) ∈ plaqPairs then -1 else 0

/-- **The derivatives of the coefficients of the Hessian on a plaquette** at `U = 1`
(Core `def:hessian`, `eq:hessian-form`):
`c_{klm} = ε_k a_{ml} - ε_l a_{mk} + ½ ε_k ε_l ε_m σ(l, k)`, the coefficient of `⁅X, ·⁆` in the
derivative of `C_{kl}(e^{iβ})` in the direction `X` on the bond `m`
(`fderiv_plaqHessOp_plaqExpChart_zero_single`): the twists of the curvature
(`plaqTransportSign`) and the commutator term, against `Im U_p = ε_m X` to first order. -/
def plaqHessDerivCoeff (k l m : Fin 4) : ℝ :=
  plaqOrientation k * plaqTransportSign m l - plaqOrientation l * plaqTransportSign m k +
    plaqOrientation k * plaqOrientation l * plaqOrientation m * plaqPairSign l k / 2

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The curvature at `u = 1` of a value on one bond: `F(v e_l) = ε_l v`. -/
theorem plaqD1_one_single (l : Fin 4) (v : Mat) :
    plaqD1 1 (Pi.single l v) = (plaqOrientation l : ℂ) • v := by
  fin_cases l <;> simp [plaqOrientation]

/-- The exponents at `u = 1` of a value on one bond: `ε_l v` on the bond `l`. -/
theorem plaqExp_one_single (l : Fin 4) (v : Mat) :
    plaqExp 1 (Pi.single l v) = Pi.single l ((plaqOrientation l : ℂ) • v) := by
  funext j
  fin_cases l <;> fin_cases j <;> simp [plaqExp_one, plaqOrientation]

/-- **The derivative of the curvature on single bonds**: for the tangent `a` on the bond `m`,
`δF(v e_l) = a_{ml} [a, v]` (`plaqD1Deriv`, `plaqTransportSign`). -/
theorem plaqD1Deriv_single (m l : Fin 4) (a v : Mat) :
    plaqD1Deriv (Pi.single m a) (Pi.single l v) = (plaqTransportSign m l : ℂ) • brk a v := by
  fin_cases m <;> fin_cases l <;> simp [plaqD1Deriv, plaqTransportSign, brk]

/-- **The commutator form of two exponents on one bond each**:
`C_p(p e_l, q e_k) = ½ σ(l, k) [p, q]` (`commPBil`, `plaqPairSign`). -/
theorem commPBil_single_single (l k : Fin 4) (p q : Mat) :
    CoreLean.commPBil (Pi.single l p) (Pi.single k q) =
      ((plaqPairSign l k / 2 : ℝ) : ℂ) • brk p q := by
  fin_cases l <;> fin_cases k <;>
    simp [CoreLean.commPBil, plaqPairs, plaqPairSign, brk] <;> module

/-- **The derivative of the form of a plaquette at `u = 1` on single bonds** (Core `def:hessian`,
`eq:hessian-form`): for the tangent `a` on the bond `m` and the values `v` on the bond `l`, `w` on
the bond `k`, `plaqHessFormDeriv (a e_m) (v e_l) (w e_k) = c_{klm} tr(w [a, v])`
(`plaqHessDerivCoeff`): the twists of the curvatures give `ε_k a_{ml} - ε_l a_{mk}`, and the
commutator form against the derivative `ε_m a` of the holonomy gives `½ ε_k ε_l ε_m σ(l, k)`. -/
theorem plaqHessFormDeriv_single (k l m : Fin 4) (a v w : Mat) :
    plaqHessFormDeriv (Pi.single m a) (Pi.single l v) (Pi.single k w) =
      (plaqHessDerivCoeff k l m : ℂ) * ntr (w * brk a v) := by
  have h₁ : ntr (brk a w * v) = -ntr (w * brk a v) := by
    simp only [brk, sub_mul, mul_sub, ntr_sub, ← mul_assoc]
    rw [ntr_mul_comm (w * a) v, ntr_mul_comm (w * v) a, mul_assoc]
    ring
  have h₂ : ntr (brk v w * a) = ntr (w * brk a v) := by
    simp only [brk, sub_mul, mul_sub, ntr_sub, ← mul_assoc]
    rw [ntr_mul_comm (v * w) a, ntr_mul_comm (w * v) a, mul_assoc w, ntr_mul_comm w (a * v),
      mul_assoc]
  simp only [plaqHessFormDeriv, plaqD1_one_single, plaqExp_one_single, plaqD1Deriv_single,
    commPBil_single_single, brk_smul_left,
    brk_smul_right, Matrix.smul_mul, Matrix.mul_smul, ntr_add', ntr_smul, h₁, h₂,
    plaqHessDerivCoeff]
  push_cast
  ring

end Signs

/-! ### The derivatives of the coefficients -/

section Derivative

variable {N : ℕ} {G : GaugeGroup N} (hG : G.LieInput)

/-- **The derivative of the coefficients of the Hessian on a plaquette at `U = 1`** (Core
`def:hessian`, `eq:hessian-form`): in the direction `X` on the bond `m`,
`d/dt C_{kl}(e^{itX e_m})|_{t=0} = c_{klm} ⁅X, ·⁆` (`plaqHessOp`, `plaqExpChart`,
`plaqHessDerivCoeff`).  Against `w` on the bond `k` and `v` on the bond `l`, the derivative of
`Re q(e^{iβ}; v e_l, w e_k)` (`plaqHessForm`) has three parts: the twists `Ad(u₀)`, `Ad(u₃)` of the
curvatures, of derivative `i[X, ·]`; the term with `Re U_p - 1`, which vanishes to second order;
and the commutator term against `Im U_p = ε_m X + O(β²)`
(`inner_fderiv_plaqHessOp_plaqExpChart_zero_apply`, `plaqHessFormDeriv_single`).

The formula was also checked numerically against the Lean definitions (module docstring). -/
theorem fderiv_plaqHessOp_plaqExpChart_zero_single (k l m : Fin 4) (X Y : LieSpace hG) :
    fderiv ℝ (fun β ↦ plaqHessOp hG k l (plaqExpChart hG β)) 0 (Pi.single m X) Y =
      plaqHessDerivCoeff k l m • ⁅X, Y⁆ := by
  refine ext_inner_right ℝ fun Z ↦ ?_
  have hA : (fun j ↦ Complex.I • LieSpace.val ((Pi.single m X : Fin 4 → LieSpace hG) j)) =
      Pi.single m (Complex.I • LieSpace.val X) := by
    funext j
    exact Pi.apply_single (fun _ (Y : LieSpace hG) ↦ Complex.I • LieSpace.val Y)
      (fun _ ↦ by simp) m X j
  rw [inner_fderiv_plaqHessOp_plaqExpChart_zero_apply, hA, plaqHessFormDeriv_single,
    real_inner_smul_left, LieSpace.inner_eq_re_ntr, LieSpace.val_lie, Complex.re_ofReal_mul,
    brk_smul_left, ntr_mul_comm]
  rfl

/-- **The derivative of the coefficients of the Hessian on a plaquette at `U = 1`** (Core
`def:hessian`, `eq:hessian-form`): in the direction `β` of the field on the bonds of the
plaquette, `D C_{kl}(e^{i·})(0)[β] = Σ_m c_{klm} ⁅β_m, ·⁆`, by linearity from the directions on
single bonds (`fderiv_plaqHessOp_plaqExpChart_zero_single`). -/
theorem fderiv_plaqHessOp_plaqExpChart_zero_apply (k l : Fin 4) (β : Fin 4 → LieSpace hG)
    (Y : LieSpace hG) :
    fderiv ℝ (fun β ↦ plaqHessOp hG k l (plaqExpChart hG β)) 0 β Y =
      ∑ m, plaqHessDerivCoeff k l m • ⁅β m, Y⁆ := by
  conv_lhs => rw [← Finset.univ_sum_single β]
  simp only [map_sum, FunLike.coe_sum, Finset.sum_apply,
    fderiv_plaqHessOp_plaqExpChart_zero_single]

/-- The derivative of the coefficients of the Hessian on a plaquette at `U = 1`, as an operator:
`c_{klm} ad X`. -/
theorem fderiv_plaqHessOp_plaqExpChart_zero_single' (k l m : Fin 4) (X : LieSpace hG) :
    (fderiv ℝ (fun β ↦ plaqHessOp hG k l (plaqExpChart hG β)) 0 (Pi.single m X) :
      LieSpace hG →ₗ[ℝ] LieSpace hG) =
      plaqHessDerivCoeff k l m • LieAlgebra.ad ℝ (LieSpace hG) X :=
  LinearMap.ext fun Y ↦ fderiv_plaqHessOp_plaqExpChart_zero_single hG k l m X Y

/-- **The derivatives of the coefficients of the stencil of the Hessian at `0`** (Core
`def:hessian`), complexified: the coefficient `levelHessianCoeff` of the index `(μ, μ', k, l)`
depends only on the slots `(μ, μ', k, ·)`, and in the direction `X` on its slot `m` its
derivative is `c_{klm} ⁅X, ·⁆` (`fderiv_plaqHessOp_plaqExpChart_zero_single`). -/
theorem extendHom_fderiv_levelHessianCoeff_zero_single (μ μ' k l : Fin 4) (d' d : Fin 4 × Unit)
    (j : Fin 4 × Fin 4 × Fin 4 × Fin 4) (X : LieSpace hG) :
    (LieSpace.realForm hG).extendHom (LieSpace.realForm hG)
        (fderiv ℝ (levelHessianCoeff hG (μ, μ', k, l) d' d) 0 (Pi.single j X) :
          LieSpace hG →ₗ[ℝ] LieSpace hG) =
      if μ < μ' ∧ plaqDir μ μ' k = d'.1 ∧ plaqDir μ μ' l = d.1 ∧ (j.1, j.2.1, j.2.2.1) = (μ, μ', k)
      then (plaqHessDerivCoeff k l j.2.2.2 : ℂ) • extendAd hG X else 0 := by
  obtain ⟨ν, ν', k', m⟩ := j
  -- the slots of the plaquette, read off the field on all the slots
  set π : (Fin 4 × Fin 4 × Fin 4 × Fin 4 → LieSpace hG) →L[ℝ] (Fin 4 → LieSpace hG) :=
    ContinuousLinearMap.pi fun m ↦ ContinuousLinearMap.proj (μ, μ', k, m)
  have hπ : π (Pi.single (ν, ν', k', m) X) =
      if (ν, ν', k') = (μ, μ', k) then Pi.single m X else 0 := by
    funext m'
    by_cases h : (ν, ν', k') = (μ, μ', k)
    · simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      simp [π, Pi.single_apply]
    · simp only [π, ContinuousLinearMap.pi_apply, ContinuousLinearMap.proj_apply, h, ite_false,
        Pi.zero_apply]
      rw [Pi.single_apply, ite_eq_right_iff]
      intro h'
      exact absurd (by simp_all) h
  dsimp only [levelHessianCoeff]
  by_cases hc : μ < μ' ∧ plaqDir μ μ' k = d'.1 ∧ plaqDir μ μ' l = d.1
  · have hd : HasFDerivAt (fun β ↦ plaqHessOp hG k l (plaqExpChart hG fun m ↦ β (μ, μ', k, m)))
        ((fderiv ℝ (fun β ↦ plaqHessOp hG k l (plaqExpChart hG β)) 0).comp π) 0 :=
      HasFDerivAt.comp (x := (0 : Fin 4 × Fin 4 × Fin 4 × Fin 4 → LieSpace hG))
        (g := fun β ↦ plaqHessOp hG k l (plaqExpChart hG β))
        ((contDiffAt_plaqHessOp (n := 1) hG k l 0).differentiableAt one_ne_zero).hasFDerivAt
        π.hasFDerivAt
    simp only [ite_eq_left hc]
    rw [hd.fderiv, ContinuousLinearMap.comp_apply, hπ]
    by_cases hj : (ν, ν', k') = (μ, μ', k)
    · rw [ite_eq_left hj, fderiv_plaqHessOp_plaqExpChart_zero_single', map_smul,
        RealForm.extendHom_self, extendAd, RCLike.real_smul_eq_coe_smul (K := ℂ),
        ite_eq_left ⟨hc.1, hc.2.1, hc.2.2, hj⟩]
      rfl
    · rw [ite_eq_right hj, map_zero, ContinuousLinearMap.toLinearMap_zero, map_zero,
        ite_eq_right fun h ↦ hj h.2.2.2]
  · simp only [ite_eq_right hc]
    rw [ite_eq_right fun h ↦ hc ⟨h.1, h.2.1, h.2.2.1⟩, fderiv_const_apply, zero_apply,
      ContinuousLinearMap.toLinearMap_zero, map_zero]

end Derivative

/-! ### The vertex of first order -/

section Vertex

/-- **The matrix of the vertex of first order of the level Hessian at `U = 1`** (Supplement
`S-eq:vertex-symbols`; Core `def:hessian`): on the components `ρ, σ`, the sum over the plaquettes
`p_{μμ'}`, `μ < μ'`, and their bonds `k`, `l`, `m` with `dir_k = ρ`, `dir_l = σ`, `dir_m = ν`
(`plaqDir`) of `e^{ip'·(o_l - o_k)} e^{ip·(o_m - o_k)} c_{klm}` (`levelHessianShift`,
`levelHessianSlotOffset`, `plaqHessDerivCoeff`). -/
def levelHessianVertexMatrix (p' p : EuclideanSpace ℝ (Fin 4)) (ν : Fin 4) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun ρ σ ↦ ∑ μ, ∑ μ', if μ < μ' then ∑ k, ∑ l, ∑ m,
    if plaqDir μ μ' k = ρ ∧ plaqDir μ μ' l = σ ∧ plaqDir μ μ' m = ν then
      Complex.exp (Complex.I * ∑ i, (p' i * levelHessianShift (μ, μ', k, l) i : ℝ)) *
        Complex.exp (Complex.I * ∑ i, (p i * levelHessianSlotOffset (μ, μ', k, m) i : ℝ)) *
          (plaqHessDerivCoeff k l m : ℂ) else 0 else 0

variable {N : ℕ} {G : GaugeGroup N} (hG : G.LieInput)

/-- **The vertex of first order of the level Hessian at the plane waves** (Supplement
`S-eq:vertex-symbols`, `S-lem:naive-continuum`; Core `def:hessian`): the symbol of the vertices of
first order of the bond-local stencil of `b ↦ 𝐇(e^{ib})` (`bondStencilVertexSymbol`,
`levelHessianCoeff`) is `H(p', p)_ν ⊗ ⁅X, ·⁆`, with the matrix `levelHessianVertexMatrix` on the
components and `⁅X, ·⁆` on `𝔤^c` (`extendAd`). -/
theorem bondStencilVertexSymbol_levelHessianCoeff (p' p : EuclideanSpace ℝ (Fin 4)) (ν : Fin 4)
    (X : LieSpace hG) :
    bondStencilVertexSymbol (LieSpace.realForm hG) (LieSpace.realForm hG) levelHessianShift
        levelHessianSlotDir levelHessianSlotOffset (levelHessianCoeff hG) p' p ν X =
      cellOperator fun b a : Fin 4 × Unit ↦
        levelHessianVertexMatrix p' p ν b.1 a.1 • extendAd hG X := by
  rw [bondStencilVertexSymbol_eq]
  refine Eq.trans (b := cellOperator fun d' d ↦ ∑ r, ∑ j,
    (Complex.exp (Complex.I * ∑ i, (p' i * levelHessianShift r i : ℝ)) *
      ((Pi.single ν 1 : Fin 4 → ℂ) (levelHessianSlotDir j) *
        Complex.exp (Complex.I * ∑ i, (p i * levelHessianSlotOffset j i : ℝ)))) •
      (LieSpace.realForm hG).extendHom (LieSpace.realForm hG)
        (fderiv ℝ (levelHessianCoeff hG r d' d) 0 (Pi.single j X) :
          LieSpace hG →ₗ[ℝ] LieSpace hG)) ?_ (congrArg cellOperator (funext₂ fun b a ↦ ?_))
  · simp only [cellOperator_fun_sum, cellOperator_fun_smul]
  · simp only [Fintype.sum_prod_type, extendHom_fderiv_levelHessianCoeff_zero_single, smul_ite,
      smul_zero, Prod.mk.injEq, levelHessianVertexMatrix, Matrix.of_apply, Finset.sum_smul,
      ite_smul, zero_smul, ite_and, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      Finset.sum_ite_irrel, Finset.sum_const_zero]
    simp only [levelHessianSlotDir, Pi.single_apply, ite_mul, mul_ite, one_mul, zero_mul, mul_zero,
      ite_smul, zero_smul, smul_smul, mul_assoc]

end Vertex

end CoreLean.WilsonLoop
