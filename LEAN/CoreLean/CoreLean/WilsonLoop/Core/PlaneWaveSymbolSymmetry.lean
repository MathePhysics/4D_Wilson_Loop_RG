module

public import CoreLean.WilsonLoop.Core.BasePhaseSignedPerm
public import CoreLean.WilsonLoop.Core.LatticeSymmLinearPart
public import CoreLean.WilsonLoop.Core.PlaneWaveSymbol
public import CoreLean.WilsonLoop.Core.SignedPermLabels

/-!
# The symbols at the plane waves along the symmetries of the lattice

A symmetry `h : x ↦ R x + t` of the lattice `(ℤ/K)^4`, `R = (σ, ε)` its linear part
(`LatticeSymm.linearPart`), acts on the fields by `(hB)(b) = ε(b) B(h⁻¹ b)`
(`LatticeSymm.fieldEquiv`), a matrix acting on the bonds
(`LatticeSymm.fieldEquiv_eq_fieldMatrixMap`).  It maps the plane wave `c e^{ip·y}` of a label `q`
to a plane wave of the label `R q` (`SignedPerm.piLinearEquiv`), with the amplitude `ρ(R, p) c` up
to a phase, `ρ(R, p)` the signed permutation in the base phases (`basePhaseSignedPerm`) at the
momentum `p` of `q` (`LatticeSymm.map_mul_planeWaveMatrix`).  So the symbols at the plane waves
are covariant (`LatticeSymm.planeWaveSymbol_comp_fieldEquiv`):
`Π̂_{F ∘ h}(q) = ρ(R, p)^* Π̂_F(R q) ρ(R, p)`, and for a family of functions `F_q` with
`F_{Rq} ∘ h = F_q` near `0`, `Π̂_{F_{Rq}}(R q) = ρ(R, p) Π̂_{F_q}(q) ρ(R, p)^*`
(`LatticeSymm.planeWaveSymbol_eq_of_comp_fieldEquiv`).

This is the action of the lattice symmetries on the symbols at the momenta of the tori, by which
the symbol of a functional invariant under the symmetries is covariant (Supplement, the remark
after `S-lem:angular-coefficient`; Core `prop:polarisation`(ii) for the coefficients,
`polarisationCoeff_latticeSymm`).

## Main statements

* `LatticeSymm.site_eq_piLinearEquiv_add`: `h x = R x + t`.
* `LatticeSymm.fieldEquiv_eq_fieldMatrixMap`: the action on the fields is a matrix on the bonds.
* `LatticeSymm.map_mul_planeWaveMatrix`: `P_h W_q = W_{Rq} (ψ_{Rq}(-t) ρ(R, p_q))`.
* `LatticeSymm.planeWaveSymbol_comp_fieldEquiv`: `Π̂_{F ∘ h}(q) = ρ^* Π̂_F(R q) ρ`.
* `LatticeSymm.planeWaveSymbol_eq_of_comp_fieldEquiv`: the covariance of the symbols of a family
  with `F_{Rq} ∘ h = F_q`.
-/

@[expose] public section

open Filter Matrix
open scoped Topology

noncomputable section

namespace CoreLean.WilsonLoop

/-! ### The matrix of the plane waves -/

section PlaneWaveMatrix

variable {K : ℕ} [NeZero K]

theorem planeWaveMatrix_apply (q : Site K) (b : Fin 4 × Site K) (μ : Fin 4) :
    planeWaveMatrix q b μ = if b.1 = μ then planeWave q b.2 else 0 := by
  simp [planeWaveMatrix, planeWaveField, Pi.single_apply]

/-- The rows of `W_q M`: `(W_q M)_{(ν, y), μ} = e^{ip·y} M_{ν μ}`. -/
theorem planeWaveMatrix_mul_apply (q : Site K) (M : Matrix (Fin 4) (Fin 4) ℂ)
    (b : Fin 4 × Site K) (μ : Fin 4) :
    (planeWaveMatrix q * M) b μ = planeWave q b.2 * M b.1 μ := by
  rw [Matrix.mul_apply, Finset.sum_eq_single b.1 (fun ν _ hν ↦ by
    simp [planeWaveMatrix_apply, Ne.symm hν]) (by simp)]
  simp [planeWaveMatrix_apply]

end PlaneWaveMatrix

namespace LatticeSymm

variable {n : ℕ} (h : LatticeSymm n)

/-- **A symmetry of the lattice is its linear part followed by its shift**: `h x = R x + t`. -/
theorem site_eq_piLinearEquiv_add (x : Site n) :
    h.site x = h.linearPart.piLinearEquiv (ZMod n) (ZMod n) x + h.shift := by
  funext ν
  obtain ⟨μ, rfl⟩ := h.perm.surjective ν
  simp [eps_eq_signUnit, SignedPerm.piLinearEquiv_apply]

variable [NeZero n]

/-- **The matrix of a symmetry acting on the fields**: `P_{bc} = ε(b)` if `c = h⁻¹ b` and `0`
otherwise, so that `(hB)(b) = Σ_c P_{bc} B(c)` (`fieldEquiv_eq_fieldMatrixMap`). -/
def fieldMatrix : Matrix (Fin 4 × Site n) (Fin 4 × Site n) ℝ :=
  Matrix.of fun b c ↦ if c = h.preBond b then (h.bondSign b : ℝ) else 0

/-- **The action of a symmetry on the fields is a matrix acting on the bonds.** -/
theorem fieldEquiv_eq_fieldMatrixMap (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] :
    (h.fieldEquiv E : (Fin 4 × Site n → E) →L[ℝ] (Fin 4 × Site n → E)) =
      fieldMatrixMap E h.fieldMatrix :=
  permField_eq_fieldMatrixMap _ _

/-- The rows of `P_h X`: `(P_h X)_{b μ} = ε(b) X_{h⁻¹ b, μ}`. -/
theorem map_fieldMatrix_mul_apply {α : Type*} (X : Matrix (Fin 4 × Site n) α ℂ)
    (b : Fin 4 × Site n) (μ : α) :
    ((h.fieldMatrix.map (↑) : Matrix _ _ ℂ) * X) b μ = (h.bondSign b : ℝ) * X (h.preBond b) μ := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (h.preBond b) (fun c _ hc ↦ by
    simp [fieldMatrix, hc]) (by simp)]
  simp [fieldMatrix]

/-- **The plane waves of the label `R q` along a symmetry**: `ψ_{Rq}(h x) = ψ_q(x) ψ_{Rq}(t)`. -/
theorem planeWave_site (q x : Site n) :
    planeWave (h.linearPart.piLinearEquiv (ZMod n) (ZMod n) q) (h.site x) =
      planeWave q x * planeWave (h.linearPart.piLinearEquiv (ZMod n) (ZMod n) q) h.shift := by
  rw [site_eq_piLinearEquiv_add, AddChar.map_add_eq_mul, planeWave_piLinearEquiv]

/-- **A symmetry maps the plane waves of `q` to those of `R q`**: `P_h W_q = W_{Rq} M` with
`M = ψ_{Rq}(-t) ρ(R, p_q)`, `P_h` the matrix of the action on the fields
(`fieldEquiv_eq_fieldMatrixMap`) and `ρ(R, p_q)` the signed permutation in the base phases at the
momentum of `q`.  For `ε_μ = -1` the bond `(μ, x)` is mapped onto the reverse of the positive bond
`(σ μ, h(x + e_μ))`, which gives the phase `-e^{-ip_μ}` of `ρ(R, p_q)`. -/
theorem map_fieldMatrix_mul_planeWaveMatrix (q : Site n) :
    (h.fieldMatrix.map (↑) : Matrix _ _ ℂ) * planeWaveMatrix q =
      planeWaveMatrix (h.linearPart.piLinearEquiv (ZMod n) (ZMod n) q) *
        (planeWave (h.linearPart.piLinearEquiv (ZMod n) (ZMod n) q) (-h.shift) •
          basePhaseSignedPerm h.linearPart (torusMomentum q)) := by
  have hshift : planeWave (h.linearPart.piLinearEquiv (ZMod n) (ZMod n) q) h.shift *
      planeWave (h.linearPart.piLinearEquiv (ZMod n) (ZMod n) q) (-h.shift) = 1 := by
    rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
  ext b μ
  obtain ⟨a, rfl⟩ := h.bondPerm.surjective b
  rw [map_fieldMatrix_mul_apply, planeWaveMatrix_mul_apply, bondPerm_apply, preBond_imageBond,
    bondSign_imageBond, imageBond_fst, Matrix.smul_apply, basePhaseSignedPerm_apply,
    SignedPerm.toMatrix_apply, linearPart_perm]
  simp only [h.perm.injective.eq_iff, planeWaveMatrix_apply, linearPart_sign, smul_eq_mul]
  by_cases haμ : a.1 = μ
  · subst haμ
    simp only [ite_true]
    by_cases hs : h.sign a.1
    · simp only [imageBond, hs, ite_true, planeWave_site, h.dirSign_of_sign hs, signUnit,
        Units.val_one, Int.cast_one, sub_self, zero_mul, zero_div, Complex.ofReal_zero, mul_zero,
        Complex.exp_zero, mul_one, Complex.ofReal_one, one_mul]
      linear_combination -(planeWave q a.2) * hshift
    · simp only [imageBond, hs, Bool.false_eq_true, ite_false, planeWave_site,
        h.dirSign_of_not_sign (Bool.eq_false_iff.2 hs), signUnit, Units.val_neg, Units.val_one,
        Int.cast_neg, Int.cast_one, unit, AddChar.map_add_eq_mul, planeWave_single,
        momentum_eq_ofLp_torusMomentum]
      set e₁ := Complex.exp (Complex.I * ((torusMomentum q).ofLp a.1 : ℝ))
      set e₂ := Complex.exp (Complex.I * (((-1 - 1) * (torusMomentum q).ofLp a.1 / 2 : ℝ) : ℂ))
      have hexp : e₁ * e₂ = 1 := by
        rw [← Complex.exp_add, ← Complex.exp_zero]
        congr 1
        push_cast
        ring
      rw [Complex.ofReal_neg, Complex.ofReal_one]
      linear_combination (planeWave q a.2 * e₁ * e₂) * hshift + planeWave q a.2 * hexp
  · simp [haμ]

/-- **The symbol at a plane wave along a symmetry of the lattice**: `Π̂_{F ∘ h}(q) =
ρ(R, p_q)^* Π̂_F(R q) ρ(R, p_q)` for `F` of class `C²` at `0`, `R` the linear part of `h`; the
phase `ψ_{Rq}(-t)` of the shift drops out. -/
theorem planeWaveSymbol_comp_fieldEquiv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {F : (Fin 4 × Site n → E) → ℝ}
    (hF : ContDiffAt ℝ 2 F 0) (q : Site n) :
    planeWaveSymbol (F ∘ h.fieldEquiv E) q =
      (basePhaseSignedPerm h.linearPart (torusMomentum q))ᴴ *
        planeWaveSymbol F (h.linearPart.piLinearEquiv (ZMod n) (ZMod n) q) *
          basePhaseSignedPerm h.linearPart (torusMomentum q) := by
  have hc : star (planeWave (h.linearPart.piLinearEquiv (ZMod n) (ZMod n) q) (-h.shift)) *
      planeWave (h.linearPart.piLinearEquiv (ZMod n) (ZMod n) q) (-h.shift) = 1 := by
    rw [Complex.star_def, ← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul, neg_add_cancel,
      AddChar.map_zero_eq_one]
  have hF' : F ∘ h.fieldEquiv E = F ∘ fieldMatrixMap E h.fieldMatrix :=
    congrArg (F ∘ ·) (congrArg DFunLike.coe (h.fieldEquiv_eq_fieldMatrixMap E))
  rw [hF',
    planeWaveSymbol_comp_fieldMatrixMap_of_mul_eq hF (h.map_fieldMatrix_mul_planeWaveMatrix q),
    conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_comm,
    hc, one_smul]

/-- **The symbols of a family of functions carried into each other by a symmetry are covariant**:
if `F_{Rq} ∘ h = F_q` near `0`, then `Π̂_{F_{Rq}}(R q) = ρ(R, p_q) Π̂_{F_q}(q) ρ(R, p_q)^*`, for
`F_{Rq}` of class `C²` at `0`. -/
theorem planeWaveSymbol_eq_of_comp_fieldEquiv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {F F' : (Fin 4 × Site n → E) → ℝ}
    (hF' : ContDiffAt ℝ 2 F' 0) (hFF' : F' ∘ h.fieldEquiv E =ᶠ[𝓝 0] F) (q : Site n) :
    planeWaveSymbol F' (h.linearPart.piLinearEquiv (ZMod n) (ZMod n) q) =
      basePhaseSignedPerm h.linearPart (torusMomentum q) * planeWaveSymbol F q *
        (basePhaseSignedPerm h.linearPart (torusMomentum q))ᴴ := by
  rw [← planeWaveSymbol_congr hFF', h.planeWaveSymbol_comp_fieldEquiv hF']
  simp only [← Matrix.mul_assoc, basePhaseSignedPerm_mul_conjTranspose, Matrix.one_mul]
  simp only [Matrix.mul_assoc, basePhaseSignedPerm_mul_conjTranspose, Matrix.mul_one]

end LatticeSymm

end CoreLean.WilsonLoop
