module

public import CoreLean.WilsonLoop.Core.BoxStencilSymbol
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.CommutingClosed

/-!
# The twisted differences of a cell and the Poincaré lemma off the periods

Supplement `S-sec:symbols`, "Cosets": "the kernel of `h` on `(ran D)^⊥` consists of harmonic
`1`-forms, which are constant".  On the fibres at a momentum `p`, read on the boxes
`{0, …, s - 1}^d` of side `s` (`Core/BoxStencilSymbol.lean`), the shift by `v ∈ ℤ^d` is twisted by
the phase of the boxes crossed: `(S_v w)(t) = e^{ip·⌊(t + v)/s⌋} w((t + v) mod s)` (`boxShift`).
The twisted shifts form a representation of `ℤ^d` (`boxShift_add`, `boxShift_zero`), with
`S_{s k} = e^{ip·k}` (`boxShift_zsmul`).  The twisted differences
`∂_μ = a⁻¹ (S_{e_μ} - 1)` (`boxDiff`) therefore commute (`commute_boxDiff`), and since
`S_{e_μ}^s = e^{ip_μ}`, `∂_μ` is invertible when `e^{ip_μ} ≠ 1` (`isUnit_boxDiff`), with the
inverse `a (e^{ip_μ} - 1)⁻¹ Σ_{k < s} S_{e_μ}^k`.

The gradient symbol `boxGradientSymbol` is `ω ↦ (∂_μ ω)_μ` (`boxGradientSymbol_apply_eq_boxDiff`);
the curvature symbol is `(c w)_{μν} = ∂_μ w_ν - ∂_ν w_μ` (`boxCurvatureSymbol`), and `c ∘ d = 0`
(`boxCurvatureSymbol_comp_boxGradientSymbol`).  **Off the periods the twisted complex is exact in
degree one**: if some `e^{ip_μ} ≠ 1`, i.e. `p ∉ 2πℤ^d`, a twisted `1`-form `w` with `c w = 0` is a
twisted gradient, `w = d ω` with `ω = ∂_μ⁻¹ w_μ`
(`exists_boxGradientSymbol_eq_of_boxCurvatureSymbol_eq_zero`,
`Module.End.exists_forall_apply_eq_of_isUnit`), and `ker c = ran d`
(`ker_boxCurvatureSymbol_eq_range_boxGradientSymbol`).  At the periods it is not: there the
constant functions are in the kernel of `d`, and the constant `1`-forms in that of `c`, without
being gradients.

## Main definitions

* `boxShift s V p v`: the shift by `v ∈ ℤ^d` on the functions on the box, twisted by the phases
  of the boxes crossed.
* `boxDiff s V a p μ`: the twisted forward difference `a⁻¹ (S_{e_μ} - 1)`.
* `boxCurvatureSymbol s a p`: the symbol of the curvature `(∂A)_{μν} = ∂_μ A_ν - ∂_ν A_μ` of the
  `1`-forms on the boxes.

## Main statements

* `boxShift_add`, `boxShift_zero`, `boxShift_zsmul`: the twisted shifts form a representation of
  `ℤ^d`, and `S_{s k} = e^{ip·k}`.
* `commute_boxDiff`, `isUnit_boxDiff`: the twisted differences commute, and `∂_μ` is invertible
  when `e^{ip_μ} ≠ 1`.
* `boxCurvatureSymbol_comp_boxGradientSymbol`: `c ∘ d = 0`.
* `exists_boxGradientSymbol_eq_of_boxCurvatureSymbol_eq_zero`,
  `ker_boxCurvatureSymbol_eq_range_boxGradientSymbol`: the Poincaré lemma off the periods.

## References

* Supplement `S-sec:symbols` ("Symbols", "Cosets"); Core `def:differences`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

variable {d : ℕ}

/-! ### The phases of the integer vectors -/

@[simp]
theorem intPhase_zero (p : EuclideanSpace ℝ (Fin d)) : intPhase p 0 = 1 := by
  simp [intPhase]

/-- **The phases are characters of `ℤ^d`**: `e^{ip·(m + m')} = e^{ip·m} e^{ip·m'}`. -/
theorem intPhase_add (p : EuclideanSpace ℝ (Fin d)) (m m' : Fin d → ℤ) :
    intPhase p (m + m') = intPhase p m * intPhase p m' := by
  rw [intPhase, intPhase, intPhase, ← Complex.exp_add, ← mul_add]
  congr 2
  push_cast
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp only [Pi.add_apply]; push_cast; ring

/-- The phase of a multiple of a unit vector: `e^{ip·(k e_μ)} = e^{i k p_μ}`. -/
theorem intPhase_single (p : EuclideanSpace ℝ (Fin d)) (μ : Fin d) (k : ℤ) :
    intPhase p (Pi.single μ k) = Complex.exp (Complex.I * (k * p μ)) := by
  rw [intPhase, Finset.sum_eq_single μ (fun ν _ hν ↦ by simp [hν]) (by simp)]
  simp [mul_comm]

/-! ### The twisted shifts -/

section Box

variable {s : ℕ} [NeZero s]

/-- **Reading a shifted point in two steps**: the point `y + v` of `ℤ^d` lies in the box
`⌊y/s⌋ + ⌊(y mod s + v)/s⌋`, at the position `(y mod s + v) mod s`. -/
theorem boxDiv_add_boxDiv_boxMod_add (y v : Fin d → ℤ) :
    boxDiv s y + boxDiv s ((fun μ ↦ (boxMod s y μ : ℤ)) + v) = boxDiv s (y + v) ∧
      boxMod s ((fun μ ↦ (boxMod s y μ : ℤ)) + v) = boxMod s (y + v) :=
  eq_boxDiv_and_eq_boxMod_iff.1 fun μ ↦ by
    have h₁ := mul_boxDiv_add_boxMod (s := s) y μ
    have h₂ := mul_boxDiv_add_boxMod (s := s) ((fun μ ↦ (boxMod s y μ : ℤ)) + v) μ
    simp only [Pi.add_apply] at h₁ h₂ ⊢
    linarith

/-- The point `t + s k` of `ℤ^d` above a point `t` of the box lies in the box `k`, at `t`. -/
theorem boxDiv_add_zsmul (t : Fin d → Fin s) (k : Fin d → ℤ) :
    boxDiv s ((fun μ ↦ (t μ : ℤ)) + (s : ℤ) • k) = k ∧
      boxMod s ((fun μ ↦ (t μ : ℤ)) + (s : ℤ) • k) = t :=
  (eq_boxDiv_and_eq_boxMod_iff.1 fun μ ↦ by simp [add_comm]).imp Eq.symm Eq.symm

variable (s) (V : Type*) [AddCommGroup V] [Module ℂ V]

/-- **The shift by `v ∈ ℤ^d` on the functions on the box, twisted at the momentum `p`**:
`(S_v w)(t) = e^{ip·⌊(t + v)/s⌋} w((t + v) mod s)`, the fibre at `p` of the translation by `v` read
on the boxes of side `s`: the point `t + v` lies in the box `⌊(t + v)/s⌋` (`boxDiv`), at the
position `(t + v) mod s` (`boxMod`). -/
def boxShift (p : EuclideanSpace ℝ (Fin d)) (v : Fin d → ℤ) :
    Module.End ℂ ((Fin d → Fin s) → V) :=
  LinearMap.pi fun t ↦ intPhase p (boxDiv s ((fun μ ↦ (t μ : ℤ)) + v)) •
    LinearMap.proj (boxMod s ((fun μ ↦ (t μ : ℤ)) + v))

variable {s V}

theorem boxShift_apply (p : EuclideanSpace ℝ (Fin d)) (v : Fin d → ℤ) (w : (Fin d → Fin s) → V)
    (t : Fin d → Fin s) :
    boxShift s V p v w t =
      intPhase p (boxDiv s ((fun μ ↦ (t μ : ℤ)) + v)) • w (boxMod s ((fun μ ↦ (t μ : ℤ)) + v)) :=
  rfl

/-- The shift by `0` is the identity. -/
@[simp]
theorem boxShift_zero (p : EuclideanSpace ℝ (Fin d)) : boxShift s V p 0 = 1 := by
  refine LinearMap.ext fun w ↦ funext fun t ↦ ?_
  simp [boxShift_apply, boxDiv_natCast, boxMod_natCast]

/-- **The twisted shifts form a representation of `ℤ^d`**: `S_{v + v'} = S_v S_{v'}`, reading the
point `t + v + v'` in two steps (`boxDiv_add_boxDiv_boxMod_add`). -/
theorem boxShift_add (p : EuclideanSpace ℝ (Fin d)) (v v' : Fin d → ℤ) :
    boxShift s V p (v + v') = boxShift s V p v * boxShift s V p v' := by
  refine LinearMap.ext fun w ↦ funext fun t ↦ ?_
  have h := boxDiv_add_boxDiv_boxMod_add (s := s) ((fun μ ↦ (t μ : ℤ)) + v) v'
  rw [add_assoc] at h
  rw [mul_apply_eq_comp, boxShift_apply, boxShift_apply, boxShift_apply, smul_smul,
    ← intPhase_add, h.1, h.2]

/-- The twisted shifts commute. -/
theorem commute_boxShift (p : EuclideanSpace ℝ (Fin d)) (v v' : Fin d → ℤ) :
    Commute (boxShift s V p v) (boxShift s V p v') := by
  rw [Commute, SemiconjBy, ← boxShift_add, ← boxShift_add, add_comm]

theorem boxShift_pow (p : EuclideanSpace ℝ (Fin d)) (v : Fin d → ℤ) (k : ℕ) :
    boxShift s V p v ^ k = boxShift s V p (k • v) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ih, ← boxShift_add, succ_nsmul]

/-- **The shift by `s k` is the phase `e^{ip·k}`**: it moves every point of the box to the same
point of the box `k` (`boxDiv_add_zsmul`). -/
theorem boxShift_zsmul (p : EuclideanSpace ℝ (Fin d)) (k : Fin d → ℤ) :
    boxShift s V p ((s : ℤ) • k) = intPhase p k • 1 := by
  refine LinearMap.ext fun w ↦ funext fun t ↦ ?_
  rw [boxShift_apply, (boxDiv_add_zsmul t k).1, (boxDiv_add_zsmul t k).2]
  rfl

/-! ### The twisted differences -/

variable (s V) in
/-- **The twisted forward difference** `∂_μ = a⁻¹ (S_{e_μ} - 1)` on the functions on the box, at
the spacing `a` and the momentum `p`: the forward difference in the box, with the phase `e^{ip_μ}`
where it wraps.  The gradient symbol is `ω ↦ (∂_μ ω)_μ`
(`boxGradientSymbol_apply_eq_boxDiff`). -/
def boxDiff (a : ℂ) (p : EuclideanSpace ℝ (Fin d)) (μ : Fin d) :
    Module.End ℂ ((Fin d → Fin s) → V) :=
  a⁻¹ • (boxShift s V p (Pi.single μ 1) - 1)

theorem boxDiff_apply (a : ℂ) (p : EuclideanSpace ℝ (Fin d)) (μ : Fin d)
    (w : (Fin d → Fin s) → V) (t : Fin d → Fin s) :
    boxDiff s V a p μ w t = a⁻¹ • (boxShift s V p (Pi.single μ 1) w t - w t) :=
  rfl

/-- **The gradient symbol is made of the twisted differences**: `(σ(p) ω)(μ, t) = (∂_μ ω)(t)`. -/
theorem boxGradientSymbol_apply_eq_boxDiff (a : ℂ) (p : EuclideanSpace ℝ (Fin d))
    (ω : (Fin d → Fin s) → V) (b : Fin d × (Fin d → Fin s)) :
    boxGradientSymbol s a p ω b = boxDiff s V a p b.1 ω b.2 := by
  rw [boxGradientSymbol_apply, boxDiff_apply, boxShift_apply, intPhase]

/-- **The twisted differences commute**, as the twisted shifts do (`commute_boxShift`). -/
theorem commute_boxDiff (a : ℂ) (p : EuclideanSpace ℝ (Fin d)) (μ ν : Fin d) :
    Commute (boxDiff s V a p μ) (boxDiff s V a p ν) :=
  (((commute_boxShift p _ _).sub_right (Commute.one_right _)).sub_left
    (Commute.one_left _)).smul_left _ |>.smul_right _

/-- **The twisted difference `∂_μ` is invertible when `e^{ip_μ} ≠ 1`**, for `a ≠ 0`: since
`S_{e_μ}^s = S_{s e_μ} = e^{ip_μ}` (`boxShift_pow`, `boxShift_zsmul`), the geometric sum gives
`(S_{e_μ} - 1) Σ_{k < s} S_{e_μ}^k = e^{ip_μ} - 1`, so `∂_μ` has the inverse
`a (e^{ip_μ} - 1)⁻¹ Σ_{k < s} S_{e_μ}^k`. -/
theorem isUnit_boxDiff {a : ℂ} (ha : a ≠ 0) {p : EuclideanSpace ℝ (Fin d)} {μ : Fin d}
    (hμ : Complex.exp (Complex.I * p μ) ≠ 1) : IsUnit (boxDiff s V a p μ) := by
  set S := boxShift s V p (Pi.single μ 1)
  set z := Complex.exp (Complex.I * p μ)
  have hS : S ^ s = z • 1 := by
    rw [boxShift_pow, ← natCast_zsmul, boxShift_zsmul, intPhase_single, Int.cast_one, one_mul]
  have hz : z • (1 : Module.End ℂ ((Fin d → Fin s) → V)) - 1 = (z - 1) • 1 := by
    rw [sub_smul, one_smul]
  have hc : a⁻¹ * (a * (z - 1)⁻¹) * (z - 1) = 1 := by
    field_simp [sub_ne_zero.2 hμ]
  refine isUnit_iff_exists.2 ⟨(a * (z - 1)⁻¹) • ∑ i ∈ Finset.range s, S ^ i, ?_, ?_⟩
  · rw [boxDiff, smul_mul_smul_comm, mul_geom_sum, hS, hz, smul_smul, hc, one_smul]
  · rw [boxDiff, smul_mul_smul_comm, geom_sum_mul, hS, hz, smul_smul,
      mul_comm (a * _) a⁻¹, hc, one_smul]

/-- **`∂_μ` is injective when `e^{ip_μ} ≠ 1`** (`isUnit_boxDiff`). -/
theorem injective_boxDiff {a : ℂ} (ha : a ≠ 0) {p : EuclideanSpace ℝ (Fin d)} {μ : Fin d}
    (hμ : Complex.exp (Complex.I * p μ) ≠ 1) : Function.Injective (boxDiff s V a p μ) :=
  ((Module.End.isUnit_iff _).1 (isUnit_boxDiff ha hμ)).injective

/-! ### The curvature symbol and the Poincaré lemma -/

variable (s) in
/-- **The symbol of the curvature on the boxes** (Core `def:differences`(ii); Supplement
`S-sec:symbols`, "Symbols"): `(c w)_{μν}(t) = (∂_μ w_ν)(t) - (∂_ν w_μ)(t)`, with the twisted
differences `∂_μ` at the spacing `a` and the momentum `p` (`boxDiff`), on the `1`-forms
`Fin d × (Fin d → Fin s) → V` of the box, with values on the plaquettes
`(Fin d × Fin d) × (Fin d → Fin s)`.  It is the fibre of the curvature
`(∂A)_{μν} = A_ν(· + e_μ) - A_ν - A_μ(· + e_ν) + A_μ` read on the boxes of side `s`. -/
def boxCurvatureSymbol (a : ℂ) (p : EuclideanSpace ℝ (Fin d)) :
    (Fin d × (Fin d → Fin s) → V) →ₗ[ℂ] ((Fin d × Fin d) × (Fin d → Fin s) → V) :=
  LinearMap.pi fun b ↦ LinearMap.proj b.2 ∘ₗ
    (boxDiff s V a p b.1.1 ∘ₗ LinearMap.funLeft ℂ V (fun t ↦ (b.1.2, t)) -
      boxDiff s V a p b.1.2 ∘ₗ LinearMap.funLeft ℂ V (fun t ↦ (b.1.1, t)))

theorem boxCurvatureSymbol_apply (a : ℂ) (p : EuclideanSpace ℝ (Fin d))
    (w : Fin d × (Fin d → Fin s) → V) (μ ν : Fin d) (t : Fin d → Fin s) :
    boxCurvatureSymbol s a p w ((μ, ν), t) =
      boxDiff s V a p μ (fun t ↦ w (ν, t)) t - boxDiff s V a p ν (fun t ↦ w (μ, t)) t :=
  rfl

/-- **The components of a twisted gradient**: `(d ω)_μ = ∂_μ ω`. -/
theorem boxGradientSymbol_comp_eq_boxDiff (a : ℂ) (p : EuclideanSpace ℝ (Fin d))
    (ω : (Fin d → Fin s) → V) (μ : Fin d) :
    (fun t ↦ boxGradientSymbol s a p ω (μ, t)) = boxDiff s V a p μ ω :=
  funext fun t ↦ boxGradientSymbol_apply_eq_boxDiff a p ω (μ, t)

/-- **The curvature of a twisted gradient vanishes**: `c ∘ d = 0`, the twisted differences
commuting (`commute_boxDiff`). -/
theorem boxCurvatureSymbol_comp_boxGradientSymbol (a : ℂ) (p : EuclideanSpace ℝ (Fin d)) :
    boxCurvatureSymbol s a p ∘ₗ boxGradientSymbol (V := V) s a p = 0 := by
  refine LinearMap.ext fun ω ↦ funext fun ⟨⟨μ, ν⟩, t⟩ ↦ ?_
  rw [LinearMap.comp_apply, boxCurvatureSymbol_apply, boxGradientSymbol_comp_eq_boxDiff,
    boxGradientSymbol_comp_eq_boxDiff, ← mul_apply_eq_comp, ← mul_apply_eq_comp,
    (commute_boxDiff a p μ ν).eq, sub_self, LinearMap.zero_apply, Pi.zero_apply]

/-- **The Poincaré lemma off the periods** (Supplement `S-sec:symbols`, "Cosets": the closed
`1`-forms off the zero mode are gradients): at a momentum `p ∉ 2πℤ^d`, for `a ≠ 0`, a twisted
`1`-form `w` on the box with `c w = 0` is a twisted gradient, `w = d ω`.  Some phase `e^{ip_μ}` is
not `1` (`EuclideanSpace.mem_cubicLattice_pi_iff_forall_exp_eq_one`), so `∂_μ` is invertible
(`isUnit_boxDiff`), and `ω = ∂_μ⁻¹ w_μ` (`Module.End.exists_forall_apply_eq_of_isUnit`). -/
theorem exists_boxGradientSymbol_eq_of_boxCurvatureSymbol_eq_zero {a : ℂ} (ha : a ≠ 0)
    {p : EuclideanSpace ℝ (Fin d)} (hp : p ∉ EuclideanSpace.cubicLattice (Fin d) Real.pi)
    {w : Fin d × (Fin d → Fin s) → V} (hw : boxCurvatureSymbol s a p w = 0) :
    ∃ ω, boxGradientSymbol s a p ω = w := by
  obtain ⟨μ₀, hμ₀⟩ :=
    not_forall.1 (mt EuclideanSpace.mem_cubicLattice_pi_iff_forall_exp_eq_one.2 hp)
  obtain ⟨ω, hω⟩ := Module.End.exists_forall_apply_eq_of_isUnit
    (D := boxDiff s V a p) (w := fun μ t ↦ w (μ, t)) (fun μ ↦ commute_boxDiff a p μ μ₀)
    (isUnit_boxDiff ha hμ₀) fun μ ↦ funext fun t ↦ by
      rw [← sub_eq_zero, ← boxCurvatureSymbol_apply, hw, Pi.zero_apply]
  exact ⟨ω, funext fun b ↦ by rw [boxGradientSymbol_apply_eq_boxDiff, hω]⟩

/-- **Off the periods the twisted complex is exact in degree one**: `ker c = ran d` at
`p ∉ 2πℤ^d`, for `a ≠ 0` (`boxCurvatureSymbol_comp_boxGradientSymbol`,
`exists_boxGradientSymbol_eq_of_boxCurvatureSymbol_eq_zero`). -/
theorem ker_boxCurvatureSymbol_eq_range_boxGradientSymbol {a : ℂ} (ha : a ≠ 0)
    {p : EuclideanSpace ℝ (Fin d)} (hp : p ∉ EuclideanSpace.cubicLattice (Fin d) Real.pi) :
    LinearMap.ker (boxCurvatureSymbol (V := V) s a p) =
      LinearMap.range (boxGradientSymbol (V := V) s a p) := by
  refine le_antisymm (fun w hw ↦ exists_boxGradientSymbol_eq_of_boxCurvatureSymbol_eq_zero ha hp
    (LinearMap.mem_ker.1 hw)) ?_
  rintro _ ⟨ω, rfl⟩
  rw [LinearMap.mem_ker, ← LinearMap.comp_apply, boxCurvatureSymbol_comp_boxGradientSymbol,
    LinearMap.zero_apply]

end Box

end CoreLean.WilsonLoop
