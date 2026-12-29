module

public import Mathlib.LinearAlgebra.Matrix.Bilinear
public import CoreLean.WilsonLoop.GaugeGroup.Representation
public import CoreLean.WilsonLoop.GaugeGroup.Schur
public import CoreLean.WilsonLoop.GaugeGroup.SchurOrthogonality
public import CoreLean.WilsonLoop.Proof.Haar

/-!
# The constant `c_π` depends on the character only

The constant `c_π = sup {‖dπ(X)‖ : X ∈ Lie G, ‖X‖ ≤ 1}` of an irreducible unitary representation
([WL] `eq:representation-constant`, `Irrep.repConst`) is the same for equivalent representations,
and by the orthogonality of the characters two irreducible unitary representations with the same
character are equivalent.  Hence `c_π` is a function of the character `χ_π`: a bound in terms of
`c_𝒞 = maxᵢ c_{πᵢ}` depends on a loop ensemble only through its data `(χᵢ, …)`, as [WL]
`thm:uniform-bound` asks.

## Main statements

* `Irrep.IsDifferential.mul_eq_mul_of_intertwining`: an intertwining matrix `A` intertwines the
  differentials.
* `Irrep.repConst_eq_of_intertwining`: `c_π = c_σ` if there is a nonzero intertwining matrix.
* `Irrep.character_eq_iff_nonempty_equiv`: representations have the same character if and only if
  they are equivalent.
* `Irrep.repConst_eq_of_character_eq`: `c_π = c_σ` if `χ_π = χ_σ`.

## Implementation notes

* An equivalence need not be unitary.  For an intertwining matrix `A ≠ 0` the matrix `A Aᴴ` commutes
  with the representation, so it is a multiple of the identity by Schur's lemma, of norm `‖A‖²`;
  this gives `‖dσ(X)‖ ≤ ‖dπ(X)‖` directly, without the normalisation of `A`.

## References

* [WL] `eq:representation-constant`, `def:loop-ensemble`(iii), `thm:uniform-bound`.
-/

@[expose] public section

open Complex

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

namespace CoreLean

namespace WilsonLoop

namespace Irrep

variable {N : ℕ} {G : GaugeGroup N} {π σ : Irrep G} {A : Matrix (Fin σ.dim) (Fin π.dim) ℂ}

/-- **An intertwining matrix intertwines the differentials**: `A π(g) = σ(g) A` for every `g ∈ G`
gives `A dπ(X) = dσ(X) A`, the derivative at `t = 0` along `t ↦ e^{tX}`. -/
theorem IsDifferential.mul_eq_mul_of_intertwining
    (hA : ∀ g : G.carrier, A * (π.toHom g : Matrix (Fin π.dim) (Fin π.dim) ℂ) =
      (σ.toHom g : Matrix (Fin σ.dim) (Fin σ.dim) ℂ) * A)
    {X : Matrix (Fin N) (Fin N) ℂ} (hX : X ∈ G.lie)
    {D : Matrix (Fin π.dim) (Fin π.dim) ℂ} (hD : π.IsDifferential X D)
    {D' : Matrix (Fin σ.dim) (Fin σ.dim) ℂ} (hD' : σ.IsDifferential X D') : A * D = D' * A := by
  have hd {m : ℕ} (E : Matrix (Fin m) (Fin m) ℂ) :
      HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (t • E)) E 0 := by
    simpa using hasDerivAt_exp_smul_const (𝕂 := ℝ) E 0
  have h₁ : HasDerivAt (fun t : ℝ ↦ A * NormedSpace.exp (t • D)) (A * D) 0 :=
    (LinearMap.toContinuousLinearMap
      (mulLeftLinearMap (Fin π.dim) ℝ A)).hasFDerivAt.comp_hasDerivAt 0 (hd D)
  have h₂ : HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (t • D') * A) (D' * A) 0 :=
    (LinearMap.toContinuousLinearMap
      (mulRightLinearMap (Fin σ.dim) ℝ A)).hasFDerivAt.comp_hasDerivAt 0 (hd D')
  refine h₁.unique (h₂.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_))
  change A * _ = _ * A
  rw [← hD t (hX.2 t), ← hD' t (hX.2 t), hA]

/-- The adjoint of an intertwining matrix intertwines in the other direction. -/
theorem conjTranspose_mul_toHom
    (hA : ∀ g : G.carrier, A * (π.toHom g : Matrix (Fin π.dim) (Fin π.dim) ℂ) =
      (σ.toHom g : Matrix (Fin σ.dim) (Fin σ.dim) ℂ) * A) (g : G.carrier) :
    Aᴴ * (σ.toHom g : Matrix (Fin σ.dim) (Fin σ.dim) ℂ) =
      (π.toHom g : Matrix (Fin π.dim) (Fin π.dim) ℂ) * Aᴴ := by
  have h := congrArg Matrix.conjTranspose (hA g⁻¹)
  simpa [Matrix.conjTranspose_mul, Matrix.star_eq_conjTranspose] using h.symm

/-- `‖dσ(X)‖ ≤ ‖dπ(X)‖` if there is a nonzero matrix `A` with `A π(g) = σ(g) A` for every `g`. -/
theorem IsDifferential.norm_le_of_intertwining
    (hA : ∀ g : G.carrier, A * (π.toHom g : Matrix (Fin π.dim) (Fin π.dim) ℂ) =
      (σ.toHom g : Matrix (Fin σ.dim) (Fin σ.dim) ℂ) * A) (hA0 : A ≠ 0)
    {X : Matrix (Fin N) (Fin N) ℂ} (hX : X ∈ G.lie)
    {D : Matrix (Fin π.dim) (Fin π.dim) ℂ} (hD : π.IsDifferential X D)
    {D' : Matrix (Fin σ.dim) (Fin σ.dim) ℂ} (hD' : σ.IsDifferential X D') : ‖D'‖ ≤ ‖D‖ := by
  obtain ⟨ω, hω⟩ := σ.exists_eq_smul_one_of_commute (A := A * Aᴴ) fun g ↦ by
    rw [commute_iff_eq, Matrix.mul_assoc, conjTranspose_mul_toHom hA, ← Matrix.mul_assoc, hA,
      Matrix.mul_assoc]
  have hn : ‖A * Aᴴ‖ = ‖A‖ * ‖A‖ := by
    simpa [Matrix.l2_opNorm_conjTranspose] using Matrix.l2_opNorm_conjTranspose_mul_self Aᴴ
  have hpos : 0 < ‖A‖ * ‖A‖ := mul_self_pos.2 (norm_ne_zero_iff.2 hA0)
  refine le_of_mul_le_mul_right ?_ hpos
  have : Nonempty (Fin σ.dim) := ⟨⟨0, σ.dim_pos⟩⟩
  have hωn : ‖ω‖ = ‖A‖ * ‖A‖ := by rw [← hn, hω, norm_smul, norm_one, mul_one]
  calc ‖D'‖ * (‖A‖ * ‖A‖) = ‖A * D * Aᴴ‖ := by
        rw [hD.mul_eq_mul_of_intertwining hA hX hD', Matrix.mul_assoc, hω, Matrix.mul_smul,
          Matrix.mul_one, norm_smul, hωn, mul_comm]
    _ ≤ ‖A‖ * ‖D‖ * ‖Aᴴ‖ := (Matrix.l2_opNorm_mul _ _).trans <| by
        gcongr
        exact Matrix.l2_opNorm_mul _ _
    _ = ‖D‖ * (‖A‖ * ‖A‖) := by rw [Matrix.l2_opNorm_conjTranspose]; ring

/-- **`c_σ ≤ c_π` if there is a nonzero matrix `A` with `A π(g) = σ(g) A` for every `g`** ([WL]
`eq:representation-constant`). -/
theorem repConst_le_of_intertwining
    (hA : ∀ g : G.carrier, A * (π.toHom g : Matrix (Fin π.dim) (Fin π.dim) ℂ) =
      (σ.toHom g : Matrix (Fin σ.dim) (Fin σ.dim) ℂ) * A) (hA0 : A ≠ 0) :
    σ.repConst ≤ π.repConst := by
  refine Real.sSup_le ?_ π.repConst_nonneg
  rintro _ ⟨X, hX, hX1, D', hD', rfl⟩
  obtain ⟨D, hD⟩ := π.toUnitaryRep.exists_isDifferential hX
  exact (IsDifferential.norm_le_of_intertwining hA hA0 hX hD hD').trans
    ((norm_le_repConst_mul hX hD).trans (mul_le_of_le_one_right π.repConst_nonneg hX1))

/-- **`c_π = c_σ` for representations with a nonzero intertwining matrix**
([WL] `eq:representation-constant`). -/
theorem repConst_eq_of_intertwining
    (hA : ∀ g : G.carrier, A * (π.toHom g : Matrix (Fin π.dim) (Fin π.dim) ℂ) =
      (σ.toHom g : Matrix (Fin σ.dim) (Fin σ.dim) ℂ) * A) (hA0 : A ≠ 0) :
    π.repConst = σ.repConst :=
  le_antisymm (repConst_le_of_intertwining (conjTranspose_mul_toHom hA)
    (Matrix.conjTranspose_eq_zero.not.2 hA0)) (repConst_le_of_intertwining hA hA0)

/-- **`c_π = c_σ` for equivalent representations** ([WL] `eq:representation-constant`). -/
theorem repConst_eq_of_equiv (e : π.toRepresentation.Equiv σ.toRepresentation) :
    π.repConst = σ.repConst := by
  have hA := (isIntertwiningMap_toLin'_iff (π := π) (σ := σ)
    (A := LinearMap.toMatrix' e.toLinearMap)).1 <| by
      rw [Matrix.toLin'_toMatrix']
      exact ⟨e.toIntertwiningMap.isIntertwining⟩
  refine repConst_eq_of_intertwining hA fun h0 ↦ ?_
  have : Nonempty (Fin π.dim) := ⟨⟨0, π.dim_pos⟩⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : Fin π.dim → ℂ)
  refine hv (e.toLinearEquiv.map_eq_zero_iff.1 ?_)
  exact LinearMap.congr_fun (LinearMap.toMatrix'.map_eq_zero_iff.1 h0) v

variable [CompactSpace G.carrier]

/-- **Irreducible unitary representations with the same character are equivalent** (the
orthogonality of the characters, `integral_character_mul_conj_eq_zero`). -/
theorem nonempty_equiv_of_character_eq (h : π.character = σ.character) :
    Nonempty (π.toRepresentation.Equiv σ.toRepresentation) := by
  by_contra hne
  have h0 := integral_character_mul_conj_eq_zero (μ := haar G) (not_nonempty_iff.1 hne)
  rw [← h, integral_character_mul_conj_self] at h0
  exact inv_ne_zero (pow_ne_zero 2 (Nat.cast_ne_zero.2 π.dim_pos.ne')) h0

/-- **Irreducible unitary representations have the same character if and only if they are
equivalent**. -/
theorem character_eq_iff_nonempty_equiv :
    π.character = σ.character ↔ Nonempty (π.toRepresentation.Equiv σ.toRepresentation) :=
  ⟨nonempty_equiv_of_character_eq, fun ⟨e⟩ ↦ character_eq_of_equiv e⟩

/-- **`c_π` is a function of the character** ([WL] `eq:representation-constant`): `c_π = c_σ` if
`χ_π = χ_σ`. -/
theorem repConst_eq_of_character_eq (h : π.character = σ.character) : π.repConst = σ.repConst :=
  (nonempty_equiv_of_character_eq h).elim repConst_eq_of_equiv

end Irrep

end WilsonLoop

end CoreLean
