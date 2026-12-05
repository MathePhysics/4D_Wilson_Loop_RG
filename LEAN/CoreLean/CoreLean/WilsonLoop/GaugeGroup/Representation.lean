import CoreLean.OpNorm
import CoreLean.WilsonLoop.ForMathlib.Analysis.CStarAlgebra.Exponential
import CoreLean.WilsonLoop.GaugeGroup

/-!
# The differential of a representation and the constant `c_π`

`CoreLean.WilsonLoop.Irrep.IsDifferential π A D` characterises `D = dπ(iA)` by
`π(e^{itA}) = e^{tD}` for all real `t`, and the size of an irreducible unitary representation `π`
is measured by `c_π = sup { ‖dπ(X)‖ : X ∈ Lie G, ‖X‖ ≤ 1 }` ([WL] `eq:representation-constant`,
`CoreLean.WilsonLoop.Irrep.repConst`).  [WL] uses the constant through the bound
`‖π(e^{iY}) - 1‖ ≤ ‖π_*(Y)‖ ≤ c_π ‖Y‖` for `Y ∈ 𝔤`, stated in the conventions after
`eq:average` in `sec:coarse-loop`, and through `|χ(W) - 1| ≤ ‖π(W) - 1‖`: the normalised trace
of a matrix is at most its operator norm (proof of `lem:flat-holonomy`).

## Main statements

* `CoreLean.WilsonLoop.eq_of_exp_smul_eq`: a matrix is determined by its one-parameter group.
* `CoreLean.WilsonLoop.Irrep.IsDifferential.unique`: for `A ∈ 𝔤` there is at most one `dπ(iA)`.
* `CoreLean.WilsonLoop.Irrep.isDifferential_zero`: `dπ(0) = 0`, so that the set whose supremum
  is `c_π` is not empty.
* `CoreLean.WilsonLoop.Irrep.exists_isDifferential`: the differential `dπ(iA)` exists for every
  `A ∈ 𝔤` (sorried; see below).
* `CoreLean.WilsonLoop.Irrep.bddAbove_repConstSet`: for a compact group the set whose supremum
  is `c_π` is bounded, so that `c_π` is the least upper bound of the `‖dπ(X)‖` (sorried).
* `CoreLean.WilsonLoop.Irrep.norm_le_repConst_mul`: `‖dπ(iA)‖ ≤ c_π ‖A‖`.
* `CoreLean.WilsonLoop.Irrep.norm_toHom_expU_sub_one_le`: `‖π(e^{iA}) - 1‖ ≤ c_π ‖A‖` for
  `A ∈ 𝔤`.
* `CoreLean.WilsonLoop.Irrep.norm_toHom_conj_sub_one`: `‖π(gWg⁻¹) - 1‖ = ‖π(W) - 1‖`.
* `CoreLean.WilsonLoop.Irrep.norm_character_sub_one_le`: `|χ(W) - 1| ≤ ‖π(W) - 1‖`.

## Implementation notes

The two sorried statements are the Lie theory behind `eq:representation-constant`, which [WL]
takes for granted: a continuous one-parameter subgroup `t ↦ π(e^{itA})` of `U(dim π)` is
`t ↦ e^{tD}` (Hall, *Lie Groups, Lie Algebras, and Representations*, Theorem 2.14), and for a
closed matrix group the differential `iA ↦ dπ(iA)` is linear on the finite-dimensional space
`Lie G` (Hall, Theorem 3.28), hence bounded on its unit ball.  Upstream's
`LieGroupExponential` library has the first as the literature axiom `exists_isDifferential`
(`Literature/ContinuousRepresentation.lean`, for orthogonal actions of closed subgroups of
`GL(n, ℝ)`); it is not used here.
-/

open Complex

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- A matrix is determined by its one-parameter group. -/
theorem eq_of_exp_smul_eq {d : ℕ} {D D' : Matrix (Fin d) (Fin d) ℂ}
    (h : ∀ t : ℝ, NormedSpace.exp (t • D) = NormedSpace.exp (t • D')) : D = D' := by
  have h1 := hasDerivAt_exp_smul_const (𝕂 := ℝ) D (0 : ℝ)
  have h2 := hasDerivAt_exp_smul_const (𝕂 := ℝ) D' (0 : ℝ)
  have h3 : (fun u : ℝ ↦ NormedSpace.exp (u • D)) = fun u : ℝ ↦ NormedSpace.exp (u • D') :=
    funext h
  rw [h3] at h1
  simpa using h1.unique h2

namespace Irrep

/-! ### The differential -/

/-- The differential `dπ(iA)` at `A ∈ 𝔤` is unique. -/
theorem IsDifferential.unique {π : Irrep G} {A : Mat} (hA : A ∈ G.lie)
    {D D' : Matrix (Fin π.dim) (Fin π.dim) ℂ} (h : π.IsDifferential A D)
    (h' : π.IsDifferential A D') : D = D' := by
  refine eq_of_exp_smul_eq fun t ↦ ?_
  rw [← h t (hA.2 t), ← h' t (hA.2 t)]

/-- `dπ(0) = 0`. -/
theorem isDifferential_zero (π : Irrep G) : π.IsDifferential 0 0 := by
  intro t h
  have h1 : (⟨expU ((I * t) • (0 : Mat)), h⟩ : G.carrier) = 1 := Subtype.ext (by simp)
  rw [h1]
  simp

/-- The differential `dπ(iA)` exists for every `A ∈ 𝔤`: the continuous one-parameter subgroup
`t ↦ π(e^{itA})` of the unitary group is `t ↦ e^{tD}` for a matrix `D` (Hall, Theorem 2.14).
[WL] takes it for granted in `eq:representation-constant`. -/
theorem exists_isDifferential (π : Irrep G) {A : Mat} (hA : A ∈ G.lie) :
    ∃ D, π.IsDifferential A D := by
  sorry

/-- `dπ(i r A) = r dπ(iA)` for real `r`. -/
theorem IsDifferential.smul {π : Irrep G} {A : Mat} {D : Matrix (Fin π.dim) (Fin π.dim) ℂ}
    (h : π.IsDifferential A D) (r : ℝ) : π.IsDifferential ((r : ℂ) • A) (r • D) := by
  intro t ht
  have e : expU ((I * t) • ((r : ℂ) • A)) = expU ((I * ((t * r : ℝ) : ℂ)) • A) := by
    rw [smul_smul]
    congr 2
    push_cast
    ring
  have ht' : expU ((I * ((t * r : ℝ) : ℂ)) • A) ∈ G.carrier := e ▸ ht
  have he : (⟨_, ht⟩ : G.carrier) = ⟨_, ht'⟩ := Subtype.ext e
  rw [he, h _ ht', smul_smul]

/-- The values `π(e^{itA}) = e^{tD}` of a differential are unitary. -/
theorem IsDifferential.exp_mem_unitary {π : Irrep G} {A : Mat} (hA : A ∈ G.lie)
    {D : Matrix (Fin π.dim) (Fin π.dim) ℂ} (h : π.IsDifferential A D) (t : ℝ) :
    NormedSpace.exp (t • D) ∈ unitary (Matrix (Fin π.dim) (Fin π.dim) ℂ) := by
  rw [← h t (hA.2 t)]
  exact (π.toHom _).2

/-! ### The constant `c_π` -/

variable (π : Irrep G)

/-- `c_π ≥ 0`. -/
theorem repConst_nonneg : 0 ≤ π.repConst :=
  Real.sSup_nonneg fun _ ⟨_, _, _, _, _, hc⟩ ↦ hc ▸ norm_nonneg _

/-- For a compact group the set whose supremum is `c_π` is bounded: the differential
`iA ↦ dπ(iA)` is real-linear on the finite-dimensional space `Lie G` (Hall, Theorem 3.28), hence
bounded on its unit ball.  [WL] takes it for granted in `eq:representation-constant`. -/
theorem bddAbove_repConstSet [CompactSpace G.carrier] : BddAbove π.repConstSet := by
  sorry

variable {π}

/-- `‖dπ(iA)‖ ≤ c_π ‖A‖` for `A ∈ 𝔤` ([WL] `eq:representation-constant`). -/
theorem norm_le_repConst_mul [CompactSpace G.carrier] {A : Mat} (hA : A ∈ G.lie)
    {D : Matrix (Fin π.dim) (Fin π.dim) ℂ} (h : π.IsDifferential A D) :
    ‖D‖ ≤ π.repConst * ‖A‖ := by
  rcases eq_or_ne A 0 with rfl | hA0
  · rw [IsDifferential.unique hA h π.isDifferential_zero]
    simp
  have ha : 0 < ‖A‖ := norm_pos_iff.2 hA0
  have h1 : ‖‖A‖⁻¹ • D‖ ≤ π.repConst := by
    refine le_csSup π.bddAbove_repConstSet
      ⟨((‖A‖⁻¹ : ℝ) : ℂ) • A, G.smul_mem_lie hA _, ?_, _, h.smul _, rfl⟩
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ ha.ne']
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm] at h1
  rwa [inv_mul_le_iff₀ ha, mul_comm] at h1

/-- `‖π(e^{iA}) - 1‖ ≤ c_π ‖A‖` for `A ∈ 𝔤` (the conventions after `eq:average` in
`sec:coarse-loop` of [WL], from `eq:representation-constant`): `π(e^{iA}) = e^{dπ(iA)}`, and the
unitary one-parameter group `t ↦ e^{t dπ(iA)}` moves at speed `‖dπ(iA)‖`. -/
theorem norm_toHom_expU_sub_one_le [CompactSpace G.carrier] {A : Mat} (hA : A ∈ G.lie) :
    ‖(π.toHom ⟨expU (I • A), by simpa using hA.2 1⟩ : Matrix (Fin π.dim) (Fin π.dim) ℂ) - 1‖ ≤
      π.repConst * ‖A‖ := by
  obtain ⟨D, hD⟩ := π.exists_isDifferential hA
  have e : (⟨expU (I • A), by simpa using hA.2 1⟩ : G.carrier) = ⟨_, hA.2 1⟩ :=
    Subtype.ext (by simp)
  rw [e, hD 1 (hA.2 1), one_smul]
  exact (norm_exp_sub_one_le_of_forall_mem_unitary fun t _ ↦ hD.exp_mem_unitary hA t).trans
    (norm_le_repConst_mul hA hD)

/-! ### Conjugation and characters -/

variable (π)

/-- `‖π(g W g⁻¹) - 1‖ = ‖π(W) - 1‖`: the operator norm is invariant under unitary
conjugation. -/
theorem norm_toHom_conj_sub_one (g W : G.carrier) :
    ‖(π.toHom (g * W * g⁻¹) : Matrix (Fin π.dim) (Fin π.dim) ℂ) - 1‖ =
      ‖(π.toHom W : Matrix (Fin π.dim) (Fin π.dim) ℂ) - 1‖ := by
  set u := (π.toHom g : Matrix (Fin π.dim) (Fin π.dim) ℂ)
  have hu : u ∈ unitary _ := (π.toHom g).2
  have e : (π.toHom (g * W * g⁻¹) : Matrix (Fin π.dim) (Fin π.dim) ℂ) - 1 =
      u * ((π.toHom W : Matrix (Fin π.dim) (Fin π.dim) ℂ) - 1) * star u := by
    rw [map_mul, map_mul, map_inv, Submonoid.coe_mul, Submonoid.coe_mul, mul_sub, sub_mul,
      mul_one, Unitary.mul_star_self_of_mem hu]
    rfl
  rw [e, CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem hu),
    CStarRing.norm_mem_unitary_mul _ hu]

/-- `|χ(W) - 1| ≤ ‖π(W) - 1‖`: the normalised trace of a matrix is at most its operator norm
(proof of [WL] `lem:flat-holonomy`). -/
theorem norm_character_sub_one_le (W : G.carrier) :
    ‖π.character W - 1‖ ≤ ‖(π.toHom W : Matrix (Fin π.dim) (Fin π.dim) ℂ) - 1‖ := by
  have hd : (π.dim : ℂ) ≠ 0 := Nat.cast_ne_zero.2 π.dim_pos.ne'
  have e : π.character W - 1 = ntr ((π.toHom W : Matrix (Fin π.dim) (Fin π.dim) ℂ) - 1) := by
    simp [character, ntr, Matrix.trace_sub, mul_sub, inv_mul_cancel₀ hd]
  rw [e]
  exact (norm_ntr_le_hs π.dim_pos _).trans (hs_le_opNorm π.dim_pos _)

end Irrep

end WilsonLoop

end CoreLean
