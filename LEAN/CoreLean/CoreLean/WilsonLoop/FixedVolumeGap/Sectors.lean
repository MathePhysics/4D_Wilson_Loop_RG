module

public import CoreLean.WilsonLoop.FixedVolumeGap.Limit
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Sector decompositions of the limiting Hamiltonian

The magnetic clause of [FV] `thm:main` (upstream's `drafts/FINITE_VOLUME_MASS_GAP.tex`, fv:61–62)
is a statement about the limiting projections `P_m` of [FV] §4 (fv:274–286): orthogonal
projections on the limiting space, summing to the identity and commuting with the Hamiltonian
`H_R`, one for each spatial class `m`.  "Every spatial class survives and has a simple lowest
state; only the zero class attains energy zero."

For the Hamiltonian `H e_i = E_i e_i` on `ℓ²(ℕ)` this file states these properties of a family of
projections `P : Λ → (ℓ²(ℕ) →L[ℂ] ℓ²(ℕ))` indexed by the classes, and the relation between the
eigenvectors of the cutoff operators and the limit (the matrix entries
`⟪v_i, A v_j⟫` in ordered eigenvectors).

## Main definitions

* `CoreLean.WilsonLoop.IsOrderedEigenvectors B v`: `v` is an orthonormal family of eigenvectors of
  `B` with the eigenvalues `s_i(B)`, the singular values in decreasing order.
* `CoreLean.WilsonLoop.TendstoInMatrix v A l B`: the operators `A_K` read in the orthonormal
  families `v_K` converge to `B` on `ℓ²(ℕ)` in matrix entries along `l`.
* `CoreLean.WilsonLoop.IsSectorDecomposition E P`: the `P m` are orthogonal projections, sum to
  the identity and commute with the heat operators `e^{-tH}`.
* `CoreLean.WilsonLoop.HasSimpleLowestLevel E Q a`: the lowest energy of the sector `Q` is `a`,
  and it is simple.
* `CoreLean.WilsonLoop.HasMagneticSectors E P`: every sector has a simple lowest level, which is
  `0` exactly for the class `0`.

## Main statements

* `CoreLean.WilsonLoop.HasSimpleLowestLevel.ne_zero`: a sector with a lowest level survives,
  `Q ≠ 0`.
-/

@[expose] public section

open Filter Topology

open scoped NNReal InnerProductSpace

noncomputable section

namespace CoreLean

namespace WilsonLoop

/-- **Ordered eigenvectors** of an operator `B` on a Hilbert space: an orthonormal family `v` with
`B v_i = s_i(B) v_i` for every `i`, the eigenvalues being the singular values in decreasing order
with multiplicities (`ContinuousLinearMap.singularValues`).  For the positive compact
half-period operator `B_K` of [FV] `eq:normalisation` these are its eigenvectors in the order of
the energies `E_{i,K}`. -/
def IsOrderedEigenvectors {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (B : H →L[ℂ] H) (v : ℕ → H) : Prop :=
  Orthonormal ℂ v ∧ ∀ i, B (v i) = ((B.singularValues i : ℝ) : ℂ) • v i

/-- **Convergence in matrix entries** of operators `A K` on Hilbert spaces `H K`, read in the
orthonormal families `v K`, to the operator `B` on `ℓ²(ℕ)` along the filter `l`:
`⟪v_K i, A_K v_K j⟫ → ⟪e_i, B e_j⟫` for all `i`, `j`.  With `v_K` the ordered eigenvectors of the
cutoff operators `B_K` and `l` a subsequence, this is how [FV] §4 (fv:282–286) passes the magnetic
projections `P_{m,K}` to the limit, "extracting the finitely many matrices on each finite block". -/
def TendstoInMatrix {ι : Type*} {H : ι → Type*} [∀ K, NormedAddCommGroup (H K)]
    [∀ K, InnerProductSpace ℂ (H K)] (v : ∀ K, ℕ → H K) (A : ∀ K, H K →L[ℂ] H K)
    (l : Filter ι) (B : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) : Prop :=
  ∀ i j, Tendsto (fun K ↦ ⟪v K i, A K (v K j)⟫_ℂ) l (𝓝 ⟪lp.single 2 i 1, B (lp.single 2 j 1)⟫_ℂ)

variable {Λ : Type*}

/-- **A sector decomposition** of the Hamiltonian `H e_i = E_i e_i` on `ℓ²(ℕ)` ([FV] §4, fv:285):
the `P m` are orthogonal projections, sum to the identity, and commute with `H`, that is with its
heat operators `e^{-tH}`, `t ≥ 0`. -/
structure IsSectorDecomposition (E : ℕ → ℝ≥0)
    (P : Λ → lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) : Prop where
  /-- Each `P m` is an orthogonal projection. -/
  isStarProjection : ∀ m, IsStarProjection (P m)
  /-- The projections sum to the identity. -/
  finsum_eq_one : ∑ᶠ m, P m = 1
  /-- Each `P m` commutes with the heat operators. -/
  commute_heat : ∀ m t, Commute (P m) (diagonalHeat E t)

/-- **The sector `Q` has the simple lowest level `a`** for the Hamiltonian `H e_i = E_i e_i`
([FV] `thm:main`, "has a simple lowest state"; `E_m^min` of fv:549): `Q` vanishes on the
eigenvectors of energy below `a`, and it maps the eigenspace of `a` onto a line.  When `Q`
commutes with `H`, `Q` maps each eigenspace into itself, and this says that the lowest energy of
`H` on the range of `Q` is `a`, with a one-dimensional eigenspace. -/
def HasSimpleLowestLevel (E : ℕ → ℝ≥0) (Q : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)
    (a : ℝ≥0) : Prop :=
  (∀ i, E i < a → Q (lp.single 2 i 1) = 0) ∧
    Module.finrank ℂ (Submodule.span ℂ
      (Set.range fun i : {i // E i = a} ↦ Q (lp.single 2 i.1 1))) = 1

/-- **A sector with a lowest level survives**: `Q ≠ 0`. -/
theorem HasSimpleLowestLevel.ne_zero {E : ℕ → ℝ≥0}
    {Q : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2} {a : ℝ≥0}
    (h : HasSimpleLowestLevel E Q a) : Q ≠ 0 := by
  rintro rfl
  have h2 := h.2
  rw [Submodule.span_eq_bot.2 (by rintro _ ⟨i, rfl⟩; rfl), finrank_bot] at h2
  exact zero_ne_one h2

/-- **The magnetic clause** of [FV] `thm:main` (fv:61–62) for the sector decomposition `P` of the
Hamiltonian `H e_i = E_i e_i`, indexed by the classes `m` of an additive group: every class
survives and has a simple lowest state, and its lowest energy is `0` exactly for the class
`m = 0`. -/
def HasMagneticSectors [Zero Λ] (E : ℕ → ℝ≥0)
    (P : Λ → lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) : Prop :=
  ∀ m, ∃ a, HasSimpleLowestLevel E (P m) a ∧ (a = 0 ↔ m = 0)

/-- In a magnetic sector decomposition every class survives. -/
theorem HasMagneticSectors.ne_zero [Zero Λ] {E : ℕ → ℝ≥0}
    {P : Λ → lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2} (h : HasMagneticSectors E P)
    (m : Λ) : P m ≠ 0 :=
  have ⟨_, ha, _⟩ := h m
  ha.ne_zero

end WilsonLoop

end CoreLean
