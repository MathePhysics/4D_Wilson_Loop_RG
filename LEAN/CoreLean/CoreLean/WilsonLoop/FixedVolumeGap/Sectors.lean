module

public import CoreLean.WilsonLoop.FixedVolumeGap.Limit
public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.SingularValues
public import CoreLean.WilsonLoop.ForMathlib.Topology.Sequences.Pi
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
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

* `CoreLean.WilsonLoop.exists_isOrderedEigenvectors` (`sorry`): a positive compact operator on an
  infinite-dimensional Hilbert space has ordered eigenvectors.
* `CoreLean.WilsonLoop.exists_strictMono_tendsto_inner`: matrix entries of contractions in unit
  vectors converge along a common subsequence (so the extractions of [FV] §4 exist).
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

/-- **Ordered eigenvectors exist** for a positive compact operator `B` on an infinite-dimensional
Hilbert space.  By the spectral theorem for compact self-adjoint operators
(`ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot`,
`ContinuousLinearMap.finite_dimensional_eigenspace`), the positive eigenvalues, with
multiplicities, are a decreasing sequence `λ_0 ≥ λ_1 ≥ ⋯` (finite, or tending to `0`) with an
orthonormal family of eigenvectors, and the kernel is the orthogonal complement of their span.  The
`i`-th approximation number is `λ_i` (and `0` past a finite list): truncating after `i` terms gives
an operator of rank `i` at distance `λ_i`, and an operator of rank at most `i` vanishes on a unit
vector of the span of the first `i + 1` eigenvectors, the finite-dimensional case
`ContinuousLinearMap.singularValues_toLinearMap` (Eckart–Young–Mirsky).  If the list is finite,
the kernel is infinite-dimensional and supplies the remaining orthonormal vectors.  Spectral theory;
not yet proved. -/
theorem exists_isOrderedEigenvectors {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (hH : ¬ FiniteDimensional ℂ H) {B : H →L[ℂ] H} (hB : IsCompactOperator B)
    (hpos : B.IsPositive) : ∃ v : ℕ → H, IsOrderedEigenvectors B v := by
  -- the identification of the approximation numbers in finite dimension
  have _ := @ContinuousLinearMap.singularValues_toLinearMap.{0, 0, 0}
  sorry

/-- **Convergence in matrix entries** of operators `A K` on Hilbert spaces `H K`, read in the
orthonormal families `v K`, to the operator `B` on `ℓ²(ℕ)` along the filter `l`:
`⟪v_K i, A_K v_K j⟫ → ⟪e_i, B e_j⟫` for all `i`, `j`.  With `v_K` the ordered eigenvectors of the
cutoff operators `B_K` and `l` a subsequence, this is how [FV] §4 (fv:282–286) passes the magnetic
projections `P_{m,K}` to the limit, "extracting the finitely many matrices on each finite block". -/
def TendstoInMatrix {ι : Type*} {H : ι → Type*} [∀ K, NormedAddCommGroup (H K)]
    [∀ K, InnerProductSpace ℂ (H K)] (v : ∀ K, ℕ → H K) (A : ∀ K, H K →L[ℂ] H K)
    (l : Filter ι) (B : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) : Prop :=
  ∀ i j, Tendsto (fun K ↦ ⟪v K i, A K (v K j)⟫_ℂ) l (𝓝 ⟪lp.single 2 i 1, B (lp.single 2 j 1)⟫_ℂ)

/-- **Matrix entries converge along a common subsequence**: for contractions `A K m` of Hilbert
spaces `H K`, indexed by a countable type, and vectors `v K i` of norm at most `1`, there is a
subsequence `φ` along which every matrix entry `⟪v K i, A K m (v K j)⟫` converges.  The entries lie
in the closed unit disc, and there are countably many of them
(`exists_strictMono_forall_tendsto_of_isCompact`).  This is the extraction of [FV] §4 (fv:282:
"we may extract the finitely many matrices on each finite block simultaneously"). -/
theorem exists_strictMono_tendsto_inner {Λ : Type*} [Countable Λ] {H : ℕ → Type*}
    [∀ K, NormedAddCommGroup (H K)] [∀ K, InnerProductSpace ℂ (H K)] {v : ∀ K, ℕ → H K}
    (hv : ∀ K i, ‖v K i‖ ≤ 1) {A : ∀ K, Λ → H K →L[ℂ] H K} (hA : ∀ K m, ‖A K m‖ ≤ 1) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ m i j, ∃ a : ℂ,
      Tendsto (fun K ↦ ⟪v K i, A K m (v K j)⟫_ℂ) (map φ atTop) (𝓝 a) := by
  obtain ⟨φ, hφ, a, -, h⟩ := exists_strictMono_forall_tendsto_of_isCompact
    (s := fun _ : Λ × ℕ × ℕ ↦ Metric.closedBall (0 : ℂ) 1) (fun _ ↦ isCompact_closedBall _ _)
    (x := fun K p ↦ ⟪v K p.2.1, A K p.1 (v K p.2.2)⟫_ℂ) fun K p ↦ by
      rw [mem_closedBall_zero_iff]
      calc ‖⟪v K p.2.1, A K p.1 (v K p.2.2)⟫_ℂ‖
          ≤ ‖v K p.2.1‖ * (‖A K p.1‖ * ‖v K p.2.2‖) :=
            (norm_inner_le_norm _ _).trans (by gcongr; exact (A K p.1).le_opNorm _)
        _ ≤ 1 * (1 * 1) := by gcongr <;> simp [hv, hA]
        _ = 1 := by norm_num
  exact ⟨φ, hφ, fun m i j ↦ ⟨a (m, i, j), tendsto_map'_iff.2 (h (m, i, j))⟩⟩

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
