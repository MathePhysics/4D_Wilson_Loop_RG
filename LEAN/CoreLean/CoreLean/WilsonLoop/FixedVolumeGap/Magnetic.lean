module

public import CoreLean.WilsonLoop.FixedVolumeGap.Flux
public import CoreLean.WilsonLoop.FixedVolumeGap.Sectors
public import CoreLean.WilsonLoop.FixedVolumeGap.Spectrum
public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.InnerSubseq
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Operator.HilbertSchmidtNorm

/-!
# The magnetic clause of the mass gap at fixed spatial volume

[FV] `thm:main` (upstream's `drafts/FINITE_VOLUME_MASS_GAP.tex`, fv:61–62): "On each common
extraction of the magnetic projections every spatial class survives and has a simple lowest state.
Only the zero class attains energy zero."

The magnetic projections `P_{m,K}` (fv:276) are the multiplications by the indicators of the
fields of the spatial torus with the flux label `m ∈ Γ³` (`FluxLabelling.projection`), for the
universal cover `π : G̃ → G` and `Γ = ker π`.  They nearly commute with `B_K`
(`‖[P_{m,K}, B_K]‖_HS = o(1)`), and [FV] extracts their matrices on the finite blocks of the
spectrum along a subsequence, "simultaneously" for all `m` (a common extraction); the limits are
orthogonal projections `P_m` on the limiting space, summing to the identity and commuting with
`H_R` (fv:282–286).  [FV] does not assert that the limit is independent of the extraction
(fv:297), and the clause is stated for each one.

## Main definitions

* `CoreLean.WilsonLoop.MagneticSectorsAt G L mT u β`: the magnetic clause of [FV] `thm:main` at the
  spatial period `R = 2 u L^{m_T}` for the couplings `β_K`.
* `CoreLean.WilsonLoop.MagneticCommutatorsVanish G L mT β`: [FV]'s commutator estimate
  `‖[P_{m,K}, B_K]‖_HS = o(1)` (fv:278), from which the limiting projections commute with `H_R`.

## Implementation notes

The limiting space is `ℓ²(ℕ)`, with the Hamiltonian `H_R e_i = E_i e_i` of `IsGappedLimit`
(`FixedVolumeGapAt`); the cutoff operators are read in ordered eigenvectors `v_{i,K}` of `B_K`
(`ContinuousLinearMap.IsOrderedEigenvectors`), and the matrix entries `⟪v_{i,K}, P_{m,K} v_{j,K}⟫`
converge along the extraction to those of `P_m` (`TendstoInMatrix`).  The choice of the
eigenvectors inside a degenerate eigenspace is free, as [FV]'s "extraction of the matrices" leaves
it.  The clause quantifies over every universal cover, every threshold `δ ∈ (0, δ₀]` and range
`D ≥ D₀` of the flux classes, every flux labelling, every choice of the eigenvectors and every
extraction along which all the matrix entries converge.  None of these quantifiers is vacuous:
universal covers exist (`GaugeGroup.exists_universalCover`, from
`GaugeGroup.finite_fundamentalGroup_of_isSimple` and
`ContinuousMonoidHom.exists_unitary_apply_ne_one`), flux labellings exist
(`FluxLabelling.nonempty`), and for an infinite group and `β_K ≥ 0`,
`exists_isOrderedEigenvectors_halfPeriodTransfer` applies the spectral theorem
`IsCompactOperator.exists_isOrderedEigenvectors` to `B_K`; its positivity input
`transfer_isPositive` remains open.  A common extraction exists
(`exists_strictMono_tendsto_projection`) since the countably many entries are bounded by `1`.

## Main statements

* `CoreLean.WilsonLoop.exists_strictMono_tendsto_projection`: the matrix entries of the magnetic
  projections in orthonormal families converge along a common subsequence.
-/

@[expose] public section

open Filter Topology

open scoped NNReal InnerProductSpace

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} (G : GaugeGroup N) [CompactSpace G.carrier] (L mT : ℕ) [NeZero L]

/-- **The magnetic clause of the mass gap at fixed spatial volume** ([FV] `thm:main`, fv:61–62)
at the spatial period `R = 2 u L^{m_T}` for the couplings `β_K = β K`.  For every universal cover
`c` of `G`, every small threshold `δ` and every large range `D` of the flux classes
(`UniversalCover.fluxClasses`), every flux labelling `ℓ_K` of the spatial cube at each cutoff
(with its magnetic projections `P_{m,K}`, `m ∈ Γ³`), every choice of ordered eigenvectors
`v_{·,K}` of `B_K`, the limiting energies `E` (`IsGappedLimit`), and every extraction `φ` along
which all the matrix entries `⟪v_{i,K}, P_{m,K} v_{j,K}⟫` converge: the limits are the matrices
of a sector decomposition `(P_m)_{m ∈ Γ³}` of `H_R e_i = E_i e_i` (orthogonal projections, summing
to the identity, commuting with `H_R`) in which every class survives and has a simple lowest
state, and only the zero class has the lowest energy `0` (`HasMagneticSectors`). -/
def MagneticSectorsAt (u : ℝ) (β : ℕ → ℝ) : Prop :=
  ∀ c : G.UniversalCover, ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ, 0 < δ → δ ≤ δ₀ → ∃ D₀ : ℕ, ∀ D, D₀ ≤ D →
    ∀ (ℓ : ∀ K, FluxLabelling c δ D (spatialSides L mT K))
      (v : ∀ K, ℕ → MeasureTheory.Lp ℂ 2 (torusHaar G (spatialSides L mT K))),
      (∀ K, (halfPeriodTransfer G L mT β K).IsOrderedEigenvectors (v K)) →
      ∀ E : ℕ → ℝ≥0, IsGappedLimit (cutoffEnergies G L mT u β) E →
      ∀ φ : ℕ → ℕ, StrictMono φ →
        (∀ m i j, ∃ a : ℂ,
          Tendsto (fun K ↦ ⟪v K i, (ℓ K).projection m (v K j)⟫_ℂ) (map φ atTop) (𝓝 a)) →
        ∃ P : (CoordinatePlane 3 → c.Γ) → lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2,
          (∀ m, TendstoInMatrix v (fun K ↦ (ℓ K).projection m) (map φ atTop) (P m)) ∧
            IsSectorDecomposition E P ∧ HasMagneticSectors E P

/-- **The magnetic projections nearly commute with the half-period operator** ([FV] §4, fv:278):
for every universal cover, every small threshold `δ` and every large range `D` of the flux
classes, every flux labelling `ℓ_K` and every class `m ∈ Γ³`,
`‖[P_{m,K}, B_K]‖²_HS → 0` as `K → ∞`.  [FV]: closing two half-periods,
`‖[P_{m,K}, B_K]‖²_HS = 𝔼_{K,C_R} |𝟙{m(0) = m} - 𝟙{m(R/2) = m}|²`, the probability that the labels
of the slices `0` and `R/2` of the four-dimensional cube `C_R` differ; on the sparse event of
`lem:sparse` and `lem:correction` both slices have the single flux class of the four-dimensional
field (the periods of a cocycle do not depend on the slice, `TorusCochain.planeSum_eq_period`), and
the event has probability `1 - o(1)`.  Stated for every flux labelling, as `MagneticSectorsAt`. -/
def MagneticCommutatorsVanish (β : ℕ → ℝ) : Prop :=
  ∀ c : G.UniversalCover, ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ, 0 < δ → δ ≤ δ₀ → ∃ D₀ : ℕ, ∀ D, D₀ ≤ D →
    ∀ (ℓ : ∀ K, FluxLabelling c δ D (spatialSides L mT K)) (m : CoordinatePlane 3 → c.Γ),
      Tendsto (fun K ↦ ((ℓ K).projection m * halfPeriodTransfer G L mT β K -
        halfPeriodTransfer G L mT β K * (ℓ K).projection m).hilbertSchmidtNormSq) atTop (𝓝 0)

variable {G L mT}

/-- **The extractions of the magnetic clause exist**: for orthonormal families `v_K` (such as the
ordered eigenvectors of `B_K`) and flux labellings `ℓ_K`, all the matrix entries
`⟪v_{i,K}, P_{m,K} v_{j,K}⟫` converge along a common subsequence ([FV] §4, fv:282), as the
`P_{m,K}` are orthogonal projections and the classes `m ∈ Γ³` are finitely many. -/
theorem exists_strictMono_tendsto_projection {c : G.UniversalCover} {δ : ℝ} {D : ℕ}
    (ℓ : ∀ K, FluxLabelling c δ D (spatialSides L mT K))
    {v : ∀ K, ℕ → MeasureTheory.Lp ℂ 2 (torusHaar G (spatialSides L mT K))}
    (hv : ∀ K, Orthonormal ℂ (v K)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ m i j, ∃ a : ℂ,
      Tendsto (fun K ↦ ⟪v K i, (ℓ K).projection m (v K j)⟫_ℂ) (map φ atTop) (𝓝 a) :=
  exists_strictMono_tendsto_inner (A := fun K m ↦ (ℓ K).projection m)
    (fun K i ↦ ((hv K).1 i).le) fun K m ↦ ((ℓ K).isStarProjection_projection m).norm_le

end WilsonLoop

end CoreLean
