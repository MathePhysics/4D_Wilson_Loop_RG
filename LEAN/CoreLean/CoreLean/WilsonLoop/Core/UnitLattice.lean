import CoreLean.WilsonLoop.Core.StepPoint
import CoreLean.WilsonLoop.Core.UnitCovariance

/-!
# The covariance of the unit lattice of a step: `thm:unit-lattice`(i), (ii), (iv)

In the setting of a step of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`,
`def:step-setting`), the form of the unit lattice `Δ^{(n)}` and its covariance `C^{(n)}(Λ)`
(`def:unit-form`) are the objects of `Core/UnitForm.lean` and `Core/UnitCovariance.lean` at the
data of the step (`DomainSeq.stepData`, `Core/StepUnitData.lean`).  This file states
`thm:unit-lattice`(i) (positivity), (ii) (decay) and (iv) (gauge covariance) at the points of a
step (`StepPoint`, `Core/StepPoint.lean`), and proves from (i) that the covariance is defined.

## Main statements

* `CoreLean.WilsonLoop.DomainSeq.unitLattice_positivity`: `thm:unit-lattice`(i).
* `CoreLean.WilsonLoop.DomainSeq.unitLattice_posDef`: the form of `def:unit-form`(iii) is positive
  definite on the functions on every `T ⊆ 𝖻^*(𝒪)`, in particular on `𝖻^*(Λ)`, so that `C^{(n)}(Λ)`
  and `μ_{C^{(n)}(Λ)}` are defined; proved from (i).
* `CoreLean.WilsonLoop.DomainSeq.unitLattice_decay`: `thm:unit-lattice`(ii).
* `CoreLean.WilsonLoop.DomainSeq.unitLattice_covariance`: `thm:unit-lattice`(iv), the gauge
  transformations, at every pair at which the transports read by the form are means
  (`UnitFormData.HasMeanTransports`).

## Implementation notes

* **The background** is the minimiser of the torus in the axial gauge (`stepBackground`), as in
  `def:step-setting`(iii); the statements hold for every transport rule `𝔱` of the axial gauge, of
  which the Core uses the mean transports.
* **The numbers.**  The numbers `γ₀, δ₃, a₉, B₇` depend on `L` and `G` only, and on the numbers
  `a^v_0, a^v_1, B_3` of `thm:minimiser`, which depend on `L` and `G` only.  The block size `M_c`
  of `def:minimal-sequence` (`eq:layer-condition`), with the condition `M_* ≥ L² M_c` of
  `def:block-size` under which the step is taken, is not formalised and is quantified with them.
  The parts of the theorem are stated separately, each with its own numbers: a smaller `a₉` and a
  larger `M_c` serve all of them.
* **The domains `Λ`** are the subsets of `𝒪` which are unions of cubes of `π_{n+1}`, the cubes of
  the grid of the order `e + n + 1` (`M = L^e`), as in `DomainSeq.isUnion`.
* **The distance** of the kernels is the supremum distance of the torus `T^{(n)}`, in the unit
  `a_n`; the Core's `|b_- - b'_-| / a_n` is equivalent to it up to a factor `2`, absorbed into
  `δ₃`.
* **Covariance.**  (iv) is stated at every pair of the fine lattice at which the transports read
  by the form are the means of `lem:group-mean` (`UnitFormData.HasMeanTransports`): those of the
  averages `M^j(𝐔)`, `j < n`, read by the operators `Q`, `Q'` and `𝖢^{(2)}` of the old sequence
  on the cones below its layers, and those of `V^{(n)}` at the blocks of `Γ_{n+1}`.  The
  transports are the only objects of the form whose total definitions are not covariant
  otherwise; this is the Core's "pair at which the operators [...] exist" of `def:unit-form`.  The
  covariance under the isometries of the torus is not stated: there is no API of the isometries of
  the torus.

## References

* Core, `def:step-setting`, `def:minimal-sequence`, `def:block-size`, `def:unit-form`,
  `def:unit-walks`(iii), `thm:unit-lattice`, `thm:minimiser`, `lem:group-mean`.
-/

open Finset MeasureTheory ProbabilityTheory

open scoped ComplexOrder

noncomputable section

namespace CoreLean

variable {N : ℕ}

namespace WilsonLoop

open _root_.CoreLean.GaugeGroup Scales

/-! ### `thm:unit-lattice` -/

namespace DomainSeq

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}

/-- **`thm:unit-lattice`(i), positivity**: there are numbers `γ₀ > 0` and `a₉ > 0` (and the block
size `M_c ≥ L`), depending on `L` and `G` only, such that in the setting of a step with data
regular with a constant `ε₁`, `M ε₁ ≤ a₉` (`StepPoint.blockSmallSteps`), at the background,
`⟨C B̃, Δ^{(n)} C B̃⟩ ≥ γ₀ Σ_b tr B̃(b)²` for the functions `B̃` with values in `𝔤` on every set `T`
of bonds of `𝖻^*(𝒪)` (the functions on `𝖻^*(𝒪)` which vanish off `T`), in particular on
`𝖻^*(Λ)`.  The inequality is in the order of `ℂ`: the form is real there. -/
theorem unitLattice_positivity (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ))
    (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) (a₀v a₁v B₃ : ℝ) :
    ∃ γ₀ > (0 : ℝ), ∀ᶠ p : StepPoint G in StepPoint.blockSmallSteps hr hG L,
      p.a₀v = a₀v → p.a₁v = a₁v → p.B₃ = B₃ →
      ∀ T ⊆ p.S.unitStarBonds p.n p.succ_le_k (p.D.Ω (p.n + 1)), ∀ B : T → LieSpace hG,
        ((γ₀ * fluctPairing T (LieSpace hG) B B : ℝ) : ℂ) ≤
          unitForm hG (p.backgroundData hr hG) ((p.backgroundData hr hG).proj (lieForm hG T B))
            ((p.backgroundData hr hG).proj (lieForm hG T B)) := by
  sorry

/-- **The covariance of the unit lattice is defined** (Core, `def:unit-form`(iii), from
`thm:unit-lattice`(i)): in the setting of `unitLattice_positivity`, the form
`B̃ ↦ ⟨C B̃, Δ^{(n)} C B̃⟩` at the background is positive definite on the functions on every set
`T ⊆ 𝖻^*(𝒪)`, in particular on `𝖻^*(Λ)`; so `C^{(n)}(Λ)` is its inverse and `μ_{C^{(n)}(Λ)}` is a
probability measure (`unitGamma_mul_unitCovariance`, `isProbabilityMeasure_unitGaussian`). -/
theorem unitLattice_posDef (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ))
    (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) (a₀v a₁v B₃ : ℝ) :
    ∀ᶠ p : StepPoint G in StepPoint.blockSmallSteps hr hG L,
      p.a₀v = a₀v → p.a₁v = a₁v → p.B₃ = B₃ →
      ∀ T ⊆ p.S.unitStarBonds p.n p.succ_le_k (p.D.Ω (p.n + 1)),
        (unitRealForm hG (p.backgroundData hr hG) T).PosDef := by
  obtain ⟨γ₀, hγ₀, h⟩ := unitLattice_positivity hGc hconn hr hG L a₀v a₁v B₃
  refine h.mono fun p hp h₀ h₁ h₃ T hT B hB ↦ ?_
  have hle := (Complex.le_def.1 (hp h₀ h₁ h₃ T hT B)).1
  rw [Complex.ofReal_re] at hle
  rw [unitRealForm_apply]
  exact (mul_pos hγ₀ (fluctPairing_self_pos hB)).trans_le hle

/-- **`Γ = C^* Δ^{(n)} C` is positive definite on the functions on `𝖻^*(𝒪)`** at the background of
a step (Core, `thm:unit-lattice`(i), the case `T = 𝖻^*(𝒪)` of `unitLattice_posDef`): the form on
the bonds `𝖻'^*` of the data of the step (`starBonds_stepCoordinateSets`).  On the torus setting
of `thm:small-field-step` this is the form `Γ` of `eq:step-torus-identity`. -/
theorem unitLattice_posDef_starBonds (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ))
    (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) (a₀v a₁v B₃ : ℝ) :
    ∀ᶠ p : StepPoint G in StepPoint.blockSmallSteps hr hG L,
      p.a₀v = a₀v → p.a₁v = a₁v → p.B₃ = B₃ →
      (unitRealForm hG (p.backgroundData hr hG) (p.backgroundData hr hG).sets.starBonds).PosDef :=
  (unitLattice_posDef hGc hconn hr hG L a₀v a₁v B₃).mono fun p h h₀ h₁ h₃ ↦
    h h₀ h₁ h₃ _ (p.D.starBonds_stepCoordinateSets p.n p.succ_le_k).subset

/-- **`thm:unit-lattice`(ii), decay**: there are numbers `δ₃ > 0`, `B₇` and `a₉ > 0` (and the
block size `M_c ≥ L`), depending on `L` and `G` only, such that in the setting of a step with data
regular with a constant `ε₁`, `M ε₁ ≤ a₉` (`StepPoint.blockSmallSteps`), at the background, the
kernels of `C^* Δ^{(n)} C` on `𝖻^*(𝒪)` and of the covariance `C^{(n)}(Λ)` on `𝖻^*(Λ)`, for every
`Λ ⊆ 𝒪` which is a union of cubes of `π_{n+1}`, satisfy
`‖𝒦(b, b')‖ ≤ B₇ e^{-δ₃ |b_- - b'_-| / a_n}`, the distance taken in the supremum norm of
`T^{(n)}`. -/
theorem unitLattice_decay (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ))
    (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) (a₀v a₁v B₃ : ℝ) :
    ∃ δ₃ > (0 : ℝ), ∃ B₇ : ℝ, ∀ᶠ p : StepPoint G in StepPoint.blockSmallSteps hr hG L,
      p.a₀v = a₀v → p.a₁v = a₁v → p.B₃ = B₃ →
      (∀ b b' : p.S.unitStarBonds p.n p.succ_le_k (p.D.Ω (p.n + 1)),
        ‖(blockKernel (unitGamma hG (p.backgroundData hr hG)
            (p.S.unitStarBonds p.n p.succ_le_k (p.D.Ω (p.n + 1)))) b b').toContinuousLinearMap‖ ≤
          B₇ * Real.exp (-δ₃ * Blocks.dinf b.1.2 b'.1.2)) ∧
      ∀ Λ : Finset (Site p.S.size), Λ ⊆ p.D.Ω (p.n + 1) →
        (p.S.grid (p.e + (p.n + 1)) p.e_add_succ_le).IsUnion Λ →
        ∀ b b' : p.S.unitStarBondsIn p.n p.succ_le_k (p.D.Ω (p.n + 1)) Λ,
          ‖(blockKernel (unitCovariance hG (p.backgroundData hr hG)
              (p.S.unitStarBondsIn p.n p.succ_le_k (p.D.Ω (p.n + 1)) Λ))
              b b').toContinuousLinearMap‖ ≤
            B₇ * Real.exp (-δ₃ * Blocks.dinf b.1.2 b'.1.2) := by
  sorry

/-- **`thm:unit-lattice`(iv), gauge covariance**: at every pair `(U, J)` of the fine lattice at
which the transports read by the form are the means of `lem:group-mean`
(`UnitFormData.HasMeanTransports`: those of the averages `M^j(U)` read by the operators of the old
sequence, and those of `V^{(n)} = M^n(U)` at the blocks of `Γ_{n+1}`), under a gauge
transformation `u` of `T^{(0)}` with values
in `G` applied to the pair, `(U, J) ↦ (U^u, Ad_u J)`, the form `Δ^{(n)}` at the transformed pair is
that at the pair conjugated by the values `v` of `u` at the sites of `T^{(n)}`,
`Δ^{(n)}_{(U^u, Ad_u J)}(Ad_v B, Ad_v B') = Δ^{(n)}_{(U, J)}(B, B')`, and the operator `Γ_T` and
the covariance `C^{(n)}` on the functions on every set `T` of bonds (`C^{(n)}(Λ)` for
`T = 𝖻^*(Λ)`) at the transformed pair are those at the pair conjugated by `v`:
`Γ'_T Ad_v = Ad_v Γ_T`, `C'^{(n)} Ad_v = Ad_v C^{(n)}`, which is the conjugation of their
kernels. -/
theorem unitLattice_covariance (hG : G.LieInput) {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ}
    (D : DomainSeq S e he R) [NeZero R] (r : ℝ) (n : ℕ) (hn : n + 1 ≤ S.k)
    (U : Config N S.size) (J : Form1 N S.size)
    (hU : (D.stepData r n hn U J).HasMeanTransports)
    (u : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) (hu : ∀ x, u x ∈ G.carrier) :
    (∀ B B' : Form1 N (S.L * S.cellNum (n + 1)),
      unitForm hG (D.stepData r n hn (U.gauge u) (AdF1 u J))
          (AdF1 (S.unitGauge n hn u) B) (AdF1 (S.unitGauge n hn u) B') =
        unitForm hG (D.stepData r n hn U J) B B') ∧
    ∀ (T : Finset (Fin 4 × Site (S.L * S.cellNum (n + 1)))) (B B' : T → LieSpace hG),
      lieForm hG T B' = AdF1 (S.unitGauge n hn u) (lieForm hG T B) →
        lieForm hG T (unitGamma hG (D.stepData r n hn (U.gauge u) (AdF1 u J)) T B') =
            AdF1 (S.unitGauge n hn u) (lieForm hG T (unitGamma hG (D.stepData r n hn U J) T B)) ∧
          lieForm hG T (unitCovariance hG (D.stepData r n hn (U.gauge u) (AdF1 u J)) T B') =
            AdF1 (S.unitGauge n hn u)
              (lieForm hG T (unitCovariance hG (D.stepData r n hn U J) T B)) := by
  sorry

end DomainSeq

end WilsonLoop

end CoreLean
