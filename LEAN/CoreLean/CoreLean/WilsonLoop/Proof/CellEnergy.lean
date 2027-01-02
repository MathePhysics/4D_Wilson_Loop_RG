module

public import CoreLean.WilsonLoop.Core.ActionFamily
public import CoreLean.WilsonLoop.Core.CellEnergy
public import CoreLean.WilsonLoop.Core.CellEnergyOrigin
public import CoreLean.WilsonLoop.Core.CellPolarisation
public import CoreLean.WilsonLoop.Core.FamilyNearBounds
public import CoreLean.WilsonLoop.Core.PairSettingNumbers
public import CoreLean.WilsonLoop.Core.PairSpaceNearTrivial
public import CoreLean.WilsonLoop.Core.PartialPolarisation
public import CoreLean.WilsonLoop.Core.PolarisationSymmetry
public import CoreLean.WilsonLoop.Core.RegularValues
public import CoreLean.WilsonLoop.Core.SmoothPair
public import CoreLean.WilsonLoop.Core.SpacingsWeightedDistance
public import CoreLean.WilsonLoop.Core.SubActionMoments
public import CoreLean.WilsonLoop.Core.TwoPointMoments
public import CoreLean.WilsonLoop.Proof.FamilyTotalSetting
import CoreLean.WilsonLoop.Proof.CubeSystem

/-!
# The energy of an affine field in a cell is exponentially small — Core `lem:cell-energy`

Core `lem:cell-energy` (`Continuum Limit Drafts/BALABAN_CORE.tex`, `sec:regular-values`): for a
family `𝐄` of regular terms of the scale `j` and a coefficient `β_j` of it with a reference length
`ℓ_r`, the second-order part `𝔈_□(F̂)` of the sum of a cell `□` of `π_j`, less the counterterm, at
the affine field `L^{F̂}` of constant curvature is at most

`C_e E₀ (M⁸ N⁸ e^{−δ_e N} + M¹⁰ e^{−δ_e N_r}) a_j⁴ |F̂|²`,

`N = ℓ_𝕋/a_j`, `N_r = ℓ_r/a_j`.  This is the statement by which the counterterm cancels the terms of
the second order in the proof of `eq:theorem-two` (`Proof/RegularValues.lean`).

## Main definitions

* `DensityConstants.IsCovariantFamily`: the total of a family at the minimal configurations of the
  torus is invariant under the isometries of `T^{(j)}`, the clause (iv) of Core `def:regular-terms`.

## Main statements

* `exists_norm_cellEnergy_le`: **Core `lem:cell-energy`**.
* `Density.IsStepFamilies.isCovariantFamily`: the first family of a step has the covariance if the
  step functional has it.

## Implementation notes

* **The block size `M_c`.**  The pair spaces of the family are built with the sequences of the block
  size `M_c = L^{m_c}`, and the decay of the minimal configurations of the affine data
  (`exists_xNormF_landauResponse_zoneT_le`) is known for `M_c` beyond a threshold which depends on
  the group and `L` only.  So the statement gives this threshold first.
* **The covariance is needed.**  `RegularFamily.IsRegular` does not contain the clause (iv) of
  `def:regular-terms` (ledger #85), and without the reflections the lemma is false: a density
  `∑ tr F_{μν} F_{μκ}`, `ν ≠ κ`, is invariant under the gauge transformations, the translations and
  the permutations of the coordinates, but is not a multiple of the action.  The clause enters only
  through the coefficients `Π(b, b')` of `prop:polarisation`(ii), (iv), so it is asked of the total
  at the minimal configurations near the trivial one.
* **The radii and the bound.**  The numbers of the family are any `α₀, α₁ > 0`, `κ` beyond the
  threshold of `prop:polarisation` and `E₀`, not only those of the first family: the Core applies
  the lemma also to the second family with its own bound and coefficient.
* **What the constants depend on**: the group, `L`, the numbers of the spaces of pairs, the block
  size `M`, `α₀`, `α₁`, `κ` and the number `K₉` of the coefficients with a reference length; not on
  the torus, the scale, the family, `E₀`, `β_j` or `ℓ_r`.  They do not depend on the numbers of
  `thm:minimiser` in `c` either: these enter through the germ of the minimal configurations at the
  trivial data only, which is the same for all of them (`eventuallyEq_torusMovedMinimiser`,
  `DensityConstants.eventuallyEq_familyTotal`).
* **The derivative is that of the terms.**  A family is constrained on the spaces of pairs only,
  and `𝔈_□` is a derivative along a line of pairs.  The line stays in the spaces near `s = 0`, for
  every set of sites (`eventually_ofCurrent_expMul_mem_pairSpace`), where the terms are holomorphic
  (`RegularFamily.IsRegular.analyticAt_cellSum_expMul`), so no free value of a term is read.  The
  same holds for the minimal configurations near the trivial data
  (`eventually_ofCurrent_zoneE_mem_pairSpace`).
* **The step "The kernel of the cell"** uses the polarisation of a part of the terms
  (`Core/PartialPolarisation.lean`).  The Core takes the kernel of all the domains with a base point
  in the cell and says that it is invariant under the permutations of the coordinates about the
  centre.  Clause (v) of `def:regular-terms`, which this needs, holds for the domains in less than
  half the torus only.  So the part to take is that of the domains in `Q_c`, as in `𝔈_□`: `Q_c` is
  invariant, and its domains lie in less than half the torus.  The other domains then enter in the
  sum over the translations of the grid, where the Core has their error anyway.
  The family of the lemma has the facts of the single terms which this step uses
  (`exists_hasNearBounds_toTermFamily`, Core `prop:near-derivatives`), with constants which depend
  on `α₀`, `α₁` through `min{α₀, α₁, a}`: the lemma asks no smallness of `α₀`, `α₁`, and
  `prop:near-derivatives` asks `α₀, α₁ ≤ a₆`.
* **The counterterm** is a part of the family.  The functions `β_j A(h_z, ·)` form a family of
  regular terms on the smaller spaces with `√N α₀ ≤ ½`, and so does the family of the lemma less its
  counterterm (`RegularFamily.IsRegular.subAction_pairSpace`); the sum of the cell is the sum of the
  terms of this family (`RegularFamily.cellSum_siteBox_eq_sum_sumIn`).
* **The cell at the origin.**  The translations of the grid carry every cell to the one at the origin
  (`exists_norm_cellEnergy_le_origin`), where the kernel is taken.
* **The step "The moments"** of the proof is `IsCellKernel.norm_pairMoment_le`
  (`Core/TwoPointMoments.lean`).

## References

* Core `lem:cell-energy`, `def:regular-terms`(iv), `prop:polarisation`,
  `def:reference-coefficient`.
-/

@[expose] public section

open Filter
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open RetainedSmallField Lattices SeqDom SequenceIndex MultiscaleAverages

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-- **The covariance of the sum of a family under the isometries of the torus** (Core
`def:regular-terms`(iv)): the total `B ↦ ∑_z 𝐄(𝕋, U_{j+1}(e^{iB}), z)` of a family of the scale
`j + 1` at the minimal configurations of the torus sequence (`familyTotal`) is invariant, for `B`
near `0`, under the isometries of the lattice `T^{(j+1)}` (`LatticeSymm`), which act on the unit
fields by `LatticeSymm.fieldEquiv`. -/
def DensityConstants.IsCovariantFamily {C : CubeSystem} (c : DensityConstants C G) {j : ℕ}
    (hj : j + 1 ≤ C.k) (E : RegularFamily N (C.pi (j + 1) hj) (C.cells (j + 1) hj)) : Prop :=
  ∀ h : LatticeSymm (C.cellNum (j + 1)),
    c.familyTotal hj E ∘ h.fieldEquiv (GaugeGroup.LieSpace c.hG) =ᶠ[𝓝 0] c.familyTotal hj E

/-- **The first family of a step is covariant if the step functional is** (Core
`eq:step-torus-identity`): the total of the family is the step functional up to a constant. -/
theorem Density.IsStepFamilies.isCovariantFamily {C : CubeSystem} {c : DensityConstants C G}
    {n : ℕ} {ϱ : Density C G n} {D₀ : DensityCouplings N C} {hk : n < C.k}
    {E Ec : RegularFamily N (C.pi (n + 1) hk) (C.cells (n + 1) hk)}
    (h : ϱ.IsStepFamilies c D₀ hk E Ec)
    (hstep : ∀ g : LatticeSymm (C.cellNum (n + 1)),
      c.stepFunctional D₀.coupling D₀.β n hk ∘ g.fieldEquiv (GaugeGroup.LieSpace c.hG) =ᶠ[𝓝 0]
        c.stepFunctional D₀.coupling D₀.β n hk) :
    c.IsCovariantFamily hk E := fun g ↦ by
  obtain ⟨a, ha⟩ := h.exists_familyTotal_first_eq
  have hcont : Tendsto (g.fieldEquiv (GaugeGroup.LieSpace c.hG)) (𝓝 0) (𝓝 0) := by
    simpa using (g.fieldEquiv (GaugeGroup.LieSpace c.hG)).continuous.tendsto 0
  filter_upwards [ha, hcont.eventually ha, hstep g] with B h₁ h₂ h₃
  simp only [Function.comp_apply] at h₂ h₃ ⊢
  rw [h₁, h₂, h₃]

/-- The factor of the terms which are exponentially small in the number of the points of the torus,
in the proof of `exists_norm_cellEnergy_le`. -/
private def cellEnergyFactor (M q C₀ C₁ C₂ C₄ Cm c₁ c₃ : ℝ) : ℝ :=
  C₁ * (Cm / q ^ 2 * M ^ 4 + M ^ 4 * Cm + M ^ 4 * C₄ * Cm / 4 * c₁ + 11 * (C₀ * M ^ 4 * Cm * c₃) +
    C₀ * M ^ 4 * Cm) + C₂ * (Cm / q ^ 2) * M ^ 4 * c₁

/-- **The sum of the errors** in the proof of `exists_norm_cellEnergy_le`: each exponential `x_i`
with its power of the number `m` of the points is at most a multiple of `Z`. -/
private theorem cellEnergy_errors_le {M m g E₀ E₁ A q C₀ C₁ C₂ C₄ Cm K c₁ c₃ u Z x₁ x₂ x₃ x₄ x₅ : ℝ}
    (hM : 0 ≤ M) (hm : 0 ≤ m) (hg : 0 ≤ g) (hE₀ : 0 ≤ E₀) (hE₁0 : 0 ≤ E₁) (hA0 : 0 ≤ A)
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC₄ : 0 ≤ C₄) (hCm : 0 ≤ Cm)
    (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂) (hx₃ : 0 ≤ x₃) (hx₄ : 0 ≤ x₄) (hE₁ : E₁ ≤ Cm * E₀)
    (hA : A ≤ Cm * E₀) (b₁ : m ^ 2 * x₁ ≤ c₁ * Z) (b₂ : x₂ ≤ Z)
    (b₃ : (m + 2) ^ 3 * m ^ 10 * x₃ ≤ c₃ * Z) (b₄ : m ^ 10 * x₄ ≤ Z) (b₅ : x₅ ≤ Z)
    (b₆ : m ^ 10 * x₁ ≤ c₁ * Z) (b₇ : (m + 2) ^ 13 * x₃ ≤ c₃ * Z) :
    C₁ * g * (E₁ / q ^ 2 * M ^ 4 * x₂ +
        (M ^ 4 * (Cm * (K * E₀ * u + E₀ * x₅) + m ^ 4 * ((m / 2) ^ 2 * (C₄ * m ^ 4 * (A * x₁)))) +
          10 * (m + 2) ^ 13 * (C₀ * M ^ 4 * A * x₃)) +
        ((m + 2) ^ 3 * m ^ 10 * x₃ + m ^ 10 * x₄) * (C₀ * M ^ 4 * A)) +
      C₂ * (E₁ / q ^ 2) * M ^ 4 * x₁ * (m ^ 2 * g) ≤
    g * E₀ * (cellEnergyFactor M q C₀ C₁ C₂ C₄ Cm c₁ c₃ * Z + C₁ * (M ^ 4 * Cm * K) * u) := by
  have b₁0 : 0 ≤ m ^ 2 * x₁ := by positivity
  have b₃0 : 0 ≤ (m + 2) ^ 3 * m ^ 10 * x₃ := by positivity
  have b₄0 : 0 ≤ m ^ 10 * x₄ := by positivity
  have b₆0 : 0 ≤ m ^ 10 * x₁ := by positivity
  have b₇0 : 0 ≤ (m + 2) ^ 13 * x₃ := by positivity
  calc _ = C₁ * g * (E₁ / q ^ 2 * M ^ 4 * x₂ + M ^ 4 * Cm * K * E₀ * u + M ^ 4 * Cm * E₀ * x₅ +
          M ^ 4 * C₄ / 4 * A * (m ^ 10 * x₁) + 10 * C₀ * M ^ 4 * A * ((m + 2) ^ 13 * x₃) +
          C₀ * M ^ 4 * A * ((m + 2) ^ 3 * m ^ 10 * x₃) + C₀ * M ^ 4 * A * (m ^ 10 * x₄)) +
        C₂ * (E₁ / q ^ 2) * M ^ 4 * g * (m ^ 2 * x₁) := by ring
    _ ≤ C₁ * g * (Cm * E₀ / q ^ 2 * M ^ 4 * Z + M ^ 4 * Cm * K * E₀ * u + M ^ 4 * Cm * E₀ * Z +
          M ^ 4 * C₄ / 4 * (Cm * E₀) * (c₁ * Z) + 10 * C₀ * M ^ 4 * (Cm * E₀) * (c₃ * Z) +
          C₀ * M ^ 4 * (Cm * E₀) * (c₃ * Z) + C₀ * M ^ 4 * (Cm * E₀) * Z) +
        C₂ * (Cm * E₀ / q ^ 2) * M ^ 4 * g * (c₁ * Z) := by gcongr
    _ = _ := by
      rw [cellEnergyFactor]
      ring

/-- **Core `lem:cell-energy`: the energy of an affine field in a cell.**  For a simple group there
is a threshold of the block size `M_c`, depending on the group and `L` only, and beyond it there are
numbers `C_e` and `δ_e > 0`, depending on the constants of the construction, with the following
property.  Let `𝐄` be a family of regular terms of the scale `j + 1` on the spaces of pairs with the
constants `(α₀, α₁, E₀, κ)`, covariant under the isometries of the torus
(`DensityConstants.IsCovariantFamily`), and let `β` be a coefficient of `𝐄` with the reference
length `ℓ_r`, `32 M a_k ≤ ℓ_r ≤ ℓ_𝕋`.  Let `□` be a cell, a cube of `π_{j+1}`, with the centre `c`,
`x₀` a site in `□`, `Q_c` the cube of the side `½ ℓ_𝕋` about `c`, and `F̂` an antisymmetric family
of elements of `𝔤` with `‖F̂_{κν}‖ ≤ f`.  Then, for `N = ℓ_𝕋/a_{j+1}`, `N_r = ℓ_r/a_{j+1}`,

`|𝔈_□(F̂)| ≤ C_e E₀ (M⁸ N⁸ e^{−δ_e N} + M¹⁰ e^{−δ_e N_r}) a_{j+1}⁴ f²`.

Here `ℓ_r` is measured in units of `a₀`, as in `DensityConstants.IsRefCoeff`, and `Q_c` is the set
of the sites within `¼ ℓ_𝕋` of `c`: a cube of `π_{j+1}` lies in the cube of the side `½ ℓ_𝕋`
exactly when its sites do.  The pairs of `e^{i a₀ s L^{F̂}}` lie in the spaces of pairs for `s` near
`0`, and the sum of the cell is holomorphic in `s` there
(`RegularFamily.IsRegular.analyticAt_cellSum_expMul`), so that `𝔈_□(F̂)` is the derivative of the
terms on their domains.

*The proof of the Core.*  The unit fields `B` near `0` of the cell have a kernel `K(b, b')`, the
second derivative at `0` of the sum of the cell at the minimal configurations.  It satisfies the
Ward identity (gauge invariance of each term), is symmetric, decays from the centre
(`prop:near-derivatives`), and is invariant under the permutations of the coordinates about `c`; its
sum over the translations of the grid `π_{j+1}` is `Π − β Π^a` up to an error, and the second
moments of `Π − β Π^a` vanish up to an error because `β` is a coefficient of `𝐄`.  Then the moments
of `K` vanish up to an error (`IsCellKernel.norm_pairMoment_le`), which is the statement for the
minimal configurations of the data of the affine field; and these differ from `e^{i a₀ L^{F̂}}` by a
gauge transformation and an error. -/
theorem exists_norm_cellEnergy_le [ConnectedSpace G.carrier] (hsimple : G.IsSimple) {L : ℕ}
    (hL : 49 ≤ L) : ∃ Mc : ℕ, ∀ {P₀ : DerivedConstants G.lieInput_of_compactSpace L}, P₀.Good →
    ∀ {βd : ℝ}, βd ≤ P₀.βb → ∀ (Br : ℝ) (mc eM : ℕ), Mc ≤ L ^ mc →
    ∀ {α₀ α₁ κ : ℝ}, 0 < α₀ → 0 < α₁ → polarisationKappa ≤ κ → ∀ K₉ : ℝ,
    ∃ Ce δe : ℝ, 0 < δe ∧ ∀ C : CubeSystem, C.L = L → C.eM = eM →
      ∀ (c : DensityConstants C G), c.minimiser.IsMinimalOrbit c.hr c.hG →
      ∀ Pp : PairSpaceParams N C G, Pp.HasNumbers P₀ βd Br mc →
      ∀ {j : ℕ} (hj : j + 1 ≤ C.k) (E : RegularFamily N (C.pi (j + 1) hj) (C.cells (j + 1) hj))
        {E₀ : ℝ},
        E.IsRegular G (fun X ↦ pairSpace Pp (j + 1) ((C.pi (j + 1) hj).unionSites X) α₀ α₁ α₀)
          E₀ κ → c.IsCovariantFamily hj E →
      ∀ {ℓr β : ℝ}, 32 * (C.M : ℝ) * C.L ^ C.k ≤ ℓr → ℓr ≤ C.size →
        c.IsRefCoeff K₉ ℓr hj E E₀ β →
      ∀ (b : (C.pi (j + 1) hj).Idx), ∀ x₀ ∈ (C.pi (j + 1) hj).sites b,
      ∀ {F : Fin 4 → Fin 4 → Matrix (Fin N) (Fin N) ℂ} {f : ℝ}, (∀ κ' ν, F κ' ν ∈ G.lie) →
        (∀ κ' ν, F ν κ' = -F κ' ν) → (∀ κ' ν, ‖F κ' ν‖ ≤ f) →
        ‖E.cellEnergy (C.spacing 0) c.hG β
            (siteBox ((C.pi (j + 1) hj).centre b) (C.size / 4))
            ((C.pi (j + 1) hj).sites b) x₀ F‖ ≤
          Ce * E₀ * ((C.M : ℝ) ^ 8 * (C.cellNum (j + 1) : ℝ) ^ 8 *
                Real.exp (-δe * C.cellNum (j + 1)) +
              (C.M : ℝ) ^ 10 * Real.exp (-δe * (ℓr / C.L ^ (j + 1)))) *
            C.spacing (j + 1) ^ 4 * f ^ 2 := by
  classical
  have hG : G.LieInput := G.lieInput_of_compactSpace
  obtain ⟨Mc, θ, hθ, hfine⟩ := exists_norm_sum_secondForm_cutoffAffine_le hsimple hG L
  refine ⟨Mc, fun {P₀} hP₀ {βd} hβd Br mc eM hMc {α₀ α₁ κ} hα₀ hα₁ hκ K₉ ↦ ?_⟩
  by_cases hT : ∃ R₀ : SeqDom, R₀.L = L
  swap
  · exact ⟨1, 1, one_pos, fun C hCL ↦ (hT ⟨C.seqDom, hCL⟩).elim⟩
  by_cases hβ : 0 < βd ∧ βd < 1
  swap
  · exact ⟨1, 1, one_pos, fun C _ _ c _ Pp hPp ↦
      (hβ ⟨hPp.βd_eq ▸ Pp.βd_pos, hPp.βd_eq ▸ Pp.βd_lt_one⟩).elim⟩
  obtain ⟨R₀, rfl⟩ := hT
  -- the constants
  obtain ⟨C₁, hC₁, hfine⟩ := hfine hβ.1 hβ.2
  obtain ⟨a, cf, ha, hcf, hfield⟩ := exists_hasFieldBounds_toTermFamily (G := G) hG R₀ P₀ hP₀
  have hN : 0 < √(N : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 (NeZero.pos N))
  obtain ⟨a₀, h₀, h₀α, h₀a, h₀N⟩ : ∃ a₀ : ℝ, 0 < a₀ ∧ a₀ ≤ α₀ ∧ a₀ ≤ a ∧ √N * a₀ ≤ 1 / 2 := by
    refine ⟨min (min α₀ a) (1 / (2 * √N)), lt_min (lt_min hα₀ ha) (by positivity),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _), ?_⟩
    calc √N * min (min α₀ a) (1 / (2 * √N)) ≤ √N * (1 / (2 * √N)) := by
          gcongr
          exact min_le_right _ _
      _ = 1 / 2 := by field_simp
  obtain ⟨a₁, h₁, h₁α, h₁a⟩ : ∃ a₁ : ℝ, 0 < a₁ ∧ a₁ ≤ α₁ ∧ a₁ ≤ a :=
    ⟨min α₁ a, lt_min hα₁ ha, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨Cm, δm, hCm, hδm, hmom⟩ := exists_subAction_moments hsimple (by omega) P₀ hP₀ eM h₀ h₁ h₀N
    hκ (abs_nonneg K₉)
  obtain ⟨C₀, hC₀, hker⟩ := exists_cellKernel hG (hsimple.simpleLie hG)
  obtain ⟨C₄, hC₄, hsum⟩ := exists_norm_sum_partialKernel_sub_le hG (hsimple.simpleLie hG)
  obtain ⟨C₂, hC₂, horigin⟩ := exists_norm_cellEnergy_le_origin (N := N) (G := G)
  have hδ := P₀.δ_pos
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = (R₀.L : ℝ) ^ eM := ⟨_, rfl⟩
  have hM1 : 1 ≤ M := by
    rw [hM]
    exact one_le_pow₀ (by exact_mod_cast R₀.Lpos)
  have hM0 : 0 < M := one_pos.trans_le hM1
  obtain ⟨ρ, hρ, hρδ, hρM⟩ : ∃ ρ : ℝ, 0 < ρ ∧ 2 * ρ ≤ P₀.δ / 2 ∧ 2 * ρ * M ≤ 1 := by
    refine ⟨min (P₀.δ / 4) (1 / (2 * M)), lt_min (by positivity) (by positivity),
      by linarith only [min_le_left (P₀.δ / 4) (1 / (2 * M))], ?_⟩
    calc 2 * min (P₀.δ / 4) (1 / (2 * M)) * M ≤ 2 * (1 / (2 * M)) * M := by
          gcongr
          exact min_le_right _ _
      _ = 1 := by field_simp
  have hθM : 0 < min θ M⁻¹ := lt_min hθ (inv_pos.2 hM0)
  obtain ⟨d, hd, hd₁, hd₂, hd₃, hd₄⟩ : ∃ d : ℝ, 0 < d ∧ 8 * d ≤ 1 / (4 * M) ∧
      2 * d ≤ min θ M⁻¹ * (3 / 16) ∧ 2 * d ≤ ρ / 4 ∧ 2 * d ≤ δm := by
    obtain ⟨t, ht⟩ : ∃ t, t = min (min (1 / (4 * M)) (min θ M⁻¹ * (3 / 16))) (min (ρ / 4) δm) :=
      ⟨_, rfl⟩
    have ht0 : 0 < t := by
      rw [ht]
      exact lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) hδm)
    have h1 : t ≤ 1 / (4 * M) := ht ▸ (min_le_left _ _).trans (min_le_left _ _)
    have h2 : t ≤ min θ M⁻¹ * (3 / 16) := ht ▸ (min_le_left _ _).trans (min_le_right _ _)
    have h3 : t ≤ ρ / 4 := ht ▸ (min_le_right _ _).trans (min_le_left _ _)
    have h4 : t ≤ δm := ht ▸ (min_le_right _ _).trans (min_le_right _ _)
    exact ⟨t / 8, by positivity, by linarith only [h1], by linarith only [h2, ht0],
      by linarith only [h3, ht0], by linarith only [h4, ht0]⟩
  obtain ⟨q, hq⟩ : ∃ q, q = cf * min a₀ a₁ := ⟨_, rfl⟩
  have hq0 : 0 < q := hq ▸ mul_pos hcf (lt_min h₀ h₁)
  obtain ⟨K₁, hK₁⟩ : ∃ K₁, K₁ = cellEnergyFactor M q C₀ C₁ C₂ C₄ Cm (Real.exp 4)
    (Real.exp (2 * ρ)) := ⟨_, rfl⟩
  have hK₁0 : 0 ≤ K₁ := by
    rw [hK₁, cellEnergyFactor]
    positivity
  refine ⟨K₁ * (2 ^ 13 * polyExpSup 13 d) + C₁ * (M ^ 4 * Cm * |K₉|), d, hd, ?_⟩
  intro C hCL hCe c hK Pp hPp j hj E E₀ hE hcov ℓr β hr hrT hβr b x₀ hx₀ F f hFl _ hF
  haveI : NeZero c.minimiser.R₂ := ⟨c.minimiser.R₂_pos.ne'⟩
  have hP := hPp.sameNumbers
  have hL28 : 28 ≤ C.L := by omega
  have hCM : ((C.M : ℕ) : ℝ) = M := by
    rw [hM, ← hCL, ← hCe]
    exact Nat.cast_pow _ _
  have hE' : E.IsRegular G (fun X ↦ pairSpace Pp (j + 1) ((C.pi (j + 1) hj).unionSites X) a₀ a₁ a₀)
      E₀ κ := hE.mono fun X ↦ pairSpace_mono h₀α h₁α h₀α
  have hE₀ : 0 ≤ E₀ :=
    hE'.nonneg fun _ ↦ ⟨_, PairOn.trivial_mem_pairSpace h₀.le h₁.le h₀.le⟩
  have hf : 0 ≤ f := (norm_nonneg _).trans (hF 0 0)
  have hLj : 0 < (C.L : ℝ) ^ (j + 1) := pow_pos (Nat.cast_pos.2 C.L_pos) _
  have hℓ : 0 ≤ ℓr := le_trans (by positivity) hr
  -- the number of the points of the torus
  have hnn := (C.pairSeq.cellNum_eq_nn hj).symm
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = C.cellNum (j + 1) := ⟨_, rfl⟩
  have hsize : C.L ^ (j + 1) * m = C.size := by
    rw [hm]
    exact C.L_pow_mul_cellNum (hj.trans (Nat.le_add_left ..))
  have h32 : 32 * C.M ≤ m := by
    have h1 : 32 * C.M * C.L ^ C.k ≤ C.size := by exact_mod_cast hr.trans hrT
    refine le_of_mul_le_mul_left (a := C.L ^ (j + 1)) ?_ (pow_pos C.L_pos _)
    calc C.L ^ (j + 1) * (32 * C.M) ≤ C.L ^ C.k * (32 * C.M) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right C.L_pos hj)
      _ = 32 * C.M * C.L ^ C.k := mul_comm _ _
      _ ≤ C.size := h1
      _ = _ := hsize.symm
  have hMpos := C.M_pos
  obtain ⟨D, hD, hD', hDm⟩ : ∃ D : ℕ, (D + 2) * (C.pi (j + 1) hj).side ≤ C.size / 4 ∧
      2 * (2 * ((D + 2) * (C.pi (j + 1) hj).side) + 1) < C.size ∧
      (m : ℝ) / (4 * M) - 4 ≤ D := by
    obtain ⟨p, hp⟩ : ∃ p, p = m / (4 * C.M) := ⟨_, rfl⟩
    have h1 : 8 ≤ p := by
      rw [hp, Nat.le_div_iff_mul_le (by omega)]
      omega
    have h2 : 4 * C.M * p ≤ m := hp ▸ Nat.mul_div_le _ _
    have h3 : 4 * (p * (C.pi (j + 1) hj).side) ≤ C.size := by
      rw [C.pi_side, ← hsize]
      calc 4 * (p * (C.M * C.L ^ (j + 1))) = C.L ^ (j + 1) * (4 * C.M * p) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ h2
    have h4 := (C.pi (j + 1) hj).side_pos
    have h5 : (p - 3 + 2) * (C.pi (j + 1) hj).side + (C.pi (j + 1) hj).side =
        p * (C.pi (j + 1) hj).side := by
      rw [← Nat.succ_mul]
      congr 1
      omega
    refine ⟨p - 3, by omega, by omega, ?_⟩
    have h6 : m < 4 * C.M * (p + 1) := by
      rw [hp]
      exact Nat.lt_mul_div_succ _ (by omega)
    have h7 : (m : ℝ) < 4 * M * (p + 1) := by
      rw [← hCM]
      exact_mod_cast h6
    rw [Nat.cast_sub (by omega)]
    have h8 : (m : ℝ) / (4 * M) < p + 1 := by
      rw [div_lt_iff₀ (by positivity)]
      linarith only [h7]
    push_cast
    linarith only [h8]
  -- the coefficient
  obtain ⟨u, hu⟩ : ∃ u, u = Real.exp (-(ℓr / (16 * M * C.L ^ (j + 1)))) := ⟨_, rfl⟩
  have hu0 : 0 < u := hu ▸ Real.exp_pos _
  have hu1 : u ≤ 1 := by
    rw [hu, Real.exp_le_one_iff]
    exact neg_nonpos.2 (by positivity)
  have hb : ‖(β : ℂ) - c.familyCoeff hj E‖ ≤ |K₉| * E₀ * u := by
    refine hβr.trans ?_
    rw [CubeSystem.refBound, hCM, ← hu]
    gcongr
    exact le_abs_self _
  -- the chart of the torus
  obtain ⟨ch⟩ := zone_chart_univ hG G.isClosed_mats R₀ P₀ hP₀ C.seqDom Pp.setting.pair hCL hP
    Pp.setting.layer_ϱb.ge (Pp.setting.pair.two_mul_mul_pow_mc_le (by rw [C.seqDom_L]; omega))
    (Nat.le_add_left 1 j) hj
  have hR : 27 ≤ c.minimiser.R₂ := by
    have h1 := c.minimiser.twentyOne_mul_le_R₂
    have h2 := c.minimiser.one_lt_L
    omega
  have hLe : C.L ≤ C.L ^ c.eMc := by
    refine le_trans ?_ c.L_mul_R₂_add_one_mul_M₁_le
    rw [mul_assoc]
    exact Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.succ_pos _) c.minimiser.M₁_pos)
  obtain ⟨⟨E₁, hE₁, hEr⟩, ⟨r', A, hA, hnear⟩, Pt, hPt, htr, hmo⟩ := hmom C hCL hCe Pp hP
    (hPp.βd_eq.trans_le hβd) c.hr c.minimiser hj c.heMc c.minimiser.R₂ hK (c.fits_torus hj) hR hLe E
    hE' hcov hb (mul_le_of_le_one_right (by positivity) hu1) ch
  have hE₁0 : 0 ≤ E₁ :=
    hEr.nonneg fun _ ↦ ⟨_, PairOn.trivial_mem_pairSpace h₀.le h₁.le h₀.le⟩
  have hA0 := hnear.nonneg
  obtain ⟨P₁, hP₁, hPS⟩ : ∃ P₁ : DerivedConstants Pp.setting.hG C.L, P₁.Good ∧
      Pp.setting.consts.SameNumbers P₁ := by
    have key : ∀ {L' : ℕ} (_ : L' = R₀.L) (Q : DerivedConstants hG L'), Q.SameNumbers P₀ →
        ∃ P₁ : DerivedConstants hG L', P₁.Good ∧ Q.SameNumbers P₁ := by
      rintro L' rfl Q hQ
      exact ⟨P₀, hP₀, hQ⟩
    exact key hCL Pp.setting.consts hP
  have haV : 0 < Pp.setting.pair.P.aV0 := by
    obtain ⟨-, -, -, h, -⟩ := hP
    exact h ▸ hP₀.2.2.2.1
  have hκ' : 2 ^ 9 * (6 * Real.log 2 + 1) + 2 ≤ κ - 1 := by
    have h1 := hκ
    rw [polarisationKappa] at h1
    linarith only [h1]
  have hκc : kappaC + 1 ≤ κ := by
    rw [kappaC]
    linarith only [hκ']
  have hfb := hfield Pp hCL hP hL28 hj (E.subAction β) h₀ h₁ h₀a h₁a hEr
  rw [← hq] at hfb
  have hρM' : 2 * ρ * (C.L : ℝ) ^ C.eM ≤ 1 := by
    rw [hCL, hCe, ← hM]
    exact hρM
  -- the kernel of the cell at the origin and its moments
  obtain ⟨Pc, hPc, -, hcell⟩ := hker (c := ch) hEr hK (c.fits_torus hj) hR hLe hP₁ hPS hL28 h₀ h₁
    hnear (by linarith only [hκ']) hρ.le hρδ hρM' (C.size / 4)
  have hτ := norm_pairMoment_partialKernel_le hcell hρ.le
    (hsum (c := ch) (θ := 1) hEr hK (c.fits_torus hj) hR hLe hP₁ hPS hL28 h₀ h₁ hnear
      (by positivity) zero_le_one hκ' hD hD' hPc hPt) htr hmo
  have h32' : 32 * C.M ≤ nn (SequenceAverages.hS C.seqDom) C.seqDom.mT C.seqDom.k (j + 1) :=
    h32.trans_eq (hm.trans hnn.symm)
  obtain ⟨hx₀', hen⟩ := horigin (P₀ := P₁) E hP₁ hPS hL28 h₀ h₁ hEr hfb hq0 hE₁0 hκc h32' hD hD' b x₀
    hx₀ hFl hF
  have hS := hfine hCL (hMc.trans_eq (by rw [hCL, ← hPp.mc_eq])) hPp.βd_eq haV h32' ch
    (E.subAction β) hfb hq0 hE₁0 hκc (C.size / 4) hx₀' hFl hF hPc hcell hρ.le hτ
  refine (hen.trans (add_le_add_left hS _)).trans ?_
  -- the sum of the errors
  have hnnR : ((nn (SequenceAverages.hS C.seqDom) C.seqDom.mT C.seqDom.k (j + 1) : ℕ) : ℝ) = m :=
    congrArg (Nat.cast (R := ℝ)) (hnn.trans hm.symm)
  have hsp : sp C.seqDom.L C.seqDom.k (j + 1) = C.spacing (j + 1) :=
    C.toScales.sp_eq_spacing (j + 1)
  have hCL' : ((C.L : ℕ) : ℝ) ^ C.eM = M := by rw [hCL, hCe, ← hM]
  obtain ⟨s, hs⟩ : ∃ s, s = C.spacing (j + 1) := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = Real.exp (-(2 * d * m)) := ⟨_, rfl⟩
  have hy0 : 0 < y := hy ▸ Real.exp_pos _
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hw : (1 : ℝ) ≤ m + 2 := by linarith only [hm0]
  have hwm : (m : ℝ) ≤ m + 2 := by linarith only
  have hpow : ∀ i ≤ 13, (m : ℝ) ^ i ≤ (m + 2) ^ 13 := fun i hi ↦
    (pow_le_pow_left₀ hm0 hwm i).trans (pow_le_pow_right₀ hw hi)
  have e₁ : Real.exp (-(D : ℝ)) ≤ Real.exp 4 * y := by
    rw [hy, ← Real.exp_add, Real.exp_le_exp]
    have h1 := mul_le_mul_of_nonneg_right hd₁ hm0
    have h2 : (m : ℝ) / (4 * M) = 1 / (4 * M) * m := by ring
    have h3 := mul_nonneg hd.le hm0
    linarith only [h1, h2, h3, hDm]
  have e₂ : Real.exp (-(min θ M⁻¹ * (3 / 16 * m))) ≤ y := by
    rw [hy, Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right hd₂ hm0]
  have e₃ : Real.exp (-ρ * ((m : ℝ) / 2 - 2)) ≤ Real.exp (2 * ρ) * y := by
    rw [hy, ← Real.exp_add, Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right hd₃ hm0, mul_nonneg hρ.le hm0]
  have e₄ : Real.exp (-ρ * ((m : ℝ) / 4)) ≤ y := by
    rw [hy, Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right hd₃ hm0]
  have e₅ : Real.exp (-δm * m) ≤ y := by
    rw [hy, Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right hd₄ hm0]
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = ((m : ℝ) + 2) ^ 13 * y := ⟨_, rfl⟩
  have hyZ : y ≤ Z := hZ ▸ le_mul_of_one_le_left hy0.le (one_le_pow₀ hw)
  have hmul : ∀ {p x c : ℝ}, 0 ≤ p → 0 ≤ c → p ≤ (m + 2) ^ 13 → x ≤ c * y → p * x ≤ c * Z :=
    fun {p x c} hp hc h1 h2 ↦ by
      calc p * x ≤ p * (c * y) := mul_le_mul_of_nonneg_left h2 hp
        _ ≤ (m + 2) ^ 13 * (c * y) := mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = c * Z := by rw [hZ]; ring
  have hc₁ := (Real.exp_pos 4).le
  have hc₃ := (Real.exp_pos (2 * ρ)).le
  have hsum' := cellEnergy_errors_le (m := (m : ℝ)) (g := s ^ 4 * f ^ 2) (q := q) (K := |K₉|)
    (u := u) (Z := Z) hM0.le hm0 (by positivity) hE₀ hE₁0 hA0 hC₀.le hC₁.le hC₂.le hC₄.le hCm.le
    (Real.exp_pos _).le (Real.exp_pos _).le (Real.exp_pos _).le (Real.exp_pos _).le hE₁ hA
    (hmul (by positivity) hc₁ (hpow 2 (by norm_num)) e₁) (e₂.trans hyZ)
    (hmul (by positivity) hc₃ (by
      calc ((m : ℝ) + 2) ^ 3 * m ^ 10 ≤ ((m : ℝ) + 2) ^ 3 * ((m : ℝ) + 2) ^ 10 := by gcongr
        _ = ((m : ℝ) + 2) ^ 13 := by ring) e₃)
    ((hmul (c := 1) (by positivity) zero_le_one (hpow 10 (by norm_num))
      (e₄.trans_eq (one_mul y).symm)).trans_eq (one_mul Z)) (e₅.trans hyZ)
    (hmul (by positivity) hc₁ (hpow 10 (by norm_num)) e₁) (hmul (by positivity) hc₃ le_rfl e₃)
  rw [← hK₁] at hsum'
  -- the powers of the number of the points are absorbed
  have hZd : Z ≤ 2 ^ 13 * polyExpSup 13 d * Real.exp (-d * m) := by
    have h1 := one_add_pow_mul_exp_le_polyExpSup 13 hd hm0
    have h2 : y = Real.exp (-(d * m)) * Real.exp (-d * m) := by
      rw [hy, ← Real.exp_add]
      congr 1
      ring
    calc Z ≤ (2 * (1 + (m : ℝ))) ^ 13 * y := by
          rw [hZ]
          gcongr
          linarith only [hm0]
      _ = 2 ^ 13 * ((1 + (m : ℝ)) ^ 13 * Real.exp (-(d * m))) * Real.exp (-d * m) := by
          rw [h2]
          ring
      _ ≤ _ := by gcongr
  have hud : u ≤ Real.exp (-d * (ℓr / C.L ^ (j + 1))) := by
    rw [hu, Real.exp_le_exp]
    have h1 : ℓr / (16 * M * (C.L : ℝ) ^ (j + 1)) = 1 / (4 * M) / 4 * (ℓr / C.L ^ (j + 1)) := by
      field_simp
      ring
    have h2 : 0 ≤ ℓr / (C.L : ℝ) ^ (j + 1) := by positivity
    have h3 := mul_le_mul_of_nonneg_right (show d ≤ 1 / (4 * M) / 4 by linarith only [hd₁, hd]) h2
    rw [h1]
    linarith only [h3]
  have hS0 : 0 ≤ polyExpSup 13 d := zero_le_one.trans (one_le_polyExpSup 13 hd)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hP₁ : 1 ≤ M ^ 8 * (m : ℝ) ^ 8 :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hM1) (one_le_pow₀ hm1)
  have hP₂ : 1 ≤ M ^ 10 := one_le_pow₀ hM1
  obtain ⟨X₁, hX₁⟩ : ∃ X₁, X₁ = Real.exp (-d * m) := ⟨_, rfl⟩
  obtain ⟨X₂, hX₂⟩ : ∃ X₂, X₂ = Real.exp (-d * (ℓr / C.L ^ (j + 1))) := ⟨_, rfl⟩
  have hX₁0 : 0 ≤ X₁ := hX₁ ▸ (Real.exp_pos _).le
  have hX₂0 : 0 ≤ X₂ := hX₂ ▸ (Real.exp_pos _).le
  rw [← hX₁] at hZd
  rw [← hX₂] at hud
  have hfin : s ^ 4 * f ^ 2 * E₀ * (K₁ * Z + C₁ * (M ^ 4 * Cm * |K₉|) * u) ≤
      (K₁ * (2 ^ 13 * polyExpSup 13 d) + C₁ * (M ^ 4 * Cm * |K₉|)) * E₀ *
        (M ^ 8 * (m : ℝ) ^ 8 * X₁ + M ^ 10 * X₂) * s ^ 4 * f ^ 2 := by
    obtain ⟨R₁, hR₁⟩ : ∃ R₁, R₁ = K₁ * (2 ^ 13 * polyExpSup 13 d) := ⟨_, rfl⟩
    obtain ⟨R₂, hR₂⟩ : ∃ R₂, R₂ = C₁ * (M ^ 4 * Cm * |K₉|) := ⟨_, rfl⟩
    have hR₁0 : 0 ≤ R₁ := by rw [hR₁]; positivity
    have hR₂0 : 0 ≤ R₂ := by rw [hR₂]; positivity
    have h1 : K₁ * Z ≤ R₁ * X₁ := by
      rw [hR₁, mul_assoc]
      exact mul_le_mul_of_nonneg_left hZd hK₁0
    have h2 : R₂ * u ≤ R₂ * X₂ := mul_le_mul_of_nonneg_left hud hR₂0
    have h3 : X₁ ≤ M ^ 8 * (m : ℝ) ^ 8 * X₁ := le_mul_of_one_le_left hX₁0 hP₁
    have h4 : X₂ ≤ M ^ 10 * X₂ := le_mul_of_one_le_left hX₂0 hP₂
    rw [← hR₁, ← hR₂]
    calc s ^ 4 * f ^ 2 * E₀ * (K₁ * Z + R₂ * u) ≤ s ^ 4 * f ^ 2 * E₀ *
          ((R₁ + R₂) * (M ^ 8 * (m : ℝ) ^ 8 * X₁ + M ^ 10 * X₂)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have h5 := mul_le_mul_of_nonneg_left h3 hR₁0
          have h6 := mul_le_mul_of_nonneg_left h4 hR₂0
          have h7 := mul_nonneg hR₂0 (hX₁0.trans h3)
          have h8 := mul_nonneg hR₁0 (hX₂0.trans h4)
          linarith only [h1, h2, h5, h6, h7, h8]
      _ = _ := by ring
  rw [hnnR, hsp, hCM, hCL', neg_one_mul, ← hs, ← hm, ← hX₁, ← hX₂]
  refine le_trans (le_of_eq ?_) (hsum'.trans hfin)
  ring

end WilsonLoop

end CoreLean
