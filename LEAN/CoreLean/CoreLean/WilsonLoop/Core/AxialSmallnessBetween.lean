module

public import CoreLean.WilsonLoop.Core.AverageDomain
public import CoreLean.WilsonLoop.Core.AxialSmallness
public import CoreLean.WilsonLoop.Core.FieldAverageDomain
public import CoreLean.WilsonLoop.Core.MultiscaleBridge
public import CoreLean.WilsonLoop.Lattice.ConfigCastSupport

/-!
# `lem:axial-smallness` for the transport rules: the two blocks of a bond

Core `lem:axial-smallness` (`Continuum Limit Drafts/BALABAN_CORE.tex`): let `𝔱 ∈ {ax, m}`, let
`c̃ = (ρ, ỹ)` be a bond of `T^{(i+1)}` and `V₀`, `V` gauge fields of `T^{(i)}` such that

* (i) the plaquettes of `V₀` and of `V` with corners in the two blocks
  `B¹(c̃) = B¹(ỹ) ∪ B¹(ỹ + e_ρ)` are at most `α₀ L⁻²`;
* (ii) the transports from `ỹ` and from `ỹ + e_ρ` to the points of their blocks agree,
  `V_𝔱 = V₀_𝔱`;
* (iii) the averages at the bond are close, `‖M(V)(c̃) M(V₀)(c̃)⁻¹ - 1‖ ≤ α₁`,

with `α₀ + α₁ ≤ c_ax`.  Then `‖V(b) V₀(b)⁻¹ - 1‖ ≤ C_ax α₀ + α₁`, `C_ax = 59 √N`, for every bond
`b` of `T^{(i)}` with both ends in `B¹(c̃)`.

This file states and proves the lemma in the notions of this library: the blocks of order one of
the lattices of `Scales`, the rules `TransportRule.ax` and `TransportRule.mean`, and the average
`stepAverage`.  It is read from upstream's `RetainedAxialSmallness.retained_axial_smallness`,
which is stated on a periodic lattice in the coordinates of the offsets from the centre of the
first block, for upstream's rules `RetainedGauge.blockTransport` and the average
`RelativeAverage.avgM` with the series of the logarithm.  The case of the bonds in one block,
which needs neither (iii) nor the second block, is in `Core/AxialSmallness.lean`.

## Main statements

* `CoreLean.RelativeAverage.avgM_cast`: upstream's average does not see the transport of the
  lattice along an equality of sizes.
* `CoreLean.WilsonLoop.Scales.centreChild_add_unit`: the centre of the block of the second end of
  a bond of `T^{(n+1)}` is the centre of the first shifted by `L e_μ`.
* `CoreLean.WilsonLoop.Scales.bondPts`: the points of `T^{(n)}` in the two blocks of order one of
  a bond of `T^{(n+1)}`, with `CoreLean.WilsonLoop.Scales.mem_bondPts`.
* `CoreLean.WilsonLoop.Scales.mem_twoBlocks_centreChild_iff`: **upstream's two blocks of a bond
  are the two blocks of order one of its ends.**
* `CoreLean.WilsonLoop.Scales.coe_stepAverage_eq_avgM_centreChild`: at small plaquettes in the two
  blocks of a bond, the average `stepAverage` at the bond is upstream's `avgM` at the centre of the
  first block.
* `CoreLean.WilsonLoop.exists_norm_mul_inv_sub_one_le_of_transport_eq_of_stepAverage`:
  **`lem:axial-smallness`**, with the Core's constant `C_ax = 59 √N`.

## Implementation notes

* **The rules** `𝔱 ∈ {ax, m}` are the rules `TransportRule.ofRetained S hr hG t` of upstream's two
  names `t`, and are read as upstream's on small fields by
  `TransportRule.blockTransport_centreChild_congr` (`Core/RetainedTransportRule.lean`).
* **The two blocks** are the set `Scales.bondPts`, the points of `T^{(i)}` in `Scales.bondCells`;
  the hypotheses and the conclusion are stated on it.
* **The average.**  `stepAverage` has the logarithm of the group and upstream's `avgM` the series;
  they agree at a bond when the loops of the average are near `1`, which the smallness constant
  gives (`Scales.coe_stepAverage_eq_avgM_centreChild`).
* **Homes.**  `Scales.centreChild_add_unit` belongs to `Core/AxialGauge.lean`,
  `RelativeAverage.avgM_cast` to `Core/MultiscaleBridge.lean`, and `Scales.bondPts` next to
  `Scales.bondCells` (`Core/MinimalSequence.lean`); they are here because those files have many
  dependents.

## References

* Core, `lem:axial-smallness`, `def:transports`, `def:average`, `def:block-paths`.
-/

@[expose] public section

open Matrix

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

open LatticePaths LatticeKappa BlockPaths BlockHolonomies RelativeAverage

namespace RelativeAverage

/-- **Upstream's average does not see the transport of the lattice** along an equality of
sizes. -/
theorem avgM_cast {n n' : ℕ} [NeZero n] [NeZero n'] (e : n = n') (V : Config N n) (y : Site n')
    (μ : Fin 4) (h : ℕ) : avgM (V.cast e) y μ h = avgM V (y.cast e.symm) μ h := by
  subst e
  rfl

end RelativeAverage

namespace WilsonLoop

open CubeGrid

namespace Scales

variable {S : Scales} {n : ℕ} (hn : n + 1 ≤ S.k)

variable (S) in
/-- **The two blocks of order one of a bond** (Core, `def:bonds`, `B¹(c)`): the points of `T^{(n)}`
in the blocks of order one of the two ends `c₋`, `c₊` of a bond `c` of `T^{(n+1)}`, that is, the
points of `T^{(n)}` in the set `B^{n+1}(c)` of sites of `T_η` (`Scales.bondCells`). -/
def bondPts (c : Fin 4 × Site (S.cellNum (n + 1))) : Finset (Site (S.cellNum n)) :=
  (S.cells n (by omega)).pointsIn (S.bondCells hn c)

variable {hn} in
/-- A point of `T^{(n)}` lies in the two blocks of a bond iff its point of `T^{(n+1)}` is an end of
the bond. -/
theorem mem_bondPts {c : Fin 4 × Site (S.cellNum (n + 1))} {z : Site (S.cellNum n)} :
    z ∈ S.bondPts hn c ↔
      parent (S.cells n (by omega)) (S.cells (n + 1) hn) z = c.2 ∨
      parent (S.cells n (by omega)) (S.cells (n + 1) hn) z =
        c.2 + unit (S.cellNum (n + 1)) c.1 := by
  have h := CubeGrid.cubeOf_centre_eq_parent
    (S.cells_side_dvd_cells (Nat.le_of_succ_le hn) hn n.le_succ) z
  exact mem_pointsIn.trans (mem_bondCells.trans
    (or_congr ⟨h.symm.trans, h.trans⟩ ⟨h.symm.trans, h.trans⟩))

/-- **The centres of the two blocks of a bond of `T^{(n+1)}`**: the centre of the block of
`y + e_μ` is the centre of the block of `y` shifted by `L e_μ`. -/
theorem centreChild_add_unit (y : Site (S.cellNum (n + 1))) (μ : Fin 4) :
    S.centreChild n hn (y + unit (S.cellNum (n + 1)) μ) =
      ofs (S.centreChild n hn y) (Pi.single μ (S.L : ℤ)) := by
  refine (S.centreChild_eq_cast_scaleSite hn _).trans ?_
  rw [scaleSite_add_unit, Site.cast_ofs]
  exact congrArg (ofs · _) (S.centreChild_eq_cast_scaleSite hn y).symm

/-- **Upstream's two blocks of a bond are the two blocks of order one of its ends** (Core,
`def:bonds`, `B¹(c)`): a point of `T^{(n)}` lies in upstream's box
`RetainedAxialSmallness.twoBlocks` at the centre of the block of the point `y` of `T^{(n+1)}`, in
the direction `μ`, iff it lies in the two blocks of order one of the bond `(μ, y)`. -/
theorem mem_twoBlocks_centreChild_iff {μ : Fin 4} {y : Site (S.cellNum (n + 1))}
    {z : Site (S.cellNum n)} :
    z ∈ RetainedAxialSmallness.twoBlocks (S.centreChild n hn y) ((S.L - 1) / 2) μ ↔
      z ∈ S.bondPts hn (μ, y) := by
  have hL : 2 * ((S.L - 1) / 2) + 1 = S.L := S.L_eq_two_mul_blockRadius_add_one.symm
  refine Iff.trans ?_ mem_bondPts.symm
  dsimp only
  constructor
  · rintro ⟨v, hv, rfl⟩
    have hvμ := hv μ
    simp only [AxialReference.loB, AxialReference.hiB, ite_true] at hvμ
    by_cases hμ : v μ ≤ ((S.L - 1) / 2 : ℕ)
    · left
      rw [← S.blockCentre_centreChild hn y]
      refine (S.parent_ofs_blockCentre hn fun σ ↦ ?_).trans (S.parent_centreChild hn y)
      rcases eq_or_ne σ μ with rfl | hσ
      · omega
      · have := hv σ
        simp only [AxialReference.loB, AxialReference.hiB, ite_eq_right hσ] at this
        omega
    · right
      have e : ofs (S.centreChild n hn y) v =
          ofs (S.blockCentre n hn (S.centreChild n hn (y + unit (S.cellNum (n + 1)) μ)))
            (v - Pi.single μ (S.L : ℤ)) := by
        rw [S.blockCentre_centreChild, S.centreChild_add_unit, ofs_ofs, add_sub_cancel]
      rw [e]
      refine (S.parent_ofs_blockCentre hn fun σ ↦ ?_).trans (S.parent_centreChild hn _)
      rcases eq_or_ne σ μ with rfl | hσ
      · simp only [Pi.sub_apply, Pi.single_eq_same]
        omega
      · have := hv σ
        simp only [AxialReference.loB, AxialReference.hiB, ite_eq_right hσ] at this
        simp only [Pi.sub_apply, Pi.single_eq_of_ne hσ, sub_zero]
        omega
  · rintro (h | h)
    · have hz : z = ofs (S.centreChild n hn y) (S.axialOffset hn z) := by
        rw [← h, ← blockCentre_eq_centreChild, ofs_axialOffset]
      rw [hz]
      exact ⟨_, AxialReference.inBox_M (S.inM_axialOffset hn z), rfl⟩
    · have hz : z = ofs (S.centreChild n hn y)
          (Pi.single μ ((2 * ((S.L - 1) / 2) + 1 : ℕ) : ℤ) + S.axialOffset hn z) := by
        rw [hL, ← ofs_ofs, ← S.centreChild_add_unit, ← h, ← blockCentre_eq_centreChild,
          ofs_axialOffset]
      rw [hz]
      exact ⟨_, AxialReference.inBox_P (AxialReference.inP_shift (S.inM_axialOffset hn z)), rfl⟩

variable {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}

/-- **The average at a bond is upstream's `avgM` at the centre of the first block** (Core,
`def:average`, the first branch of `eq:average`; `lem:average-domain`(i)): if the plaquettes of a
gauge field `V` of `T^{(n)}` with corners in the two blocks of a bond `(ρ, y)` of `T^{(n+1)}` are
at most `α` with `√N · 4L² α ≤ r_G`, the average `M(V)(ρ, y)` is upstream's average with the series
of the logarithm, at the centre of the block of `y`. -/
theorem coe_stepAverage_eq_avgM_centreChild (hr : G.IsLogRadius r)
    {V : GField G (S.cellNum n)} {α : ℝ} (hα : 0 ≤ α)
    (hsmall : Real.sqrt N * (4 * (S.L : ℝ) ^ 2 * α) ≤ r) (ρ : Fin 4)
    (y : Site (S.cellNum (n + 1)))
    (hP : ∀ (z : Site (S.cellNum n)) (μ ν : Fin 4), plaqCorners z μ ν ⊆ S.bondPts hn (ρ, y) →
      (plaqDev V (z, μ, ν) : ℝ) ≤ α) :
    ((stepAverage S hr n hn V ρ y : G.carrier) : GLN) =
      avgM V.toConfig (S.centreChild n hn y) ρ ((S.L - 1) / 2) := by
  have hh : S.L / 2 = (S.L - 1) / 2 := S.L_div_two
  have hloops : (V.cast (S.L_mul_cellNum_succ (by omega)).symm).toConfig.AvgLoopsAt r S.L ρ y := by
    exact S.avgLoopsAt_of_plaqDev_le hn (S.isUnion_bondCells hn (ρ, y)) le_rfl hα hsmall ρ y
      (S.centre_mem_bondCells_left hn (ρ, y)) (S.centre_mem_bondCells_right hn (ρ, y))
      fun p hp ↦ hP p.1 p.2.1 p.2.2 fun w hw ↦
        mem_pointsIn.2 (hp (DomainSeq.centre_mem_plaqCornerSites_of_mem _ hw))
  calc ((stepAverage S hr n hn V ρ y : G.carrier) : GLN)
      = (stepAverage S hr n hn V).toConfig ρ y := rfl
    _ = (V.cast (S.L_mul_cellNum_succ (by omega)).symm).toConfig.blockAverage r S.L ρ y := by
      rw [toConfig_stepAverage]
    _ = avgM (V.cast (S.L_mul_cellNum_succ (by omega)).symm).toConfig (scaleSite S.L y) ρ
          (S.L / 2) := Config.blockAverage_eq_avgM S.odd_L hloops
    _ = avgM V.toConfig (S.centreChild n hn y) ρ ((S.L - 1) / 2) := by
      rw [GField.toConfig_cast, avgM_cast, hh]
      exact congrArg (fun x ↦ avgM V.toConfig x ρ ((S.L - 1) / 2))
        (S.centreChild_eq_cast_scaleSite hn y).symm

end Scales

/-! ### `lem:axial-smallness` -/

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}

/-- **`lem:axial-smallness`** (Core, for the rules `ax` and `m`): there is a number `c_ax > 0`,
depending on `G`, `r_G` and `L` only, such that for each of the two rules `𝔱`
(`TransportRule.ofRetained`), all gauge fields `V₀`, `V` of `T^{(i)}`, `i + 1 ≤ k`, all `α₀ ≥ 0` and
`α₁` with `α₀ + α₁ ≤ c_ax` and every bond `c̃ = (ρ, ỹ)` of `T^{(i+1)}`: if

* (i) the plaquettes of `V₀` and of `V` with corners in `B¹(ỹ) ∪ B¹(ỹ + e_ρ)` are at most
  `α₀ L⁻²`,
* (ii) the transports `V_𝔱 = V₀_𝔱` from `ỹ` and from `ỹ + e_ρ` to the points of their blocks agree,
* (iii) `‖M(V)(c̃) M(V₀)(c̃)⁻¹ - 1‖ ≤ α₁`,

then `‖V(b) V₀(b)⁻¹ - 1‖ ≤ 59 √N α₀ + α₁` for every bond `b` of `T^{(i)}` with both ends in the
two blocks.  It is upstream's `RetainedAxialSmallness.retained_axial_smallness` at the centre of
the block of `ỹ`. -/
theorem exists_norm_mul_inv_sub_one_le_of_transport_eq_of_stepAverage (hr : G.IsLogRadius r)
    (hG : G.LieInput) (L : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ ⦃S : Scales⦄, S.L = L →
      ∀ (t : RetainedGauge.TransportRule) ⦃i : ℕ⦄ (hi : i + 1 ≤ S.k)
      (V₀ V : GField G (S.cellNum i)) ⦃α₀ α₁ : ℝ⦄, 0 ≤ α₀ → α₀ + α₁ ≤ c →
      ∀ (ρ : Fin 4) (y₁ : Site (S.cellNum (i + 1))),
      (∀ (z : Site (S.cellNum i)) (μ ν : Fin 4), plaqCorners z μ ν ⊆ S.bondPts hi (ρ, y₁) →
        (plaqDev V₀ (z, μ, ν) : ℝ) ≤ α₀ * ((S.L : ℝ) ^ 2)⁻¹) →
      (∀ (z : Site (S.cellNum i)) (μ ν : Fin 4), plaqCorners z μ ν ⊆ S.bondPts hi (ρ, y₁) →
        (plaqDev V (z, μ, ν) : ℝ) ≤ α₀ * ((S.L : ℝ) ^ 2)⁻¹) →
      (∀ z ∈ S.bondPts hi (ρ, y₁),
        (TransportRule.ofRetained S hr hG t).transport i hi V z =
          (TransportRule.ofRetained S hr hG t).transport i hi V₀ z) →
      ‖(((stepAverage S hr i hi V ρ y₁ * (stepAverage S hr i hi V₀ ρ y₁)⁻¹ : G.carrier) : GLN) :
          Mat) - 1‖ ≤ α₁ →
      ∀ (σ : Fin 4), ∀ z ∈ S.bondPts hi (ρ, y₁), z + unit _ σ ∈ S.bondPts hi (ρ, y₁) →
        ‖(((V σ z * (V₀ σ z)⁻¹ : G.carrier) : GLN) : Mat) - 1‖ ≤
          59 * Real.sqrt N * α₀ + α₁ := by
  rcases lt_or_ge L 3 with hL | hL
  · exact ⟨1, one_pos, fun S hS ↦ absurd S.three_le_L (by omega)⟩
  obtain ⟨cax, hcax, H⟩ := RetainedAxialSmallness.retained_axial_smallness G
    G.isClosed_mats ((L - 1) / 2) (by omega)
  have hsN : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast NeZero.pos N)
  have hϱ : 0 < GaugeGroup.meanRadiusOf r := GaugeGroup.meanRadiusOf_pos hr.pos
  refine ⟨min cax (GaugeGroup.meanRadiusOf r / (2 * Real.sqrt N)), lt_min hcax (by positivity), ?_⟩
  rintro S rfl t i hi V₀ V α₀ α₁ hα₀ hα ρ y₁ hP₀ hP htr hM σ z hz hz'
  have hα₁ : 0 ≤ α₁ := (norm_nonneg _).trans hM
  have hα₀' : α₀ ≤ GaugeGroup.meanRadiusOf r / (2 * Real.sqrt N) :=
    (le_add_of_nonneg_right hα₁).trans (hα.trans (min_le_right _ _))
  have hLn : 2 * ((S.L - 1) / 2) + 1 = S.L := S.L_eq_two_mul_blockRadius_add_one.symm
  have hLpos : (0 : ℝ) < S.L := by exact_mod_cast S.L_pos
  have hα' : α₀ / ((2 * ((S.L - 1) / 2) + 1 : ℕ) : ℝ) ^ 2 = α₀ * ((S.L : ℝ) ^ 2)⁻¹ := by
    rw [hLn, div_eq_mul_inv]
  have hq : 0 ≤ α₀ * ((S.L : ℝ) ^ 2)⁻¹ := by positivity
  have h2 : α₀ * (2 * Real.sqrt N) ≤ GaugeGroup.meanRadiusOf r :=
    (le_div_iff₀ (by positivity)).1 hα₀'
  -- the two blocks in upstream's coordinates
  have hn : 4 * ((S.L - 1) / 2) + 4 ≤ S.cellNum i := by
    have := S.three_le_cellNum_succ hi
    have := S.three_le_L
    rw [← S.L_mul_cellNum_succ (by omega)]
    nlinarith
  have hc₁ : RetainedAxialSmallness.nextCentre (S.centreChild i hi y₁) ((S.L - 1) / 2) ρ =
      S.centreChild i hi (y₁ + unit (S.cellNum (i + 1)) ρ) := by
    rw [RetainedAxialSmallness.nextCentre, hLn, S.centreChild_add_unit]
  have hB : ∀ W : GField G (S.cellNum i),
      (∀ (z : Site (S.cellNum i)) (μ ν : Fin 4), plaqCorners z μ ν ⊆ S.bondPts hi (ρ, y₁) →
        (plaqDev W (z, μ, ν) : ℝ) ≤ α₀ * ((S.L : ℝ) ^ 2)⁻¹) →
      PlaqBoundHS W.toConfig
        (RetainedAxialSmallness.twoBlocks (S.centreChild i hi y₁) ((S.L - 1) / 2) ρ)
        (α₀ * ((S.L : ℝ) ^ 2)⁻¹) := by
    intro W hW μ ν x ⟨h1, h2, h3, h4⟩
    refine hW x μ ν fun w hw ↦ (S.mem_twoBlocks_centreChild_iff hi).1 ?_
    simp only [plaqCorners, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl <;> assumption
  -- the radius of the mean and of the averages
  have hρ := S.sqrt_mul_le_of_mul_le (N := N) (ρ := GaugeGroup.meanRadiusOf r) hα₀
    (by linarith [mul_nonneg hsN.le hα₀])
  have hsmall : Real.sqrt N * (4 * (S.L : ℝ) ^ 2 * (α₀ * ((S.L : ℝ) ^ 2)⁻¹)) ≤ r := by
    have h8 := GaugeGroup.meanRadiusOf_le_div_eight r
    have hr0 := hr.pos
    have e : Real.sqrt N * (4 * (S.L : ℝ) ^ 2 * (α₀ * ((S.L : ℝ) ^ 2)⁻¹)) =
        2 * (α₀ * (2 * Real.sqrt N)) := by
      field_simp
      ring
    rw [e]
    linarith
  -- the transports from the two centres
  have hT : ∀ y : Site (S.cellNum (i + 1)), y = y₁ ∨ y = y₁ + unit (S.cellNum (i + 1)) ρ →
      RetainedCloseTransports.block (S.centreChild i hi y) ((S.L - 1) / 2) ⊆
        RetainedAxialSmallness.twoBlocks (S.centreChild i hi y₁) ((S.L - 1) / 2) ρ →
      ∀ x : Pts ((S.L - 1) / 2),
      RetainedGauge.blockTransport t V.toConfig (S.centreChild i hi y) ((S.L - 1) / 2) x =
        RetainedGauge.blockTransport t V₀.toConfig (S.centreChild i hi y) ((S.L - 1) / 2) x :=
    fun y hy hsub ↦ TransportRule.blockTransport_centreChild_congr hr hG t hi y hq
      ((hB V hP).mono hsub le_rfl) ((hB V₀ hP₀).mono hsub le_rfl) hρ
      fun z hz ↦ htr z (Scales.mem_bondPts.2 (hy.imp hz.trans hz.trans))
  -- the averages at the bond
  have hAvg : ‖((avgM V.toConfig (S.centreChild i hi y₁) ρ ((S.L - 1) / 2) *
      (avgM V₀.toConfig (S.centreChild i hi y₁) ρ ((S.L - 1) / 2))⁻¹ : GLN) : Mat) - 1‖ ≤ α₁ := by
    rw [← S.coe_stepAverage_eq_avgM_centreChild hi hr hq hsmall ρ y₁ hP,
      ← S.coe_stepAverage_eq_avgM_centreChild hi hr hq hsmall ρ y₁ hP₀]
    exact hM
  have key := H t V₀.toConfig V.toConfig (S.centreChild i hi y₁) ρ α₀ α₁ hn V₀.isGField_toConfig
    V.isGField_toConfig hα₀ (hα.trans (min_le_left _ _)) (by rw [hα']; exact hB V₀ hP₀)
    (by rw [hα']; exact hB V hP)
    (hT y₁ (Or.inl rfl) (RetainedAxialSmallness.left_subset _ _ _))
    (by rw [hc₁]; exact hT _ (Or.inr rfl) (hc₁ ▸ RetainedAxialSmallness.right_subset _ _ _))
    hAvg ⟨z, σ, true⟩ ((S.mem_twoBlocks_centreChild_iff hi).2 hz)
    ((S.mem_twoBlocks_centreChild_iff hi).2 hz')
  exact key

end WilsonLoop

end CoreLean
