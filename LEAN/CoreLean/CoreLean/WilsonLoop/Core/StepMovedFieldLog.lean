module

public import CoreLean.WilsonLoop.Core.FluctuationLogCoordinate
public import CoreLean.WilsonLoop.Core.StepRemainder
public import CoreLean.WilsonLoop.Core.StageLocality
public import CoreLean.WilsonLoop.Core.SupportReferenceFamily

/-!
# The moved field of a step at the logarithmic coordinates of a field

In the setting of a step (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, `def:step-setting`) the
field `e^{iB'}V^{(n)}` of a fluctuation `B̃` (`DomainSeq.stepMovedField`) is the coordinates
`Ψ(W, B̃)` about the reference field `V^{(n)} = M^n(U_{n+1})` on the bonds `𝖻(𝒪)`, `𝒪 = Ω_{n+1}`
(`thm:fluctuation-coordinates`).  Conversely a field `V'` of `T^{(n)}` with the averages `V_{n+1}`
on `𝖼(𝒪)`, equal to the data `V_n` on the other bonds of the blocks of `𝖼(𝒪)`, and near `V^{(n)}`
on `𝖻^*(𝒪)`, is the moved field of its own coordinates `B̃(b) = (1/i) log(V'(b) V^{(n)}(b)⁻¹)`
on `𝖻(𝒪)`: this is `thm:fluctuation-coordinates`(ii) read in the setting of a step, the way the
proof of `lem:deviation-test-action` reads it ("The action and the gauge fixing").

## Main definitions

* `CoreLean.WilsonLoop.Scales.unitBondLog`: the coordinates `B̃(b) = (1/i) log(V(b) W(b)⁻¹)` of a
  field `V` of `T^{(n)}` about a field `W`, on the bonds of the unit lattice of `T^{(n+1)}`.

## Main statements

* `CoreLean.WilsonLoop.Scales.eqOnBlock_of_forall_mem_bondsMeeting`: fields which agree on the
  bonds meeting a union `Y` of cells of `T^{(n+1)}` agree on the blocks of the points in `Y`.
* `CoreLean.WilsonLoop.Scales.exists_mem_bondsWithin_bondCells_of_mem_fixedBonds`: a bond of the
  fixed field of the sets of a pair of sets of bonds has both ends in the blocks of a bond of `𝖼`.
* `CoreLean.WilsonLoop.MinimiserConstants.IsMinimalOrbit.exists_stepMovedField_unitBondLog_eq`:
  at the numbers of `thm:minimiser`, for the mean rule, a field `V'` as above is the moved field of
  its coordinates on `𝖻(𝒪)`; `IsMinimalOrbit.exists_stepGaugeFixing_unitBondLog_eq`: the gauge
  fixing `𝐆(Γ_{n+1}, e^{iB'}V^{(n)})` of the step at these coordinates is `𝐆(Γ_{n+1}, V')`.

## Implementation notes

* **The fixed field.**  The setting of the coordinates of the step has the data `V_n` as its fixed
  field (`DomainSeq.exists_isCoordinateSetting_fieldAverage`); the hypothesis on `V'` off `𝖻(𝒪)`
  is stated on the bonds of `T^{(n)}` with both ends in the blocks of a bond of `𝖼(𝒪)`, which
  contain the bonds of the fixed field (`exists_mem_bondsWithin_bondCells_of_mem_fixedBonds`).
* **The numbers.**  The statement is at the numbers `K` of `thm:minimiser` with `IsMinimalOrbit`,
  for the sequences which fit them, as the reference families of
  `IsMinimalOrbit.exists_isReferenceFamily_evaluationReference` are; it needs no connectedness of
  the group, since one field `V^{(n)}` is used, not a continuous family.

## References

* Core, `thm:fluctuation-coordinates`(ii), `def:step-setting`, `eq:fluctuation-coordinates`,
  `prop:unit-linearising`(iv), `lem:central-bond`, the proof of `lem:deviation-test-action`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open GaugeGroup GaugeGroup.LieSpace

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-! ### The coordinates of a field about another on the unit lattice of a step -/

namespace Scales

variable {G : GaugeGroup N} (S : Scales) (hG : G.LieInput) (n : ℕ) (hn : n + 1 ≤ S.k)

/-- **The coordinates `B̃(b) = (1/i) log(V(b) W(b)⁻¹)` of a field `V` about a field `W`**, read on
the bonds of the unit lattice of `T^{(n+1)}` (`Scales.unitBond`) with values in `𝔤`: the inverse of
the exponential chart centred at `W` (`LieSpace.logChartAt`), the coordinate map of `fluctCoord`
(Core, `eq:deviation-coordinates`, `thm:fluctuation-coordinates`).  Within the radius `r_G` they
are the logarithms `bondLog` (`Scales.val_unitBondLog_unitBond`). -/
def unitBondLog (V W : GField G (S.cellNum n)) :
    Fin 4 × Site (S.L * S.cellNum (n + 1)) → LieSpace hG :=
  LieSpace.logChartAt hG (fun b ↦ W ((S.unitBond n hn).symm b).1 ((S.unitBond n hn).symm b).2)
    (fun b ↦ V ((S.unitBond n hn).symm b).1 ((S.unitBond n hn).symm b).2)

variable {S hG n hn}

/-- **The coordinates are those of the fields read on the unit lattice** (`GField.cast`). -/
theorem unitBondLog_eq_logChartAt (V W : GField G (S.cellNum n)) :
    S.unitBondLog hG n hn V W =
      LieSpace.logChartAt hG (fun b ↦ W.cast (S.L_mul_cellNum_succ (by omega)).symm b.1 b.2)
        (fun b ↦ V.cast (S.L_mul_cellNum_succ (by omega)).symm b.1 b.2) := by
  funext b
  simp only [unitBondLog, LieSpace.logChartAt_apply, GField.cast_apply_eq, unitBond,
    Equiv.coe_fn_symm_mk]

/-- **A bond of the fixed field has both ends in the blocks of a bond of `𝖼`** (Core,
`def:coordinate-setting`(i)): a bond of `𝖿'` of the sets of a pair `(𝖻, 𝖼)`
(`Scales.coordinateSetsOf`) is, as a bond of `T^{(n)}`, a bond with both ends in the blocks of
order `n + 1` of a bond of `𝖼`. -/
theorem exists_mem_bondsWithin_bondCells_of_mem_fixedBonds
    {B : Finset (Fin 4 × Site (S.cellNum n))} {cs : Finset (Fin 4 × Site (S.cellNum (n + 1)))}
    {b : Fin 4 × Site (S.L * S.cellNum (n + 1))}
    (hb : b ∈ (S.coordinateSetsOf n hn B cs).fixedBonds) :
    ∃ c ∈ cs, (S.unitBond n hn).symm b ∈ S.bondsWithin n (by omega) (S.bondCells hn c) := by
  obtain ⟨-, c, hc, hb₁, hb₂⟩ := hb
  have h₁ := S.centre_natCast_val_mem_bondCells hn hb₁
  have h₂ := S.centre_natCast_val_mem_bondCells hn hb₂
  rw [← Site.cast_eq_natCast_val (S.L_mul_cellNum_succ (by omega))] at h₁ h₂
  rw [Site.cast_add, Site.cast_unit] at h₂
  exact ⟨c, hc, mem_bondsWithin.2 ⟨h₁, h₂⟩⟩

/-- **Fields which agree on the bonds meeting a union `Y` of cells of `T^{(n+1)}` agree on the
block of a point of `T^{(n)}` whose point of `T^{(n+1)}` lies in `Y`** (`Scales.EqOnBlock`): the
block of a point in `Y` is a cell in `Y`.  The counterpart of
`eqOnBlock_of_forall_notMem_bondsMeeting`. -/
theorem eqOnBlock_of_forall_mem_bondsMeeting {Y : Finset (Site S.size)}
    (hY : (S.cells (n + 1) hn).IsUnion Y) {z : Site (S.cellNum n)}
    (hz : (S.cells (n + 1) hn).centre
      (CubeGrid.parent (S.cells n (by omega)) (S.cells (n + 1) hn) z) ∈ Y)
    {α : Type*} {U U' : Fin 4 → Site (S.cellNum n) → α}
    (h : ∀ b ∈ S.bondsMeeting n (by omega) Y, U b.1 b.2 = U' b.1 b.2) :
    S.EqOnBlock hn z U U' := fun b hb ↦ by
  have hdvd := S.cells_side_dvd_cells (m := n) (n := n + 1) (by omega) hn n.le_succ
  obtain ⟨h₁, -⟩ := mem_bondsIn.1 hb
  refine h b (mem_bondsMeeting.2 (Or.inl ((hY.centre_mem_iff_centre_parent_mem hdvd _).2 ?_)))
  rwa [(CubeGrid.mem_children.1 h₁)]

end Scales

/-! ### The gauge fixing of a step -/

namespace DomainSeq

variable {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r} {S : Scales}
  {e : ℕ} {he : e ≤ S.mT} {R : ℕ} {D : DomainSeq S e he R} {hG : G.LieInput}
  {𝔱 : TransportRule G S} {a₀v a₁v : ℝ} {n : ℕ} {hn : n + 1 ≤ S.k} {V : Data G S}

/-- **The gauge fixing of a step reads the moved field on the bonds meeting `Ω_{n+1}` only**
(Core, `eq:fluctuation-weight`; the proof of `lem:deviation-test-action`: "The transports of `V_n`
in the blocks of the points of `𝖯_𝒪` are formed with bonds of `𝖻(𝒪)`"): if a field `F` agrees
with the moved field `e^{iB'}V^{(n)}` there, then `𝐆(Γ_{n+1}, e^{iB'}V^{(n)}) = 𝐆(Γ_{n+1}, F)`,
`Γ_{n+1}` the points of `T^{(n+1)}` in `Ω_{n+1}`: the transports at these points read the bonds of
their blocks (`TransportRule.transport_congr`), which meet `Ω_{n+1}`. -/
theorem stepGaugeFixing_eq_of_forall_mem_bondsMeeting {g : ℝ} {A : D.StepFluct hG n hn}
    {F : GField G (S.cellNum n)}
    (h : ∀ b ∈ S.bondsMeeting n (by omega) (D.Ω (n + 1)),
      D.stepMovedField hr hG 𝔱 a₀v a₁v n hn V g A b.1 b.2 = F b.1 b.2) :
    D.stepGaugeFixing hr hG 𝔱 a₀v a₁v n hn V g A =
      𝔱.gaugeFixingFunction n hn ((S.cells (n + 1) hn).pointsIn (D.Ω (n + 1))) F :=
  TransportRule.gaugeFixingFunction_congr _ _ fun z hz ↦
    TransportRule.transport_congr _ n hn _ _ z
      (Scales.eqOnBlock_of_forall_mem_bondsMeeting (D.isUnion_cells hn)
        (CubeGrid.mem_pointsIn.1 (Scales.mem_offCentrePoints.1 hz).1) h)

end DomainSeq

/-! ### The moved field at the coordinates of a field -/

namespace MinimiserConstants

variable {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {r : ℝ} {L : ℕ}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}

/-- **A field with the averages and the fixed field of a step, near the reference field, is the
moved field of its coordinates** (Core, `thm:fluctuation-coordinates`(ii) in the setting of a step,
as the proof of `lem:deviation-test-action` reads it: "the field `e^{iB'}V^{(n)}` is `V_n` on
`𝖻(𝒪)`"): at the numbers `K` of `thm:minimiser` there is a number `c > 0`, depending on `K` only,
such that for every sequence which fits them and whose last domain is `𝒪 = Ω_{n+1}`
(`Ω_{n+2} = ∅`), and for data `V` regular with the constant `c` on the torus, every field `V'` of
`T^{(n)}`
* equal to the data `V_n` on the bonds with both ends in the blocks of a bond of `𝖼(𝒪)` and no end
  in `𝒪` (the fixed field),
* with the averages `M(V') = V_{n+1}` on `𝖼(𝒪)`, and
* with `‖V'(b) V^{(n)}(b)⁻¹ - id‖ ≤ c` on `𝖻^*(𝒪)`, `V^{(n)} = M^n(U_{n+1})` for the mean rule,

is on `𝖻(𝒪)` the moved field `e^{iB'}V^{(n)}` (`DomainSeq.stepMovedField`, at `g = 1`) of its
coordinates `B̃(b) = (1/i) log(V'(b) V^{(n)}(b)⁻¹)` on `𝖻^*(𝒪)` (`Scales.unitBondLog`).

The proof: `V^{(n)}` forms a setting of the coordinates with the data `V_n` as the fixed field
(`DomainSeq.exists_isCoordinateSetting_fieldAverage`, `prop:unit-linearising`(iv)), hence with `V'`,
which is `V_n` there; `M(V^{(n)}) = V_{n+1}` on `𝖼(𝒪)`, since `U_{n+1}` has the data `V`; the loops
of the bonds of `𝖼(𝒪)` for `V^{(n)}` are small for small `c`
(`DomainSeq.IsPartOfStep.avgLoopsAt_evaluationReference`); and `exists_fluctCoord_logChartAt_eq`
gives `Ψ(W, B̃) = V'` on `𝖻(𝒪)`. -/
theorem IsMinimalOrbit.exists_stepMovedField_unitBondLog_eq (h : K.IsMinimalOrbit hr hG) :
    ∃ c > (0 : ℝ), ∀ ⦃S : Scales⦄ ⦃e : ℕ⦄ ⦃he : e ≤ S.mT⦄ ⦃R : ℕ⦄ [NeZero R]
      (D : DomainSeq S e he R), K.Fits D → K.eM₁ ≤ S.mT + S.k → ∀ ⦃n : ℕ⦄ (hn : n + 1 ≤ S.k),
      D.Ω (n + 2) = ∅ → ∀ {V : Data G S}, IsRegularData hr D univ V c →
      ∀ {V' : GField G (S.cellNum n)},
      (∀ c' ∈ S.bondsMeeting (n + 1) hn (D.Ω (n + 1)),
        ∀ b ∈ S.bondsWithin n (by omega) (S.bondCells hn c'),
          b ∉ S.bondsMeeting n (by omega) (D.Ω (n + 1)) → V' b.1 b.2 = V n b.1 b.2) →
      (∀ c' ∈ S.bondsMeeting (n + 1) hn (D.Ω (n + 1)),
        stepAverage S hr n hn V' c'.1 c'.2 = V (n + 1) c'.1 c'.2) →
      (∀ b ∈ S.stepStarBonds n hn (D.Ω (n + 1)),
        ‖(((V' b.1 b.2 * (evaluationField hr D univ hG (TransportRule.mean S hr hG) K.a₀v K.a₁v n
          hn V b.1 b.2)⁻¹ : G.carrier) : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat) - 1‖ ≤ c) →
      ∀ b ∈ S.bondsMeeting n (by omega) (D.Ω (n + 1)),
        D.stepMovedField hr hG (TransportRule.mean S hr hG) K.a₀v K.a₁v n hn V 1
          (fun b ↦ S.unitBondLog hG n hn V'
            (evaluationField hr D univ hG (TransportRule.mean S hr hG) K.a₀v K.a₁v n hn V) b)
          b.1 b.2 = V' b.1 b.2 := by
  by_cases hL : Odd L
  swap
  · exact ⟨1, one_pos, fun S _ _ _ _ _ hK ↦ absurd (hK.L_eq ▸ S.odd_L) hL⟩
  obtain ⟨β, hβ, hset⟩ := DomainSeq.exists_isCoordinateSetting_fieldAverage (G := G) r L
  obtain ⟨c₂, hc₂, hlog⟩ := exists_fluctCoord_logChartAt_eq (L := L) hr hG hL
  have hB := K.B₃_pos
  set A : ℝ := Real.sqrt N * (4 * (L : ℝ) ^ 2 * (2 * K.B₃)) with hA
  have hA₀ : 0 ≤ A := by positivity
  refine ⟨min (min K.a₁v (β / K.B₃)) (min c₂ (c₂ / (A + 1))),
    lt_min (lt_min K.a₁v_pos (div_pos hβ hB)) (lt_min hc₂ (by positivity)),
    fun S e he R _ D hK heM₁ n hn hΩ V hV V' hfix havg hclose b hb ↦ ?_⟩
  set c := min (min K.a₁v (β / K.B₃)) (min c₂ (c₂ / (A + 1))) with hc_def
  have hc : 0 < c := lt_min (lt_min K.a₁v_pos (div_pos hβ hB)) (lt_min hc₂ (by positivity))
  have hca : c ≤ K.a₁v := (min_le_left _ _).trans (min_le_left _ _)
  have hmax : max c 0 = c := max_eq_left hc.le
  have hcβ : K.B₃ * max c 0 ≤ β := by
    rw [hmax]
    exact (le_div_iff₀' hB).1 ((min_le_left _ _).trans (min_le_right _ _))
  have hcc₂ : c ≤ c₂ := (min_le_right _ _).trans (min_le_left _ _)
  have hcA : A * c ≤ c₂ := by
    have := (le_div_iff₀ (by positivity)).1
      ((min_le_right _ _).trans (min_le_right _ _) : c ≤ c₂ / (A + 1))
    nlinarith
  obtain rfl := hK.L_eq
  set W := DomainSeq.Support.univ D K.eM₁ heM₁ K.R₂
  have hH := h.minimiserHyp hK W
  have hU := hH.axialMinimiser_mem (TransportRule.mean S hr hG) hca hV
  have hRM := hK.two_mul_L_le
  have hcells : ∀ c' ∈ S.bondsMeeting (n + 1) hn (D.Ω (n + 1)), S.bondCells hn c' ⊆ W.sites :=
    fun _ _ ↦ subset_univ _
  set 𝔖 := D.stepCoordinateSets n hn
  have h𝔖 := D.isPartOfStep_stepCoordinateSets hn hΩ
  set Vr := (evaluationField hr D univ hG (TransportRule.mean S hr hG) K.a₀v K.a₁v n hn V).cast
    (S.L_mul_cellNum_succ (by omega)).symm with hVr
  -- `prop:unit-linearising`(iv): `V^{(n)}` forms a setting with the data `V_n` as the fixed field
  have hcs : IsCoordinateSetting G r 𝔖 ((V n).cast (S.L_mul_cellNum_succ (by omega)).symm).toConfig
      Vr.toConfig :=
    hset hr rfl D hRM hn hcells hG (mul_nonneg K.B₃_nonneg (le_max_right _ _)) hcβ hU.1 hU.2
  -- `V^{(n)}` is the data `V_n` on `𝖿'`
  have hfixr : ∀ b ∈ 𝔖.fixedBonds,
      (V n).cast (S.L_mul_cellNum_succ (by omega)).symm b.1 b.2 = Vr b.1 b.2 :=
    fun b hb ↦ (D.fieldAverage_cast_apply_of_mem_fixedBonds hn hRM hU.2 hcells hb).symm
  -- so is `V'`
  have hfix' : ∀ b ∈ 𝔖.fixedBonds,
      (V n).cast (S.L_mul_cellNum_succ (by omega)).symm b.1 b.2 =
        V'.cast (S.L_mul_cellNum_succ (by omega)).symm b.1 b.2 := by
    intro b hb
    obtain ⟨c', hc', hbw⟩ := Scales.exists_mem_bondsWithin_bondCells_of_mem_fixedBonds hb
    -- a bond of `𝖿'` is not a fine bond, so it has no end in `𝒪`
    have hnf : (S.unitBond n hn).symm b ∉ S.bondsMeeting n (by omega) (D.Ω (n + 1)) := fun hm ↦
      hb.1 (mem_union_left _ (by simpa using mem_map_of_mem (S.unitBond n hn).toEmbedding hm))
    rw [GField.cast_apply_eq, GField.cast_apply_eq]
    exact (hfix c' hc' _ hbw hnf).symm
  have hcs' : IsCoordinateSetting G r 𝔖
      (V'.cast (S.L_mul_cellNum_succ (by omega)).symm).toConfig Vr.toConfig :=
    hcs.mono subset_rfl subset_rfl fun b hb ↦ congrArg Subtype.val (hfix' b hb)
  -- the loops of the bonds of `𝖼(𝒪)` for `V^{(n)}`
  have hloops : ∀ c' ∈ 𝔖.coarse, Vr.toConfig.AvgLoopsAt c₂ S.L c'.1 c'.2 := by
    intro c' hc'
    have hc₂' : K.B₃ * max c 0 ≤ regAvgSmallConst G r S.L := by
      rw [hmax]
      exact (K.B₃_mul_lt_a₀v hca).le.trans hH.a₀v_le
    have hρ : Real.sqrt N * (4 * (S.L : ℝ) ^ 2 * (2 * (K.B₃ * max c 0))) ≤ c₂ := by
      rw [hmax]
      exact (show _ = A * c by rw [hA]; ring).trans_le hcA
    have := h𝔖.avgLoopsAt_evaluationReference hH (TransportRule.mean S hr hG) hcells hca
      K.B₃_nonneg hc₂' hρ hV hfixr hc'
    rwa [evaluationReference, show W.sites = univ from rfl, ← hVr, GField.glue_restrict] at this
  -- the averages on `𝖼(𝒪)`
  have hcoarse : coarseAverage hr 𝔖 (V'.cast (S.L_mul_cellNum_succ (by omega)).symm) =
      coarseAverage hr 𝔖 Vr := by
    funext c'
    change stepAverage S hr n hn V' c'.1.1 c'.1.2 = stepAverage S hr n hn
      (evaluationField hr D univ hG (TransportRule.mean S hr hG) K.a₀v K.a₁v n hn V) c'.1.1 c'.1.2
    rw [havg c' c'.2]
    have hd := hU.2 (n + 1) hn c'.1 (h𝔖.coarse_subset c'.2) (mem_univ _) (mem_univ _)
    rw [fieldAverage_succ] at hd
    exact hd.symm
  -- the closeness on `𝖻^*(𝒪)`
  have hclose' : ∀ b ∈ 𝔖.starBonds,
      ‖(((V'.cast (S.L_mul_cellNum_succ (by omega)).symm b.1 b.2 * (Vr b.1 b.2)⁻¹ : G.carrier) :
        (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat) - 1‖ ≤ c₂ := by
    intro b hb
    rw [DomainSeq.starBonds_stepCoordinateSets] at hb
    obtain ⟨b, rfl⟩ := (S.unitBond n hn).surjective b
    rw [hVr, GField.cast_apply_eq, GField.cast_apply_eq]
    simp only [Scales.unitBond_apply, Site.cast_cast, Site.cast_rfl]
    exact (hclose b (Scales.mem_unitStarBonds.1 hb)).trans hcc₂
  have key := hlog (S.three_le_cellNum_succ hn) hcs' hloops hcoarse hclose'
  -- the moved field at `B̃` is `Ψ(W, B̃)` on `𝖻(𝒪)`
  have hbf : S.unitBond n hn b ∈ 𝔖.fine := mem_union_left _ (mem_map_of_mem _ hb)
  have hA : (fun b : 𝔖.starBonds ↦ S.unitBondLog hG n hn V'
      (evaluationField hr D univ hG (TransportRule.mean S hr hG) K.a₀v K.a₁v n hn V) b) =
      logChartAt hG (GField.restrict 𝔖.starBonds Vr)
        (GField.restrict 𝔖.starBonds (V'.cast (S.L_mul_cellNum_succ (by omega)).symm)) := by
    funext b
    rw [Scales.unitBondLog_eq_logChartAt]
    rfl
  rw [DomainSeq.stepMovedField, one_smul, GField.cast_apply_eq,
    GField.glue_of_mem (show (b.1, b.2.cast _) ∈ 𝔖.fine from hbf)]
  change fluctCoord hG r S.L 𝔖 Vr _ _ = _
  rw [hA, key, GField.restrict_apply, GField.cast_apply_eq, Site.cast_cast, Site.cast_rfl]

/-- **The gauge fixing of the step at the coordinates of a field is that of the field** (Core,
`eq:fluctuation-weight`, the proof of `lem:deviation-test-action`: "The transports of `V_n` in the
blocks of the points of `𝖯_𝒪` are formed with bonds of `𝖻(𝒪)`"): with the number `c` of
`exists_stepMovedField_unitBondLog_eq` and in its setting,
`𝐆(Γ_{n+1}, e^{iB'}V^{(n)}) = 𝐆(Γ_{n+1}, V')` at the coordinates `B̃` of `V'`, `Γ_{n+1}` the points
of `T^{(n+1)}` in `𝒪 = Ω_{n+1}`: the mean transports at these points read the bonds of their
blocks, which meet `𝒪`, where the two fields agree
(`DomainSeq.stepGaugeFixing_eq_of_forall_mem_bondsMeeting`). -/
theorem IsMinimalOrbit.exists_stepGaugeFixing_unitBondLog_eq (h : K.IsMinimalOrbit hr hG) :
    ∃ c > (0 : ℝ), ∀ ⦃S : Scales⦄ ⦃e : ℕ⦄ ⦃he : e ≤ S.mT⦄ ⦃R : ℕ⦄ [NeZero R]
      (D : DomainSeq S e he R), K.Fits D → K.eM₁ ≤ S.mT + S.k → ∀ ⦃n : ℕ⦄ (hn : n + 1 ≤ S.k),
      D.Ω (n + 2) = ∅ → ∀ {V : Data G S}, IsRegularData hr D univ V c →
      ∀ {V' : GField G (S.cellNum n)},
      (∀ c' ∈ S.bondsMeeting (n + 1) hn (D.Ω (n + 1)),
        ∀ b ∈ S.bondsWithin n (by omega) (S.bondCells hn c'),
          b ∉ S.bondsMeeting n (by omega) (D.Ω (n + 1)) → V' b.1 b.2 = V n b.1 b.2) →
      (∀ c' ∈ S.bondsMeeting (n + 1) hn (D.Ω (n + 1)),
        stepAverage S hr n hn V' c'.1 c'.2 = V (n + 1) c'.1 c'.2) →
      (∀ b ∈ S.stepStarBonds n hn (D.Ω (n + 1)),
        ‖(((V' b.1 b.2 * (evaluationField hr D univ hG (TransportRule.mean S hr hG) K.a₀v K.a₁v n
          hn V b.1 b.2)⁻¹ : G.carrier) : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat) - 1‖ ≤ c) →
      D.stepGaugeFixing hr hG (TransportRule.mean S hr hG) K.a₀v K.a₁v n hn V 1
          (fun b ↦ S.unitBondLog hG n hn V'
            (evaluationField hr D univ hG (TransportRule.mean S hr hG) K.a₀v K.a₁v n hn V) b) =
        (TransportRule.mean S hr hG).gaugeFixingFunction n hn
          ((S.cells (n + 1) hn).pointsIn (D.Ω (n + 1))) V' := by
  obtain ⟨c, hc, hmove⟩ := h.exists_stepMovedField_unitBondLog_eq
  refine ⟨c, hc, fun S e he R _ D hK heM₁ n hn hΩ V hV V' hfix havg hclose ↦ ?_⟩
  exact DomainSeq.stepGaugeFixing_eq_of_forall_mem_bondsMeeting
    (hmove D hK heM₁ hn hΩ hV hfix havg hclose)

end MinimiserConstants

end WilsonLoop

end CoreLean
