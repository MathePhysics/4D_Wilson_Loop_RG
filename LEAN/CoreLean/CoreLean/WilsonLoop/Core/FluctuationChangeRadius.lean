module

public import CoreLean.WilsonLoop.Core.FluctCoordRadius
public import CoreLean.WilsonLoop.Core.FluctuationJacobian
public import CoreLean.WilsonLoop.Core.UnitAverageChangeRadius

/-!
# Changing the log radius in the coordinates of a fluctuation

Core `lem:unit-average-bond` and `thm:fluctuation-coordinates` use a single log radius.
Here we compare two choices on their common domain.

## Main results

* `unitD_apply_congr_radius` compares the fixed points on the closed balls of both
  constructions. `unitD_congr_radius` compares germs on the whole lattice.
* `fluctCoord_congr_radius` and `fluctJacobian_congr_radius` compare the coordinates
  and their Jacobian, including on the boundary of the coordinate balls.

## Proof

On the bonds of a coordinate setting the loops lie strictly inside the log ball.
The maps of Core `def:unit-average` there agree with the holomorphic ones. The
fixed-point ball still depends on the radius, but the quadratic estimate puts each
solution in both balls. For Core `eq:jacobian` we compare the germs of `h D̃` at
`C B̃`, which lies in the interior even when `B̃` is on the boundary.
-/

@[expose] public section

open Filter Topology

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup

variable {N L m : ℕ} [NeZero (L * m)] {G : GaugeGroup N} {r r' : ℝ}
  {V : Config N (L * m)} {c : Fin 4 × Site m}

/-! ### The fixed point at one bond -/

section Bond

variable {u u' : Site (L * m) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {A A' B : Form1 N (L * m)}

/-- In Core `lem:unit-average-bond`(iii) the solution is bounded by the input itself,
since `C_ul a₇ ≤ 1/12`. In particular it fits in any fixed-point ball containing the input. -/
theorem norm_unitD_apply_le_blockNorm (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m)
    (h : IsNearTrivialWith L G V c (unitNearRadius r L) u A)
    (hB : blockNorm L c B ≤ unitFixedRadius r L) :
    ‖unitD r L V B c.1 c.2‖ ≤ blockNorm L c B := by
  refine (norm_unitD_apply_le hr hL hm h hB).trans ?_
  rw [sq, ← mul_assoc]
  refine mul_le_of_le_one_left (blockNorm_nonneg c B) ?_
  exact (mul_le_mul_of_nonneg_left hB (unitConst_pos hr.pos hL.pos).le).trans
    ((unitConst_mul_unitFixedRadius_le hr.pos hL.pos).trans (by norm_num))

/-- The two solutions of Core `eq:unit-linearising` agree on the intersection of the
closed balls of `lem:unit-average-bond`(iii). Their local gauges may differ. -/
theorem unitD_apply_congr_radius (hr : G.IsLogRadius r) (hr' : G.IsLogRadius r')
    (hL : Odd L) (hm : 2 ≤ m)
    (h : IsNearTrivialWith L G V c (unitNearRadius r L) u A)
    (h' : IsNearTrivialWith L G V c (unitNearRadius r' L) u' A')
    (hB : blockNorm L c B ≤ unitFixedRadius r L)
    (hB' : blockNorm L c B ≤ unitFixedRadius r' L) :
    unitD r L V B c.1 c.2 = unitD r' L V B c.1 c.2 := by
  obtain ⟨hz, hfix⟩ := unitD_apply_spec_of_le hr' hL hm h' hB'
  have hz' := (norm_unitD_apply_le_blockNorm hr' hL hm h' hB').trans hB
  refine unitD_apply_eq_of_le hr hL hm h hB hz' (hfix.trans ?_)
  rw [h'.unitFixedMap_eq_Ct hr' hL hm hB' hz, h.unitFixedMap_eq_Ct hr hL hm hB hz']

end Bond

/-! ### Germs in a setting of the coordinates -/

variable {S : CoordinateSets L m} {F F' : Config N (L * m)}

variable (hr : G.IsLogRadius r) (hr' : G.IsLogRadius r') (hL : Odd L) (hm : 2 ≤ m)
  (h : IsCoordinateSetting G r S F V) (h' : IsCoordinateSetting G r' S F' V)

include hr hr' hL hm h h'

/-- Near any interior input the solutions of Core `prop:unit-linearising`(ii) agree
simultaneously on all coarse bonds of the setting. -/
theorem IsCoordinateSetting.eventually_unitD_congr_radius {B : Form1 N (L * m)}
    (hB : ‖B‖ < min (unitFixedRadius r L) (unitFixedRadius r' L)) :
    ∀ᶠ X in 𝓝 B, ∀ c ∈ S.coarse, unitD r L V X c.1 c.2 = unitD r' L V X c.1 c.2 := by
  filter_upwards [continuousAt_id.norm.eventually (gt_mem_nhds hB)] with X hX
  intro c hc
  obtain ⟨u, A, hu⟩ := h.near c hc
  obtain ⟨u', A', hu'⟩ := h'.near c hc
  obtain ⟨h₁, h₂⟩ := le_min_iff.mp ((blockNorm_le_norm c X).trans hX.le)
  exact unitD_apply_congr_radius hr hr' hL hm hu hu' h₁ h₂

/-- For a full lattice setting the two solutions in Core `prop:unit-linearising`(ii)
have the same germ at zero. This compares the solutions on the full torus when
identifying the germs of the step functionals in [WL] `lem:infinite-volume`(iv).
At a nonzero projected fluctuation the Jacobian uses the preceding local version. -/
theorem unitD_congr_radius [NeZero m] (hS : S.coarse = Finset.univ) :
    unitD r L V =ᶠ[𝓝 0] unitD r' L V := by
  have h0 : ‖(0 : Form1 N (L * m))‖ < min (unitFixedRadius r L) (unitFixedRadius r' L) := by
    rw [norm_zero]
    exact lt_min (unitFixedRadius_pos hr.pos hL.pos) (unitFixedRadius_pos hr'.pos hL.pos)
  filter_upwards [h.eventually_unitD_congr_radius hr hr' hL hm h' h0] with X hX
  exact funext fun μ ↦ funext fun y ↦ hX (μ, y) (by rw [hS]; exact Finset.mem_univ _)

/-- The projection in Core `eq:fluctuation-coordinates` agrees on any common setting. -/
theorem IsCoordinateSetting.unitProj_congr_radius :
    unitProj r L V S.coarse = unitProj r' L V S.coarse :=
  WilsonLoop.unitProj_congr_radius hL (fun _ ↦ h.avgLoopsLtAt hr hL hm)
    (fun _ ↦ h'.avgLoopsLtAt hr' hL hm)

/-- The germ needed for the determinant in Core `eq:jacobian`. Only the values of
`D̃` on the coarse bonds are used, even for the derivative. -/
theorem unitH_unitD_congr_radius {B : Form1 N (L * m)}
    (hB : ‖B‖ ≤ min (fluctCoordRadius r L) (fluctCoordRadius r' L)) :
    (fun X ↦ unitH r L V S.coarse (unitD r L V X)) =ᶠ[𝓝 (unitProj r L V S.coarse B)]
      (fun X ↦ unitH r' L V S.coarse (unitD r' L V X)) := by
  obtain ⟨h₁, h₂⟩ := le_min_iff.mp hB
  have hproj : ‖unitProj r L V S.coarse B‖ <
      min (unitFixedRadius r L) (unitFixedRadius r' L) := by
    refine lt_min ?_ ?_
    · exact (h.norm_unitProj_le_unitFixedRadius_div_two hr hL hm
        (mul_fluctCoordRadius_le hr.pos hL.pos) h₁).trans_lt
          (half_lt_self (unitFixedRadius_pos hr.pos hL.pos))
    · rw [h.unitProj_congr_radius hr hr' hL hm h']
      exact (h'.norm_unitProj_le_unitFixedRadius_div_two hr' hL hm
        (mul_fluctCoordRadius_le hr'.pos hL.pos) h₂).trans_lt
          (half_lt_self (unitFixedRadius_pos hr'.pos hL.pos))
  filter_upwards [h.eventually_unitD_congr_radius hr hr' hL hm h' hproj] with X hX
  rw [unitH_congr_radius hL (fun _ ↦ h.avgLoopsLtAt hr hL hm)
    (fun _ ↦ h'.avgLoopsLtAt hr' hL hm)]
  exact unitH_congr hX

/-! ### The coordinates and the Jacobian -/

variable {hG : G.LieInput} {B : S.starBonds → LieSpace hG}
  (hB : ‖lieForm hG S.starBonds B‖ ≤ min (fluctCoordRadius r L) (fluctCoordRadius r' L))

include hB

/-- The form `B'` of Core `eq:fluctuation-coordinates` agrees at the two radii. -/
theorem linearisedForm_congr_radius :
    linearisedForm hG r L S V B = linearisedForm hG r' L S V B := by
  rw [linearisedForm, linearisedForm, unitLinearising_apply, unitLinearising_apply,
    ← h.unitProj_congr_radius hr hr' hL hm h']
  exact congrArg (_ - ·) (unitH_unitD_congr_radius hr hr' hL hm h h' hB).eq_of_nhds

/-- The Lie algebra coordinates of Core `eq:fluctuation-coordinates` agree. -/
theorem linearisedField_congr_radius :
    linearisedField hG r L S V B = linearisedField hG r' L S V B := by
  rw [linearisedField_eq_lieRestrict, linearisedField_eq_lieRestrict,
    linearisedForm_congr_radius hr hr' hL hm h h' hB]

omit h h' in
/-- The field `Ψ(W, B̃)` of Core `eq:fluctuation-coordinates` agrees at the two radii. -/
theorem fluctCoord_congr_radius {W : GField G (L * m)}
    (hW : IsCoordinateSetting G r S F W.toConfig)
    (hW' : IsCoordinateSetting G r' S F' W.toConfig) :
    fluctCoord hG r L S W B = fluctCoord hG r' L S W B := by
  funext b
  rw [fluctCoord_apply, fluctCoord_apply, linearisedField_congr_radius hr hr' hL hm hW hW' hB]

/-- The last determinant in Core `eq:jacobian` agrees by equality of the germs at `C B̃`. -/
theorem linearisingDet_congr_radius :
    linearisingDet hG r L S V B = linearisingDet hG r' L S V B := by
  rw [linearisingDet, linearisingDet, ← h.unitProj_congr_radius hr hr' hL hm h',
    (unitH_unitD_congr_radius hr hr' hL hm h h' hB).fderiv_eq]

/-- All three factors of the Jacobian in Core `eq:jacobian` agree at the two radii. -/
theorem fluctJacobian_congr_radius [CompactSpace G.carrier] :
    fluctJacobian hG r L S V B = fluctJacobian hG r' L S V B := by
  rw [fluctJacobian, fluctJacobian,
    centralFactor_congr_radius hL (fun _ ↦ h.avgLoopsLtAt hr hL hm)
      (fun _ ↦ h'.avgLoopsLtAt hr' hL hm) hG,
    linearisedField_congr_radius hr hr' hL hm h h' hB,
    linearisingDet_congr_radius hr hr' hL hm h h' hB]

end CoreLean.WilsonLoop
