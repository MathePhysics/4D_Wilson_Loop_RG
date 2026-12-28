module

public import CoreLean.WilsonLoop.Core.DeviationLower
public import CoreLean.WilsonLoop.Core.StepMoveFieldNumbers

/-!
# The configuration of a failed deviation test as a moved minimal configuration

In the proof of Core `lem:deviation-test-action` (`Continuum Limit Drafts/BALABAN_CORE.tex`, "The
plaquettes outside `N`") the configuration `U` of the lemma is compared with the minimal
configuration `Ũ` of the sequence `𝒮` of the cube: by `prop:action-fluctuation`, `U` and
`e^{ia₀𝓗(𝔟)}Ũ` are minimal configurations of the old sequence `Σ_1 ⊃ ⋯ ⊃ Σ_n` for the same data,
the data with the field `e^{iB'}V^{(n)} = V_n` on the bonds `𝖻(𝒪)`, `B'(b)` the logarithm of
`V_n(b) V^{(n)}(b)⁻¹`.  This file provides the pieces of that comparison.

## Main definitions

* `CoreLean.WilsonLoop.GField.logMoveOn`: the move `B'` from a gauge field `W` to a gauge field `V`
  on a set of bonds: `(1/i) log(V(b) W(b)⁻¹)` on the set, `0` off it.

## Main statements

* `CoreLean.WilsonLoop.GField.expChart_logMoveOn_mul_apply_of_mem`, `…_of_notMem`:
  `e^{iB'} W = V` on the set, near `W`, and `= W` off it.
* `CoreLean.WilsonLoop.GField.norm_val_logMoveOn_le`: `‖B'‖ ≤ (π/2) δ` if `V` is within `δ ≤ r_G` of
  `W` on the set.
* `CoreLean.WilsonLoop.GField.isLevelMove_logMoveOn`: on a set of bonds meeting `Ω_{n+1}` it is a
  move of the layer `n`.
* `CoreLean.WilsonLoop.HistoryTests.DeviationTestSetting.eqOnProblem_oldMovedData`: the data with
  the field `e^{iB'}V^{(n)}` on the layer `n` are the averages of `U` where the old sequence reads
  them.

## References

* Core, the proof of `lem:deviation-test-action`, "The plaquettes outside `N`",
  `prop:action-fluctuation`, `lem:logarithm`(ii), (iii).
-/

@[expose] public section

open Finset
open scoped ENNReal Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ}

open _root_.CoreLean.GaugeGroup

/-! ### The move from one gauge field to another on a set of bonds -/

namespace GField

variable {G : GaugeGroup N} (hG : G.LieInput) {m : ℕ} {B : Finset (Fin 4 × Site m)}
  {V W : GField G m} {b : Fin 4 × Site m}

/-- **The move from `W` to `V` on a set `B` of bonds** (Core, the proof of
`lem:deviation-test-action`, "The plaquettes outside `N`": `B'(b)` the logarithm of
`V_n(b) V^{(n)}(b)⁻¹` on `𝖻(𝒪)`): `(1/i) log(V(b) W(b)⁻¹)`, read in `𝔤`
(`logField`), on the bonds of `B`, and `0` on the others.  Near `W`, `e^{iB'} W = V` on
`B` (`expChart_logMoveOn_mul_apply_of_mem`) and `e^{iB'} W = W` off `B`.  The base `W` comes
first, as in `logField` and `expField`. -/
def logMoveOn (B : Finset (Fin 4 × Site m)) (W V : GField G m) : Fin 4 × Site m → LieSpace hG :=
  B.piecewise (logField hG W V) 0

theorem logMoveOn_of_mem (hb : b ∈ B) :
    logMoveOn hG B W V b = LieSpace.logChart hG (V b.1 b.2 * (W b.1 b.2)⁻¹) :=
  Finset.piecewise_eq_of_mem _ _ _ hb

theorem logMoveOn_of_notMem (hb : b ∉ B) : logMoveOn hG B W V b = 0 :=
  Finset.piecewise_eq_of_notMem _ _ _ hb

/-- **`e^{iB'} W = V` on `B`** near `W` (Core `lem:logarithm`(ii), `LieSpace.expChart_logChart`):
at a bond of `B` where `V` is within `r_G` of `W`. -/
theorem expChart_logMoveOn_mul_apply_of_mem {r : ℝ} (hr : G.IsLogRadius r) (hb : b ∈ B)
    (h : bondDeviation V W b ≤ ENNReal.ofReal r) :
    (expChart (logMoveOn hG B W V) * W) b.1 b.2 = V b.1 b.2 := by
  rw [Pi.mul_apply, Pi.mul_apply, expChart_apply, logMoveOn_of_mem hG hb,
    LieSpace.expChart_logChart hG hr ((bondDeviation_le_ofReal_iff hr.pos.le).1 h),
    inv_mul_cancel_right]

/-- **`e^{iB'} W = W` off `B`.** -/
theorem expChart_logMoveOn_mul_apply_of_notMem (hb : b ∉ B) :
    (expChart (logMoveOn hG B W V) * W) b.1 b.2 = W b.1 b.2 := by
  rw [Pi.mul_apply, Pi.mul_apply, expChart_apply, logMoveOn_of_notMem hG hb,
    LieSpace.expChart_zero, one_mul]

/-- **`‖B'‖ ≤ (π/2) δ`** (Core `lem:logarithm`(iii), `LieSpace.norm_val_logChart_le`): if `V` is
within `δ ≤ r_G` of `W` on `B` (`bondsDeviation`), the move from `W` to `V` on `B` is at most
`(π/2) δ` at every bond. -/
theorem norm_val_logMoveOn_le {r δ : ℝ} (hr : G.IsLogRadius r) (hδ : 0 ≤ δ) (hδr : δ ≤ r)
    (h : bondsDeviation B V W ≤ ENNReal.ofReal δ) (b : Fin 4 × Site m) :
    ‖LieSpace.val (logMoveOn hG B W V b)‖ ≤ Real.pi / 2 * δ := by
  by_cases hb : b ∈ B
  · have hd := (bondDeviation_le_ofReal_iff hδ).1 ((bondDeviation_le_bondsDeviation hb).trans h)
    rw [logMoveOn_of_mem hG hb]
    exact (LieSpace.norm_val_logChart_le hG hr (hd.trans hδr)).trans
      (mul_le_mul_of_nonneg_left hd (by positivity))
  · rw [logMoveOn_of_notMem hG hb]
    simpa using by positivity

/-- **The move on a set of bonds meeting `Ω_{n+1}` is a move of the layer `n`**
(`DomainSeq.IsLevelMove`, Core `prop:action-fluctuation`: `B'` lives on `𝖻(𝒪)`). -/
theorem isLevelMove_logMoveOn {S : Scales} {e R n : ℕ} {he : e ≤ S.mT} [NeZero R]
    {D : DomainSeq S e he R} (hn : n < S.k) {E : Finset (Fin 4 × Site (S.cellNum n))}
    (hE : E ⊆ S.bondsMeeting n hn.le (D.Ω (n + 1))) (W V : GField G (S.cellNum n)) :
    D.IsLevelMove n hn.le (logMoveOn hG E W V) :=
  D.isLevelMove_of_forall_notMem hn fun _ hb ↦ logMoveOn_of_notMem hG fun h ↦ hb (hE h)

end GField

/-! ### The old sequence of the cube -/

namespace HistoryTests

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {L : ℕ}
  {C : CubeSystem} {H : HistoryTests C G} {n : ℕ} {ℓ : Label C n} {hk : n < C.k}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}
  {eMc : ℕ} {Q : LocalisedBackgroundConstants} {a : ℝ} {P Q' : Finset (C.s (n + 1) hk).Idx}
  {c : (C.s (n + 1) hk).Idx} {Vn : GField G (C.cellNum n)}
  {D : DomainSeq C.toScales C.eM C.eM_le_mT 27} {V' : Data G C.toScales}
  {U' : SupportField G (univ : Finset (Site C.size))}
  {𝒮 : DomainSeq C.toScales C.eM C.eM_le_mT 27}

namespace DeviationTestSetting

variable (hS : H.DeviationTestSetting ℓ K hr hG eMc Q a P Q' c Vn D V' U')
include hS

/-- **The data with `e^{iB'}V^{(n)}` on the layer `n` are the averages of `U` where the old
sequence reads them** (Core, the proof of `lem:deviation-test-action`, "The plaquettes outside
`N`": `V_n = e^{iB'}V^{(n)}` on `𝖻(𝒪)` and `V^{(n)} = M^n(U)` on the other bonds of `T^{(n)}` in
`Σ_n`): for `b_⋆/2 ≤ r_G` and `‖V_n V^{(n)}⁻¹ - id‖ ≤ b_⋆/2` on `𝖻(𝒪)`, the data `oldMovedData`
at the base `Ũ` and the move `B'` from `V^{(n)}` to `V_n` on `𝖻(𝒪)` (`GField.logMoveOn`) agree
with the averages of `U` on the problem of `Σ_1 ⊃ ⋯ ⊃ Σ_n` on the torus. -/
theorem eqOnProblem_oldMovedData (ha : DeviationExplicitConstants K Q a)
    (h𝒮 : IsDeviationSeq K D 𝒮 c) (hbr : deviationBStar N L K.B₃ a / 2 ≤ r)
    (hcl : bondsDeviation (C.bondsMeeting n hk.le (deviationDomain hk c)) Vn
        (H.deviationField hk hr hG K 𝒮 (U'.extend V'.background)) ≤
      ENNReal.ofReal (deviationBStar N L K.B₃ a / 2)) :
    (oldMovedData hr hG n hk.le (Data.averages hr (U'.extend V'.background))
        (H.deviationBackground hr hG K 𝒮 (U'.extend V'.background))
        (GField.logMoveOn hG (C.bondsMeeting n hk.le (deviationDomain hk c))
          (H.deviationField hk hr hG K 𝒮 (U'.extend V'.background)) Vn)).EqOnProblem
      (𝒮.truncate n) univ (Data.averages hr (U'.extend V'.background)) := by
  refine ⟨⟨fun j hj b hb _ _ ↦ ?_⟩, fun b hb ↦ absurd (by rw [bondsIn_univ]; exact mem_univ b) hb⟩
  rcases eq_or_ne j n with rfl | hjn
  swap
  · rw [oldMovedData, Function.update_of_ne hjn]
  have hset := hS.isStepSetting ha h𝒮
  rw [oldMovedData, Function.update_self, show fieldAverage C.toScales hr j hj
    (H.deviationBackground hr hG K 𝒮 (U'.extend V'.background)) =
      H.deviationField hk hr hG K 𝒮 (U'.extend V'.background) from rfl]
  by_cases hbm : b ∈ C.bondsMeeting j hk.le (deviationDomain hk c)
  · rw [GField.expChart_logMoveOn_mul_apply_of_mem hG hr hbm
      ((bondDeviation_le_bondsDeviation hbm).trans (hcl.trans (ENNReal.ofReal_le_ofReal hbr))),
      Data.averages_apply_of_le hr _ hk.le]
    exact (hS.fieldAverage_apply_of_mem_bondsWithin
      (bondsMeeting_deviationDomain_subset_bondsWithin hS.eight_le_R hbm)).symm
  · -- a bond of the layer `n` of `𝒮`, where `Ũ` has the data `M^n(U)`
    rw [GField.expChart_logMoveOn_mul_apply_of_notMem hG hbm]
    rw [Scales.mem_bondsMeeting, not_or] at hbm
    have hΩ := (𝒮.truncate j).mem_layerBonds.1 hb
    rw [DomainSeq.truncate_Ω_of_le le_rfl] at hΩ
    have hbl : b ∈ 𝒮.layerBonds j hk.le :=
      𝒮.mem_layerBonds.2 ⟨hΩ.1, by rw [h𝒮.Ω_succ]; exact hbm.1, by rw [h𝒮.Ω_succ]; exact hbm.2⟩
    rw [HistoryTests.deviationField, evaluationField_eq_fieldAverage,
      hset.fieldAverage_stepBackgroundField hS.L_le_pow_eMc ha.deviationEps_le_a₁v H.𝔱 hk.le hbl]

end DeviationTestSetting

end HistoryTests

end CoreLean.WilsonLoop
