module

public import CoreLean.RelativeAverageCov
public import CoreLean.WilsonLoop.Lattice.ForestGaugeMove
public import CoreLean.WilsonLoop.Lattice.GField

/-!
# The gauge of a forest for a small complex move of any gauge field

`RootedForest.gaugedForm` puts a small complex move `e^{iX} U` into the gauge of a forest `T` for a
field `U` which equals `1` on `T`.  For any gauge field `V` the field `U = V^{u_V}` in the gauge of
the forest equals `1` on `T`, and `(e^{iX} V)^{u_V} = e^{iX₁} U` with `X₁(b) = Ad_{u_V(b₋)} X(b)`, a
form of the same size, as `u_V` has unitary values.  So the move `e^{iX} V` in the gauge of the
forest is a small move of `V` in this gauge.

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) has this in the proof of `prop:box-pair`(i),
for the tree `G_r` of the box: "moving the factors `E^{±1}` to the left gives `h(x) = e_x h₀(x)`".

## Main statements

* `CoreLean.WilsonLoop.RootedForest.exists_moveC_eq_transform_smul_moveC`

## References

* Core, `prop:box-pair`(i), `def:box-background`(ii).
-/

public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.RootedForest

open AverageHolo Complex RelativeAverage

variable {N n : ℕ} [NeZero n] {A : Set (Site n)} {T : Set (Fin 4 × Site n)} (F : RootedForest A T)

/-- **A small move of a gauge field, in the gauge of a forest, is a small move of the field in this
gauge** (Core, the proof of `prop:box-pair`(i)): let the heights of the forest be less than `D`, and
`X` a form with values in `𝔤^c`, `‖X‖_∞ ≤ a`, `512 (2D + 1) a ≤ 1`. With the transformations `u` of
`e^{iX} V` and `u_V` of `V` which make them `1` on the forest, `(e^{iX} V)^u = e^{iX'} V^{u_V}` for
a form `X'` with values in `𝔤^c`, at most `2 (2D + 1) a`, and equal to `X` at the bonds with no end
in the set `A` of the forest. -/
theorem exists_moveC_eq_transform_smul_moveC {G : GaugeGroup N} (hG : G.LieInput) (V : GField G n)
    {X : Form1 N n} {a : ℝ} {D : ℕ} (hD : ∀ x ∈ A, F.height x < D) (hXC : ∀ μ x, X μ x ∈ G.lieC)
    (hX : ∀ μ x, ‖X μ x‖ ≤ a) (ha : 512 * (2 * D + 1) * a ≤ 1) :
    ∃ X' : Form1 N n, (∀ μ x, X' μ x ∈ G.lieC) ∧ (∀ μ x, ‖X' μ x‖ ≤ 2 * (2 * D + 1) * a) ∧
      (∀ μ x, x ∉ A → x + unit n μ ∉ A → X' μ x = X μ x) ∧
      F.transform (moveC V.toConfig X) • moveC V.toConfig X =
        moveC (F.transform V • V).toConfig X' := by
  set u := GaugeTransform.map G.carrier.subtype (F.transform V) with hu
  have huG : ∀ x, u x ∈ G.carrier := fun x ↦ (F.transform V x).2
  have hUG : ∀ μ x, (F.transform V • V).toConfig μ x ∈ G.carrier := fun μ x ↦
    ((F.transform V • V) μ x).2
  have hU : ∀ b ∈ T, (F.transform V • V).toConfig b.1 b.2 = 1 := fun b hb ↦
    congrArg Subtype.val (F.smul_transform_apply_eq_one V hb)
  have hXC' : ∀ μ x, AdF u X μ x ∈ G.lieC := fun μ x ↦
    GaugeGroup.Ad_mem_lieC_of_mem (huG x) (hXC μ x)
  have hX' : ∀ μ x, ‖AdF u X μ x‖ ≤ a := fun μ x ↦
    (SmallPlaquettes.norm_Ad_unitary G (huG x) _).trans_le (hX μ x)
  have hmove : moveC (F.transform V • V).toConfig (AdF u X) = u • moveC V.toConfig X := by
    rw [GField.toConfig_smul]
    exact moveC_gauge V.toConfig u X
  have hw : u ∈ GaugeTransform.trivialOff A := GaugeTransform.mem_trivialOff.2 fun x hx ↦ by
    rw [hu, GaugeTransform.map_apply, F.transform_apply_of_notMem V hx, map_one]
  have ha₂ : a < Real.log 2 := by
    have h₀ : 0 ≤ (D : ℝ) * max a 0 := by positivity
    rcases le_or_gt a 0 with h | h
    · exact h.trans_lt (Real.log_pos one_lt_two)
    · rw [max_eq_left h.le] at h₀
      linarith [Real.log_two_gt_d9]
  refine ⟨F.gaugedForm (F.transform V • V).toConfig (AdF u X),
    F.gaugedForm_mem_lieC hG hUG hU hD hXC' hX' ha, F.norm_gaugedForm_le hG hUG hU hD hXC' hX' ha,
    fun μ x hx hx' ↦ ?_, ?_⟩
  · rw [F.gaugedForm_of_notMem hx hx' ((hX' μ x).trans_lt ha₂)]
    change Ad (u x) (X μ x) = X μ x
    rw [GaugeTransform.mem_trivialOff.1 hw x hx]
    simp [Ad]
  · rw [F.moveC_gaugedForm hG hUG hU hD hXC' hX' ha, hmove, F.transform_smul_smul hw]

end CoreLean.WilsonLoop.RootedForest
