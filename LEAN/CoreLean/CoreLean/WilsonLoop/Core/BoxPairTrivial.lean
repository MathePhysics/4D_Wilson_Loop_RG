module

public import CoreLean.WilsonLoop.Core.BoxPairMatched
public import CoreLean.WilsonLoop.Core.ComplexMinimiserDefined
public import CoreLean.WilsonLoop.Core.CutTrivialField

/-!
# The box at the trivial pair

The configurations of the box of a component at a pair (Core `def:box-pair`, `def:chain-fields`) at
the averages `1`, for a centre with the outer field `V = 1` and the configuration `U^r_0 = 1`.  All
of them are trivial.

## Main statements

* `DomainSeq.complexAxialForm_self`, `DomainSeq.complexAxialMinimiser_self`: at the regular data
  of the base the background field vanishes and the minimiser is the base, for every radius and
  bound.
* `CubeTestParams.FreeDataProperty.one_mem_freeCriticalSet`: the trivial field is a critical small
  extension of the trivial outer field.
* `CubeTestParams.boxPairField_one`, `.boxPairBackground_one`, `.boxPairMatchedField_one`,
  `.boxPairConfig_one`, `.boxPairReference_one`: the field `F`, the background `V^r_Λ[1]`, the
  representative `F^d`, the configuration `U^r_0[1]` and the reference data `V_0[1]` are `1`.

## Implementation notes

* **The choices.**  The background field `𝓗(𝔟)` and the function `B(B')` of `prop:free-data`(iii)
  are chosen in the definitions.  The first vanishes at `𝔟 = 0` whatever is chosen: a family does by
  its bound, and the value where there is none is `0`.  For the second the bound of a family does
  not suffice.  That `B(0) = 0` at `V = 1` follows from the uniqueness of the critical orbit: the
  hypotheses are that there is a family, on a polydisc which is not empty, that the critical
  extensions of `1` form one orbit, and that `1` is one of them.  All are part of the conclusion of
  `prop:free-data` (`CubeTestParams.FreeDataProperty`).

## References

* Core `def:box-pair`, `def:chain-fields`, `def:box-background`(iii), `prop:free-data`,
  `thm:background-field`(ii).
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open GaugeGroup RetainedVariational RetainedGauge

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### The minimiser at the data of its base -/

namespace DomainSeq

variable {S : Scales} {e R : ℕ} {he : e ≤ S.mT} [NeZero R] (D : DomainSeq S e he R)
  (hG : G.LieInput) (W : Finset (Site S.size)) (V₀ : Data G S) (U₀ : GField G S.size) (ρ B₆ : ℝ)

/-- **At the regular data of the base the background field vanishes** (Core
`thm:background-field`(ii)), for every radius and bound: a family vanishes at `𝔟 = 0` by its bound,
and where there is none the field is `0` by definition.  `complexAxialForm_base` is the case of a
base. -/
theorem complexAxialForm_self : D.complexAxialForm hG W V₀ U₀ ρ B₆ (V₀.toLayer D) = 0 := by
  rw [complexAxialForm, layerRows_self, supportBackgroundField]
  refine (congrArg _ ?_).trans (map_zero (Form1.castₗ D.size_eq_N0.symm))
  by_cases h : ∃ φ, IsLandauFamilyOn D.toSeqDom hG (S.toTorus W) (V₀.toLayer D)
      (U₀.toConfig.cast D.size_eq_N0) ρ B₆ φ
  · exact backgroundFieldOn_zero h
  · unfold backgroundFieldOn holoFamily
    rw [dite_eq_right fun h' ↦ h h'.2]
    rfl

/-- **At the regular data of the base the minimiser is the base** (Core `def:chain-pair`(ii)), for
every radius and bound. -/
theorem complexAxialMinimiser_self :
    D.complexAxialMinimiser hG W V₀ U₀ ρ B₆ (V₀.toLayer D) = U₀.toConfig := by
  rw [complexAxialMinimiser, complexAxialForm_self, gaugedMove_zero]

/-- The site factors of the vanishing move are trivial (Core `eq:site-factors`), at the points of
`T^{(n)}` whose scale is at most `n`. -/
theorem siteFactor_zero (U : Config N S.size) {n : ℕ} (hn : n ≤ S.k) (y : (S.cells n hn).Idx)
    (hy : D.toDomSeq.sc ((S.cells n hn).centre y) ≤ n) :
    D.siteFactor 0 U ((S.cells n hn).centre y) = 1 := by
  have h := D.moveGauge_mul_siteFactor 0 U hn y hy
  have h₀ : Form1.cast D.size_eq_N0 (0 : Form1 N S.size) = 0 := map_zero (Form1.castₗ D.size_eq_N0)
  rwa [moveGauge, h₀, smul_zero, RelativeAverage.moveC_zero,
    principalAdmissibleTransformation_self, one_mul] at h

end DomainSeq

/-! ### The gauge of a forest at the trivial field, and pieced data -/

omit [NeZero N] in
/-- The trivial field is in the gauge of every forest. -/
theorem forestGauge_one {m : ℕ} {K : Type*} [Group K] {A : Set (Site m)}
    {T : Set (Fin 4 × Site m)} : forestGauge A T (1 : Fin 4 → Site m → K) = 1 := by
  rcases isEmpty_or_nonempty (RootedForest A T) with h | ⟨⟨F⟩⟩
  · exact forestGauge_of_isEmpty 1
  · rw [forestGauge_eq F]
    exact (F.eq_transform 1 (one_mem _) fun _ _ ↦ by rw [one_smul]; rfl).symm

omit [NeZero N] in
/-- Data pieced together with themselves. -/
@[simp]
theorem ComplexData.piecewise_self {S : Scales}
    (B : ∀ i, i ≤ S.k → Finset (Fin 4 × Site (S.cellNum i))) (W : ComplexData N S) :
    ComplexData.piecewise B W W = W :=
  funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ ite_self _

/-! ### The averages and the straight data of the trivial field -/

namespace Scales

variable (S : Scales)

omit [NeZero N] in
/-- The averages of the trivial configuration are trivial. -/
@[simp]
theorem complexAverages_one : S.complexAverages (1 : Config N S.size) = 1 := by
  funext i
  unfold complexAverages
  split_ifs with hi
  exacts [complexAverage_one hi, rfl]

omit [NeZero N] in
/-- The straight data of the trivial field are trivial (Core `def:cube-minimiser`(i)). -/
@[simp]
theorem complexStraightData_one (n : ℕ) (hn : n ≤ S.k) :
    S.complexStraightData n hn (1 : Config N (S.cellNum n)) = 1 := by
  have h : S.complexStraightExt n hn (1 : Config N (S.cellNum n)) = 1 := by
    funext μ x
    simp only [complexStraightExt, Config.gridExt]
    exact ite_self _
  rw [complexStraightData_eq_complexAverages, h, complexAverages_one]

end Scales

/-! ### The box -/

namespace CubeTestParams

variable [CompactSpace G.carrier] {C : CubeSystem} {P : CubeTestParams C G}
  {𝔱 : TransportRule G C.toScales} {n : ℕ} {hn : n ≤ C.k} {Z Λ : Finset (Site C.size)} {s : ℝ}
  {h : LatticeSymm (C.cellNum n)} {z : BoxPairCentre C n G}

/-- **The trivial field is a critical small extension of the trivial outer field** (Core
`prop:free-data`(i)): the critical small extensions are the minima of the action of `U_{n,Z}`, and
at the trivial field this action is `0`. -/
theorem FreeDataProperty.one_mem_freeCriticalSet {Ve : GField G (C.cellNum n)} {ε B₈ : ℝ}
    (H : P.FreeDataProperty 𝔱 n hn Z Λ 1 Ve ε s B₈) (ha : 0 ≤ P.a₀v) (hs : 0 ≤ s) :
    1 ∈ P.freeCriticalSet 𝔱 n hn Z Λ s 1 := by
  have h₁ : (1 : GField G (C.cellNum n)) ∈ C.smallExtensions n hn Z Λ s 1 :=
    ⟨GField.self_mem_extensions _ 1, fun p _ ↦
      (congrArg _ (plaqDev_one (n := C.cellNum n) p)).trans_le (by simpa using hs)⟩
  rw [H.criticalSet_eq_minSet]
  refine ⟨h₁, fun W _ ↦ ?_⟩
  have hmin := (freeMinimiser_spec (H.isFreeDefined 1 h₁)).1
  rw [cubeData_one] at hmin
  exact (hmin.2 ⟨one_mem_regularFields ha, one_mem_fieldsWithData _ _ _⟩).trans
    (SupportField.action_one_le _)

section One

variable (hR : C.IsFreeDataRegion n hn Z Λ) (hz : z.outer = 1)
  (hf : ∃ Bf, P.IsFreeDataFamily 𝔱 n hn Z Λ s 1 1 z.outerRadius z.outerBound Bf)
  (hε : 0 ≤ z.outerRadius) (hO : P.HasFreeCriticalOrbit 𝔱 n hn Z Λ s 1)
  (h₁ : 1 ∈ P.freeCriticalSet 𝔱 n hn Z Λ s 1)

include hR hz hf hε hO h₁

omit [NeZero N] in
/-- **The field `F = e^{iB(B')}V` of the box is trivial at the trivial pair** (Core
`def:box-pair`(i)): it is a critical small extension of `1` which is `1` on `𝗀_Λ`, and there is only
one (`HasFreeCriticalOrbit.existsUnique_eq_on_entryBonds`). -/
theorem boxPairField_one : P.boxPairField 𝔱 n hn Z Λ s z 1 = 1 := by
  rw [← hz] at hf hO h₁
  obtain ⟨B, hB, hmem, hF⟩ := exists_boxPairField_eq (B' := fun _ ↦ ⟨0, G.zero_mem_lie⟩) hf
    (fun _ ↦ by simpa using hε) (boxPairRows_vary fun _ ↦ by simpa using Real.log_pos one_lt_two)
  rw [vary_const_zero] at hmem hF
  have hY : GField.vary _ B 1 z.outer = z.outer := by
    refine (hO.existsUnique_eq_on_entryBonds hR z.outer).unique ⟨hmem, fun b hb ↦ ?_⟩
      ⟨hz ▸ h₁, fun _ _ ↦ rfl⟩
    have hb' := Scales.entryBonds_subset_bondsMeeting _ hb
    have h₀ : (B ⟨b, hb'⟩ : Mat) = 0 := (hB _).trans (congrArg Subtype.val
      ((isFreeDataFamily_freeDataFamily hf).eq_zero_of_mem_entryBonds 0 (by simpa using hε) _ hb))
    rw [GField.vary_of_mem _ _ _ hb']
    exact mul_eq_right.2 (Subtype.ext (by simp [h₀]))
  rwa [hY, hz] at hF

omit [NeZero N] in
/-- **The background `V^r_Λ[1]` of the box is trivial** (Core `def:box-pair`(i)). -/
theorem boxPairBackground_one : P.boxPairBackground 𝔱 n hn Z Λ s h z 1 = 1 := by
  rw [boxPairBackground, boxPairField_one hR hz hf hε hO h₁]
  exact (congrArg (· • (1 : Config N (C.cellNum n))) forestGauge_one).trans (one_smul _ _)

omit [NeZero N] in
/-- **The representative `F^d` of the box is trivial at the trivial pair** (Core
`def:chain-fields`). -/
theorem boxPairMatchedField_one : P.boxPairMatchedField 𝔱 n hn Z Λ s h z 1 = 1 := by
  rw [boxPairMatchedField, boxPairMatch, boxPairField_one hR hz hf hε hO h₁,
    forestMatch_eq_one (hR.nonempty_entryLinesForest h).some fun _ _ ↦ rfl, one_smul]

/-- **The configuration `U^r_0[1]` of the box is trivial** (Core `def:box-pair`(ii)). -/
theorem boxPairConfig_one (hz' : z.field = 1) : P.boxPairConfig 𝔱 n hn Z Λ s h z 1 = 1 := by
  have hb : P.boxBackground 𝔱 n hn Z Λ s h 1 = 1 := boxBackground_eq_of_mem
    (hO.hasBoxBackground_of_isFreeDataRegion hR h) ⟨h₁, fun _ _ ↦ rfl⟩
  have hd : (1 : Data G C.toScales).toComplex = 1 := rfl
  rw [boxPairConfig, boxPairBackground_one hR hz hf hε hO h₁, hz, hb, cubeData_one,
    Scales.complexStraightData_one, hd, ComplexData.piecewise_self, ← hd,
    ComplexData.toLayer_toComplex, DomainSeq.complexAxialMinimiser_self, hz', GField.toConfig_one]

/-- **The form `𝔸_0[1]` vanishes** (Core `def:box-pair`(iii)). -/
theorem boxPairForm_one (hz' : z.field = 1) : P.boxPairForm 𝔱 n hn Z Λ s h z 1 = 0 := by
  have hd : (1 : Data G C.toScales).toComplex = 1 := rfl
  rw [boxPairForm, boxPairConfig_one hR hz hf hε hO h₁ hz', Scales.complexAverages_one,
    ComplexData.piecewise_self, ← hd, ComplexData.toLayer_toComplex,
    DomainSeq.complexAxialForm_self]

/-- **The reference data `V_0[1]` of the box are trivial** (Core `def:box-pair`(iv)). -/
theorem boxPairReference_one (hz' : z.field = 1) : P.boxPairReference 𝔱 n hn Z Λ s h z 1 = 1 := by
  have hg : P.boxPairGauge 𝔱 n hn Z Λ s h z 1 = 1 := by
    ext1 y
    simp only [boxPairGauge, boxPairForm_one hR hz hf hε hO h₁ hz', GaugeTransform.ofFun_apply]
    split_ifs
    exacts [DomainSeq.siteFactor_zero _ _ hn y (sc_freeSeq_le _), rfl]
  rw [boxPairReference, hg, boxPairForm_one hR hz hf hε hO h₁ hz',
    boxPairBackground_one hR hz hf hε hO h₁, smul_zero, RelativeAverage.moveC_zero,
    Scales.complexAverages_one, one_smul]
  exact Function.update_eq_self n _

end One

end CubeTestParams

end CoreLean.WilsonLoop
