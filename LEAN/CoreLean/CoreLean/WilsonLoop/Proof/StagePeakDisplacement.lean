module

public import CoreLean.WilsonLoop.Core.StageChangeOfVariables
public import CoreLean.WilsonLoop.Core.TranslatedTransports
public import CoreLean.WilsonLoop.Proof.BoxTestComparison
public import CoreLean.WilsonLoop.Proof.StageLogPeak

/-!
# The displacement of the tests of a stage between two lattices — Supplement `eq:excess-tests`

In the proof of Supplement `eq:excess-tests` (`sec:two-run-density-operation`, "Displacement of the
tests" and "Integration on the excess") the fields of a stage in run A and in run B, and their
reference fields, are close bond by bond. The largest logarithm `‖P_j‖_∞ = max_{b ∈ D*_j} ‖g_j B_j‖`
then changes by at most a constant times this distance, "the displacement estimate", and the soft
test `χ'_j = χ̄(f'_j/(2δ'_j))` by the distance over `2 δ'_j κ_s`, the inverse soft width.

The two runs live on different lattices. Bonds are matched by a relation: `FieldsWithin B V W B' V'
W' d` says that every bond of `B` has a partner in `B'` at which the pair of fields `(V, W)` is
within `d` of `(V', W')`. For two shifted systems the partner is the same bond, read on the lattice
of the other run.

## Main definitions

* `CoreLean.WilsonLoop.FieldsWithin`: the one-sided distance of two pairs of fields on two sets of
  bonds.

## Main results

* `CoreLean.WilsonLoop.norm_bondLog_sub_bondLog_le`: the logarithms of two deviations at most `1/2`
  differ by at most `12` times the distance of the fields.
* `CoreLean.WilsonLoop.FieldsWithin.bondsLogNorm_le_add`, `.bondsDeviation_le_add`: the largest
  logarithm and the largest deviation.
* `CoreLean.WilsonLoop.Label.IsSmallOld.stageLogPeak_le_add`, `.abs_stageLogPeak_sub_le`: the
  largest logarithm of a stage in two runs, `‖P^A_j‖_∞ ≤ ‖P^B_j‖_∞ + 12 d`.
* `CoreLean.WilsonLoop.Label.IsSmallOld.stageDeviationTest_le_add`,
  `.stageSoftFactor_le_add`: the soft tests, `χ'^B_j ≤ χ'^A_j + d/(2 δ'_j κ_s)`.

## Implementation notes

The estimates are one-sided, as the excess on one side is. The bound of the distance `d` by the
geometric rate `L^{-κ j}` is Supplement `eq:stage-shift` and the comparison of the references before
it, and is not proved here. The numbers `12` and `1/2` are those of the Lipschitz bound of the
logarithm `CoreLean.RelativeAverage.LogM_lip`.

## References

* Supplement, `sec:two-run-density-operation`, `eq:excess-tests`.
* Core, `def:preparatory-tests`(iii), (v), `lem:logarithm`, `def:soft-test`.
-/

@[expose] public section

open Finset

open scoped ENNReal NNReal Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### Two pairs of fields on two lattices -/

section Fields

variable {m m' : ℕ} {B : Finset (Fin 4 × Site m)} {B' : Finset (Fin 4 × Site m')}
  {V W : GField G m} {V' W' : GField G m'} {b : Fin 4 × Site m} {b' : Fin 4 × Site m'} {d : ℝ}

/-- The distance `‖V(b) - V'(b')‖` in the operator norm of the values of two gauge fields, on two
lattices, at two bonds. -/
def linkDist (V : GField G m) (V' : GField G m') (b : Fin 4 × Site m) (b' : Fin 4 × Site m') : ℝ :=
  ‖(((V b.1 b.2 : G.carrier) : GLN) : Mat) - (((V' b'.1 b'.2 : G.carrier) : GLN) : Mat)‖

theorem linkDist_nonneg : 0 ≤ linkDist V V' b b' :=
  norm_nonneg _

@[simp]
theorem linkDist_self : linkDist V V b b = 0 := by
  simp [linkDist]

theorem linkDist_comm : linkDist V V' b b' = linkDist V' V b' b :=
  norm_sub_rev _ _

/-- The quotients `V(b) W(b)⁻¹` of two pairs of fields are as close as the fields. -/
theorem norm_mul_inv_sub_mul_inv_le_linkDist :
    ‖(((V b.1 b.2 * (W b.1 b.2)⁻¹ : G.carrier) : GLN) : Mat) -
        (((V' b'.1 b'.2 * (W' b'.1 b'.2)⁻¹ : G.carrier) : GLN) : Mat)‖ ≤
      linkDist V V' b b' + linkDist W W' b b' := by
  have hU {k : ℕ} (F : GField G k) (c : Fin 4 × Site k) :
      LatticePaths.IsU (F c.1 c.2 : GLN) := G.unitary _ (F c.1 c.2).2
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, linkDist]
  refine (LatticePaths.norm_mul_sub_mul_le_of_isU (hU V b) (hU W' b').inv).trans_eq ?_
  rw [norm_inv_sub_inv_of_isU (hU W b) (hU W' b')]

/-- **The displacement of the logarithm at a bond** (Core, `lem:logarithm`(i)): for two pairs of
fields whose deviations are at most `1/2`, the logarithms `(1/i) log(V(b) W(b)⁻¹)` differ by at
most `12` times the distance of the fields. -/
theorem norm_bondLog_sub_bondLog_le (h : bondDeviation V W b ≤ ENNReal.ofReal (1 / 2))
    (h' : bondDeviation V' W' b' ≤ ENNReal.ofReal (1 / 2)) :
    ‖bondLog V W b - bondLog V' W' b'‖ ≤ 12 * (linkDist V V' b b' + linkDist W W' b b') := by
  rw [bondDeviation_le_ofReal_iff (by norm_num)] at h h'
  rw [bondLog, bondLog, ← smul_sub, norm_smul, norm_neg, Complex.norm_I, one_mul]
  exact (RelativeAverage.LogM_lip h h').trans
    (mul_le_mul_of_nonneg_left norm_mul_inv_sub_mul_inv_le_linkDist (by norm_num))

/-- The deviation `‖V(b) W(b)⁻¹ - 1‖` changes by at most the distance of the fields. -/
theorem bondDeviation_le_add_linkDist :
    bondDeviation V W b ≤ bondDeviation V' W' b' +
      ENNReal.ofReal (linkDist V V' b b' + linkDist W W' b b') := by
  rw [bondDeviation_eq_ofReal, bondDeviation_eq_ofReal,
    ← ENNReal.ofReal_add (norm_nonneg _) (add_nonneg linkDist_nonneg linkDist_nonneg)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h := norm_mul_inv_sub_mul_inv_le_linkDist (V := V) (W := W) (V' := V') (W' := W')
    (b := b) (b' := b')
  linarith [norm_sub_le_norm_sub_add_norm_sub
    (((V b.1 b.2 * (W b.1 b.2)⁻¹ : G.carrier) : GLN) : Mat)
    (((V' b'.1 b'.2 * (W' b'.1 b'.2)⁻¹ : G.carrier) : GLN) : Mat) 1]

/-- **The pair of fields `(V, W)` on `B` is within `d` of the pair `(V', W')` on `B'`**: every bond
`b` of `B` has a partner `b'` in `B'` with `‖V(b) - V'(b')‖ + ‖W(b) - W'(b')‖ ≤ d`. The two pairs
may live on two lattices (Supplement, `sec:two-run-density-operation`: the fields of a stage and
their references on `D*_j`, in two runs). -/
def FieldsWithin (B : Finset (Fin 4 × Site m)) (V W : GField G m)
    (B' : Finset (Fin 4 × Site m')) (V' W' : GField G m') (d : ℝ) : Prop :=
  ∀ b ∈ B, ∃ b' ∈ B', linkDist V V' b b' + linkDist W W' b b' ≤ d

namespace FieldsWithin

/-- A pair of fields is within `d ≥ 0` of itself. -/
theorem refl (hd : 0 ≤ d) : FieldsWithin B V W B V W d :=
  fun b hb ↦ ⟨b, hb, by simpa using hd⟩

theorem mono {d' : ℝ} (h : FieldsWithin B V W B' V' W' d) (hd : d ≤ d') :
    FieldsWithin B V W B' V' W' d' :=
  fun b hb ↦ (h b hb).imp fun _ hb' ↦ ⟨hb'.1, hb'.2.trans hd⟩

/-- **The displacement of the largest logarithm** (Supplement, the proof of `eq:excess-tests`:
"puts the maximum within `η` of its threshold by the displacement estimate"). -/
theorem bondsLogNorm_le_add (h : FieldsWithin B V W B' V' W' d) (hd : 0 ≤ d)
    (hB : ∀ b ∈ B, bondDeviation V W b ≤ ENNReal.ofReal (1 / 2))
    (hB' : ∀ b' ∈ B', bondDeviation V' W' b' ≤ ENNReal.ofReal (1 / 2)) :
    (bondsLogNorm B V W : ℝ) ≤ bondsLogNorm B' V' W' + 12 * d := by
  rcases B.eq_empty_or_nonempty with rfl | hne
  · simp only [bondsLogNorm_empty, NNReal.coe_zero]
    positivity
  obtain ⟨b, hb, hmax⟩ := exists_mem_norm_bondLog_eq_bondsLogNorm (V := V) (W := W) hne
  obtain ⟨b', hb', hbd⟩ := h b hb
  have hlog := norm_bondLog_sub_bondLog_le (hB b hb) (hB' b' hb')
  rw [← hmax]
  linarith [norm_sub_norm_le (bondLog V W b) (bondLog V' W' b'),
    norm_bondLog_le_bondsLogNorm (V := V') (W := W') hb']

/-- **The displacement of the largest deviation** `f'_j` (Core, `def:preparatory-tests`(iii)). -/
theorem bondsDeviation_le_add (h : FieldsWithin B V W B' V' W' d) :
    bondsDeviation B V W ≤ bondsDeviation B' V' W' + ENNReal.ofReal d := by
  refine bondsDeviation_le_iff.2 fun b hb ↦ ?_
  obtain ⟨b', hb', hbd⟩ := h b hb
  exact bondDeviation_le_add_linkDist.trans
    (add_le_add (bondDeviation_le_bondsDeviation hb') (ENNReal.ofReal_le_ofReal hbd))

end FieldsWithin

end Fields

/-! ### The tests of a stage in two runs -/

namespace Label.IsSmallOld

variable [CompactSpace G.carrier]
  {CA : CubeSystem} {nA : ℕ} {ℓA : Label CA nA} {PA : ROperationParams}
  {XA : Finset (CA.pi nA ℓA.ord_le).Idx} {hXA : ℓA.IsSmallOld PA.toOperationParams XA}
  {hLA : 28 ≤ CA.L} {𝔫A : StageNumbers CA G} {mA : ℕ} {hmA : PA.oldOrder nA + mA < nA}
  {WA : Data G CA.toScales}
  {CB : CubeSystem} {nB : ℕ} {ℓB : Label CB nB} {PB : ROperationParams}
  {XB : Finset (CB.pi nB ℓB.ord_le).Idx} {hXB : ℓB.IsSmallOld PB.toOperationParams XB}
  {hLB : 28 ≤ CB.L} {𝔫B : StageNumbers CB G} {mB : ℕ} {hmB : PB.oldOrder nB + mB < nB}
  {WB : Data G CB.toScales} {d : ℝ}

variable (hXA hLA 𝔫A mA hmA WA hXB hLB 𝔫B mB hmB WB d) in
/-- **The fields of a stage of run A are within `d` of those of a stage of run B**: the field
`V^{(m)}_j` and the reference field `V^{(j)}_X`, on the bonds of `D*_j` (Supplement,
`sec:two-run-density-operation`: "the displacement of the reference on `D*_j`"). -/
def StageFieldsWithin : Prop :=
  FieldsWithin (ℓA.stageStarBonds PA.toOperationParams XA (PA.oldOrder nA + mA) hmA)
    (WA (PA.oldOrder nA + mA)) (hXA.stageReferenceField hLA 𝔫A mA hmA WA)
    (ℓB.stageStarBonds PB.toOperationParams XB (PB.oldOrder nB + mB) hmB)
    (WB (PB.oldOrder nB + mB)) (hXB.stageReferenceField hLB 𝔫B mB hmB WB) d

/-- Where `χ'_j ≠ 0`, the deviations on `D*_j` are at most `1/2`, for `δ'_j ≤ 1/5` and
`κ_s ≤ 1/4` (`norm_sub_one_le_of_stageDeviationTest_ne_zero`). -/
theorem bondDeviation_le_half_of_stageDeviationTest_ne_zero (hκ : 0 < 𝔫A.κs)
    (hκ' : 𝔫A.κs ≤ 1 / 4) (hδ : PA.δ' (PA.oldOrder nA + mA) ≤ 1 / 5)
    (h : hXA.stageDeviationTest hLA 𝔫A mA hmA WA ≠ 0)
    {b : Fin 4 × Site (CA.cellNum (PA.oldOrder nA + mA))}
    (hb : b ∈ ℓA.stageStarBonds PA.toOperationParams XA (PA.oldOrder nA + mA) hmA) :
    bondDeviation (WA (PA.oldOrder nA + mA)) (hXA.stageReferenceField hLA 𝔫A mA hmA WA) b ≤
      ENNReal.ofReal (1 / 2) := by
  rw [bondDeviation_le_ofReal_iff (by norm_num)]
  exact (norm_sub_one_le_of_stageDeviationTest_ne_zero hκ hκ' h hb).trans (by linarith)

/-- **The displacement estimate of the largest logarithm of a stage** (Supplement, the proof of
`eq:excess-tests`): where both soft tests `χ'_j` do not vanish and the fields of the stage of run A
are within `d` of those of run B, `‖P^A_j‖_∞ ≤ ‖P^B_j‖_∞ + 12 d`. -/
theorem stageLogPeak_le_add (h : StageFieldsWithin hXA hLA 𝔫A mA hmA WA hXB hLB 𝔫B mB hmB WB d)
    (hd : 0 ≤ d) (hκA : 0 < 𝔫A.κs) (hκA' : 𝔫A.κs ≤ 1 / 4) (hκB : 0 < 𝔫B.κs)
    (hκB' : 𝔫B.κs ≤ 1 / 4) (hδA : PA.δ' (PA.oldOrder nA + mA) ≤ 1 / 5)
    (hδB : PB.δ' (PB.oldOrder nB + mB) ≤ 1 / 5)
    (hA : hXA.stageDeviationTest hLA 𝔫A mA hmA WA ≠ 0)
    (hB : hXB.stageDeviationTest hLB 𝔫B mB hmB WB ≠ 0) :
    hXA.stageLogPeak hLA 𝔫A mA hmA WA ≤ hXB.stageLogPeak hLB 𝔫B mB hmB WB + 12 * d := by
  rw [stageLogPeak_of_ne_zero hA, stageLogPeak_of_ne_zero hB]
  exact h.bondsLogNorm_le_add hd
    (fun _ ↦ bondDeviation_le_half_of_stageDeviationTest_ne_zero hκA hκA' hδA hA)
    (fun _ ↦ bondDeviation_le_half_of_stageDeviationTest_ne_zero hκB hκB' hδB hB)

/-- **The two-sided displacement estimate** (Supplement, the proof of `eq:excess-tests`):
`|‖P^A_j‖_∞ - ‖P^B_j‖_∞| ≤ 12 d` where both soft tests do not vanish and the fields of each run are
within `d` of those of the other. -/
theorem abs_stageLogPeak_sub_le
    (h : StageFieldsWithin hXA hLA 𝔫A mA hmA WA hXB hLB 𝔫B mB hmB WB d)
    (h' : StageFieldsWithin hXB hLB 𝔫B mB hmB WB hXA hLA 𝔫A mA hmA WA d)
    (hd : 0 ≤ d) (hκA : 0 < 𝔫A.κs) (hκA' : 𝔫A.κs ≤ 1 / 4) (hκB : 0 < 𝔫B.κs)
    (hκB' : 𝔫B.κs ≤ 1 / 4) (hδA : PA.δ' (PA.oldOrder nA + mA) ≤ 1 / 5)
    (hδB : PB.δ' (PB.oldOrder nB + mB) ≤ 1 / 5)
    (hA : hXA.stageDeviationTest hLA 𝔫A mA hmA WA ≠ 0)
    (hB : hXB.stageDeviationTest hLB 𝔫B mB hmB WB ≠ 0) :
    |hXA.stageLogPeak hLA 𝔫A mA hmA WA - hXB.stageLogPeak hLB 𝔫B mB hmB WB| ≤ 12 * d :=
  abs_sub_le_iff.2
    ⟨sub_le_iff_le_add'.2 (stageLogPeak_le_add h hd hκA hκA' hκB hκB' hδA hδB hA hB),
      sub_le_iff_le_add'.2 (stageLogPeak_le_add h' hd hκB hκB' hκA hκA' hδB hδA hB hA)⟩

/-- **The displacement of the soft test `χ'_j`** (Core, `def:preparatory-tests`(iii); Supplement,
the proof of `eq:excess-tests`: the soft tests change by the geometric error times the inverse soft
width). At the same threshold `δ'_j` and the same softness `κ_s`, where the minimiser of run A is
defined if `χ'^B_j ≠ 0`, `χ'^B_j ≤ χ'^A_j + d/(2 δ'_j κ_s)`. -/
theorem stageDeviationTest_le_add
    (h : StageFieldsWithin hXA hLA 𝔫A mA hmA WA hXB hLB 𝔫B mB hmB WB d) (hd : 0 ≤ d)
    (hκ : 0 < 𝔫A.κs) (hκs : 𝔫B.κs = 𝔫A.κs)
    (hδ : PB.δ' (PB.oldOrder nB + mB) = PA.δ' (PA.oldOrder nA + mA))
    (hreg : hXB.stageDeviationTest hLB 𝔫B mB hmB WB ≠ 0 →
      hXA.IsStageRegular hLA 𝔫A (mA + 1) (ℓA.stageNext PA.toOperationParams XA 𝔫A.cubeTest.hr
        (PA.oldOrder nA + mA) hmA WA)) :
    hXB.stageDeviationTest hLB 𝔫B mB hmB WB ≤ hXA.stageDeviationTest hLA 𝔫A mA hmA WA +
      d / (2 * PA.δ' (PA.oldOrder nA + mA) * 𝔫A.κs) := by
  classical
  have hδ₀ := PA.δ'_pos (PA.oldOrder nA + mA)
  have ht : 0 < 2 * PA.δ' (PA.oldOrder nA + mA) := by positivity
  by_cases hB : hXB.stageDeviationTest hLB 𝔫B mB hmB WB = 0
  · rw [hB]
    exact add_nonneg (hXA.stageDeviationTest_mem_Icc hLA 𝔫A mA hmA WA).1 (by positivity)
  have hregB := not_not.1 (mt (hXB.stageDeviationTest_of_not_isStageRegular hLB 𝔫B) hB)
  rw [stageDeviationTest, stageDeviationTest, ite_eq_left hregB, ite_eq_left (hreg hB), hκs, hδ,
    ← sub_le_iff_le_add']
  -- the displacement `d` in units of the threshold `2 δ'_j`
  have hdt : ENNReal.ofReal d = (d / (2 * PA.δ' (PA.oldOrder nA + mA))).toNNReal *
      ENNReal.ofReal (2 * PA.δ' (PA.oldOrder nA + mA)) := by
    rw [ENNReal.ofNNReal_toNNReal, ← ENNReal.ofReal_mul (by positivity),
      div_mul_cancel₀ _ ht.ne']
  refine (le_posPart _).trans ((posPart_softChi_div_sub_le hκ (ENNReal.ofReal_pos.2 ht).ne'
    ENNReal.ofReal_ne_top fun _ ↦ hdt ▸ h.bondsDeviation_le_add).trans_eq ?_)
  rw [Real.coe_toNNReal _ (by positivity), div_div]

/-- `χ'_j χ^{(j)}_cpl ∈ [0, 1]` (Core, `eq:stage-factors`). -/
theorem stageSoftFactor_mem_Icc (hXA : ℓA.IsSmallOld PA.toOperationParams XA) (hLA : 28 ≤ CA.L)
    (𝔫A : StageNumbers CA G) (mA : ℕ) (hmA : PA.oldOrder nA + mA < nA) (WA : Data G CA.toScales)
    (AA : Form1 N (CA.cellNum (PA.oldOrder nA + mA))) :
    hXA.stageSoftFactor hLA 𝔫A mA hmA WA AA ∈ Set.Icc (0 : ℝ) 1 :=
  unitInterval.mul_mem (hXA.stageDeviationTest_mem_Icc hLA 𝔫A mA hmA WA)
    (stageOuterTest_mem_Icc _ hmA AA)

/-- **The displacement of the soft part `χ'_j χ^{(j)}_cpl` of the stage factor** (Core,
`eq:stage-factors`; Supplement, the proof of `eq:excess-tests`), where the test of the outer
variable of run B is at most that of run A; for matched terms the two are the same function of the
same physical variable (`lem:matched-terms`). -/
theorem stageSoftFactor_le_add {AA : Form1 N (CA.cellNum (PA.oldOrder nA + mA))}
    {AB : Form1 N (CB.cellNum (PB.oldOrder nB + mB))}
    (hout : ℓB.stageOuterTest XB 𝔫B (PB.oldOrder nB + mB) hmB AB ≤
      ℓA.stageOuterTest XA 𝔫A (PA.oldOrder nA + mA) hmA AA)
    (h : StageFieldsWithin hXA hLA 𝔫A mA hmA WA hXB hLB 𝔫B mB hmB WB d) (hd : 0 ≤ d)
    (hκ : 0 < 𝔫A.κs) (hκs : 𝔫B.κs = 𝔫A.κs)
    (hδ : PB.δ' (PB.oldOrder nB + mB) = PA.δ' (PA.oldOrder nA + mA))
    (hreg : hXB.stageDeviationTest hLB 𝔫B mB hmB WB ≠ 0 →
      hXA.IsStageRegular hLA 𝔫A (mA + 1) (ℓA.stageNext PA.toOperationParams XA 𝔫A.cubeTest.hr
        (PA.oldOrder nA + mA) hmA WA)) :
    hXB.stageSoftFactor hLB 𝔫B mB hmB WB AB ≤ hXA.stageSoftFactor hLA 𝔫A mA hmA WA AA +
      d / (2 * PA.δ' (PA.oldOrder nA + mA) * 𝔫A.κs) := by
  have hδ₀ := PA.δ'_pos (PA.oldOrder nA + mA)
  have hA := hXA.stageDeviationTest_mem_Icc hLA 𝔫A mA hmA WA
  have hO := ℓA.stageOuterTest_mem_Icc (X := XA) (𝔫 := 𝔫A) _ hmA AA
  have hOB := ℓB.stageOuterTest_mem_Icc (X := XB) (𝔫 := 𝔫B) _ hmB AB
  have he : 0 ≤ d / (2 * PA.δ' (PA.oldOrder nA + mA) * 𝔫A.κs) := by positivity
  calc hXB.stageSoftFactor hLB 𝔫B mB hmB WB AB
      ≤ (hXA.stageDeviationTest hLA 𝔫A mA hmA WA + d / (2 * PA.δ' (PA.oldOrder nA + mA) * 𝔫A.κs)) *
          ℓA.stageOuterTest XA 𝔫A (PA.oldOrder nA + mA) hmA AA :=
        mul_le_mul (stageDeviationTest_le_add h hd hκ hκs hδ hreg) hout hOB.1 (add_nonneg hA.1 he)
    _ ≤ _ := by
        rw [add_mul]
        exact add_le_add_right (mul_le_of_le_one_right he hO.2) _

end Label.IsSmallOld

end CoreLean.WilsonLoop
