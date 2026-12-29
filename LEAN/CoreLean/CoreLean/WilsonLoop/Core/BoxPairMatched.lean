module

public import CoreLean.WilsonLoop.Core.BoxPairLocality
public import CoreLean.WilsonLoop.Core.EntryLines
public import CoreLean.WilsonLoop.Lattice.ForestGaugeMatch

/-!
# The representative of the box at a pair which agrees with the averages on `𝗀_Λ`

At a pair the box `Λ_X` has the field `F = e^{iB(B')}V` of Core `def:box-pair`(i)
(`CubeTestParams.boxPairField`).  The first field of the chain (Core `def:chain-fields`) takes
another representative of the same orbit, which agrees on the entry bonds `𝗀_Λ` with the averages
`P = M^n(𝐔)` of the pair: `F^d`, for the gauge transformation `d` of the points of the box which
starts with `d = 1` outside the box and is `d(y) = P(x,y)⁻¹ d(x) F(x,y)` on the successive bonds of
the lines of `𝗀_Λ`.

## Main definitions

* `CubeTestParams.boxPairMatch`: the transformation `d`.
* `CubeTestParams.boxPairMatchedField`: the field `F^d`.

## Main statements

* `CubeTestParams.boxPairMatch_add_unit`, `CubeTestParams.eq_boxPairMatch`: the recursion of `d`,
  and its uniqueness.
* `CubeTestParams.boxPairMatchedField_apply_of_mem_entryLines`, `…_of_notMem_bondsMeeting`: `F^d` is
  `M^n(𝐔)` on `𝗀_Λ` and on the bonds with no end in the box.
* `CubeTestParams.forestGauge_boxPairMatchedField`: the transformation from `F^d` to the gauge of
  `G_r` is `h d⁻¹`, if that from `F` is `h`.
* `CubeTestParams.forestGauge_boxPairMatchedField_smul`: the representative of `F^d` in the gauge of
  `G_r` is `V^r_Λ[𝐔]`.
* `CubeTestParams.boxPairMatchedField_apply_congr`: `F^d` reads the averages on `𝗀_Λ` and on the
  bonds in `X` with no end in the box.
* `CubeTestParams.IsBoxPairCentre.boxPairMatch_eq_one`,
  `CubeTestParams.IsBoxPairCentre.exists_boxPairMatchedField_eq`: at the new background `d = 1`, and
  at a gauge field `F^d` is the critical field of the box which agrees with the averages on `𝗀_Λ`.

## Implementation notes

* **The coordinates.**  The Core forms `𝗀_Λ`, `F` and the recursion for `d` in the coordinates of a
  signed permutation `r` of the component, as the tree `G_r` (the paragraph before `eq:cascade`).
  Here `𝗀_Λ` is `entryLines h` for the symmetry `h` of `gaugeTree h`.  The field `boxPairField` is
  formed with the family of `prop:free-data`, whose lines have the direction `0` of the lattice for
  every `r`.  This is another representative of the orbit, and `F^d` does not see it: it is the
  element of the orbit which agrees with `P` on `𝗀_Λ` (`eq_boxPairMatch`).  Only the statement
  `d = 1` is on the coordinates of `prop:free-data`, and asks that the field `V` of the centre is
  chosen with the values of `P` on `𝗀_Λ`; in the others `F^d` is still the critical field which
  agrees with `P` on `𝗀_Λ`, which is what `prop:chain-real` needs.

## References

* Core `def:chain-fields`, `def:box-pair`(i), `prop:free-data`, `lem:box-gauges`(ii).
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

namespace CubeTestParams

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

section Defs

variable (P : CubeTestParams C G) (𝔱 : TransportRule G C.toScales) (n : ℕ) (hn : n ≤ C.k)
  (Z Λ : Finset (Site C.size)) (s : ℝ) (h : LatticeSymm (C.cellNum n))
  (z : BoxPairCentre C n G) (W : Config N (C.cellNum n))

/-- **The transformation `d`** (Core `def:chain-fields`): the gauge transformation of the points of
`T^{(n)}` in the box after which the field `F` of `def:box-pair`(i) agrees with the averages
`W = M^n(𝐔)` on `𝗀_Λ`.  It is `1` outside the box, and
`d(y) = W(x,y)⁻¹ d(x) F(x,y)` on the bonds of `𝗀_Λ` (`boxPairMatch_add_unit`). -/
def boxPairMatch : GaugeTransform GLN (C.cellNum n) :=
  forestMatch (n := C.cellNum n) (↑((C.cells n hn).pointsIn Λ) : Set (C.cells n hn).Idx)
    (entryLines h ((C.cells n hn).pointsIn Λ) : Set (Fin 4 × Site (C.cellNum n)))
    (P.boxPairField 𝔱 n hn Z Λ s z W) W

/-- **The field `F^d` of the box** (Core `def:chain-fields`): the representative of
`F = e^{iB(B')}V` with `F^d = M^n(𝐔)` on `𝗀_Λ`.  It is defined where `boxPairField` is. -/
def boxPairMatchedField : Config N (C.cellNum n) :=
  P.boxPairMatch 𝔱 n hn Z Λ s h z W • P.boxPairField 𝔱 n hn Z Λ s z W

end Defs

variable {P : CubeTestParams C G} {𝔱 : TransportRule G C.toScales} {n : ℕ} {hn : n ≤ C.k}
  {Z Λ : Finset (Site C.size)} {s : ℝ} {h : LatticeSymm (C.cellNum n)} {z : BoxPairCentre C n G}
  {W W' : Config N (C.cellNum n)} {b : Fin 4 × Site (C.cellNum n)}

/-- The transformation `d` is `1` outside the box. -/
theorem boxPairMatch_apply_of_notMem {x : Site (C.cellNum n)}
    (hx : x ∉ (C.cells n hn).pointsIn Λ) : P.boxPairMatch 𝔱 n hn Z Λ s h z W x = 1 :=
  GaugeTransform.mem_trivialOff.1 forestMatch_mem_trivialOff x (mt mem_coe.1 hx)

/-- **The recursion of `d`** (Core `def:chain-fields`): `d(y) = P(x,y)⁻¹ d(x) F(x,y)` on the bonds
`(x,y)` of `𝗀_Λ`, for `P = M^n(𝐔)`. -/
theorem boxPairMatch_add_unit (hR : C.IsFreeDataRegion n hn Z Λ)
    (hb : b ∈ entryLines h ((C.cells n hn).pointsIn Λ)) :
    P.boxPairMatch 𝔱 n hn Z Λ s h z W (b.2 + unit _ b.1) =
      (W b.1 b.2)⁻¹ * P.boxPairMatch 𝔱 n hn Z Λ s h z W b.2 *
        P.boxPairField 𝔱 n hn Z Λ s z W b.1 b.2 :=
  forestMatch_add_unit (hR.nonempty_entryLinesForest h).some (mem_coe.2 hb)

/-- **`F^d = M^n(𝐔)` on `𝗀_Λ`** (Core `def:chain-fields`). -/
theorem boxPairMatchedField_apply_of_mem_entryLines (hR : C.IsFreeDataRegion n hn Z Λ)
    (hb : b ∈ entryLines h ((C.cells n hn).pointsIn Λ)) :
    P.boxPairMatchedField 𝔱 n hn Z Λ s h z W b.1 b.2 = W b.1 b.2 :=
  forestMatch_smul_apply (hR.nonempty_entryLinesForest h).some (mem_coe.2 hb)

/-- **`F^d = M^n(𝐔)` on the bonds with no end in the box** (Core `def:chain-fields`: "the outer
averages […] are unchanged, since `d` is trivial outside the boxes"). -/
theorem boxPairMatchedField_apply_of_notMem_bondsMeeting (hb : b ∉ C.bondsMeeting n hn Λ) :
    P.boxPairMatchedField 𝔱 n hn Z Λ s h z W b.1 b.2 = W b.1 b.2 := by
  obtain ⟨h₁, h₂⟩ := Scales.notMem_pointsIn_of_notMem_bondsMeeting hb
  exact (GaugeTransform.smul_apply_of_mem_trivialOff forestMatch_mem_trivialOff _ h₁ h₂).trans
    (dite_eq_right hb)

/-- **The representative `F^d` is unique** (Core `def:chain-fields`): `d` is the only gauge
transformation of the points of the box after which `F` agrees with `M^n(𝐔)` on `𝗀_Λ`. -/
theorem eq_boxPairMatch (hR : C.IsFreeDataRegion n hn Z Λ) {d : GaugeTransform GLN (C.cellNum n)}
    (hd : ∀ x ∉ (C.cells n hn).pointsIn Λ, d x = 1)
    (hF : ∀ b ∈ entryLines h ((C.cells n hn).pointsIn Λ),
      (d • P.boxPairField 𝔱 n hn Z Λ s z W) b.1 b.2 = W b.1 b.2) :
    d = P.boxPairMatch 𝔱 n hn Z Λ s h z W :=
  eq_forestMatch (hR.nonempty_entryLinesForest h).some
    (GaugeTransform.mem_trivialOff.2 fun x hx ↦ hd x (mt mem_coe.2 hx))
    fun b hb ↦ hF b (mem_coe.1 hb)

/-- **The transformation from `F^d` to `V^r_Λ` is `h d⁻¹`, if that from `F` is `h`** (Core
`def:chain-fields`). -/
theorem forestGauge_boxPairMatchedField (hR : C.IsFreeDataRegion n hn Z Λ) :
    forestGauge (n := C.cellNum n) (↑((C.cells n hn).pointsIn Λ) : Set (C.cells n hn).Idx)
        (gaugeTree h ((C.cells n hn).pointsIn Λ) : Set (Fin 4 × Site (C.cellNum n)))
        (P.boxPairMatchedField 𝔱 n hn Z Λ s h z W) =
      forestGauge (n := C.cellNum n) (↑((C.cells n hn).pointsIn Λ) : Set (C.cells n hn).Idx)
        (gaugeTree h ((C.cells n hn).pointsIn Λ) : Set (Fin 4 × Site (C.cellNum n)))
        (P.boxPairField 𝔱 n hn Z Λ s z W) * (P.boxPairMatch 𝔱 n hn Z Λ s h z W)⁻¹ :=
  forestGauge_forestMatch_smul (hR.nonempty_gaugeTreeForest h).some

/-- **`F^d` has the same representative `V^r_Λ[𝐔]` in the gauge of `G_r` as `F`** (Core
`def:chain-fields`). -/
theorem forestGauge_boxPairMatchedField_smul (hR : C.IsFreeDataRegion n hn Z Λ) :
    forestGauge (n := C.cellNum n) (↑((C.cells n hn).pointsIn Λ) : Set (C.cells n hn).Idx)
        (gaugeTree h ((C.cells n hn).pointsIn Λ) : Set (Fin 4 × Site (C.cellNum n)))
        (P.boxPairMatchedField 𝔱 n hn Z Λ s h z W) • P.boxPairMatchedField 𝔱 n hn Z Λ s h z W =
      P.boxPairBackground 𝔱 n hn Z Λ s h z W := by
  rw [forestGauge_boxPairMatchedField hR, boxPairMatchedField, mul_smul, inv_smul_smul]
  rfl

/-! ### What the field reads -/

/-- **The field `F^d` reads the averages on `𝗀_Λ` and on the bonds in `X` with no end in the box**
(Core `def:chain-fields`), at the bonds in `X`. -/
theorem boxPairMatchedField_apply_congr (hR : C.IsFreeDataRegion n hn Z Λ)
    (hW : ∀ b ∈ C.outerBonds n hn Z Λ, W b.1 b.2 = W' b.1 b.2)
    (he : ∀ b ∈ entryLines h ((C.cells n hn).pointsIn Λ), W b.1 b.2 = W' b.1 b.2)
    (hb : b ∈ C.bondsWithin n hn Z) :
    P.boxPairMatchedField 𝔱 n hn Z Λ s h z W b.1 b.2 =
      P.boxPairMatchedField 𝔱 n hn Z Λ s h z W' b.1 b.2 := by
  have hd : P.boxPairMatch 𝔱 n hn Z Λ s h z W = P.boxPairMatch 𝔱 n hn Z Λ s h z W' :=
    forestMatch_congr (hR.nonempty_entryLinesForest h).some (fun c hc ↦ boxPairField_apply_congr hW
      fun h ↦ (h (Scales.entryLines_pointsIn_subset_bondsMeeting _ _ (mem_coe.1 hc))).elim)
      fun c hc ↦ he c (mem_coe.1 hc)
  rw [boxPairMatchedField, boxPairMatchedField, hd, GaugeTransform.smul_apply,
    GaugeTransform.smul_apply, boxPairField_apply_congr hW fun _ ↦ hb]

/-! ### The new background -/

variable [NeZero N] {B₃ : ℝ}

/-- **`d = 1` at the new background** (Core `def:chain-fields`): where the averages of the pair are
the field `V` of the centre on the bonds in `X` with no end in the box and on `𝗀_Λ`, and `𝗀_Λ` is
formed in the coordinates of `prop:free-data`.  There `B(B')` vanishes on `𝗀_Λ`, and so `F = V`.
The condition `hT` on `𝗀_Λ` holds for the `V` of `def:box-pair`, which is `M^n(U)` on all bonds of
`T^{(n)}` in `X`; the centres which the library constructs fix `outer` only on the bonds with no end
in the box, and so it is a hypothesis. -/
theorem IsBoxPairCentre.boxPairMatch_eq_one (H : P.IsBoxPairCentre 𝔱 n hn Z Λ s 1 z B₃)
    (hW : ∀ b ∈ C.outerBonds n hn Z Λ, W b.1 b.2 = z.outer b.1 b.2)
    (hT : ∀ b ∈ C.entryBonds n hn Λ, W b.1 b.2 = z.outer b.1 b.2) :
    P.boxPairMatch 𝔱 n hn Z Λ s 1 z W = 1 := by
  have hrows : P.boxPairRows n hn Z Λ z W = 0 := boxPairRows_of_eq_expU (B' := 0)
    (fun _ ↦ by simpa using Real.log_pos one_lt_two) fun c ↦ (hW c.1 c.2).trans
      (Units.ext (by simp))
  refine forestMatch_eq_one (H.isFreeDataRegion.nonempty_entryLinesForest 1).some fun b hb ↦ ?_
  have hb₁ : b ∈ C.entryBonds n hn Λ := by rwa [← Scales.entryLines_one, ← mem_coe]
  have hb₂ := Scales.entryBonds_subset_bondsMeeting _ hb₁
  rw [hT b hb₁, boxPairField, dite_eq_left hb₂, hrows,
    (isFreeDataFamily_freeDataFamily H.exists_isFreeDataFamily).eq_zero_of_mem_entryBonds 0
      (by simpa using H.outerRadius_nonneg) ⟨b, hb₂⟩ hb₁]
  refine Units.ext ?_
  simp

/-- **At a gauge field `F^d` is the critical field of the box which agrees with the averages on
`𝗀_Λ`** (Core `def:chain-fields`: "`d = 1` at the new background.  Thus `prop:chain-real` applies to
this representative"; `prop:free-data`(ii)), in the coordinates of every symmetry `h`: the averages
of the pair are a gauge field `W`, equal to the field `V` of the centre on the bonds in `X` with no
end in the box.  On `𝗀_Λ` nothing is asked of `V`: the critical small extensions of `V` do not
depend on its values in the box. -/
theorem IsBoxPairCentre.exists_boxPairMatchedField_eq (H : P.IsBoxPairCentre 𝔱 n hn Z Λ s h z B₃)
    {W : GField G (C.cellNum n)} (hW : ∀ b ∈ C.outerBonds n hn Z Λ, W b.1 b.2 = z.outer b.1 b.2) :
    ∃ Y ∈ P.freeCriticalSet 𝔱 n hn Z Λ s z.outer,
      (∀ b ∈ entryLines h ((C.cells n hn).pointsIn Λ), Y b.1 b.2 = W b.1 b.2) ∧
      ∀ b ∈ C.bondsWithin n hn Z,
        P.boxPairMatchedField 𝔱 n hn Z Λ s h z W.toConfig b.1 b.2 = Y b.1 b.2 := by
  obtain ⟨B, -, hmem, hF⟩ := exists_boxPairField_eq (B' := fun _ ↦ ⟨0, G.zero_mem_lie⟩)
    H.exists_isFreeDataFamily (fun _ ↦ by simpa using H.outerRadius_nonneg)
    (boxPairRows_vary fun _ ↦ by simpa using Real.log_pos one_lt_two)
  rw [vary_const_zero] at hmem hF
  set Y := GField.vary _ B 1 z.outer
  let T := (H.isFreeDataRegion.nonempty_entryLinesForest h).some
  set d := forestMatch (n := C.cellNum n) (↑((C.cells n hn).pointsIn Λ) : Set (C.cells n hn).Idx)
    (entryLines h ((C.cells n hn).pointsIn Λ) : Set (Fin 4 × Site (C.cellNum n))) Y W
  refine ⟨d • Y, ?_, fun b hb ↦ forestMatch_smul_apply T (mem_coe.2 hb), fun b hb ↦ ?_⟩
  · obtain ⟨Y', hY'⟩ := H.hasFreeCriticalOrbit
    rw [hY'] at hmem ⊢
    obtain ⟨u, hu, hu'⟩ := Scales.mem_boxOrbit_iff.1 hmem
    exact Scales.mem_boxOrbit_iff.2 ⟨d * u, mul_mem forestMatch_mem_trivialOff hu,
      by rw [mul_smul, hu']⟩
  · have hF' : ∀ c ∈ C.bondsWithin n hn Z,
        P.boxPairField 𝔱 n hn Z Λ s z W.toConfig c.1 c.2 = Y.toConfig c.1 c.2 := fun c hc ↦
      (boxPairField_apply_congr (W' := z.outer.toConfig)
        (fun e he ↦ congrArg ((↑) : G.carrier → GLN) (hW e he)) fun _ ↦ hc).trans
          (congrFun₂ hF _ _)
    have hd : P.boxPairMatch 𝔱 n hn Z Λ s h z W.toConfig = fun x ↦ (d x : GLN) :=
      (forestMatch_congr T (fun c hc ↦ hF' c (H.isFreeDataRegion.bondsMeeting_subset_bondsWithin
        (Scales.entryLines_pointsIn_subset_bondsMeeting _ _ (mem_coe.1 hc)))) fun _ _ ↦ rfl).trans
          (forestMatch_map T G.carrier.subtype)
    rw [boxPairMatchedField, GaugeTransform.smul_apply, hd, hF' b hb]
    rfl

end CubeTestParams

end CoreLean.WilsonLoop
