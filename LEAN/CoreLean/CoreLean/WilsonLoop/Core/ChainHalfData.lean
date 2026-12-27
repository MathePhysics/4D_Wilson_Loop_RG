module

public import CoreLean.WilsonLoop.Core.BoxBackground
public import CoreLean.WilsonLoop.Core.BoxTreeGauge
public import CoreLean.WilsonLoop.Core.ChainCutRegularData
public import CoreLean.WilsonLoop.Core.SmallerSupport
public import CoreLean.WilsonLoop.Core.ThirdConfigDomains

/-!
# The hypotheses on the box for the data of the chain

The four sets of data of the chain of the 𝐑-operation (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:chain-members`) are regular, by the step "The four
sets of data" of the proof of `prop:chain-regular`.  `Core/ChainBoxRegularData.lean` and
`Core/ChainCutRegularData.lean` prove this under two hypotheses on each component `X` of the
operation, which this file derives from the function under the operation and from
`prop:box-background`:

* the data `D_h` of `def:box-fluctuation`(v), formed with the data `V` in the gauge of the boxes,
  are regular on `W_h^{∼3}`;
* the field equal to `V^r_Λ` on the bonds of `T^{(n)}` with an end in a box and to `V''` on the
  others has small plaquettes in `X`.

**The data `D_h`.**  The test `f_{h,1/2}` is finite only if the data `D_h` are regular with `a_⋆`,
and the Core reads the hypothesis off this condition.  In the library the test is formed with the
reference data `W₀ = M(U^r_0)` without the gauge transformation `u₀` of `prop:box-pair`(i), while in
the chain the data `V` are equal to `W₀^{u₀}` on the tree `T^r_0`.  So `V` is the transform of the
data in the test by `u₀` at the points of the layers of the box, and by `1` elsewhere
(`IsSmallOld.boxGaugedData_gauge_boxVerticesGauge`).  The points of the layers do not lie in
`W_h^{∼1}`; hence the two sets of data `D_h` differ only on the bonds of `T^{(h)}` with one end in
`W_h^{∼1}` and the other in `W_h^{∼2} \ W_h^{∼1}`, by at most `ϑ` if `u₀` is within `ϑ` of `1` at
these points, and the data of the chain are regular with `a_⋆ + 4 ϑ`.

## Main statements

* `CoreLean.WilsonLoop.IsRegularData.add_four_mul_of_bondDeviation_le`: regular data, moved by at
  most `t` on the bonds of the last layer, are regular with `a + 4 t`.
* `CoreLean.WilsonLoop.Label.IsSmallOld.isRegularData_boxHalfData_of_boxHalfFactor_ne_zero`: the
  data `D_h` of the data in the gauge of the boxes are regular where the test does not vanish.
* `CoreLean.WilsonLoop.Label.AreSmallOld.plaqSmallOn_chainBoxData`: the plaquettes of `𝖵^Λ` in a
  component.
* `CoreLean.WilsonLoop.Label.AreSmallOld.isRegularData_chainBoxData_of_boxBackgroundProperty`: the
  regularity of `𝖵^Λ` with this bound inserted.

## References

* Core, `prop:chain-regular` and its proof ("The four sets of data"), `def:chain-members`,
  `def:box-fluctuation`(iv), (v), `prop:box-background`(i), `prop:box-pair`(i),
  `def:regular-data`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

-- TODO(move): next to `exists_isRegularData_of_deviationOnLayersLe`, in
-- `RegularDataPerturbation.lean`.
/-- **Regular data moved on the last layer** (Core, `def:regular-data`): let `V` be regular on `W`
with the constant `a`, and let `V'` agree with `V` on the bonds of the layers below `m` with both
ends in `W` and deviate from it by at most `t` on those of the layer `m`, the last one.  Then `V'`
is regular on `W` with `a + 4 t`.

A plaquette of a layer reads the data at its four bonds, and the averages of the data of the scale
below, which is not `m`.  For data which deviate on all layers the averages contribute as well, and
the constant is not explicit (`exists_isRegularData_of_deviationOnLayersLe`). -/
theorem IsRegularData.add_four_mul_of_bondDeviation_le {S : Scales} {r : ℝ}
    {hr : G.IsLogRadius r} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R}
    {W : Finset (Site S.size)} {V V' : Data G S} {a t : ℝ} (h : IsRegularData hr D W V a)
    (hRM : 2 * S.L ≤ R * S.L ^ e) (hW : D.ContainsPlaquetteBlocks W) {m : ℕ}
    (hm : D.Ω (m + 1) = ∅) (ht : 0 ≤ t)
    (hlt : ∀ i (hi : i ≤ S.k), i < m → ∀ b ∈ D.layerBonds i hi, (S.cells i hi).centre b.2 ∈ W →
      (S.cells i hi).centre (b.2 + unit _ b.1) ∈ W → V' i b.1 b.2 = V i b.1 b.2)
    (hself : ∀ hi : m ≤ S.k, ∀ b ∈ D.layerBonds m hi, (S.cells m hi).centre b.2 ∈ W →
      (S.cells m hi).centre (b.2 + unit _ b.1) ∈ W →
        bondDeviation (V' m) (V m) b ≤ ENNReal.ofReal t) :
    IsRegularData hr D W V' (a + 4 * t) := by
  classical
  -- the data `V'` with the layer `m` replaced by that of `V`
  set V₁ : Data G S := Function.update V' m (V m) with hV₁
  have hne {i : ℕ} (hi : i ≠ m) : V₁ i = V' i := Function.update_of_ne hi _ _
  have hV₁m : V₁ m = V m := Function.update_self _ _ _
  have h₁ : IsRegularData hr D W V₁ a := by
    refine (Data.EqOnLayers.isRegularData_iff_of_containsPlaquetteBlocks
      ⟨fun i hi b hb hb₁ hb₂ ↦ ?_⟩ hRM hW).1 h
    rcases (D.le_of_mem_layerBonds hm hb).lt_or_eq with him | rfl
    · rw [hne him.ne, hlt i hi him b hb hb₁ hb₂]
    · rw [hV₁m]
  intro j hj p hp hpW
  obtain ⟨-, ⟨x, -, hxΩ⟩, hno⟩ := D.mem_layerPlaquettes.1 hp
  have hjm : j ≤ m := D.le_of_mem_Ω hm hxΩ
  refine (GField.plaqDev_le_add_of_bondDeviation_le ht fun b hb ↦ ?_).trans
    (add_le_add_left (h₁ j hj p hp hpW) _)
  obtain ⟨hb₁, hb₂⟩ := mem_bondsIn.1 hb
  have hc₁ := DomainSeq.centre_mem_plaqCornerSites_of_mem hj hb₁
  have hc₂ := DomainSeq.centre_mem_plaqCornerSites_of_mem hj hb₂
  by_cases hbΩ : (S.cells j hj).centre b.2 ∈ D.Ω j ∨
      (S.cells j hj).centre (b.2 + unit _ b.1) ∈ D.Ω j
  · rw [bondDeviation_congr (dataPlaqField_apply_of_mem hr D V' hj hbΩ)
      (dataPlaqField_apply_of_mem hr D V₁ hj hbΩ)]
    rcases hjm.lt_or_eq with hjm | rfl
    · rw [hne hjm.ne, bondDeviation_self]
      exact zero_le
    · rw [hV₁m]
      exact hself hj b (D.mem_layerBonds.2 ⟨hbΩ, hno _ hc₁, hno _ hc₂⟩) (hpW hc₁) (hpW hc₂)
  · rw [bondDeviation_congr (dataPlaqField_apply_congr_of_eqOn_bondCells
      (fun h ↦ absurd h hbΩ)
      fun i _ hij c _ ↦ (congrFun₂ (hne (hij.trans_le hjm).ne) _ _).symm) rfl, bondDeviation_self]
    exact zero_le

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n}

namespace IsSmallOld

variable {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} {𝔫 : StageNumbers C G}
  (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L)
include hX hL

/-- **The data `D_h` under a gauge transformation equal to `1` on `W_h^{∼1}`** (Core,
`def:box-fluctuation`(v)): if `t` is within `ϑ` of `1` at the points of `T^{(h)}` in
`W_h^{∼2} \ W_h^{∼1}`, and the data `D_h` of `W` are regular on `W_h^{∼3}` with the constant `a`,
then those of `W^t` are regular with `a + 4 ϑ`.  A bond of the layers which leaves `W_h^{∼1}` is a
bond of `T^{(h)}` (`eq_oldOrder_of_mem_layerBonds_boxHalfSeq`), the last scale of the sequence. -/
theorem isRegularData_boxHalfData_gauge {W : Data G C.toScales} {t : Site C.size → G.carrier}
    {a ϑ : ℝ} (hϑ : 0 ≤ ϑ) (ht : ∀ x ∈ ℓ.oldNbhd X (P.oldOrder n) 1, t x = 1)
    (htϑ : ∀ (hh : P.oldOrder n ≤ C.k) (y : Site (C.cellNum (P.oldOrder n))),
      (C.cells _ hh).centre y ∈ ℓ.oldNbhd X (P.oldOrder n) 2 \ ℓ.oldNbhd X (P.oldOrder n) 1 →
        ‖(((t ((C.cells _ hh).centre y) : G.carrier) : GLN) : Mat) - 1‖ ≤ ϑ)
    (h : IsRegularData 𝔫.cubeTest.hr (ℓ.boxHalfSeq P X 𝔫) (ℓ.oldNbhd X (P.oldOrder n) 3)
      (ℓ.boxHalfData P X W) a) :
    IsRegularData 𝔫.cubeTest.hr (ℓ.boxHalfSeq P X 𝔫) (ℓ.oldNbhd X (P.oldOrder n) 3)
      (ℓ.boxHalfData P X (W.gauge t)) (a + 4 * ϑ) := by
  have hΩ : (ℓ.boxHalfSeq P X 𝔫).Ω (P.oldOrder n + 1) = ∅ :=
    DomainSeq.localisedSeq_Ω_of_lt (Nat.lt_succ_self _)
  refine h.add_four_mul_of_bondDeviation_le 𝔫.two_mul_L_le_mul_pow_eMc
    (DomainSeq.containsPlaquetteBlocks_of_isUnion _
      (isUnion_cells_oldNbhd_oldOrder P.toOperationParams 3) hΩ) hΩ hϑ
    (fun i hi hih b hb _ _ ↦ ?_) fun hi b _ _ _ ↦ ?_
  · by_cases hm : b ∈ C.bondsMeeting i hi (ℓ.oldNbhd X (P.oldOrder n) 1)
    · have key (z) (hz : z ∈ bondEnds b) : t ((C.cells i hi).centre z) = 1 :=
        ht _ (not_not.1 fun hzW ↦
          hih.ne (hX.eq_oldOrder_of_mem_layerBonds_boxHalfSeq hL hi hb hm hz hzW).1)
      rw [boxHalfData_of_mem hi hm, boxHalfData_of_mem hi hm, Data.gauge_apply_of_le _ _ hi]
      simp only [GField.gauge, key _ (Sym2.mem_mk_left _ _), key _ (Sym2.mem_mk_right _ _),
        one_mul, inv_one, mul_one]
    · rw [boxHalfData_of_notMem hi hm, boxHalfData_of_notMem hi hm]
  · by_cases hm : b ∈ C.bondsMeeting _ hi (ℓ.oldNbhd X (P.oldOrder n) 1)
    swap
    · rw [bondDeviation_congr (V' := 1) (W' := 1) (boxHalfData_of_notMem hi hm)
        (boxHalfData_of_notMem hi hm), bondDeviation_self]
      exact zero_le
    obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1
      (bondsMeeting_oldNbhd_subset_bondsWithin hi (Nat.le_succ _) 1 hm)
    have h1 (x) (hx : x ∈ ℓ.oldNbhd X (P.oldOrder n) 1) :
        ‖(((t x : G.carrier) : GLN) : Mat) - 1‖ = 0 := by simp [ht x hx]
    have key (z : Site (C.cellNum (P.oldOrder n)))
        (hz : (C.cells _ hi).centre z ∈ ℓ.oldNbhd X (P.oldOrder n) 2) :
        ‖(((t ((C.cells _ hi).centre z) : G.carrier) : GLN) : Mat) - 1‖ ≤ ϑ := by
      by_cases hz₁ : (C.cells _ hi).centre z ∈ ℓ.oldNbhd X (P.oldOrder n) 1
      · exact (h1 _ hz₁).trans_le hϑ
      · exact htϑ hi z (mem_sdiff.2 ⟨hz, hz₁⟩)
    rw [bondDeviation_congr ((boxHalfData_of_mem hi hm).trans
      (congrFun₂ (Data.gauge_apply_of_le W t hi) _ _)) (boxHalfData_of_mem hi hm)]
    refine (bondDeviation_gauge_self_le _ _ b).trans (ENNReal.ofReal_le_ofReal ?_)
    rcases Scales.mem_bondsMeeting.1 hm with h' | h'
    · exact (add_le_add (h1 _ h').le (key _ h₂)).trans_eq (zero_add _)
    · exact (add_le_add (key _ h₁) (h1 _ h').le).trans_eq (add_zero _)

/-- **The data `D_h` of the data in the gauge of the boxes are regular where the test `χ_{h,1/2}`
does not vanish** (Core, the proof of `prop:chain-regular`, "The four sets of data", with
`def:box-fluctuation`(iv), (v)).  Let `W₀` be the reference data of the box, `u` a gauge
transformation equal to `1` off `Λ_X`, and `W` data equal to `W₀^u` on `T^r_0`; let `u` be within
`ϑ` of `1` at the points of `T^{(h)}` in `W_h^{∼2} \ W_h^{∼1}`.  Then the data `D_h` of `W` are
regular on `W_h^{∼3}` with the constant `a_⋆ + 4 ϑ`: the hypothesis `hh` of
`AreSmallOld.isRegularData_chainCutData`.

In the Core the test is formed with `W` itself and the constant is `a_⋆`.  In the library it is
formed with the data in the gauge of (iv) for `W₀`, which are `W` transformed by `u⁻¹` at the points
of the layers of the box. -/
theorem isRegularData_boxHalfData_of_boxHalfFactor_ne_zero (hε : 𝔫.ε (P.oldOrder n) ≠ ⊤)
    {R : SignedPerm (Fin 4)} {W₀ W : Data G C.toScales} {u : Site C.size → G.carrier} {ϑ : ℝ}
    (hϑ : 0 ≤ ϑ) (hu : ∀ x ∉ ℓ.treatedBox P.toOperationParams X, u x = 1)
    (hW : ∀ i (hi : i ≤ C.k), ∀ b ∈ ℓ.boxTree P.toOperationParams X R i hi,
      W i b.1 b.2 = W₀.gauge u i b.1 b.2)
    (huϑ : ∀ (hh : P.oldOrder n ≤ C.k) (y : Site (C.cellNum (P.oldOrder n))),
      (C.cells _ hh).centre y ∈ ℓ.oldNbhd X (P.oldOrder n) 2 \ ℓ.oldNbhd X (P.oldOrder n) 1 →
        ‖(((u ((C.cells _ hh).centre y) : G.carrier) : GLN) : Mat) - 1‖ ≤ ϑ)
    (h : ℓ.boxHalfFactor P X 𝔫 R W₀ W ≠ 0) :
    IsRegularData 𝔫.cubeTest.hr (ℓ.boxHalfSeq P X 𝔫) (ℓ.oldNbhd X (P.oldOrder n) 3)
      (ℓ.boxHalfData P X W) (P.aStar + 4 * ϑ) := by
  have hreg : ℓ.IsBoxHalfRegular P X 𝔫 (ℓ.boxGaugedData P.toOperationParams X R W₀ W) :=
    not_not.1 fun h' ↦ h (boxHalfFactor_of_not_isBoxHalfRegular hε h')
  rw [← hX.boxGaugedData_gauge_boxVerticesGauge hL hu hW]
  refine hX.isRegularData_boxHalfData_gauge hL hϑ
    (fun x hx ↦ boxVerticesGauge_of_notMem fun hx' ↦
      (mem_sdiff.1 (hX.boxVertices_subset hx')).2 hx) (fun hh y hy ↦ ?_) hreg.1
  by_cases hyV : (C.cells _ hh).centre y ∈ ℓ.boxVertices P.toOperationParams X
  · rw [boxVerticesGauge_of_mem hyV]
    exact huϑ hh y hy
  · simpa [boxVerticesGauge_of_notMem hyV] using hϑ

end IsSmallOld

namespace AreSmallOld

variable {P : OperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
  {X : Finset (C.pi n ℓ.ord_le).Idx} {𝔠 : CubeTestParams C G} {𝔱 : TransportRule G C.toScales}
  {R : SignedPerm (Fin 4)} {s : ℝ}

omit [NeZero N] in
/-- **The plaquettes of `𝖵^Λ` in a component** (Core, the proof of `prop:chain-regular`, "The four
sets of data", with `prop:box-background`(i)): in a component `X` of the operation, `𝖵^Λ` on the
bonds of `T^{(n)}` is the box background `V^r_Λ` of an outer field `Vo` equal to `V''` on the outer
bonds of `X`, so its plaquettes are at most `ε_p`.  This is the hypothesis `hΛ` of
`isRegularData_chainBoxData` and `isRegularData_chainCutData`. -/
theorem plaqSmallOn_chainBoxData (h𝒳 : ℓ.AreSmallOld P 𝒳) (hX : X ∈ 𝒳) {V : Data G C.toScales}
    {VΛ Vo : GField G (C.cellNum n)} {εp εb α : ℝ}
    (H : 𝔠.BoxBackgroundProperty 𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) (ℓ.treatedBox P X) s
      Vo εp εb α)
    (hVo : ∀ b ∈ C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) (ℓ.treatedBox P X),
      Vo b.1 b.2 = V n b.1 b.2)
    (hVΛ : ∀ b ∈ C.bondsMeeting n ℓ.ord_le (ℓ.treatedBox P X),
      VΛ b.1 b.2 = 𝔠.boxBackground 𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
        (ℓ.treatedBox P X) s (LatticeSymm.ofSignedPerm R) Vo b.1 b.2) :
    C.PlaqSmallOn n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) εp (ℓ.chainBoxData P 𝒳 V VΛ n) := by
  refine (Scales.plaqSmallOn_congr fun b hb ↦ ?_).2
    (H.plaqSmallOn R.perm fun μ ↦ decide (R.sign μ = 1))
  have hbX := Scales.mem_bondsWithin_iff_mem_bondsIn.2 hb
  by_cases hbΛ : b ∈ C.bondsMeeting n ℓ.ord_le (ℓ.treatedBox P X)
  · rw [chainBoxData_self_of_mem (Scales.bondsMeeting_mono
      (fun x hx ↦ mem_treatedBoxRegion.2 ⟨X, hX, hx⟩) hbΛ)]
    exact hVΛ b hbΛ
  · have hb𝒳 := h𝒳.notMem_bondsMeeting_treatedBoxRegion hX (Scales.mem_outerBonds.2 ⟨hbX, hbΛ⟩)
    rw [chainBoxData_of_notMem ℓ.ord_le hb𝒳, ← hVo b (Scales.mem_outerBonds.2 ⟨hbX, hbΛ⟩)]
    exact (CubeTestParams.boxBackground_mem_extensions b hbΛ).symm

omit [NeZero N] in
/-- **The data `𝖵^Λ` are regular, with the box backgrounds** (Core, the proof of
`prop:chain-regular`, "The four sets of data", with `prop:box-background`(i)): let the data
`V = V''` of the term be regular on `W⁺` for the old sequence with `a`, and let `V^r_Λ` be, on the
bonds with an end in the box of a component `X`, the box background of an outer field `Vo X` equal
to `V''` on the outer bonds of `X`, for the isometry `R X`, with plaquettes at most `ε_p`.  Then
`𝖵^Λ` is regular on `W⁺ ∪ 𝒵` for the new sequence with `max a ε_p`. -/
theorem isRegularData_chainBoxData_of_boxBackgroundProperty (h𝒳 : ℓ.AreSmallOld P 𝒳)
    (hL : 28 ≤ C.L) {r : ℝ} {hr : G.IsLogRadius r} {V : Data G C.toScales}
    {VΛ : GField G (C.cellNum n)} {Vo : Finset (C.pi n ℓ.ord_le).Idx → GField G (C.cellNum n)}
    {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)}
    {a εp εb α : ℝ} (hV : IsRegularData hr (h𝒳.chainOldSeq hL) ℓ.supportPlus V a)
    (H : ∀ X ∈ 𝒳, 𝔠.BoxBackgroundProperty 𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
      (ℓ.treatedBox P X) s (Vo X) εp εb α)
    (hVo : ∀ X ∈ 𝒳, ∀ b ∈ C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
      (ℓ.treatedBox P X), Vo X b.1 b.2 = V n b.1 b.2)
    (hVΛ : ∀ X ∈ 𝒳, ∀ b ∈ C.bondsMeeting n ℓ.ord_le (ℓ.treatedBox P X),
      VΛ b.1 b.2 = 𝔠.boxBackground 𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
        (ℓ.treatedBox P X) s (LatticeSymm.ofSignedPerm (R X)) (Vo X) b.1 b.2) :
    IsRegularData hr (h𝒳.chainNewSeq hL) (ℓ.chainNewSupport 𝒳) (ℓ.chainBoxData P 𝒳 V VΛ)
      (max a εp) :=
  h𝒳.isRegularData_chainBoxData hL hV fun X hX ↦
    h𝒳.plaqSmallOn_chainBoxData hX (H X hX) (hVo X hX) (hVΛ X hX)

end AreSmallOld

end Label

end CoreLean.WilsonLoop
