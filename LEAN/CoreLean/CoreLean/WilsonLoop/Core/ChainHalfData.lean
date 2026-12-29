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
and the hypothesis is this condition: the test is formed with the reference data `V_0`, and in the
chain the data are equal to `V_0` on the tree `T^r_0`, so that they are in the gauge of
`def:box-fluctuation`(iv) already (`IsSmallOld.boxGaugedData_eq_self`).

## Main statements

* `CoreLean.WilsonLoop.Label.IsSmallOld.isRegularData_boxHalfData_of_boxHalfFactor_ne_zero`: the
  data `D_h` of the data in the gauge of the boxes are regular where the test does not vanish.
* `CoreLean.WilsonLoop.Label.AreSmallOld.plaqSmallOn_chainBoxData`: the plaquettes of `𝖵^Λ` in a
  component; `plaqSmallOn_chainBoxData_of_plaqSmallOn`: for a field of the box in any gauge.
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

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n}

namespace IsSmallOld

variable {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} {𝔫 : StageNumbers C G}
  (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L)
include hX hL

omit [NeZero N] in
/-- **The data `D_h` of data in the gauge of the boxes are regular where the test `χ_{h,1/2}` does
not vanish** (Core, the proof of `prop:chain-regular`, "The four sets of data", with
`def:box-fluctuation`(iv), (v)).  Let `W₀` be the reference data of the box, and `W` data equal to
`W₀` on `T^r_0`.  Then the test is formed with `W` itself, and the data `D_h` of `W` are regular on
`W_h^{∼3}` with the constant `a_⋆`: the hypothesis `hh` of `AreSmallOld.isRegularData_chainCutData`.
-/
theorem isRegularData_boxHalfData_of_boxHalfFactor_ne_zero (hε : 𝔫.ε (P.oldOrder n) ≠ ⊤)
    {R : SignedPerm (Fin 4)} {W₀ W : Data G C.toScales}
    (hW : ∀ i (hi : i ≤ C.k), ∀ b ∈ ℓ.boxTree P.toOperationParams X R i hi,
      W i b.1 b.2 = W₀ i b.1 b.2)
    (h : ℓ.boxHalfFactor P X 𝔫 R W₀ W ≠ 0) :
    IsRegularData 𝔫.cubeTest.hr (ℓ.boxHalfSeq P X 𝔫) (ℓ.oldNbhd X (P.oldOrder n) 3)
      (ℓ.boxHalfData P X W) P.aStar := by
  have hreg : ℓ.IsBoxHalfRegular P X 𝔫 (ℓ.boxGaugedData P.toOperationParams X R W₀ W) :=
    not_not.1 fun h' ↦ h (boxHalfFactor_of_not_isBoxHalfRegular hε h')
  rw [hX.boxGaugedData_eq_self hL hW] at hreg
  exact hreg.1

end IsSmallOld

namespace AreSmallOld

variable {P : OperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
  {X : Finset (C.pi n ℓ.ord_le).Idx} {𝔠 : CubeTestParams C G} {𝔱 : TransportRule G C.toScales}
  {R : SignedPerm (Fin 4)} {s : ℝ}

omit [CompactSpace G.carrier] [NeZero N] in
/-- **The plaquettes of `𝖵^Λ` in a component, for a field of the box in any gauge** (Core, the proof
of `prop:chain-regular`, "The four sets of data"): let `Vb` be a field with plaquettes at most `ε`
in the component `X`, equal to `V''` on the bonds in `X` with no end in the box.  If `𝖵^Λ` is `Vb`
on the bonds of the box, its plaquettes in `X` are at most `ε`. -/
theorem plaqSmallOn_chainBoxData_of_plaqSmallOn (h𝒳 : ℓ.AreSmallOld P 𝒳) (hX : X ∈ 𝒳)
    {V : Data G C.toScales} {VΛ Vb : GField G (C.cellNum n)} {ε : ℝ}
    (hp : C.PlaqSmallOn n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) ε Vb)
    (hVb : ∀ b ∈ C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) (ℓ.treatedBox P X),
      Vb b.1 b.2 = V n b.1 b.2)
    (hVΛ : ∀ b ∈ C.bondsMeeting n ℓ.ord_le (ℓ.treatedBox P X), VΛ b.1 b.2 = Vb b.1 b.2) :
    C.PlaqSmallOn n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) ε (ℓ.chainBoxData P 𝒳 V VΛ n) := by
  refine (Scales.plaqSmallOn_congr fun b hb ↦ ?_).2 hp
  have hbX := Scales.mem_bondsWithin_iff_mem_bondsIn.2 hb
  by_cases hbΛ : b ∈ C.bondsMeeting n ℓ.ord_le (ℓ.treatedBox P X)
  · rw [chainBoxData_self_of_mem (Scales.bondsMeeting_mono
      (fun x hx ↦ mem_treatedBoxRegion.2 ⟨X, hX, hx⟩) hbΛ)]
    exact hVΛ b hbΛ
  · have hb' := Scales.mem_outerBonds.2 ⟨hbX, hbΛ⟩
    rw [chainBoxData_of_notMem ℓ.ord_le (h𝒳.notMem_bondsMeeting_treatedBoxRegion hX hb')]
    exact (hVb b hb').symm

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
  exact h𝒳.plaqSmallOn_chainBoxData_of_plaqSmallOn hX
    (H.plaqSmallOn R.perm fun μ ↦ decide (R.sign μ = 1)) (fun b hb ↦
      (CubeTestParams.boxBackground_mem_extensions b (Scales.mem_outerBonds.1 hb).2).trans
        (hVo b hb)) hVΛ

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
