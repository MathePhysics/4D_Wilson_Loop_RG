module

public import CoreLean.WilsonLoop.Core.ChainSequences
public import CoreLean.WilsonLoop.Core.LabelBoundaryField
public import CoreLean.WilsonLoop.Core.LayerCongr
public import CoreLean.WilsonLoop.Core.ROperationLift
public import CoreLean.WilsonLoop.Core.RLabelVariables

/-!
# The members of the chain from the old background to the new one

The chain of Core `sec:chain` (`Continuum Limit Drafts/BALABAN_CORE.tex`) compares the background
of a treated term with the new background through three minimal configurations, the *members of
the chain* (`def:chain-members`): `U_{1,2}`, the minimiser of the cut sequence for the data `𝖵^c`
in which the fluctuation field of the boxes is put to zero and the lower layers of the boxes are
trivial outside `𝒲₁`; `U_{n,Λ}`, the minimiser of the new sequence with the box background
`V^r_Λ` in the boxes; and `U_n`, the minimiser of the new sequence for the new data, the new
background.  This file defines the regions, the data and the members, and proves that the data
are meaningful: in each case the bonds of the layers on which the data are not given anew are
bonds of the layers of the old sequence, which carry the data `V''` of the term (the remark after
`def:chain-members`).

## Main definitions

* `CoreLean.WilsonLoop.Label.treatedBoxRegion`, `CoreLean.WilsonLoop.Label.chainReducedRegion`:
  the sets `Λ_𝒳` and `𝒵''` of `eq:chain-regions`.
* `CoreLean.WilsonLoop.Label.chainBoxBonds`, `CoreLean.WilsonLoop.Label.chainCutTrivialBonds`: the
  bonds of `T^{(n)}` with an end in `Λ_𝒳`, and the bonds of the scales below `n` with an end in
  `𝒵''` and none in `𝒲₁`.
* `CoreLean.WilsonLoop.Label.chainCutData`, `CoreLean.WilsonLoop.Label.chainBoxData`: the data
  `𝖵^c` and `𝖵^Λ`; the data `𝖵^n` is the new data `Label.RChoice.newData` of the operation.
* `CoreLean.WilsonLoop.Label.chainNewSupport`: the support `W⁺ ∪ 𝒵` of the new sequence.
* `CoreLean.WilsonLoop.Label.AreSmallOld.chainCutMember`, `.chainOuterMember`,
  `.chainInnerMember`, `.chainBoxMember`, and `CoreLean.WilsonLoop.Label.RChoice.chainNewMember`:
  the members `U_{1,2}`, `U_1`, `U_2`, `U_{n,Λ}` and `U_n`.
* `CoreLean.WilsonLoop.Label.AreSmallOld.chainCutField`, `.chainBoxField`: the members `U_{1,2}` and
  `U_{n,Λ}`, continued to the torus by their data.

## Main statements

* `CoreLean.WilsonLoop.Label.AreSmallOld.chainNbhd_three_subset_chainReducedRegion`,
  `.chainReducedRegion_subset_treatedBoxRegion`, `.treatedBoxRegion_subset_treatedRegion`: the
  inclusions `𝒲₃ ⊂ 𝒵'' ⊂ Λ_𝒳 ⊂ 𝒵` (`lem:reduced-regions`(i)).
* `CoreLean.WilsonLoop.Label.AreSmallOld.treatedRegion_sdiff_chainReducedRegion_subset_chainOldΩ`:
  `𝒵 \ 𝒵'' ⊂ Ω''_n`.
* `CoreLean.WilsonLoop.Label.AreSmallOld.chainCutData_of_notMem`,
  `CoreLean.WilsonLoop.Label.chainBoxData_of_notMem`,
  `CoreLean.WilsonLoop.Label.newData_self_eq_chainBoxData_self`: the data `𝖵^c` and `𝖵^Λ` differ
  from `V''` on the bonds with an end in `Λ_𝒳` only, and `𝖵^n` agrees with `𝖵^Λ` off these bonds.
* `CoreLean.WilsonLoop.Label.AreSmallOld.mem_layerBonds_chainOldSeq_of_chainCutSeq`,
  `.mem_layerBonds_chainOldSeq_of_chainNewSeq`, `.mem_layerBonds_chainOldSeq_of_chainNewSeq_self`,
  `.mem_layerBonds_chainOldSeq_of_chainNewSeq_self_of_notMem`: the definition is meaningful.
* `CoreLean.WilsonLoop.Label.AreSmallOld.mem_layerBonds_chainOldSeq_of_label`: a bond of a layer of
  the label which does not meet the sets `D_i` is one of the old sequence.

## Implementation notes

* **The fields of the term are parameters.**  The members are functions of the data `V''` of the
  term, of the reference data `W₀` of the boxes (whose datum of the scale `n` on the bonds with an
  end in `Λ_X` is `V₀ = M^n(U^♮_0)` of `def:box-fluctuation`(i)), of a gauge field `V^r_Λ` of
  `T^{(n)}` (the box background `def:box-background`(iii) in each box) and of the field `V_n` after
  the operation, as `Label.RChoice.newData` is a function of `V''` and `V_n`.  Assembling these
  fields from the objects of the boxes (`Label.boxReferenceData`, `CubeTestParams.boxBackground`)
  is left to the statements which use them.
* **The data on all bonds.**  As everywhere (`CoreLean.WilsonLoop.Data`), the data are given on
  all the lattices `T^{(i)}`, and the sets of bonds of `def:chain-members` are taken among all the
  bonds of `T^{(i)}`: only the bonds of the layers of the sequence are read.
* **The minimisers** are the measurable axial minimisers (`measurableAxialMinimiser`), as the
  background of a label (`Label.background`): the minimal configurations of `thm:minimiser` in the
  axial gauge where the data are regular (`measurableAxialMinimiser_eq_of_le`), with the numbers
  `BoundaryParams` of the localised sequences, which carry `M ≥ L² M_c` and `M₁ ≤ M_c`.
* **Supports.**  `U_{1,2}` is formed on the support `W⁺` of the background, and `U_{n,Λ}`, `U_n`
  on `W⁺ ∪ 𝒵`, as `def:chain-members` says.  `U_1` and `U_2` are the restrictions of the
  continuation of `U_{1,2}` by its datum to the bonds of `𝒴` and of `𝒲₂`.

## References

* Core, `sec:chain`, `eq:chain-regions`, `def:chain-sequences`, `lem:chain-sequences`,
  `def:chain-members` and the remark after it, `lem:reduced-regions`(i), `def:box-fluctuation`(i),
  `def:box-background`(iii).
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

-- TODO(move): next to `Scales.bondsMeeting_union`, in `Core/MinimalSequence.lean`.
/-- The bonds with an end in a union of sets are the union of the bonds with an end in each. -/
theorem Scales.bondsMeeting_biUnion {S : Scales} {j : ℕ} {hj : j ≤ S.k} {ι : Type*}
    (s : Finset ι) (f : ι → Finset (Site S.size)) :
    S.bondsMeeting j hj (s.biUnion f) = s.biUnion fun i ↦ S.bondsMeeting j hj (f i) := by
  ext b
  simp only [Scales.mem_bondsMeeting, mem_biUnion]
  constructor
  · rintro (⟨i, hi, h⟩ | ⟨i, hi, h⟩)
    exacts [⟨i, hi, Or.inl h⟩, ⟨i, hi, Or.inr h⟩]
  · rintro ⟨i, hi, h | h⟩
    exacts [Or.inl ⟨i, hi, h⟩, Or.inr ⟨i, hi, h⟩]

namespace Label

variable {C : CubeSystem} {n : ℕ} (ℓ : Label C n) (P : OperationParams)
  (𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx))

/-! ### The boxes and the reduced regions -/

/-- **The set `Λ_𝒳 = ⋃_{X ∈ 𝒳} Λ_X`** (Core, `eq:chain-regions`): the union of the boxes of the
components. -/
def treatedBoxRegion : Finset (Site C.size) := 𝒳.biUnion (ℓ.treatedBox P)

/-- **The set `𝒵'' = ⋃_{X ∈ 𝒳} Z''_n`** (Core, `eq:chain-regions`): the union of the last reduced
regions of the components. -/
def chainReducedRegion : Finset (Site C.size) := 𝒳.biUnion fun X ↦ ℓ.reducedRegion P X n

/-- **The support `W⁺ ∪ 𝒵` of the new sequence** (Core, `def:chain-members`): the support of the
background of the term and the treated components, on which the new data are given. -/
def chainNewSupport : Finset (Site C.size) := ℓ.supportPlus ∪ ℓ.treatedRegion 𝒳

variable {ℓ P 𝒳}

theorem mem_treatedBoxRegion {x : Site C.size} :
    x ∈ ℓ.treatedBoxRegion P 𝒳 ↔ ∃ X ∈ 𝒳, x ∈ ℓ.treatedBox P X := by
  simp [treatedBoxRegion]

theorem mem_chainReducedRegion {x : Site C.size} :
    x ∈ ℓ.chainReducedRegion P 𝒳 ↔ ∃ X ∈ 𝒳, x ∈ ℓ.reducedRegion P X n := by
  simp [chainReducedRegion]

namespace AreSmallOld

variable (h𝒳 : ℓ.AreSmallOld P 𝒳)
include h𝒳

/-- **`𝒲₃ ⊂ 𝒵''`** (Core, `lem:reduced-regions`(i)): `W_h^{∼3} ⊂ W_{n₀} ⊂ W_{n₀}^{∼3} = Z''_n`. -/
theorem chainNbhd_three_subset_chainReducedRegion :
    ℓ.chainNbhd P 𝒳 3 ⊆ ℓ.chainReducedRegion P 𝒳 :=
  biUnion_mono fun X hX ↦ by
    have hA := (h𝒳 X hX).isActive
    have h2 := hA.baseOrder_add_one_lt
    rw [(h𝒳 X hX).reducedRegion_self]
    exact ((h𝒳 X hX).oldNbhd_subset_oldNbhd le_rfl hA.oldOrder_lt_baseOrder (by omega)
      (by norm_num)).trans (oldNbhd_mono (Nat.zero_le _))

/-- **`𝒵'' ⊂ Λ_𝒳`** (Core, `lem:reduced-regions`(i)). -/
theorem chainReducedRegion_subset_treatedBoxRegion :
    ℓ.chainReducedRegion P 𝒳 ⊆ ℓ.treatedBoxRegion P 𝒳 :=
  biUnion_mono fun X hX ↦ (h𝒳 X hX).reducedRegion_self_subset_treatedBox

/-- **`Λ_𝒳 ⊂ 𝒵`** (Core, `lem:reduced-regions`(i)). -/
theorem treatedBoxRegion_subset_treatedRegion :
    ℓ.treatedBoxRegion P 𝒳 ⊆ ℓ.treatedRegion 𝒳 := fun x hx ↦ by
  obtain ⟨X, hX, hxX⟩ := mem_treatedBoxRegion.1 hx
  exact unionSites_subset_treatedRegion hX ((h𝒳 X hX).treatedBox_subset_unionSites hxX)

/-- **The points of `𝒵` outside `𝒵''` lie in `Ω''_n`** (Core, the text after `def:chain-pair`: "in
`X \ Z''_n` the old sequence has scale `n`"): `Ω''_n ∩ X = X \ Z''_n`. -/
theorem treatedRegion_sdiff_chainReducedRegion_subset_chainOldΩ :
    ℓ.treatedRegion 𝒳 \ ℓ.chainReducedRegion P 𝒳 ⊆ ℓ.chainOldΩ P 𝒳 n := fun x hx ↦ by
  obtain ⟨hxZ, hxZ''⟩ := mem_sdiff.1 hx
  obtain ⟨X, hX, hxX⟩ := mem_treatedRegion.1 hxZ
  exact (h𝒳.mem_chainOldΩ_iff hX hxX).2
    ((mem_reducedΩ_iff_of_mem_unionSites (h𝒳 X hX).oldOrder_lt hxX).2 fun hr ↦
      hxZ'' (mem_chainReducedRegion.2 ⟨X, hX, hr⟩))

/-- **The points of `𝒵` outside the boxes lie in `Ω''_n`** (Core, the remark after
`def:chain-members`): `𝒵 \ Λ_𝒳 ⊂ Ω''_n`, since `𝒵'' ⊂ Λ_𝒳`. -/
theorem treatedRegion_sdiff_subset_chainOldΩ :
    ℓ.treatedRegion 𝒳 \ ℓ.treatedBoxRegion P 𝒳 ⊆ ℓ.chainOldΩ P 𝒳 n :=
  (sdiff_subset_sdiff subset_rfl h𝒳.chainReducedRegion_subset_treatedBoxRegion).trans
    h𝒳.treatedRegion_sdiff_chainReducedRegion_subset_chainOldΩ

end AreSmallOld

/-! ### The data of the members -/

variable (ℓ P 𝒳)

/-- **The bonds of the boxes** (Core, `def:chain-members`(i), (ii)): at the scale `n`, the bonds of
`T^{(n)}` with an end in `Λ_𝒳`; no bond at the other scales. -/
def chainBoxBonds (i : ℕ) (hi : i ≤ C.k) : Finset (Fin 4 × Site (C.cellNum i)) :=
  if i = n then C.bondsMeeting i hi (ℓ.treatedBoxRegion P 𝒳) else ∅

/-- **The bonds on which `𝖵^c` is trivial** (Core, `def:chain-members`(i)): at the scales `i < n`,
the bonds of `T^{(i)}` with an end in `𝒵''` and no end in `𝒲₁`; no bond at the other scales. -/
def chainCutTrivialBonds (i : ℕ) (hi : i ≤ C.k) : Finset (Fin 4 × Site (C.cellNum i)) :=
  if i < n then
    C.bondsMeeting i hi (ℓ.chainReducedRegion P 𝒳) \ C.bondsMeeting i hi (ℓ.chainNbhd P 𝒳 1)
  else ∅

variable {G : GaugeGroup N}

/-- **The data `𝖵^c` of `U_{1,2}`** (Core, `def:chain-members`(i)), for the data `V = V''` of the
term and data `W₀` (to be the reference data of the boxes): `W₀` on the bonds of `T^{(n)}` with
an end in `Λ_𝒳` (the field `V₀` of `def:box-fluctuation`(i)), `1` on the bonds of the scales below
`n` with an end in `𝒵''` and no end in `𝒲₁`, and `V` on the other bonds. -/
def chainCutData (V W₀ : Data G C.toScales) : Data G C.toScales :=
  Data.piecewise (ℓ.chainBoxBonds P 𝒳) W₀ (Data.piecewise (ℓ.chainCutTrivialBonds P 𝒳) 1 V)

/-- **The data `𝖵^Λ` of `U_{n,Λ}`** (Core, `def:chain-members`(ii)), for the data `V = V''` of the
term and a gauge field `V^r_Λ` of `T^{(n)}`: `V^r_Λ` on the bonds of `T^{(n)}` with an end in
`Λ_𝒳`, and `V` on the other bonds. -/
def chainBoxData (V : Data G C.toScales) (VΛ : GField G (C.cellNum n)) : Data G C.toScales :=
  Data.piecewise (ℓ.chainBoxBonds P 𝒳) (Data.ofLayer n VΛ) V

variable {ℓ P 𝒳}

theorem mem_chainBoxBonds {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)} :
    b ∈ ℓ.chainBoxBonds P 𝒳 i hi ↔ i = n ∧ b ∈ C.bondsMeeting i hi (ℓ.treatedBoxRegion P 𝒳) := by
  unfold chainBoxBonds
  split_ifs with h <;> simp [h]

/-- At the scale `n`, the bonds of the boxes are the bonds of `T^{(n)}` with an end in `Λ_𝒳`. -/
theorem chainBoxBonds_self (hn : n ≤ C.k) :
    ℓ.chainBoxBonds P 𝒳 n hn = C.bondsMeeting n hn (ℓ.treatedBoxRegion P 𝒳) :=
  ite_eq_left_iff.2 fun h ↦ absurd rfl h

/-- **The bonds with an end in `Λ_𝒳` are the bonds of the boxes `Λ_X`, `X ∈ 𝒳`**, those of
`def:box-weight` (`Label.treatedBoxBonds`). -/
theorem bondsMeeting_treatedBoxRegion (P : ROperationParams) :
    C.bondsMeeting n ℓ.ord_le (ℓ.treatedBoxRegion P.toOperationParams 𝒳) =
      𝒳.biUnion (ℓ.treatedBoxBonds P) :=
  Scales.bondsMeeting_biUnion _ _

/-- **The bonds of the boxes of an operation** (`RChoice.treatedBoxBonds`) are the bonds of the
boxes of the chain at the scale `n`. -/
theorem RChoice.treatedBoxBonds_eq_chainBoxBonds (ρ : ℓ.RChoice) (P : ROperationParams) :
    ρ.treatedBoxBonds P = ℓ.chainBoxBonds P.toOperationParams ρ.treated n ℓ.ord_le := by
  rw [chainBoxBonds_self, bondsMeeting_treatedBoxRegion, RChoice.treatedBoxBonds]

theorem mem_chainCutTrivialBonds {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)} :
    b ∈ ℓ.chainCutTrivialBonds P 𝒳 i hi ↔ i < n ∧
      b ∈ C.bondsMeeting i hi (ℓ.chainReducedRegion P 𝒳) ∧
      b ∉ C.bondsMeeting i hi (ℓ.chainNbhd P 𝒳 1) := by
  unfold chainCutTrivialBonds
  split_ifs with h <;> simp [h]

variable {V W₀ : Data G C.toScales} {VΛ : GField G (C.cellNum n)} {μ : Fin 4}

/-- On the bonds of `T^{(n)}` with an end in `Λ_𝒳`, `𝖵^c` is the reference data. -/
theorem chainCutData_self_of_mem {y : Site (C.cellNum n)}
    (h : (μ, y) ∈ C.bondsMeeting n ℓ.ord_le (ℓ.treatedBoxRegion P 𝒳)) :
    ℓ.chainCutData P 𝒳 V W₀ n μ y = W₀ n μ y :=
  Data.piecewise_apply_of_mem ℓ.ord_le (mem_chainBoxBonds.2 ⟨rfl, h⟩)

/-- On the bonds of the scales `i < n` with an end in `𝒵''` and no end in `𝒲₁`, `𝖵^c` is
trivial. -/
theorem chainCutData_of_mem_chainCutTrivialBonds {i : ℕ} (hi : i ≤ C.k)
    {y : Site (C.cellNum i)} (h : (μ, y) ∈ ℓ.chainCutTrivialBonds P 𝒳 i hi) :
    ℓ.chainCutData P 𝒳 V W₀ i μ y = 1 := by
  have hin := (mem_chainCutTrivialBonds.1 h).1
  rw [chainCutData, Data.piecewise_apply_of_notMem hi (by simp [mem_chainBoxBonds, hin.ne]),
    Data.piecewise_apply_of_mem hi h]
  rfl

/-- On the other bonds, `𝖵^c` is the data `V''` of the term. -/
theorem chainCutData_of_notMem_of_notMem {i : ℕ} (hi : i ≤ C.k) {y : Site (C.cellNum i)}
    (h₁ : (μ, y) ∉ ℓ.chainBoxBonds P 𝒳 i hi) (h₂ : (μ, y) ∉ ℓ.chainCutTrivialBonds P 𝒳 i hi) :
    ℓ.chainCutData P 𝒳 V W₀ i μ y = V i μ y := by
  rw [chainCutData, Data.piecewise_apply_of_notMem hi h₁, Data.piecewise_apply_of_notMem hi h₂]

/-- On the bonds of `T^{(n)}` with an end in `Λ_𝒳`, `𝖵^Λ` is the field `V^r_Λ`. -/
theorem chainBoxData_self_of_mem {y : Site (C.cellNum n)}
    (h : (μ, y) ∈ C.bondsMeeting n ℓ.ord_le (ℓ.treatedBoxRegion P 𝒳)) :
    ℓ.chainBoxData P 𝒳 V VΛ n μ y = VΛ μ y := by
  rw [chainBoxData, Data.piecewise_apply_of_mem ℓ.ord_le (mem_chainBoxBonds.2 ⟨rfl, h⟩),
    Data.ofLayer_same]

/-- **`𝖵^Λ` differs from `V''` on the bonds with an end in `Λ_𝒳` only** (Core, the remark after
`def:chain-members`). -/
theorem chainBoxData_of_notMem {i : ℕ} (hi : i ≤ C.k) {y : Site (C.cellNum i)}
    (h : (μ, y) ∉ C.bondsMeeting i hi (ℓ.treatedBoxRegion P 𝒳)) :
    ℓ.chainBoxData P 𝒳 V VΛ i μ y = V i μ y :=
  Data.piecewise_apply_of_notMem hi fun hb ↦ h (mem_chainBoxBonds.1 hb).2

/-- Off the scale `n`, `𝖵^Λ` is the data `V''` of the term. -/
theorem chainBoxData_of_ne {i : ℕ} (hin : i ≠ n) : ℓ.chainBoxData P 𝒳 V VΛ i = V i := by
  funext μ y
  by_cases hi : i ≤ C.k
  · exact Data.piecewise_apply_of_notMem hi fun hb ↦ hin (mem_chainBoxBonds.1 hb).1
  · exact congrFun (congrFun (Data.piecewise_apply_of_not_le _ _ hi) μ) y

variable (ℓ P 𝒳) in
/-- **The field after the operation equals `V''` off the boxes** (Core, the paragraph before
`eq:chain-box-field`: the operation changes the field on the bonds with an end in `Λ_𝒳` only): the
gauge field `V_n` of `T^{(n)}` equals the data `V = V''` of the scale `n` on the bonds of `T^{(n)}`
with an end in `𝒵` and none in `Λ_𝒳`. -/
def EqOffTreatedBoxes (V : Data G C.toScales) (Vn : GField G (C.cellNum n)) : Prop :=
  ∀ b ∈ C.bondsMeeting n ℓ.ord_le (ℓ.treatedRegion 𝒳),
    b ∉ C.bondsMeeting n ℓ.ord_le (ℓ.treatedBoxRegion P 𝒳) → Vn b.1 b.2 = V n b.1 b.2

/-- **`𝖵^n` agrees with `𝖵^Λ` off the bonds with an end in `Λ_𝒳`** (Core, the remark after
`def:chain-members`), for a field `V_n` which equals `V''` on the bonds of `T^{(n)}` with an end in
`𝒵` and none in `Λ_𝒳` (`Label.EqOffTreatedBoxes`). -/
theorem newData_self_eq_chainBoxData_self {ρ : ℓ.RChoice} (hρ : ρ.treated = 𝒳)
    {Vn : GField G (C.cellNum n)} (hVn : ℓ.EqOffTreatedBoxes P 𝒳 V Vn)
    {y : Site (C.cellNum n)}
    (h : (μ, y) ∉ C.bondsMeeting n ℓ.ord_le (ℓ.treatedBoxRegion P 𝒳)) :
    ρ.newData V Vn n μ y = ℓ.chainBoxData P 𝒳 V VΛ n μ y := by
  subst hρ
  rw [chainBoxData_of_notMem ℓ.ord_le h]
  by_cases hz : (μ, y) ∈ C.bondsMeeting n ℓ.ord_le ρ.region
  · rw [RChoice.newData_self_of_mem hz]
    exact hVn _ hz h
  · rw [RChoice.newData_self_of_notMem hz]

namespace AreSmallOld

variable (h𝒳 : ℓ.AreSmallOld P 𝒳)
include h𝒳

/-- **`𝖵^c` differs from `V''` on the bonds with an end in `Λ_𝒳` only** (Core, the remark after
`def:chain-members`): the trivial bonds have an end in `𝒵'' ⊂ Λ_𝒳`. -/
theorem chainCutData_of_notMem {i : ℕ} (hi : i ≤ C.k) {y : Site (C.cellNum i)}
    (h : (μ, y) ∉ C.bondsMeeting i hi (ℓ.treatedBoxRegion P 𝒳)) :
    ℓ.chainCutData P 𝒳 V W₀ i μ y = V i μ y :=
  chainCutData_of_notMem_of_notMem hi (fun hb ↦ h (mem_chainBoxBonds.1 hb).2) fun hb ↦
    h (Scales.bondsMeeting_mono h𝒳.chainReducedRegion_subset_treatedBoxRegion
      (mem_chainCutTrivialBonds.1 hb).2.1)

end AreSmallOld

/-! ### The data are meaningful -/

namespace AreSmallOld

variable (h𝒳 : ℓ.AreSmallOld P 𝒳) (hL : 28 ≤ C.L)

/-- **A bond of a layer `i < n` of the new sequence is a bond of the layer `i` of the old one**
(Core, the remark after `def:chain-members`): it has no end in `Ω^n_{i+1} ⊃ 𝒵`, and outside `𝒵`
the new sequence is the old one.  So `𝖵^Λ` and `𝖵^n` read `V''` on these bonds. -/
theorem mem_layerBonds_chainOldSeq_of_chainNewSeq {i : ℕ} (hi : i ≤ C.k) (hin : i < n)
    {b : Fin 4 × Site (C.cellNum i)} (hb : b ∈ (h𝒳.chainNewSeq hL).layerBonds i hi) :
    b ∈ (h𝒳.chainOldSeq hL).layerBonds i hi := by
  rw [DomainSeq.mem_layerBonds, chainNewSeq_Ω, chainNewΩ, chainNewΩ, ite_eq_left hin.le,
    ite_eq_left (Nat.succ_le_of_lt hin)] at hb
  rw [DomainSeq.mem_layerBonds, chainOldSeq_Ω]
  simp only [mem_union, not_or] at hb
  obtain ⟨h1, ⟨h2, h3⟩, h4, h5⟩ := hb
  exact ⟨h1.imp (fun h ↦ h.resolve_right h3) fun h ↦ h.resolve_right h5, h2, h4⟩

/-- **A bond of the layer `n` of the new sequence with no end in `𝒵` is a bond of the layer `n`
of the old one** (Core, the remark after `def:chain-members`): so `𝖵^n` reads `V''` on it. -/
theorem mem_layerBonds_chainOldSeq_of_chainNewSeq_self {b : Fin 4 × Site (C.cellNum n)}
    (hb : b ∈ (h𝒳.chainNewSeq hL).layerBonds n ℓ.ord_le)
    (hZ : b ∉ C.bondsMeeting n ℓ.ord_le (ℓ.treatedRegion 𝒳)) :
    b ∈ (h𝒳.chainOldSeq hL).layerBonds n ℓ.ord_le := by
  rw [DomainSeq.mem_layerBonds, chainNewSeq_Ω, chainNewΩ, ite_eq_left le_rfl] at hb
  rw [Scales.mem_bondsMeeting, not_or] at hZ
  rw [DomainSeq.mem_layerBonds, chainOldSeq_Ω, chainOldΩ_of_gt (Nat.lt_succ_self n)]
  simp only [mem_union] at hb
  exact ⟨hb.1.imp (fun h ↦ h.resolve_right hZ.1) fun h ↦ h.resolve_right hZ.2,
    notMem_empty _, notMem_empty _⟩

/-- **A bond of the layer `n` of the new sequence with no end in `Λ_𝒳` is a bond of the layer `n`
of the old one** (Core, the remark after `def:chain-members`): `𝒵 \ Λ_𝒳 ⊂ Ω''_n`.  So `𝖵^Λ` reads
`V''` on it. -/
theorem mem_layerBonds_chainOldSeq_of_chainNewSeq_self_of_notMem
    {b : Fin 4 × Site (C.cellNum n)} (hb : b ∈ (h𝒳.chainNewSeq hL).layerBonds n ℓ.ord_le)
    (hΛ : b ∉ C.bondsMeeting n ℓ.ord_le (ℓ.treatedBoxRegion P 𝒳)) :
    b ∈ (h𝒳.chainOldSeq hL).layerBonds n ℓ.ord_le := by
  rw [DomainSeq.mem_layerBonds, chainNewSeq_Ω, chainNewΩ, ite_eq_left le_rfl] at hb
  rw [Scales.mem_bondsMeeting, not_or] at hΛ
  rw [DomainSeq.mem_layerBonds, chainOldSeq_Ω, chainOldΩ_of_gt (Nat.lt_succ_self n)]
  simp only [mem_union] at hb
  have key : ∀ x, x ∈ ℓ.chainOldΩ P 𝒳 n ∨ x ∈ ℓ.treatedRegion 𝒳 →
      x ∉ ℓ.treatedBoxRegion P 𝒳 → x ∈ ℓ.chainOldΩ P 𝒳 n := fun x hx hxΛ ↦
    hx.elim id fun hxZ ↦ h𝒳.treatedRegion_sdiff_subset_chainOldΩ (mem_sdiff.2 ⟨hxZ, hxΛ⟩)
  exact ⟨hb.1.imp (fun h ↦ key _ h hΛ.1) fun h ↦ key _ h hΛ.2, notMem_empty _, notMem_empty _⟩

include h𝒳 in
/-- **`Ω''_{j+1} = Ω_{j+1} ∪ ⋃_X D_j(X)`** (Core, `def:chain-sequences`), with
the sets `D_j` of `def:successive-sequences`(iv). -/
theorem mem_chainOldΩ_succ_iff {j : ℕ} {x : Site C.size} :
    x ∈ ℓ.chainOldΩ P 𝒳 (j + 1) ↔ x ∈ ℓ.Ω (j + 1) ∨ ∃ X ∈ 𝒳, x ∈ ℓ.stageDomain P X j := by
  constructor
  · intro hx
    by_cases hxZ : x ∈ ℓ.treatedRegion 𝒳
    · obtain ⟨X, hX, hxX⟩ := mem_treatedRegion.1 hxZ
      rw [h𝒳.mem_chainOldΩ_iff hX hxX, (h𝒳 X hX).reducedΩ_eq_union_stageDomain, mem_union] at hx
      exact hx.imp_right fun h ↦ ⟨X, hX, h⟩
    · exact Or.inl ((mem_chainOldΩ_of_notMem_treatedRegion hxZ).1 hx)
  · rintro (hx | ⟨X, hX, hx⟩)
    · exact h𝒳.Ω_subset_chainOldΩ _ hx
    · rw [h𝒳.mem_chainOldΩ_iff hX (mem_inter.1 hx).1, (h𝒳 X hX).reducedΩ_eq_union_stageDomain]
      exact mem_union_right _ hx

/-- A bond of a layer of the label which does not meet the sets `D_i` is one of the old sequence. -/
theorem mem_layerBonds_chainOldSeq_of_label {i : ℕ} {hi : i ≤ C.k}
    {b : Fin 4 × Site (C.cellNum i)} (hb : b ∈ ℓ.toDomainSeq.layerBonds i hi)
    (hD : ∀ X ∈ 𝒳, b ∉ C.bondsMeeting i hi (ℓ.stageDomain P X i)) :
    b ∈ (h𝒳.chainOldSeq hL).layerBonds i hi := by
  rw [DomainSeq.mem_layerBonds] at hb ⊢
  simp only [Scales.mem_bondsMeeting, not_or] at hD
  simp only [chainOldSeq_Ω, h𝒳.mem_chainOldΩ_succ_iff, not_or, not_exists, not_and]
  exact ⟨hb.1.imp (h𝒳.Ω_subset_chainOldΩ i ·) (h𝒳.Ω_subset_chainOldΩ i ·),
    ⟨hb.2.1, fun X hX ↦ (hD X hX).1⟩, hb.2.2, fun X hX ↦ (hD X hX).2⟩

variable {eMc M₁ : ℕ} (hM₁ : M₁ ≤ C.L ^ eMc) (heMc : eMc + 2 ≤ C.eM)

/-- **A bond of a layer of the cut sequence on which `𝖵^c` is not given anew is a bond of the same
layer of the old sequence** (Core, the remark after `def:chain-members`): below the scale `h` such
a bond has no end in `𝒵''`, hence both ends outside `𝒲₃`, or an end in `𝒲₁`, hence both ends
within `a_h` of `𝒲₁`; at these points the two sequences agree (`mem_chainCutΩ_iff`).  Above `h` the
two sequences are the same.  So `𝖵^c` reads `V''` on it. -/
theorem mem_layerBonds_chainOldSeq_of_chainCutSeq {i : ℕ}
    (hi : i ≤ C.k) {b : Fin 4 × Site (C.cellNum i)}
    (hb : b ∈ (h𝒳.chainCutSeq hL M₁ hM₁ heMc).layerBonds i hi)
    (h₂ : b ∉ ℓ.chainCutTrivialBonds P 𝒳 i hi) :
    b ∈ (h𝒳.chainOldSeq hL).layerBonds i hi := by
  refine (DomainSeq.mem_layerBonds_congr fun j x hj hx ↦ ?_).1 hb
  rw [chainCutSeq_Ω, chainOldSeq_Ω]
  rcases le_or_gt i (P.oldOrder n) with hih | hih
  · refine h𝒳.mem_chainCutΩ_iff hL hM₁ heMc ?_ j
    by_cases hZ : b ∈ C.bondsMeeting i hi (ℓ.chainReducedRegion P 𝒳)
    · have hn : P.oldOrder n < n := by
        obtain ⟨X, hX⟩ : ∃ X, X ∈ 𝒳 := by
          rcases Scales.mem_bondsMeeting.1 hZ with hy | hy <;>
            exact (mem_chainReducedRegion.1 hy).imp fun _ h ↦ h.1
        exact (h𝒳 X hX).oldOrder_lt
      have hW : b ∈ C.bondsMeeting i hi (ℓ.chainNbhd P 𝒳 1) := by
        by_contra hW
        exact h₂ (mem_chainCutTrivialBonds.2 ⟨hih.trans_lt hn, hZ, hW⟩)
      have hside : Blocks.dinf ((C.cells i hi).centre b.2)
          ((C.cells i hi).centre (b.2 + unit _ b.1)) ≤ 2 * C.L ^ P.oldOrder n :=
        ((C.cells i hi).dinf_centre_add_unit_le b.2 b.1).trans
          ((Nat.pow_le_pow_right C.L_pos hih).trans (Nat.le_mul_of_pos_left _ two_pos))
      rcases Scales.mem_bondsMeeting.1 hW with hy | hy
      · refine Or.inl ⟨_, hy, ?_⟩
        rcases hx with rfl | rfl
        · simp
        · rwa [Blocks.dinf_comm]
      · refine Or.inl ⟨_, hy, ?_⟩
        rcases hx with rfl | rfl
        · exact hside
        · simp
    · refine Or.inr fun hx3 ↦ hZ (Scales.mem_bondsMeeting.2 ?_)
      have := h𝒳.chainNbhd_three_subset_chainReducedRegion hx3
      rcases hx with rfl | rfl
      exacts [Or.inl this, Or.inr this]
  · rw [chainCutΩ_of_gt (by omega)]

end AreSmallOld

/-! ### The members -/

variable [CompactSpace G.carrier] (𝔟 : BoundaryParams C G) (hL : 28 ≤ C.L)

/-- The cut sequence (`AreSmallOld.chainCutSeq`) at the numbers `M₁`, `M_c` of `𝔟`. -/
scoped notation "cutSeq[" h𝒳 ", " hL ", " 𝔟 "]" =>
  AreSmallOld.chainCutSeq h𝒳 hL (CubeTestParams.M₁ (BoundaryParams.toCubeTestParams 𝔟))
    (BoundaryParams.M₁_le 𝔟) (BoundaryParams.eMc_add_two_le 𝔟)

/-- The outer part of the cut sequence (`AreSmallOld.chainOuterSeq`) at the numbers `M₁`, `M_c` of
`𝔟`. -/
scoped notation "outerSeq[" h𝒳 ", " hL ", " 𝔟 "]" =>
  AreSmallOld.chainOuterSeq h𝒳 hL (CubeTestParams.M₁ (BoundaryParams.toCubeTestParams 𝔟))
    (BoundaryParams.M₁_le 𝔟) (BoundaryParams.eMc_add_two_le 𝔟)

section Delab

open Lean PrettyPrinter.Delaborator SubExpr

/-- Delaborates a sequence of the chain at the numbers `M₁`, `M_c` of the same `𝔟` with the terms
for `h𝒳`, `hL` and `𝔟`. -/
meta def delabChainSeq (mk : Term → Term → Term → DelabM Term) : Delab :=
  whenNotPPOption getPPExplicit <| whenPPOption getPPNotation do
    let e ← getExpr
    guard <| e.getAppNumArgs = 11
    let_expr CubeTestParams.M₁ _ _ _ P := e.getArg! 8 | failure
    let_expr CubeTestParams.eMc _ _ _ P' := e.getArg! 5 | failure
    let_expr BoundaryParams.toCubeTestParams _ _ _ _ := P | failure
    guard <| P == P'
    mk (← withNaryArg 6 delab) (← withNaryArg 7 delab)
      (← withNaryArg 8 <| withAppArg <| withAppArg delab)

/-- Delaborates the cut sequence at the numbers of `𝔟` as `cutSeq[h𝒳, hL, 𝔟]`. -/
@[scoped app_delab CoreLean.WilsonLoop.Label.AreSmallOld.chainCutSeq]
meta def delabChainCutSeq : Delab := delabChainSeq fun h hL b ↦ `(cutSeq[$h, $hL, $b])

/-- Delaborates its outer part as `outerSeq[h𝒳, hL, 𝔟]`. -/
@[scoped app_delab CoreLean.WilsonLoop.Label.AreSmallOld.chainOuterSeq]
meta def delabChainOuterSeq : Delab := delabChainSeq fun h hL b ↦ `(outerSeq[$h, $hL, $b])

end Delab

namespace AreSmallOld

variable (h𝒳 : ℓ.AreSmallOld P 𝒳)

/-- **The member `U_{1,2}`** (Core, `def:chain-members`(i)): the minimal configuration of the cut
sequence on the support `W⁺` of the background for the data `𝖵^c`, in the axial gauge, for the
data `V = V''` of the term and data `W₀` (to be the reference data of the boxes). -/
def chainCutMember (V W₀ : Data G C.toScales) : SupportField G ℓ.supportPlus :=
  measurableAxialMinimiser 𝔟.hr cutSeq[h𝒳, hL, 𝔟]
    ℓ.supportPlus 𝔟.hG 𝔟.𝔱 𝔟.a₀v 𝔟.a₁v (ℓ.chainCutData P 𝒳 V W₀)

/-- **The member `U_1`** (Core, `def:chain-members`(i)): the restriction of `U_{1,2}`, continued
off `W⁺` by its datum, to the bonds of `𝒴`. -/
def chainOuterMember (V W₀ : Data G C.toScales) : SupportField G (ℓ.chainOuterRegion P 𝒳) :=
  SupportField.restrict _
    ((h𝒳.chainCutMember 𝔟 hL V W₀).extend (ℓ.chainCutData P 𝒳 V W₀).background)

/-- **The member `U_2`** (Core, `def:chain-members`(i)): the restriction of `U_{1,2}`, continued
off `W⁺` by its datum, to the bonds of `𝒲₂`. -/
def chainInnerMember (V W₀ : Data G C.toScales) : SupportField G (ℓ.chainNbhd P 𝒳 2) :=
  SupportField.restrict _
    ((h𝒳.chainCutMember 𝔟 hL V W₀).extend (ℓ.chainCutData P 𝒳 V W₀).background)

/-- **The member `U_{n,Λ}`** (Core, `def:chain-members`(ii)): the minimal configuration of the new
sequence on `W⁺ ∪ 𝒵` for the data `𝖵^Λ`, in the axial gauge, for the data `V = V''` of the term
and the box background `V^r_Λ`. -/
def chainBoxMember (V : Data G C.toScales) (VΛ : GField G (C.cellNum n)) :
    SupportField G (ℓ.chainNewSupport 𝒳) :=
  measurableAxialMinimiser 𝔟.hr (h𝒳.chainNewSeq hL) (ℓ.chainNewSupport 𝒳) 𝔟.hG 𝔟.𝔱 𝔟.a₀v 𝔟.a₁v
    (ℓ.chainBoxData P 𝒳 V VΛ)

end AreSmallOld

/-- **The member `U_n`, the new background** (Core, `def:chain-members`(iii)): the minimal
configuration of the new sequence on `W⁺ ∪ 𝒵` for the new data `𝖵^n` of the operation `ρ`
(`RChoice.newData`), in the axial gauge, for the data `V = V''` of the term and the field `V_n`
after the operation. -/
def RChoice.chainNewMember (ρ : ℓ.RChoice) (hρ : ρ.TreatsSmallOld P)
    (V : Data G C.toScales) (Vn : GField G (C.cellNum n)) :
    SupportField G (ℓ.chainNewSupport ρ.treated) :=
  measurableAxialMinimiser 𝔟.hr (AreSmallOld.chainNewSeq hρ hL) (ℓ.chainNewSupport ρ.treated)
    𝔟.hG 𝔟.𝔱 𝔟.a₀v 𝔟.a₁v (ρ.newData V Vn)

end Label

/-! ### The members on the whole torus -/

namespace Label.AreSmallOld

variable {N : ℕ} {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {G : GaugeGroup N} [CompactSpace G.carrier]
  (h𝒳 : ℓ.AreSmallOld P 𝒳) (𝔟 : BoundaryParams C G) (hL : 28 ≤ C.L)

/-- **The member `U_{1,2}`, continued off `W⁺` by its datum**; its restriction to `𝒴` is the member
`U_1` (`chainOuterMember`; Core, `def:chain-members`(i)). -/
def chainCutField (V W₀ : Data G C.toScales) : GField G C.size :=
  (h𝒳.chainCutMember 𝔟 hL V W₀).extend (ℓ.chainCutData P 𝒳 V W₀).background

/-- **The member `U_{n,Λ}`, continued off `W⁺ ∪ 𝒵` by its datum** (Core,
`def:chain-members`(ii)). -/
def chainBoxField (V : Data G C.toScales) (VΛ : GField G (C.cellNum n)) : GField G C.size :=
  (h𝒳.chainBoxMember 𝔟 hL V VΛ).extend (ℓ.chainBoxData P 𝒳 V VΛ).background

variable {h𝒳 𝔟 hL} {V W₀ : Data G C.toScales} {VΛ : GField G (C.cellNum n)}

/-- The restriction of the continued `U_{1,2}` to `W⁺` is the member. -/
theorem restrict_chainCutField :
    SupportField.restrict ℓ.supportPlus (h𝒳.chainCutField 𝔟 hL V W₀) =
      h𝒳.chainCutMember 𝔟 hL V W₀ :=
  SupportField.restrict_extend _ _

/-- The restriction of the continued `U_{n,Λ}` to `W⁺ ∪ 𝒵` is the member. -/
theorem restrict_chainBoxField :
    SupportField.restrict (ℓ.chainNewSupport 𝒳) (h𝒳.chainBoxField 𝔟 hL V VΛ) =
      h𝒳.chainBoxMember 𝔟 hL V VΛ :=
  SupportField.restrict_extend _ _

end Label.AreSmallOld

end WilsonLoop

end CoreLean
