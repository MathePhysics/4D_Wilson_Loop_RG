module

public import CoreLean.WilsonLoop.Core.ChainBoxAtTerm
public import CoreLean.WilsonLoop.Core.ChainFirstFields
public import CoreLean.WilsonLoop.Core.ComplexAverage

/-!
# The representative of the boxes which agrees with the averages is regular

The first field of the chain (Core `def:chain-fields`) is formed with the data `𝖥^Λ`, in which the
box of a component has the representative `F^d` of its critical orbit, which agrees with the
averages of the pair on `𝗀_Λ`.  The members of the chain are formed with the representative `V^r_Λ`,
which is `1` on the tree `G_r`, and `prop:chain-regular` proves that their data `𝖵^Λ` are regular
(`Core/ChainBoxAtTerm.lean`).  "Thus `prop:chain-real` applies to this representative": the bounds
of the plaquettes are gauge invariant, and the two representatives are gauge transforms of each
other at the points of the box.  This file carries the regularity over.

## Main statements

* `CubeTestParams.BoxBackgroundProperty.plaqSmallOn_of_mem_freeCriticalSet`: all critical small
  extensions have the plaquettes of `V^r_Λ`.
* `Label.AreSmallOld.isRegularData_chainBoxData_of_mem_freeCriticalSet`: the data `𝖵^Λ` are regular
  for every choice of critical extensions in the boxes.
* `Label.RChoice.IsInGaugeOfBoxes.exists_matchedBoxData_eq`: at a new background the data `𝖥^Λ` are
  the data `𝖵^Λ` of such a choice, and these are regular.
* `Label.RChoice.exists_matchedBoxData_eq_of_plaqLeOnBlocks`: the same with a bound of the
  plaquettes of the background, for which its holomorphic averages are the averages.

## Implementation notes

* **The nearness of the fields of the boxes** (`Label.IsNearBoxFields`) is not carried over: it
  compares `V^r_Λ` with the reference field `V₀` and with `1` in the gauge of `G_r`, and the
  transformation `d` is not near `1`.

## References

* Core `def:chain-fields`, `prop:chain-real`, `prop:chain-regular`, `prop:box-background`(i),
  `prop:free-data`(i).
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier]

/-- **All critical small extensions have the plaquettes of `V^r_Λ`** (Core `prop:free-data`(i),
`prop:box-background`(i)): they form one orbit of the gauge transformations of the points of the
box, and the plaquettes are gauge invariant. -/
theorem CubeTestParams.BoxBackgroundProperty.plaqSmallOn_of_mem_freeCriticalSet {C : CubeSystem}
    {P : CubeTestParams C G} {𝔱 : TransportRule G C.toScales} {n : ℕ} {hn : n ≤ C.k}
    {Z Λ : Finset (Site C.size)} {s : ℝ} {V Y : GField G (C.cellNum n)} {εp εb α : ℝ}
    (H : P.BoxBackgroundProperty 𝔱 n hn Z Λ s V εp εb α)
    (hY : Y ∈ P.freeCriticalSet 𝔱 n hn Z Λ s V) : C.PlaqSmallOn n hn Z εp Y := by
  obtain ⟨W, hW⟩ := H.orbit
  have h₁ := H.mem_criticalSet 1 fun _ ↦ false
  rw [hW] at hY h₁
  obtain ⟨u, -, rfl⟩ := Scales.mem_boxOrbit_iff.1 hY
  obtain ⟨u', -, h'⟩ := Scales.mem_boxOrbit_iff.1 h₁
  exact (Scales.plaqSmallOn_smul_iff u).2
    ((Scales.plaqSmallOn_smul_iff u').1 (h'.symm ▸ H.plaqSmallOn 1 fun _ ↦ false))

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n}

/-- **The data `𝖵^Λ` are regular for every choice of critical extensions in the boxes** (Core
`def:chain-fields`, "`prop:chain-real` applies to this representative", with the proof of
`prop:chain-regular`, "The four sets of data"): let the data `V = V''` of the term be regular on
`W⁺` for the old sequence with `a`, and let `V_Λ` be, on the bonds with an end in the box of a
component `X`, a critical small extension `Y X` of a field `Vo X` which is `V''` on the bonds in `X`
with no end in the box.  Then `𝖵^Λ` is regular on `W⁺ ∪ 𝒵` for the new sequence with `max a ε_p`. -/
theorem AreSmallOld.isRegularData_chainBoxData_of_mem_freeCriticalSet {P : OperationParams}
    {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {𝔠 : CubeTestParams C G}
    {𝔱 : TransportRule G C.toScales} {s : ℝ} (h𝒳 : ℓ.AreSmallOld P 𝒳) (hL : 28 ≤ C.L) {r : ℝ}
    {hr : G.IsLogRadius r} {V : Data G C.toScales} {VΛ : GField G (C.cellNum n)}
    {Vo Y : Finset (C.pi n ℓ.ord_le).Idx → GField G (C.cellNum n)} {a εp εb α : ℝ}
    (hV : IsRegularData hr (h𝒳.chainOldSeq hL) ℓ.supportPlus V a)
    (H : ∀ X ∈ 𝒳, 𝔠.BoxBackgroundProperty 𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
      (ℓ.treatedBox P X) s (Vo X) εp εb α)
    (hVo : ∀ X ∈ 𝒳, ∀ b ∈ C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
      (ℓ.treatedBox P X), Vo X b.1 b.2 = V n b.1 b.2)
    (hY : ∀ X ∈ 𝒳, Y X ∈ 𝔠.freeCriticalSet 𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
      (ℓ.treatedBox P X) s (Vo X))
    (hVΛ : ∀ X ∈ 𝒳, ∀ b ∈ C.bondsMeeting n ℓ.ord_le (ℓ.treatedBox P X),
      VΛ b.1 b.2 = Y X b.1 b.2) :
    IsRegularData hr (h𝒳.chainNewSeq hL) (ℓ.chainNewSupport 𝒳) (ℓ.chainBoxData P 𝒳 V VΛ)
      (max a εp) :=
  h𝒳.isRegularData_chainBoxData hL hV fun X hX ↦ h𝒳.plaqSmallOn_chainBoxData_of_plaqSmallOn hX
    ((H X hX).plaqSmallOn_of_mem_freeCriticalSet (hY X hX)) (fun b hb ↦
      ((hY X hX).1.1 b (Scales.mem_outerBonds.1 hb).2).trans (hVo X hX b hb)) (hVΛ X hX)

/-- **At a new background the data `𝖥^Λ` are regular data of the chain** (Core `def:chain-fields`,
"Thus `prop:chain-real` applies to this representative"): let the data `V''` of the term be in the
gauge of the boxes at the field `Vt`, and let `U` be a gauge field whose averages of the order `n`
are `Vt` on the bonds in each component with no end in its box and are the holomorphic averages on
the bonds in the component.  Then there is a field `V_Λ`, on the bonds of each box a critical small
extension which agrees with the averages of `U` on `𝗀_Λ`, for which the data `𝖵^Λ` are regular, and
`𝖥^Λ[U]` is `𝖵^Λ` with the averages of `U` in the place of `V''`.

That the holomorphic averages are the averages (`hav`) holds where the plaquettes of `U` are small,
by `exists_fieldAverage_eq_complexAverage`.  With a bound of the plaquettes in its place this is
`Label.RChoice.exists_matchedBoxData_eq_of_plaqLeOnBlocks`. -/
theorem RChoice.IsInGaugeOfBoxes.exists_matchedBoxData_eq [NeZero N] {P : ROperationParams}
    {ρ : ℓ.RChoice} {hρ : ρ.TreatsSmallOld P.toOperationParams} {hL : 28 ≤ C.L}
    {𝔫 : StageNumbers C G} {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)}
    {s B₃ ϑ εp εb α : ℝ} {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G}
    {Vt : GField G (C.cellNum n)} {V : Data G C.toScales} {a : ℝ}
    (H : IsInGaugeOfBoxes hρ hL 𝔫 R s B₃ ϑ εp εb α z Vt V a) {U : GField G C.size}
    (hU : ∀ X ∈ ρ.treated, ∀ b ∈ C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
      (ℓ.treatedBox P.toOperationParams X),
        fieldAverage C.toScales 𝔫.cubeTest.hr n ℓ.ord_le U b.1 b.2 = Vt b.1 b.2)
    (hav : ∀ X ∈ ρ.treated, ∀ b ∈ C.bondsWithin n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X),
      C.complexAverage n ℓ.ord_le U.toConfig b.1 b.2 =
        fieldAverage C.toScales 𝔫.cubeTest.hr n ℓ.ord_le U b.1 b.2) :
    ∃ VΛ : GField G (C.cellNum n),
      (∀ X ∈ ρ.treated, ∃ Y ∈ 𝔫.cubeTest.freeCriticalSet 𝔫.𝔱 n ℓ.ord_le
          ((C.pi n ℓ.ord_le).unionSites X) (ℓ.treatedBox P.toOperationParams X) s Vt,
        (∀ b ∈ entryLines (LatticeSymm.ofSignedPerm (R X)) (ℓ.treatedBoxPoints P X),
          Y b.1 b.2 = fieldAverage C.toScales 𝔫.cubeTest.hr n ℓ.ord_le U b.1 b.2) ∧
        ∀ b ∈ ℓ.treatedBoxBonds P X, VΛ b.1 b.2 = Y b.1 b.2) ∧
      IsRegularData 𝔫.cubeTest.hr (AreSmallOld.chainNewSeq hρ hL) (ℓ.chainNewSupport ρ.treated)
        (ℓ.chainBoxData P.toOperationParams ρ.treated
          (ℓ.chainOldData P.toOperationParams ρ.treated 𝔫.cubeTest.hr V) VΛ) (max a εp) ∧
      ∀ (i : ℕ) (hi : i ≤ C.k) (b : Fin 4 × Site (C.cellNum i)),
        C.complexAverage i hi U.toConfig b.1 b.2 =
          fieldAverage C.toScales 𝔫.cubeTest.hr i hi U b.1 b.2 →
        ℓ.matchedBoxData P ρ.treated 𝔫 R s z U.toConfig i b.1 b.2 =
          ℓ.chainBoxData P.toOperationParams ρ.treated (Data.averages 𝔫.cubeTest.hr U) VΛ i
            b.1 b.2 := by
  obtain ⟨VΛ, hVΛ, hF⟩ := AreSmallOld.exists_matchedBoxData_eq hρ (hr := 𝔫.cubeTest.hr) (U := U)
    (fun X hX ↦ ⟨B₃, (H.isBoxAt X hX).isBoxPairCentreAt⟩)
    (fun X hX b hb ↦ (hU X hX b hb).trans ((H.isBoxAt X hX).outer_eq hb).symm) hav
  have hset (X) (hX : X ∈ ρ.treated) := CubeTestParams.freeCriticalSet_eq_of_mem_extensions
    (P := 𝔫.cubeTest) (𝔱 := 𝔫.𝔱) (Z := (C.pi n ℓ.ord_le).unionSites X) (s := s)
    (H.isBoxAt X hX).outer_mem
  have hVΛ' (X) (hX : X ∈ ρ.treated) := hset X hX ▸ hVΛ X hX
  refine ⟨VΛ, hVΛ', ?_, hF⟩
  choose! Y hY _ hYΛ using hVΛ'
  exact AreSmallOld.isRegularData_chainBoxData_of_mem_freeCriticalSet hρ hL H.isRegularData
    (fun X hX ↦ (H.isBoxAt X hX).boxBackgroundProperty) H.field_eq hY hYΛ

/-- **At a new background with small plaquettes the data `𝖥^Λ` are regular data of the chain** (Core
`def:chain-fields`, "Thus `prop:chain-real` applies to this representative"):
`Label.RChoice.IsInGaugeOfBoxes.exists_matchedBoxData_eq` for a gauge field `U` whose plaquettes, on
the blocks of the bonds in the components, are at most `α_U(a₀/a_n)²` with `α_U ≤ c`, where `c > 0`
depends on `G`, `r` and `L` only.  Then the averages of `U` are its holomorphic averages, and
`𝖥^Λ[U]` is `𝖵^Λ` with the averages of `U` at every bond of `T^{(i)}` on whose blocks the plaquettes
are at most `α_U(a₀/a_i)²`. -/
theorem RChoice.exists_matchedBoxData_eq_of_plaqLeOnBlocks [NeZero N] {r : ℝ}
    (hr : G.IsLogRadius r) (L : ℕ) : ∃ c > (0 : ℝ), ∀ {C : CubeSystem}, C.L = L →
      ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {ρ : ℓ.RChoice}
        {hρ : ρ.TreatsSmallOld P.toOperationParams} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
        {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s B₃ ϑ εp εb α : ℝ}
        {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G} {Vt : GField G (C.cellNum n)}
        {V : Data G C.toScales} {a : ℝ}, 𝔫.cubeTest.r = r →
      IsInGaugeOfBoxes hρ hL 𝔫 R s B₃ ϑ εp εb α z Vt V a →
      ∀ {U : GField G C.size} {αU : ℝ}, 0 ≤ αU → αU ≤ c →
      (∀ X ∈ ρ.treated, ∀ b ∈ C.bondsWithin n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X),
        C.PlaqLeOnBlocks ℓ.ord_le b U αU) →
      (∀ X ∈ ρ.treated, ∀ b ∈ C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
        (ℓ.treatedBox P.toOperationParams X),
          fieldAverage C.toScales 𝔫.cubeTest.hr n ℓ.ord_le U b.1 b.2 = Vt b.1 b.2) →
      ∃ VΛ : GField G (C.cellNum n),
        (∀ X ∈ ρ.treated, ∃ Y ∈ 𝔫.cubeTest.freeCriticalSet 𝔫.𝔱 n ℓ.ord_le
            ((C.pi n ℓ.ord_le).unionSites X) (ℓ.treatedBox P.toOperationParams X) s Vt,
          (∀ b ∈ entryLines (LatticeSymm.ofSignedPerm (R X)) (ℓ.treatedBoxPoints P X),
            Y b.1 b.2 = fieldAverage C.toScales 𝔫.cubeTest.hr n ℓ.ord_le U b.1 b.2) ∧
          ∀ b ∈ ℓ.treatedBoxBonds P X, VΛ b.1 b.2 = Y b.1 b.2) ∧
        IsRegularData 𝔫.cubeTest.hr (AreSmallOld.chainNewSeq hρ hL) (ℓ.chainNewSupport ρ.treated)
          (ℓ.chainBoxData P.toOperationParams ρ.treated
            (ℓ.chainOldData P.toOperationParams ρ.treated 𝔫.cubeTest.hr V) VΛ) (max a εp) ∧
        ∀ (i : ℕ) (hi : i ≤ C.k) (b : Fin 4 × Site (C.cellNum i)), C.PlaqLeOnBlocks hi b U αU →
          ℓ.matchedBoxData P ρ.treated 𝔫 R s z U.toConfig i b.1 b.2 =
            ℓ.chainBoxData P.toOperationParams ρ.treated (Data.averages 𝔫.cubeTest.hr U) VΛ i
              b.1 b.2 := by
  rcases Nat.eq_zero_or_pos (L / 2) with hL0 | hL0
  · exact ⟨1, one_pos, fun {C} hC ↦ absurd C.three_le_L (by omega)⟩
  obtain ⟨c, hc, H⟩ := exists_fieldAverage_eq_complexAverage hr hL0
  refine ⟨c, hc, fun {C} hC {n ℓ P ρ hρ hL 𝔫 R s B₃ ϑ εp εb α z Vt V a} h𝔫 hz {U αU} h₀ hαc hU
    hUV ↦ ?_⟩
  subst h𝔫
  have hrad : C.blockRadius = L / 2 := by
    have := C.L_eq_two_mul_blockRadius_add_one
    omega
  have hav {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)}
      (hb : C.PlaqLeOnBlocks hi b U αU) : C.complexAverage i hi U.toConfig b.1 b.2 =
        fieldAverage C.toScales 𝔫.cubeTest.hr i hi U b.1 b.2 := (H hrad h₀ hαc hb).symm
  obtain ⟨VΛ, h₁, h₂, h₃⟩ := hz.exists_matchedBoxData_eq hUV fun X hX b hb ↦ hav (hU X hX b hb)
  exact ⟨VΛ, h₁, h₂, fun i hi b hb ↦ h₃ i hi b (hav hb)⟩

end Label

end CoreLean.WilsonLoop
