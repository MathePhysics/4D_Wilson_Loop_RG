module

public import CoreLean.WilsonLoop.Core.BoxFieldLocality
public import CoreLean.WilsonLoop.Core.BoxWeightSupportBounds
public import CoreLean.WilsonLoop.Core.HistoryRegularOperation

/-!
# The data in a relic region are regular — `prop:history-regular`(i), the relic regions

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, the proof of `prop:history-regular`, "An
operation of an order `n`: the data") bounds the plaquettes of the data in a relic region `(Y, n)`
which an operation forms by comparison with the background `V^r_Λ` of the box `Λ_Y`: the plaquettes
of `V^r_Λ` in `Y` are at most `5 B₈ M⁶ ε_n` by `prop:box-background`(i), and on every bond with an
end in `Λ_Y` the cut-offs of `eq:box-weight` give `‖V(b) - V^r_Λ(b)‖ ≤ (1 + κ_s) M₀ ε_n`, the two
fields being equal on the other bonds.  So the plaquettes of `V` in `Y` are at most
`(5 B₈ M⁶ + 4(1 + κ_s) M₀) ε_n`.

## Main statements

* `CoreLean.WilsonLoop.Label.RChoice.TreatsSmallOld.inter_enlargeIter_Ω_subset_densityTestRegion`:
  the cubes of `Y ∩ Ω_n^{∼4}` are cubes of the test function of the new label.
* `CoreLean.WilsonLoop.HistoryNumbers.RelicTestsPass.plaqSmallOn`: the bound of the plaquettes in a
  relic region.

## Implementation notes

* **The smallness of the box backgrounds.** The tests of a relic region (`def:history`(iii)(c),
  `HistoryNumbers.RelicTestsPass`) read `V^r_Λ` with the number `boxSmallness` of the history, while
  `prop:box-background` is stated at the Core's `c₉ M^{-10}`. The critical extensions for the
  smaller of two numbers are critical extensions for the larger, so where `V^r_Λ` is defined for
  both (`HasBoxBackground`, exactly one critical extension equal to `1` on `G_r`) it is the same
  field (`CubeTestParams.boxBackground_eq_of_hasBoxBackground`). Hence no condition on
  `boxSmallness` is needed.
* **The factors of the test function.**  `prop:box-background` asks that the factors of the cubes of
  `𝗌_n` in `Y ∩ Ω_n^{∼4}`, `Ω_n` the domain of the old label, do not vanish.  They are factors of
  the test function of the new label, whose relic region `(Y, n)` omits the cubes of `Y^{∼-6}` only
  (`Label.RChoice.TreatsSmallOld.inter_enlargeIter_Ω_subset_densityTestRegion`).

## References

* Core, `prop:history-regular`(i) and its proof, `def:history`(iii)(c), `prop:box-background`(i),
  `eq:box-weight`, `def:box-background`(iii), `lem:box-tests`, `lem:logarithm`(iii).
-/

@[expose] public section

open Finset

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {n : ℕ}

/-! ### The relic regions -/

namespace Label.RChoice.TreatsSmallOld

variable {ℓ : Label C n} {ρ : ℓ.RChoice} {P : OperationParams} (hρ : ρ.TreatsSmallOld P)
include hρ

/-- **The cubes of `Y ∩ Ω_n^{∼4}` are cubes of the test function of the new label** (Core, the proof
of `prop:history-regular`: "the cubes of `𝗌_n` in `Y ∩ Ω_n^{∼4}`, with the domain `Ω_n` of the old
label, lie outside `Y^{∼-6}` (the proof of `lem:box-tests`), so that their factors of `χ_n` do not
vanish"), for a treated component `Y`: `Y ∩ Ω_n^{∼4}` misses `W_{n-1}^{∼4} = Y^{∼-6}`. -/
theorem inter_enlargeIter_Ω_subset_densityTestRegion (hLR : 27 < C.L * C.R n)
    {Y : Finset (C.pi n ℓ.ord_le).Idx} (hY : Y ∈ ρ.treated) :
    (C.pi n ℓ.ord_le).unionSites Y ∩ (C.r n ℓ.ord_le).unionSites
      (Cubes.enlargeIter 4 ((C.r n ℓ.ord_le).inner (ℓ.Ω n))) ⊆
        (ℓ.rLabel ρ hLR).densityTestRegion := by
  intro x hx
  obtain ⟨hxY, hxW⟩ := mem_sdiff.1 ((hρ Y hY).inter_enlargeIter_Ω_subset hx)
  have hxZ := ρ.unionSites_subset_region hY hxY
  refine mem_sdiff.2 ⟨?_, fun hxc ↦ hxW ?_⟩
  · rw [rLabel_Ω_of_le ρ hLR le_rfl]
    exact mem_union_right _ hxZ
  · obtain ⟨Y', hY', hxY'⟩ := ρ.exists_mem_shrinkSites_of_mem_relicCores hLR hxZ hxc
    obtain rfl : Y = Y' := by
      by_contra hne
      exact disjoint_left.1 (ρ.disjoint_unionSites hY (mem_sdiff.1 hY').1 hne) hxY
        (CubeGrid.shrinkSites_subset _ _ hxY')
    rwa [← (hρ Y hY).shrinkSites_eq_oldNbhd]

end Label.RChoice.TreatsSmallOld

/-- **The plaquettes of the data in a relic region** (Core, the proof of `prop:history-regular`(i),
"An operation of an order `n`: the data"): let `Y` be a treated component of the second class of an
operation of the order `n`, at whose field `V_n` the tests of `def:history`(iii)(c) pass, and let
the test function of the new label not vanish at `V_n`.  Under the hypotheses of
`prop:box-background` on the numbers, with numbers `c₉`, `B₈`, `c₁₀`, `C₁₄` of `prop:box-general`,
the plaquettes of `V_n` in `Y` are at most `(5 B₈ M⁶ + 4(1 + κ_s) M₀) ε_n`.

The number `boxSmallness` of the history, with which the tests read `V^r_Λ`, is free: the tests ask
that `V^r_Λ` be defined at it, `prop:box-background` gives the same at `c₉ M^{-10}`, and the field
is the same for two numbers at which it is defined
(`CubeTestParams.boxBackground_eq_of_hasBoxBackground`). -/
theorem HistoryNumbers.RelicTestsPass.plaqSmallOn [NeZero N] {H : HistoryNumbers C G} {r : ℝ}
    {hr : G.IsLogRadius r} {hG : G.LieInput} {K : MinimiserConstants G r C.L} {eMc : ℕ}
    {heMc : eMc ≤ C.mT} (hcube : H.cubeTest = K.cubeTestParams hr hG C eMc heMc)
    (hMc : K.R₂ * K.M₁ ≤ C.L ^ eMc) (hM₂ : eMc ≤ C.eM₂) {c₉ B₈ c₁₀ C₁₄ : ℝ}
    (hb : K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀ C₁₄) {ℓ : Label C n} {ρ : ℓ.RChoice}
    (hLR : 27 < C.L * C.R n) (hρ : ρ.TreatsSmallOld (H.op n).toOperationParams) (hn : n ≠ 0)
    (hκ : 0 < H.κs) (hκ' : H.κs ≤ 1 / 4) (hR : 7 ≤ C.R n) (hε : 0 < (H.ε n).toReal)
    (h₁ : (C.M : ℝ) ^ 16 * (H.ε n).toReal ≤ c₁₀)
    (h₂ : (C.M : ℝ) ^ 5 * C.R n * (H.ε n).toReal ≤ c₁₀) {V : GField G (C.cellNum n)}
    (hV : H.labelTest (ℓ.rLabel ρ hLR) V ≠ 0) {Y : Finset (C.pi n ℓ.ord_le).Idx}
    (hY : Y ∈ ρ.treated) (hpass : H.RelicTestsPass ℓ Y V) :
    C.PlaqSmallOn n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites Y)
      ((5 * B₈ * (C.M : ℝ) ^ 6 + 4 * (1 + H.κs) * (H.op n).M₀) * (H.ε n).toReal) V := by
  obtain ⟨hbox, R, -, hsupp⟩ := hpass
  have hYs := hρ Y hY
  -- `V_n` and the field near `Y` agree on the bonds in `Y`
  have hVV' : EqOnBondsIn (n := C.cellNum n)
      ((C.cells n ℓ.ord_le).pointsIn ((C.pi n ℓ.ord_le).unionSites Y)) (ℓ.relicField Y V) V :=
    fun b hb ↦ Label.relicField_of_mem
      (Scales.bondsWithin_subset_bondsMeeting _ (Scales.mem_bondsWithin_iff_mem_bondsIn.2 hb))
  have hloc := hYs.isFreeLocal H.cubeTest H.𝔱
  have hΛ := hYs.bondsMeeting_treatedBox_subset_bondsWithin ℓ.ord_le le_rfl
  -- the tests of `prop:box-background` at `V_n`
  have hbox' : H.cubeTest.boxTestFactor H.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites Y)
      (ℓ.treatedBox (H.op n).toOperationParams Y) H.κs (H.ε n).toReal
      ((C.pi n ℓ.ord_le).unionSites Y \ ℓ.Ω n) V ≠ 0 := by
    rwa [CubeTestParams.boxTestFactor, ← hloc.boxTest_congr fun b hb _ ↦
      hVV' b (Scales.mem_bondsWithin_iff_mem_bondsIn.1 hb)]
  have htest : H.cubeTest.testProduct n ℓ.ord_le H.κs (ENNReal.ofReal (H.ε n).toReal)
      ((C.pi n ℓ.ord_le).unionSites Y ∩ (C.r n ℓ.ord_le).unionSites
        (Cubes.enlargeIter 4 ((C.r n ℓ.ord_le).inner (ℓ.Ω n)))) V ≠ 0 := by
    rw [ENNReal.ofReal_toReal (ENNReal.toReal_pos_iff.1 hε).2.ne, ← H.regionTest_of_ne_zero hn]
    exact H.regionTest_ne_zero_of_inner_subset
      (CubeGrid.inner_mono (hρ.inter_enlargeIter_Ω_subset_densityTestRegion hLR hY))
      (fun _ _ _ _ ↦ rfl) hV
  -- the background of the box
  have hback : H.cubeTest.BoxBackgroundProperty H.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites Y)
      (ℓ.treatedBox (H.op n).toOperationParams Y) (c₉ * (C.M : ℝ)⁻¹ ^ 10) V
      (5 * B₈ * (C.M : ℝ) ^ 6 * (H.ε n).toReal) (C₁₄ * (C.M : ℝ) ^ 7 * (H.ε n).toReal)
      (5 * K.B₃ * B₈ * (C.M : ℝ) ^ 6 * (H.ε n).toReal) := by
    rw [hcube] at hbox' htest ⊢
    exact (box_background hr hG K eMc hMc hb C rfl heMc hM₂ H.𝔱 n ℓ _ Y hYs H.κs hκ hκ' hR _ hε
      h₁ h₂ V hbox' htest).2
  obtain ⟨x₀, ℓv, hℓ, hpts⟩ := hYs.isFreeDataRegion.exists_pointsIn_eq_box
  have hdef : H.cubeTest.HasBoxBackground _ n _ _ _ _ (.ofSignedPerm R) V :=
    hback.hasBoxBackground hℓ hpts R.perm fun μ ↦ decide (R.sign μ = 1)
  have hsmall : C.PlaqSmallOn n _ _ _ (H.cubeTest.boxBackground _ n _ _ _ _ (.ofSignedPerm R) V) :=
    hback.plaqSmallOn R.perm fun μ ↦ decide (R.sign μ = 1)
  rw [← CubeTestParams.boxBackground_eq_of_hasBoxBackground
    ((hloc.hasBoxBackground_congr hVV').1 hsupp.1.hasBoxBackground) hdef,
    ← Scales.plaqSmallOn_congr (hloc.eqOnBondsIn_boxBackground hΛ hVV')] at hsmall
  have := (Scales.plaqSmallOn_congr hVV').1
    (hsupp.plaqSmallOn hκ (mul_pos (H.op n).M₀_pos hε) hsmall)
  exact this.mono (by ring_nf; rfl)

end WilsonLoop

end CoreLean
