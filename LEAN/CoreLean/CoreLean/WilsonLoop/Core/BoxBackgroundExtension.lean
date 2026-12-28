module

public import CoreLean.WilsonLoop.Core.BoxBackground
public import CoreLean.WilsonLoop.Core.BoxTests
public import CoreLean.WilsonLoop.Core.CubeTestPlaquettes
public import CoreLean.WilsonLoop.Core.SmallPlaquetteTestCube
/-!
# The background of the box at the fields of the operation

The box test controls the plaquettes of an extension in `X ∖ Ω_n`. A plaquette with a corner
in `Ω_n` misses the treated box, so the test of a single cube controls it on every extension.

## Main definition

`CubeTestParams.ParameterBounds` collects the bounds on the block size and regularity
constant used for both tests. `MinimiserConstants.parameterBounds_cubeTestParams` derives
them from the parameters of `thm:minimiser`.

## Main statements

* `CubeTestParams.exists_extension_of_boxTestFactor_ne_zero` extracts a defined extension
  below the cut-off, without assuming the infimum is attained.
* `CubeTestParams.boxBackground_eq_of_hasBoxBackground`: `V^r_Λ` does not depend on the smallness
  of the critical extensions, among the numbers at which it is defined.
* `Label.IsSmallOld.sdiff_Ω_subset_minimalSeq_Ω` places `X ∖ Ω_n` in the top domain of `X`.
* `Label.IsSmallOld.plaqSmallOn_sdiff_of_plaqTestValue_le` gives the bound `5 ε_n` there.
* `Label.IsSmallOld.plaqDev_le_of_corner_mem_Ω` bounds a plaquette meeting `Ω_n` by `(5/2) ε_n`.
* `box_background` proves `prop:box-background`(i) by applying `prop:box-general`(i).

## Implementation notes

The Core uses `c₁₀ ≤ c₂ / 3` from the proof of `prop:box-general`. Here we apply
`prop:regular-averages`(ii) with the smaller of the test bound and the regularity constant
`a^v_0` of the constraint set. Both bounds apply on the top domain. `ParameterBounds` asks only
the `L`-free bound `a^v_0 ≤ c₂ᵘ = regAvgUniformConst G r` of (ii); at the numbers of
`thm:minimiser` it follows from `a^v_0 ≤ c₂` (`MinimiserConstants.a₀v_le_regAvgSmallConst`, implied
by the Core's `a^v_0 ≤ L⁻² c'₄`) and `c₂ ≤ c₂ᵘ` (`regAvgSmallConst_le_regAvgUniformConst`).

## References

Core, `def:box-background`(i), `prop:box-background`(i), `eq:old-component`,
`def:minimal-sequence`, `def:regular-fields`, `prop:regular-averages`(ii) and
`lem:reduced-regions`(ii).
-/

@[expose] public section

open Finset
open scoped ENNReal

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ}

/-! ### The test of the box -/

namespace CubeTestParams

variable {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {P : CubeTestParams C G}
  {𝔱 : TransportRule G C.toScales} {n : ℕ} {hn : n ≤ C.k} {Z Λ T : Finset (Site C.size)}

/-- **An extension passing the box test** (Core, `prop:box-background`(i)). Nonvanishing puts
the infimum strictly below `2(1 + κ) ε`, so some extension lies strictly below it too. -/
theorem exists_extension_of_boxTestFactor_ne_zero {κ ε : ℝ} (hκ : 0 < κ) (hε : 0 < ε)
    {V : GField G (C.cellNum n)} (h : P.boxTestFactor 𝔱 n hn Z Λ κ ε T V ≠ 0) :
    ∃ W ∈ GField.extensions (C.bondsMeeting n hn Λ) V, P.IsFreeDefined 𝔱 n hn Z W ∧
      C.plaqTestValue n T (P.freeMinimiser 𝔱 n hn Z W) < ENNReal.ofReal (2 * (1 + κ) * ε) := by
  have ht : ENNReal.ofReal (2 * ε) ≠ 0 := by positivity
  have hf := (softChi_div_ne_zero_iff hκ ht ENNReal.ofReal_ne_top).1 h
  rw [← ofReal_softThreshold hκ.le ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (by positivity), mul_left_comm, ← mul_assoc] at hf
  simpa only [boxTest, iInf_lt_iff, exists_prop] using hf

/-! ### The smallness of the critical extensions -/

variable {s s' : ℝ} {h : LatticeSymm (C.cellNum n)} {V : GField G (C.cellNum n)}

/-- The critical `s`-small extensions increase with `s`. -/
theorem freeCriticalSet_mono (hs : s ≤ s') :
    P.freeCriticalSet 𝔱 n hn Z Λ s V ⊆ P.freeCriticalSet 𝔱 n hn Z Λ s' V :=
  fun _ hW ↦ ⟨⟨hW.1.1, hW.1.2.mono hs⟩, hW.2⟩

/-- **The background of the box does not depend on the smallness of the critical extensions** (Core,
`def:box-background`(iii)), among the numbers at which it is defined (`HasBoxBackground`): the
critical extension equal to `1` on `G_r` for the smaller number is one for the larger. -/
theorem boxBackground_eq_of_hasBoxBackground (hs : P.HasBoxBackground 𝔱 n hn Z Λ s h V)
    (hs' : P.HasBoxBackground 𝔱 n hn Z Λ s' h V) :
    P.boxBackground 𝔱 n hn Z Λ s h V = P.boxBackground 𝔱 n hn Z Λ s' h V := by
  wlog hle : s ≤ s' generalizing s s'
  · exact (this hs' hs (le_of_not_ge hle)).symm
  have hW := boxBackground_spec hs
  exact (boxBackground_eq_of_mem hs' ⟨freeCriticalSet_mono hle hW.1, hW.2⟩).symm

end CubeTestParams

/-! ### Parameters of the two tests -/

variable {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]
  {C : CubeSystem} {n : ℕ}

/-- **The block size and regularity bounds for the two tests** (Core,
`prop:box-background`(i)). The bounds on `M_c` put the tested plaquettes in the top domain.
The regularity bound permits `prop:regular-averages`(ii) there. -/
structure CubeTestParams.ParameterBounds (P : CubeTestParams C G) : Prop where
  /-- `M₁ ≤ M_c`. -/
  M₁_le : P.M₁ ≤ C.L ^ P.eMc
  /-- `M_c ≤ M₂`. -/
  eMc_le_eM₂ : P.eMc ≤ C.eM₂
  /-- The regularity constant `a^v_0` is nonnegative. -/
  a₀v_nonneg : 0 ≤ P.a₀v
  /-- The regularity bound is within the range of `prop:regular-averages`(ii), which does not
  depend on `L` (`regAvgUniformConst`). -/
  a₀v_le : P.a₀v ≤ regAvgUniformConst G P.r

/-- **The parameters of the two tests at the numbers of `thm:minimiser`** (Core,
`prop:box-background`(i)). The layer condition gives `M₁ ≤ M_c`. The regularity constant
`a^v_0` is positive and at most `regAvgUniformConst G r`, the `L`-free threshold of
`prop:regular-averages`(ii), since `a^v_0 ≤ c₂` (`MinimiserConstants.a₀v_le_regAvgSmallConst`) and
`c₂ ≤ regAvgUniformConst G r` (`regAvgSmallConst_le_regAvgUniformConst`). -/
theorem MinimiserConstants.parameterBounds_cubeTestParams {r : ℝ} {L : ℕ}
    (K : MinimiserConstants G r L) (hr : G.IsLogRadius r) (hG : G.LieInput)
    {eMc : ℕ} {heMc : eMc ≤ C.mT} (hL : C.L = L) (hMc : K.R₂ * K.M₁ ≤ L ^ eMc)
    (hM₂ : eMc ≤ C.eM₂) : (K.cubeTestParams hr hG C eMc heMc).ParameterBounds := by
  subst L
  exact {
    M₁_le := (Nat.le_mul_of_pos_left _ K.R₂_pos).trans hMc
    eMc_le_eM₂ := hM₂
    a₀v_nonneg := K.a₀v_pos.le
    a₀v_le := K.a₀v_le_regAvgSmallConst.trans
      (regAvgSmallConst_le_regAvgUniformConst G hr.pos.le C.L_pos) }

/-! ### The plaquettes of an extension -/

omit [NeZero N] in
/-- **An extension preserves plaquettes with no corner in the box** (Core,
`prop:box-background`(i)). Both ends of every bond of such a plaquette lie outside `Λ`. -/
theorem plaqDev_eq_of_mem_extensions {G : GaugeGroup N} {S : Scales} {hn : n ≤ S.k}
    {Λ : Finset (Site S.size)} {V W : GField G (S.cellNum n)}
    (he : W ∈ GField.extensions (S.bondsMeeting n hn Λ) V)
    {p : Site (S.cellNum n) × Fin 4 × Fin 4}
    (hd : Disjoint (DomainSeq.plaqCornerSites n hn p) Λ) : plaqDev W p = plaqDev V p := by
  refine plaqDev_congr (eqOnBondsIn_toConfig_iff.2 fun b hb ↦ he b ?_)
  obtain ⟨h₁, h₂⟩ := mem_bondsIn.1 hb
  rw [Scales.mem_bondsMeeting]
  exact not_or.mpr
    ⟨disjoint_left.1 hd (DomainSeq.centre_mem_plaqCornerSites_of_mem hn h₁),
      disjoint_left.1 hd (DomainSeq.centre_mem_plaqCornerSites_of_mem hn h₂)⟩

namespace Label.IsSmallOld

variable {ℓ : Label C n} {Q : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
  (hX : ℓ.IsSmallOld Q X)
include hX

/-- **The part tested by the box lies in the top domain of the minimal sequence of `X`**
(Core, `prop:box-background`(i)). By `eq:old-component` two layers of `𝗋_n` separate
`W_{n-1}^{∼8}` from the complement of `W_{n-1}^{∼10}`. Their width exceeds the depth
`20 M_c a_n` since `M ≥ L² M_c`, `L ≥ 3` and `R_n ≥ 3`. -/
theorem sdiff_Ω_subset_minimalSeq_Ω {eMc M₁ : ℕ} {heMc : eMc ≤ C.mT}
    (hM₁ : M₁ ≤ C.L ^ eMc) (hM₂ : eMc ≤ C.eM₂) (hR : 3 ≤ C.R n) :
    (C.pi n ℓ.ord_le).unionSites X \ ℓ.Ω n ⊆
      (minimalSeq C.toScales eMc M₁ ((C.pi n ℓ.ord_le).unionSites X) heMc n ℓ.ord_le).Ω n := by
  have hd := distGE_oldNbhd (ℓ := ℓ) (X := X) (j := n - 1) (by have := hX.one_le; omega) 8 2
  rw [Nat.sub_add_cancel hX.one_le, ← hX.unionSites_sdiff_Ω_eq_oldNbhd,
    ← hX.unionSites_eq_oldNbhd] at hd
  refine subset_minimalSeq_Ω_of_distGE le_rfl (hd.symm.mono ?_ Subset.rfl Subset.rfl)
  have hL := C.three_le_L
  have hM : C.L ^ eMc * 3 ^ 2 ≤ C.M := by
    calc C.L ^ eMc * 3 ^ 2 ≤ C.L ^ eMc * C.L ^ 2 := by gcongr
      _ ≤ C.M := by
        rw [← pow_add]
        exact Nat.pow_le_pow_right C.L_pos (by have := C.eM₂_add_two_le; omega)
  calc minimalDepth C.toScales eMc M₁ n ≤ 20 * C.L ^ eMc * C.L ^ n :=
        minimalDepth_le_twenty_mul hM₁ n
    _ ≤ 2 * (C.L ^ eMc * 3 ^ 2 * 3 * C.L ^ n) := by
      rw [← mul_assoc, ← mul_assoc, ← mul_assoc]
      exact Nat.mul_le_mul_right _ (by omega)
    _ ≤ 2 * (C.M * C.R n * C.L ^ n) := by gcongr

/-- **The extension has plaquettes at most `5 ε_n` in `X ∖ Ω_n`** (Core,
`prop:box-background`(i), first case). The box test gives `2(1 + κ) ε_n ≤ (5/2) ε_n`
on the fine plaquettes, and `prop:regular-averages`(ii) costs a factor of two. -/
theorem plaqSmallOn_sdiff_of_plaqTestValue_le {P : CubeTestParams C G}
    (hP : P.ParameterBounds) (hR : 3 ≤ C.R n)
    {κ ε : ℝ} (hκ : κ ≤ 1 / 4) (hε : 0 ≤ ε) {𝔱 : TransportRule G C.toScales}
    {V : GField G (C.cellNum n)}
    (hV : P.IsFreeDefined 𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) V)
    (ht : C.plaqTestValue n ((C.pi n ℓ.ord_le).unionSites X \ ℓ.Ω n)
      (P.freeMinimiser 𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) V) ≤
        ENNReal.ofReal (2 * (1 + κ) * ε)) :
    C.PlaqSmallOn n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X \ ℓ.Ω n) (5 * ε) V := by
  have hT := (((C.pi n ℓ.ord_le).isUnion_unionSites X).sdiff
    (ℓ.isUnion_Ω n le_rfl)).of_dvd (C.cells_side_dvd_pi ℓ.ord_le)
  have hα : 2 * (1 + κ) * ε ≤ 5 / 2 * ε := mul_le_mul_of_nonneg_right (by linarith) hε
  refine Scales.plaqSmallOn_iff.2 fun p _ hp ↦ ?_
  rw [show 5 * ε = 2 * (5 / 2 * ε) by ring]
  exact plaqDev_le_two_mul_of_mem_constraintSet (P.freeSeq_Ω_succ ..)
    (CubeTestParams.freeMinimiser_spec hV).1.1 hT
    (subset_inter sdiff_subset (hX.sdiff_Ω_subset_minimalSeq_Ω hP.M₁_le hP.eMc_le_eM₂ hR))
    hP.a₀v_nonneg hP.a₀v_le (by positivity) (ht.trans (ENNReal.ofReal_le_ofReal hα)) hp

/-- **The part of `X` in `Ω_n` is a union of cubes of `𝗋_n`** (Core, `eq:old-component`).
Indeed `X` and `X ∖ Ω_n` are the enlargements of `W_{n-1}` by ten and eight layers. -/
theorem isUnion_r_inter_Ω :
    (C.r n ℓ.ord_le).IsUnion ((C.pi n ℓ.ord_le).unionSites X ∩ ℓ.Ω n) := by
  rw [← sdiff_sdiff_self_left]
  apply hX.isUnion_r.sdiff
  rw [hX.unionSites_sdiff_Ω_eq_oldNbhd]
  refine (isUnion_oldNbhd (by have := hX.one_le; omega) 8).of_dvd (dvd_of_eq ?_)
  rw [CubeSystem.r_side, CubeSystem.r_side, Nat.sub_add_cancel hX.one_le]

/-- **The cube of a corner in `X ∩ Ω_n` is tested** (Core, `prop:box-background`(i)).
Its cube of `𝗋_n` already lies in `Ω_n` before the enlargement by `k` layers. -/
theorem cubeOf_mem_inner_inter_Ω (k : ℕ) {z : Site C.size}
    (hz : z ∈ (C.pi n ℓ.ord_le).unionSites X ∩ ℓ.Ω n) :
    (C.s n ℓ.ord_le).cubeOf z ∈ (C.s n ℓ.ord_le).inner
      ((C.pi n ℓ.ord_le).unionSites X ∩ (C.r n ℓ.ord_le).unionSites
        (Cubes.enlargeIter k ((C.r n ℓ.ord_le).inner (ℓ.Ω n)))) := by
  have hd := C.s_side_dvd_r ℓ.ord_le
  rw [CubeGrid.inner_inter]
  refine mem_inter.2 ⟨CubeGrid.mem_inner.2 ((hX.isUnion_r.of_dvd hd) z (mem_inter.1 hz).1),
    CubeGrid.cubeOf_mem_inner_unionSites hd ?_⟩
  exact CubeGrid.mem_unionSites.2 (Cubes.subset_enlargeIter k _
    (CubeGrid.mem_inner.2 ((hX.isUnion_r_inter_Ω z hz).trans inter_subset_right)))

/-- **A plaquette with a corner in `Ω_n` is at most `(5/2) ε_n` on every extension** (Core,
`prop:box-background`(i), second case). It misses `Λ_X` by `lem:reduced-regions`(ii), and its
corners lie in `□^∼` for the tested cube `□` of that corner. -/
theorem plaqDev_le_of_corner_mem_Ω {P : CubeTestParams C G}
    (hP : P.ParameterBounds) (hR : 7 ≤ C.R n)
    {κ ε : ℝ} (hκ : 0 < κ) (hκ' : κ ≤ 1 / 4) (hε : 0 < ε) {V W : GField G (C.cellNum n)}
    (he : W ∈ GField.extensions (C.bondsMeeting n ℓ.ord_le (ℓ.treatedBox Q X)) V)
    (ht : P.testProduct n ℓ.ord_le κ (ENNReal.ofReal ε)
      ((C.pi n ℓ.ord_le).unionSites X ∩ (C.r n ℓ.ord_le).unionSites
        (Cubes.enlargeIter 4 ((C.r n ℓ.ord_le).inner (ℓ.Ω n)))) V ≠ 0)
    {p : Site (C.cellNum n) × Fin 4 × Fin 4} (hp : p.2.1 ≠ p.2.2)
    {z : Site C.size} (hz : z ∈ DomainSeq.plaqCornerSites n ℓ.ord_le p)
    (hzX : z ∈ (C.pi n ℓ.ord_le).unionSites X ∩ ℓ.Ω n) :
    (plaqDev W p : ℝ) ≤ 5 / 2 * ε := by
  have hd : Disjoint (DomainSeq.plaqCornerSites n ℓ.ord_le p) (ℓ.treatedBox Q X) := by
    refine disjoint_left.2 fun x hx hxΛ ↦ ?_
    have := hX.distGE_treatedBox_Ω x hxΛ z (mem_inter.1 hzX).2
    have hdist := DomainSeq.dinf_le_of_mem_plaqCornerSites hp hx hz
    have hpos := pow_pos C.L_pos n
    have hle := Nat.le_mul_of_pos_left (C.L ^ n) (show 0 < C.M from pow_pos C.L_pos _)
    omega
  rw [plaqDev_eq_of_mem_extensions he hd]
  calc (plaqDev V p : ℝ)
      ≤ 2 * ((1 + κ) * ε) := by
        simpa only [ENNReal.toReal_ofReal hε.le] using
          CubeTestParams.plaqDev_le_of_testProduct_ne_zero hP.M₁_le hP.eMc_le_eM₂ hR
            hκ (by positivity) ENNReal.ofReal_ne_top (.inr ⟨hP.a₀v_nonneg, hP.a₀v_le⟩)
            ht (hX.cubeOf_mem_inner_inter_Ω 4 hzX)
            (C.plaqCornerSites_subset_cubeSupport_cubeOf hp hz)
    _ ≤ 5 / 2 * ε := by rw [← mul_assoc]; gcongr; linarith

end Label.IsSmallOld

/-! ### The background at the fields of the operation -/

/-- **`prop:box-background`(i)** (Core, the background of the box).  Let `c₁₀` and `C₁₄` be the
numbers of `prop:box-general` (`IsBoxGeneralConstants`).  For every small and old component `X`
of a label of order `n`, `κ_s ≤ 1/4`, `R_n ≥ 7`, `ε_n > 0` with `M^{16} ε_n ≤ c₁₀` and
`M^5 R_n ε_n ≤ c₁₀`, at every field `V_n` at which `χ_{n,Λ}` and the test function `χ_n` of the
label on the cubes of `𝗌_n` in `X ∩ Ω_n^{∼4}` do not vanish: `V_n` has an extension `V^e` into `Λ_X`
with plaquettes in `X` of at most `5 ε_n`, at which `U_{n,X}` is defined with
`(a_n/a₀)² |U_{n,X}(V^e)(∂p) - 1| ≤ 2(1 + κ_s) ε_n` in `X \ Ω_n`; and the conclusion of
`prop:box-general`(i) holds with `ε = 5 ε_n`.

The Core assumes `L ≥ 49` from `sec:cluster-expansion` onwards (see `sec:small-field`).
Together with `R_n ≥ L` this gives `R_n ≥ 7`, enough for the three layers between `□^∼` and
the complement of `□^{∼4}` since `20 ≤ 3 R_n` (`cubeSupport_subset_cubeSeq_Ω`). We use
`prop:box-general`(i) through its conclusion `hb.property` at the given constants.
`Ω_n^{∼4}` is formed here with the operations of `𝗋_n`, the grid of `X`.  The parts (ii) (the
decay of the plaquettes of `U^r_0` away from `Λ_X`, with the numbers of `lem:two-minimisers`),
(iii) and (iv) are not stated here (see `box_general`). -/
theorem box_background {r : ℝ}
    (hr : G.IsLogRadius r) (hG : G.LieInput) {L : ℕ}
    (K : MinimiserConstants G r L) (eMc : ℕ)
    (hMc : K.R₂ * K.M₁ ≤ L ^ eMc) {c₉ B₈ c₁₀ C₁₄ : ℝ}
    (hb : K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀ C₁₄) :
    ∀ (C : CubeSystem), C.L = L → ∀ (heMc : eMc ≤ C.mT),
      eMc ≤ C.eM₂ → ∀ (𝔱 : TransportRule G C.toScales) (n : ℕ) (ℓ : Label C n)
      (Q : OperationParams) (X : Finset (C.pi n ℓ.ord_le).Idx), ℓ.IsSmallOld Q X →
      ∀ κ : ℝ, 0 < κ → κ ≤ 1 / 4 → 7 ≤ C.R n → ∀ εn : ℝ, 0 < εn →
      (C.M : ℝ) ^ 16 * εn ≤ c₁₀ → (C.M : ℝ) ^ 5 * C.R n * εn ≤ c₁₀ →
      ∀ V : GField G (C.cellNum n),
      let P := K.cubeTestParams hr hG C eMc heMc
      let XZ := (C.pi n ℓ.ord_le).unionSites X
      P.boxTestFactor 𝔱 n ℓ.ord_le XZ (ℓ.treatedBox Q X) κ εn (XZ \ ℓ.Ω n) V ≠ 0 →
      P.testProduct n ℓ.ord_le κ (ENNReal.ofReal εn) (XZ ∩ (C.r n ℓ.ord_le).unionSites
        (Cubes.enlargeIter 4 ((C.r n ℓ.ord_le).inner (ℓ.Ω n)))) V ≠ 0 →
      (∃ Ve ∈ GField.extensions (C.bondsMeeting n ℓ.ord_le (ℓ.treatedBox Q X)) V,
        C.PlaqSmallOn n ℓ.ord_le XZ (5 * εn) Ve ∧ P.IsFreeDefined 𝔱 n ℓ.ord_le XZ Ve ∧
        C.plaqTestValue n (XZ \ ℓ.Ω n) (P.freeMinimiser 𝔱 n ℓ.ord_le XZ Ve) ≤
          ENNReal.ofReal (2 * (1 + κ) * εn)) ∧
      P.BoxBackgroundProperty 𝔱 n ℓ.ord_le XZ (ℓ.treatedBox Q X) (c₉ * (C.M : ℝ)⁻¹ ^ 10) V
        (5 * B₈ * (C.M : ℝ) ^ 6 * εn) (C₁₄ * (C.M : ℝ) ^ 7 * εn)
        (5 * K.B₃ * B₈ * (C.M : ℝ) ^ 6 * εn) := by
  intro C hL heMc hM₂ 𝔱 n ℓ Q X hX κ hκ hκ' hR εn hε h16 h5 V P XZ hbox htest
  obtain ⟨Ve, he, hdef, ht⟩ := CubeTestParams.exists_extension_of_boxTestFactor_ne_zero hκ hε hbox
  have hP : P.ParameterBounds := K.parameterBounds_cubeTestParams hr hG hL hMc hM₂
  have hVe : C.PlaqSmallOn n ℓ.ord_le XZ (5 * εn) Ve := by
    refine Scales.plaqSmallOn_iff.2 fun p hp hpX ↦ ?_
    by_cases hd : Disjoint (DomainSeq.plaqCornerSites n ℓ.ord_le p) (ℓ.Ω n)
    · have hs := hX.plaqSmallOn_sdiff_of_plaqTestValue_le hP (by omega) hκ' hε.le hdef ht.le
      exact Scales.plaqSmallOn_iff.1 hs p hp (subset_sdiff.2 ⟨hpX, hd⟩)
    · obtain ⟨z, hz, hzΩ⟩ := not_disjoint_iff.1 hd
      exact (hX.plaqDev_le_of_corner_mem_Ω hP hR hκ hκ' hε he htest hp.ne hz
        (mem_inter.2 ⟨hpX hz, hzΩ⟩)).trans (by linarith)
  refine ⟨⟨Ve, he, hVe, hdef, ht.le⟩, ?_⟩
  have H := hb.property C hL heMc hM₂ 𝔱 n ℓ Q X hX (5 * εn) (by positivity)
    (by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left h16 (by norm_num))
    (by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left h5 (by norm_num)) Ve hVe
  obtain ⟨x₀, ℓv, hℓ, hpts⟩ := hX.isFreeDataRegion.exists_pointsIn_eq_box
  convert H.of_mem_extensions hℓ hpts (GField.mem_extensions_comm.1 he) using 1 <;> ring

end CoreLean.WilsonLoop
