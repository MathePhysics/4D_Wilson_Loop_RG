module

public import CoreLean.WilsonLoop.Core.AxialStraightData
public import CoreLean.WilsonLoop.Core.LocalisedFieldSize
public import CoreLean.WilsonLoop.Core.MinimiserSetting
public import CoreLean.WilsonLoop.Core.MovedAverageDeviation
public import CoreLean.WilsonLoop.Core.RegularDataPerturbation
public import CoreLean.WilsonLoop.Core.SmallerSupport
public import CoreLean.WilsonLoop.Core.StepRegionDistance

/-!
# The numbers of the new background on a smaller support — `lem:localised-background`

The numbers `a_∘`, `C_c`, `C_s`, `C_gm`, `C'_3`, `δ₂` of Core `lem:localised-background`
(`Continuum Limit Drafts/BALABAN_CORE.tex`; `LocalisedBackgroundConstants`,
`MinimiserConstants.IsLocalisedBackgroundConstants` in `Core/SmallerSupport.lean`) exist for
every block size `M_c` beyond a bound.

## Main statements

* `CoreLean.WilsonLoop.MinimiserConstants.IsLocalisedBackgroundSetting.mixedData_eqOnLayers`,
  `….mixedData_eq_of_notMem_collarBonds`: the data of `U_Y` are the averages of `U_{n+1}` at the
  bonds of the layers of the new sequence in `Y`, and so off the set `S` of the lemma (`B = 0`
  off `S`).
* `CoreLean.WilsonLoop.MinimiserConstants.exists_mixedData_deviationOnLayersLe`: the data of
  `U_Y` deviate from the averages of `U_{n+1}` by at most `C_s B₃ ε'` on the bonds of the layers
  of `{Ω'_i}` in `Y`, with `C_s` depending on `G`, `r_G` and `L` only (`cor:axial-straight`,
  `exists_bondDeviation_fieldAverage_straightExt_le_of_mem_constraintSet`, with the two
  properties of the lemma, `IsLocalisedBackgroundSetting.centre_mem_Ω_succ_iff`).
* `CoreLean.WilsonLoop.MinimiserConstants.IsLocalisedBackgroundSetting.exists_eqOnLayers_expMul`:
  the function `B` of (i), `𝖣 = e^{iB}𝖵` with `B = 0` off `S`.
* `CoreLean.WilsonLoop.MinimiserConstants.IsMinimalOrbit.exists_isRegularData_mixedData`,
  `CoreLean.WilsonLoop.MinimiserConstants.IsMinimalOrbit.exists_mixedDataRegular`: the data of
  `U_Y` are regular, with a constant `C ε'` and so with `a^v_1`, from the regularity
  of the averages of `U_{n+1}` (`lem:two-minimisers`(i),
  `isRegularData_averages_extend_of_mem_regularFields`), the deviation, and
  `thm:background-field`(iii) (`exists_isRegularData_of_deviationOnLayersLe`).
* `CoreLean.WilsonLoop.MinimiserConstants.IsLocalisedBackgroundSetting.isComparisonSetting`: the
  setting of the lemma is one of `prop:comparison`;
  `….axialMinimiser_mixedData_eq`: part (i), `U_Y` is the move of `U_{n+1}` which the proposition
  gives.
* `IsMinimalOrbit.exists_localisedComparison_of_comparesAt` in the namespace
  `CoreLean.WilsonLoop.MinimiserConstants`: parts (i), (ii) of the lemma, at the rate of numbers at
  which `prop:comparison` holds at the block size and the width of the numbers of `thm:minimiser`.
* `CoreLean.WilsonLoop.MinimiserConstants.IsMinimalOrbit.exists_localisedComparison`: parts (i),
  (ii) of the lemma, since `prop:comparison` holds at the numbers of `thm:minimiser`
  (`MinimiserConstants.hasRestrictionComparison`).
* `CoreLean.WilsonLoop.MinimiserConstants.IsMinimalOrbit.exists_movedAverageLe`:
  `prop:relative-average-order`(vi) in the setting, from the proposition for `fieldAverage`
  (`exists_bondDeviation_fieldAverage_move_le`) and the regularity of `U_{n+1}`
  (`thm:minimiser`(i)).
* `CoreLean.WilsonLoop.MinimiserConstants.IsMinimalOrbit.exists_isLocalisedBackgroundConstants`:
  there are numbers of the lemma which serve every block size `M_c` beyond a bound;
  `IsMinimalOrbit.exists_isLocalisedBackgroundConstants_of_comparesAt`: with the rate of numbers at
  which `prop:comparison` holds.

## References

* Core, `lem:localised-background`, `prop:comparison`, `lem:two-minimisers`, `cor:axial-straight`,
  `lem:gauged-bound`, `prop:relative-average-order`(vi), `thm:minimiser`(i).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator Topology

open Filter Finset _root_.CoreLean.GaugeGroup

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

namespace MinimiserConstants

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {L : ℕ}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}

/-- **The minimal configuration of a sequence and a smaller sequence: a setting of
`prop:comparison`** (Core, `prop:comparison`, `lem:two-minimisers`(i)).  Let `D` and `D'` be
sequences of domains which fit the numbers `K` of `thm:minimiser`, with supports `W` and `Y ⊆ W`,
and `Ω'_j ⊆ Ω_j`; let `V` be data regular with a constant `0 ≤ ε ≤ a^v_1` on `W`.  At numbers `Q`
with `B₃ε ≤ a₀` and `2L²B₃ε ≤ ε_max`, and for `L²B₃ε ≤ c₂`, the minimal configuration for `V` in the
axial gauge is critical in the class `𝔘_W(a₀)`
(`DomainSeq.MinimiserHyp.isCritical_axialMinimiser_of_le`), and its averages on the layers of `D'`
in `Y` are regular with the constant `2L²B₃ε`. -/
theorem IsMinimalOrbit.isComparisonSetting_axialMinimiser (hK : K.IsMinimalOrbit hr hG)
    {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ} [NeZero R] [NeZero R']
    {D : DomainSeq S e he R} {D' : DomainSeq S e' he' R'} (hD : K.Fits D) (hD' : K.Fits D')
    {heM₁ heM₁' : K.eM₁ ≤ S.mT + S.k} (W : D.Support K.eM₁ heM₁ K.R₂)
    (Y : D'.Support K.eM₁ heM₁' K.R₂) (hΩ : ∀ j, D'.Ω j ⊆ D.Ω j) (hYW : Y.sites ⊆ W.sites)
    (𝔱 : TransportRule G S) {V : Data G S} {ε : ℝ} {Q : ComparisonConstants} (hε : 0 ≤ ε)
    (hε₁ : ε ≤ K.a₁v) (h₁ : K.B₃ * ε ≤ Q.a₀)
    (h₂ : (S.L : ℝ) ^ 2 * (K.B₃ * ε) ≤ regAvgSmallConst G r S.L)
    (h₃ : 2 * ((S.L : ℝ) ^ 2 * (K.B₃ * ε)) ≤ Q.εMax) (hV : IsRegularData hr D W.sites V ε) :
    IsComparisonSetting hG hr D W.sites D' Y.sites V
      (axialMinimiser hr D W.sites hG 𝔱 K.a₀v K.a₁v V) Q (2 * ((S.L : ℝ) ^ 2 * (K.B₃ * ε))) where
  two_mul_L_le := hD.two_mul_L_le
  Ω_subset := hΩ
  hasCollar := W.hasCollar hD.two_le_R₂_mul
  W_subset := hYW
  isCritical := (hK.minimiserHyp hD W).isCritical_axialMinimiser_of_le 𝔱 hε hε₁ hV h₁
  ε_nonneg := by
    have := mul_nonneg K.B₃_nonneg hε
    positivity
  ε_le_εMax := h₃
  isRegularData := isRegularData_averages_extend_of_mem_regularFields hr D' hD'.two_mul_L_le
    (Y.hasCollar hD'.two_le_R₂_mul) D hΩ hYW hG
    (mul_nonneg K.B₃_nonneg hε) h₂
    ((hK.minimiserHyp hD W).axialMinimiser_mem_regularFields 𝔱 hε hε₁ hV) 1

namespace IsLocalisedBackgroundSetting

variable {eMc : ℕ} {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} {D : DomainSeq S e he R}
  {heMc : eMc ≤ S.mT} {D' : DomainSeq S eMc heMc 27} {heM₁ : K.eM₁ ≤ S.mT + S.k}
  {W : D.Support K.eM₁ heM₁ K.R₂} {Y : D'.Support K.eM₁ heM₁ K.R₂} {n : ℕ} {hn : n + 1 ≤ S.k}
  {V : Data G S} {V' : GField G (S.cellNum (n + 1))} {Vn : GField G (S.cellNum n)} {ε : ℝ}

/-- The separation `R ≥ 27` of the new sequence is not `0`. -/
theorem neZero (hX : K.IsLocalisedBackgroundSetting hr eMc D D' W Y hn V V' Vn ε) : NeZero R :=
  ⟨by have := hX.twentySeven_le; omega⟩

/-- **The ends of a bond which is not a bond of the new sequence are near the complement of `Y`**
(Core, the proof of `lem:localised-background`, "its ends lie within the distance
`20 M_c a_{n+1} + a_n ≤ 21 M_c a_{n+1}` of the complement of `Y`"): a bond of the layer `i ≤ n + 1`
of `{Ω'_i}` which is not a bond of the layer `i` of the new sequence has an end within
`20 M_c a_{n+1}` of the complement of `Y`, by the first property, and its ends are at the distance
`a_i` of each other. -/
theorem centre_mem_siteNbhd_of_notMem_layerBonds
    (hX : K.IsLocalisedBackgroundSetting hr eMc D D' W Y hn V V' Vn ε) {i : ℕ} (hin : i ≤ n + 1)
    {hi : i ≤ S.k} {c : Fin 4 × Site (S.cellNum i)} (hcL : c ∈ D'.layerBonds i hi)
    (hcD : c ∉ D.layerBonds i hi) {y : Site (S.cellNum i)} (hy : y ∈ bondEnds c) :
    (S.cells i hi).centre y ∈ siteNbhd Y.sitesᶜ (21 * S.L ^ eMc * S.L ^ (n + 1)) := by
  refine siteNbhd_mono subset_rfl ?_ (siteNbhd_siteNbhd_subset _ _ _
    (Scales.centre_mem_siteNbhd_of_mem_bondsMeeting
      (hX.layerBonds_sdiff_subset i hi (mem_sdiff.2 ⟨hcL, hcD⟩)) hy))
  have h₁ : S.L ^ i ≤ S.L ^ (n + 1) := Nat.pow_le_pow_right S.L_pos hin
  have h₂ : S.L ^ (n + 1) ≤ S.L ^ eMc * S.L ^ (n + 1) :=
    Nat.le_mul_of_pos_left _ (pow_pos S.L_pos _)
  rw [mul_assoc, mul_assoc]
  omega

/-- **A bond of a layer `i ≤ n` of `{Ω'_i}` in `Y` does not leave `Ω_{n+1}`** (Core, the remark
after `lem:localised-background`: such a bond "is not a bond of a layer of the new sequence, whose
layers below `n + 1` lie outside `Ω_{n+1}`; so it lies in `S` by the first property, and the second
property excludes it"): in the setting of the lemma, of the two ends of a bond of the layer `i ≤ n`
of `{Ω'_i}` with both ends in `Y`, either both lie in `Ω_{n+1}` or neither does.  If one does, the
bond has an end within `20 M_c a_{n+1}` of the complement of `Y`, and both ends lie within
`20 M_c a_{n+1} + a_i ≤ 21 M_c a_{n+1}` of it and within `a_i < 2 a_{n+1}` of each other. -/
theorem centre_mem_Ω_succ_iff
    (hX : K.IsLocalisedBackgroundSetting hr eMc D D' W Y hn V V' Vn ε) {i : ℕ} (hin : i ≤ n)
    {hi : i ≤ S.k} {c : Fin 4 × Site (S.cellNum i)} (hcL : c ∈ D'.layerBonds i hi)
    (hc : (S.cells i hi).centre c.2 ∈ Y.sites)
    (hc' : (S.cells i hi).centre (c.2 + unit _ c.1) ∈ Y.sites) :
    (S.cells i hi).centre c.2 ∈ D.Ω (n + 1) ↔
      (S.cells i hi).centre (c.2 + unit _ c.1) ∈ D.Ω (n + 1) := by
  by_contra hne
  have hanti : D.Ω (n + 1) ⊆ D.Ω (i + 1) := D.Ω_anti (by omega)
  -- the bond is not a bond of the layer `i` of the new sequence, which does not meet `Ω_{i+1}`
  have hcD : c ∉ D.layerBonds i hi := fun h ↦ by
    obtain ⟨-, h₁, h₂⟩ := D.mem_layerBonds.1 h
    exact hne (iff_of_false (mt (@hanti _) h₁) (mt (@hanti _) h₂))
  -- its ends lie within `a_i` of each other
  have hd : Blocks.dinf ((S.cells i hi).centre c.2) ((S.cells i hi).centre (c.2 + unit _ c.1)) ≤
      S.L ^ (n + 1) :=
    ((S.cells i hi).dinf_centre_add_unit_le c.2 c.1).trans
      (Nat.pow_le_pow_right S.L_pos (by omega))
  have hd' := (Blocks.dinf_comm _ _).trans_le hd
  have hpow : 0 < S.L ^ (n + 1) := pow_pos S.L_pos _
  have hn₁ := hX.centre_mem_siteNbhd_of_notMem_layerBonds (Nat.le_succ_of_le hin) hcL hcD
    (Sym2.mem_mk_left _ _)
  have hn₂ := hX.centre_mem_siteNbhd_of_notMem_layerBonds (Nat.le_succ_of_le hin) hcL hcD
    (Sym2.mem_mk_right _ _)
  -- so the second property puts both ends in `Ω_{n+1}` if one is
  refine hne ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · refine (hX.mem_or_le_dinf _ hc' hn₂).resolve_right fun h' ↦ ?_
    have := (h' _ h).trans hd'
    omega
  · refine (hX.mem_or_le_dinf _ hc hn₁).resolve_right fun h' ↦ ?_
    have := (h' _ h).trans hd
    omega

/-- **The data of `U_Y` are the averages of `U_{n+1}` on the layers of the new sequence** (Core, the
proof of `lem:localised-background`, "the function `B`"): at every bond `c` with both ends in `Y`
of a layer `i` of the new sequence, `𝖣(c) = M^i(U_{n+1})(c)`.  As `Y ⊆ Ω_n` and `Ω_{n+2} = ∅`, `c`
is a bond of the layer `n + 1`, with an end in `Ω_{n+1}`, or of the layer `n`, with no end in
`Ω_{n+1}`.  In the first case both sides are the datum `V_{n+1}(c)`, in the second `V_n(c)`
(`thm:minimiser`(i); `lem:chain-transport`(iii), `fieldAverage_straightExt_self`).  The transport
rule of the axial gauge plays no role. -/
theorem mixedData_eqOnLayers (hK : K.IsMinimalOrbit hr hG)
    (hX : K.IsLocalisedBackgroundSetting hr eMc D D' W Y hn V V' Vn ε) (𝔱 : TransportRule G S) :
    (mixedData S hr (D.Ω (n + 1)) n hn V' Vn).EqOnLayers D Y.sites
      (Data.averages hr (stepBackgroundField hr D W.sites hG 𝔱 K.a₀v K.a₁v V)) := by
  refine ⟨fun i hi c hcL hc hc' ↦ ?_⟩
  have := hX.neZero
  have hU := (hK.minimiserHyp hX.fits W).axialMinimiser_mem_constraintSet 𝔱 hX.ε_nonneg
    hX.ε_le_a₁v hX.isRegularData
  obtain ⟨hcW, hcΩ⟩ := mem_inter.1 (hX.Y_subset hc)
  obtain ⟨hcW', -⟩ := mem_inter.1 (hX.Y_subset hc')
  -- the averages of `U_{n+1}` are the data `V`
  rw [Data.averages_apply_of_le hr _ hi]
  refine Eq.trans ?_ (hU.2 i hi c hcL hcW hcW').symm
  obtain ⟨hcD, hcD₁, hcD₂⟩ := D.mem_layerBonds.1 hcL
  -- the bond lies in the layer `n + 1` or in the layer `n`
  have hin : i ≤ n + 1 := not_lt.1 fun h ↦ D.notMem_layerBonds_of_lt hX.Ω_eq_empty hi h c hcL
  have hni : n ≤ i := not_lt.1 fun h ↦ hcD₁ (D.Ω_anti h hcΩ)
  obtain rfl | rfl : i = n + 1 ∨ i = n := by omega
  · exact ((mixedData_of_mem hi (Scales.mem_bondsMeeting.2 hcD)).trans
      (congrFun₂ (fieldAverage_straightExt_self S hr hi V') c.1 c.2)).trans
      (hX.eqOnLayer_succ c hcL hcW hcW').symm
  · exact ((mixedData_of_notMem hi (mt Scales.mem_bondsMeeting.1 (not_or.2 ⟨hcD₁, hcD₂⟩))).trans
      (congrFun₂ (fieldAverage_straightExt_self S hr hi Vn) c.1 c.2)).trans
      (hX.eqOnLayer c hcL hcW hcW').symm

/-- **`B = 0` off the set `S`** (Core, `lem:localised-background`(i) and its proof, "the function
`B`"): at a bond of a layer of `{Ω'_i}` with both ends in `Y` which has no end within
`20 M_c a_{n+1}` of the complement of `Y` (`DomainSeq.collarBonds`), the data `𝖣` of `U_Y` are the
averages `𝖵` of `U_{n+1}`: by the first property the bond is a bond of the same layer of the new
sequence (`mixedData_eqOnLayers`).  The decay in `d'(y, S)` of part (ii) of the lemma rests on
this. -/
theorem mixedData_eq_of_notMem_collarBonds (hK : K.IsMinimalOrbit hr hG)
    (hX : K.IsLocalisedBackgroundSetting hr eMc D D' W Y hn V V' Vn ε) (𝔱 : TransportRule G S)
    {i : ℕ} {hi : i ≤ S.k} {c : Fin 4 × Site (S.cellNum i)} (hcL : c ∈ D'.layerBonds i hi)
    (hc : (S.cells i hi).centre c.2 ∈ Y.sites)
    (hc' : (S.cells i hi).centre (c.2 + unit _ c.1) ∈ Y.sites)
    (hcS : c ∉ D'.collarBonds Y.sites (20 * S.L ^ eMc * S.L ^ (n + 1)) i hi) :
    mixedData S hr (D.Ω (n + 1)) n hn V' Vn i c.1 c.2 =
      Data.averages hr (stepBackgroundField hr D W.sites hG 𝔱 K.a₀v K.a₁v V) i c.1 c.2 := by
  refine (hX.mixedData_eqOnLayers hK 𝔱).layer i hi c (by_contra fun hcD ↦ hcS ?_) hc hc'
  exact DomainSeq.mem_collarBonds.2
    ⟨hcL, hX.layerBonds_sdiff_subset i hi (mem_sdiff.2 ⟨hcL, hcD⟩)⟩

/-- **The function `B`** (Core, `lem:localised-background`(i) and its proof): if the data `𝖣` of
`U_Y` deviate from the averages `𝖵` of `U_{n+1}` on the layers of `{Ω'_i}` in `Y` by at most
`0 ≤ δ ≤ r_G`, there is a function `B` with values in `𝔤`, `‖B‖_∞ ≤ (π/2) δ`, which vanishes off the
set `S` (`DomainSeq.collarBonds`), such that `𝖣 = e^{iB}𝖵` on these layers
(`Data.DeviationOnLayersLe.exists_eqOnLayers_expMul`, `mixedData_eq_of_notMem_collarBonds`).  The
averages are those of `U_{n+1}` continued off `W` by any field `F`, with the same `B`. -/
theorem exists_eqOnLayers_expMul (hK : K.IsMinimalOrbit hr hG)
    (hX : K.IsLocalisedBackgroundSetting hr eMc D D' W Y hn V V' Vn ε) (𝔱 : TransportRule G S)
    {δ : ℝ} (hδ : 0 ≤ δ) (hδr : δ ≤ r)
    (hdev : (mixedData S hr (D.Ω (n + 1)) n hn V' Vn).DeviationOnLayersLe D' Y.sites
      (Data.averages hr (stepBackgroundField hr D W.sites hG 𝔱 K.a₀v K.a₁v V)) δ) :
    ∃ B : (j : ℕ) → Fin 4 × Site (S.cellNum j) → LieSpace hG,
      (∀ F, (mixedData S hr (D.Ω (n + 1)) n hn V' Vn).EqOnLayers D' Y.sites (Data.expMul hG B
          (Data.averages hr ((axialMinimiser hr D W.sites hG 𝔱 K.a₀v K.a₁v V).extend F)))) ∧
        (∀ j b, ‖LieSpace.val (B j b)‖ ≤ Real.pi / 2 * δ) ∧
        ∀ j (hj : j ≤ S.k), ∀ b, B j b ≠ 0 →
          b ∈ D'.collarBonds Y.sites (20 * S.L ^ eMc * S.L ^ (n + 1)) j hj := by
  classical
  have hlay : D'.ContainsLayerBlocks Y.sites := (hK.minimiserHyp hX.fits' Y).containsLayerBlocks
  obtain ⟨B₀, hB₀, hB₀n⟩ := hdev.exists_eqOnLayers_expMul hr hG hδ hδr
  let P : (j : ℕ) → Fin 4 × Site (S.cellNum j) → Prop := fun j b ↦
    ∃ hj : j ≤ S.k, b ∈ D'.collarBonds Y.sites (20 * S.L ^ eMc * S.L ^ (n + 1)) j hj
  have hB := hB₀.expMul_mask P fun j hj b hb hb₁ hb₂ hPb ↦
    hX.mixedData_eq_of_notMem_collarBonds hK 𝔱 hb hb₁ hb₂ fun h ↦ hPb ⟨hj, h⟩
  refine ⟨fun j b ↦ if P j b then B₀ j b else 0, fun F ↦ ⟨fun j hj b hb hb₁ hb₂ ↦ ?_⟩,
    fun j b ↦ ?_, fun j hj b hBb ↦ ?_⟩
  · -- the averages do not see the continuation off `W`
    rw [hB.layer j hj b hb hb₁ hb₂, Data.expMul_apply, Data.expMul_apply]
    exact congrArg _ ((hlay.averages_extend_eqOnLayers hr (hX.Y_subset.trans inter_subset_left)
      (axialMinimiser hr D W.sites hG 𝔱 K.a₀v K.a₁v V) V.background F).layer j hj b hb hb₁ hb₂)
  · by_cases hPb : P j b
    · simpa only [ite_eq_left hPb] using hB₀n j b
    · simp only [ite_eq_right hPb, map_zero, norm_zero]
      positivity
  · by_contra h
    exact hBb (ite_eq_right fun ⟨_, h'⟩ ↦ h h')

/-- **The setting of the lemma is a setting of `prop:comparison`** (Core, the proof of
`lem:localised-background`), at numbers `Q` with `B₃ε' ≤ a₀` and `2L²B₃ε' ≤ ε_max`, for
`L²B₃ε' ≤ c₂` (`IsMinimalOrbit.isComparisonSetting_axialMinimiser`). -/
theorem isComparisonSetting [NeZero R] (hK : K.IsMinimalOrbit hr hG)
    (hX : K.IsLocalisedBackgroundSetting hr eMc D D' W Y hn V V' Vn ε) (𝔱 : TransportRule G S)
    {Q : ComparisonConstants} (h₁ : K.B₃ * ε ≤ Q.a₀)
    (h₂ : (S.L : ℝ) ^ 2 * (K.B₃ * ε) ≤ regAvgSmallConst G r S.L)
    (h₃ : 2 * ((S.L : ℝ) ^ 2 * (K.B₃ * ε)) ≤ Q.εMax) :
    IsComparisonSetting hG hr D W.sites D' Y.sites V
      (axialMinimiser hr D W.sites hG 𝔱 K.a₀v K.a₁v V) Q (2 * ((S.L : ℝ) ^ 2 * (K.B₃ * ε))) :=
  hK.isComparisonSetting_axialMinimiser hX.fits hX.fits' W Y hX.Ω_subset
    (hX.Y_subset.trans inter_subset_left) 𝔱 hX.ε_nonneg hX.ε_le_a₁v h₁ h₂ h₃ hX.isRegularData

/-- **`lem:localised-background`(i)** (Core): if `(𝓗', w)` is the move of `U_{n+1}` to the minimal
configuration of `{Ω'_i}` for the data `e^{iB}𝖵` in its axial gauge, which `prop:comparison` gives
(`IsComparisonMove`), and these are the data `𝖣` of `U_Y`, regular with a constant
`0 ≤ ε₁ ≤ a^v_1`, `B₃ε₁ ≤ a₀`, then `U_Y = (e^{ia₀𝓗'}U_{n+1})^w` on the bonds of `Y`: `U_{n+1}` is
in the axial gauge of `{Ω'_i}` (`DomainSeq.IsAxialGauge.of_Ω_subset`), so that the moved field is
the minimiser in the axial gauge (`IsComparisonMove.axialMinimiser_eq`). -/
theorem axialMinimiser_mixedData_eq [NeZero R] (hK : K.IsMinimalOrbit hr hG)
    (hX : K.IsLocalisedBackgroundSetting hr eMc D D' W Y hn V V' Vn ε) {a₀ δ C C' : ℝ}
    {B : (j : ℕ) → Fin 4 × Site (S.cellNum j) → LieSpace hG} {H : Form1 N S.size}
    {hH : ∀ μ x, H μ x ∈ G.lie} {w : Site S.size → G.carrier}
    (hmove : IsComparisonMove hr hG D' Y.sites ((axialMinimiser hr D W.sites hG
      (TransportRule.mean S hr hG) K.a₀v K.a₁v V).extend 1) a₀ δ C C' B H hH w)
    (hB : (mixedData S hr (D.Ω (n + 1)) n hn V' Vn).EqOnLayers D' Y.sites (Data.expMul hG B
      (Data.averages hr ((axialMinimiser hr D W.sites hG
        (TransportRule.mean S hr hG) K.a₀v K.a₁v V).extend 1)))) {ε₁ : ℝ} (hε₁₀ : 0 ≤ ε₁)
    (hε₁ : ε₁ ≤ K.a₁v) (ha₀ : K.B₃ * ε₁ ≤ a₀)
    (hreg : IsRegularData hr D' Y.sites (mixedData S hr (D.Ω (n + 1)) n hn V' Vn) ε₁) :
    axialMinimiser hr D' Y.sites hG (TransportRule.mean S hr hG) K.a₀v K.a₁v
        (mixedData S hr (D.Ω (n + 1)) n hn V' Vn) =
      SupportField.restrict Y.sites ((stepBackgroundField hr D W.sites hG
        (TransportRule.mean S hr hG) K.a₀v K.a₁v V).spacingMove hH w) := by
  have hMW := hK.minimiserHyp hX.fits W
  have hMY := hK.minimiserHyp hX.fits' Y
  have hYc : D'.HasCollar Y.sites := Y.hasCollar hX.fits'.two_le_R₂_mul
  -- `U_{n+1}` is in the axial gauge of `{Ω'_i}`
  have hext : ∀ b ∈ bondsIn W.sites, (axialMinimiser hr D W.sites hG (TransportRule.mean S hr hG)
      K.a₀v K.a₁v V).extend 1 b.1 b.2 = stepBackgroundField hr D W.sites hG
        (TransportRule.mean S hr hG) K.a₀v K.a₁v V b.1 b.2 :=
    fun b hb ↦ SupportField.extend_congr _ _ _ hb
  have hax := ((DomainSeq.isAxialGauge_congr W.Ω_one_subset hext).2
    (hMW.isAxialGaugeOn_axialMinimiser _
      (hX.isRegularData.mono hX.ε_le_a₁v))).of_Ω_subset hX.Ω_subset
  -- the minimiser depends on the data on the layers only
  have hiff : ∀ {ε₁ : ℝ}, IsRegularData hr D' Y.sites (mixedData S hr (D.Ω (n + 1)) n hn V' Vn) ε₁ ↔
      IsRegularData hr D' Y.sites (Data.expMul hG B (Data.averages hr ((axialMinimiser hr D W.sites
        hG (TransportRule.mean S hr hG) K.a₀v K.a₁v V).extend 1))) ε₁ :=
    hB.isRegularData_iff hX.fits'.two_mul_L_le hYc
  rw [axialMinimiser_congr_of_fieldsWithData_eq hiff
    (hMY.containsLayerBlocks.fieldsWithData_congr hB)
    (DomainSeq.isAxialGaugeOn_congr_of_Ω_one_subset Y.Ω_one_subset _ _),
    hmove.axialMinimiser_eq hax hMY hε₁₀ hε₁ (hiff.1 hreg) ha₀]
  exact GField.restrict_spacingMove_congr
    (fun b hb ↦ hext b (bondsIn_mono (hX.Y_subset.trans inter_subset_left) hb)) hH w

end IsLocalisedBackgroundSetting

/-- **The data of `U_Y` are near the averages of `U_{n+1}`** (Core, the proof of
`lem:localised-background`, "the function `B`", by `cor:axial-straight`): for a compact group there
are numbers `C_s ≥ 1` and `c > 0`, depending on `G`, `r_G` and `L` only, such that for all numbers
`K` at which `thm:minimiser` holds, in every setting of the lemma
(`IsLocalisedBackgroundSetting`) with `B₃ ε' ≤ c`, the data of `U_Y` (`mixedData`) deviate from
the averages `𝖵_i = M^i(U_{n+1})` of the minimal configuration `U_{n+1}` of the new sequence on `W`
in the axial gauge of the mean transports (`stepBackgroundField`) by at most `C_s B₃ ε'`, at every
bond of a layer of `{Ω'_i}` with both ends in `Y` (`Data.DeviationOnLayersLe`).  With
`lem:logarithm`(ii), (iii) this is the Core's `𝖣 = e^{iB}𝖵` with `‖B‖_∞ ≤ 2 C_s B₃ ε'`.

The Core's proof.  Let `c` be a bond of the layer `i` of `{Ω'_i}` with both ends in
`Y ⊆ W ∩ Ω_n`; `i ≤ n + 1` as `Ω_{n+2} = ∅`.
* `i = n + 1`: `c` has an end in `Ω'_{n+1} ⊆ Ω_{n+1}`, so it is a bond of the layer `n + 1` of the
  new sequence, and the deviation is `0`
  (`IsLocalisedBackgroundSetting.mixedData_eqOnLayers`).
* `i ≤ n`: the ends lie both in `Ω_{n+1}` or both off it
  (`IsLocalisedBackgroundSetting.centre_mem_Ω_succ_iff`, by the two properties of the lemma), that
  is, both in the layer `Ω_j \ Ω_{j+1}` with `j = n + 1` or both in that with `j = n`, and the
  datum of `U_Y` at `c` is `M^i(Q^{s*}_j V_j)(c)`.  There `U_{n+1}` is in the axial gauge of the
  blocks of `T^{(j)}` (`def:axial-gauge`) with plaquettes at most `B₃ ε' (a₀/a_j)²`, and
  `M^j(U_{n+1}) = V_j`; `cor:axial-straight`
  (`exists_bondDeviation_fieldAverage_straightExt_le_of_mem_constraintSet`, with the rule `m`)
  bounds the deviation by `C_s B₃ ε'`.  For the bonds of the layer `n` of the new sequence the Core
  has the deviation `0`, by the same lemma, which is not needed here.

At a bond with one end in `Ω_{n+1}` and the other off it the Core multiplies the datum of `U_Y` by
a mean transport of `V_n`, and `mixedData` carries no such factor.  On the layer `n + 1` the
factor is `1`, and under the two properties of the lemma no bond of a layer `≤ n` has one end in
`Ω_{n+1}` and the other off it; so `mixedData` are the Core's data here. -/
theorem exists_mixedData_deviationOnLayersLe (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∃ Cs : ℝ, 1 ≤ Cs ∧ ∃ c : ℝ, 0 < c ∧ ∀ K : MinimiserConstants G r L, K.IsMinimalOrbit hr hG →
      ∀ (eMc : ℕ) ⦃S : Scales⦄ ⦃e : ℕ⦄ ⦃he : e ≤ S.mT⦄
      ⦃R : ℕ⦄ ⦃D : DomainSeq S e he R⦄ ⦃heMc : eMc ≤ S.mT⦄ ⦃D' : DomainSeq S eMc heMc 27⦄
      ⦃heM₁ : K.eM₁ ≤ S.mT + S.k⦄
      ⦃W : D.Support K.eM₁ heM₁ K.R₂⦄ ⦃Y : D'.Support K.eM₁ heM₁ K.R₂⦄ ⦃n : ℕ⦄
      ⦃hn : n + 1 ≤ S.k⦄ ⦃V : Data G S⦄ ⦃V' : GField G (S.cellNum (n + 1))⦄
      ⦃Vn : GField G (S.cellNum n)⦄ ⦃ε : ℝ⦄,
      K.IsLocalisedBackgroundSetting hr eMc D D' W Y hn V V' Vn ε → K.B₃ * ε ≤ c →
      (mixedData S hr (D.Ω (n + 1)) n hn V' Vn).DeviationOnLayersLe D' Y.sites
        (Data.averages hr (stepBackgroundField hr D W.sites hG (TransportRule.mean S hr hG)
          K.a₀v K.a₁v V))
        (Cs * (K.B₃ * ε)) := by
  obtain ⟨Cs, hCs, cs, hcs, H⟩ :=
    exists_bondDeviation_fieldAverage_straightExt_le_of_mem_constraintSet hr hG
  refine ⟨Cs, hCs, cs, hcs, fun K hK eMc S e he R D heMc D' heM₁ W Y n hn V V' Vn ε hX hε ↦ ?_⟩
  intro i hi c hcL hc hc'
  have := hX.neZero
  have hδ : 0 ≤ K.B₃ * ε := mul_nonneg K.B₃_nonneg hX.ε_nonneg
  -- the minimal configuration `U_{n+1}` of the new sequence
  obtain ⟨U, hUe⟩ : ∃ U, axialMinimiser hr D W.sites hG (TransportRule.mean S hr hG) K.a₀v K.a₁v V =
    U := ⟨_, rfl⟩
  have hM := hK.minimiserHyp hX.fits W
  have hU : U ∈ constraintSet hr D W.sites hG (K.B₃ * ε) V := hUe ▸
    hM.axialMinimiser_mem_constraintSet _ hX.ε_nonneg hX.ε_le_a₁v hX.isRegularData
  have hax : D.IsAxialGaugeOn W.sites (TransportRule.mean S hr hG) hr V U :=
    hUe ▸ hM.isAxialGaugeOn_axialMinimiser _ (hX.isRegularData.mono hX.ε_le_a₁v)
  have hV : Data.averages hr (stepBackgroundField hr D W.sites hG (TransportRule.mean S hr hG)
      K.a₀v K.a₁v V) i = fieldAverage S hr i hi (U.extend V.background) := by
    rw [stepBackgroundField, hUe, Data.averages_apply_of_le]
  have key := H .mean D W.Ω_one_subset hδ hε U hU hax
  rw [hV, bondDeviation_comm]
  -- the two ends of the bond
  obtain ⟨hcW, hcΩ⟩ := mem_inter.1 (hX.Y_subset hc)
  obtain ⟨hcW', hcΩ'⟩ := mem_inter.1 (hX.Y_subset hc')
  obtain ⟨hcD, hcD₁, hcD₂⟩ := D'.mem_layerBonds.1 hcL
  have hin : i ≤ n + 1 := by
    by_contra h
    exact D'.notMem_layerBonds_of_lt (subset_empty.1 (hX.Ω_eq_empty ▸ hX.Ω_subset (n + 2))) hi
      (not_le.1 h) c hcL
  have hΩ : ∀ x, x ∉ D.Ω (n + 1 + 1) := fun x hx ↦ notMem_empty x (hX.Ω_eq_empty ▸ hx)
  rcases hin.eq_or_lt with rfl | hin
  · -- a bond of the layer `n + 1` of the new sequence: the data agree
    have hcm : c ∈ D.layerBonds (n + 1) hi := D.mem_layerBonds.2
      ⟨hcD.imp (fun h ↦ hX.Ω_subset _ h) fun h ↦ hX.Ω_subset _ h, hΩ _, hΩ _⟩
    have h := (hX.mixedData_eqOnLayers hK (TransportRule.mean S hr hG)).layer _ hi c hcm hc hc'
    rw [hV] at h
    rw [bondDeviation_congr h.symm rfl, bondDeviation_self]
    exact zero_le
  have hiff := hX.centre_mem_Ω_succ_iff (Nat.le_of_lt_succ hin) hcL hc hc'
  by_cases h₁ : (S.cells i hi).centre c.2 ∈ D.Ω (n + 1)
  · -- both ends in `Ω_{n+1}`: the corollary with `j = n + 1`
    exact (bondDeviation_congr rfl (mixedData_of_mem hi
      (Scales.mem_bondsMeeting.2 (Or.inl h₁)))).trans_le
      (key hn hX.eqOnLayer_succ hin.le c (mem_inter.2 ⟨hcW, mem_sdiff.2 ⟨h₁, hΩ _⟩⟩)
        (mem_inter.2 ⟨hcW', mem_sdiff.2 ⟨hiff.1 h₁, hΩ _⟩⟩))
  · -- both ends off `Ω_{n+1}`: the corollary with `j = n`
    have h₂ := mt hiff.2 h₁
    exact (bondDeviation_congr rfl (mixedData_of_notMem hi
      (mt Scales.mem_bondsMeeting.1 (not_or.2 ⟨h₁, h₂⟩)))).trans_le
      (key (Nat.le_of_succ_le hn) hX.eqOnLayer (Nat.le_of_lt_succ hin) c
        (mem_inter.2 ⟨hcW, mem_sdiff.2 ⟨hcΩ, h₁⟩⟩) (mem_inter.2 ⟨hcW', mem_sdiff.2 ⟨hcΩ', h₂⟩⟩))

/-- **The data of `U_Y` are regular with a constant proportional to `ε'`** (Core, the proof of
`lem:localised-background`): for a compact connected group and numbers `K` at which `thm:minimiser`
holds there are numbers `a > 0` and `C > 0` such that, for every block size `M_c = L^{eMc}`, in
every setting of the lemma with `ε' ≤ a`, the data of `U_Y` are regular on `Y` with the constant
`C ε'`.

*The averages of `U_{n+1}`*: `U_{n+1} ∈ 𝔘_W(B₃ ε')` (`thm:minimiser`(i)), so its averages `𝖵` on
the layers of `{Ω'_i}` are regular on `Y` with the constant `2 L² B₃ ε'`, for `L² B₃ ε' ≤ c₂`
(`lem:two-minimisers`(i), `isRegularData_averages_extend_of_mem_regularFields`).  *The function
`B`*: the data `𝖣` of `U_Y` deviate from `𝖵` by at most `C_s B₃ ε'` on the bonds of the layers of
`{Ω'_i}` in `Y` (`cor:axial-straight` with the two properties of the lemma,
`exists_mixedData_deviationOnLayersLe`).  *The regularity*: with `ε_♯ = (2 L² + C_s) B₃ ε'`, the
data `𝖣` are regular with the constant `C ε_♯` (`thm:background-field`(iii),
`exists_isRegularData_of_deviationOnLayersLe`).

The threshold is the least of `c₂ / (L² B₃)`, `c / B₃` and `c' / ((2L² + C_s) B₃)`, with the numbers
`c`, `C_s` of the deviation and `c'` of `thm:background-field`(iii).  It does not depend on `M_c`:
the Core passes through the largest constant `ε_⋆ = a^v_1 R₂ M₁ / (40 M_c C'_d)` of
`thm:background-field` for the sequences with the block size `M_c`, which the regularity of the
moved data on a support does not need. -/
theorem IsMinimalOrbit.exists_isRegularData_mixedData [ConnectedSpace G.carrier]
    (hK : K.IsMinimalOrbit hr hG) :
    ∃ a C : ℝ, 0 < a ∧ 0 < C ∧ ∀ (eMc : ℕ) ⦃S : Scales⦄ ⦃e : ℕ⦄ ⦃he : e ≤ S.mT⦄ ⦃R : ℕ⦄
      ⦃D : DomainSeq S e he R⦄ ⦃heMc : eMc ≤ S.mT⦄ ⦃D' : DomainSeq S eMc heMc 27⦄
      ⦃heM₁ : K.eM₁ ≤ S.mT + S.k⦄ ⦃W : D.Support K.eM₁ heM₁ K.R₂⦄ ⦃Y : D'.Support K.eM₁ heM₁ K.R₂⦄
      ⦃n : ℕ⦄ ⦃hn : n + 1 ≤ S.k⦄ ⦃V : Data G S⦄ ⦃V' : GField G (S.cellNum (n + 1))⦄
      ⦃Vn : GField G (S.cellNum n)⦄ ⦃ε : ℝ⦄,
      K.IsLocalisedBackgroundSetting hr eMc D D' W Y hn V V' Vn ε → ε ≤ a →
      IsRegularData hr D' Y.sites (mixedData S hr (D.Ω (n + 1)) n hn V' Vn) (C * ε) := by
  obtain ⟨Cs, hCs, cs, hcs, hdev⟩ := exists_mixedData_deviationOnLayersLe hr hG L
  obtain ⟨cA, CA, hcA, hCA, hA⟩ := exists_isRegularData_of_deviationOnLayersLe hr hG L
  have hL : (0 : ℝ) < L := by exact_mod_cast K.L_pos
  have hB : 0 < K.B₃ := K.B₃_pos
  have hc₂ := regAvgSmallConst_pos G hr.pos K.L_pos
  set κ : ℝ := (2 * (L : ℝ) ^ 2 + Cs) * K.B₃ with hκ
  have hκ₀ : 0 < κ := by positivity
  refine ⟨min (min (regAvgSmallConst G r L / ((L : ℝ) ^ 2 * K.B₃)) (cs / K.B₃))
    (cA / κ), CA * κ, lt_min (lt_min (by positivity) (by positivity)) (by positivity),
    by positivity, ?_⟩
  intro eMc S e he R D heMc D' heM₁ W Y n hn V V' Vn ε hX hε
  have := hX.neZero
  obtain rfl : S.L = L := hX.fits.L_eq
  have hε₀ := hX.ε_nonneg
  have h₁ : (S.L : ℝ) ^ 2 * (K.B₃ * ε) ≤ regAvgSmallConst G r S.L := by
    have := hε.trans ((min_le_left _ _).trans (min_le_left _ _))
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have h₂ : K.B₃ * ε ≤ cs := by
    have := hε.trans ((min_le_left _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ hB] at this
    linarith
  have h₃ : κ * ε ≤ cA := by
    have := hε.trans (min_le_right _ _)
    rw [le_div_iff₀ hκ₀] at this
    linarith
  have hBε : 0 ≤ K.B₃ * ε := mul_nonneg hB.le hε₀
  have hκ₁ : 2 * ((S.L : ℝ) ^ 2 * (K.B₃ * ε)) ≤ κ * ε := by
    rw [hκ]; nlinarith
  have hκ₂ : Cs * (K.B₃ * ε) ≤ κ * ε := by
    rw [hκ]; nlinarith [mul_nonneg (sq_nonneg (S.L : ℝ)) hBε]
  have hreg := (hK.minimiserHyp hX.fits W).axialMinimiser_mem_regularFields
    (TransportRule.mean S hr hG) hε₀ hX.ε_le_a₁v hX.isRegularData
  have hV₀ : IsRegularData hr D' Y.sites (Data.averages hr (stepBackgroundField hr D W.sites hG
      (TransportRule.mean S hr hG) K.a₀v K.a₁v V)) (2 * ((S.L : ℝ) ^ 2 * (K.B₃ * ε))) :=
    isRegularData_averages_extend_of_mem_regularFields hr D' hX.fits'.two_mul_L_le
      (Y.hasCollar hX.fits'.two_le_R₂_mul) D hX.Ω_subset
      (hX.Y_subset.trans inter_subset_left) hG hBε h₁ hreg V.background
  have hR₂ : 5 < K.R₂ := by
    have := K.twentyOne_mul_le_R₂
    have := K.one_lt_L
    omega
  exact (hA rfl D' hX.fits'.two_mul_L_le Y (le_trans (by omega) K.two_le_eM₁) hR₂
    (mul_nonneg hκ₀.le hε₀) h₃ (hV₀.mono hκ₁) ((hdev K hK eMc hX h₂).mono hκ₂ subset_rfl)).mono
      (mul_assoc _ _ _).ge

/-- **The data of `U_Y` are regular** (Core, the proof of `lem:localised-background`): for a
compact connected group and numbers `K` at which `thm:minimiser` holds, there is a threshold
`a_∘ > 0` such that for every block size `M_c = L^{eMc}`, in every setting of the lemma below the
threshold, the data of `U_Y` are regular with `a^v_1` (`MixedDataRegular`: `U_Y` is the minimal
configuration of `thm:minimiser`).  The threshold is the least of that of
`exists_isRegularData_mixedData` and `a^v_1 / C`. -/
theorem IsMinimalOrbit.exists_mixedDataRegular [ConnectedSpace G.carrier]
    (hK : K.IsMinimalOrbit hr hG) :
    ∃ a : ℝ, 0 < a ∧ ∀ eMc : ℕ, K.MixedDataRegular hr eMc a := by
  obtain ⟨a, C, ha, hC, h⟩ := hK.exists_isRegularData_mixedData
  refine ⟨min a (K.a₁v / C), lt_min ha (div_pos K.a₁v_pos hC), ?_⟩
  exact fun eMc S e he R D heMc D' heM₁ W Y n hn V V' Vn ε hX hε ↦
    (h eMc hX (hε.trans (min_le_left _ _))).mono
      ((le_div_iff₀' hC).1 (hε.trans (min_le_right _ _)))

/-- A multiple `c ε` is below a positive bound for small `ε > 0`. -/
private theorem eventually_mul_le (c : ℝ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), c * ε ≤ b := by
  have h : Tendsto (fun ε : ℝ ↦ c * ε) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds (by simpa using (continuous_const_mul c).tendsto 0)
  exact h.eventually_le_const hb

/-- **`lem:localised-background`(i), (ii) from `prop:comparison`** (Core): for a compact connected
group and numbers `K` at which `thm:minimiser` holds, if `prop:comparison` holds at numbers `Q`, the
block size `M₁` and the width `R₂` of `K` (`ComparisonConstants.ComparesAt`), there are numbers of
the lemma with the rate `δ₂` of `Q` at which parts (i), (ii) hold, with the rule `m` of the mean
transports, for every block size `M_c` beyond a bound (`LocalisedComparison`).

The Core's proof.  The setting of the lemma is one of the proposition, for small `ε'`
(`IsLocalisedBackgroundSetting.isComparisonSetting`).  The data of `U_Y` are `𝖣 = e^{iB}𝖵` with
`B = 0` off `S` and `‖B‖_∞ ≤ (π/2) C_s B₃ ε' ≤ 2 C_s B₃ ε'`
(`IsLocalisedBackgroundSetting.exists_eqOnLayers_expMul`).
*(i)*: `IsLocalisedBackgroundSetting.axialMinimiser_mixedData_eq` for the move `(𝓗', w)` of the
proposition, and `IsComparisonMove.comparisonFieldSize_le_of_rowDistGE`.
*(ii)*: `IsComparisonMove.localisedFieldSize_le` and
`IsComparisonMove.norm_gauge_sub_one_le_of_rowDistGE`.  The condition `R'M_c ≥ ϱ` of the comparison
is the bound of `M_c`. -/
theorem IsMinimalOrbit.exists_localisedComparison_of_comparesAt
    [ConnectedSpace G.carrier] (hK : K.IsMinimalOrbit hr hG) {Q : ComparisonConstants}
    (hQ : Q.ComparesAt hG hr L K.eM₁ K.R₂) :
    ∃ (Q' : LocalisedBackgroundConstants) (eMc₀ : ℕ), Q'.δ₂ = Q.δ₂ ∧ ∀ eMc : ℕ, eMc₀ ≤ eMc →
      K.LocalisedComparison hr hG eMc Q' := by
  have hL := K.one_lt_L
  have hR₂ := K.twentyOne_mul_le_R₂
  obtain ⟨ϱ, C, hC, hcomp⟩ := hQ.exists_isComparisonMove (by omega)
  obtain ⟨Cs, hCs, cs, hcs, hdev⟩ := exists_mixedData_deviationOnLayersLe hr hG L
  obtain ⟨aR, CR, haR, hCR, hreg⟩ := hK.exists_isRegularData_mixedData
  have hB₃ := K.B₃_pos
  -- the threshold
  have hsmall : ∀ᶠ a in 𝓝[>] (0 : ℝ), 0 < a ∧ a ≤ aR ∧ K.B₃ * a ≤ Q.a₀ ∧
      L ^ 2 * K.B₃ * a ≤ regAvgSmallConst G r L ∧ 2 * L ^ 2 * K.B₃ * a ≤ Q.εMax ∧
      K.B₃ * a ≤ cs ∧ Cs * K.B₃ * a ≤ r ∧ 2 * Cs * K.B₃ * a ≤ Q.ρ ∧ CR * a ≤ K.a₁v ∧
      K.B₃ * CR * a ≤ Q.a₀ := by
    filter_upwards [self_mem_nhdsWithin, eventually_mul_le 1 haR, eventually_mul_le _ Q.a₀_pos,
      eventually_mul_le _ (regAvgSmallConst_pos G hr.pos (zero_lt_one.trans hL)),
      eventually_mul_le _ Q.εMax_pos, eventually_mul_le _ hcs, eventually_mul_le _ hr.pos,
      eventually_mul_le _ Q.ρ_pos, eventually_mul_le _ K.a₁v_pos, eventually_mul_le _ Q.a₀_pos]
      with a h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉
    exact ⟨h₀, by simpa using h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩
  obtain ⟨a, ha, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩ := hsmall.exists
  -- the block size
  obtain ⟨eMc₀, heMc₀⟩ : ∃ m : ℕ, ϱ ≤ (27 * L ^ m : ℕ) := by
    obtain ⟨m, hm⟩ := exists_nat_ge ϱ
    refine ⟨m, hm.trans ?_⟩
    exact_mod_cast (Nat.lt_pow_self hL).le.trans (Nat.le_mul_of_pos_left _ (by omega))
  refine ⟨⟨a, 51 * Real.exp (4 * Q.δ₂) * C / 2, Cs, Q.Ctm, 0, Q.δ₂, ha, by positivity,
    hCs, Q.Ctm_pos.le, le_rfl, Q.δ₂_pos⟩, eMc₀, rfl, fun eMc heMc' ↦ ?_⟩
  intro S e he R _ D heMc D' heM₁ W Y n hn V V' Vn ε 𝔱 h𝔱 hX hε
  subst h𝔱
  obtain rfl : S.L = L := hX.fits.L_eq
  -- the conditions on `a` hold for the smaller `ε`
  have hle : ∀ {c b : ℝ}, 0 ≤ c → c * a ≤ b → c * ε ≤ b := fun hc hb ↦
    (mul_le_mul_of_nonneg_left hε hc).trans hb
  replace h₂ := hle (by positivity) h₂
  replace h₃ := hle (by positivity) h₃
  replace h₄ := hle (by positivity) h₄
  replace h₅ := hle (by positivity) h₅
  replace h₆ := hle (by positivity) h₆
  replace h₇ := hle (by positivity) h₇
  replace h₈ := hle (by positivity) h₈
  replace h₉ := hle (by positivity) h₉
  have hBε : 0 ≤ K.B₃ * ε := mul_nonneg hB₃.le hX.ε_nonneg
  -- the function `B`
  obtain ⟨B, hBeq, hBn, hBS⟩ := hX.exists_eqOnLayers_expMul hK (TransportRule.mean S hr hG)
    (by positivity) (by linarith) (hdev K hK eMc hX h₅)
  replace hBn : ∀ j b, ‖LieSpace.val (B j b)‖ ≤ 2 * Cs * (K.B₃ * ε) := fun j b ↦ by
    have : 0 ≤ Cs * (K.B₃ * ε) := by positivity
    nlinarith [hBn j b, Real.pi_le_four]
  -- the move
  have hϱ : ϱ ≤ ((27 * S.L ^ eMc : ℕ) : ℝ) := heMc₀.trans (by
    exact_mod_cast Nat.mul_le_mul_left _ (Nat.pow_le_pow_right S.L_pos heMc'))
  obtain ⟨H, hH, w, hmove⟩ := hcomp D' hX.fits' heM₁ Y hϱ
    (hX.isComparisonSetting hK (TransportRule.mean S hr hG) h₂ (by linarith) (by linarith))
    fun j b ↦ (hBn j b).trans (by linarith)
  have hYc : D'.HasCollar Y.sites := Y.hasCollar hX.fits'.two_le_R₂_mul
  have hRM : 3 * S.L ≤ 27 * S.L ^ eMc := le_trans (by omega) hX.fits'.four_mul_L_le
  have hext : ∀ b ∈ bondsIn Y.sites, (axialMinimiser hr D W.sites hG (TransportRule.mean S hr hG)
      K.a₀v K.a₁v V).extend 1 b.1 b.2 = stepBackgroundField hr D W.sites hG
        (TransportRule.mean S hr hG) K.a₀v K.a₁v V b.1 b.2 := fun b hb ↦
    SupportField.extend_congr _ _ _ (bondsIn_mono (hX.Y_subset.trans inter_subset_left) hb)
  refine ⟨H, hH, w, B, hX.axialMinimiser_mixedData_eq hK hmove (hBeq 1)
    (mul_nonneg hCR.le hX.ε_nonneg) h₈ (by linarith) (hreg eMc hX (hε.trans h₁)),
    ⟨fun j hj b _ ↦ hBS j hj b, hBn, hBeq _, fun x d β hx hβ ↦ ?_⟩,
    fun d x hx ↦ ⟨fun μ ν μ' μ'' ↦ ?_, ?_⟩⟩
  · exact (hmove.comparisonFieldSize_le_of_rowDistGE hRM Q.δ₂_pos hC hYc hext hx hβ).trans_eq
      (by ring)
  · refine (hmove.localisedFieldSize_le hRM Q.δ₂_pos hC hYc hext hBn (fun j hj b _ ↦ hBS j hj b) hx
      μ ν μ' μ'').trans_eq ?_
    simp only [LocalisedBackgroundConstants.ρ]
    ring
  · refine (hmove.norm_gauge_sub_one_le_of_rowDistGE
      (hx.collarDistGE.rowDistGE fun j hj b _ ↦ hBS j hj b) hBn).trans
        (mul_le_mul_of_nonneg_left ?_ Q.Ctm_pos.le)
    refine (le_mul_of_one_le_left (by positivity) (a := 51 * Real.exp (4 * Q.δ₂))
      (by nlinarith [Real.add_one_le_exp (4 * Q.δ₂), Q.δ₂_pos])).trans_eq ?_
    simp only [LocalisedBackgroundConstants.ρ]
    ring

/-- **`lem:localised-background`(i), (ii)** (Core): for a compact connected group and numbers `K`
at which `thm:minimiser` holds, there are numbers `a_∘`, `C_c`, `C_s`, `C_gm` and `δ₂` at which, for
every block size `M_c = L^{eMc}` beyond a bound, in every setting of the lemma, parts (i) and (ii)
of the lemma hold with the rule `m` of the mean transports (`LocalisedComparison`).  The numbers do
not depend on `M_c`, as in the Core.

The lemma holds where `prop:comparison` does
(`exists_localisedComparison_of_comparesAt`), and the proposition holds at the block
size `M₁` and the width `R₂` of `K` (`MinimiserConstants.hasRestrictionComparison`).  The Core
asserts the proposition at the `M₁`, `R₂` of `thm:minimiser`, of which its theorem asks only that
`M₁` be that of `thm:propagators`, `R₂ ≥ R₁` and `R₂M₁ ≥ ϱ_b`; that they are large enough for the
proposition is an addition of ours to the theorem (`minimiserFloors`).

This is the statement at the level of the label `lem:localised-background`; the users take the
form with given numbers of `prop:comparison` (`exists_localisedComparison_of_comparesAt`), which
carries their rate. -/
theorem IsMinimalOrbit.exists_localisedComparison [ConnectedSpace G.carrier]
    (hK : K.IsMinimalOrbit hr hG) :
    ∃ (Q : LocalisedBackgroundConstants) (eMc₀ : ℕ), ∀ eMc : ℕ, eMc₀ ≤ eMc →
      K.LocalisedComparison hr hG eMc Q :=
  let ⟨_, hQ⟩ := K.hasRestrictionComparison hG hr
  let ⟨Q', eMc₀, _, h⟩ := hK.exists_localisedComparison_of_comparesAt hQ
  ⟨Q', eMc₀, h⟩

/-- **`prop:relative-average-order`(vi) in the setting of `lem:localised-background`** (Core): for
numbers `K` at which `thm:minimiser` holds there are numbers `C'_3 ≥ 0` and `c > 0` such that, in
every setting of the lemma with `ε' ≤ c`, the averages `M^n` of the moves of `U_{n+1}` by the
forms with `‖a_n 𝓗‖ ≤ ρ ≤ c` on the blocks of a bond `b` of `T^{(n)}` in `Y` deviate from
`M^n(U_{n+1})(b)` by at most `C'_3 ρ` (`MovedAverageLe`).

`U_{n+1}` is in `𝔘_W(B₃ ε')` (`thm:minimiser`(i)), so that its plaquettes with corners in
`B^n(b) ⊆ Y ⊆ W ∩ Ω_n` are at most `B₃ ε' (a₀/a_n)²`, and `prop:relative-average-order`(vi) with
the scales `0` and `n` (`exists_bondDeviation_fieldAverage_move_le`) applies for `B₃ ε' ≤ c'_4`
and `ρ < c'_4`. -/
theorem IsMinimalOrbit.exists_movedAverageLe (hK : K.IsMinimalOrbit hr hG) :
    ∃ C₃' : ℝ, 0 ≤ C₃' ∧ ∃ c : ℝ, 0 < c ∧ ∀ eMc : ℕ, K.MovedAverageLe hr hG eMc c c C₃' := by
  obtain ⟨c, hc, C, hC, h⟩ := exists_bondDeviation_fieldAverage_move_le hr L
  have hB := K.one_le_B₃
  have hB₀ : 0 < K.B₃ := by linarith
  refine ⟨C, hC, min (c / K.B₃) (c / 2), lt_min (by positivity) (by positivity), fun eMc ↦ ?_⟩
  intro S e he R _ D heMc D' heM₁ W Y n hn V V' Vn ε 𝔱 hX hε b hb H hH ρ hHρ hρ
  have hreg := (hK.minimiserHyp hX.fits W).axialMinimiser_mem_regularFields 𝔱 hX.ε_nonneg
    hX.ε_le_a₁v hX.isRegularData
  have hα : K.B₃ * ε ≤ c := by
    have h₁ := hε.trans (min_le_left _ _)
    rw [le_div_iff₀ hB₀] at h₁
    linarith
  have hρc : ρ < c := lt_of_le_of_lt (hρ.trans (min_le_right _ _)) (by linarith)
  refine h hX.fits.L_eq (Nat.le_of_succ_le hn) _ b hα (fun p hp ↦ ?_) H hH hHρ hρc
  obtain ⟨x, ν, κ⟩ := p
  exact plaqDev_extend_le_of_mem_regularFields D hG (mul_nonneg K.B₃_nonneg hX.ε_nonneg) hreg _
    (Nat.le_of_succ_le hn) ((mem_plaquettesIn.1 hp).2.trans (hb.trans hX.Y_subset))

/-- **The numbers of `lem:localised-background` at the rate of `prop:comparison`** (Core): for a
compact connected group, numbers `K` at which `thm:minimiser` holds and numbers `Q` at which
`prop:comparison` holds at the block size and the width of `K`, there are numbers of the lemma with
the rate `δ₂` of `Q` which serve every block size `M_c = L^{eMc}` beyond a bound
(`IsLocalisedBackgroundConstants`), at which the data of `U_Y` are regular
(`IsLocalisedBackgroundConstants.mixedDataRegular`) and its parts (i), (ii)
(`IsLocalisedBackgroundConstants.comparison`) and (iii)
(`IsLocalisedBackgroundConstants.bondDeviation_fieldAverage_le`) hold in every setting.  The
numbers of (i), (ii) (`exists_localisedComparison_of_comparesAt`) are taken with the threshold `a_∘`
lowered below that of the regularity of the data of `U_Y` (`exists_mixedDataRegular`), and so that
the bound `ρ(0)` of the field and `B₃ ε'` are below the threshold of
`prop:relative-average-order`(vi) (`exists_movedAverageLe`). -/
theorem IsMinimalOrbit.exists_isLocalisedBackgroundConstants_of_comparesAt
    [ConnectedSpace G.carrier] (hK : K.IsMinimalOrbit hr hG) {Qc : ComparisonConstants}
    (hQc : Qc.ComparesAt hG hr L K.eM₁ K.R₂) :
    ∃ (Q : LocalisedBackgroundConstants) (eMc₀ : ℕ), Q.δ₂ = Qc.δ₂ ∧ ∀ eMc : ℕ, eMc₀ ≤ eMc →
      K.IsLocalisedBackgroundConstants hr hG eMc Q := by
  obtain ⟨a', ha', hreg⟩ := hK.exists_mixedDataRegular
  obtain ⟨Q, eMc₀, hδ, hQ⟩ := hK.exists_localisedComparison_of_comparesAt hQc
  obtain ⟨C₃', hC₃', c, hc, hB⟩ := hK.exists_movedAverageLe
  have hB₃ := K.one_le_B₃
  have hm : 0 ≤ 4 * Q.Cc * Q.Cs * K.B₃ := mul_nonneg Q.four_mul_Cc_mul_Cs_nonneg (by linarith)
  set a := min (min Q.aCirc a') (min c (c / (4 * Q.Cc * Q.Cs * K.B₃ + 1))) with ha
  have ha₀ : 0 < a := lt_min (lt_min Q.aCirc_pos ha') (lt_min hc (by positivity))
  refine ⟨{ Q with aCirc := a, C₃' := C₃', aCirc_pos := ha₀, C₃'_nonneg := hC₃' }, eMc₀, hδ,
    fun eMc he ↦ ⟨(hreg eMc).mono ((min_le_left _ _).trans (min_le_right _ _)),
    (hQ eMc he).mono ((min_le_left _ _).trans (min_le_left _ _)) le_rfl le_rfl le_rfl le_rfl,
    (hB eMc).mono ((min_le_right _ _).trans (min_le_left _ _)) ?_⟩⟩
  have h₁ : a ≤ c / (4 * Q.Cc * Q.Cs * K.B₃ + 1) := (min_le_right _ _).trans (min_le_right _ _)
  rw [le_div_iff₀ (by positivity)] at h₁
  simp only [LocalisedBackgroundConstants.ρ, mul_zero, neg_zero, Real.exp_zero, mul_one]
  nlinarith [mul_nonneg hm ha₀.le]

/-- **The numbers of `lem:localised-background`** (Core): for a compact connected group and
numbers `K` at which `thm:minimiser` holds, there are numbers of the lemma which serve every block
size `M_c = L^{eMc}` beyond a bound (`IsLocalisedBackgroundConstants`): those at the rate of numbers
at which `prop:comparison` holds (`exists_isLocalisedBackgroundConstants_of_comparesAt`,
`MinimiserConstants.hasRestrictionComparison`). -/
theorem IsMinimalOrbit.exists_isLocalisedBackgroundConstants [ConnectedSpace G.carrier]
    (hK : K.IsMinimalOrbit hr hG) :
    ∃ (Q : LocalisedBackgroundConstants) (eMc₀ : ℕ), ∀ eMc : ℕ, eMc₀ ≤ eMc →
      K.IsLocalisedBackgroundConstants hr hG eMc Q :=
  let ⟨_, hQc⟩ := K.hasRestrictionComparison hG hr
  let ⟨Q, eMc₀, _, h⟩ := hK.exists_isLocalisedBackgroundConstants_of_comparesAt hQc
  ⟨Q, eMc₀, h⟩

end MinimiserConstants

end WilsonLoop

end CoreLean

end
