module

public import CoreLean.WilsonLoop.Core.ComplexMinimiserNear
public import CoreLean.WilsonLoop.Core.RegularCentre

/-!
# The averages of a minimal configuration on the outer bonds of a link

The regular data of a link of the chain are, on the outer bonds, the averages of the configuration
from which the link starts (`def:chain-pair`(iii)–(v) of the Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`).  The next configuration is the gauged move of that one.
Here the averages of the two are compared, by `eq:background-bounds`, `lem:gauged-bound` and
`prop:relative-average-order`(vi) in the form of `DomainSeq.exists_gaugedMove_near`.

## Main statements

* `CoreLean.WilsonLoop.DomainSeq.exists_bondDeviation_averages_gaugedMove_le`: a gauge field which
  is, on the blocks of a bond, the gauged move of a base by a small form has there an average near
  that of the base.
* `CoreLean.WilsonLoop.DomainSeq.exists_bondDeviation_averages_le`: the case of the minimiser in the
  axial gauge at data near those of a base.
* `CoreLean.WilsonLoop.DomainSeq.exists_bondDeviation_averages_field_le`: at a regular centre for
  `F`, the averages of the field of the centre are near those of `F`.
* `CoreLean.WilsonLoop.DomainSeq.realLinkData_deviationOnLayersLe`: the regular data of a link are
  near the averages of `F` if this holds on the inner and on the outer bonds.

## References

* Core, `def:chain-pair`, `eq:background-bounds`, `lem:gauged-bound`,
  `prop:relative-average-order`(vi), `lem:layer-bonds`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop.DomainSeq

open RetainedVariational SequenceIndex SupportField WalkLocal

variable {N : ℕ} {G : GaugeGroup N} {r : ℝ} {S : Scales} {e e' : ℕ} {he : e ≤ S.mT}
  {he' : e' ≤ S.mT} {R R' : ℕ} {D : DomainSeq S e he R} {D' : DomainSeq S e' he' R'}

/-- **The blocks of a bond of `T^{(i)}`, `i ≤ l + 1`, with an end in `Ω_{l+1}` lie in `Ω_l`** (Core,
`lem:layer-bonds`(i)), for a sequence with `2L ≤ RM`: they are within `2a_i ≤ 2La_l` of that end,
less than the distance `R M a_l` of `Ω_{l+1}` from the complement of `Ω_l` (`eq:separation`).  The
case `i = l + 1` is `bondCells_subset_Ω_pred_of_mem_bondsMeeting`. -/
theorem bondCells_subset_Ω_of_mem_bondsMeeting (hRM : 2 * S.L ≤ R * S.L ^ e) {i l : ℕ}
    (hi : i ≤ S.k) (hil : i ≤ l + 1) {b : Fin 4 × Site (S.cellNum i)}
    (hb : b ∈ S.bondsMeeting i hi (D.Ω (l + 1))) : S.bondCells hi b ⊆ D.Ω l := by
  intro x hx
  rcases Nat.eq_zero_or_pos l with rfl | hl0
  · rw [D.Ω_zero]; exact mem_univ x
  by_contra hxΩ
  obtain ⟨y, hy, hyΩ⟩ : ∃ y, (y = b.2 ∨ y = b.2 + unit _ b.1) ∧
      (S.cells i hi).centre y ∈ D.Ω (l + 1) := by
    rcases Scales.mem_bondsMeeting.1 hb with h | h
    exacts [⟨_, Or.inl rfl, h⟩, ⟨_, Or.inr rfl, h⟩]
  have hl : l < S.k := by
    by_contra hl
    simp [D.Ω_eq_empty (l + 1) (by omega)] at hyΩ
  have hsep := D.sep l hl0 hl x (mem_compl.2 hxΩ) _ hyΩ
  have hdist := S.dinf_centre_le_of_mem_bondCells hx hy
  have hle : 2 * S.L ^ i ≤ R * S.L ^ e * S.L ^ l :=
    calc 2 * S.L ^ i ≤ 2 * S.L ^ (l + 1) := by gcongr; exact S.L_pos
      _ = 2 * S.L * S.L ^ l := by ring
      _ ≤ R * S.L ^ e * S.L ^ l := Nat.mul_le_mul_right _ hRM
  omega

/-- **The blocks of a plaquette of `T^{(l+1)}` with a point in `Ω_{l+1}` lie in `Ω_l`** (Core,
`lem:layer-bonds`(i)), for a sequence with `2L ≤ RM`: they are within `2La_l` of that point, less
than the distance `RMa_l` of `Ω_{l+1}` from the complement of `Ω_l` (`eq:separation`).  The case of
a bond is `bondCells_subset_Ω_of_mem_bondsMeeting`. -/
theorem plaqCells_subset_Ω_of_mem_Ω_succ (D : DomainSeq S e he R) (hRM : 2 * S.L ≤ R * S.L ^ e)
    {l : ℕ} (hl : l + 1 ≤ S.k) {p : Site (S.cellNum (l + 1)) × Fin 4 × Fin 4}
    (hp : p.2.1 ≠ p.2.2) {z : Site S.size} (hz : z ∈ S.plaqCells hl p) (hzΩ : z ∈ D.Ω (l + 1)) :
    S.plaqCells hl p ⊆ D.Ω l := by
  intro x hx
  rcases Nat.eq_zero_or_pos l with rfl | hl0
  · rw [D.Ω_zero]; exact mem_univ x
  by_contra hxΩ
  have hsep := D.sep l hl0 hl x (mem_compl.2 hxΩ) z hzΩ
  have hdist := Scales.dinf_le_two_mul_of_mem_plaqCells hp hx hz
  have hle : 2 * S.L ^ (l + 1) ≤ R * S.L ^ e * S.L ^ l :=
    calc 2 * S.L ^ (l + 1) = 2 * S.L * S.L ^ l := by ring
      _ ≤ R * S.L ^ e * S.L ^ l := Nat.mul_le_mul_right _ hRM
  omega

/-- **The blocks of an outer bond lie in the domain of its layer, and in every set with the collar**
(Core, `def:chain-pair`(iii)–(v), `lem:layer-bonds`(i)), for a sequence of the order `n` with
`2L ≤ RM`: a bond of the layer `j` of the sequence localised to `Y` which is not a bond of the layer
`j` of the sequence has an end in `Ω_{j+1}`. -/
theorem bondCells_subset_of_notMem_layerBonds (hRM : 2 * S.L ≤ R * S.L ^ e)
    {W : Finset (Site S.size)} (hW : D.HasCollar W) {n : ℕ} (hΩ : D.Ω (n + 1) = ∅) {eMc M₁ : ℕ}
    {Y : Finset (Site S.size)} {heMc : eMc ≤ S.mT} {heMc_le : eMc ≤ e} {hR : 27 ≤ R} {hn : n ≤ S.k}
    {j : ℕ} {hj : j ≤ S.k} {b : Fin 4 × Site (S.cellNum j)}
    (hb : b ∈ (D.localisedSeq eMc M₁ Y heMc heMc_le hR n hn).layerBonds j hj)
    (hbD : b ∉ D.layerBonds j hj) : S.bondCells hj b ⊆ W ∧ S.bondCells hj b ⊆ D.Ω j := by
  obtain ⟨hjn, y, hy, hyΩ, -⟩ := exists_end_mem_Ω_succ_of_notMem_layerBonds hΩ hb hbD
  have hbm : b ∈ S.bondsMeeting j hj (D.Ω (j + 1)) := by
    refine Scales.mem_bondsMeeting.2 ?_
    rcases hy with rfl | rfl
    exacts [Or.inl hyΩ, Or.inr hyΩ]
  exact ⟨hW.bondCells_subset hRM hj (Nat.succ_pos j) (Nat.le_succ j) hbm,
    bondCells_subset_Ω_of_mem_bondsMeeting hRM hj j.le_succ hbm⟩

variable [CompactSpace G.carrier]

/-- **The regular data of a link are near the averages of `F`** (Core, `def:chain-pair`(iii)–(v)),
if the given data `V` are these averages on the inner bonds, and the averages of the field `U` from
which the link starts deviate from them by at most `δ` on the outer ones. -/
theorem realLinkData_deviationOnLayersLe {hr : G.IsLogRadius r} {W : Finset (Site S.size)}
    {V : Data G S} {U F : GField G S.size} {δ : ℝ}
    (hin : ∀ j hj, ∀ b ∈ D'.layerBonds j hj, b ∈ S.bondsWithin j hj W → b ∈ D.layerBonds j hj →
      V j b.1 b.2 = Data.averages hr F j b.1 b.2)
    (hout : ∀ j hj, ∀ b ∈ D'.layerBonds j hj, b ∈ S.bondsWithin j hj W → b ∉ D.layerBonds j hj →
      bondDeviation (Data.averages hr U j) (Data.averages hr F j) b ≤ ENNReal.ofReal δ) :
    (D.realLinkData hr V U).DeviationOnLayersLe D' W (Data.averages hr F) δ := by
  intro j hj b hb h₁ h₂
  have hbW := Scales.mem_bondsWithin.2 ⟨h₁, h₂⟩
  by_cases hbD : b ∈ D.layerBonds j hj
  · have e : D.realLinkData hr V U j b.1 b.2 = Data.averages hr F j b.1 b.2 :=
      (Data.piecewise_apply_of_mem hj hbD).trans (hin j hj b hb hbW hbD)
    rw [bondDeviation_eq_ofReal_norm_sub, e, sub_self, norm_zero, ENNReal.ofReal_zero]
    exact zero_le
  · have e : D.realLinkData hr V U j b.1 b.2 = Data.averages hr U j b.1 b.2 :=
      Data.piecewise_apply_of_notMem hj hbD
    rw [bondDeviation_eq_ofReal_norm_sub, e, ← bondDeviation_eq_ofReal_norm_sub]
    exact hout j hj b hb hbW hbD

variable [NeZero N] [NeZero R]

/-- **The averages of a gauged move near its base** (Core, `lem:gauged-bound` and
`prop:relative-average-order`(vi)): there are `c > 0` and `C ≥ 1`, depending on `G`, `r_G` and `L`
only, with the following property.  Let `U₀` and `F` be gauge fields in `𝔘_W(α)`, `α ≤ c`, and let
`A` be a form with values in `𝔤^c` which is at most `t ≤ c` in the units of the layers.  If `F` is
the gauged move `𝒢(A; U₀)` on the two blocks of a bond of `T^{(j)}`, which lie in `Ω_j` and in `W`,
then the averages of `F` and `U₀` at the bond are within `C t` of each other.

It is `exists_gaugedMove_near` for the averages with values in `G`. -/
theorem exists_bondDeviation_averages_gaugedMove_le (hr : G.IsLogRadius r) (hG : G.LieInput)
    (L : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ 1 ≤ C ∧ ∀ {S : Scales}, S.L = L → 2 ≤ S.mT → ∀ {e : ℕ} {he : e ≤ S.mT}
      {R : ℕ} [NeZero R] {D : DomainSeq S e he R}, 2 * S.L ≤ R * S.L ^ e →
      ∀ {W : Finset (Site S.size)}, D.HasCollar W → ∀ {U₀ F : GField G S.size} {α : ℝ}, 0 ≤ α →
      α ≤ c → restrict W U₀ ∈ regularFields D W hG α → restrict W F ∈ regularFields D W hG α →
      ∀ {A : Form1 N S.size} {t : ℝ}, 0 ≤ t → t ≤ c → (∀ μ x, A μ x ∈ G.lieC) →
      (∀ μ x, vectorBlockSpacing D.toSeqDom (x.cast D.size_eq_N0) * ‖A μ x‖ ≤ t) →
      ∀ {j : ℕ} {hj : j ≤ S.k} {b : Fin 4 × Site (S.cellNum j)}, S.bondCells hj b ⊆ W →
        S.bondCells hj b ⊆ D.Ω j →
        (∀ b' ∈ bondsIn (S.bondCells hj b), (F b'.1 b'.2 : (Matrix (Fin N) (Fin N) ℂ)ˣ) =
          D.gaugedMove A U₀.toConfig b'.1 b'.2) →
        bondDeviation (Data.averages hr F j) (Data.averages hr U₀ j) b ≤
          ENNReal.ofReal (C * t) := by
  obtain ⟨c₁, C, hc₁, hC, hnear⟩ := exists_gaugedMove_near hG L
  obtain ⟨c₂, hc₂, havg⟩ := exists_fieldAverage_extend_eq_complexAverage hr L
  refine ⟨min c₁ c₂, C, lt_min hc₁ hc₂, hC, ?_⟩
  intro S hS hmT e he R _ D hRM W hW U₀ F α hα hαc hU₀ hF A t ht htc hAC hAn j hj b hbW hbΩ hFA
  have hbm : b ∈ S.bondsMeeting j hj (D.Ω j) :=
    Scales.mem_bondsMeeting.2 (.inl (hbΩ (S.centre_mem_bondCells_left hj b)))
  have hav {U : GField G S.size} (hU : restrict W U ∈ regularFields D W hG α) :
      ((Data.averages hr U j b.1 b.2 : G.carrier) : (Matrix (Fin N) (Fin N) ℂ)ˣ) =
        S.complexAverage j hj U.toConfig b.1 b.2 := by
    rw [Data.averages_apply_of_le _ _ hj,
      ← havg hS D hRM hG hα (hαc.trans (min_le_right _ _)) hU rfl U hj b hbm hbW, extend_restrict]
  rw [bondDeviation_le_ofReal_iff_norm_sub_le (mul_nonneg (by linarith) ht), hav hF, hav hU₀,
    Scales.complexAverage_congr fun b' hb' ↦ (GField.toConfig_apply ..).trans (hFA b' hb')]
  refine (hnear hS hmT D hRM W hW U₀ α hα (hαc.trans (min_le_left _ _)) hU₀ A t ht
    (htc.trans (min_le_left _ _)) hAC hAn).2 j hj b hbW hbΩ ?_
  rw [← hav hU₀]
  exact (CStarRing.norm_of_mem_unitary (G.unitary _ (Subtype.prop _))).le

/-- **The averages of a minimiser near a base** (Core, `eq:background-bounds`, `lem:gauged-bound`
and `prop:relative-average-order`(vi)): there are `c > 0` and `C ≥ 1`, depending on `G`, `r_G` and
`L` only, with the following property.  Let `(V₀, U₀)` be a base of the background field on `W` with
the constant `B₆`, let the rows of the data `V` against `V₀` lie in the polydisc of the background
field, and let `t ≤ c` be at least `B₆` times their norm.  Let `F` be a gauge field which is
`U^{ax}(V)` on the two blocks of a bond of `T^{(j)}`, which lie in `Ω_j` and in `W`.  If `U₀` and
`F` are in `𝔘_W(α)`, `α ≤ c`, then their averages at the bond are within `C t` of each other.

It is `exists_bondDeviation_averages_gaugedMove_le` for the form of the background field. -/
theorem exists_bondDeviation_averages_le (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ 1 ≤ C ∧ ∀ {S : Scales}, S.L = L → 2 ≤ S.mT → ∀ {e : ℕ} {he : e ≤ S.mT}
      {R : ℕ} [NeZero R] {D : DomainSeq S e he R}, 2 * S.L ≤ R * S.L ^ e →
      ∀ {W : Finset (Site S.size)}, D.HasCollar W → ∀ {a₀v ρ B₆ : ℝ} {V₀ : Data G S}
      {U₀ : GField G S.size}, D.IsSupportBackgroundBase hG W a₀v V₀ U₀ ρ B₆ → ∀ {α : ℝ}, 0 ≤ α →
      α ≤ c → restrict W U₀ ∈ regularFields D W hG α → ∀ {V : Data G S},
      D.dataRows V V₀ ∈ rowPolydisc G (LBond D.toSeqDom) ρ →
      ∀ {t : ℝ}, B₆ * ‖D.dataRows V V₀‖ ≤ t → t ≤ c →
      ∀ {F : GField G S.size}, restrict W F ∈ regularFields D W hG α →
      ∀ {j : ℕ} {hj : j ≤ S.k} {b : Fin 4 × Site (S.cellNum j)}, S.bondCells hj b ⊆ W →
        S.bondCells hj b ⊆ D.Ω j →
        (∀ b' ∈ bondsIn (S.bondCells hj b), (F b'.1 b'.2 : (Matrix (Fin N) (Fin N) ℂ)ˣ) =
          D.complexAxialMinimiser hG W V₀ U₀ ρ B₆ (V.toLayer D) b'.1 b'.2) →
        bondDeviation (Data.averages hr F j) (Data.averages hr U₀ j) b ≤
          ENNReal.ofReal (C * t) := by
  obtain ⟨c, C, hc, hC, hdev⟩ := exists_bondDeviation_averages_gaugedMove_le hr hG L
  refine ⟨c, C, hc, hC, ?_⟩
  intro S hS hmT e he R _ D hRM W hW a₀v ρ B₆ V₀ U₀ hbase α hα hαc hU₀ V hV t htB htc F hF j hj b
    hbW hbΩ hFV
  have hV' := rowPolydisc_subset_rowPolydiscC hV
  exact hdev hS hmT hRM hW hα hαc hU₀ hF (A := D.complexAxialForm hG W V₀ U₀ ρ B₆ (V.toLayer D))
    ((backgroundFieldNorm_nonneg _ _).trans
      ((hbase.backgroundFieldNorm_complexAxialForm_le hV').trans htB)) htc
    (hbase.complexAxialForm_mem_lieC hV')
    (fun μ x ↦ hbase.mul_norm_complexAxialForm_le hV' htB le_rfl μ) hbW hbΩ hFV

/-- **The averages of the field of a centre are near those of `F`** (Core, `def:chain-pair`(ii),
(iv), (v), `prop:chain-real`): there are `c > 0` and `C ≥ 1`, depending on `G`, `r_G` and `L` only,
with the following property.  Let `thm:minimiser` hold on `W` with `B₃a^v_1 ≤ c`, let `F` be on `W`
the minimal configuration in the axial gauge for its own averages, and let `Z` be a centre for `F`
(`DomainSeq.IsCentreFor`), whose data deviate by at most `δ ≤ 1/2` from the averages of `F`.  Then,
for `2B₆δ ≤ t ≤ c`, the averages of the field of `Z` and of `F` are within `C t` of each other at
the bonds of `T^{(j)}` whose blocks lie in `Ω_j` and in `W`: `F` is the minimiser in the axial gauge
`U^{ax}(V)` at the centre `Z`, `V` the averages of `F` (`exists_linkMinimiser_eq`). -/
theorem exists_bondDeviation_averages_field_le (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ 1 ≤ C ∧ ∀ {S : Scales}, S.L = L → 2 ≤ S.mT → ∀ {e : ℕ} {he : e ≤ S.mT}
      {R : ℕ} [NeZero R] {D : DomainSeq S e he R} {W : Finset (Site S.size)} {a₀v a₁v B₃ : ℝ},
      D.MinimiserUniquenessHyp hr W hG a₀v a₁v B₃ → D.HasCollar W → 0 ≤ B₃ → B₃ * a₁v ≤ c →
      ∀ {F : GField G S.size}, restrict W F = axialMinimiser hr D W hG
        (TransportRule.mean S hr hG) a₀v a₁v (Data.averages hr F) →
      ∀ {Z : MinimiserCentre G S} {ε : ℝ}, D.IsCentreFor hr hG W a₀v a₁v Z F ε → ∀ {δ t : ℝ},
      0 ≤ Z.bound → 0 ≤ δ → δ ≤ 1 / 2 → Z.data.DeviationOnLayersLe D W (Data.averages hr F) δ →
      Z.bound * (2 * δ) ≤ t → t ≤ c →
      ∀ {j : ℕ} {hj : j ≤ S.k} {b : Fin 4 × Site (S.cellNum j)}, S.bondCells hj b ⊆ W →
        S.bondCells hj b ⊆ D.Ω j →
        bondDeviation (Data.averages hr Z.field j) (Data.averages hr F j) b ≤
          ENNReal.ofReal (C * t) := by
  obtain ⟨c₁, C, hc₁, hC, hdev⟩ := exists_bondDeviation_averages_le hr hG L
  obtain ⟨c₂, hc₂, hlink⟩ := exists_linkMinimiser_eq (G := G) hr L
  refine ⟨min c₁ c₂, C, lt_min hc₁ hc₂, hC, ?_⟩
  intro S hS hmT e he R _ D W a₀v a₁v B₃ H hW hB₃ hBc F hF Z ε hZ δ t hB₆ hδ hδ₂ hZF htB htc j hj b
    hbW hbΩ
  have ha₁ := H.a₁v_nonneg
  have hreg {V : Data G S} (hV : IsRegularData hr D W V a₁v) :=
    H.axialMinimiser_mem_regularFields (TransportRule.mean S hr hG) ha₁ le_rfl hV
  have hdata := hZ.isRegularData.mono hZ.le
  rw [bondDeviation_comm]
  refine hdev hS hmT H.two_mul_L_le hW hZ.isRegularCentre.isBase (mul_nonneg hB₃ ha₁)
    (hBc.trans (min_le_left _ _)) (hZ.isRegularCentre.restrict_field ▸
      hreg hZ.isRegularCentre.isRegularData) hZ.dataRows_mem (t := t) ?_
    (htc.trans (min_le_left _ _)) (hF ▸ hreg hdata) hbW hbΩ fun b' hb' ↦ ?_
  · -- the rows are at most `2δ`
    refine (mul_le_mul_of_nonneg_left ?_ hB₆).trans htB
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun c ↦ ?_
    have hc := hZF.symm.norm_toLayer_piecewise_sub_one_le hδ c
    exact (norm_dataRows_le (hc.trans hδ₂)).trans (by linarith)
  · -- `F` is the minimiser in the axial gauge at its own averages
    have h := (hlink hS H hW hZ.isRegularCentre ha₁ le_rfl (hBc.trans (min_le_right _ _)) hB₃ hdata
      hF hZ.dataRows_mem hZ.norm_lt (D := D) (V := (Data.averages hr F).toComplex) (H := 0)
      (U := F.toConfig) (fun _ _ _ _ _ _ ↦ rfl) (fun _ _ _ h _ h' ↦ absurd h h')).2 b'
      (bondsIn_mono hbW hb')
    rw [← h, linkMinimiser_eq_of_eqOn (W := (Data.averages hr F).toComplex)
      (fun i hi b hb _ ↦ linkData_of_mem hi hb), ← Data.toComplex_piecewise,
      ComplexData.toLayer_toComplex]

end CoreLean.WilsonLoop.DomainSeq
