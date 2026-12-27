module

public import CoreLean.WilsonLoop.Core.LinkAverages
public import CoreLean.WilsonLoop.Core.LinkExtension
public import CoreLean.WilsonLoop.Core.SupportMovedBase

/-!
# The minimal configurations of two nested sequences of domains

Let `{Ω'_j}` and `{Ω_j}` be sequences of domains with `Ω'_j ⊆ Ω_j`, and let `F` be the minimal
configuration in the axial gauge of the larger sequence for regular data.  By `prop:comparison`(i)
of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) it is the one of the smaller sequence for
its own averages.  So, if data `V'` of the smaller sequence are within `δ` of these averages, their
minimal configuration `U'` is a gauged move of `F` by a form of the size `B₆δ`
(`lem:support-moved-minimiser`), and its averages are near those of `F`.  The bound holds at every
bond at which both have averages in the axial gauge of the smaller sequence: on the layers of
`{Ω'_j}`, where the averages of `U'` are `V'`, and in the interior of the domains, also at the bonds
between two layers.

The Core uses this for the stages of the operation, whose sequences are nested
(`def:successive-sequences`): the sentence "on a stage bond use the estimate of the data" of
`lem:third-link-identity`.

## Main statements

* `CoreLean.WilsonLoop.Data.averages_apply_congr_of_restrict_eq`: the averages at a bond of two
  fields which agree on its blocks.
* `CoreLean.WilsonLoop.HasSupportMovedMinimiser.isRegularCentre`: regular data with a continuation
  of their minimal configuration in the axial gauge are a regular centre.
* `CoreLean.WilsonLoop.exists_bondDeviation_averages_nested_le`: the averages of the minimal
  configurations of two nested sequences.

## References

* Core, `prop:comparison`(i), `lem:support-moved-minimiser`, `thm:minimiser`, `lem:gauged-bound`,
  `prop:relative-average-order`(vi), `def:chain-pair`(ii), `lem:third-link-identity`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

open SupportField

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}

/-- **The averages at a bond read a field on the two blocks of the bond only** (Core,
`def:average`): two fields with the same restriction to a set which contains these blocks have the
same average there. -/
theorem Data.averages_apply_congr_of_restrict_eq {hr : G.IsLogRadius r} {S : Scales}
    {W : Finset (Site S.size)} {U U' : GField G S.size} (h : restrict W U = restrict W U') {j : ℕ}
    (hj : j ≤ S.k) {b : Fin 4 × Site (S.cellNum j)} (hb : S.bondCells hj b ⊆ W) :
    Data.averages hr U j b.1 b.2 = Data.averages hr U' j b.1 b.2 := by
  rw [Data.averages_apply_of_le _ _ hj, Data.averages_apply_of_le _ _ hj]
  exact fieldAverage_apply_congr_of_bondCells S hr hj b fun μ x hx hx' ↦
    congrFun h ⟨(μ, x), mem_bondsIn.2 ⟨hb hx, hb hx'⟩⟩

variable [NeZero N]

/-- **Regular data and their minimal configuration in the axial gauge are a regular centre** (Core,
`def:chain-pair`(ii), `lem:support-moved-minimiser`), for every continuation of the configuration
off the support: with the radius `C_dε` and the bound `B₆`, for data regular with a constant `ε`,
`C'_dε ≤ a^v_1`. -/
theorem HasSupportMovedMinimiser.isRegularCentre {hr : G.IsLogRadius r} {hG : G.LieInput} {L : ℕ}
    {K : MinimiserConstants G r L} {Kd : BackgroundFieldNumbers}
    (hS : HasSupportMovedMinimiser K hr hG Kd) (hK : K.IsMinimalOrbit hr hG) {S : Scales} {e : ℕ}
    {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R} (hD : D.FitsBlock L K.eM₁ K.R₂)
    (hM : L * K.R₂ * K.M₁ ≤ S.L ^ e) (hR : 27 ≤ R) {heM₁ : K.eM₁ ≤ S.mT + S.k}
    (W : D.Support K.eM₁ heM₁ K.R₂) {ε : ℝ} (hε : 0 ≤ ε) (hCd' : Kd.Cd' * ε ≤ K.a₁v)
    {Z : MinimiserCentre G S} (hdata : IsRegularData hr D W.sites Z.data ε)
    (hfield : restrict W.sites Z.field =
      axialMinimiser hr D W.sites hG (TransportRule.mean S hr hG) K.a₀v K.a₁v Z.data)
    (hradius : Z.radius = Kd.Cd * ε) (hbound : Z.bound = Kd.B₆) :
    D.IsRegularCentre hr hG W.sites K.a₀v K.a₁v Z where
  isRegularData := hdata.mono (Kd.le_of_Cd'_mul_le hε hCd')
  restrict_field := hfield
  isBase := by
    rw [hradius, hbound]
    exact hS D hD heM₁ W hM hR _ _ ε hε hCd' hdata
      ((hK.minimiserHyp hD W).isMinimal_axialMinimiser _
        (hdata.mono (Kd.le_of_Cd'_mul_le hε hCd'))) _ hfield

/-- **The averages of the minimal configurations of two nested sequences of domains** (Core,
`prop:comparison`(i) with `lem:support-moved-minimiser` and `prop:relative-average-order`(vi)).
There are `c > 0` and `A ≥ 1`, depending on `G`, `r_G` and `L` only, with the following property.
Let `K` and `Kd` be numbers of `thm:minimiser` and `lem:support-moved-minimiser` with
`B₃a^v_1 ≤ c`.  Let `{Ω_j}` and `{Ω'_j}` be sequences of domains, `Ω'_j ⊆ Ω_j`, with supports
`W' ⊆ W`, and let `F` be on `W` the minimal configuration of `{Ω_j}` in the axial gauge for regular
data `V`, continued by the datum, whose averages are regular on `W'` for `{Ω'_j}`.  Let `V'` be
data of `{Ω'_j}` which are regular with a constant `ε`, `C'_dε ≤ a^v_1`, and deviate from these
averages by at most `δ` on the layers in `W'`, where `2(1 + B₆)δ ≤ ε`, and let `U'` be a
continuation of their minimal configuration.  Then the averages of `U'` and `F` are within
`A(1 + B₆)δ` of each other at every bond of `T^{(j)}` with an end in `Ω'_j` whose blocks lie in
`W'`.

A bond of the layer `j` of `{Ω'_j}` carries the data `V'` of `U'`; the blocks of the other bonds lie
in `Ω'_j`. -/
theorem exists_bondDeviation_averages_nested_le (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∃ c A : ℝ, 0 < c ∧ 1 ≤ A ∧ ∀ {K : MinimiserConstants G r L} {Kd : BackgroundFieldNumbers},
      K.IsMinimalOrbit hr hG → HasSupportMovedMinimiser K hr hG Kd → K.B₃ * K.a₁v ≤ c →
      ∀ {S : Scales}, 2 ≤ S.mT → ∀ {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ}
      [NeZero R] [NeZero R'] {D : DomainSeq S e he R} {D' : DomainSeq S e' he' R'},
      D.FitsBlock L K.eM₁ K.R₂ → D'.FitsBlock L K.eM₁ K.R₂ → L * K.R₂ * K.M₁ ≤ S.L ^ e' →
      27 ≤ R' → (∀ j, D'.Ω j ⊆ D.Ω j) → ∀ {heM₁ : K.eM₁ ≤ S.mT + S.k}
      (W : D.Support K.eM₁ heM₁ K.R₂) (W' : D'.Support K.eM₁ heM₁ K.R₂), W'.sites ⊆ W.sites →
      ∀ {V V' : Data G S} {F U' : GField G S.size}, IsRegularData hr D W.sites V K.a₁v →
      F = (axialMinimiser hr D W.sites hG (TransportRule.mean S hr hG) K.a₀v K.a₁v V).extend
        V.background →
      ∀ {ε₁ : ℝ}, 0 ≤ ε₁ → ε₁ ≤ K.a₁v → IsRegularData hr D' W'.sites (Data.averages hr F) ε₁ →
      ∀ {ε δ : ℝ}, 0 ≤ δ → 2 * ((1 + Kd.B₆) * δ) ≤ ε → Kd.Cd' * ε ≤ K.a₁v →
      IsRegularData hr D' W'.sites V' ε →
      restrict W'.sites U' =
        axialMinimiser hr D' W'.sites hG (TransportRule.mean S hr hG) K.a₀v K.a₁v V' →
      V'.DeviationOnLayersLe D' W'.sites (Data.averages hr F) δ →
      ∀ {j : ℕ} {hj : j ≤ S.k} {b : Fin 4 × Site (S.cellNum j)}, S.bondCells hj b ⊆ W'.sites →
        b ∈ S.bondsMeeting j hj (D'.Ω j) →
        bondDeviation (Data.averages hr U' j) (Data.averages hr F j) b ≤
          ENNReal.ofReal (A * ((1 + Kd.B₆) * δ)) := by
  obtain ⟨c, C, hc, hC, hfield⟩ := DomainSeq.exists_bondDeviation_averages_field_le hr hG L
  refine ⟨min c (min r (1 / 2)), 2 * C, lt_min hc (lt_min hr.pos (by norm_num)), by linarith, ?_⟩
  intro K Kd hK hS hBa S hmT e e' he he' R R' _ _ D D' hD hD' hM hR hΩ heM₁ W W' hWW V V' F U' hV hF
    ε₁ hε₁ hε₁a havg ε δ hδ hδε hε hV' hU' hdev j hj b hbW hb
  simp only [le_min_iff] at hBa
  obtain ⟨hBc, hBr, hB₂⟩ := hBa
  have H := hK.minimiserHyp hD W
  have H' := hK.minimiserHyp hD' W'
  have hB₆ := Kd.B₆_nonneg
  have hBδ : 0 ≤ Kd.B₆ * δ := mul_nonneg hB₆ hδ
  have hε₀ : 0 ≤ ε := le_trans (by positivity) hδε
  have hεa := Kd.le_of_Cd'_mul_le hε₀ hε
  have hεB : ε ≤ K.B₃ * K.a₁v :=
    hεa.trans (le_mul_of_one_le_left K.a₁v_pos.le K.one_le_B₃)
  by_cases hbD : b ∈ D'.layerBonds j hj
  · -- on a layer the averages of `U'` are its data
    have h₁ := hbW (S.centre_mem_bondCells_left hj b)
    have h₂ := hbW (S.centre_mem_bondCells_right hj b)
    have hdata := (H'.isMinimal_axialMinimiser (TransportRule.mean S hr hG)
      (hV'.mono hεa)).1.2 j hj b hbD h₁ h₂
    have e : Data.averages hr U' j b.1 b.2 = V' j b.1 b.2 := by
      rw [← hdata, ← Data.averages_apply_of_le _ _ hj]
      exact Data.averages_apply_congr_of_restrict_eq (hU'.trans (restrict_extend _ _).symm) hj hbW
    rw [bondDeviation_congr e rfl]
    refine (hdev j hj b hbD h₁ h₂).trans (ENNReal.ofReal_le_ofReal ?_)
    nlinarith
  · -- off the layers the blocks lie in `Ω'_j`
    have hbΩ : S.bondCells hj b ⊆ D'.Ω j := by
      refine DomainSeq.bondCells_subset_Ω_of_mem_bondsMeeting H'.two_mul_L_le hj j.le_succ ?_
      by_contra h
      exact hbD (by rw [D'.layerBonds_eq_sdiff]; exact mem_sdiff.2 ⟨hb, h⟩)
    have hmin : restrict W'.sites F = axialMinimiser hr D' W'.sites hG
        (TransportRule.mean S hr hG) K.a₀v K.a₁v (Data.averages hr F) := by
      subst hF
      exact H.toMinimiserUniquenessHyp.restrict_extend_background_eq_axialMinimiser H.hasCollar
        H'.toMinimiserUniquenessHyp H'.hasCollar H'.toMinimiserUniquenessHyp H'.hasCollar hWW
        subset_rfl hΩ hV (havg.mono hε₁a)
    let Z : MinimiserCentre G S := ⟨V', U', Kd.Cd * ε, Kd.B₆⟩
    have hrow := hdev.symm
    have hcentre : D'.IsCentreFor hr hG W'.sites K.a₀v K.a₁v Z F ε₁ := {
      nonneg := hε₁
      le := hε₁a
      isRegularData := havg
      isRegularCentre := hS.isRegularCentre hK hD' hM hR W' hε₀ hε hV' hU' rfl rfl
      dataRows_mem := DomainSeq.dataRows_piecewise_mem_rowPolydisc hr hδ (by linarith)
        (by linarith) (le_trans (by linarith) (le_mul_of_one_le_left hε₀ Kd.one_le_Cd)) hrow
      norm_lt := fun c ↦ (hrow.norm_toLayer_piecewise_sub_one_le hδ c).trans_lt (by linarith) }
    refine (hfield hD.L_eq hmT H'.toMinimiserUniquenessHyp H'.hasCollar K.B₃_nonneg hBc hmin hcentre
      hB₆ hδ (by linarith) hdev le_rfl (by linarith) hbW hbΩ).trans (ENNReal.ofReal_le_ofReal ?_)
    nlinarith

end CoreLean.WilsonLoop
