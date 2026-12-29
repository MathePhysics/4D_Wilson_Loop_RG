module

public import CoreLean.WilsonLoop.Core.AveragesRegularData
public import CoreLean.WilsonLoop.Core.BondDeviationNorm
public import CoreLean.WilsonLoop.Core.ChainMinimiserSetting
public import CoreLean.WilsonLoop.Core.ChainReal
public import CoreLean.WilsonLoop.Core.RegularDataPerturbation
public import CoreLean.WilsonLoop.Core.SupportContinuation
public import CoreLean.WilsonLoop.Core.SupportMovedBase

/-!
# Regular centres near the averages of a regular field

The configurations of the chain at a pair (Core `def:chain-pair`, in
`Continuum Limit Drafts/BALABAN_CORE.tex`) are minimisers at data near regular data `𝖣^r`, and
`prop:chain-real` compares them with the members of the chain, whose averages on the layers of the
localised sequences are regular.  This file proves, for one sequence of domains with a support `W`
and one field `F`, that data near the averages of `F` form such a centre, with the minimal
configuration of the data in the axial gauge, and that the averages of `F` lie in its polydisc
(`DomainSeq.IsCentreFor`).  The field `F` is regular on `W` only, and it continues the minimal
configuration off `W`.

## Main statements

* `CoreLean.WilsonLoop.DomainSeq.dataRows_piecewise_mem_rowPolydisc`: data which deviate little from
  `V₀` on `W` lie in the polydisc about `V₀`.
* `CoreLean.WilsonLoop.DomainSeq.MinimiserUniquenessHyp.restrict_extend_axialMinimiser_mem`: the
  minimal configuration of data near the averages of `F`, continued by `F`, is regular on the
  neighbourhood.
* `CoreLean.WilsonLoop.exists_isCentreFor`: the centre, for a sequence with a support.
* `CoreLean.WilsonLoop.exists_isCentreFor_localisedSeq`: the centre for a sequence localised to a
  domain `Y`, if `F` is regular on the part of `Y` in the support.

## Implementation notes

* **The order of the constants.**  `c` and `C` depend on `G`, `r_G` and `L` only.  The numbers of
  `thm:minimiser` and `thm:background-field` come after them, and the constant `ε` of the data is
  bounded by them: `C'_dε ≤ a^v_1`, the condition of `thm:background-field`.  The field `F ∈ 𝔘(α)`
  and the deviation `δ` come last, with `C(α + δ) ≤ ε`.  The averages of `F` are regular with
  `2L²α` (`lem:two-minimisers`(i)).
* **No neighbourhood of the support.**  The background field is that of
  `lem:support-moved-minimiser` (`HasSupportMovedMinimiser`), which holds at every continuation of
  the minimal configuration.  So nothing is asked of `F` off the support, where the data of a term
  have no bounds.
* **The radius.**  `ε` may be any number between `C(α + δ)` and the bounds, so that the three
  centres of the chain, which have one radius (`Label.ChainCentre.radius`), can have one `ε`.

## References

* Core, `def:chain-pair`, `prop:chain-real`, `lem:two-minimisers`(i), `thm:background-field`,
  `thm:support`, `lem:support-continuation`, `lem:base-setting`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop

open SupportField

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {S : Scales} {e : ℕ}
  {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R} {W 𝒩 : Finset (Site S.size)}

/-! ### The polydisc -/

omit [CompactSpace G.carrier] in
/-- **Data on `W` near `V₀`, continued by `V₀`, are near `V₀` on all the layers** (Core,
`thm:background-field`): if `V` deviates from `V₀` by at most `δ` at the bonds of the layers with
both ends in `W` (`Data.DeviationOnLayersLe`), so do the data equal to `V` on the bonds within `W`
and to `V₀` elsewhere at all the bonds of the layers. -/
theorem Data.DeviationOnLayersLe.norm_toLayer_piecewise_sub_one_le {V V₀ : Data G S} {δ : ℝ}
    (hδ : 0 ≤ δ) (h : V.DeviationOnLayersLe D W V₀ δ) (c : SequenceIndex.LBond D.toSeqDom) :
    ‖(((Data.piecewise (fun i hi ↦ S.bondsWithin i hi W) V V₀).toLayer D c *
      (V₀.toLayer D c)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ δ := by
  obtain ⟨⟨⟨j, hj⟩, b, hb⟩, rfl⟩ := D.layerBondEquiv.surjective c
  rw [DomainSeq.layerBondEquiv_apply, Data.toLayer_toLBond, Data.toLayer_toLBond]
  by_cases hW : b ∈ S.bondsWithin j (Fin.is_le ⟨j, hj⟩) W
  · rw [Data.piecewise_apply_of_mem _ hW]
    obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1 hW
    exact (Data.deviationOnLayersLe_iff hδ).1 h j _ b hb h₁ h₂
  · rw [Data.piecewise_apply_of_notMem _ hW]
    simpa using hδ

omit [CompactSpace G.carrier] in
/-- **Data near `V₀` on `W` lie in the polydisc about `V₀`** (Core, `thm:background-field` with
`lem:logarithm`(iii)): for a deviation `δ ≤ min(r_G, 1/2)` at the bonds of the layers with both ends
in `W`, the rows `(1/i) log(V V₀⁻¹)` there, and `0` elsewhere, are in the polydisc of every radius
`ρ ≥ 2δ`. -/
theorem DomainSeq.dataRows_piecewise_mem_rowPolydisc (hr : G.IsLogRadius r) {V V₀ : Data G S}
    {δ ρ : ℝ} (hδ : 0 ≤ δ) (hδr : δ ≤ r) (hδ₂ : δ ≤ 1 / 2) (hρ : 2 * δ ≤ ρ)
    (h : V.DeviationOnLayersLe D W V₀ δ) :
    D.dataRows (Data.piecewise (fun i hi ↦ S.bondsWithin i hi W) V V₀) V₀ ∈
      RetainedVariational.rowPolydisc G (SequenceIndex.LBond D.toSeqDom) ρ :=
  have hc := h.norm_toLayer_piecewise_sub_one_le hδ
  DomainSeq.dataRows_mem_rowPolydisc hr (by linarith) (fun c ↦ (hc c).trans hδr) fun c ↦
    (DomainSeq.norm_dataRows_le ((hc c).trans hδ₂)).trans (by linarith [hc c])

/-! ### The continuation of the minimal configuration -/

variable [NeZero N] {hr : G.IsLogRadius r} {hG : G.LieInput}

/-- **The minimal configuration of data near the averages of a regular field `F`, continued by `F`,
is regular on a neighbourhood** (Core, `lem:support-continuation`): let `F ∈ 𝔘_𝒩(α)`, `𝒩 ⊇ W`, let
the data `V` be regular on `W` with `ε₁ ≤ a^v_1` and deviate from the averages of `F` by at most `δ`
at the bonds of the layers in `W`, and let the complement of `W` be further than `M₁ ≥ 10` from
`Ω₁`.  Then the minimal configuration of `V` in an axial gauge, continued off `W` by `F`, lies in
`𝔘_𝒩(6N(α' + 4δ))` for every `α' > 0` with `α ≤ α'` and `B₃ε₁ ≤ α'`.

On the bonds of `W` with no end in `Ω₁`, which are bonds of the layer `0`, the minimal configuration
is its datum `V₀`, so that it is there within `δ` of `F`. -/
theorem DomainSeq.MinimiserUniquenessHyp.restrict_extend_axialMinimiser_mem {a₀v a₁v B₃ : ℝ}
    (H : D.MinimiserUniquenessHyp hr W hG a₀v a₁v B₃) (𝔱 : TransportRule G S) (hW𝒩 : W ⊆ 𝒩)
    {M₁ : ℕ} (hM₁ : 10 ≤ M₁) (hW : ∀ x ∉ W, ∀ y ∈ D.Ω 1, M₁ < Blocks.dinf x y)
    {F : GField G S.size} {V : Data G S} {α α' δ ε₁ : ℝ} (hε₁ : 0 ≤ ε₁) (hε₁a : ε₁ ≤ a₁v)
    (hV : IsRegularData hr D W V ε₁) (hF : restrict 𝒩 F ∈ regularFields D 𝒩 hG α) (hδ : 0 ≤ δ)
    (hVF : V.DeviationOnLayersLe D W (Data.averages hr F) δ) (hα' : 0 < α') (hα : α ≤ α')
    (hB₃ : B₃ * ε₁ ≤ α') :
    restrict 𝒩 ((axialMinimiser hr D W hG 𝔱 a₀v a₁v V).extend F) ∈
      regularFields D 𝒩 hG (6 * N * (α' + 4 * δ)) := by
  refine restrict_extend_mem_regularFields_of_close hW𝒩 hM₁ hW hα' hδ
    (regularFields_mono hB₃ (H.axialMinimiser_mem_regularFields 𝔱 hε₁ hε₁a hV)) ?_ ?_
  · rintro ⟨μ, x⟩ hb hx hxe
    have hdata := extend_background_apply_of_notMem_Ω_one
      (H.isMinimal_axialMinimiser 𝔱 (hV.mono hε₁a)).1.2 hx hxe
    rw [SupportField.extend_of_mem _ _ hb] at hdata
    obtain ⟨h₁, h₂⟩ := mem_bondsIn.1 hb
    have hdev := hVF 0 (Nat.zero_le _) (μ, x.cast S.cellNum_zero.symm)
      (DomainSeq.mem_layerBonds_zero_cast_iff.2 ⟨hx, hxe⟩)
      ((S.centre_cells_zero_cast x).symm ▸ h₁) ((S.centre_cells_zero_cast_add_unit x μ).symm ▸ h₂)
    rw [bondDeviation_le_ofReal_iff_norm_sub_le hδ, ← Data.background_apply V,
      ← Data.background_apply (Data.averages hr F), Data.background_averages] at hdev
    rw [hdata]
    exact (hs_le_opNorm (NeZero.pos N) _).trans hdev
  · intro p hp _
    have h := (restrict_mem_regularFields_iff F).1 hF |>.1 0 (Nat.zero_le _) p
    rw [DomainSeq.Ω_zero, inter_univ, div_self (S.spacing_pos 0).ne', one_pow, mul_one] at h
    exact (h hp).trans hα

/-! ### The centre -/

omit [NeZero R] in
/-- **Data near the averages of a regular field form a regular centre in whose polydisc the averages
lie** (Core, `def:chain-pair`(ii), `prop:chain-real`), for a sequence of domains with a support.

There are `c > 0` and `C ≥ 1`, depending on `G`, `r_G` and `L` only, with the following property.
Let `thm:minimiser` hold at the numbers `K` and `lem:support-moved-minimiser` at `Kd`, and let `D`
be a sequence of domains with the scale factor `L`, a block size `M ≥ LR₂M₁` and a separation
`R ≥ 27`, with a support `W`.  Let `0 ≤ ε ≤ c` and `C'_dε ≤ a^v_1`.  Let `F` be a gauge field which
is in `𝔘(α)` on `W`, let the data of the centre `Z` deviate by at most `δ` from the averages of `F`
at the bonds of the layers with both ends in `W`, and let `C(α + δ) ≤ ε`.  If the field of `Z` is
the minimal configuration of these data in the axial gauge, continued by `F`, the radius is `C_dε`
and the bound `B₆`, then `Z` is a centre for `F` (`DomainSeq.IsCentreFor`), the averages of `F` are
regular on `W` with `2L²α`, and the data of `Z` with `ε`.

* The averages of `F` are regular with `2L²α` (`lem:two-minimisers`(i)), and the data near them with
  `ε` (`exists_isRegularData_of_deviationOnLayersLe`).
* The minimal configuration of the data is a base of the background field at every continuation
  (`HasSupportMovedMinimiser`).
* The rows of the averages of `F` are at most `2δ ≤ C_dε`. -/
theorem exists_isCentreFor (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ 1 ≤ C ∧ ∀ {K : MinimiserConstants G r L} {Kd : BackgroundFieldNumbers},
      K.IsMinimalOrbit hr hG → HasSupportMovedMinimiser K hr hG Kd →
      ∀ {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R},
      D.FitsBlock L K.eM₁ K.R₂ → L * K.R₂ * K.M₁ ≤ S.L ^ e → 27 ≤ R →
      ∀ {heM₁ : K.eM₁ ≤ S.mT + S.k} (W : D.Support K.eM₁ heM₁ K.R₂) {ε : ℝ}, 0 ≤ ε → ε ≤ c →
      Kd.Cd' * ε ≤ K.a₁v →
      ∀ {F : GField G S.size} {α δ : ℝ}, 0 ≤ α → 0 ≤ δ → C * (α + δ) ≤ ε →
      restrict W.sites F ∈ regularFields D W.sites hG α →
      ∀ {Z : MinimiserCentre G S}, Z.data.DeviationOnLayersLe D W.sites (Data.averages hr F) δ →
      Z.field = (axialMinimiser hr D W.sites hG (TransportRule.mean S hr hG) K.a₀v K.a₁v
        Z.data).extend F →
      Z.radius = Kd.Cd * ε → Z.bound = Kd.B₆ →
      D.IsCentreFor hr hG W.sites K.a₀v K.a₁v Z F (2 * ((L : ℝ) ^ 2 * α)) ∧
        IsRegularData hr D W.sites Z.data ε := by
  obtain ⟨c₀, C₀, hc₀, hC₀, hpert⟩ := exists_isRegularData_of_deviationOnLayersLe hr hG L
  refine ⟨min c₀ (min r (1 / 2)), C₀ * (2 * (L : ℝ) ^ 2 + 1),
    lt_min hc₀ (lt_min hr.pos (by norm_num)),
    one_le_mul_of_one_le_of_one_le hC₀ (by nlinarith [sq_nonneg (L : ℝ)]), ?_⟩
  intro K Kd hK hbg S e he R _ D hD hM hR heM₁ W ε hε hεc hCd' F α δ hα hδ hαδ hF Z hZ
    hfield hradius hbound
  obtain rfl := hD.L_eq
  obtain ⟨hεc₀, hεr, hε₂⟩ : ε ≤ c₀ ∧ ε ≤ r ∧ ε ≤ 1 / 2 := by simpa only [le_min_iff] using hεc
  have H := hK.minimiserHyp hD W
  -- the numbers
  have hL2 : (1 : ℝ) ≤ (S.L : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast S.L_pos)
  have hLα : 0 ≤ (S.L : ℝ) ^ 2 * α := by positivity
  have hsum : C₀ * (2 * ((S.L : ℝ) ^ 2 * α) + δ) ≤ ε := by
    refine le_trans ?_ hαδ
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    nlinarith [mul_nonneg (sub_nonneg.2 hL2) hδ]
  have hε₁ : 0 ≤ 2 * ((S.L : ℝ) ^ 2 * α) + δ := by positivity
  have hle : 2 * ((S.L : ℝ) ^ 2 * α) + δ ≤ ε := (le_mul_of_one_le_left hε₁ hC₀).trans hsum
  have hα₂ : 2 * ((S.L : ℝ) ^ 2 * α) ≤ ε := by linarith
  have hδε : δ ≤ ε := by linarith
  have hδ₂ : 2 * δ ≤ ε := by
    have h3 : 1 * 2 ≤ C₀ * (2 * (S.L : ℝ) ^ 2 + 1) :=
      mul_le_mul hC₀ (by linarith) (by norm_num) (by linarith)
    nlinarith [mul_le_mul_of_nonneg_right h3 (add_nonneg hα hδ)]
  have hεa₁ : ε ≤ K.a₁v := Kd.le_of_Cd'_mul_le hε hCd'
  -- the averages of `F` and the data of the centre are regular
  have havg : IsRegularData hr D W.sites (Data.averages hr F) (2 * ((S.L : ℝ) ^ 2 * α)) := by
    have h := isRegularData_averages_extend_of_mem_regularFields hr D H.two_mul_L_le H.hasCollar D
      (fun _ ↦ subset_rfl) subset_rfl hG hα
      (K.le_regAvgSmallConst_of_two_mul_le (hα₂.trans hεa₁)) hF F
    rwa [extend_restrict] at h
  have hdata : IsRegularData hr D W.sites Z.data ε :=
    (hpert rfl D H.two_mul_L_le W (by have := K.two_le_eM₁; omega)
      (by have := K.twentyOne_mul_le_R₂; have := S.L_pos; omega) hε₁ (hle.trans hεc₀)
      (havg.mono (by linarith)) (hZ.mono (by linarith) subset_rfl)).mono hsum
  have hrestrict : restrict W.sites Z.field = axialMinimiser hr D W.sites hG
      (TransportRule.mean S hr hG) K.a₀v K.a₁v Z.data := by
    rw [hfield, restrict_extend]
  have hdev := hZ.symm
  exact ⟨{
    nonneg := by positivity
    le := hα₂.trans hεa₁
    isRegularData := havg
    isRegularCentre := {
      isRegularData := hdata.mono hεa₁
      restrict_field := hrestrict
      isBase := by
        rw [hradius, hbound]
        exact hbg D hD heM₁ W hM hR Z.data _ ε hε hCd' hdata
          (H.isMinimal_axialMinimiser _ (hdata.mono hεa₁)) Z.field hrestrict }
    dataRows_mem := hradius ▸ DomainSeq.dataRows_piecewise_mem_rowPolydisc hr hδ (hδε.trans hεr)
      (hδε.trans hε₂) (hδ₂.trans (le_mul_of_one_le_left hε Kd.one_le_Cd)) hdev
    norm_lt := fun c ↦ (hdev.norm_toLayer_piecewise_sub_one_le hδ c).trans_lt (by linarith) },
    hdata⟩

/-- **The centre for a sequence localised to a domain** (Core, `def:chain-pair`(iii)–(v),
`prop:chain-real`): `exists_isCentreFor` for the sequence `D₀` with a block size at least `M_c`,
localised to a union `Y` of cubes of the side `L M_c`, on the part in `Y` of a support `W₀` of `D₀`,
in the numbers `𝔟`.

The field `F` is in `𝔘(α)` of the sequence `D₀` on the support `W₀`; nothing is asked of it off the
support. -/
theorem exists_isCentreFor_localisedSeq (hr : G.IsLogRadius r) (L : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ 1 ≤ C ∧ ∀ {𝒞 : CubeSystem}, 𝒞.L = L → ∀ {𝔟 : BoundaryParams 𝒞 G}, 𝔟.r = r →
      ∀ {K : MinimiserConstants G 𝔟.r 𝒞.L} {Kd : BackgroundFieldNumbers}, 𝔟.IsOfMinimiser K →
      K.IsMinimalOrbit 𝔟.hr 𝔟.hG → HasSupportMovedMinimiser K 𝔟.hr 𝔟.hG Kd →
      ∀ {e : ℕ} {he : e ≤ 𝒞.mT} {D₀ : DomainSeq 𝒞.toScales e he 27}
      {heM₁ : K.eM₁ ≤ 𝒞.mT + 𝒞.k} (W₀ : D₀.Support K.eM₁ heM₁ K.R₂) (hle : 𝔟.eMc ≤ e) {n : ℕ}
      (hn : n ≤ 𝒞.k) {Y : Finset (Site 𝒞.size)} {hg : 𝔟.eMc + 1 ≤ 𝒞.mT + 𝒞.k},
      (𝒞.grid (𝔟.eMc + 1) hg).IsUnion Y → ∀ {ε : ℝ}, 0 ≤ ε → ε ≤ c → Kd.Cd' * ε ≤ 𝔟.a₁v →
      ∀ {F : GField G 𝒞.size} {α δ : ℝ}, 0 ≤ α → 0 ≤ δ → C * (α + δ) ≤ ε →
      restrict W₀.sites F ∈ regularFields D₀ W₀.sites 𝔟.hG α →
      ∀ {Z : MinimiserCentre G 𝒞.toScales},
      Z.data.DeviationOnLayersLe (D₀.localisedSeq 𝔟.eMc 𝔟.M₁ Y 𝔟.heMc hle le_rfl n hn)
        (Y ∩ W₀.sites) (Data.averages 𝔟.hr F) δ →
      Z.field = (axialMinimiser 𝔟.hr (D₀.localisedSeq 𝔟.eMc 𝔟.M₁ Y 𝔟.heMc hle le_rfl n hn)
        (Y ∩ W₀.sites) 𝔟.hG (TransportRule.mean 𝒞.toScales 𝔟.hr 𝔟.hG) 𝔟.a₀v 𝔟.a₁v
          Z.data).extend F →
      Z.radius = Kd.Cd * ε → Z.bound = Kd.B₆ →
      (D₀.localisedSeq 𝔟.eMc 𝔟.M₁ Y 𝔟.heMc hle le_rfl n hn).IsCentreFor 𝔟.hr 𝔟.hG (Y ∩ W₀.sites)
        𝔟.a₀v 𝔟.a₁v Z F (2 * ((L : ℝ) ^ 2 * α)) ∧
      IsRegularData 𝔟.hr (D₀.localisedSeq 𝔟.eMc 𝔟.M₁ Y 𝔟.heMc hle le_rfl n hn) (Y ∩ W₀.sites)
        Z.data ε := by
  by_cases hG : G.LieInput
  swap
  · exact ⟨1, 1, one_pos, le_rfl, fun {_} _ {𝔟} ↦ absurd 𝔟.hG hG⟩
  obtain ⟨c, C, hc, hC, h⟩ := exists_isCentreFor hr hG L
  refine ⟨c, C, hc, hC, fun {𝒞} hL {𝔟} h𝔟 {K Kd} hK hKo hbg {e he D₀ heM₁} W₀ hle {n} hn {Y hg}
    hY {ε} hε hεc hCd' {F α δ} hα hδ hαδ hF {Z} hZ hfield hradius hbound ↦ ?_⟩
  subst h𝔟 hL
  rw [hK.a₀v_eq, hK.a₁v_eq] at *
  have hM₁ : 0 < 𝔟.M₁ := hK.M₁_eq.symm ▸ K.M₁_pos
  exact h hKo hbg (K.fits_of_le rfl 𝔟.heMc hK.R₂_mul_M₁_le (by norm_num) le_rfl _)
    hK.L_mul_R₂_mul_M₁_le le_rfl (W₀.localisedInter hY (hK.eM₁_le_eMc.trans (Nat.le_succ _)) hM₁
      hK.R₂_mul_M₁_le) hε hεc hCd' hα hδ hαδ
    (regularFields_subset_of_Ω_subset (fun j ↦ DomainSeq.localisedSeq_Ω_subset j)
      (restrict_mem_regularFields_of_subset inter_subset_right hF)) hZ hfield hradius hbound

end CoreLean.WilsonLoop
