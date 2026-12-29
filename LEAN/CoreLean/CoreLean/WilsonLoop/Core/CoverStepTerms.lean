module

public import CoreLean.SmallFieldStep
public import CoreLean.WilsonLoop.Core.CoverGridMap
public import CoreLean.WilsonLoop.Core.OrderZeroGrid
public import CoreLean.WilsonLoop.Core.SmallDomainAgreement

/-!
# The terms of a step on two tori agree on the small domains

Core `thm:small-field-step`(ii) compares the new terms of two settings which correspond under a
grid map `τ`, if the old terms correspond (`WalkFamilies.TermsCorr`).  Let `p : 𝕋' → 𝕋` be the
covering of a torus by a larger one.  On a domain `Z` of `𝕋'` which is small in `𝕋` it is a grid map
(`Cover.IsCover.exists_gridMap`), and this file deduces from the theorem that the new families of
the steps on `𝕋'` and `𝕋` agree on the small domains (`Cover.AgreeOnSmallDomains`,
`eq:small-domain-agreement`), if the old ones do.  It is the step of the induction of
[WL] `lem:infinite-volume`(ii).

## Main statements

* `Cover.termsCorr_of_agreeOnSmallDomains`: **old families which agree on the small domains
  correspond under the covering**, in the sense of upstream's `TermsCorr`.
* `WalkFamilies.StepTheorem.agreeOnSmallDomains`: **the new families of the step agree** on the
  small domains, if the old ones do.
* `WalkFamilies.FluctStep.ZeroRegion.agreeOnSmallDomains`: so do the parts of order zero, for all
  old families ([WL] `lem:zero-coupling-family`).
* `WalkFamilies.old_space_region`: a threshold for `γ` below which grid maps carry the pairs of the
  spaces at the old scales to such pairs (`FluctStep.OldSpaceRegion`).

## Implementation notes

* The step is applied with the larger torus as the first setting.  A small domain of `𝕋'` is mapped
  injectively to `𝕋`, while a domain of `𝕋` need not lift to `𝕋'`; and the pairs of
  `AgreeOnSmallDomains` are the pull-backs from `𝕋`.
* `AgreeOnSmallDomains` speaks of the pairs `q` of the space of `pY` whose pull-back is in the space
  of `Y`.  `TermsCorr` assumes only the second, so that the first has to be proved: this is the
  descent of the regular representatives along `p`, upstream's `old_rep_map`, and the reason for
  the property `OldSpaceRegion`.  It holds for small `γ`, a number which is chosen before the torus.

## References

* Core `thm:small-field-step`(ii), `def:grid-maps`(i), `eq:step-family-region`,
  `eq:small-domain-agreement`, `lem:polarisation-covering`.
* [WL] `lem:infinite-volume`(ii), `lem:zero-coupling-family`.
-/

@[expose] public section

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

open Lattices SeqDom SequenceAverages SequenceIndex RetainedSmallField RetainedVariational
  RetainedGauge RetainedUnit MultiscaleAverages GridMaps Cover WalkFamilies

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {R₀ : SeqDom}
  {P₀ : DerivedConstants hG R₀.L} {ν : SettingNumbers}
  {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM d : ℕ} {ρ : RefNumbers} {α₀ α₁ E₀ : ℝ} {𝔫 : FluctNums}
  {𝒢 𝒢' : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM}
  {𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀} {𝒞' : StepCouplings ρ 𝒢' α₀ α₁ E₀}

/-! ### The spaces of pairs at the old scales -/

/-- **The transport of a gauge field along a grid map** (Core `def:grid-maps`): a gauge field `U`
on the bonds of `X` has a transport `U'` on the bonds of any `X'`, if the fine sites of `X` lie in
the domain of `τ`.  At the bonds of `X'` which are not images it is `1`. -/
theorem GridMaps.GridMap.exists_realCorr {X₀ : Set (Site (SequenceAverages.N0 𝒢.S))}
    (τ : GridMap 𝒢.S 𝒢'.S n X₀) {X : Set 𝒢.Tr} {X' : Set 𝒢'.Tr}
    (hX : RetainedSmallField.fineSet 𝒢.S X ⊆ X₀)
    (U : SupportedConfig 𝒢.S (RetainedSmallField.fineSet 𝒢.S X) N) :
    ∃ U' : SupportedConfig 𝒢'.S (RetainedSmallField.fineSet 𝒢'.S X') N,
      RealCorr 𝒢 𝒢' τ U U' := by
  classical
  refine ⟨fun b' ↦ if h : ∃ b : supportBondSet 𝒢.S (RetainedSmallField.fineSet 𝒢.S X),
    (τ.σ b.1.1, τ.map b.1.2) = b'.1 then U h.choose else 1, fun μ x h h' ↦ ?_⟩
  have h1 : ∃ b : supportBondSet 𝒢.S (RetainedSmallField.fineSet 𝒢.S X),
      (τ.σ b.1.1, τ.map b.1.2) = (τ.σ μ, τ.map x) := ⟨⟨(μ, x), h⟩, rfl⟩
  refine (dite_eq_left h1).trans (congrArg U (Subtype.ext (Prod.ext ?_ ?_)))
  · exact τ.σ.injective (congrArg Prod.fst h1.choose_spec)
  · exact τ.injOn (hX h1.choose.2.1) (hX h.1) (congrArg Prod.snd h1.choose_spec)

namespace WalkFamilies

/-- **A grid map carries the pairs of the spaces at the old scales to such pairs** (Core
`prop:activity-locality`, in the proof of `thm:small-field-step`(ii)): for a grid map `τ` of a
domain `Z` at the scale `n + 1` into the region of a second step with the same numbers, a domain
`Y ⊆ Z` at a scale `1 ≤ i ≤ n`, its image `Y'` and corresponding pairs `q`, `q'` on them, `q'` is in
the space of `Y'` if `q` is in the one of `Y`. -/
def FluctStep.OldSpaceRegion (_X : FluctStep 𝔫 𝒢 𝒞) : Prop :=
  ∀ {𝒢' : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM}
    {𝒞' : StepCouplings ρ 𝒢' α₀ α₁ E₀} (_X' : FluctStep 𝔫 𝒢' 𝒞'),
    𝒢'.Q.Br = 𝒢.Q.Br → ∀ Z, IsLocDomain 𝒢.S (n + 1) Z → Z.Nonempty →
    ∀ τ : GridMap 𝒢.S 𝒢'.S n (RetainedSmallField.fineSet 𝒢.S Z),
      (∀ x ∈ RetainedSmallField.fineSet 𝒢.S Z, 𝒢'.S.ef (τ.map x) ∈ 𝒢'.Λ) →
      ∀ i, 1 ≤ i → i ≤ n → ∀ Y ⊆ Z, IsLocDomain 𝒢.S i Y → ∀ Y', IsLocDomain 𝒢'.S i Y' →
        MapsOnto 𝒢 𝒢' τ Y Y' → ∀ q ∈ pairSpace₂ 𝒢.Q i Y α₀ α₁,
        ∀ q' : PairOn (N := N) 𝒢'.S Y', PairCorr 𝒢 𝒢' τ q q' →
          q' ∈ pairSpace₂ 𝒢'.Q i Y' α₀ α₁

/-- **A grid map of a polymer as upstream's data for the walks** (`ActGrid`): the
sizes are those of the two steps. -/
private def actGrid (X : FluctStep 𝔫 𝒢 𝒞) (X' : FluctStep 𝔫 𝒢' 𝒞')
    {W : Finset (scaleGrid 𝒢.S (n + 1)).Idx}
    (τ : GridMap 𝒢.S 𝒢'.S n (gfine 𝒢.S (n + 1) W)) (h : X.gs W ⊆ 𝒢.Λ)
    (h' : ∀ x ∈ gfine 𝒢.S (n + 1) W, 𝒢'.S.ef (τ.map x) ∈ 𝒢'.Λ) :
    ActGrid X.A X'.A W where
  hk := StepGrid.k_same 𝒢 𝒢'
  hL := StepGrid.L_same 𝒢 𝒢'
  hmM := StepGrid.mM_same 𝒢 𝒢'
  wide := 𝒢.wide
  wide' := 𝒢'.wide
  R4 := (by norm_num : 4 ≤ 27).trans 𝒢.step.sep
  R4' := (by norm_num : 4 ≤ 27).trans 𝒢'.step.sep
  τ := τ
  sub := fun _ hx ↦ X.inner.sub (h hx)
  sub' := fun x hx ↦ X'.inner.sub (h' x hx)
  RW_ge := X.walks.1
  mw_ge := X.walks.2.1
  hΩ := 𝒢.step.empty _ (Nat.lt_succ_self _)
  hΩ' := 𝒢'.step.empty _ (Nat.lt_succ_self _)
  RX_ge := X.walks.2.2.1
  RWX := X.walks.2.2.2.1
  γ_pos := X.dom.2.2.2.2.2.1
  γr_pos := X.walks.2.2.2.2

/-- **The threshold for `OldSpaceRegion`** (Core `prop:activity-locality`): upstream's
`old_rep_map` for a grid map of a domain, with the transport of the gauge field of a
representative (`GridMaps.GridMap.exists_realCorr`). -/
theorem old_space_region (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (R₀ : SeqDom)
    (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) (hh : 1 ≤ hS R₀)
    (hPG : GridGood G hG hGc hconn (hS R₀) hh P₀) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ {ν : SettingNumbers} {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ}
      {ρ : RefNumbers} {α₀ α₁ E₀ : ℝ} {𝔫 : FluctNums}
      {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM}
      {𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀} (X : FluctStep 𝔫 𝒢 𝒞),
      𝔫.γ ≤ γ₀ → P₀.ϱ ≤ ν.layer.ϱb → 2 * (27 + R₀.L) * R₀.L ^ ν.mc ≤ R₀.L ^ mM →
      𝒢.Λ = univ → X.SpaceRadii 𝒢.Q.Br α₀ α₁ → X.OldSpaceRegion := by
  obtain ⟨γ₀, hγ₀, H⟩ := old_rep_map hG hGc hconn R₀ P₀ hP₀ hh hPG
  refine ⟨γ₀, hγ₀, ?_⟩
  intro ν κ mm aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ E₀ 𝔫 𝒢 𝒞 X hγ hϱ hM hΛ hR
    𝒢' 𝒞' X' hQ Z hZ hZn τ hτ i h1 h2 Y hYZ hY Y' hY' hon q ⟨U, A', hq⟩ q' hqq
  obtain ⟨W, rfl⟩ : ∃ W : Finset (scaleGrid 𝒢.S (n + 1)).Idx, Z = X.gs W :=
    ⟨_, (gset_cubesIn 𝒢.step.lt_k hZ.isCubeUnion).symm⟩
  obtain ⟨U', hU⟩ := τ.exists_realCorr (𝒢 := 𝒢) (𝒢' := 𝒢') (X' := Y')
    (preimage_mono (f := 𝒢.S.ef) hYZ) U
  obtain ⟨A'', h⟩ := H X X' hγ hϱ hM hQ hR (actGrid X X' (W := W) τ (hΛ ▸ subset_univ _) hτ)
    i h1 h2 Y hYZ hY Y' hY' hon q U A' hq q' U' hqq hU
  exact ⟨U', A'', h⟩

end WalkFamilies

/-! ### The old families -/

namespace Cover

/-- **A pair which corresponds to a pair `q'` under the covering is the pull-back of `q'`** (Core
`lem:polarisation-covering`); the converse is `pairCorr_pullPair`. -/
theorem eq_pullPair_of_pairCorr (hc : IsCover 𝒢.S 𝒢'.S d)
    {X₀ : Set (Site (SequenceAverages.N0 𝒢'.S))} (τ : GridMap 𝒢'.S 𝒢.S n X₀) (hσ : τ.σ = 1)
    (hτ : τ.map = criticalRegularPeriodReduction (coverDvd hc 0)) {Y : Set 𝒢'.Tr} {Y' : Set 𝒢.Tr}
    (hY : MapsOnto 𝒢' 𝒢 τ Y Y') {q : PairOn (N := N) 𝒢'.S Y} {q' : PairOn (N := N) 𝒢.S Y'}
    (h : PairCorr 𝒢' 𝒢 τ q q') : q = pullPair hc Y q' := by
  have h' := pairCorr_pullPair hc τ hσ hτ Y q'
  have key (b : XBonds 𝒢'.S Y) :
      q.1 b = (pullPair hc Y q').1 b ∧ q.2 b = (pullPair hc Y q').2 b := by
    obtain ⟨⟨μ, x⟩, hb⟩ := b
    have hb' : (τ.σ μ, τ.map x) ∈ supportBondSet 𝒢.S (RetainedSmallField.fineSet 𝒢.S Y') := by
      refine ⟨hY.subset ⟨x, hb.1, rfl⟩, hY.subset ⟨x + unit _ μ, hb.2, ?_⟩⟩
      rw [hσ, hτ, red_add, red_unit]
      rfl
    exact ⟨(h μ x hb hb').1.symm.trans (h' μ x hb hb').1,
      (h μ x hb hb').2.symm.trans (h' μ x hb hb').2⟩
  exact Prod.ext (funext fun b ↦ (key b).1) (funext fun b ↦ (key b).2)

/-- **Old families which agree on the small domains correspond under the covering** (Core
`thm:small-field-step`(ii), its hypothesis; `eq:small-domain-agreement`): upstream's `TermsCorr` on
a domain `Z` of the larger torus which is small in the smaller one, for the covering `τ`, if pairs
of the spaces of the domains in `Z` correspond to pairs of the spaces of the images
(`FluctStep.OldSpaceRegion`). -/
theorem termsCorr_of_agreeOnSmallDomains (hc : IsCover 𝒢.S 𝒢'.S d)
    {X₀ : Set (Site (SequenceAverages.N0 𝒢'.S))} (τ : GridMap 𝒢'.S 𝒢.S n X₀) (hσ : τ.σ = 1)
    (hτ : τ.map = criticalRegularPeriodReduction (coverDvd hc 0)) {Z : Set 𝒢'.Tr}
    (hsm : SmallIn (ellT 𝒢'.S.L 𝒢'.S.mT) (ellT 𝒢.S.L 𝒢.S.mT) Z)
    (hsp : ∀ i, 1 ≤ i → i ≤ n → ∀ Y ⊆ Z, IsLocDomain 𝒢'.S i Y → ∀ Y', IsLocDomain 𝒢.S i Y' →
      MapsOnto 𝒢' 𝒢 τ Y Y' → ∀ q ∈ pairSpace₂ 𝒢'.Q i Y α₀ α₁,
      ∀ q' : PairOn (N := N) 𝒢.S Y', PairCorr 𝒢' 𝒢 τ q q' → q' ∈ pairSpace₂ 𝒢.Q i Y' α₀ α₁)
    (hag : ∀ i, 1 ≤ i → i ≤ n →
      AgreeOnSmallDomains hc 𝒢.Q 𝒢'.Q i α₀ α₁ (𝒞.T i).E (𝒞'.T i).E) :
    TermsCorr 𝒢' 𝒢 𝒞' 𝒞 τ Z := by
  intro i h1 h2 Y hYZ hY Y' hY' hon x hx hxT q hq q' hqq _
  obtain ⟨c, s, hs, hsub⟩ := hsm
  obtain ⟨hπ, H⟩ := hag i h1 h2 Y hY ⟨c, s, hs, hYZ.trans hsub⟩
  have hon' : τ.map '' RetainedSmallField.fineSet 𝒢'.S Y =
      RetainedSmallField.fineSet 𝒢.S (torCovT (coverMul hc) '' Y) := by
    rw [hτ]
    exact fineSet_cover hc Y
  have hfs := hon.symm.trans hon'
  have hmn : 𝒢.S.mM + i ≤ 𝒢.S.mT + 𝒢.S.k := by
    have := 𝒢.S.mM_le
    have := 𝒢.step.lt_k
    omega
  obtain rfl : Y' = torCovT (coverMul hc) '' Y :=
    (cubeUnion_sub hmn hY'.isCubeUnion hπ.isCubeUnion hfs.subset).antisymm
      (cubeUnion_sub hmn hπ.isCubeUnion hY'.isCubeUnion hfs.ge)
  have hq' := hsp i h1 h2 Y hYZ hY _ hY' hon q ((𝒞'.T i).dom.set_sub Y hq) q' hqq
  obtain rfl := eq_pullPair_of_pairCorr hc τ hσ hτ hon hqq
  have h := H (𝒢'.S.ef x) ⟨hxT, hx⟩ q' hq' ((𝒞'.T i).dom.set_sub _ hq)
  rw [h, ef_cover hc, hτ]

/-- **The covering as a grid map of a small domain onto its image** (Core `def:grid-maps`(i)):
`IsCover.exists_gridMap` for the settings of the step on the two tori. -/
theorem exists_gridMap_mapsOnto (hc : IsCover 𝒢.S 𝒢'.S d) {j : ℕ} {Z : Set 𝒢'.Tr}
    (hZ : IsLocDomain 𝒢'.S j Z) (hsm : SmallIn (ellT 𝒢'.S.L 𝒢'.S.mT) (ellT 𝒢.S.L 𝒢.S.mT) Z) :
    ∃ τ : GridMap 𝒢'.S 𝒢.S n (RetainedSmallField.fineSet 𝒢'.S Z), τ.σ = 1 ∧
      τ.map = criticalRegularPeriodReduction (coverDvd hc 0) ∧
      MapsOnto 𝒢' 𝒢 τ Z (torCovT (coverMul hc) '' Z) := by
  obtain ⟨τ, hσ, hτ⟩ := hc.exists_gridMap (n := n) hZ.isCubeUnion hsm
  refine ⟨τ, hσ, hτ, ?_⟩
  unfold MapsOnto
  rw [hτ]
  exact fineSet_cover hc Z

end Cover

/-! ### The new families -/

namespace WalkFamilies

/-- **The families of order zero of two tori agree on the small domains** ([WL]
`lem:zero-coupling-family`, `lem:infinite-volume`(ii); Core `lem:pair-terms`(iii)), for steps with
the same numbers `𝔫` on a torus and on one which covers it.  The old families, couplings and
cut-offs of the two steps are arbitrary. -/
theorem FluctStep.ZeroRegion.agreeOnSmallDomains {X : FluctStep 𝔫 𝒢 𝒞} {X' : FluctStep 𝔫 𝒢' 𝒞'}
    (h : X'.ZeroRegion) (hc : IsCover 𝒢.S 𝒢'.S d) (hBr : 𝒢.Q.Br = 𝒢'.Q.Br) (hΛ : 𝒢.Λ = univ) :
    AgreeOnSmallDomains hc 𝒢.Q 𝒢'.Q (n + 1) α₀ α₁ (X.zeroE 𝒢.Q.Br 𝒢.Q.one_le_Br)
      (X'.zeroE 𝒢'.Q.Br 𝒢'.Q.one_le_Br) := by
  intro Z hZ hsm
  have hZ' := hc.isLocDomain_image hZ
  refine ⟨hZ', fun z hz q _ hq' ↦ ?_⟩
  obtain ⟨τ, hσ, hτ, hon⟩ := exists_gridMap_mapsOnto hc hZ hsm
  have H := (h X hBr Z hZ ⟨z, hz.2⟩ τ _ hZ'.isCubeUnion (hΛ ▸ subset_univ _) hon _ hq' (Or.inl hσ)
    q (pairCorr_pullPair hc τ hσ hτ Z q)).2.2 z (torCovT (coverMul hc) z)
  simp only [hBr, H]

/-- **The new families of the steps on two tori agree on the small domains** (Core
`thm:small-field-step`(ii), `eq:step-family-region`, `eq:small-domain-agreement`; [WL]
`lem:infinite-volume`(ii)): let `X` and `X'` be steps with the same numbers `𝔫` and potentials `𝒱`,
the same coupling, coefficients and cut-off function, on a torus and on one which covers it.  If
their old families agree on the small domains at the scales `1 ≤ i ≤ n`, then so do the new families
at the scale `n + 1`.  Of the step on the larger torus we need the conclusions of the theorem and
that grid maps carry the spaces of pairs at the old scales to such spaces; the old families of the
step on the smaller torus are given on the whole spaces (`OldFamily.IsFull`), as regular terms are
(`RegularTerms.isFull`), which upstream's `StepTheorem.region` asks of the second setting. -/
theorem StepTheorem.agreeOnSmallDomains {X : FluctStep 𝔫 𝒢 𝒞} {X' : FluctStep 𝔫 𝒢' 𝒞'}
    {𝒱 : LAPots 𝔫 hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ E₀} (h : StepTheorem X' 𝒱)
    (hsp : X'.OldSpaceRegion) (hfull : ∀ j, (𝒞.T j).IsFull) (hc : IsCover 𝒢.S 𝒢'.S d)
    (hBr : 𝒢.Q.Br = 𝒢'.Q.Br)
    (hΛ : 𝒢.Λ = univ) (hg : 𝒞.g = 𝒞'.g) (hβ : ∀ i, 1 ≤ i → i ≤ n → 𝒞.β i = 𝒞'.β i)
    (hχ : ∀ b b', X.cut.χ b = X'.cut.χ b')
    (hag : ∀ i, 1 ≤ i → i ≤ n →
      AgreeOnSmallDomains hc 𝒢.Q 𝒢'.Q i α₀ α₁ (𝒞.T i).E (𝒞'.T i).E) :
    AgreeOnSmallDomains hc 𝒢.Q 𝒢'.Q (n + 1) α₀ α₁ (X.newE 𝒱 𝒢.Q.Br 𝒢.Q.one_le_Br)
      (X'.newE 𝒱 𝒢'.Q.Br 𝒢'.Q.one_le_Br) := by
  intro Z hZ hsm
  have hZ' := hc.isLocDomain_image hZ
  have hΛ' (s : Set 𝒢.Tr) : s ⊆ 𝒢.Λ := hΛ ▸ subset_univ s
  refine ⟨hZ', fun z hz q _ hq' ↦ ?_⟩
  obtain ⟨τ, hσ, hτ, hon⟩ := exists_gridMap_mapsOnto hc hZ hsm
  have hT : TermsCorr 𝒢' 𝒢 𝒞' 𝒞 τ Z := termsCorr_of_agreeOnSmallDomains hc τ hσ hτ hsm
    (hsp X hBr Z hZ ⟨z, hz.2⟩ τ fun _ _ ↦ hΛ' univ (mem_univ _)) hag
  have H := (h.region X hfull hBr hg hβ (fun b b' ↦ hχ b' b) Z hZ ⟨z, hz.2⟩ τ hσ _ hZ' (hΛ' _)
    hon hT _ hq' q (pairCorr_pullPair hc τ hσ hτ Z q)).2.2 z (torCovT (coverMul hc) z)
  simp only [hBr, H]

end WalkFamilies

end CoreLean

end
