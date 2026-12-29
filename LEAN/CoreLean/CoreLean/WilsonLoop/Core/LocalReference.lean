module

public import CoreLean.WilsonLoop.Core.CollarFlow
public import CoreLean.WilsonLoop.Core.EnlargeSitesDistance
public import CoreLean.WilsonLoop.Core.MinimiserRegime
public import CoreLean.WilsonLoop.Core.RegularFieldsRestrict

/-!
# Regular gauge fields and minimisers as reference fields

The estimates for the minimisers of localised sequences (Core, `Continuum Limit
Drafts/BALABAN_CORE.tex`, `sec:chain-estimates`) are made near a reference field
(`IsReferenceField`).  `lem:local-reference`(i) says that a gauge field with small plaquettes and a
small current is one, and `lem:reference-field`(i) concludes it for the minimal configurations of a
coarser sequence.  This file states the first as a proposition on its two numbers `c_R` and `C_R`,
states that there are such numbers, and proves the second from it.

## Main definitions

* `CoreLean.WilsonLoop.MinimiserConstants.IsLocalReferenceConstants`: **`lem:local-reference`(i)**
  holds with the numbers `c_R` and `C_R`.

## Main statements

* `CoreLean.WilsonLoop.DomainSeq.isRefinement_localisedSetting`: the sequence localised to a domain
  `Y'` is a refinement of the given sequence on `Y'`.
* `CoreLean.WilsonLoop.LocalisedSetting.IsRefinement.siteNbhd_subset_X`: the set `N` of
  `lem:local-reference` is `Y°^∼`.
* `CoreLean.WilsonLoop.MinimiserConstants.eventually_exists_isLocalReferenceConstants`:
  **`lem:local-reference`(i)** for `L ≥ 28`, with the numbers `c_R`, `C_R` in the form of the Core
  (`sorry`: the maintainers' area).
* `CoreLean.WilsonLoop.MinimiserConstants.IsLocalReferenceConstants.isReferenceField_restrict`,
  `isReferenceField_axialMinimiser`: **`lem:reference-field`(i)**.

## Implementation notes

* **One clause for the two sequences.**  The Core states the lemma for the sequence localised to
  `Y'` and for a refinement on a subset of `Y'`.  The first is a case of the second
  (`isRefinement_localisedSetting`), as the Core remarks after (G2).
* **The set `N`** of the Core consists of the points of `Y'^∼` and of those within `M_c a_n` of
  `Y'`.  These lie in `Y'^∼`, whose cubes have the side `M a_n ≥ M_c a_n` (`siteNbhd_subset_X`).
  So `N` is the set `X` of the setting.

## References

* Core `lem:local-reference`, `lem:reference-field`, `def:regular-fields`, `eq:unit-gauge`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ}

/-! ### The restriction of regular fields -/

/-- **A regular field is regular on a smaller set for a sequence whose domains are smaller there**
(Core, the proof of `lem:reference-field`(i)): only the parts of the domains in the smaller set
enter. -/
theorem restrict_mem_regularFields_of_inter_subset {G : GaugeGroup N} {D : DomainSeq S e he R}
    {D' : DomainSeq S e' he' R'} {W W' : Finset (Site S.size)} {hG : G.LieInput} {α : ℝ}
    (hW : W' ⊆ W) (hΩ : ∀ j, D'.Ω j ∩ W' ⊆ D.Ω j) {F : GField G S.size}
    (hF : SupportField.restrict W F ∈ regularFields D W hG α) :
    SupportField.restrict W' F ∈ regularFields D' W' hG α := by
  rw [restrict_mem_regularFields_iff] at hF ⊢
  refine ⟨fun j hj p hp ↦ hF.1 j hj p (plaquettesIn_mono (fun x hx ↦ ?_) hp),
    fun j hj b hb hbj ↦ hF.2 j hj b (innerBondsIn_mono hW hb) ?_⟩
  · obtain ⟨h₁, h₂⟩ := mem_inter.1 hx
    exact mem_inter.2 ⟨hW h₁, hΩ j (mem_inter.2 ⟨h₂, h₁⟩)⟩
  · have hb' := mem_bondsIn.1 (innerBondsIn_subset_bondsIn W' hb)
    have hbj' := mem_bondsIn.1 hbj
    exact mem_bondsIn.2 ⟨hΩ j (mem_inter.2 ⟨hbj'.1, hb'.1⟩), hΩ j (mem_inter.2 ⟨hbj'.2, hb'.2⟩)⟩

/-! ### The localised sequence is a refinement -/

/-- **The sequence localised to a domain `Y'` is a refinement of the given sequence on `Y'`** (Core,
the remark after (G2): "with `σ = M a_n`"). -/
theorem DomainSeq.isRefinement_localisedSetting {D : DomainSeq S e he R} {eMc M₁ : ℕ}
    {Y : Finset (Site S.size)} {heMc : eMc ≤ S.mT} {heMc_le : eMc ≤ e} {hR : 27 ≤ R} {n : ℕ}
    {hn : n ≤ S.k} {hD : D.Ω (n + 1) = ∅} {g : CubeGrid S.size} {hg : 2 * S.L ^ n ≤ g.side}
    (hY : Y ∈ g.domainSites) :
    (D.localisedSetting eMc M₁ Y heMc heMc_le hR n hn hD g hg).IsRefinement M₁ n g Y where
  Ω_succ := hD
  mem_domainSites := hY
  Y_subset := subset_rfl
  Ω_subset_minimalΩ i := inter_subset_right
  X_eq := rfl
  exists_grid x _ _ := by
    refine ⟨g, ?_, Y, ?_, fun _ _ ↦ Iff.rfl⟩
    · have hsc : D.toDomSeq.sc x ≤ n := by
        by_contra! h
        exact notMem_empty x (hD ▸ D.Ω_anti (Nat.succ_le_of_lt h) (D.toDomSeq.mem_sc x))
      calc S.L ^ D.toDomSeq.sc x ≤ S.L ^ n := Nat.pow_le_pow_right S.L_pos hsc
        _ ≤ 2 * g.side := by omega
    · obtain ⟨T, -, rfl⟩ := CubeGrid.mem_domainSites.1 hY
      exact g.isUnion_unionSites T

/-- **The set `N` of `lem:local-reference` lies in `Y°^∼`** (Core): the sites within a distance `s`
of `Y°`, at most the side of the grid. -/
theorem LocalisedSetting.IsRefinement.siteNbhd_subset_X {𝔖 : LocalisedSetting he R he' R'}
    {M₁ n s : ℕ} {g : CubeGrid S.size} {Y₀ : Finset (Site S.size)}
    (h : 𝔖.IsRefinement M₁ n g Y₀) (hs : s ≤ g.side) : siteNbhd Y₀ s ⊆ 𝔖.X := by
  rw [h.X_eq]
  exact (siteNbhd_mono subset_rfl (by omega)).trans (g.siteNbhd_subset_enlargeSites 1 Y₀)

/-! ### `lem:local-reference`(i) -/

namespace MinimiserConstants

variable {G : GaugeGroup N} {r : ℝ} {L : ℕ}

/-- **`lem:local-reference`(i) holds with the numbers `c_R` and `C_R`** (Core), for the numbers `K`
of `thm:minimiser` and the block size `M_c = L^{eMc}` of the localised sequences.  Let `𝔖` be a
refinement, with a support as in `def:support`, of the given sequence `{Ω_i}_{i ≤ n}` on a subset
`Y'` of a domain `Y°` of `𝐃_n`; the sequence localised to `Y°` is one
(`DomainSeq.isRefinement_localisedSetting`).  Let `U` be a gauge field on the bonds of
`N = Y°^∼` (`LocalisedSetting.IsRefinement.siteNbhd_subset_X`) which satisfies `eq:local-reference`
with a number `α ≤ c_R`: `|U(∂p) - 1| ≤ α(a₀/a_j)²` and `‖J(U)(b)‖ ≤ α a_j⁻³` for the plaquettes and
the bonds in `Ω_j`.  Then `U` is a reference field with the constant `C_R α`.

In the Core `c_R = c'₅/(22L³M_c)` and `C_R = 9B'₂L³R₁M₁`, with the numbers of
`prop:landau-variants`.  So `C_R` depends on `L`, `G` and the numbers `K` and not on `M_c`, `c_R`
depends on `M_c` as well, and neither depends on the torus, the orders `n ≤ k`, the block size `M`,
the domains or the field.

This proposition is the interface which `lem:local-reference`(i) is to meet: the lemma is in the
maintainers' area, who own its proof, and `eventually_exists_isLocalReferenceConstants` states that
there are such numbers.  Of the Core's cases it has those with `n ≥ 1` and `M ≥ L²M_c` for the grid
`π_n` of the side `M a_n`; the Core allows the grid of the side `(M/L)a_n`, with `M/L ≥ L M_c`, as
well. -/
structure IsLocalReferenceConstants [NeZero N] [CompactSpace G.carrier]
    (K : MinimiserConstants G r L) (hG : G.LieInput) (eMc : ℕ) (cR CR : ℝ) : Prop where
  pos : 0 < cR
  nonneg : 0 ≤ CR
  isReferenceField : ∀ {S : Scales}, S.L = L → ∀ {e R : ℕ} {he : e ≤ S.mT} {heMc : eMc ≤ S.mT}
    {𝔖 : LocalisedSetting he R heMc 27}, eMc ≤ e → 27 ≤ R → ∀ {n : ℕ}, n ≤ S.k → 1 ≤ n →
    ∀ {eM : ℕ} {heM : eM + n ≤ S.mT + S.k}, eMc + 2 ≤ eM → ∀ {Y₀ : Finset (Site S.size)},
    𝔖.IsRefinement K.M₁ n (S.grid (eM + n) heM) Y₀ → (∃ heM₁, 𝔖.IsSupport K.eM₁ heM₁ K.R₂) →
    ∀ {α : ℝ}, 0 ≤ α → α ≤ cR → ∀ {U : SupportField G 𝔖.X}, U ∈ regularFields 𝔖.D 𝔖.X hG α →
    IsReferenceField 𝔖 hG (CR * α) U

/-- **`lem:local-reference`(i)** (Core): for a compact connected group, `L ≥ 28`, and the numbers
`K` of `thm:minimiser` beyond some thresholds, there are numbers `R₁ ≤ R₂`, `c'₅ > 0` and `B'₂ ≥ 0`
(in the Core those of `prop:landau-variants`), such that for every block size `M_c = L^{eMc}` with
the first condition `L(R₂ + 1)M₁ ≤ M_c` of `eq:layer-condition` a regular gauge field is a
reference field, with `c_R = c'₅/(22L³M_c)` and `C_R = 9B'₂L³R₁M₁`.

The Core assumes `L ≥ 28` from `sec:small-field` on, and `prop:landau-variants` rests on it by
`thm:landau-gauge` and `thm:landau-operators`.

As in the Core, `C_R` does not depend on `M_c`, and the proof of (i) reads no other condition on
`M_c`.  The Core fixes `M₁` and `R₁` with `L` and `G`; here `M₁`, as `R₂`, belongs to `K`, and `R₁`,
`c'₅` and `B'₂` are chosen after `K`.

`sorry`: the maintainers' area, who own the proof; stated here as the interface which the
configurations of a component use.  The Core's proof: a cube at the scale `a_j` near `Ω_j`, with the
collar of the width `R₁M₁a_j`, lies in `Ω_{j-1}`, where `eq:local-reference` holds with `L³α` in the
units of `a_j`.  So `prop:landau-variants` gives the gauges, for the cubes of the units with
`M' = 3M₁` and for those of the class with `M' ≤ 22M_c`. -/
theorem eventually_exists_isLocalReferenceConstants [NeZero N] [CompactSpace G.carrier]
    [ConnectedSpace G.carrier] (hr : G.IsLogRadius r) (hG : G.LieInput) (hL : 28 ≤ L) :
    ∀ᶠ K in orbitRegime L hr hG, ∃ (R₁ : ℕ) (c₅ B₂ : ℝ), R₁ ≤ K.R₂ ∧ 0 < c₅ ∧ 0 ≤ B₂ ∧
      ∀ eMc : ℕ, L * (K.R₂ + 1) * K.M₁ ≤ L ^ eMc →
        K.IsLocalReferenceConstants hG eMc (c₅ / (22 * (L : ℝ) ^ 3 * (L : ℝ) ^ eMc))
          (9 * B₂ * (L : ℝ) ^ 3 * R₁ * K.M₁) := by
  sorry

/-! ### `lem:reference-field`(i) -/

namespace IsLocalReferenceConstants

variable [NeZero N] [CompactSpace G.carrier] {K : MinimiserConstants G r L} {hG : G.LieInput}
  {eMc : ℕ} {cR CR : ℝ}

/-- **A regular field of a coarser sequence is a reference field** (Core, the proof of
`lem:reference-field`(i)).  Let `{Ω¹_i}` be a sequence of domains with `Ω_i ∩ N ⊆ Ω¹_i` for
`1 ≤ i ≤ n`, and let a gauge field lie in `𝔘(α)` of this sequence on a set which contains
`N = Y°^∼`, with `α ≤ c_R`.  Then its restriction to `Y°^∼` is a reference field with the constant
`C_R α`. -/
theorem isReferenceField_restrict (h : K.IsLocalReferenceConstants hG eMc cR CR) (hL : S.L = L)
    {heMc : eMc ≤ S.mT} {𝔖 : LocalisedSetting he R heMc 27} (heMc_le : eMc ≤ e) (hR : 27 ≤ R)
    {n : ℕ} (hn : n ≤ S.k) (hn₁ : 1 ≤ n) {eM : ℕ} {heM : eM + n ≤ S.mT + S.k} (hM : eMc + 2 ≤ eM)
    {Y₀ : Finset (Site S.size)} (h𝔖 : 𝔖.IsRefinement K.M₁ n (S.grid (eM + n) heM) Y₀)
    (hsupp : ∃ heM₁, 𝔖.IsSupport K.eM₁ heM₁ K.R₂) {e₁ R₁ : ℕ} {he₁ : e₁ ≤ S.mT}
    {D₁ : DomainSeq S e₁ he₁ R₁} {W : Finset (Site S.size)} (hW : 𝔖.X ⊆ W)
    (hΩ : ∀ i, 1 ≤ i → i ≤ n → 𝔖.D.Ω i ∩ 𝔖.X ⊆ D₁.Ω i) {α : ℝ} (hα : 0 ≤ α) (hαc : α ≤ cR)
    {F : GField G S.size} (hF : SupportField.restrict W F ∈ regularFields D₁ W hG α) :
    IsReferenceField 𝔖 hG (CR * α) (SupportField.restrict 𝔖.X F) := by
  refine h.isReferenceField hL heMc_le hR hn hn₁ hM h𝔖 hsupp hα hαc
    (restrict_mem_regularFields_of_inter_subset hW (fun i ↦ ?_) hF)
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp [D₁.Ω_zero]
  · by_cases hin : i ≤ n
    · exact hΩ i hi hin
    · have : 𝔖.D.Ω i = ∅ := subset_empty.1 (h𝔖.Ω_succ ▸ 𝔖.D.Ω_anti (by omega))
      simp [this]

/-- **The minimal configurations of a coarser sequence are reference fields** (Core,
`lem:reference-field`(i)): let `Û` be, on a set which contains `N = Y°^∼`, the minimal
configuration in the axial gauge of a sequence `{Ω¹_i}` with `Ω_i ∩ N ⊆ Ω¹_i` for `1 ≤ i ≤ n`, for
data which is regular with a constant `ε₁`, `B₃ε₁ ≤ c_R`.  Then its restriction to `Y°^∼` is a
reference field with the constant `C_R B₃ ε₁`, the Core's `C_Q ε₁`. -/
theorem isReferenceField_axialMinimiser
    (h : K.IsLocalReferenceConstants hG eMc cR CR) (hL : S.L = L) {heMc : eMc ≤ S.mT}
    {𝔖 : LocalisedSetting he R heMc 27} (heMc_le : eMc ≤ e) (hR : 27 ≤ R)
    {n : ℕ} (hn : n ≤ S.k) (hn₁ : 1 ≤ n) {eM : ℕ} {heM : eM + n ≤ S.mT + S.k} (hM : eMc + 2 ≤ eM)
    {Y₀ : Finset (Site S.size)} (h𝔖 : 𝔖.IsRefinement K.M₁ n (S.grid (eM + n) heM) Y₀)
    (hsupp : ∃ heM₁, 𝔖.IsSupport K.eM₁ heM₁ K.R₂) {e₁ R₁ : ℕ} [NeZero R₁]
    {he₁ : e₁ ≤ S.mT} {D₁ : DomainSeq S e₁ he₁ R₁} {W : Finset (Site S.size)} (hW : 𝔖.X ⊆ W)
    (hΩ : ∀ i, 1 ≤ i → i ≤ n → 𝔖.D.Ω i ∩ 𝔖.X ⊆ D₁.Ω i) {r' : ℝ} {hr : G.IsLogRadius r'}
    {a₀v a₁v B₃ : ℝ} (H : D₁.MinimiserUniquenessHyp hr W hG a₀v a₁v B₃) (hB₃ : 0 ≤ B₃)
    {ε₁ : ℝ} (hε₁ : 0 ≤ ε₁) (hεa : ε₁ ≤ a₁v) (hεc : B₃ * ε₁ ≤ cR) {V : Data G S}
    (hV : IsRegularData hr D₁ W V ε₁) (𝔱 : TransportRule G S) {F : GField G S.size}
    (hF : SupportField.restrict W F = axialMinimiser hr D₁ W hG 𝔱 a₀v a₁v V) :
    IsReferenceField 𝔖 hG (CR * (B₃ * ε₁)) (SupportField.restrict 𝔖.X F) :=
  h.isReferenceField_restrict hL heMc_le hR hn hn₁ hM h𝔖 hsupp hW hΩ (mul_nonneg hB₃ hε₁) hεc
    (hF ▸ H.axialMinimiser_mem_regularFields 𝔱 hε₁ hεa hV)

end IsLocalReferenceConstants

end MinimiserConstants

end CoreLean.WilsonLoop
