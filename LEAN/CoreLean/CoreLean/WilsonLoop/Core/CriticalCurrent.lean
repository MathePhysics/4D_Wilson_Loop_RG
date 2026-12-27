module

public import CoreLean.RetainedSupportedCriticalCurrent
public import CoreLean.WilsonLoop.Core.CriticalFields

/-!
# The current of a critical field — `lem:critical-current` of the Core

`lem:critical-current` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, and its proof)
bounds the current of a critical field by its plaquettes: there are numbers `c_b > 0` and `C_J`,
depending on `L` and `G` only, such that for `RM ≥ 4L`, a set `W` of fine sites which contains the
blocks of the ends of the bonds of `𝐁₁^W` and the supports of their test fields, and a field `U`
on `W` with `|U(∂p) - 1| ≤ ε_p (a₀/a_j)²` at the plaquettes of `W` in `Ω_j`, `ε_p ≤ c_b`, for
which `⟨δA, J_W(U)⟩ = 0` for every `1`-form `δA` on the bonds of `W` with values in `𝔤` and
`Q(U) δA = 0` on `𝐁₁^W`,

`|J_W(U)(b)| ≤ C_J ε_p a_j^{-3}` at the bonds `b` of `W` in `Ω_j`.

For `W = 𝕋` the current `J_W(U)` is the current `J(U)`.

## Main definitions

* `CoreLean.WilsonLoop.IsStationary`: the hypothesis of the lemma on `U`, `⟨δA, J_W(U)⟩ = 0`
  for the forms `δA` with values in `𝔤`, vanishing off `W`, with `Q(U) δA = 0` on `𝐁₁^W`; the
  second condition of `IsCritical` (`def:minimal`(i)).
* `CoreLean.WilsonLoop.CriticalCurrentBound`: the conclusion of `lem:critical-current` on `W`, for
  given numbers `c_b` and `C_J`.
* `CoreLean.WilsonLoop.DomainSeq.supportCurrent`: the current `J_W(U)` of the plaquettes of `W`.
* `CoreLean.WilsonLoop.DomainSeq.CriticalCurrentSupport`: the hypothesis of the lemma on `W`, that
  it contains the blocks of the ends and the test fields of its layer bonds.

## Main statements

* `CoreLean.WilsonLoop.exists_criticalCurrent_le`: **`lem:critical-current`**, `J_W(U)` bounded
  at every bond of `W ∩ Ω_j`, from upstream's proof of the lemma,
  `CoreLean.RetainedVariational.retained_critical_current`.
* `CoreLean.WilsonLoop.DomainSeq.supportCurrent_eq_current`: at the inner bonds of `W`, `J_W(U)`
  is the current `J(U)`; on the torus everywhere (`DomainSeq.supportCurrent_univ`).
* `CoreLean.WilsonLoop.exists_criticalCurrentBound`: the lemma on every set `W` with upstream's
  collar (in particular on a support, `DomainSeq.Support.supportCollar`, and on the torus,
  `DomainSeq.supportCollar_univ` in `Core/TorusProblemBridge.lean`), at the inner bonds of `W`, in
  the form of `CriticalCurrentBound`.
* `CoreLean.WilsonLoop.CriticalCurrentBound.mem_regularFields`: a stationary field with plaquettes
  at most `ε_p (a₀/a_j)²` lies in `𝔘_W(max(1, C_J) ε_p)`.

## Implementation notes

* **The proof is upstream's.**  Upstream proves the lemma (`retained_critical_current`, on its
  supported configurations, with the current `supportCurrent` of the plaquettes of `W`), along the
  Core's proof: the current is a transposed average `J = Q^*μ` (`current_transposed` of
  `CoreLean/CriticalCurrent.lean`), the test fields of `lem:function-field` invert `Q` with
  `‖(Q𝓕)⁻¹‖ ≤ 2(1 + C_{1b})` (`test_inverse`, `eq:test-inverse`), `μ` is bounded by
  `eq:current-test` (`mu_bound`), and the current by `lem:layer-bonds`(iii) and
  `eq:average-kernels`.  This file reads it on our objects through the bridges of
  `Core/SupportedConfigBridge.lean`; the operator `Q(U)` and the test fields are upstream's
  (`Qseq`, `RetainedTestFieldProof.lean`), as in `IsCritical`.
* **The bonds.**  `exists_criticalCurrent_le` bounds `J_W(U)` at every bond of `W ∩ Ω_j`, as the
  Core does.  `CriticalCurrentBound` states it at the bonds `b` whose plaquettes all have their
  corners in `W` (`innerBondsIn W`), where `J_W(U)(b) = J(U)(b)` for every continuation of `U`
  (upstream's `supportCurrent_eq_at_star`), the bonds of the bound of `𝔘_W(α)`
  (`regularFields`); on the torus the two agree.
* **The set `W`.**  The Core asks that `W` contain the blocks of the ends of the bonds of `𝐁₁^W`
  and the supports of their test fields (`DomainSeq.CriticalCurrentSupport`, the hypothesis of
  `exists_criticalCurrent_le`).  A set with upstream's collar (`SupportCollar`: the sites within
  `2 a₁` of `Ω₁`) has it (`DomainSeq.criticalCurrentSupport_of_supportCollar`, from upstream's
  `support_chart_test_support`); every support of `def:support` has the collar
  (`DomainSeq.Support.supportCollar`), and so has the torus.
* **`c_b`.**  The Core's `ε_p ≤ c_b` is the threshold of `prop:block-form`; here `c_b` is chosen
  by the theorem (`∃`), for `L` and the group.

## References

* Core, `lem:critical-current` and its proof, `def:minimal`(i), `def:support`(iii),
  `lem:function-field`, `cor:test-field`, `lem:layer-bonds`, `prop:block-form`.
-/

@[expose] public section

namespace CoreLean

variable {N : ℕ}

namespace WilsonLoop

open RetainedVariational

open scoped Matrix.Norms.L2Operator

section Bound

variable {G : GaugeGroup N} {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R]
  (D : DomainSeq S e he R) (W : Finset (Site S.size)) (hG : G.LieInput)

/-- **A stationary field on `W`** (Core, the hypothesis of `lem:critical-current`, the second
condition of `def:minimal`(i) on a support, `def:support`(iii)): `⟨δA, J_W(U)⟩ = 0` for every
`1`-form `δA` with values in `𝔤` which vanishes off the bonds of `W` and satisfies `Q(U) δA = 0`
at the bonds of the layers with both ends in `W`.  It is upstream's `SupportedCriticalField` of the
supported configuration of `U` for the sequence `D.toSeqDom` (see the implementation notes of
`Core/CriticalFields.lean`). -/
def IsStationary (U : SupportField G W) : Prop :=
  SupportedCriticalField D.toSeqDom hG (Site.cast D.size_eq_N0 '' (W : Set (Site S.size)))
    (U.toSupported D.toSeqDom D.size_eq_N0)

/-- **The conclusion of `lem:critical-current` on `W`** (Core), for given numbers `c_b` and `C_J`:
for every stationary field `U` on `W` and every `0 ≤ ε_p ≤ c_b` such that the plaquettes of `U`
with their corners in `W ∩ Ω_j` are at most `ε_p (a₀/a_j)²` for every `j ≤ k`, the current of `U`
satisfies `|J(U)(b)| ≤ C_J ε_p a_j^{-3}` at the bonds `b` of `Ω_j` whose plaquettes all have their
corners in `W`, for every `j ≤ k`.  The field is continued by `1` off `W`; the plaquettes and the
current read only `U` (the bonds of `W`). -/
def CriticalCurrentBound (c C : ℝ) : Prop :=
  ∀ U : SupportField G W, IsStationary D W hG U → ∀ εp : ℝ, 0 ≤ εp → εp ≤ c →
    (∀ j ≤ S.k, ∀ p ∈ plaquettesIn (W ∩ D.Ω j),
      (plaqDev (U.extend 1) p : ℝ) ≤ εp * (S.spacing 0 / S.spacing j) ^ 2) →
    ∀ j ≤ S.k, ∀ b ∈ innerBondsIn W, b ∈ bondsIn (D.Ω j) →
      ‖current (S.spacing 0 : ℂ) hG (U.extend 1).toConfig b.1 b.2‖ ≤ C * εp / S.spacing j ^ 3

variable {D W hG}

/-- A critical field is stationary. -/
theorem IsCritical.isStationary [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r}
    {ε₀ : ℝ} {V : Data G S} {U : SupportField G W} (h : IsCritical hr D W hG ε₀ V U) :
    IsStationary D W hG U :=
  h.2

/-- A field is critical in `𝔘_W(ε₀) ∩ 𝔙_W(V)` if and only if it lies there and is stationary. -/
theorem isCritical_iff_isStationary [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r}
    {ε₀ : ℝ} {V : Data G S} {U : SupportField G W} :
    IsCritical hr D W hG ε₀ V U ↔ U ∈ constraintSet hr D W hG ε₀ V ∧ IsStationary D W hG U :=
  Iff.rfl

variable {c C : ℝ}

/-- `CriticalCurrentBound` for a smaller `c_b` and a larger `C_J`. -/
theorem CriticalCurrentBound.mono (h : CriticalCurrentBound D W hG c C) {c' C' : ℝ}
    (hc : c' ≤ c) (hC : C ≤ C') : CriticalCurrentBound D W hG c' C' :=
  fun U hU εp hεp hεc hP j hj b hb hbj ↦ (h U hU εp hεp (hεc.trans hc) hP j hj b hb hbj).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC hεp)
      (pow_nonneg (S.spacing_pos j).le 3))

/-- **A stationary field with small plaquettes is regular** (Core, `lem:critical-current` with
`def:regular-fields`(i)): under `CriticalCurrentBound`, a stationary field whose plaquettes in
`W ∩ Ω_j` are at most `ε_p (a₀/a_j)²`, `0 ≤ ε_p ≤ c_b`, lies in `𝔘_W(max(1, C_J) ε_p)`. -/
theorem CriticalCurrentBound.mem_regularFields (h : CriticalCurrentBound D W hG c C)
    {U : SupportField G W} (hU : IsStationary D W hG U) {εp : ℝ} (hεp : 0 ≤ εp) (hεc : εp ≤ c)
    (hP : ∀ j ≤ S.k, ∀ p ∈ plaquettesIn (W ∩ D.Ω j),
      (plaqDev (U.extend 1) p : ℝ) ≤ εp * (S.spacing 0 / S.spacing j) ^ 2) :
    U ∈ regularFields D W hG (max 1 C * εp) :=
  ⟨fun j hj p hp ↦ (hP j hj p hp).trans
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hεp (le_max_left _ _)) (sq_nonneg _)),
    fun j hj b hb hbj ↦ ((h.mono le_rfl (le_max_right 1 C)) U hU εp hεp hεc hP j hj b hb hbj)⟩

end Bound

/-! ### The current of the plaquettes of `W` -/

section SupportCurrent

variable [NeZero N] {G : GaugeGroup N} {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R]
  (D : DomainSeq S e he R) (W : Finset (Site S.size)) (hG : G.LieInput)

/-- **The current `J_W(U)` of the plaquettes of `W`** (Core, `lem:critical-current`): the current of
the action of the plaquettes with their corners in `W`, at the fine spacing `a₀`.  It is upstream's
`supportCurrent` for the sequence `D.toSeqDom`, read on the sites of the scales `S`.  At the inner
bonds of `W` it is the current `J(U)` (`supportCurrent_eq_current`). -/
noncomputable def DomainSeq.supportCurrent (U : Config N S.size) (μ : Fin 4) (x : Site S.size) :
    Matrix (Fin N) (Fin N) ℂ :=
  RetainedVariational.supportCurrent D.toSeqDom hG
    (Site.cast D.size_eq_N0 '' (W : Set (Site S.size))) (U.cast D.size_eq_N0) μ
    (x.cast D.size_eq_N0)

/-- **`W` contains the blocks of the ends and the test fields of its layer bonds** (Core, the
hypothesis of `lem:critical-current` on `W`): for the bonds of `𝐁₁^W` (the bonds of the layers with
both ends in `W`), the blocks of their ends and the supports of their test fields at `U` lie in
`W`.  It is upstream's `CriticalCurrentSupport` for `D.toSeqDom`. -/
def DomainSeq.CriticalCurrentSupport (U : Config N S.size) : Prop :=
  RetainedVariational.CriticalCurrentSupport D.toSeqDom
    (Site.cast D.size_eq_N0 '' (W : Set (Site S.size))) (U.cast D.size_eq_N0)

variable {D W}

/-- **At an inner bond of `W`, `J_W(U)` is the current `J(U)`**: the six plaquettes of the bond
have their corners in `W` (upstream's `supportCurrent_eq_at_star`). -/
theorem DomainSeq.supportCurrent_eq_current {b : Fin 4 × Site S.size} (hb : b ∈ innerBondsIn W)
    (U : Config N S.size) :
    D.supportCurrent W hG U b.1 b.2 = current (S.spacing 0 : ℂ) hG U b.1 b.2 := by
  rw [DomainSeq.supportCurrent, supportCurrent_eq_at_star _ hG _ _ _ _
    ((SupportCont.six_plaqIn_image_cast _).2 (six_plaqIn_coe_iff.2 hb)), PairConcrete.aC,
    D.a0_toSeqDom, current_cast]

/-- **On the torus `J_W(U)` is the current `J(U)`.** -/
theorem DomainSeq.supportCurrent_univ (U : Config N S.size) (μ : Fin 4) (x : Site S.size) :
    D.supportCurrent Finset.univ hG U μ x = current (S.spacing 0 : ℂ) hG U μ x :=
  D.supportCurrent_eq_current hG (b := (μ, x)) (mem_innerBondsIn.2 fun _ _ ↦
    ⟨Finset.subset_univ _, Finset.subset_univ _⟩) U

/-- **A set with upstream's collar contains the blocks and the test fields of its layer bonds**
(upstream's `support_chart_test_support`), for `2L ≤ RM`: a support of `def:support`
(`DomainSeq.Support.supportCollar`) and the torus (`DomainSeq.supportCollar_univ`) satisfy the
hypothesis of `lem:critical-current` on `W`. -/
theorem DomainSeq.criticalCurrentSupport_of_supportCollar (hRM : 2 * S.L ≤ R * S.L ^ e)
    (hW : SupportCollar D.toSeqDom (Site.cast D.size_eq_N0 '' (W : Set (Site S.size))))
    (U : Config N S.size) : D.CriticalCurrentSupport W U :=
  support_chart_test_support D.toSeqDom hW hRM _

end SupportCurrent

/-- **`lem:critical-current`** (Core, and its proof): for a compact group with a Lie input and
`L ≥ 3` there are numbers `0 < c_b`, at most the threshold of `prop:block-form`
(`blockFormPlaquetteThresholdFor`), and `C_J ≥ 0` such that for every sequence of domains with the
scale factor `L` and `RM ≥ 4L`, every set `W` of fine sites and every stationary field `U` on `W`
(`IsStationary`) such that `W` contains the blocks of the ends and the test fields of its layer
bonds (`DomainSeq.CriticalCurrentSupport`), if the plaquettes of `U` with their corners in
`W ∩ Ω_j` are at most `ε_p (a₀/a_j)²` for every `j ≤ k`, `0 ≤ ε_p ≤ c_b`, then

`|J_W(U)(b)| ≤ C_J ε_p a_j^{-3}` at every bond `b` of `W ∩ Ω_j`, for every `j ≤ k`.

The field is continued by `1` off `W`; the plaquettes and `J_W(U)` read only `U`.  This is
upstream's `retained_critical_current` for the sequence `D.toSeqDom`, read on our fields through
the bridges of `Core/SupportedConfigBridge.lean`. -/
theorem exists_criticalCurrent_le {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]
    (hG : G.LieInput) {L : ℕ} (hL : 3 ≤ L) :
    ∃ c C : ℝ, 0 < c ∧
      c ≤ BlockFormDirichlet.LayerBump.blockFormPlaquetteThresholdFor hG G.isClosed_mats L hL ∧
      0 ≤ C ∧
      ∀ ⦃S : Scales⦄ ⦃e : ℕ⦄ ⦃he : e ≤ S.mT⦄ ⦃R : ℕ⦄ [NeZero R] (D : DomainSeq S e he R),
        S.L = L → 4 * S.L ≤ R * S.L ^ e → ∀ (W : Finset (Site S.size)) (U : SupportField G W),
        D.CriticalCurrentSupport W (U.extend 1).toConfig → IsStationary D W hG U →
        ∀ εp : ℝ, 0 ≤ εp → εp ≤ c →
        (∀ j ≤ S.k, ∀ p ∈ plaquettesIn (W ∩ D.Ω j),
          (plaqDev (U.extend 1) p : ℝ) ≤ εp * (S.spacing 0 / S.spacing j) ^ 2) →
        ∀ j ≤ S.k, ∀ b ∈ bondsIn (W ∩ D.Ω j),
          ‖D.supportCurrent W hG (U.extend 1).toConfig b.1 b.2‖ ≤ C * εp / S.spacing j ^ 3 := by
  obtain ⟨cb, CJ, hcb, hb, hCJ, hup⟩ := retained_critical_current hG G.isClosed_mats L hL
  refine ⟨cb, CJ, hcb, hb, hCJ, fun S e he R _ D hSL hRM W U hW hU εp hεp hεc hP j hj b hbj ↦ ?_⟩
  have hU₀ := SupportField.supportedConfigValue_toSupported D.toSeqDom D.size_eq_N0 U
  have hGroup := supportedConfigValue_isGField D.toSeqDom G _ _
    (SupportField.toSupported_mem D.toSeqDom D.size_eq_N0 U)
  rw [hU₀] at hGroup
  have hcrit := hU
  rw [IsStationary, SupportedCriticalField, hU₀] at hcrit
  have h := hup D.toSeqDom hSL hRM _ _ hW (fun μ x _ ↦ hGroup μ x) hεp hεc
    (fun j hj ↦ (plaqBoundHS_toSupported_iff εp U hεp j).2 (hP j hj)) hcrit j hj b.1
    (b.2.cast D.size_eq_N0) (by
      rw [D.image_cast_inter_toDomSeq_Ω, SequenceOperators.cast_mem_bondsOf_image_cast,
        mem_bondsOf_coe_iff]
      exact hbj)
  rwa [D.sp_toSeqDom] at h

/-- **`lem:critical-current` on a set with upstream's collar, at its inner bonds**
(`exists_criticalCurrent_le`): for every set `W` of fine sites with upstream's collar (a support of
`def:support`, `DomainSeq.Support.supportCollar`, or the torus, `DomainSeq.supportCollar_univ`),
which then contains the blocks and the test fields of its layer bonds
(`DomainSeq.criticalCurrentSupport_of_supportCollar`), `CriticalCurrentBound D W hG c_b C_J`
holds: at the inner bonds of `W` the current `J_W(U)` is `J(U)`
(`DomainSeq.supportCurrent_eq_current`). -/
theorem exists_criticalCurrentBound {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]
    (hG : G.LieInput) {L : ℕ} (hL : 3 ≤ L) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
      ∀ ⦃S : Scales⦄ ⦃e : ℕ⦄ ⦃he : e ≤ S.mT⦄ ⦃R : ℕ⦄ [NeZero R] (D : DomainSeq S e he R),
        S.L = L → 4 * S.L ≤ R * S.L ^ e → ∀ W : Finset (Site S.size),
        SupportCollar D.toSeqDom (Site.cast D.size_eq_N0 '' (W : Set (Site S.size))) →
        CriticalCurrentBound D W hG c C := by
  obtain ⟨c, C, hc, -, hC, h⟩ := exists_criticalCurrent_le hG hL
  refine ⟨c, C, hc, hC, fun S e he R _ D hSL hRM W hW U hU εp hεp hεc hP j hj b hb hbj ↦ ?_⟩
  obtain ⟨hW₁, hW₂⟩ := mem_bondsIn.1 (innerBondsIn_subset_bondsIn W hb)
  obtain ⟨hΩ₁, hΩ₂⟩ := mem_bondsIn.1 hbj
  rw [← D.supportCurrent_eq_current hG hb]
  exact h D hSL hRM W U (D.criticalCurrentSupport_of_supportCollar (by omega) hW _) hU εp hεp hεc
    hP j hj b (mem_bondsIn.2 ⟨Finset.mem_inter.2 ⟨hW₁, hΩ₁⟩, Finset.mem_inter.2 ⟨hW₂, hΩ₂⟩⟩)

end WilsonLoop

end CoreLean
