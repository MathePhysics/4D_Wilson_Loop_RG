module

public import CoreLean.WilsonLoop.Core.DeepMembership
public import CoreLean.WilsonLoop.Core.DeepMembershipPairs
public import CoreLean.WilsonLoop.Core.PairMoveFamilies

/-!
# Families of pairs with fixed radii on a domain of a finer scale — `prop:deep-membership`

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `prop:deep-membership`) states that "the
restriction of a family of such pairs is a family of such pairs": the restriction of a family of
pairs of `𝔈°_m(X̂; ρ̄)` to a domain `X ⊆ X̂` of a finer scale `j < m` is a family of pairs of
`𝔈°_j(X; θρ̄)`, when the radii satisfy `eq:deep-restriction`.  This file proves it for the families
of `Core/EvaluationFamilies.lean`, along the same formation domain, from the restrictions of the
stages of a formation (`PairOn.IsMoveBy.restrict_of_subset`,
`PairOn.IsFreeFieldPair.restrict_of_subset`, `HasExplicitConditions.deepRestrict`), which also give
the pointwise statement `IsEvaluationPair.exists_restrict`, and from the holomorphy and the reality
of the restrictions and of the moves of families (`Core/PairMoveFamilies.lean`).

## Main statements

* `CoreLean.WilsonLoop.IsEvaluationFamily.restrict_move`,
  `CoreLean.WilsonLoop.IsEvaluationFamily.restrict_freeField`: the restrictions of the stages of a
  formation, with the same base and the same fields.
* `CoreLean.WilsonLoop.IsEvaluationFamily.exists_restrict`: **`prop:deep-membership`** for the
  families of the pairs.
* `CoreLean.WilsonLoop.exists_mem_scaledEvaluationFamilyPairs_restrict`: for the sets of the
  pairs of the families.

## Implementation notes

* As in `IsEvaluationPair.exists_restrict`, the moved pairs of the restricted family agree with the
  restrictions of the moved pairs at the interior bonds only, where the Core defines their second
  entries; the statement is up to the second entry at the other bonds.  The restricted family of a
  move is the family of the moves of the restrictions, by the same holomorphic fields and
  functions, so it is holomorphic and real at the real parameters (`PairOn.IsFormationFamily.move`).

## References

* Core `prop:deep-membership`, `lem:deep-restriction`, `eq:deep-restriction`,
  `def:evaluation-pairs`, "Continuation along a formation" after `def:derived-terms`.
-/

@[expose] public section

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace WilsonLoop

variable {C : CubeSystem} {G : GaugeGroup N} [NeZero N] {P : PairSpaceParams N C G}
  {Ω : ℕ → Finset (Site C.size)} {D : ℕ → Set (Finset (Site C.size))} {R : EvaluationRadii}
  {ρ : EvaluationRoots C G}

/-- **The restriction of a family of moved pairs** (Core, the proof of `prop:deep-membership`,
"Moved pairs" and "Bases and families": "the base and the field of the move […] are those of the
formation, which the restriction does not change"): let `φ` on `Y`, at the scale `m`, be the family
of the moves by `𝐀` and `ψ'` of the restrictions of a family `φ'` of `𝔈°_{i+1}(X'; ρ̄)`, `m ≤ i`,
with the explicit conditions with the radii `ρ̄⁺`.  For an admissible domain `X ⊆ Y` of a finer
scale `j < m`, the moves of the restrictions of the same family `φ'` to `X` by the same fields `𝐀`
and functions `ψ'` are a family of `𝔈°_j(X; ρ̄)` with the restricted gauge field of the same base,
which satisfies the explicit conditions with the radii `θρ̄` and agrees with the restrictions of `φ`
in the first entry, and in the second entry at the interior bonds of `X` (`PairOn.EqOnInterior`). -/
theorem IsEvaluationFamily.restrict_move {ι : Type*} [Finite ι] {F : FormationDomain ι}
    (hComplex : G.carrier ≤ G.complexified) (hΩ : Antitone Ω) {j m i : ℕ} (hjm : j < m)
    (hmi : m ≤ i)
    (h₀ : ((C.L : ℝ) ^ (m - j))⁻¹ * R.ρ₀ m ≤ R.θ * R.ρ₀ j)
    (h₁ : ((C.L : ℝ) ^ (m - j))⁻¹ * R.ρ₁ m ≤ R.θ * R.ρ₁ j)
    {X Y X' : Finset (Site C.size)} (hXY : X ⊆ Y) (hYX' : Y ⊆ X') (hXD : X ∈ D j)
    (hY : IsInteriorDomain C Ω m Y) {φ' : (ι → ℂ) → PairOn N X'} {U' : SupportField G X'}
    (h' : IsEvaluationFamily P Ω D R ρ F (i + 1) X' φ' U') {A : (ι → ℂ) → Form1 N C.size}
    {ψ : (ι → ℂ) → Form0 N C.size} (hA : DifferentiableOn ℂ A F) (hψ : DifferentiableOn ℂ ψ F)
    (hAr : ∀ z ∈ F, star z = z → ∀ μ x, A z μ x ∈ G.lie)
    (hψr : ∀ z ∈ F, star z = z → ∀ x, ψ z x ∈ G.lie) {φ : (ι → ℂ) → PairOn N Y}
    (hm : ∀ z ∈ F, ((φ' z).restrict hYX').IsMoveBy C P.setting.hG P.βd (R.ρ₂ i) i
      (SupportField.restrict Y (U'.extend 1)) (φ z) (A z) (ψ z))
    (hE : ∀ z ∈ F, HasExplicitConditions P Ω (R.plusBounds P.β m) m (φ z)
      (SupportField.restrict Y (U'.extend 1))) :
    IsEvaluationFamily P Ω D R ρ F j X
        (fun z ↦ ((φ' z).restrict (hXY.trans hYX')).move (C.spacing 0) P.setting.hG (A z) (ψ z))
        (SupportField.restrict X (U'.extend 1)) ∧
      (∀ z ∈ F, HasExplicitConditions P Ω (R.scaledBounds P.β j) j
        (((φ' z).restrict (hXY.trans hYX')).move (C.spacing 0) P.setting.hG (A z) (ψ z))
        (SupportField.restrict X (U'.extend 1))) ∧
      ∀ z ∈ F, (((φ' z).restrict (hXY.trans hYX')).move (C.spacing 0) P.setting.hG (A z)
        (ψ z)).EqOnInterior ((φ z).restrict hXY) := by
  have hik : i ≤ C.k := by have := h'.le_k; omega
  have E z (hz : z ∈ F) := (hE z hz).deepRestrict hXY (hmi.trans hik) hY hΩ hjm h₀ h₁
  simp only [SupportField.restrict_restrict_extend hXY] at E
  have H z (hz : z ∈ F) := (hm z hz).restrict_of_subset hXY hYX'
    ((h'.hasExplicitConditions hz).memComplexified hComplex) hik (E z hz)
  exact ⟨.move A ψ (hjm.le.trans hmi) (hXY.trans hYX') hXD ((hY.mono hXY).anti hΩ hjm.le) h' hA hψ
      hAr hψr ((h'.isFormationFamily.restrict (hXY.trans hYX')).move P.setting.hG _ hA hAr hψ hψr)
      (fun z hz ↦ (H z hz).1) (fun z hz ↦ (H z hz).2.1.plusBounds_of_scaledBounds),
    fun z hz ↦ (H z hz).2.1, fun z hz ↦ (H z hz).2.2⟩

/-- **The restriction of a family of pairs with a free field** (Core, the proof of
`prop:deep-membership`, "Pairs with a free field" and "Bases and families"): let `φ` on `Y`, at the
scale `m`, be a family of pairs with the free fields `𝐀` over the restrictions of a family `φ'` of
roots of the minimisers of `𝔈°_i(X'; ρ̄)`, `m ≤ i`, with the explicit conditions with the radii
`ρ̄⁺`.  For an admissible domain `X ⊆ Y` of a finer scale `j < m`, the restrictions of `φ` to `X`
are a family of `𝔈°_j(X; ρ̄)` with pairs with the same free fields `𝐀` over the restrictions of
the same family `φ'`, with the restricted gauge field of the same base, and they satisfy the
explicit conditions with the radii `θρ̄`. -/
theorem IsEvaluationFamily.restrict_freeField {ι : Type*} [Finite ι] {F : FormationDomain ι}
    (hΩ : Antitone Ω) {j m i : ℕ} (hjm : j < m) (hmi : m ≤ i)
    (h₀ : ((C.L : ℝ) ^ (m - j))⁻¹ * R.ρ₀ m ≤ R.θ * R.ρ₀ j)
    (h₁ : ((C.L : ℝ) ^ (m - j))⁻¹ * R.ρ₁ m ≤ R.θ * R.ρ₁ j)
    {X Y X' : Finset (Site C.size)} (hXY : X ⊆ Y) (hYX' : Y ⊆ X') (hXD : X ∈ D j)
    (hY : IsInteriorDomain C Ω m Y) {φ' : (ι → ℂ) → PairOn N X'} {U' : SupportField G X'}
    (h' : IsEvaluationFamily P Ω D R ρ F i X' φ' U') (hr : ∀ z ∈ F, ρ.IsMinimiserRoot i (φ' z) U')
    {A : (ι → ℂ) → Form1 N C.size} (hA : DifferentiableOn ℂ A F)
    (hAr : ∀ z ∈ F, star z = z → ∀ μ x, A z μ x ∈ G.lie) {φ : (ι → ℂ) → PairOn N Y}
    (hφ : PairOn.IsFormationFamily G F φ)
    (hf : ∀ z ∈ F, ((φ' z).restrict hYX').IsFreeFieldPair C G P.βd (R.ρ₂ i) (R.ρ₀ i / R.CJ) i
      (SupportField.restrict Y (U'.extend 1)) (φ z) (A z))
    (hE : ∀ z ∈ F, HasExplicitConditions P Ω (R.plusBounds P.β m) m (φ z)
      (SupportField.restrict Y (U'.extend 1))) :
    IsEvaluationFamily P Ω D R ρ F j X (fun z ↦ (φ z).restrict hXY)
        (SupportField.restrict X (U'.extend 1)) ∧
      ∀ z ∈ F, HasExplicitConditions P Ω (R.scaledBounds P.β j) j ((φ z).restrict hXY)
        (SupportField.restrict X (U'.extend 1)) := by
  have hik : i ≤ C.k := h'.le_k
  have E z (hz : z ∈ F) := (hE z hz).deepRestrict hXY (hmi.trans hik) hY hΩ hjm h₀ h₁
  simp only [SupportField.restrict_restrict_extend hXY] at E
  exact ⟨.freeField A (hjm.le.trans hmi) (hXY.trans hYX') hXD ((hY.mono hXY).anti hΩ hjm.le) h' hr
    hA hAr (hφ.restrict hXY) (fun z hz ↦ (hf z hz).restrict_of_subset hXY hYX' hik)
    (fun z hz ↦ (E z hz).plusBounds_of_scaledBounds), E⟩

/-- **`prop:deep-membership` for families: the restriction of a family of pairs of `𝔈°_m(X̂; ρ̄)`
to a finer scale is a family of pairs of `𝔈°_j(X; θρ̄)`** (Core `prop:deep-membership`: "the
restriction of a family of such pairs is a family of such pairs"), for radii with
`eq:deep-restriction` and `G ⊂ G^c`: for a family `φ` of `𝔈°_m(X̂; ρ̄)` along a formation
domain `F`, with the gauge field `U` of its base, and an admissible domain `X ⊆ X̂`, there is a
family of `𝔈°_j(X; ρ̄)` along `F`, with the restricted gauge field, which satisfies the explicit
conditions with the radii `θρ̄` throughout and agrees with the restrictions of `φ` in the first
entry, and in the second entry at the interior bonds of `X` (`PairOn.EqOnInterior`).

By induction on the formation, with the same formations, scales, fields and functions: the roots
and the pairs with a free field restrict to their restrictions, and the moved pairs to the moves of
the restrictions (`IsEvaluationFamily.restrict_move`, `IsEvaluationFamily.restrict_freeField`,
which state that the stages keep the same base and the same fields). -/
theorem IsEvaluationFamily.exists_restrict {ι : Type*} [Finite ι] {F : FormationDomain ι}
    (hComplex : G.carrier ≤ G.complexified) (hΩ : Antitone Ω) {j m : ℕ} (hjm : j < m)
    (h₀ : ((C.L : ℝ) ^ (m - j))⁻¹ * R.ρ₀ m ≤ R.θ * R.ρ₀ j)
    (h₁ : ((C.L : ℝ) ^ (m - j))⁻¹ * R.ρ₁ m ≤ R.θ * R.ρ₁ j)
    {X Y : Finset (Site C.size)} (hXY : X ⊆ Y) (hXD : X ∈ D j) {φ : (ι → ℂ) → PairOn N Y}
    {U : SupportField G Y} (h : IsEvaluationFamily P Ω D R ρ F m Y φ U) :
    ∃ φ' : (ι → ℂ) → PairOn N X,
      IsEvaluationFamily P Ω D R ρ F j X φ' (SupportField.restrict X (U.extend 1)) ∧
      (∀ z ∈ F, HasExplicitConditions P Ω (R.scaledBounds P.β j) j (φ' z)
        (SupportField.restrict X (U.extend 1))) ∧
      ∀ z ∈ F, (φ' z).EqOnInterior ((φ z).restrict hXY) := by
  have hXint : IsInteriorDomain C Ω j X := (h.isInteriorDomain.mono hXY).anti hΩ hjm.le
  have hjk : j ≤ C.k := hjm.le.trans h.le_k
  induction h with
  | trivial hYD hY hk =>
    refine ⟨fun _ ↦ PairOn.trivial, ?_, ?_, fun _ _ ↦ .refl _⟩ <;>
      rw [SupportField.restrict_extend_one]
    · exact .trivial hXD hXint hjk
    · exact fun _ _ ↦ ⟨0, 0, isLayerPairRep_trivial_scaledBounds P.β_lt_one.le P.Br_nonneg⟩
  | minimiser hYD hY hk hφ hr hE =>
    have E z (hz : z ∈ F) := (hE z hz).deepRestrict hXY hk hY hΩ hjm h₀ h₁
    exact ⟨_, .minimiser hXD hXint hjk (hφ.restrict hXY)
      (fun z hz ↦ ρ.minimiser_restrict hXY hjm.le (hr z hz))
      (fun z hz ↦ (E z hz).plusBounds_of_scaledBounds), E, fun _ _ ↦ .refl _⟩
  | chainRoot hYD hY hk hφ hr hE =>
    have E z (hz : z ∈ F) := (hE z hz).deepRestrict hXY hk hY hΩ hjm h₀ h₁
    exact ⟨_, .chainRoot hXD hXint hjk (hφ.restrict hXY)
      (fun z hz ↦ ρ.chainRestrict_restrict hXY hjm.le (hr z hz))
      (fun z hz ↦ (E z hz).plusBounds_of_scaledBounds), E, fun _ _ ↦ .refl _⟩
  | @move m i Y X' φ' U' φ A ψ hij hYX' hYD hY h' hA hψ hAr hψr _ hm hE _ =>
    rw [SupportField.restrict_restrict_extend hXY]
    exact ⟨_, restrict_move hComplex hΩ hjm hij h₀ h₁ hXY hYX' hXD hY h' hA hψ hAr hψr hm hE⟩
  | @freeField m i Y X' φ' U' φ A hij hYX' hYD hY h' hr hA hAr hφ hf hE _ =>
    rw [SupportField.restrict_restrict_extend hXY]
    obtain ⟨h, E⟩ := restrict_freeField hΩ hjm hij h₀ h₁ hXY hYX' hXD hY h' hr hA hAr hφ hf hE
    exact ⟨_, h, E, fun _ _ ↦ .refl _⟩
  | @gauge m Y φ U h u ih =>
    obtain ⟨φ₀, h₀', E, hφ₀⟩ := ih hjm h₀ h₁ hXY
    rw [SupportField.restrict_gauge_extend hXY]
    exact ⟨fun z ↦ (φ₀ z).gauge fun x ↦ (u x : GLN), h₀'.gauge u,
      fun z hz ↦ (E z hz).gauge hjk u,
      fun z hz ↦ (hφ₀ z hz).gauge _⟩

/-- **`prop:deep-membership` for the sets of the families**: the restriction to an admissible
domain `X ⊆ X̂` of a finer scale `j < m` of a pair of `𝔈°_m(X̂; ρ̄)` agrees with a pair of
`𝔈°_j(X; θρ̄)` in the first entry, and in the second entry at the interior bonds of `X`
(`PairOn.EqOnInterior`), for radii with `eq:deep-restriction` and `G ⊂ G^c`. -/
theorem exists_mem_scaledEvaluationFamilyPairs_restrict (hComplex : G.carrier ≤ G.complexified)
    (hΩ : Antitone Ω) {j m : ℕ} (hjm : j < m)
    (h₀ : ((C.L : ℝ) ^ (m - j))⁻¹ * R.ρ₀ m ≤ R.θ * R.ρ₀ j)
    (h₁ : ((C.L : ℝ) ^ (m - j))⁻¹ * R.ρ₁ m ≤ R.θ * R.ρ₁ j)
    {X Y : Finset (Site C.size)} (hXY : X ⊆ Y) (hXD : X ∈ D j) {q : PairOn N Y}
    (hq : q ∈ evaluationFamilyPairs P Ω D R ρ m Y) :
    ∃ q' ∈ scaledEvaluationFamilyPairs P Ω D R ρ j X, q'.EqOnInterior (q.restrict hXY) := by
  obtain ⟨ι, hι, F, φ, U, h, z, hz, rfl⟩ := hq
  obtain ⟨φ', h', E, hφ'⟩ := h.exists_restrict hComplex hΩ hjm h₀ h₁ hXY hXD
  exact ⟨φ' z, ⟨ι, hι, F, φ', _, h', E, z, hz, rfl⟩, hφ' z hz⟩

end WilsonLoop

end CoreLean
