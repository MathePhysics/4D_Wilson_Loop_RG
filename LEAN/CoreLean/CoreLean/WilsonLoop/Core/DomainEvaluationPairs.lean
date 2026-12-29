module

public import CoreLean.WilsonLoop.Core.DeepMembershipFamilies
public import CoreLean.WilsonLoop.Core.DomainSites

/-!
# The pairs of the constructions on the localisation domains `𝐃_j`

The sets `𝔈°_j(X; ρ̄)` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, the sets before
`prop:deep-membership`, from `def:evaluation-pairs`) are formed on the localisation domains
`X ∈ 𝐃_j` of `def:localisation`(iv).  The Lean sets (`evaluationFamilyPairs`,
`scaledEvaluationFamilyPairs`, and the pointwise `evaluationPairs`) take the domains as a family
`D`; the Core's sets are those at `D = C.domainSites` (`Core/DomainSites.lean`).  This file states
`prop:deep-membership` at these domains in the two forms which the geometry of `𝐃_j` gives.

## Main statements

* `CoreLean.WilsonLoop.exists_mem_scaledEvaluationFamilyPairs_self_of_lt`: a pair of
  `𝔈°_m(Y; ρ̄)` is, up to the second entry at the bonds which are not interior, a pair of
  `𝔈°_j(Y; θρ̄)` on the same domain at every finer scale `j < m`, a domain of `𝐃_m` being a
  domain of `𝐃_j`.
* `CoreLean.WilsonLoop.exists_mem_scaledEvaluationFamilyPairs_restrict_of_isUnion`: for a pair on a
  union `Λ` of cubes of `π_m` whose restrictions to the domains of `𝐃_m` in `Λ` are pairs of the
  sets `𝔈°_m`, the restriction to every domain `X ⊆ Λ` of `𝐃_j`, `j < m`, is a pair of
  `𝔈°_j(X; θρ̄)` up to the second entry at the bonds which are not interior: `X` lies in a domain of
  `𝐃_m` in `Λ`, the union of the cubes of `π_m` which meet it.  This is the `𝔈°` analogue of the
  geometric step of [WL] `lem:space-inclusion`(ii), whose space of a step (`def:dressed-loop`(vii))
  is formed with the full sets `𝔈_n`; the form for the full sets is
  `CoreLean.WilsonLoop.restrict_mem_scaledConstructionPairs_of_isUnion`.

## References

* Core `def:localisation`(iv), `def:evaluation-pairs`, `prop:deep-membership`,
  `eq:deep-restriction`; [WL] `def:dressed-loop`, `lem:space-inclusion`.
-/

@[expose] public section

noncomputable section

namespace CoreLean

variable {N : ℕ}

namespace WilsonLoop

variable {C : CubeSystem} {G : GaugeGroup N} [NeZero N] [CompactSpace G.carrier]
  [ConnectedSpace G.carrier] {P : PairSpaceParams N C G} {Ω : ℕ → Finset (Site C.size)}
  {R : EvaluationRadii} {ρ : EvaluationRoots C G} {j m : ℕ}

/-- **`prop:deep-membership` on the same domain** (Core): at the localisation domains, a pair of
`𝔈°_m(Y; ρ̄)` agrees, up to the second entry at the bonds which are not interior to `Y`, with a pair
of `𝔈°_j(Y; θρ̄)` for every finer scale `j < m` whose radii satisfy `eq:deep-restriction`, since a
domain of `𝐃_m` is a domain of `𝐃_j` (`CubeSystem.antitone_domainSites`). -/
theorem exists_mem_scaledEvaluationFamilyPairs_self_of_lt (hΩ : Antitone Ω) (hjm : j < m)
    (h₀ : ((C.L : ℝ) ^ (m - j))⁻¹ * R.ρ₀ m ≤ R.θ * R.ρ₀ j)
    (h₁ : ((C.L : ℝ) ^ (m - j))⁻¹ * R.ρ₁ m ≤ R.θ * R.ρ₁ j) {Y : Finset (Site C.size)}
    {q : PairOn N Y} (hq : q ∈ evaluationFamilyPairs P Ω C.domainSites R ρ m Y) :
    ∃ q' ∈ scaledEvaluationFamilyPairs P Ω C.domainSites R ρ j Y, q'.EqOnInterior q :=
  exists_mem_scaledEvaluationFamilyPairs_restrict G.carrier_le_complexified hΩ hjm h₀ h₁ subset_rfl
    (C.antitone_domainSites hjm.le (mem_domains_of_mem_evaluationFamilyPairs hq)) hq

/-- **The restrictions to the domains of a finer scale** (Core `prop:deep-membership` at the
localisation domains): let `q` be a pair on a union `Λ`
of cubes of `π_m` whose restriction to every domain `Y ⊆ Λ` of `𝐃_m` is a pair of `𝔈°_m(Y; ρ̄)`.
Then for every finer scale `j < m` whose radii satisfy `eq:deep-restriction`, the restriction of
`q` to every domain `X ⊆ Λ` of `𝐃_j` agrees, up to the second entry at the bonds which are not
interior to `X`, with a pair of `𝔈°_j(X; θρ̄)`.  The domain `X` lies in the domain of `𝐃_m` in `Λ`
formed by the cubes of `π_m` which meet it (`CubeSystem.exists_superset_mem_domainSites_subset`).
This is the `𝔈°` analogue of the geometric step of [WL] `lem:space-inclusion`(ii); the space of a
step of [WL] is formed with the full sets `𝔈_n`, whose form is
`restrict_mem_scaledConstructionPairs_of_isUnion`. -/
theorem exists_mem_scaledEvaluationFamilyPairs_restrict_of_isUnion (hΩ : Antitone Ω)
    (hjm : j < m) (hm : m ≤ C.k) (h₀ : ((C.L : ℝ) ^ (m - j))⁻¹ * R.ρ₀ m ≤ R.θ * R.ρ₀ j)
    (h₁ : ((C.L : ℝ) ^ (m - j))⁻¹ * R.ρ₁ m ≤ R.θ * R.ρ₁ j) {Λ X : Finset (Site C.size)}
    (hΛ : (C.pi m hm).IsUnion Λ) (hX : X ∈ C.domainSites j) (hXΛ : X ⊆ Λ) {q : PairOn N Λ}
    (hq : ∀ Y ∈ C.domainSites m, ∀ hY : Y ⊆ Λ,
      q.restrict hY ∈ evaluationFamilyPairs P Ω C.domainSites R ρ m Y) :
    ∃ q' ∈ scaledEvaluationFamilyPairs P Ω C.domainSites R ρ j X,
      q'.EqOnInterior (q.restrict hXΛ) := by
  obtain ⟨Y, hY, hXY, hYΛ⟩ := C.exists_superset_mem_domainSites_subset hX hjm.le hm hΛ hXΛ
  exact exists_mem_scaledEvaluationFamilyPairs_restrict G.carrier_le_complexified hΩ hjm h₀ h₁
    hXY hX (hq Y hY hYΛ)

end WilsonLoop

end CoreLean
