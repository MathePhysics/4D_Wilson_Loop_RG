module

public import CoreLean.LAKBounds
public import CoreLean.LAOldConstituents
public import CoreLean.LAFieldConfig
public import CoreLean.LACubeHolo
public import CoreLean.HoloOsgood5
public import CoreLean.LAA2Holo
public import CoreLean.LAA2StepIII
public import CoreLean.LACentres
public import CoreLean.LAConsTermLocal
public import CoreLean.LACubeChartConfig
public import CoreLean.LACubeScaleSites
public import CoreLean.LACubeTQTransport
public import CoreLean.LAFieldNear
public import CoreLean.LAFieldQBounds
public import CoreLean.LAIVReal
public import CoreLean.LAScaleSmall
public import CoreLean.LAStepTerms
public import CoreLean.LAVpairSplit
public import CoreLean.ParameterContinuity
public import CoreLean.LACritQuad
public import CoreLean.SecondEntry1
public import CoreLean.LADirectBg
public import CoreLean.LASrcTransport
public import CoreLean.LAIIFC8

@[expose] public section

/-! # The constituents of the first kind at a pair: `eq:constituent-direct`

BALABAN_CORE.tex, proof of `prop:localised-action`(iii), "the constituents of the first two kinds", at the restrictions
of (ii): for a term `τ = (j, X, z)` treated directly with `X ⊂ Z`, an index `□` of the partition, and a representative
`(U, A')` of the space `𝔘^c_{n+1}(Z; α'₀, α'₁)`, the function of the constituent `(τ, □)` at a field `𝓗` with the bounds
`eq:direct-field` of a size `0 < h ⩽ c₁₅min{α₀, α₁}/3` with respect to a configuration which agrees with `U` on the bonds
of `X` is at most `3(1 + 3c_ζ)(E₀/(c₁₅min{α₀, α₁}))·h·e^{−κd_j(X)}` (`eq:constituent-direct`).

`triple_bound_rep`: for a pair whose restriction to `X` is represented by `(U|_X, A'|_X)` in `𝔘^c_j(X; ½α₀, ½α₁)`, the
bounds of the field pass to `U|_X` (`FieldBounds.congr_config`), `ζ_□` has the bounds of
`lem:term-geometry`(v) where it does not vanish on `Λ_j` and trivially otherwise (`term_geometry_v`,
`ZetaBounds.of_vanish`), and `KDirect_bound` (`cor:direct-terms`(i)) gives the bound, `P𝓗 = 𝓗` for `𝔤^c`-valued `𝓗`
(`formProj_of_mem`). It is used at the representatives of the space of `Z` (`triple_bound_pair`, the restriction by
`direct_terms_iii_rep`) and at the pairs in the layers (`prop:localised-action`(vi), the restriction by
`regular_membership`).
* `triple_bound_rep`, `triple_bound_pair`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete MultiscaleAverages
  RetainedVariational RetainedGauge WalkLocal StepCubes BlockFormDirichlet Transports RetainedAxialRepresentative

variable {N : ℕ} [NeZero N]

/-- **`eq:constituent-direct` at a representative of the space of the term** (see the module documentation). -/
theorem triple_bound_rep (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L)
    (hP₀ : P₀.Good) :
    ∃ a₆ c₁₅ cζ : ℝ, 0 < a₆ ∧ 0 < c₁₅ ∧ 0 < cζ ∧
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM →
    ∀ {n : ℕ}, n + 1 ≤ S.k → 27 ≤ S.R → S.Ω (n + 2) = ∅ → S.L ^ 2 ≤ S.L ^ S.mM →
      4 * (S.L ^ n + 2) < SequenceAverages.N0 S →
    ∀ (OD : OldTermData S n) (E : ℕ → TermFamily (N := N) S) (βo : ℕ → ℝ)
      (cZ : ∀ (τ : OldTerm S) (hj : τ.scale ≤ S.k), ZoneChart S Q (box S n τ) τ.scale hj)
      (Uc : Config N (SequenceAverages.N0 S))
      (hc : ∀ (m : Fin (n + 1)) (_ : {k : Fin 4 → Fin (stepQ S m) // IsGood S m k}), Form1 N (SequenceAverages.N0 S))
      (Θc : ∀ (m : Fin (n + 1)) (_ : {k : Fin 4 → Fin (stepQ S m) // IsGood S m k}),
        Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ),
    ∀ {α₀ α₁ E₀ κ : ℝ}, 0 < α₀ → 0 < α₁ → α₀ ≤ a₆ → α₁ ≤ a₆ →
    ∀ (T : ∀ j : ℕ, OldFamily (S := S) Q j α₀ α₁ E₀ κ), (∀ j, E j = (T j).E) →
    -- the pair
    ∀ {Zq : Set (Tor (ellT S.L S.mT))} (q : PairOn (N := N) S Zq) (Ux : SupportedConfig S (fineSet S Zq) N)
      (A' : XBonds S Zq → Matrix (Fin N) (Fin N) ℂ),
    -- the term, the representative of its space, the index, and the field
    ∀ (j : ℕ) (X : Set (Tor (ellT S.L S.mT))) (z : Tor (ellT S.L S.mT)), (OldTerm.triple j X z).Mem OD →
      (T j).dom.ArgRep X (restrictPairTo S Zq X q) (restrictRealTo S Zq X Ux)
        (restrictFormTo S Zq X A') →
    ∀ (i : GIdx S n) (H₀ : Form1 N (SequenceAverages.N0 S)), (∀ μ x, H₀ μ x ∈ G.lieC) →
    ∀ {h : ℝ}, 0 < h → h ≤ c₁₅ * min α₀ α₁ / 3 →
    ∀ (Ub : Config N (SequenceAverages.N0 S)), (∀ μ x, x ∈ bondsOf (fineSet S X) μ →
      Ub μ x = supportedConfigValue S (fineSet S Zq) Ux μ x) →
      FieldBounds S X j Ub Q.βd h H₀ →
      ‖consKfP hG Q OD E βo cZ (fun X => restrictPairTo S Zq X q) Uc hc Θc (Sum.inl (OldTerm.triple j X z, i)) H₀‖ ≤
        3 * (1 + 3 * cζ) * E₀ / (c₁₅ * min α₀ α₁) * h * Real.exp (-(κ * linearSize S j X)) := by
  obtain ⟨a₆, c₁₅, ha₆, hc₁₅, hDT, -⟩ := cor_direct_terms G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨cζ, hcζ, hTG⟩ := term_geometry_v
  refine ⟨a₆, c₁₅, cζ, ha₆, hc₁₅, hcζ, ?_⟩
  intro S Q hSL hSame hϱ hM' n hn hR27 hΩ2 hML hN4 OD E βo cZ Uc hc Θc α₀ α₁ E₀ κ hα₀ hα₁ hα₀a hα₁a T hET Zq q
    Ux A' j X z hτ hq i H₀ hH₀ h hh hhα Ub hUb hF
  obtain ⟨hj1, hjn, hzZ, hXl, hzX, hXΛ⟩ := hτ
  have hN4j : 4 * (S.L ^ j + 2) < SequenceAverages.N0 S := by
    have := Nat.pow_le_pow_right S.Lpos hjn; omega
  have hN2j : 2 * (S.L ^ j + 2) < SequenceAverages.N0 S := by omega
  have hUU : ∀ μ x, x ∈ bondsOf (fineSet S X) μ →
      Ub μ x = supportedConfigValue S (fineSet S X) (restrictRealTo S Zq X Ux) μ x := fun μ x hx => by
    rw [hUb μ x hx]
    exact (support_config_value_on S (fineSet S X) (supportedConfigValue S (fineSet S Zq) Ux) μ x hx).symm
  have hF' := FieldBounds.congr_config hN4j hUU hF
  -- `ζ_□`
  have hζ : ZetaBounds S X j cζ (zetaSite i) := by
    by_cases hi : ∃ x, S.ef x ∈ OD.Λ j ∧ seqZeta S n i (S.ef x) ≠ 0
    · exact (hTG S n hn hR27 hΩ2 hML OD (.triple j X z) ⟨hj1, hjn, hzZ, hXl, hzX, hXΛ⟩ i hi).2 X
    · push Not at hi
      exact ZetaBounds.of_vanish hcζ.le fun x hx => hi x (hXΛ hx)
  have hb := KDirect_bound (n := n) hDT Q hSL hSame hϱ hM' (by omega) hα₀.le hα₁.le hα₀a hα₁a (T j) hXl
    ⟨(OD.Zs_sub j hzZ).1, hzX⟩ hh hcζ.le hhα i hζ hq hH₀ hF' hN2j
  have hm : 0 < c₁₅ * min α₀ α₁ := mul_pos hc₁₅ (lt_min hα₀ hα₁)
  calc ‖consKfP hG Q OD E βo cZ (fun X => restrictPairTo S Zq X q) Uc hc Θc (Sum.inl (OldTerm.triple j X z, i)) H₀‖
      = ‖KDirect (n := n) hG (T j).E z i (restrictPairTo S Zq X q) H₀‖ := by
        change ‖KDirect (n := n) hG (E j) z i (restrictPairTo S Zq X q) (formProj hG H₀)‖ = _
        rw [formProj_of_mem hG hH₀, hET j]
    _ ≤ 3 * (1 + 3 * cζ) * (h / (c₁₅ * min α₀ α₁)) * (E₀ * Real.exp (-κ * linearSize S j X)) := hb
    _ = 3 * (1 + 3 * cζ) * E₀ / (c₁₅ * min α₀ α₁) * h * Real.exp (-(κ * linearSize S j X)) := by
      rw [neg_mul]; field_simp

/-- **`eq:constituent-direct` at a pair** (see the module documentation). -/
theorem triple_bound_pair (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L)
    (hP₀ : P₀.Good) :
    ∃ a₆ c₁₅ cζ : ℝ, 0 < a₆ ∧ 0 < c₁₅ ∧ 0 < cζ ∧
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM →
    ∀ {n : ℕ}, n + 1 ≤ S.k → 27 ≤ S.R → S.Ω (n + 2) = ∅ → S.L ^ 2 ≤ S.L ^ S.mM →
      4 * (S.L ^ n + 2) < SequenceAverages.N0 S →
    ∀ (OD : OldTermData S n) (E : ℕ → TermFamily (N := N) S) (βo : ℕ → ℝ)
      (cZ : ∀ (τ : OldTerm S) (hj : τ.scale ≤ S.k), ZoneChart S Q (box S n τ) τ.scale hj)
      (Uc : Config N (SequenceAverages.N0 S))
      (hc : ∀ (m : Fin (n + 1)) (_ : {k : Fin 4 → Fin (stepQ S m) // IsGood S m k}), Form1 N (SequenceAverages.N0 S))
      (Θc : ∀ (m : Fin (n + 1)) (_ : {k : Fin 4 → Fin (stepQ S m) // IsGood S m k}),
        Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ),
    ∀ {α₀ α₁ E₀ κ : ℝ}, 0 < α₀ → 0 < α₁ → α₀ ≤ a₆ → α₁ ≤ a₆ →
    ∀ (T : ∀ j : ℕ, OldFamily (S := S) Q j α₀ α₁ E₀ κ), (∀ j, E j = (T j).E) →
    -- the representative of the space of `Z`
    ∀ {Zq : Set (Tor (ellT S.L S.mT))}, IsCubeUnion S (gridSide S (S.L ^ S.mM) (n + 1)) Zq →
    ∀ (q : PairOn (N := N) S Zq) (Ux : SupportedConfig S (fineSet S Zq) N) (A' : XBonds S Zq → Matrix (Fin N) (Fin N) ℂ)
      {α₀' α₁' : ℝ}, 0 ≤ α₀' → 0 ≤ α₁' → 6 * α₀' ≤ S.L * α₀ → 2 * α₁' ≤ S.L * α₁ →
      PairSpaceRep Q (n + 1) Zq α₀' α₁' α₀' q Ux A' →
    -- the term, the index, and the field
    ∀ (j : ℕ) (X : Set (Tor (ellT S.L S.mT))) (z : Tor (ellT S.L S.mT)), (OldTerm.triple j X z).Mem OD → X ⊆ Zq →
      (restrictPairTo S Zq X q, restrictRealTo S Zq X Ux) ∈ (T j).dom.arg X →
    ∀ (i : GIdx S n) (H₀ : Form1 N (SequenceAverages.N0 S)), (∀ μ x, H₀ μ x ∈ G.lieC) →
    ∀ {h : ℝ}, 0 < h → h ≤ c₁₅ * min α₀ α₁ / 3 →
    ∀ (Ub : Config N (SequenceAverages.N0 S)), (∀ μ x, x ∈ bondsOf (fineSet S X) μ →
      Ub μ x = supportedConfigValue S (fineSet S Zq) Ux μ x) →
      FieldBounds S X j Ub Q.βd h H₀ →
      ‖consKfP hG Q OD E βo cZ (fun X => restrictPairTo S Zq X q) Uc hc Θc (Sum.inl (OldTerm.triple j X z, i)) H₀‖ ≤
        3 * (1 + 3 * cζ) * E₀ / (c₁₅ * min α₀ α₁) * h * Real.exp (-(κ * linearSize S j X)) := by
  obtain ⟨a₆, c₁₅, cζ, ha₆, hc₁₅, hcζ, hTB⟩ := triple_bound_rep G hG hGc hconn R₀ P₀ hP₀
  refine ⟨a₆, c₁₅, cζ, ha₆, hc₁₅, hcζ, ?_⟩
  intro S Q hSL hSame hϱ hM' n hn hR27 hΩ2 hML hN4 OD E βo cZ Uc hc Θc α₀ α₁ E₀ κ hα₀ hα₁ hα₀a hα₁a T hET Zq hZq q
    Ux A' α₀' α₁' hα₀' hα₁' h6 h2 hrep j X z hτ hXZ harg
  exact hTB S Q hSL hSame hϱ hM' hn hR27 hΩ2 hML hN4 OD E βo cZ Uc hc Θc hα₀ hα₁ hα₀a hα₁a T hET q Ux A' j X z hτ
    ⟨direct_terms_iii_rep (Q := Q) hτ.2.1 hn hXZ hZq hα₀' hα₁' h6 h2 hrep, harg⟩

end RetainedSmallField
end CoreLean

end
