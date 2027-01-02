module

public import CoreLean.ParamMonoG
public import CoreLean.SF2
public import CoreLean.SF4

/-!
# The families of the operators with parameters

## Main definitions

* `CoreLean.WilsonLoop.ParameterFamilies`: walk families for the three operators `H`, `H₀`, `G̃` of
  a sequence of domains, with their numbers and the conclusions of Core `prop:parameter-field` for
  every centre.

## Implementation notes

* Core `def:parameter-operators` is stated for the old sequence of a step.  The families, and
  `prop:parameter-field`, are those of any sequence of domains with `Ω_{n+1} = ∅`, and the Core
  forms them so for the three sequences of the chain (`def:chain-fields`).
* **The centre.**  The families do not depend on the centre `Y_c`, which only chooses the cubes that
  carry a parameter; so the conclusions are asked for all centres.  A step has the empty centre in
  [WL] `sec:localisation-expansion`, and the cubes which meet the boxes are the centre in a chain.
* **The Dirichlet domain** `Ω_D` is the torus or a wide domain.  The Core forms the functions with
  parameters of the chain on the torus.  The background of a label is regular on its support only,
  and there the domain has to be one inside the support, as in a step (Core l. 7578).

## References

* Core `def:parameter-operators`, `prop:parameter-field`, `def:walk-expansion`,
  `lem:minimiser-walks`, `lem:second-operator-walks`, `def:chain-fields`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SequenceAverages SequenceIndex WalkBridge WalkLocal WalkFamilies

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" T:max => Form1 N (SequenceAverages.N0 T)

/-- **The families of the operators with parameters** (Core `def:parameter-operators`,
`prop:parameter-field`) of a sequence of domains `T`, for the parameters of the cubes of side
`L^m a_n` with the radius `exp κ`: walk families for `H`, `H₀` and `G̃`, the numbers of the
estimates, and the conclusions of `prop:parameter-field` (`PFConclusions`) and the restriction
property (`PFMono`, `PFSplitSrc`) for every centre.  The structure does not ask that the families expand the three
operators.  This is `ParameterFamilies.ExpandsAt`, which the families of the walks satisfy
(`LocalisationWalkConstants.IsSupplied`, `Core/LocalisationFamilies.lean`). -/
structure ParameterFamilies (T : SeqDom) (hG : G.LieInput) (m n : ℕ) (κ : ℝ) where
  /-- The block size of the walks is `M_w ≥ 12`. -/
  hM : 12 ≤ T.L ^ T.mM
  /-- The separation of the walk sequence is `R ≥ 12L`. -/
  hR : 12 * T.L ≤ T.R
  /-- The Dirichlet domain `Ω_D`. -/
  ΩD : Set (Tor (ellT T.L T.mT))
  /-- The Dirichlet domain is the torus or a union of cubes of the walks. -/
  hD : GridDirichlet T hM hR ΩD
  /-- The Dirichlet domain is wide. -/
  isWide : T.IsWide ΩD
  /-- The walk radius `R_W` of Core `def:walk-cubes`. -/
  RW : ℕ
  /-- The radius `R_X` of the local domains `𝔔_X`. -/
  RX : ℕ
  /-- The Hölder exponent `β` of the block norms. -/
  β : ℝ
  /-- The common walk family bound `B`. -/
  B : ℝ
  /-- The decay rate `δ` of the three families. -/
  δ : ℝ
  /-- The rate `θ` in the field estimates, with `δ₅ = θ/2`. -/
  θ : ℝ
  /-- The smallness constant `c_□` of the cube domains. -/
  ccube : ℝ
  /-- The smallness constant `c_E` of the local domains. -/
  cE : ℝ
  /-- The size `γ` of the second entry on the domains `𝔔_X`. -/
  γ : ℝ
  /-- The radius `a₃` used in the parameter field. -/
  a₃ : ℝ
  /-- The radius `a₅` used in the parameter field. -/
  a₅ : ℝ
  /-- The row smallness constant `c₁₂` of Core `prop:parameter-field`. -/
  c₁₂ : ℝ
  /-- The norm constant `C₁₉` of Core `prop:parameter-field`(iii). -/
  C₁₉ : ℝ
  /-- Index type of the family for `H`. -/
  IH : Type
  /-- Index type of the family for `H₀`. -/
  I₀ : Type
  /-- Index type of the family for `G̃`. -/
  IT : Type
  /-- Walks for `H`. -/
  ωH : IH → RWalk hD RW
  /-- Terms of `H` acting on the constraint rows. -/
  KH : IH → Quad T N → (LBond T → Mat) →L[ℂ] Fine T
  /-- Walks for `H₀`. -/
  ω₀ : I₀ → RWalk hD RW
  /-- Terms of `H₀` acting on the constraint rows. -/
  K₀ : I₀ → Quad T N → (LBond T → Mat) →L[ℂ] Fine T
  /-- Walks for `G̃`. -/
  ωT : IT → RWalk hD RW
  /-- Terms of `G̃` acting on sources in divergence form. -/
  KT : IT → Quad T N → (Form2 N (SequenceAverages.N0 T) × Form0 N (SequenceAverages.N0 T) ×
    Fine T) →L[ℂ] Fine T
  /-- The conclusions (ii)–(ix) of Core `prop:parameter-field` for these families, for every
  centre `Y_c`, on the local domains with any bound `γ' ≤ γ` of the second entry.  The walks, the
  operators, and the other numbers do not depend on `γ'`, and the field at the data zero is bounded by
  a multiple of `γ'`. -/
  pfAt : ∀ γ', 0 ≤ γ' → γ' ≤ γ → ∀ Yc,
    PFConclusions hG m n Yc κ β B δ θ ccube cE γ' RX ωH KH ω₀ K₀ ωT KT c₁₂ C₁₉ a₃ a₅
  /-- Restriction of the parameter field when the omitted parameters vanish. -/
  mono : ∀ Yc, PFMono hG m n Yc κ β ccube cE γ RX ωH KH ω₀ K₀ ωT KT c₁₂ a₃ a₅
  /-- The function with a source on a set of cubes which is separated from the others. -/
  splitSrc : ∀ Yc, PFSplitSrc hG m n Yc κ β ccube cE γ RX ωH KH ω₀ K₀ ωT KT c₁₂ a₃ a₅
  /-- The bounds of the terms of `G̃`. -/
  bT : IT → ℝ
  /-- The terms of `G̃` are a family of walk terms (Core `def:walk-expansion`), so that `G̃(s)𝔧` is
  local and covariant also for a source `𝔧` which is not that of the quadruple. -/
  famT : IsWalkFamily G (divKind β) (fieldKind1 β) (QXT (hM := hM) (hR := hR) G ccube cE RX γ β)
    B 1 δ ωT bT KT
  /-- The cubes of side `L^m a_n` of the parameters fit in the torus. -/
  le_top : m + n ≤ T.mT + T.k
  /-- The scale factor bound `L ≥ 9` of Core `lem:step-field`(ii). -/
  hL : 9 ≤ T.L
  /-- The exponent `β` is nonnegative. -/
  hβ : 0 ≤ β
  /-- The size `γ` of the second entry is nonnegative. -/
  hγ : 0 ≤ γ
  /-- The rate `θ` is positive. -/
  hθ : 0 < θ
  /-- The bound `C₁₉` is nonnegative. -/
  hC : 0 ≤ C₁₉
  /-- The separation product `R M_w` dominates `r₁(1/2, δ₅)`. -/
  hr : T.toContSeq.r1 (1 / 2) (θ / 2) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ)

/-- The Dirichlet domain of the families is wide, as an instance for the operators formed on it. -/
instance {T : SeqDom} {hG : G.LieInput} {m n : ℕ} {κ : ℝ} (E : ParameterFamilies T hG m n κ) :
    Fact (T.IsWide E.ΩD) := ⟨E.isWide⟩

/-- **The conclusions (ii)–(ix) of `prop:parameter-field`** for the families, for every centre `Y_c`,
on the local domains of the families. -/
theorem ParameterFamilies.pf {T : SeqDom} {hG : G.LieInput} {m n : ℕ} {κ : ℝ}
    (E : ParameterFamilies T hG m n κ) (Yc : Set (Tor (ellT T.L T.mT))) :
    PFConclusions hG m n Yc κ E.β E.B E.δ E.θ E.ccube E.cE E.γ E.RX E.ωH E.KH E.ω₀ E.K₀ E.ωT E.KT
      E.c₁₂ E.C₁₉ E.a₃ E.a₅ :=
  E.pfAt E.γ E.hγ le_rfl Yc

end CoreLean.WilsonLoop
