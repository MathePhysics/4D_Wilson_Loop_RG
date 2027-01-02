module

public import CoreLean.ParamFinalJ
public import CoreLean.SecondEntry16
public import CoreLean.WilsonLoop.Core.LocalisationWalkConstants
public import CoreLean.WilsonLoop.Core.ParameterFamilySecondEntry
public import CoreLean.WilsonLoop.Core.ParameterFamilySource
public import CoreLean.WilsonLoop.Core.RealFieldExpansions
public import CoreLean.WilsonLoop.Core.RowConeReal

/-!
# The families of the localisation field

## Main definitions

* `ParameterFamilies.ExpandsAt` records the three operator expansions at a quadruple, and
  `ParameterFieldData.Expands` at the background.
* `ParameterFamilies.IsReal`: the terms of the families are real at a real quadruple (Core
  `lem:real-walk-families`(ii)).
* `LocalisationWalkConstants.IsSupplied`: families with the numbers of the localisation field, with
  real terms, and with these expansions at the real quadruples.
* `LocalisationWalkConstants.SuppliesFamilies` gives such families on every sequence of domains with
  the block size of the walks, and `LocalisationWalkConstants.Supplies` on the walk sequence of a
  step, with an admissible quadruple.  `LocalisationWalkConstants.SuppliesFamiliesWith` gives such
  families with a further property.

## Main statements

* `exists_localisationWalkConstants_suppliesFamilies` gives a cutoff for the walk exponent such that
  at every exponent `w` above it there are numbers of the field, and
  `exists_localisationWalkConstants_supplies` the same for a step. The expansions identify the
  operators at parameters one in the proof of Core `lem:remainder-local`.
* `exists_localisationWalkConstants_suppliesFamiliesWith_readsCurrent`: the terms of these
  families read the second entry of a quadruple, and not its forms, and those of `G̃` read a source
  in divergence form through its current; `…_isPairFunction` is the first part alone.

## References

* Core `def:parameter-operators`, `prop:parameter-field`, `lem:remainder-local`,
  `lem:second-entry`(i), `lem:local-units`(iii).
* [WL] `sec:localisation-expansion`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SequenceAverages SequenceIndex WalkBridge WalkLocal WalkFamilies
  RetainedUnit SequenceOperators Transports RetainedVariational

variable {N L : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput}
  {T : SeqDom} {m n : ℕ} {κ : ℝ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "lg" => fun A : Matˣ ↦ LogM (A : Mat)

/-- The operators expanded by the three families at a quadruple `Φ` (Core
`prop:parameter-field`(i)). Keep the inverse in the expansion of `H₀`
for the identification at parameters one (`paramField_one_eq_critical`). -/
def ParameterFamilies.ExpandsAt (E : ParameterFamilies T hG m n κ) (Φ : Quad T N) : Prop :=
  let DD := T.ef ⁻¹' E.ΩD
  let Gv := SFBounds.GsD T hG (fun _ => True) lg Φ.U 1 DD (PairConcrete.aC_ne T)
  IsWalkExpansion E.KH Φ (LinearMap.toContinuousLinearMap (hpiD hG DD Φ)) ∧
  hpiD hG DD Φ = dirichletHpi hG E.ΩD Φ.U Φ.J ∧
  (∃ Inv : (LBond T → Mat) →L[ℂ] (LBond T → Mat),
    IsWalkExpansion E.K₀ Φ ((LinearMap.toContinuousLinearMap Gv).comp
      ((LinearMap.toContinuousLinearMap (QseqStar T (fun _ => True) lg Φ.U)).comp Inv)) ∧
    ∀ ν, dirichletH0 hG E.ΩD Φ.U ν = Gv (QseqStar T (fun _ => True) lg Φ.U (Inv (projD hG T ν)))) ∧
  IsWalkExpansion E.KT Φ ((LinearMap.toContinuousLinearMap (gtD hG DD Φ)).comp
    (LinearMap.toContinuousLinearMap (fSource Φ.U))) ∧
  gtD hG DD Φ = retainedSecondProjectedGreen hG E.ΩD Φ.U Φ.J

/-- **The terms of the three families are real at a real quadruple** (Core `prop:parameter-field`(i)
with `lem:real-walk-families`(ii)): at a quadruple `Φ = Φ^*` the terms of `H` and `H₀` map the data
with values in `𝔤`, and those of `G̃` the sources with values in `𝔤`, to forms with values in `𝔤`.
And at a gauge field whose quadruple is admissible on `Y(σ)` the averages at the rows of `Z(σ)` are
real. -/
structure ParameterFamilies.IsReal (E : ParameterFamilies T hG m n κ) : Prop where
  KH : ∀ i {Φ : Quad T N}, Φ.conj = Φ → ∀ ν : LBond T → Mat, (∀ c, ν c ∈ G.lie) →
    ∀ μ x, E.KH i Φ ν μ x ∈ G.lie
  K₀ : ∀ i {Φ : Quad T N}, Φ.conj = Φ → ∀ ν : LBond T → Mat, (∀ c, ν c ∈ G.lie) →
    ∀ μ x, E.K₀ i Φ ν μ x ∈ G.lie
  KT : ∀ i {Φ : Quad T N}, Φ.conj = Φ → ∀ s : Form2 N (SequenceAverages.N0 T) ×
      Form0 N (SequenceAverages.N0 T) × Form1 N (SequenceAverages.N0 T),
    (∀ μ ν x, s.1 μ ν x ∈ G.lie) → (∀ x, s.2.1 x ∈ G.lie) → (∀ μ x, s.2.2 μ x ∈ G.lie) →
    ∀ μ x, E.KT i Φ s μ x ∈ G.lie
  averages : ∀ (Yc σ : Set (Tor (ellT T.L T.mT))) {Φ : Quad T N}, WalkFamilies.Admissible E.hD E.RW
    (QXT (hM := E.hM) (hR := E.hR) G E.ccube E.cE E.RX E.γ E.β) (YSigma (S := T) m n Yc σ) Φ →
    LatticeKappa.IsGField G Φ.U → WalkLocal.HasRealAverages (S := T) G (ZSigma E.hD m n Yc σ) Φ.U

/-- The operators expanded by the three families at the background quadruple
(Core `prop:parameter-field`(i)). -/
def ParameterFieldData.Expands (E : ParameterFieldData T hG m n κ) : Prop :=
  E.toParameterFamilies.ExpandsAt (Quad.move (S := T) E.U E.v)

/-- Admissibility does not depend on the form in which the Dirichlet domain is given. -/
private theorem admissible_of_domain_eq {hM : 12 ≤ T.L ^ T.mM} {hR : 12 * T.L ≤ T.R}
    {Ω Ω' : Set (Tor (ellT T.L T.mT))} (h : Ω = Ω') {hD : GridDirichlet T hM hR Ω}
    {hD' : GridDirichlet T hM hR Ω'} {RW RX : ℕ} {cc cE γ β : ℝ}
    {Y : Set (Site (SequenceAverages.N0 T))} {Φ : Quad T N}
    (ha : WalkFamilies.Admissible hD RW (QXT (hM := hM) (hR := hR) G cc cE RX γ β) Y Φ) :
    WalkFamilies.Admissible hD' RW (QXT (hM := hM) (hR := hR) G cc cE RX γ β) Y Φ := by
  subst h
  exact ha

/-- `10 M_w < L^{m_𝕋}` for the walk sequence of a step. -/
theorem IsWalkStep.ten_mul_pow_lt_pow_mT {mw Rw : ℕ} {ϱ : ℝ} {S : SeqDom}
    (h : IsWalkStep L mw ϱ Rw S n) (hL : 28 ≤ L) : 10 * S.L ^ mw < S.L ^ S.mT := by
  rw [h.L_eq]
  refine lt_of_lt_of_le ?_ (h.walkBlock_le.trans (Nat.pow_le_pow_right (by omega) S.mM_le))
  exact Nat.mul_lt_mul_of_pos_right (by nlinarith only [hL]) (pow_pos (by omega) mw)

namespace LocalisationWalkConstants

/-- **Families with the numbers of the localisation field** (Core `prop:parameter-field`), with the
radius `γ` of the second entry: their terms are real at the real quadruples, and they expand the three
operators at every real quadruple which is admissible on all cubes of their Dirichlet domain, and
whose configuration is a regular gauge field. -/
structure IsSupplied (W : LocalisationWalkConstants L) (γ : ℝ)
    (E : ParameterFamilies T hG m n κ) : Prop where
  /-- `R_W = 200L`. -/
  RW_eq : E.RW = 200 * L
  /-- `R_X = 50L`. -/
  RX_eq : E.RX = 50 * L
  /-- The Hölder exponent is `1/2`. -/
  β_eq : E.β = 1 / 2
  /-- The rate of the field estimates. -/
  θ_eq : E.θ = W.δ / 4
  /-- The smallness constant of the cube domains. -/
  ccube_eq : E.ccube = W.ccube
  /-- The smallness constant of the local domains. -/
  cE_eq : E.cE = W.cE
  /-- The size of the second entry. -/
  γ_eq : E.γ = γ
  /-- The constraint radius. -/
  c₁₂_eq : E.c₁₂ = W.c₁₂
  /-- The field bound. -/
  C₁₉_eq : E.C₁₉ = W.C₁₉
  /-- The radius of the ball of the linearising map. -/
  a₃_eq : E.a₃ = W.a₃ κ
  /-- The radius of the ball of the fixed point. -/
  a₅_eq : E.a₅ = W.a₅ κ
  /-- The terms are real at the real quadruples. -/
  isReal : E.IsReal
  /-- The expansions of the operators, at the real quadruples which are admissible on all the cubes
  of the Dirichlet domain. The families are the real versions of those of `prop:parameter-field`,
  which expand the operators where these are real.
  This gives the operators of the Core at the parameters `(1, …, 1)`, at the new background.  The
  pairs of the chain are admissible on `Y(σ)` only, and nothing is said there. -/
  expandsAt : ∀ Φ : Quad T N, WalkFamilies.Admissible E.hD E.RW
      (QXT (hM := E.hM) (hR := E.hR) G E.ccube E.cE E.RX E.γ E.β) Set.univ Φ →
    Φ.conj = Φ → IsWalkGaugeField G T E.ΩD W.aw Φ.U → (∀ μ ν x, Φ.K ν μ x = -Φ.K μ ν x) →
    (∀ x, Φ.ψ x ∈ G.lieC) → E.ExpandsAt Φ

/-- **The families of Core `prop:parameter-field` on a sequence of domains**: for a sequence `T`
with the block size `M_w` of the walks and `Ω_{n+1} = ∅`, whose separation and torus are large
enough for the walks, for the parameters of the cubes of side `L^m a_n`, and for every Dirichlet
domain which is the torus or wide and a union of cubes of the walks. -/
def SuppliesFamilies (W : LocalisationWalkConstants L) (hG : G.LieInput) : Prop :=
  ∀ {T : SeqDom} {n m : ℕ} {κ γ : ℝ}, T.L = L → T.mM = W.w → T.Ω (n + 1) = ∅ →
    27 * ((20 + 2 * (200 * L)) * L) ≤ T.R → 10 * T.L ^ T.mM < T.L ^ T.mT →
    W.Estimates T m κ → m + n ≤ T.mT + T.k → 0 ≤ κ →
    0 < γ → γ ≤ W.γ₀ → γ * Real.exp (112 * κ) ≤ W.c₁₂ →
    ∀ (hM : 12 ≤ T.L ^ T.mM) (hR : 12 * T.L ≤ T.R) {ΩD : Set (Tor (ellT T.L T.mT))},
      GridDirichlet T hM hR ΩD → T.IsWide ΩD →
    ∃ E : ParameterFamilies T hG m n κ, W.IsSupplied γ E ∧ E.ΩD = ΩD

/-- **The families of `SuppliesFamilies` with a further property `P`**, for example that their terms
read the second entry of a quadruple only (`ParameterFamilies.IsPairFunction`). -/
def SuppliesFamiliesWith (W : LocalisationWalkConstants L) (hG : G.LieInput)
    (P : ∀ {T : SeqDom} {m n : ℕ} {κ : ℝ}, ParameterFamilies T hG m n κ → Prop) : Prop :=
  ∀ {T : SeqDom} {n m : ℕ} {κ γ : ℝ}, T.L = L → T.mM = W.w → T.Ω (n + 1) = ∅ →
    27 * ((20 + 2 * (200 * L)) * L) ≤ T.R → 10 * T.L ^ T.mM < T.L ^ T.mT →
    W.Estimates T m κ → m + n ≤ T.mT + T.k → 0 ≤ κ →
    0 < γ → γ ≤ W.γ₀ → γ * Real.exp (112 * κ) ≤ W.c₁₂ →
    ∀ (hM : 12 ≤ T.L ^ T.mM) (hR : 12 * T.L ≤ T.R) {ΩD : Set (Tor (ellT T.L T.mT))},
      GridDirichlet T hM hR ΩD → T.IsWide ΩD →
    ∃ E : ParameterFamilies T hG m n κ, (W.IsSupplied γ E ∧ E.ΩD = ΩD) ∧ P E

/-- The families with no further property. -/
theorem suppliesFamiliesWith_true {W : LocalisationWalkConstants L} :
    W.SuppliesFamiliesWith hG (fun _ ↦ True) ↔ W.SuppliesFamilies hG := by
  simp only [SuppliesFamiliesWith, SuppliesFamilies, and_true]

/-- Families with a further property have every weaker one. -/
theorem SuppliesFamiliesWith.mono {W : LocalisationWalkConstants L}
    {P Q : ∀ {T : SeqDom} {m n : ℕ} {κ : ℝ}, ParameterFamilies T hG m n κ → Prop}
    (hf : W.SuppliesFamiliesWith hG P)
    (hPQ : ∀ {T : SeqDom} {m n : ℕ} {κ : ℝ} (E : ParameterFamilies T hG m n κ), P E → Q E) :
    W.SuppliesFamiliesWith hG Q :=
  fun h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ hM hR _ hD hW ↦
    (hf h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ hM hR hD hW).imp fun E ↦ And.imp_right (hPQ E)

/-- Families with a further property are families. -/
theorem SuppliesFamiliesWith.suppliesFamilies {W : LocalisationWalkConstants L}
    {P : ∀ {T : SeqDom} {m n : ℕ} {κ : ℝ}, ParameterFamilies T hG m n κ → Prop}
    (hf : W.SuppliesFamiliesWith hG P) : W.SuppliesFamilies hG :=
  fun h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ hM hR _ hD hW ↦
    (hf h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ hM hR hD hW).imp fun _ ↦ And.left

/-- On a regular gauge field of the walks with a real current and admissible quadruple `(U,0,0,J)`,
supply the families of Core `prop:parameter-field` for the empty centre. -/
def Supplies (W : LocalisationWalkConstants L) (hG : G.LieInput) : Prop :=
  ∀ {S : SeqDom} {n m : ℕ} {κ γ : ℝ}, IsWalkStep L W.w 1 W.P.size.R_sf S n →
    ∀ hw : W.w ≤ S.mM,
    let T := walkSeq S n W.w hw (retained_base_cells hw)
    W.Estimates T m κ → m + n ≤ T.mT + T.k → 0 ≤ κ →
    0 < γ → γ ≤ W.γ₀ → γ * Real.exp (112 * κ) ≤ W.c₁₂ →
    ∀ (hM : 12 ≤ T.L ^ T.mM) (hR : 12 * T.L ≤ T.R)
      (hD : GridDirichlet T hM hR Set.univ)
      (U : Config N (SequenceAverages.N0 T)) (J : Form1 N (SequenceAverages.N0 T)),
    (∀ μ x, J μ x ∈ G.lie) → IsWalkGaugeField G T Set.univ W.aw U →
    WalkFamilies.Admissible hD (200 * L) (QXT (hM := hM) (hR := hR) G W.ccube W.cE (50 * L) γ (1/2))
      Set.univ (Quad.ofPair U J) →
    ∃ E : ParameterFieldData T hG m n κ, E.θ = W.δ / 4 ∧ E.c₁₂ = W.c₁₂ ∧
      E.C₁₉ = W.C₁₉ ∧ Quad.move E.U E.v = (Quad.ofPair U J : Quad T N) ∧ E.Expands ∧
      E.ΩD = Set.univ

/-- **The step version follows from the version for a sequence**: the walk sequence of a step has
the block size of the walks, and its separation and torus are large enough. -/
theorem SuppliesFamilies.supplies {W : LocalisationWalkConstants L} (hf : W.SuppliesFamilies hG) :
    W.Supplies hG := by
  intro S n m κ γ hS hw T hest hmn hκ hγ hγ' hsmall hM hR hD U J hJ hU hadm
  have hSL : T.L = L := hS.L_eq
  obtain ⟨E, hE, hEΩ⟩ := hf (T := T) (n := n) hSL rfl (ite_eq_right (Nat.not_succ_le_self n))
    (hS.walkBlock_le_walkR hw (retained_base_cells hw))
    (hS.ten_mul_pow_lt_pow_mT W.hL) hest hmn hκ hγ hγ' hsmall hM hR hD (Or.inl rfl)
  let v := ((0 : Form1 N (SequenceAverages.N0 T)), (0 : Form2 N (SequenceAverages.N0 T)),
    (0 : Form0 N (SequenceAverages.N0 T)), J)
  have hv : Quad.move (S := T) U v = Quad.ofPair U J := by
    simp only [Quad.move, v, smul_zero, RelativeAverage.moveC_zero, Quad.ofPair]
  have hz := (G.lieCSubmodule hG).zero_mem
  have hadm' : WalkFamilies.Admissible E.hD E.RW
      (QXT (hM := E.hM) (hR := E.hR) G E.ccube E.cE E.RX E.γ E.β) Set.univ (Quad.ofPair U J) := by
    rw [hE.RW_eq, hE.RX_eq, hE.β_eq, hE.ccube_eq, hE.cE_eq, hE.γ_eq]
    exact admissible_of_domain_eq hEΩ.symm hadm
  have hskew (μ ν : Fin 4) (x : Site (SequenceAverages.N0 T)) :
      (0 : Mat) = -(0 : Mat) := neg_zero.symm
  let E' : ParameterFieldData T hG m n κ := {
    toParameterFamilies := E, U, v
    lie := ⟨fun _ _ ↦ hz, fun _ _ _ ↦ hz, fun _ ↦ hz, fun μ x ↦ GaugeGroup.lie_subset_lieC (hJ μ x)⟩
    skew := hskew
    adm := hv.symm ▸ hadm' }
  refine ⟨E', hE.θ_eq, hE.c₁₂_eq, hE.C₁₉_eq, hv, ?_, hEΩ⟩
  change E.ExpandsAt (Quad.move (S := T) U v)
  rw [hv]
  exact hE.expandsAt _ hadm' (Quad.conj_ofPair hU.1 hJ) (hEΩ.symm ▸ hU) hskew fun _ ↦ hz

end LocalisationWalkConstants

/-- **The families and numbers of the operators with parameters on a sequence of domains** (Core
`def:parameter-operators`, `prop:parameter-field`).  The block size `M_w = L^w` of the walks is any
one above a cutoff which depends on `L` and `G` only, and the numbers depend on `w`; all are chosen
before the sequence, its block size, and the parameter `κ`.  The terms of the families read the
second entry of a quadruple only (Core `lem:second-entry`(i)), and those of `G̃` read a source in
divergence form through its current only (Core `prop:parameter-field`(i)).  They are the real versions
of the families of `prop:parameter-field` (Core `lem:real-walk-families`). -/
theorem exists_localisationWalkConstants_suppliesFamiliesWith_readsCurrent
    [CompactSpace G.carrier] [ConnectedSpace G.carrier] (hG : G.LieInput) (R₀ : SeqDom)
    (hL : 28 ≤ R₀.L) :
    ∃ w₀ : ℕ, ∀ w, w₀ ≤ w →
    ∃ W : LocalisationWalkConstants R₀.L, W.w = w ∧
      W.SuppliesFamiliesWith hG fun E ↦ E.IsPairFunction ∧ E.ReadsCurrent := by
  obtain ⟨P, -⟩ := retained_propagator_corollary_at_reference R₀ G G.isClosed_mats hG
    G.isConnected_carrier zero_lt_one
  have hRW : 2 ≤ 200 * R₀.L := by omega
  obtain ⟨m₀, e₀, mw, aw, cc, cE, γb, δ, haw, hcc, hcE, hE, hγb, hδ, hfield⟩ :=
    parameter_field hG G.isClosed_mats G.isConnected_carrier R₀ hL (1 / 2)
      (by norm_num) (by norm_num) _ hRW
  obtain ⟨cs₀, hcs₀, hunif⟩ := parameter_field_uniform hG G.isClosed_mats G.isConnected_carrier R₀.L hL
    (1 / 2) δ (by norm_num) hδ
  obtain ⟨mR, aR, haR, hreal⟩ := exists_operatorsReal hG R₀
  obtain ⟨cA, hcA, hav⟩ := WalkLocal.exists_hasRealAverages_of_admissible hG R₀.L (by omega)
  obtain ⟨cs, hcsEq⟩ : ∃ cs : ℝ, cs = min cs₀ cA := ⟨_, rfl⟩
  have hcs : 0 < cs := hcsEq ▸ lt_min hcs₀ hcA
  have hcs₁ : cs ≤ cs₀ := hcsEq ▸ min_le_left _ _
  have hcs₂ : cs ≤ cA := hcsEq ▸ min_le_right _ _
  set e := max (max e₀ 2) (m₀ + 2) with he
  refine ⟨max (max (max mw (e + 1)) (max P.size.m₁ 1)) mR, fun w hcut ↦ ?_⟩
  have h12 : 12 ≤ R₀.L ^ w := (show 12 ≤ R₀.L by omega).trans (Nat.le_self_pow (by omega) _)
  obtain ⟨B, γ₀, c₀, C₀, r₃, r₅, hB, hγ₀, -, -, -, hf⟩ := hfield w
  obtain ⟨c, C, a₃, a₅, hc, hC, hr, hU⟩ := hunif (200 * R₀.L) B hB
  let W : LocalisationWalkConstants R₀.L := {
    hL, P, w, m₁_le := by omega, twelve_le := h12, δ, δ_pos := hδ
    aw := min aw aR, aw_pos := lt_min haw haR
    ccube := min cc cs, cE := min cE (min cc cs), cE_pos := lt_min hcE (lt_min hcc hcs)
    cE_le := min_le_right _ _, γ₀, γ₀_pos := hγ₀
    c₁₂ := c, C₁₉ := C, c₁₂_pos := hc, C₁₉_nonneg := hC
    a₃, a₅, radii_pos := hr }
  refine ⟨W, rfl, ?_⟩
  intro T n m κ γ hTL hTw hΩ hsep h10 hest hmn hκ hγ hγ' hsmall hM hR ΩD hD hWD
  have : Fact (T.IsWide ΩD) := ⟨hWD⟩
  replace hTw : T.mM = w := hTw
  have hLR : (20 + 2 * (200 * R₀.L)) * T.L ≤ T.R := by
    rw [hTL]
    exact (Nat.le_mul_of_pos_left _ (by norm_num)).trans hsep
  have h21 : 21 * T.L ≤ T.R := (Nat.mul_le_mul_right _ (by omega)).trans hLR
  have hmT : 2 ≤ T.mT := by
    have := (Nat.pow_lt_pow_iff_right (a := T.L) (by omega)).1
      ((Nat.le_mul_of_pos_left _ (by norm_num)).trans_lt h10)
    omega
  have hme : m₀ + 1 ≤ e := by omega
  have heM : e + 1 ≤ T.mM := by omega
  have hRXW : 50 * R₀.L ≤ 200 * R₀.L := by omega
  obtain ⟨bH, b₀, bT, hH, h₀, hT, -⟩ := hf γ hγ hγ' T hTL hTw hM hR hme heM h10
    (by omega) le_rfl (by omega) (by omega)
    (by
      rw [hTL]
      calc 21 * R₀.L ≤ R₀.L ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ (by omega)
        _ ≤ R₀.L ^ (e - m₀) := Nat.pow_le_pow_right (by omega) (by omega))
    (nn_ge_of T T.three_le_L hmT) (by exact_mod_cast Nat.mul_le_mul_right (T.L ^ T.mM) h21)
    (by rwa [hTL]) (50 * R₀.L) (by omega) hRXW hD
  obtain ⟨Q, hgeo, hQ⟩ := hest.geometry
  obtain ⟨hfH, hHL, hHV, hHr, hHread, hexpH, hidH⟩ := hH
  obtain ⟨hf₀, h₀L, h₀V, h₀r, h₀read, -, hexp₀⟩ := h₀
  obtain ⟨hfT, hTv, hTV, hrad, hfac, hexpT, hidT⟩ := hT
  -- the real versions of the three families, on the smaller local domains
  have hF := (AreFieldFamilies.mono (AreFieldFamilies.mk (hG := hG) hfH hHL hHV hHr hHread hf₀ h₀L h₀V h₀r h₀read
    hfT hTv hTV (fun i ↦ (hrad i).1) (fun i ↦ (hrad i).2) hfac) (min_le_left cc cs) (min_le_left cE (min cc cs)) le_rfl).real
  have hM3 : 3 ≤ T.mM := by omega
  have hL28 : 28 ≤ T.L := hTL ▸ hL
  have hRM : 21 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) := by
    exact_mod_cast h21.trans (Nat.le_mul_of_pos_right _ (pow_pos T.Lpos _))
  have hRM4 : 4 * (T.L : ℝ) + 2 < ((T.R * T.L ^ T.mM : ℕ) : ℝ) := by
    have h₂ : (28 : ℝ) ≤ T.L := by exact_mod_cast hL28
    linarith only [hRM, h₂]
  have h12L : 12 * (T.L : ℝ) ^ 2 ≤ ((T.L ^ T.mM : ℕ) : ℝ) := by
    have h₃ : T.L ^ 3 ≤ T.L ^ T.mM := Nat.pow_le_pow_right T.Lpos hM3
    have h₄ : 12 * T.L ^ 2 ≤ T.L ^ 3 := by
      rw [pow_succ T.L 2, mul_comm 12]
      exact Nat.mul_le_mul_left _ (by omega)
    exact_mod_cast h₄.trans h₃
  have h10T : 10 < T.L ^ T.mT := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (pow_pos T.Lpos _)) h10
  have hFγ {γ' : ℝ} (h : γ' ≤ γ) := hF.mono (le_refl (min cc cs)) (le_refl (min cE (min cc cs))) h
  have hY := fun (γ' : ℝ) (h₀ : 0 ≤ γ') (h : γ' ≤ γ) Yc ↦ hU T hD hTL hM3 (by rwa [hTL]) hRM4 h12L h10T (nn_ge_of T T.three_le_L hmT) Q hgeo hQ
    (min cc cs) (min cE (min cc cs)) (50 * R₀.L) γ' (lt_min hcc hcs).le ((min_le_right _ _).trans hcs₁) (min_le_right _ _) h₀
    (hFγ h).famH hF.lieH hF.firstH hF.radiusH (hFγ h).fam0 hF.lie0 hF.first0 hF.radius0 (hFγ h).famT hF.lieT hF.firstT hF.radiusT
    hF.lastT hF.factor hF.readH hF.read0 m n Yc κ hest.walkBlock hΩ hmn hκ hest.large hest.log hest.summable
    ((mul_le_mul_of_nonneg_right h (Real.exp_pos (112 * κ)).le).trans hsmall)
  let E : ParameterFamilies T hG m n κ := {
    hM, hR, ΩD, hD, isWide := hWD, RW := 200 * R₀.L, RX := 50 * R₀.L, β := 1/2, B, δ, θ := δ/4
    ccube := min cc cs, cE := min cE (min cc cs), γ, a₃ := a₃ κ, a₅ := a₅ κ, c₁₂ := c, C₁₉ := C
    IH := _, I₀ := _, IT := _, ωH := _, KH := _, ω₀ := _, K₀ := _, ωT := _, KT := _
    pfAt := fun γ' h₀ h Yc ↦ (hY γ' h₀ h Yc).1, mono := fun Yc ↦ (hY γ hγ.le le_rfl Yc).2.2.1
    splitSrc := fun Yc ↦ (hY γ hγ.le le_rfl Yc).2.2.2, bT
    famT := hF.famT, le_top := hmn
    hL := by omega
    hβ := by norm_num
    hγ := hγ.le
    hθ := by positivity
    hC, hr := hest.field }
  have h𝔔 := QXT_conj (S := T) (hM := hM) (hR := hR) G (ccube := min cc cs) (cE := min cE (min cc cs)) (RX := 50 * R₀.L) (γ := γ) (β := 1 / 2)
  have hOk : ∀ Φ : Quad T N, VOk G Φ → VOk G Φ.conj := fun _ ↦ vOk_conj
  have hsub : ∀ q r, QXT (hM := hM) (hR := hR) (N := N) G (min cc cs) (min cE (min cc cs)) (50 * R₀.L) γ (1 / 2) q r ⊆
      QXT (hM := hM) (hR := hR) (N := N) G cc cE (50 * R₀.L) γ (1 / 2) q r :=
    fun q r ↦ QXT_sub G (min_le_left cc cs) (min_le_left cE (min cc cs)) le_rfl (50 * R₀.L) (1 / 2) q r
  refine ⟨E, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨?_, ?_, ?_, ?_⟩, fun Φ hadm hΦ hU' hskew hψ ↦ ?_⟩, rfl⟩,
    ⟨by omega, SEProper.real (dataConj hG T) (formConj hG T (1 / 2)) h𝔔 hOk (seProper_tKH hD hme heM G hG hRW hRXW γb _),
      SEProper.real (dataConj hG T) (formConj hG T (1 / 2)) h𝔔 hOk (seProper_tKH0 hD hme heM G hG hRW hRXW γb _),
      SEProper.real (sourceConj hG T (1 / 2)) (formConj hG T (1 / 2)) h𝔔 hOk (seProper_tKGt hD hme heM G hG hRW hRXW γb _)⟩,
    ⟨by omega, hF.lastT, hF.factor⟩⟩
  · exact fun i Φ hΦ ν hν μ x ↦ realTerm_mem_lie hG (1 / 2) (dataConj hG T) hHL i hΦ (funext fun c ↦ (hν c).1) μ x
  · exact fun i Φ hΦ ν hν μ x ↦ realTerm_mem_lie hG (1 / 2) (dataConj hG T) h₀L i hΦ (funext fun c ↦ (hν c).1) μ x
  · intro i Φ hΦ s h₁ h₂ h₃ μ x
    exact realTerm_mem_lie hG (1 / 2) (sourceConj hG T (1 / 2)) hTv i hΦ
      (Prod.ext (funext fun μ ↦ funext fun ν ↦ funext fun x ↦ (h₁ μ ν x).1)
        (Prod.ext (funext fun x ↦ (h₂ x).1) (funext fun μ ↦ funext fun x ↦ (h₃ μ x).1))) μ x
  · exact fun Yc σ Φ hadm hU ↦ hav T hTL hmT (by omega) hM hR h12L hD (min cc cs) (min cE (min cc cs)) γ (1 / 2) (200 * R₀.L) (50 * R₀.L) m n Yc σ
      (lt_min hcc hcs).le ((min_le_right _ _).trans hcs₂) Φ hadm hU
  have hg := And.intro (fun q r hq hr hY ↦ hsub q r (hadm q r hq hr hY))
    (And.intro ((hU'.mono (min_le_left aw aR)).walkConfig hG) (And.intro hskew hψ))
  have hR' : AreOperatorsReal hG ΩD Φ.U Φ.J := hreal T hTL (by omega) hmT h21 h10 hM hR hD hWD Φ.U (hU'.mono (min_le_right aw aR))
    Φ.J (Quad.J_hermitian_of_conj_eq hΦ)
  obtain ⟨Inv, -, hi, hi'⟩ := hexp₀ _ hg
  exact ⟨hR'.expansion_H hΦ (hexpH _ hg) (hidH _ hg), hidH _ hg, hR'.expansion_H0 hΦ hi hi',
    hR'.expansion_T hΦ (hexpT _ hg) (hidT _ hg), hidT _ hg⟩

/-- **The families and numbers of the operators with parameters on a sequence of domains** (Core
`def:parameter-operators`, `prop:parameter-field`), whose terms read the second entry of a quadruple
only (Core `lem:second-entry`(i)). -/
theorem exists_localisationWalkConstants_suppliesFamiliesWith_isPairFunction
    [CompactSpace G.carrier] [ConnectedSpace G.carrier] (hG : G.LieInput) (R₀ : SeqDom)
    (hL : 28 ≤ R₀.L) :
    ∃ w₀ : ℕ, ∀ w, w₀ ≤ w →
    ∃ W : LocalisationWalkConstants R₀.L, W.w = w ∧
      W.SuppliesFamiliesWith hG ParameterFamilies.IsPairFunction :=
  (exists_localisationWalkConstants_suppliesFamiliesWith_readsCurrent hG R₀ hL).imp
    fun _ h w hw ↦ (h w hw).imp fun _ hW ↦
      ⟨hW.1, LocalisationWalkConstants.SuppliesFamiliesWith.mono hW.2 fun _ ↦ And.left⟩

/-- **The families and numbers of the operators with parameters on a sequence of domains** (Core
`def:parameter-operators`, `prop:parameter-field`), without the statement on the second entry. -/
theorem exists_localisationWalkConstants_suppliesFamilies [CompactSpace G.carrier]
    [ConnectedSpace G.carrier] (hG : G.LieInput) (R₀ : SeqDom) (hL : 28 ≤ R₀.L) :
    ∃ w₀ : ℕ, ∀ w, w₀ ≤ w →
    ∃ W : LocalisationWalkConstants R₀.L, W.w = w ∧ W.SuppliesFamilies hG :=
  (exists_localisationWalkConstants_suppliesFamiliesWith_isPairFunction hG R₀ hL).imp
    fun _ h w hw ↦ (h w hw).imp fun _ hW ↦
      ⟨hW.1, LocalisationWalkConstants.SuppliesFamiliesWith.suppliesFamilies hW.2⟩

/-- **The families and numbers of the localisation expansion** (Core
`def:parameter-operators`, `prop:parameter-field`). Choose the walk block size above
the cutoffs for the propagator, the walks and the background before choosing the
numbers of the minimiser or any step. -/
theorem exists_localisationWalkConstants_supplies [CompactSpace G.carrier]
    [ConnectedSpace G.carrier] (hG : G.LieInput) (R₀ : SeqDom) (hL : 28 ≤ R₀.L) :
    ∃ w₀ : ℕ, ∀ w, w₀ ≤ w →
    ∃ W : LocalisationWalkConstants R₀.L, W.w = w ∧ W.Supplies hG := by
  obtain ⟨w₀, h⟩ := exists_localisationWalkConstants_suppliesFamilies hG R₀ hL
  refine ⟨w₀, fun w hw ↦ ?_⟩
  obtain ⟨W, hWw, hW⟩ := h w hw
  exact ⟨W, hWw, hW.supplies⟩

end CoreLean.WilsonLoop
