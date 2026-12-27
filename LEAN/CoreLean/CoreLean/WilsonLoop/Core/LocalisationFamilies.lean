module

public import CoreLean.ParamFinalJ
public import CoreLean.WilsonLoop.Core.LocalisationWalkConstants

/-!
# The families of the localisation field

## Main definitions

* `ParameterFieldData.Expands` records the three operator expansions at the background.
* `LocalisationWalkConstants.Supplies` gives families with these expansions and the analytic
  conclusions of Core `prop:parameter-field`.

## Main statements

* `exists_localisationWalkConstants_supplies` gives a cutoff for the walk exponent such that at
  every exponent `w` above it there are numbers of the field. The expansions identify the
  operators at parameters one in the proof of Core `lem:remainder-local`.

## References

* Core `def:parameter-operators`, `prop:parameter-field`, `lem:remainder-local`.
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
local notation "Ω" => (Set.univ : Set (Tor (ellT T.L T.mT)))
local notation "DD" => T.ef ⁻¹' Ω
local notation "lg" => fun A : Matˣ ↦ LogM (A : Mat)

/-- The operators expanded by the three families at the background quadruple
(Core `prop:parameter-field`(i)). Keep the inverse in the expansion of `H₀`
for the identification at parameters one (`paramField_one_eq_critical`). -/
def ParameterFieldData.Expands (E : ParameterFieldData T hG m n κ) : Prop :=
  let Φ := Quad.move (S := T) E.U E.v
  let Gv := SFBounds.GsD T hG (fun _ => True) lg Φ.U 1 DD (PairConcrete.aC_ne T)
  IsWalkExpansion E.KH Φ (LinearMap.toContinuousLinearMap (hpiD hG DD Φ)) ∧
  hpiD hG DD Φ = dirichletHpi hG Ω Φ.U Φ.J ∧
  (∃ Inv : (LBond T → Mat) →L[ℂ] (LBond T → Mat),
    IsWalkExpansion E.K₀ Φ ((LinearMap.toContinuousLinearMap Gv).comp
      ((LinearMap.toContinuousLinearMap (QseqStar T (fun _ => True) lg Φ.U)).comp Inv)) ∧
    ∀ ν, dirichletH0 hG Ω Φ.U ν = Gv (QseqStar T (fun _ => True) lg Φ.U (Inv (projD hG T ν)))) ∧
  IsWalkExpansion E.KT Φ ((LinearMap.toContinuousLinearMap (gtD hG DD Φ)).comp
    (LinearMap.toContinuousLinearMap (fSource Φ.U))) ∧
  gtD hG DD Φ = retainedSecondProjectedGreen hG Ω Φ.U Φ.J

/-- On a configuration of Core `thm:walks` with admissible quadruple `(U,0,0,J)`,
supply the families of Core `prop:parameter-field` for the empty centre. -/
def LocalisationWalkConstants.Supplies (W : LocalisationWalkConstants L) (hG : G.LieInput) : Prop :=
  ∀ {S : SeqDom} {n m : ℕ} {κ γ : ℝ}, IsWalkStep L W.w 1 W.P.size.R_sf S n →
    ∀ hw : W.w ≤ S.mM,
    let T := walkSeq S n W.w hw (retained_base_cells hw)
    W.Estimates T m κ → m + n ≤ T.mT + T.k → 0 ≤ κ →
    0 < γ → γ ≤ W.γ₀ → γ * Real.exp (112 * κ) ≤ W.c₁₂ →
    ∀ (hM : 12 ≤ T.L ^ T.mM) (hR : 12 * T.L ≤ T.R)
      (hD : GridDirichlet T hM hR Set.univ)
      (U : Config N (SequenceAverages.N0 T)) (J : Form1 N (SequenceAverages.N0 T)),
    (∀ μ x, J μ x ∈ G.lieC) → WalkConfig G T Set.univ W.aw U →
    WalkFamilies.Admissible hD (200 * L) (QXT (hM := hM) (hR := hR) G W.ccube W.cE (50 * L) γ (1/2))
      Set.univ (Quad.ofPair U J) →
    ∃ E : ParameterFieldData T hG m n κ, E.θ = W.δ / 4 ∧ E.c₁₂ = W.c₁₂ ∧
      E.C₁₉ = W.C₁₉ ∧ Quad.move E.U E.v = (Quad.ofPair U J : Quad T N) ∧ E.Expands

/-- **The families and numbers of the localisation expansion** (Core
`def:parameter-operators`, `prop:parameter-field`). Choose the walk block size above
the cutoffs for the propagator, the walks and the background before choosing the
numbers of the minimiser or any step. -/
theorem exists_localisationWalkConstants_supplies [CompactSpace G.carrier]
    [ConnectedSpace G.carrier] (hG : G.LieInput) (R₀ : SeqDom) (hL : 28 ≤ R₀.L) :
    ∃ w₀ : ℕ, ∀ w, w₀ ≤ w →
    ∃ W : LocalisationWalkConstants R₀.L, W.w = w ∧ W.Supplies hG := by
  obtain ⟨P, -⟩ := retained_propagator_corollary_at_reference R₀ G G.isClosed_mats hG
    G.isConnected_carrier zero_lt_one
  have hRW : 2 ≤ 200 * R₀.L := by omega
  obtain ⟨m₀, e₀, mw, aw, cc, cE, γb, δ, haw, hcc, hcE, hE, hγb, hδ, hfield⟩ :=
    parameter_field hG G.isClosed_mats G.isConnected_carrier R₀ hL (1 / 2)
      (by norm_num) (by norm_num) _ hRW
  obtain ⟨mw₀, hwalk⟩ := IsWalkStep.exists_walkSetting R₀ m₀ e₀ mw 1
  refine ⟨max mw₀ (max P.size.m₁ 1), fun w hcut ↦ ?_⟩
  have h12 : 12 ≤ R₀.L ^ w := by
    have h1 : 1 ≤ w := by omega
    exact (show 12 ≤ R₀.L by omega).trans
      (by simpa only [pow_one] using Nat.pow_le_pow_right R₀.Lpos h1)
  obtain ⟨B, γ₀, c, C, a₃, a₅, hB, hγ₀, hc, hC, hf⟩ := hfield w
  let W : LocalisationWalkConstants R₀.L := {
    hL, P, w, m₁_le := by omega, twelve_le := h12, δ, δ_pos := hδ, aw, aw_pos := haw
    ccube := cc, cE, cE_pos := hcE, cE_le := hE, γ₀, γ₀_pos := hγ₀
    c₁₂ := c, C₁₉ := C, c₁₂_pos := hc, C₁₉_nonneg := hC }
  refine ⟨W, rfl, ?_⟩
  intro S n m κ γ hS hw T hest hmn hκ hγ hγ' hsmall hM hR hD U J hJ hU hadm
  obtain ⟨e, m', hme, heM, hSL, h10, he, hm₀, he₀, hmw, h21, hnn, hRM, -⟩ :=
    hwalk (mw := w) (by omega) hS hw (retained_base_cells hw)
  have hRX : 32 * T.L ≤ 50 * R₀.L := by rw [show T.L = R₀.L from hSL]; omega
  have hsep : 27 * ((20 + 2 * (200 * R₀.L)) * T.L) ≤ T.R := by
    rw [show T.L = R₀.L from hSL]
    exact hS.walkBlock_le_walkR hw (retained_base_cells hw)
  obtain ⟨bH, b₀, bT, hH, h₀, hT, hpf⟩ := hf.2 γ hγ hγ' T hSL rfl hM hR hme heM h10 he hm₀
    he₀ hmw h21 hnn hRM hsep (50 * R₀.L) hRX (by omega) hD
  obtain ⟨Q, hgeo, hQ⟩ := hest.geometry
  have hΩ : T.Ω (n + 1) = ∅ := ite_eq_right (Nat.not_succ_le_self n)
  have hY := fun Yc ↦ hpf Q hgeo hQ m n Yc κ hest.walkBlock hΩ hmn hκ hest.large hest.log
    hest.summable hsmall
  let v := ((0 : Form1 N (SequenceAverages.N0 T)), (0 : Form2 N (SequenceAverages.N0 T)),
    (0 : Form0 N (SequenceAverages.N0 T)), J)
  have hv : Quad.move (S := T) U v = Quad.ofPair U J := by
    simp only [Quad.move, v, smul_zero, RelativeAverage.moveC_zero, Quad.ofPair]
  have hz := (G.lieCSubmodule hG).zero_mem
  let E : ParameterFieldData T hG m n κ := {
    hM, hR, hD, RW := 200 * R₀.L, RX := 50 * R₀.L, β := 1/2, B, δ, θ := δ/4
    ccube := cc, cE, γ, a₃ := a₃ κ, a₅ := a₅ κ, c₁₂ := c, C₁₉ := C
    IH := _, I₀ := _, IT := _, ωH := _, KH := _, ω₀ := _, K₀ := _, ωT := _, KT := _
    pf := fun Yc ↦ (hY Yc).1, mono := fun Yc ↦ (hY Yc).2.2, bT, famT := hT.1, le_top := hmn
    U, v, lie := ⟨fun _ _ ↦ hz, fun _ _ _ ↦ hz, fun _ ↦ hz, hJ⟩
    skew := fun _ _ _ ↦ (neg_zero : -(0 : Mat) = 0).symm
    adm := hv.symm ▸ hadm
    hL := by rw [show T.L = R₀.L from hSL]; omega
    hβ := by norm_num
    hθ := by positivity
    hC, hr := hest.field }
  refine ⟨E, rfl, rfl, rfl, hv, ?_⟩
  unfold ParameterFieldData.Expands
  dsimp only [E]
  rw [hv]
  have hskew : ∀ μ ν x, (Quad.ofPair (S := T) U J).K ν μ x = -(Quad.ofPair U J).K μ ν x :=
    fun _ _ _ ↦ (neg_zero : -(0 : Mat) = 0).symm
  have hψ : ∀ x, (Quad.ofPair (S := T) U J).ψ x ∈ G.lieC := fun _ ↦ hz
  have hg := And.intro hadm (And.intro hU (And.intro hskew hψ))
  obtain ⟨-, -, -, -, -, hexpH, hidH⟩ := hH
  obtain ⟨-, -, -, -, -, -, hexp₀⟩ := h₀
  obtain ⟨-, -, -, -, -, hexpT, hidT⟩ := hT
  obtain ⟨Inv, -, -, hi, hi'⟩ := hexp₀ _ hg
  exact ⟨hexpH _ hg, hidH _ hg, ⟨Inv, hi, hi'⟩, hexpT _ hg, hidT _ hg⟩

end CoreLean.WilsonLoop
