module

public import CoreLean.WilsonLoop.Core.StepLocalisationAnalytic

/-!
# The Hölder exponent of the localisation chart

## Main definitions

`LocalisationWalkConstants.SuppliesHolder` records the exponent of the block norms
alongside the operator expansions at the background quadruple.

## Main statements

* `LocalisationWalkConstants.SuppliesFamilies.suppliesHolder` retains the exponent
  `1 / 2` of the supplied families when forming the field data on the torus.
* `exists_analyticLocalisationChart_holder` gives the analytic chart with this exponent
  at every positive-order step in the localisation setting.

## Implementation notes

The exponent is a projection of the same families through both chart constructions.
The conclusion of `exists_localisationWalkConstants_supplies` follows from
`exists_localisationWalkConstants_suppliesHolder` by
`LocalisationWalkConstants.SuppliesHolder.supplies`.
This leaves the hypotheses of results using `Supplies` unchanged.

## References

* Core `def:block-bounds`, `prop:parameter-field`, `lem:background-admissible`.
* [WL] `sec:localisation-expansion`, `eq:localised-h-bound`, `eq:localised-h-size`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SequenceAverages SequenceIndex WalkBridge WalkLocal WalkFamilies RetainedUnit

variable {N L : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput}

namespace LocalisationWalkConstants

/-- For a regular gauge field of the walks with a real current and an admissible pair, supply the
field data of `prop:parameter-field` with the exponent `1 / 2` of the chosen block norms
(Core `def:block-bounds`). -/
def SuppliesHolder (W : LocalisationWalkConstants L) (hG : G.LieInput) : Prop :=
  ∀ {S : SeqDom} {n m : ℕ} {κ γ : ℝ}, IsWalkStep L W.w 1 W.P.size.R_sf S n →
    ∀ hw : W.w ≤ S.mM,
    let T := walkSeq S n W.w hw (retained_base_cells hw)
    W.Estimates T m κ → m + n ≤ T.mT + T.k → 0 ≤ κ →
    0 < γ → γ ≤ W.γ₀ → γ * Real.exp (112 * κ) ≤ W.c₁₂ →
    ∀ (hM : 12 ≤ T.L ^ T.mM) (hR : 12 * T.L ≤ T.R)
      (hD : GridDirichlet T hM hR Set.univ)
      (U : Config N (SequenceAverages.N0 T)) (J : Form1 N (SequenceAverages.N0 T)),
    (∀ μ x, J μ x ∈ G.lie) → IsWalkGaugeField G T Set.univ W.aw U →
    WalkFamilies.Admissible hD (200 * L)
      (QXT (hM := hM) (hR := hR) G W.ccube W.cE (50 * L) γ (1 / 2))
      Set.univ (Quad.ofPair U J) →
    ∃ E : ParameterFieldData T hG m n κ, E.θ = W.δ / 4 ∧ E.c₁₂ = W.c₁₂ ∧
      E.C₁₉ = W.C₁₉ ∧ Quad.move E.U E.v = (Quad.ofPair U J : Quad T N) ∧ E.Expands ∧
      E.ΩD = Set.univ ∧ E.β = 1 / 2

variable {W : LocalisationWalkConstants L}

/-- The families supplied on sequences of domains give the field data of Core
`prop:parameter-field` on the walk sequence of a step, with their exponent intact. -/
theorem SuppliesFamilies.suppliesHolder (hf : W.SuppliesFamilies hG) :
    W.SuppliesHolder hG := by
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
    exact fun q r hq ↦ hadm q r (inDdir_univ E.hD hq)
  have hskew (μ ν : Fin 4) (x : Site (SequenceAverages.N0 T)) :
      v.2.1 μ ν x = -v.2.1 ν μ x := neg_zero.symm
  let E' : ParameterFieldData T hG m n κ := {
    toParameterFamilies := E, U, v
    lie := ⟨fun _ _ ↦ hz, fun _ _ _ ↦ hz, fun _ ↦ hz, fun μ x ↦ GaugeGroup.lie_subset_lieC (hJ μ x)⟩
    skew := hskew
    adm := hv.symm ▸ hadm' }
  refine ⟨E', hE.θ_eq, hE.c₁₂_eq, hE.C₁₉_eq, hv, ?_, hEΩ, hE.β_eq⟩
  change E.ExpandsAt (Quad.move (S := T) U v)
  rw [hv]
  exact hE.expandsAt _ hadm' (Quad.conj_ofPair hU.1 hJ) (hEΩ.symm ▸ hU) hskew fun _ ↦ hz

/-- Forget the exponent in the step version of Core `prop:parameter-field`. -/
theorem SuppliesHolder.supplies (hf : W.SuppliesHolder hG) : W.Supplies hG := by
  intro S n m κ γ hS hw T hest hmn hκ hγ hγ' hsmall hM hR hD U J hJ hU hadm
  refine (hf hS hw hest hmn hκ hγ hγ' hsmall hM hR hD U J hJ hU hadm).imp ?_
  rintro E ⟨hθ, hc, hC, hΦ, hexp, hΩ, -⟩
  exact ⟨hθ, hc, hC, hΦ, hexp, hΩ⟩

end LocalisationWalkConstants

/-- At every sufficiently large walk exponent one can choose constants supplying the
families of Core `prop:parameter-field` on steps with Hölder exponent `1 / 2`. -/
theorem exists_localisationWalkConstants_suppliesHolder [CompactSpace G.carrier]
    [ConnectedSpace G.carrier] (hG : G.LieInput) (R₀ : SeqDom) (hL : 28 ≤ R₀.L) :
    ∃ w₀ : ℕ, ∀ w, w₀ ≤ w →
    ∃ W : LocalisationWalkConstants R₀.L, W.w = w ∧ W.SuppliesHolder hG := by
  obtain ⟨w₀, h⟩ := exists_localisationWalkConstants_suppliesFamilies hG R₀ hL
  refine ⟨w₀, fun w hw ↦ ?_⟩
  obtain ⟨W, hWw, hf⟩ := h w hw
  exact ⟨W, hWw, hf.suppliesHolder⟩

variable [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r}
  {n eMc : ℕ} {ε₁ c : ℝ}

section StepSetting

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R}
  {a₀v a₁v B₃ : ℝ} {Mc : ℕ} {V : Data G S}

/-- In Core `def:step-setting`, one can choose a chart of `prop:parameter-field` at the step
background with exponent `1 / 2` for every selection of bonds. Reblocking for the walks
preserves the parameter grid of [WL] `sec:localisation-expansion`. -/
theorem LocalisationWalkConstants.SuppliesHolder.exists_localisationChart [ConnectedSpace G.carrier]
    {W : LocalisationWalkConstants L} (hf : W.SuppliesHolder hG) (ha : W.AdmitsBackground hG c)
    (hset : D.IsStepSetting hr hG a₀v a₁v B₃ Mc n V ε₁) (hL : S.L = L) (hn : n < S.k)
    (hLMc : S.L ≤ Mc) (𝔱 : TransportRule G S) {κ : ℝ} (hκ : 1 ≤ κ)
    (hblock : (W.data eMc).IsBlockSize κ (L ^ e)) (hc : max B₃ 0 * ε₁ ≤ c) {γ : ℝ}
    (hγ : 0 < γ) (hγ₀ : γ ≤ W.γ₀) (hγc : γ * Real.exp (112 * κ) ≤ W.c₁₂)
    (hγb : (L : ℝ) ^ 3 * (max B₃ 0 * ε₁) < γ) (E : Finset (Fin 4 × Site (S.cellNum n))) :
    ∃ (hw : W.w ≤ e) (X : LocalisationChart S e hn.le (S.grid (e + n) (by omega)) hG κ E),
      X.toStepLocalisationGrid = StepLocalisationGrid.ofDomainSeq D hn.le hw (by omega) ∧
      X.AtBackground W (D.stepBackground hr hG 𝔱 a₀v a₁v V) ∧ X.β = 1 / 2 := by
  let A := D.reblock (e - 1) (Nat.sub_le e 1)
  have hb := W.walkBlock_mul_le hblock
  have hs := hset.isWalkStep_reblock hL hn hb
  have hw : W.w ≤ e - 1 := hs.mw_le_mM
  let g := StepLocalisationGrid.ofDomainSeq A hn.le hw (p := e) (by omega)
  have hg : g = StepLocalisationGrid.ofDomainSeq D hn.le (hw.trans (Nat.sub_le e 1)) (by omega) :=
    StepLocalisationGrid.ofDomainSeq_reblock D hn.le _ (Nat.sub_le e 1) hw
  have hprod : 27 * L ^ e ≤ g.T.R * g.T.L ^ g.T.mM := by
    have h := StepLocalisationGrid.ofDomainSeq_separation D hn.le (hw.trans (Nat.sub_le e 1))
      (p := e) (by omega)
    rw [← hg] at h
    change _ ≤ g.T.R * S.L ^ W.w
    rw [h, ← hL]
    exact Nat.mul_le_mul_right _ hset.twentySeven_le_R
  have hRsf : W.P.size.R_sf ≤ g.T.R := hs.le_walkR hw (retained_base_cells hw)
  have hest := W.estimates (T := g.T) hL rfl hRsf hprod hκ hblock
  have hM : 12 ≤ g.T.L ^ g.T.mM := W.twelve_le_walkSeq hs hw
  have hR : 12 * g.T.L ≤ g.T.R := W.twelve_mul_le_walkSeq_R hs hw
  have hD : GridDirichlet g.T hM hR Set.univ := Or.inl rfl
  obtain ⟨hu, hadm⟩ := hset.walkConfig_admissible_stepBackground_reblock hL hn hLMc 𝔱 ha hb hc
    hγb hw hM hR hD
  have hreg := hset.regularField_stepBackground_reblock hLMc 𝔱 (Nat.sub_le e 1)
  have hJ := current_mem_lie hG (SequenceAverages.a0 g.T) hreg.1
  obtain ⟨X, hθ, hc₁₂, hC, hΦ, hexp, hΩD, hβ⟩ :=
    hf hs hw hest g.hmn (zero_le_one.trans hκ) hγ hγ₀ hγc hM hR hD _ _ hJ hu hadm
  refine ⟨hw.trans (Nat.sub_le e 1), { toStepLocalisationGrid := g, toParameterFieldData := X },
    hg, ?_, hβ⟩
  exact { rate := hθ, radius := hc₁₂, bound := hC, quad := hΦ, expands := hexp,
          two_le_mT := hs.two_le_mT, domain := hΩD }

end StepSetting

variable {C : CubeSystem} {K : MinimiserConstants G r L} {H : HistoryTests C G}
  {ℓ : Label C n} {hk : n < C.k} {σ : ℓ.StepChoice hk} {κ : ℝ}
  {S : H.BoundaryChangeStep K.eM₁ K.R₂ σ}

/-- The positive-order step of [WL] `sec:localisation-expansion` admits a chart at its
background with the supplied Hölder exponent `1 / 2` (Core `prop:parameter-field`). -/
theorem LocalisationWalkConstants.SuppliesHolder.exists_chart [ConnectedSpace G.carrier]
    {W : LocalisationWalkConstants L} (hf : W.SuppliesHolder hG) (ha : W.AdmitsBackground hG c)
    (hc : 0 < c) (hn : 1 ≤ n)
    (h : S.IsLocalisationSetting K hr hG eMc (W.data eMc) (W.threshold c K) κ ε₁) :
    ∃ D : StepLocalisationChart S hG κ, D.AtBackground W ∧ D.β = 1 / 2 := by
  have hL := h.minimiserSetting.L_eq
  have hblock : (W.data eMc).IsBlockSize κ (L ^ C.eM) := by
    rw [← congrArg (· ^ C.eM) hL]
    exact h.isBlockSize
  obtain ⟨hb, γ, hγ, hγ₀, hγc, hγb⟩ := W.regularity_le_and_exists_gamma hc h
  have hB : max K.B₃ 0 = K.B₃ := max_eq_left K.B₃_nonneg
  obtain ⟨hw, X, hg, hX, hβ⟩ :=
    hf.exists_localisationChart ha h.isStepSetting hL hk h.L_le_pow_eMc H.𝔱 h.one_le_κ₁
      hblock (by rwa [hB]) hγ hγ₀ hγc (by rwa [hB]) (C.stepBonds hk σ.region)
  have hg' : X.toStepLocalisationGrid = ℓ.localisationGrid σ S.hLR le_rfl hw :=
    hg.trans (StepLocalisationGrid.ofDomainSeq_reblock _ hk.le _ le_rfl hw).symm
  have hU : S.background.toConfig = (ℓ.step σ S.hLR).toDomainSeq.stepBackground H.cubeTest.hr
      H.cubeTest.hG H.𝔱 H.cubeTest.a₀v H.cubeTest.a₁v
      (Data.afterStep H.cubeTest.hr n hk S.V S.Vn) := by
    rw [h.background_eq hn]
    rfl
  rw [← hU] at hX
  let D : StepLocalisationChart S hG κ := {
    toLocalisationChart := X
    full := hg' ▸ h.noLargeFields.isFull_oldSeq σ S.hLR le_rfl
    config := congrArg Quad.U hX.quad }
  exact ⟨D, { hX with grid := ⟨hw, hg'⟩ }, hβ⟩

/-- Choose the constants of the analytic chart uniformly in the step, at every sufficiently
large walk exponent. The chart at the background has Hölder exponent `1 / 2` for the
block norms used in [WL] `eq:localised-h-bound` (Core `def:block-bounds`,
`prop:parameter-field`). -/
theorem exists_analyticLocalisationChart_holder [ConnectedSpace G.carrier] (hr : G.IsLogRadius r)
    (hG : G.LieInput) (R₀ : SeqDom) (hL : 28 ≤ R₀.L) :
    ∃ w₀ : ℕ, ∀ w, w₀ ≤ w →
    ∃ (W : LocalisationWalkConstants R₀.L) (c : ℝ), W.w = w ∧ 0 < c ∧
      ∀ (K : MinimiserConstants G r R₀.L) (eMc : ℕ) {C : CubeSystem} {H : HistoryTests C G}
        {n : ℕ} {ℓ : Label C n} {hk : n < C.k} {σ : ℓ.StepChoice hk}
        (S : H.BoundaryChangeStep K.eM₁ K.R₂ σ) {κ ε₁ : ℝ}, 1 ≤ n →
        S.IsLocalisationSetting K hr hG eMc (W.data eMc) (W.threshold c K) κ ε₁ →
          ∃ D : StepLocalisationChart S hG κ, D.AtBackground W ∧ D.β = 1 / 2 := by
  obtain ⟨w₁, ha⟩ := exists_admitsBackground hG R₀ hL
  obtain ⟨m, hm⟩ := exists_localisationWalkConstants_suppliesHolder hG R₀ hL
  refine ⟨max m w₁, fun w hw ↦ ?_⟩
  obtain ⟨W, rfl, hf⟩ := hm w ((le_max_left _ _).trans hw)
  obtain ⟨c, hc, hadm⟩ := ha W ((le_max_right _ _).trans hw)
  refine ⟨W, c, rfl, hc, ?_⟩
  intro K eMc C H n ℓ hk σ S κ ε₁ hn h
  exact hf.exists_chart hadm hc hn h

end CoreLean.WilsonLoop
