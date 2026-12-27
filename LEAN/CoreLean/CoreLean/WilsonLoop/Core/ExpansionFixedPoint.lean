module

public import CoreLean.WilsonLoop.Core.ExpansionFixedPointGrid
public import CoreLean.WilsonLoop.Core.ExpansionMoveSmall

/-!
# The expansion field is the function of a fixed point — `lem:critical-expansion`

`lem:critical-expansion` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) says that the field
of a critical configuration about a base `U₀` is `𝓗(𝔟)`, the function of `def:background-field` for
the pair `(U₀, J(U₀))`.  `HasCriticalExpansion` has it with `expansionFieldOn`, which is defined by
the equations of the field.  Here this function is formed as in the Core, from the linearising map
and the fixed point of the pair; `lem:cut-source` needs this form, since it changes the source `J`.

## Main definitions

* `HasExpansionFixedPoint`: the field of the lemma is `𝓗(𝔟_B; G̃J)` for a linearising map and a
  fixed point of the pair `(U₀, J(U₀))`.

## Main statements

* `exists_hasCriticalExpansion_hasExpansionFixedPoint`: there are numbers which depend on `L` and
  `G` only for which `lem:critical-expansion` holds with this property.

## Implementation notes

* **The numbers.**  They are those of `exists_hasCriticalExpansion_isMoveSmall` with a smaller `c₅`;
  the radius `a` of the fixed point is a number of its own.

## References

* Core, `lem:critical-expansion`, `eq:critical-expansion-smallness`, `def:background-field`,
  `def:operator-triple`, `prop:fixed-points`, `lem:cut-source`.
-/

@[expose] public section

open Set

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices RetainedVariational SequenceIndex PairConcrete RetainedGauge WalkLocal
  BlockFormDirichlet SFBounds SequenceOperators SeqDom

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The field of `lem:critical-expansion` is the function `𝓗(𝔟)`** of `def:background-field`
(Core): in the setting of the lemma (`HasCriticalExpansion`), with the base `U₀`, its averages `V₀`
and its current `J`, there are a linearising map `C` and a fixed point `F` of the pair `(U₀, J)` for
the ball of radius `a` (`IsFixedPointPair`), such that `‖G̃J‖_{∞,*} ≤ a / 4` and, for the rows `B`
of the polydisc, `‖H₀𝔟_B‖_{∞,*} ≤ a` and `expansionFieldOn` at `B` is `𝓗(𝔟_B; G̃J)`
(`retainedNestedDirichletSolution`).  By `IsFixedPointPair.solution_eq` this is then so for every
such `C`, `F`. -/
def HasExpansionFixedPoint {L : ℕ} (K : MinimiserConstants G r L) (hr : G.IsLogRadius r)
    (hG : G.LieInput) (P : PropagatorNumbers L K.R₂) (Kc : CriticalExpansionNumbers) (a : ℝ) :
    Prop :=
  HoldsOnSupportsAt L K.eM₁ K.R₂ fun {S} _ _ _ _ D W ↦
    ∀ (Mc : ℕ) (α₀ α₁ : ℝ), 0 < α₀ → 0 ≤ α₁ → Kc.IsSmall L Mc K.M₁ α₀ α₁ →
    ∀ (U₀ : GField G S.size) (𝒩 : Set (Site (SequenceAverages.N0 D.toSeqDom))),
      RetainedBaseNeighbourhood D.toSeqDom K.eM₁ P.R₁ (S.toTorus W) 𝒩 →
      RetainedBaseFieldBounds hG 𝒩 (U₀.toConfig.cast D.size_eq_N0) α₀ →
      ∃ C F, IsFixedPointPair (S := D.toSeqDom) hG (S.toTorus W) (U₀.toConfig.cast D.size_eq_N0)
          (current (aC D.toSeqDom) hG (U₀.toConfig.cast D.size_eq_N0)) a C F ∧
        landauFieldNorm (U₀.toConfig.cast D.size_eq_N0) (fun _ ↦ 1)
          (retainedSecondProjectedGreen (S := D.toSeqDom) hG (S.toTorus W)
            (U₀.toConfig.cast D.size_eq_N0)
            (current (aC D.toSeqDom) hG (U₀.toConfig.cast D.size_eq_N0))
            (current (aC D.toSeqDom) hG (U₀.toConfig.cast D.size_eq_N0))) ≤ a / 4 ∧
        ∀ B ∈ rowPolydiscC G (LBond D.toSeqDom) (2 * α₁),
          landauFieldNorm (U₀.toConfig.cast D.size_eq_N0) (fun _ ↦ 1)
            (dirichletH0 (S := D.toSeqDom) hG (S.toTorus W) (U₀.toConfig.cast D.size_eq_N0)
              (retainedBackgroundConstraint ((Data.averages hr U₀).toLayer D) B)) ≤ a ∧
          expansionFieldOn D.toSeqDom hG (S.toTorus W) ((Data.averages hr U₀).toLayer D)
              (U₀.toConfig.cast D.size_eq_N0) (2 * α₁) Kc.a₅ B =
            retainedNestedDirichletSolution (S := D.toSeqDom) hG (S.toTorus W)
              (U₀.toConfig.cast D.size_eq_N0)
              (current (aC D.toSeqDom) hG (U₀.toConfig.cast D.size_eq_N0)) C F
              (retainedBackgroundConstraint ((Data.averages hr U₀).toLayer D) B)
              (retainedSecondProjectedGreen (S := D.toSeqDom) hG (S.toTorus W)
                (U₀.toConfig.cast D.size_eq_N0)
                (current (aC D.toSeqDom) hG (U₀.toConfig.cast D.size_eq_N0))
                (current (aC D.toSeqDom) hG (U₀.toConfig.cast D.size_eq_N0)))

/-- **The fixed point of the expansion from upstream's theorems on one grid** `L^{m₁}`, `R₁` (Core,
`prop:fixed-points`): the radius `a` depends on the grid only, and for every radius `a₅` of the
expansion there is a positive bound of `c₅` below which the expansion of the lemma is formed from
the fixed point. -/
theorem exists_hasExpansionFixedPoint_of_grid (hr : G.IsLogRadius r) (hG : G.LieInput)
    (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set GLN)) {L : ℕ} (hL : 3 ≤ L) :
    ∃ m : ℕ, ∀ (m₁ R₁ : ℕ) (ϱF cBox BBox β : ℝ), m ≤ m₁ → 0 < cBox →
      RetainedPlaquetteFieldsTheorem hG L m₁ R₁ ϱF cBox BBox →
      RetainedSupportedCriticalBackgroundOnGrid hG L m₁ R₁ β →
    ∃ ϱ a : ℝ, 0 < a ∧ ∀ a₅ : ℝ, 0 < a₅ → ∃ c : ℝ, 0 < c ∧
      ∀ K : MinimiserConstants G r L, m₁ ≤ K.eM₁ → ϱ ≤ (K.R₂ : ℝ) →
      ∀ P : PropagatorNumbers L K.R₂, R₁ ≤ P.R₁ →
      ∀ Kc : CriticalExpansionNumbers, Kc.a₅ = a₅ → Kc.c₄' ≤ regAvgSmallConst G r L →
        1 ≤ Kc.Cpf → Kc.c₅ ≤ c → HasCriticalExpansion K hr hG P Kc →
          HasExpansionFixedPoint K hr hG P Kc a := by
  obtain ⟨m, hgrid⟩ := exists_hasFixedPointFamily_onGrid hG hGc hconn hL
  refine ⟨max 2 m, fun m₁ R₁ ϱF cBox BBox β hm₁ hcBox hF hB ↦ ?_⟩
  obtain ⟨ϱ, a, ha, hgrid⟩ := hgrid m₁ R₁ ϱF cBox BBox β ((le_max_right _ _).trans hm₁) hcBox hF hB
  refine ⟨ϱ, a, ha, fun a₅ ha₅ ↦ ?_⟩
  obtain ⟨c, hc, hgrid⟩ := hgrid a₅ ha₅
  refine ⟨c / 2, by positivity, ?_⟩
  rintro K hKm hKϱ P hP Kc rfl hKc₄ hCpf hKc₅ hK S e he R _ D hDK heM₁K WK Mc α₀ α₁ hα₀ hα₁ hs U₀ 𝒩
    h𝒩 hU₀
  obtain ⟨-, huniq, -⟩ := hK D hDK heM₁K WK Mc α₀ α₁ hα₀ hα₁ hs U₀ 𝒩 h𝒩 hU₀
  -- the sequence and the support for the block size `L^{m₁}` of the grid
  have hD := hDK.mono hKm le_rfl
  have heM₁ : m₁ ≤ S.mT + S.k := hKm.trans heM₁K
  let W : D.Support m₁ heM₁ K.R₂ := WK.mono hKm le_rfl
  have hWs : WK.sites = W.sites := rfl
  rw [hWs] at h𝒩 huniq ⊢
  replace h𝒩 := h𝒩.mono hKm hP
  have hSL : S.L = L := hD.L_eq
  have hα₀2 : α₀ ≤ regAvgSmallConst G r S.L :=
    hSL ▸ hs.α₀_le_regAvgSmallConst hr.pos (by omega) hKc₄
  obtain ⟨hα₀c, hα₁c⟩ : α₀ ≤ c ∧ 2 * α₁ ≤ c := by
    have hM₁ : (1 : ℝ) ≤ (K.M₁ : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) K.M₁]
    have hα₀3 : α₀ ≤ ((K.M₁ : ℝ) + 1) * Kc.Cpf * α₀ :=
      le_mul_of_one_le_left hα₀.le (one_le_mul_of_one_le_of_one_le hM₁ hCpf)
    constructor <;> linarith [hs.2.2.1]
  set T := (D.reblock m₁ hD.eM₁_le).toSeqDom with hTdef
  have hTRM : T.R * T.L ^ T.mM = R * S.L ^ e := DomainSeq.reblock_mul_pow S hD.eM₁_le R
  have hR₂ := K.twentyOne_mul_le_R₂
  have hpow : 1 ≤ L ^ m₁ := Nat.one_le_pow _ _ (by omega)
  have hRM2 : K.R₂ ≤ R * S.L ^ e := (Nat.le_mul_of_pos_right _ hpow).trans hD.R₂_mul_le
  have hRM : 2 * S.L ≤ R * S.L ^ e := by omega
  have hTR : 21 * T.L ≤ T.R := by
    have h : K.R₂ * L ^ m₁ ≤ T.R * L ^ m₁ := hD.R₂_mul_le.trans_eq (hSL ▸ hTRM.symm)
    exact (hSL ▸ hR₂ : 21 * S.L ≤ K.R₂).trans (Nat.le_of_mul_le_mul_right h hpow)
  obtain ⟨hΩ, hW, hcell⟩ := W.toSeqDom_reblock_conditions hD.eM₁_le (by omega)
  have hcar : LatticeKappa.IsGField G (U₀.toConfig.cast D.size_eq_N0) := fun μ x ↦ by
    rw [← GField.toConfig_cast]
    exact (U₀.cast D.size_eq_N0 μ x).2
  -- the family at the extension of the base, and then at the base
  have hTRM' : 2 * T.L ≤ T.R * T.L ^ T.mM := by rw [hTRM]; exact hRM
  have hm₂ : 2 ≤ m₁ := (le_max_left _ _).trans hm₁
  have hfam := (hgrid T hSL rfl hTR (hKϱ.trans (by rw [hTRM]; exact_mod_cast hRM2))
    hD.ten_mul_lt_toSeqDom_reblock (S.toTorus W.sites) hΩ hW hcell 𝒩 h𝒩
    (U₀.toConfig.cast D.size_eq_N0) α₀ hα₀ hα₀c hcar hU₀ (2 * α₁) (by positivity)
    hα₁c _ rfl).congr_base (U' := U₀.toConfig.cast D.size_eq_N0)
      (V' := layerData T (U₀.toConfig.cast D.size_eq_N0)) hΩ hm₂ hTRM'
      (fun i x hx ↦ retainedBaseGaugeExtension_eq_of_mem_nearD h𝒩 _ i hx)
      (fun i x hx ↦ current_retainedBaseGaugeExtension h𝒩 _ i hx)
      fun c hc ↦ layerData_retainedBaseGaugeExtension (S := T) h𝒩 hW hTRM' _ hc
  have hfam' : HasFixedPointFamily D.toSeqDom hG (S.toTorus W.sites)
      (layerData D.toSeqDom (U₀.toConfig.cast D.size_eq_N0)) (U₀.toConfig.cast D.size_eq_N0)
      (2 * α₁) Kc.a₅ a :=
    HasFixedPointFamily.of_retainedBaseReblock (S := D.toSeqDom) (hm := hD.eM₁_le)
      (hC := retained_base_cells hD.eM₁_le) hfam
  rw [DomainSeq.layerData_eq_toLayer_averages_of_baseFieldBounds hr hG (D := D) hΩ hRM hW h𝒩
    hα₀.le hα₀2 hU₀] at hfam'
  obtain ⟨C, F, φ, hF, hJ, hφ, hsol⟩ := hfam'
  exact ⟨C, F, hF, hJ, fun B hB ↦ ⟨(hsol B hB).1,
    (hφ.holoFamily_eqOn hG huniq hB).trans (hsol B hB).2⟩⟩

/-- A smaller `c₅` keeps the property `IsMoveSmall` of the numbers. -/
theorem CriticalExpansionNumbers.IsMoveSmall.of_le {K : CriticalExpansionNumbers} {L : ℕ}
    (h : K.IsMoveSmall G L) (hB₂ : 0 ≤ K.B₂) {c₅ : ℝ} (h₅ : c₅ ≤ K.c₅) :
    { K with c₅ := c₅ }.IsMoveSmall G L where
  c₄'_le := h.c₄'_le
  B₂_mul_c₅_le := (mul_le_mul_of_nonneg_left h₅ hB₂).trans h.B₂_mul_c₅_le
  c₅_le_logRadius := h₅.trans h.c₅_le_logRadius
  c₅_le_half := h₅.trans h.c₅_le_half

/-- **The field of `lem:critical-expansion` is the function of a fixed point** (Core,
`lem:critical-expansion`, `prop:fixed-points`, `def:background-field`), for `L ≥ 3`:
`exists_hasCriticalExpansion_isMoveSmall` with a smaller `c₅` and a radius `a > 0`, which depend on
`L` and `G` only, for which the field is formed from the linearising map and the fixed point of the
base. -/
theorem exists_hasCriticalExpansion_hasExpansionFixedPoint [ConnectedSpace G.carrier]
    (hr : G.IsLogRadius r) (hG : G.LieInput) {L : ℕ} (hL : 3 ≤ L) :
    ∃ (T : MinimiserThresholds) (R₁ : ℕ) (Kc : CriticalExpansionNumbers) (a : ℝ),
      0 < a ∧ Kc.IsPos ∧ Kc.c₄' ≤ regAvgSmallConst G r L ∧ Kc.IsMoveSmall G L ∧
        ∀ K : MinimiserConstants G r L, T.Holds K →
          (∃ P : PropagatorNumbers L K.R₂, R₁ ≤ P.R₁) ∧
            ∀ P : PropagatorNumbers L K.R₂, R₁ ≤ P.R₁ →
              HasCriticalExpansion K hr hG P Kc ∧ HasExpansionFixedPoint K hr hG P Kc a := by
  obtain ⟨T, R₁, Kc, hpos, hc₄', hmove, h⟩ :=
    exists_hasCriticalExpansion_isMoveSmall hr hG hL
  by_cases hodd : Odd L
  swap
  · exact ⟨T, R₁, Kc, 1, one_pos, hpos, hc₄', hmove, fun K hK ↦
      ⟨(h K hK).1, fun P hP ↦ ⟨(h K hK).2 P hP,
        fun S e he R _ D hD ↦ absurd (hD.L_eq ▸ S.odd_L) hodd⟩⟩⟩
  obtain ⟨m, hgrid⟩ := exists_hasExpansionFixedPoint_of_grid hr hG G.isClosed_mats
    G.isConnected_carrier hL
  obtain ⟨m₁, R₁', -, _, cBox, BBox, -, -, -, hm₁, -, hR₁', -, -, -, -, -, -, hcBox, hF, hB, -⟩ :=
    exists_retainedVariationalProblemOnSupportAt_with_grid (SeqDom.torus L hodd hL) hG
      G.isClosed_mats G.isConnected_carrier (βb := 3 / 4) (by norm_num) (by norm_num) m
  obtain ⟨ϱ, a, ha, hgrid⟩ := hgrid m₁ R₁' _ cBox BBox _ hm₁ hcBox hF hB
  obtain ⟨c, hc, hgrid⟩ := hgrid Kc.a₅ hpos.a₅_pos
  have hle : min Kc.c₅ c ≤ Kc.c₅ := min_le_left _ _
  refine ⟨T ⊔ ⟨m₁, max ⌈ϱ⌉₊ (L * (20 + 5 * max R₁ R₁') + 6), 1, fun _ _ ↦ one_pos⟩, max R₁ R₁',
    { Kc with c₅ := min Kc.c₅ c }, a, ha, {
      a₅_pos := hpos.a₅_pos
      c₄'_pos := hpos.c₄'_pos
      c₅_pos := lt_min hpos.c₅_pos hc
      one_le_Cpf := hpos.one_le_Cpf
      B₂_nonneg := hpos.B₂_nonneg }, hc₄', hmove.of_le hpos.B₂_nonneg hle, fun K hK ↦ ?_⟩
  obtain ⟨hK, hK'⟩ := MinimiserThresholds.holds_sup.1 hK
  refine ⟨⟨⟨max R₁ R₁', hR₁'.trans (le_max_right _ _), (le_max_right _ _).trans hK'.R₀_le⟩,
    le_rfl⟩, fun P hP ↦ ?_⟩
  have hexp : HasCriticalExpansion K hr hG P { Kc with c₅ := min Kc.c₅ c } :=
    ((h K hK).2 P ((le_max_left _ _).trans hP)).mono le_rfl hle
  have hϱ : ϱ ≤ (K.R₂ : ℝ) :=
    (Nat.le_ceil ϱ).trans (by exact_mod_cast (le_max_left _ _).trans hK'.R₀_le)
  exact ⟨hexp, hgrid K hK'.e₀_le hϱ P ((le_max_right _ _).trans hP) _ rfl hc₄' hpos.one_le_Cpf
    (min_le_right _ _) hexp⟩

end CoreLean.WilsonLoop
