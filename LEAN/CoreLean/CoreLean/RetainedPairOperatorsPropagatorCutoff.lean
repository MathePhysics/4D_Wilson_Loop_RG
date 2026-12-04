import CoreLean.RetainedPropagatorCorollary

/-! Preserve the propagator witnesses while reducing the common cutoff. -/
namespace CoreLean.WalkLocal

open Lattices SeqDom WalkBridge SequenceAverages SequenceOperators SmallFieldBlocks SFBounds
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {L : ℕ} {G : GaugeGroup N}
local notation "Fine[" S "]" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms[" S "]" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)

/-- The conclusions of the propagator corollary at the specified common
parameter witness. -/
def RetainedPropagatorCorollaryAt (hG : G.LieInput) (c₄ : ℝ)
    (P : RetainedPropagatorCorollaryParameters L) : Prop :=
  10 ≤ L ^ P.size.m₁ ∧ P.size.m_sf ≤ P.size.m₁ ∧
  0 < P.cutoff N c₄ ∧ P.cutoff N c₄ ≤ min (1 / (32 * (L : ℝ))) (c₄ / (30 * √N * (L : ℝ)^5)) ∧
  0 < P.rate ∧ P.rate ≤ P.δ_sf ∧
  ∀ β ε : ℝ, 0 ≤ β → β < 1 → 0 < ε → ε ≤ 1 →
    0 ≤ P.B_sf_holder β ∧ 0 ≤ P.B_sf_mixed ε 0 ∧ 0 ≤ P.B_sf_mixed ε β ∧
    (∀ S : SeqDom, S.L = L → P.size.R_sf ≤ S.R → P.size.m_sf ≤ S.mM →
      ∀ (ΩD : Set (Tor (ellT S.L S.mT))), WideDom S (S.ef ⁻¹' ΩD) →
      ∀ u : Fine[S] → Matˣ, (∀ x, u x ∈ G.carrier) →
      ∀ (A : Forms[S]) (α : ℝ), 0 ≤ α → α ≤ P.a_sf →
        (∀ μ x, x ∈ nearD S (S.ef ⁻¹' ΩD) → A μ x ∈ G.lieC) →
        let U : Cfg[S] := (RelativeAverage.oneC (N := N)).gauge u
        RegCovFieldOn S (nearD S (S.ef ⁻¹' ΩD)) U A α →
        RetainedPropagatorConclusion hG ΩD U A P.δ_sf β ε
          P.B_sf (P.B_sf_holder β) (P.B_sf_mixed ε 0) (P.B_sf_mixed ε β)) ∧
    ∀ S : SeqDom, S.L = L → P.size.R_sf ≤ S.R →
    ∀ (ΩD : Set (Tor (ellT S.L S.mT))), WideDom S (S.ef ⁻¹' ΩD) →
    ∀ (U : Cfg[S]) (α₀ : ℝ), 0 ≤ α₀ → LatticeKappa.IsGField G U →
      S.toDomSeq.RegWide G S.mM U α₀ (dirichletRegularSites S ΩD) →
    ∀ (A : Forms[S]),
      (∀ μ x, x ∈ nearD S (S.ef ⁻¹' ΩD) → A μ x ∈ G.lieC) →
    ∀ α₁ : ℝ, 0 ≤ α₁ → RegCovFieldOn S (nearD S (S.ef ⁻¹' ΩD)) U A α₁ →
      (S.L : ℝ) ^ S.mM * α₀ + α₁ ≤ P.cutoff N c₄ →
      ((P.size.m₁ ≤ S.mM ∧ 10 * S.L ^ S.mM < S.L ^ S.mT ∧
        ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R), GridDirichlet S hM hR ΩD) ∨
        (P.size.m_sf ≤ S.mM ∧ ∃ u : Fine[S] → Matˣ,
          (∀ x, u x ∈ G.carrier) ∧ U = (RelativeAverage.oneC (N := N)).gauge u)) →
      RetainedPropagatorConclusion hG ΩD U A P.rate β ε (P.coefficient N)
        (P.B_G_holder β) (P.B_G_mixed ε 0) (P.B_G_mixed ε β) ∧
      (∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R),
        ∀ hD : GridDirichlet S hM hR ΩD,
        10 * S.L ^ S.mM < S.L ^ S.mT → P.size.m₁ ≤ S.mM →
        ∃ (hme : P.size.m₀ + 1 ≤ P.size.r₀ + P.size.m₀)
          (heM : P.size.r₀ + P.size.m₀ + 1 ≤ S.mM),
          RetainedWalkSeriesClaims L S hG hM hR hme heM hD
            (AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) A)) P.δ_sf P.B_sf P.C_w)

/-- The corollary is the existence of an admissible parameter witness. -/
theorem retained_propagator_corollary_iff_at (hG : G.LieInput) (c₄ : ℝ) :
    RetainedPropagatorCorollary hG L c₄ ↔
      ∃ P : RetainedPropagatorCorollaryParameters L, RetainedPropagatorCorollaryAt hG c₄ P := Iff.rfl

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2400000 in
/-- Reducing only `a_sf` preserves all conclusions at a specified
propagator witness and puts its common cutoff below the given cap. -/
theorem retained_propagator_corollary_at_with_cutoff (hG : G.LieInput) (hL : 1 ≤ L)
    {c₄ a : ℝ} (hc₄ : 0 < c₄) (ha : 0 < a) (P : RetainedPropagatorCorollaryParameters L)
    (hP : RetainedPropagatorCorollaryAt hG c₄ P) :
    let Q : RetainedPropagatorCorollaryParameters L :=
      { P with a_sf := min P.a_sf a, a_sf_pos := lt_min P.a_sf_pos ha }
    Q.cutoff N c₄ ≤ a ∧ RetainedPropagatorCorollaryAt hG c₄ Q := by
  intro Q
  obtain ⟨hm, hm', _, _, hr, hr', hP⟩ := hP
  obtain ⟨hPos, hUpper, hCap⟩ := retained_propagator_corollary_cutoff_bounds (N := N) hL Q hc₄
  have haQ : Q.a_sf ≤ P.a_sf := min_le_left _ _
  have hL₀ : (0 : ℝ) < L := by exact_mod_cast (zero_lt_one.trans_le hL)
  have hCut : Q.cutoff N c₄ ≤ P.cutoff N c₄ := by
    unfold RetainedPropagatorCorollaryParameters.cutoff retainedWalkThreshold
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply min_le_min _ le_rfl
    apply min_le_min le_rfl
    exact div_le_div_of_nonneg_right haQ (by positivity)
  refine ⟨hCap.trans (min_le_right _ _), hm, hm', hPos, hUpper, hr, hr', ?_⟩
  intro β ε hβ hβ₁ hε hε₁
  obtain ⟨hBβ, hB'₀, hB'β, hTriv, hWide⟩ := hP β ε hβ hβ₁ hε hε₁
  refine ⟨hBβ, hB'₀, hB'β, ?_, ?_⟩
  · intro S hSL hR hM ΩD hD u hu A α hα hαQ hAc U hReg
    exact hTriv S hSL hR hM ΩD hD u hu A α hα (hαQ.trans haQ) hAc hReg
  · intro S hSL hR ΩD hD U α₀ hα₀ hU hReg A hAc α₁ hα₁ hA hSmall hBranch
    exact hWide S hSL hR ΩD hD U α₀ hα₀ hU hReg A hAc α₁ hα₁ hA (hSmall.trans hCut) hBranch

/-- Obtain the common propagator witness below any positive external
cutoff without changing the averaging threshold in its statement. -/
theorem retained_propagator_corollary_with_cutoff (hG : G.LieInput) (hL : 1 ≤ L)
    {c₄ a : ℝ} (hc₄ : 0 < c₄) (ha : 0 < a) (hCor : RetainedPropagatorCorollary hG L c₄) :
    ∃ P : RetainedPropagatorCorollaryParameters L,
      P.cutoff N c₄ ≤ a ∧ RetainedPropagatorCorollaryAt hG c₄ P := by
  obtain ⟨P, hP⟩ := (retained_propagator_corollary_iff_at hG c₄).1 hCor
  exact ⟨_, retained_propagator_corollary_at_with_cutoff hG hL hc₄ ha P hP⟩

end

end CoreLean.WalkLocal
