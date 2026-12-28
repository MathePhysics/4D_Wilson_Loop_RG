module

public import CoreLean.RetainedUnitFormTrivialReblock
public import CoreLean.RetainedFluctuationPropagatorChartData
public import CoreLean.RetainedFluctuationPropagatorRealCurrent
public import CoreLean.RetainedUnitCt2Lie
public import CoreLean.RetainedPlaqAverageStep
public import CoreLean.RetainedUnitLinearisingStep

@[expose] public section

/-! # `thm:unit-lattice`(i), Stage C: the background inputs at the reblock

The reality of the operators at the background (`reality_chain`) needs the reality of the averages, of the remainder
maps and of the transports; the Landau theorem does not give them, and they come from the chart data of the
fluctuation propagator (`retainedFluctuation_chart_data_of_wide_regular`) at `X = 0`. Both are applied at the reblock
`retainedBaseReblock (oldSeq S n) m` and transferred to the old sequence. -/

open scoped Matrix.Norms.L2Operator Matrix


namespace CoreLean
namespace RetainedUnit

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)

open Lattices SequenceAverages SequenceIndex SequenceOperators ConcretePairing PairConcrete WalkLocal CompressedInverse
  MultiscaleAverages

local notation "logM" => fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ => LogM (W : Matrix (Fin N) (Fin N) ℂ)

/-- **The units of the `π` operators** at `X = 0`, from the Landau package. -/
lemma landau_pi_units (S : SeqDom) (ΩD : Set (Tor (ellT S.L S.mT))) (U : Config N (SequenceAverages.N0 S))
    (J : Form1 N (SequenceAverages.N0 S)) {γ δ B : ℝ} {Bβ : ℝ → ℝ} {Bmix : ℝ → ℝ → ℝ}
    (h : RetainedLandauOperatorsAt hG ΩD U 0 J γ δ B Bβ Bmix) :
    IsUnit (ckern (piF1 hG (S.ef ⁻¹' ΩD))
      (SFBounds.DeltaAD S hG (fun _ => True) logM U 1 (S.ef ⁻¹' ΩD) (aC_ne S) -
        dirichletDeltaPi S hG ⟨fun _ => True, logM, U, J, 1, S.ef ⁻¹' ΩD⟩)) ∧
    IsUnit (kerLin (ι := BlockFormDirichlet.retainedLayerBonds S ΩD) (V := lieCE hG)
      (retainedLayerGreenKernel hG U (dirichletGpi S hG ⟨fun _ => True, logM, U, J, 1, S.ef ⁻¹' ΩD⟩)
        (ΩD := ΩD))) := by
  have hV := moveC_truncD_zero S ΩD U
  simp only [RetainedLandauOperatorsAt, hV] at h
  obtain ⟨⟨-, hKπ, -, hLπ, -⟩, -⟩ := h
  exact ⟨hKπ, hLπ⟩

/-- **The reality of `G₁` and `H₁` at the background `(U, J(U))`**, at a sequence satisfying the hypotheses of the
Landau theorem and of the chart data (`m_ch ≤ m_M`, `21L ≤ R`): the operators preserve the real supported forms. The
numbers `a₃`, `m_ch` depend on `L` and `G` only. -/
theorem reality_side (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ))
    {L M₁ R₁ : ℕ} {ϱb ā₀ cPair c₄ cRS cDiv : ℝ} (hL3 : 3 ≤ L)
    (hT : RetainedLandauOperatorsLargeTorusTheorem hG L M₁ R₁ ϱb ā₀ cPair c₄ cRS cDiv) :
    ∃ a₃ : ℝ, ∃ m_ch : ℕ, 0 < a₃ ∧
    ∀ S : SeqDom, S.L = L → M₁ ≤ S.L ^ S.mM → R₁ ≤ S.R → ϱb ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
      10 * S.L ^ S.mM < S.L ^ S.mT → m_ch ≤ S.mM → 21 * S.L ≤ S.R →
      (∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) →
    ∀ ΩD : Set (Tor (ellT S.L S.mT)), S.IsWide ΩD →
      (∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R), WalkBridge.GridDirichlet S hM hR ΩD) →
    ∀ (U : Config N (SequenceAverages.N0 S)) (α₀ γ : ℝ), 0 ≤ α₀ → 0 ≤ γ →
      LatticeKappa.IsGField G U → S.toDomSeq.RegWide G S.mM U α₀ Set.univ →
      (∀ i x, current (aC S) hG U i x ∈ G.lieC) →
      (∀ i x, vectorBlockSpacing S x ^ 3 * ‖current (aC S) hG U i x‖ ≤ γ) →
      (S.L : ℝ) ^ S.mM * α₀ + γ ≤ a₃ →
      (∀ A ∈ retainedRealForms hG ΩD,
        piF1 hG (S.ef ⁻¹' ΩD) (dirichletG1Operator hG ΩD U (current (aC S) hG U) A) ∈ retainedRealForms hG ΩD) ∧
      (∀ ν : LBond S → Matrix (Fin N) (Fin N) ℂ, (∀ c, ν c ∈ G.lie) →
        dirichletH1 hG ΩD U (current (aC S) hG U) ν ∈ retainedRealForms hG ΩD) := by
  obtain ⟨a₂, δ, B, ha₂, hδ, hB, -, -, -, -, -, -, Bβ, Bmix, hBpos, hall⟩ := hT
  obtain ⟨m_ch, a_ch, ha_ch, hCh⟩ :=
    retainedFluctuation_chart_data_of_wide_regular G hGc hG hconn L hL3 (a_sf := 1) one_pos
  refine ⟨min a₂ a_ch, m_ch, lt_min ha₂ ha_ch, ?_⟩
  intro S hL hM hR hϱ h10 hmch h21 hn ΩD hW hD U α₀ γ hα₀ hγ hUG hReg hJ hJγ hsmall
  have hcov : RegCovFieldOn S Set.univ U 0 0 :=
    ⟨fun _ _ _ _ _ _ => by simp, fun _ _ _ _ _ _ _ _ _ _ => by simp [Ad]⟩
  have hcov' : RegCovFieldOn S (SFBounds.nearD S (S.ef ⁻¹' ΩD)) U 0 0 :=
    ⟨fun _ _ _ _ _ _ => by simp, fun _ _ _ _ _ _ _ _ _ _ => by simp [Ad]⟩
  have hs₂ : (S.L : ℝ) ^ S.mM * α₀ + 0 + γ ≤ a₂ := by
    have := min_le_left a₂ a_ch; linarith
  have hsc : (S.L : ℝ) ^ S.mM * α₀ + 0 ≤ a_ch := by
    have := min_le_right a₂ a_ch; linarith
  have h := hall S hL hM hR hϱ h10 ΩD hW hD U α₀ hα₀ hUG hReg 0 (current (aC S) hG U) 0 γ le_rfl hγ hcov
    (fun _ _ => GaugeGroup.lie_subset_lieC G.zero_mem_lie) hJ hJγ hs₂
  obtain ⟨hInv, hK, hL', -, -, -, -, -⟩ := landau_at_zero hG S ΩD U _ h
  obtain ⟨hKπ, hLπ⟩ := landau_pi_units hG S ΩD U _ h
  have hch := hCh S hL hmch h21 h10 hn ΩD hD hW U α₀ hα₀ hUG hReg 0 0 le_rfl
    (fun _ _ _ => GaugeGroup.lie_subset_lieC G.zero_mem_lie) hcov' hsc
  simp only [moveC_truncD_zero] at hch
  obtain ⟨-, -, hVc, -, -, hreal⟩ := hch
  obtain ⟨hWu, hQ, h2, hC2⟩ := hreal hUG
  exact reality_chain hG S ΩD U (current (aC S) hG U) hUG hVc hWu hInv hKπ hK hLπ hL' hQ
    (retainedFluctuation_current_hermitian hG U hUG.gauge) h2 hC2

/-- **The reality of `G₁` and `H₁` through the reblock**: `reality_side` at `retainedBaseReblock S m`, transferred to
`S`. In place of `R₁ ≤ R`: `R₁L^m ≤ RL^{m_M}` and `21L ≤ RL^{m_M − m}`; `U` is regular at the block size `L^m`. -/
theorem reality_side_reblock (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ))
    {L M₁ R₁ : ℕ} {ϱb ā₀ cPair c₄ cRS cDiv : ℝ} (hL3 : 3 ≤ L)
    (hT : RetainedLandauOperatorsLargeTorusTheorem hG L M₁ R₁ ϱb ā₀ cPair c₄ cRS cDiv) :
    ∃ a₃ : ℝ, ∃ m_ch : ℕ, 0 < a₃ ∧
    ∀ (S : SeqDom) (m : ℕ) (hm : m ≤ S.mM), S.L = L → M₁ ≤ S.L ^ m → R₁ * S.L ^ m ≤ S.R * S.L ^ S.mM →
      ϱb ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) → 10 * S.L ^ m < S.L ^ S.mT → m_ch ≤ m →
      21 * S.L ≤ (retainedBaseReblock S m hm (retained_base_cells hm)).R →
      (∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) →
    ∀ ΩD : Set (Tor (ellT S.L S.mT)),
      (retainedBaseReblock S m hm (retained_base_cells hm)).IsWide ΩD →
      (∀ (hM : 12 ≤ S.L ^ m) (hR : 12 * S.L ≤ (retainedBaseReblock S m hm (retained_base_cells hm)).R),
        WalkBridge.GridDirichlet (retainedBaseReblock S m hm (retained_base_cells hm)) hM hR ΩD) →
    ∀ (U : Config N (SequenceAverages.N0 S)) (α₀ γ : ℝ), 0 ≤ α₀ → 0 ≤ γ →
      LatticeKappa.IsGField G U →
      (retainedBaseReblock S m hm (retained_base_cells hm)).toDomSeq.RegWide G m U α₀ Set.univ →
      (∀ i x, current (aC S) hG U i x ∈ G.lieC) →
      (∀ i x, vectorBlockSpacing S x ^ 3 * ‖current (aC S) hG U i x‖ ≤ γ) →
      (S.L : ℝ) ^ m * α₀ + γ ≤ a₃ →
      (∀ A ∈ retainedRealForms hG ΩD,
        piF1 hG (S.ef ⁻¹' ΩD) (dirichletG1Operator hG ΩD U (current (aC S) hG U) A) ∈ retainedRealForms hG ΩD) ∧
      (∀ ν : LBond S → Matrix (Fin N) (Fin N) ℂ, (∀ c, ν c ∈ G.lie) →
        dirichletH1 hG ΩD U (current (aC S) hG U) ν ∈ retainedRealForms hG ΩD) := by
  obtain ⟨a₃, m_ch, ha₃, hside⟩ := reality_side hG hGc hconn hL3 hT
  refine ⟨a₃, m_ch, ha₃, ?_⟩
  intro S m hm hL hM hRm hϱ h10 hmch h21 hn ΩD hW hD U α₀ γ hα₀ hγ hUG hReg hJ hJγ hsmall
  have hprod := RetainedVariational.retained_plaquette_reblock_product S hm (retained_base_cells hm)
  have hR : R₁ ≤ (retainedBaseReblock S m hm (retained_base_cells hm)).R := by
    show R₁ ≤ S.R * S.L ^ (S.mM - m)
    have e : S.R * S.L ^ S.mM = S.R * S.L ^ (S.mM - m) * S.L ^ m := by
      rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hm]
    rw [e] at hRm
    exact le_of_mul_le_mul_right hRm (pow_pos S.Lpos _)
  have hϱ' : ϱb ≤ (((retainedBaseReblock S m hm (retained_base_cells hm)).R *
      (retainedBaseReblock S m hm (retained_base_cells hm)).L ^
        (retainedBaseReblock S m hm (retained_base_cells hm)).mM : ℕ) : ℝ) := by
    rw [hprod]; exact hϱ
  obtain ⟨hTop, hreal⟩ := hside (retainedBaseReblock S m hm (retained_base_cells hm)) hL hM hR hϱ' h10 hmch h21
    hn ΩD hW hD U α₀ γ hα₀ hγ hUG hReg hJ hJγ hsmall
  have eOp := reblock_dirichletG1Operator hG S m hm (retained_base_cells hm) ΩD U (current (aC S) hG U)
  have eH1 := reblock_dirichletH1 hG S m hm (retained_base_cells hm) ΩD U (current (aC S) hG U)
  refine ⟨?_, ?_⟩
  · rw [← eOp]; exact hTop
  · rw [← eH1]; exact hreal

/-- **`Δ^{(2)}` is symmetric** for the pairing of forms, when the remainder maps are `C²` (`C2` is symmetric). -/
lemma dirichletDelta2_symm (S : SeqDom) (ΩD : Set (Tor (ellT S.L S.mT))) (U : Config N (SequenceAverages.N0 S))
    (J : Form1 N (SequenceAverages.N0 S))
    (h2 : ∀ c, ContDiffAt ℂ 2 (PairConcrete.remMap S (fun _ => True) logM U c) 0) (A C : Form1 N (SequenceAverages.N0 S)) :
    pairForm1 (aC S) (dirichletDelta2 hG ΩD U J A) C = pairForm1 (aC S) A (dirichletDelta2 hG ΩD U J C) := by
  rw [pairForm1_symm, dirichletDelta2_pair hG ΩD U J h2, dirichletDelta2_pair hG ΩD U J h2]
  have hSwap : C2 S (fun _ => True) logM U C A = C2 S (fun _ => True) logM U A C :=
    funext fun c => RemainderLink.C2_symm S _ _ U c (h2 c) C A
  rw [hSwap]

/-- **The symmetry of `Δ^{(2)}` at the background**: the chart data (`m_ch ≤ m_M`, `21L ≤ R`) give the `C²` remainder
maps at `U`. -/
theorem delta2_symm_side (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL3 : 3 ≤ L) :
    ∃ a₃ : ℝ, ∃ m_ch : ℕ, 0 < a₃ ∧
    ∀ S : SeqDom, S.L = L → 10 * S.L ^ S.mM < S.L ^ S.mT → m_ch ≤ S.mM → 21 * S.L ≤ S.R →
      (∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) →
    ∀ ΩD : Set (Tor (ellT S.L S.mT)), S.IsWide ΩD →
      (∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R), WalkBridge.GridDirichlet S hM hR ΩD) →
    ∀ (U : Config N (SequenceAverages.N0 S)) (α₀ : ℝ), 0 ≤ α₀ →
      LatticeKappa.IsGField G U → S.toDomSeq.RegWide G S.mM U α₀ Set.univ →
      (S.L : ℝ) ^ S.mM * α₀ ≤ a₃ →
      ∀ A C : Form1 N (SequenceAverages.N0 S),
        pairForm1 (aC S) (dirichletDelta2 hG ΩD U (current (aC S) hG U) A) C =
          pairForm1 (aC S) A (dirichletDelta2 hG ΩD U (current (aC S) hG U) C) := by
  obtain ⟨m_ch, a_ch, ha_ch, hCh⟩ :=
    retainedFluctuation_chart_data_of_wide_regular G hGc hG hconn L hL3 (a_sf := 1) one_pos
  refine ⟨a_ch, m_ch, ha_ch, ?_⟩
  intro S hL h10 hmch h21 hn ΩD hW hD U α₀ hα₀ hUG hReg hsmall A C
  have hcov' : RegCovFieldOn S (SFBounds.nearD S (S.ef ⁻¹' ΩD)) U 0 0 :=
    ⟨fun _ _ _ _ _ _ => by simp, fun _ _ _ _ _ _ _ _ _ _ => by simp [Ad]⟩
  have hch := hCh S hL hmch h21 h10 hn ΩD hD hW U α₀ hα₀ hUG hReg 0 0 le_rfl
    (fun _ _ _ => GaugeGroup.lie_subset_lieC G.zero_mem_lie) hcov' (by simpa using hsmall)
  simp only [moveC_truncD_zero] at hch
  obtain ⟨-, -, -, -, -, hreal⟩ := hch
  obtain ⟨-, -, h2, -⟩ := hreal hUG
  exact dirichletDelta2_symm hG S ΩD U (current (aC S) hG U) h2 A C

/-- **The symmetry of `Δ^{(2)}` through the reblock**: the chart data at `retainedBaseReblock S m` give the `C²`
remainder maps there, and `Δ^{(2)}` is transferred. -/
theorem delta2_symm_reblock (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL3 : 3 ≤ L) :
    ∃ a₃ : ℝ, ∃ m_ch : ℕ, 0 < a₃ ∧
    ∀ (S : SeqDom) (m : ℕ) (hm : m ≤ S.mM), S.L = L → 10 * S.L ^ m < S.L ^ S.mT → m_ch ≤ m →
      21 * S.L ≤ (retainedBaseReblock S m hm (retained_base_cells hm)).R →
      (∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) →
    ∀ ΩD : Set (Tor (ellT S.L S.mT)),
      (retainedBaseReblock S m hm (retained_base_cells hm)).IsWide ΩD →
      (∀ (hM : 12 ≤ S.L ^ m) (hR : 12 * S.L ≤ (retainedBaseReblock S m hm (retained_base_cells hm)).R),
        WalkBridge.GridDirichlet (retainedBaseReblock S m hm (retained_base_cells hm)) hM hR ΩD) →
    ∀ (U : Config N (SequenceAverages.N0 S)) (α₀ : ℝ), 0 ≤ α₀ →
      LatticeKappa.IsGField G U →
      (retainedBaseReblock S m hm (retained_base_cells hm)).toDomSeq.RegWide G m U α₀ Set.univ →
      (S.L : ℝ) ^ m * α₀ ≤ a₃ →
      ∀ A C : Form1 N (SequenceAverages.N0 S),
        pairForm1 (aC S) (dirichletDelta2 hG ΩD U (current (aC S) hG U) A) C =
          pairForm1 (aC S) A (dirichletDelta2 hG ΩD U (current (aC S) hG U) C) := by
  obtain ⟨a₃, m_ch, ha₃, hside⟩ := delta2_symm_side hG hGc hconn L hL3
  refine ⟨a₃, m_ch, ha₃, ?_⟩
  intro S m hm hL h10 hmch h21 hn ΩD hW hD U α₀ hα₀ hUG hReg hsmall A C
  have eD2 := reblock_dirichletDelta2 hG S m hm (retained_base_cells hm) ΩD U (current (aC S) hG U)
  rw [← eD2]
  exact hside (retainedBaseReblock S m hm (retained_base_cells hm)) hL h10 hmch h21 hn ΩD hW hD U α₀ hα₀ hUG
    hReg hsmall A C

omit [NeZero N] in
lemma plaqIn_swap {n : ℕ} {R : Set (Site n)} {a b : Fin 4} {y : Site n} (h : LatticePaths.PlaqIn R a b y) :
    LatticePaths.PlaqIn R b a y :=
  ⟨h.1, h.2.2.1, h.2.1, by have := h.2.2.2; rwa [add_right_comm] at this⟩

/-- **A background which is regular near `Ω_{n+1}`**: its values lie in `G`, the bounds `eq:base-field-bounds` hold on a set
`W`, and `W` contains the sites at distance less than `5a_{n+1}` from `Ω_{n+1}`. -/
structure RegularNear (S : SeqDom) (n : ℕ) (W : Set (Site (SequenceAverages.N0 S)))
    (U : Config N (SequenceAverages.N0 S)) (α : ℝ) : Prop where
  gauge : LatticeKappa.IsGField G U
  bounds : RetainedBaseFieldBounds (S := S) hG W U α
  near : ∀ z, ∀ Y ∈ S.Ω (n + 1), dist (S.ef z) Y < 5 * sp S.L S.k (n + 1) → z ∈ W

omit [NeZero N] in
/-- A field which is regular on the torus is regular near every layer. -/
theorem regularNear_of_regularField {S : SeqDom} (n : ℕ) {U : Config N (SequenceAverages.N0 S)} {α : ℝ} (hα : 0 ≤ α)
    (hU : RetainedGauge.RegularField S hG U α) : RegularNear hG S n Set.univ U α :=
  ⟨hU.1, RetainedSmallField.regularField_baseBounds S U hα hU, fun _ _ _ _ => Set.mem_univ _⟩

/-- **The averages near `Ω_{n+1}` have values in `G`**: at a bond of `T^{(n)}` whose level point lies within `D` of a point of
`Ω_{n+1}`, `D + (3/2)a_n < 5a_{n+1}`. -/
theorem averaged_mem_G_near [NeZero N] {S : SeqDom} {n : ℕ} {W : Set (Site (SequenceAverages.N0 S))}
    {U : Config N (SequenceAverages.N0 S)} {α₀ ε : ℝ} (hU : RegularNear hG S n W U α₀)
    (hRegional : RetainedRegionalRegularAverages.RegionalAveragesAt G (hS S) ε) (hα₀ : 0 ≤ α₀)
    (hαε : (S.L : ℝ) ^ 2 * α₀ ≤ ε) (hRM5 : (5 : ℝ) * S.L ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) (hn : n < S.k)
    (z : Site (nn (hS S) S.mT S.k n)) (ρ : Fin 4) {Y : Tor (ellT S.L S.mT)} (hY : Y ∈ S.Ω (n + 1))
    (hd : dist (RetainedGauge.levelPoint S n z) Y + 3 / 2 * sp S.L S.k n < 5 * sp S.L S.k (n + 1)) :
    RetainedGauge.averaged S U n ρ z ∈ G.carrier := by
  cases n with
  | zero => exact hU.gauge ρ z
  | succ j =>
    have hj : j < S.k := (Nat.lt_succ_self j).trans hn
    refine (RetainedStraddlingRegularity.retained_parent_region_regular_at_scale_of_local_plaquettes S hG U hRegional hU.gauge
      hα₀ hαε hj z ρ (Nat.le_succ j) (W ∩ S.ef ⁻¹' S.Ω (j + 1)) (fun x hx => ?_)
      (fun ν κ x _ hP => (hU.bounds (j + 1) hn.le).1 ν κ x hP)).1
    have h1 := RetainedStraddlingRegularity.parentRegionSite_distance S hj ρ z x hx
    have h2 := dist_triangle (S.ef (RetainedStraddlingRegularity.parentRegionSite S j z x))
      (RetainedGauge.levelPoint S (j + 1) z) Y
    have h3 : dist (S.ef (RetainedStraddlingRegularity.parentRegionSite S j z x)) Y < 5 * sp S.L S.k (j + 1 + 1) := by
      linarith only [h1, h2, hd]
    exact ⟨hU.near _ Y hY h3, by simpa using S.layer_bonds_i hRM5 (Nat.succ_le_of_lt hn) hY h3⟩

omit [NeZero N] in
/-- A plaquette containing a bond lies within `2a₀` of the first end of the bond. -/
lemma contains_in_ball (S : SeqDom) {x : Site (SequenceAverages.N0 S)} {μ μ' ν' : Fin 4} {y : Site (SequenceAverages.N0 S)}
    (hc : CoreLean.Contains μ' ν' y μ x) :
    LatticePaths.PlaqIn {z | dist (S.ef z) (S.ef x) ≤ 2 * a0 S} μ' ν' y := by
  rcases hc with ⟨-, hy | hy⟩ | ⟨-, hy | hy⟩
  · subst hy
    exact RetainedGauge.current_stencil_in_ball y ν' μ' (Finset.mem_insert_self _ _)
  · have e : y = x - unit _ ν' := by rw [← hy]; simp
    subst e
    exact plaqIn_swap (RetainedGauge.current_stencil_in_ball x μ' ν' (by simp))
  · have e : y = x - unit _ μ' := by rw [← hy]; simp
    subst e
    exact RetainedGauge.current_stencil_in_ball x ν' μ' (by simp)
  · subst hy
    exact plaqIn_swap (RetainedGauge.current_stencil_in_ball y μ' ν' (Finset.mem_insert_self _ _))

omit [NeZero N] in
/-- A plaquette containing a bond whose first end lies in `Ω_j` lies in `Ω_{j−1}` (`4L ≤ RM`). -/
lemma contains_in_previous (S : SeqDom) (hRM : 4 * S.L ≤ S.R * S.L ^ S.mM) {j : ℕ} (hj : j ≤ S.k)
    {x : Site (SequenceAverages.N0 S)} (hx : S.ef x ∈ S.Ω j) {μ μ' ν' : Fin 4} {y : Site (SequenceAverages.N0 S)}
    (hc : CoreLean.Contains μ' ν' y μ x) :
    LatticePaths.PlaqIn (S.ef ⁻¹' S.Ω (j - 1)) μ' ν' y := by
  rcases hc with ⟨-, hy | hy⟩ | ⟨-, hy | hy⟩
  · subst hy
    exact RetainedGauge.current_stencil_in_previous_domain hRM hj hx ν' μ' (Finset.mem_insert_self _ _)
  · have e : y = x - unit _ ν' := by rw [← hy]; simp
    subst e
    exact plaqIn_swap (RetainedGauge.current_stencil_in_previous_domain hRM hj hx μ' ν' (by simp))
  · have e : y = x - unit _ μ' := by rw [← hy]; simp
    subst e
    exact RetainedGauge.current_stencil_in_previous_domain hRM hj hx ν' μ' (by simp)
  · subst hy
    exact plaqIn_swap (RetainedGauge.current_stencil_in_previous_domain hRM hj hx μ' ν'
      (Finset.mem_insert_self _ _))

omit [NeZero N] in
/-- **The plaquette bounds of `hessP_l2_le`** from the regularity of `U`: every plaquette containing the bond `(μ, x)`
satisfies `‖U(p) − 1‖ ≤ 1/2` and `|U(p) − 1| ≤ L²α(a₀/a(x))²`, `a(x)` the spacing of the layer of `x`. The bounds hold on
`W`, and `W` contains the sites within `2a₀` of `x`. -/
theorem hPl_of_regular (S : SeqDom) (U : Config N (SequenceAverages.N0 S)) {α : ℝ}
    {W E : Set (Site (SequenceAverages.N0 S))} (hU : RetainedBaseFieldBounds (S := S) hG W U α)
    (hE : ∀ x ∈ E, ∀ z, dist (S.ef z) (S.ef x) ≤ 2 * a0 S → z ∈ W) (hα : 0 ≤ α) (hRM : 4 * S.L ≤ S.R * S.L ^ S.mM)
    (hsm : Real.sqrt N * α ≤ 1 / 2) :
    ∀ (μ : Fin 4) (x : Site (SequenceAverages.N0 S)), x ∈ E → ∀ μ' ν' y, μ' < ν' → CoreLean.Contains μ' ν' y μ x →
      ‖(plaq U μ' ν' y : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ 1 / 2 ∧
        hs ((plaq U μ' ν' y : Matrix (Fin N) (Fin N) ℂ) - 1) ≤
          ((S.L : ℝ) ^ 2 * α) * (a0 S / vectorBlockSpacing S x) ^ 2 := by
  intro μ x hxE μ' ν' y hlt hc
  have hj : S.toDomSeq.sc x ≤ S.k := S.toDomSeq.sc_le x
  have hj' : S.toDomSeq.sc x - 1 ≤ S.k := (Nat.sub_le _ _).trans hj
  have hx : S.ef x ∈ S.Ω (S.toDomSeq.sc x) := S.ef_mem_sc x
  have hP := contains_in_previous S hRM hj hx hc
  have hB := contains_in_ball S hc
  have hb := (hU (S.toDomSeq.sc x - 1) hj').1 μ' ν' y ⟨⟨hE x hxE _ hB.1, hP.1⟩, ⟨hE x hxE _ hB.2.1, hP.2.1⟩,
    ⟨hE x hxE _ hB.2.2.1, hP.2.2.1⟩, ⟨hE x hxE _ hB.2.2.2, hP.2.2.2⟩⟩
  have hsp : 0 < sp S.L S.k (S.toDomSeq.sc x - 1) := Lattices.sp_pos S.Lpos _
  have ha : vectorBlockSpacing S x ≤ (S.L : ℝ) * sp S.L S.k (S.toDomSeq.sc x - 1) := by
    have h := S.sp_mono (show S.toDomSeq.sc x ≤ (S.toDomSeq.sc x - 1) + 1 by omega)
    rw [SeqDom.sp_succ] at h
    simpa only [vectorBlockSpacing, sp, mul_comm] using h
  have ha0 : a0 S ≤ sp S.L S.k (S.toDomSeq.sc x - 1) := by
    simpa only [sp, pow_zero, one_mul] using S.sp_mono (Nat.zero_le (S.toDomSeq.sc x - 1))
  have hv := vectorBlockSpacing_pos S x
  have h0 := a0_pos S
  have hL0 : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have hratio : (a0 S / sp S.L S.k (S.toDomSeq.sc x - 1)) ^ 2 ≤
      (S.L : ℝ) ^ 2 * (a0 S / vectorBlockSpacing S x) ^ 2 := by
    rw [div_pow, div_pow, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    have h2 : vectorBlockSpacing S x ^ 2 ≤ ((S.L : ℝ) * sp S.L S.k (S.toDomSeq.sc x - 1)) ^ 2 :=
      pow_le_pow_left₀ hv.le ha 2
    have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg (a0 S))
    nlinarith [h3]
  have hle1 : (a0 S / sp S.L S.k (S.toDomSeq.sc x - 1)) ^ 2 ≤ 1 := by
    rw [div_pow, div_le_one (by positivity)]
    exact pow_le_pow_left₀ h0.le ha0 2
  refine ⟨?_, ?_⟩
  · have hhs : hs ((plaq U μ' ν' y : Matrix (Fin N) (Fin N) ℂ) - 1) ≤ α :=
      hb.trans (mul_le_of_le_one_right hα hle1)
    have hhs0 : 0 ≤ hs ((plaq U μ' ν' y : Matrix (Fin N) (Fin N) ℂ) - 1) := Real.sqrt_nonneg _
    have hsq := norm_sq_le_hs2 ((plaq U μ' ν' y : Matrix (Fin N) (Fin N) ℂ) - 1)
    rw [← hs_sq] at hsq
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    have hsN : 0 ≤ Real.sqrt N * α := mul_nonneg (Real.sqrt_nonneg _) hα
    have h4 : ‖(plaq U μ' ν' y : Matrix (Fin N) (Fin N) ℂ) - 1‖ ^ 2 ≤ (1 / 2) ^ 2 := by
      calc _ ≤ (N : ℝ) * hs ((plaq U μ' ν' y : Matrix (Fin N) (Fin N) ℂ) - 1) ^ 2 := hsq
        _ ≤ (N : ℝ) * α ^ 2 := by gcongr
        _ = (Real.sqrt N * α) ^ 2 := by rw [mul_pow, Real.sq_sqrt hN0]
        _ ≤ (1 / 2) ^ 2 := by gcongr
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by norm_num) two_ne_zero).1 h4
  · calc _ ≤ α * (a0 S / sp S.L S.k (S.toDomSeq.sc x - 1)) ^ 2 := hb
      _ ≤ α * ((S.L : ℝ) ^ 2 * (a0 S / vectorBlockSpacing S x) ^ 2) := mul_le_mul_of_nonneg_left hratio hα
      _ = _ := by ring

omit [NeZero N] in
/-- `‖Ad_{U(b)}X‖ ≤ 2‖X‖` at a `G`-valued configuration (`Ad` is isometric). -/
lemma hAd_of_G (S : SeqDom) {U : Config N (SequenceAverages.N0 S)} (hU : LatticeKappa.IsGField G U) :
    ∀ (ν : Fin 4) (y : Site (SequenceAverages.N0 S)) (X : Matrix (Fin N) (Fin N) ℂ), ‖Ad (U ν y) X‖ ≤ 2 * ‖X‖ := by
  intro ν y X
  rw [SmallPlaquettes.norm_Ad_unitary G (hU ν y) X]
  linarith [norm_nonneg X]

/-- The current of a `G`-valued configuration has values in `𝔤^c` (for closed connected `G`). -/
lemma current_lieC_of_G (S : SeqDom) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) {U : Config N (SequenceAverages.N0 S)}
    (hU : LatticeKappa.IsGField G U) : ∀ i x, current (aC S) hG U i x ∈ G.lieC :=
  fun i x => current_mem (aC S) hG (fun μ y => AverageHolo.carrier_le_complexified G hGc hconn (hU μ y)) i x

/-- **The weighted summation bound** of `unit_current_le`: `Σ_y e^{−(δ/2)d(y, q)}a(y) ≤ Lc₁(1, δ/4)a(q)` when
`log L/(RM) ≤ δ/4` and `r₁(1, δ/4) ≤ RM`, by `lem:distance`(ii) (`a(y) ≤ La(q)e^{(log L/RM)d(q, y)}`) and
`lem:summation` (`sum_dB_le`). -/
lemma sum_dB_weighted_le (T : SeqDom) {δ : ℝ} (hδ : 0 < δ)
    (hε : Real.log T.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ) ≤ δ / 4)
    (hRM : (T.toContSeq).r1 1 (δ / 4) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ)) (q : Bp T) :
    ∑ y : Bp T, Real.exp (-(δ / 2 * dB T y q)) * aB T y ≤ ((T.L : ℝ) * (T.toContSeq).c1 1 (δ / 4)) * aB T q := by
  have hL0 : (0 : ℝ) ≤ T.L := Nat.cast_nonneg _
  have hq := aB_pos T q
  have hterm : ∀ y : Bp T, Real.exp (-(δ / 2 * dB T y q)) * aB T y ≤
      ((T.L : ℝ) * aB T q) * Real.exp (-(δ / 4 * dB T q y)) := by
    intro y
    have hup := aB_up T q y
    have hsym : dB T y q = dB T q y := T.dF_comm y.1 q.1
    have hd := dB_nonneg T q y
    rw [hsym]
    calc Real.exp (-(δ / 2 * dB T q y)) * aB T y
        ≤ Real.exp (-(δ / 2 * dB T q y)) * ((T.L : ℝ) * aB T q *
            Real.exp (Real.log T.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ) * dB T q y)) :=
          mul_le_mul_of_nonneg_left hup (Real.exp_pos _).le
      _ = ((T.L : ℝ) * aB T q) *
            Real.exp (-(δ / 2 * dB T q y) + Real.log T.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ) * dB T q y) := by
          rw [Real.exp_add]; ring
      _ ≤ ((T.L : ℝ) * aB T q) * Real.exp (-(δ / 4 * dB T q y)) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
          nlinarith [mul_le_mul_of_nonneg_right hε hd]
  calc ∑ y : Bp T, Real.exp (-(δ / 2 * dB T y q)) * aB T y
      ≤ ∑ y : Bp T, ((T.L : ℝ) * aB T q) * Real.exp (-(δ / 4 * dB T q y)) := Finset.sum_le_sum fun y _ => hterm y
    _ = ((T.L : ℝ) * aB T q) * ∑ y : Bp T, Real.exp (-(δ / 4 * dB T q y)) := by rw [Finset.mul_sum]
    _ ≤ ((T.L : ℝ) * aB T q) * (T.toContSeq).c1 1 (δ / 4) :=
        mul_le_mul_of_nonneg_left (sum_dB_le T (by linarith) hRM q) (by positivity)
    _ = _ := by ring

/-- The bounds of a regular field for the new sequence are bounds for the old sequence, whose domains are those of the
new sequence up to `n` and empty above. -/
theorem _root_.CoreLean.WalkFamilies.baseFieldBounds_oldSeq {N : ℕ} {G : GaugeGroup N} (hG : G.LieInput) (S : SeqDom) (n : ℕ)
    {W : Set (Site (SequenceAverages.N0 S))} {U : Config N (SequenceAverages.N0 S)} {α : ℝ}
    (hreg : RetainedBaseFieldBounds (S := S) hG W U α) : RetainedBaseFieldBounds (S := oldSeq S n) hG W U α := by
  intro j hj
  by_cases hjn : j ≤ n
  · have e : (oldSeq S n).toDomSeq.Ω j = S.toDomSeq.Ω j := by
      change S.ef ⁻¹' (oldSeq S n).Ω j = S.ef ⁻¹' S.Ω j
      rw [oldSeq_Ω_le S hjn]
    rw [e]
    exact hreg j hj
  · have e : ∀ x, x ∉ (oldSeq S n).toDomSeq.Ω j := fun x hx => by
      change S.ef x ∈ (oldSeq S n).Ω j at hx
      rw [oldSeq_Ω_gt S (by omega)] at hx
      exact hx
    exact ⟨fun μ ν x hP => absurd hP.1.2 (e x), fun μ x hx => absurd hx.2 (e x)⟩

omit [NeZero N] in
/-- **Regularity for the old sequence** (the remark after `def:step-setting`): the domains of `oldSeq S n` are those
of `S` up to the index `n` and empty above, so the bounds of `RegularField S` contain those of `RegularField
(oldSeq S n)`. -/
lemma regularField_oldSeq (S : SeqDom) (n : ℕ) {U : Config N (SequenceAverages.N0 S)} {α : ℝ}
    (h : RetainedGauge.RegularField S hG U α) : RetainedGauge.RegularField (oldSeq S n) hG U α := by
  refine ⟨h.1, fun j hj => ?_⟩
  by_cases hjn : j ≤ n
  · have e : (oldSeq S n).Ω j = S.Ω j := if_pos hjn
    exact ⟨fun μ ν x hμν hP => (h.2 j hj).1 μ ν x hμν (by rwa [e] at hP),
      fun μ x hx hx' => (h.2 j hj).2 μ x (by rwa [e] at hx) (by rwa [e] at hx')⟩
  · have e : (oldSeq S n).Ω j = ∅ := if_neg hjn
    refine ⟨fun μ ν x _ hP => ?_, fun μ x hx _ => ?_⟩
    · have := hP.1; rw [Set.mem_preimage, e] at this; exact this.elim
    · rw [e] at hx; exact hx.elim

omit [NeZero N] in
/-- **The boxes `R(p')` lie in the previous domain**: a fine site at the offsets `|m_σ| ≤ 3H_n + 2` from the fine
point of a site `y` of the level `n` is within `(3H_n + 2)a₀ + a_n ≤ 3a_n` of a point `w ∈ Ω_n` at the distance at
most `a_n` from the level point of `y`, hence in `Ω_{n−1}` (`4L ≤ RM`, `layer_bonds_i_four`). -/
lemma box_in_previous (S : SeqDom) (hRM : 4 * S.L ≤ S.R * S.L ^ S.mM) {n : ℕ} (hn : n ≤ S.k)
    (y : Site (nn (hS S) S.mT S.k n)) {w : Tor (ellT S.L S.mT)} (hw : w ∈ S.Ω n)
    (hwy : dist (RetainedGauge.levelPoint S n y) w ≤ sp S.L S.k n) (m : Fin 4 → ℤ)
    (hm : ∀ σ, (m σ).natAbs ≤ 3 * Hs (hS S) n + 2) :
    S.ef (LatticePaths.ofs (SFCov.ups (hS S) S.mT S.k n y) m) ∈ S.Ω (n - 1) ∧
      dist (S.ef (LatticePaths.ofs (SFCov.ups (hS S) S.mT S.k n y) m)) (RetainedGauge.levelPoint S n y) ≤
        2 * sp S.L S.k n := by
  have e0 : S.ef (SFCov.ups (hS S) S.mT S.k n y) = RetainedGauge.levelPoint S n y :=
    RetainedGauge.levelPoint_ups S hn y
  suffices hb : dist (S.ef (LatticePaths.ofs (SFCov.ups (hS S) S.mT S.k n y) m))
      (RetainedGauge.levelPoint S n y) ≤ 2 * sp S.L S.k n from
    ⟨S.layer_bonds_i_four hRM hn hw ((dist_triangle _ (RetainedGauge.levelPoint S n y) w).trans
      (by linarith only [hb, hwy, Lattices.sp_pos (k := S.k) S.Lpos n])), hb⟩
  rw [← e0, dist_eq_norm, Lattices.norm_emb_sub S.Lpos (SequenceAverages.N0_eq S)]
  have hd : Blocks.dinf (LatticePaths.ofs (SFCov.ups (hS S) S.mT S.k n y) m) (SFCov.ups (hS S) S.mT S.k n y) ≤
      3 * Hs (hS S) n + 2 := by
    unfold Blocks.dinf
    refine Finset.sup_le fun ν _ => ?_
    simp only [LatticePaths.ofs, Pi.add_apply, add_sub_cancel_left]
    exact (Blocks.cd_intCast_le _).trans (hm ν)
  have hH : ((2 * Hs (hS S) n + 1 : ℕ) : ℝ) = (S.L : ℝ) ^ n := by
    rw [two_Hs, Nat.cast_pow, CoreLean.SFBounds.Lr_hS S]
  have heta : 0 < eta S.L S.k := eta_pos S.Lpos
  have hd' : (Blocks.dinf (LatticePaths.ofs (SFCov.ups (hS S) S.mT S.k n y) m)
      (SFCov.ups (hS S) S.mT S.k n y) : ℝ) ≤ 3 * (Hs (hS S) n : ℝ) + 2 := by exact_mod_cast hd
  have hL1 : (1 : ℝ) ≤ (S.L : ℝ) ^ n := one_le_pow₀ (by exact_mod_cast S.Lpos)
  push_cast at hH
  unfold sp
  nlinarith [mul_le_mul_of_nonneg_right hd' heta.le]

omit [NeZero N] in
/-- The two ends of a bond of the level `j` are at the distance at most `a_j`. -/
lemma dist_step_le (S : SeqDom) (j : ℕ) (μ : Fin 4) (y : Tor (ellT S.L S.mT)) :
    dist y (y + SequenceIndex.step S j μ) ≤ sp S.L S.k j := by
  have hsp := Lattices.sp_pos (k := S.k) S.Lpos j
  rw [dist_comm, dist_eq_norm, add_sub_cancel_left]
  refine (pi_norm_le_iff_of_nonneg hsp.le).2 fun ν => ?_
  unfold SequenceIndex.step
  split_ifs
  · exact (Lattices.norm_coe_le _).trans (le_of_eq (abs_of_pos hsp))
  · simp only [norm_zero]; exact hsp.le

omit [NeZero N] in
/-- An end of a retained bond of the layer `n` lies in `Ω_n`, at the distance at most `a_n` from its first end. -/
lemma retBond_near (S : SeqDom) {n : ℕ} (ΩD : Set (Tor (ellT S.L S.mT))) {κ : Fin 4}
    {z : Site (nn (hS S) S.mT S.k n)} (h : RetBond S n ΩD κ z) :
    ∃ w ∈ S.Ω n, dist (RetainedGauge.levelPoint S n z) w ≤ sp S.L S.k n := by
  obtain ⟨hlay, -⟩ := h
  have e : (oldSeq S n).Ω n = S.Ω n := if_pos le_rfl
  rcases hlay.2.2.1 with h1 | h1
  · refine ⟨_, ?_, by rw [dist_self]; exact (Lattices.sp_pos S.Lpos _).le⟩
    have h1' : RetainedGauge.levelPoint S n z ∈ (oldSeq S n).Ω n := h1
    rwa [e] at h1'
  · refine ⟨_, ?_, dist_step_le S n κ (RetainedGauge.levelPoint S n z)⟩
    have h1' : RetainedGauge.levelPoint S n z + SequenceIndex.step S n κ ∈ (oldSeq S n).Ω n := h1
    rwa [e] at h1'

omit [NeZero N] in
/-- **The plaquettes of a box `R(p')`** (the hypothesis of `plaq_gauge_hyps`): for a site `y` of the level `n` whose
level point lies in `Ω_n`, every plaquette with corners in `R(p')` satisfies `|U(p) − 1| ≤ α(a₀/a_{n−1})²`. -/
lemma box_plaq_bound (S : SeqDom) (hRM : 4 * S.L ≤ S.R * S.L ^ S.mM) {n : ℕ} (hn : n ≤ S.k)
    {U : Config N (SequenceAverages.N0 S)} {α : ℝ} {W : Set (Site (SequenceAverages.N0 S))}
    (hU : RetainedBaseFieldBounds (S := S) hG W U α) (hα : 0 ≤ α) (y : Site (nn (hS S) S.mT S.k n))
    (hW : ∀ z, dist (S.ef z) (RetainedGauge.levelPoint S n y) ≤ 2 * sp S.L S.k n → z ∈ W) {w : Tor (ellT S.L S.mT)} (hw : w ∈ S.Ω n)
    (hwy : dist (RetainedGauge.levelPoint S n y) w ≤ sp S.L S.k n) (μ ν : Fin 4) :
    ∀ μ' ν' x, LatticePaths.PlaqIn (LatticePaths.boxR (SFCov.ups (hS S) S.mT S.k n y) (loR (Hs (hS S) n))
        (hiR (Hs (hS S) n) μ ν)) μ' ν' x →
      hs (((plaq U μ' ν' x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1) ≤
        α * (a0 S / sp S.L S.k (n - 1)) ^ 2 := by
  intro μ' ν' x hP
  by_cases hμν : μ' = ν'
  · subst hμν
    rw [LatticePaths.plaq_self]
    have h0 : hs ((((1 : (Matrix (Fin N) (Fin N) ℂ)ˣ)) : Matrix (Fin N) (Fin N) ℂ) - 1) = 0 := by
      simp [hs, hs2, ntr]
    rw [h0]; positivity
  have hin : ∀ z ∈ LatticePaths.boxR (SFCov.ups (hS S) S.mT S.k n y) (loR (Hs (hS S) n)) (hiR (Hs (hS S) n) μ ν),
      z ∈ W ∩ S.ef ⁻¹' S.Ω (n - 1) := by
    rintro z ⟨m, hm, rfl⟩
    refine (fun h => ⟨hW _ h.2, h.1⟩) (box_in_previous S hRM hn y hw hwy m fun σ => ?_)
    have h := hm σ
    simp only [loR, hiR] at h
    split_ifs at h <;> omega
  exact (hU (n - 1) ((Nat.sub_le _ _).trans hn)).1 μ' ν' x
    ⟨hin _ hP.1, hin _ hP.2.1, hin _ hP.2.2.1, hin _ hP.2.2.2⟩

omit [NeZero N] in
/-- The size of a box against its plaquette bound: `(8H_n + 2)(a₀/a_{n−1})² ≤ 4L²/Lⁿ`, since `8H_n + 2 ≤ 4Lⁿ` and
`a_n ≤ La_{n−1}`. -/
lemma box_size_bound (S : SeqDom) (n : ℕ) :
    (8 * (Hs (hS S) n : ℝ) + 2) * (a0 S / sp S.L S.k (n - 1)) ^ 2 ≤ 4 * (S.L : ℝ) ^ 2 * ((S.L : ℝ) ^ n)⁻¹ := by
  have hL0 : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have hH : 2 * (Hs (hS S) n : ℝ) + 1 = (S.L : ℝ) ^ n := by
    have := two_Hs (hS S) n
    have h2 : ((2 * Hs (hS S) n + 1 : ℕ) : ℝ) = (((2 * hS S + 1) ^ n : ℕ) : ℝ) := by rw [this]
    push_cast at h2; rw [h2, ← CoreLean.SFBounds.Lr_hS S]; push_cast; ring
  have hpow : (S.L : ℝ) ^ n ≤ (S.L : ℝ) * (S.L : ℝ) ^ (n - 1) := by
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0; simp only [pow_zero, Nat.zero_sub, mul_one]; exact_mod_cast S.Lpos
    · rw [← pow_succ']; exact le_of_eq (by congr 1; omega)
  have heta : 0 < eta S.L S.k := eta_pos S.Lpos
  have hLn : 0 < (S.L : ℝ) ^ n := pow_pos hL0 n
  have hLn1 : 0 < (S.L : ℝ) ^ (n - 1) := pow_pos hL0 (n - 1)
  have hA : (8 * (Hs (hS S) n : ℝ) + 2) ≤ 4 * (S.L : ℝ) ^ n := by linarith
  have hratio : (a0 S / sp S.L S.k (n - 1)) ^ 2 = (((S.L : ℝ) ^ (n - 1)) ^ 2)⁻¹ := by
    simp only [a0, sp]; field_simp
  rw [hratio]
  have hkey : (S.L : ℝ) ^ n * (S.L : ℝ) ^ n ≤ (S.L : ℝ) ^ 2 * ((S.L : ℝ) ^ (n - 1)) ^ 2 := by
    have := mul_le_mul hpow hpow hLn.le (by positivity); nlinarith [this]
  calc (8 * (Hs (hS S) n : ℝ) + 2) * (((S.L : ℝ) ^ (n - 1)) ^ 2)⁻¹
      ≤ 4 * (S.L : ℝ) ^ n * (((S.L : ℝ) ^ (n - 1)) ^ 2)⁻¹ := mul_le_mul_of_nonneg_right hA (by positivity)
    _ ≤ 4 * (S.L : ℝ) ^ 2 * ((S.L : ℝ) ^ n)⁻¹ := by
        rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) hLn]
        nlinarith [hkey]

open Classical in
/-- **`eq:unit-circulations` at a regular background** (the `hcirc` of `unit_lattice_i_stageB`, L8): for `U` regular
with the constant `α` and `A` with values in `𝔤` and `QA = embB B` on the retained bonds,
`P_c(M^n(U), B)/2 ≤ (81/64)re⟨D_UA, D_UA⟩ + Kα²‖a⁻¹A‖²`. The gauges of the plaquettes of `PsetC` are those of
`plaq_gauge_hyps`, with the plaquette bound `α(a₀/a_{n−1})²` on the boxes (`box_plaq_bound`) and
`t' = 2π√N L²α`; the conditions `QGood1` at the bonds of the plaquettes come from the hypothesis at the layer bonds.
The numbers depend on `L` and `G` only. -/
theorem hcirc_step (h : ℕ) (hGc : IsClosed G.mats) (hN : 1 ≤ N) (hh1 : 1 ≤ h) :
    ∃ c₀ K : ℝ, 0 < c₀ ∧ 0 ≤ K ∧ ∀ S : SeqDom, hS S = h → ∀ {n : ℕ} (hn : n < S.k),
      (∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) → 4 * S.L ≤ S.R * S.L ^ S.mM →
      ∀ (ΩD : Set (Tor (ellT (oldSeq S n).L (oldSeq S n).mT))),
      (∀ z, (∃ Y₀ ∈ S.Ω (n + 1), dist z Y₀ ≤ 3 * sp S.L S.k (n + 1)) → z ∈ ΩD) →
      ∀ (U : Config N (SequenceAverages.N0 (oldSeq S n))) {α : ℝ} {W : Set (Site (SequenceAverages.N0 S))}, 0 ≤ α →
      RegularNear hG S n W U α → α ≤ c₀ →
      (∀ c : LBond (oldSeq S n),
        SFCov.QGood1 (hS S) S.mT S.k U c.scale c.1.2.2 (crd S c.scale c.1.2.1)) →
      ∀ (B : Form1 N (nn (hS S) S.mT S.k n)) (A : Form1 N (SequenceAverages.N0 (oldSeq S n))),
      (∀ σ z, (σ, z) ∉ bO S n → B σ z = 0) →
      (∀ c ∈ BlockFormDirichlet.retainedLayerBonds (oldSeq S n) ΩD,
        Qseq (oldSeq S n) (fun _ => True) logM U A c = embB S n B c) →
      (∀ i x, A i x ∈ G.lie) →
      Pcirc S n (Vq (hS S) S.mT S.k U n) B / 2 ≤
        (81 / 64) * (pair2 (PairConcrete.aC (oldSeq S n)) (D1 (PairConcrete.aC (oldSeq S n)) U A)
          (D1 (PairConcrete.aC (oldSeq S n)) U A)).re + K * α ^ 2 * wnorm (oldSeq S n) A := by
  obtain ⟨c, K, hc, hK, hcirc⟩ := hcirc_at_minimiser (G := G) h G hGc hN hh1
  obtain ⟨rA, hrA, hgau⟩ := plaq_gauge_hyps h G hGc
  set Lh : ℝ := ((2 * h + 1 : ℕ) : ℝ) with hLh
  have hLh0 : 0 < Lh := by rw [hLh]; positivity
  set Ct : ℝ := 2 * Real.pi * Real.sqrt N * Lh ^ 2 with hCt
  have hCt0 : 0 ≤ Ct := by rw [hCt]; positivity
  refine ⟨min (c / (Ct + 1)) (rA / (4 * Real.sqrt N * Lh ^ 2 + 1)), K * Ct ^ 2,
    lt_min (by positivity) (by positivity), by positivity, ?_⟩
  intro S hSh n hn hnl hRM ΩD hΩD U α W hα hU hαc hQG B A hB0 hQA hA
  subst hSh
  have hLS : Lh = (S.L : ℝ) := by rw [hLh]; exact CoreLean.SFBounds.Lr_hS S
  have hLS0 : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have hα1 : α ≤ c / (Ct + 1) := hαc.trans (min_le_left _ _)
  have hα2 : α ≤ rA / (4 * Real.sqrt N * Lh ^ 2 + 1) := hαc.trans (min_le_right _ _)
  have ht'c : Ct * α ≤ c := by
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < Ct + 1)).1 hα1
    nlinarith
  have hrα : 4 * Real.sqrt N * Lh ^ 2 * α ≤ rA := by
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * Real.sqrt N * Lh ^ 2 + 1)).1 hα2
    nlinarith
  have hbox := box_size_bound S n
  rw [← hLS] at hbox
  have hLn : 0 < Lh ^ n := pow_pos hLh0 n
  have hLn1 : (Lh ^ n)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by rw [hLS]; exact_mod_cast S.Lpos))
  have hsN : 0 ≤ Real.sqrt N := Real.sqrt_nonneg _
  have hHs0 : (0 : ℝ) ≤ Hs (hS S) n := Nat.cast_nonneg _
  have h4 : 4 * Hs (hS S) n + 4 ≤ nn (hS S) S.mT S.k 0 := by
    have hT := two_Hs (hS S) n
    have hpow : (2 * hS S + 1) ^ n * 3 ≤ (2 * hS S + 1) ^ (S.mT + (S.k - 0)) := by
      have h3 : 3 ≤ 2 * hS S + 1 := by omega
      have hle : n + 1 ≤ S.mT + (S.k - 0) := by have := S.one_le_mT; omega
      calc (2 * hS S + 1) ^ n * 3 ≤ (2 * hS S + 1) ^ n * (2 * hS S + 1) := Nat.mul_le_mul_left _ h3
        _ = (2 * hS S + 1) ^ (n + 1) := (pow_succ _ _).symm
        _ ≤ _ := Nat.pow_le_pow_right (by omega) hle
    unfold nn
    have hp1 : 1 ≤ (2 * hS S + 1) ^ n := Nat.one_le_pow _ _ (by omega)
    omega
  -- the gauges of the plaquettes of `PsetC`
  have hgauge : ∀ p ∈ PsetC S n, ∃ X : Form1 N (nn (hS S) S.mT S.k 0),
      (∀ x, axialUR U (SFCov.ups (hS S) S.mT S.k n p.2.2) (Hs (hS S) n) x ∈ G.carrier) ∧
      (∀ κ z, PlaqBond p.1 p.2.1 p.2.2 κ z →
        RegionExpX (hS S) S.mT S.k n (U.gauge (axialUR U (SFCov.ups (hS S) S.mT S.k n p.2.2) (Hs (hS S) n))) X
          (Ct * α) κ z) ∧
      (∀ q : Pl (hS S) S.mT S.k 0, wLoc (hS S) S.mT S.k n (p.1, p.2.1, p.2.2) q ≠ 0 →
        U.gauge (axialUR U (SFCov.ups (hS S) S.mT S.k n p.2.2) (Hs (hS S) n)) q.1 q.2.2 =
          AverageHolo.moveC (RelativeAverage.oneC (N := N)) X q.1 q.2.2 ∧
        U.gauge (axialUR U (SFCov.ups (hS S) S.mT S.k n p.2.2) (Hs (hS S) n)) q.2.1 q.2.2 =
          AverageHolo.moveC (RelativeAverage.oneC (N := N)) X q.2.1 q.2.2 ∧
        ‖X q.1 q.2.2‖ ≤ (Ct * α) * ((((2 * hS S + 1 : ℕ) : ℝ)) ^ n)⁻¹ ∧
        ‖X q.2.1 q.2.2‖ ≤ (Ct * α) * ((((2 * hS S + 1 : ℕ) : ℝ)) ^ n)⁻¹ ∧
        InRp (SFCov.ups (hS S) S.mT S.k n p.2.2) (Hs (hS S) n) p.1 p.2.1 (q.2.2 + unit _ q.1) ∧
        InRp (SFCov.ups (hS S) S.mT S.k n p.2.2) (Hs (hS S) n) p.1 p.2.1 (q.2.2 + unit _ q.2.1)) := by
    intro p hp
    have hμν : p.1 ≠ p.2.1 := by
      simp only [PsetC, Finset.mem_filter, Finset.mem_univ, true_and] at hp; exact hp.1
    obtain ⟨w, hw, hwy⟩ := retBond_near S ΩD (retBond_PsetC S hn hRM ΩD hΩD p hp p.1 p.2.2 (plaqBond_1 _ _ _))
    -- the box lies near `Ω_{n+1}`
    obtain ⟨_, hzD⟩ := retBond_PsetC S hn hRM {z | ∃ Y₀ ∈ S.Ω (n + 1), dist z Y₀ ≤ 3 * sp S.L S.k (n + 1)}
      (fun _ h => h) p hp p.1 p.2.2 (plaqBond_1 _ _ _)
    obtain ⟨Y₀, hY₀, hd₀⟩ : ∃ Y₀ ∈ S.Ω (n + 1), dist (RetainedGauge.levelPoint S n p.2.2) Y₀ ≤ 3 * sp S.L S.k (n + 1) :=
      hzD.1
    have hnearW : ∀ z, dist (S.ef z) (RetainedGauge.levelPoint S n p.2.2) ≤ 2 * sp S.L S.k n → z ∈ W := fun z hz =>
      hU.near z Y₀ hY₀ (by
        have h1 := dist_triangle (S.ef z) (RetainedGauge.levelPoint S n p.2.2) Y₀
        have h2 : sp S.L S.k n < sp S.L S.k (n + 1) := by
          have h3 : sp S.L S.k (n + 1) = (S.L : ℝ) * sp S.L S.k n := by unfold sp; rw [pow_succ]; ring
          have h4 : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
          have h5 := Lattices.sp_pos (k := S.k) S.Lpos n
          have h6 := mul_le_mul_of_nonneg_right h4 h5.le
          linarith only [h3, h5, h6]
        linarith only [h1, h2, hz, hd₀])
    have hbp := box_plaq_bound hG S hRM hn.le hU.bounds hα p.2.2 hnearW hw hwy p.1 p.2.1
    have hsz : (8 * (Hs (hS S) n : ℝ) + 2) * (α * (a0 S / sp S.L S.k (n - 1)) ^ 2) ≤
        4 * Lh ^ 2 * (Lh ^ n)⁻¹ * α := by nlinarith [mul_le_mul_of_nonneg_right hbox hα]
    have hr : Real.sqrt N * (8 * Hs (hS S) n + 2) * (α * (a0 S / sp S.L S.k (n - 1)) ^ 2) ≤ rA := by
      have e1 := mul_le_mul_of_nonneg_left hsz hsN
      have e2 : Real.sqrt N * (4 * Lh ^ 2 * (Lh ^ n)⁻¹ * α) ≤ 4 * Real.sqrt N * Lh ^ 2 * α := by
        have : 0 ≤ Real.sqrt N * (4 * Lh ^ 2) * α := by positivity
        nlinarith [mul_le_mul_of_nonneg_left hLn1 this]
      push_cast at e1 ⊢
      nlinarith [e1, e2, hrα]
    have hb : Real.pi / 2 * (Real.sqrt N * (8 * Hs (hS S) n + 2) * (α * (a0 S / sp S.L S.k (n - 1)) ^ 2)) ≤
        (Ct * α) * ((((2 * hS S + 1 : ℕ) : ℝ)) ^ n)⁻¹ := by
      have e1 := mul_le_mul_of_nonneg_left hsz (by positivity : (0 : ℝ) ≤ Real.pi / 2 * Real.sqrt N)
      rw [← hLh]
      rw [hCt]
      push_cast at e1 ⊢
      nlinarith [e1]
    exact hgau S.mT S.k n hn.le U hU.gauge p.1 p.2.1 hμν p.2.2 (α * (a0 S / sp S.L S.k (n - 1)) ^ 2) (Ct * α) h4
      (by positivity) hbp hr hb
  choose! X hX using hgauge
  have hmain := hcirc S rfl hn hnl hRM ΩD hΩD U B A X
    (fun p => axialUR U (SFCov.ups (hS S) S.mT S.k n p.2.2) (Hs (hS S) n)) (Ct * α) hB0 hQA
    (fun μ x => G.unitary _ (hU.gauge μ x)) hA (fun p hp x => (hX p hp).1 x)
    (fun p hp κ z hb => by
      refine ⟨(hX p hp).2.1 κ z hb, ?_⟩
      obtain ⟨hlay, -⟩ := retBond_PsetC S hn hRM ΩD hΩD p hp κ z hb
      have hq := hQG ⟨_, hlay⟩
      have e : crd S n (RetainedGauge.levelPoint S n z) = z := RetainedInteriorStraddling.levelCoordinates S hn.le z
      simp only [LBond.scale] at hq
      rwa [e] at hq)
    (fun p hp q hq => by
      obtain ⟨h1, h2, h3, h4, -, -⟩ := (hX p hp).2.2 q hq
      rw [CoreLean.SFBounds.Lr_hS S] at h3 h4
      exact ⟨h1, h2, h3, h4⟩)
    (by positivity) ht'c
  calc Pcirc S n (Vq (hS S) S.mT S.k U n) B / 2
      ≤ (81 / 64) * (pair2 (PairConcrete.aC (oldSeq S n)) (D1 (PairConcrete.aC (oldSeq S n)) U A)
          (D1 (PairConcrete.aC (oldSeq S n)) U A)).re + K * (Ct * α) ^ 2 * wnorm (oldSeq S n) A := hmain
    _ = _ := by ring

omit [NeZero N] in
include hG in
/-- `embB` has values in `𝔤^c` for `B` with values in `𝔤^c`. -/
lemma embB_mem_lieC (S : SeqDom) (n : ℕ) {B : Form1 N (nn (hS S) S.mT S.k n)} (hB : ∀ μ x, B μ x ∈ G.lieC)
    (c : LBond (oldSeq S n)) : embB S n B c ∈ G.lieC := by
  classical
  unfold embB
  split_ifs
  · exact (GaugeGroup.lieCSubmodule hG).smul_mem _ (hB _ _)
  · exact (GaugeGroup.lieCSubmodule hG).zero_mem

include hG in
/-- **The input `hν` of `unit_current_le`**: `embB(hC̃^{(2)}(B))` has values in `𝔤^c` for `B` with values in `𝔤`. -/
lemma hnu_step (S : SeqDom) (n : ℕ) (hn : n < S.k) {rM r : ℝ}
    (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n) (hh : 1 ≤ hS S) (hm : 1 ≤ S.mT)
    (hGc : IsClosed G.mats) (hr : 0 < r)
    (hLog : ∀ W : (Matrix (Fin N) (Fin N) ℂ)ˣ, W ∈ G.carrier → ‖(W : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ r →
      (1 / Complex.I : ℂ) • LogM (W : Matrix (Fin N) (Fin N) ℂ) ∈ G.lie)
    (hrM : 0 < rM) (B : Form1 N (nn (hS S) S.mT S.k n)) (hB : ∀ μ x, B μ x ∈ G.lie) :
    ∀ p, embB S n (σ.hmap fun c => σ.Ct2 B c) p ∈ G.lieC := by
  have hBc : ∀ μ x, B μ x ∈ G.lieC := fun μ x => GaugeGroup.lie_subset_lieC (hB μ x)
  refine embB_mem_lieC hG S n ?_
  exact sigma_hmap_mem_lieC σ hh hm hn hG hGc hr hLog hrM fun c hc =>
    sigma_Ct2_mem_lieC σ hh hm hn hG hGc hr hLog hrM hBc hc

open Classical in
/-- **The term of the current** (the `hcur` of `unit_lattice_i_stageB`, L10): from the kernel bounds of `H₁` (the
Landau side), `a(x)³‖J(U)(x)‖ ≤ ε`, and the weighted summation bound,
`|re(−2⟨H₁ embB(hC̃^{(2)}(B)), J(U)⟩)| ≤ 64NB₀c(16L_r³/r₀²)·ε·Σ_{𝖻(𝒪)} hs2 B`. -/
theorem hcur_step (S : SeqDom) (n : ℕ) (hn : n < S.k) (ΩD : Set (Tor (ellT S.L S.mT)))
    (U : Config N (SequenceAverages.N0 (oldSeq S n))) {rM r : ℝ}
    (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n) (hh : 1 ≤ hS S) (hm : 1 ≤ S.mT)
    (hGc : IsClosed G.mats) (hr : 0 < r)
    (hLog : ∀ W : (Matrix (Fin N) (Fin N) ℂ)ˣ, W ∈ G.carrier → ‖(W : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ r →
      (1 / Complex.I : ℂ) • LogM (W : Matrix (Fin N) (Fin N) ℂ) ∈ G.lie)
    (hrM : 0 < rM) (B : Form1 N (nn (hS S) S.mT S.k n)) (hB : ∀ μ x, B μ x ∈ G.lie)
    (hB0 : ∀ σ z, (σ, z) ∉ bO S n → B σ z = 0)
    {δ B₀ ε c : ℝ} (hB₀ : 0 ≤ B₀) (hε : 0 ≤ ε) (hc : 0 ≤ c)
    (hcol : ∀ (p : BlockFormDirichlet.retainedLayerBonds (oldSeq S n) ΩD) (Z : Matrix (Fin N) (Fin N) ℂ), Z ∈ G.lieC →
      ∀ (y : WalkLocal.Bp (oldSeq S n)) (x : Site (SequenceAverages.N0 (oldSeq S n))), x ∈ blockC (oldSeq S n) y → ∀ i,
      ‖WalkLocal.dirichletH1 (S := oldSeq S n) hG ΩD U (current (aC (oldSeq S n)) hG U) (Pi.single p.val Z) i x‖ ≤
        B₀ * Real.exp (-(δ / 2 * WalkLocal.dB (oldSeq S n) y (WalkLocal.layerInitialCenter p.val))) * ‖Z‖)
    (hJ : ∀ i x, x ∈ bondsOf ((oldSeq S n).ef ⁻¹' ΩD) i → WalkLocal.vectorBlockSpacing (oldSeq S n) x ^ 3 * ‖current (aC (oldSeq S n)) hG U i x‖ ≤ ε)
    (hsum : ∀ q : WalkLocal.Bp (oldSeq S n), ∑ y : WalkLocal.Bp (oldSeq S n),
      Real.exp (-(δ / 2 * WalkLocal.dB (oldSeq S n) y q)) * WalkLocal.aB (oldSeq S n) y ≤
        c * WalkLocal.aB (oldSeq S n) q) :
    |(-(2 * pairForm1 (aC (oldSeq S n))
        (WalkLocal.dirichletH1 (S := oldSeq S n) hG ΩD U (current (aC (oldSeq S n)) hG U)
          (embB S n (σ.hmap fun c => σ.Ct2 B c))) (current (aC (oldSeq S n)) hG U))).re| ≤
      (64 * N * B₀ * c * (16 * Lr (hS S) ^ 3 / r0 (hS S) rM ^ 2)) * ε *
        ∑ b ∈ Finset.univ.filter (· ∈ bO S n), hs2 (B b.1 b.2) :=
  hcur_of_current S n B hB0 hB₀ hε hc
    (unit_current_le_of_columns hG S n hn ΩD U (current (aC (oldSeq S n)) hG U) σ hh hm hrM B hB₀ hε hcol
      (hnu_step hG S n hn σ hh hm hGc hr hLog hrM B hB) hJ hsum)

omit [NeZero N] in
/-- The level point of `ofs z₀ v` is within `D·a_n` of that of `z₀` when `|v_σ| ≤ D`. -/
lemma dist_ofs_le (S : SeqDom) {n : ℕ} (hn : n ≤ S.k) (z₀ : Site (nn (hS S) S.mT S.k n)) (v : Fin 4 → ℤ) {D : ℝ}
    (hD : 0 ≤ D) (hv : ∀ σ, |((v σ : ℤ) : ℝ)| ≤ D) :
    dist (RetainedGauge.levelPoint S n (LatticePaths.ofs z₀ v)) (RetainedGauge.levelPoint S n z₀) ≤
      D * sp S.L S.k n := by
  have hsp := Lattices.sp_pos (k := S.k) S.Lpos n
  rw [RetainedGauge.levelPoint_ofs S hn, dist_eq_norm, add_sub_cancel_left]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun σ => ?_
  refine (Lattices.norm_coe_le _).trans ?_
  rw [abs_mul, abs_of_pos hsp]
  exact mul_le_mul_of_nonneg_right (hv σ) hsp.le

omit [NeZero N] in
/-- A point within `5a_{n+1}` of `Ω_{n+1}` lies in `Ω_n` (`5L ≤ RM`). -/
lemma near_in_Ωn (S : SeqDom) (hRM5 : (5 : ℝ) * S.L ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) {n : ℕ} (hn : n < S.k)
    {p Y : Tor (ellT S.L S.mT)} (hY : Y ∈ S.Ω (n + 1)) (hd : dist p Y < 5 * sp S.L S.k (n + 1)) : p ∈ S.Ω n := by
  have := S.layer_bonds_i hRM5 (Nat.succ_le_of_lt hn) hY hd
  simpa using this

omit [NeZero N] in
include hG in
/-- **The plaquettes of `V^{(n)}` near `Ω_{n+1}`**: at a site of `T^{(n)}` whose level point is within `D` of a point
of `Ω_{n+1}`, with `D + (3/2)a_n < 5a_{n+1}`, every plaquette of `V^{(n)} = M^n(U)` is at most `2α₀`. -/
lemma near_plaq [NeZero N] (S : SeqDom) {U : Config N (SequenceAverages.N0 S)} {α₀ ε : ℝ} {n : ℕ}
    {W : Set (Site (SequenceAverages.N0 S))}
    (hRegional : RetainedRegionalRegularAverages.RegionalPlaqAveragesAt G (hS S) ε)
    (hU : RegularNear hG S n W U α₀) (hα₀ : 0 ≤ α₀) (hαε : α₀ ≤ ε)
    (hRM5 : (5 : ℝ) * S.L ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) (hn : n < S.k)
    (z : Site (nn (hS S) S.mT S.k n)) {Y : Tor (ellT S.L S.mT)} (hY : Y ∈ S.Ω (n + 1))
    (hd : dist (RetainedGauge.levelPoint S n z) Y + 3 / 2 * sp S.L S.k n < 5 * sp S.L S.k (n + 1))
    (μ' ν' : Fin 4) :
    hs (((plaq (RetainedGauge.averaged S U n) μ' ν' z : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
      Matrix (Fin N) (Fin N) ℂ) - 1) ≤ 2 * α₀ := by
  refine RetainedStraddlingRegularity.plaq_average_at S U hRegional hU.gauge hα₀ hαε hn.le z μ' ν'
    (W ∩ S.ef ⁻¹' S.Ω n) ?_ ?_
  · intro x hx
    have hd1 := RetainedStraddlingRegularity.plaqRegion_dist S hn.le z x hx
    have ht := dist_triangle (S.ef (RetainedStraddlingRegularity.plaqRegionSite S n z x))
      (RetainedGauge.levelPoint S n z) Y
    have hlt := (show dist (S.ef (RetainedStraddlingRegularity.plaqRegionSite S n z x)) Y < 5 * sp S.L S.k (n + 1) by
      linarith only [ht, hd1, hd])
    exact ⟨hU.near _ Y hY hlt, near_in_Ωn S hRM5 hn hY hlt⟩
  · intro ν'' κ x _ hP'
    exact (hU.bounds n hn.le).1 ν'' κ x hP'

omit [NeZero N] in
/-- The plaquettes of `gExt V` are those of `V` where the four bonds have values in `G`. -/
lemma gExt_plaq_eq {n : ℕ} [NeZero n] (V : Config N n) (μ ν : Fin 4) (x : Site n)
    (h1 : V μ x ∈ G.carrier) (h2 : V ν (x + unit n μ) ∈ G.carrier) (h3 : V μ (x + unit n ν) ∈ G.carrier)
    (h4 : V ν x ∈ G.carrier) : plaq (gExt G V) μ ν x = plaq V μ ν x :=
  SmallPlaquettes.plaq_congr (gExt G V) V μ ν x (gExt_eq h1) (gExt_eq h2) (gExt_eq h3) (gExt_eq h4)

omit [NeZero N] in
/-- An end of a bond `c ∈ 𝖼(𝒪)` lies in `Ω_{n+1}` within `a_{n+1} = (2h + 1)a_n` of the level point of `c₋`. -/
lemma cO_near (S : SeqDom) {n : ℕ} (hn : n < S.k) {c : Fin 4 × Site (nn (hS S) S.mT S.k (n + 1))}
    (hc : c ∈ cO S n) : ∃ Y ∈ S.Ω (n + 1),
      dist (RetainedGauge.levelPoint S n (up (hS S) S.mT S.k n c.2)) Y ≤ (2 * (hS S : ℝ) + 1) * sp S.L S.k n := by
  have hsp := Lattices.sp_pos (k := S.k) S.Lpos n
  have e : RetainedGauge.levelPoint S n (up (hS S) S.mT S.k n c.2) = RetainedGauge.levelPoint S (n + 1) c.2 :=
    RetainedGauge.levelPoint_up S hn c.2
  have hspL : sp S.L S.k (n + 1) = (2 * (hS S : ℝ) + 1) * sp S.L S.k n := by
    have hL : (S.L : ℝ) = 2 * (hS S : ℝ) + 1 := by exact_mod_cast SequenceAverages.L_eq S
    unfold sp; rw [pow_succ, ← hL]; ring
  rcases hc with hc | hc
  · exact ⟨_, hc, by rw [e, dist_self]; positivity⟩
  · refine ⟨_, hc, ?_⟩
    rw [e, ← hspL]
    exact dist_ends_le S hn c.2 c.1

omit [NeZero N] in
include hG in
/-- **The gauge of a pair of blocks at the background** (the inputs `u`, `A` of `pairs_sum`, L9d): for `c ∈ 𝖼(𝒪)`
there are a unitary `u` and `A` with `‖A‖ ≤ (π/2)√N(6h + 5)·2α₀` such that `V^{(n)}` in the gauge `u` is `e^{iA}`
on the bonds of the enlarged box of `c`. The axial gauge is that of `enlarged_axial_gauge` at `gExt V^{(n)}`, which
agrees with `V^{(n)}` on the box (its bonds have an end in `Ω_n`), the plaquettes there being at most `2α₀`
(`near_plaq`); `A` is taken zero off the bonds of the box. -/
theorem pair_gauge_step [NeZero N] (hGc : IsClosed G.mats) :
    ∃ rA : ℝ, 0 < rA ∧ ∀ (S : SeqDom) {U : Config N (SequenceAverages.N0 S)} {α₀ ε ε₂ : ℝ} {n : ℕ}
      {W : Set (Site (SequenceAverages.N0 S))},
      RetainedRegionalRegularAverages.RegionalPlaqAveragesAt G (hS S) ε →
      RetainedRegionalRegularAverages.RegionalAveragesAt G (hS S) ε₂ →
      RegularNear hG S n W U α₀ → 0 ≤ α₀ → α₀ ≤ ε → (S.L : ℝ) ^ 2 * α₀ ≤ ε₂ →
      4 * S.L ≤ S.R * S.L ^ S.mM → (5 : ℝ) * S.L ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
      n < S.k → 4 * hS S + 8 ≤ nn (hS S) S.mT S.k n →
      Real.sqrt N * (6 * hS S + 5) * (2 * α₀) ≤ rA →
      ∀ c ∈ cO S n, ∃ (u : Site (nn (hS S) S.mT S.k n) → (Matrix (Fin N) (Fin N) ℂ)ˣ)
        (A : Form1 N (nn (hS S) S.mT S.k n)),
        (∀ z, ((u z : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) ∈ Matrix.unitaryGroup (Fin N) ℂ) ∧
        (∀ ρ w, InE (up (hS S) S.mT S.k n c.2) (hS S) c.1 w →
          InE (up (hS S) S.mT S.k n c.2) (hS S) c.1 (w + unit _ ρ) →
          (RetainedGauge.averaged S U n).gauge u ρ w = AverageHolo.moveC (RelativeAverage.oneC (N := N)) A ρ w) ∧
        ‖A‖ ≤ Real.pi / 2 * (Real.sqrt N * (6 * hS S + 5) * (2 * α₀)) := by
  classical
  obtain ⟨rA, hrA, hax⟩ := enlarged_axial_gauge G hGc
  refine ⟨rA, hrA, ?_⟩
  intro S U α₀ ε ε₂ n W hReg hReg2 hU hα₀ hαε hαε₂ hRM4 hRM5 hn hn8 hr c hc
  set V := RetainedGauge.averaged S U n with hV
  set y := up (hS S) S.mT S.k n c.2 with hy
  obtain ⟨Y, hY, hdY⟩ := cO_near S hn hc
  have hsp := Lattices.sp_pos (k := S.k) S.Lpos n
  have hh0 : (0 : ℝ) ≤ hS S := Nat.cast_nonneg _
  have hspL : sp S.L S.k (n + 1) = (2 * (hS S : ℝ) + 1) * sp S.L S.k n := by
    have hL : (S.L : ℝ) = 2 * (hS S : ℝ) + 1 := by exact_mod_cast SequenceAverages.L_eq S
    unfold sp; rw [pow_succ, ← hL]; ring
  -- a site at the offsets `|m_σ| ≤ 3h + 2` from `y` is within `(5h + 3)a_n` of `Y`
  have hnear : ∀ m : Fin 4 → ℤ, (∀ σ, |((m σ : ℤ) : ℝ)| ≤ 3 * (hS S : ℝ) + 2) →
      dist (RetainedGauge.levelPoint S n (LatticePaths.ofs y m)) Y ≤ (5 * (hS S : ℝ) + 3) * sp S.L S.k n := by
    intro m hm
    have h1 := dist_ofs_le S hn.le y m (by positivity) hm
    have ht := dist_triangle (RetainedGauge.levelPoint S n (LatticePaths.ofs y m))
      (RetainedGauge.levelPoint S n y) Y
    nlinarith
  have hboxm : ∀ m : Fin 4 → ℤ, LatticePaths.InBox (loE (hS S)) (hiE (hS S) c.1) m →
      ∀ σ, |((m σ : ℤ) : ℝ)| ≤ 3 * (hS S : ℝ) + 2 := by
    intro m hm σ
    have h1 := hm σ
    simp only [loE, hiE] at h1
    rw [abs_le]
    have h2 : -(3 * (hS S : ℤ) + 2) ≤ m σ ∧ m σ ≤ 3 * (hS S : ℤ) + 2 := by
      split_ifs at h1 <;> constructor <;> omega
    constructor <;> exact_mod_cast (by first | exact h2.1 | exact h2.2)
  -- the bonds of `V` at the sites of the box have values in `G`
  have hGbond : ∀ m : Fin 4 → ℤ, (∀ σ, |((m σ : ℤ) : ℝ)| ≤ 3 * (hS S : ℝ) + 2) →
      ∀ ρ, V ρ (LatticePaths.ofs y m) ∈ G.carrier := by
    intro m hm ρ
    have h1 : (1 : ℝ) ≤ hS S := by
      exact_mod_cast (by have := S.three_le_L; have := SequenceAverages.L_eq S; omega : 1 ≤ hS S)
    have h2 := mul_le_mul_of_nonneg_right h1 hsp.le
    exact averaged_mem_G_near hG hU hReg2 hα₀ hαε₂ hRM5 hn _ ρ hY (by rw [hspL]; linarith only [hnear m hm, h2, hsp])
  -- the plaquettes of `gExt V` on the enlarged box
  have hplaq : ∀ μ' ν' x, LatticePaths.PlaqIn (LatticePaths.boxR y (loE (hS S)) (hiE (hS S) c.1)) μ' ν' x →
      hs (((plaq (gExt G V) μ' ν' x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1) ≤ 2 * α₀ := by
    intro μ' ν' x hP
    obtain ⟨m0, hm0, e0⟩ := hP.1
    obtain ⟨m1, hm1, e1⟩ := hP.2.1
    obtain ⟨m2, hm2, e2⟩ := hP.2.2.1
    have g1 : V μ' x ∈ G.carrier := by rw [e0]; exact hGbond m0 (hboxm m0 hm0) μ'
    have g2 : V ν' (x + unit _ μ') ∈ G.carrier := by rw [e1]; exact hGbond m1 (hboxm m1 hm1) ν'
    have g3 : V μ' (x + unit _ ν') ∈ G.carrier := by rw [e2]; exact hGbond m2 (hboxm m2 hm2) μ'
    have g4 : V ν' x ∈ G.carrier := by rw [e0]; exact hGbond m0 (hboxm m0 hm0) ν'
    rw [gExt_plaq_eq V μ' ν' x g1 g2 g3 g4, e0]
    refine near_plaq hG S hReg hU hα₀ hαε hRM5 hn _ hY ?_ μ' ν'
    rw [hspL]
    nlinarith [hnear m0 (hboxm m0 hm0)]
  obtain ⟨A, hA, huG, -⟩ := hax (gExt G V) (gExt_isG G V) y c.1 (2 * α₀) hn8 (by positivity) hplaq hr
  set A' : Form1 N (nn (hS S) S.mT S.k n) := fun ρ z =>
    if InE y (hS S) c.1 z ∧ InE y (hS S) c.1 (z + unit _ ρ) then A ρ z else 0 with hA'
  refine ⟨axialUE (gExt G V) y (hS S), A', fun z => G.unitary _ (huG z), ?_, ?_⟩
  · intro ρ w hw hw'
    obtain ⟨-, -, he⟩ := hA ρ w hw hw'
    have hVw : V ρ w ∈ G.carrier := by
      have e := StraightExtension.ofs_rep y (hS S + 1) w
      rw [← e]
      exact hGbond _ (hboxm _ hw) ρ
    have hgauge : V.gauge (axialUE (gExt G V) y (hS S)) ρ w =
        (gExt G V).gauge (axialUE (gExt G V) y (hS S)) ρ w := by
      simp only [Config.gauge, gExt_eq hVw]
    rw [hgauge, he]
    simp [AverageHolo.moveC, RelativeAverage.oneC, hA', hw, hw']
  · refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun ρ => ?_
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun z => ?_
    simp only [hA']
    split_ifs with hz
    · exact (hA ρ z hz.1 hz.2).2.1
    · simp only [norm_zero]; positivity

omit [NeZero N] in
include hG in
/-- **`B̃(w, x) ∈ 𝔤` at the background for every block** (the input `hreal` of `pairs_sum`, L9d). Off `𝖻(𝒪)` the form
`B` vanishes on the block of `w` and `B̃(w, x)B = 0` (`Btil_zero_of_block`). Otherwise an end of a bond of the block lies
in `Ω_{n+1}`; the bonds of `V^{(n)}` near the block have values in `G`, so `B̃` is that of `gExt V^{(n)}`
(`trans_local`), whose quotients are small by `quotG_small` (plaquettes at most `2α₀`, `near_plaq`), and
`Btil_mem_lie` applies. The number `c₀` depends on `L` and `G` only. -/
theorem Btil_real_step [NeZero N] (hGc : IsClosed G.mats) (h : ℕ) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ (S : SeqDom), hS S = h → ∀ {U : Config N (SequenceAverages.N0 S)} {α₀ ε ε₂ : ℝ} {n : ℕ}
      {W : Set (Site (SequenceAverages.N0 S))},
      RetainedRegionalRegularAverages.RegionalPlaqAveragesAt G (hS S) ε →
      RetainedRegionalRegularAverages.RegionalAveragesAt G (hS S) ε₂ →
      RegularNear hG S n W U α₀ → 0 ≤ α₀ → α₀ ≤ ε → (S.L : ℝ) ^ 2 * α₀ ≤ ε₂ →
      4 * S.L ≤ S.R * S.L ^ S.mM → (5 : ℝ) * S.L ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
      n < S.k → 4 * hS S + 4 ≤ nn (hS S) S.mT S.k n → α₀ ≤ c₀ →
      ∀ B : Form1 N (nn (hS S) S.mT S.k n), (∀ μ z, B μ z ∈ G.lie) →
      (∀ σ z, (σ, z) ∉ bO S n → B σ z = 0) →
      ∀ w x, Btil (RetainedGauge.averaged S U n) (up (hS S) S.mT S.k n w) (hS S) x B ∈ G.lie := by
  classical
  obtain ⟨r, hr, hBt⟩ := Btil_mem_lie G hGc
  obtain ⟨cq, hcq, hQs⟩ := RelativeAverage.quotG_small (N := N) (half_pos hr) h 0
  refine ⟨cq / 2, by positivity, ?_⟩
  intro S hSh U α₀ ε ε₂ n W hReg hReg2 hU hα₀ hαε hαε₂ hRM4 hRM5 hn hnn hαc B hB hB0 w x
  subst hSh
  set V := RetainedGauge.averaged S U n with hV
  have hn2 : 4 * hS S + 2 ≤ nn (hS S) S.mT S.k n := by omega
  have hsp := Lattices.sp_pos (k := S.k) S.Lpos n
  have hh0 : (0 : ℝ) ≤ hS S := Nat.cast_nonneg _
  have hspL : sp S.L S.k (n + 1) = (2 * (hS S : ℝ) + 1) * sp S.L S.k n := by
    have hL : (S.L : ℝ) = 2 * (hS S : ℝ) + 1 := by exact_mod_cast SequenceAverages.L_eq S
    unfold sp; rw [pow_succ, ← hL]; ring
  by_cases hblk : ∃ ρ z, AxialReference.Bm (up (hS S) S.mT S.k n w) (hS S) z ∧
      AxialReference.Bm (up (hS S) S.mT S.k n w) (hS S) (z + unit _ ρ) ∧ (ρ, z) ∈ bO S n
  · obtain ⟨ρ, z, hz1, hz2, hzb⟩ := hblk
    set y := up (hS S) S.mT S.k n w with hy
    -- an end of the bond, a point of the block whose level point lies in `Ω_{n+1}`
    have hBmb : ∀ z', AxialReference.Bm y (hS S) z' →
        ∀ σ, |((AxialReference.rep y (hS S) z' σ : ℤ) : ℝ)| ≤ (hS S : ℝ) := by
      intro z' hz' σ
      have h1 := hz' σ
      rw [abs_le]
      exact ⟨by exact_mod_cast h1.1, by exact_mod_cast h1.2⟩
    have hpt : ∃ m₀ : Fin 4 → ℤ, (∀ σ, |((m₀ σ : ℤ) : ℝ)| ≤ (hS S : ℝ)) ∧
        RetainedGauge.levelPoint S n (LatticePaths.ofs y m₀) ∈ S.Ω (n + 1) := by
      have hzb' : RetainedGauge.levelPoint S n z ∈ S.Ω (n + 1) ∨
          RetainedGauge.levelPoint S n (z + unit _ ρ) ∈ S.Ω (n + 1) := hzb
      rcases hzb' with h1 | h1
      · exact ⟨_, hBmb z hz1, by rw [StraightExtension.ofs_rep]; exact h1⟩
      · exact ⟨_, hBmb _ hz2, by rw [StraightExtension.ofs_rep]; exact h1⟩
    obtain ⟨m₀, hm₀, hY⟩ := hpt
    have hnear : ∀ v : Fin 4 → ℤ, (∀ σ, |((v σ : ℤ) : ℝ)| ≤ 3 * (hS S : ℝ) + 2) →
        dist (RetainedGauge.levelPoint S n (LatticePaths.ofs y v))
          (RetainedGauge.levelPoint S n (LatticePaths.ofs y m₀)) ≤ (4 * (hS S : ℝ) + 2) * sp S.L S.k n := by
      intro v hv
      have h1 := dist_ofs_le S hn.le y v (by positivity) hv
      have h2 := dist_ofs_le S hn.le y m₀ hh0 hm₀
      have ht := dist_triangle (RetainedGauge.levelPoint S n (LatticePaths.ofs y v))
        (RetainedGauge.levelPoint S n y) (RetainedGauge.levelPoint S n (LatticePaths.ofs y m₀))
      rw [dist_comm] at h2
      nlinarith
    have hGb : ∀ v : Fin 4 → ℤ, (∀ σ, |((v σ : ℤ) : ℝ)| ≤ 3 * (hS S : ℝ) + 2) →
        ∀ ρ', V ρ' (LatticePaths.ofs y v) ∈ G.carrier := by
      intro v hv ρ'
      have h1 : (1 : ℝ) ≤ hS S := by
        exact_mod_cast (by have := S.three_le_L; have := SequenceAverages.L_eq S; omega : 1 ≤ hS S)
      have h2 := mul_le_mul_of_nonneg_right h1 hsp.le
      exact averaged_mem_G_near hG hU hReg2 hα₀ hαε₂ hRM5 hn _ ρ' hY (by rw [hspL]; linarith only [hnear v hv, h2, hsp])
    have hBm3 : ∀ z', AxialReference.Bm y (hS S) z' →
        ∀ σ, |((AxialReference.rep y (hS S) z' σ : ℤ) : ℝ)| ≤ 3 * (hS S : ℝ) + 2 := fun z' hz' σ =>
      (hBmb z' hz' σ).trans (by linarith)
    -- `B̃` is that of `gExt V`
    have hag : ∀ μ' z', AxialReference.Bm y (hS S) z' → V μ' z' = gExt G V μ' z' := by
      intro μ' z' hz'
      have e := StraightExtension.ofs_rep y (hS S) z'
      have hg : V μ' z' ∈ G.carrier := by rw [← e]; exact hGb _ (hBm3 z' hz') μ'
      exact (gExt_eq hg).symm
    have htr : ∀ B' : Form1 N (nn (hS S) S.mT S.k n),
        RelativeAverage.trans (AverageHolo.moveC V B') y (hS S) x =
          RelativeAverage.trans (AverageHolo.moveC (gExt G V) B') y (hS S) x := fun B' =>
      RelativeAverage.trans_local hn2 (fun μ' z' hz' _ => by simp only [AverageHolo.moveC, hag μ' z' hz']) x
    have htr0 : RelativeAverage.trans V y (hS S) x = RelativeAverage.trans (gExt G V) y (hS S) x :=
      RelativeAverage.trans_local hn2 (fun μ' z' hz' _ => hag μ' z' hz') x
    have hfun : bFun V y (hS S) x = bFun (gExt G V) y (hS S) x := by
      funext B'
      simp only [bFun, htr B', htr0]
    have hloc : Btil V y (hS S) x = Btil (gExt G V) y (hS S) x := by
      rw [Btil_eq_fderiv_bFun, Btil_eq_fderiv_bFun, hfun]
    rw [hloc]
    refine hBt (gExt G V) (gExt_isG G V) y x B hB (fun i => ?_)
    have hplaq : ∀ μ' ν' z', LatticePaths.PlaqIn (LatticePaths.boxR y (RegularAverages.loD (hS S)) (RegularAverages.hiD (hS S) 0 0)) μ' ν' z' →
        hs (((plaq (gExt G V) μ' ν' z' : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1) ≤
          2 * α₀ := by
      intro μ' ν' z' hP
      have hbx : ∀ m : Fin 4 → ℤ, LatticePaths.InBox (RegularAverages.loD (hS S)) (RegularAverages.hiD (hS S) 0 0) m →
          ∀ σ, |((m σ : ℤ) : ℝ)| ≤ 3 * (hS S : ℝ) + 2 := by
        intro m hm σ
        have h1 := hm σ
        simp only [RegularAverages.loD, RegularAverages.hiD] at h1
        rw [abs_le]
        have h2 : -(3 * (hS S : ℤ) + 2) ≤ m σ ∧ m σ ≤ 3 * (hS S : ℤ) + 2 := by
          split_ifs at h1 <;> constructor <;> omega
        exact ⟨by exact_mod_cast h2.1, by exact_mod_cast h2.2⟩
      obtain ⟨m0, hm0, e0⟩ := hP.1
      obtain ⟨m1, hm1, e1⟩ := hP.2.1
      obtain ⟨m2, hm2, e2⟩ := hP.2.2.1
      have g1 : V μ' z' ∈ G.carrier := by rw [e0]; exact hGb m0 (hbx m0 hm0) μ'
      have g2 : V ν' (z' + unit _ μ') ∈ G.carrier := by rw [e1]; exact hGb m1 (hbx m1 hm1) ν'
      have g3 : V μ' (z' + unit _ ν') ∈ G.carrier := by rw [e2]; exact hGb m2 (hbx m2 hm2) μ'
      have g4 : V ν' z' ∈ G.carrier := by rw [e0]; exact hGb m0 (hbx m0 hm0) ν'
      rw [gExt_plaq_eq V μ' ν' z' g1 g2 g3 g4, e0]
      refine near_plaq hG S hReg hU hα₀ hαε hRM5 hn _ hY ?_ μ' ν'
      rw [hspL]
      nlinarith [hnear m0 (hbx m0 hm0)]
    have hq := hQs (gExt G V) (gExt_isG G V).gauge hnn y (2 * α₀) (by positivity) (by linarith) hplaq false x i
    simp only [RelativeAverage.endW, Bool.false_eq_true, ↓reduceIte, LatticePaths.ofs_zero] at hq
    linarith [half_lt_self hr]
  · rw [Btil_zero_of_block hn2 V (up (hS S) S.mT S.k n w) x B
      (fun ρ z h1 h2 => hB0 ρ z (fun hb => hblk ⟨ρ, z, h1, h2, hb⟩))]
    exact G.zero_mem_lie

omit [NeZero N] in
include hG in
open Classical in
/-- **`eq:unit-pairs` at a regular background** (the `hGs` and `hpairs` of `unit_lattice_i_stageB`, L9): for `U`
regular with the constant `α₀ ≤ c₀` and `B` with values in `𝔤`, vanishing off `𝖻(𝒪)`, with `Q̃B = 0` on `𝖼(𝒪)`,
`re𝐆^{(2)}(B) ≥ 0` and `(γ' − K a)Σ_{𝖻(𝒪)} hs2 B ≤ 8(P_c/2 + re𝐆^{(2)}(B))` with `a = π√N(6h + 5)α₀`,
`γ' = 1/(30·2¹⁷L¹⁶)`, `K = 1024NC_err/30` (`pairs_sum`, with the gauges `pair_gauge_step` and `B̃ ∈ 𝔤`
`Btil_real_step`). The number `c₀` depends on `L` and `G` only. -/
theorem hpairs_step [NeZero N] (hGc : IsClosed G.mats) (h : ℕ) (hh1 : 1 ≤ h) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ (S : SeqDom), hS S = h → ∀ {U : Config N (SequenceAverages.N0 S)} {α₀ ε ε₂ : ℝ} {n : ℕ}
      {W : Set (Site (SequenceAverages.N0 S))},
      RetainedRegionalRegularAverages.RegionalPlaqAveragesAt G (hS S) ε →
      RetainedRegionalRegularAverages.RegionalAveragesAt G (hS S) ε₂ →
      RegularNear hG S n W U α₀ → 0 ≤ α₀ → α₀ ≤ ε → (S.L : ℝ) ^ 2 * α₀ ≤ ε₂ →
      4 * S.L ≤ S.R * S.L ^ S.mM → (5 : ℝ) * S.L ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
      n < S.k → 4 * hS S + 8 ≤ nn (hS S) S.mT S.k n → S.Ω (n + 2) = ∅ → α₀ ≤ c₀ →
      ∀ B : Form1 N (nn (hS S) S.mT S.k n), (∀ μ z, B μ z ∈ G.lie) →
      (∀ σ z, (σ, z) ∉ bO S n → B σ z = 0) →
      (∀ c ∈ cO S n, Qt (RetainedGauge.averaged S U n) (up (hS S) S.mT S.k n c.2) c.1 (hS S) B = 0) →
      0 ≤ (G2 S n (RetainedGauge.averaged S U n) B).re ∧
      (1 / (30 * (2 ^ 17 * ((2 * hS S + 1 : ℕ) : ℝ) ^ 16)) - 1024 * N * Cerr (hS S) / 30 *
          (Real.pi / 2 * (Real.sqrt N * (6 * hS S + 5) * (2 * α₀)))) *
          ∑ b ∈ Finset.univ.filter (· ∈ bO S n), hs2 (B b.1 b.2) ≤
        8 * (Pcirc S n (RetainedGauge.averaged S U n) B / 2 + (G2 S n (RetainedGauge.averaged S U n) B).re) := by
  obtain ⟨cB, hcB, hBt⟩ := Btil_real_step hG hGc h
  obtain ⟨rA, hrA, hpg⟩ := pair_gauge_step hG hGc
  set K₀ : ℝ := Real.sqrt N * (6 * h + 5) with hK₀
  have hK₀0 : 0 ≤ K₀ := by positivity
  set m : ℝ := min (min (1 / 512) (1 / (2 ^ 17 * h))) (min (1 / (1024 * Lr h)) 1) with hm
  have hh0 : (0 : ℝ) < h := by exact_mod_cast hh1
  have hm0 : 0 < m := by
    simp only [hm, lt_min_iff]
    exact ⟨⟨by norm_num, by positivity⟩, by unfold Lr; positivity, one_pos⟩
  refine ⟨min (min cB (rA / (2 * K₀ + 1))) (m / (Real.pi * K₀ + 1)), by positivity, ?_⟩
  intro S hSh U α₀ ε ε₂ n W hReg hReg2 hU hα₀ hαε hαε₂ hRM4 hRM5 hn hn8 hΩ2 hαc B hB hB0 hQ
  subst hSh
  have hαB : α₀ ≤ cB := hαc.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hαr : α₀ ≤ rA / (2 * K₀ + 1) := hαc.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hαm : α₀ ≤ m / (Real.pi * K₀ + 1) := hαc.trans (min_le_right _ _)
  have hr : Real.sqrt N * (6 * hS S + 5) * (2 * α₀) ≤ rA := by
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * K₀ + 1)).1 hαr
    rw [hK₀] at this; nlinarith
  set a : ℝ := Real.pi / 2 * (Real.sqrt N * (6 * hS S + 5) * (2 * α₀)) with ha
  have ha0 : 0 ≤ a := by positivity
  have ham : a ≤ m := by
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < Real.pi * K₀ + 1)).1 hαm
    have hpi := Real.pi_pos
    rw [ha]; rw [hK₀] at this; nlinarith
  have ha1 : a ≤ 1 / 512 := ham.trans ((min_le_left _ _).trans (min_le_left _ _))
  have ha2 : a ≤ 1 / (2 ^ 17 * hS S) := ham.trans ((min_le_left _ _).trans (min_le_right _ _))
  have ha3 : a ≤ 1 / (1024 * Lr (hS S)) := ham.trans ((min_le_right _ _).trans (min_le_left _ _))
  have ha4 : a ≤ 1 := ham.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hnn : 4 * hS S + 4 ≤ nn (hS S) S.mT S.k n := by omega
  have hreal := hBt S rfl hReg hReg2 hU hα₀ hαε hαε₂ hRM4 hRM5 hn hnn hαB B hB hB0
  have hpg' : ∀ c ∈ cO S n, ∃ (u : Site (nn (hS S) S.mT S.k n) → (Matrix (Fin N) (Fin N) ℂ)ˣ)
      (A : Form1 N (nn (hS S) S.mT S.k n)),
      (∀ z, ((u z : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) ∈ Matrix.unitaryGroup (Fin N) ℂ) ∧
      (∀ ρ w, InE (up (hS S) S.mT S.k n c.2) (hS S) c.1 w →
        InE (up (hS S) S.mT S.k n c.2) (hS S) c.1 (w + unit _ ρ) →
        (RetainedGauge.averaged S U n).gauge u ρ w = AverageHolo.moveC (RelativeAverage.oneC (N := N)) A ρ w) ∧
      ‖A‖ ≤ a := fun c hc => hpg S hReg hReg2 hU hα₀ hαε hαε₂ hRM4 hRM5 hn hn8 hr c hc
  choose! u A hu hg hA using hpg'
  have hsum := pairs_sum S hn (by omega) hn8 hΩ2 (RetainedGauge.averaged S U n) B hB0 hreal u A hu hg hA
    ha1 ha2 ha3 hQ
  have hGs : 0 ≤ (G2 S n (RetainedGauge.averaged S U n) B).re :=
    (Finset.sum_nonneg fun w _ => Finset.sum_nonneg fun x _ => hs2_nonneg _).trans
      (St_total S hn hΩ2 (RetainedGauge.averaged S U n) B hB0 hreal)
  exact ⟨hGs, hpairs_of_pairs_sum S (RetainedGauge.averaged S U n) B hB0 ha0 le_rfl ha4 hGs hsum⟩

/-- **`RD^*H₁μ = 0`** at the current `J = J(V)` (the gauge identity of `(F₁, H₁)`); in particular it is Hermitian
(the input `hRH` of `unit_lattice_i_stageB`). -/
lemma RsD_H1_zero (S : SeqDom) (ΩD : Set (Tor (ellT S.L S.mT))) (V : Config N (SequenceAverages.N0 S))
    (J : Form1 N (SequenceAverages.N0 S)) (hC : RetainedLandauCurrentClauses hG ΩD V J)
    (hJ : J = current (aC S) hG V) (μ : LBond S → Matrix (Fin N) (Fin N) ℂ) :
    SFBounds.RsD S hG (fun _ => True) logM V 1 (S.ef ⁻¹' ΩD) (Ds1L (aC S) V (dirichletH1 hG ΩD V J μ)) = 0 := by
  have hI := (hC hJ).2.2.2.1
  have hcomp : SFBounds.RsD S hG (fun _ => True) logM V 1 (S.ef ⁻¹' ΩD)
      (retainedLandauDs hG ΩD V (dirichletH1 hG ΩD V J μ)) = 0 :=
    congrArg (fun K : (LBond S → Matrix (Fin N) (Fin N) ℂ) →ₗ[ℂ] Form0 N (SequenceAverages.N0 S) => K μ) hI.2.2.2
  have hH : piF1 hG (S.ef ⁻¹' ΩD) (dirichletH1 hG ΩD V J μ) = dirichletH1 hG ΩD V J μ :=
    P_cinv (piF1_idem hG (S.ef ⁻¹' ΩD)) _
  change SFBounds.RsD S hG (fun _ => True) logM V 1 (S.ef ⁻¹' ΩD) (piF0 hG (S.ef ⁻¹' ΩD)
    ((Ds1L (aC S) V) (piF1 hG (S.ef ⁻¹' ΩD) (dirichletH1 hG ΩD V J μ)))) = 0 at hcomp
  rw [hH, retainedFluctuation_RsD_piF0 hG ΩD V] at hcomp
  exact hcomp

include hG in
/-- **`Q` is real at the background** (from the chart data at `X = 0`, `m_ch ≤ m_M`, `21L ≤ R`). -/
theorem Qreal_side (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL3 : 3 ≤ L) :
    ∃ a₃ : ℝ, ∃ m_ch : ℕ, 0 < a₃ ∧
    ∀ S : SeqDom, S.L = L → 10 * S.L ^ S.mM < S.L ^ S.mT → m_ch ≤ S.mM → 21 * S.L ≤ S.R →
      (∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) →
    ∀ ΩD : Set (Tor (ellT S.L S.mT)), S.IsWide ΩD →
      (∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R), WalkBridge.GridDirichlet S hM hR ΩD) →
    ∀ (U : Config N (SequenceAverages.N0 S)) (α₀ : ℝ), 0 ≤ α₀ →
      LatticeKappa.IsGField G U → S.toDomSeq.RegWide G S.mM U α₀ Set.univ →
      (S.L : ℝ) ^ S.mM * α₀ ≤ a₃ →
      ∀ A : Form1 N (SequenceAverages.N0 S), (∀ i x, A i x ∈ G.lie) →
        ∀ c, Qseq S (fun _ => True) logM U A c ∈ G.lie := by
  obtain ⟨m_ch, a_ch, ha_ch, hCh⟩ :=
    retainedFluctuation_chart_data_of_wide_regular G hGc hG hconn L hL3 (a_sf := 1) one_pos
  refine ⟨a_ch, m_ch, ha_ch, ?_⟩
  intro S hL h10 hmch h21 hn ΩD hW hD U α₀ hα₀ hUG hReg hsmall
  have hcov' : RegCovFieldOn S (SFBounds.nearD S (S.ef ⁻¹' ΩD)) U 0 0 :=
    ⟨fun _ _ _ _ _ _ => by simp, fun _ _ _ _ _ _ _ _ _ _ => by simp [Ad]⟩
  have hch := hCh S hL hmch h21 h10 hn ΩD hD hW U α₀ hα₀ hUG hReg 0 0 le_rfl
    (fun _ _ _ => GaugeGroup.lie_subset_lieC G.zero_mem_lie) hcov' (by simpa using hsmall)
  simp only [moveC_truncD_zero] at hch
  obtain ⟨-, -, -, -, -, hreal⟩ := hch
  exact (hreal hUG).2.1

include hG in
/-- `Q` is real at the background, through the reblock (`Qseq` is that of the reblock). -/
theorem Qreal_reblock (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL3 : 3 ≤ L) :
    ∃ a₃ : ℝ, ∃ m_ch : ℕ, 0 < a₃ ∧
    ∀ (S : SeqDom) (m : ℕ) (hm : m ≤ S.mM), S.L = L → 10 * S.L ^ m < S.L ^ S.mT → m_ch ≤ m →
      21 * S.L ≤ (retainedBaseReblock S m hm (retained_base_cells hm)).R →
      (∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) →
    ∀ ΩD : Set (Tor (ellT S.L S.mT)),
      (retainedBaseReblock S m hm (retained_base_cells hm)).IsWide ΩD →
      (∀ (hM : 12 ≤ S.L ^ m) (hR : 12 * S.L ≤ (retainedBaseReblock S m hm (retained_base_cells hm)).R),
        WalkBridge.GridDirichlet (retainedBaseReblock S m hm (retained_base_cells hm)) hM hR ΩD) →
    ∀ (U : Config N (SequenceAverages.N0 S)) (α₀ : ℝ), 0 ≤ α₀ →
      LatticeKappa.IsGField G U →
      (retainedBaseReblock S m hm (retained_base_cells hm)).toDomSeq.RegWide G m U α₀ Set.univ →
      (S.L : ℝ) ^ m * α₀ ≤ a₃ →
      ∀ A : Form1 N (SequenceAverages.N0 S), (∀ i x, A i x ∈ G.lie) →
        ∀ c, Qseq S (fun _ => True) logM U A c ∈ G.lie := by
  obtain ⟨a₃, m_ch, ha₃, hside⟩ := Qreal_side hG hGc hconn L hL3
  refine ⟨a₃, m_ch, ha₃, ?_⟩
  intro S m hm hL h10 hmch h21 hn ΩD hW hD U α₀ hα₀ hUG hReg hsmall A hA c
  exact hside (retainedBaseReblock S m hm (retained_base_cells hm)) hL h10 hmch h21 hn ΩD hW hD U α₀ hα₀ hUG
    hReg hsmall A hA c

include hG in
/-- **The averaging conditions `QGood1` at the layer bonds**, at the background (from the chart data at `X = 0`). -/
theorem Qgood_side (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL3 : 3 ≤ L) :
    ∃ a₃ : ℝ, ∃ m_ch : ℕ, 0 < a₃ ∧
    ∀ S : SeqDom, S.L = L → 10 * S.L ^ S.mM < S.L ^ S.mT → m_ch ≤ S.mM → 21 * S.L ≤ S.R →
      (∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) →
    ∀ ΩD : Set (Tor (ellT S.L S.mT)), S.IsWide ΩD →
      (∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R), WalkBridge.GridDirichlet S hM hR ΩD) →
    ∀ (U : Config N (SequenceAverages.N0 S)) (α₀ : ℝ), 0 ≤ α₀ →
      LatticeKappa.IsGField G U → S.toDomSeq.RegWide G S.mM U α₀ Set.univ →
      (S.L : ℝ) ^ S.mM * α₀ ≤ a₃ →
      ∀ c : LBond S, SFCov.QGood1 (hS S) S.mT S.k U c.scale c.1.2.2 (crd S c.scale c.1.2.1) := by
  obtain ⟨m_ch, a_ch, ha_ch, hCh⟩ :=
    retainedFluctuation_chart_data_of_wide_regular G hGc hG hconn L hL3 (a_sf := 1) one_pos
  refine ⟨a_ch, m_ch, ha_ch, ?_⟩
  intro S hL h10 hmch h21 hn ΩD hW hD U α₀ hα₀ hUG hReg hsmall
  have hcov' : RegCovFieldOn S (SFBounds.nearD S (S.ef ⁻¹' ΩD)) U 0 0 :=
    ⟨fun _ _ _ _ _ _ => by simp, fun _ _ _ _ _ _ _ _ _ _ => by simp [Ad]⟩
  have hch := hCh S hL hmch h21 h10 hn ΩD hD hW U α₀ hα₀ hUG hReg 0 0 le_rfl
    (fun _ _ _ => GaugeGroup.lie_subset_lieC G.zero_mem_lie) hcov' (by simpa using hsmall)
  simp only [moveC_truncD_zero] at hch
  exact hch.2.2.2.2.1

include hG in
/-- `QGood1` at the layer bonds through the reblock. -/
theorem Qgood_reblock (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL3 : 3 ≤ L) :
    ∃ a₃ : ℝ, ∃ m_ch : ℕ, 0 < a₃ ∧
    ∀ (S : SeqDom) (m : ℕ) (hm : m ≤ S.mM), S.L = L → 10 * S.L ^ m < S.L ^ S.mT → m_ch ≤ m →
      21 * S.L ≤ (retainedBaseReblock S m hm (retained_base_cells hm)).R →
      (∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) →
    ∀ ΩD : Set (Tor (ellT S.L S.mT)),
      (retainedBaseReblock S m hm (retained_base_cells hm)).IsWide ΩD →
      (∀ (hM : 12 ≤ S.L ^ m) (hR : 12 * S.L ≤ (retainedBaseReblock S m hm (retained_base_cells hm)).R),
        WalkBridge.GridDirichlet (retainedBaseReblock S m hm (retained_base_cells hm)) hM hR ΩD) →
    ∀ (U : Config N (SequenceAverages.N0 S)) (α₀ : ℝ), 0 ≤ α₀ →
      LatticeKappa.IsGField G U →
      (retainedBaseReblock S m hm (retained_base_cells hm)).toDomSeq.RegWide G m U α₀ Set.univ →
      (S.L : ℝ) ^ m * α₀ ≤ a₃ →
      ∀ c : LBond S, SFCov.QGood1 (hS S) S.mT S.k U c.scale c.1.2.2 (crd S c.scale c.1.2.1) := by
  obtain ⟨a₃, m_ch, ha₃, hside⟩ := Qgood_side hG hGc hconn L hL3
  refine ⟨a₃, m_ch, ha₃, ?_⟩
  intro S m hm hL h10 hmch h21 hn ΩD hW hD U α₀ hα₀ hUG hReg hsmall c
  exact hside (retainedBaseReblock S m hm (retained_base_cells hm)) hL h10 hmch h21 hn ΩD hW hD U α₀ hα₀ hUG
    hReg hsmall c

end RetainedUnit
end CoreLean

