module

public import CoreLean.US15f7

@[expose] public section

/-! # `lem:unit-second-entry` with the thresholds of the numbers before the constants of the inverse

`UnitSecondEntryStatementT''`, `unit_second_entry_T''`: `UnitSecondEntryStatementT'` with the thresholds
`c⁰_cube, c⁰_E, c⁰_Γ, a⁰_w, δ_D` chosen before the constants `C^U_inv, θ_U, γ_r` of the inverse of `x + Γ_S(𝐔, 0)`
(they do not depend on them; the thresholds on `m_M` do, through `θ_U`). This order is needed by `thm:unit-lattice`(v),
where `C^U_inv, θ_U, γ_r` come from `lem:unit-inverse-walks` at a `c_cube ≤ c⁰_cube`. The proof is that of
`unit_second_entry_T'` with the introduction of `C^U_inv, θ_U, γ_r` moved. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies


open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SFBounds BlockFormDirichlet WalkBridge PartitionUnity
  SequenceOperators CompressedInverse RetainedUnit ConcretePairing MultiscaleAverages RetainedGauge SmallFieldBlocks
  PairConcrete SmallFieldDecay

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ


open Classical in
def UnitSecondEntryStatementT'' (G : GaugeGroup N) (hG : G.LieInput) : Prop :=
  ∀ R₀ : SeqDom, 28 ≤ R₀.L → ∀ β : ℝ, 0 < β → β < 1 →
  ∃ (cc₀ cE₀ cG₀ aw₀ δD : ℝ), 0 < cc₀ ∧ 0 < cE₀ ∧ 0 < cG₀ ∧ 0 < aw₀ ∧ 0 < δD ∧
  ∀ (CinvU θU γr : ℝ), 0 ≤ CinvU → 0 < θU → 0 < γr →
  ∃ (m₀ e₀ mw : ℕ) (Mst γb : ℝ),
  let RX := 50 * R₀.L
  let RW := 200 * R₀.L
  ∀ (ccube cE cGam cGam' aw : ℝ), 0 < ccube → ccube ≤ cc₀ → 0 < cE → cE ≤ cE₀ → 0 < cGam → cGam ≤ cG₀ →
    0 < cGam' → cGam' ≤ cGam → 0 < aw → aw ≤ aw₀ →
  let δI := min δD θU / 2 ^ 24
  ∀ mM : ℕ, ∃ (CI γU : ℝ), 0 ≤ CI ∧ 0 < γU ∧
  ∀ γ : ℝ, 0 < γ → γ ≤ γU →
  ∀ {rM : ℝ} (S : SeqDom) (n : ℕ), S.L = R₀.L → n < S.k → 27 ≤ S.R →
  ∀ (mw' : ℕ) (hmw : mw' ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw'),
  (walkSeq S n mw' hmw hC).mM = mM →
  ∀ (hM : 12 ≤ (walkSeq S n mw' hmw hC).L ^ (walkSeq S n mw' hmw hC).mM)
    (hR : 12 * (walkSeq S n mw' hmw hC).L ≤ (walkSeq S n mw' hmw hC).R) {e m' : ℕ}
    (hme : m' + 1 ≤ e) (heM : e + 1 ≤ (walkSeq S n mw' hmw hC).mM),
    WalkSetting R₀ m₀ e₀ mw Mst (walkSeq S n mw' hmw hC) e m' →
    27 * ((20 + 2 * RW) * (walkSeq S n mw' hmw hC).L) ≤ (walkSeq S n mw' hmw hC).R →
  ∀ {ΩD : Set (Tor (ellT (walkSeq S n mw' hmw hC).L (walkSeq S n mw' hmw hC).mT))} (hD : GridDirichlet (walkSeq S n mw' hmw hC) hM hR ΩD) [Fact (S.IsWide ΩD)],
  ∀ Sb : Set (Fin 4 × Site (nn (hS S) S.mT S.k n)), Sb ⊆ bStarO S n →
  USEAt mw' hmw hC hG hD hme heM RW RX (two_le_200L R₀) (by show 50 * R₀.L ≤ 200 * R₀.L; omega)
    ccube cE cGam cGam' γ β aw rM γr CinvU θU CI δI Sb γb


open Classical in
/-- **`lem:unit-second-entry`** (core l. 10780) on a wide Dirichlet domain `Ω_D`. -/
theorem unit_second_entry_T'' {G : GaugeGroup N} (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) : UnitSecondEntryStatementT'' G hG := by
  intro R₀ h28 β hβ0 hβ1
  have hN : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have hL1' : 1 < R₀.L := by omega
  have hL3 : 3 ≤ R₀.L := by omega
  have hL0 : (0 : ℝ) < R₀.L := by exact_mod_cast (by omega : 0 < R₀.L)
  have hh₀ : 1 ≤ SequenceAverages.hS R₀ := by unfold SequenceAverages.hS; omega
  have hLh : R₀.L = 2 * hS R₀ + 1 := L_eq R₀
  have h28' : 28 ≤ 2 * hS R₀ + 1 := by omega
  have hRW : 2 ≤ 200 * R₀.L := by omega
  -- the lemmata of the proof
  obtain ⟨m₁, e₁, mw₁, aw₁, cw₁, Bsf, Bw, δsf, haw₁, hcw₁, hBsf, hBsfBw, hδsf, hWS⟩ :=
    walk_structure_T G hGc hG hconn R₀ h28 β hβ0 hβ1 2 two_le_two_nat
  have hBw : 0 ≤ Bw := hBsf.le.trans hBsfBw
  obtain ⟨m₂, e₂, mw₂, aw₂, cv, δL, haw₂, hcv, hδL, hLW⟩ :=
    landau_walks_T' G hGc hG hconn R₀ h28 β hβ0 hβ1 (200 * R₀.L) hRW
  obtain ⟨δ₁, hδ₁def⟩ : ∃ δ : ℝ, δ = min (δsf / 2 ^ 15) δL := ⟨_, rfl⟩
  have hδ₁ : 0 < δ₁ := hδ₁def ▸ lt_min (by positivity) hδL
  obtain ⟨m₃, e₃, mw₃, Mst₃, cL, cwL, Clf, hcL, -, hClf, hLU⟩ := local_units hG hGc hconn R₀ h28 β hβ0 hβ1 δ₁ hδ₁
  obtain ⟨m₄, -, a₄, ha₄, hFW⟩ := frame_walk_data G hGc hG hconn R₀.L hL3
  obtain ⟨cC2, KC2, hcC2, hKC2, hC2⟩ := c2Small_of G hGc (SequenceAverages.hS R₀) hh₀
  obtain ⟨cq, hcq, hQG⟩ := WalkLocalTransports.qgood1_small G hGc (SequenceAverages.hS R₀) hh₀
  obtain ⟨a₅, ha₅, hQ5⟩ := hQ_of_walkConfig hG hGc hconn R₀.L hL3
  obtain ⟨m₆, e₆, mw₆, awV, cV, δv, hawV, hcV, hδv, hVW⟩ :=
    vertex_walks_T G hGc hG hconn R₀ h28 β hβ0 hβ1 (200 * R₀.L) hRW
  obtain ⟨m₇, e₇, mw₇, aws, cs, Bw0, Bw'', Cw, δS, haws, hcs, -, hBw'', hCw, hδS, hSWE⟩ :=
    scalar_walk_expansion_T G hGc hG hconn R₀ h28 β hβ0 hβ1
  obtain ⟨m₈, e₈, mw₈, awP, cP, CP, δP, hawP, hcP, hδP, hPW⟩ :=
    projection_walks_T G hGc hG hconn R₀ h28 β hβ0 hβ1 (200 * R₀.L) hRW
  obtain ⟨m₉, e₉, mw₉, awD, cD, δd, hawD, hcD, hδd, hDW⟩ :=
    divergence_walks_T' G hGc hG hconn R₀ h28 β hβ0 hβ1 (200 * R₀.L) hRW
  obtain ⟨m₁₀, e₁₀, mw₁₀, -, -, awU, hawU, hVU⟩ := vector_unit_at_config R₀ G hGc hG hconn
  obtain ⟨m₁₁, mw₁₁, awg, hawg, hgoodS⟩ := good_config G hGc hG hconn (hS R₀) hh₀ R₀.L hL3
  obtain ⟨cU, CbU, hcU, hCbU, hFU⟩ := termCU_family G hGc hN (hS R₀) hh₀ h28'
  obtain ⟨cT, CbT, hcT, hCbT, hFT⟩ := termCT_family G hGc hN (hS R₀) hh₀ h28'
  obtain ⟨cJ, Cq, K, hcJ, hCq, hK, hJU⟩ := jterm_unit_inputs G hGc hN (hS R₀) hh₀ h28'
  -- `c⁰_cube` and `a⁰_w`
  have hL6 : (0 : ℝ) < (R₀.L : ℝ) ^ 6 := by positivity
  obtain ⟨cF, hcFdef⟩ : ∃ c : ℝ, c = min (1 / (864 * (R₀.L : ℝ) ^ 6)) (a₄ / (486 * (R₀.L : ℝ) ^ 6)) := ⟨_, rfl⟩
  have hcF : 0 < cF := hcFdef ▸ lt_min (by positivity) (by positivity)
  obtain ⟨cc₀, hcc₀def⟩ : ∃ c : ℝ, c = min (min (min cw₁ cv) (min cL cF)) (min (min cV cs) (min cP cD)) := ⟨_, rfl⟩
  have hcc₀ : 0 < cc₀ := hcc₀def ▸ lt_min (lt_min (lt_min hcw₁ hcv) (lt_min hcL hcF))
    (lt_min (lt_min hcV hcs) (lt_min hcP hcD))
  have hc1 : cc₀ ≤ cw₁ := hcc₀def ▸ (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hc2 : cc₀ ≤ cv := hcc₀def ▸ (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hc3 : cc₀ ≤ cL := hcc₀def ▸ (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hcFc : cc₀ ≤ cF := hcc₀def ▸ (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hcV₀ : cc₀ ≤ cV := hcc₀def ▸ (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hcs₀ : cc₀ ≤ cs := hcc₀def ▸ (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hcP₀ : cc₀ ≤ cP := hcc₀def ▸ (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hcD₀ : cc₀ ≤ cD := hcc₀def ▸ (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have h864 : 864 * (R₀.L : ℝ) ^ 6 * cc₀ ≤ 1 := by
    have h := hcFc.trans (hcFdef ▸ min_le_left _ _ : cF ≤ 1 / (864 * (R₀.L : ℝ) ^ 6))
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  have h486 : 486 * (R₀.L : ℝ) ^ 6 * cc₀ ≤ a₄ := by
    have h := hcFc.trans (hcFdef ▸ min_le_right _ _ : cF ≤ a₄ / (486 * (R₀.L : ℝ) ^ 6))
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  obtain ⟨aw₀, haw₀def⟩ : ∃ a : ℝ, a = min (min (min aw₁ aw₂) (min a₅ awV))
      (min (min aws awP) (min awD (min awU awg))) := ⟨_, rfl⟩
  have haw₀ : 0 < aw₀ := haw₀def ▸ lt_min (lt_min (lt_min haw₁ haw₂) (lt_min ha₅ hawV))
    (lt_min (lt_min haws hawP) (lt_min hawD (lt_min hawU hawg)))
  have ha1 : aw₀ ≤ aw₁ := haw₀def ▸ (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have ha2 : aw₀ ≤ aw₂ := haw₀def ▸ (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have ha5 : aw₀ ≤ a₅ := haw₀def ▸ (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have haV : aw₀ ≤ awV := haw₀def ▸ (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have has : aw₀ ≤ aws := haw₀def ▸ (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have haP : aw₀ ≤ awP := haw₀def ▸ (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have haD : aw₀ ≤ awD := haw₀def ▸ (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have haU : aw₀ ≤ awU := haw₀def ▸ (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))
  have hag : aw₀ ≤ awg := haw₀def ▸ (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _)))
  -- `lem:block-inverse-walks` at `(c⁰_cube, a⁰_w)`
  obtain ⟨δs, hδs, hBIW⟩ := block_inverse_walks_T3 hG hGc hconn R₀ h28 β hβ0 hβ1 cc₀ hcc₀ aw₀ haw₀
  obtain ⟨δ₀, hδ₀def⟩ : ∃ δ : ℝ, δ = min δ₁ δs := ⟨_, rfl⟩
  have hδ₀ : 0 < δ₀ := hδ₀def ▸ lt_min hδ₁ hδs
  obtain ⟨m₅, e₅, mw₅, Mst₅, cEB, γb, θΓ, Cent, hcEB, hγb, hδ₀1, hθΓ, hθΓδ, hCent, hB⟩ :=
    hBIW δ₀ hδ₀ (hδ₀def ▸ min_le_right _ _)
  obtain ⟨cE₀, hcE₀def⟩ : ∃ c : ℝ, c = min cEB (min cC2 cq) := ⟨_, rfl⟩
  have hcE₀ : 0 < cE₀ := hcE₀def ▸ lt_min hcEB (lt_min hcC2 hcq)
  have hcE1 : cE₀ ≤ cEB := hcE₀def ▸ min_le_left _ _
  have hcE2 : cE₀ ≤ cC2 := hcE₀def ▸ (min_le_right _ _).trans (min_le_left _ _)
  have hcE3 : cE₀ ≤ cq := hcE₀def ▸ (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨cG₀, hcG₀def⟩ : ∃ c : ℝ, c = min cT (min cU cJ) := ⟨_, rfl⟩
  have hcG₀ : 0 < cG₀ := hcG₀def ▸ lt_min hcT (lt_min hcU hcJ)
  have hcGT : cG₀ ≤ cT := hcG₀def ▸ min_le_left _ _
  have hcGU : cG₀ ≤ cU := hcG₀def ▸ (min_le_right _ _).trans (min_le_left _ _)
  have hcGJ : cG₀ ≤ cJ := hcG₀def ▸ (min_le_right _ _).trans (min_le_right _ _)
  -- the rates
  have hδQ : δ₀ ≤ δ₁ := hδ₀def ▸ min_le_left _ _
  have hδL' : δ₀ ≤ δL := hδQ.trans (hδ₁def ▸ min_le_right _ _)
  have hδG : δ₀ / 4 ≤ δsf / 2 ^ 17 := by
    have h : δ₀ ≤ δsf / 2 ^ 15 := hδQ.trans (hδ₁def ▸ min_le_left _ _)
    calc δ₀ / 4 ≤ δsf / 2 ^ 15 / 4 := div_le_div_of_nonneg_right h (by norm_num)
      _ = δsf / 2 ^ 17 := by ring
  have hθδ : θΓ ≤ 2 * δ₀ := by linarith
  obtain ⟨δD, hδDdef⟩ : ∃ δ : ℝ, δ = min (θΓ / 8) (δ₀ / 2 ^ 18 / 4) := ⟨_, rfl⟩
  have hδD : 0 < δD := hδDdef ▸ lt_min (by positivity) (by positivity)
  obtain ⟨δu, hδudef⟩ : ∃ δ : ℝ, δ = min (min (min (δD / 2 ^ 6) (δ₀ / 8)) (min (δL / 2 ^ 16) (δ₁ / 8)))
      (min (min (δv / 2 ^ 9 / 2) (δS / 2 / 32)) (min (δP / 2 ^ 6 / 32) (δd / 2 ^ 10 / 2))) := ⟨_, rfl⟩
  have hδu : 0 < δu := hδudef ▸ lt_min (lt_min (lt_min (by positivity) (by positivity))
    (lt_min (by positivity) (by positivity))) (lt_min (lt_min (by positivity) (by positivity))
      (lt_min (by positivity) (by positivity)))
  have hu1 : δu ≤ δD / 2 ^ 6 := hδudef ▸ (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hu2 : δu ≤ δ₀ / 8 := hδudef ▸ (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hu3 : δu ≤ δL / 2 ^ 16 := hδudef ▸ (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hu4 : δu ≤ δ₁ / 8 := hδudef ▸ (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hu5 : δu ≤ δv / 2 ^ 9 / 2 := hδudef ▸ (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hu6 : δu ≤ δS / 2 / 32 := hδudef ▸ (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hu7 : δu ≤ δP / 2 ^ 6 / 32 := hδudef ▸ (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hu8 : δu ≤ δd / 2 ^ 10 / 2 := hδudef ▸ (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  -- the constant of `Y` and the numbers of the thresholds of BIW4
  have hN2R : 0 ≤ countN2 R₀.L (200 * R₀.L) := by unfold countN2; positivity
  have hNDR : 0 ≤ countND (200 * R₀.L) := by unfold countND; positivity
  obtain ⟨CY, hCYdef⟩ : ∃ c : ℝ, c = (R₀.toContSeq).c1 (1 / 4) (δ₀ / 8) * (R₀.toContSeq).c1 (1 / 4) (δ₀ / 4) *
      R₀.L * countN2 R₀.L (200 * R₀.L) ^ 2 * Clf ^ 2 * (2 * Bw) := ⟨_, rfl⟩
  have hCY : 0 ≤ CY := by
    rw [hCYdef]
    have := c1_nonnegS R₀ (1 / 4) (δ₀ / 8)
    have := c1_nonnegS R₀ (1 / 4) (δ₀ / 4)
    have h2 : 0 ≤ 2 * Bw := by linarith
    positivity
  obtain ⟨K1, hK1def⟩ : ∃ c : ℝ, c = 4 * (R₀.toContSeq).c1 (1 / 2) (δ₀ / 16 / 2) * (Real.sqrt N *
      ((R₀.L : ℝ) ^ 7 * (countND (200 * R₀.L) * CY))) := ⟨_, rfl⟩
  have hK1 : 0 ≤ K1 := by
    rw [hK1def]
    have := c1_nonnegS R₀ (1 / 2) (δ₀ / 16 / 2)
    positivity
  obtain ⟨A, hAdef⟩ : ∃ c : ℝ, c = (R₀.toContSeq).c1 (1 / 2) (θΓ / 4) * countN2 R₀.L (200 * R₀.L) *
      (8 * (R₀.toContSeq).c1 (1 / 4) θΓ * (R₀.L : ℝ) ^ (2 : ℤ).natAbs * countN2 R₀.L (200 * R₀.L) * (8 * Cent) *
        (CY + (1 + Real.sqrt N) * γb * (R₀.L : ℝ) ^ 2) * (Cpu R₀.L * (R₀.L : ℝ) ^ 2) * R₀.L) := ⟨_, rfl⟩
  have hA : 0 ≤ A := by
    rw [hAdef]
    have := c1_nonnegS R₀ (1 / 2) (θΓ / 4)
    have := c1_nonnegS R₀ (1 / 4) θΓ
    have hCpu : 0 ≤ Cpu R₀.L := by have := three_le_Cpu R₀.L; linarith
    positivity
  -- the thresholds on `m_M`
  obtain ⟨n0, hn0⟩ := largeFor_thr R₀ hL1' hδ₀
  obtain ⟨nΓ, hnΓ⟩ := largeFor_thr R₀ hL1' hθΓ
  obtain ⟨nD, hnD⟩ := largeFor_thr R₀ hL1' hδD
  obtain ⟨n38, hn38⟩ := mM_thr R₀ hL1' ((R₀.toContSeq).r1 (3 / 8) (dsf0 R₀))
  obtain ⟨nM3, hnM3⟩ := mM_thr R₀ hL1' Mst₃
  obtain ⟨nM5, hnM5⟩ := mM_thr R₀ hL1' Mst₅
  obtain ⟨nBs, hnBs⟩ := mM_thr R₀ hL1' (16 * K1 / (δ₀ * γb))
  obtain ⟨nBp, hnBp⟩ := mM_thr R₀ hL1' (36 * A / δ₀)
  obtain ⟨nCw, hnCw⟩ := mM_thr R₀ hL1' (2 * ((5 : ℝ) ^ 4 + 3 ^ 4 + (2 * (R₀.L : ℝ) + 3) ^ 4) * Cw)
  obtain ⟨nu, hnu⟩ := largeFor_thr R₀ hL1' (by positivity : (0 : ℝ) < 32 * δu)
  obtain ⟨nD', hnD'⟩ := largeFor_thr R₀ hL1' (δ := min (θΓ / 8) (2 ^ 14 * δu / 2 ^ 18 / 4))
    (lt_min (by positivity) (by positivity))
  obtain ⟨n0', hn0'⟩ := largeFor_thr R₀ hL1' (by positivity : (0 : ℝ) < 2 ^ 14 * δu)
  refine ⟨cc₀, cE₀, cG₀, aw₀, δu, hcc₀, hcE₀, hcG₀, haw₀, hδu, ?_⟩
  intro CinvU θU γr hCinvU hθU hγr
  obtain ⟨n3, hn3⟩ := largeFor_thr R₀ hL1'
    (δ := min (min (θΓ / 8) (2 ^ 14 * δu / 2 ^ 18 / 4) / 2 ^ 4 / 4 / 2 / 2) (θU / 8))
    (lt_min (by positivity) (by positivity))
  refine ⟨m₁ + m₂ + m₃ + m₄ + m₅ + m₆ + m₇ + m₈ + m₉ + m₁₀ + m₁₁, e₁ + e₂ + e₃ + e₅ + e₆ + e₇ + e₈ + e₉ + e₁₀,
    mw₁ + mw₂ + mw₃ + mw₅ + mw₆ + mw₇ + mw₈ + mw₉ + mw₁₀ + mw₁₁ + 3 + n0 + nΓ + nD + n38 + nM3 + nM5 + nBs + nBp +
      nCw + nu + nD' + n0' + n3, 0, γb, ?_⟩
  intro RX RW ccube cE cGam cGam' aw hccube hcc hcE0 hcE hcGam0 hcGam hcGam'0 hcGam' haw0 haw δI mM
  exact use_after_mM (hG := hG) (R₀ := R₀) (h28 := h28) (β := β) (hβ0 := hβ0) (hβ1 := hβ1) (CinvU := CinvU) (θU := θU) (γr := γr)
    (hCinvU := hCinvU) (hθU := hθU) (hγr := hγr) (hL0 := hL0) (hRW := hRW) (hN2R := hN2R) (hCbU := hCbU)
    (hCbT := hCbT) (hBw := hBw) (hWS := hWS) (hLW := hLW) (hClf := hClf) (hLU := hLU) (hFW := hFW)
    (hKC2 := hKC2) (hC2 := hC2) (hQG := hQG) (hQ5 := hQ5) (hVW := hVW) (hBw'' := hBw'') (hSWE := hSWE)
    (hPW := hPW) (hDW := hDW) (hVU := hVU) (hgoodS := hgoodS) (hFU := hFU) (hFT := hFT) (hCq := hCq)
    (hK := hK) (hJU := hJU) (hc1 := hc1) (hc2 := hc2) (hc3 := hc3) (hcV₀ := hcV₀) (hcs₀ := hcs₀)
    (hcP₀ := hcP₀) (hcD₀ := hcD₀) (h864 := h864) (h486 := h486) (ha1 := ha1) (ha2 := ha2) (ha5 := ha5)
    (haV := haV) (has := has) (haP := haP) (haD := haD) (haU := haU) (hag := hag) (hδ₀ := hδ₀) (hγb := hγb)
    (hδ₀1 := hδ₀1) (hθΓ := hθΓ) (hCent := hCent) (hB := hB) (hcE1 := hcE1) (hcE2 := hcE2) (hcE3 := hcE3)
    (hcGT := hcGT) (hcGU := hcGU) (hcGJ := hcGJ) (hδQ := hδQ) (hδL' := hδL') (hδG := hδG) (hθδ := hθδ)
    (hδDdef := hδDdef) (hδu := hδu) (hu1 := hu1) (hu2 := hu2) (hu3 := hu3) (hu4 := hu4) (hu5 := hu5)
    (hu6 := hu6) (hu7 := hu7) (hu8 := hu8) (hCYdef := hCYdef) (hK1 := hK1) (hK1def := hK1def) (hA := hA)
    (hAdef := hAdef) (hn0 := hn0) (hnΓ := hnΓ) (hnD := hnD) (hn38 := hn38) (hnM3 := hnM3) (hnM5 := hnM5)
    (hnBs := hnBs) (hnBp := hnBp) (hnCw := hnCw) (hnu := hnu) (hnD' := hnD') (hn0' := hn0') (hn3 := hn3)
    (ccube := ccube) (cE := cE) (cGam := cGam) (cGam' := cGam') (aw := aw) (hcc := hcc) (hcE := hcE)
    (hcGam := hcGam) (haw := haw) (mM := mM)

end WalkFamilies
end CoreLean

end
