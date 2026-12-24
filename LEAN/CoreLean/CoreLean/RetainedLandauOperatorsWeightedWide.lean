module

public import CoreLean.RetainedLandauOperatorsLayerWide
public import CoreLean.RetainedLandauOperatorsWeightedPair
public import CoreLean.RetainedLandauOperatorsUniformConstants
public import CoreLean.RetainedLandauOperatorsFullContraction
public import CoreLean.RetainedLandauOperatorsCurrentWide

@[expose] public section

/-! Common small-current constants and weighted operators on the globally regular wide class. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators PairConcrete
  CompressedInverse BlockFormDirichlet SFBounds SmallFieldBlocks Transports WalkBridge
  MultiscaleAverages BlockFormDirichlet.LayerBump
open scoped Matrix.Norms.L2Operator Classical

noncomputable section

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms[" S "]" => Form1 N (SequenceAverages.N0 S)
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
local notation "RM[" S "]" => ((SeqDom.R S * SeqDom.L S ^ SeqDom.mM S : ℕ) : ℝ)
local notation "spacing[" S "," p "]" => (a0 S * aB S p)
set_option quotPrecheck false in
local notation "block[" S "," p "]" =>
  Blk (SeqDom.toDomSeq S) ((SeqDom.toDomSeq S).sc (p : Bp S).1) p.1
set_option quotPrecheck false in
local notation "data[" S "," V "," J "," ΩD "]" =>
  (⟨fun _ => True, logM, V, J, 1, SeqDom.ef S ⁻¹' ΩD⟩ : Data S N)

-- Obtain the adjoint current bound from the first inverse before contracting the full correction.
/-- The physical uncorrected estimates and both corrected weighted
operator families share uniform constants on the manuscript-wide regime. -/
theorem retained_landau_weighted_pair_of_global_wide (S₀ : SeqDom) (G : GaugeGroup N)
    (hGc : IsClosed G.mats) (hG : G.LieInput) (hconn : IsConnected (G.carrier : Set Matˣ))
    {a_sf δ_base c_f : ℝ} (ha_sf : 0 < a_sf) (hδ_base : 0 < δ_base) (hc_f : 0 < c_f) :
    ∃ mW : ℕ, ∃ a r ρ θ ϱ B₀ B C BH CQ : ℝ,
      0 < a ∧ a ≤ a_sf ∧ 0 < r ∧ r ≤ δ_base ∧ 0 < ρ ∧ ρ ≤ r / 16 ∧
      0 < θ ∧ θ ≤ ρ / 2 ∧ 0 ≤ B₀ ∧ 0 ≤ B ∧ 0 < C ∧ 0 ≤ BH ∧ 0 ≤ CQ ∧
      max (8 * (S₀.L : ℝ)^2) (12 * θ⁻¹ * Real.log S₀.L) ≤ ϱ ∧
      ∀ β₀ ε : ℝ, 0 ≤ β₀ → β₀ < 1 → 0 < ε → ε ≤ 1 →
        ∃ Bβ B'₀ B'β : ℝ, 0 ≤ Bβ ∧ 0 ≤ B'₀ ∧ 0 ≤ B'β ∧
      ∀ S : SeqDom, S.L = S₀.L → mW ≤ S.mM → 21 * S.L ≤ S.R →
        10 * S.L ^ S.mM < S.L ^ S.mT → ϱ ≤ RM[S] →
        (∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) →
      ∀ ΩD : Set (Tor (ellT S.L S.mT)),
        (∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R), GridDirichlet S hM hR ΩD) →
        S.IsWide ΩD →
      ∀ (U : Config N (SequenceAverages.N0 S)) (α₀ : ℝ), 0 ≤ α₀ →
        LatticeKappa.IsGField G U → S.toDomSeq.RegWide G S.mM U α₀ Set.univ →
      ∀ (X J : Forms[S]) (α γ : ℝ), 0 ≤ α → 0 ≤ γ →
        (∀ i x, X i x ∈ G.lieC) → (∀ i x, J i x ∈ G.lieC) →
        RegCovFieldOn S Set.univ U X α →
        (∀ i x, vectorBlockSpacing S x ^ 3 * ‖J i x‖ ≤ γ) →
        (S.L : ℝ)^S.mM * α₀ + α + γ ≤ a →
      let V := AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) X)
      PhysicalPropagatorBounds hG ΩD U V r β₀ ε B₀ Bβ B'₀ B'β ∧
      RetainedLandauWeightedPairData hG ΩD V J ρ θ B C BH CQ ∧
      (∀ (A : Forms[S]) (q : ℕ × Site (SequenceAverages.N0 S) × Fin 4), q ∈ QB S →
        ‖Qat S V A q‖ ≤ 2 * (((S.L : ℝ)^q.1)^4)⁻¹ * ∑ b ∈ Bq S q.1 q.2.1 q.2.2, ‖A b.2 b.1‖) ∧
      RetainedLandauCurrentClauses hG ΩD V J := by
  obtain ⟨mP, aP, r, B₀, haP, haPsf, hr, hrBase, hB₀, _, hProp⟩ :=
    retained_propagators_of_wide_regular S₀ G hGc hG hconn
      (Cn := 1) (B_base := 0) le_rfl ha_sf hδ_base
  obtain ⟨mL, aL, ρ, θ, ϱL, C, η, haL, hρ, hρr, hθ, hθρ, hC, hη, hϱL, hLayer⟩ :=
    retained_landau_layer_inverse_of_global_wide_pair S₀ G hGc hG hconn hr hc_f
  obtain ⟨aQ, haQ, hRows⟩ := Qat_row_bound_of_wide_regular G hGc hconn S₀.L S₀.three_le_L
  obtain ⟨aΔ, K, haΔ, hK, hFull⟩ := retained_landau_full_contraction_of_wide_regular
    G hGc hG hconn S₀.L S₀.three_le_L
  obtain ⟨aW, haW, hTransports⟩ := Wf_analyticAt_and_good_of_wide_regular
    G hGc hconn S₀.L S₀.three_le_L
  obtain ⟨mCurrent, aCurrent, haCurrent, hCurrentClauses⟩ :=
    retained_landau_current_of_wide_regular S₀ G hGc hG hconn
  obtain ⟨bβ, hbβ, hMix⟩ := hProp (1 / 2) (by norm_num) (by norm_num)
  obtain ⟨b'₀, b'β, hb'₀, hb'β, hPhysical⟩ := hMix (1 / 4) (by norm_num) (by norm_num)
  let c := S₀.toContSeq.c1 1 (r / 4)
  let cθ := S₀.toContSeq.c1 1 (θ / 2)
  let B := (S₀.L : ℝ) ^ (4 : ℝ) * B₀ * c
  let c₁ := 8 * Real.exp ((θ / 2) * (S₀.L + 2)) * cθ
  let H := C * c₁ * (Real.sqrt N * (8 * 2 * averagingWeightLoss S₀ 0 * (2 * B)))
  let Aπ := retainedLandauFirstOrderMajorant S₀.L ρ 2 B₀ bβ b'₀ c
  let AP := retainedLandauGaugeValueMajorant S₀.L ρ B 2
  let AT := retainedLandauGaugeGreenMajorant S₀.L ρ B 2 bβ b'₀ c
  let A₂ := 48 * (N : ℝ) * K * averagingWeightLoss S₀ ρ ^ 2 * H
  let A₁ := Aπ + AT * (Real.sqrt N * A₂ * AP)
  let CQ := A₂ * AP
  let BH := 2 * B * (24 * (N : ℝ) * 2 * averagingWeightLoss S₀ ρ) * (C * c₁ * Real.sqrt N)
  let q := min (1 / 2) (η / (2 * B + 1))
  let aAux := min (1 / (32 * (S₀.L : ℝ))) (min 1 (q / (A₁ + 1)))
  let a := min aP (min aL (min aQ (min aΔ (min aW (min aCurrent aAux)))))
  let ϱ := max ϱL (max (8 * (S₀.L : ℝ)^2)
    (max (64 * Real.log S₀.L / r) (max (Real.log S₀.L) (S₀.toContSeq.r1 1 (r / 4)))))
  have hL : (0 : ℝ) < S₀.L := by exact_mod_cast S₀.Lpos
  have hc : 0 ≤ c := by dsimp only [c, Summation.ContSeq.c1]; positivity
  have hcθ : 0 ≤ cθ := by dsimp only [cθ, Summation.ContSeq.c1]; positivity
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hc₁ : 0 ≤ c₁ := by dsimp only [c₁]; positivity
  have hH : 0 ≤ H := by dsimp only [H, averagingWeightLoss]; positivity
  have hAπ : 0 ≤ Aπ := by dsimp only [Aπ, retainedLandauFirstOrderMajorant]; positivity
  have hAP : 0 ≤ AP := by dsimp only [AP, retainedLandauGaugeValueMajorant]; positivity
  have hAT : 0 ≤ AT := by dsimp only [AT, retainedLandauGaugeGreenMajorant]; positivity
  have hA₂ : 0 ≤ A₂ := by dsimp only [A₂, averagingWeightLoss]; positivity
  have hA₁ : 0 ≤ A₁ := by dsimp only [A₁]; positivity
  have hq : 0 < q := lt_min (by norm_num) (by positivity)
  have haAux : 0 < aAux := lt_min (by positivity) (lt_min one_pos (by positivity))
  have ha : 0 < a := lt_min haP (lt_min haL (lt_min haQ (lt_min haΔ (lt_min haW (lt_min haCurrent haAux)))))
  have hqη : 2 * q * B ≤ η := by
    have h := (le_div_iff₀ (show 0 < 2 * B + 1 by positivity)).mp (min_le_right (1 / 2) (η / (2 * B + 1)))
    nlinarith only [h, hq.le]
  have hϱ : max (8 * (S₀.L : ℝ)^2) (12 * θ⁻¹ * Real.log S₀.L) ≤ ϱ := by
    exact max_le (le_trans (le_max_left _ _) (le_max_right _ _))
      ((le_max_right _ _).trans (hϱL.trans (le_max_left _ _)))
  refine ⟨max mP (max mL mCurrent), a, r, ρ, θ, ϱ, B₀, 2 * B, C, BH, CQ, ha,
    (min_le_left _ _).trans haPsf, hr, hrBase, hρ, hρr, hθ, hθρ, hB₀, by positivity, hC,
    by dsimp only [BH, averagingWeightLoss]; positivity, mul_nonneg hA₂ hAP, hϱ, ?_⟩
  intro β₀ ε hβ₀ hβ₀' hε hε'
  obtain ⟨Bβ, hBβ, hAnyMix⟩ := hProp β₀ hβ₀ hβ₀'
  obtain ⟨B'₀, B'β, hB'₀, hB'β, hAny⟩ := hAnyMix ε hε hε'
  refine ⟨Bβ, B'₀, B'β, hBβ, hB'₀, hB'β, ?_⟩
  intro S hSL hm hR hTor hRM hn ΩD hGrid hWide U α₀ hα₀ hU hReg X J α γ hα hγ hXc hJ hX hJw hSmall V
  obtain ⟨hWideFine, hMargin⟩ := retained_landau_wide_domain_conditions ΩD hWide
  have hReg₀ := retained_landau_regWide_restrict ΩD U α₀ hReg
  have hRegX : RegCovFieldOn S (nearD S (S.ef ⁻¹' ΩD)) U X α :=
    ⟨fun j i x _ => hX.value j i x trivial, fun j i k x _ _ => hX.difference j i k x trivial trivial⟩
  have hα₀α := (le_add_of_nonneg_right hγ).trans hSmall
  have hαa := (le_add_of_nonneg_left (by positivity : 0 ≤ (S.L : ℝ)^S.mM * α₀)).trans hα₀α
  have hγa := (le_add_of_nonneg_left (by positivity : 0 ≤ (S.L : ℝ)^S.mM * α₀ + α)).trans hSmall
  obtain ⟨haP_le, hAL, hAQ, hAΔ, hAW, hACurrent, ha32, haOne, haq⟩ :
      a ≤ aP ∧ a ≤ aL ∧ a ≤ aQ ∧ a ≤ aΔ ∧ a ≤ aW ∧ a ≤ aCurrent ∧
      a ≤ 1 / (32 * (S₀.L : ℝ)) ∧ a ≤ 1 ∧ a ≤ q / (A₁ + 1) := by
    have := le_refl a
    simpa only [a, aAux, le_min_iff] using this
  have hαs : 32 * (S.L : ℝ) * α ≤ 1 := by
    have h := (le_div_iff₀ (show 0 < 32 * (S₀.L : ℝ) by positivity)).mp (hαa.trans ha32)
    rw [hSL]
    nlinarith only [h]
  have hα₁ : α ≤ 1 := hαa.trans haOne
  have hγ₁ : γ ≤ 1 := hγa.trans haOne
  have hγq : A₁ * γ ≤ q := by
    have h := (le_div_iff₀ (show 0 < A₁ + 1 by positivity)).mp (hγa.trans haq)
    nlinarith only [h, hγ]
  have hScale : 4 * Real.log S.L ≤ ((r / 2) / 8) * RM[S] := by
    have hDiv : 64 * Real.log S₀.L / r ≤ RM[S] :=
      (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hRM))
    have h := (div_le_iff₀ hr).mp hDiv
    rw [show Real.log S.L = Real.log S₀.L by rw [hSL]]
    nlinarith only [h]
  have hE : Real.log S.L / RM[S] ≤ 1 := by
    rw [show Real.log S.L = Real.log S₀.L by rw [hSL], div_le_one S.RMS_pos]
    exact (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hRM)))
  have hRM₈ : 8 * (S.L : ℝ)^2 ≤ RM[S] := by
    rw [show 8 * (S.L : ℝ)^2 = 8 * (S₀.L : ℝ)^2 by rw [hSL]]
    exact ((le_max_left _ _).trans (le_max_right _ _)).trans hRM
  have hRM₁₈ : 18 * (S.L : ℝ) ≤ RM[S] := by
    have hL3 : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
    nlinarith only [hRM₈, hL3, mul_nonneg (show 0 ≤ (S.L : ℝ) by positivity) (sub_nonneg.mpr hL3)]
  have hcEq (t : ℝ) : S.toContSeq.c1 1 t = S₀.toContSeq.c1 1 t := by
    simp only [Summation.ContSeq.c1, SeqDom.toContSeq, hSL]
  have hrEq : S.toContSeq.r1 1 (r / 4) = S₀.toContSeq.r1 1 (r / 4) := by
    simp only [Summation.ContSeq.r1, SeqDom.toContSeq, hSL]
  have hSumBase : S.toContSeq.r1 1 (r / 4) ≤ RM[S] := by
    rw [hrEq]
    exact (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hRM)))
  have hSum₄ (y : Bp S) : (∑ p : Bp S, Real.exp (-(r / 4 * dB S y p))) ≤ c := by
    change _ ≤ S₀.toContSeq.c1 1 (r / 4)
    rw [← hcEq]
    exact sum_dB_le S (by positivity) hSumBase y
  have hSum (y : Bp S) :
      (∑ p : Bp S, Real.exp (-((r / 2 - 2 * ((r / 2) / 8)) * dB S y p))) ≤ c :=
    (Finset.sum_le_sum fun p _ => Real.exp_le_exp.mpr (neg_le_neg
      (mul_le_mul_of_nonneg_right (by linarith) (dB_nonneg S y p)))).trans (hSum₄ y)
  have hSum' (y : Bp S) : (∑ p : Bp S, Real.exp (-((r - 2 * (r / 8)) * dB S y p))) ≤ c :=
    (Finset.sum_le_sum fun p _ => Real.exp_le_exp.mpr (neg_le_neg
      (mul_le_mul_of_nonneg_right (by linarith) (dB_nonneg S y p)))).trans (hSum₄ y)
  have hRef := hPhysical S hSL ((le_max_left _ _).trans hm) hR hTor ΩD hGrid hWideFine U α₀ hα₀ hU hReg₀
    X (fun i x _ => hXc i x) α hα hRegX (hα₀α.trans haP_le)
  -- The reference bounds are stated at the moved field; we record them at its name `V`.
  have hRefB : PhysicalPropagatorBounds hG ΩD U V r (1 / 2) (1 / 4) B₀ bβ b'₀ b'β := hRef.bounds
  have hRefI : RetainedPropagatorInvertible hG ΩD V := hRef.invertible
  refine ⟨(hAny S hSL ((le_max_left _ _).trans hm) hR hTor ΩD hGrid hWideFine U α₀ hα₀ hU hReg₀
    X (fun i x _ => hXc i x) α hα hRegX (hα₀α.trans haP_le)).bounds, ?_⟩
  have hV := (hTransports S hSL hR hn hWideFine U α₀ hα₀ hU hReg₀ X (fun i x _ => hXc i x)
    α hα hRegX (hα₀α.trans hAW)).1
  have hTrans := retained_landau_vector_transports_at_regular_move hWideFine
    (by linarith [show (0 : ℝ) ≤ S.L by positivity, hRM₁₈]) U hU X hα hαs hRegX
  have hRow := hRows S hSL hR hn hWideFine U α₀ hα₀ hU hReg₀ X (fun i x _ => hXc i x)
    α hα hRegX (hα₀α.trans hAQ)
  have hJw' (p : Bp S) (i : Fin 4) (x : Site (SequenceAverages.N0 S)) (hx : x ∈ block[S,p]) :
      spacing[S,p] ^ 3 * ‖J i x‖ ≤ γ := by
    have hh := hJw i x
    unfold vectorBlockSpacing at hh
    rwa [← sc_bc S.toDomSeq x, bc_of_mem_blk S.toDomSeq p.2 hx] at hh
  -- The cited lemmata state these operators with literal data; we write them out in the same form.
  have hBase (σ : ℝ) (hσ : 0 ≤ σ) (hσρ : σ ≤ ρ) (p : Bp S) (A : Forms[S]) (M : ℝ) (hM : 0 ≤ M)
      (hA : ∀ i x, fineAveragingWeight S σ 3 p x * ‖A i x‖ ≤ M) :
      dirichletWeightedFieldNorm V σ p (GsD S hG (fun _ => True) logM V 1 (S.ef ⁻¹' ΩD) (aC_ne S) A) ≤
        B * M := by
    have h := retained_landau_reference_green_weighted hG hRefB hσ
      (hσρ.trans (hρr.trans (by linarith)))
      (hScale.trans (mul_le_mul_of_nonneg_right (by linarith) S.RMS_pos.le))
      hB₀ hSum' p A M hM hA
    simpa only [hSL, B] using h
  have hπ (σ : ℝ) (hσ : 0 ≤ σ) (hσρ : σ ≤ ρ) (p : Bp S) (A : Forms[S])
      (hA : piF1 hG (S.ef ⁻¹' ΩD) A = A) :
      dirichletWeightedFieldNorm V σ p
          (GsD S hG (fun _ => True) logM V 1 (S.ef ⁻¹' ΩD) (aC_ne S) (dirichletDeltaPi S hG data[S,V,J,ΩD] A)) ≤
        q * dirichletWeightedFieldNorm V σ p A := by
    have h := retained_dirichlet_first_order_contraction hG hRefB hRefI hr.le
      hσ (hσρ.trans (hρr.trans_eq (by ring))) hScale hSum hRM₈ hTrans (by norm_num) hB₀ hbβ hb'₀
      (by norm_num) (by norm_num) (by norm_num) hWideFine hU X hα hαs hRegX rfl J hγ hV hJ p hJw' A hA
    have hCoeff := dirichletFirstOrderCoefficient_le_landau_majorant S hσρ hα hα₁
      (by norm_num : (0 : ℝ) ≤ 2) hB₀ hbβ hb'₀ hc hE
    rw [hSL] at hCoeff
    have hAπγ : Aπ * γ ≤ q := by
      have he : Aπ ≤ A₁ :=
        le_add_of_nonneg_right
          (mul_nonneg hAT (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hA₂) hAP))
      exact (mul_le_mul_of_nonneg_right he hγ).trans hγq
    exact h.trans (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hCoeff hγ).trans hAπγ)
      (dirichletWeightedFieldNorm_nonneg V σ p A))
  have hInvπ (σ : ℝ) (hσ : 0 ≤ σ) (hσρ : σ ≤ ρ) (p : Bp S) :=
    retained_landau_inverse_and_series hG hRefI (dirichletDeltaPi S hG data[S,V,J,ΩD]) p hσ
      hq.le (min_le_left _ _) (hπ σ hσ hσρ p) (hBase σ hσ hσρ p)
  obtain ⟨hLayerSum, hLayer⟩ := hLayer S hSL (((le_max_left _ _).trans (le_max_right _ _)).trans hm) hR hTor
    ((le_max_left _ _).trans hRM) hn ΩD hGrid hWide U α₀ hα₀ hU hReg X α hα
    (fun i x _ => hXc i x) hRegX (hα₀α.trans hAL)
  have hDiff : 2 * q * B ≤ η := by
    have h := (le_div_iff₀ (show 0 < 2 * B + 1 by positivity)).mp (min_le_right (1 / 2) (η / (2 * B + 1)))
    nlinarith only [h, hq.le]
  have hLπ := hLayer (dirichletGpi S hG data[S,V,J,ΩD]) fun p A M hM hA =>
    (((hInvπ ρ hρ.le le_rfl p).2.2 A M hM hA).2).trans (mul_le_mul_of_nonneg_right hDiff hM)
  let p₀ : Bp S := ⟨bc S.toDomSeq 0, bc_mem_detB S 0⟩
  have hCurrent : ∀ b, b.ac ^ 3 * ‖dirichletHpiTransposeCurrent hG ΩD V J b‖ ≤ H * γ := by
    have hWeightJ (i : Fin 4) (x : Site (SequenceAverages.N0 S)) :
        fineAveragingWeight S 0 3 p₀ x * ‖J i x‖ ≤ γ := by
      simpa only [fineAveragingWeight, zero_mul, Real.exp_zero, one_mul, Real.rpow_ofNat] using hJw i x
    have hGJ : dirichletWeightedFieldNorm V 0 p₀ (dirichletGpi S hG data[S,V,J,ΩD] J) ≤ 2 * B * γ :=
      ((hInvπ 0 le_rfl hρ.le p₀).2.2 J γ hγ hWeightJ).1
    have hVal (i : Fin 4) (x : Site (SequenceAverages.N0 S)) :
        fineAveragingWeight S 0 1 p₀ x * ‖dirichletGpi S hG data[S,V,J,ΩD] J i x‖ ≤ 2 * B * γ := by
      let p : Bp S := ⟨bc S.toDomSeq x, bc_mem_detB S x⟩
      have hx : x ∈ block[S,p] := mem_blk_bc S x
      rw [fineAveragingWeight_eq_of_mem_block hx 0 1 p₀, Real.rpow_one]
      exact ((dirichletWeightedFieldNorm_le_iff V 0 p₀ (dirichletGpi S hG data[S,V,J,ΩD] J)).mp
        hGJ).1 p i x hx
    have h := dirichletHpiTransposeCurrent_le hG ΩD V J p₀ hθ hC.le (by positivity : 0 ≤ 2 * B)
      (by norm_num : (0 : ℝ) ≤ 2) hγ hRM₁₈ hLayerSum hRow
      hRefI.1 hRefI.2.1 (hInvπ ρ hρ.le le_rfl p₀).1 hLπ.1 hLπ.2 hVal
    intro b
    refine (h b).trans_eq ?_
    rw [hcEq, hSL]
    dsimp only [H, c₁, averagingWeightLoss, cθ]
    rw [hSL]
    ring
  have hFullBound (σ : ℝ) (hσ : 0 ≤ σ) (hσρ : σ ≤ ρ) :=
    hFull S hSL hR hn hWideFine U α₀ hα₀ hU hReg₀ X (fun i x _ => hXc i x)
      α hα hαs hRegX (hα₀α.trans hAΔ) hRefB hRefI hr.le hσ
      (hσρ.trans (hρr.trans_eq (by ring))) hScale hSum hRM₈ hTrans (by norm_num)
      hB₀ hbβ hb'₀ (by norm_num) (by norm_num) (by norm_num) J hγ (mul_nonneg hH hγ) hV hJ hJw' hCurrent
  have hCombined (σ : ℝ) (hσ : 0 ≤ σ) (hσρ : σ ≤ ρ) (p : Bp S) (A : Forms[S])
      (hA : piF1 hG (S.ef ⁻¹' ΩD) A = A) :
      dirichletWeightedFieldNorm V σ p (GsD S hG (fun _ => True) logM V 1 (S.ef ⁻¹' ΩD) (aC_ne S)
          ((dirichletDeltaPi S hG data[S,V,J,ΩD] + dirichletDelta2pi hG ΩD V J) A)) ≤
        q * dirichletWeightedFieldNorm V σ p A := by
    have h := (hFullBound σ hσ hσρ p A hA).1
    have hCoeff := dirichletG1ContractionCoefficient_le_landau_majorant S N hσρ hα hα₁
      (by norm_num : (0 : ℝ) ≤ 2) hB₀ hbβ hb'₀ hc hK hγ (mul_nonneg hH hγ) hH le_rfl hE
    rw [hSL] at hCoeff
    have hh : _ ≤ q := (hCoeff.trans_eq (by dsimp only [A₁, Aπ, AP, AT, A₂, B, averagingWeightLoss]; rw [hSL])).trans hγq
    -- The bound `h` is stated at the moved field itself.
    dsimp only [V]
    exact h.trans (mul_le_mul_of_nonneg_right hh (dirichletWeightedFieldNorm_nonneg _ σ p A))
  have hQuad (σ : ℝ) (hσ : 0 ≤ σ) (hσρ : σ ≤ ρ) (p : Bp S) (A : Forms[S])
      (hA : piF1 hG (S.ef ⁻¹' ΩD) A = A) (i : Fin 4) (x : Site (SequenceAverages.N0 S)) :
      fineAveragingWeight S σ 3 p x * ‖dirichletDelta2 hG ΩD V J (dirichletPcal hG data[S,V,J,ΩD] A) i x‖ ≤
        CQ * dirichletWeightedFieldNorm V σ p A := by
    refine ((hFullBound σ hσ hσρ p A hA).2 i x).trans (mul_le_mul_of_nonneg_right ?_
      (dirichletWeightedFieldNorm_nonneg V σ p A))
    have hE' := hE
    rw [hSL] at hE'
    have hγH := mul_le_of_le_one_right hH hγ₁
    dsimp only [CQ, A₂, AP, B, retainedLandauGaugeValueMajorant, averagingWeightLoss]
    rw [hSL]
    have hL₀ : (0 : ℝ) ≤ S₀.L := hL.le
    have hk : 0 ≤ 48 * (N : ℝ) * K := mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hK
    have hb : 0 ≤ (S₀.L : ℝ) ^ (4 : ℝ) * B₀ * c :=
      mul_nonneg (mul_nonneg (Real.rpow_nonneg hL₀ 4) hB₀) hc
    have hm : 0 ≤ (S₀.L : ℝ) ^ (4 : ℝ) * B₀ * c * (1 + (S₀.L : ℝ) ^ (4 : ℝ) * B₀ * c) :=
      mul_nonneg hb (by linarith only [hb])
    have hL₂ : 0 ≤ 4 * 2 * (S₀.L : ℝ) ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
    refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (mul_nonneg (pow_nonneg hL₀ 3) (Real.exp_pos _).le)
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_right hσρ (by linarith only [hL₀]))) (pow_nonneg hL₀ 3)) 2) hk)
        hγH (mul_nonneg hH hγ) (mul_nonneg hk (sq_nonneg _)))
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_right (by linarith only [hE', hσρ]) (by linarith only [hL₀])))
        hL₂) hm))
      (add_nonneg zero_le_one (mul_nonneg hm (mul_nonneg hL₂ (Real.exp_pos _).le)))
      (mul_nonneg (mul_nonneg hk (sq_nonneg _)) hH)
  have hw := retained_landau_weighted_pair_of_contractions hG J hRefI hρ.le hθ (by linarith)
    (by norm_num : (0 : ℝ) ≤ 2) hB hC.le hq.le (min_le_left _ _) hDiff
    hq.le (min_le_left _ _) hDiff hRM₁₈ hLayerSum hRow hBase
    (fun σ hσ hσρ p A hA => ⟨hπ σ hσ hσρ p A hA, hCombined σ hσ hσρ p A hA⟩) hQuad hLayer
  have hw' : RetainedLandauWeightedPairData hG ΩD V J ρ θ (2 * B) C BH CQ := by
    simpa only [hcEq, hSL, BH, c₁, cθ, averagingWeightLoss] using hw
  -- The current clauses are stated at the moved field itself.
  have hwV := hw'
  have hπV := hπ ρ hρ.le le_rfl p₀
  have hCombinedV := hCombined ρ hρ.le le_rfl p₀
  dsimp only [V] at hwV hπV hCombinedV
  have hCurrentWide := hCurrentClauses S hSL (((le_max_right _ _).trans (le_max_right _ _)).trans hm)
    hR hTor hn ΩD hGrid hWideFine U α₀ hα₀ hU hReg₀ X α hα hRegX (fun i x _ => hXc i x)
    (hα₀α.trans hACurrent) J p₀ ρ q q hq.le (min_le_left _ _) hq.le (min_le_left _ _)
    hwV.units hwV.firstUnit hwV.fullUnit hwV.firstLayer.1 hwV.fullLayer.1 hπV hCombinedV
  exact ⟨hw', hRow, hCurrentWide.2⟩

end

end CoreLean.WalkLocal
