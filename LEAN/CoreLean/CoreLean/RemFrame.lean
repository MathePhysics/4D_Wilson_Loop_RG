module

public import CoreLean.UnitFormHolo

@[expose] public section

/-! # The configuration `Mⁿ(P(p))` near a bond is a move of a gauge field

`lem:remainder-local`(ii) (the gauge-fixing terms at the quadruple): at a holomorphic family `P(p)` of configurations
which at `p₀` is `e^{iB}U₀` with `SmallWith` at the scale `n` on a set `Q` containing the box of a bond `c`, near `p₀`
`Mⁿ(P(p)) = e^{iX(p)}W` on the bonds of `B¹(c)`, with `W = Mⁿ(U_g)` (extended by `id`) a gauge field whose plaquettes
in `Δ'_c` are at most `α'` and `X` holomorphic, `𝔤^c`-valued and at most `ξ` at `p₀` on `Δ'_c`, where `α' + ξ` is as small
as we please (`ulf_decomp`, `ulf_plaq`, `ulf_lieC`, `Mpow_analyticAt_active`; the construction of
`moved_bond_analytic_small`).
* `moved_frame_small`. -/

open scoped Matrix.Norms.L2Operator
open Filter Topology

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages MultiscaleAverages LatticePaths RelativeAverage RegularAverages
  AxialStraightLattice RetainedGauge AxialReference

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **Near `p₀`, `Mⁿ(P(p))` is `e^{iX(p)}W` on the bonds of `B¹(c)`**, with `W` a gauge field of plaquettes at most
`α'` in `Δ'_c` and `X` holomorphic with `X(p₀)` `𝔤^c`-valued and at most `ξ` on `Δ'_c`, `α' + ξ ≤ ε`. -/
theorem moved_frame_small [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hN : 1 ≤ N) (h : ℕ)
    (hh : 1 ≤ h) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ (S : SeqDom), hS S = h → (∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) →
      ∀ {n : ℕ}, n ≤ S.k → ∀ {Q : Set (Site (SequenceAverages.N0 S))} {U0 : Config N (SequenceAverages.N0 S)}
        {B : Form1 N (SequenceAverages.N0 S)} {α α₁ : ℝ}, 0 ≤ α → 0 ≤ α₁ → α + α₁ < c →
      SmallWith G S n Q U0 B α α₁ →
      ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (P : E → Config N (SequenceAverages.N0 S)) (p₀ : E),
      (∀ μ z, AnalyticAt ℂ (fun p => ((P p μ z : GLN) : Mat)) p₀) →
      (∀ μ x, x ∈ Q → x + unit _ μ ∈ Q → P p₀ μ x = AverageHolo.moveC U0 B μ x) →
      ∀ (y : Site (nn (hS S) S.mT S.k n)) (μ : Fin 4), (⋃ z ∈ DeltaP y (hS S), blockN S n z) ⊆ Q →
      ∃ (W : Config N (nn (hS S) S.mT S.k n)) (X : E → Form1 N (nn (hS S) S.mT S.k n)) (α' ξ : ℝ),
        LatticeKappa.IsGField G W ∧ 0 ≤ α' ∧ 0 ≤ ξ ∧ α' + ξ ≤ ε ∧
        (∀ μ' ν' z, z ∈ DeltaP y (hS S) → z + unit _ μ' ∈ DeltaP y (hS S) → z + unit _ ν' ∈ DeltaP y (hS S) →
          z + unit _ μ' + unit _ ν' ∈ DeltaP y (hS S) → hs (((plaq W μ' ν' z : GLN) : Mat) - 1) ≤ α') ∧
        (∀ ν z, z ∈ DeltaP y (hS S) → z + unit _ ν ∈ DeltaP y (hS S) → X p₀ ν z ∈ G.lieC ∧ ‖X p₀ ν z‖ ≤ ξ) ∧
        AnalyticAt ℂ X p₀ ∧
        (∀ᶠ p in 𝓝 p₀, ∀ ν z, BondBc y (hS S) μ ν z →
          Vq (hS S) S.mT S.k (P p) n ν z = AverageHolo.moveC W (X p) ν z) := by
  obtain ⟨cq, hcq, hQG⟩ := WalkLocalTransports.qgood1_small G hGc h hh
  obtain ⟨c₁, C, hc₁, hC, hDec⟩ := ulf_decomp G hGc hN h hh
  obtain ⟨cp, hcp, hPl⟩ := ulf_plaq G hGc hN h hh
  obtain ⟨cl, hcl, hLie⟩ := ulf_lieC G hGc hN h hh
  set K : ℝ := ((2 * h + 1 : ℕ) : ℝ) ^ 2 with hK
  have hK0 : 0 < K := by positivity
  set m : ℝ := min c₁ (min cp (min cl (min (ε / (20 + C)) (1 / (2 * (C + 1)))))) with hm
  have hm0 : 0 < m := lt_min hc₁ (lt_min hcp (lt_min hcl (lt_min (by positivity) (by positivity))))
  refine ⟨min (min cq (1 / 512)) (m / K), lt_min (lt_min hcq (by norm_num)) (by positivity), ?_⟩
  intro S hSh hlev n hn Q U0 B α α₁ hα hα₁ hsm hSW E _ _ P p₀ hP hPQ y μ hbox
  subst hSh
  have hLK : (S.L : ℝ) ^ 2 = K := by rw [hK, L_eq S]
  have hcq' : α + α₁ ≤ cq := hsm.le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have h512 : α ≤ 1 / 512 := by
    have := hsm.le.trans ((min_le_left _ _).trans (min_le_right _ _)); linarith
  have hKs : K * (α + α₁) < m := by
    have := hsm.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ hK0] at this; linarith
  set α' : ℝ := (S.L : ℝ) ^ 2 * α with hα'd
  set α₁' : ℝ := (S.L : ℝ) ^ 2 * α₁ with hα₁'d
  have hs' : α' + α₁' = K * (α + α₁) := by rw [hα'd, hα₁'d, hLK]; ring
  have hα' : 0 ≤ α' := by positivity
  have hα₁' : 0 ≤ α₁' := by positivity
  have hsm1 : α' + α₁' < c₁ := by rw [hs']; exact hKs.trans_le (min_le_left _ _)
  have hsm2 : α' + α₁' < cp := by
    rw [hs']; exact hKs.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hsm3 : α' + α₁' < cl := by
    rw [hs']; exact hKs.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have r3 : m ≤ min (ε / (20 + C)) (1 / (2 * (C + 1))) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hsm4 : α' + α₁' ≤ ε / (20 + C) := by
    rw [hs']; exact hKs.le.trans (r3.trans (min_le_left _ _))
  have hsm5 : α' + α₁' ≤ 1 / (2 * (C + 1)) := by
    rw [hs']; exact hKs.le.trans (r3.trans (min_le_right _ _))
  have hCa : C * α₁' ≤ 1 / 2 := by
    have h2 : (α' + α₁') * (2 * (C + 1)) ≤ 1 := (le_div_iff₀ (by positivity)).1 hsm5
    calc C * α₁' ≤ (C + 1) * (α' + α₁') :=
          mul_le_mul (by linarith only []) (by linarith only [hα']) hα₁' (by linarith only [hC])
      _ = (α' + α₁') * (2 * (C + 1)) / 2 := by ring
      _ ≤ 1 / 2 := by linarith only [h2]
  obtain ⟨Ug, hUg, hUgQ⟩ := WalkLocalTransports.smallWith_gField hSW
  have hPW := WalkLocalTransports.plaqWith_of_small G (n := n) (Nat.le_succ n) hSW hα hα₁ h512 hUgQ
  have hPg : ∀ κ x, x ∈ Q → x + unit _ κ ∈ Q → P p₀ κ x = AverageHolo.moveC Ug B κ x := fun κ x h1 h2 => by
    rw [hPQ κ x h1 h2]
    simp only [AverageHolo.moveC, hUgQ κ x h1 h2]
  have hblk : ∀ z ∈ DeltaP y (hS S), blockN S n z ⊆ Q := fun z hz w hw => hbox (Set.mem_biUnion hz hw)
  have hbb : ∀ ν z, BondBc y (hS S) μ ν z → blockN S n z ⊆ Q ∧ blockN S n (z + unit _ ν) ⊆ Q := fun ν z hz =>
    ⟨hblk z (inBc_deltaP hz.1), hblk _ (inBc_deltaP hz.2)⟩
  -- the frame `W = Mⁿ(U_g)`, a gauge field where it is `G`-valued
  set W : Config N (nn (hS S) S.mT S.k n) := gExt G (Vq (hS S) S.mT S.k Ug n) with hWd
  set X0 : Form1 N (nn (hS S) S.mT S.k n) := ulfX S n Ug B with hX0d
  have hdec : ∀ ν z, blockN S n z ⊆ Q → blockN S n (z + unit _ ν) ⊆ Q →
      Vq (hS S) S.mT S.k (P p₀) n ν z = expU (Complex.I • X0 ν z) * W ν z ∧
      ‖X0 ν z‖ ≤ C * α₁' ∧ X0 ν z ∈ G.lieC ∧ Vq (hS S) S.mT S.k Ug n ν z ∈ G.carrier := by
    intro ν z h1 h2
    obtain ⟨e, hb, hV0⟩ := hDec S rfl n hn Q Ug hUg B α' α₁' hα' hα₁' hsm1 hPW ν z h1 h2
    have hG : Vq (hS S) S.mT S.k Ug n ν z ∈ G.carrier := by
      rw [hV0]; exact SFBounds.VBchain_mem _ _ _ G hGc _ hUg n ν z
    have hloc : Vq (hS S) S.mT S.k (P p₀) n ν z = Vq (hS S) S.mT S.k (AverageHolo.moveC Ug B) n ν z :=
      WalkFamilies.Vq_local_blocks S hn hlev hPg h1 h2
    refine ⟨?_, hb, hLie S rfl n hn Q Ug hUg B α' α₁' hα' hα₁' hsm3 hPW ν z h1 h2, hG⟩
    rw [hloc, e, hWd, gExt_eq hG]
  have hXs : ∀ ν z, blockN S n z ⊆ Q → blockN S n (z + unit _ ν) ⊆ Q →
      ‖Complex.I • X0 ν z‖ < Real.log 2 := fun ν z h1 h2 => by
    rw [CoreLean.norm_I_smul]
    linarith [(hdec ν z h1 h2).2.1, Real.log_two_gt_d9]
  have hratio : ∀ ν z, blockN S n z ⊆ Q → blockN S n (z + unit _ ν) ⊆ Q →
      ((Vq (hS S) S.mT S.k (P p₀) n ν z : GLN) : Mat) * (((W ν z)⁻¹ : GLN) : Mat) =
        NormedSpace.exp (Complex.I • X0 ν z) := fun ν z h1 h2 => by
    rw [← Units.val_mul, (hdec ν z h1 h2).1, mul_assoc, mul_inv_cancel, mul_one, expU_val]
  -- `Mⁿ(P(p))` is analytic at `p₀` at the bonds whose blocks lie in `Q`
  have hVan : ∀ ν z, blockN S n z ⊆ Q → blockN S n (z + unit _ ν) ⊆ Q →
      AnalyticAt ℂ (fun p => ((Vq (hS S) S.mT S.k (P p) n ν z : GLN) : Mat)) p₀ := fun ν z h1 h2 =>
    SFAnalytic.Mpow_analyticAt_active P hP (fun l _ => hlev l) n hn ν z
      (hQG S rfl hlev n hn hα hα₁ hcq' (Nat.le_succ n) hSW (P p₀) hPQ ν z h1 h2)
  -- the exponent `X(p) = (1/i)Log(Mⁿ(P(p))W⁻¹)` on the bonds of `B¹(c)`
  set Xp : E → Form1 N (nn (hS S) S.mT S.k n) := fun p => restrictC y (hS S) μ (fun ν z =>
    (1 / Complex.I : ℂ) • LogM (((Vq (hS S) S.mT S.k (P p) n ν z : GLN) : Mat) * (((W ν z)⁻¹ : GLN) : Mat)))
    with hXpd
  have hXpb : ∀ p ν z, BondBc y (hS S) μ ν z → Xp p ν z =
      (1 / Complex.I : ℂ) • LogM (((Vq (hS S) S.mT S.k (P p) n ν z : GLN) : Mat) * (((W ν z)⁻¹ : GLN) : Mat)) :=
    fun p ν z hz => by rw [hXpd]; exact restrictC_of_bond hz _
  have hXpn : ∀ p ν z, ¬ BondBc y (hS S) μ ν z → Xp p ν z = 0 :=
    fun p ν z hz => by rw [hXpd]; exact restrictC_of_not_bond hz _
  have hXp0 : ∀ ν z, BondBc y (hS S) μ ν z → Xp p₀ ν z = X0 ν z := fun ν z hz => by
    rw [hXpb p₀ ν z hz, hratio ν z (hbb ν z hz).1 (hbb ν z hz).2, LogM_exp (hXs ν z (hbb ν z hz).1 (hbb ν z hz).2),
      smul_smul, one_div, inv_mul_cancel₀ Complex.I_ne_zero, one_smul]
  have hXan : AnalyticAt ℂ Xp p₀ := by
    refine analyticAt_pi_iff.2 fun ν => analyticAt_pi_iff.2 fun z => ?_
    by_cases hz : BondBc y (hS S) μ ν z
    · have hF : AnalyticAt ℂ (fun p => ((Vq (hS S) S.mT S.k (P p) n ν z : GLN) : Mat) *
          (((W ν z)⁻¹ : GLN) : Mat)) p₀ := (hVan ν z (hbb ν z hz).1 (hbb ν z hz).2).mul analyticAt_const
      have hlog : AnalyticAt ℂ (LogM (N := N)) (((Vq (hS S) S.mT S.k (P p₀) n ν z : GLN) : Mat) *
          (((W ν z)⁻¹ : GLN) : Mat)) := by
        refine analyticOnNhd_LogM _ ?_
        rw [Set.mem_ofPred_eq, hratio ν z (hbb ν z hz).1 (hbb ν z hz).2]
        exact norm_exp_sub_one_lt_one (hXs ν z (hbb ν z hz).1 (hbb ν z hz).2)
      refine ((hlog.comp_of_eq hF rfl).fun_const_smul (c := (1 / Complex.I : ℂ))).congr
        (Filter.Eventually.of_forall fun p => ?_)
      exact (hXpb p ν z hz).symm
    · refine (analyticAt_const (v := (0 : Mat))).congr (Filter.Eventually.of_forall fun p => ?_)
      exact (hXpn p ν z hz).symm
  -- near `p₀`, `Mⁿ(P(p)) = e^{iX(p)}W` on the bonds of `B¹(c)`
  have hev : ∀ᶠ p in 𝓝 p₀, ∀ ν z, BondBc y (hS S) μ ν z →
      Vq (hS S) S.mT S.k (P p) n ν z = AverageHolo.moveC W (Xp p) ν z := by
    refine Filter.eventually_all.2 fun ν => Filter.eventually_all.2 fun z => ?_
    by_cases hz : BondBc y (hS S) μ ν z
    · have hc : ContinuousAt (fun p => ‖((Vq (hS S) S.mT S.k (P p) n ν z : GLN) : Mat) *
          (((W ν z)⁻¹ : GLN) : Mat) - 1‖) p₀ :=
        (((hVan ν z (hbb ν z hz).1 (hbb ν z hz).2).continuousAt.mul continuousAt_const).sub
          continuousAt_const).norm
      have h0 : ‖((Vq (hS S) S.mT S.k (P p₀) n ν z : GLN) : Mat) * (((W ν z)⁻¹ : GLN) : Mat) - 1‖ < 1 := by
        rw [hratio ν z (hbb ν z hz).1 (hbb ν z hz).2]
        exact norm_exp_sub_one_lt_one (hXs ν z (hbb ν z hz).1 (hbb ν z hz).2)
      filter_upwards [hc.eventually_lt continuousAt_const h0] with p hp _
      apply Units.ext
      show ((Vq (hS S) S.mT S.k (P p) n ν z : GLN) : Mat) =
        ((expU (Complex.I • Xp p ν z) * W ν z : GLN) : Mat)
      rw [Units.val_mul, expU_val, hXpb p ν z hz, smul_smul, mul_one_div_cancel Complex.I_ne_zero, one_smul,
        exp_LogM hp, mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]
    · exact Filter.Eventually.of_forall fun p h' => absurd h' hz
  -- the hypotheses of `lem:unit-maps` at `(W, X(p₀))`
  have hplaq : ∀ μ' ν' z, z ∈ DeltaP y (hS S) → z + unit _ μ' ∈ DeltaP y (hS S) →
      z + unit _ ν' ∈ DeltaP y (hS S) → z + unit _ μ' + unit _ ν' ∈ DeltaP y (hS S) →
      hs (((plaq W μ' ν' z : GLN) : Mat) - 1) ≤ 20 * α' := by
    intro μ' ν' z h0 h1 h2 h3
    have e3 : z + unit _ ν' + unit _ μ' = z + unit _ μ' + unit _ ν' := add_right_comm _ _ _
    have g1 := (hdec μ' z (hblk _ h0) (hblk _ h1)).2.2.2
    have g2 := (hdec ν' (z + unit _ μ') (hblk _ h1) (hblk _ h3)).2.2.2
    have g3 := (hdec μ' (z + unit _ ν') (hblk _ h2) (by rw [e3]; exact hblk _ h3)).2.2.2
    have g4 := (hdec ν' z (hblk _ h0) (hblk _ h2)).2.2.2
    rw [hWd, gExt_plaq_eq _ μ' ν' z g1 g2 g3 g4]
    exact hPl S rfl n hn Q Ug hUg B α' α₁' hα' hα₁' hsm2 hPW μ' ν' z (hblk _ h0) (hblk _ h1) (hblk _ h2)
      (hblk _ h3)
  have hXh : ∀ ν z, z ∈ DeltaP y (hS S) → z + unit _ ν ∈ DeltaP y (hS S) →
      Xp p₀ ν z ∈ G.lieC ∧ ‖Xp p₀ ν z‖ ≤ C * α₁' := by
    intro ν z h1 h2
    by_cases hz : BondBc y (hS S) μ ν z
    · rw [hXp0 ν z hz]
      exact ⟨(hdec ν z (hblk _ h1) (hblk _ h2)).2.2.1, (hdec ν z (hblk _ h1) (hblk _ h2)).2.1⟩
    · rw [hXpn p₀ ν z hz, norm_zero]
      exact ⟨(GaugeGroup.mem_lieCSubmodule (GaugeGroup.lieInput_of_isClosed hGc)).1 (zero_mem _), by positivity⟩

  -- `20α' + Cα₁' ≤ ε`
  have hsum : 20 * α' + C * α₁' ≤ ε := by
    have h1 : (α' + α₁') * (20 + C) ≤ ε := (le_div_iff₀ (by positivity)).1 hsm4
    calc 20 * α' + C * α₁' ≤ (α' + α₁') * (20 + C) := by
          have h3 : 0 ≤ C * α' := mul_nonneg hC hα'
          have h4 : 0 ≤ 20 * α₁' := by positivity
          have e : (α' + α₁') * (20 + C) = 20 * α' + C * α₁' + (C * α' + 20 * α₁') := by ring
          linarith only [e, h3, h4]
      _ ≤ ε := h1
  exact ⟨W, Xp, 20 * α', C * α₁', gExt_isG G _, by positivity, mul_nonneg hC hα₁', hsum, hplaq, hXh, hXan, hev⟩

end RetainedUnit
end CoreLean
