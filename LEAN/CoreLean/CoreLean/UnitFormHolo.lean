import CoreLean.UnitFormLocal
import CoreLean.UnitLatticeIIIHolo
import CoreLean.WalkLocalTransports

/-! # `lem:unit-form-walks`, (UF4c): the unit maps are holomorphic at the small pairs

BALABAN_CORE.tex, proof of `lem:unit-form-walks`: the terms of one cube "are holomorphic in `A''`" at the pairs of
`𝔔_Γ(□, 0)`, through `lem:unit-local-field` and `lem:unit-maps`. Here, for a family of configurations `P(p)` analytic
at `p₀` with `P(p₀) = e^{iB}U₀` on a set `Q` of sites, `SmallWith` on `Q`:

* the cone conditions hold at `P(p₀)` at the bonds of the level `n` whose blocks lie in `Q` (`qgood1_small`), so that
  `Mⁿ(P(p))` is analytic at those bonds (`Mpow_analyticAt_active`);
* at `p₀`, `Mⁿ(P(p₀)) = e^{iX₀}W` with `W = Mⁿ(U_g)` (`U_g` a gauge field equal to `U₀` on `Q`) and `X₀` small in
  `𝔤^c` (`ulf_decomp`, `ulf_lieC`), and the plaquettes of `W` are small (`ulf_plaq`);
* near `p₀`, `Mⁿ(P(p)) = e^{iX(p)}W` on the bonds of `B¹(c)` with `X(p) = (1/i)Log(Mⁿ(P(p))W⁻¹)`, analytic at `p₀`,
  `X(p₀) = X₀` there; so the hypotheses of `lem:unit-maps` hold at `(W, X(p₀))` (`um_bondHyp`), and `Q̃`, `(Lq_c)⁻¹`
  and `C̃^{(2)}` at `Mⁿ(P(p))` are analytic at `p₀` (`bond_moved_analytic`). -/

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

/-- **The unit maps at a moving configuration small on `Q`**: for `P(p)` analytic at `p₀` with `P(p₀) = e^{iB}U₀` on
`Q` and `SmallWith` at the scale `n` on `Q` with `α + α₁ < c`, at a bond `c = (y, μ)` of `T^{(n+1)}` whose box
`⋃_{z ∈ Δ'_c}Bⁿ(z)` lies in `Q`, `Q̃`, `(Lq_c)⁻¹` and `C̃^{(2)}` at `Mⁿ(P(p))` are analytic at `p₀`. The number `c`
depends on `G` and `h`. -/
theorem moved_bond_analytic_small [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hN : 1 ≤ N) (h : ℕ)
    (hh : 1 ≤ h) (rM : ℝ) (hrM : 0 < rM) :
    ∃ c : ℝ, 0 < c ∧ ∀ (S : SeqDom), hS S = h → (∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) →
      ∀ {n : ℕ}, n ≤ S.k → ∀ {Q : Set (Site (SequenceAverages.N0 S))} {U0 : Config N (SequenceAverages.N0 S)}
        {B : Form1 N (SequenceAverages.N0 S)} {α α₁ : ℝ}, 0 ≤ α → 0 ≤ α₁ → α + α₁ < c →
      SmallWith G S n Q U0 B α α₁ →
      ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (P : E → Config N (SequenceAverages.N0 S)) (p₀ : E),
      (∀ μ z, AnalyticAt ℂ (fun p => ((P p μ z : GLN) : Mat)) p₀) →
      (∀ μ x, x ∈ Q → x + unit _ μ ∈ Q → P p₀ μ x = AverageHolo.moveC U0 B μ x) →
      ∀ (y : Site (nn (hS S) S.mT S.k n)) (μ : Fin 4), (⋃ z ∈ DeltaP y (hS S), blockN S n z) ⊆ Q →
        (∀ B' : E → Form1 N (nn (hS S) S.mT S.k n), AnalyticAt ℂ B' p₀ →
          AnalyticAt ℂ (fun p => Qt (Vq (hS S) S.mT S.k (P p) n) y μ (hS S) (B' p)) p₀) ∧
        AnalyticAt ℂ (fun p => Ring.inverse (((2 * hS S + 1 : ℕ) : ℂ) •
          qc (Vq (hS S) S.mT S.k (P p) n) y μ (hS S))) p₀ ∧
        (∀ B₁ B₂ : E → Form1 N (nn (hS S) S.mT S.k n), AnalyticAt ℂ B₁ p₀ → AnalyticAt ℂ B₂ p₀ →
          AnalyticAt ℂ (fun p => Ct2bil (Vq (hS S) S.mT S.k (P p) n) (B₁ p) (B₂ p) y μ (hS S)) p₀) ∧
        (∀ (x : BlockPaths.Pts (hS S)) (B' : E → Form1 N (nn (hS S) S.mT S.k n)), AnalyticAt ℂ B' p₀ →
          AnalyticAt ℂ (fun p => Btil (Vq (hS S) S.mT S.k (P p) n) y (hS S) x (B' p)) p₀) ∧
        (∀ B' : E → Form1 N (nn (hS S) S.mT S.k n), AnalyticAt ℂ B' p₀ → normC y (hS S) μ (B' p₀) < a7 (hS S) rM →
          AnalyticAt ℂ (fun p => Dt (Vq (hS S) S.mT S.k (P p) n) y μ (hS S) (a7 (hS S) rM) (B' p)) p₀) := by
  obtain ⟨cq, hcq, hQG⟩ := WalkLocalTransports.qgood1_small G hGc h hh
  obtain ⟨c₁, C, hc₁, hC, hDec⟩ := ulf_decomp G hGc hN h hh
  obtain ⟨cp, hcp, hPl⟩ := ulf_plaq G hGc hN h hh
  obtain ⟨cl, hcl, hLie⟩ := ulf_lieC G hGc hN h hh
  obtain ⟨cb, hcb, hBH⟩ := um_bondHyp G hGc h (rM := rM) hrM
  obtain ⟨rA, hrA, hAx⟩ := unit_axial_gauge G hGc
  set K : ℝ := ((2 * h + 1 : ℕ) : ℝ) ^ 2 with hK
  have hK0 : 0 < K := by positivity
  set Ka : ℝ := Real.sqrt N * (3 * Lr h) with hKa
  have hKa0 : 0 ≤ Ka := by have := Lr_pos h; positivity
  set t : ℝ := 1 / (2 ^ 20 * ((h : ℝ) + 1)) with ht
  have ht0 : 0 < t := by positivity
  set m : ℝ := min c₁ (min cp (min cl (min (cb / (20 + C)) (min (1 / (2 * (C + 1)))
    (min (rA / (20 * (Ka + 1))) (min (t / (40 * (Ka + 1))) (t / (C + 1)))))))) with hm
  have hm0 : 0 < m := lt_min hc₁ (lt_min hcp (lt_min hcl (lt_min (by positivity) (lt_min (by positivity)
    (lt_min (by positivity) (lt_min (by positivity) (by positivity)))))))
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
  -- the numbers of the plaquette hypothesis at the gauge field `U_g`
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
  have r3 : m ≤ min (cb / (20 + C)) (min (1 / (2 * (C + 1)))
      (min (rA / (20 * (Ka + 1))) (min (t / (40 * (Ka + 1))) (t / (C + 1))))) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hsm4 : α' + α₁' ≤ cb / (20 + C) := by
    rw [hs']; exact hKs.le.trans (r3.trans (min_le_left _ _))
  have r4 := r3.trans (min_le_right _ _)
  have hsm5 : α' + α₁' ≤ 1 / (2 * (C + 1)) := by
    rw [hs']; exact hKs.le.trans (r4.trans (min_le_left _ _))
  have r5 := r4.trans (min_le_right _ _)
  have hsm6 : α' + α₁' ≤ rA / (20 * (Ka + 1)) := by
    rw [hs']; exact hKs.le.trans (r5.trans (min_le_left _ _))
  have r6 := r5.trans (min_le_right _ _)
  have hsm7 : α' + α₁' ≤ t / (40 * (Ka + 1)) := by
    rw [hs']; exact hKs.le.trans (r6.trans (min_le_left _ _))
  have hsm8 : α' + α₁' ≤ t / (C + 1) := by
    rw [hs']; exact hKs.le.trans (r6.trans (min_le_right _ _))
  have hCa : C * α₁' ≤ 1 / 2 := by
    have h2 : (α' + α₁') * (2 * (C + 1)) ≤ 1 := (le_div_iff₀ (by positivity)).1 hsm5
    nlinarith [mul_nonneg hC hα']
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
    rw [norm_I_smul']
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
        rw [Set.mem_setOf_eq, hratio ν z (hbb ν z hz).1 (hbb ν z hz).2]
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
  have hsum : 20 * α' + C * α₁' ≤ cb := by
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 20 + C)).1 hsm4
    nlinarith [mul_nonneg hC hα']
  obtain ⟨A, hA, hu, hu0, hs, H⟩ := hBH (hlev n) y μ W (Xp p₀) (20 * α') (C * α₁') (gExt_isG G _) hplaq hXh
    (by positivity) (by positivity) hsum
  have h3 := bond_moved_analytic (V := fun p => Vq (hS S) S.mT S.k (P p) n) hXan hu hu0
    (by have := hlev n; omega) (fun ν z hz => (hA ν z hz).2.2) hs hrM H hev
  -- `B̃` at the first end: the axial gauge of `W` with the exponent of size at most `t`
  have hKα : Ka * (20 * α') ≤ rA := by
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 20 * (Ka + 1))).1 (le_trans (show α' ≤ α' + α₁' by linarith) hsm6)
    have e : α' * (20 * (Ka + 1)) = Ka * (20 * α') + 20 * α' := by ring
    linarith
  obtain ⟨A2, hA2, hu2, -, -⟩ := hAx W (gExt_isG G _) y μ (20 * α') (hlev n) (by positivity)
    (fun μ' ν' x hx => hplaq μ' ν' x (inBc_deltaP hx.1) (inBc_deltaP hx.2.1) (inBc_deltaP hx.2.2.1)
      (inBc_deltaP hx.2.2.2)) hKα
  have hXt : ∀ ν z, BondBc y (hS S) μ ν z → ‖Xp p₀ ν z‖ ≤ t := fun ν z hz => by
    rw [hXp0 ν z hz]
    have h1 := (hdec ν z (hbb ν z hz).1 (hbb ν z hz).2).2.1
    have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < C + 1)).1
      (le_trans (show α₁' ≤ α' + α₁' by linarith) hsm8)
    have e : α₁' * (C + 1) = C * α₁' + α₁' := by ring
    linarith
  have hAt : ∀ ν z, BondBc y (hS S) μ ν z → ‖A2 ν z‖ ≤ t := fun ν z hz => by
    have h1 := (hA2 ν z hz).2.1
    have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < 40 * (Ka + 1))).1
      (le_trans (show α' ≤ α' + α₁' by linarith) hsm7)
    have hπ := Real.pi_le_four
    have h4 : Real.pi / 2 * (Ka * (20 * α')) ≤ 2 * (Ka * (20 * α')) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have e : α' * (40 * (Ka + 1)) = 2 * (Ka * (20 * α')) + 40 * α' := by ring
    linarith
  exact ⟨h3.1, h3.2.1, h3.2.2, fun x B' hB' => bond_btil_analytic (V := fun p => Vq (hS S) S.mT S.k (P p) n) hh
    hXan (by have := hlev n; omega) hu2 (fun ν z hz => (hA2 ν z hz).2.2) le_rfl hXt hAt hev (Or.inl rfl) x hB',
    fun B' hB' hBa => bond_moved_analytic_Dt (V := fun p => Vq (hS S) S.mT S.k (P p) n) hXan hu hu0
      (by have := hlev n; omega) (fun ν z hz => (hA ν z hz).2.2) hs hrM H hev B' hB' hBa⟩

end RetainedUnit

namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SFBounds BlockFormDirichlet WalkBridge PartitionUnity
  SequenceOperators CompressedInverse RetainedUnit ConcretePairing MultiscaleAverages RetainedGauge

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **`C` at a bond of `𝖻^*(𝒪)` is analytic** in a parameter `p` of `V(p)` where `Q̃` and `(Lq_{c'})⁻¹` at `V(p)` are, at
the bonds `c' ∈ 𝖼(𝒪)` with `b₀(c') = b`: `CB(b) = B(b) - Σ_{c', b₀(c') = b}(Lq_{c'})⁻¹LQ̃_{c'}B` (`CmapV`, `hmapV`). -/
lemma CmapV_bond_analyticAt {S : SeqDom} {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {V : E → Config N (nn (hS S) S.mT S.k n)} {p₀ : E} (b : Fin 4 × Site (nn (hS S) S.mT S.k n))
    (X : Form1 N (nn (hS S) S.mT S.k n))
    (hA : ∀ c' ∈ cO S n, cb (hS S) S.mT S.k n c' = b →
      (∀ p, RetainedUnit.Qt (V p) (RetainedUnit.cm (hS S) S.mT S.k n c') c'.1 (hS S) (restrictStarV S n X) = 0) ∨
      ((∀ B, AnalyticAt ℂ (fun p => RetainedUnit.Qt (V p) (RetainedUnit.cm (hS S) S.mT S.k n c') c'.1 (hS S) B) p₀) ∧
      AnalyticAt ℂ (fun p => Ring.inverse (((2 * hS S + 1 : ℕ) : ℂ) •
        RetainedUnit.qc (V p) (RetainedUnit.cm (hS S) S.mT S.k n c') c'.1 (hS S))) p₀)) :
    AnalyticAt ℂ (fun p => CmapV S n (V p) X b.1 b.2) p₀ := by
  classical
  have e : (fun p => CmapV S n (V p) X b.1 b.2) = fun p => restrictStarV S n X b.1 b.2 -
      ∑ c' ∈ Finset.univ.filter (· ∈ cO S n), deltaB (cb (hS S) S.mT S.k n c')
        (Ring.inverse (((2 * hS S + 1 : ℕ) : ℂ) •
          RetainedUnit.qc (V p) (RetainedUnit.cm (hS S) S.mT S.k n c') c'.1 (hS S))
          (((2 * hS S + 1 : ℕ) : ℂ) •
            RetainedUnit.Qt (V p) (RetainedUnit.cm (hS S) S.mT S.k n c') c'.1 (hS S) (restrictStarV S n X)))
          b.1 b.2 := by
    funext p
    show (restrictStarV S n X - hmapV S n (V p) _) b.1 b.2 = _
    rw [Pi.sub_apply, Pi.sub_apply]
    unfold hmapV
    rw [Finset.sum_apply, Finset.sum_apply]
  rw [e]
  refine analyticAt_const.sub (Finset.analyticAt_fun_sum _ fun c' hc' => ?_)
  simp only [deltaB_apply]
  by_cases he : b.1 = (cb (hS S) S.mT S.k n c').1 ∧ b.2 = (cb (hS S) S.mT S.k n c').2
  · simp only [if_pos he]
    have hb : cb (hS S) S.mT S.k n c' = b := (Prod.ext he.1 he.2).symm
    rcases hA c' (Finset.mem_filter.1 hc').2 hb with hz | ⟨hQt, hinv⟩
    · refine (analyticAt_const (v := (0 : Mat))).congr (Filter.Eventually.of_forall fun p => ?_)
      show (0 : Mat) = Ring.inverse (((2 * hS S + 1 : ℕ) : ℂ) •
          RetainedUnit.qc (V p) (RetainedUnit.cm (hS S) S.mT S.k n c') c'.1 (hS S))
        (((2 * hS S + 1 : ℕ) : ℂ) •
          RetainedUnit.Qt (V p) (RetainedUnit.cm (hS S) S.mT S.k n c') c'.1 (hS S) (restrictStarV S n X))
      rw [hz p, smul_zero, map_zero]
    · exact SFAnalytic.clm_apply_analyticAt hinv ((hQt _).fun_const_smul (c := ((2 * hS S + 1 : ℕ) : ℂ)))
  · simp only [if_neg he]
    exact analyticAt_const

/-- **(W2) holomorphy of `𝒞^U_□ = h̄_□²Ĉ`** at the pairs small on `□̃⁹` with `α + α₁ < c`: at a bond `c` with
`h̄_□(c) ≠ 0` from `𝖻(𝒪)` the index of `□` is `n` (`index_eq_of_hW`), the boxes of the bonds `c' ∈ 𝖼(𝒪)` with
`b₀(c') = b(c)` lie in `□̃⁴` (`box_of_hW`), and there `Q̃` and `(Lq_{c'})⁻¹` at `Mⁿ(𝐔)` are analytic
(`moved_bond_analytic_small`); at the other bonds the entry vanishes identically. -/
theorem termCU_holo [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hN : 1 ≤ N) (h : ℕ) (hh : 1 ≤ h) :
    ∃ c : ℝ, 0 < c ∧ ∀ (S : SeqDom), hS S = h → ∀ {n : ℕ} (hn : n < S.k) (mw : ℕ) (hmw : mw ≤ (oldSeq S n).mM)
      (hC : RetainedBaseCells (oldSeq S n) mw) {hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM}
      {hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R}
      (hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR
        (Set.univ : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT)))),
      (∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) → 2 * S.L ≤ (walkSeq S n mw hmw hC).R →
      2 * (S.L : ℝ) ≤ (((walkSeq S n mw hmw hC).R * S.L ^ mw : ℕ) : ℝ) → S.L ^ 3 ≤ S.L ^ mw → 3 ≤ S.R →
      ∀ (q : Cube (walkSeq S n mw hmw hC) hM hR), (toDomainsDirichlet _ hM hR hD).InD q →
      ∀ (U : Config N (SequenceAverages.N0 (walkSeq S n mw hmw hC)))
        (v : Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) ×
          Form2 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) ×
          Form0 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) ×
          Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC))),
        Quad.move U v ∈ QSmall G c 9 q →
        AnalyticAt ℂ (fun v' => (hMul (hsq hD q)).comp
          (chat S n (RetainedUnit.Vq (hS S) S.mT S.k (Quad.move U v').U n))) v := by
  obtain ⟨c, hc, hMB⟩ := RetainedUnit.moved_bond_analytic_small G hGc hN h hh 1 one_pos
  refine ⟨c, hc, ?_⟩
  intro S hSh n hn mw hmw hC hM hR hD hlev hR2 hRM hML hR3 q hq U v hΦ
  obtain ⟨α, α₁, hα, hα₁, hαc, U0, B, hUB, hSW⟩ := hΦ
  refine RetainedUnit.clm_analyticAt_of_apply fun f => analyticAt_pi_iff.2 fun c0 => ?_
  show AnalyticAt ℂ (fun v' => ((hsq hD q c0 : ℝ) : ℂ) •
    chat S n (RetainedUnit.Vq (hS S) S.mT S.k (Quad.move U v').U n) f c0) v
  by_cases hW : hWDir _ hM hR hD q (cm c0) = 0
  · have h0 : hsq hD q c0 = 0 := by
      show hWDir _ hM hR hD q (cm c0) ^ 2 = 0
      rw [hW]; norm_num
    refine (analyticAt_const (v := (0 : Mat))).congr (Filter.Eventually.of_forall fun v' => ?_)
    show (0 : Mat) = ((hsq hD q c0 : ℝ) : ℂ) • _
    rw [h0, Complex.ofReal_zero, zero_smul]
  refine AnalyticAt.fun_const_smul ?_
  have hW' : hWDir _ hM hR hD q (LayerBump.initialFine (oldSeq S n) c0) ≠ 0 := hW
  by_cases hcB : FromBO S n c0
  · have hqn := index_eq_of_hW S hn mw hmw hC hD hR3 q hq c0 hcB hW'
    rw [hqn] at hSW
    refine (CmapV_bond_analyticAt (V := fun v' => RetainedUnit.Vq (hS S) S.mT S.k (Quad.move U v').U n)
      hcB.choose (formOfDataL S n (bO S n) f) (fun c' _ hb => Or.inr ?_)).congr
      (Filter.Eventually.of_forall fun v' => ?_)
    · have hbox := (box_of_hW S hn mw hmw hC hD hlev hR2 hRM hML q hq c0 hW' hcB c' hb).trans
        (enl_mono' q (show 4 ≤ 9 by norm_num))
      have hres := hMB (walkSeq S n mw hmw hC) hSh hlev (n := n) hn.le hα hα₁ hαc hSW
        (fun v' => (Quad.move U v').U) v (move_val_analyticAt U v) hUB
        (RetainedUnit.cm (hS S) S.mT S.k n c') c'.1 hbox
      exact ⟨fun B' => hres.1 (fun _ => B') analyticAt_const, hres.2.1⟩
    · show _ = chat S n (RetainedUnit.Vq (hS S) S.mT S.k (Quad.move U v').U n) f c0
      rw [chat_apply, liftFL_of hcB]
  · refine (analyticAt_const (v := (0 : Mat))).congr (Filter.Eventually.of_forall fun v' => ?_)
    show (0 : Mat) = chat S n (RetainedUnit.Vq (hS S) S.mT S.k (Quad.move U v').U n) f c0
    rw [chat_apply, liftFL_of_not hcB]

open scoped Classical in
/-- **`Q̃(c')` vanishes on `δ_bZ`** if `b` is not a bond of `B¹(c')` (`Qt_restrictC'`). -/
lemma Qt_deltaB_far [NeZero N] {S : SeqDom} {n : ℕ} (hroom : 4 * hS S + 2 ≤ nn (hS S) S.mT S.k n)
    (V : Config N (nn (hS S) S.mT S.k n)) (c' : Fin 4 × Site (nn (hS S) S.mT S.k (n + 1)))
    (b : Fin 4 × Site (nn (hS S) S.mT S.k n)) (Z : Mat)
    (hin : ¬ BondBc (RetainedUnit.cm (hS S) S.mT S.k n c') (hS S) c'.1 b.1 b.2) :
    RetainedUnit.Qt V (RetainedUnit.cm (hS S) S.mT S.k n c') c'.1 (hS S) (restrictStarV S n (deltaB b Z)) = 0 := by
  have h0 : restrictC (RetainedUnit.cm (hS S) S.mT S.k n c') (hS S) c'.1 (restrictStarV S n (deltaB b Z)) = 0 := by
    funext ν z
    by_cases hbz : BondBc (RetainedUnit.cm (hS S) S.mT S.k n c') (hS S) c'.1 ν z
    · rw [restrictC_of_bond hbz]
      unfold restrictStarV
      split_ifs
      · rw [deltaB_apply, if_neg]
        · rfl
        · rintro ⟨e1, e2⟩
          exact hin (by subst e1; subst e2; exact hbz)
      · rfl
    · rw [restrictC_of_not_bond hbz]
      rfl
  rw [Qt_restrictC' hroom V _ _ (restrictStarV S n (deltaB b Z)), h0, map_zero]

/-- **A matrix-valued map is analytic when its pairings `ntr(ZM)` are**: `M_{ab} = N·ntr(E_{ba}M)`. -/
lemma analyticAt_of_ntr_mul [NeZero N] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {M : E → Mat}
    {p₀ : E} (hM : ∀ Z : Mat, AnalyticAt ℂ (fun p => ntr (Z * M p)) p₀) : AnalyticAt ℂ M p₀ := by
  have e : M = fun p => ∑ a, ∑ b, ((N : ℂ) * ntr (Matrix.single b a (1 : ℂ) * M p)) •
      Matrix.single a b (1 : ℂ) := by
    funext p
    refine mat_eq_sum_entries _ _ fun a b => ?_
    rw [ntr, Matrix.trace_single_mul, one_smul]
    have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
    field_simp
  rw [e]
  exact analyticAt_sum_single _ fun a b => analyticAt_const.mul (hM _)

/-- `p ↦ ntr(g(p))` is analytic where `g` is. -/
lemma ntr_analyticAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : E → Mat} {p₀ : E}
    (hg : AnalyticAt ℂ g p₀) : AnalyticAt ℂ (fun p => ntr (g p)) p₀ :=
  (((ntrL (N := N)).analyticAt (g p₀)).comp hg).congr (Filter.Eventually.of_forall fun p => ntrL_apply (g p))

open scoped Classical in
/-- **(W2) holomorphy of `𝒞^T_□ = h̄_□²Ĉᵀ`** at the pairs small on `□̃⁹` with `α + α₁ < c`: at a bond `c` with
`h̄_□(c) ≠ 0`, `ntr(Z·Ĉᵀμ(c)) = Σ_{c''}ntr(μ(c'')(Ĉδ_cZ)(c''))` (`chatT_spec`); `(Ĉδ_cZ)(c'')` involves `Q̃(c')` on
`δ_bZ` only for the bonds `c'` whose `B¹(c')` contains the bond `b` of `c`, whose boxes lie in `□̃⁴` (`box_of_hW_at`),
where `Q̃` and `(Lq_{c'})⁻¹` are analytic (`moved_bond_analytic_small`); for the others `Q̃(c')δ_bZ = 0`. -/
theorem termCT_holo [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hN : 1 ≤ N) (h : ℕ) (hh : 1 ≤ h) :
    ∃ c : ℝ, 0 < c ∧ ∀ (S : SeqDom), hS S = h → ∀ {n : ℕ} (hn : n < S.k) (mw : ℕ) (hmw : mw ≤ (oldSeq S n).mM)
      (hC : RetainedBaseCells (oldSeq S n) mw) {hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM}
      {hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R}
      (hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR
        (Set.univ : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT)))),
      (∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) → 2 * S.L ≤ (walkSeq S n mw hmw hC).R →
      2 * (S.L : ℝ) ≤ (((walkSeq S n mw hmw hC).R * S.L ^ mw : ℕ) : ℝ) → S.L ^ 3 ≤ S.L ^ mw → 3 ≤ S.R →
      ∀ (q : Cube (walkSeq S n mw hmw hC) hM hR), (toDomainsDirichlet _ hM hR hD).InD q →
      ∀ (U : Config N (SequenceAverages.N0 (walkSeq S n mw hmw hC)))
        (v : Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) ×
          Form2 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) ×
          Form0 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) ×
          Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC))),
        Quad.move U v ∈ QSmall G c 9 q →
        AnalyticAt ℂ (fun v' => (hMul (hsq hD q)).comp
          (chatT S n (RetainedUnit.Vq (hS S) S.mT S.k (Quad.move U v').U n))) v := by
  obtain ⟨c, hc, hMB⟩ := RetainedUnit.moved_bond_analytic_small G hGc hN h hh 1 one_pos
  refine ⟨c, hc, ?_⟩
  intro S hSh n hn mw hmw hC hM hR hD hlev hR2 hRM hML hR3 q hq U v hΦ
  obtain ⟨α, α₁, hα, hα₁, hαc, U0, B, hUB, hSW⟩ := hΦ
  have hroom : 4 * hS S + 2 ≤ nn (hS S) S.mT S.k n := by have := hlev n; omega
  refine RetainedUnit.clm_analyticAt_of_apply fun μ => analyticAt_pi_iff.2 fun (c0 : LBond (oldSeq S n)) => ?_
  show AnalyticAt ℂ (fun v' => ((hsq hD q c0 : ℝ) : ℂ) •
    chatT S n (RetainedUnit.Vq (hS S) S.mT S.k (Quad.move U v').U n) μ c0) v
  by_cases hW : hWDir _ hM hR hD q (cm c0) = 0
  · have h0 : hsq hD q c0 = 0 := by
      show hWDir _ hM hR hD q (cm c0) ^ 2 = 0
      rw [hW]; norm_num
    refine (analyticAt_const (v := (0 : Mat))).congr (Filter.Eventually.of_forall fun v' => ?_)
    show (0 : Mat) = ((hsq hD q c0 : ℝ) : ℂ) • _
    rw [h0, Complex.ofReal_zero, zero_smul]
  refine AnalyticAt.fun_const_smul ?_
  have hW' : hWDir _ hM hR hD q (LayerBump.initialFine (oldSeq S n) c0) ≠ 0 := hW
  have hchat : ∀ (Z : Mat) (c'' : LBond (oldSeq S n)), AnalyticAt ℂ (fun v' =>
      chat S n (RetainedUnit.Vq (hS S) S.mT S.k (Quad.move U v').U n) (Pi.single c0 Z) c'') v := by
    intro Z c''
    by_cases hc'' : FromBO S n c''
    · by_cases hc : FromBO S n c0
      · have hbO := hc.choose_spec.1
        have hcl : lbOf hn hc.choose hbO = c0 := lbOf_eq hc.choose_spec.2
        have hqn := index_eq_of_hW S hn mw hmw hC hD hR3 q hq c0 hc hW'
        rw [hqn] at hSW
        refine (CmapV_bond_analyticAt (V := fun v' => RetainedUnit.Vq (hS S) S.mT S.k (Quad.move U v').U n)
          hc''.choose (deltaB hc.choose Z) (fun c' _ _ => ?_)).congr (Filter.Eventually.of_forall fun v' => ?_)
        · by_cases hin : BondBc (RetainedUnit.cm (hS S) S.mT S.k n c') (hS S) c'.1 hc.choose.1 hc.choose.2
          · refine Or.inr ?_
            have hbox := (box_of_hW_at S hn mw hmw hC hD hR2 hRM hML q hq c0 hW' hc
              (RetainedUnit.cm (hS S) S.mT S.k n c') (inBc_deltaP hin.1)).trans
              (enl_mono' q (show 4 ≤ 9 by norm_num))
            have hres := hMB (walkSeq S n mw hmw hC) hSh hlev (n := n) hn.le hα hα₁ hαc hSW
              (fun v' => (Quad.move U v').U) v (move_val_analyticAt U v) hUB
              (RetainedUnit.cm (hS S) S.mT S.k n c') c'.1 hbox
            exact ⟨fun B' => hres.1 (fun _ => B') analyticAt_const, hres.2.1⟩
          · exact Or.inl fun p => Qt_deltaB_far hroom _ c' hc.choose Z hin
        · show _ = chat S n (RetainedUnit.Vq (hS S) S.mT S.k (Quad.move U v').U n) (Pi.single c0 Z) c''
          have e2 : (Pi.single c0 Z : LBond (oldSeq S n) → Mat) = Pi.single (lbOf hn hc.choose hbO) Z := by
            rw [hcl]
          rw [chat_apply, liftFL_of hc'', e2, formOfDataL_single hn hbO]
      · refine (analyticAt_const (v := (0 : Mat))).congr (Filter.Eventually.of_forall fun v' => ?_)
        show (0 : Mat) = chat S n (RetainedUnit.Vq (hS S) S.mT S.k (Quad.move U v').U n) (Pi.single c0 Z) c''
        rw [chat_apply, liftFL_of hc'', formOfDataL_single_not hn hc]
        show (0 : Mat) = CmapVL S n _ 0 _ _
        rw [map_zero]
        rfl
    · refine (analyticAt_const (v := (0 : Mat))).congr (Filter.Eventually.of_forall fun v' => ?_)
      show (0 : Mat) = chat S n (RetainedUnit.Vq (hS S) S.mT S.k (Quad.move U v').U n) (Pi.single c0 Z) c''
      rw [chat_apply, liftFL_of_not hc'']
  refine analyticAt_of_ntr_mul fun Z => ?_
  have hpair : ∀ V : Config N (nn (hS S) S.mT S.k n), ntr (Z * chatT S n V μ c0) =
      ∑ c'', (1 : ℂ) * ntr (μ c'' * chat S n V (Pi.single c0 Z) c'') := fun V => by
    rw [← wpair_single, wpair_symm, chatT_spec, wpair_apply]
  refine (Finset.analyticAt_fun_sum _ fun c'' _ => ?_).congr (Filter.Eventually.of_forall fun v' => (hpair _).symm)
  exact analyticAt_const.mul (ntr_analyticAt (analyticAt_const.mul (hchat Z c'')))

open scoped Classical in
/-- **`𝒢` on the data**: `liftF ∘ 𝒢 ∘ R_{𝖻(𝒪)}`. -/
def ghat [NeZero N] (S : SeqDom) (n : ℕ) (V : Config N (nn (hS S) S.mT S.k n)) :
    (LBond (oldSeq S n) → Mat) →L[ℂ] (LBond (oldSeq S n) → Mat) :=
  LinearMap.toContinuousLinearMap (liftFL S n ∘ₗ g2op S n V ∘ₗ formOfDataL S n (bO S n))

lemma ghat_apply [NeZero N] (S : SeqDom) (n : ℕ) (V : Config N (nn (hS S) S.mT S.k n))
    (f : LBond (oldSeq S n) → Mat) : ghat S n V f = liftFL S n (g2op S n V (formOfDataL S n (bO S n) f)) := rfl

open scoped Classical in
/-- **(W2) holomorphy of `𝒦^U_□ = h̄_□²(liftF𝒢R_{𝖻(𝒪)} - 1_{𝖻(𝒪)})`** at the pairs small on `□̃⁹` with
`α + α₁ < c`: at a bond `c` with `h̄_□(c) ≠ 0` from `𝖻(𝒪)`, `ntr(Z(𝒢X)(b_c)) = Σ_{y,x}ntr(B̃_{y,x}(δ_bZ)B̃_{y,x}(X))`
(`g2op_spec`); the first factor vanishes unless `b` is a bond of the block of `y` (`Btil_zero_of_block`), and then
the box of `y` lies in `□̃⁴` (`box_of_hW_at`), where `B̃_{y,x}` is analytic (`moved_bond_analytic_small`). -/
theorem termKU_holo [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hN : 1 ≤ N) (h : ℕ) (hh : 1 ≤ h) :
    ∃ c : ℝ, 0 < c ∧ ∀ (S : SeqDom), hS S = h → ∀ {n : ℕ} (hn : n < S.k) (mw : ℕ) (hmw : mw ≤ (oldSeq S n).mM)
      (hC : RetainedBaseCells (oldSeq S n) mw) {hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM}
      {hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R}
      (hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR
        (Set.univ : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT)))),
      (∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) → 2 * S.L ≤ (walkSeq S n mw hmw hC).R →
      2 * (S.L : ℝ) ≤ (((walkSeq S n mw hmw hC).R * S.L ^ mw : ℕ) : ℝ) → S.L ^ 3 ≤ S.L ^ mw → 3 ≤ S.R →
      ∀ (q : Cube (walkSeq S n mw hmw hC) hM hR), (toDomainsDirichlet _ hM hR hD).InD q →
      ∀ (U : Config N (SequenceAverages.N0 (walkSeq S n mw hmw hC)))
        (v : Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) ×
          Form2 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) ×
          Form0 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) ×
          Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC))),
        Quad.move U v ∈ QSmall G c 9 q →
        AnalyticAt ℂ (fun v' => (hMul (hsq hD q)).comp
          (ghat S n (RetainedUnit.Vq (hS S) S.mT S.k (Quad.move U v').U n) - restrS S n (bO S n))) v := by
  obtain ⟨c, hc, hMB⟩ := RetainedUnit.moved_bond_analytic_small G hGc hN h hh 1 one_pos
  refine ⟨c, hc, ?_⟩
  intro S hSh n hn mw hmw hC hM hR hD hlev hR2 hRM hML hR3 q hq U v hΦ
  obtain ⟨α, α₁, hα, hα₁, hαc, U0, B, hUB, hSW⟩ := hΦ
  have hroom : 4 * hS S + 2 ≤ nn (hS S) S.mT S.k n := by have := hlev n; omega
  refine RetainedUnit.clm_analyticAt_of_apply fun f => analyticAt_pi_iff.2 fun (c0 : LBond (oldSeq S n)) => ?_
  show AnalyticAt ℂ (fun v' => ((hsq hD q c0 : ℝ) : ℂ) •
    (ghat S n (RetainedUnit.Vq (hS S) S.mT S.k (Quad.move U v').U n) f c0 - restrS S n (bO S n) f c0)) v
  by_cases hW : hWDir _ hM hR hD q (cm c0) = 0
  · have h0 : hsq hD q c0 = 0 := by
      show hWDir _ hM hR hD q (cm c0) ^ 2 = 0
      rw [hW]; norm_num
    refine (analyticAt_const (v := (0 : Mat))).congr (Filter.Eventually.of_forall fun v' => ?_)
    show (0 : Mat) = ((hsq hD q c0 : ℝ) : ℂ) • _
    rw [h0, Complex.ofReal_zero, zero_smul]
  refine AnalyticAt.fun_const_smul (AnalyticAt.sub ?_ analyticAt_const)
  have hW' : hWDir _ hM hR hD q (LayerBump.initialFine (oldSeq S n) c0) ≠ 0 := hW
  by_cases hcB : FromBO S n c0
  · have hqn := index_eq_of_hW S hn mw hmw hC hD hR3 q hq c0 hcB hW'
    rw [hqn] at hSW
    set X := formOfDataL S n (bO S n) f
    set b := hcB.choose
    refine (analyticAt_of_ntr_mul (M := fun v' =>
      g2op S n (RetainedUnit.Vq (hS S) S.mT S.k (Quad.move U v').U n) X b.1 b.2) fun Z => ?_).congr
      (Filter.Eventually.of_forall fun v' => ?_)
    · have hsum : ∀ V : Config N (nn (hS S) S.mT S.k n), ntr (Z * g2op S n V X b.1 b.2) = G2bil S n V (deltaB b Z) X :=
        fun V => by rw [← pF_deltaB, g2op_spec]
      refine (Finset.analyticAt_fun_sum _ fun y _ => Finset.analyticAt_fun_sum _ fun x _ => ?_).congr
        (Filter.Eventually.of_forall fun v' => (hsum _).symm)
      set w := up (hS S) S.mT S.k n y
      by_cases hin : AxialReference.Bm w (hS S) b.2 ∧ AxialReference.Bm w (hS S) (b.2 + unit _ b.1)
      · have hbox := (box_of_hW_at S hn mw hmw hC hD hR2 hRM hML q hq c0 hW' hcB w
          (inBc_deltaP (μ := 0) (Or.inl hin.1))).trans (enl_mono' q (show 4 ≤ 9 by norm_num))
        have hres := hMB (walkSeq S n mw hmw hC) hSh hlev (n := n) hn.le hα hα₁ hαc hSW
          (fun v' => (Quad.move U v').U) v (move_val_analyticAt U v) hUB w 0 hbox
        exact ntr_analyticAt ((hres.2.2.2.1 x (fun _ => deltaB b Z) analyticAt_const).mul
          (hres.2.2.2.1 x (fun _ => X) analyticAt_const))
      · have h0 : ∀ V : Config N (nn (hS S) S.mT S.k n), Btil V w (hS S) x (deltaB b Z) = 0 :=
          fun V => Btil_zero_of_block hroom V w x _ fun ρ z hz hz' => by
            rw [deltaB_apply, if_neg]
            rintro ⟨e1, e2⟩
            subst e1; subst e2
            exact hin ⟨hz, hz'⟩
        refine (analyticAt_const (v := (0 : ℂ))).congr (Filter.Eventually.of_forall fun v' => ?_)
        show (0 : ℂ) = ntr (Btil (RetainedUnit.Vq (hS S) S.mT S.k (Quad.move U v').U n) w (hS S) x (deltaB b Z) *
          Btil (RetainedUnit.Vq (hS S) S.mT S.k (Quad.move U v').U n) w (hS S) x X)
        rw [h0, Matrix.zero_mul]
        simp [ntr]
    · show _ = ghat S n (RetainedUnit.Vq (hS S) S.mT S.k (Quad.move U v').U n) f c0
      rw [ghat_apply, liftFL_of hcB]
  · refine (analyticAt_const (v := (0 : Mat))).congr (Filter.Eventually.of_forall fun v' => ?_)
    show (0 : Mat) = ghat S n (RetainedUnit.Vq (hS S) S.mT S.k (Quad.move U v').U n) f c0
    rw [ghat_apply, liftFL_of_not hcB]

end WalkFamilies
end CoreLean

end
