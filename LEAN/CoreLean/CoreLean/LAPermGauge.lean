module

public import CoreLean.RemGaugeY
public import CoreLean.LAVgGauge
public import CoreLean.LAA2Holo

@[expose] public section

/-! # The transports in the gauge-fixing terms are good at an admissible quadruple

The condition `GaugeGood` of the grid maps with permuted directions, for the fields `B` with `‖gB‖ ≤ ε`: the site `y` of a
gauge-fixing term with the union `Y` has a cube `□ ∈ 𝒟_n` with the box of `y` in `□̃¹` and `□̃⁹` in the cells of `Y`
(`gaugeY_Y`), at which the quadruple is `e^{iB}U₀` small; so `Mⁿ(𝐔)` and `e^{iB'(gB)}Mⁿ(𝐔)` are good at `y`
(`goodAt_small`, `goodAt_moved_small`, `box_Bprime_cube`, as in `gaugeY_quad`): `gaugeGood_quad`. -/

open scoped Matrix.Norms.L2Operator
open Filter Topology

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SFBounds BlockFormDirichlet WalkBridge PartitionUnity
  SequenceOperators CompressedInverse RetainedUnit ConcretePairing MultiscaleAverages RetainedGauge
  RelativeAverage AxialReference LatticePaths RegularAverages WalkFamilies

theorem gaugeGood_quad {N : ℕ} [NeZero N] (GG : GaugeGroup N) (hGc : IsClosed GG.mats) (hN : 1 ≤ N) (h : ℕ)
    (h28 : 28 ≤ 2 * h + 1) (rM : ℝ) (hrM : 0 < rM) :
    ∃ c εg : ℝ, 0 < c ∧ 0 < εg ∧ ∀ (G : WGrid), hS G.S = h →
      (∀ l, 4 * hS G.S + 4 ≤ nn (hS G.S) G.S.mT G.S.k l) → 2 * G.S.L ≤ G.T.R →
      2 * (G.S.L : ℝ) ≤ ((G.T.R * G.S.L ^ G.mw : ℕ) : ℝ) → G.S.L ^ 3 ≤ G.S.L ^ G.mw → 8 ≤ G.S.R →
      22 * G.S.L ^ G.mw < G.S.L ^ G.S.mM →
      ∀ {RW : ℕ} (𝔔 : DomFamily (S := G.T) (hM := G.hM) (hR := G.hR) (N := N)),
      (∀ q, 𝔔 q 0 ⊆ QSmall GG c 9 q) →
      ∀ (Φ : Quad G.T N)
        (cset : Finset (Fin 4 × CoarseL (hS G.S) G.S.mT G.S.k G.n)) (bset : Finset (Fin 4 × FineL (hS G.S) G.S.mT G.S.k G.n)),
      (∀ c ∈ cset, c ∈ cO G.S G.n) →
      ∀ (Y : Finset (Tor (ellT G.T.L G.T.mT))),
      WalkFamilies.Admissible G.hD RW 𝔔
        (G.T.ef ⁻¹' (⋃ c ∈ (Y : Set (Tor (ellT G.T.L G.T.mT))), cell (piSide (S := G.T) G.S.mM G.n) c)) Φ →
      ∀ (g : ℝ) (O : Set (Form1 N (nn (hS G.S) G.S.mT G.S.k G.n))), (∀ B ∈ O, ‖(g : ℂ) • B‖ ≤ εg) →
      G.GaugeGood Y cset bset rM g Φ.U O := by
  have hh : 1 ≤ h := by omega
  obtain ⟨c₂, hc₂, Hg⟩ := goodAt_small GG hGc hN h hh
  obtain ⟨c₃, c', hc₃, hc', Hm⟩ := goodAt_moved_small GG hGc hN h hh
  obtain ⟨c₄, Cb, hc₄, hCb, HB⟩ := box_Bprime_cube GG hGc hN h h28 rM hrM
  have ha7 := a7_pos (h := h) hrM
  -- the size of the fields
  obtain ⟨εg, hεg, hsz⟩ : ∃ εg : ℝ, 0 < εg ∧ ∀ x : ℝ, 0 ≤ x → x ≤ εg →
      (1 + 2 * Lr h ^ 3 * Cb) * x < a7 h rM ∧
      (1 + 2 * Lr h ^ 3 * Cb) * x + 2 * Lr h ^ 3 * (Cul h rM * ((1 + 2 * Lr h ^ 3 * Cb) * x) ^ 2) ≤ c' := by
    have e1 : ∀ᶠ x in 𝓝 (0 : ℝ), (1 + 2 * Lr h ^ 3 * Cb) * x < a7 h rM :=
      (by fun_prop : Continuous fun x : ℝ => (1 + 2 * Lr h ^ 3 * Cb) * x).continuousAt.eventually_lt
        continuousAt_const (by simpa using ha7)
    have e2 : ∀ᶠ x in 𝓝 (0 : ℝ), (1 + 2 * Lr h ^ 3 * Cb) * x +
        2 * Lr h ^ 3 * (Cul h rM * ((1 + 2 * Lr h ^ 3 * Cb) * x) ^ 2) < c' :=
      (by fun_prop : Continuous fun x : ℝ => (1 + 2 * Lr h ^ 3 * Cb) * x +
        2 * Lr h ^ 3 * (Cul h rM * ((1 + 2 * Lr h ^ 3 * Cb) * x) ^ 2)).continuousAt.eventually_lt
        continuousAt_const (by simpa using hc')
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (e1.and e2)
    refine ⟨δ / 2, by positivity, fun x hx hxδ => ?_⟩
    have := hball (y := x) (by rw [Real.dist_eq, sub_zero, abs_of_nonneg hx]; linarith only [hxδ, hδ])
    exact ⟨this.1, this.2.le⟩
  refine ⟨min c₂ (min c₃ c₄), εg, lt_min hc₂ (lt_min hc₃ hc₄), hεg, ?_⟩
  intro G hSh hlev hR2 hRM hML hR8 h22 RW 𝔔 h𝔔 Φ cset bset hcO Y hadm g O hO
  refine Or.inr fun y hyΓ hyY B hB => ?_
  subst hSh
  have hn := G.hn
  -- the cube of the site `y`
  have hb0 : ((0 : Fin 4), up (hS G.S) G.S.mT G.S.k G.n y) ∈ bO G.S G.n := by
    left
    show levelPoint G.S G.n (up (hS G.S) G.S.mT G.S.k G.n y) ∈ G.S.Ω (G.n + 1)
    rw [levelPoint_up G.S hn y]
    exact hyΓ.1.1
  obtain ⟨q, hq, hqn, hx0, h9⟩ := cube_of_ball G.mw G.hmw G.hC hn G.hD (by omega) h22 (lbOf hn _ hb0)
    (fromBO_lbOf hn hb0) _ (fun z hz => by
      refine yUnion_ball G.S G.n G.mw G.hmw G.hC y Y hyY z ?_
      have e : G.T.ef (LayerBump.initialFine (oldSeq G.S G.n) (lbOf hn _ hb0)) = levelPoint G.S (G.n + 1) y := by
        rw [← levelPoint_up G.S hn y]
        exact LayerBump.ef_initialFine (oldSeq G.S G.n) (lbOf hn _ hb0)
      rwa [e] at hz)
  have hΦ : Φ ∈ 𝔔 q 0 := hadm q 0 hq (Nat.zero_le _) h9
  have hself : up (hS G.S) G.S.mT G.S.k G.n y ∈ DeltaP (up (hS G.S) G.S.mT G.S.k G.n y) (hS G.S) := by
    show Blocks.dinf (up (hS G.S) G.S.mT G.S.k G.n y) (up (hS G.S) G.S.mT G.S.k G.n y) ≤ 3 * hS G.S + 1
    rw [RetainedUnit.dinf_self_zero]
    omega
  have hbox := box_sub_enl_succ G.T hn.le hqn (three_L_le G.S hML) _ hself (cm_lbOf_mem hn hb0) hx0
  -- the smallness at `□`
  obtain ⟨α, α₁, hα, hα₁, hαc, U0, B₀, hUB0, hSW⟩ := h𝔔 q hΦ
  rw [hqn] at hSW
  have hbox9 : (⋃ z ∈ DeltaP (up (hS G.S) G.S.mT G.S.k G.n y) (hS G.S), blockN G.S G.n z) ⊆ enl (S := G.T) q 9 :=
    hbox.trans (CoreLean.WalkFamilies.enl_mono q (by norm_num))
  have h𝔔4 : ∀ q, 𝔔 q 0 ⊆ QSmall GG c₄ 9 q := fun q _ hx =>
    qSmall_mono_c ((min_le_right _ _).trans (min_le_right _ _)) (h𝔔 q hx)
  have hmv : Quad.move Φ.U (0, Φ.K, Φ.ψ, Φ.p) = Φ := by
    cases Φ; simp [Quad.move]
  have HB' := HB G.S rfl hn G.mw G.hmw G.hC G.hD hlev hR2 hRM hML hR8 (RW := RW) 𝔔 h𝔔4 Φ.U (0, Φ.K, Φ.ψ, Φ.p) cset
    bset hcO q hq (by rw [hmv]; exact hΦ) (up (hS G.S) G.S.mT G.S.k G.n y) hbox
  rw [hmv] at HB'
  obtain ⟨hA, hAc⟩ := hsz _ (norm_nonneg _) (hO B hB)
  exact ⟨Hg G.T rfl hlev hn.le hα hα₁ (hαc.trans_le (min_le_left _ _)) hSW Φ.U hUB0 _ hbox9,
    Hm G.T rfl hlev hn.le hα hα₁ (hαc.trans_le ((min_le_right _ _).trans (min_le_left _ _))) hSW Φ.U hUB0 _ hbox9 _
      (fun ρ z hz => ((HB' ρ z (inBc_deltaP hz.1)).1 ((g : ℂ) • B) hA.le).trans hAc)⟩

end GridMaps
end CoreLean
