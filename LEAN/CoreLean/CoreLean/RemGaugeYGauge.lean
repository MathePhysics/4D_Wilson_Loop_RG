module

public import CoreLean.RemGaugeQuad
public import CoreLean.RemCentralGauge
public import CoreLean.RemGaugeTermGauge
public import CoreLean.RemBoxLocal

@[expose] public section

/-! # The invariance of the gauge-fixing term of a block at a quadruple

`lem:remainder-local`(ii), invariance, for a gauge transformation `u` with values in a connected `G` (F601): for a cube
`□` of the domain with `Φ = Quad.move U v` and `Φ^u` in `𝔔(□, 0)` and a block `y` whose box lies in `□̃¹`:
* on the bonds of `B(y)`, `B'` at `(Φ^u, (gA)^w)` is `Ad_w` of `B'` at `(Φ, gA)`, `w = u ∘ ups_n`: at the central bonds by
  `central_Bprime_cube_gauge` (the neighbours lie in `□̃⁵`, as in `box_Bprime_cube`), at the others exactly
  (`restrictStarW_gauge`);
* `G_y` reads `B'` on those bonds only (`gaugeTerm_local`), and with `V = Mⁿ(Φ.U)` good at `y` and `e^{iB'}V` good at
  `y` (`goodAt_small`, `goodAt_moved_small`) the exponents of the transports are below `1/1024`, so that
  `G_y(V^w, Ad_wB') = G_y(V, B')` with `‖Ad_w‖ = 1` (`gaugeTerm_gauge`; `gaugeY_quad_gauge`).
* `gaugeY_quad_gauge`. -/

open scoped Matrix.Norms.L2Operator
open Filter Topology

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SFBounds BlockFormDirichlet WalkBridge PartitionUnity
  SequenceOperators CompressedInverse RetainedUnit ConcretePairing MultiscaleAverages RetainedGauge
  RelativeAverage AxialReference LatticePaths RegularAverages

/-- **`G_y` at a cube is invariant** under a gauge transformation with values in a connected `G` which keeps the
quadruple in `𝔔(□, 0)`, for `A` with values in `𝔤^c` and small `gA`. -/
theorem gaugeY_quad_gauge {N : ℕ} [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hN : 1 ≤ N) (h : ℕ)
    (h28 : 28 ≤ 2 * h + 1) (rM : ℝ) (hrM : 0 < rM) :
    ∃ c Cb₁ Cb₂ c' : ℝ, 0 < c ∧ 0 ≤ Cb₁ ∧ 0 ≤ Cb₂ ∧ 0 < c' ∧ ∀ (S : SeqDom), hS S = h → ∀ {n : ℕ} (hn : n < S.k)
      (mw : ℕ) (hmw : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)
      {hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM}
      {hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R}
      {ΩD : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))} (hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR ΩD) [Fact (S.IsWide ΩD)],
      (∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) → 2 * S.L ≤ (walkSeq S n mw hmw hC).R →
      2 * (S.L : ℝ) ≤ (((walkSeq S n mw hmw hC).R * S.L ^ mw : ℕ) : ℝ) → S.L ^ 3 ≤ S.L ^ mw → 8 ≤ S.R →
      ∀ {RW : ℕ} (𝔔 : DomFamily (S := walkSeq S n mw hmw hC) (hM := hM) (hR := hR) (N := N)),
      (∀ q, 𝔔 q 0 ⊆ QSmall G c 9 q) → ∀ (hG : G.LieInput)
      (U : Config N (SequenceAverages.N0 (walkSeq S n mw hmw hC)))
        (v : Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) ×
          Form2 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) ×
          Form0 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) ×
          Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)))
        (u : Site (SequenceAverages.N0 (walkSeq S n mw hmw hC)) → (Matrix (Fin N) (Fin N) ℂ)ˣ),
      (∀ x, u x ∈ G.carrier) →
      ∀ (cset : Finset (Fin 4 × CoarseL (hS S) S.mT S.k n)) (bset : Finset (Fin 4 × FineL (hS S) S.mT S.k n)),
      (∀ c ∈ cset, c ∈ cO S n) → ∀ (q : Cube (walkSeq S n mw hmw hC) hM hR),
      (toDomainsDirichlet _ hM hR hD).InD q → q.1 = n → Quad.move U v ∈ 𝔔 q 0 → (Quad.move U v).gauge u ∈ 𝔔 q 0 →
      ∀ (yl : Site (nn (hS S) S.mT S.k n)),
      (⋃ z ∈ DeltaP yl (hS S), blockN S n z) ⊆ enl (S := walkSeq S n mw hmw hC) q 1 →
      ∀ (g : ℝ) (A : Form1 N (nn (hS S) S.mT S.k n)), (∀ ν z, A ν z ∈ G.lieC) →
      (1 + 2 * Lr (hS S) ^ 3 * Cb₁) * ‖(g : ℂ) • A‖ < a7 (hS S) rM →
      (1 + 2 * Lr (hS S) ^ 3 * Cb₂) * ‖(g : ℂ) • A‖ ≤ a7 (hS S) rM →
      (1 + 2 * Lr (hS S) ^ 3 * Cb₁) * ‖(g : ℂ) • A‖ +
        2 * Lr (hS S) ^ 3 * (Cul (hS S) rM * ((1 + 2 * Lr (hS S) ^ 3 * Cb₁) * ‖(g : ℂ) • A‖) ^ 2) ≤ c' →
      gaugeTerm (Vq (hS S) S.mT S.k ((Quad.move U v).gauge u).U n)
          (BprimeW cset bset rM (Vq (hS S) S.mT S.k ((Quad.move U v).gauge u).U n)
            ((g : ℂ) • AdF (u ∘ SFCov.ups (hS S) S.mT S.k n) A)) yl (hS S) =
        gaugeTerm (Vq (hS S) S.mT S.k (Quad.move U v).U n)
          (BprimeW cset bset rM (Vq (hS S) S.mT S.k (Quad.move U v).U n) ((g : ℂ) • A)) yl (hS S) := by
  have hh : 1 ≤ h := by omega
  obtain ⟨c₂, hc₂, Hg⟩ := goodAt_small G hGc hN h hh
  obtain ⟨c₃, c', hc₃, hc', Hm⟩ := goodAt_moved_small G hGc hN h hh
  obtain ⟨c₄, Cb₁, hc₄, hCb₁, HB⟩ := box_Bprime_cube G hGc hN h h28 rM hrM
  obtain ⟨c₅, Cb₂, hc₅, hCb₂, HC⟩ := central_Bprime_cube_gauge G hGc hN h h28 rM hrM
  refine ⟨min (min c₂ c₃) (min c₄ c₅), Cb₁, Cb₂, c', lt_min (lt_min hc₂ hc₃) (lt_min hc₄ hc₅), hCb₁, hCb₂, hc', ?_⟩
  intro S hSh n hn mw hmw hC hM hR ΩD hD hWD hlev hR2 hRM hML hR8 RW 𝔔 h𝔔 hG U v u hu cset bset hcO q hq hqn hΦ hΦu yl
    hbox g A hA hA1 hA2 hAc
  have hn4 : 4 * hS S + 2 ≤ nn (hS S) S.mT S.k n := by have := hlev n; omega
  have hgA : ∀ ν z, ((g : ℂ) • A) ν z ∈ G.lieC := fun ν z => (G.lieCSubmodule hG).smul_mem _ (hA ν z)
  set w := u ∘ SFCov.ups (hS S) S.mT S.k n with hwd
  have hw : ∀ z, w z ∈ G.carrier := fun z => hu _
  set V := Vq (hS S) S.mT S.k (Quad.move U v).U n with hVd
  have hV : Vq (hS S) S.mT S.k ((Quad.move U v).gauge u).U n = V.gauge w :=
    Vq_gauge (hS S) S.mT S.k (Quad.move U v).U u hn.le
  have hsm : (g : ℂ) • AdF w A = AdF w ((g : ℂ) • A) := (CoreLean.RetainedUnit.AdF_smul_form _ _ _).symm
  set B' := BprimeW cset bset rM V ((g : ℂ) • A) with hB'd
  -- the smallness at `□`
  obtain ⟨α, α₁, hα, hα₁, hαc', U0, B, hUB0, hSW⟩ := h𝔔 q hΦ
  rw [hqn] at hSW
  have hbox9 : (⋃ z ∈ DeltaP yl (hS S), blockN S n z) ⊆ enl (S := walkSeq S n mw hmw hC) q 9 :=
    hbox.trans (CoreLean.WalkFamilies.enl_mono q (by norm_num))
  have h𝔔4 : ∀ q, 𝔔 q 0 ⊆ QSmall G c₄ 9 q := fun q _ hx =>
    qSmall_mono_c ((min_le_right _ _).trans (min_le_left _ _)) (h𝔔 q hx)
  have h𝔔5 : ∀ q, 𝔔 q 0 ⊆ QSmall G c₅ 9 q := fun q _ hx =>
    qSmall_mono_c ((min_le_right _ _).trans (min_le_right _ _)) (h𝔔 q hx)
  have HB' := HB S hSh hn mw hmw hC hD hlev hR2 hRM hML hR8 (RW := RW) 𝔔 h𝔔4 U v cset bset hcO q hq hΦ yl hbox
  -- `B'` on the bonds of `Δ'(y)` is covariant
  have hcov : ∀ ν z, z ∈ DeltaP yl (hS S) →
      BprimeW cset bset rM (V.gauge w) (AdF w ((g : ℂ) • A)) ν z = AdF w B' ν z := by
    intro ν z hzD
    by_cases hz : (ν, z) ∈ cb (hS S) S.mT S.k n '' (cset : Set (Fin 4 × CoarseL (hS S) S.mT S.k n))
    · obtain ⟨c₀, hc₀m, e⟩ := hz
      have hc₀ : c₀ ∈ cset := Finset.mem_coe.1 hc₀m
      have hν : (cb (hS S) S.mT S.k n c₀).1 = ν := congrArg Prod.fst e
      have hz' : (cb (hS S) S.mT S.k n c₀).2 = z := congrArg Prod.snd e
      subst hν hz'
      have hx1 : LayerBump.initialFine (oldSeq S n) (lbc hn ⟨c₀, hcO c₀ hc₀⟩) ∈
          enl (S := walkSeq S n mw hmw hC) q 1 :=
        hbox (Set.mem_biUnion hzD (cm_lbOf_mem hn (central_mem_bO S hn c₀ (hcO c₀ hc₀))))
      have hfe : ∀ c' (hc' : c' ∈ cO S n), (c' = c₀ ∨ BondBc (RetainedUnit.cm (hS S) S.mT S.k n c₀) (hS S) c₀.1
          (cb (hS S) S.mT S.k n c').1 (cb (hS S) S.mT S.k n c').2) →
          LayerBump.initialFine (oldSeq S n) (lbc hn ⟨c', hc'⟩) ∈ enl (S := walkSeq S n mw hmw hC) q 5 := by
        intro c' hc' hr
        rcases hr with e' | hb
        · subst e'
          exact CoreLean.WalkFamilies.enl_mono q (by norm_num) hx1
        · have h2 := box_of_lbc_enl mw hmw hC hn hlev hD (three_L_le S hML) (r := 1) (by omega) hq
            ⟨c₀, hcO c₀ hc₀⟩ hx1
          exact CoreLean.WalkFamilies.enl_mono q (by norm_num) (h2 (bond_mem_boxR hn hb (central_mem_bO S hn c' hc')))
      have H := (HC S hSh hn mw hmw hC hD hlev hR2 hRM hML hR8 (RW := RW) 𝔔 h𝔔5 hG U v u hu cset bset hcO c₀ hc₀ q hq
        hΦ hΦu hfe ((g : ℂ) • A) hgA hA2).2
      rw [hV] at H
      exact H
    · rw [BprimeW_apply_not_central cset bset rM _ _ hz, restrictStarW_gauge]
      show Ad (w z) (restrictStarW cset bset ((g : ℂ) • A) ν z) = Ad (w z) (B' ν z)
      rw [hB'd, BprimeW_apply_not_central cset bset rM _ _ hz]
  -- the goodness of `V` and of `e^{iB'}V` at `y`
  have hg1 := Hg (walkSeq S n mw hmw hC) hSh hlev hn.le hα hα₁
    (hαc'.trans_le ((min_le_left _ _).trans (min_le_left _ _))) hSW (Quad.move U v).U hUB0 yl hbox9
  have hg2 := Hm (walkSeq S n mw hmw hC) hSh hlev hn.le hα hα₁
    (hαc'.trans_le ((min_le_left _ _).trans (min_le_right _ _))) hSW (Quad.move U v).U hUB0 yl hbox9 B'
    (fun ρ z hz => ((HB' ρ z (inBc_deltaP hz.1)).1 ((g : ℂ) • A) hA1.le).trans hAc)
  rw [hV, hsm]
  rw [gaugeTerm_local hn4 (fun μ z _ _ => rfl) (B' := AdF w B') (fun μ z hz _ => hcov μ z (inBc_deltaP (μ := 0)
    (Or.inl hz)))]
  refine gaugeTerm_gauge V w B' yl (hS S) (K := 1) (ρ := 1 / 1024) zero_le_one (fun X => ?_)
    (fun x i => hg1.expsG_le x i) (fun x i => hg2.expsG_le x i) (by norm_num) (by norm_num)
  rw [GaugeGroup.opNorm_Ad (hw yl), one_mul]

end WalkFamilies
end CoreLean
