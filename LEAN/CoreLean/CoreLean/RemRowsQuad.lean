module

public import CoreLean.RemBondSmall
public import CoreLean.RemBprimeBound
public import CoreLean.RemRowGeom

@[expose] public section

/-! # `B'` at the central bonds of the rows of `Z(σ)` at an admissible quadruple

The proof of `lem:remainder-local`(ii): at a quadruple admissible on `Y(σ)` for a family `𝔔` with `𝔔(□, 0)` small on
`□̃⁹`, and at a bond `c₀ ∈ 𝖼(𝒪)` whose central bond starts in `Z(σ)`, the cube `□` of `central_row_cube` carries the
smallness of `lem:unit-maps` at `c₀` and at its neighbours (`bond_small_of_admissible` with `r = 5`), so that
* `‖CB̃‖_{c₀} ≤ (1 + K)‖B̃‖` and `‖B'(b₀(c₀))‖ ≤ (1 + K)‖B̃‖ + 2L³C_ul((1 + K)‖B̃‖)²` for `(1 + K)‖B̃‖ ≤ a₇`
  (`Bprime_central_small_bound`);
* `w ↦ B'(b₀(c₀))` at the quadruples `Quad.move U (v + φw)` and at a holomorphic `B̃(w)` with `(1 + K)‖B̃(0)‖ < a₇` is
  holomorphic at `0` (`Bprime_quad_central_analyticAt`).
* `central_Bprime_cube`, `row_Bprime_quad`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SFBounds BlockFormDirichlet WalkBridge PartitionUnity
  SequenceOperators CompressedInverse RetainedUnit ConcretePairing MultiscaleAverages RetainedGauge

/-- **`B'` at the central bond of a bond `c₀ ∈ c'`**: bound and holomorphy at a quadruple in `𝔔(□, 0)` for a cube `□`
whose `□̃⁵` contains the first ends of `b₀(c₀)` and of the central bonds in `B¹(c₀)`. -/
theorem central_Bprime_cube {N : ℕ} [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hN : 1 ≤ N) (h : ℕ)
    (h28 : 28 ≤ 2 * h + 1) (rM : ℝ) (hrM : 0 < rM) :
    ∃ c Cb : ℝ, 0 < c ∧ 0 ≤ Cb ∧ ∀ (S : SeqDom), hS S = h → ∀ {n : ℕ} (hn : n < S.k) (mw : ℕ)
      (hmw : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)
      {hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM}
      {hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R}
      {ΩD : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))} (hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR ΩD) [Fact (S.IsWide ΩD)],
      (∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) → 2 * S.L ≤ (walkSeq S n mw hmw hC).R →
      2 * (S.L : ℝ) ≤ (((walkSeq S n mw hmw hC).R * S.L ^ mw : ℕ) : ℝ) → S.L ^ 3 ≤ S.L ^ mw → 8 ≤ S.R →
      ∀ {RW : ℕ} (𝔔 : DomFamily (S := walkSeq S n mw hmw hC) (hM := hM) (hR := hR) (N := N)),
      (∀ q, 𝔔 q 0 ⊆ QSmall G c 9 q) →
      ∀ (U : Config N (SequenceAverages.N0 (walkSeq S n mw hmw hC)))
        (v : Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) ×
          Form2 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) ×
          Form0 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) ×
          Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC))),
      ∀ (cset : Finset (Fin 4 × CoarseL (hS S) S.mT S.k n)) (bset : Finset (Fin 4 × FineL (hS S) S.mT S.k n))
        (hcO : ∀ c ∈ cset, c ∈ cO S n) (c₀ : Fin 4 × CoarseL (hS S) S.mT S.k n) (hc₀ : c₀ ∈ cset),
      ∀ (q : Cube (walkSeq S n mw hmw hC) hM hR), (toDomainsDirichlet _ hM hR hD).InD q → Quad.move U v ∈ 𝔔 q 0 →
      (∀ c' (hc' : c' ∈ cO S n), (c' = c₀ ∨ BondBc (RetainedUnit.cm (hS S) S.mT S.k n c₀) (hS S) c₀.1
          (cb (hS S) S.mT S.k n c').1 (cb (hS S) S.mT S.k n c').2) →
        LayerBump.initialFine (oldSeq S n) (lbc hn ⟨c', hc'⟩) ∈ enl (S := walkSeq S n mw hmw hC) q 5) →
      (∀ Bt : Form1 N (nn (hS S) S.mT S.k n),
        normC (RetainedUnit.cm (hS S) S.mT S.k n c₀) (hS S) c₀.1
            (CmapW cset bset (Vq (hS S) S.mT S.k (Quad.move U v).U n) Bt) ≤
          (1 + 2 * Lr (hS S) ^ 3 * Cb) * ‖Bt‖ ∧
        ((1 + 2 * Lr (hS S) ^ 3 * Cb) * ‖Bt‖ ≤ a7 (hS S) rM →
        ‖BprimeW cset bset rM (Vq (hS S) S.mT S.k (Quad.move U v).U n) Bt (cb (hS S) S.mT S.k n c₀).1
            (cb (hS S) S.mT S.k n c₀).2‖ ≤
          (1 + 2 * Lr (hS S) ^ 3 * Cb) * ‖Bt‖ +
            2 * Lr (hS S) ^ 3 * (Cul (hS S) rM * ((1 + 2 * Lr (hS S) ^ 3 * Cb) * ‖Bt‖) ^ 2))) ∧
      (∀ {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]
        (φ : W →L[ℂ] (Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) ×
          Form2 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) ×
          Form0 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) ×
          Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC))))
        (Bf : W → Form1 N (nn (hS S) S.mT S.k n)), AnalyticAt ℂ Bf 0 →
        (1 + 2 * Lr (hS S) ^ 3 * Cb) * ‖Bf 0‖ < a7 (hS S) rM →
        AnalyticAt ℂ (fun w => BprimeW cset bset rM (Vq (hS S) S.mT S.k (Quad.move U (v + φ w)).U n) (Bf w)
          (cb (hS S) S.mT S.k n c₀).1 (cb (hS S) S.mT S.k n c₀).2) 0) := by
  have hh : 1 ≤ h := by omega
  obtain ⟨c₁, hc₁, hA⟩ := Bprime_quad_central_analyticAt G hGc hN h hh rM hrM
  obtain ⟨c₂, Cb, hc₂, hCb, hBd⟩ := Bprime_central_small_bound G hGc hN h h28 rM hrM
  refine ⟨min c₁ c₂, Cb, lt_min hc₁ hc₂, hCb, ?_⟩
  intro S hSh n hn mw hmw hC hM hR ΩD hD hWD hlev hR2 hRM hML hR8 RW 𝔔 h𝔔 U v cset bset hcO c₀ hc₀ q hq hΦ hfe
  have hloc : ∀ c' ∈ cset, (c' = c₀ ∨ BondBc (RetainedUnit.cm (hS S) S.mT S.k n c₀) (hS S) c₀.1
      (cb (hS S) S.mT S.k n c').1 (cb (hS S) S.mT S.k n c').2) →
      ∃ hc' : c' ∈ cO S n, ∃ q : Cube (walkSeq S n mw hmw hC) hM hR,
        (toDomainsDirichlet _ hM hR hD).InD q ∧ Quad.move U v ∈ 𝔔 q 0 ∧
        LayerBump.initialFine (oldSeq S n) (lbc hn ⟨c', hc'⟩) ∈ enl (S := walkSeq S n mw hmw hC) q 5 :=
    fun c' hc' hr => ⟨hcO c' hc', q, hq, hΦ, hfe c' (hcO c' hc') hr⟩
  have hsm : ∀ c' ∈ cset, (c' = c₀ ∨ BondBc (RetainedUnit.cm (hS S) S.mT S.k n c₀) (hS S) c₀.1
      (cb (hS S) S.mT S.k n c').1 (cb (hS S) S.mT S.k n c').2) →
      ∃ (Q : Set (Site (SequenceAverages.N0 (walkSeq S n mw hmw hC))))
        (U0 : Config N (SequenceAverages.N0 (walkSeq S n mw hmw hC)))
        (B : Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC))) (α α₁ : ℝ), 0 ≤ α ∧ 0 ≤ α₁ ∧ α + α₁ < c₂ ∧
        SmallWith G (walkSeq S n mw hmw hC) n Q U0 B α α₁ ∧
        (∀ μ x, x ∈ Q → x + unit _ μ ∈ Q → (Quad.move U v).U μ x = AverageHolo.moveC U0 B μ x) ∧
        (⋃ z ∈ DeltaP (RetainedUnit.cm (hS S) S.mT S.k n c') (hS S), blockN S n z) ⊆ Q := by
    intro c' hc' hr
    obtain ⟨α, α₁, hα, hα₁, hαc, U0, B, hUB0, hSW, hbox⟩ := bond_small_of_admissible G S hn mw hmw hC hD hlev
      hR2 hRM hML (r := 5) (by norm_num) (by omega) q hq (Quad.move U v) (h𝔔 q hΦ) ⟨c', hcO c' hc'⟩
      (hfe c' (hcO c' hc') hr)
    exact ⟨_, U0, B, α, α₁, hα, hα₁, hαc.trans_le (min_le_right _ _), hSW, hUB0, hbox⟩
  have hBd' := hBd (walkSeq S n mw hmw hC) hSh hlev hn (Quad.move U v).U cset bset hc₀ hsm
  refine ⟨hBd', fun φ Bf hBf hBa => ?_⟩
  have h𝔔' : ∀ q, 𝔔 q 0 ⊆ QSmall G c₁ 9 q := fun q _ hx => qSmall_mono_c (min_le_left _ _) (h𝔔 q hx)
  exact hA S hSh hn mw hmw hC hD hlev hR2 hRM hML (r := 5) (by norm_num) (by omega) (RW := RW) 𝔔 h𝔔' U v φ cset bset c₀ hc₀
    hloc Bf hBf (((hBd' (Bf 0)).1).trans_lt hBa)

/-- **`B'` at the central bond of a row of `Z(σ)`**: bound and holomorphy at a quadruple admissible on `Y(σ)`. -/
theorem row_Bprime_quad {N : ℕ} [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hN : 1 ≤ N) (h : ℕ)
    (h28 : 28 ≤ 2 * h + 1) (rM : ℝ) (hrM : 0 < rM) :
    ∃ c Cb : ℝ, 0 < c ∧ 0 ≤ Cb ∧ ∀ (S : SeqDom), hS S = h → ∀ {n : ℕ} (hn : n < S.k) (mw : ℕ)
      (hmw : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)
      {hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM}
      {hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R}
      {ΩD : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))} (hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR ΩD) [Fact (S.IsWide ΩD)],
      (∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) → 2 * S.L ≤ (walkSeq S n mw hmw hC).R →
      2 * (S.L : ℝ) ≤ (((walkSeq S n mw hmw hC).R * S.L ^ mw : ℕ) : ℝ) → S.L ^ 3 ≤ S.L ^ mw → 8 ≤ S.R →
      ∀ {RW : ℕ} (𝔔 : DomFamily (S := walkSeq S n mw hmw hC) (hM := hM) (hR := hR) (N := N)),
      (∀ q, 𝔔 q 0 ⊆ QSmall G c 9 q) →
      ∀ {m : ℕ} {Yc σ : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))}
        (U : Config N (SequenceAverages.N0 (walkSeq S n mw hmw hC)))
        (v : Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) ×
          Form2 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) ×
          Form0 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) ×
          Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC))),
      Admissible hD RW 𝔔 (YSigma (S := walkSeq S n mw hmw hC) m n Yc σ) (Quad.move U v) →
      ∀ (cset : Finset (Fin 4 × CoarseL (hS S) S.mT S.k n)) (bset : Finset (Fin 4 × FineL (hS S) S.mT S.k n))
        (hcO : ∀ c ∈ cset, c ∈ cO S n) (c₀ : Fin 4 × CoarseL (hS S) S.mT S.k n) (hc₀ : c₀ ∈ cset),
      (lbc hn ⟨c₀, hcO c₀ hc₀⟩).val.2.1 ∈ ZSigma (S := walkSeq S n mw hmw hC) hD m n Yc σ →
      (∀ Bt : Form1 N (nn (hS S) S.mT S.k n),
        normC (RetainedUnit.cm (hS S) S.mT S.k n c₀) (hS S) c₀.1
            (CmapW cset bset (Vq (hS S) S.mT S.k (Quad.move U v).U n) Bt) ≤
          (1 + 2 * Lr (hS S) ^ 3 * Cb) * ‖Bt‖ ∧
        ((1 + 2 * Lr (hS S) ^ 3 * Cb) * ‖Bt‖ ≤ a7 (hS S) rM →
        ‖BprimeW cset bset rM (Vq (hS S) S.mT S.k (Quad.move U v).U n) Bt (cb (hS S) S.mT S.k n c₀).1
            (cb (hS S) S.mT S.k n c₀).2‖ ≤
          (1 + 2 * Lr (hS S) ^ 3 * Cb) * ‖Bt‖ +
            2 * Lr (hS S) ^ 3 * (Cul (hS S) rM * ((1 + 2 * Lr (hS S) ^ 3 * Cb) * ‖Bt‖) ^ 2))) ∧
      (∀ {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]
        (φ : W →L[ℂ] (Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) ×
          Form2 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) ×
          Form0 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) ×
          Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC))))
        (Bf : W → Form1 N (nn (hS S) S.mT S.k n)), AnalyticAt ℂ Bf 0 →
        (1 + 2 * Lr (hS S) ^ 3 * Cb) * ‖Bf 0‖ < a7 (hS S) rM →
        AnalyticAt ℂ (fun w => BprimeW cset bset rM (Vq (hS S) S.mT S.k (Quad.move U (v + φ w)).U n) (Bf w)
          (cb (hS S) S.mT S.k n c₀).1 (cb (hS S) S.mT S.k n c₀).2) 0) := by
  obtain ⟨c, Cb, hc, hCb, H⟩ := central_Bprime_cube G hGc hN h h28 rM hrM
  refine ⟨c, Cb, hc, hCb, ?_⟩
  intro S hSh n hn mw hmw hC hM hR ΩD hD hWD hlev hR2 hRM hML hR8 RW 𝔔 h𝔔 m Yc σ U v hadm cset bset hcO c₀ hc₀ hZ
  -- the cube of the row
  obtain ⟨q, hq, h9, hfe⟩ := central_row_cube mw hmw hC hn hlev (three_L_le S hML) (by omega) ⟨c₀, hcO c₀ hc₀⟩ hZ
  exact H S hSh hn mw hmw hC hD hlev hR2 hRM hML hR8 (RW := RW) 𝔔 h𝔔 U v cset bset hcO c₀ hc₀ q hq
    (hadm q 0 hq (Nat.zero_le _) h9) hfe


/-- **`B'` at the bonds of the box of a site**: bound and holomorphy at a quadruple in `𝔔(□, 0)` for a cube `□` whose
`□̃¹` contains the box. -/
theorem box_Bprime_cube {N : ℕ} [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hN : 1 ≤ N) (h : ℕ)
    (h28 : 28 ≤ 2 * h + 1) (rM : ℝ) (hrM : 0 < rM) :
    ∃ c Cb : ℝ, 0 < c ∧ 0 ≤ Cb ∧ ∀ (S : SeqDom), hS S = h → ∀ {n : ℕ} (hn : n < S.k) (mw : ℕ)
      (hmw : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)
      {hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM}
      {hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R}
      {ΩD : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))} (hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR ΩD) [Fact (S.IsWide ΩD)],
      (∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) → 2 * S.L ≤ (walkSeq S n mw hmw hC).R →
      2 * (S.L : ℝ) ≤ (((walkSeq S n mw hmw hC).R * S.L ^ mw : ℕ) : ℝ) → S.L ^ 3 ≤ S.L ^ mw → 8 ≤ S.R →
      ∀ {RW : ℕ} (𝔔 : DomFamily (S := walkSeq S n mw hmw hC) (hM := hM) (hR := hR) (N := N)),
      (∀ q, 𝔔 q 0 ⊆ QSmall G c 9 q) →
      ∀ (U : Config N (SequenceAverages.N0 (walkSeq S n mw hmw hC)))
        (v : Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) ×
          Form2 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) ×
          Form0 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) ×
          Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC))),
      ∀ (cset : Finset (Fin 4 × CoarseL (hS S) S.mT S.k n)) (bset : Finset (Fin 4 × FineL (hS S) S.mT S.k n))
        (hcO : ∀ c ∈ cset, c ∈ cO S n) (q : Cube (walkSeq S n mw hmw hC) hM hR),
      (toDomainsDirichlet _ hM hR hD).InD q → Quad.move U v ∈ 𝔔 q 0 →
      ∀ (yl : Site (nn (hS S) S.mT S.k n)),
      (⋃ z ∈ DeltaP yl (hS S), blockN S n z) ⊆ enl (S := walkSeq S n mw hmw hC) q 1 →
      ∀ (ν : Fin 4) (z : Site (nn (hS S) S.mT S.k n)), z ∈ DeltaP yl (hS S) →
      (∀ Bt : Form1 N (nn (hS S) S.mT S.k n),
        ((1 + 2 * Lr (hS S) ^ 3 * Cb) * ‖Bt‖ ≤ a7 (hS S) rM →
        ‖BprimeW cset bset rM (Vq (hS S) S.mT S.k (Quad.move U v).U n) Bt ν z‖ ≤
          (1 + 2 * Lr (hS S) ^ 3 * Cb) * ‖Bt‖ +
            2 * Lr (hS S) ^ 3 * (Cul (hS S) rM * ((1 + 2 * Lr (hS S) ^ 3 * Cb) * ‖Bt‖) ^ 2))) ∧
      (∀ {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]
        (φ : W →L[ℂ] (Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) ×
          Form2 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) ×
          Form0 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) ×
          Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC))))
        (Bf : W → Form1 N (nn (hS S) S.mT S.k n)), AnalyticAt ℂ Bf 0 →
        (1 + 2 * Lr (hS S) ^ 3 * Cb) * ‖Bf 0‖ < a7 (hS S) rM →
        AnalyticAt ℂ (fun w => BprimeW cset bset rM (Vq (hS S) S.mT S.k (Quad.move U (v + φ w)).U n) (Bf w)
          ν z) 0) := by
  obtain ⟨c, Cb, hc, hCb, H⟩ := central_Bprime_cube G hGc hN h h28 rM hrM
  refine ⟨c, Cb, hc, hCb, ?_⟩
  intro S hSh n hn mw hmw hC hM hR ΩD hD hWD hlev hR2 hRM hML hR8 RW 𝔔 h𝔔 U v cset bset hcO q hq hΦ yl hbox ν z hzD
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
    have H' := H S hSh hn mw hmw hC hD hlev hR2 hRM hML hR8 (RW := RW) 𝔔 h𝔔 U v cset bset hcO c₀ hc₀ q hq hΦ hfe
    exact ⟨fun Bt => (H'.1 Bt).2, H'.2⟩
  · refine ⟨fun Bt _ => ?_, fun φ Bf hBf _ => ?_⟩
    · have h1 := norm_BprimeW_not_central_le cset bset rM (Vq (hS S) S.mT S.k (Quad.move U v).U n) Bt hz
      have hL0 : 0 ≤ Lr (hS S) := (Lr_pos (hS S)).le
      have hCul : 0 ≤ Cul (hS S) rM := by unfold Cul; positivity
      have hK0 : 0 ≤ 2 * Lr (hS S) ^ 3 * Cb := by positivity
      have h2 : ‖Bt‖ ≤ (1 + 2 * Lr (hS S) ^ 3 * Cb) * ‖Bt‖ := by
        have := norm_nonneg Bt
        nlinarith only [this, hK0]
      have h3 : 0 ≤ 2 * Lr (hS S) ^ 3 * (Cul (hS S) rM * ((1 + 2 * Lr (hS S) ^ 3 * Cb) * ‖Bt‖) ^ 2) := by
        positivity
      linarith only [h1, h2, h3]
    · have e : (fun w => BprimeW cset bset rM (Vq (hS S) S.mT S.k (Quad.move U (v + φ w)).U n) (Bf w) ν z) =
          fun w => restrictStarW cset bset (Bf w) ν z :=
        funext fun w => BprimeW_apply_not_central cset bset rM _ (Bf w) hz
      rw [e]
      have hc : AnalyticAt ℂ (fun w => Bf w ν z) 0 := analyticAt_pi_iff.1 (analyticAt_pi_iff.1 hBf ν) z
      classical
      unfold restrictStarW
      split_ifs
      · exact hc
      · exact analyticAt_const

end WalkFamilies
end CoreLean
