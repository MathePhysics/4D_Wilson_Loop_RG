import CoreLean.RemRowsQuad
import CoreLean.RemBondHypQuad
import CoreLean.RemBprimeMem
import CoreLean.RemRowsGauge
import CoreLean.RemDtGauge

/-! # `B'` at the central bond of a cube: values in `𝔤^c` and covariance

`lem:remainder-local`(ii), invariance, for a gauge transformation `u` with values in `G` (F601): at a bond `c₀ ∈ c'`
whose central bond and the central bonds of the bonds `c'` near it lie in `□̃⁵` of a cube `□` of the domain, with the
quadruple `Φ = Quad.move U v` and its transform `Φ^u` both in `𝔔(□, 0)`:
* `Mⁿ(Φ.U)` and `Mⁿ(Φ^u.U) = Mⁿ(Φ.U)^w`, `w = u ∘ ups_n`, satisfy `BondHyp` at `c₀` and at those `c'`
  (`bondHyp_of_QSmall`, `Vq_gauge`);
* `B'(gA)(b₀(c₀))` is in `𝔤^c` for `A` with values in `𝔤^c` (`BprimeW_mem_central`), and
  `B'_{Φ^u}((gA)^w)(b₀(c₀)) = Ad_{w(b₀₋)}B'_Φ(gA)(b₀(c₀))` (`BprimeW_gauge_at`, `Dt_gauge_G`), for
  `(1 + K)‖gA‖ ≤ a₇`.
* `central_Bprime_cube_gauge`, `AdF_smul`, `rows_quad_gauge`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SFBounds BlockFormDirichlet WalkBridge PartitionUnity
  SequenceOperators CompressedInverse RetainedUnit ConcretePairing MultiscaleAverages RetainedGauge RelativeAverage

/-- **`B'` at the central bond of a cube: in `𝔤^c` and covariant** under a gauge transformation with values in `G`
which keeps the quadruple in `𝔔(□, 0)`. -/
theorem central_Bprime_cube_gauge {N : ℕ} [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hN : 1 ≤ N)
    (h : ℕ) (h28 : 28 ≤ 2 * h + 1) (rM : ℝ) (hrM : 0 < rM) :
    ∃ c Cb : ℝ, 0 < c ∧ 0 ≤ Cb ∧ ∀ (S : SeqDom), hS S = h → ∀ {n : ℕ} (hn : n < S.k) (mw : ℕ)
      (hmw : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)
      {hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM}
      {hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R}
      (hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR
        (Set.univ : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT)))),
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
      ∀ (cset : Finset (Fin 4 × CoarseL (hS S) S.mT S.k n)) (bset : Finset (Fin 4 × FineL (hS S) S.mT S.k n))
        (hcO : ∀ c ∈ cset, c ∈ cO S n) (c₀ : Fin 4 × CoarseL (hS S) S.mT S.k n) (hc₀ : c₀ ∈ cset),
      ∀ (q : Cube (walkSeq S n mw hmw hC) hM hR), (toDomainsDirichlet _ hM hR hD).InD q →
      Quad.move U v ∈ 𝔔 q 0 → (Quad.move U v).gauge u ∈ 𝔔 q 0 →
      (∀ c' (hc' : c' ∈ cO S n), (c' = c₀ ∨ BondBc (RetainedUnit.cm (hS S) S.mT S.k n c₀) (hS S) c₀.1
          (cb (hS S) S.mT S.k n c').1 (cb (hS S) S.mT S.k n c').2) →
        LayerBump.initialFine (oldSeq S n) (lbc hn ⟨c', hc'⟩) ∈ enl (S := walkSeq S n mw hmw hC) q 5) →
      ∀ Bt : Form1 N (nn (hS S) S.mT S.k n), (∀ ν z, Bt ν z ∈ G.lieC) →
      (1 + 2 * Lr (hS S) ^ 3 * Cb) * ‖Bt‖ ≤ a7 (hS S) rM →
      BprimeW cset bset rM (Vq (hS S) S.mT S.k (Quad.move U v).U n) Bt (cb (hS S) S.mT S.k n c₀).1
          (cb (hS S) S.mT S.k n c₀).2 ∈ G.lieC ∧
      BprimeW cset bset rM (Vq (hS S) S.mT S.k ((Quad.move U v).gauge u).U n)
          (AdF (u ∘ SFCov.ups (hS S) S.mT S.k n) Bt) (cb (hS S) S.mT S.k n c₀).1 (cb (hS S) S.mT S.k n c₀).2 =
        Ad (u (SFCov.ups (hS S) S.mT S.k n (cb (hS S) S.mT S.k n c₀).2))
          (BprimeW cset bset rM (Vq (hS S) S.mT S.k (Quad.move U v).U n) Bt (cb (hS S) S.mT S.k n c₀).1
            (cb (hS S) S.mT S.k n c₀).2) := by
  have hh : 1 ≤ h := by omega
  obtain ⟨c₂, Cb, hc₂, hCb, hBd⟩ := Bprime_central_small_bound G hGc hN h h28 rM hrM
  obtain ⟨c₃, hc₃, HB⟩ := bondHyp_of_QSmall G hGc hN h hh rM hrM
  obtain ⟨rl, hrl, -, hL⟩ := log_mem_lie G hGc
  have hLog : ∀ W : (Matrix (Fin N) (Fin N) ℂ)ˣ, W ∈ G.carrier → ‖(W : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ rl →
      (1 / Complex.I : ℂ) • LogM (W : Matrix (Fin N) (Fin N) ℂ) ∈ G.lie := fun W hW hWr =>
    (hL W hW rl hWr le_rfl).1
  refine ⟨min c₂ c₃, Cb, lt_min hc₂ hc₃, hCb, ?_⟩
  intro S hSh n hn mw hmw hC hM hR hD hlev hR2 hRM hML hR8 RW 𝔔 h𝔔 hG U v u hu cset bset hcO c₀ hc₀ q hq hΦ hΦu
    hfe Bt hBt hBa
  have hn4 : 4 * hS S + 2 ≤ nn (hS S) S.mT S.k n := by have := hlev n; omega
  have hQ3 : ∀ Ψ ∈ 𝔔 q 0, Ψ ∈ QSmall G c₃ 9 q := fun Ψ hΨ => qSmall_mono_c (min_le_right _ _) (h𝔔 q hΨ)
  -- `BondHyp` at `Mⁿ(Φ.U)` and at `Mⁿ(Φ^u.U)` at `c₀` and its neighbours
  have hH : ∀ Ψ ∈ 𝔔 q 0, ∀ c' ∈ cset, (c' = c₀ ∨ BondBc (RetainedUnit.cm (hS S) S.mT S.k n c₀) (hS S) c₀.1
      (cb (hS S) S.mT S.k n c').1 (cb (hS S) S.mT S.k n c').2) →
      ∃ (w : Site (nn (hS S) S.mT S.k n) → (Matrix (Fin N) (Fin N) ℂ)ˣ) (A' : Form1 N (nn (hS S) S.mT S.k n)),
        BondHyp G (hS S) rM (RetainedUnit.cm (hS S) S.mT S.k n c') c'.1 (Vq (hS S) S.mT S.k Ψ.U n) w A' :=
    fun Ψ hΨ c' hc' hr => HB S hSh hn mw hmw hC hD hlev hR2 hRM hML (r := 5) (by norm_num) (by omega) q hq Ψ
      (hQ3 Ψ hΨ) ⟨c', hcO c' hc'⟩ (hfe c' (hcO c' hc') hr)
  -- the smallness of `CB̃` at `c₀`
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
      hR2 hRM hML (r := 5) (by norm_num) (by omega) q hq (Quad.move U v)
      (qSmall_mono_c (min_le_left _ _) (h𝔔 q hΦ)) ⟨c', hcO c' hc'⟩ (hfe c' (hcO c' hc') hr)
    exact ⟨_, U0, B, α, α₁, hα, hα₁, hαc, hSW, hUB0, hbox⟩
  have hCs := ((hBd (walkSeq S n mw hmw hC) hSh hlev hn (Quad.move U v).U cset bset hc₀ hsm Bt).1).trans hBa
  obtain ⟨w₁, A₁, H₁⟩ := hH _ hΦ c₀ hc₀ (Or.inl rfl)
  obtain ⟨w₂, A₂, H₂⟩ := hH _ hΦu c₀ hc₀ (Or.inl rfl)
  refine ⟨BprimeW_mem_central hG hGc hrl hLog hrM hn hn4 cset bset _ hBt hc₀ H₁
    (fun c' hc' hb => hH _ hΦ c' hc' (Or.inr hb)) hCs, ?_⟩
  -- the covariance: `Mⁿ(Φ^u.U) = Mⁿ(Φ.U)^w`, and `D̃` at `c₀` is covariant
  have hV : Vq (hS S) S.mT S.k ((Quad.move U v).gauge u).U n =
      (Vq (hS S) S.mT S.k (Quad.move U v).U n).gauge (u ∘ SFCov.ups (hS S) S.mT S.k n) :=
    Vq_gauge (hS S) S.mT S.k (Quad.move U v).U u hn.le
  rw [hV] at H₂ ⊢
  refine BprimeW_gauge_at cset bset hn4 rM _ _ Bt (cb (hS S) S.mT S.k n c₀) fun c hc he => ?_
  obtain rfl : c = c₀ := cb_injective hn he
  exact Dt_gauge_G hrM (fun z => hu _) H₁ H₂ _ hCs

/-- `Ad_w(cA) = c·Ad_wA` on forms. -/
lemma AdF_smul {N n : ℕ} (w : Site n → (Matrix (Fin N) (Fin N) ℂ)ˣ) (a : ℂ) (A : Form1 N n) :
    AdF w (a • A) = a • AdF w A := by
  funext μ z
  simp only [AdF, Pi.smul_apply, Ad_smul]

/-- **The data on the rows of `Z(σ)` are covariant** under a gauge transformation `u` with values in a connected `G`
which keeps the quadruple admissible on `Y(σ)`: `𝔟(Φ^u; A^w) = Ad_u𝔟(Φ; A)` for `A` with values in `𝔤^c` and
`(1 + K)‖gA‖ ≤ a₇`, `w = u ∘ ups_n`. -/
theorem rows_quad_gauge {N : ℕ} [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hN : 1 ≤ N) (h : ℕ) (h28 : 28 ≤ 2 * h + 1)
    (rM : ℝ) (hrM : 0 < rM) :
    ∃ c Cb : ℝ, 0 < c ∧ 0 ≤ Cb ∧ ∀ (S : SeqDom), hS S = h → ∀ {n : ℕ} (hn : n < S.k) (mw : ℕ)
      (hmw : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)
      {hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM} {hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R}
      (hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR (Set.univ : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT)))),
      (∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) → 2 * S.L ≤ (walkSeq S n mw hmw hC).R →
      2 * (S.L : ℝ) ≤ ((((walkSeq S n mw hmw hC).R * S.L ^ mw : ℕ) : ℝ)) → S.L ^ 3 ≤ S.L ^ mw → 8 ≤ S.R →
      ∀ {RW : ℕ} (𝔔 : DomFamily (S := (walkSeq S n mw hmw hC)) (hM := hM) (hR := hR) (N := N)),
      (∀ q, 𝔔 q 0 ⊆ QSmall G c 9 q) → ∀ (hG : G.LieInput) {m : ℕ} {Yc σ : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))}
      (U : Config N (SequenceAverages.N0 (walkSeq S n mw hmw hC)))
        (v : Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) × Form2 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) ×
          Form0 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) × Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)))
        (u : Site (SequenceAverages.N0 (walkSeq S n mw hmw hC)) → (Matrix (Fin N) (Fin N) ℂ)ˣ), (∀ x, u x ∈ G.carrier) →
      Admissible hD RW 𝔔 (YSigma (S := (walkSeq S n mw hmw hC)) m n Yc σ) (Quad.move U v) →
      Admissible hD RW 𝔔 (YSigma (S := (walkSeq S n mw hmw hC)) m n Yc σ) ((Quad.move U v).gauge u) →
      ∀ (cset : Finset (Fin 4 × CoarseL (hS S) S.mT S.k n)) (bset : Finset (Fin 4 × FineL (hS S) S.mT S.k n)),
      (∀ c ∈ cset, c ∈ cO S n) → ∀ (g : ℝ) (A : Form1 N (nn (hS S) S.mT S.k n)), (∀ ν z, A ν z ∈ G.lieC) →
      (1 + 2 * Lr (hS S) ^ 3 * Cb) * ‖(g : ℂ) • A‖ ≤ a7 (hS S) rM →
      rowsOf (ZSigma (S := (walkSeq S n mw hmw hC)) hD m n Yc σ)
          (rowsQ S n mw hmw hC hG cset bset rM g ((Quad.move U v).gauge u)
            (AdF (u ∘ SFCov.ups (hS S) S.mT S.k n) A)) =
        rowAd (ZSigma (S := (walkSeq S n mw hmw hC)) hD m n Yc σ) u
          (rowsOf (ZSigma (S := (walkSeq S n mw hmw hC)) hD m n Yc σ) (rowsQ S n mw hmw hC hG cset bset rM g (Quad.move U v) A)) := by
  obtain ⟨c, Cb, hc, hCb, H⟩ := central_Bprime_cube_gauge G hGc hN h h28 rM hrM
  refine ⟨c, Cb, hc, hCb, ?_⟩
  intro S hSh n hn mw hmw hC hM hR hD hlev hR2 hRM hML hR8 RW 𝔔 h𝔔 hG m Yc σ U v u hu hadm hadmu cset bset hcO g A
    hA hAs
  have hGC : ∀ x, u x ∈ G.complexified := fun x => AverageHolo.carrier_le_complexified G hGc hconn (hu x)
  have hgA : ∀ ν z, ((g : ℂ) • A) ν z ∈ G.lieC := fun ν z => (G.lieCSubmodule hG).smul_mem _ (hA ν z)
  have hsm : (g : ℂ) • AdF (u ∘ SFCov.ups (hS S) S.mT S.k n) A = AdF (u ∘ SFCov.ups (hS S) S.mT S.k n) ((g : ℂ) • A) :=
    (AdF_smul _ _ _).symm
  funext cv
  show rowsQ S n mw hmw hC hG cset bset rM g ((Quad.move U v).gauge u) (AdF (u ∘ SFCov.ups (hS S) S.mT S.k n) A)
      cv.val = Ad (u (LayerBump.initialFine (walkSeq S n mw hmw hC) cv.val)) (rowsQ S n mw hmw hC hG cset bset rM g (Quad.move U v) A cv.val)
  -- the value of `B'` at the bond of a row of scale `n`: in `𝔤^c` and covariant
  have hrow : cv.val.scale = n →
      BprimeW cset bset rM (Vq (hS S) S.mT S.k (Quad.move U v).U n) ((g : ℂ) • A) cv.val.1.2.2
        (crd S n cv.val.1.2.1) ∈ G.lieC ∧
      BprimeW cset bset rM (Vq (hS S) S.mT S.k ((Quad.move U v).gauge u).U n)
          ((g : ℂ) • AdF (u ∘ SFCov.ups (hS S) S.mT S.k n) A) cv.val.1.2.2 (crd S n cv.val.1.2.1) =
        Ad (u (LayerBump.initialFine (walkSeq S n mw hmw hC) cv.val))
          (BprimeW cset bset rM (Vq (hS S) S.mT S.k (Quad.move U v).U n) ((g : ℂ) • A) cv.val.1.2.2
            (crd S n cv.val.1.2.1)) := by
    intro hsc
    have hpt := ups_crd_row S n mw hmw hC hn cv.val hsc
    rw [hsm]
    by_cases hz : (cv.val.1.2.2, crd S n cv.val.1.2.1) ∈
        cb (hS S) S.mT S.k n '' (cset : Set (Fin 4 × CoarseL (hS S) S.mT S.k n))
    · obtain ⟨c₀, hc₀m, e⟩ := hz
      have hc₀ : c₀ ∈ cset := Finset.mem_coe.1 hc₀m
      have hZ : (lbc hn ⟨c₀, hcO c₀ hc₀⟩).val.2.1 ∈ ZSigma (S := (walkSeq S n mw hmw hC)) hD m n Yc σ := by
        rw [lbc_eq_of_row hn ⟨c₀, hcO c₀ hc₀⟩ cv.val hsc e]
        exact cv.prop
      obtain ⟨q, hq, h9, hfe⟩ := central_row_cube mw hmw hC hn hlev (three_L_le S hML) (by omega)
        ⟨c₀, hcO c₀ hc₀⟩ hZ
      obtain ⟨hm, hcov⟩ := H S hSh hn mw hmw hC hD hlev hR2 hRM hML hR8 (RW := RW) 𝔔 h𝔔 hG U v u hu cset bset hcO c₀
        hc₀ q hq (hadm q 0 hq (Nat.zero_le _) h9) (hadmu q 0 hq (Nat.zero_le _) h9) hfe ((g : ℂ) • A) hgA hAs
      rw [e] at hm hcov
      refine ⟨hm, hcov.trans ?_⟩
      rw [hpt]
    · refine ⟨BprimeW_mem_not_central hG cset bset _ hgA hz, ?_⟩
      rw [BprimeW_apply_not_central cset bset rM _ _ hz, BprimeW_apply_not_central cset bset rM _ _ hz,
        restrictStarW_gauge]
      show Ad (u (SFCov.ups (hS S) S.mT S.k n (crd S n cv.val.1.2.1))) _ = _
      rw [hpt]
  exact rowsQ_gauge S n mw hmw hC hG cset bset rM g (Quad.move U v) u A _ cv.val (hGC _)
    (fun hsc => (hrow hsc).2) (fun hsc => (hrow hsc).1)

end WalkFamilies
end CoreLean
