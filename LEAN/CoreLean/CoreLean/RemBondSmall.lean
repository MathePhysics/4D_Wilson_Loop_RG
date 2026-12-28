module

public import CoreLean.US11b
public import CoreLean.RemChartQuad
public import CoreLean.RemBprimeLocal
public import CoreLean.RemBoxEnl

@[expose] public section

/-! # The smallness at a bond of `𝖼(𝒪)` from the admissibility

`lem:remainder-local`(ii): "the restriction of the quadruple to each cube `□̃⁹` in `Y`, `□ ∈ 𝒟_n`, lies in
`𝔔_{ΓX}(□, 0)` … the maps … are defined near every bond of `𝖼(𝒪)` whose box `Δ'_c` lies in `Y`". At a quadruple in
`𝔔(□, 0)` with `𝔔(□, 0)` small on `□̃⁹` (`QSmall`), and at a bond `c ∈ 𝖼(𝒪)` whose bond `b₀(c)` has its first end in
`□̃^r` of a cube `□` of the domain, `r ≤ 8`, `□` has the index `n` (`index_eq_of_enl`, with `r + 3 ≤ R`), the box
of `c` lies in `□̃^{r+1} ⊆ □̃⁹` (`box_of_lbc_enl`), and the configuration is `e^{iB}U₀` with `SmallWith` at the scale `n` on `□̃⁹`: the hypothesis of
`BprimeW_moved_analyticAt` at `c`.
* `three_L_le`, `bond_small_of_admissible`, `Bprime_quad_analyticAt`, `Bprime_quad_central_analyticAt`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SFBounds BlockFormDirichlet WalkBridge PartitionUnity
  SequenceOperators CompressedInverse RetainedUnit ConcretePairing MultiscaleAverages RetainedGauge

/-- `3L ≤ L^{M_w}` from `L³ ≤ L^{M_w}` and `L ≥ 3`. -/
lemma three_L_le (S : SeqDom) {mw : ℕ} (hML : S.L ^ 3 ≤ S.L ^ mw) : 3 * S.L ≤ S.L ^ mw := by
  have h3 := S.three_le_L
  have h9 : 3 ≤ S.L * S.L := le_trans h3 (Nat.le_mul_of_pos_left _ (by omega))
  have e : S.L ^ 3 = S.L * S.L * S.L := by ring
  have h := Nat.mul_le_mul_right S.L h9
  omega

/-- **The smallness of `lem:unit-maps` at a bond of `𝖼(𝒪)` in a cube of the domain.** -/
theorem bond_small_of_admissible {N : ℕ} [NeZero N] (G : GaugeGroup N) (S : SeqDom) {n : ℕ} (hn : n < S.k)
    (mw : ℕ) (hmw : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)
    {hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM}
    {hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R}
    {ΩD : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))} (hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR ΩD) [Fact (S.IsWide ΩD)]
    (hlev : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) (hR2 : 2 * S.L ≤ (walkSeq S n mw hmw hC).R)
    (hRM : 2 * (S.L : ℝ) ≤ (((walkSeq S n mw hmw hC).R * S.L ^ mw : ℕ) : ℝ)) (hML : S.L ^ 3 ≤ S.L ^ mw)
    {r : ℕ} (hr8 : r ≤ 8) (hRr : r + 3 ≤ S.R) {c : ℝ} (q : Cube (walkSeq S n mw hmw hC) hM hR)
    (hq : (toDomainsDirichlet _ hM hR hD).InD q)
    (Φ : Quad (walkSeq S n mw hmw hC) N) (hΦ : Φ ∈ QSmall G c 9 q)
    (c' : {c : Fin 4 × Site (nn (hS S) S.mT S.k (n + 1)) // c ∈ cO S n})
    (hx0 : LayerBump.initialFine (oldSeq S n) (lbc hn c') ∈ enl (S := walkSeq S n mw hmw hC) q r) :
    ∃ α α₁ : ℝ, 0 ≤ α ∧ 0 ≤ α₁ ∧ α + α₁ < c ∧ ∃ U0 B,
      (∀ μ x, x ∈ enl (S := walkSeq S n mw hmw hC) q 9 → x + unit _ μ ∈ enl (S := walkSeq S n mw hmw hC) q 9 →
        Φ.U μ x = AverageHolo.moveC U0 B μ x) ∧
      SmallWith G (walkSeq S n mw hmw hC) n (enl (S := walkSeq S n mw hmw hC) q 9) U0 B α α₁ ∧
      boxR S n c'.1 ⊆ enl (S := walkSeq S n mw hmw hC) q 9 := by
  obtain ⟨α, α₁, hα, hα₁, hαc, U0, B, hUB0, hSW⟩ := hΦ
  have hqn := index_eq_of_enl S hn mw hmw hC hD r hRr q hq (lbc hn c') (fromBO_lbOf hn _) hx0
  rw [hqn] at hSW
  exact ⟨α, α₁, hα, hα₁, hαc, U0, B, hUB0, hSW,
    (box_of_lbc_enl mw hmw hC hn hlev hD (three_L_le S hML) hRr hq c' hx0).trans (CoreLean.WalkFamilies.enl_mono _ (by omega))⟩


/-- **`B'` at the quadruple is holomorphic along a family of quadruples** `Quad.move U (v + φw)`: there is `c > 0`
such that for a family of domains with `𝔔(□, 0)` small on `□̃⁹` with `α + α₁ < c`, if every bond `c' ∈ c'` of the
frame lies in `𝖼(𝒪)` and has `b₀(c')` in `□̃^r`, `r ≤ 8`, of a cube `□` of the domain with `Quad.move U v ∈ 𝔔(□, 0)`, then
`w ↦ B'_{Mⁿ(𝐔(w))}(B̃(w))` is holomorphic at `0` for a holomorphic `B̃` with `‖C B̃(0)‖_c < a₇`. -/
theorem Bprime_quad_analyticAt {N : ℕ} [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hN : 1 ≤ N)
    (h : ℕ) (hh : 1 ≤ h) (rM : ℝ) (hrM : 0 < rM) :
    ∃ c : ℝ, 0 < c ∧ ∀ (S : SeqDom), hS S = h → ∀ {n : ℕ} (hn : n < S.k) (mw : ℕ)
      (hmw : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)
      {hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM}
      {hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R}
      {ΩD : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))} (hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR ΩD) [Fact (S.IsWide ΩD)],
      (∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) → 2 * S.L ≤ (walkSeq S n mw hmw hC).R →
      2 * (S.L : ℝ) ≤ (((walkSeq S n mw hmw hC).R * S.L ^ mw : ℕ) : ℝ) → S.L ^ 3 ≤ S.L ^ mw →
      ∀ {r : ℕ}, r ≤ 8 → r + 3 ≤ S.R →
      ∀ {RW : ℕ} (𝔔 : DomFamily (S := walkSeq S n mw hmw hC) (hM := hM) (hR := hR) (N := N)),
      (∀ q, 𝔔 q 0 ⊆ QSmall G c 9 q) →
      ∀ (U : Config N (SequenceAverages.N0 (walkSeq S n mw hmw hC)))
        (v : Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) ×
          Form2 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) ×
          Form0 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) ×
          Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC))) {W : Type} [NormedAddCommGroup W]
        [NormedSpace ℂ W] (φ : W →L[ℂ] (Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) ×
          Form2 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) ×
          Form0 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) ×
          Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC))))
        (cset : Finset (Fin 4 × CoarseL (hS S) S.mT S.k n)) (bset : Finset (Fin 4 × FineL (hS S) S.mT S.k n)),
      (∀ c' ∈ cset, ∃ hc' : c' ∈ cO S n, ∃ q : Cube (walkSeq S n mw hmw hC) hM hR,
        (toDomainsDirichlet _ hM hR hD).InD q ∧ Quad.move U v ∈ 𝔔 q 0 ∧
        LayerBump.initialFine (oldSeq S n) (lbc hn ⟨c', hc'⟩) ∈ enl (S := walkSeq S n mw hmw hC) q r) →
      ∀ (Bf : W → Form1 N (nn (hS S) S.mT S.k n)), AnalyticAt ℂ Bf 0 →
      (∀ c' ∈ cset, normC (RetainedUnit.cm (hS S) S.mT S.k n c') (hS S) c'.1
        (CmapW cset bset (Vq (hS S) S.mT S.k (Quad.move U v).U n) (Bf 0)) < a7 (hS S) rM) →
      AnalyticAt ℂ (fun w => BprimeW cset bset rM (Vq (hS S) S.mT S.k (Quad.move U (v + φ w)).U n) (Bf w)) 0 := by
  obtain ⟨c, hc, hB⟩ := BprimeW_moved_analyticAt G hGc hN h hh rM hrM
  refine ⟨c, hc, fun S hSh n hn mw hmw hC hM hR ΩD hD hWD hlev hR2 hRM hML r hr8 hRr RW 𝔔 h𝔔 U v W _ _ φ cset bset
    hloc Bf hBf hC0 => ?_⟩
  have hP : ∀ μ z, AnalyticAt ℂ (fun w : W => (((Quad.move U (v + φ w)).U μ z : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
      Matrix (Fin N) (Fin N) ℂ)) 0 := fun μ z => by
    have h1 : AnalyticAt ℂ (fun w : W => v + φ w) 0 := analyticAt_const.add (φ.analyticAt 0)
    exact (move_val_analyticAt U v μ z).comp_of_eq h1 (by simp)
  have hv0 : (Quad.move U (v + φ 0)).U = (Quad.move U v).U := by rw [map_zero, add_zero]
  refine hB (walkSeq S n mw hmw hC) hSh hlev hn.le (fun w => (Quad.move U (v + φ w)).U) 0 hP cset bset
    (fun c' hc' => ?_) Bf hBf (fun c' hc' => by rw [hv0]; exact hC0 c' hc')
  obtain ⟨hcO, q, hq, hΦ, hx0⟩ := hloc c' hc'
  obtain ⟨α, α₁, hα, hα₁, hαc, U0, B, hUB0, hSW, hbox⟩ :=
    bond_small_of_admissible G S hn mw hmw hC hD hlev hR2 hRM hML hr8 hRr q hq (Quad.move U v) (h𝔔 q hΦ)
      ⟨c', hcO⟩ hx0
  exact ⟨_, U0, B, α, α₁, hα, hα₁, hαc, hSW, fun μ x h1 h2 => by rw [hv0]; exact hUB0 μ x h1 h2, hbox⟩


/-- **`B'(b₀(c))` at the quadruple is holomorphic along a family of quadruples**, with the smallness only at `c` and
at the bonds `c'` of the frame whose central bonds lie in `B¹(c)`. -/
theorem Bprime_quad_central_analyticAt {N : ℕ} [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hN : 1 ≤ N)
    (h : ℕ) (hh : 1 ≤ h) (rM : ℝ) (hrM : 0 < rM) :
    ∃ c : ℝ, 0 < c ∧ ∀ (S : SeqDom), hS S = h → ∀ {n : ℕ} (hn : n < S.k) (mw : ℕ)
      (hmw : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)
      {hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM}
      {hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R}
      {ΩD : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))} (hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR ΩD) [Fact (S.IsWide ΩD)],
      (∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) → 2 * S.L ≤ (walkSeq S n mw hmw hC).R →
      2 * (S.L : ℝ) ≤ (((walkSeq S n mw hmw hC).R * S.L ^ mw : ℕ) : ℝ) → S.L ^ 3 ≤ S.L ^ mw →
      ∀ {r : ℕ}, r ≤ 8 → r + 3 ≤ S.R →
      ∀ {RW : ℕ} (𝔔 : DomFamily (S := walkSeq S n mw hmw hC) (hM := hM) (hR := hR) (N := N)),
      (∀ q, 𝔔 q 0 ⊆ QSmall G c 9 q) →
      ∀ (U : Config N (SequenceAverages.N0 (walkSeq S n mw hmw hC)))
        (v : Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) ×
          Form2 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) ×
          Form0 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) ×
          Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC))) {W : Type} [NormedAddCommGroup W]
        [NormedSpace ℂ W] (φ : W →L[ℂ] (Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) ×
          Form2 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) ×
          Form0 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) ×
          Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC))))
        (cset : Finset (Fin 4 × CoarseL (hS S) S.mT S.k n)) (bset : Finset (Fin 4 × FineL (hS S) S.mT S.k n))
        (c₀ : Fin 4 × CoarseL (hS S) S.mT S.k n), c₀ ∈ cset →
      (∀ c' ∈ cset, (c' = c₀ ∨ BondBc (RetainedUnit.cm (hS S) S.mT S.k n c₀) (hS S) c₀.1
          (cb (hS S) S.mT S.k n c').1 (cb (hS S) S.mT S.k n c').2) →
        ∃ hc' : c' ∈ cO S n, ∃ q : Cube (walkSeq S n mw hmw hC) hM hR,
        (toDomainsDirichlet _ hM hR hD).InD q ∧ Quad.move U v ∈ 𝔔 q 0 ∧
        LayerBump.initialFine (oldSeq S n) (lbc hn ⟨c', hc'⟩) ∈ enl (S := walkSeq S n mw hmw hC) q r) →
      ∀ (Bf : W → Form1 N (nn (hS S) S.mT S.k n)), AnalyticAt ℂ Bf 0 →
      normC (RetainedUnit.cm (hS S) S.mT S.k n c₀) (hS S) c₀.1
        (CmapW cset bset (Vq (hS S) S.mT S.k (Quad.move U v).U n) (Bf 0)) < a7 (hS S) rM →
      AnalyticAt ℂ (fun w => BprimeW cset bset rM (Vq (hS S) S.mT S.k (Quad.move U (v + φ w)).U n) (Bf w)
        (cb (hS S) S.mT S.k n c₀).1 (cb (hS S) S.mT S.k n c₀).2) 0 := by
  obtain ⟨c, hc, hMB⟩ := moved_bond_analytic_small G hGc hN h hh rM hrM
  refine ⟨c, hc, fun S hSh n hn mw hmw hC hM hR ΩD hD hWD hlev hR2 hRM hML r hr8 hRr RW 𝔔 h𝔔 U v W _ _ φ cset bset c₀
    hc₀ hloc Bf hBf hC0 => ?_⟩
  have hP : ∀ μ z, AnalyticAt ℂ (fun w : W => (((Quad.move U (v + φ w)).U μ z : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
      Matrix (Fin N) (Fin N) ℂ)) 0 := fun μ z => by
    have h1 : AnalyticAt ℂ (fun w : W => v + φ w) 0 := analyticAt_const.add (φ.analyticAt 0)
    exact (move_val_analyticAt U v μ z).comp_of_eq h1 (by simp)
  have hv0 : (Quad.move U (v + φ 0)).U = (Quad.move U v).U := by rw [map_zero, add_zero]
  have hroom : 4 * hS S + 2 ≤ nn (hS S) S.mT S.k n := le_trans (by omega) (hlev n)
  -- the conclusions of `lem:unit-maps` at the relevant bonds
  have key : ∀ c' ∈ cset, (c' = c₀ ∨ BondBc (RetainedUnit.cm (hS S) S.mT S.k n c₀) (hS S) c₀.1
      (cb (hS S) S.mT S.k n c').1 (cb (hS S) S.mT S.k n c').2) →
      (∀ B' : W → Form1 N (nn (hS S) S.mT S.k n), AnalyticAt ℂ B' 0 →
        AnalyticAt ℂ (fun w => Qt (Vq (hS S) S.mT S.k (Quad.move U (v + φ w)).U n)
          (RetainedUnit.cm (hS S) S.mT S.k n c') c'.1 (hS S) (B' w)) 0) ∧
      AnalyticAt ℂ (fun w => qinvW (Vq (hS S) S.mT S.k (Quad.move U (v + φ w)).U n) c') 0 ∧
      (∀ B' : W → Form1 N (nn (hS S) S.mT S.k n), AnalyticAt ℂ B' 0 →
        normC (RetainedUnit.cm (hS S) S.mT S.k n c') (hS S) c'.1 (B' 0) < a7 (hS S) rM →
        AnalyticAt ℂ (fun w => Dt (Vq (hS S) S.mT S.k (Quad.move U (v + φ w)).U n)
          (RetainedUnit.cm (hS S) S.mT S.k n c') c'.1 (hS S) (a7 (hS S) rM) (B' w)) 0) := by
    intro c' hc' hr
    obtain ⟨hcO, q, hq, hΦ, hx0⟩ := hloc c' hc' hr
    obtain ⟨α, α₁, hα, hα₁, hαc, U0, B, hUB0, hSW, hbox⟩ :=
      bond_small_of_admissible G S hn mw hmw hC hD hlev hR2 hRM hML hr8 hRr q hq (Quad.move U v) (h𝔔 q hΦ)
        ⟨c', hcO⟩ hx0
    have hPQ : ∀ μ x, x ∈ enl (S := walkSeq S n mw hmw hC) q 9 → x + unit _ μ ∈ enl (S := walkSeq S n mw hmw hC) q 9 →
        (Quad.move U (v + φ 0)).U μ x = AverageHolo.moveC U0 B μ x := fun μ x h1 h2 => by
      rw [hv0]; exact hUB0 μ x h1 h2
    have H := hMB (walkSeq S n mw hmw hC) hSh hlev hn.le hα hα₁ hαc hSW (fun w => (Quad.move U (v + φ w)).U) 0 hP
      hPQ (RetainedUnit.cm (hS S) S.mT S.k n c') c'.1 hbox
    exact ⟨H.1, H.2.1, H.2.2.2.2⟩
  refine BprimeW_central_analyticAt hroom hn cset bset rM (fun w => Vq (hS S) S.mT S.k (Quad.move U (v + φ w)).U n)
    Bf 0 hBf hc₀ (fun c' hc' hr => (key c' hc' hr).1) (fun c' hc' hr => (key c' hc' hr).2.1)
    (key c₀ hc₀ (Or.inl rfl)).2.2 ?_
  show normC _ _ _ (CmapW cset bset (Vq (hS S) S.mT S.k (Quad.move U (v + φ 0)).U n) (Bf 0)) < _
  rw [hv0]; exact hC0

end WalkFamilies
end CoreLean
