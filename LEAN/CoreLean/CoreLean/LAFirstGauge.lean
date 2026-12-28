module

public import CoreLean.RemLocalWrap
public import CoreLean.LARowsGaugeC
public import CoreLean.ParamFieldS
public import CoreLean.LAFieldQBounds
public import CoreLean.RemRowsLocal
public import CoreLean.LADomGauge
public import CoreLean.LAFirstBg
public import CoreLean.LAGFormGauge

@[expose] public section

/-! # The first two terms of the potential at a quadruple and at a gauge transform

BALABAN_CORE.tex, proof of `prop:localised-action`(ii) and (vi): "The first two terms are invariant by Lemma
`lem:remainder-local`(ii)". `first_two_gauge`: for quadruples `Φ`, `Ψ` admissible on the sites `Y_s` of the cells of `Y`
with `Ψ = Φ^u` on `Y_s`, `u` with values in `G`, and `g‖A‖ < r_*`, the functions `𝐕_g` and `𝐕_J` at `(Ψ, Ad_uA)` and at
`(Φ, A)` agree: `Φ^u` is admissible (`admissible_QXT_gauge`), `g‖Ad_uA‖ ⩽ g‖A‖` (`gFormNorm_AdF_le`), the locality of
`lem:remainder-local`(ii) compares `Ψ` and `Φ^u`, and its invariance compares `Φ^u` and `Φ` (every quadruple is the moved
quadruple of its configuration with the form `0`, `quad_eq_move`). The constants are those of `remainder_local`.

"The third by the covariance of `𝔟` and `𝓗°` and the invariance of the functions `𝖪_𝔠`": `cons_gauge` is the term of a
constituent at `(Ψ, Ad_uA)` and at `(Φ, A)`, for functions `K`, `K'` with `K'(Ad_u𝓗) = K(𝓗)` at the fields with a property
`P` (in the uses, values in `𝔤^c`, `fieldQ_mem_lieC`, and the bounds `eq:direct-field`) which the fields `𝓗°` at `Φ`
have, `K'` reading the field on a set in `W`. It is `consTQ_gauge_loc`: the rows at `Φ^u` are `Ad_u` of those at
`Φ` (`rows_quad_gauge_C` with `‖Ad_u‖ = 1`), the rows at `Ψ` and at `Φ^u` agree on the sets `Y(σ)` (`rowsQ_local`), and
`‖Ad_u𝔟‖ ⩽ 16‖𝔟‖` (`layerNorm_rowAd_le`); `consTQ_U_loc` is the case `u = 1` with one `v`. The constants are those of
`rows_quad_gauge_C`.
* `first_two_gauge`, `fieldQ_mem_lieC`, `cons_gauge`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal BlockPaths
  AverageHolo ParamExp WalkFamilies WalkBridge

/-- **The first two terms at a quadruple and at a gauge transform** (see the module documentation). -/
theorem first_two_gauge {N : ℕ} [NeZero N] (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hN : 1 ≤ N) (h : ℕ) (h28 : 28 ≤ 2 * h + 1) (rM : ℝ) (hrM : 0 < rM) :
    ∃ c₀ K cm : ℝ, 0 < c₀ ∧ 0 < cm ∧ 1 ≤ K ∧ ∀ (S : SeqDom), hS S = h → ∀ {n : ℕ} (hn : n < S.k)
      (mw : ℕ) (hmw : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)
      {hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM}
      {hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R}
      {ΩD : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))} (hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR ΩD) [Fact (S.IsWide ΩD)],
      (∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) → 2 * S.L ≤ (walkSeq S n mw hmw hC).R →
      2 * (S.L : ℝ) ≤ (((walkSeq S n mw hmw hC).R * S.L ^ mw : ℕ) : ℝ) → S.L ^ 3 ≤ S.L ^ mw → 8 ≤ S.R →
      22 * S.L ^ mw < S.L ^ S.mM →
      ∀ {RW : ℕ} {ccube cE γ β : ℝ} {RX : ℕ},
      (∀ q, QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β q 0 ⊆ QSmall G c₀ 9 q) →
      IsLocalDomains G (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) →
      ∀ {κp B δ θ : ℝ} {IH I0 IT : Type} {ωH : IH → RWalk hD RW}
        {KH : IH → Quad (walkSeq S n mw hmw hC) N →
          (LBond (walkSeq S n mw hmw hC) → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
            Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC))}
        {ω0 : I0 → RWalk hD RW}
        {K0 : I0 → Quad (walkSeq S n mw hmw hC) N →
          (LBond (walkSeq S n mw hmw hC) → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
            Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC))}
        {ωT : IT → RWalk hD RW}
        {KT : IT → Quad (walkSeq S n mw hmw hC) N →
          (Form2 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) ×
            Form0 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) ×
            Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC))) →L[ℂ]
            Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC))}
        {c₁₂ C₁₉ a₃ a₅ : ℝ},
      (∀ Yc, PFConclusions hG S.mM n Yc κp β B δ θ ccube cE γ RX ωH KH ω0 K0 ωT KT c₁₂ C₁₉ a₃ a₅) → 0 < κp →
      2 ≤ S.L → 2 * S.L ≤ S.R * S.L ^ S.mM → (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R * (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM → 0 < θ →
      (walkSeq S n mw hmw hC).toContSeq.r1 (1 / 4) θ ≤ ((((walkSeq S n mw hmw hC).R * (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM : ℕ) : ℝ)) → 0 ≤ C₁₉ → 6 ≤ (oldSeq S n).L ^ (oldSeq S n).mM →
      66 * S.L ^ mw ≤ S.L ^ S.mM → 1 ≤ (oldSeq S n).mM →
      ((oldSeq S n).L : ℝ) < (((oldSeq S n).R * (oldSeq S n).L ^ (oldSeq S n).mM : ℕ) : ℝ) →
      1 ≤ (oldSeq S n).R * (oldSeq S n).L ^ (oldSeq S n).mM →
      Real.exp (-(θ / 4 * ((((walkSeq S n mw hmw hC).R * (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM : ℕ) : ℝ)))) * ((S.L : ℝ) ^ 8) ≤ 1 →
      ∀ {κ₁ : ℝ}, 2 ≤ κ₁ → κp = κ₁ + 1 / 2 → 0 < c₁₂ → ∀ {a₄ B_H : ℝ}, 0 < a₄ → 0 ≤ B_H →
      γ ≤ (rStarRL K cm hG rM S n mw hmw hC c₁₂ C₁₉ θ β a₄ B_H κ₁) →
      ∀ (hmn : S.mM + n ≤ (walkSeq S n mw hmw hC).mT + (walkSeq S n mw hmw hC).k) (g : ℝ), 0 < g →
      ∀ (cset : Finset (Fin 4 × CoarseL (hS S) S.mT S.k n)) (bset : Finset (Fin 4 × FineL (hS S) S.mT S.k n)),
        (∀ c ∈ cset, c ∈ cO S n) → (∀ b ∈ bset, b ∈ bO S n) →
      ∀ (Y : Finset (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))) (Φ Ψ : Quad (walkSeq S n mw hmw hC) N)
        (u : Site (SequenceAverages.N0 (walkSeq S n mw hmw hC)) → (Matrix (Fin N) (Fin N) ℂ)ˣ), (∀ x, u x ∈ G.carrier) →
        LieCQuad G ((0 : Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC))), Φ.K, Φ.ψ, Φ.p) → (∀ μ ν x, Φ.K μ ν x = -Φ.K ν μ x) →
        LieCQuad G ((0 : Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC))), Ψ.K, Ψ.ψ, Ψ.p) → (∀ μ ν x, Ψ.K μ ν x = -Ψ.K ν μ x) →
        WalkFamilies.Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) (YSet S n mw hmw hC Y) Φ → WalkFamilies.Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) (YSet S n mw hmw hC Y) Ψ →
        Ψ.EqOn (Φ.gauge u) (YSet S n mw hmw hC Y ∩ walkZone hD RW) →
      ∀ A : Form1 N (nn (hS S) S.mT S.k n), (∀ μ z, A μ z ∈ G.lieC) → ‖(g : ℂ) • A‖ < (rStarRL K cm hG rM S n mw hmw hC c₁₂ C₁₉ θ β a₄ B_H κ₁) →
        VgQ S n mw hmw hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g (yUnion S n) Ψ Y
            (AdF (u ∘ SFCov.ups (hS S) S.mT S.k n) A) =
          VgQ S n mw hmw hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g (yUnion S n) Φ Y A ∧
        VJQ S n mw hmw hC hG cset bset rM g (rUnion S n) Ψ Y (AdF (u ∘ SFCov.ups (hS S) S.mT S.k n) A) =
          VJQ S n mw hmw hC hG cset bset rM g (rUnion S n) Φ Y A := by
  obtain ⟨c₀, K, cm, cQ, CJ₁, CJ₂, CdJ, hc₀, hcm, -, -, -, -, -, hK1, hRL⟩ :=
    remainder_local G hG hGc hconn hN h h28 rM hrM
  refine ⟨c₀, K, cm, hc₀, hcm, hK1, ?_⟩
  intro S hSh n hn mw hmw hC hM hR ΩD hD hWD hlev hR2 hRM hML hR8 h22 RW ccube cE γ β RX h𝔔 hloc κp B δ θ IH I0 IT ωH KH ω0 K0
    ωT KT c₁₂ C₁₉ a₃ a₅ hPF hκp hL2 hRMS hRMT hθ hr hC₁₉ h6 h66 hmM hLR hRL1 hexp κ₁ hκ₁ hκpE hc₁₂ a₄ B_H ha₄ hBH hγ
    hmn g hg cset bset hcO hbO Y Φ Ψ u hu hvΦ hskΦ hvΨ hskΨ hadmΦ hadmΨ hEq A hA hgA
  obtain ⟨-, -, -, hLoc, -, hInv, -⟩ := hRL S hSh hn mw hmw hC hD hlev hR2 hRM hML hR8 h22 h𝔔 hloc hPF hκp hL2 hRMS
    hRMT hθ hr hC₁₉ h6 h66 hmM hLR hRL1 hexp hκ₁ hκpE hc₁₂ ha₄ hBH hγ hmn g hg
  have hle := AverageHolo.carrier_le_complexified G hGc hconn
  -- the transform `Φ^u`: its forms lie in `𝔤^c`, its `K` is skew, and it is admissible on `Y_s`
  have hvu : LieCQuad G ((0 : Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC))), (Φ.gauge u).K, (Φ.gauge u).ψ, (Φ.gauge u).p) :=
    ⟨fun _ _ => (G.lieCSubmodule hG).zero_mem, fun μ ν x => GaugeGroup.Ad_mem_lieC hG (hle (hu x)) (hvΦ.2.1 μ ν x),
      fun x => GaugeGroup.Ad_mem_lieC hG (hle (hu x)) (hvΦ.2.2.1 x),
      fun μ x => GaugeGroup.Ad_mem_lieC hG (hle (hu x)) (hvΦ.2.2.2 μ x)⟩
  have hsku : ∀ μ ν x, (Φ.gauge u).K μ ν x = -(Φ.gauge u).K ν μ x := fun μ ν x => by
    show Ad (u x) (Φ.K μ ν x) = -Ad (u x) (Φ.K ν μ x)
    rw [hskΦ μ ν x, Ad, Ad, Matrix.mul_neg, Matrix.neg_mul]
  have hadmu : WalkFamilies.Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) (YSet S n mw hmw hC Y) (Φ.gauge u) := admissible_QXT_gauge hG hle hu hadmΦ
  -- `g‖Ad_uA‖ = g‖A‖` for `u` with values in `G`
  have hAu : ‖(g : ℂ) • AdF (u ∘ SFCov.ups (hS S) S.mT S.k n) A‖ < (rStarRL K cm hG rM S n mw hmw hC c₁₂ C₁₉ θ β a₄ B_H κ₁) :=
    lt_of_le_of_lt (gFormNorm_AdF_le G S n hu g A) hgA
  -- the locality on `Y_s` (`remainder_local`(ii)) and the invariance (`remainder_local`(ii))
  have e1 := hLoc Ψ.U (Φ.gauge u).U ((0 : Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC))), Ψ.K, Ψ.ψ, Ψ.p) ((0 : Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC))), (Φ.gauge u).K, (Φ.gauge u).ψ, (Φ.gauge u).p) hvΨ hvu hskΨ hsku cset bset hcO hbO Y
    (by rw [quad_eq_move]; exact hadmΨ) (by rw [quad_eq_move]; exact hadmu) (by rw [quad_eq_move, quad_eq_move]; exact hEq)
    _ _ hAu hAu fun _ _ _ _ => rfl
  have e2 := hInv Φ.U ((0 : Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC))), Φ.K, Φ.ψ, Φ.p) hvΦ hskΦ cset bset hcO hbO Y (by rw [quad_eq_move]; exact hadmΦ) u hu
    (by rw [quad_eq_move]; exact hadmu) A hA hgA
  rw [quad_eq_move, quad_eq_move] at e1
  rw [quad_eq_move] at e2
  exact ⟨e1.1.trans e2.1, e1.2.trans e2.2⟩

/-- **The field `𝓗°` has its values in `𝔤^c`.** -/
theorem fieldQ_mem_lieC {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : SeqDom} {n mw : ℕ} {hmw' : mw ≤ (oldSeq S n).mM}
    {hC : RetainedBaseCells (oldSeq S n) mw} {hM : 12 ≤ (walkSeq S n mw hmw' hC).L ^ (walkSeq S n mw hmw' hC).mM} {hR : 12 * (walkSeq S n mw hmw' hC).L ≤ (walkSeq S n mw hmw' hC).R}
    {ΩD : Set (Tor (ellT (walkSeq S n mw hmw' hC).L (walkSeq S n mw hmw' hC).mT))} (hD : GridDirichlet (walkSeq S n mw hmw' hC) hM hR ΩD) [Fact (S.IsWide ΩD)] {RW : ℕ}
    {IH I0 IT : Type} (ωH : IH → RWalk hD RW)
    (KH : IH → Quad (walkSeq S n mw hmw' hC) N → (LBond (walkSeq S n mw hmw' hC) → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw' hC)))
    (ω0 : I0 → RWalk hD RW)
    (K0 : I0 → Quad (walkSeq S n mw hmw' hC) N → (LBond (walkSeq S n mw hmw' hC) → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw' hC)))
    (ωT : IT → RWalk hD RW)
    (KT : IT → Quad (walkSeq S n mw hmw' hC) N → (Form2 N (SequenceAverages.N0 (walkSeq S n mw hmw' hC)) × Form0 N (SequenceAverages.N0 (walkSeq S n mw hmw' hC)) ×
      Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw' hC))) →L[ℂ] Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw' hC)))
    (a₃ a₅ : ℝ) (hG : G.LieInput) (hmn : S.mM + n ≤ (walkSeq S n mw hmw' hC).mT + (walkSeq S n mw hmw' hC).k)
    (C : Finset (Tor (ellT (walkSeq S n mw hmw' hC).L (walkSeq S n mw hmw' hC).mT))) (σ' : Finset (centreSigma0 S n mw hmw' hC hmn C))
    (cset : Finset (Fin 4 × CoarseL (hS S) S.mT S.k n)) (bset : Finset (Fin 4 × FineL (hS S) S.mT S.k n))
    (rM g : ℝ) (Φ : Quad (walkSeq S n mw hmw' hC) N) (A : Form1 N (nn (hS S) S.mT S.k n)) (s : centreSigma0 S n mw hmw' hC hmn C → ℂ) :
    ∀ μ x, fieldQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn C σ' cset bset rM g Φ A s μ x ∈ G.lieC := by
  have hval : ∀ (Ω : Set (Tor (ellT (walkSeq S n mw hmw' hC).L (walkSeq S n mw hmw' hC).mT))) (w : retainedTripleFineSpace hG Ω) μ x,
      (w : Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw' hC))) μ x ∈ G.lieC := fun Ω w μ x => by
    obtain ⟨y, hy⟩ := w.2
    rw [← hy]; exact piF1_val_mem hG _ y μ x
  intro μ x
  unfold fieldQ
  exact (GaugeGroup.mem_lieCSubmodule hG).1 (sub_mem ((GaugeGroup.mem_lieCSubmodule hG).2 (hval _ _ μ x))
    ((GaugeGroup.mem_lieCSubmodule hG).2 (hval _ _ μ x)))

/-- **The term of a constituent at a quadruple and at a gauge transform** (see the module documentation). -/
theorem cons_gauge {N : ℕ} [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hN : 1 ≤ N) (h : ℕ) (h28 : 28 ≤ 2 * h + 1)
    (rM : ℝ) (hrM : 0 < rM) :
    ∃ cr Cb : ℝ, 0 < cr ∧ 0 ≤ Cb ∧ ∀ (S : SeqDom), hS S = h → ∀ {n : ℕ} (hn : n < S.k) (mw : ℕ)
    (hmw' : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw) {hM : 12 ≤ (walkSeq S n mw hmw' hC).L ^ (walkSeq S n mw hmw' hC).mM} {hR : 12 * (walkSeq S n mw hmw' hC).L ≤ (walkSeq S n mw hmw' hC).R}
    {ΩD : Set (Tor (ellT (walkSeq S n mw hmw' hC).L (walkSeq S n mw hmw' hC).mT))} (hD : GridDirichlet (walkSeq S n mw hmw' hC) hM hR ΩD) [Fact (S.IsWide ΩD)] {RW : ℕ}
    {IH I0 IT : Type} (ωH : IH → RWalk hD RW)
    (KH : IH → Quad (walkSeq S n mw hmw' hC) N → (LBond (walkSeq S n mw hmw' hC) → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw' hC)))
    (ω0 : I0 → RWalk hD RW)
    (K0 : I0 → Quad (walkSeq S n mw hmw' hC) N → (LBond (walkSeq S n mw hmw' hC) → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw' hC)))
    (ωT : IT → RWalk hD RW)
    (KT : IT → Quad (walkSeq S n mw hmw' hC) N → (Form2 N (SequenceAverages.N0 (walkSeq S n mw hmw' hC)) × Form0 N (SequenceAverages.N0 (walkSeq S n mw hmw' hC)) ×
      Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw' hC))) →L[ℂ] Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw' hC)))
    (a₃ a₅ : ℝ) (hG : G.LieInput) (hmn : S.mM + n ≤ (walkSeq S n mw hmw' hC).mT + (walkSeq S n mw hmw' hC).k),
    (∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) → 2 * S.L ≤ (walkSeq S n mw hmw' hC).R →
    2 * (S.L : ℝ) ≤ ((((walkSeq S n mw hmw' hC).R * S.L ^ mw : ℕ) : ℝ)) → S.L ^ 3 ≤ S.L ^ mw → 8 ≤ S.R → 3 * S.L ≤ S.L ^ mw →
    ∀ {ccube cE γ β : ℝ} {RX : ℕ}, (∀ q, (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) q 0 ⊆ QSmall G cr 9 q) →
    ∀ (cset : Finset (Fin 4 × CoarseL (hS S) S.mT S.k n)) (bset : Finset (Fin 4 × FineL (hS S) S.mT S.k n)),
      (∀ c ∈ cset, c ∈ cO S n) → ∀ (g : ℝ) {κ₁ B δ θ c₁₂ C₁₉ : ℝ}, 0 < κ₁ → 0 ≤ c₁₂ →
    ∀ (C Y₀ σ : Finset (Tor (ellT (walkSeq S n mw hmw' hC).L (walkSeq S n mw hmw' hC).mT))), C ⊆ Y₀ → σ ⊆ Y₀ →
      PFConclusions hG S.mM n (centreYc S n mw hmw' hC C) κ₁ β B δ θ ccube cE γ RX ωH KH ω0 K0 ωT KT c₁₂ C₁₉ a₃ a₅ →
    ∀ (Φ Ψ : Quad (walkSeq S n mw hmw' hC) N) (u : Site (SequenceAverages.N0 (walkSeq S n mw hmw' hC)) → (Matrix (Fin N) (Fin N) ℂ)ˣ),
      (∀ x, u x ∈ G.carrier) →
      LieCQuad G ((0 : Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw' hC))), Φ.K, Φ.ψ, Φ.p) → (∀ μ ν x, Φ.K μ ν x = -Φ.K ν μ x) →
      LieCQuad G ((0 : Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw' hC))), Ψ.K, Ψ.ψ, Ψ.p) → (∀ μ ν x, Ψ.K μ ν x = -Ψ.K ν μ x) →
    ∀ (W : Set (Tor (ellT (walkSeq S n mw hmw' hC).L (walkSeq S n mw hmw' hC).mT))), centreYc S n mw hmw' hC Y₀ ⊆ W →
      Ψ.EqOn (Φ.gauge u) ((walkSeq S n mw hmw' hC).ef ⁻¹' W ∩ walkZone hD RW) →
      WalkFamilies.Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) ((walkSeq S n mw hmw' hC).ef ⁻¹' W) Φ →
      WalkFamilies.Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) ((walkSeq S n mw hmw' hC).ef ⁻¹' W) Ψ →
    ∀ A : Form1 N (nn (hS S) S.mT S.k n), (∀ ν z, A ν z ∈ G.lieC) →
      (1 + 2 * Lr (hS S) ^ 3 * Cb) * ‖(g : ℂ) • A‖ ≤ a7 (hS S) rM →
      Cul (hS S) rM * ((1 + 2 * Lr (hS S) ^ 3 * Cb) * ‖(g : ℂ) • A‖) ^ 2 ≤ a7 (hS S) rM →
      (σ ⊆ centreSigma0 S n mw hmw' hC hmn C → 16 * Real.exp (112 * κ₁) * retainedTripleSetLayerNorm (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT (liftF (centreSigma0 S n mw hmw' hC hmn C) σ))) (fun _ => 1) (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT (liftF (centreSigma0 S n mw hmw' hC hmn C) σ))) (rowsQ S n mw hmw' hC hG cset bset rM g Φ A)) ≤ c₁₂) →
    ∀ {CS : Set (Tor (ellT (walkSeq S n mw hmw' hC).L (walkSeq S n mw hmw' hC).mT))}, CS ⊆ W →
    ∀ (K K' : Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw' hC)) → ℂ), (∀ X, K' (formP CS X) = K' X) →
    ∀ P : Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw' hC)) → Prop, (∀ H, P H → K' (AdF1 u H) = K H) →
      (σ ⊆ centreSigma0 S n mw hmw' hC hmn C → ∀ s : centreSigma0 S n mw hmw' hC hmn C → ℂ, (∀ c, ‖s c‖ < Real.exp κ₁) →
        P (fieldQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn C (liftF (centreSigma0 S n mw hmw' hC hmn C) σ) cset
          bset rM g Φ A s)) →
      consTQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn C cset bset rM g Ψ K' σ (AdF (u ∘ SFCov.ups (hS S) S.mT S.k n) A) =
        consTQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn C cset bset rM g Φ K σ A := by
  obtain ⟨cr, Cb, hcr, hCb, HR⟩ := WalkFamilies.rows_quad_gauge_C G hGc hN h h28 rM hrM
  refine ⟨cr, Cb, hcr, hCb, ?_⟩
  intro S hSh n hn mw hmw' hC hM hR ΩD hD hWD RW IH I0 IT ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn hlev hR2 hRM hML hR8 h3L ccube cE γ
    β RX h𝔔 cset bset hcO g κ₁ B δ θ c₁₂ C₁₉ hκ hc₁₂ C Y₀ σ hCY hσY hPF Φ Ψ u hu hvΦ hskΦ hvΨ hskΨ W hYW hEq hadmΦ
    hadmΨ A hA hsA1 hsA2 hsm CS hCS K K' hK' P hKK hP
  have hle := AverageHolo.carrier_le_complexified G hGc hconn
  -- the transform `Φ^u`: its forms lie in `𝔤^c`, its `K` is skew, and it is admissible on `W`
  have hvu : LieCQuad G ((0 : Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw' hC))), (Φ.gauge u).K, (Φ.gauge u).ψ, (Φ.gauge u).p) :=
    ⟨fun _ _ => (G.lieCSubmodule hG).zero_mem, fun μ ν x => GaugeGroup.Ad_mem_lieC hG (hle (hu x)) (hvΦ.2.1 μ ν x),
      fun x => GaugeGroup.Ad_mem_lieC hG (hle (hu x)) (hvΦ.2.2.1 x),
      fun μ x => GaugeGroup.Ad_mem_lieC hG (hle (hu x)) (hvΦ.2.2.2 μ x)⟩
  have hsku : ∀ μ ν x, (Φ.gauge u).K μ ν x = -(Φ.gauge u).K ν μ x := fun μ ν x => by
    show Ad (u x) (Φ.K μ ν x) = -Ad (u x) (Φ.K ν μ x)
    rw [hskΦ μ ν x, Ad, Ad, Matrix.mul_neg, Matrix.neg_mul]
  have hadmu : WalkFamilies.Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) ((walkSeq S n mw hmw' hC).ef ⁻¹' W) (Φ.gauge u) := admissible_QXT_gauge hG hle hu hadmΦ
  -- the sets `Y(σ)` lie in `W`
  have hYc : centreYc S n mw hmw' hC C ⊆ centreYc S n mw hmw' hC Y₀ := fun x hx => by
    obtain ⟨c, hc, hxc⟩ := Set.mem_iUnion₂.1 hx
    exact Set.mem_iUnion₂.2 ⟨c, hCY hc, hxc⟩
  have hYσW : σ ⊆ centreSigma0 S n mw hmw' hC hmn C → (YSigma (S := (walkSeq S n mw hmw' hC)) S.mM n (centreYc S n mw hmw' hC C) (finT (liftF (centreSigma0 S n mw hmw' hC hmn C) σ))) ⊆ (walkSeq S n mw hmw' hC).ef ⁻¹' W := by
    intro hσ x hx
    refine hYW ?_
    rcases hx with hx | hx
    · exact hYc hx
    · obtain ⟨c, hc, hxc⟩ := Set.mem_iUnion₂.1 hx
      have hc' : c ∈ σ := by
        have e : finT (liftF (centreSigma0 S n mw hmw' hC hmn C) σ) = σ := by unfold finT; exact map_liftF hσ
        rw [e] at hc
        exact hc
      exact Set.mem_iUnion₂.2 ⟨c, hσY hc', hxc⟩
  -- the rows at `Ψ` and at `Φ^u` agree on `Y(σ)` (`rowsQ_local`)
  have hrU : ∀ hσ : σ ⊆ centreSigma0 S n mw hmw' hC hmn C, (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT (liftF (centreSigma0 S n mw hmw' hC hmn C) σ))) (rowsQ S n mw hmw' hC hG cset bset rM g Ψ (AdF (u ∘ SFCov.ups (hS S) S.mT S.k n) A))) = (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT (liftF (centreSigma0 S n mw hmw' hC hmn C) σ))) (rowsQ S n mw hmw' hC hG cset bset rM g (Φ.gauge u) (AdF (u ∘ SFCov.ups (hS S) S.mT S.k n) A))) := fun hσ =>
    rowsQ_local_cubes S n mw hmw' hC hn hlev hD h3L hR8 hG cset bset hcO rM g _ _ (fun q hq h9 κ x hx hx' =>
      (hEq.2.1 κ x ⟨hYσW hσ (h9 hx), enl_subset_walkZone hq (Nat.zero_le RW) hx⟩
        ⟨hYσW hσ (h9 hx'), enl_subset_walkZone hq (Nat.zero_le RW) hx'⟩).1) _ _ (fun _ _ _ _ _ _ _ => rfl) _ _ rfl rfl
  -- the rows at `Φ^u` are `Ad_u` of those at `Φ` (`rows_quad_gauge_C`, `‖Ad_u‖ = 1`)
  have hAd1 : ∀ z (Y : Matrix (Fin N) (Fin N) ℂ), ‖Ad (u z) Y‖ ≤ 1 * ‖Y‖ := fun z Y => by
    rw [GaugeGroup.opNorm_Ad (hu z), one_mul]
  have hrow : ∀ hσ : σ ⊆ centreSigma0 S n mw hmw' hC hmn C, (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT (liftF (centreSigma0 S n mw hmw' hC hmn C) σ))) (rowsQ S n mw hmw' hC hG cset bset rM g (Φ.gauge u) (AdF (u ∘ SFCov.ups (hS S) S.mT S.k n) A))) = rowAd (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT (liftF (centreSigma0 S n mw hmw' hC hmn C) σ))) u (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT (liftF (centreSigma0 S n mw hmw' hC hmn C) σ))) (rowsQ S n mw hmw' hC hG cset bset rM g Φ A)) := fun hσ => by
    have e := HR S hSh hn mw hmw' hC hD hlev hR2 hRM hML hR8 (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) h𝔔 hG Φ.U ((0 : Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw' hC))), Φ.K, Φ.ψ, Φ.p) u (fun x => hle (hu x)) le_rfl hAd1
      (by rw [quad_eq_move]; exact hadmΦ.mono (hYσW hσ)) (by rw [quad_eq_move]; exact hadmu.mono (hYσW hσ)) cset bset
      hcO g A hA (by rw [one_mul]; exact hsA1) (by rw [one_mul]; exact hsA2)
    rwa [quad_eq_move] at e
  -- the smallness of the rows at `Φ^u` and at `Ψ` (`layerNorm_rowAd_le`)
  have h16 : ∀ x (Y : Matrix (Fin N) (Fin N) ℂ), ‖Ad (u x) Y‖ ≤ 16 * ‖Y‖ := fun x Y => by
    rw [GaugeGroup.opNorm_Ad (hu x)]; linarith only [norm_nonneg Y]
  have hsmu : ∀ hσ : σ ⊆ centreSigma0 S n mw hmw' hC hmn C, Real.exp (112 * κ₁) * retainedTripleSetLayerNorm (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT (liftF (centreSigma0 S n mw hmw' hC hmn C) σ))) (fun _ => 1) (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT (liftF (centreSigma0 S n mw hmw' hC hmn C) σ))) (rowsQ S n mw hmw' hC hG cset bset rM g (Φ.gauge u) (AdF (u ∘ SFCov.ups (hS S) S.mT S.k n) A))) ≤
      c₁₂ := fun hσ => by
    rw [hrow hσ]
    have h1 := layerNorm_rowAd_le (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT (liftF (centreSigma0 S n mw hmw' hC hmn C) σ))) (fun _ => 1) (fun _ => zero_le_one) h16 (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT (liftF (centreSigma0 S n mw hmw' hC hmn C) σ))) (rowsQ S n mw hmw' hC hG cset bset rM g Φ A))
    have he := (Real.exp_pos (112 * κ₁)).le
    have h2 := mul_le_mul_of_nonneg_left h1 he
    have h3 := hsm hσ
    linarith only [h2, h3]
  have key := consTQ_gauge_loc S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn C hPF hc₁₂ hκ σ cset bset rM g
    Φ.U (Φ.gauge u).U Ψ.U ((0 : Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw' hC))), Φ.K, Φ.ψ, Φ.p) ((0 : Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw' hC))), (Φ.gauge u).K, (Φ.gauge u).ψ, (Φ.gauge u).p) ((0 : Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw' hC))), Ψ.K, Ψ.ψ, Ψ.p) hvΦ hskΦ hvu
    hsku hvΨ hskΨ
    u (fun x => hle (hu x)) h16 (by rw [quad_eq_move, quad_eq_move]) W
    (by rw [quad_eq_move, quad_eq_move]; exact hEq.symm) A (AdF (u ∘ SFCov.ups (hS S) S.mT S.k n) A)
    (fun hσ => by rw [quad_eq_move]; exact hadmΦ.mono (hYσW hσ))
    (fun hσ => by rw [quad_eq_move]; exact hadmu.mono (hYσW hσ))
    (fun hσ => by rw [quad_eq_move]; exact hadmΨ.mono (hYσW hσ))
    (fun hσ _ _ _ _ hq => Or.inl (hq.trans (hYσW hσ)))
    (fun hσ => by rw [quad_eq_move, quad_eq_move]; exact hrow hσ)
    (fun hσ => by rw [quad_eq_move, quad_eq_move]; exact congrArg (rowP _ W) (hrU hσ))
    (fun _ c => rowsProj_mem hG _ _) (fun _ c => rowsProj_mem hG _ _) (fun _ c => rowsProj_mem hG _ _)
    (fun hσ => by rw [quad_eq_move]; exact hsm hσ) (fun hσ => by rw [quad_eq_move]; exact hsmu hσ)
    (fun hσ => by rw [quad_eq_move, hrU hσ]; exact hsmu hσ) hCS hK' hKK
    (fun hσ s hs => by rw [quad_eq_move]; exact hP hσ s hs)
  rwa [quad_eq_move, quad_eq_move] at key

end RetainedUnit
end CoreLean
