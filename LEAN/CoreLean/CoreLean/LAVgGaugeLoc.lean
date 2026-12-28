module

public import CoreLean.SupportUniv
public import CoreLean.BGA5
public import CoreLean.RemVgLocal
public import CoreLean.WilsonLoop.Core.VariationalCovariance
public import CoreLean.RemVgGauge
public import CoreLean.LAGFormGauge
public import CoreLean.WilsonLoop.Lattice.PlaqIn

@[expose] public section

/-! # `𝐕_g(Y)` at a quadruple which agrees on `Y` with a gauge transform

BALABAN_CORE.tex, proof of `prop:localised-action`(ii), the invariance of the second term: "invariant by Lemma
`lem:remainder-local`(ii)". At a moved quadruple `Φ' = Quad.move U' v'` which agrees on the sites of the cubes of `Y`
with the transform `(Quad.move U v)^u` by `u` with values in a connected `G`, and at `Ad_uA`, `𝐕_g(Y)` takes its value at
`Quad.move U v` and `A`: the transform is a moved quadruple (`Quad_move_gauge`), so by the locality of `𝐕_g`
(`VgQ_local`) the value at `Φ'` is that at the transform, and by the invariance (`VgQ_gauge`) that at `Quad.move U v`;
`‖gAd_uA‖ ⩽ ‖gA‖` (`gFormNorm_AdF_le`).
* `VgQ_gauge_loc`. -/

open scoped Classical Matrix.Norms.L2Operator
open Filter Topology Metric

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SFBounds BlockFormDirichlet WalkBridge PartitionUnity
  SequenceOperators CompressedInverse RetainedUnit ConcretePairing MultiscaleAverages RetainedGauge
  RelativeAverage AxialReference LatticePaths RegularAverages RemainderLocal ParamExp

/-- **`𝐕_g(Y)` at a quadruple which agrees on `Y` with a gauge transform** (see the module documentation). -/
theorem VgQ_gauge_loc {N : ℕ} [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hN : 1 ≤ N) (h : ℕ)
    (h28 : 28 ≤ 2 * h + 1) (rM : ℝ) (hrM : 0 < rM) :
    ∃ c Cb₁ Cb₂ c' Cb₃ Cbg Cg1 Cg2 c'' : ℝ, 0 < c ∧ 0 ≤ Cb₁ ∧ 0 ≤ Cb₂ ∧ 0 < c' ∧ 0 ≤ Cb₃ ∧ 0 ≤ Cbg ∧ 0 ≤ Cg1 ∧
      0 ≤ Cg2 ∧ 0 < c'' ∧ ∃ cl Cl₁ Cl₃ : ℝ, 0 < cl ∧ 0 ≤ Cl₁ ∧ 0 ≤ Cl₃ ∧ ∀ (S : SeqDom), hS S = h → ∀ {n : ℕ} (hn : n < S.k)
      (mw : ℕ) (hmw : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)
      {hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM}
      {hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R}
      {ΩD : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))} (hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR ΩD) [Fact (S.IsWide ΩD)],
      (∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) → 2 * S.L ≤ (walkSeq S n mw hmw hC).R →
      2 * (S.L : ℝ) ≤ (((walkSeq S n mw hmw hC).R * S.L ^ mw : ℕ) : ℝ) → S.L ^ 3 ≤ S.L ^ mw → 8 ≤ S.R →
      22 * S.L ^ mw < S.L ^ S.mM →
      ∀ {RW : ℕ} (hG : G.LieInput) {ccube cE γ β : ℝ} {RX : ℕ},
      (∀ q, QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β q 0 ⊆ QSmall G c 9 q) →
      (∀ q, QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β q 0 ⊆ QSmall G cl 9 q) →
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
      C₁₉ * Real.exp (112 * κp) *
        (6 * C₁₉ * Real.exp (16 * κp) * (5 * (S.L : ℝ) ^ 4 * (S.L : ℝ) ^ (2 * β) * γ)) ≤ 1 / 1024 →
      ∀ {κ₁ : ℝ}, 1 ≤ κ₁ → κ₁ < κp →
      ∀ (hmn : S.mM + n ≤ (walkSeq S n mw hmw hC).mT + (walkSeq S n mw hmw hC).k)
        (U : Config N (SequenceAverages.N0 (walkSeq S n mw hmw hC)))
        (v : Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) × Form2 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) ×
          Form0 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) × Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC))),
      LieCQuad G v → (∀ μ ν x, v.2.1 μ ν x = -v.2.1 ν μ x) →
      ∀ (cset : Finset (Fin 4 × CoarseL (hS S) S.mT S.k n)) (bset : Finset (Fin 4 × FineL (hS S) S.mT S.k n)),
      (∀ c ∈ cset, c ∈ cO S n) → (∀ b ∈ bset, b ∈ bO S n) →
      ∀ (g : ℝ), g ≠ 0 → ∀ (Yy : Site (nn (hS S) S.mT S.k (n + 1)) → Finset (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT)))
        (Y : Finset (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))),
      (∀ y : Site (nn (hS S) S.mT S.k (n + 1)), levelPoint S (n + 1) y ∈ S.Γ (n + 1) → Yy y = Y →
        ∀ z : Site (SequenceAverages.N0 (walkSeq S n mw hmw hC)),
        dist ((walkSeq S n mw hmw hC).ef z) (levelPoint S (n + 1) y) < ((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k n / 2 →
        z ∈ (walkSeq S n mw hmw hC).ef ⁻¹' (⋃ c ∈ (Y : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))), cell (piSide (S := (walkSeq S n mw hmw hC)) S.mM n) c)) →
      Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β)
        ((walkSeq S n mw hmw hC).ef ⁻¹' (⋃ c ∈ (Y : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))), cell (piSide (S := (walkSeq S n mw hmw hC)) S.mM n) c))
        (Quad.move U v) →
      ∀ (u : Site (SequenceAverages.N0 (walkSeq S n mw hmw hC)) → (Matrix (Fin N) (Fin N) ℂ)ˣ), (∀ x, u x ∈ G.carrier) →
      Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β)
        ((walkSeq S n mw hmw hC).ef ⁻¹' (⋃ c ∈ (Y : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))), cell (piSide (S := (walkSeq S n mw hmw hC)) S.mM n) c))
        ((Quad.move U v).gauge u) →
      ∀ (U' : Config N (SequenceAverages.N0 (walkSeq S n mw hmw hC)))
        (v' : Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) × Form2 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) ×
          Form0 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) × Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC))),
      LieCQuad G v' → (∀ μ ν x, v'.2.1 μ ν x = -v'.2.1 ν μ x) →
      Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) ((walkSeq S n mw hmw hC).ef ⁻¹' (⋃ c ∈ (Y : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))), cell (piSide (S := walkSeq S n mw hmw hC) S.mM n) c)) (Quad.move U' v') →
      (Quad.move U' v').EqOn ((Quad.move U v).gauge u) ((walkSeq S n mw hmw hC).ef ⁻¹' (⋃ c ∈ (Y : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))), cell (piSide (S := walkSeq S n mw hmw hC) S.mM n) c) ∩ walkZone hD RW) →
      ∀ {r₁ : ℝ}, 0 < r₁ →
      (1 + 2 * Lr (hS S) ^ 3 * Cb₁) * r₁ < a7 (hS S) rM →
      Real.exp (112 * κp) * (‖(G.lieCSubmodule hG).subtypeL.comp (RetainedSmallField.lieCProj hG)‖ * ((1 + 2 * Lr (hS S) ^ 3 * Cb₁) * r₁ + 2 * Lr (hS S) ^ 3 * (Cul (hS S) rM * ((1 + 2 * Lr (hS S) ^ 3 * Cb₁) * r₁) ^ 2))) ≤ c₁₂ →
      (1 + 2 * Lr (hS S) ^ 3 * Cb₂) * r₁ < a7 (hS S) rM →
      ((1 + 2 * Lr (hS S) ^ 3 * Cb₂) * r₁ + 2 * Lr (hS S) ^ 3 * (Cul (hS S) rM * ((1 + 2 * Lr (hS S) ^ 3 * Cb₂) * r₁) ^ 2)) ≤ c' →
      (1 + 2 * Lr (hS S) ^ 3 * Cb₃) * r₁ ≤ a7 (hS S) rM →
      16 * (Real.exp (112 * κp) * (‖(G.lieCSubmodule hG).subtypeL.comp (RetainedSmallField.lieCProj hG)‖ * ((1 + 2 * Lr (hS S) ^ 3 * Cb₃) * r₁ + 2 * Lr (hS S) ^ 3 * (Cul (hS S) rM * ((1 + 2 * Lr (hS S) ^ 3 * Cb₃) * r₁) ^ 2)))) ≤ c₁₂ →
      (1 + 2 * Lr (hS S) ^ 3 * Cbg) * r₁ ≤ a7 (hS S) rM →
      (1 + 2 * Lr (hS S) ^ 3 * Cg1) * r₁ < a7 (hS S) rM →
      (1 + 2 * Lr (hS S) ^ 3 * Cg2) * r₁ ≤ a7 (hS S) rM →
      ((1 + 2 * Lr (hS S) ^ 3 * Cg1) * r₁ + 2 * Lr (hS S) ^ 3 * (Cul (hS S) rM * ((1 + 2 * Lr (hS S) ^ 3 * Cg1) * r₁) ^ 2)) ≤ c'' →
      (1 + 2 * Lr (hS S) ^ 3 * Cl₁) * r₁ < a7 (hS S) rM →
      Real.exp (112 * κp) * (‖(G.lieCSubmodule hG).subtypeL.comp (RetainedSmallField.lieCProj hG)‖ *
          ((1 + 2 * Lr (hS S) ^ 3 * Cl₁) * r₁ +
            2 * Lr (hS S) ^ 3 * (Cul (hS S) rM * ((1 + 2 * Lr (hS S) ^ 3 * Cl₁) * r₁) ^ 2))) ≤ c₁₂ →
      (1 + 2 * Lr (hS S) ^ 3 * Cl₃) * r₁ < a7 (hS S) rM →
      Real.exp (112 * κp) * (‖(G.lieCSubmodule hG).subtypeL.comp (RetainedSmallField.lieCProj hG)‖ *
          ((1 + 2 * Lr (hS S) ^ 3 * Cl₃) * r₁ +
            2 * Lr (hS S) ^ 3 * (Cul (hS S) rM * ((1 + 2 * Lr (hS S) ^ 3 * Cl₃) * r₁) ^ 2))) ≤ c₁₂ →
      ∀ A ∈ Metric.ball (0 : Form1 N (nn (hS S) S.mT S.k n)) (r₁ / ‖(g : ℂ)‖), (∀ μ z, A μ z ∈ G.lieC) →
        VgQ S n mw hmw hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g Yy (Quad.move U' v') Y
            (AdF (u ∘ SFCov.ups (hS S) S.mT S.k n) A) =
          VgQ S n mw hmw hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g Yy (Quad.move U v) Y A := by
  obtain ⟨c, Cb₁, Cb₂, c', Cb₃, Cbg, Cg1, Cg2, c'', hc, hCb₁, hCb₂, hc', hCb₃, hCbg, hCg1, hCg2, hc'', HG⟩ :=
    VgQ_gauge G hGc hconn hN h h28 rM hrM
  obtain ⟨cl, Cl₁, Cl₃, hcl, hCl₁, hCl₃, HL⟩ := VgQ_local G hGc hN h h28 rM hrM
  refine ⟨c, Cb₁, Cb₂, c', Cb₃, Cbg, Cg1, Cg2, c'', hc, hCb₁, hCb₂, hc', hCb₃, hCbg, hCg1, hCg2, hc'', cl, Cl₁, Cl₃,
    hcl, hCl₁, hCl₃, ?_⟩
  intro S hSh n hn mw hmw hC hM hR ΩD hD hWD hlev hR2 hRM hML hR8 h22 RW hG ccube cE γ β RX h𝔔 h𝔔l hloc κp B δ θ IH I0
    IT ωH KH ω0 K0 ωT KT c₁₂ C₁₉ a₃ a₅ hPF hκ hL2 hRMs hRMT hθ hr hC₁₉ hM6 h66 hmM1 hRMo hRM1o hωL hγs κ₁ hκ₁ hκ₁p
    hmn U v hv hs cset bset hcO hbO g hg Yy Y hYy hadm u hu hadmu U' v' hv' hs' hadm' hEq r₁ hr₁ hr₁a hr₁s hr₂a hr₂c
    hr₃a hr16 hrga hrg1 hrg2 hrgc hl1a hl1s hl3a hl3s A hA hAm
  have hComplex := AverageHolo.carrier_le_complexified G hGc hconn
  -- `‖gA‖ < r₁` and `‖gAd_uA‖ < r₁`
  have hg0 : 0 < ‖(g : ℂ)‖ := norm_pos_iff.2 (by exact_mod_cast hg)
  have hg1 : ‖(g : ℂ) • A‖ < r₁ := by
    rw [norm_smul]
    have h1 : ‖A‖ < r₁ / ‖(g : ℂ)‖ := by simpa [Metric.mem_ball, dist_zero_right] using hA
    rw [lt_div_iff₀ hg0] at h1
    linarith only [h1]
  have hg2 : ‖(g : ℂ) • (AdF (u ∘ SFCov.ups (hS S) S.mT S.k n) A)‖ < r₁ :=
    lt_of_le_of_lt (RetainedUnit.gFormNorm_AdF_le G S n hu g A) hg1
  -- the transform is a moved quadruple (`Quad_move_gauge`)
  have e := Quad_move_gauge U v u
  have hv2 : LieCQuad G (AdF u v.1, fun μ ν x => Ad (u x) (v.2.1 μ ν x), fun x => Ad (u x) (v.2.2.1 x), AdF u v.2.2.2) :=
    ⟨fun μ x => GaugeGroup.Ad_mem_lieC hG (hComplex (hu x)) (hv.1 μ x),
      fun μ ν x => GaugeGroup.Ad_mem_lieC hG (hComplex (hu x)) (hv.2.1 μ ν x),
      fun x => GaugeGroup.Ad_mem_lieC hG (hComplex (hu x)) (hv.2.2.1 x),
      fun μ x => GaugeGroup.Ad_mem_lieC hG (hComplex (hu x)) (hv.2.2.2 μ x)⟩
  have hs2 : ∀ μ ν x, ((AdF u v.1, fun μ ν x => Ad (u x) (v.2.1 μ ν x), fun x => Ad (u x) (v.2.2.1 x), AdF u v.2.2.2)).2.1 μ ν x = -((AdF u v.1, fun μ ν x => Ad (u x) (v.2.1 μ ν x), fun x => Ad (u x) (v.2.2.1 x), AdF u v.2.2.2)).2.1 ν μ x := fun μ ν x => by
    show Ad (u x) (v.2.1 μ ν x) = -Ad (u x) (v.2.1 ν μ x)
    rw [hs μ ν x]
    simp only [Ad, Matrix.mul_neg, Matrix.neg_mul]
  have hadm2 : Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) ((walkSeq S n mw hmw hC).ef ⁻¹' (⋃ c ∈ (Y : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))), cell (piSide (S := walkSeq S n mw hmw hC) S.mM n) c))
      (Quad.move (U.gauge u) (AdF u v.1, fun μ ν x => Ad (u x) (v.2.1 μ ν x), fun x => Ad (u x) (v.2.2.1 x), AdF u v.2.2.2)) := by
    rw [← e]; exact hadmu
  have hEq2 : (Quad.move U' v').EqOn (Quad.move (U.gauge u) (AdF u v.1, fun μ ν x => Ad (u x) (v.2.1 μ ν x), fun x => Ad (u x) (v.2.2.1 x), AdF u v.2.2.2)) ((walkSeq S n mw hmw hC).ef ⁻¹' (⋃ c ∈ (Y : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))), cell (piSide (S := walkSeq S n mw hmw hC) S.mM n) c) ∩ walkZone hD RW) := by
    rw [← e]; exact hEq
  -- the locality of `𝐕_g` (`VgQ_local`), then its invariance (`VgQ_gauge`)
  rw [HL S hSh hn mw hmw hC hD hlev hR2 hRM hML hR8 h22 hM6 hG h𝔔l hloc hPF hκ hmn U' (U.gauge u) v' (AdF u v.1, fun μ ν x => Ad (u x) (v.2.1 μ ν x), fun x => Ad (u x) (v.2.2.1 x), AdF u v.2.2.2) hv' hv2 hs'
    hs2 cset bset hcO g Yy Y hYy hadm' hadm2 hEq2 (AdF (u ∘ SFCov.ups (hS S) S.mT S.k n) A) (AdF (u ∘ SFCov.ups (hS S) S.mT S.k n) A) hl1a hl1s hl3a hl3s hg2 hg2 (fun _ _ _ _ => rfl), ← e]
  exact HG S hSh hn mw hmw hC hD hlev hR2 hRM hML hR8 h22 hG h𝔔 hloc hPF hκ hL2 hRMs hRMT hθ hr hC₁₉ hM6 h66 hmM1
    hRMo hRM1o hωL hγs hκ₁ hκ₁p hmn U v hv hs cset bset hcO hbO g hg Yy Y hYy hadm u hu hadmu hr₁ hr₁a hr₁s hr₂a hr₂c
    hr₃a hr16 hrga hrg1 hrg2 hrgc A hA hAm

end WalkFamilies
end CoreLean
