module

public import CoreLean.LAConsSum
public import CoreLean.LAPotentials

@[expose] public section

/-! # The constituent part of the potentials at a quadruple

BALABAN_CORE.tex, proof of `prop:localised-action`, `eq:potential-background`: the third term `Σ'_𝔠 f_{𝔠,Y}(A)` over the
constituents of the first two kinds with `Y_𝔠 ⊂ Y`, and the fourth `Σ_□Σ_{Y₀ : Y₀^{∼2} = Y}f_{□,Y₀}(A)` over those of
the third kind; and (i), "Summing over `τ`, and exchanging the finite sums".

At a quadruple `Φ` of the walk sequence, for finite sets `K₁₂`, `K₃` of constituents with the centres `C(𝔠)` (finite
sets of centres of cubes of `π_n`) and the functions `𝖪_𝔠` of the field: `VconsQ` is `Vcons` with the terms
`consTQ`, the universe `𝒰` of all the cells of `π_n` and the map `Y₀ ↦ Y₀^{∼2}` (`enl2Cells`). `sum_VconsQ`: its sum
over the unions `Y` is `Σ_𝔠𝖪_𝔠(ℋ_{σ₀}(1; 𝔟) − ℋ_{σ₀}(1; 0))` once every constituent satisfies `ConsGood` (it reads the
field on a set of its centre, is holomorphic at the differences of the fields and bounded on the polydisc), with the
conclusions of `prop:parameter-field` at every centre and the data small on every `Z(σ)` (`sum_Vcons`, `sum_consTQ`).
* `enl2Cells`, `VconsQ`, `ConsGood`, `sum_VconsQ`. -/

open scoped Classical Matrix.Norms.L2Operator
open Filter Topology Metric

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal BlockPaths
  AverageHolo ParamExp WalkFamilies WalkBridge

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable (S : SeqDom) (n mw : ℕ) (hmw' : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)

local notation "TT" => WalkFamilies.walkSeq S n mw hmw' hC

/-- **`Y₀^{∼2}`** as a set of cells of `π_n`: the cells whose cubes lie in the second enlargement of the union of the
cubes of `Y₀`. -/
def enl2Cells (hmn : S.mM + n ≤ (TT).mT + (TT).k) (Y₀ : Finset (Tor (ellT (TT).L (TT).mT))) :
    Finset (Tor (ellT (TT).L (TT).mT)) :=
  (lat_piSide_finite (S := TT) hmn).toFinset.filter fun c =>
    cell (piSide (S := TT) S.mM n) c ⊆ RetainedSmallField.tildeIter (TT) (piSide (S := TT) S.mM n) 2 (centreYc S n mw hmw' hC Y₀)

/-- **The constituent part of the potential** `𝐕(Y; Φ, A)` (see the module documentation). -/
def VconsQ {hM : 12 ≤ (TT).L ^ (TT).mM} {hR : 12 * (TT).L ≤ (TT).R}
    {ΩD : Set (Tor (ellT (TT).L (TT).mT))} (hD : GridDirichlet (TT) hM hR ΩD) [Fact (S.IsWide ΩD)] {RW : ℕ}
    {IH I0 IT : Type} (ωH : IH → RWalk hD RW)
    (KH : IH → Quad (TT) N → (LBond (TT) → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 (TT)))
    (ω0 : I0 → RWalk hD RW)
    (K0 : I0 → Quad (TT) N → (LBond (TT) → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 (TT)))
    (ωT : IT → RWalk hD RW)
    (KT : IT → Quad (TT) N → (Form2 N (SequenceAverages.N0 (TT)) × Form0 N (SequenceAverages.N0 (TT)) ×
      Form1 N (SequenceAverages.N0 (TT))) →L[ℂ] Form1 N (SequenceAverages.N0 (TT)))
    (a₃ a₅ : ℝ) (hG : G.LieInput) (hmn : S.mM + n ≤ (TT).mT + (TT).k)
    (cset : Finset (Fin 4 × CoarseL (hS S) S.mT S.k n)) (bset : Finset (Fin 4 × FineL (hS S) S.mT S.k n))
    (rM g : ℝ) (Φ : Quad (TT) N) {ι : Type*} (K₁₂ K₃ : Finset ι) (Cc : ι → Finset (Tor (ellT (TT).L (TT).mT)))
    (Kf : ι → Form1 N (SequenceAverages.N0 (TT)) → ℂ) (Y : Finset (Tor (ellT (TT).L (TT).mT)))
    (A : Form1 N (nn (hS S) S.mT S.k n)) : ℂ :=
  Vcons (lat_piSide_finite (S := TT) hmn).toFinset K₁₂ K₃ Cc (enl2Cells S n mw hmw' hC hmn)
    (fun i σ => consTQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn (Cc i) cset bset rM g Φ (Kf i) σ A) Y

/-- **The hypotheses on a constituent** of `sum_consTQ`: `𝖪` reads the field on a set `CS` of its centre, is
holomorphic at the differences of the fields with parameters on the polydisc of the radius `e^{κ₁}`, and bounded at
the difference of the fields of `σ₀` on the polydisc of the radius `e^{κ'}`. -/
def ConsGood {hM : 12 ≤ (TT).L ^ (TT).mM} {hR : 12 * (TT).L ≤ (TT).R}
    {ΩD : Set (Tor (ellT (TT).L (TT).mT))} (hD : GridDirichlet (TT) hM hR ΩD) [Fact (S.IsWide ΩD)] {RW : ℕ}
    {IH I0 IT : Type} (ωH : IH → RWalk hD RW)
    (KH : IH → Quad (TT) N → (LBond (TT) → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 (TT)))
    (ω0 : I0 → RWalk hD RW)
    (K0 : I0 → Quad (TT) N → (LBond (TT) → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 (TT)))
    (ωT : IT → RWalk hD RW)
    (KT : IT → Quad (TT) N → (Form2 N (SequenceAverages.N0 (TT)) × Form0 N (SequenceAverages.N0 (TT)) ×
      Form1 N (SequenceAverages.N0 (TT))) →L[ℂ] Form1 N (SequenceAverages.N0 (TT)))
    (a₃ a₅ : ℝ) (hG : G.LieInput) (hmn : S.mM + n ≤ (TT).mT + (TT).k)
    (cset : Finset (Fin 4 × CoarseL (hS S) S.mT S.k n)) (bset : Finset (Fin 4 × FineL (hS S) S.mT S.k n))
    (rM g : ℝ) (Φ : Quad (TT) N) (A : Form1 N (nn (hS S) S.mT S.k n)) (κ₁ κp : ℝ)
    (C : Finset (Tor (ellT (TT).L (TT).mT))) (K : Form1 N (SequenceAverages.N0 (TT)) → ℂ) : Prop :=
  ∃ CS ⊆ centreYc S n mw hmw' hC C, (∀ X, K (formP CS X) = K X) ∧
    (∀ σ : Finset (Tor (ellT (TT).L (TT).mT)), σ ⊆ centreSigma0 S n mw hmw' hC hmn C → ∀ t : σ → ℂ,
      (∀ c, ‖t c‖ < Real.exp κ₁) → AnalyticAt ℂ K
      (formP CS (paramField hG S.mM n (centreYc S n mw hmw' hC C) σ ωH KH ω0 K0 ωT KT a₃ a₅ (extendParam σ t) Φ
          (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) σ)
            (rowsQ S n mw hmw' hC hG cset bset rM g Φ A))).val -
        formP CS (paramField hG S.mM n (centreYc S n mw hmw' hC C) σ ωH KH ω0 K0 ωT KT a₃ a₅ (extendParam σ t) Φ
          (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) σ) 0)).val)) ∧
    ∃ F : ℝ, ∀ p : centreSigma0 S n mw hmw' hC hmn C → ℂ, (∀ i, ‖p i‖ < Real.exp κp) →
      ‖K ((paramField hG S.mM n (centreYc S n mw hmw' hC C) (centreSigma0 S n mw hmw' hC hmn C) ωH KH ω0 K0 ωT KT
          a₃ a₅ (extendParam (centreSigma0 S n mw hmw' hC hmn C) p) Φ
          (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (centreSigma0 S n mw hmw' hC hmn C))
            (rowsQ S n mw hmw' hC hG cset bset rM g Φ A))).val -
        (paramField hG S.mM n (centreYc S n mw hmw' hC C) (centreSigma0 S n mw hmw' hC hmn C) ωH KH ω0 K0 ωT KT
          a₃ a₅ (extendParam (centreSigma0 S n mw hmw' hC hmn C) p) Φ
          (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (centreSigma0 S n mw hmw' hC hmn C)) 0)).val)‖ ≤ F

/-- **The sum of the constituent parts of the potentials** (see the module documentation). -/
theorem sum_VconsQ {hM : 12 ≤ (TT).L ^ (TT).mM} {hR : 12 * (TT).L ≤ (TT).R}
    {ΩD : Set (Tor (ellT (TT).L (TT).mT))} (hD : GridDirichlet (TT) hM hR ΩD) [Fact (S.IsWide ΩD)] {RW : ℕ}
    {IH I0 IT : Type} (ωH : IH → RWalk hD RW)
    (KH : IH → Quad (TT) N → (LBond (TT) → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 (TT)))
    (ω0 : I0 → RWalk hD RW)
    (K0 : I0 → Quad (TT) N → (LBond (TT) → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 (TT)))
    (ωT : IT → RWalk hD RW)
    (KT : IT → Quad (TT) N → (Form2 N (SequenceAverages.N0 (TT)) × Form0 N (SequenceAverages.N0 (TT)) ×
      Form1 N (SequenceAverages.N0 (TT))) →L[ℂ] Form1 N (SequenceAverages.N0 (TT)))
    (a₃ a₅ : ℝ) (hG : G.LieInput) (hmn : S.mM + n ≤ (TT).mT + (TT).k)
    (cset : Finset (Fin 4 × CoarseL (hS S) S.mT S.k n)) (bset : Finset (Fin 4 × FineL (hS S) S.mT S.k n))
    (rM g : ℝ) (U : Config N (SequenceAverages.N0 (TT)))
    (v : Form1 N (SequenceAverages.N0 (TT)) × Form2 N (SequenceAverages.N0 (TT)) ×
      Form0 N (SequenceAverages.N0 (TT)) × Form1 N (SequenceAverages.N0 (TT)))
    (A : Form1 N (nn (hS S) S.mT S.k n))
    {κ₁ β B δ θ ccube cE γ : ℝ} {RX : ℕ} {c₁₂ C₁₉ : ℝ}
    (hPF : ∀ Yc, PFConclusions hG S.mM n Yc κ₁ β B δ θ ccube cE γ RX ωH KH ω0 K0 ωT KT c₁₂ C₁₉ a₃ a₅)
    (hLoc : ∀ Yc, PFLocalisation hG S.mM n Yc κ₁ β ccube cE γ RX ωH KH ω0 K0 ωT KT c₁₂ a₃ a₅)
    (hMono : ∀ Yc, PFMono hG S.mM n Yc κ₁ β ccube cE γ RX ωH KH ω0 K0 ωT KT c₁₂ a₃ a₅)
    (hc₁₂ : 0 ≤ c₁₂) {κp : ℝ} (hκ1 : 1 ≤ κp) (hκ₁ : κp < κ₁)
    (hv : LieCQuad G v) (hskew : ∀ μ ν x, v.2.1 μ ν x = -v.2.1 ν μ x)
    (hadm : WalkFamilies.Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) Set.univ
      (Quad.move U v))
    (h𝔟 : ∀ c, rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U v) A c ∈ G.lieC)
    (h𝔟s : ∀ (Yc : Set (Tor (ellT (TT).L (TT).mT))) (σ : Finset (Tor (ellT (TT).L (TT).mT))),
      Real.exp (112 * κ₁) * retainedTripleSetLayerNorm (ZSigma hD S.mM n Yc σ) (fun _ => 1)
        (rowsOf (ZSigma hD S.mM n Yc σ) (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U v) A)) ≤ c₁₂)
    {ι : Type*} (K₁₂ K₃ : Finset ι) (Cc : ι → Finset (Tor (ellT (TT).L (TT).mT)))
    (hCc : ∀ i, Cc i ⊆ (lat_piSide_finite (S := TT) hmn).toFinset)
    (Kf : ι → Form1 N (SequenceAverages.N0 (TT)) → ℂ)
    (hgood : ∀ i ∈ K₁₂ ∪ K₃, ConsGood S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g (Quad.move U v) A
      κ₁ κp (Cc i) (Kf i)) :
    ∑ Y ∈ (lat_piSide_finite (S := TT) hmn).toFinset.powerset,
        VconsQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g (Quad.move U v) K₁₂ K₃ Cc Kf Y A =
      (∑ i ∈ K₁₂, Kf i ((paramField hG S.mM n (centreYc S n mw hmw' hC (Cc i)) (centreSigma0 S n mw hmw' hC hmn (Cc i))
          ωH KH ω0 K0 ωT KT a₃ a₅ (extendParam (centreSigma0 S n mw hmw' hC hmn (Cc i)) fun _ => 1) (Quad.move U v)
          (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC (Cc i)) (centreSigma0 S n mw hmw' hC hmn (Cc i)))
            (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U v) A))).val -
        (paramField hG S.mM n (centreYc S n mw hmw' hC (Cc i)) (centreSigma0 S n mw hmw' hC hmn (Cc i))
          ωH KH ω0 K0 ωT KT a₃ a₅ (extendParam (centreSigma0 S n mw hmw' hC hmn (Cc i)) fun _ => 1) (Quad.move U v)
          (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC (Cc i)) (centreSigma0 S n mw hmw' hC hmn (Cc i))) 0)).val)) +
      ∑ i ∈ K₃, Kf i ((paramField hG S.mM n (centreYc S n mw hmw' hC (Cc i)) (centreSigma0 S n mw hmw' hC hmn (Cc i))
          ωH KH ω0 K0 ωT KT a₃ a₅ (extendParam (centreSigma0 S n mw hmw' hC hmn (Cc i)) fun _ => 1) (Quad.move U v)
          (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC (Cc i)) (centreSigma0 S n mw hmw' hC hmn (Cc i)))
            (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U v) A))).val -
        (paramField hG S.mM n (centreYc S n mw hmw' hC (Cc i)) (centreSigma0 S n mw hmw' hC hmn (Cc i))
          ωH KH ω0 K0 ωT KT a₃ a₅ (extendParam (centreSigma0 S n mw hmw' hC hmn (Cc i)) fun _ => 1) (Quad.move U v)
          (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC (Cc i)) (centreSigma0 S n mw hmw' hC hmn (Cc i))) 0)).val) := by
  unfold VconsQ
  rw [sum_Vcons _ K₁₂ K₃ Cc (fun i _ => hCc i) (fun i _ => hCc i) (enl2Cells S n mw hmw' hC hmn)
    (fun Y₀ _ => by unfold enl2Cells; exact Finset.filter_subset _ _)]
  have hterm : ∀ i ∈ K₁₂ ∪ K₃, ∑ σ ∈ (lat_piSide_finite (S := TT) hmn).toFinset.powerset.filter (fun σ => Disjoint σ (Cc i)),
      consTQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn (Cc i) cset bset rM g (Quad.move U v) (Kf i) σ A =
      Kf i ((paramField hG S.mM n (centreYc S n mw hmw' hC (Cc i)) (centreSigma0 S n mw hmw' hC hmn (Cc i))
          ωH KH ω0 K0 ωT KT a₃ a₅ (extendParam (centreSigma0 S n mw hmw' hC hmn (Cc i)) fun _ => 1) (Quad.move U v)
          (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC (Cc i)) (centreSigma0 S n mw hmw' hC hmn (Cc i)))
            (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U v) A))).val -
        (paramField hG S.mM n (centreYc S n mw hmw' hC (Cc i)) (centreSigma0 S n mw hmw' hC hmn (Cc i))
          ωH KH ω0 K0 ωT KT a₃ a₅ (extendParam (centreSigma0 S n mw hmw' hC hmn (Cc i)) fun _ => 1) (Quad.move U v)
          (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC (Cc i)) (centreSigma0 S n mw hmw' hC hmn (Cc i))) 0)).val) := by
    intro i hi
    obtain ⟨CS, hCS, hK, hKan, F, hKF⟩ := hgood i hi
    have hCL : ((Cc i : Finset (Tor (ellT (TT).L (TT).mT))) : Set (Tor (ellT (TT).L (TT).mT))) ⊆
        Lat (ellT (TT).L (TT).mT) (piSide (S := TT) S.mM n) := fun c hc =>
      (Set.Finite.mem_toFinset _).1 (hCc i (Finset.mem_coe.1 hc))
    exact sum_consTQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn (Cc i) hCL cset bset rM g U v (Kf i) A
      (hPF _) (hLoc _) (hMono _) hc₁₂ hκ1 hκ₁ hv hskew (hadm.mono (Set.subset_univ _)) h𝔟
      (fun σ _ => h𝔟s _ σ) CS hCS hK hKan hKF
  rw [Finset.sum_congr rfl fun i hi => hterm i (Finset.mem_union_left _ hi),
    Finset.sum_congr rfl fun i hi => hterm i (Finset.mem_union_right _ hi)]

end RetainedUnit
end CoreLean
