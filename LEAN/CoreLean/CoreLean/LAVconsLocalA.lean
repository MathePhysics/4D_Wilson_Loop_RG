module

public import CoreLean.RemRowsLocal
public import CoreLean.GridU17
public import CoreLean.LAIII39
public import CoreLean.LAV3

@[expose] public section

/-! # The constituent part of the potential depends on `A` on the bonds of `Y` only

BALABAN_CORE.tex, `prop:localised-action`: `𝐕(Y; A)` is a function of `A` on the bonds of `𝖻^*(Λ)` in `Y`, the bonds with
both ends in `Y`. For `𝐕_g` and `𝐕_J` this is `lem:remainder-local`(ii). A term `f_{𝔠,σ}` of a constituent reads `A` through
the rows of the data `𝔟(A)` in the region of the term, the union of its centre and its parameter cubes
(`consTQ_local`), and these agree at two functions `A` which agree on the bonds with both ends in the region
(`rowsQ_local`; `consTQ_congr_A`, for the pairs and for the background). The regions of the terms of `Y` lie in `Y`
(`VconsQ_congr_A`, at one quadruple).
* `consTQ_congr_A`, `VconsQ_congr_A`. -/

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

/-- **A term of a constituent depends on `A` on the bonds of its region only** (see the module documentation). -/
theorem consTQ_congr_A {hM : 12 ≤ (TT).L ^ (TT).mM} {hR : 12 * (TT).L ≤ (TT).R}
    {ΩD : Set (Tor (ellT (TT).L (TT).mT))} (hD : GridDirichlet (TT) hM hR ΩD) [Fact (S.IsWide ΩD)] {RW : ℕ}
    {IH I0 IT : Type} {ωH : IH → RWalk hD RW}
    {KH : IH → Quad (TT) N → (LBond (TT) → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 (TT))}
    {ω0 : I0 → RWalk hD RW}
    {K0 : I0 → Quad (TT) N → (LBond (TT) → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 (TT))}
    {ωT : IT → RWalk hD RW}
    {KT : IT → Quad (TT) N → (Form2 N (SequenceAverages.N0 (TT)) × Form0 N (SequenceAverages.N0 (TT)) ×
      Form1 N (SequenceAverages.N0 (TT))) →L[ℂ] Form1 N (SequenceAverages.N0 (TT))}
    {a₃ a₅ κ₁ β B δ θ ccube cE γ : ℝ} {RX : ℕ} {c₁₂ C₁₉ : ℝ} (hG : G.LieInput) (hn : n < S.k)
    (hlev : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) (h3L : 3 * S.L ≤ S.L ^ mw) (hR8 : 8 ≤ S.R)
    (hPF : ∀ Yc, PFConclusions hG S.mM n Yc κ₁ β B δ θ ccube cE γ RX ωH KH ω0 K0 ωT KT c₁₂ C₁₉ a₃ a₅)
    (hmn : S.mM + n ≤ (TT).mT + (TT).k) (hκ : 0 < κ₁)
    (cset : Finset (Fin 4 × CoarseL (hS S) S.mT S.k n)) (bset : Finset (Fin 4 × FineL (hS S) S.mT S.k n))
    (hcO : ∀ c ∈ cset, c ∈ cO S n) (rM g : ℝ)
    (U : Config N (SequenceAverages.N0 (TT)))
    (v : Form1 N (SequenceAverages.N0 (TT)) × Form2 N (SequenceAverages.N0 (TT)) × Form0 N (SequenceAverages.N0 (TT)) ×
      Form1 N (SequenceAverages.N0 (TT)))
    (hv : LieCQuad G v) (hskew : ∀ μ ν x, v.2.1 μ ν x = -v.2.1 ν μ x)
    (C σ : Finset (Tor (ellT (TT).L (TT).mT)))
    (hadm : σ ⊆ centreSigma0 S n mw hmw' hC hmn C →
      WalkFamilies.Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β)
        (YSigma (S := TT) S.mM n (centreYc S n mw hmw' hC C) (σ : Set (Tor (ellT (TT).L (TT).mT)))) (Quad.move U v))
    (K : Form1 N (SequenceAverages.N0 (TT)) → ℂ) (hKC : ∀ X, K (formP (centreYc S n mw hmw' hC C) X) = K X)
    (A₁ A₂ : Form1 N (nn (hS S) S.mT S.k n))
    (h₁ : σ ⊆ centreSigma0 S n mw hmw' hC hmn C →
      Real.exp (112 * κ₁) * retainedTripleSetLayerNorm (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) σ) (fun _ => 1)
        (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) σ)
          (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U v) A₁)) ≤ c₁₂ ∧
      ConsGoodAt S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG cset bset rM g (Quad.move U v) A₁ κ₁ C K σ)
    (h₂ : σ ⊆ centreSigma0 S n mw hmw' hC hmn C →
      Real.exp (112 * κ₁) * retainedTripleSetLayerNorm (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) σ) (fun _ => 1)
        (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) σ)
          (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U v) A₂)) ≤ c₁₂ ∧
      ConsGoodAt S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG cset bset rM g (Quad.move U v) A₂ κ₁ C K σ)
    (hA : ∀ μ z, levelPoint S n z ∈ centreYc S n mw hmw' hC C ∪ ⋃ c ∈ (σ : Set (Tor (ellT (TT).L (TT).mT))), cell (piSide (S := TT) S.mM n) c →
      levelPoint S n (z + unit _ μ) ∈ centreYc S n mw hmw' hC C ∪ ⋃ c ∈ (σ : Set (Tor (ellT (TT).L (TT).mT))), cell (piSide (S := TT) S.mM n) c →
      A₁ μ z = A₂ μ z) :
    consTQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn C cset bset rM g (Quad.move U v) K σ A₁ =
      consTQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn C cset bset rM g (Quad.move U v) K σ A₂ := by
  by_cases hσ₀ : σ ⊆ centreSigma0 S n mw hmw' hC hmn C
  swap
  · unfold consTQ cubeTQ liftT
    rw [if_neg fun h => hσ₀ h.1, if_neg fun h => hσ₀ h.1]
  obtain ⟨h𝔟₁, CS₁, hKCS₁, hKan₁⟩ := h₁ hσ₀
  obtain ⟨h𝔟₂, CS₂, hKCS₂, hKan₂⟩ := h₂ hσ₀
  have hfin : finT (liftF (centreSigma0 S n mw hmw' hC hmn C) σ) = σ := by unfold finT; exact map_liftF hσ₀
  have hσ' : ((finT (liftF (centreSigma0 S n mw hmw' hC hmn C) σ) : Finset (Tor (ellT (TT).L (TT).mT))) :
      Set (Tor (ellT (TT).L (TT).mT))) ⊆ paramCubes (S := TT) S.mM n (centreYc S n mw hmw' hC C) := fun c hc => by
    have hc0 : c ∈ centreSigma0 S n mw hmw' hC hmn C := finT_sub _ hc
    have h2 := Finset.mem_filter.1 hc0
    simp only [paramCubes, Set.mem_ofPred_eq]
    exact ⟨(Set.Finite.mem_toFinset _).1 h2.1, h2.2⟩
  -- the holomorphy at the fields of the term
  have hKan : ∀ (A : Form1 N (nn (hS S) S.mT S.k n)),
      ConsGoodAt S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG cset bset rM g (Quad.move U v) A κ₁ C K
        (finT (liftF (centreSigma0 S n mw hmw' hC hmn C) σ)) →
      ∀ s : centreSigma0 S n mw hmw' hC hmn C → ℂ, (∀ i, ‖s i‖ < Real.exp κ₁) → AnalyticAt ℂ K
        (fieldQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn C (liftF (centreSigma0 S n mw hmw' hC hmn C) σ) cset bset
          rM g (Quad.move U v) A s) := by
    rintro A ⟨D, hKD, hKA⟩ s hs
    have h0 := hKA (restrLift (liftF (centreSigma0 S n mw hmw' hC hmn C) σ) s) (fun c => hs _)
    have e : (fun X => K X) = fun X => K (formPL (N := N) D X) := funext fun X => by rw [formPL_apply, hKD X]
    have hcomp : AnalyticAt ℂ (fun X => K (formPL (N := N) D X))
        (fieldQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn C (liftF (centreSigma0 S n mw hmw' hC hmn C) σ) cset bset
          rM g (Quad.move U v) A s) := by
      refine AnalyticAt.comp (g := K) ?_ ((formPL (N := N) D).analyticAt _)
      unfold fieldQ
      rw [map_sub, formPL_apply, formPL_apply]
      exact h0
    rw [show K = fun X => K (formPL (N := N) D X) from e]
    exact hcomp
  refine consTQ_local S n mw hmw' hC hD hG hPF hmn C σ hσ' cset bset rM g U U v v hv hv hskew hskew
    (by rw [hfin]; exact hadm hσ₀) (by rw [hfin]; exact hadm hσ₀)
    ⟨fun _ _ => rfl, fun _ _ _ _ => ⟨rfl, rfl⟩, fun _ _ _ _ _ _ _ => rfl⟩ A₁ A₂ (by rw [hfin]; exact h𝔟₁)
    (by rw [hfin]; exact h𝔟₂) ?_ hκ K (fun H H' hHH => by rw [← hKC H, ← hKC H', hHH])
    (hKan A₁ (by rw [hfin]; exact ⟨CS₁, hKCS₁, hKan₁⟩)) (hKan A₂ (by rw [hfin]; exact ⟨CS₂, hKCS₂, hKan₂⟩))
  -- the rows agree on the region of the term
  rw [hfin]
  refine congrArg (rowP _ _) ?_
  exact rowsQ_local S n mw hmw' hC hn hlev hD h3L hR8 hG cset bset hcO rM g (m := S.mM) _ _ (fun _ _ _ _ => rfl) A₁ A₂
    hA (Quad.move U v) (Quad.move U v) rfl rfl

/-- **The constituent part of the potential depends on `A` on the bonds of `Y` only** (see the module
documentation). -/
theorem VconsQ_congr_A {hM : 12 ≤ (TT).L ^ (TT).mM} {hR : 12 * (TT).L ≤ (TT).R}
    {ΩD : Set (Tor (ellT (TT).L (TT).mT))} (hD : GridDirichlet (TT) hM hR ΩD) [Fact (S.IsWide ΩD)] {RW : ℕ}
    {IH I0 IT : Type} {ωH : IH → RWalk hD RW}
    {KH : IH → Quad (TT) N → (LBond (TT) → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 (TT))}
    {ω0 : I0 → RWalk hD RW}
    {K0 : I0 → Quad (TT) N → (LBond (TT) → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 (TT))}
    {ωT : IT → RWalk hD RW}
    {KT : IT → Quad (TT) N → (Form2 N (SequenceAverages.N0 (TT)) × Form0 N (SequenceAverages.N0 (TT)) ×
      Form1 N (SequenceAverages.N0 (TT))) →L[ℂ] Form1 N (SequenceAverages.N0 (TT))}
    {a₃ a₅ κ₁ β B δ θ ccube cE γ : ℝ} {RX : ℕ} {c₁₂ C₁₉ : ℝ} (hG : G.LieInput) (hn : n < S.k)
    (hlev : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) (h3L : 3 * S.L ≤ S.L ^ mw) (hR8 : 8 ≤ S.R)
    (hPF : ∀ Yc, PFConclusions hG S.mM n Yc κ₁ β B δ θ ccube cE γ RX ωH KH ω0 K0 ωT KT c₁₂ C₁₉ a₃ a₅)
    (hmn : S.mM + n ≤ (TT).mT + (TT).k) (hκ : 0 < κ₁) {κp : ℝ}
    (cset : Finset (Fin 4 × CoarseL (hS S) S.mT S.k n)) (bset : Finset (Fin 4 × FineL (hS S) S.mT S.k n))
    (hcO : ∀ c ∈ cset, c ∈ cO S n) (rM g : ℝ)
    (U : Config N (SequenceAverages.N0 (TT)))
    (v : Form1 N (SequenceAverages.N0 (TT)) × Form2 N (SequenceAverages.N0 (TT)) × Form0 N (SequenceAverages.N0 (TT)) ×
      Form1 N (SequenceAverages.N0 (TT)))
    (hv : LieCQuad G v) (hskew : ∀ μ ν x, v.2.1 μ ν x = -v.2.1 ν μ x)
    (A₁ A₂ : Form1 N (nn (hS S) S.mT S.k n))
    (h𝔟₁ : ∀ Z : Set (Tor (ellT (TT).L (TT).mT)), Real.exp (112 * κ₁) * retainedTripleSetLayerNorm Z (fun _ => 1)
      (rowsOf Z (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U v) A₁)) ≤ c₁₂)
    (h𝔟₂ : ∀ Z : Set (Tor (ellT (TT).L (TT).mT)), Real.exp (112 * κ₁) * retainedTripleSetLayerNorm Z (fun _ => 1)
      (rowsOf Z (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U v) A₂)) ≤ c₁₂)
    (Y : Finset (Tor (ellT (TT).L (TT).mT)))
    (hadm : WalkFamilies.Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β)
      ((TT).ef ⁻¹' (⋃ c ∈ (Y : Set (Tor (ellT (TT).L (TT).mT))), cell (piSide (S := TT) S.mM n) c)) (Quad.move U v))
    (hA : ∀ μ z, levelPoint S n z ∈ (⋃ c ∈ (Y : Set (Tor (ellT (TT).L (TT).mT))), cell (piSide (S := TT) S.mM n) c) →
      levelPoint S n (z + unit _ μ) ∈ (⋃ c ∈ (Y : Set (Tor (ellT (TT).L (TT).mT))), cell (piSide (S := TT) S.mM n) c) → A₁ μ z = A₂ μ z)
    {ι : Type*} (K₁₂ K₃ : Finset ι) (Cc : ι → Finset (Tor (ellT (TT).L (TT).mT)))
    (Kf : ι → Form1 N (SequenceAverages.N0 (TT)) → ℂ)
    (hgood₁ : ∀ i ∈ K₁₂ ∪ K₃, ConsGood S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g (Quad.move U v) A₁ κ₁ κp (Cc i) (Kf i))
    (hgood₂ : ∀ i ∈ K₁₂ ∪ K₃, ConsGood S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g (Quad.move U v) A₂ κ₁ κp (Cc i) (Kf i)) :
    VconsQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g (Quad.move U v) K₁₂ K₃ Cc Kf Y A₁ =
      VconsQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g (Quad.move U v) K₁₂ K₃ Cc Kf Y A₂ := by
  have hterm : ∀ i ∈ K₁₂ ∪ K₃, ∀ W σ : Finset (Tor (ellT (TT).L (TT).mT)), W ⊆ Y → Cc i ⊆ W → σ ⊆ W →
      consTQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn (Cc i) cset bset rM g (Quad.move U v) (Kf i) σ A₁ =
        consTQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn (Cc i) cset bset rM g (Quad.move U v) (Kf i) σ A₂ :=
    fun i hi W σ hWY hCW hσW => by
      -- the region of the term lies in `Y`
      have hreg : centreYc S n mw hmw' hC (Cc i) ∪ (⋃ c ∈ (σ : Set (Tor (ellT (TT).L (TT).mT))),
          cell (piSide (S := TT) S.mM n) c) ⊆ (⋃ c ∈ (Y : Set (Tor (ellT (TT).L (TT).mT))), cell (piSide (S := TT) S.mM n) c) :=
        Set.union_subset
          (fun x hx => by
            obtain ⟨d, hd, hcd⟩ := Set.mem_iUnion₂.1 hx
            exact Set.mem_iUnion₂.2 ⟨d, Finset.mem_coe.2 (hWY (hCW (Finset.mem_coe.1 hd))), hcd⟩)
          (fun x hx => by
            obtain ⟨d, hd, hcd⟩ := Set.mem_iUnion₂.1 hx
            exact Set.mem_iUnion₂.2 ⟨d, Finset.mem_coe.2 (hWY (hσW (Finset.mem_coe.1 hd))), hcd⟩)
      obtain ⟨CS, hCS, hKCS, -, -⟩ := hgood₁ i hi
      refine consTQ_congr_A S n mw hmw' hC hD hG hn hlev h3L hR8 hPF hmn hκ cset bset hcO rM g U v hv hskew (Cc i) σ
        (fun _ => hadm.mono fun x hx => hreg hx) (Kf i) (fun X => ?_) A₁ A₂ (fun hσ => ⟨h𝔟₁ _, ConsGood.at S n mw hmw' hC (hgood₁ i hi) hσ⟩)
        (fun hσ => ⟨h𝔟₂ _, ConsGood.at S n mw hmw' hC (hgood₂ i hi) hσ⟩) (fun μ z hz hz' => hA μ z (hreg hz) (hreg hz'))
      rw [← hKCS (formP _ X), ← hKCS X]
      congr 1
      funext μ x
      by_cases hx : (TT).ef x ∈ CS
      · simp only [formP, hx, hCS hx, ↓reduceIte]
      · simp only [formP, hx, ↓reduceIte]
  unfold VconsQ Vcons
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i hi => ?_)
    (Finset.sum_congr rfl fun Y₀ hY₀ => Finset.sum_congr rfl fun i hi => ?_)
  · obtain ⟨hi, hCY⟩ := Finset.mem_filter.1 hi
    exact hterm i (Finset.mem_union_left _ hi) Y _ subset_rfl hCY Finset.sdiff_subset
  · obtain ⟨hY₀U, hY₀e⟩ := Finset.mem_filter.1 hY₀
    obtain ⟨hi, hCY₀⟩ := Finset.mem_filter.1 hi
    have hY₀Y : Y₀ ⊆ Y := fun c hc => by
      rw [← hY₀e]
      refine Finset.mem_filter.2 ⟨Finset.mem_powerset.1 hY₀U hc, ?_⟩
      exact (Set.subset_biUnion_of_mem (u := fun c => cell (piSide (S := TT) S.mM n) c) (Finset.mem_coe.2 hc)).trans
        (RetainedSmallField.tildeIter_mono (TT) (piSide (S := TT) S.mM n) _ (Nat.zero_le 2))
    exact hterm i (Finset.mem_union_right _ hi) Y₀ _ hY₀Y hCY₀ Finset.sdiff_subset

end RetainedUnit
end CoreLean
