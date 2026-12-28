module

public import CoreLean.RemRowsSupport
public import CoreLean.WilsonLoop.Lattice.PlaqIn
public import CoreLean.WilsonLoop.Core.SequenceSupport
public import CoreLean.WilsonLoop.Core.VariationalCovariance
public import CoreLean.LAIIFC1
public import CoreLean.LAV2

@[expose] public section

/-! # `prop:localised-action`(i), (v): the constituent part vanishes on the unions far from the frame

BALABAN_CORE.tex, proof of `prop:localised-action`(i) and (v): "the terms `f_{𝔠,Y₀}` vanish unless `Y₀` meets `𝒪`, by
the argument after `eq:constituent-expansion`", and in (i) with `Λ` in place of `𝒪`. The rows of the data `𝔟` are
carried by the bonds of the frame `𝖻'`, each at the initial point of its bond, once the central bonds of `𝖼'` lie in `𝖻'`
(`rowsQ_fromB`, from the proof of `rowsQ_support`). For a union `Y` of cubes of `π_n` such that the rows vanish at the
points of `Y` (no bond of the frame `𝖻'` has its point in `Y`, or `A` vanishes at the bonds with the point in `Y`), every
term of a constituent whose centre and parameter cubes lie in `Y` vanishes (`consTQ_eq_zero_of_rows`, with the locality and the holomorphy of `ConsGood` and `𝖪_𝔠(0) = 0`;
`consTQ_eq_zero_far`). The terms of the potential at `Y` are of this kind: those of the first two kinds have their
centre in `Y` and the parameter cubes `Y ∖ Y_𝔠`, and those of the third kind live on a union `Y₀ ⊆ Y₀^{∼2} = Y`
(`VconsQ_eq_zero_far`).
* `rowsQ_fromB`, `consTQ_eq_zero_far`, `VconsQ_eq_zero_far`. -/

open Set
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

omit [NeZero N] in
/-- **A nonzero row of the data comes from a bond of the frame `𝖻'`** when the central bonds of `𝖼'` lie in `𝖻'` (as in
the proof of `rowsQ_support`). -/
theorem rowsQ_fromB (S : SeqDom) (n mw : ℕ) (hmw' : mw ≤ (oldSeq S n).mM)
    (hC : RetainedBaseCells (oldSeq S n) mw) (hn : n < S.k) (hG : G.LieInput)
    (cset : Finset (Fin 4 × CoarseL (hS S) S.mT S.k n)) (bset : Finset (Fin 4 × FineL (hS S) S.mT S.k n))
    (hcb : ∀ c ∈ cset, cb (hS S) S.mT S.k n c ∈ bset) (rM g : ℝ)
    (Φ : Quad (walkSeq S n mw hmw' hC) N) (A : Form1 N (nn (hS S) S.mT S.k n))
    {Z : Set (Tor (ellT S.L S.mT))} (c : retainedTripleSetRows (S := walkSeq S n mw hmw' hC) Z)
    (h : rowsOf (S := walkSeq S n mw hmw' hC) Z (rowsQ S n mw hmw' hC hG cset bset rM g Φ A) c ≠ 0) :
    ∃ b ∈ bset, ((n, levelPoint S n b.2, b.1) : ℕ × Tor (ellT S.L S.mT) × Fin 4) = c.val.val := by
  set B' := BprimeW cset bset rM (Vq (hS S) S.mT S.k Φ.U n) ((g : ℂ) • A) with hB'
  have h1 : constraintRowL S n B' ⟨c.val, Set.mem_univ _, Set.mem_univ _⟩ ≠ 0 := fun h0 => h (by
    show ((RetainedSmallField.lieCProj hG (constraintRowL S n B' ⟨c.val, Set.mem_univ _, Set.mem_univ _⟩) :
      G.lieCSubmodule hG) : Mat) = 0
    rw [h0, map_zero]
    rfl)
  rw [constraintRowL_apply] at h1
  by_cases hsc : LBond.scale (S := oldSeq S n) c.val = n
  swap
  · exact absurd (ite_eq_right_of_eq_false _ _ (eq_false hsc)) h1
  rw [ite_eq_left_of_eq_true _ _ (eq_true hsc)] at h1
  have hB : B' c.val.val.2.2 (crd S n c.val.val.2.1) ≠ 0 := fun h0 => h1 (by rw [h0, smul_zero])
  have hbond : (c.val.val.2.2, crd S n c.val.val.2.1) ∈ bset := by
    by_contra hnot
    refine hB (BprimeW_support cset bset rM _ _ _ _ hnot fun c' hc' he => hnot ?_)
    rw [← he]
    exact hcb c' hc'
  have hT : c.val.val.2.1 ∈ S.TL n := by
    have h2 := c.val.prop.2.1
    have e : c.val.val.1 = n := hsc
    rw [e] at h2
    exact h2
  refine ⟨_, hbond, ?_⟩
  show ((n, levelPoint S n (crd S n c.val.val.2.1), c.val.val.2.2) : ℕ × Tor (ellT S.L S.mT) × Fin 4) = c.val.val
  rw [levelPoint_crd S hn.le hT]
  exact Prod.ext hsc.symm rfl

variable (S : SeqDom) (n mw : ℕ) (hmw' : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)

local notation "TT" => WalkFamilies.walkSeq S n mw hmw' hC

/-- **A term of a constituent with its centre and its parameter cubes in a union `Y` which does not meet `𝒪`
vanishes** (see the module documentation). -/
theorem consTQ_eq_zero_far {hM : 12 ≤ (TT).L ^ (TT).mM} {hR : 12 * (TT).L ≤ (TT).R}
    {ΩD : Set (Tor (ellT (TT).L (TT).mT))} (hD : GridDirichlet (TT) hM hR ΩD) [Fact (S.IsWide ΩD)] {RW : ℕ}
    {IH I0 IT : Type} {ωH : IH → RWalk hD RW}
    {KH : IH → Quad (TT) N → (LBond (TT) → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 (TT))}
    {ω0 : I0 → RWalk hD RW}
    {K0 : I0 → Quad (TT) N → (LBond (TT) → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 (TT))}
    {ωT : IT → RWalk hD RW}
    {KT : IT → Quad (TT) N → (Form2 N (SequenceAverages.N0 (TT)) × Form0 N (SequenceAverages.N0 (TT)) ×
      Form1 N (SequenceAverages.N0 (TT))) →L[ℂ] Form1 N (SequenceAverages.N0 (TT))}
    {a₃ a₅ κ₁ β B δ θ ccube cE γ : ℝ} {RX : ℕ} {c₁₂ C₁₉ : ℝ} (hG : G.LieInput)
    (hPF : ∀ Yc, PFConclusions hG S.mM n Yc κ₁ β B δ θ ccube cE γ RX ωH KH ω0 K0 ωT KT c₁₂ C₁₉ a₃ a₅)
    (hmn : S.mM + n ≤ (TT).mT + (TT).k) (hκ : 0 < κ₁) {κp : ℝ}
    (cset : Finset (Fin 4 × CoarseL (hS S) S.mT S.k n)) (bset : Finset (Fin 4 × FineL (hS S) S.mT S.k n))
    (rM g : ℝ)
    (U : Config N (SequenceAverages.N0 (TT)))
    (v : Form1 N (SequenceAverages.N0 (TT)) × Form2 N (SequenceAverages.N0 (TT)) × Form0 N (SequenceAverages.N0 (TT)) ×
      Form1 N (SequenceAverages.N0 (TT)))
    (hv : LieCQuad G v) (hskew : ∀ μ ν x, v.2.1 μ ν x = -v.2.1 ν μ x)
    (hadm : WalkFamilies.Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) Set.univ
      (Quad.move U v))
    (A : Form1 N (nn (hS S) S.mT S.k n))
    (h𝔟s : ∀ (Yc : Set (Tor (ellT (TT).L (TT).mT))) (σ : Finset (Tor (ellT (TT).L (TT).mT))),
      Real.exp (112 * κ₁) * retainedTripleSetLayerNorm (ZSigma hD S.mM n Yc σ) (fun _ => 1)
        (rowsOf (ZSigma hD S.mM n Yc σ) (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U v) A)) ≤ c₁₂)
    (Y : Finset (Tor (ellT (TT).L (TT).mT)))
    (hrow : ∀ (Yc : Set (Tor (ellT (TT).L (TT).mT))) (σ : Finset (Tor (ellT (TT).L (TT).mT))),
      Yc ∪ (⋃ c ∈ (σ : Set (Tor (ellT (TT).L (TT).mT))), cell (piSide (S := TT) S.mM n) c) ⊆
        ⋃ c ∈ (Y : Set (Tor (ellT (TT).L (TT).mT))), cell (piSide (S := TT) S.mM n) c →
      ∀ c, c.val.1.2.1 ∈ Yc ∪ (⋃ c ∈ (σ : Set (Tor (ellT (TT).L (TT).mT))), cell (piSide (S := TT) S.mM n) c) →
        rowsOf (ZSigma hD S.mM n Yc σ) (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U v) A) c = 0)
    (C σ : Finset (Tor (ellT (TT).L (TT).mT))) (hCY : C ⊆ Y) (hσY : σ ⊆ Y)
    (K : Form1 N (SequenceAverages.N0 (TT)) → ℂ)
    (hgood : ConsGood S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g (Quad.move U v) A κ₁ κp C K)
    (hK0 : K 0 = 0) :
    consTQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn C cset bset rM g (Quad.move U v) K σ A = 0 := by
  obtain ⟨CS, hCS, hKCS, hKan, -⟩ := hgood
  set σ' := liftF (centreSigma0 S n mw hmw' hC hmn C) σ with hσd
  have hσ' : ((finT σ' : Finset (Tor (ellT (TT).L (TT).mT))) : Set (Tor (ellT (TT).L (TT).mT))) ⊆
      paramCubes (S := TT) S.mM n (centreYc S n mw hmw' hC C) := fun c hc => by
    have hc0 : c ∈ centreSigma0 S n mw hmw' hC hmn C := finT_sub σ' hc
    have h2 := Finset.mem_filter.1 hc0
    simp only [paramCubes, Set.mem_ofPred_eq]
    exact ⟨(Set.Finite.mem_toFinset _).1 h2.1, h2.2⟩
  refine consTQ_eq_zero_of_rows S n mw hmw' hC hD hG hPF hmn C σ hσ' cset bset rM g U v hv hskew
    (hadm.mono (Set.subset_univ _)) A (h𝔟s _ _) ?_ hκ K ?_ ?_ hK0
  · -- the rows vanish on the region of the term
    refine hrow (centreYc S n mw hmw' hC C) (finT σ') (Set.union_subset ?_ ?_)
    · exact fun x hx => by
        obtain ⟨d, hd, hcd⟩ := Set.mem_iUnion₂.1 hx
        exact Set.mem_iUnion₂.2 ⟨d, Finset.mem_coe.2 (hCY (Finset.mem_coe.1 hd)), hcd⟩
    · exact fun x hx => by
        obtain ⟨d, hd, hcd⟩ := Set.mem_iUnion₂.1 hx
        exact Set.mem_iUnion₂.2 ⟨d, Finset.mem_coe.2 (hσY (GridMaps.finT_liftF_sub (Finset.mem_coe.1 hd))), hcd⟩
  · -- the function reads the centre
    intro H H' hHH
    rw [← hKCS H, ← hKCS H']
    congr 1
    funext μ x
    by_cases hx : (TT).ef x ∈ CS
    · have h1 := congrFun (congrFun hHH μ) x
      simp only [formP, hx, hCS hx, ↓reduceIte] at h1 ⊢
      exact h1
    · simp only [formP, hx, ↓reduceIte]
  · -- the holomorphy at the field of the term
    intro p hp
    have ht : ∀ c, ‖restrLift σ' p c‖ < Real.exp κ₁ := fun c => hp _
    have h0 := hKan (finT σ') (finT_sub σ') (restrLift σ' p) ht
    have e : (fun X => K X) = fun X => K (formPL (N := N) CS X) := funext fun X => by
      rw [formPL_apply, hKCS X]
    have hcomp : AnalyticAt ℂ (fun X => K (formPL (N := N) CS X))
        (fieldQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn C σ' cset bset rM g (Quad.move U v) A p) := by
      refine AnalyticAt.comp (g := K) ?_ ((formPL (N := N) CS).analyticAt _)
      unfold fieldQ
      rw [map_sub, formPL_apply, formPL_apply]
      exact h0
    rw [show K = fun X => K (formPL (N := N) CS X) from e]
    exact hcomp

/-- **The constituent part of the potential vanishes at a union which does not meet `𝒪`** (see the module
documentation). -/
theorem VconsQ_eq_zero_far {hM : 12 ≤ (TT).L ^ (TT).mM} {hR : 12 * (TT).L ≤ (TT).R}
    {ΩD : Set (Tor (ellT (TT).L (TT).mT))} (hD : GridDirichlet (TT) hM hR ΩD) [Fact (S.IsWide ΩD)] {RW : ℕ}
    {IH I0 IT : Type} {ωH : IH → RWalk hD RW}
    {KH : IH → Quad (TT) N → (LBond (TT) → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 (TT))}
    {ω0 : I0 → RWalk hD RW}
    {K0 : I0 → Quad (TT) N → (LBond (TT) → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 (TT))}
    {ωT : IT → RWalk hD RW}
    {KT : IT → Quad (TT) N → (Form2 N (SequenceAverages.N0 (TT)) × Form0 N (SequenceAverages.N0 (TT)) ×
      Form1 N (SequenceAverages.N0 (TT))) →L[ℂ] Form1 N (SequenceAverages.N0 (TT))}
    {a₃ a₅ κ₁ β B δ θ ccube cE γ : ℝ} {RX : ℕ} {c₁₂ C₁₉ : ℝ} (hG : G.LieInput)
    (hPF : ∀ Yc, PFConclusions hG S.mM n Yc κ₁ β B δ θ ccube cE γ RX ωH KH ω0 K0 ωT KT c₁₂ C₁₉ a₃ a₅)
    (hmn : S.mM + n ≤ (TT).mT + (TT).k) (hκ : 0 < κ₁) {κp : ℝ}
    (cset : Finset (Fin 4 × CoarseL (hS S) S.mT S.k n)) (bset : Finset (Fin 4 × FineL (hS S) S.mT S.k n))
    (rM g : ℝ)
    (U : Config N (SequenceAverages.N0 (TT)))
    (v : Form1 N (SequenceAverages.N0 (TT)) × Form2 N (SequenceAverages.N0 (TT)) × Form0 N (SequenceAverages.N0 (TT)) ×
      Form1 N (SequenceAverages.N0 (TT)))
    (hv : LieCQuad G v) (hskew : ∀ μ ν x, v.2.1 μ ν x = -v.2.1 ν μ x)
    (hadm : WalkFamilies.Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) Set.univ
      (Quad.move U v))
    (A : Form1 N (nn (hS S) S.mT S.k n))
    (h𝔟s : ∀ (Yc : Set (Tor (ellT (TT).L (TT).mT))) (σ : Finset (Tor (ellT (TT).L (TT).mT))),
      Real.exp (112 * κ₁) * retainedTripleSetLayerNorm (ZSigma hD S.mM n Yc σ) (fun _ => 1)
        (rowsOf (ZSigma hD S.mM n Yc σ) (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U v) A)) ≤ c₁₂)
    {ι : Type*} (K₁₂ K₃ : Finset ι) (Cc : ι → Finset (Tor (ellT (TT).L (TT).mT)))
    (Kf : ι → Form1 N (SequenceAverages.N0 (TT)) → ℂ)
    (hgood : ∀ i ∈ K₁₂ ∪ K₃, ConsGood S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g (Quad.move U v) A
      κ₁ κp (Cc i) (Kf i))
    (hK0 : ∀ i ∈ K₁₂ ∪ K₃, Kf i 0 = 0)
    (Y : Finset (Tor (ellT (TT).L (TT).mT)))
    (hrow : ∀ (Yc : Set (Tor (ellT (TT).L (TT).mT))) (σ : Finset (Tor (ellT (TT).L (TT).mT))),
      Yc ∪ (⋃ c ∈ (σ : Set (Tor (ellT (TT).L (TT).mT))), cell (piSide (S := TT) S.mM n) c) ⊆
        ⋃ c ∈ (Y : Set (Tor (ellT (TT).L (TT).mT))), cell (piSide (S := TT) S.mM n) c →
      ∀ c, c.val.1.2.1 ∈ Yc ∪ (⋃ c ∈ (σ : Set (Tor (ellT (TT).L (TT).mT))), cell (piSide (S := TT) S.mM n) c) →
        rowsOf (ZSigma hD S.mM n Yc σ) (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U v) A) c = 0) :
    VconsQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g (Quad.move U v) K₁₂ K₃ Cc Kf Y A = 0 := by
  have hterm : ∀ i ∈ K₁₂ ∪ K₃, ∀ W σ : Finset (Tor (ellT (TT).L (TT).mT)), W ⊆ Y → Cc i ⊆ W → σ ⊆ W →
      consTQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn (Cc i) cset bset rM g (Quad.move U v) (Kf i) σ A = 0 :=
    fun i hi W σ hWY hCW hσW => consTQ_eq_zero_far S n mw hmw' hC hD hG hPF hmn hκ cset bset rM g U v
      hv hskew hadm A h𝔟s Y hrow (Cc i) σ (hCW.trans hWY) (hσW.trans hWY) (Kf i) (hgood i hi) (hK0 i hi)
  unfold VconsQ Vcons
  have h12 : ∀ i ∈ K₁₂.filter (fun i => Cc i ⊆ Y),
      consTQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn (Cc i) cset bset rM g (Quad.move U v) (Kf i) (Y \ Cc i) A =
        0 := fun i hi => by
    obtain ⟨hi, hCY⟩ := Finset.mem_filter.1 hi
    exact hterm i (Finset.mem_union_left _ hi) Y _ subset_rfl hCY Finset.sdiff_subset
  have h3 : ∀ Y₀ ∈ (lat_piSide_finite (S := TT) hmn).toFinset.powerset.filter
      (fun Y₀ => enl2Cells S n mw hmw' hC hmn Y₀ = Y), ∀ i ∈ K₃.filter (fun i => Cc i ⊆ Y₀),
      consTQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn (Cc i) cset bset rM g (Quad.move U v) (Kf i) (Y₀ \ Cc i) A =
        0 := fun Y₀ hY₀ i hi => by
    obtain ⟨hY₀U, hY₀e⟩ := Finset.mem_filter.1 hY₀
    obtain ⟨hi, hCY₀⟩ := Finset.mem_filter.1 hi
    have hY₀Y : Y₀ ⊆ Y := fun c hc => by
      rw [← hY₀e]
      refine Finset.mem_filter.2 ⟨Finset.mem_powerset.1 hY₀U hc, ?_⟩
      exact (Set.subset_biUnion_of_mem (u := fun c => cell (piSide (S := TT) S.mM n) c) (Finset.mem_coe.2 hc)).trans
        (RetainedSmallField.tildeIter_mono (TT) (piSide (S := TT) S.mM n) _ (Nat.zero_le 2))
    exact hterm i (Finset.mem_union_right _ hi) Y₀ _ hY₀Y hCY₀ Finset.sdiff_subset
  rw [Finset.sum_eq_zero h12, Finset.sum_eq_zero fun Y₀ hY₀ => Finset.sum_eq_zero (h3 Y₀ hY₀), add_zero]

end RetainedUnit
end CoreLean
