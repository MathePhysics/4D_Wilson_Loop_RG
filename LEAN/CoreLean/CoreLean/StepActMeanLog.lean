/-
`prop:mean-integral`(ii), (iii), (v) of BALABAN_CORE.tex at the step: the logarithm of the integral with a mean.

* `polyX Λ X`: the polymers of `π_{n+1}` in `X` which meet `Λ`;
* `ActStep.Em`: `𝖤^ã(X)`, the function `eq:polymer-logarithm` of the activities with the mean of the polymers in `X`;
* `Em_holo` ((iii)): it is holomorphic in `λ` and bounded by `2¹¹C₇ε^m_He^{-(κ' - κ₂)d(X)}`, for every rate `κ₂ ≤ κ' ≤ (5/4)κ` with
  `2¹¹ε^m_H ≤ c₇e^{-3κ'}`; `κ' = (11/10)κ` gives (iii), and `κ' = (5/4)κ` gives (v);
* `mean_log` ((ii)): the integral with a real mean does not vanish, and `Σ_X𝖤^ã(X)` is its logarithm, continued from the value `0`
  along the multiples `u𝖧^ã`, `u ∈ [0, 1]`, of the activities.
-/
module

public import CoreLean.ClusterRestrict
public import CoreLean.StepActMeanInt

@[expose] public section

open Set MeasureTheory Filter
open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages
  RetainedGauge RetainedUnit SequenceOperators CompressedInverse ConcretePairing RetainedSmallField ComplexGauss
  ConjAlgebra ActStep Contracted Contracted.Grid

variable {N : ℕ} [NeZero N]

set_option hygiene false in
local notation "TT" => walkSeq S n mw hmw hC

variable {G : GaugeGroup N} {hG : G.LieInput} {rM : ℝ} {F : ActNums} {S : SeqDom} {n : ℕ} {hj : n + 1 ≤ S.k}
  {mw : ℕ} {hmw : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw} {γ CD : ℝ}
  {ΩD : Set (Tor (ellT S.L S.mT))} [Fact (S.IsWide ΩD)] (A : ActStep hG rM F hj hmw hC ΩD γ CD) {Λ : Finset (scaleGrid S (n + 1)).Idx} {Sb : Set (Bd S n)}
  {Pr : Type*} [NormedAddCommGroup Pr] [NormedSpace ℂ Pr] {𝓛 : Set Pr} {Gm : Type*} {κ E₀ εV εV' t : ℝ}

/-- The polymers in `X` which meet `Λ`. -/
def polyX (Λ X : Finset (scaleGrid S (n + 1)).Idx) : Finset (Finset (scaleGrid S (n + 1)).Idx) :=
  (polyΛ Λ).filter (· ⊆ X)

/-- **`𝖤^ã(X)`**: the function `eq:polymer-logarithm` of the activities with the mean. -/
def ActStep.Em {t' : ℝ} (d : FluctData G S n Λ Sb 𝓛 ℂ Gm κ E₀ εV t') (a : Pr → Fd N S n) (q : Quad (TT) N) (l : Pr)
    (X : Finset (scaleGrid S (n + 1)).Idx) : ℂ :=
  TreeGraph.EX (PolymerGrid.incP (polyX Λ X)) Subtype.val (fun Z => A.actHm d ∅ Z.1 a q l) X

/-- The linear size of the grid is that of `lem:cube-count`. -/
lemma d_eq_size (S : SeqDom) (n : ℕ) (Z : Finset (scaleGrid S (n + 1)).Idx) : (scaleGrid S (n + 1)).d Z ∅ =
    size (gridSide S (S.L ^ S.mM) (n + 1)) (scaleGrid S (n + 1)).n Z :=
  d_empty_eq_size (gridSide S (S.L ^ S.mM) (n + 1)) (scaleGrid S (n + 1)).n (gridSide_pos S S.mM (n + 1)) Z

variable [FiniteDimensional ℂ Pr] {cA CA Cr : ℝ}
  (hc : ActConst F N (Module.finrank ℝ (HS hG)) cA CA Cr) {U : Config N (SequenceAverages.N0 (TT))} (hU : ∀ μ x, U μ x ∈ G.carrier)
  (hSb : Sb ⊆ bStarO S n) (h𝓛 : IsOpen 𝓛) {w : Pr → QuadCoord hG (S := TT)} (hw : AnalyticOnNhd ℂ w 𝓛)
  (d : FluctData G S n Λ Sb 𝓛 ℂ Gm κ E₀ εV (5 / 3 * t)) (hχ : CutOne d) (hcond : ActCond F S cA CA κ εV' (4 / 3 * t))
  (hsh : ∀ μ : Fd N S n, (∀ κ y, μ κ y ∈ G.lie) → (∀ κ y, ‖μ κ y‖ ≤ 1 / 3 * t) → d.ShiftBd μ εV')
  {η : ℝ} {a m ν : Pr → Fd N S n} (hm : IsMean G 𝓛 t η a m ν) (hCr : 0 ≤ Cr)
  (hθ : thM F N Cr ((S.L : ℝ) ^ S.mM) η ≤ 1)

include hc hcond in
lemma epsHm_nonneg (θ : ℝ) : 0 ≤ epsHm cA E₀ εV' κ S.L ((S.L : ℝ) ^ S.mM) t θ := by
  have h1 := hc.1
  have h2 := hcond.εV0
  have h3 := PolymerGrid.D7_pos
  unfold epsHm epsH wM
  positivity

variable {κr : ℝ} (hκr : PolymerGrid.kappa2 ≤ κr) (hκr' : κr ≤ 5 / 4 * κ)
  (hε : 2 ^ 11 * epsHm cA E₀ εV' κ S.L ((S.L : ℝ) ^ S.mM) t (thM F N Cr ((S.L : ℝ) ^ S.mM) η) ≤
    PolymerGrid.c7 * Real.exp (-3 * κr))

include hc hU hSb h𝓛 hw hχ hcond hsh hm hCr hθ hκr hκr' hε in
/-- The activities of the polymers in `X` with the rate `κ'`. -/
lemma actHm_rate {Z : Finset (scaleGrid S (n + 1)).Idx} (hadm : ∀ l ∈ 𝓛, A.AdmT Z CA U (w l)) (hZ : (scaleGrid S (n + 1)).Conn Z)
    {l : Pr} (hl : l ∈ 𝓛) : ‖A.actHm d ∅ Z a (pt hG U (w l)) l‖ ≤
      2 ^ 11 * epsHm cA E₀ εV' κ S.L ((S.L : ℝ) ^ S.mM) t (thM F N Cr ((S.L : ℝ) ^ S.mM) η) *
        Real.exp (-κr * size (gridSide S (S.L ^ S.mM) (n + 1)) (scaleGrid S (n + 1)).n Z) := by
  have h0 := epsHm_nonneg (E₀ := E₀) hc hcond (thM F N Cr ((S.L : ℝ) ^ S.mM) η)
  have hκ0 := PolymerGrid.kappa2_nonneg
  have h7 : PolymerGrid.c7 ≤ 1 := by
    have h1 : 1 ≤ PolymerGrid.D7 := by
      rw [PolymerGrid.D7_eq]; exact le_add_of_nonneg_left (pow_nonneg zero_le_two _)
    have h2 : (1 : ℝ) ≤ 9 * Real.exp (2 ^ 9) := by
      linarith only [Real.one_le_exp (show (0 : ℝ) ≤ 2 ^ 9 by norm_num)]
    exact inv_le_one_of_one_le₀ (one_le_mul_of_one_le_of_one_le h2 h1)
  have hsmall : 2 ^ 9 * epsHm cA E₀ εV' κ S.L ((S.L : ℝ) ^ S.mM) t (thM F N Cr ((S.L : ℝ) ^ S.mM) η) ≤ 1 := by
    have h1 : PolymerGrid.c7 * Real.exp (-3 * κr) ≤ 1 * 1 :=
      mul_le_mul h7 (Real.exp_le_one_iff.2 (by linarith only [hκr, hκ0])) (Real.exp_pos _).le zero_le_one
    linarith only [h1, hε, h0]
  refine (actHm_le A hc hU hSb h𝓛 hw hadm d hχ hcond hsh hm hZ hCr hθ hsmall hl).trans ?_
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (mul_nonneg (by norm_num) h0)
  rw [d_eq_size]
  have h2 := mul_le_mul_of_nonneg_right hκr' (size_nonneg (N := (scaleGrid S (n + 1)).n) (gridSide_pos S S.mM (n + 1)) Z)
  linarith only [h2]

include hc hU hSb h𝓛 hw hχ hcond hsh hm hCr hθ hκr hκr' hε in
/-- **`prop:mean-integral`(iii), (v)**: the terms of the logarithm are holomorphic and bounded. -/
theorem Em_holo {X : Finset (scaleGrid S (n + 1)).Idx} (hadm : ∀ l ∈ 𝓛, A.AdmT X CA U (w l)) :
    AnalyticOnNhd ℂ (fun l => A.Em d a (pt hG U (w l)) l X) 𝓛 ∧ ∀ l ∈ 𝓛, ‖A.Em d a (pt hG U (w l)) l X‖ ≤
      2 ^ 11 * PolymerGrid.C7 * epsHm cA E₀ εV' κ S.L ((S.L : ℝ) ^ S.mM) t (thM F N Cr ((S.L : ℝ) ^ S.mM) η) *
        Real.exp (-((κr - PolymerGrid.kappa2) * (scaleGrid S (n + 1)).d X ∅)) := by
  have hs : 0 < gridSide S (S.L ^ S.mM) (n + 1) := gridSide_pos S S.mM (n + 1)
  have h0 := epsHm_nonneg (E₀ := E₀) hc hcond (thM F N Cr ((S.L : ℝ) ^ S.mM) η)
  have hmem : ∀ Z ∈ polyX Λ X, (scaleGrid S (n + 1)).Conn Z ∧ Z ⊆ X := fun Z hZ =>
    ⟨(Finset.mem_filter.1 (Finset.mem_filter.1 hZ).1).2.1, (Finset.mem_filter.1 hZ).2⟩
  have hP : ∀ Z ∈ polyX Λ X, PolymerGrid.IsConn Z := fun Z hZ => (hmem Z hZ).1
  have hadm' : ∀ Z ∈ polyX Λ X, ∀ l ∈ 𝓛, A.AdmT Z CA U (w l) := fun Z hZ l hl => (hadm l hl).mono (hmem Z hZ).2
  have hH : ∀ l ∈ 𝓛, ∀ Z : polyX Λ X, ‖A.actHm d ∅ Z.1 a (pt hG U (w l)) l‖ ≤
      2 ^ 11 * epsHm cA E₀ εV' κ S.L ((S.L : ℝ) ^ S.mM) t (thM F N Cr ((S.L : ℝ) ^ S.mM) η) *
        Real.exp (-κr * size (gridSide S (S.L ^ S.mM) (n + 1)) (scaleGrid S (n + 1)).n Z.1) := fun l hl Z =>
    actHm_rate A hc hU hSb h𝓛 hw d hχ hcond hsh hm hCr hθ hκr hκr' hε (hadm' Z.1 Z.2) (hmem Z.1 Z.2).1 hl
  constructor
  · exact PolymerGrid.EX_analytic hs (polyX Λ X) hP hκr (mul_nonneg (by norm_num) h0) hε h𝓛 (H := fun l Z =>
      A.actHm d ∅ Z.1 a (pt hG U (w l)) l) (fun Z => actHm_analytic A hc hU hSb h𝓛 hw (hadm' Z.1 Z.2) d hcond hsh hm) hH X
  · intro l hl
    obtain ⟨-, -, -, -, -, -, h1⟩ := PolymerGrid.polymer_logarithm hs (polyX Λ X) hP hκr (mul_nonneg (by norm_num) h0) hε _ (hH l hl)
    refine (h1 X).trans (le_of_eq ?_)
    rw [d_eq_size, neg_mul]; ring

include hc hU hSb h𝓛 hw hχ hcond hsh hm hCr hθ hκr hκr' hε in
/-- **`prop:mean-integral`(ii)**: the logarithm of the integral with a real mean. -/
theorem mean_log (hadm : ∀ l ∈ 𝓛, A.AdmT Finset.univ CA U (w l)) {l : Pr} (hl : l ∈ 𝓛)
    {σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n} (hSΛ : ∀ b ∈ Sb, levelPoint S n b.2 ∈ gset S (n + 1) Λ)
    (h0 : ν l = 0) (h : A.Bg Sb (pt hG U (w l)) σ) :
    A.meanInt d ∅ (pt hG U (w l)) σ l (m l) ≠ 0 ∧ ∃ L : ℝ → ℂ, ContinuousOn L (Set.Icc 0 1) ∧ L 0 = 0 ∧
      (∀ u ∈ Set.Icc (0 : ℝ) 1, Complex.exp (L u) =
        PolymerGrid.Xim (polyΛ Λ) (fun Z => (u : ℂ) * A.actHm d ∅ Z.1 a (pt hG U (w l)) l) ∅) ∧
      Complex.exp (L 1) = A.meanInt d ∅ (pt hG U (w l)) σ l (m l) ∧
      L 1 = ∑ X ∈ Finset.univ.filter fun X => (scaleGrid S (n + 1)).Conn X, A.Em d a (pt hG U (w l)) l X := by
  have hs : 0 < gridSide S (S.L ^ S.mM) (n + 1) := gridSide_pos S S.mM (n + 1)
  have hε0 := epsHm_nonneg (E₀ := E₀) hc hcond (thM F N Cr ((S.L : ℝ) ^ S.mM) η)
  have hP : ∀ Z ∈ polyΛ (S := S) (n := n) Λ, PolymerGrid.IsConn Z := fun Z hZ => (Finset.mem_filter.1 hZ).2.1
  have hH : ∀ Z : polyΛ (S := S) (n := n) Λ, ‖A.actHm d ∅ Z.1 a (pt hG U (w l)) l‖ ≤
      2 ^ 11 * epsHm cA E₀ εV' κ S.L ((S.L : ℝ) ^ S.mM) t (thM F N Cr ((S.L : ℝ) ^ S.mM) η) *
        Real.exp (-κr * size (gridSide S (S.L ^ S.mM) (n + 1)) (scaleGrid S (n + 1)).n Z.1) := fun Z =>
    actHm_rate A hc hU hSb h𝓛 hw d hχ hcond hsh hm hCr hθ hκr hκr' hε (fun l hl => (hadm l hl).mono (Finset.subset_univ _))
      (hP Z.1 Z.2) hl
  obtain ⟨h1, ⟨L, hLc, hL0, hLe, hLs⟩, -, -, h2, h3, -⟩ :=
    PolymerGrid.polymer_logarithm hs (polyΛ Λ) hP hκr (mul_nonneg (by norm_num) hε0) hε _ hH
  have hX : ∀ H : polyΛ (S := S) (n := n) Λ → ℂ, PolymerGrid.Xim (polyΛ Λ) H ∅ =
      Cluster.Xi (PolymerGrid.incP (polyΛ Λ)) Finset.univ H := fun H => by
    refine (PolymerGrid.Xi_image (f := fun Z : {Z : polyΛ (S := S) (n := n) Λ // PolymerGrid.Pm (polyΛ Λ) ∅ Z} => Z.1)
      Subtype.val_injective (PolymerGrid.incP (polyΛ Λ)) H).trans (Eq.trans (Finset.sum_congr (PolymerGrid.filter_iff _ fun T => ?_)
        fun _ _ => rfl) (PolymerGrid.Xi_image (f := fun Z : polyΛ (S := S) (n := n) Λ => Z) Function.injective_id
          (PolymerGrid.incP (polyΛ Λ)) H).symm)
    refine and_congr_left fun _ => forall_congr' fun Z => forall_congr' fun _ => ?_
    exact ⟨fun _ => ⟨Z, rfl⟩, fun _ => ⟨⟨Z, fun M hM => absurd hM (Finset.notMem_empty M)⟩, rfl⟩⟩
  have hI : A.meanInt d ∅ (pt hG U (w l)) σ l (m l) = PolymerGrid.Xim (polyΛ Λ) (fun Z => A.actHm d ∅ Z.1 a (pt hG U (w l)) l) ∅ :=
    mean_polymer_sum A hc hU hSb h𝓛 hw hadm d hχ hcond hsh hm hl hSΛ h0 h
  refine ⟨by rw [hI, hX]; exact h1, L, hLc, hL0, fun u hu => by rw [hX]; exact hLe u hu, ?_, ?_⟩
  · rw [hLe 1 (right_mem_Icc.2 zero_le_one), hI, hX]
    simp only [Complex.ofReal_one, one_mul]
  · rw [hLs.unique h2]
    refine (Finset.sum_subset (Finset.subset_univ _) fun X _ hX' => TreeGraph.EX_eq_zero _ _ hX').trans ?_
    refine (Finset.sum_filter_of_ne (p := fun X => (scaleGrid S (n + 1)).Conn X) fun X _ hX' => h3 X hX').symm.trans ?_
    refine Finset.sum_congr rfl fun X _ => ?_
    exact TreeGraph.EX_restrict (P := polyΛ Λ) (P' := polyX Λ X) PolymerGrid.NotSim (fun Z => A.actHm d ∅ Z a (pt hG U (w l)) l)
      fun Z hZ => ⟨fun h => Finset.mem_filter.2 ⟨h, hZ⟩, fun h => (Finset.mem_filter.1 h).1⟩

end WalkFamilies
end CoreLean

end
