/-
The last sentence of `lem:data-mean`(ii) of BALABAN_CORE.tex at the step: the integral with a real mean.

* `mS`: the coordinates of a function on the bonds of `S`; `bgMm`: the Gaussian measure with the density
  `e^{-½⟨A + m, Γ(A + m)⟩}/∫e^{-½⟨A, ΓA⟩}dA`, i.e. with the covariance `Γ⁻¹` and the mean `-m`;
* `ActStep.meanInt`: the quotient `eq:data-mean-integral`;
* `meanInt_eq`: it is the integral of the data shifted by `m` at the centred measure;
* `mean_polymer_sum`: it is the polymer sum of the activities with the mean.
-/
module

public import CoreLean.StepActMarkExp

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
  {Pr : Type*} [NormedAddCommGroup Pr] [NormedSpace ℂ Pr] {𝓛 : Set Pr} {𝔸 : Type*} [NormedCommRing 𝔸] [NormedAlgebra ℂ 𝔸]
  {Gm : Type*} {κ E₀ εV εV' t : ℝ}

/-- The coordinates of a function on the bonds of `S`. -/
def ActStep.mS (Sb : Set (Bd S n)) (m : Fd N S n) : Cix hG (A.uS Sb) → ℝ := fun i => (cco hG (A.uS Sb) (A.lif m) i).re

/-- **The Gaussian measure with the mean `-m`** and the covariance `Γ_S⁻¹` of a quadruple. -/
def ActStep.bgMm (Φ : Quad (TT) N) (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n) (Sb : Set (Bd S n)) (m : Fd N S n) :
    Measure (EuclideanSpace ℝ (Cix hG (A.uS Sb))) :=
  ProbabilityTheory.multivariateGaussian (-(WithLp.toLp 2 (A.mS Sb m))) (mreal hG (ulpS S mw hmw hC Sb) (GB hG ΩD Φ σ Sb))⁻¹

/-- **The fluctuation integral with the mean `m`** (`eq:data-mean-integral`). -/
def ActStep.meanInt {t' : ℝ} (d : FluctData G S n Λ Sb 𝓛 𝔸 Gm κ E₀ εV t') (𝔊' : Finset Gm) (Φ : Quad (TT) N)
    (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n) (l : Pr) (m : Fd N S n) : 𝔸 :=
  ∫ x, d.full 𝔊' l (fldR hG (A.uS Sb) (WithLp.ofLp x)) ∂(A.bgMm Φ σ Sb m)

lemma fldR_sub {R : Set (LBond (TT))} (x x' : Cix hG R → ℝ) :
    (fldR hG R (x - x') : Fd N S n) = fldR hG R x - fldR hG R x' := by
  have e : cV (x - x') = cV x - cV x' := funext fun i => by simp [cV]
  funext μ y
  show fldR hG R (x - x') μ y = fldR hG R x μ y - fldR hG R x' μ y
  unfold fldR
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  split_ifs
  · rw [e]; exact congrFun ((cvecL hG R).map_sub (cV x) (cV x')) c
  · rw [sub_zero]

/-- **The field with the coordinates of a real function** is the function on the bonds of `S`. -/
lemma fldR_mS (hSb : Sb ⊆ bStarO S n) {m : Fd N S n} (hm : ∀ κ y, m κ y ∈ G.lie) {b : Bd S n} (hb : b ∈ Sb) :
    fldR hG (A.uS Sb) (A.mS Sb m) b.1 b.2 = m b.1 b.2 := by
  have hkey : ∀ c ∈ A.uS Sb, ∃ b ∈ Sb, key S n b = c.1 := fun c hc => hc
  have hlie : ∀ c ∈ A.uS Sb, A.lif m c ∈ G.lie := fun c hc => by
    obtain ⟨b, -, hb⟩ := hkey c hc
    rw [A.lif_of_key m hb]; exact hm _ _
  have hreal : cV (A.mS Sb m) = cco hG (A.uS Sb) (A.lif m) := funext fun i => by
    show ((ntr (eb hG i.2 * A.lif m i.1.1)).re : ℂ) = ntr (eb hG i.2 * A.lif m i.1.1)
    exact ntr_eb_real hG i.2 (hlie _ i.1.2)
  have hL : SequenceIndex.IsLayerBond (TT) (key S n b) := isLayerBond_bO (by omega) (hSb hb).1
  obtain ⟨c, hk⟩ : ∃ c : LBond (TT), key S n b = c.1 := ⟨⟨_, hL⟩, rfl⟩
  have hmem : c ∈ A.uS Sb := ⟨b, hb, hk⟩
  rw [fldR_of_eq _ hk, hreal]
  refine ((congrFun (cvec_cco hG fun c hc => (GaugeGroup.mem_lie_iff.1 (hlie c hc)).1) c).trans (restr_apply _ _ _)).trans ?_
  rw [ite_eq_left hmem]
  exact A.lif_of_key m hk

/-- The integrand of the shifted data. -/
lemma full_shift (d : FluctData G S n Λ Sb 𝓛 𝔸 Gm κ E₀ εV (5 / 3 * t)) (hG : G.LieInput) (ht : 0 < t) (hχ : CutOne d)
    {μ : Fd N S n} (hμ : ∀ κ y, μ κ y ∈ G.lie) (hμt : ∀ κ y, ‖μ κ y‖ ≤ 1 / 3 * t) (hbd : d.ShiftBd μ εV') (𝔊' : Finset Gm) (l : Pr)
    {B B' : Fd N S n} (hB : ∀ b ∈ Sb, B' b.1 b.2 = B b.1 b.2 - μ b.1 b.2) :
    d.full 𝔊' l B' = (d.shiftD hG ht hχ hμ hμt hbd).full 𝔊' l B := by
  have hcut : ∀ Z : Finset (scaleGrid S n).Idx, cut (S₀ S n Sb Z) B' = cut (S₀ S n Sb Z) B - cut (S₀ S n Sb Z) μ := fun Z => by
    rw [← cut_sub]
    funext κ y
    show (if (κ, y) ∈ S₀ S n Sb Z then B' κ y else 0) = if (κ, y) ∈ S₀ S n Sb Z then B κ y - μ κ y else 0
    split_ifs with h
    · exact hB _ h.1
    · rfl
  have e1 : ∏ b ∈ Finset.univ.filter (· ∈ Sb), d.χ b (B' b.1 b.2) =
      ∏ b ∈ Finset.univ.filter (· ∈ Sb), (d.shiftD hG ht hχ hμ hμt hbd).χ b (B b.1 b.2) :=
    Finset.prod_congr rfl fun b hb => congrArg (d.χ b) (hB b (Finset.mem_filter.1 hb).2)
  unfold FluctData.full
  rw [e1]
  simp only [hcut]
  rfl

/-- **`eq:data-mean-integral`** is the integral of the shifted data. -/
theorem meanInt_eq (hSb : Sb ⊆ bStarO S n) (d : FluctData G S n Λ Sb 𝓛 𝔸 Gm κ E₀ εV (5 / 3 * t)) (ht : 0 < t) (hχ : CutOne d)
    {μ : Fd N S n} (hμ : ∀ κ y, μ κ y ∈ G.lie) (hμt : ∀ κ y, ‖μ κ y‖ ≤ 1 / 3 * t) (hbd : d.ShiftBd μ εV') (𝔊' : Finset Gm)
    (Φ : Quad (TT) N) (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n) (l : Pr) :
    A.meanInt d 𝔊' Φ σ l μ = A.bgInt (d.shiftD hG ht hχ hμ hμt hbd) 𝔊' Φ σ l := by
  obtain ⟨v, hv⟩ : ∃ v : EuclideanSpace ℝ (Cix hG (A.uS Sb)), v = WithLp.toLp 2 (A.mS Sb μ) := ⟨_, rfl⟩
  have hmap : A.bgMm Φ σ Sb μ = (bgM hG ΩD Φ σ Sb).map (MeasurableEquiv.addLeft (-v)) := by
    unfold ActStep.bgMm bgM ProbabilityTheory.multivariateGaussian
    rw [Measure.map_map (MeasurableEquiv.measurable _) (by fun_prop), ← hv]
    refine congrArg (fun f => Measure.map f _) (funext fun x => ?_)
    show _ = -v + (0 + _)
    rw [zero_add]
  unfold ActStep.meanInt ActStep.bgInt
  rw [hmap, integral_map_equiv]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  refine full_shift d hG ht hχ hμ hμt hbd 𝔊' l fun b hb => ?_
  have e : WithLp.ofLp (MeasurableEquiv.addLeft (-v) x) = WithLp.ofLp x - A.mS Sb μ := by
    rw [hv]
    show -(A.mS Sb μ) + WithLp.ofLp x = _
    rw [neg_add_eq_sub]
  rw [e, fldR_sub]
  exact congrArg (fun X => fldR hG (A.uS Sb) (WithLp.ofLp x) b.1 b.2 - X) (fldR_mS A hSb hμ hb)

variable [NormOneClass 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℂ Pr] {cA CA Cr : ℝ}
  (hc : ActConst F N (Module.finrank ℝ (HS hG)) cA CA Cr) {U : Config N (SequenceAverages.N0 (TT))} (hU : ∀ μ x, U μ x ∈ G.carrier)
  (hSb : Sb ⊆ bStarO S n) (h𝓛 : IsOpen 𝓛) {w : Pr → QuadCoord hG (S := TT)} (hw : AnalyticOnNhd ℂ w 𝓛)
  (hadm : ∀ l ∈ 𝓛, A.AdmT Finset.univ CA U (w l))
  (d : FluctData G S n Λ Sb 𝓛 𝔸 Gm κ E₀ εV (5 / 3 * t)) (hχ : CutOne d) (hcond : ActCond F S cA CA κ εV' (4 / 3 * t))
  (hsh : ∀ μ : Fd N S n, (∀ κ y, μ κ y ∈ G.lie) → (∀ κ y, ‖μ κ y‖ ≤ 1 / 3 * t) → d.ShiftBd μ εV')
  {η : ℝ} {a m ν : Pr → Fd N S n} (hm : IsMean G 𝓛 t η a m ν) {l : Pr} (hl : l ∈ 𝓛)
  {σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n} (hSΛ : ∀ b ∈ Sb, levelPoint S n b.2 ∈ gset S (n + 1) Λ)

include hc hU hSb h𝓛 hw hadm hχ hcond hsh hm hl hSΛ in
/-- **`lem:data-mean`(ii)**, the last sentence, for the data without marked factors: the integral with a real mean is the polymer
sum of the activities with the mean. -/
theorem mean_polymer_sum (h0 : ν l = 0) (h : A.Bg Sb (pt hG U (w l)) σ) :
    A.meanInt d.vac ∅ (pt hG U (w l)) σ l (m l) = PolymerGrid.Xim (polyΛ Λ) (fun Z => A.actHm d.vac ∅ Z.1 a (pt hG U (w l)) l) ∅ := by
  have ht := t_pos hcond
  rw [meanInt_eq A hSb d.vac ht hχ (hm.m_lie l hl) (hm.m_le l hl) (hsh _ (hm.m_lie l hl) (hm.m_le l hl))]
  refine (polymer_sum A (d.shiftD hG ht hχ (hm.m_lie l hl) (hm.m_le l hl) (hsh _ (hm.m_lie l hl) (hm.m_le l hl))) hc hcond hU hSb h𝓛
    hw hadm hl hSΛ h).trans ?_
  refine congrArg (fun H => PolymerGrid.Xim (polyΛ Λ) H ∅) (funext fun Z => ?_)
  exact (actHm_real A hc hU hSb h𝓛 hw (fun l hl => (hadm l hl).mono (Finset.subset_univ _)) d.vac hχ hcond hsh hm hl h0).symm

include hc hU hSb h𝓛 hw hadm hχ hcond hsh hm hl hSΛ in
/-- **`lem:data-mean`(ii)** with marked factors, in the form of `eq:marked-polymer-sum`. -/
theorem mean_marked_polymer_sum (h0 : ν l = 0) (h : A.Bg Sb (pt hG U (w l)) σ) (𝔊 : Finset Gm) :
    A.meanInt d 𝔊 (pt hG U (w l)) σ l (m l) = ∑ 𝔐 ∈ d.mfam hj 𝔊,
      PolymerGrid.Xim (polyΛ Λ) (fun Z => A.actHm d.vac ∅ Z.1 a (pt hG U (w l)) l) 𝔐 •
        ∏ M ∈ 𝔐, A.actHm d (d.inn hj 𝔊 M) M a (pt hG U (w l)) l := by
  have ht := t_pos hcond
  have hadm' : ∀ Z, ∀ l ∈ 𝓛, A.AdmT Z CA U (w l) := fun Z l hl => (hadm l hl).mono (Finset.subset_univ _)
  rw [meanInt_eq A hSb d ht hχ (hm.m_lie l hl) (hm.m_le l hl) (hsh _ (hm.m_lie l hl) (hm.m_le l hl))]
  refine (marked_polymer_sum A (d.shiftD hG ht hχ (hm.m_lie l hl) (hm.m_le l hl) (hsh _ (hm.m_lie l hl) (hm.m_le l hl))) hc hcond hU
    hSb h𝓛 hw hadm hl hSΛ h 𝔊).trans ?_
  have hF : (d.shiftD hG ht hχ (hm.m_lie l hl) (hm.m_le l hl) (hsh _ (hm.m_lie l hl) (hm.m_le l hl))).mfam hj 𝔊 = d.mfam hj 𝔊 :=
    Finset.filter_congr fun 𝔐 _ => and_congr_left fun _ => ⟨fun h => ⟨h.conn, h.sep, h.cov⟩, fun h => ⟨h.conn, h.sep, h.cov⟩⟩
  refine Finset.sum_congr hF fun 𝔐 _ => ?_
  refine congrArg₂ (· • ·) (congrArg (fun H => PolymerGrid.Xim (polyΛ Λ) H 𝔐) (funext fun Z => ?_)) (Finset.prod_congr rfl fun M _ => ?_)
  · exact (actHm_real A hc hU hSb h𝓛 hw (hadm' _) d.vac hχ hcond hsh hm hl h0).symm
  · exact (actHm_real A hc hU hSb h𝓛 hw (hadm' _) d hχ hcond hsh hm hl h0).symm

end WalkFamilies
end CoreLean

end
