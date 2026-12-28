/-
`lem:odd-factors` of BALABAN_CORE.tex at the step.

* `FluctData.one`: the data with the cut-offs of `d`, potentials which depend on a parameter, and one marked factor `𝒳` with a support
  `D₀`;
* `actH_one`: the activity with the marked factors of `𝔊'` is that with the single factor `𝒳_{𝔊'}` on `D^#(𝔊')`;
* `actH_odd` (`lem:odd-factors`): if the cut-offs are even and `𝐕 = 𝐕^ev + 𝐕^od`, where `𝐕^ev + u𝐕^od` satisfies the bounds of the
  potentials for `|u| < R'`, `R' > R ≥ 1`, then the bound of `lem:marked-activity` holds with `‖𝒳^ev‖ + R⁻¹‖𝒳^od‖` in the place of
  `‖𝒳_{𝔊'}‖`.
-/
module

public import CoreLean.OddFactors
public import CoreLean.StepActLin
public import CoreLean.StepActMeanW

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
  {Pr : Type*} [NormedAddCommGroup Pr] [NormedSpace ℂ Pr] {𝓛 : Set Pr}
  {Pr' : Type*} [NormedAddCommGroup Pr'] [NormedSpace ℂ Pr'] {𝓛' : Set Pr'}
  {𝔸 : Type*} [NormedCommRing 𝔸] [NormedAlgebra ℂ 𝔸] {Gm Gm' : Type*} {κ E₀ εV t : ℝ}

/-- **An activity depends on the integrands at the functions with values in `𝔤` only**, for data with different parameters,
different constants, and different marked factors. -/
theorem actH_congr_two {E₁ E₂ ε₁ ε₂ t₁ t₂ : ℝ} (d₁ : FluctData G S n Λ Sb 𝓛 𝔸 Gm κ E₁ ε₁ t₁)
    (d₂ : FluctData G S n Λ Sb 𝓛' 𝔸 Gm' κ E₂ ε₂ t₂)
    {𝔊₁ : Finset Gm} {𝔊₂ : Finset Gm'} (hY : d₁.Y0 𝔊₁ = d₂.Y0 𝔊₂) (Z : Finset (scaleGrid S (n + 1)).Idx) (q : Quad (TT) N)
    {l₁ : Pr} {l₂ : Pr'} (h : ∀ p ∈ d₁.pairs hj 𝔊₁ Z, ∀ B : Fd N S n, (∀ μ y, B μ y ∈ G.lie) →
      d₁.actTerm 𝔊₁ l₁ p.1 (d₁.cutF 𝔊₁ p.1 p.2) B = d₂.actTerm 𝔊₂ l₂ p.1 (d₂.cutF 𝔊₂ p.1 p.2) B) :
    A.actH d₁ 𝔊₁ Z q l₁ = A.actH d₂ 𝔊₂ Z q l₂ := by
  have hZ0 : d₁.Z0 𝔊₁ = d₂.Z0 𝔊₂ := by unfold FluctData.Z0; rw [hY]
  have hp : d₂.pairs hj 𝔊₂ Z = d₁.pairs hj 𝔊₁ Z := by unfold FluctData.pairs; rw [hY, hZ0]
  unfold ActStep.actH ActStep.actHc FluctData.actSum
  rw [hp, hZ0]
  refine Finset.sum_congr rfl fun p hpm => ?_
  have e : A.fPair d₁ 𝔊₁ Z (d₁.cutF 𝔊₁) (fun _ _ _ => 0) q l₁ p.1 p.2 =
      A.fPair d₂ 𝔊₂ Z (d₂.cutF 𝔊₂) (fun _ _ _ => 0) q l₂ p.1 p.2 := funext fun s => by
    rw [fPair_eq, fPair_eq, hZ0]
    exact A.fI_congr _ _ _ (h p hpm)
  rw [e]

/-- **The data with one marked factor** and potentials which depend on other parameters. -/
def FluctData.one (d : FluctData G S n Λ Sb 𝓛 𝔸 Gm κ E₀ εV t) {V : Finset (scaleGrid S n).Idx → Pr' → Fd N S n → ℂ}
    (hV : IsPot G Λ Sb 𝓛' κ E₀ εV t V) {D₀ : Finset (scaleGrid S n).Idx} (hD : D₀.Nonempty)
    (hD' : gset S n D₀ ⊆ gset S (n + 1) Λ) {X₀ : Fd N S n → 𝔸}
    (hXm : StronglyMeasurable ((SmallFd G (S₀ S n Sb D₀) t).indicator X₀)) {x₀ : ℝ}
    (hXb : ∀ B ∈ SmallFd G (S₀ S n Sb D₀) t, ‖X₀ B‖ ≤ x₀) : FluctData G S n Λ Sb 𝓛' 𝔸 PUnit.{1} κ E₀ εV t where
  χ := d.χ
  χ_meas := d.χ_meas
  χ_nonneg := d.χ_nonneg
  χ_le := d.χ_le
  χ_one := d.χ_one
  χ_zero := d.χ_zero
  V := V
  V_meas := hV.meas
  V_holo := hV.holo
  V_bd := hV.bd
  D := fun _ => D₀
  D_ne := fun _ => hD
  D_sub := fun _ => hD'
  X := fun _ _ => X₀
  X_meas := fun _ _ _ => hXm
  X_holo := fun _ _ _ => analyticOnNhd_const
  Xs := fun _ => x₀
  X_bd := fun _ _ _ => hXb

omit [NeZero N] in
lemma neg_mem_small (hG : G.LieInput) {R : Set (Bd S n)} {B : Fd N S n} (hB : B ∈ SmallFd G R t) : -B ∈ SmallFd G R t :=
  ⟨fun μ y => (GaugeGroup.lieSubmodule hG).neg_mem (hB.1 μ y), fun μ y h => by
    show -B μ y = 0
    rw [hB.2.1 μ y h, neg_zero], fun μ y => by
    show ‖-B μ y‖ < t
    rw [norm_neg]; exact hB.2.2 μ y⟩

omit [NeZero N] in
/-- The reflected factor is measurable. -/
lemma refl_meas (hG : G.LieInput) {R : Set (Bd S n)} {X₀ : Fd N S n → 𝔸}
    (hXm : StronglyMeasurable ((SmallFd G R t).indicator X₀)) (c : ℂ) :
    StronglyMeasurable ((SmallFd G R t).indicator fun B => (1 / 2 : ℂ) • (X₀ B + c • X₀ (-B))) := by
  have e : ((SmallFd G R t).indicator fun B => (1 / 2 : ℂ) • (X₀ B + c • X₀ (-B))) = fun B =>
      (1 / 2 : ℂ) • ((SmallFd G R t).indicator X₀ B + c • (SmallFd G R t).indicator X₀ (-B)) := funext fun B => by
    by_cases hB : B ∈ SmallFd G R t
    · rw [indicator_of_mem hB, indicator_of_mem hB, indicator_of_mem (neg_mem_small hG hB)]
    · have hB' : -B ∉ SmallFd G R t := fun h => hB (by have := neg_mem_small hG h; rwa [neg_neg] at this)
      rw [indicator_of_notMem hB, indicator_of_notMem hB, indicator_of_notMem hB', smul_zero, add_zero, smul_zero]
  rw [e]
  have hn : Measurable fun B : Fd N S n => -B := measurable_pi_iff.2 fun μ => measurable_pi_iff.2 fun y =>
    Matrix.measurable_iff.2 fun i j => ((Matrix.measurable_iff.1 ((measurable_pi_apply y).comp (measurable_pi_apply μ))) i j).neg
  exact (hXm.add ((hXm.comp_measurable hn).const_smul c)).const_smul _

/-- `𝒳_{𝔊'}(A)`, as a function of the field on `D^#(𝔊')`. -/
def FluctData.prodX (d : FluctData G S n Λ Sb 𝓛 𝔸 Gm κ E₀ εV t) (𝔊' : Finset Gm) (l : Pr) (B : Fd N S n) : 𝔸 :=
  ∏ g ∈ 𝔊', d.X g l (cut (S₀ S n Sb (d.D g)) B)

variable (d : FluctData G S n Λ Sb 𝓛 𝔸 Gm κ E₀ εV t) {𝔊' : Finset Gm} {l : Pr}

omit [NeZero N] in
lemma D_sub_DS {g : Gm} (hg : g ∈ 𝔊') : d.D g ⊆ d.DS 𝔊' := Finset.subset_biUnion_of_mem d.D hg

omit [NeZero N] in
lemma prodX_cut (B : Fd N S n) : d.prodX 𝔊' l (cut (S₀ S n Sb (d.DS 𝔊')) B) = d.prodX 𝔊' l B :=
  Finset.prod_congr rfl fun g hg => by rw [cut_cut (S₀_mono (D_sub_DS d hg))]

lemma prodX_meas (hG : G.LieInput) (ht : 0 < t) (hl : l ∈ 𝓛) :
    StronglyMeasurable ((SmallFd G (S₀ S n Sb (d.DS 𝔊')) t).indicator (d.prodX 𝔊' l)) := by
  have e : (SmallFd G (S₀ S n Sb (d.DS 𝔊')) t).indicator (d.prodX 𝔊' l) = (SmallFd G (S₀ S n Sb (d.DS 𝔊')) t).indicator
      fun B => ∏ g ∈ 𝔊', (SmallFd G (S₀ S n Sb (d.D g)) t).indicator (d.X g l) (cut (S₀ S n Sb (d.D g)) B) := funext fun B => by
    by_cases hB : B ∈ SmallFd G (S₀ S n Sb (d.DS 𝔊')) t
    · rw [indicator_of_mem hB, indicator_of_mem hB]
      exact Finset.prod_congr rfl fun g hg => (indicator_of_mem
        (cut_small ht (D_sub_DS d hg) hB.1 fun b _ => hB.2.2 b.1 b.2) (d.X g l)).symm
    · rw [indicator_of_notMem hB, indicator_of_notMem hB]
  rw [e]
  exact (Finset.stronglyMeasurable_fun_prod _ fun g _ => (d.X_meas g l hl).comp_measurable (cut_measurable _)).indicator
    (measurableSet_smallFd hG _ _)

variable [NormOneClass 𝔸] [CompleteSpace 𝔸] {cA CA Cr : ℝ}
  (hc : ActConst F N (Module.finrank ℝ (HS hG)) cA CA Cr) (hcond : ActCond F S cA CA κ εV t)
  {U : Config N (SequenceAverages.N0 (TT))} (hU : ∀ μ x, U μ x ∈ G.carrier) (hSb : Sb ⊆ bStarO S n)
  {Z : Finset (scaleGrid S (n + 1)).Idx} {w : QuadCoord hG (S := TT)} (hadm : A.AdmT Z CA U w)

include hc hcond hU hSb hadm in
/-- **`lem:odd-factors`.** -/
theorem actH_odd (hl : l ∈ 𝓛) (h𝔊 : 𝔊'.Nonempty) (hZ : ∀ C ∈ comps Z, (coarseSet S hj (d.DS 𝔊') ∩ C).Nonempty)
    (hsmall : 324 * epsM cA E₀ εV κ S.L ((S.L : ℝ) ^ S.mM)
      (Real.exp (-(1 / 2) * gam2 cA ((S.L : ℝ) ^ S.mM) * (1 / 2 * t) ^ (2 : ℕ))) 1 ≤ 1)
    (hχ : ∀ b X, X ∈ G.lie → d.χ b (-X) = d.χ b X) {Ve Vo : Finset (scaleGrid S n).Idx → Fd N S n → ℂ} {R R' : ℝ}
    (hR : 1 ≤ R) (hRR' : R < R')
    (hV : ∀ Y, Meets Λ Y → ∀ B ∈ SmallFd G (S₀ S n Sb Y) t, d.V Y l B = Ve Y B + Vo Y B)
    (hVe : ∀ Y, Meets Λ Y → ∀ B ∈ SmallFd G (S₀ S n Sb Y) t, Ve Y (-B) = Ve Y B)
    (hVo : ∀ Y, Meets Λ Y → ∀ B ∈ SmallFd G (S₀ S n Sb Y) t, Vo Y (-B) = -Vo Y B)
    (hVu : IsPot G Λ Sb (Metric.ball (0 : ℂ) R') κ E₀ εV t fun Y u B => Ve Y B + u * Vo Y B) {xe xo : ℝ}
    (hxe : ∀ B ∈ SmallFd G (S₀ S n Sb (d.DS 𝔊')) t, ‖(1 / 2 : ℂ) • (d.prodX 𝔊' l B + d.prodX 𝔊' l (-B))‖ ≤ xe)
    (hxo : ∀ B ∈ SmallFd G (S₀ S n Sb (d.DS 𝔊')) t, ‖(1 / 2 : ℂ) • (d.prodX 𝔊' l B - d.prodX 𝔊' l (-B))‖ ≤ xo) :
    ‖A.actH d 𝔊' Z (pt hG U w) l‖ ≤ (xe + R⁻¹ * xo) *
      (Real.exp ((2 * (S.L : ℝ) ^ (4 : ℕ) + 1) * (coarseSet S hj (d.DS 𝔊')).card) *
        Real.exp (15 * κ * (comps (d.DS 𝔊')).card) * Real.exp (-(9 / 10 * κ * dRel Z (coarseSet S hj (d.DS 𝔊'))))) := by
  have hg₂ : 0 ≤ gam2 cA ((S.L : ℝ) ^ S.mM) := mul_nonneg hc.1.le (by positivity)
  have h1R : (1 : ℂ) ∈ Metric.ball (0 : ℂ) R' := by rw [mem_ball_zero_iff, norm_one]; linarith only [hR, hRR']
  have hne : (d.DS 𝔊').Nonempty := by
    obtain ⟨g, hg⟩ := h𝔊
    exact (d.D_ne g).mono (D_sub_DS d hg)
  have hsub : gset S n (d.DS 𝔊') ⊆ gset S (n + 1) Λ := fun x hx => by
    obtain ⟨c, hc', hx'⟩ := mem_iUnion₂.1 hx
    obtain ⟨g, -, hg⟩ := Finset.mem_biUnion.1 hc'
    exact d.D_sub g (mem_iUnion₂.2 ⟨c, hg, hx'⟩)
  have hm := prodX_meas d hG hcond.t0 hl (𝔊' := 𝔊')
  have hme := refl_meas hG hm 1
  have hmo := refl_meas hG hm (-1)
  have hxe' : ∀ B ∈ SmallFd G (S₀ S n Sb (d.DS 𝔊')) t, ‖(1 / 2 : ℂ) • (d.prodX 𝔊' l B + (1 : ℂ) • d.prodX 𝔊' l (-B))‖ ≤ xe :=
    fun B hB => by rw [one_smul]; exact hxe B hB
  have hxo' : ∀ B ∈ SmallFd G (S₀ S n Sb (d.DS 𝔊')) t, ‖(1 / 2 : ℂ) • (d.prodX 𝔊' l B + (-1 : ℂ) • d.prodX 𝔊' l (-B))‖ ≤ xo :=
    fun B hB => by rw [neg_one_smul, ← sub_eq_add_neg]; exact hxo B hB
  have hsplit : ∀ B : Fd N S n, d.prodX 𝔊' l B = (1 / 2 : ℂ) • (d.prodX 𝔊' l B + (1 : ℂ) • d.prodX 𝔊' l (-B)) +
      (1 / 2 : ℂ) • (d.prodX 𝔊' l B + (-1 : ℂ) • d.prodX 𝔊' l (-B)) := fun B => by module
  have hx : ∀ B ∈ SmallFd G (S₀ S n Sb (d.DS 𝔊')) t, ‖d.prodX 𝔊' l B‖ ≤ xe + xo := fun B hB => by
    rw [hsplit B]; exact (norm_add_le _ _).trans (add_le_add (hxe' B hB) (hxo' B hB))
  obtain ⟨d₀, hd₀⟩ : ∃ d₀, d₀ = d.one hVu hne hsub hm hx := ⟨_, rfl⟩
  obtain ⟨de, hde⟩ : ∃ de, de = d.one hVu hne hsub hme hxe' := ⟨_, rfl⟩
  obtain ⟨dₒ, hdo⟩ : ∃ dₒ, dₒ = d.one hVu hne hsub hmo hxo' := ⟨_, rfl⟩
  have hw : AnalyticOnNhd ℂ (fun _ : ℂ => w) (Metric.ball (0 : ℂ) R') := analyticOnNhd_const
  -- one factor in the place of those of `𝔊'`
  have e1 : A.actH d 𝔊' Z (pt hG U w) l = A.actH d₀ {PUnit.unit} Z (pt hG U w) (1 : ℂ) := by
    have hY : d.Y0 𝔊' = d₀.Y0 {PUnit.unit} := funext fun D => by
      unfold FluctData.Y0
      rw [hd₀, Finset.singleton_biUnion]; rfl
    refine actH_congr_two A d d₀ hY Z _ fun p hp B hB => ?_
    have hc' : d₀.cutF {PUnit.unit} p.1 p.2 B = d.cutF 𝔊' p.1 p.2 B := by
      unfold FluctData.cutF
      rw [← hY, hd₀]; rfl
    unfold FluctData.actTerm
    rw [hc']
    by_cases hs : ∃ b ∈ S₀ S n Sb (d.Y0 𝔊' p.1), t ≤ ‖B b.1 b.2‖
    · rw [(d.cutF_factor hcond.t0 le_rfl 𝔊' p.1 p.2).zero B hB hs, zero_smul, zero_smul]
    · push Not at hs
      have h1 := (d.small_parts hcond.t0 𝔊' p.1 hB hs).1
      have e3 : d₀.mayer (1 : ℂ) p.1 B = d.mayer l p.1 B := Finset.prod_congr rfl fun Y hY' => by
        have h2 : d₀.V Y (1 : ℂ) (cut (S₀ S n Sb Y) B) = Ve Y (cut (S₀ S n Sb Y) B) + 1 * Vo Y (cut (S₀ S n Sb Y) B) := by
          rw [hd₀]; rfl
        rw [h2, one_mul, hV Y ((Finset.mem_filter.1 hp).2.1 Y hY') _ (h1 Y hY')]
      have e4 : ∏ g ∈ ({PUnit.unit} : Finset PUnit.{1}), d₀.X g (1 : ℂ) (cut (S₀ S n Sb (d₀.D g)) B) = d.prodX 𝔊' l B := by
        rw [Finset.prod_singleton, ← prodX_cut d B, hd₀]; rfl
      rw [e3, e4]; rfl
  -- the even and the odd part
  have e2 : A.actH d₀ {PUnit.unit} Z (pt hG U w) (1 : ℂ) = A.actH de {PUnit.unit} Z (pt hG U w) (1 : ℂ) +
      (1 : ℂ) • A.actH dₒ {PUnit.unit} Z (pt hG U w) (1 : ℂ) := by
    have h0 : ∀ Z₀ : Finset (scaleGrid S n).Idx, nsq (reV (0 : Cix hG (A.u₀ Sb Z₀) → ℂ)) +
        nsq (imV (0 : Cix hG (A.u₀ Sb Z₀) → ℂ)) = 0 := fun Z₀ => by simp [nsq, reV, imV]
    refine actHc_lin A hc hcond hU hSb Metric.isOpen_ball (𝔊' := {PUnit.unit}) (Z := Z) hw (fun _ _ => hadm) d₀ de dₒ
      (by rw [hde, hd₀]; rfl) (by rw [hdo, hd₀]; rfl) (r := fun _ _ _ => 0) (fun Z₀ _ => ⟨0, fun _ _ => (h0 Z₀).le⟩)
      (fun _ _ _ => analyticOnNhd_const) (fun p _ => ⟨_, d₀.cutF_factor hcond.t0 hg₂ _ p.1 p.2⟩)
      (fun p _ => ⟨_, de.cutF_factor hcond.t0 hg₂ _ p.1 p.2⟩) (fun p _ => ⟨_, dₒ.cutF_factor hcond.t0 hg₂ _ p.1 p.2⟩) h1R
      fun p _ B _ => ?_
    have h3 : ∀ (a m : ℂ) (x y : 𝔸), a • (m • (x + y)) = a • (m • x) + (1 : ℂ) • (a • (m • y)) := fun a m x y => by
      rw [smul_add, smul_add, one_smul]
    unfold FluctData.actTerm
    rw [Finset.prod_singleton, Finset.prod_singleton, Finset.prod_singleton, hd₀, hde, hdo]
    exact (congrArg (fun x : 𝔸 => (d.one hVu hne hsub hm hx).cutF {PUnit.unit} p.1 p.2 B •
      ((d.one hVu hne hsub hm hx).mayer (1 : ℂ) p.1 B • x)) (hsplit (cut (S₀ S n Sb (d.DS 𝔊')) B))).trans (h3 _ _ _ _)
  -- the bounds
  have hDS : ∀ d₁ : FluctData G S n Λ Sb (Metric.ball (0 : ℂ) R') 𝔸 PUnit.{1} κ E₀ εV t, (∀ g, d₁.D g = d.DS 𝔊') →
      d₁.DS {PUnit.unit} = d.DS 𝔊' := fun d₁ h => by unfold FluctData.DS; rw [Finset.singleton_biUnion, h]; rfl
  have he := (actH_mark_le A de hc hcond hU hSb Metric.isOpen_ball (𝔊' := {PUnit.unit}) (Z := Z)
    (by rw [hDS de fun _ => by rw [hde]; rfl]; exact hZ) hw (fun _ _ => hadm) hsmall).2 1 h1R
  obtain ⟨ho1, ho2⟩ := actH_mark_le A dₒ hc hcond hU hSb Metric.isOpen_ball (𝔊' := {PUnit.unit}) (Z := Z)
    (by rw [hDS dₒ fun _ => by rw [hdo]; rfl]; exact hZ) hw (fun _ _ => hadm) hsmall
  rw [hDS de fun _ => by rw [hde]; rfl, Finset.prod_singleton, show de.Xs PUnit.unit = xe by rw [hde]; rfl] at he
  rw [hDS dₒ fun _ => by rw [hdo]; rfl, Finset.prod_singleton, show dₒ.Xs PUnit.unit = xo by rw [hdo]; rfl] at ho2
  have hodd : ∀ u : ℂ, A.actH dₒ {PUnit.unit} Z (pt hG U w) (-u) = -A.actH dₒ {PUnit.unit} Z (pt hG U w) u := fun u => by
    have h3 := actH_sign A dₒ hcond.t0 (l := u) (l' := -u) (fun _ => -1) (by rw [hdo]; exact hχ) (fun Y hY B hB => by
      have h4 : ∀ (v : ℂ) (B' : Fd N S n), dₒ.V Y v B' = Ve Y B' + v * Vo Y B' := fun v B' => by rw [hdo]; rfl
      rw [h4, h4, hVe Y hY B hB, hVo Y hY B hB, neg_mul_neg]) (fun g B _ => by
      have h4 : ∀ (v : ℂ) (B' : Fd N S n), dₒ.X g v B' = (1 / 2 : ℂ) • (d.prodX 𝔊' l B' + (-1 : ℂ) • d.prodX 𝔊' l (-B')) :=
        fun v B' => by rw [hdo]; rfl
      rw [h4, h4, neg_neg]; module) {PUnit.unit} Z (pt hG U w)
    rw [Finset.prod_singleton, neg_one_smul] at h3
    exact h3
  have h := OddFactors.odd_factors hR hRR' (Hev := A.actH de {PUnit.unit} Z (pt hG U w) (1 : ℂ))
    (Hod := fun u : ℂ => A.actH dₒ {PUnit.unit} Z (pt hG U w) u) (xev := xe) (xod := xo)
    (b := Real.exp ((2 * (S.L : ℝ) ^ (4 : ℕ) + 1) * (coarseSet S hj (d.DS 𝔊')).card) *
      Real.exp (15 * κ * (comps (d.DS 𝔊')).card) * Real.exp (-(9 / 10 * κ * dRel Z (coarseSet S hj (d.DS 𝔊')))))
    (he.trans (le_of_eq (by ring))) (fun u hu => (ho1 u hu).differentiableAt.differentiableWithinAt)
    (fun u hu => (ho2 u hu).trans (le_of_eq (by ring))) hodd
  rw [e1, e2, one_smul]
  exact h

end WalkFamilies

end CoreLean

end
