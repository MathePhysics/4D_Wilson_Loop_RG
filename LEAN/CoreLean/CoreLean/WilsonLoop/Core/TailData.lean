module

public import CoreLean.PairTerms8
public import CoreLean.StepActMeanW
public import CoreLean.WilsonLoop.Core.TailPotentials
public import Mathlib.Analysis.Calculus.Deriv.Star

@[expose] public section

/-!
# The data of the inner integral with the tail of the mean

The data of `prop:inner-background` and `prop:inner-pairs`(i) (Core, `BALABAN_CORE.tex`): the potentials `𝐕°(Y; A^{in}) + 𝐕^t(Y; A^{in}, A^{out})` and
the localised mean `ã`, for the polymers in a union `X` of cubes of `π_{n+1}`, at a pair and an outer field which depend holomorphically on a parameter.

* `analyticAt_of_linear`: a function of a quadruple and of data which is linear in the data and holomorphic in the quadruple is holomorphic along
  holomorphic families of quadruples and data; `ActStep.tailPot_analytic`, `ActStep.tailOuterPot_analytic`, `ActStep.localMean_analytic`.
* `ActStep.cubeSet_subset_Zm`: a domain `Y` with `Y'_0 ⊂ X` lies in the interior of `X`; the potentials of the other domains do not enter the
  activities of the polymers in `X`.
* `ActStep.tailV`: the potentials `𝐕^t` of the domains `Y` with `Y'_0 ⊂ X`; `ActNums.tailEps`: the number `ε^t_V` (`eq:inner-background-tail`);
  `ActStep.tailV_isPot`: they are potentials with the constants `(κ, 1, ε^t_V)`.
* `isPot_add_of_zero`: potentials with a further part without an operator; `ActStep.innerData`: the data.
-/

open Set
open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages
  RetainedGauge RetainedUnit SequenceOperators CompressedInverse ConcretePairing RetainedSmallField Contracted Contracted.Grid
open CoreLean.WilsonLoop (cubeSet)

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-! ### Holomorphic families of quadruples and data -/

section Families

variable {S : SeqDom} {G : GaugeGroup N} {hG : G.LieInput}

omit [NeZero N] in
/-- **The holomorphy along families**: `T(Φ, f)` is linear in `f` for `Φ ∈ 𝒜` and holomorphic in `Φ`. -/
theorem analyticAt_of_linear {T : Quad S N → (LBond S → Matrix (Fin N) (Fin N) ℂ) → Matrix (Fin N) (Fin N) ℂ} {𝒜 : Set (Quad S N)}
    (hlin : ∀ Φ ∈ 𝒜, ∀ (a : ℂ) (f f' : LBond S → Mat), T Φ (a • f + f') = a • T Φ f + T Φ f') {U : Config N (SequenceAverages.N0 S)}
    (hana : ∀ (w₀ : QuadCoord hG (S := S)) (f : LBond S → Mat), pt hG U w₀ ∈ 𝒜 →
      AnalyticAt ℂ (fun w : QuadCoord hG (S := S) => T (Quad.move U (liftQ hG w₀ + liftQ hG w)) f) 0)
    {Pr : Type*} [NormedAddCommGroup Pr] [NormedSpace ℂ Pr] {w : Pr → QuadCoord hG (S := S)} {f : Pr → LBond S → Mat} {l₀ : Pr}
    (hw : AnalyticAt ℂ w l₀) (hf : AnalyticAt ℂ f l₀) (h𝒜 : ∀ᶠ l in 𝓝 l₀, pt hG U (w l) ∈ 𝒜) :
    AnalyticAt ℂ (fun l => T (pt hG U (w l)) (f l)) l₀ := by
  set e := Module.finBasis ℂ (LBond S → Mat)
  have hsum : ∀ Φ ∈ 𝒜, ∀ f : LBond S → Mat, T Φ f = ∑ i, e.repr f i • T Φ (e i) := fun Φ hΦ f => by
    let L : (LBond S → Mat) →ₗ[ℂ] Mat :=
      { toFun := T Φ
        map_add' := fun f f' => by have := hlin Φ hΦ 1 f f'; rwa [one_smul, one_smul] at this
        map_smul' := fun a f => by
          have h0 : T Φ 0 = 0 := by
            have := hlin Φ hΦ 1 0 0
            rw [one_smul, one_smul, add_zero] at this
            exact left_eq_add.1 this
          have := hlin Φ hΦ a f 0
          rwa [add_zero, h0, add_zero] at this }
    show L f = ∑ i, e.repr f i • L (e i)
    conv_lhs => rw [← e.sum_repr f]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => map_smul _ _ _
  have h1 : AnalyticAt ℂ (fun l => ∑ i, e.repr (f l) i • T (pt hG U (w l)) (e i)) l₀ := by
    refine Finset.analyticAt_fun_sum _ fun i _ => AnalyticAt.fun_smul ?_ ?_
    · exact ((LinearMap.toContinuousLinearMap (e.coord i)).analyticAt _).comp hf
    · have h2 := hana (w l₀) (e i) h𝒜.self_of_nhds
      have h3 : AnalyticAt ℂ (fun l => T (Quad.move U (liftQ hG (w l₀) + liftQ hG (w l - w l₀))) (e i)) l₀ :=
        AnalyticAt.comp_of_eq (g := fun w' : QuadCoord hG (S := S) => T (Quad.move U (liftQ hG (w l₀) + liftQ hG w')) (e i))
          (f := fun l => w l - w l₀) h2 (hw.fun_sub analyticAt_const) (sub_self _)
      refine h3.congr (Filter.Eventually.of_forall fun l => ?_)
      show T (Quad.move U (liftQ hG (w l₀) + liftQ hG (w l - w l₀))) (e i) = T (Quad.move U (liftQ hG (w l))) (e i)
      rw [← map_add, add_sub_cancel]
  exact h1.congr (h𝒜.mono fun l hl => (hsum _ hl _).symm)

end Families

set_option hygiene false in
local notation "TT" => walkSeq S n mw hmw hC

variable {G : GaugeGroup N} {hG : G.LieInput} {rM : ℝ} {F : ActNums} {S : SeqDom} {n : ℕ} {hj : n + 1 ≤ S.k}
  {mw : ℕ} {hmw : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw} {γ CD : ℝ}
  {Λ : Finset (scaleGrid S (n + 1)).Idx} {Sb : Set (Bd S n)} {Pr : Type*} [NormedAddCommGroup Pr] [NormedSpace ℂ Pr] {𝓛 : Set Pr}

namespace ActStep

variable {ΩD : Set (Tor (ellT S.L S.mT))} [Fact (S.IsWide ΩD)] (A : ActStep hG rM F hj hmw hC ΩD γ CD) {r : ℝ}

section Analytic

variable (hγr : 0 ≤ F.γr) (hSb : Sb ⊆ bStarO S n) {U : Config N (SequenceAverages.N0 (TT))} {w : Pr → QuadCoord hG (S := TT)}
  {f : Pr → LBond (TT) → Matrix (Fin N) (Fin N) ℂ} {l₀ : Pr} (hw : AnalyticAt ℂ w l₀) (hf : AnalyticAt ℂ f l₀)

include hγr hSb hw hf

theorem localMean_analytic {c : LBond (TT)} (hadm : ∀ᶠ l in 𝓝 l₀,
      Admissible A.hD F.RW (F.dom G γ (T := TT) n (hM := A.hM) (hR := A.hR)) (nearSet r F.RW (cm c)) (pt hG U (w l))) :
    AnalyticAt ℂ (fun l => A.localMean Sb r (pt hG U (w l)) (f l) c) l₀ := by
  have hr1 := A.r1_of (α := 1 / 4) (δ := F.δI) (by linarith only [F.δI_pos])
  refine analyticAt_of_linear (T := fun Φ f => A.localMean Sb r Φ f c)
    (𝒜 := {Φ | Admissible A.hD F.RW (F.dom G γ (T := TT) n (hM := A.hM) (hR := A.hR)) (nearSet r F.RW (cm c)) Φ})
    (fun Φ hΦ a f f' => ?_) (fun w₀ f hΦ => ?_) hw hf hadm
  · refine (A.localMean_hasSum hγr hSb hr1 hΦ _).unique (((A.localMean_hasSum hγr hSb hr1 hΦ f).const_smul a).add
      (A.localMean_hasSum hγr hSb hr1 hΦ f') |>.congr_fun fun ι => ?_)
    rw [map_add, map_smul]; rfl
  · exact A.localMean_analyticAt hγr hSb hr1 U (liftQ hG w₀) f (liftQ hG) (fun w => by
      rw [← map_add]; exact lieCQuad_liftQ hG _) hΦ

variable {Y : Finset A.cubes.Idx} (hadm : ∀ᶠ l in 𝓝 l₀, A.AdmOn Y (pt hG U (w l)))

include hadm

theorem gammaTail_analytic (c : LBond (TT)) :
    AnalyticAt ℂ (fun l => walkPot A.cubes (S.L ^ n) (A.gammaTailω Sb) (A.gammaTailK Sb r) Y (pt hG U (w l)) (f l) c) l₀ := by
  obtain ⟨b, hb⟩ := A.gammaTail_family (r := r) hγr hSb
  have hδ : 0 < F.δI / 2 / 2 := by linarith only [F.δI_pos]
  refine analyticAt_of_linear (T := fun Φ f => walkPot A.cubes (S.L ^ n) (A.gammaTailω Sb) (A.gammaTailK Sb r) Y Φ f c) (𝒜 := {Φ | A.AdmOn Y Φ})
    (fun Φ hΦ a f f' => congrFun (walkPot_add_smul hb A.hRM A.hsep hδ hΦ a f f') c) (fun w₀ f hΦ => ?_) hw hf hadm
  exact walkPot_analyticAt hb A.hRM hδ A.loc U (liftQ hG w₀) f c (liftQ hG) (fun w => by rw [← map_add]; exact lieCQuad_liftQ hG _) hΦ

theorem head_analytic (c : LBond (TT)) :
    AnalyticAt ℂ (fun l => walkPot A.cubes (S.L ^ n) (A.meanω Sb) (A.headK Sb r) Y (pt hG U (w l)) (f l) c) l₀ := by
  obtain ⟨b, hb⟩ := A.head_family (r := r) hγr hSb
  have hδ : 0 < F.δI / 2 := by linarith only [F.δI_pos]
  refine analyticAt_of_linear (T := fun Φ f => walkPot A.cubes (S.L ^ n) (A.meanω Sb) (A.headK Sb r) Y Φ f c) (𝒜 := {Φ | A.AdmOn Y Φ})
    (fun Φ hΦ a f f' => congrFun (walkPot_add_smul hb A.hRM A.hsep hδ hΦ a f f') c) (fun w₀ f hΦ => ?_) hw hf hadm
  exact walkPot_analyticAt hb A.hRM hδ A.loc U (liftQ hG w₀) f c (liftQ hG) (fun w => by rw [← map_add]; exact lieCQuad_liftQ hG _) hΦ

/-- **`𝐕^t` is holomorphic along families** of pairs and outer fields. -/
theorem tailPot_analytic (fi : LBond (TT) → Mat) : AnalyticAt ℂ (fun l => A.tailPot Sb r Y (pt hG U (w l)) fi (f l)) l₀ :=
  linPair_analyticAt (f := fun _ => fi) (P := fun l Y => walkPot A.cubes (S.L ^ n) (A.gammaTailω Sb) (A.gammaTailK Sb r) Y (pt hG U (w l)) (f l))
    (fun _ => analyticAt_const) fun c => A.gammaTail_analytic hγr hSb hw hf hadm c

/-- **`𝐍^t` is holomorphic along families** of pairs and outer fields. -/
theorem tailOuterPot_analytic : AnalyticAt ℂ (fun l => A.tailOuterPot Sb r Y (pt hG U (w l)) (f l)) l₀ :=
  quadPair_analyticAt (P₁ := fun l Y => walkPot A.cubes (S.L ^ n) (A.meanω Sb) (A.headK Sb r) Y (pt hG U (w l)) (f l))
    (P₂ := fun l Y => walkPot A.cubes (S.L ^ n) (A.gammaTailω Sb) (A.gammaTailK Sb r) Y (pt hG U (w l)) (f l))
    (fun _ hY' c => A.head_analytic hγr hSb hw hf (hadm.mono fun _ hl => hl.mono (A.cubeSet_mono hY')) c)
    fun _ hY' c => A.gammaTail_analytic hγr hSb hw hf (hadm.mono fun _ hl => hl.mono (A.cubeSet_mono hY')) c

end Analytic

/-! ### The domains in `X` -/

/-- **A domain `Y` with `Y'_0 ⊂ X` lies in the interior of `X`.** -/
theorem cubeSet_subset_Zm {Y : Finset (scaleGrid S n).Idx} {X : Finset (scaleGrid S (n + 1)).Idx} (h : coarseSet S hj Y ⊆ X) :
    cubeSet A.cubes Y ⊆ A.Zm X := fun x hx => by
  have hx' : S.ef x ∈ gset S n Y := (WilsonLoop.ef_mem_gset_iff (Nat.le_of_succ_le hj)).2 hx
  obtain ⟨C, hC'⟩ := cubesAt_nonempty (S := S) hj (S.ef x)
  have h1 := (Finset.mem_filter.1 hC').2
  refine ⟨mem_iUnion₂.2 ⟨C, h (coarse_of_mem hx' h1), h1⟩, fun y hy => ?_⟩
  obtain ⟨C₂, hC₂⟩ := cubesAt_nonempty (S := S) hj y
  have h2 := (Finset.mem_filter.1 hC₂).2
  have h3 := gset_far S hj (Z := Y) (fun h' => hy (mem_iUnion₂.2 ⟨C₂, h h', h2⟩)) h2 hx'
  refine le_trans ?_ (h3.trans_eq (dist_comm _ _))
  have hs : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  show eta S.L S.k ≤ ((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k n
  have h4 : eta S.L S.k = sp S.L S.k 0 := by unfold sp; rw [pow_zero, one_mul]
  rw [h4]
  refine (sp_mono S (Nat.zero_le n)).trans (le_mul_of_one_le_left (Lattices.sp_pos (k := S.k) S.Lpos n).le ?_)
  exact_mod_cast Nat.one_le_pow _ _ S.Lpos

/-- The size of a domain in the two descriptions of the grid. -/
theorem linSize_cubes {Y : Finset (scaleGrid S n).Idx} (hY : (scaleGrid S n).Conn Y) : A.cubes.linSize Y = dn Y := by
  have h1 := WilsonLoop.CubeGrid.linSize_eq_size (g := A.cubes) (X := Y) hY
  refine h1.trans ((size_indep_side (by exact_mod_cast A.cubes.side_pos) (gridSide_pos S S.mM n) Y).trans ?_)
  exact (d_empty_eq_size (gridSide S (S.L ^ S.mM) n) (scaleGrid S n).n (gridSide_pos S S.mM n) Y).symm

/-! ### The tail as potentials of data -/

/-- **The number `ε^t_V`** (`eq:inner-background-tail`), for the outer field below `T₂` and the threshold `t`. -/
def _root_.CoreLean.WalkFamilies.ActNums.tailEps (F : ActNums) (T : SeqDom) (CD M κ r t T₂ : ℝ) : ℝ :=
  2 ^ 9 * (8 * M ^ 4) * (countND F.RW * F.gammaTailC T CD * T.toContSeq.c1 (1 / 2) (F.δI / 4) * Real.exp (45 * (4 / 5 * κ + 1)) *
    Real.exp (-(F.δI / 16 * (r - 2 * diamC T F.RW))) * T₂) * (5 / 3 * t)

include A in
/-- The number `ε^t_V` is not negative. -/
theorem tailEps_nonneg (hγr : 0 ≤ F.γr) (hSb : Sb ⊆ bStarO S n) {M κ t T₂ : ℝ} (hM : 0 ≤ M) (ht : 0 ≤ t) (hT₂ : 0 ≤ T₂) :
    0 ≤ F.tailEps (TT) CD M κ r t T₂ := by
  obtain ⟨b, hb⟩ := A.gammaTail_family (r := r) hγr hSb
  have hBnn := majorant_nonneg hb
  have hND : 0 ≤ countND F.RW := by unfold countND; positivity
  have hc1 := (c1_pos (TT) (α := 1 / 2) (δ := F.δI / 4) (by norm_num) (by linarith only [F.δI_pos])).le
  unfold ActNums.tailEps
  positivity

variable (Sb r) in
/-- **The potentials `𝐕^t`** of the domains `Y` with `Y'_0 ⊂ X`. -/
def tailV (X : Finset (scaleGrid S (n + 1)).Idx) (U : Config N (SequenceAverages.N0 (TT))) (w : Pr → QuadCoord hG (S := TT))
    (f : Pr → LBond (TT) → Mat) (Y : Finset (scaleGrid S n).Idx) (l : Pr) (B : Fd N S n) : ℂ :=
  if coarseSet S hj Y ⊆ X then A.tailPot Sb r Y (pt hG U (w l)) (A.lif B) (f l) else 0

/-- A small field, as data: it vanishes off `B^{in}` and is below the threshold. -/
theorem lif_small {R : Set (Bd S n)} (hR : R ⊆ Sb) {t : ℝ} (ht : 0 ≤ t) {B : Fd N S n} (hB : B ∈ SmallFd G R t) :
    (∀ c ∉ ulpS S mw hmw hC Sb, A.lif B c = 0) ∧ ∀ c, ‖A.lif B c‖ ≤ t := by
  have h : ∀ c : LBond (TT), (∃ b : Bd S n, key S n b = c.1) ∨ A.lif B c = 0 := fun c => by
    by_cases h : ∃ b : Bd S n, key S n b = c.1
    · exact Or.inl h
    · exact Or.inr (Finset.sum_eq_zero fun b _ => ite_eq_right fun hb => h ⟨b, hb⟩)
  refine ⟨fun c hc => ?_, fun c => ?_⟩
  · rcases h c with ⟨b, hb⟩ | h
    · rw [A.lif_of_key B hb]
      exact hB.2.1 _ _ fun hb' => hc ⟨b, hR hb', hb⟩
    · exact h
  · rcases h c with ⟨b, hb⟩ | h
    · rw [A.lif_of_key B hb]; exact (hB.2.2 _ _).le
    · rw [h, norm_zero]; exact ht

/-- **The tail gives potentials with the constants `(κ, E₀, ε^t_V)`** (`def:fluctuation-data`(ii)), without an operator. -/
theorem tailV_isPot (hγr : 0 ≤ F.γr) (hSb : Sb ⊆ bStarO S n) {X : Finset (scaleGrid S (n + 1)).Idx} {U : Config N (SequenceAverages.N0 (TT))}
    {w : Pr → QuadCoord hG (S := TT)} {f : Pr → LBond (TT) → Mat} (h𝓛 : IsOpen 𝓛) (hw : AnalyticOnNhd ℂ w 𝓛) (hf : AnalyticOnNhd ℂ f 𝓛)
    (hadm : ∀ l ∈ 𝓛, Admissible A.hD F.RW (F.dom G γ (T := TT) n (hM := A.hM) (hR := A.hR)) (A.Zm X) (pt hG U (w l)))
    {κ E₀ t T₂ : ℝ} (hκ : 0 ≤ κ) (hκM : 2 ^ 17 * (3 * (4 / 5 * κ + 1)) ≤ F.δI * (S.L : ℝ) ^ S.mM) (hE₀ : 1 ≤ E₀) (ht : 0 ≤ t)
    (hT₂ : 0 ≤ T₂) (hft : ∀ l ∈ 𝓛, ∀ c, ‖f l c‖ ≤ T₂) :
    (∀ Y l, l ∈ 𝓛 → Measurable ((SmallFd G (S₀ S n Sb Y) (5 / 3 * t)).indicator (A.tailV Sb r X U w f Y l))) ∧
    (∀ Y B, AnalyticOnNhd ℂ (fun l => A.tailV Sb r X U w f Y l B) 𝓛) ∧
    ∀ Y, Meets Λ Y → ∀ l ∈ 𝓛, ∀ B ∈ SmallFd G (S₀ S n Sb Y) (5 / 3 * t),
      ‖A.tailV Sb r X U w f Y l B‖ ≤ E₀ * F.tailEps (TT) CD ((S.L : ℝ) ^ S.mM) κ r t T₂ * Real.exp (-(4 / 5) * κ * dn Y) := by
  have hadm' : ∀ Y, coarseSet S hj Y ⊆ X → ∀ l ∈ 𝓛, A.AdmOn Y (pt hG U (w l)) := fun Y hY l hl => (hadm l hl).mono (A.cubeSet_subset_Zm hY)
  have hε := A.tailEps_nonneg (r := r) (κ := κ) (t := t) (T₂ := T₂) hγr hSb (M := (S.L : ℝ) ^ S.mM) (by positivity) ht hT₂
  refine ⟨fun Y l _ => ?_, fun Y B l hl => ?_, fun Y hY l hl B hB => ?_⟩
  · refine Measurable.indicator ?_ (measurableSet_smallFd hG _ _)
    unfold tailV
    split_ifs
    · refine Continuous.measurable ?_
      unfold tailPot linPair
      refine (continuous_finsetSum _ fun c _ => ?_).neg
      refine (ntrL (N := N)).continuous.comp (Continuous.mul ?_ continuous_const)
      unfold lif
      refine continuous_finsetSum _ fun b _ => ?_
      split_ifs
      · exact (continuous_apply b.2).comp (continuous_apply b.1)
      · exact continuous_const
    · exact measurable_const
  · unfold tailV
    split_ifs with hYX
    · exact A.tailPot_analytic hγr hSb (hw l hl) (hf l hl) (Filter.eventually_of_mem (h𝓛.mem_nhds hl) (hadm' Y hYX)) _
    · exact analyticAt_const
  · unfold tailV
    split_ifs with hYX
    · obtain ⟨h1, h2⟩ := A.lif_small (Sb := Sb) (R := S₀ S n Sb Y) (fun _ hb => hb.1) (by positivity) hB
      have h3 := A.norm_tailPot_le (r := r) hγr hSb (κ := 4 / 5 * κ) (by positivity) hκM (hadm' Y hYX l hl) h1 (by positivity) hT₂
        (fun c _ => h2 c) fun c _ => hft l hl c
      rw [A.linSize_cubes hY.1] at h3
      refine h3.trans ?_
      rw [show -(4 / 5) * κ * dn Y = -(4 / 5 * κ * dn Y) by ring]
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hε hE₀) (Real.exp_pos _).le
    · rw [norm_zero]
      have : 0 ≤ E₀ := by linarith only [hE₀]
      positivity

end ActStep

omit [NeZero N] in
/-- **Potentials with a further part without an operator** add their constants. -/
theorem isPot_add_of_zero {κ E₀ ε₁ ε₂ t : ℝ} {V W : Finset (scaleGrid S n).Idx → Pr → Fd N S n → ℂ} (hV : IsPot G Λ Sb 𝓛 κ E₀ ε₁ t V)
    (hε₂ : 0 ≤ ε₂) (hm : ∀ Y l, l ∈ 𝓛 → Measurable ((SmallFd G (S₀ S n Sb Y) t).indicator (W Y l)))
    (ha : ∀ Y B, AnalyticOnNhd ℂ (fun l => W Y l B) 𝓛)
    (hb : ∀ Y, Meets Λ Y → ∀ l ∈ 𝓛, ∀ B ∈ SmallFd G (S₀ S n Sb Y) t, ‖W Y l B‖ ≤ E₀ * ε₂ * Real.exp (-(4 / 5) * κ * dn Y)) :
    IsPot G Λ Sb 𝓛 κ E₀ (ε₁ + ε₂) t fun Y l B => V Y l B + W Y l B where
  meas := fun Y hY l hl => by
    have h := (hV.meas Y hY l hl).add (hm Y l hl)
    rwa [← Set.indicator_add'] at h
  holo := fun Y hY B hB => (hV.holo Y hY B hB).fun_add (ha Y B)
  bd := fun Y hY l hl B hB => by
    obtain ⟨Qf, V'', h1, h2, h3⟩ := hV.bd Y hY l hl B hB
    refine ⟨Qf, V'' + W Y l B, by rw [h1, add_assoc], fun b b' => (h2 b b').trans ?_, (norm_add_le _ _).trans ?_⟩
    · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hε₂) (Real.exp_pos _).le
    · calc ‖V''‖ + ‖W Y l B‖ ≤ E₀ * ε₁ * Real.exp (-(4 / 5) * κ * dn Y) + E₀ * ε₂ * Real.exp (-(4 / 5) * κ * dn Y) :=
            add_le_add h3 (hb Y hY l hl B hB)
        _ = _ := by ring

end WalkFamilies
end CoreLean

end
