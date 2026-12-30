module

public import CoreLean.WilsonLoop.Core.ComponentWalkForm

/-!
# The weight of a component at a function on one cube

The local bound of the kernels (K5) in the proof of `prop:lumped-real` (Core, `BALABAN_CORE.tex`): the quadruples `Ψ_ι` of a component need not be near one background. For a function on the bonds of a set `D`, which is a cube of a fixed side in the application, only the walks in a neighbourhood `Y` of `D`
are compared with a background `Φ`, by a chain of moves for each walk; the walks which leave `Y` are long, and their terms are small at every admissible quadruple.

* `ActStep.norm_weightForm_sub_le_of_support`: the distance of the form of the component from the form of `Φ` at such a function.
* `ActStep.weightForm_lower_of_support`: the lower bound `γ₀ Σ_b |A(b)|² - δ Σ_b ‖A(b)‖²`, `δ` the bound of this distance.
-/

@[expose] public section

open Finset
open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages
  RetainedGauge RetainedUnit SequenceOperators CompressedInverse ConcretePairing RetainedSmallField
open CoreLean.WilsonLoop CoreLean.WilsonLoop.Cubes CoreLean.WilsonLoop.CubeGrid

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

set_option hygiene false in
local notation "TT" => walkSeq S n mw hmw hC

namespace ActStep

variable {G : GaugeGroup N} {hG : G.LieInput} {rM : ℝ} {F : ActNums} {S : SeqDom} {n : ℕ} {hj : n + 1 ≤ S.k}
  {mw : ℕ} {hmw : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw} {γ CD : ℝ}
  {ΩD : Set (Tor (ellT S.L S.mT))} [Fact (S.IsWide ΩD)] (A : ActStep hG rM F hj hmw hC ΩD γ CD) {Sb : Set (Bd S n)} {κc : Type*} {comp : LBond (TT) → κc} {Yc : κc → Set (Site (SequenceAverages.N0 (TT)))}
  {σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n} {Φ : Quad (TT) N} {Ψ : A.outerI Sb → Quad (TT) N} {ε : ℝ}

/-- **The walks which leave a neighbourhood are long** (Core, `lem:component-cut`(iii)): a term of `S` whose walk is not in `Y` vanishes at the bond `c`, or its walk has the length `ℓ₀ - 2D_c`, if the points outside of `Y` have a weighted distance of more than `ℓ₀` from `c`. -/
theorem outerK_eq_zero_or_long {b : A.outerI Sb → ℝ} (hb : IsWalkFamily G (dataKind (TT)) (dataKind (TT)) (F.dom G γ (T := TT) n (hM := A.hM) (hR := A.hR)) (F.outerC (TT) CD) 0 (F.δI / 2 / 2) (A.outerω Sb) b (A.outerK Sb))
    {ℓ₀ : ℝ} {Y : Set (Site (SequenceAverages.N0 (TT)))} {c : LBond (TT)} (h2 : ∀ x ∉ Y, ℓ₀ < (TT).dF (cm c) x) {ι} (hι : ¬(A.outerω Sb ι).X ⊆ Y) :
    (∀ Φ, Admissible A.hD F.RW (F.dom G γ (T := TT) n (hM := A.hM) (hR := A.hR)) (A.outerω Sb ι).X Φ → ∀ f, A.outerK Sb ι Φ f c = 0) ∨ ∀ y y', ℓ₀ - 2 * diamC (TT) F.RW ≤ (A.outerω Sb ι).dist y y' := by
  have hfirst : (A.outerω Sb ι).first = (A.outerω Sb ι).cubes[0]'(List.length_pos_iff.2 (A.outerω Sb ι).ne) := List.head_eq_getElem (A.outerω Sb ι).ne
  by_cases hc : cm c ∈ enl (A.outerω Sb ι).first.1 ((A.outerω Sb ι).first.2 + 4)
  · obtain ⟨x, hx, hxY⟩ := Set.not_subset.1 hι
    obtain ⟨cb, hcb, hxcb⟩ := Set.mem_iUnion₂.1 hx
    obtain ⟨l, hl, rfl⟩ := List.getElem_of_mem hcb
    exact Or.inr fun y y' => RWalk.sub_dist_of_cubes A.hsep (A.outerω Sb ι) (Nat.zero_le l) hl (by rw [← hfirst]; exact tcube_mono (TT) _ _ (by omega) hc) hxcb (h2 x hxY) y y'
  · refine Or.inl fun Φ hΦ f => ?_
    have h4 := hb.vanishes_first ι Φ hΦ f (layerInitialCenter c) (by rw [layerInitialCenter_val (TT) A.hRM c]; exact hc)
    exact norm_le_zero_iff.1 ((le_dataKind_blk (TT) Φ.U _ rfl).trans h4.le)

/-- **The form of a component at a function on one cube** (Core, the proof of `prop:lumped-real`, the kernels (K5)): for a function `f` on the bonds of `D`, whose points have a weighted distance of more than `ℓ₀` from the complement of `Y`, the form of the component differs from the form of the background `Φ`
by at most `C(2e^{-δ_Γ(ℓ₀ - 2D_c)/8} + ε) Σ_b ‖f(b)‖²`, if the quadruples of the walks in `Y` come from `Φ` by moves of the cost `ε` and those of the other walks are admissible. -/
theorem norm_weightForm_sub_le_of_support (h : A.Bg Sb Φ σ) (h' : A.Bg (bStarO S n) Φ σ) (hγr : 0 ≤ F.γr) (hSb : Sb ⊆ bStarO S n) (hcx : G.carrier ≤ G.complexified) (hε : 0 ≤ ε)
    {X : κc} {D : Set (LBond (TT))} {Y : Set (Site (SequenceAverages.N0 (TT)))} (hD : ∀ c ∈ D, comp c = X) (hY : Y ⊆ Yc X)
    (hΨa : ∀ ι, (A.outerω Sb ι).X ⊆ Yc X → Admissible A.hD F.RW (F.dom G γ (T := TT) n (hM := A.hM) (hR := A.hR)) (A.outerω Sb ι).X (Ψ ι))
    (hΨ : ∀ ι, (A.outerω Sb ι).X ⊆ Y → WalkMove A.hD F.RW hG (F.dom G γ (T := TT) n (hM := A.hM) (hR := A.hR)) (A.outerω Sb ι).X Φ (Ψ ι) ε) {ℓ₀ : ℝ} (h2 : ∀ c ∈ D, ∀ x ∉ Y, ℓ₀ < (TT).dF (cm c) x)
    {f a : LBond (TT) → Mat} (hf : ∀ c, f c ∈ G.lieC) (hfD : ∀ c ∉ D, f c = 0) (hfo : restrBonds (A.outerSet Sb) f = f) (ha : IsInnerMean (ΩD := ΩD) hG Sb Φ σ f a) :
    ‖A.weightForm Sb comp Yc Ψ f - ∑ c, ntr (f c * (GB hG ΩD Φ σ (bStarO S n) f - GB hG ΩD Φ σ (bStarO S n) a) c)‖ ≤
      (2 * Real.exp (-(F.δI / 8 * (ℓ₀ - 2 * diamC (TT) F.RW))) + ε) * (countND F.RW * F.outerC (TT) CD) * (8 * (TT).toContSeq.c1 (1 / 2) (F.δI / 8)) * ∑ c, ‖f c‖ ^ 2 := by
  have hI := F.δI_pos
  obtain ⟨b, hb⟩ := A.outer_family hγr hSb
  have hSf := A.outer_hasSum h h' hγr hSb hf hfo ha
  obtain ⟨s₀, hs₀⟩ : ∃ s₀, s₀ = restrBonds (A.outerSet Sb) (GB hG ΩD Φ σ (bStarO S n) f - GB hG ΩD Φ σ (bStarO S n) a) := ⟨_, rfl⟩
  rw [← hs₀] at hSf
  obtain ⟨e, he⟩ : ∃ e, e = Real.exp (-(F.δI / 8 * (ℓ₀ - 2 * diamC (TT) F.RW))) := ⟨_, rfl⟩
  have he₀ : 0 < e := he ▸ Real.exp_pos _
  rw [← he]
  have hsz (ι c) : 0 ≤ termSize (A.outerω Sb) b (F.δI / 8) f ι c := termSize_nonneg hb.b_nonneg ι c
  have hlong {ι} (hl : ∀ y y', ℓ₀ - 2 * diamC (TT) F.RW ≤ (A.outerω Sb ι).dist y y') {Φ' : Quad (TT) N} (hadm : Admissible A.hD F.RW (F.dom G γ (T := TT) n (hM := A.hM) (hR := A.hR)) (A.outerω Sb ι).X Φ') (c) :
      ‖A.outerK Sb ι Φ' f c‖ ≤ e * termSize (A.outerω Sb) b (F.δI / 8) f ι c := by
    refine (hb.norm_apply_le A.hRM ι hadm f c).trans ?_
    rw [he, show F.δI / 2 / 2 = F.δI / 8 + F.δI / 8 by ring]
    exact termSize_le_of_long hb.b_nonneg (by linarith only [hI]) hl c
  -- at a bond of `D` a term which stays is the term of `S`
  have hstay {ι} (hι : (A.outerω Sb ι).X ⊆ Yc X) (Φ' : Quad (TT) N) {c} (hc : c ∈ D) : A.stayK Sb comp Yc (comp c) ι Φ' f c = A.outerK Sb ι Φ' f c := by
    show restrBonds {c' | comp c' = comp c} (A.outerK Sb ι Φ' (restrBonds (if (A.outerω Sb ι).X ⊆ Yc (comp c) then {c' | comp c' = comp c} else ∅) f)) c = _
    rw [restr_apply, ite_eq_left (show c ∈ {c' | comp c' = comp c} from rfl), hD c hc, ite_eq_left hι]
    refine congrFun (congrArg _ (funext fun c' => ?_)) c
    rw [restr_apply]
    split_ifs with h1
    · rfl
    · exact (hfD c' fun h3 => h1 (hD c' h3)).symm
  have hterm {c} (hc : c ∈ D) (ι) : ‖A.stayK Sb comp Yc (comp c) ι (Ψ ι) f c - A.outerK Sb ι Φ f c‖ ≤ (2 * e + ε) * termSize (A.outerω Sb) b (F.δI / 8) f ι c := by
    have hadm : Admissible A.hD F.RW (F.dom G γ (T := TT) n (hM := A.hM) (hR := A.hR)) (A.outerω Sb ι).X Φ := h.good.1.mono (Set.subset_univ _)
    by_cases hY' : (A.outerω Sb ι).X ⊆ Y
    · rw [hstay (hY'.trans hY) _ hc]
      refine (hb.norm_walkMove_sub_le A.hRM hcx ι (hΨ ι hY') f c).trans ?_
      refine (mul_le_mul_of_nonneg_left (A.termSize_anti hb.b_nonneg (show F.δI / 8 ≤ F.δI / 2 / 2 by linarith only [hI]) f ι c) hε).trans ?_
      exact mul_le_mul_of_nonneg_right (by linarith only [he₀]) (hsz ι c)
    · by_cases hYc : (A.outerω Sb ι).X ⊆ Yc X
      · rw [hstay hYc _ hc]
        rcases A.outerK_eq_zero_or_long hb (h2 c hc) hY' with h0 | hl
        · rw [h0 _ (hΨa ι hYc), h0 _ hadm, sub_zero, norm_zero]
          exact mul_nonneg (by positivity) (hsz ι c)
        · refine (norm_sub_le _ _).trans ((add_le_add (hlong hl (hΨa ι hYc) c) (hlong hl hadm c)).trans ?_)
          linarith only [mul_nonneg hε (hsz ι c)]
      · have h1 : A.stayK Sb comp Yc (comp c) ι (Ψ ι) f c = 0 := by
          show restrBonds {c' | comp c' = comp c} (A.outerK Sb ι (Ψ ι) (restrBonds (if (A.outerω Sb ι).X ⊆ Yc (comp c) then {c' | comp c' = comp c} else ∅) f)) c = 0
          have h3 : restrBonds (∅ : Set (LBond (TT))) f = 0 := funext fun c' => by rw [restr_apply]; exact ite_eq_right (Set.notMem_empty _)
          rw [hD c hc, ite_eq_right hYc, h3, map_zero, map_zero]; rfl
        rw [h1, zero_sub, norm_neg]
        rcases A.outerK_eq_zero_or_long hb (h2 c hc) hY' with h0 | hl
        · rw [h0 _ hadm, norm_zero]
          exact mul_nonneg (by positivity) (hsz ι c)
        · refine (hlong hl hadm c).trans (mul_le_mul_of_nonneg_right (by linarith only [he₀, hε]) (hsz ι c))
  -- the sums
  have hs : ∀ c, HasSum (fun ι => if c ∈ D then A.stayK Sb comp Yc (comp c) ι (Ψ ι) f c - A.outerK Sb ι Φ f c else 0)
      (if c ∈ D then (∑' ι, A.stayK Sb comp Yc (comp c) ι (Ψ ι) f c) - s₀ c else 0) := fun c => by
    split_ifs with hc
    · have h3 := Pi.hasSum.1 hSf c
      have h5 : Summable fun ι => A.stayK Sb comp Yc (comp c) ι (Ψ ι) f c - A.outerK Sb ι Φ f c :=
        Summable.of_norm_bounded ((hb.summable_termSize A.hsep (by linarith only [hI]) f c).mul_left _) fun ι => hterm hc ι
      have h4 : Summable fun ι => A.stayK Sb comp Yc (comp c) ι (Ψ ι) f c := (h5.add h3.summable).congr fun ι => (sub_add_cancel _ _)
      exact h4.hasSum.sub h3
    · exact hasSum_zero
  have hmain := hb.norm_pairing_le A.hRM A.hsep (θ := F.δI / 8) (f := f) (by linarith only [hI]) (A.r1_of (by linarith only [hI])) (show 0 ≤ 2 * e + ε by positivity) hs fun ι c => by
    split_ifs with hc
    · exact hterm hc ι
    · rw [norm_zero]
      exact mul_nonneg (by positivity) (hsz ι c)
  refine le_trans (le_of_eq (congrArg norm ?_)) hmain
  unfold weightForm
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun c _ => ?_
  by_cases hc : c ∈ D
  · rw [ite_eq_left hc, mul_sub, ntr_sub, hs₀, restr_apply]
    split_ifs with hc'
    · rfl
    · rw [show f c = 0 by rw [← hfo, restr_apply, ite_eq_right hc']]
      simp only [zero_mul]
  · rw [ite_eq_right hc, hfD c hc, zero_mul, zero_mul, zero_mul, sub_self]
    simp [ntr]

/-- **The lower bound of a component at a function on one cube** (Core, the proof of `prop:lumped-real`, the kernels (K5)): under the hypotheses of `norm_weightForm_sub_le_of_support` the form is at least `γ₀ Σ_b |f(b)|² - δ Σ_b ‖f(b)‖²`, for the lower bound `γ₀` of `Γ` at the background `Φ` and every bound `δ` of the constant there. -/
theorem weightForm_lower_of_support (h : A.Bg Sb Φ σ) (h' : A.Bg (bStarO S n) Φ σ) (hγr : 0 ≤ F.γr) (hSb : Sb ⊆ bStarO S n) (hcx : G.carrier ≤ G.complexified) (hε : 0 ≤ ε)
    {X : κc} {D : Set (LBond (TT))} {Y : Set (Site (SequenceAverages.N0 (TT)))} (hD : ∀ c ∈ D, comp c = X) (hY : Y ⊆ Yc X)
    (hΨa : ∀ ι, (A.outerω Sb ι).X ⊆ Yc X → Admissible A.hD F.RW (F.dom G γ (T := TT) n (hM := A.hM) (hR := A.hR)) (A.outerω Sb ι).X (Ψ ι))
    (hΨ : ∀ ι, (A.outerω Sb ι).X ⊆ Y → WalkMove A.hD F.RW hG (F.dom G γ (T := TT) n (hM := A.hM) (hR := A.hR)) (A.outerω Sb ι).X Φ (Ψ ι) ε) {ℓ₀ : ℝ} (h2 : ∀ c ∈ D, ∀ x ∉ Y, ℓ₀ < (TT).dF (cm c) x)
    {γ₀ δ : ℝ} (hγ₀ : 0 ≤ γ₀) (hco : ∀ μ ∈ realOn hG (ulpS S mw hmw hC (bStarO S n)), γ₀ * ∑ c, hs2 (μ c) ≤ formB (GB hG ΩD Φ σ (bStarO S n) μ) μ)
    (hsm : (2 * Real.exp (-(F.δI / 8 * (ℓ₀ - 2 * diamC (TT) F.RW))) + ε) * (countND F.RW * F.outerC (TT) CD) * (8 * (TT).toContSeq.c1 (1 / 2) (F.δI / 8)) ≤ δ)
    {f : LBond (TT) → Mat} (hf : ∀ c, f c ∈ G.lie) (hfD : ∀ c ∉ D, f c = 0) (hfo : restrBonds (A.outerSet Sb) f = f) :
    γ₀ * ∑ c, hs2 (f c) - δ * ∑ c, ‖f c‖ ^ 2 ≤ (A.weightForm Sb comp Yc Ψ f).re := by
  have hfc : ∀ c, f c ∈ G.lieC := fun c => (GaugeGroup.mem_lie_iff.1 (hf c)).1
  obtain ⟨a, ha⟩ := A.exists_isInnerMean h hγr hSb (f := f)
  obtain ⟨q, hq, hlow⟩ := A.outer_lower h h' hγr hSb hγ₀ hco hf hfo ha
  have hd := A.norm_weightForm_sub_le_of_support h h' hγr hSb hcx hε hD hY hΨa hΨ h2 hfc hfD hfo ha
  rw [hq] at hd
  have h4 := (Complex.abs_re_le_norm _).trans (hd.trans (mul_le_mul_of_nonneg_right hsm (sum_nonneg fun c _ => sq_nonneg _)))
  rw [Complex.sub_re, Complex.ofReal_re] at h4
  linarith only [(abs_le.1 h4).1, hlow]

end ActStep

end CoreLean.WalkFamilies

end
