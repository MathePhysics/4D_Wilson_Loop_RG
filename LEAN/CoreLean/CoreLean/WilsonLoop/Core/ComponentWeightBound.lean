module

public import CoreLean.WilsonLoop.Core.WalkKernels
public import CoreLean.WilsonLoop.Core.InnerBackground
public import CoreLean.WilsonLoop.Core.CutWalks

@[expose] public section

/-!
# The weights of the components

Core `lem:component-weight`(i), (iii). The weight of a component is the sum of the terms of the walks which stay in its neighbourhood, each at a quadruple
`Ψ_ι` of its own (that of the configuration `U_ι`). `ActStep.IsStayMove` is what is used of these quadruples: on the set of the walk, a chain of moves of
a small cost leads from the background to `Ψ_ι`.

* `ActStep.weightForm`: `Σ_𝒳 ⟨A_𝒳, 𝔨_𝒳 A_𝒳⟩` (`def:component-weight`(iv)).
* `ActStep.norm_weightForm_sub_le`: its distance from `⟨A, SA⟩` is at most `Cε Σ_b ‖A(b)‖²`, by the cut of the walks, the formula of Cauchy, and Schur's
  test: part (iii).
* `ActStep.outer_lower`: `⟨A, SA⟩ ≥ γ₀ Σ_b |A(b)|²`; `ActStep.weightForm_lower`: part (i).
-/

open Finset
open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages
  RetainedGauge RetainedUnit SequenceOperators CompressedInverse ConcretePairing RetainedSmallField
open CoreLean.WilsonLoop CoreLean.WilsonLoop.Cubes CoreLean.WilsonLoop.CubeGrid

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The sizes of the terms at a bond are summable. -/
theorem IsWalkFamily.summable_termSize {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R} {ΩD : Set (Tor (ellT S.L S.mT))}
    {hD : GridDirichlet S hM hR ΩD} {RW : ℕ} {G : GaugeGroup N} {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} {B δ : ℝ} {I : Type*}
    {ω : I → RWalk hD RW} {b : I → ℝ} {K : I → Quad S N → (LBond S → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond S → Matrix (Fin N) (Fin N) ℂ)}
    (h : IsWalkFamily G (dataKind S) (dataKind S) 𝔔 B 0 δ ω b K) (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) {θ : ℝ} (hθ : 0 ≤ θ) (f : LBond S → Mat)
    (c : LBond S) : Summable fun ι => termSize ω b θ f ι c := by
  refine Summable.of_nonneg_of_le (fun ι => termSize_nonneg h.b_nonneg ι c) (fun ι => ?_) ((h.tsum_bound_le hsep (cm c)).1.mul_right (∑ c', ‖f c'‖))
  unfold termSize
  split_ifs
  · refine mul_le_mul_of_nonneg_left (sum_le_sum fun c' _ => mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.2 ?_)) (h.b_nonneg ι)
    exact neg_nonpos.2 (mul_nonneg hθ ((S.dF_nonneg _ _).trans (dF_le_dist (ω ι) _ _)))
  · rw [zero_mul]

set_option hygiene false in
local notation "TT" => walkSeq S n mw hmw hC

namespace ActStep

variable {G : GaugeGroup N} {hG : G.LieInput} {rM : ℝ} {F : ActNums} {S : SeqDom} {n : ℕ} {hj : n + 1 ≤ S.k}
  {mw : ℕ} {hmw : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw} {γ CD : ℝ}
  {ΩD : Set (Tor (ellT S.L S.mT))} [Fact (S.IsWide ΩD)] (A : ActStep hG rM F hj hmw hC ΩD γ CD) (Sb : Set (Bd S n)) {κc : Type*} (comp : LBond (TT) → κc) (Yc : κc → Set (Site (SequenceAverages.N0 (TT))))

/-- **The quadruples of the weights** (`lem:component-weight`, "the quadruples along the move"): on the set `X(ω(ι))` of a walk which stays in the
neighbourhood of a component, a chain of moves of the cost `ε` leads from the background to `Ψ_ι`. At the background it consists of the move from `U_{n+1}`
to `e^{ia₀ℋ_ι}U_{n+1}` and of the gauge transformation `w_ι`. -/
def IsStayMove (Φ : Quad (TT) N) (Ψ : A.outerI Sb → Quad (TT) N) (ε : ℝ) : Prop :=
  ∀ ι X, (A.outerω Sb ι).X ⊆ Yc X → WalkMove A.hD F.RW hG (F.dom G γ (T := TT) n (hM := A.hM) (hR := A.hR)) (A.outerω Sb ι).X Φ (Ψ ι) ε

/-- **`Σ_𝒳 ⟨A_𝒳, 𝔨_𝒳 A_𝒳⟩`** (`def:component-weight`(iv)), for the quadruples `Ψ_ι`: the terms which stay read `A` on the bonds of the component. -/
def weightForm (Ψ : A.outerI Sb → Quad (TT) N) (f : LBond (TT) → Mat) : ℂ :=
  ∑ c, ntr (f c * ∑' ι, A.stayK Sb comp Yc (comp c) ι (Ψ ι) f c)

variable {Sb} {comp Yc} {Φ : Quad (TT) N} {Ψ : A.outerI Sb → Quad (TT) N} {ε : ℝ}

/-- **The change of the terms which stay** (`eq:uncut-background`). -/
theorem norm_stayK_sub_le {b : A.outerI Sb → ℝ} (hb : IsWalkFamily G (dataKind (TT)) (dataKind (TT)) (F.dom G γ (T := TT) n (hM := A.hM) (hR := A.hR))
      (F.outerC (TT) CD) 0 (F.δI / 2 / 2) (A.outerω Sb) b (A.outerK Sb)) (hcx : G.carrier ≤ G.complexified) (hε : 0 ≤ ε)
    (hΨ : A.IsStayMove Sb Yc Φ Ψ ε) (X : κc) (ι) (f : LBond (TT) → Mat) (c : LBond (TT)) :
    ‖A.stayK Sb comp Yc X ι (Ψ ι) f c - A.stayK Sb comp Yc X ι Φ f c‖ ≤ ε * termSize (A.outerω Sb) b (F.δI / 2 / 2) f ι c := by
  have hst : IsWalkFamily G (dataKind (TT)) (dataKind (TT)) (F.dom G γ (T := TT) n (hM := A.hM) (hR := A.hR)) (F.outerC (TT) CD) 0
      (F.δI / 2 / 2) (A.outerω Sb) b (A.stayK Sb comp Yc X) := (hb.restr_right_of _).restr_left _
  have h0 : 0 ≤ termSize (A.outerω Sb) b (F.δI / 2 / 2) f ι c := termSize_nonneg hb.b_nonneg ι c
  by_cases hX : (A.outerω Sb ι).X ⊆ Yc X
  · exact hst.norm_walkMove_sub_le A.hRM hcx ι (hΨ ι X hX) f c
  · have h1 : ∀ Φ' : Quad (TT) N, A.stayK Sb comp Yc X ι Φ' f c = 0 := fun Φ' => by
      show restrBonds {c | comp c = X} (A.outerK Sb ι Φ' (restrBonds (if (A.outerω Sb ι).X ⊆ Yc X then {c | comp c = X} else ∅) f)) c = 0
      have h2 : restrBonds (∅ : Set (LBond (TT))) f = 0 := funext fun c' => by rw [restr_apply]; exact ite_eq_right (Set.notMem_empty _)
      rw [ite_eq_right hX, h2, map_zero, map_zero]; rfl
    rw [h1, h1, sub_zero, norm_zero]
    exact mul_nonneg hε h0

theorem termSize_anti {b : A.outerI Sb → ℝ} (hb : ∀ ι, 0 ≤ b ι) {θ θ' : ℝ} (h : θ ≤ θ') (f : LBond (TT) → Mat) (ι) (c : LBond (TT)) :
    termSize (A.outerω Sb) b θ' f ι c ≤ termSize (A.outerω Sb) b θ f ι c := by
  unfold termSize
  split_ifs
  · refine mul_le_mul_of_nonneg_left (sum_le_sum fun c' _ => mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (norm_nonneg _)) (hb ι)
    exact neg_le_neg (mul_le_mul_of_nonneg_right h (((TT).dF_nonneg _ _).trans (dF_le_dist (A.outerω Sb ι) _ _)))
  · exact le_rfl

variable {σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n}

/-- **The weights of the components against the form `S`** (Core, `lem:component-weight`(iii)): the difference is at most `Cε Σ_b ‖A(b)‖²` with
the factor `e^{-δ_Γ(ℓ₀ - 2D_c)/8} + ε`: the cut walks are longer than `ℓ₀ - 2D_c`, and the terms which stay change by the move and the gauge. -/
theorem norm_weightForm_sub_le (h : A.Bg Sb Φ σ) (h' : A.Bg (bStarO S n) Φ σ) (hγr : 0 ≤ F.γr) (hSb : Sb ⊆ bStarO S n) (hcx : G.carrier ≤ G.complexified)
    (hε : 0 ≤ ε) (hΨ : A.IsStayMove Sb Yc Φ Ψ ε) {ℓ₀ : ℝ}
    (h1 : ∀ c ∈ A.outerSet Sb, ∀ c' ∈ A.outerSet Sb, comp c' ≠ comp c → ℓ₀ < (TT).dF (cm c) (cm c'))
    (h2 : ∀ c ∈ A.outerSet Sb, ∀ x ∉ Yc (comp c), ℓ₀ < (TT).dF (cm c) x) {f a : LBond (TT) → Mat} (hf : ∀ c, f c ∈ G.lieC)
    (hfo : restrBonds (A.outerSet Sb) f = f) (ha : IsInnerMean (ΩD := ΩD) hG Sb Φ σ f a) :
    ‖A.weightForm Sb comp Yc Ψ f - ∑ c, ntr (f c * (GB hG ΩD Φ σ (bStarO S n) f - GB hG ΩD Φ σ (bStarO S n) a) c)‖ ≤
      (Real.exp (-(F.δI / 8 * (ℓ₀ - 2 * diamC (TT) F.RW))) + ε) * (countND F.RW * F.outerC (TT) CD) *
        (8 * (TT).toContSeq.c1 (1 / 2) (F.δI / 8)) * ∑ c, ‖f c‖ ^ 2 := by
  have hI := F.δI_pos
  obtain ⟨b, hb⟩ := A.outer_family hγr hSb
  have hSf := A.outer_hasSum h h' hγr hSb hf hfo ha
  set s₀ := restrBonds (A.outerSet Sb) (GB hG ΩD Φ σ (bStarO S n) f - GB hG ΩD Φ σ (bStarO S n) a) with hs₀
  -- one term
  have hterm : ∀ ι c, ‖A.stayK Sb comp Yc (comp c) ι (Ψ ι) f c - A.outerK Sb ι Φ f c‖ ≤
      (Real.exp (-(F.δI / 8 * (ℓ₀ - 2 * diamC (TT) F.RW))) + ε) * termSize (A.outerω Sb) b (F.δI / 8) f ι c := fun ι c => by
    have hcut : ‖A.cutK Sb comp Yc (comp c) ι Φ f c‖ ≤
        Real.exp (-(F.δI / 8 * (ℓ₀ - 2 * diamC (TT) F.RW))) * termSize (A.outerω Sb) b (F.δI / 8) f ι c := by
      have hcf : IsWalkFamily G (dataKind (TT)) (dataKind (TT)) (F.dom G γ (T := TT) n (hM := A.hM) (hR := A.hR)) (F.outerC (TT) CD) 0
          (F.δI / 2 / 2) (A.outerω Sb) b (A.cutK Sb comp Yc (comp c)) := (hb.restr_right_of _).restr_left _
      have hadm : Admissible A.hD F.RW (F.dom G γ (T := TT) n (hM := A.hM) (hR := A.hR)) (A.outerω Sb ι).X Φ := h.good.1.mono (Set.subset_univ _)
      rcases A.cut_long comp Yc hγr hSb h1 h2 (comp c) ι with h0 | hl
      · rw [h0 Φ hadm]
        show ‖(0 : Mat)‖ ≤ _
        rw [norm_zero]
        exact mul_nonneg (Real.exp_pos _).le (termSize_nonneg hb.b_nonneg ι c)
      · refine (hcf.norm_apply_le A.hRM ι hadm f c).trans ?_
        rw [show F.δI / 2 / 2 = F.δI / 8 + F.δI / 8 by ring]
        exact termSize_le_of_long hb.b_nonneg (by linarith only [hI]) hl c
    have hst := (A.norm_stayK_sub_le (comp := comp) hb hcx hε hΨ (comp c) ι f c).trans
      (mul_le_mul_of_nonneg_left (A.termSize_anti hb.b_nonneg (show F.δI / 8 ≤ F.δI / 2 / 2 by linarith only [hI]) f ι c) hε)
    have e : A.stayK Sb comp Yc (comp c) ι (Ψ ι) f c - A.outerK Sb ι Φ f c =
        (A.stayK Sb comp Yc (comp c) ι (Ψ ι) f c - A.stayK Sb comp Yc (comp c) ι Φ f c) - A.cutK Sb comp Yc (comp c) ι Φ f c := by
      rw [← A.cutK_add_stayK comp Yc ι Φ f c]; abel
    rw [e, add_mul, add_comm]
    exact (norm_sub_le _ _).trans (add_le_add hst hcut)
  -- the sums
  have hsum : ∀ c, Summable fun ι => A.stayK Sb comp Yc (comp c) ι (Ψ ι) f c - A.outerK Sb ι Φ f c := fun c =>
    Summable.of_norm_bounded ((hb.summable_termSize A.hsep (by linarith only [hI]) f c).mul_left _) fun ι => hterm ι c
  have hs : ∀ c, HasSum (fun ι => A.stayK Sb comp Yc (comp c) ι (Ψ ι) f c - A.outerK Sb ι Φ f c)
      ((∑' ι, A.stayK Sb comp Yc (comp c) ι (Ψ ι) f c) - s₀ c) := fun c => by
    have h3 := Pi.hasSum.1 hSf c
    have h4 : Summable fun ι => A.stayK Sb comp Yc (comp c) ι (Ψ ι) f c := ((hsum c).add h3.summable).congr fun ι => (sub_add_cancel _ _)
    exact h4.hasSum.sub h3
  have hmain := hb.norm_pairing_le A.hRM A.hsep (by linarith only [hI]) (A.r1_of (by linarith only [hI]))
    (add_nonneg (Real.exp_pos _).le hε) (s := fun c => (∑' ι, A.stayK Sb comp Yc (comp c) ι (Ψ ι) f c) - s₀ c) hs hterm
  refine le_trans (le_of_eq (congrArg norm ?_)) hmain
  unfold weightForm
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun c _ => ?_
  rw [mul_sub, ntr_sub, hs₀, restr_apply]
  split_ifs with hc
  · rfl
  · rw [show f c = 0 by rw [← hfo, restr_apply, ite_eq_right hc]]
    simp only [zero_mul]

/-- **The form `S` is positive** (`lem:gaussian-splitting` with the lower bound `γ₀` of `Γ`): `⟨A, SA⟩ = ⟨A - a, Γ(A - a)⟩ ≥ γ₀ Σ_b |A(b)|²`. -/
theorem outer_lower (h : A.Bg Sb Φ σ) (h' : A.Bg (bStarO S n) Φ σ) (hγr : 0 ≤ F.γr) (hSb : Sb ⊆ bStarO S n) {γ₀ : ℝ} (hγ₀ : 0 ≤ γ₀)
    (hco : ∀ μ ∈ realOn hG (ulpS S mw hmw hC (bStarO S n)), γ₀ * ∑ c, hs2 (μ c) ≤ formB (GB hG ΩD Φ σ (bStarO S n) μ) μ)
    {f a : LBond (TT) → Mat} (hf : ∀ c, f c ∈ G.lie) (hfo : restrBonds (A.outerSet Sb) f = f) (ha : IsInnerMean (ΩD := ΩD) hG Sb Φ σ f a) :
    ∃ q : ℝ, ∑ c, ntr (f c * (GB hG ΩD Φ σ (bStarO S n) f - GB hG ΩD Φ σ (bStarO S n) a) c) = (q : ℂ) ∧ γ₀ * ∑ c, hs2 (f c) ≤ q := by
  have hai := ha.realOn A h h' hγr hSb hf
  obtain ⟨has, hal⟩ := (mem_realOn hG).1 hai
  have hdisj : ∀ c ∈ A.outerSet Sb, c ∉ ulpS S mw hmw hC Sb := by
    rintro c ⟨b, hb, hbc⟩ ⟨b', hb', hbc'⟩
    exact hb.2 (key_injective (by omega : n ≤ S.k) (show key S n b = key S n b' from hbc.trans hbc'.symm) ▸ hb')
  have hf0 : ∀ c ∉ A.outerSet Sb, f c = 0 := fun c hc => by rw [← hfo, restr_apply, ite_eq_right hc]
  have ha0 : ∀ c ∉ ulpS S mw hmw hC Sb, a c = 0 := fun c hc => by rw [← has, restr_apply, ite_eq_right hc]
  have hfa : f - a ∈ realOn hG (ulpS S mw hmw hC (bStarO S n)) := by
    refine Submodule.sub_mem _ ((mem_realOn hG).2 ⟨funext fun c => ?_, hf⟩) ((mem_realOn hG).2 ⟨funext fun c => ?_, hal⟩)
    · rw [restr_apply]
      split_ifs with hc
      · rfl
      · exact (hf0 c fun ⟨b, hb, hbc⟩ => hc ⟨b, hb.1, hbc⟩).symm
    · rw [restr_apply]
      split_ifs with hc
      · rfl
      · exact (ha0 c fun ⟨b, hb, hbc⟩ => hc ⟨b, hSb hb, hbc⟩).symm
  have hin : ∀ c ∈ ulpS S mw hmw hC Sb, GB hG ΩD Φ σ (bStarO S n) (f - a) c = 0 := fun c hc => by
    have h3 := congrFun ha.eq c
    rw [restr_apply, ite_eq_left hc, hfo, A.gamma_restr h h' hSb ha.mem ha0 hc] at h3
    rw [map_sub, Pi.sub_apply, h3, sub_self]
  have hGl : ∀ c, GB hG ΩD Φ σ (bStarO S n) (f - a) c ∈ G.lie := h'.real _ hfa
  refine ⟨formB f (GB hG ΩD Φ σ (bStarO S n) (f - a)), ?_, ?_⟩
  · rw [← map_sub]
    exact sum_ntr_eq_formB hf hGl
  · have h4 : formB f (GB hG ΩD Φ σ (bStarO S n) (f - a)) = formB (GB hG ΩD Φ σ (bStarO S n) (f - a)) (f - a) := by
      rw [formB_symm (GB hG ΩD Φ σ (bStarO S n) (f - a))]
      unfold formB
      refine sum_congr rfl fun c _ => ?_
      by_cases hc : c ∈ ulpS S mw hmw hC Sb
      · rw [hin c hc, mul_zero, mul_zero]
      · rw [Pi.sub_apply, ha0 c hc, sub_zero]
    rw [h4]
    refine le_trans (mul_le_mul_of_nonneg_left (sum_le_sum fun c _ => ?_) hγ₀) (hco _ hfa)
    by_cases hc : c ∈ A.outerSet Sb
    · rw [Pi.sub_apply, ha0 c (hdisj c hc), sub_zero]
    · rw [hf0 c hc]
      refine le_trans (le_of_eq ?_) (hs2_nonneg _)
      unfold hs2; rw [mul_zero]; simp [ntr]

/-- **The weights of the components are positive** (Core, `lem:component-weight`(i)): if the bound `Cε` of `norm_weightForm_sub_le` satisfies
`N·Cε ≤ ½γ₀`, then `re Σ_𝒳 ⟨A_𝒳, 𝔨_𝒳 A_𝒳⟩ ≥ ½γ₀ Σ_b |A(b)|²` for the functions with values in `𝔤`; for a function on the bonds of one component this
is the statement for its weight. -/
theorem weightForm_lower (h : A.Bg Sb Φ σ) (h' : A.Bg (bStarO S n) Φ σ) (hγr : 0 ≤ F.γr) (hSb : Sb ⊆ bStarO S n) (hcx : G.carrier ≤ G.complexified)
    (hε : 0 ≤ ε) (hΨ : A.IsStayMove Sb Yc Φ Ψ ε) {ℓ₀ : ℝ}
    (h1 : ∀ c ∈ A.outerSet Sb, ∀ c' ∈ A.outerSet Sb, comp c' ≠ comp c → ℓ₀ < (TT).dF (cm c) (cm c'))
    (h2 : ∀ c ∈ A.outerSet Sb, ∀ x ∉ Yc (comp c), ℓ₀ < (TT).dF (cm c) x) {γ₀ : ℝ} (hγ₀ : 0 ≤ γ₀)
    (hco : ∀ μ ∈ realOn hG (ulpS S mw hmw hC (bStarO S n)), γ₀ * ∑ c, hs2 (μ c) ≤ formB (GB hG ΩD Φ σ (bStarO S n) μ) μ)
    (hsm : N * ((Real.exp (-(F.δI / 8 * (ℓ₀ - 2 * diamC (TT) F.RW))) + ε) * (countND F.RW * F.outerC (TT) CD) *
        (8 * (TT).toContSeq.c1 (1 / 2) (F.δI / 8))) ≤ 1 / 2 * γ₀) {f : LBond (TT) → Mat} (hf : ∀ c, f c ∈ G.lie)
    (hfo : restrBonds (A.outerSet Sb) f = f) : 1 / 2 * γ₀ * ∑ c, hs2 (f c) ≤ (A.weightForm Sb comp Yc Ψ f).re := by
  have hfc : ∀ c, f c ∈ G.lieC := fun c => (GaugeGroup.mem_lie_iff.1 (hf c)).1
  obtain ⟨a, ha⟩ := A.exists_isInnerMean h hγr hSb (f := f)
  obtain ⟨q, hq, hlow⟩ := A.outer_lower h h' hγr hSb hγ₀ hco hf hfo ha
  have hd := A.norm_weightForm_sub_le (comp := comp) h h' hγr hSb hcx hε hΨ h1 h2 hfc hfo ha
  rw [hq] at hd
  set C := (Real.exp (-(F.δI / 8 * (ℓ₀ - 2 * diamC (TT) F.RW))) + ε) * (countND F.RW * F.outerC (TT) CD) *
        (8 * (TT).toContSeq.c1 (1 / 2) (F.δI / 8))
  have h0 : 0 ≤ ∑ c, hs2 (f c) := sum_nonneg fun c _ => hs2_nonneg _
  have hB : 0 ≤ F.outerC (TT) CD := majorant_nonneg (A.outer_family hγr hSb).choose_spec
  have hND : 0 ≤ countND F.RW := by unfold countND; positivity
  have hC0 : 0 ≤ C := by
    have := (c1_pos (TT) (α := 1 / 2) (δ := F.δI / 8) (by norm_num) (by linarith only [F.δI_pos])).le
    positivity
  have h3 : C * ∑ c, ‖f c‖ ^ 2 ≤ 1 / 2 * γ₀ * ∑ c, hs2 (f c) := by
    refine (mul_le_mul_of_nonneg_left (sum_le_sum fun c _ => norm_sq_le_hs2 (f c)) hC0).trans ?_
    rw [← mul_sum, ← mul_assoc, mul_comm C]
    exact mul_le_mul_of_nonneg_right hsm h0
  have h4 := (Complex.abs_re_le_norm _).trans (hd.trans h3)
  rw [Complex.sub_re, Complex.ofReal_re] at h4
  linarith only [(abs_le.1 h4).1, hlow]

end ActStep

end CoreLean.WalkFamilies

end
