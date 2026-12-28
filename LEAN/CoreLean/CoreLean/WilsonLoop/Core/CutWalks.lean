module

public import CoreLean.StepActRep
public import CoreLean.WilsonLoop.Core.BoundaryGeometry
public import CoreLean.WilsonLoop.Core.MeanBounds
public import CoreLean.WilsonLoop.Core.TailData
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Topology.LocallyConstant.Algebra

@[expose] public section

/-!
# The cut walks of the outer weight

Core `lem:component-cut`: the form `S = Γ_oo - Γ_oi C^{(n)}(Λ) Γ_io` of the outer field (`eq:outer-form`) is one family of walk terms, and the part of
the form which the weights of the components do not contain, the terms of the walks which join two components or leave the neighbourhood of a component,
is a sum of small local potentials.

* `IsWalkFamily.restr_right_of`: a family after restrictions which depend on the index.
* `ActStep.outerK`, `ActStep.outer_family`, `ActStep.outer_hasSum`: the family of `S` and its sum at the background.
* `ActStep.cutK`, `ActStep.stayK`: for a component, the cut terms and the terms of the walks which stay in its neighbourhood.
* `ActStep.cutPot`: the potentials `𝐍^c(Y; A)` (`eq:component-cut`); `ActStep.sum_cutPot`: `eq:component-cut-identity`;
  `ActStep.cutPot_gauge`, `ActStep.cutPot_analyticAt`: (i); `ActStep.norm_cutPot_le`: (iii).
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

/-- **A family of data after restrictions to sets of bonds which depend on the index.** -/
theorem IsWalkFamily.restr_right_of {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R} {ΩD : Set (Tor (ellT S.L S.mT))}
    {hD : GridDirichlet S hM hR ΩD} {RW : ℕ} {G : GaugeGroup N} {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} {B δ : ℝ} {p : ℤ}
    {I : Type*} {ω : I → RWalk hD RW} {b : I → ℝ} {K : I → Quad S N → (LBond S → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond S → Matrix (Fin N) (Fin N) ℂ)}
    (h : IsWalkFamily G (dataKind S) (dataKind S) 𝔔 B p δ ω b K) (R : I → Set (LBond S)) :
    IsWalkFamily G (dataKind S) (dataKind S) 𝔔 B p δ ω b fun ι Φ => (K ι Φ).comp (restrBonds (R ι)) where
  b_nonneg := h.b_nonneg
  reads_last ι := (h.restr_right (R ι)).reads_last ι
  vanishes_first ι := (h.restr_right (R ι)).vanishes_first ι
  bound ι := (h.restr_right (R ι)).bound ι
  local_quad ι := (h.restr_right (R ι)).local_quad ι
  holo ι U v _ _ _ φ := (h.restr_right (R ι)).holo ι U v φ
  covariant ι := (h.restr_right (R ι)).covariant ι
  majorant := h.majorant

set_option hygiene false in
local notation "TT" => walkSeq S n mw hmw hC

namespace ActStep

variable {G : GaugeGroup N} {hG : G.LieInput} {rM : ℝ} {F : ActNums} {S : SeqDom} {n : ℕ} {hj : n + 1 ≤ S.k}
  {mw : ℕ} {hmw : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw} {γ CD : ℝ}
  {ΩD : Set (Tor (ellT S.L S.mT))} [Fact (S.IsWide ΩD)] (A : ActStep hG rM F hj hmw hC ΩD γ CD) (Sb : Set (Bd S n))

/-- The outer bonds, on the layers. -/
@[reducible] def outerSet (_ : ActStep hG rM F hj hmw hC ΩD γ CD) : Set (LBond (TT)) := ulpS S mw hmw hC (bStarO S n \ Sb)

/-- The indices of the terms of the form `S` of the outer field. (Not an `abbrev`: the kernel hint of an `abbrev` makes Lean unfold the sum before it compares
the arguments, which is expensive at the sequence of a step.) -/
@[reducible] def outerI := A.IΓ (bStarO S n) ⊕ ProdIdx (A.ωΓ (bStarO S n)) (A.meanω Sb)

/-- The walks of the form `S` of the outer field: those of `Γ`, and the composed walks of `Γ_oi C Γ_io`. -/
@[reducible] def outerω : A.outerI Sb → RWalk A.hD F.RW := Sum.elim (A.ωΓ (bStarO S n)) (A.gammaTailω Sb)

/-- **The terms `S_ι` of the form of the outer field** (`def:component-weight`(i)): the terms of `Γ_oo` and the negatives of the products of a term of
`Γ_oi`, a term of `C^{(n)}(Λ)`, and a term of `Γ_io`. -/
def outerK : A.outerI Sb → Quad (TT) N → (LBond (TT) → Mat) →L[ℂ] (LBond (TT) → Mat) := Sum.elim (fun ι Φ => (restrBonds (A.outerSet Sb)).comp ((A.KΓ (bStarO S n) ι Φ).comp (restrBonds (A.outerSet Sb))))
  fun x Φ => (-1 : ℂ) • prodK (ω := A.ωΓ (bStarO S n)) (ω' := A.meanω Sb)
    (fun ι Φ => (restrBonds (A.outerSet Sb)).comp (A.KΓ (bStarO S n) ι Φ)) (A.meanK Sb) x Φ

/-- The constant `C_S` of the family. -/
def _root_.CoreLean.WalkFamilies.ActNums.outerC (F : ActNums) (T : SeqDom) (CD : ℝ) : ℝ := F.CU + CD + F.gammaTailC T CD

variable {Sb}

/-- **The family of `S`**. -/
theorem outer_family (hγr : 0 ≤ F.γr) (hSb : Sb ⊆ bStarO S n) :
    ∃ b, IsWalkFamily G (dataKind (TT)) (dataKind (TT)) (F.dom G γ (T := TT) n (hM := A.hM) (hR := A.hR)) (F.outerC (TT) CD) 0
      (F.δI / 2 / 2) (A.outerω Sb) b (A.outerK Sb) := by
  have hbn := dataKind_isBlockNorm (N := N) (TT) A.hRM
  have hδ : 0 < F.δI / 2 := by linarith only [F.δI_pos]
  obtain ⟨b₀, h0⟩ := A.famΓ (Sb := bStarO S n) subset_rfl
  obtain ⟨b₁, h1⟩ := A.gamma_family (Sb := bStarO S n \ Sb)
  obtain ⟨b₂, h2⟩ := A.mean_family hγr hSb (A.r1_of (by linarith only [F.δI_pos]))
  have h3 := (prod_family A.hsep h1 h2 hbn hbn hδ (A.r1_of (by linarith only [F.δI_pos])) (by
    rw [Int.cast_zero, abs_zero, mul_zero, zero_mul]; exact mul_nonneg hδ.le (Nat.cast_nonneg _))).coef hbn dataKind_isSeminormKind
    (fun _ => (-1 : ℂ)) fun _ => by rw [norm_neg, norm_one]
  have h4 := ((h0.restr_right (A.outerSet Sb)).restr_left (A.outerSet Sb)).mono_rate hbn.nonneg
    (show F.δI / 2 / 2 ≤ F.δI by linarith only [F.δI_pos])
  exact ⟨_, h4.sum (h3.recast (by unfold ActNums.gammaTailC; rw [Int.natAbs_zero, pow_zero, mul_one]) (add_zero 0) (fun _ => rfl) fun _ _ => rfl)⟩

/-- **The form at the background**: `Sf = 1_out Γ(f - a)` for an outer field `f` with the mean `a`. -/
theorem outer_hasSum {Φ : Quad (TT) N} {σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n} (h : A.Bg Sb Φ σ) (h' : A.Bg (bStarO S n) Φ σ)
    (hγr : 0 ≤ F.γr) (hSb : Sb ⊆ bStarO S n) {f a : LBond (TT) → Mat} (hf : ∀ c, f c ∈ G.lieC) (hfo : restrBonds (A.outerSet Sb) f = f)
    (ha : IsInnerMean (ΩD := ΩD) hG Sb Φ σ f a) :
    HasSum (fun ι => A.outerK Sb ι Φ f) (restrBonds (A.outerSet Sb) (GB hG ΩD Φ σ (bStarO S n) f - GB hG ΩD Φ σ (bStarO S n) a)) := by
  have hδ : 0 < F.δI / 2 := by linarith only [F.δI_pos]
  have hbn := dataKind_isBlockNorm (N := N) (TT) A.hRM
  obtain ⟨Kr, hK1, hK2⟩ := A.exists_gamma h' subset_rfl
  obtain ⟨b₁, h1⟩ := A.gamma_family (Sb := bStarO S n \ Sb)
  have hr1 := A.r1_of (α := 1 / 4) (δ := F.δI) (by linarith only [F.δI_pos])
  obtain ⟨b₂, h2⟩ := A.mean_family hγr hSb hr1
  have hsum : Summable fun ι => A.meanK Sb ι Φ :=
    (coef_summable (cf := fun _ => 1) (κp := 0) A.hsep hδ h2 (fun ι y y' => by
      exact norm_one_le_exp hδ _ y y') fun ι _ => h.good.1.mono (Set.subset_univ _)).congr fun ι => one_smul ℂ _
  have hexp := prod_expansion A.hsep h1 h2 hbn hbn hbn hδ (A.r1_of (by linarith only [F.δI_pos])) (by
      rw [Int.cast_zero, abs_zero, mul_zero, zero_mul]; exact mul_nonneg hδ.le (Nat.cast_nonneg _)) Φ
    ((restrBonds (A.outerSet Sb)).comp Kr) (∑' ι, A.meanK Sb ι Φ) h.good.1
    (fun g => (restrBonds (A.outerSet Sb)).hasSum (hK1 g)) (isWalkExpansion_tsum hsum) f
  have e : (∑' ι, A.meanK Sb ι Φ) f = a := (isWalkExpansion_tsum hsum f).unique (ha.hasSum A h h' hγr hSb hr1 hf)
  have h3 : HasSum (fun ι => (restrBonds (A.outerSet Sb)) (A.KΓ (bStarO S n) ι Φ (restrBonds (A.outerSet Sb) f)))
      (restrBonds (A.outerSet Sb) (GB hG ΩD Φ σ (bStarO S n) f)) := by
    have := (restrBonds (A.outerSet Sb)).hasSum (hK1 f)
    rw [hK2 f hf] at this
    rw [hfo]; exact this
  have h4 : HasSum (fun x => (-1 : ℂ) • prodK (ω := A.ωΓ (bStarO S n)) (ω' := A.meanω Sb) (fun ι Φ => (restrBonds (A.outerSet Sb)).comp (A.KΓ (bStarO S n) ι Φ)) (A.meanK Sb) x Φ f)
      ((-1 : ℂ) • restrBonds (A.outerSet Sb) (GB hG ΩD Φ σ (bStarO S n) a)) := by
    have := hexp.const_smul (-1 : ℂ)
    have e2 : ((restrBonds (A.outerSet Sb)).comp Kr).comp (∑' ι, A.meanK Sb ι Φ) f = restrBonds (A.outerSet Sb) (GB hG ΩD Φ σ (bStarO S n) a) := by
      show restrBonds _ (Kr ((∑' ι, A.meanK Sb ι Φ) f)) = _
      rw [e, hK2 _ ha.mem]
    rw [e2] at this
    exact this
  have h5 := HasSum.sum (f := fun ι => A.outerK Sb ι Φ f) h3 h4
  have e3 : restrBonds (A.outerSet Sb) (GB hG ΩD Φ σ (bStarO S n) f - GB hG ΩD Φ σ (bStarO S n) a) =
      restrBonds (A.outerSet Sb) (GB hG ΩD Φ σ (bStarO S n) f) + (-1 : ℂ) • restrBonds (A.outerSet Sb) (GB hG ΩD Φ σ (bStarO S n) a) := by
    rw [map_sub, neg_one_smul, sub_eq_add_neg]
  rw [e3]
  exact h5

/-! ### The cut terms of a component -/

variable {κc : Type*} (comp : LBond (TT) → κc) (Yc : κc → Set (Site (SequenceAverages.N0 (TT))))

variable (Sb) in
/-- **The cut terms of a component `𝒳`** (`lem:component-cut`): the output on the bonds of `𝒳`, the input on the bonds of the other components if the walk
stays in the neighbourhood `Yc 𝒳` (`s^𝒳_ι = 1`), and on all bonds otherwise. -/
def cutK (X : κc) (ι : A.outerI Sb) (Φ : Quad (TT) N) : (LBond (TT) → Mat) →L[ℂ] (LBond (TT) → Mat) :=
  (restrBonds {c | comp c = X}).comp ((A.outerK Sb ι Φ).comp (restrBonds (if (A.outerω Sb ι).X ⊆ Yc X then {c | comp c ≠ X} else Set.univ)))

variable (Sb) in
/-- **The terms of the walks which stay** in the neighbourhood of the component, between its bonds. -/
def stayK (X : κc) (ι : A.outerI Sb) (Φ : Quad (TT) N) : (LBond (TT) → Mat) →L[ℂ] (LBond (TT) → Mat) :=
  (restrBonds {c | comp c = X}).comp ((A.outerK Sb ι Φ).comp (restrBonds (if (A.outerω Sb ι).X ⊆ Yc X then {c | comp c = X} else ∅)))

theorem cut_family (hγr : 0 ≤ F.γr) (hSb : Sb ⊆ bStarO S n) (X : κc) :
    ∃ b, IsWalkFamily G (dataKind (TT)) (dataKind (TT)) (F.dom G γ (T := TT) n (hM := A.hM) (hR := A.hR)) (F.outerC (TT) CD) 0
      (F.δI / 2 / 2) (A.outerω Sb) b (A.cutK Sb comp Yc X) := by
  obtain ⟨b, hb⟩ := A.outer_family hγr hSb
  exact ⟨b, (hb.restr_right_of _).restr_left _⟩

theorem stay_family (hγr : 0 ≤ F.γr) (hSb : Sb ⊆ bStarO S n) (X : κc) :
    ∃ b, IsWalkFamily G (dataKind (TT)) (dataKind (TT)) (F.dom G γ (T := TT) n (hM := A.hM) (hR := A.hR)) (F.outerC (TT) CD) 0
      (F.δI / 2 / 2) (A.outerω Sb) b (A.stayK Sb comp Yc X) := by
  obtain ⟨b, hb⟩ := A.outer_family hγr hSb
  exact ⟨b, (hb.restr_right_of _).restr_left _⟩

/-- At the bonds of a component the cut terms and the terms which stay are the terms of `S`. -/
theorem cutK_add_stayK (ι) (Φ : Quad (TT) N) (f : LBond (TT) → Mat) (c : LBond (TT)) :
    A.cutK Sb comp Yc (comp c) ι Φ f c + A.stayK Sb comp Yc (comp c) ι Φ f c = A.outerK Sb ι Φ f c := by
  show restrBonds {c' | comp c' = comp c} (A.outerK Sb ι Φ _) c + restrBonds {c' | comp c' = comp c} (A.outerK Sb ι Φ _) c = _
  have hc : c ∈ {c' | comp c' = comp c} := rfl
  rw [restr_apply, restr_apply, ite_eq_left hc, ite_eq_left hc, ← Pi.add_apply, ← map_add]
  refine congrFun (congrArg _ (funext fun c' => ?_)) c
  refine (congrArg₂ (· + ·) (restr_apply (S := TT) _ f c') (restr_apply (S := TT) _ f c')).trans ?_
  by_cases h1 : (A.outerω Sb ι).X ⊆ Yc (comp c)
  · rw [ite_eq_left h1, ite_eq_left h1]
    by_cases h2 : comp c' = comp c <;> simp [h2]
  · rw [ite_eq_right h1, ite_eq_right h1]
    simp

/-- The terms of `S` read the data on the outer bonds, and they vanish off these bonds. -/
theorem outerK_restr (ι) (Φ : Quad (TT) N) (f : LBond (TT) → Mat) : A.outerK Sb ι Φ (restrBonds (A.outerSet Sb) f) = A.outerK Sb ι Φ f := by
  rcases ι with ι | x
  · show restrBonds _ (A.KΓ (bStarO S n) ι Φ (restrBonds _ (restrBonds _ f))) = restrBonds _ (A.KΓ (bStarO S n) ι Φ (restrBonds _ f))
    rw [restr_twice]
  · show (-1 : ℂ) • restrBonds _ (A.KΓ (bStarO S n) x.1.1 Φ (A.meanK Sb x.1.2 Φ (restrBonds _ f))) = _
    rw [A.meanK_restr]; rfl

theorem outerK_off (ι) (Φ : Quad (TT) N) (f : LBond (TT) → Mat) {c : LBond (TT)} (hc : c ∉ A.outerSet Sb) : A.outerK Sb ι Φ f c = 0 := by
  rcases ι with ι | x
  · show restrBonds (A.outerSet Sb) _ c = 0
    rw [restr_apply, ite_eq_right hc]
  · show (-1 : ℂ) • restrBonds (A.outerSet Sb) _ c = 0
    rw [restr_apply, ite_eq_right hc, smul_zero]

/-- **The cut walks are long** (`lem:component-cut`(iii)): if the bonds of two components, and a bond of a component and a point outside of its
neighbourhood, have a weighted distance of more than `ℓ₀`, then a term which does not vanish has a walk of the length `ℓ₀ - 2D_c`. -/
theorem cut_long (hγr : 0 ≤ F.γr) (hSb : Sb ⊆ bStarO S n) {ℓ₀ : ℝ}
    (h1 : ∀ c ∈ A.outerSet Sb, ∀ c' ∈ A.outerSet Sb, comp c' ≠ comp c → ℓ₀ < (TT).dF (cm c) (cm c'))
    (h2 : ∀ c ∈ A.outerSet Sb, ∀ x ∉ Yc (comp c), ℓ₀ < (TT).dF (cm c) x) (X : κc) (ι) :
    (∀ Φ, Admissible A.hD F.RW (F.dom G γ (T := TT) n (hM := A.hM) (hR := A.hR)) (A.outerω Sb ι).X Φ → A.cutK Sb comp Yc X ι Φ = 0) ∨
      ∀ y y', ℓ₀ - 2 * diamC (TT) F.RW ≤ (A.outerω Sb ι).dist y y' := by
  obtain ⟨b, hb⟩ := A.outer_family hγr hSb
  set ω := A.outerω Sb ι with hω
  have hpos : 0 < ω.cubes.length := List.length_pos_iff.2 ω.ne
  have hfirst : ω.first = ω.cubes[0] := List.head_eq_getElem ω.ne
  have hlast : ω.last = ω.cubes[ω.cubes.length - 1] := List.getLast_eq_getElem ω.ne
  by_cases hc : ∃ c ∈ A.outerSet Sb, comp c = X ∧ cm c ∈ enl ω.first.1 (ω.first.2 + 4)
  swap
  · refine Or.inl fun Φ hΦ => ContinuousLinearMap.ext fun f => funext fun c => ?_
    show restrBonds {c | comp c = X} (A.outerK Sb ι Φ _) c = 0
    rw [restr_apply]
    by_cases hcX : c ∈ {c | comp c = X}
    · rw [ite_eq_left hcX]
      by_cases hco : c ∈ A.outerSet Sb
      · have h4 := hb.vanishes_first ι Φ hΦ (restrBonds (if (A.outerω Sb ι).X ⊆ Yc X then {c | comp c ≠ X} else Set.univ) f) (layerInitialCenter c)
          (by rw [layerInitialCenter_val (TT) A.hRM c]; exact fun h => hc ⟨c, hco, hcX, h⟩)
        exact norm_le_zero_iff.1 ((le_dataKind_blk (TT) Φ.U _ rfl).trans h4.le)
      · exact A.outerK_off ι Φ _ hco
    · exact ite_eq_right hcX
  obtain ⟨c, hco, hcX, hcf⟩ := hc
  have hz₀ : cm c ∈ enl (ω.cubes[0]).1 ((ω.cubes[0]).2 + 9) := by rw [← hfirst]; exact tcube_mono (TT) _ _ (by omega) hcf
  by_cases hX : ω.X ⊆ Yc X
  swap
  · obtain ⟨x, hx, hxY⟩ := Set.not_subset.1 hX
    obtain ⟨cb, hcb, hxcb⟩ := Set.mem_iUnion₂.1 hx
    obtain ⟨l, hl, rfl⟩ := List.getElem_of_mem hcb
    exact Or.inr fun y y' => RWalk.sub_dist_of_cubes A.hsep ω (Nat.zero_le l) hl hz₀ hxcb (h2 c hco x (hcX ▸ hxY)) y y'
  by_cases hc' : ∃ c' ∈ A.outerSet Sb, comp c' ≠ X ∧ cm c' ∈ enl ω.last.1 (ω.last.2 + 4)
  · obtain ⟨c', hco', hcX', hcl⟩ := hc'
    refine Or.inr fun y y' => RWalk.sub_dist_of_cubes A.hsep ω (Nat.zero_le (ω.cubes.length - 1)) (by omega) hz₀ ?_ (h1 c hco c' hco' (hcX ▸ hcX')) y y'
    rw [← hlast]; exact tcube_mono (TT) _ _ (by omega) hcl
  · refine Or.inl fun Φ hΦ => ContinuousLinearMap.ext fun f => ?_
    show restrBonds {c | comp c = X} (A.outerK Sb ι Φ (restrBonds (if ω.X ⊆ Yc X then {c | comp c ≠ X} else Set.univ) f)) = 0
    rw [ite_eq_left hX, ← A.outerK_restr, hb.reads_last ι Φ hΦ]
    have h0 : (dataKind (N := N) (TT)).rest (enl ω.last.1 (ω.last.2 + 4)) (restrBonds (A.outerSet Sb) (restrBonds {c | comp c ≠ X} f)) = 0 := funext fun c' => by
      show (if cm c' ∈ _ then restrBonds (A.outerSet Sb) (restrBonds {c | comp c ≠ X} f) c' else 0) = 0
      rw [restr_apply, restr_apply]
      split_ifs with h3 h4 h5
      · exact absurd ⟨c', h4, h5, h3⟩ hc'
      all_goals rfl
    refine (congrArg (fun g => restrBonds {c | comp c = X} (A.outerK Sb ι Φ g)) h0).trans ?_
    beta_reduce
    rw [map_zero, map_zero]

/-! ### The potentials -/

variable (Sb) in
/-- The data at a union `Y` of cubes whose pairing with the outer field is the potential `𝐍^c(Y)`. -/
def cutData (Φ : Quad (TT) N) (f : LBond (TT) → Mat) (Y : Finset A.cubes.Idx) (c : LBond (TT)) : Mat :=
  (1 / 2 : ℂ) • walkPot A.cubes (S.L ^ n) (A.outerω Sb) (A.cutK Sb comp Yc (comp c)) Y Φ f c

variable (Sb) in
/-- **The potentials `𝐍^c(Y; A)`** (Core, `eq:component-cut`): `-½` times the pairings of the outer field with the cut terms of the walks whose cubes have
the union `Y`. -/
def cutPot (Y : Finset A.cubes.Idx) (Φ : Quad (TT) N) (f : LBond (TT) → Mat) : ℂ := linPair f (A.cutData Sb comp Yc Φ f) Y

section Parts

variable {Φ : Quad (TT) N} {f : LBond (TT) → Matrix (Fin N) (Fin N) ℂ} (hγr : 0 ≤ F.γr) (hSb : Sb ⊆ bStarO S n) {Y : Finset A.cubes.Idx}

include hγr hSb

/-- **(i), the locality**: the potential reads the pair and the function in the part of `Y` in the zone of the walks. -/
theorem cutPot_congr {Φ' : Quad (TT) N} {f' : LBond (TT) → Mat} (hΦ : A.AdmOn Y Φ) (hE : Φ.EqOn Φ' (cubeSet A.cubes Y ∩ walkZone A.hD F.RW))
    (hf : ∀ c, cm c ∈ cubeSet A.cubes Y ∩ walkZone A.hD F.RW → f c = f' c) : A.cutPot Sb comp Yc Y Φ f = A.cutPot Sb comp Yc Y Φ' f' := by
  have hδ : 0 < F.δI / 2 / 2 := by linarith only [F.δI_pos]
  refine congrArg Neg.neg (sum_congr rfl fun c _ => ?_)
  obtain ⟨b, hb⟩ := A.cut_family comp Yc hγr hSb (comp c)
  by_cases hc : cm c ∈ cubeSet A.cubes Y ∩ walkZone A.hD F.RW
  · have h1 := congrFun (walkPot_congr (ρ := S.L ^ n) hb hΦ hE hf) c
    exact congrArg₂ (fun X Z : Mat => ntr (X * (1 / 2 : ℂ) • Z)) (hf c hc) h1
  · have h1 : A.cutData Sb comp Yc Φ f Y c = 0 := by
      unfold cutData; rw [walkPot_eq_zero hb A.hRM A.hsep hδ hΦ f hc, smul_zero]
    have h2 : A.cutData Sb comp Yc Φ' f' Y c = 0 := by
      have h3 := congrFun (walkPot_congr (ρ := S.L ^ n) hb hΦ hE hf) c
      unfold cutData at h1 ⊢; rw [← h3]; exact h1
    rw [h1, h2, mul_zero, mul_zero]

/-- **(i), the invariance** under complex gauge transformations. -/
theorem cutPot_gauge (hΦ : A.AdmOn Y Φ) (u : Site (SequenceAverages.N0 (TT)) → (Matrix (Fin N) (Fin N) ℂ)ˣ) (hu : ∀ x, u x ∈ G.complexified)
    (hΦu : A.AdmOn Y (Φ.gauge u)) : A.cutPot Sb comp Yc Y (Φ.gauge u) (fun c => Ad (u (cm c)) (f c)) = A.cutPot Sb comp Yc Y Φ f :=
  linPair_gauge u fun c => by
    obtain ⟨b, hb⟩ := A.cut_family comp Yc hγr hSb (comp c)
    unfold cutData
    rw [walkPot_gauge hb A.hRM A.hsep (by linarith only [F.δI_pos]) hΦ u hu hΦu f c, Ad_smul]

theorem cutData_isPlaced (hΦ : A.AdmOn Y Φ) : IsPlaced (A.cutData Sb comp Yc Φ f) Y := fun Y' hY' c hc => by
  obtain ⟨b, hb⟩ := A.cut_family comp Yc hγr hSb (comp c)
  have hc' : walkPot A.cubes (S.L ^ n) (A.outerω Sb) (A.cutK Sb comp Yc (comp c)) Y' Φ f c ≠ 0 := fun h => hc (by unfold cutData; rw [h, smul_zero])
  exact ⟨not_not.1 fun h => hc' (congrFun (walkPot_of_not_isConn h Φ f) c), not_not.1 fun h => hc' (walkPot_eq_zero hb A.hRM A.hsep
    (by linarith only [F.δI_pos]) (hΦ.mono (A.cubeSet_mono hY')) f fun h' => h h'.1)⟩

/-- **(iii)** (Core, `eq:component-cut-bound`), with the constants of the families: the small factor `e^{-δ_Γ(ℓ₀ - 2D_c)/16}` is that of the length of
the cut walks. -/
theorem norm_cutPot_le {ℓ₀ κ : ℝ} (h1 : ∀ c ∈ A.outerSet Sb, ∀ c' ∈ A.outerSet Sb, comp c' ≠ comp c → ℓ₀ < (TT).dF (cm c) (cm c'))
    (h2 : ∀ c ∈ A.outerSet Sb, ∀ x ∉ Yc (comp c), ℓ₀ < (TT).dF (cm c) x) (hκ : 0 ≤ κ)
    (hκM : 2 ^ 17 * (3 * (κ + 1)) ≤ F.δI * (S.L : ℝ) ^ S.mM) (hΦ : A.AdmOn Y Φ) (hfo : ∀ c ∉ A.outerSet Sb, f c = 0) {t : ℝ} (ht0 : 0 ≤ t)
    (ht : ∀ c, cm c ∈ cubeSet A.cubes Y → ‖f c‖ ≤ t) :
    ‖A.cutPot Sb comp Yc Y Φ f‖ ≤ 2 ^ 9 * (8 * ((S.L : ℝ) ^ S.mM) ^ 4) * (countND F.RW * F.outerC (TT) CD *
      (TT).toContSeq.c1 (1 / 2) (F.δI / 4) * Real.exp (45 * (κ + 1)) * Real.exp (-(F.δI / 16 * (ℓ₀ - 2 * diamC (TT) F.RW))) * t) * t *
        Real.exp (-(κ * A.cubes.linSize Y)) := by
  have hI := F.δI_pos
  obtain ⟨b₀, hb₀⟩ := A.outer_family hγr hSb
  have hB := majorant_nonneg hb₀
  have hND : 0 ≤ countND F.RW := by unfold countND; positivity
  have hc1 := (c1_pos (TT) (α := 1 / 2) (δ := F.δI / 4) (by norm_num) (by linarith only [hI])).le
  have ha : 0 < sp S.L S.k n := Lattices.sp_pos (k := S.k) S.Lpos n
  refine norm_linPair_le (by positivity) (A.card_bonds_le (Sb := bStarO S n \ Sb)) (A.cutData_isPlaced comp Yc hγr hSb hΦ) hfo ht0 (by positivity) ht
    fun c => ?_
  obtain ⟨b, hb⟩ := A.cut_family comp Yc hγr hSb (comp c)
  have h := norm_walkPot_le hb A.hRM A.hsep (by linarith only [hI]) A.last_region A.small_cubes (κ := κ + 1) (by linarith only [hκ]) (by
      rw [A.side_cubes]
      have := mul_le_mul_of_nonneg_right hκM ha.le
      show 2 ^ 14 * (3 * (κ + 1)) * sp S.L S.k n ≤ _
      linarith only [this]) (A.r1_of (by linarith only [hI])) (A.cut_long comp Yc hγr hSb h1 h2 (comp c)) hΦ ht0 ht c
  rw [show F.δI / 2 / 2 / 4 = F.δI / 16 by ring, show F.δI / 2 / 2 = F.δI / 4 by ring] at h
  have e : ‖A.cutData Sb comp Yc Φ f Y c‖ = 1 / 2 * ‖walkPot A.cubes (S.L ^ n) (A.outerω Sb) (A.cutK Sb comp Yc (comp c)) Y Φ f c‖ := by
    unfold cutData
    rw [norm_smul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
  rw [e]
  refine (mul_le_of_le_one_left (norm_nonneg _) (by norm_num)).trans (h.trans (le_of_eq (by ring)))

end Parts

/-- **(i), the holomorphy**, along families of pairs and outer fields. -/
theorem cutPot_analytic {Pr : Type*} [NormedAddCommGroup Pr] [NormedSpace ℂ Pr] (hγr : 0 ≤ F.γr) (hSb : Sb ⊆ bStarO S n)
    {U : Config N (SequenceAverages.N0 (TT))} {w : Pr → QuadCoord hG (S := TT)} {f : Pr → LBond (TT) → Matrix (Fin N) (Fin N) ℂ} {l₀ : Pr}
    (hw : AnalyticAt ℂ w l₀) (hf : AnalyticAt ℂ f l₀) {Y : Finset A.cubes.Idx} (hadm : ∀ᶠ l in 𝓝 l₀, A.AdmOn Y (pt hG U (w l))) :
    AnalyticAt ℂ (fun l => A.cutPot Sb comp Yc Y (pt hG U (w l)) (f l)) l₀ := by
  have hδ : 0 < F.δI / 2 / 2 := by linarith only [F.δI_pos]
  refine linPair_analyticAt (P := fun l => A.cutData Sb comp Yc (pt hG U (w l)) (f l)) (fun c => (analyticAt_pi_iff.1 hf) c) fun c => ?_
  obtain ⟨b, hb⟩ := A.cut_family comp Yc hγr hSb (comp c)
  refine AnalyticAt.fun_const_smul (analyticAt_of_linear (T := fun Φ f => walkPot A.cubes (S.L ^ n) (A.outerω Sb) (A.cutK Sb comp Yc (comp c)) Y Φ f c)
    (𝒜 := {Φ | A.AdmOn Y Φ}) (fun Φ hΦ a f f' => congrFun (walkPot_add_smul hb A.hRM A.hsep hδ hΦ a f f') c) (fun w₀ f hΦ => ?_) hw hf hadm)
  exact walkPot_analyticAt hb A.hRM hδ A.loc U (liftQ hG w₀) f c (liftQ hG) (fun w => by rw [← map_add]; exact lieCQuad_liftQ hG _) hΦ

/-- **(ii)** (Core, `eq:component-cut-identity`): at the background the potentials have the sum `½Σ_𝒳⟨A_𝒳, (Σ_{ι : s^𝒳_ι = 1}S_ι)A_𝒳⟩ - ½⟨A, SA⟩`. -/
theorem sum_cutPot {Φ : Quad (TT) N} {σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n} (h : A.Bg Sb Φ σ) (h' : A.Bg (bStarO S n) Φ σ)
    (hγr : 0 ≤ F.γr) (hSb : Sb ⊆ bStarO S n) {f a : LBond (TT) → Mat} (hf : ∀ c, f c ∈ G.lieC) (hfo : restrBonds (A.outerSet Sb) f = f)
    (ha : IsInnerMean (ΩD := ΩD) hG Sb Φ σ f a) :
    ∑ Y, A.cutPot Sb comp Yc Y Φ f = 1 / 2 * ∑ c, ntr (f c * (∑' ι, A.stayK Sb comp Yc (comp c) ι Φ f) c) -
      1 / 2 * ∑ c, ntr (f c * (GB hG ΩD Φ σ (bStarO S n) f - GB hG ΩD Φ σ (bStarO S n) a) c) := by
  have hδ : 0 < F.δI / 2 / 2 := by linarith only [F.δI_pos]
  have hS := A.outer_hasSum h h' hγr hSb hf hfo ha
  have hsumm : ∀ {b : A.outerI Sb → ℝ} {K : A.outerI Sb → Quad (TT) N → (LBond (TT) → Mat) →L[ℂ] (LBond (TT) → Mat)},
      IsWalkFamily G (dataKind (TT)) (dataKind (TT)) (F.dom G γ (T := TT) n (hM := A.hM) (hR := A.hR)) (F.outerC (TT) CD) 0
        (F.δI / 2 / 2) (A.outerω Sb) b K → HasSum (fun ι => K ι Φ f) (∑' ι, K ι Φ f) := fun {b K} hb =>
    (isWalkExpansion_tsum (K := K) (Φ := Φ) ((coef_summable (cf := fun _ => 1) (κp := 0) A.hsep hδ hb (fun ι y y' => by
      exact norm_one_le_exp hδ _ y y') fun ι _ => h.good.1.mono (Set.subset_univ _)).congr fun ι => one_smul ℂ _) f).summable.hasSum
  have hst : ∀ X, HasSum (fun ι => A.stayK Sb comp Yc X ι Φ f) (∑' ι, A.stayK Sb comp Yc X ι Φ f) := fun X => by
    obtain ⟨b, hb⟩ := A.stay_family comp Yc hγr hSb X
    exact hsumm hb
  have hcut : ∀ c, ∑ Y, walkPot A.cubes (S.L ^ n) (A.outerω Sb) (A.cutK Sb comp Yc (comp c)) Y Φ f c =
      restrBonds (A.outerSet Sb) (GB hG ΩD Φ σ (bStarO S n) f - GB hG ΩD Φ σ (bStarO S n) a) c - (∑' ι, A.stayK Sb comp Yc (comp c) ι Φ f) c := fun c => by
    obtain ⟨b, hb⟩ := A.cut_family comp Yc hγr hSb (comp c)
    have h1 := hsumm hb
    rw [← Finset.sum_apply, sum_walkPot (g := A.cubes) (ρ := S.L ^ n) (ω := A.outerω Sb) h1]
    refine (Pi.hasSum.1 h1 c).unique (((Pi.hasSum.1 hS c).sub (Pi.hasSum.1 (hst (comp c)) c)).congr_fun fun ι => ?_)
    exact eq_sub_of_add_eq (A.cutK_add_stayK comp Yc ι Φ f c)
  have hfc : ∀ (g : LBond (TT) → Mat) (c), ntr (f c * restrBonds (A.outerSet Sb) g c) = ntr (f c * g c) := fun g c => by
    rw [restr_apply]
    split_ifs with hc
    · rfl
    · rw [show f c = 0 by rw [← hfo, restr_apply, ite_eq_right hc], zero_mul, zero_mul]
  unfold cutPot
  rw [sum_linPair, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_neg_distrib]
  refine sum_congr rfl fun c _ => ?_
  have e : (∑ Y, A.cutData Sb comp Yc Φ f Y) c = (1 / 2 : ℂ) • ∑ Y, walkPot A.cubes (S.L ^ n) (A.outerω Sb) (A.cutK Sb comp Yc (comp c)) Y Φ f c := by
    rw [Finset.sum_apply, smul_sum]; rfl
  rw [e, hcut, mul_smul_comm, ntr_smul, mul_sub, ntr_sub, hfc]
  ring

end ActStep

end CoreLean.WalkFamilies

end
