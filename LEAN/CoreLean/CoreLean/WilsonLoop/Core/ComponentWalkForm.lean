module

public import CoreLean.WilsonLoop.Core.WalkMeasurable

@[expose] public section

/-!
# The form of a component for a family of gauge fields

Core, `def:component-weight`(iv): the form `𝔨_𝒳` is the symmetric part of the sum of the terms `S_ι[U_ι]` of the walks which stay near the component
`𝒳`, on the functions on the outer bonds of `𝒳`. Here the fields `U_ι` are arbitrary gauge fields, and a term at a field whose quadruple `(U_ι, 0, 0, J(U_ι))` is
not admissible is left out, so that the form is defined for all fields.

* `ActStep.stayTerm`: the terms; `ActStep.walkForm`: the real bilinear form, `ActStep.walkForm_apply` its value.
* `ActStep.walkForm_congr`: it reads the fields of the walks which stay near the component only, and the functions on the bonds of the component only.
* `ActStep.abs_walkForm_le`: a bound which does not depend on the fields.
* `ActStep.measurable_walkForm`: the form is measurable in the fields and the function.
* `ActStep.sum_walkForm`: the sum over the components is the form `Σ_𝒳⟨A_𝒳, 𝔨_𝒳 A_𝒳⟩` (`ActStep.weightForm`) where the quadruples are admissible.
-/

open Finset Filter
open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages
  RetainedGauge RetainedUnit SequenceOperators CompressedInverse ConcretePairing RetainedSmallField
open CoreLean.WilsonLoop

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

set_option hygiene false in
local notation "TT" => walkSeq S n mw hmw hC

namespace ActStep

variable {G : GaugeGroup N} {hG : G.LieInput} {rM : ℝ} {F : ActNums} {S : SeqDom} {n : ℕ} {hj : n + 1 ≤ S.k}
  {mw : ℕ} {hmw : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw} {γ CD : ℝ}
  {ΩD : Set (Tor (ellT S.L S.mT))} [Fact (S.IsWide ΩD)] (A : ActStep hG rM F hj hmw hC ΩD γ CD) (Sb : Set (Bd S n)) {κc : Type*} (comp : LBond (TT) → κc)
  (Yc : κc → Set (Site (SequenceAverages.N0 (TT))))

/-- The set `X(ω(ι))` of the walk of a term. -/
def outerX (ι : A.outerI Sb) : Set (Site (SequenceAverages.N0 (TT))) := (A.outerω Sb ι).X

/-- **The term of a walk which stays near the component `X`, at a gauge field `V`**, and `0` if the quadruple of the field is not admissible. -/
def stayTerm (X : κc) (V : A.outerI Sb → GField G (SequenceAverages.N0 (TT))) (ι : A.outerI Sb) : (LBond (TT) → Mat) →L[ℂ] (LBond (TT) → Mat) :=
  if Admissible A.hD F.RW (F.dom G γ (T := TT) n (hM := A.hM) (hR := A.hR)) (A.outerω Sb ι).X (fieldQuad hG (V ι)) then
    A.stayK Sb comp Yc X ι (fieldQuad hG (V ι)) else 0

variable {Sb comp Yc}

/-- The term of a walk which leaves the neighbourhood of the component vanishes. -/
theorem stayK_of_not_subset {X : κc} {ι : A.outerI Sb} (h : ¬(A.outerω Sb ι).X ⊆ Yc X) (Φ : Quad (TT) N) : A.stayK Sb comp Yc X ι Φ = 0 := by
  refine ContinuousLinearMap.ext fun f => ?_
  have h2 : restrBonds (∅ : Set (LBond (TT))) f = 0 := funext fun c' => by rw [restr_apply]; exact ite_eq_right (Set.notMem_empty _)
  show restrBonds {c | comp c = X} (A.outerK Sb ι Φ (restrBonds (if (A.outerω Sb ι).X ⊆ Yc X then {c | comp c = X} else ∅) f)) = 0
  rw [ite_eq_right h, h2, map_zero, map_zero]

/-- The term reads the function on the bonds of the component. -/
theorem stayK_restr (X : κc) (ι : A.outerI Sb) (Φ : Quad (TT) N) {f f' : LBond (TT) → Mat} (h : ∀ c, comp c = X → f c = f' c) :
    A.stayK Sb comp Yc X ι Φ f = A.stayK Sb comp Yc X ι Φ f' := by
  have h1 : restrBonds (if (A.outerω Sb ι).X ⊆ Yc X then {c | comp c = X} else ∅) f = restrBonds (if (A.outerω Sb ι).X ⊆ Yc X then {c | comp c = X} else ∅) f' :=
    funext fun c => by
      rw [restr_apply, restr_apply]
      split_ifs with h2 h3 h3
      exacts [h c h3, rfl, absurd h3 (Set.notMem_empty _), rfl]
  exact congrArg (fun q => restrBonds {c | comp c = X} (A.outerK Sb ι Φ q)) h1

/-- The value of the term vanishes off the bonds of the component. -/
theorem stayK_apply_of_ne {X : κc} (ι : A.outerI Sb) (Φ : Quad (TT) N) (f : LBond (TT) → Mat) {c : LBond (TT)} (hc : comp c ≠ X) :
    A.stayK Sb comp Yc X ι Φ f c = 0 := by
  show restrBonds {c | comp c = X} (A.outerK Sb ι Φ _) c = 0
  rw [restr_apply]
  exact ite_eq_right hc

section Family

variable {b : A.outerI Sb → ℝ} (hb : IsWalkFamily G (dataKind (TT)) (dataKind (TT)) (F.dom G γ (T := TT) n (hM := A.hM) (hR := A.hR))
  (F.outerC (TT) CD) 0 (F.δI / 2 / 2) (A.outerω Sb) b (A.outerK Sb))
include hb

theorem norm_stayTerm_le (X : κc) (V : A.outerI Sb → GField G (SequenceAverages.N0 (TT))) (ι : A.outerI Sb) (f : LBond (TT) → Mat) (c : LBond (TT)) :
    ‖A.stayTerm Sb comp Yc X V ι f c‖ ≤ termSize (A.outerω Sb) b (F.δI / 2 / 2) f ι c := by
  have hst : IsWalkFamily G (dataKind (TT)) (dataKind (TT)) (F.dom G γ (T := TT) n (hM := A.hM) (hR := A.hR)) (F.outerC (TT) CD) 0
      (F.δI / 2 / 2) (A.outerω Sb) b (A.stayK Sb comp Yc X) := (hb.restr_right_of _).restr_left _
  unfold stayTerm
  split_ifs with h
  · exact hst.norm_apply_le A.hRM ι h f c
  · exact (norm_zero (E := Mat)).trans_le (termSize_nonneg hb.b_nonneg ι c)

theorem summable_stayTerm (X : κc) (V : A.outerI Sb → GField G (SequenceAverages.N0 (TT))) (f : LBond (TT) → Mat) (c : LBond (TT)) :
    Summable fun ι => A.stayTerm Sb comp Yc X V ι f c :=
  Summable.of_norm_bounded (hb.summable_termSize A.hsep (by linarith only [F.δI_pos]) f c) fun ι => A.norm_stayTerm_le hb X V ι f c

end Family

variable (hγr : 0 ≤ F.γr) (hSb : Sb ⊆ bStarO S n)

variable (comp Yc) in
/-- **The form of a component** (Core, `def:component-weight`(iv)) for a family of gauge fields: the real part of `Σ_c tr f(c)(Σ_ι S_ι[V_ι]g)(c)`. -/
def walkForm (X : κc) (V : A.outerI Sb → GField G (SequenceAverages.N0 (TT))) : (LBond (TT) → Mat) →ₗ[ℝ] (LBond (TT) → Mat) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun f g => (∑ c, ntr (f c * ∑' ι, A.stayTerm Sb comp Yc X V ι g c)).re)
    (fun f f' g => by
      simp only [Pi.add_apply, add_mul, ntr_add', sum_add_distrib, Complex.add_re])
    (fun a f g => by
      simp only [Pi.smul_apply, smul_mul_assoc, ← Complex.coe_smul a, ntr_smul, ← mul_sum, Complex.re_ofReal_mul, smul_eq_mul])
    (fun f g g' => by
      obtain ⟨b, hb⟩ := A.outer_family hγr hSb
      have h : ∀ c, ∑' ι, A.stayTerm Sb comp Yc X V ι (g + g') c = ∑' ι, A.stayTerm Sb comp Yc X V ι g c + ∑' ι, A.stayTerm Sb comp Yc X V ι g' c := fun c => by
        rw [← (A.summable_stayTerm hb X V g c).tsum_add (A.summable_stayTerm hb X V g' c)]
        exact tsum_congr fun ι => by rw [map_add, Pi.add_apply]
      simp only [h, mul_add, ntr_add', sum_add_distrib, Complex.add_re])
    fun a f g => by
      obtain ⟨b, hb⟩ := A.outer_family hγr hSb
      have h : ∀ c, ∑' ι, A.stayTerm Sb comp Yc X V ι (a • g) c = (a : ℂ) • ∑' ι, A.stayTerm Sb comp Yc X V ι g c := fun c => by
        rw [← (A.summable_stayTerm hb X V g c).tsum_const_smul]
        exact tsum_congr fun ι => by rw [← Complex.coe_smul, map_smul, Pi.smul_apply]
      simp only [h, mul_smul_comm, ntr_smul, ← mul_sum, Complex.re_ofReal_mul, smul_eq_mul]

theorem walkForm_apply (X : κc) (V : A.outerI Sb → GField G (SequenceAverages.N0 (TT))) (f g : LBond (TT) → Mat) :
    A.walkForm comp Yc hγr hSb X V f g = (∑ c, ntr (f c * ∑' ι, A.stayTerm Sb comp Yc X V ι g c)).re := rfl

/-- **The form of a component reads the fields of the walks which stay near the component**, and the functions on the bonds of the component. -/
theorem walkForm_congr {X : κc} {V V' : A.outerI Sb → GField G (SequenceAverages.N0 (TT))} (hV : ∀ ι, (A.outerω Sb ι).X ⊆ Yc X → V ι = V' ι)
    {f f' g g' : LBond (TT) → Mat} (hf : ∀ c, comp c = X → f c = f' c) (hg : ∀ c, comp c = X → g c = g' c) :
    A.walkForm comp Yc hγr hSb X V f g = A.walkForm comp Yc hγr hSb X V' f' g' := by
  have h0 : ∀ ι, A.stayTerm Sb comp Yc X V ι g = A.stayTerm Sb comp Yc X V' ι g' := fun ι => by
    unfold stayTerm
    by_cases h : (A.outerω Sb ι).X ⊆ Yc X
    · rw [hV ι h, apply_ite (fun T : (LBond (TT) → Mat) →L[ℂ] (LBond (TT) → Mat) => T g), apply_ite (fun T : (LBond (TT) → Mat) →L[ℂ] (LBond (TT) → Mat) => T g'),
        A.stayK_restr X ι _ hg]
      rfl
    · rw [A.stayK_of_not_subset h, A.stayK_of_not_subset h, ite_self, ite_self]
      rfl
  rw [walkForm_apply, walkForm_apply]
  refine congrArg Complex.re (sum_congr rfl fun c _ => ?_)
  by_cases hc : comp c = X
  · rw [hf c hc]
    simp only [h0]
  · have h1 : ∀ (W : A.outerI Sb → GField G (SequenceAverages.N0 (TT))) (g : LBond (TT) → Mat), ∑' ι, A.stayTerm Sb comp Yc X W ι g c = 0 := fun W g => by
      refine (tsum_congr fun ι => ?_).trans tsum_zero
      unfold stayTerm
      split_ifs
      exacts [A.stayK_apply_of_ne ι _ g hc, rfl]
    rw [h1, h1, mul_zero, mul_zero]

/-- **A bound of the form which does not depend on the fields.** -/
theorem exists_abs_walkForm_le (f g : LBond (TT) → Mat) : ∃ B : ℝ, ∀ (X : κc) (V : A.outerI Sb → GField G (SequenceAverages.N0 (TT))),
    |A.walkForm comp Yc hγr hSb X V f g| ≤ B := by
  obtain ⟨b, hb⟩ := A.outer_family hγr hSb
  refine ⟨∑ c, ‖f c‖ * ∑' ι, termSize (A.outerω Sb) b (F.δI / 2 / 2) g ι c, fun X V => ?_⟩
  rw [walkForm_apply]
  refine (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans (sum_le_sum fun c _ => (norm_ntr_le_mul _ _).trans ?_))
  exact mul_le_mul_of_nonneg_left (tsum_of_norm_bounded (hb.summable_termSize A.hsep (by linarith only [F.δI_pos]) g c).hasSum
    fun ι => A.norm_stayTerm_le hb X V ι g c) (norm_nonneg _)

/-- **The form of a component is measurable** at gauge fields and a function which depend measurably on a parameter. -/
theorem measurable_walkForm {r : ℝ} (hr : G.IsLogRadius r) (X : κc) {P E : Type*} [MeasurableSpace P] [TopologicalSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] {V : A.outerI Sb → P → GField G (SequenceAverages.N0 (TT))} (hV : ∀ ι, Measurable (V ι)) {e : P → E} (he : Measurable e)
    {f : E → LBond (TT) → Mat} (hf : Continuous f) :
    Measurable fun p => A.walkForm comp Yc hγr hSb X (fun ι => V ι p) (f (e p)) (f (e p)) := by
  obtain ⟨b, hb⟩ := A.outer_family hγr hSb
  have hst : IsWalkFamily G (dataKind (TT)) (dataKind (TT)) (F.dom G γ (T := TT) n (hM := A.hM) (hR := A.hR)) (F.outerC (TT) CD) 0
      (F.δI / 2 / 2) (A.outerω Sb) b (A.stayK Sb comp Yc X) := (hb.restr_right_of _).restr_left _
  have h : ∀ p, A.walkForm comp Yc hγr hSb X (fun ι => V ι p) (f (e p)) (f (e p)) = (∑ c, ∑' ι,
      if Admissible A.hD F.RW (F.dom G γ (T := TT) n (hM := A.hM) (hR := A.hR)) (A.outerω Sb ι).X (fieldQuad hG (V ι p)) then
        ntr (f (e p) c * A.stayK Sb comp Yc X ι (fieldQuad hG (V ι p)) (f (e p)) c) else 0).re := fun p => by
    rw [walkForm_apply]
    refine congrArg Complex.re (sum_congr rfl fun c _ => ?_)
    have h1 := (A.summable_stayTerm (comp := comp) (Yc := Yc) hb X (fun ι => V ι p) (f (e p)) c).hasSum
    have h2 := ((ntrL : Mat →L[ℂ] ℂ).comp (ContinuousLinearMap.mul ℂ Mat (f (e p) c))).hasSum h1
    refine h2.tsum_eq.symm.trans (tsum_congr fun ι => ?_)
    show ntr (f (e p) c * A.stayTerm Sb comp Yc X (fun ι => V ι p) ι (f (e p)) c) = _
    unfold stayTerm
    split_ifs
    · rfl
    · exact (congrArg ntr (mul_zero (f (e p) c))).trans (map_zero (ntrL : Mat →L[ℂ] ℂ))
  simp only [h]
  exact Complex.measurable_re.comp (Finset.measurable_fun_sum _ fun c _ =>
    hst.measurable_tsum hG hr A.loc A.hRM A.hsep (by linarith only [F.δI_pos]) c hV he hf)

/-- **The sum of the forms of the components** is `Σ_𝒳⟨A_𝒳, 𝔨_𝒳A_𝒳⟩` (Core, `eq:weight-remainder`), if the quadruples of the walks which stay near a
component are the admissible quadruples of the fields. -/
theorem sum_walkForm [Fintype κc] {V : κc → A.outerI Sb → GField G (SequenceAverages.N0 (TT))} {Ψ : A.outerI Sb → Quad (TT) N}
    (hΨ : ∀ ι X, (A.outerω Sb ι).X ⊆ Yc X → Ψ ι = fieldQuad hG (V X ι) ∧
      Admissible A.hD F.RW (F.dom G γ (T := TT) n (hM := A.hM) (hR := A.hR)) (A.outerω Sb ι).X (Ψ ι)) (f : LBond (TT) → Mat) :
    ∑ X, A.walkForm comp Yc hγr hSb X (V X) f f = (A.weightForm Sb comp Yc Ψ f).re := by
  have h0 : ∀ ι X, A.stayTerm Sb comp Yc X (V X) ι = A.stayK Sb comp Yc X ι (Ψ ι) := fun ι X => by
    unfold stayTerm
    by_cases h : (A.outerω Sb ι).X ⊆ Yc X
    · obtain ⟨h1, h2⟩ := hΨ ι X h
      rw [← h1, ite_eq_left h2]
    · rw [A.stayK_of_not_subset h, A.stayK_of_not_subset h, ite_self]
  simp only [walkForm_apply, h0]
  rw [← Complex.re_sum, sum_comm]
  refine congrArg Complex.re (sum_congr rfl fun c _ => ?_)
  refine sum_eq_single (comp c) (fun X _ hX => ?_) fun h => absurd (mem_univ _) h
  have h1 : ∑' ι, A.stayK Sb comp Yc X ι (Ψ ι) f c = 0 := (tsum_congr fun ι => A.stayK_apply_of_ne ι _ f hX.symm).trans tsum_zero
  rw [h1, mul_zero]
  exact map_zero (ntrL : Mat →L[ℂ] ℂ)

variable (comp Yc) in
/-- **The value `⟨f, 𝔨_𝒳 f⟩` of the form of a component.** -/
def walkValue (X : κc) (V : A.outerI Sb → GField G (SequenceAverages.N0 (TT))) (f : LBond (TT) → Mat) : ℝ := A.walkForm comp Yc hγr hSb X V f f

theorem walkValue_congr {X : κc} {V V' : A.outerI Sb → GField G (SequenceAverages.N0 (TT))} (hV : ∀ ι, (A.outerω Sb ι).X ⊆ Yc X → V ι = V' ι)
    {f f' : LBond (TT) → Mat} (hf : ∀ c, comp c = X → f c = f' c) : A.walkValue comp Yc hγr hSb X V f = A.walkValue comp Yc hγr hSb X V' f' :=
  A.walkForm_congr hγr hSb hV hf hf

theorem exists_abs_walkValue_le (f : LBond (TT) → Mat) : ∃ B : ℝ, ∀ (X : κc) (V : A.outerI Sb → GField G (SequenceAverages.N0 (TT))),
    |A.walkValue comp Yc hγr hSb X V f| ≤ B :=
  A.exists_abs_walkForm_le hγr hSb f f

theorem measurable_walkValue {r : ℝ} (hr : G.IsLogRadius r) (X : κc) {P E : Type*} [MeasurableSpace P] [TopologicalSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] {V : A.outerI Sb → P → GField G (SequenceAverages.N0 (TT))} (hV : ∀ ι, Measurable (V ι)) {e : P → E} (he : Measurable e)
    {f : E → LBond (TT) → Mat} (hf : Continuous f) : Measurable fun p => A.walkValue comp Yc hγr hSb X (fun ι => V ι p) (f (e p)) :=
  A.measurable_walkForm hγr hSb hr X hV he hf

theorem sum_walkValue [Fintype κc] {V : κc → A.outerI Sb → GField G (SequenceAverages.N0 (TT))} {Ψ : A.outerI Sb → Quad (TT) N}
    (hΨ : ∀ ι X, (A.outerω Sb ι).X ⊆ Yc X → Ψ ι = fieldQuad hG (V X ι) ∧
      Admissible A.hD F.RW (F.dom G γ (T := TT) n (hM := A.hM) (hR := A.hR)) (A.outerω Sb ι).X (Ψ ι)) (f : LBond (TT) → Mat) :
    ∑ X, A.walkValue comp Yc hγr hSb X (V X) f = (A.weightForm Sb comp Yc Ψ f).re :=
  A.sum_walkForm hγr hSb hΨ f

end ActStep

end CoreLean.WalkFamilies

end
