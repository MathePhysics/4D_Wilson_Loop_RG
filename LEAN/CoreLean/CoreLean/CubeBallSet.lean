module

public import CoreLean.CubeGaugeDef
public import Mathlib.Tactic.Monotonicity.Lemmas
public import CoreLean.RetainedBondProjection
public import CoreLean.P3B8
public import Mathlib.Topology.Algebra.Star.Unitary

@[expose] public section

/-! # `prop:cube-gauge`, CG6e-4c: the ball `𝒜` of forms

Proof of `prop:cube-gauge`, "The transformation": "the ball `𝒜` of the forms `A'` with values in `𝔤^c` and
`a_{n+1}‖A'‖_∞ < 2α'₁`, `a_{n+1}²‖∇_UA'‖_∞ < 2α'₁`". The set `{A' | a_{n+1}‖A'‖_∞ < ρ, a_{n+1}²‖∇_UA'‖_∞ < ρ}` of forms on
the bonds of `□₀` (`cubeBall`): the suprema are finite, so each inequality is one for every bond and every component of
the gradient (`supOn_lt_iff`), each of them the condition `‖L(A')‖ < c` for a linear map `L` (the value at a bond,
`formEval`; the component of the gradient, `gradEval`); hence the set is open and convex (`cubeBall_open`,
`cubeBall_convex`); it contains `0` and every form with the bounds `≤ α'₁ < ρ` (`zero_mem_cubeBall`, `mem_cubeBall`).
* `supOn_lt_iff`, `formEval`, `gradEval`, `cubeBall`, `mem_cubeBall_iff`, `cubeBall_open`, `cubeBall_convex`,
  `zero_mem_cubeBall`, `mem_cubeBall`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge WalkLocal StepCubes BlockFormDirichlet Transports RetainedAxialRepresentative

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ

/-- A finite supremum is below `γ > 0` iff every term is. -/
theorem supOn_lt_iff {α : Type*} [Finite α] {P : α → Prop} {f : α → ℝ} {γ : ℝ} (hγ : 0 < γ) :
    supOn P f < γ ↔ ∀ a, P a → f a < γ := by
  constructor
  · intro h a ha
    exact (le_supOn (f := f) ha).trans_lt h
  · intro h
    rcases (f '' {a | P a}).eq_empty_or_nonempty with he | hne
    · unfold supOn; rw [he, Real.sSup_empty]; exact hγ
    · obtain ⟨a, ha, hfa⟩ := hne.csSup_mem (Set.toFinite _)
      unfold supOn; rw [← hfa]; exact h a ha

variable (S : SeqDom)

/-- The value of a form at a bond, as a linear map of the form. -/
def formEval (X : Set (Tor (ellT S.L S.mT))) (μ : Fin 4) (x : Site (SequenceAverages.N0 S)) :
    (XBonds S X → Mat) →ₗ[ℂ] Mat where
  toFun A' := formValue S X A' μ x
  map_add' A B := by
    unfold formValue
    split_ifs <;> simp
  map_smul' c A := by
    unfold formValue
    split_ifs <;> simp

/-- A component of the gradient of a form at a site, as a linear map of the form. -/
def gradEval (X : Set (Tor (ellT S.L S.mT))) (U : Config N (SequenceAverages.N0 S)) (q : Fin 4 × Fin 4)
    (x : Site (SequenceAverages.N0 S)) : (XBonds S X → Mat) →ₗ[ℂ] Mat where
  toFun A' := Transports.gradU (aC S) U (formValue S X A') q x
  map_add' A B := by
    simp only [Transports.gradU, Dfw]
    rw [← smul_add]
    congr 1
    rw [show formValue S X (A + B) = formValue S X A + formValue S X B from funext fun μ => funext fun y =>
      (formEval S X μ y).map_add A B]
    simp only [Pi.add_apply, Ad_add]
    abel
  map_smul' c A := by
    simp only [Transports.gradU, Dfw, RingHom.id_apply]
    rw [smul_comm c]
    congr 1
    rw [show formValue S X (c • A) = c • formValue S X A from funext fun μ => funext fun y =>
      (formEval S X μ y).map_smul c A]
    simp only [Pi.smul_apply, Ad_smul, smul_sub]

/-- **The ball `𝒜`**: `a_{n+1}‖A'‖_∞ < ρ` and `a_{n+1}²‖∇_UA'‖_∞ < ρ` on `□₀`. -/
def cubeBall (n : ℕ) (k : Fin 4 → Fin (stepQ S n)) (U : SupportedConfig S (fineSet S (cube0 S n k)) N) (ρ : ℝ) :
    Set (XBonds S (cube0 S n k) → Mat) :=
  {A' | sp S.L S.k (n + 1) * sup1On S (cube0 S n k) (formValue S (cube0 S n k) A') < ρ ∧
    sp S.L S.k (n + 1) ^ 2 * supGradOn S (cube0 S n k) (supportedConfigValue S (fineSet S (cube0 S n k)) U)
      (formValue S (cube0 S n k) A') < ρ}

variable {S}

theorem mem_cubeBall_iff {n : ℕ} {k : Fin 4 → Fin (stepQ S n)} {U : SupportedConfig S (fineSet S (cube0 S n k)) N}
    {ρ : ℝ} (hρ : 0 < ρ) (A' : XBonds S (cube0 S n k) → Mat) :
    A' ∈ cubeBall S n k U ρ ↔
      (∀ b : Fin 4 × Site (SequenceAverages.N0 S), b.2 ∈ bondsOf (fineSet S (cube0 S n k)) b.1 →
        ‖formEval S (cube0 S n k) b.1 b.2 A'‖ < ρ / sp S.L S.k (n + 1)) ∧
      (∀ q : Fin 4 × Fin 4 × Site (SequenceAverages.N0 S), PlaqIn (fineSet S (cube0 S n k)) q.1 q.2.1 q.2.2 →
        ‖gradEval S (cube0 S n k) (supportedConfigValue S (fineSet S (cube0 S n k)) U) (q.1, q.2.1) q.2.2 A'‖ <
          ρ / sp S.L S.k (n + 1) ^ 2) := by
  have hsp := Lattices.sp_pos (k := S.k) S.Lpos (n + 1)
  have hsp2 : 0 < sp S.L S.k (n + 1) ^ 2 := by positivity
  unfold cubeBall
  simp only [mem_setOf_eq]
  rw [mul_comm, ← lt_div_iff₀ hsp, mul_comm, ← lt_div_iff₀ hsp2]
  rw [sup1On, supGradOn, supOn_lt_iff (div_pos hρ hsp), supOn_lt_iff (div_pos hρ hsp2)]
  rfl

theorem cubeBall_open {n : ℕ} (k : Fin 4 → Fin (stepQ S n)) (U : SupportedConfig S (fineSet S (cube0 S n k)) N)
    {ρ : ℝ} (hρ : 0 < ρ) : IsOpen (cubeBall S n k U ρ) := by
  classical
  have e : cubeBall S n k U ρ =
      (⋂ b : Fin 4 × Site (SequenceAverages.N0 S), {A' | b.2 ∈ bondsOf (fineSet S (cube0 S n k)) b.1 →
        ‖formEval S (cube0 S n k) b.1 b.2 A'‖ < ρ / sp S.L S.k (n + 1)}) ∩
      (⋂ q : Fin 4 × Fin 4 × Site (SequenceAverages.N0 S), {A' | PlaqIn (fineSet S (cube0 S n k)) q.1 q.2.1 q.2.2 →
        ‖gradEval S (cube0 S n k) (supportedConfigValue S (fineSet S (cube0 S n k)) U) (q.1, q.2.1) q.2.2 A'‖ <
          ρ / sp S.L S.k (n + 1) ^ 2}) := by
    ext A'
    rw [mem_cubeBall_iff hρ]
    simp only [mem_inter_iff, mem_iInter, mem_setOf_eq]
  rw [e]
  refine IsOpen.inter (isOpen_iInter_of_finite fun b => ?_) (isOpen_iInter_of_finite fun q => ?_)
  · by_cases hb : b.2 ∈ bondsOf (fineSet S (cube0 S n k)) b.1
    · simp only [hb, true_implies]
      exact isOpen_lt (LinearMap.continuous_of_finiteDimensional _).norm continuous_const
    · simp only [hb, false_implies, setOf_true, isOpen_univ]
  · by_cases hq : PlaqIn (fineSet S (cube0 S n k)) q.1 q.2.1 q.2.2
    · simp only [hq, true_implies]
      exact isOpen_lt (LinearMap.continuous_of_finiteDimensional _).norm continuous_const
    · simp only [hq, false_implies, setOf_true, isOpen_univ]

theorem cubeBall_convex {n : ℕ} (k : Fin 4 → Fin (stepQ S n)) (U : SupportedConfig S (fineSet S (cube0 S n k)) N)
    {ρ : ℝ} (hρ : 0 < ρ) : Convex ℝ (cubeBall S n k U ρ) := by
  classical
  have hball : ∀ (L : (XBonds S (cube0 S n k) → Mat) →ₗ[ℂ] Mat) (c : ℝ), Convex ℝ {A' | ‖L A'‖ < c} := fun L c => by
    have : {A' | ‖L A'‖ < c} = (L.restrictScalars ℝ) ⁻¹' Metric.ball 0 c := by
      ext A'; simp [Metric.mem_ball, dist_zero_right]
    rw [this]
    exact (convex_ball 0 c).linear_preimage _
  intro A hA B hB a b ha hb hab
  rw [mem_cubeBall_iff hρ] at hA hB ⊢
  refine ⟨fun e he => ?_, fun q hq => ?_⟩
  · exact hball (formEval S (cube0 S n k) e.1 e.2) _ (hA.1 e he) (hB.1 e he) ha hb hab
  · exact hball (gradEval S (cube0 S n k) (supportedConfigValue S (fineSet S (cube0 S n k)) U) (q.1, q.2.1) q.2.2) _
      (hA.2 q hq) (hB.2 q hq) ha hb hab

theorem zero_mem_cubeBall {n : ℕ} (k : Fin 4 → Fin (stepQ S n)) (U : SupportedConfig S (fineSet S (cube0 S n k)) N)
    {ρ : ℝ} (hρ : 0 < ρ) : (0 : XBonds S (cube0 S n k) → Mat) ∈ cubeBall S n k U ρ := by
  rw [mem_cubeBall_iff hρ]
  have hsp := Lattices.sp_pos (k := S.k) S.Lpos (n + 1)
  refine ⟨fun b _ => ?_, fun q _ => ?_⟩
  · rw [map_zero, norm_zero]; positivity
  · rw [map_zero, norm_zero]; positivity

theorem mem_cubeBall {n : ℕ} {k : Fin 4 → Fin (stepQ S n)} {U : SupportedConfig S (fineSet S (cube0 S n k)) N}
    {ρ α₁ : ℝ} (hα : α₁ < ρ) {A' : XBonds S (cube0 S n k) → Mat}
    (h1 : sp S.L S.k (n + 1) * sup1On S (cube0 S n k) (formValue S (cube0 S n k) A') ≤ α₁)
    (h2 : sp S.L S.k (n + 1) ^ 2 * supGradOn S (cube0 S n k) (supportedConfigValue S (fineSet S (cube0 S n k)) U)
      (formValue S (cube0 S n k) A') ≤ α₁) : A' ∈ cubeBall S n k U ρ :=
  ⟨h1.trans_lt hα, h2.trans_lt hα⟩

end RetainedSmallField
end CoreLean

end
