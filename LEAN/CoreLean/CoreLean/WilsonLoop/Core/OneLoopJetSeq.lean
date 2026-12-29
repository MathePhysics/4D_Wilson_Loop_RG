module

public import CoreLean.WilsonLoop.Core.OneLoopJet
public import CoreLean.WilsonLoop.Core.SeqCompFrom

/-!
# The composite of a sequence of steps to the first order in the field

The averages of the levels are composites `Q_j(U) = Q̃_{j-1}(U) ⋯ Q̃_0(U)` of a number of steps
which is not bounded, so that the rule `IsOneLoopJet.comp`, which multiplies the constants, does not
give uniform bounds.  To the first order in the field the composite is
`Q_j(1) + Σ_{i<j} Q_{i+1→j}(1) (Q̃_i(U) - Q̃_i(1)) Q_i(1)` (`exists_hasFDerivAt_seqComp`),
where the composites at `U = 1` are bounded uniformly in the number of the steps.  Hence the
constants of the changes of the steps are added (`IsOneLoopJet.seqComp`; Supplement
`S-prop:current-terms`(d), where the changes of the steps decay geometrically in the level).

## Main statements

* `exists_hasFDerivAt_seqComp`: the derivative of a composite.
* `IsOneLoopJet.seqComp`: its jet; `IsOneLoopJet.const_smul`.

## References

* Supplement `S-prop:current-terms`(d); Core `eq:composite-linear-part`.
-/

@[expose] public section

open Filter Representation AddAction

noncomputable section

namespace CoreLean.WilsonLoop

section Calculus

variable {X : Type*} {W : ℕ → Type*}
  [∀ i, NormedAddCommGroup (W i)] [∀ i, NormedSpace ℝ (W i)] [∀ i, FiniteDimensional ℝ (W i)]

/-- The composite of a sequence of steps, with the changes of the single steps from their values at
`x₀`: the expansion of the composite to the first order. -/
def seqCompJet (f : X → ∀ i, W i →ₗ[ℝ] W (i + 1)) (x₀ : X) (j : ℕ) (x : X) : W 0 →L[ℝ] W j :=
  (seqComp (f x₀) j).toContinuousLinearMap + ∑ i : Fin j,
    (seqCompFrom (f x₀) (Nat.succ_le_of_lt i.2)).toContinuousLinearMap ∘L
      ((f x i).toContinuousLinearMap - (f x₀ i).toContinuousLinearMap) ∘L
        (seqComp (f x₀) i).toContinuousLinearMap

theorem seqCompJet_self (f : X → ∀ i, W i →ₗ[ℝ] W (i + 1)) (x₀ : X) (j : ℕ) :
    seqCompJet f x₀ j x₀ = (seqComp (f x₀) j).toContinuousLinearMap := by
  simp [seqCompJet]

theorem seqCompJet_succ (f : X → ∀ i, W i →ₗ[ℝ] W (i + 1)) (x₀ : X) (j : ℕ) (x : X) :
    seqCompJet f x₀ (j + 1) x = (f x₀ j).toContinuousLinearMap ∘L seqCompJet f x₀ j x +
      ((f x j).toContinuousLinearMap - (f x₀ j).toContinuousLinearMap) ∘L
        (seqComp (f x₀) j).toContinuousLinearMap := by
  rw [seqCompJet, seqCompJet, Fin.sum_univ_castSucc, ContinuousLinearMap.comp_add, add_assoc]
  refine congrArg₂ _ rfl (congrArg₂ _ ?_ ?_)
  · refine ContinuousLinearMap.ext fun v ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, FunLike.coe_sum, Finset.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [LinearMap.coe_toContinuousLinearMap']
    exact LinearMap.congr_fun (seqCompFrom_succ (f x₀) (Nat.succ_le_of_lt i.2)) _
  · refine ContinuousLinearMap.ext fun v ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap']
    exact LinearMap.congr_fun (seqCompFrom_self (f x₀) (j + 1)) _

/-- **The derivative of a composite of steps** is that of its expansion to the first order. -/
theorem exists_hasFDerivAt_seqComp [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : X → ∀ i, W i →ₗ[ℝ] W (i + 1)} {x₀ : X} : ∀ {j : ℕ},
    (∀ i < j, DifferentiableAt ℝ (fun x ↦ (f x i).toContinuousLinearMap) x₀) →
      ∃ F' : X →L[ℝ] W 0 →L[ℝ] W j,
        HasFDerivAt (fun x ↦ (seqComp (f x) j).toContinuousLinearMap) F' x₀ ∧
        HasFDerivAt (seqCompJet f x₀ j) F' x₀
  | 0, _ => by
    have h : seqCompJet f x₀ 0 = fun _ ↦ (seqComp (f x₀) 0).toContinuousLinearMap :=
      funext fun x ↦ by simp [seqCompJet]
    refine ⟨0, hasFDerivAt_const (seqComp (f x₀) 0).toContinuousLinearMap x₀, ?_⟩
    rw [h]
    exact hasFDerivAt_const _ x₀
  | j + 1, hf => by
    obtain ⟨F', h, h'⟩ := exists_hasFDerivAt_seqComp fun i hi ↦ hf i (hi.trans j.lt_succ_self)
    have hj := (hf j j.lt_succ_self).hasFDerivAt
    refine ⟨_, hj.clm_comp h, ?_⟩
    rw [funext (seqCompJet_succ f x₀ j)]
    refine (((hasFDerivAt_const _ x₀).clm_comp h').add
      ((hj.sub_const _).clm_comp (hasFDerivAt_const _ x₀))).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v ↦ ContinuousLinearMap.ext fun w ↦ ?_
    simp

end Calculus

open scoped Topology

variable {D : ℕ → Type*} {E E₀ V₀ : Type*} [∀ i, Fintype (D i)] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀]
  [FiniteDimensional ℝ E₀] [AddCommGroup V₀] [Module ℂ V₀] {α : Type*} {K : α → ℕ}
  [∀ a, NeZero (K a)] {Y : α → ℕ → Type*} [∀ a i, Fintype (Y a i)]
  [∀ a i, AddAction (Site (K a)) (Y a i)] {l : Filter α} {j : ℕ}
  {c : ∀ a i, i ≤ j → FundamentalChart (Site (K a)) (D i) (Y a i)} {e₀ : RealForm E₀ V₀}
  {ρ : ∀ a i, Representation ℝ (Multiplicative (Site (K a))) (PiLp 2 fun _ : Y a i ↦ E₀)}
  {f : ∀ a, Site (K a) → (Fin 4 × Site (K a) → E) →
    ∀ i, PiLp 2 (fun _ : Y a i ↦ E₀) →ₗ[ℝ] PiLp 2 fun _ : Y a (i + 1) ↦ E₀}

omit [FiniteDimensional ℝ E] in
/-- The jet of a scalar multiple. -/
theorem IsOneLoopJet.const_smul {D D' E₀' V₀' : Type*} [Fintype D] [Fintype D']
    [NormedAddCommGroup E₀'] [InnerProductSpace ℝ E₀'] [AddCommGroup V₀'] [Module ℂ V₀']
    {Y Y' : α → Type*} [∀ a, Fintype (Y a)] [∀ a, Fintype (Y' a)]
    [∀ a, AddAction (Site (K a)) (Y a)] [∀ a, AddAction (Site (K a)) (Y' a)]
    {c : ∀ a, FundamentalChart (Site (K a)) D (Y a)}
    {c' : ∀ a, FundamentalChart (Site (K a)) D' (Y' a)} {e₀' : RealForm E₀' V₀'}
    {ρ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (PiLp 2 fun _ : Y a ↦ E₀)}
    {σ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (PiLp 2 fun _ : Y' a ↦ E₀')}
    {F : ∀ a, Site (K a) → (Fin 4 × Site (K a) → E) →
      PiLp 2 (fun _ : Y a ↦ E₀) →L[ℝ] PiLp 2 fun _ : Y' a ↦ E₀'} {w κ M : ℝ}
    (h : IsOneLoopJet l c c' e₀ e₀' ρ σ F w κ M) (r : ℝ) :
    IsOneLoopJet l c c' e₀ e₀' ρ σ (fun a q B ↦ r • F a q B) w κ (|r| * M) := by
  obtain ⟨A, hA, h0, hd⟩ := h
  refine ⟨_, hA.const_smul r, h0.mono fun a h q ↦ congrArg (r • ·) (h q), hd.mono fun a ha q ↦ ?_⟩
  obtain ⟨_, h, h'⟩ := ha q
  exact ⟨_, h.const_smul r, h'.const_smul r⟩

/-- **The jet of a composite of steps**: if the composites at the field `0` between any two of the
levels are bounded by `R`, and the changes of the steps by `M_i`, to the first order, the composite
has the constant `R + 36 R² Σ_{i<j} M_i`. -/
theorem IsOneLoopJet.seqComp {M : ℕ → ℝ} {R : ℝ}
    (hf : ∀ i (hi : i < j), IsOneLoopJet l (fun a ↦ c a i hi.le) (fun a ↦ c a (i + 1) hi) e₀ e₀
      (fun a ↦ ρ a i) (fun a ↦ ρ a (i + 1)) (fun a q B ↦
        (f a q B i).toContinuousLinearMap - (f a q 0 i).toContinuousLinearMap) 0 0 (M i))
    (h0 : ∀ i k (hik : i ≤ k) (hk : k ≤ j), IsOneLoopVertexFamily (E := E) l
      (fun a ↦ c a i (hik.trans hk)) (fun a ↦ c a k hk) e₀ e₀ (fun a ↦ ρ a i) (fun a ↦ ρ a k)
        (fun a q _ ↦ (seqCompFrom (f a q 0) hik).toContinuousLinearMap) 0 0 R) :
    IsOneLoopJet l (fun a ↦ c a 0 (Nat.zero_le j)) (fun a ↦ c a j le_rfl) e₀ e₀ (fun a ↦ ρ a 0)
      (fun a ↦ ρ a j) (fun a q B ↦ (WilsonLoop.seqComp (f a q B) j).toContinuousLinearMap) 0 0
        (R + 36 * R ^ 2 * ∑ i ∈ Finset.range j, M i) := by
  have hQ (i : ℕ) (hi : i ≤ j) : IsOneLoopVertexFamily (E := E) l (fun a ↦ c a 0 (Nat.zero_le j))
      (fun a ↦ c a i hi) e₀ e₀ (fun a ↦ ρ a 0) (fun a ↦ ρ a i)
        (fun a q _ ↦ (WilsonLoop.seqComp (f a q 0) i).toContinuousLinearMap) 0 0 R :=
    (h0 0 i (Nat.zero_le i) hi).congr fun a q _ ↦ by rw [seqCompFrom_zero]
  have hs (s : Finset (Fin j)) : IsOneLoopJet l (fun a ↦ c a 0 (Nat.zero_le j))
      (fun a ↦ c a j le_rfl) e₀ e₀ (fun a ↦ ρ a 0) (fun a ↦ ρ a j) (fun a q B ↦
        (WilsonLoop.seqComp (f a q 0) j).toContinuousLinearMap + ∑ i ∈ s,
          (seqCompFrom (f a q 0) (Nat.succ_le_of_lt i.2)).toContinuousLinearMap ∘L
            ((f a q B i).toContinuousLinearMap - (f a q 0 i).toContinuousLinearMap) ∘L
              (WilsonLoop.seqComp (f a q 0) i).toContinuousLinearMap) 0 0
        (R + ∑ i ∈ s, 36 * R ^ 2 * M i) := by
    classical
    induction s using Finset.induction_on with
    | empty => simpa using (hQ j le_rfl).isOneLoopJet
    | insert i s hi ih =>
      have h1 := (h0 (i + 1) j (Nat.succ_le_of_lt i.2) le_rfl).isOneLoopJet.comp
        ((hf i i.2).comp (hQ i i.2.le).isOneLoopJet le_rfl le_rfl (add_zero 0)) le_rfl le_rfl
          (add_zero 0)
      refine ((ih.add h1).mono (le_of_eq ?_)).congr fun a q B ↦ ?_
      · rw [Finset.sum_insert hi]
        ring
      · rw [Finset.sum_insert hi, add_assoc, add_comm (Finset.sum _ _)]
  obtain ⟨A, hA, hA0, hd⟩ := hs Finset.univ
  refine ⟨A, hA.mono (le_of_eq ?_), hA0.mono fun a h q ↦ ((h q).symm.trans ?_).symm, ?_⟩
  · rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range (fun i ↦ 36 * R ^ 2 * M i)]
  · exact seqCompJet_self (f a q) 0 j
  · have hdf := (Finset.range j).eventually_all.2 fun i hi ↦
      (hf i (Finset.mem_range.1 hi)).eventually_differentiableAt
    filter_upwards [hd, hdf] with a ha hda q
    obtain ⟨F', h, h'⟩ := ha q
    obtain ⟨F₁, h₁, h₁'⟩ := exists_hasFDerivAt_seqComp (f := f a q) (x₀ := 0) (j := j)
      fun i hi ↦ by
        simpa using (hda i (Finset.mem_range.2 hi) q).add_const (f a q 0 i).toContinuousLinearMap
    obtain rfl := h₁'.unique h
    exact ⟨_, h₁, h'⟩

end CoreLean.WilsonLoop
