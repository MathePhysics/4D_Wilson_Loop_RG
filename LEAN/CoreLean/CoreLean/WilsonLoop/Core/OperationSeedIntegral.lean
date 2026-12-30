module

public import CoreLean.WilsonLoop.Core.LocalTermsTheorem
public import CoreLean.WilsonLoop.Core.SummedFactors

/-!
# The integral of an individual seed

Core (`BALABAN_CORE.tex`), `lem:operation-seeds`(iii), `eq:component-operation`.
We use the reference fields of `OperationTerms.MassLe`, including the density of the old
component in the measure. The estimates use the nonnegative integral and require no
measurability of the lumped term in its pending variables.
-/

@[expose] public section

open Finset MeasureTheory
open scoped Classical ENNReal NNReal

noncomputable section

namespace CoreLean.WilsonLoop.StepFrame

open CubeGrid Label

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  {C : CubeSystem} {n : ℕ} {Φ : StepFrame C G} {hL : 28 ≤ C.L}
  {op : ℕ → ROperationParams} {ν : LumpedNumbers}

namespace OperationTerms

variable {t : FormedTerm C G n} {ρ : t.1.label.RChoice}
  {r : Finset (C.pi n t.1.label.ord_le).Idx → SignedPerm (Fin 4)}
  {𝒯 : OperationTerms t (op n) ρ} {X : ρ.treated}

/-- The arguments of the lumped term of a seed in `lem:operation-seeds`. -/
abbrev SeedPoint {P : ROperationParams} (𝒯 : OperationTerms t P ρ) (X : ρ.treated) :=
  BdArgs N C.size n ((𝒯.lumped X).term.support {(𝒯.lumped X).cube})

/-- The complex integrand at a point of the domain of `eq:component-operation`, extended
by zero off the operation points and the arguments of the integral. -/
def seedWeight (Φ : StepFrame C G) (hL : 28 ≤ C.L) (op : ℕ → ROperationParams) (ν : LumpedNumbers)
    (𝒯 : OperationTerms t (op n) ρ)
    (r : Finset (C.pi n t.1.label.ord_le).Idx → SignedPerm (Fin 4)) (X : ρ.treated)
    (x : t.1.Field) (V : GField G (C.cellNum n)) (ψ : t.2.RField (op n) ρ X.1)
    (q : 𝒯.SeedPoint X) : ℂ :=
  let y := replaceField (t := t) (ρ := ρ) (op n) ⟨X.1, ρ.treated_subset X.2⟩ x V ψ
  let p := operationPending t (op n) ρ y.1 y.2
  if Φ.IsOperationPoint hL op ν t r ρ y.1 y.2 ∧ q ∈ 𝒯.lumpedArguments Φ hL op X (t.1.fluct y.1) p then
    ((t.1.label.boxDensityCutoff (op n) X.1 (Φ.c.stageNumbers Φ.s.g) (r X) ν.smallness y.2 *
        t.1.operationTestFactor (op n) hL (Φ.c.stageNumbers Φ.s.g) X.1 (r X) ν.smallness y.1 : ℝ) : ℂ) *
      Complex.exp ((𝒯.lumped X).term {(𝒯.lumped X).cube} q.1 (t.1.fluct y.1) p q.2.1 q.2.2)
  else 0

/-- The density of the old component at fixed exterior fields. -/
def seedOldWeight (t : FormedTerm C G n) (P : ROperationParams) (ρ : t.1.label.RChoice)
    (X : ρ.treated) (x : t.1.Field) (ψ : t.2.RField P ρ X.1) : ℝ≥0 :=
  t.2.weight X.1 (t.1.toBlock (t.2.replace ⟨X.1, ρ.treated_subset X.2⟩ x ψ.1)) ψ.1

/-- The measure of a seed in `lem:operation-seeds` in the fields of `MassLe`.
Each orientation has the coefficient `1/384`. -/
def seedMeasure (t : FormedTerm C G n) (P : ROperationParams) (ρ : t.1.label.RChoice)
    (X : ρ.treated) (x : t.1.Field) : Measure (Σ _ : SignedPerm (Fin 4), t.2.RField P ρ X.1) :=
  Measure.sigma fun R ↦ (384 : ℝ≥0)⁻¹ •
    (t.2.refMeasure P ρ (fun _ ↦ R) X.1).withDensity (fun ψ ↦ seedOldWeight t P ρ X x ψ)

instance (t : FormedTerm C G n) (P : ROperationParams) (ρ : t.1.label.RChoice)
    (X : ρ.treated) (x : t.1.Field) : SigmaFinite (seedMeasure t P ρ X x) := by
  unfold seedMeasure
  infer_instance

/-- **The pointwise bound before integration** (Core, `lem:operation-seeds`(iii)).
The supremum in the component estimate includes the selected argument. -/
theorem norm_seedWeight_le (x : t.1.Field) (V : GField G (C.cellNum n))
    (ψ : t.2.RField (op n) ρ X.1) (q : 𝒯.SeedPoint X) :
    (seedOldWeight t (op n) ρ X x ψ : ℝ≥0∞) * ENNReal.ofReal ‖𝒯.seedWeight Φ hL op ν r X x V ψ q‖ ≤ 𝒯.integrand Φ hL op ν r X x V ψ := by
  simp only [seedWeight]
  split_ifs with h
  · simp only [integrand, h.1, ↓reduceIte]
    have h0 := fun (y : t.1.Field) (W : GField G (C.cellNum n)) ↦
      mul_nonneg (t.1.label.boxDensityCutoff_nonneg (P := op n) (X := X.1)
        (𝔫 := Φ.c.stageNumbers Φ.s.g) (R := r X) (s := ν.smallness) W)
        (t.1.operationTestFactor_mem_Icc (op n) hL (Φ.c.stageNumbers Φ.s.g)
          (X := X.1) (R := r X) (s := ν.smallness) y).1
    rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_of_nonneg (h0 _ _),
      ENNReal.ofReal_mul (h0 _ _), ← mul_assoc]
    exact mul_le_mul' le_rfl (le_iSup_of_le q (le_iSup_of_le h.2 le_rfl))
  · simp

/-- The estimate of `eq:component-operation` on one part of the seed space, with no
extra function of the Haar variables. -/
theorem MassLe.lintegral_seedWeight_le {M : ℝ≥0∞} (h : 𝒯.MassLe Φ hL op ν r X M)
    (x : t.1.Field) (V : GField G (C.cellNum n)) (q : t.2.RField (op n) ρ X.1 → 𝒯.SeedPoint X) :
    ∫⁻ ψ, ENNReal.ofReal ‖𝒯.seedWeight Φ hL op ν r X x V ψ (q ψ)‖
      ∂(t.2.refMeasure (op n) ρ r X.1).withDensity (fun ψ ↦ seedOldWeight t (op n) ρ X x ψ) ≤ M := by
  obtain ⟨H, -, hH, hI⟩ := h x V
  have h1 := hI (fun _ ↦ 1) measurable_const
  simp only [one_mul, lintegral_const, measure_univ, mul_one] at h1
  have hmeas : Measurable (seedOldWeight t (op n) ρ X x) :=
    (t.2.measurable_weight X.1).comp ((t.1.measurable_toBlock.comp
      ((t.2.measurable_replace ⟨X.1, ρ.treated_subset X.2⟩ x).comp measurable_fst)).prodMk measurable_fst)
  refine (lintegral_withDensity_le_lintegral_mul _ hmeas.coe_nnreal_ennreal _).trans ?_
  exact (lintegral_mono fun ψ ↦ (norm_seedWeight_le x V ψ (q ψ)).trans (hH ψ)).trans h1

end OperationTerms

namespace Run

open OperationTerms

variable {K : StepConsts G} {hk : n < C.k} {𝓡 : Φ.Run op hL ν K n hk.le}
  {ϱ : IndexedDensity C G (n + 1) hk} {heM₁ : Φ.c.minimiser.eM₁ ≤ C.mT + C.k}
  {E₁ β' CM e α κ' : ℝ} {𝔠 : CreditData}

/-- **The mass of a single seed**, averaged over its orientations (Core,
`lem:operation-seeds`(iii)). The cost is the one supplied by `Run.HasLocalTerms`.
The reserve is taken at the new order by monotonicity. -/
theorem HasLocalTerms.operationSeedMass (H : 𝓡.HasLocalTerms heM₁ E₁ β' CM e α κ' ϱ)
    (hnext : 𝓡.IsNext hk ϱ) (hΦ : Φ.IsSummedSystem op hL ν K heM₁ E₁ β' 𝔠)
    (i : ϱ.density.Index) (ρ : (ϱ.density.term i).label.SmallOldChoice
      (op (n + 1)).toOperationParams (ϱ.oldComponents (op (n + 1)) i))
    (X : ρ.choice.treated)
    (r : SignedPerm (Fin 4) → (ϱ.density.term i).label.Orientations (ϱ.oldComponents (op (n + 1)) i))
    (hr : ∀ R, (r R).extend X.1 = R)
    (x : (ϱ.density.term i).Field) (V : GField G (C.cellNum (n + 1))) :
    let T := fun R ↦ H.choose_spec.choose i (r R, ρ)
    ∀ q : ∀ R, (ϱ.form i).RField (op (n + 1)) ρ.choice X.1 → (T R).SeedPoint X,
      ∫⁻ ψ, ENNReal.ofReal ‖(T ψ.1).seedWeight Φ hL op ν (r ψ.1).extend X x V ψ.2 (q ψ.1 ψ.2)‖
        ∂seedMeasure (ϱ.formed i) (op (n + 1)) ρ.choice X x ≤
      ENNReal.ofReal (Real.exp (CM * ((op (n + 1)).depth + 1) * logInv (Φ.s.ĝ (n + 1)) ^ e -
        𝔠.reserve Φ.s (n + 1))) := by
  intro T q
  obtain ⟨l, hl, hi⟩ := exists_isLineage hnext i
  obtain ⟨hh, ⟨Y, hY, hF⟩, -⟩ := (hasFreshFactors hΦ 𝓡 hnext).old l i hl hi X.1
    (ρ.treated_subset X.2)
  unfold seedMeasure
  rw [Measure.lintegral_sigma, tsum_fintype]
  refine (sum_le_sum (g := fun _ ↦ (384 : ℝ≥0∞)⁻¹ *
    ENNReal.ofReal (Real.exp (CM * ((op (n + 1)).depth + 1) * logInv (Φ.s.ĝ (n + 1)) ^ e -
      𝔠.reserve Φ.s (n + 1)))) ?_).trans_eq ?_
  · intro R _
    rw [lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul, ENNReal.coe_inv (by norm_num)]
    rw [show ((384 : ℝ≥0) : ℝ≥0∞) = 384 by norm_num]
    obtain ⟨hh', Z, hZ, hm⟩ := H.choose_spec.choose_spec.2.2 i (r R, ρ) l hl hi X
    obtain rfl : Z = Y := Subtype.ext (unionSites_inj.1 (hZ.trans hY.symm))
    have h1 := MassLe.lintegral_seedWeight_le hm x V (q R)
    have hμ : (ϱ.form i).refMeasure (op (n + 1)) ρ.choice (fun _ ↦ R) X.1 =
        (ϱ.form i).refMeasure (op (n + 1)) ρ.choice (r R).extend X.1 := by
      unfold DensityTerm.ComponentForm.refMeasure
      rw [hr]
    erw [hμ]
    refine mul_le_mul' le_rfl (h1.trans ((mul_le_mul' hF le_rfl).trans ?_))
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by
      linarith only [hΦ.reserve_anti _ _ (Nat.le_succ_of_le hh) hk]))
  · rw [sum_const, card_univ, card_signedPerm, nsmul_eq_mul, ← mul_assoc]
    norm_num [ENNReal.mul_inv_cancel]

end Run

section Families

variable {S : Type*} {Ω : S → Type*} (w : ∀ σ, Ω σ → ℂ)

/-- The product of the individual seed weights in `lem:operation-seeds`(iv). -/
def seedFamilyWeight (F : Finset S) (ω : ∀ σ : F, Ω σ) : ℂ :=
  ∏ σ : F, w σ (ω σ)

/-- The weight of the empty family in `def:seed-data`(iv). -/
theorem seedFamilyWeight_empty (ω : ∀ σ : (∅ : Finset S), Ω σ) :
    seedFamilyWeight w ∅ ω = 1 := by
  simp [seedFamilyWeight]

/-- The majorisation of `def:seed-data`(iv) is an equality with the absolute weights. -/
theorem norm_seedFamilyWeight (F : Finset S) (ω : ∀ σ : F, Ω σ) :
    ‖seedFamilyWeight w F ω‖ = ∏ σ : F, ‖w σ (ω σ)‖ := by
  exact norm_prod _ _

/-- Multiplicativity in `lem:operation-seeds`(iv), for disjoint families. In particular
this applies to families which are apart by `Cubes.SeedSystem.Apart.disjoint`. -/
theorem seedFamilyWeight_union [DecidableEq S] {F E : Finset S} (hd : Disjoint F E)
    (ω : ∀ σ : ↥(F ∪ E), Ω σ) :
    seedFamilyWeight w (F ∪ E) ω =
      seedFamilyWeight w F (restrict₂ (π := Ω) subset_union_left ω) *
      seedFamilyWeight w E (restrict₂ (π := Ω) subset_union_right ω) := by
  let f := fun σ ↦ if h : σ ∈ F ∪ E then w σ (ω ⟨σ, h⟩) else 1
  have hp (A : Finset S) (hA : A ⊆ F ∪ E) :
      seedFamilyWeight w A (restrict₂ (π := Ω) hA ω) = ∏ σ ∈ A, f σ := by
    rw [← prod_coe_sort]
    refine prod_congr rfl fun σ _ ↦ ?_
    unfold f
    rw [dite_eq_left (hA σ.2)]
    rfl
  rw [hp F, hp E, ← prod_union hd]
  exact hp (F ∪ E) Subset.rfl

end Families

end CoreLean.WilsonLoop.StepFrame

end
