module

public import CoreLean.WilsonLoop.Core.ExplicitOpen
public import CoreLean.WilsonLoop.Core.FlowBaseFamily
public import CoreLean.WilsonLoop.Core.PairBoxHull

/-!
# The explicit conditions near the segment

Core, `prop:chain-membership`(iii): the pairs of a holomorphic family which satisfy the explicit conditions at the points of the segment from `-i` to `i` satisfy them, with larger numbers, at all points near the segment.

* `ExplicitConditions.eventually_of_segment`: the explicit conditions, for a family of all the forms.
* `IsBaseForm.eventually_of_segment`: the bounds of the form of the base.
-/

@[expose] public section

open Set Filter
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Lattices SeqDom SequenceAverages SequenceOperators RetainedSmallField LatticePaths Transports PairConcrete AverageHolo ParamExp

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : SeqDom} {Ω : ℕ → Set (Tor (ellT S.L S.mT))} {j : ℕ} {X : Set (Tor (ellT S.L S.mT))}

/-- The sites of the cells at the two ends of a box in `X` are sites of `X`. -/
theorem ofs_mem_fineSet_of_mem_offsets {O : Finset (Fin 4 → ℤ)} (hO : O.Nonempty) {x x' : Site (SequenceAverages.N0 S)} (h : pairBox S O hO x x' ⊆ X) {o : Fin 4 → ℤ} (ho : o ∈ O) : ofs x o ∈ fineSet S X ∧ ofs x' o ∈ fineSet S X := by
  refine ⟨ofs_mem_fineSet_of_pairBox_subset hO h (subset_boxHull _ (.inl ho)), ?_⟩
  have h₁ := ofs_mem_fineSet_of_pairBox_subset hO h (z := displacement x x' + o) (subset_boxHull _ (.inr ⟨o, ho, rfl⟩))
  have h₂ : ofs x (displacement x x' + o) = ofs x' o := by
    conv_rhs => rw [← ofs_displacement x x']
    funext ν
    simp only [ofs, Pi.add_apply]
    push_cast
    ring
  rwa [h₂] at h₁

/-- The plaquettes at the two ends of a box in `X` are plaquettes of `X`. -/
theorem plaqIn_of_pairBox_subset {μ ν : Fin 4} {x x' : Site (SequenceAverages.N0 S)} (h : pairBox S (squareOffsets μ ν) (squareOffsets_nonempty μ ν) x x' ⊆ X) : PlaqIn (fineSet S X) μ ν x ∧ PlaqIn (fineSet S X) μ ν x' := by
  have key {o : Fin 4 → ℤ} (ho : o ∈ squareOffsets μ ν) := ofs_mem_fineSet_of_mem_offsets (squareOffsets_nonempty μ ν) h ho
  have e₀ (y : Site (SequenceAverages.N0 S)) : ofs y 0 = y := ofs_zero y
  have e₁ (y : Site (SequenceAverages.N0 S)) (κ : Fin 4) : ofs y (Pi.single κ 1) = y + unit _ κ := by
    funext ν
    by_cases hν : ν = κ <;> simp [ofs, unit, hν]
  have e₂ (y : Site (SequenceAverages.N0 S)) : ofs y (Pi.single μ 1 + Pi.single ν 1) = y + unit _ μ + unit _ ν := by
    rw [← e₁ y μ, ← e₁ _ ν]
    funext κ
    simp only [ofs, Pi.add_apply]
    push_cast
    ring
  have k₀ := key (o := 0) (by simp [squareOffsets])
  have k₁ := key (o := Pi.single μ 1) (by simp [squareOffsets])
  have k₂ := key (o := Pi.single ν 1) (by simp [squareOffsets])
  have k₃ := key (o := Pi.single μ 1 + Pi.single ν 1) (by simp [squareOffsets])
  rw [e₀, e₀] at k₀
  rw [e₁, e₁] at k₁ k₂
  rw [e₂, e₂] at k₃
  exact ⟨⟨k₀.1, k₁.1, k₂.1, k₃.1⟩, k₀.2, k₁.2, k₂.2, k₃.2⟩

/-- The shortest paths between two sites are finite in number. -/
theorem finite_isShortest (x x' : Site (SequenceAverages.N0 S)) : {γ : List (Bond (SequenceAverages.N0 S)) | IsShortest x x' γ}.Finite :=
  (List.finite_length_eq (Bond (SequenceAverages.N0 S)) (d1 x x')).subset fun _ hγ ↦ hγ.2.2

/-- **The explicit conditions near the segment** (Core, `prop:chain-membership`(iii)): a family of pairs over one gauge field with holomorphic forms, which satisfies the explicit conditions on the segment from `-i` to `i` with the factors `d'`, satisfies them near every point of the segment with larger factors `d`. -/
theorem ExplicitConditions.eventually_of_segment (hG : G.LieInput) {βd CJ : ℝ} (hCJ : 0 < CJ) {d' d ρ₀ ρ₁ : ℕ → ℝ} (h₀ : ∀ i ≤ j, d' i * ρ₀ i < d i * ρ₀ i) (h₁ : ∀ i ≤ j, d' i * ρ₁ i < d i * ρ₁ i)
    {Ub : ℂ → Config N (SequenceAverages.N0 S)} {J : ℂ → Form1 N (SequenceAverages.N0 S)} {F : ℂ → BaseForms N S} {U : Config N (SequenceAverages.N0 S)}
    (h : ∀ t ∈ Icc (-1 : ℝ) 1, ExplicitConditions S G βd Ω j X d' ρ₀ ρ₁ CJ (Ub (t * Complex.I)) (J (t * Complex.I)) U (F (t * Complex.I)).A (F (t * Complex.I)).K (F (t * Complex.I)).ψ (F (t * Complex.I)).p)
    {y : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1) (hUb : ∀ μ x, AnalyticAt ℂ (fun z ↦ (Ub z μ x : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I)) (hUbG : ∀ᶠ z in 𝓝 ((y : ℂ) * Complex.I), ∀ μ x, Ub z μ x ∈ G.complexified)
    (hJ : ∀ μ x, AnalyticAt ℂ (fun z ↦ J z μ x) (y * Complex.I)) (hF : FormsAnalyticAt X F (y * Complex.I)) :
    ∀ᶠ z in 𝓝 ((y : ℂ) * Complex.I), ExplicitConditions S G βd Ω j X d ρ₀ ρ₁ CJ (Ub z) (J z) U (F z).A (F z).K (F z).ψ (F z).p := by
  have hy₀ := h y hy
  have h₂ (i : ℕ) (hi : i ≤ j) : d' i * (ρ₀ i / CJ) < d i * (ρ₀ i / CJ) := by
    rw [← mul_div_assoc, ← mul_div_assoc]
    exact div_lt_div_of_pos_right (h₀ i hi) hCJ
  have hUc : ContinuousAt Ub (y * Complex.I) := continuousAt_pi.2 fun μ ↦ continuousAt_pi.2 fun x ↦ RetainedUnit.continuousAt_units (hUb μ x).continuousAt
  have hUcst (μ x) : AnalyticAt ℂ (fun _ : ℂ ↦ (U μ x : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I) := analyticAt_const
  -- the identities and the values of the forms
  have e₁ : ∀ᶠ z in 𝓝 ((y : ℂ) * Complex.I), ∀ μ x, x ∈ bondsOf (fineSet S X) μ → Ub z μ x = expU ((Complex.I * aC S) • (F z).A μ x) * U μ x ∧ (F z).A μ x ∈ G.lieC := by
    refine eventually_all.2 fun μ ↦ eventually_all.2 fun x ↦ eventually_imp_distrib_left.2 fun hx ↦ ?_
    have k₁ := eventually_eq_of_segment (g := fun z ↦ ((expU ((Complex.I * aC S) • (F z).A μ x) * U μ x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ)) hy (hUb μ x) ((analyticAt_expU (hF.A μ x hx) (Complex.I * aC S)).fun_mul (hUcst μ x)) fun t ht ↦ congrArg Units.val ((h t ht).rep μ x hx)
    filter_upwards [k₁, eventually_mem_lieC hG hy (hF.A μ x hx) fun t ht ↦ (h t ht).form_mem μ x hx] with z h₁ h₂
    exact ⟨Units.ext h₁, h₂⟩
  have e₂ : ∀ᶠ z in 𝓝 ((y : ℂ) * Complex.I), ∀ μ ν x, μ ≠ ν → PlaqIn (fineSet S X) μ ν x → (F z).K μ ν x ∈ G.lieC ∧ (F z).K ν μ x = -(F z).K μ ν x := by
    refine eventually_all.2 fun μ ↦ eventually_all.2 fun ν ↦ eventually_all.2 fun x ↦ eventually_imp_distrib_left.2 fun hμν ↦ eventually_imp_distrib_left.2 fun hx ↦ ?_
    exact (eventually_mem_lieC hG hy (hF.K μ ν x hμν hx) fun t ht ↦ (h t ht).K_mem μ ν x hμν hx).and
      (eventually_eq_of_segment (g := fun z ↦ -(F z).K μ ν x) hy (hF.K ν μ x hμν.symm (plaqIn_comm.1 hx)) (hF.K μ ν x hμν hx).fun_neg fun t ht ↦ (h t ht).K_skew μ ν x hμν hx)
  have e₃ : ∀ᶠ z in 𝓝 ((y : ℂ) * Complex.I), ∀ x ∈ fineSet S X, (F z).ψ x ∈ G.lieC :=
    eventually_all.2 fun x ↦ eventually_imp_distrib_left.2 fun hx ↦ eventually_mem_lieC hG hy (hF.ψ x hx) fun t ht ↦ (h t ht).ψ_mem x hx
  have hD {μ : Fin 4} {x : Site (SequenceAverages.N0 S)} (hx : IsInteriorBond S (fineSet S X) μ x) : AnalyticAt ℂ (fun z ↦ Ds2 (aC S) U (F z).K μ x + D0 (aC S) U (F z).ψ μ x + (F z).p μ x) (y * Complex.I) := by
    refine (AnalyticAt.fun_add ?_ ?_).fun_add (hF.p μ x hx)
    · simp only [Ds2]
      refine Finset.analyticAt_fun_sum _ fun ν _ ↦ ?_
      by_cases hν : ν ≠ μ
      · simp only [hν, ne_eq, not_false_eq_true, ↓reduceIte, Dbw]
        have k₁ := hF.K ν μ x hν (plaqIn_comm.1 (hx.2 ν hν).1)
        have k₂ := hF.K ν μ (x - unit _ ν) hν (plaqIn_comm.1 (hx.2 ν hν).2)
        exact ((SFBounds.Ad_analyticAt (W := fun _ : ℂ ↦ U.val ⟨x, ν, false⟩) analyticAt_const k₂).fun_sub k₁).fun_const_smul
      · simp only [hν, ↓reduceIte]
        exact analyticAt_const
    · simp only [D0, Dfw]
      exact ((SFBounds.Ad_analyticAt (W := fun _ : ℂ ↦ U μ x) analyticAt_const (hF.ψ _ hx.1.2)).fun_sub (hF.ψ x hx.1.1)).fun_const_smul
  have e₄ : ∀ᶠ z in 𝓝 ((y : ℂ) * Complex.I), ∀ μ x, IsInteriorBond S (fineSet S X) μ x → (F z).p μ x ∈ G.lieC ∧ J z μ x = Ds2 (aC S) U (F z).K μ x + D0 (aC S) U (F z).ψ μ x + (F z).p μ x := by
    refine eventually_all.2 fun μ ↦ eventually_all.2 fun x ↦ eventually_imp_distrib_left.2 fun hx ↦ ?_
    exact (eventually_mem_lieC hG hy (hF.p μ x hx) fun t ht ↦ (h t ht).p_mem μ x hx).and (eventually_eq_of_segment hy (hJ μ x) (hD hx) fun t ht ↦ (h t ht).second μ x hx)
  -- the bounds of the configuration and of the first form
  have b₁ : ∀ᶠ z in 𝓝 ((y : ℂ) * Complex.I), ∀ i ∈ Iic j, ∀ x, InLayer S Ω j i x → ∀ μ ν, μ ≠ ν → PlaqIn (fineSet S X) μ ν x → hs ((plaq (Ub z) μ ν x : Matrix (Fin N) (Fin N) ℂ) - 1) ≤ d i * ρ₀ i * (a0 S / sp S.L S.k i) ^ 2 := by
    refine (eventually_all_finite (finite_Iic j)).2 fun i hi ↦ eventually_all.2 fun x ↦ eventually_imp_distrib_left.2 fun hx ↦ eventually_all.2 fun μ ↦ eventually_all.2 fun ν ↦ eventually_imp_distrib_left.2 fun hμν ↦ eventually_imp_distrib_left.2 fun hP ↦ ?_
    have hc : ContinuousAt (fun z ↦ hs ((plaq (Ub z) μ ν x : Matrix (Fin N) (Fin N) ℂ) - 1)) (y * Complex.I) :=
      continuous_hs.continuousAt.comp ((Units.continuous_val.continuousAt.comp ((RetainedUnit.continuous_hol (N := N) (plaqPath μ ν x)).continuousAt.comp hUc)).sub continuousAt_const)
    exact eventually_le_of_lt hc (hy₀.plaq_pair i x hx μ ν hμν hP) (mul_lt_mul_of_pos_right (h₀ i hi) (pow_pos (div_pos (a0_pos S) (Lattices.sp_pos S.Lpos i)) 2))
  have b₂ : ∀ᶠ z in 𝓝 ((y : ℂ) * Complex.I), ∀ i ∈ Iic j, ∀ x, InLayer S Ω j i x → ∀ μ, x ∈ bondsOf (fineSet S X) μ → sp S.L S.k i * ‖(F z).A μ x‖ ≤ d i * ρ₁ i := by
    refine (eventually_all_finite (finite_Iic j)).2 fun i hi ↦ eventually_all.2 fun x ↦ eventually_imp_distrib_left.2 fun hx ↦ eventually_all.2 fun μ ↦ eventually_imp_distrib_left.2 fun hb ↦ ?_
    exact eventually_le_of_lt ((hF.A μ x hb).continuousAt.norm.const_mul (sp S.L S.k i)) (hy₀.form_sup i x hx μ hb) (h₁ i hi)
  have b₃ : ∀ᶠ z in 𝓝 ((y : ℂ) * Complex.I), ∀ i ∈ Iic j, ∀ x, InLayer S Ω j i x → ∀ μ ν, PlaqIn (fineSet S X) μ ν x → sp S.L S.k i ^ 2 * ‖gradU (aC S) U (F z).A (μ, ν) x‖ ≤ d i * ρ₁ i := by
    refine (eventually_all_finite (finite_Iic j)).2 fun i hi ↦ eventually_all.2 fun x ↦ eventually_imp_distrib_left.2 fun hx ↦ eventually_all.2 fun μ ↦ eventually_all.2 fun ν ↦ eventually_imp_distrib_left.2 fun hP ↦ ?_
    exact eventually_le_of_lt ((continuousAt_gradU (A := fun z ↦ (F z).A) (fun μ x hx ↦ (hF.A μ x hx).continuousAt) U hP).norm.const_mul (sp S.L S.k i ^ 2)) (hy₀.form_grad i x hx μ ν hP) (h₁ i hi)
  -- the bounds of the forms of the second entry
  have b₄ : ∀ᶠ z in 𝓝 ((y : ℂ) * Complex.I), ∀ i ∈ Iic j, ∀ x, InLayer S Ω j i x → ∀ μ, IsInteriorBond S (fineSet S X) μ x → sp S.L S.k i ^ 3 * ‖(F z).p μ x‖ ≤ d i * (ρ₀ i / CJ) := by
    refine (eventually_all_finite (finite_Iic j)).2 fun i hi ↦ eventually_all.2 fun x ↦ eventually_imp_distrib_left.2 fun hx ↦ eventually_all.2 fun μ ↦ eventually_imp_distrib_left.2 fun hb ↦ ?_
    exact eventually_le_of_lt ((hF.p μ x hb).continuousAt.norm.const_mul (sp S.L S.k i ^ 3)) (hy₀.p_sup i x hx μ hb) (h₂ i hi)
  have b₅ : ∀ᶠ z in 𝓝 ((y : ℂ) * Complex.I), ∀ i ∈ Iic j, ∀ x, InLayer S Ω j i x → ∀ μ ν, μ ≠ ν → PlaqIn (fineSet S X) μ ν x → sp S.L S.k i ^ 2 * ‖(F z).K μ ν x‖ ≤ d i * (ρ₀ i / CJ) := by
    refine (eventually_all_finite (finite_Iic j)).2 fun i hi ↦ eventually_all.2 fun x ↦ eventually_imp_distrib_left.2 fun hx ↦ eventually_all.2 fun μ ↦ eventually_all.2 fun ν ↦ eventually_imp_distrib_left.2 fun hμν ↦ eventually_imp_distrib_left.2 fun hP ↦ ?_
    exact eventually_le_of_lt ((hF.K μ ν x hμν hP).continuousAt.norm.const_mul (sp S.L S.k i ^ 2)) (hy₀.K_sup i x hx μ ν hμν hP) (h₂ i hi)
  have b₆ : ∀ᶠ z in 𝓝 ((y : ℂ) * Complex.I), ∀ i ∈ Iic j, ∀ x, InLayer S Ω j i x → x ∈ fineSet S X → sp S.L S.k i ^ 2 * ‖(F z).ψ x‖ ≤ d i * (ρ₀ i / CJ) := by
    refine (eventually_all_finite (finite_Iic j)).2 fun i hi ↦ eventually_all.2 fun x ↦ eventually_imp_distrib_left.2 fun hx ↦ eventually_imp_distrib_left.2 fun hX ↦ ?_
    exact eventually_le_of_lt ((hF.ψ x hX).continuousAt.norm.const_mul (sp S.L S.k i ^ 2)) (hy₀.ψ_sup i x hx hX) (h₂ i hi)
  have hAd {f g : ℂ → Matrix (Fin N) (Fin N) ℂ} (hf : AnalyticAt ℂ f (y * Complex.I)) (hg : AnalyticAt ℂ g (y * Complex.I)) (V : (Matrix (Fin N) (Fin N) ℂ)ˣ) (u v : ℝ) : ContinuousAt (fun z ↦ u * (v * ‖Ad V (f z) - g z‖)) (y * Complex.I) :=
    (((((continuousAt_const (y := (V : Matrix (Fin N) (Fin N) ℂ))).mul hf.continuousAt).mul (continuousAt_const (y := (V⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ).val))).sub hg.continuousAt).norm.const_mul v).const_mul u
  have b₇ : ∀ᶠ z in 𝓝 ((y : ℂ) * Complex.I), ∀ i ∈ Iic j, ∀ x, InLayer S Ω j i x → ∀ μ ν x', ∀ γ ∈ {γ : List (Bond (SequenceAverages.N0 S)) | IsShortest x x' γ}, μ ≠ ν → pairBox S (squareOffsets μ ν) (squareOffsets_nonempty μ ν) x x' ⊆ X → x ≠ x' → d1 x x' ≤ S.L ^ i →
      sp S.L S.k i ^ 2 * (((d1 x x' : ℝ) / (S.L : ℝ) ^ i) ^ (-βd) * ‖Ad (U.hol γ) ((F z).K μ ν x') - (F z).K μ ν x‖) ≤ d i * (ρ₀ i / CJ) := by
    refine (eventually_all_finite (finite_Iic j)).2 fun i hi ↦ eventually_all.2 fun x ↦ eventually_imp_distrib_left.2 fun hx ↦ eventually_all.2 fun μ ↦ eventually_all.2 fun ν ↦ eventually_all.2 fun x' ↦ (eventually_all_finite (finite_isShortest x x')).2 fun γ hγ ↦
      eventually_imp_distrib_left.2 fun hμν ↦ eventually_imp_distrib_left.2 fun hB ↦ eventually_imp_distrib_left.2 fun hne ↦ eventually_imp_distrib_left.2 fun hd ↦ ?_
    obtain ⟨k₁, k₂⟩ := plaqIn_of_pairBox_subset hB
    exact eventually_le_of_lt (hAd (hF.K μ ν x' hμν k₂) (hF.K μ ν x hμν k₁) (U.hol γ) _ _) (hy₀.K_holder i x hx μ ν x' γ hμν hB hne hd hγ) (h₂ i hi)
  have b₈ : ∀ᶠ z in 𝓝 ((y : ℂ) * Complex.I), ∀ i ∈ Iic j, ∀ x, InLayer S Ω j i x → ∀ x', ∀ γ ∈ {γ : List (Bond (SequenceAverages.N0 S)) | IsShortest x x' γ}, pairBox S siteOffsets siteOffsets_nonempty x x' ⊆ X → x ≠ x' → d1 x x' ≤ S.L ^ i →
      sp S.L S.k i ^ 2 * (((d1 x x' : ℝ) / (S.L : ℝ) ^ i) ^ (-βd) * ‖Ad (U.hol γ) ((F z).ψ x') - (F z).ψ x‖) ≤ d i * (ρ₀ i / CJ) := by
    refine (eventually_all_finite (finite_Iic j)).2 fun i hi ↦ eventually_all.2 fun x ↦ eventually_imp_distrib_left.2 fun hx ↦ eventually_all.2 fun x' ↦ (eventually_all_finite (finite_isShortest x x')).2 fun γ hγ ↦
      eventually_imp_distrib_left.2 fun hB ↦ eventually_imp_distrib_left.2 fun hne ↦ eventually_imp_distrib_left.2 fun hd ↦ ?_
    obtain ⟨k₁, k₂⟩ := ofs_mem_fineSet_of_mem_offsets (o := 0) siteOffsets_nonempty hB (by simp [siteOffsets])
    rw [ofs_zero] at k₁ k₂
    exact eventually_le_of_lt (hAd (hF.ψ x' k₂) (hF.ψ x k₁) (U.hol γ) _ _) (hy₀.ψ_holder i x hx x' γ hB hne hd hγ) (h₂ i hi)
  filter_upwards [hUbG, e₁, e₂, e₃, e₄, b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈] with z hG' e₁ e₂ e₃ e₄ b₁ b₂ b₃ b₄ b₅ b₆ b₇ b₈
  exact {
    rep := fun μ x hx ↦ (e₁ μ x hx).1
    real_mem := hy₀.real_mem
    pair_mem := hG'
    form_mem := fun μ x hx ↦ (e₁ μ x hx).2
    plaq_real := fun i x hx μ ν hμν hP ↦ (hy₀.plaq_real i x hx μ ν hμν hP).trans (mul_le_mul_of_nonneg_right (h₀ i hx.le).le (sq_nonneg _))
    plaq_pair := fun i x hx ↦ b₁ i hx.le x hx
    form_sup := fun i x hx ↦ b₂ i hx.le x hx
    form_grad := fun i x hx ↦ b₃ i hx.le x hx
    K_mem := fun μ ν x hμν hx ↦ (e₂ μ ν x hμν hx).1
    ψ_mem := e₃
    p_mem := fun μ x hx ↦ (e₄ μ x hx).1
    K_skew := fun μ ν x hμν hx ↦ (e₂ μ ν x hμν hx).2
    second := fun μ x hx ↦ (e₄ μ x hx).2
    K_sup := fun i x hx ↦ b₅ i hx.le x hx
    K_holder := fun i x hx μ ν x' γ hμν hB hne hd hγ ↦ b₇ i hx.le x hx μ ν x' γ hγ hμν hB hne hd
    ψ_sup := fun i x hx ↦ b₆ i hx.le x hx
    ψ_holder := fun i x hx x' γ hB hne hd hγ ↦ b₈ i hx.le x hx x' γ hγ hB hne hd
    p_sup := fun i x hx ↦ b₄ i hx.le x hx }

/-- **The form of the base near the segment** (Core, `def:chain-base`(iii), `prop:chain-membership`(iii)): a holomorphic family of forms with the bounds of a base on the segment from `-i` to `i` has them near every point of the segment with larger numbers, for the configurations `e^{ia₀𝐒}U`. -/
theorem IsBaseForm.eventually_of_segment (hG : G.LieInput) {β : ℝ} {t' t : ℕ → ℝ} (ht : ∀ i ≤ j, t' i < t i) {W : ℂ → Config N (SequenceAverages.N0 S)} {B : ℂ → Form1 N (SequenceAverages.N0 S)} {U : Config N (SequenceAverages.N0 S)}
    (h : ∀ s ∈ Icc (-1 : ℝ) 1, IsBaseForm G β Ω j X t' (W (s * Complex.I)) U (B (s * Complex.I))) {y : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1) (hB : ∀ μ, ∀ x ∈ bondsOf (fineSet S X) μ, AnalyticAt ℂ (fun z ↦ B z μ x) (y * Complex.I)) :
    ∀ᶠ z in 𝓝 ((y : ℂ) * Complex.I), IsBaseForm G β Ω j X t (expMul (aC S) (B z) U) U (B z) := by
  have hy₀ := h y hy
  have hc (μ) (x) (hx : x ∈ bondsOf (fineSet S X) μ) := (hB μ x hx).continuousAt
  have e₁ : ∀ᶠ z in 𝓝 ((y : ℂ) * Complex.I), ∀ μ x, x ∈ bondsOf (fineSet S X) μ → B z μ x ∈ G.lieC :=
    eventually_all.2 fun μ ↦ eventually_all.2 fun x ↦ eventually_imp_distrib_left.2 fun hx ↦ eventually_mem_lieC hG hy (hB μ x hx) fun s hs ↦ (h s hs).form_mem μ x hx
  have e₂ : ∀ᶠ z in 𝓝 ((y : ℂ) * Complex.I), ∀ i ∈ Iic j, ∀ x, InLayer S Ω j i x → ∀ μ, x ∈ bondsOf (fineSet S X) μ → sp S.L S.k i * ‖B z μ x‖ ≤ t i := by
    refine (eventually_all_finite (finite_Iic j)).2 fun i hi ↦ eventually_all.2 fun x ↦ eventually_imp_distrib_left.2 fun hx ↦ eventually_all.2 fun μ ↦ eventually_imp_distrib_left.2 fun hb ↦ ?_
    exact eventually_le_of_lt ((hc μ x hb).norm.const_mul (sp S.L S.k i)) (hy₀.form_sup i x hx μ hb) (ht i hi)
  have e₃ : ∀ᶠ z in 𝓝 ((y : ℂ) * Complex.I), ∀ i ∈ Iic j, ∀ x, InLayer S Ω j i x → ∀ μ ν, PlaqIn (fineSet S X) μ ν x → sp S.L S.k i ^ 2 * ‖gradU (aC S) U (B z) (μ, ν) x‖ ≤ t i := by
    refine (eventually_all_finite (finite_Iic j)).2 fun i hi ↦ eventually_all.2 fun x ↦ eventually_imp_distrib_left.2 fun hx ↦ eventually_all.2 fun μ ↦ eventually_all.2 fun ν ↦ eventually_imp_distrib_left.2 fun hP ↦ ?_
    exact eventually_le_of_lt ((continuousAt_gradU hc U hP).norm.const_mul (sp S.L S.k i ^ 2)) (hy₀.form_grad i x hx μ ν hP) (ht i hi)
  filter_upwards [e₁, e₂, e₃, HasHolderBound.eventually ht hy₀.form_holder (fun _ _ _ ↦ rfl) hc] with z e₁ e₂ e₃ e₄
  exact ⟨fun _ _ _ ↦ rfl, e₁, fun i x hx ↦ e₂ i hx.le x hx, fun i x hx ↦ e₃ i hx.le x hx, e₄⟩

end CoreLean.WilsonLoop

end
