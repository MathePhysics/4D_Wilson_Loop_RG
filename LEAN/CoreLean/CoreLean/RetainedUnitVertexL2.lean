module

public import CoreLean.RetainedUnitPoincare
public import CoreLean.SFHessComp

@[expose] public section

/-! # `thm:unit-lattice`(i), step 3: the terms `Δ'(U)` and `Δ^{(2)}` in `ℓ²`

The test of Schur over cells (`UnitSchur.cell_quadratic_le`) applied to the symmetric operators `Δ^{(2)}`, whose
bound of `thm:landau-operators`(ii) is one of suprema over the blocks at the distance at most `5L`, with the blocks as
cells, and `Δ'(U) = Δ(U) - D_U^*D_U`, whose bound `eq:hessian` is one of suprema over the bonds of the plaquettes
through a bond, with the sites as cells, gives `|⟨A, Δ^{(2)}A⟩| ≤ C γ‖a⁻¹A‖₂²` and `|⟨A, Δ'(U)A⟩| ≤ C ε‖a⁻¹A‖₂²`. -/

open Matrix
open scoped Matrix.Norms.L2Operator

namespace CoreLean
namespace RetainedUnit

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)

open Lattices SequenceAverages SequenceIndex CompressedInverse SequenceOperators ConcretePairing

local notation "Forms[" S "]" => Form1 N (SequenceAverages.N0 S)

/-- The passage from the test of Schur to the pairing and the weighted norm. -/
lemma pairForm1_le_of_cell (S : SeqDom) (T : Module.End ℂ (Forms[S])) {K : ℝ} (u : Forms[S])
    (h : ‖∑ x, ∑ i, ntr (u i x * T u i x)‖ ≤
      K * ∑ x, (WalkLocal.vectorBlockSpacing S x ^ 2)⁻¹ * ∑ i, hs2 (u i x)) :
    ‖pairForm1 (PairConcrete.aC S) u (T u)‖ ≤ K * wnorm S u := by
  rw [pairForm1_aC_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg (a0_pos S).le _)]
  calc a0 S ^ 4 * ‖∑ x, ∑ i, ntr (u i x * T u i x)‖
      ≤ a0 S ^ 4 * (K * ∑ x, (WalkLocal.vectorBlockSpacing S x ^ 2)⁻¹ * ∑ i, hs2 (u i x)) :=
        mul_le_mul_of_nonneg_left h (pow_nonneg (a0_pos S).le _)
    _ = K * wnorm S u := by
        rw [wnorm, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ => by ring

lemma sum_blocks_inv_spacing (S : SeqDom) (g : Site (SequenceAverages.N0 S) → ℝ) :
    ∑ y : WalkLocal.Bp S, (a0 S * WalkLocal.aB S y)⁻¹ ^ 2 * ∑ x ∈ blockC S y, g x =
      ∑ x, (WalkLocal.vectorBlockSpacing S x ^ 2)⁻¹ * g x := by
  rw [UnitSchur.sum_cells (blockC S) (blockC_partition S)
    (fun x => (WalkLocal.vectorBlockSpacing S x ^ 2)⁻¹ * g x)]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun x hx => by rw [vectorBlockSpacing_of_mem S y hx, inv_pow]

/-- **`Δ^{(2)}` in `ℓ²`**: a symmetric operator with the bound of `thm:landau-operators`(ii) satisfies
`|⟨u, Du⟩| ≤ N²Bγe^{5Lδ}c‖a⁻¹u‖₂²`. -/
theorem vertex_l2_le (S : SeqDom) (D : Module.End ℂ (Forms[S]))
    (hD : ∀ A C, pairForm1 (PairConcrete.aC S) (D A) C = pairForm1 (PairConcrete.aC S) A (D C))
    {B γ : ℝ} (hB : 0 ≤ B) (hγ : 0 ≤ γ)
    (hD2 : ∀ (y : WalkLocal.Bp S) (i : Fin 4) (x : Site (SequenceAverages.N0 S)), x ∈ blockC S y →
      ∀ (A : Forms[S]) (M : ℝ), 0 ≤ M →
        (∀ (p : WalkLocal.Bp S) j z, WalkLocal.dB S y p ≤ 5 * S.L → z ∈ blockC S p → ‖A j z‖ ≤ M) →
        ‖D A i x‖ ≤ B * γ * (a0 S * WalkLocal.aB S y)⁻¹ ^ 2 * M)
    {δ c : ℝ} (hδ : 0 ≤ δ)
    (hsum : ∀ y : WalkLocal.Bp S, ∑ z : WalkLocal.Bp S, Real.exp (-(δ * WalkLocal.dB S y z)) ≤ c)
    (u : Forms[S]) :
    ‖pairForm1 (PairConcrete.aC S) u (D u)‖ ≤
      (N : ℝ) ^ 2 * (B * γ * Real.exp (δ * (5 * S.L)) * c) * wnorm S u := by
  classical
  have hdB (y z : WalkLocal.Bp S) : WalkLocal.dB S y z = WalkLocal.dB S z y := S.dF_comm _ _
  set k : WalkLocal.Bp S → WalkLocal.Bp S → ℝ :=
    fun p q => if WalkLocal.dB S p q ≤ 5 * S.L then B * γ else 0 with hk
  have hk0 (p q : WalkLocal.Bp S) : 0 ≤ k p q := by
    simp only [hk]; split_ifs <;> positivity
  have hkexp (p q : WalkLocal.Bp S) :
      k p q ≤ B * γ * Real.exp (δ * (5 * S.L)) * Real.exp (-(δ * WalkLocal.dB S p q)) := by
    simp only [hk]
    split_ifs with h
    · rw [mul_assoc (B * γ), ← Real.exp_add]
      have : 0 ≤ δ * (5 * S.L) + -(δ * WalkLocal.dB S p q) := by nlinarith
      calc B * γ = B * γ * 1 := (mul_one _).symm
        _ ≤ B * γ * Real.exp (δ * (5 * S.L) + -(δ * WalkLocal.dB S p q)) :=
          mul_le_mul_of_nonneg_left (Real.one_le_exp this) (mul_nonneg hB hγ)
    · positivity
  have hrow (p : WalkLocal.Bp S) : ∑ q, k p q ≤ B * γ * Real.exp (δ * (5 * S.L)) * c := by
    calc ∑ q, k p q ≤ ∑ q, B * γ * Real.exp (δ * (5 * S.L)) * Real.exp (-(δ * WalkLocal.dB S p q)) :=
          Finset.sum_le_sum fun q _ => hkexp p q
      _ = B * γ * Real.exp (δ * (5 * S.L)) * ∑ q, Real.exp (-(δ * WalkLocal.dB S p q)) := by
          rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hsum p) (by positivity)
  have hcol (q : WalkLocal.Bp S) : ∑ p, k p q ≤ B * γ * Real.exp (δ * (5 * S.L)) * c := by
    have e : ∑ p, k p q = ∑ p, k q p := Finset.sum_congr rfl fun p _ => by simp only [hk, hdB p q]
    rw [e]
    exact hrow q
  have h := UnitSchur.cell_quadratic_le D (sym_sum_of_pairForm1 S D hD) (blockC S) (blockC_partition S)
    (fun y => (a0 S * WalkLocal.aB S y)⁻¹) k hk0 ?_ hrow hcol u
  · rw [sum_blocks_inv_spacing S (fun x => ∑ i, hs2 (u i x))] at h
    exact pairForm1_le_of_cell S D u (h.trans_eq (by ring))
  · intro p q f M hf hfs x hx i
    have hM : 0 ≤ M := (norm_nonneg _).trans (hf i x)
    by_cases hpq : WalkLocal.dB S p q ≤ 5 * S.L
    · have h1 := hD2 p i x hx f M hM (fun p' j z _ _ => hf j z)
      simp only [hk, if_pos hpq]
      exact h1
    · have h1 := hD2 p i x hx f 0 le_rfl (fun p' j z hd hz => by
        have hne : p' ≠ q := fun h' => hpq (h' ▸ hd)
        have hzq : z ∉ blockC S q := fun h' => hne ((blockC_partition S z).unique hz h')
        rw [hfs j z hzq, norm_zero])
      simp only [hk, if_neg hpq, zero_mul, mul_zero] at h1 ⊢
      exact h1

/-! ### The term `Δ'(U)` -/

/-- `D_U^*D_U` as a linear map. -/
noncomputable def DDL (S : SeqDom) (U : Config N (SequenceAverages.N0 S)) : Module.End ℂ (Forms[S]) where
  toFun A := Ds2 (PairConcrete.aC S) U (D1 (PairConcrete.aC S) U A)
  map_add' A A' := by
    have e : D1 (PairConcrete.aC S) U (A + A') = D1 (PairConcrete.aC S) U A + D1 (PairConcrete.aC S) U A' := by
      funext μ ν x; exact D1_add _ U A A' μ ν x
    rw [e]
    simpa using Ds2_add_smul (PairConcrete.aC S) U (D1 (PairConcrete.aC S) U A) (D1 (PairConcrete.aC S) U A') 1
  map_smul' c A := by
    have e : D1 (PairConcrete.aC S) U (c • A) = c • D1 (PairConcrete.aC S) U A := by
      funext μ ν x; exact D1_smul _ U c A μ ν x
    rw [e, Ds2_smul]
    rfl

/-- `Δ'(U) = Δ(U) - D_U^*D_U` as a linear map. -/
noncomputable def hessPL (S : SeqDom) (U : Config N (SequenceAverages.N0 S)) : Module.End ℂ (Forms[S]) :=
  CoreLean.hessLin (PairConcrete.aC S) hG (PairConcrete.aC_ne S) U - DDL S U

lemma hessPL_apply (S : SeqDom) (U : Config N (SequenceAverages.N0 S)) (A : Forms[S]) :
    hessPL hG S U A = hessOp' (PairConcrete.aC S) hG U A := by
  show hessOp (PairConcrete.aC S) hG U A - Ds2 (PairConcrete.aC S) U (D1 (PairConcrete.aC S) U A) = _
  rw [hessOp]
  abel

/-- The sites `x + s e_a + t e_b`. -/
noncomputable def starS (S : SeqDom) (x : Site (SequenceAverages.N0 S)) : Finset (Site (SequenceAverages.N0 S)) :=
  Finset.univ.image fun q : Fin 4 × Fin 4 × Fin 3 × Fin 3 => SFBounds.nbz S x q.1 q.2.1 q.2.2.1 q.2.2.2

lemma mem_starS (S : SeqDom) (x : Site (SequenceAverages.N0 S)) (a b : Fin 4) (s t : Fin 3) :
    SFBounds.nbz S x a b s t ∈ starS S x :=
  Finset.mem_image.2 ⟨(a, b, s, t), Finset.mem_univ _, rfl⟩

lemma card_starS (S : SeqDom) (x : Site (SequenceAverages.N0 S)) : (starS S x).card ≤ 144 :=
  Finset.card_image_le.trans (by simp)

lemma sgnv_flip {n : ℕ} (s : Fin 3) (e : Site n) : SFBounds.sgnv s e + SFBounds.sgnv (2 - s) e = 0 := by
  fin_cases s <;> simp [SFBounds.sgnv] <;> decide

lemma mem_starS_comm (S : SeqDom) {x z : Site (SequenceAverages.N0 S)} (h : z ∈ starS S x) : x ∈ starS S z := by
  obtain ⟨⟨a, b, s, t⟩, _, rfl⟩ := Finset.mem_image.1 h
  refine Finset.mem_image.2 ⟨(a, b, 2 - s, 2 - t), Finset.mem_univ _, ?_⟩
  have h1 := sgnv_flip s (unit (SequenceAverages.N0 S) a)
  have h2 := sgnv_flip t (unit (SequenceAverages.N0 S) b)
  simp only [SFBounds.nbz]
  linear_combination h1 + h2

lemma norm_piF1_le (D : Set (Site (SequenceAverages.N0 S))) (f : Forms[S]) (j : Fin 4) (y : Site _) :
    ‖piF1 hG D f j y‖ ≤ Real.sqrt N * ‖f j y‖ := by
  show ‖(bondsOf D j).indicator (fun x => CoreLean.piProj hG (f j x)) y‖ ≤ _
  by_cases hy : y ∈ bondsOf D j
  · rw [Set.indicator_of_mem hy]; exact WalkGSeries.norm_piProj_le hG _
  · rw [Set.indicator_of_notMem hy, norm_zero]; positivity

lemma piF1_univ_of_lieC (A : Forms[S]) (hA : ∀ i x, A i x ∈ G.lieC) :
    piF1 hG (Set.univ : Set (Site (SequenceAverages.N0 S))) A = A := by
  funext i z
  show (bondsOf Set.univ i).indicator (fun x => CoreLean.piProj hG (A i x)) z = A i z
  rw [Set.indicator_of_mem (by simp [bondsOf])]
  exact RelativeAverage.piProj_self hG (hA i z)

open Classical in
/-- The cut of a form to the sites of `E`. -/
noncomputable def siteCutL (S : SeqDom) (E : Set (Site (SequenceAverages.N0 S))) : Module.End ℂ (Forms[S]) where
  toFun f i x := if x ∈ E then f i x else 0
  map_add' f g := by funext i x; by_cases h : x ∈ E <;> simp [h]
  map_smul' c f := by funext i x; by_cases h : x ∈ E <;> simp [h]

lemma siteCutL_mem (S : SeqDom) {E : Set (Site (SequenceAverages.N0 S))} (f : Forms[S]) (i : Fin 4) {x : Site _} (h : x ∈ E) :
    siteCutL S E f i x = f i x := ite_eq_left h

lemma siteCutL_not (S : SeqDom) {E : Set (Site (SequenceAverages.N0 S))} (f : Forms[S]) (i : Fin 4) {x : Site _} (h : x ∉ E) :
    siteCutL S E f i x = 0 := ite_eq_right h

lemma siteCutL_symm (S : SeqDom) (E : Set (Site (SequenceAverages.N0 S))) (f g : Forms[S]) :
    pairForm1 (PairConcrete.aC S) (siteCutL S E f) g = pairForm1 (PairConcrete.aC S) f (siteCutL S E g) := by
  rw [pairForm1_apply, pairForm1_apply]
  unfold pair1 pair0
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => congrArg _ ?_
  by_cases h : x ∈ E
  · rw [siteCutL_mem S f i h, siteCutL_mem S g i h]
  · rw [siteCutL_not S f i h, siteCutL_not S g i h, zero_mul, mul_zero]

/-- **`Δ'(U)` in `ℓ²`**: if the plaquettes through each bond `(x, x + e_μ)` satisfy `‖U(∂p) - 1‖ ≤ ½` and
`|U(∂p) - 1| ≤ ε(a₀/a(x))²`, and the transports change the operator norm by a factor of at most `2`, then
`|⟨A, Δ'(U)A⟩| ≤ 144·252N⁴ε‖a⁻¹A‖₂²` for the forms `A` with values in `𝔤^c`. The bounds of the plaquettes are needed at
the sites of a set `E` off which `A` vanishes. -/
theorem hessP_l2_le (S : SeqDom) (U : Config N (SequenceAverages.N0 S)) {ε : ℝ} (hε : 0 ≤ ε)
    (E : Set (Site (SequenceAverages.N0 S)))
    (hPl : ∀ (μ : Fin 4) (x : Site (SequenceAverages.N0 S)), x ∈ E → ∀ μ' ν' y, μ' < ν' → Contains μ' ν' y μ x →
      ‖(plaq U μ' ν' y : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ 1 / 2 ∧
        hs ((plaq U μ' ν' y : Matrix (Fin N) (Fin N) ℂ) - 1) ≤
          ε * (a0 S / WalkLocal.vectorBlockSpacing S x) ^ 2)
    (hAd : ∀ (ν : Fin 4) (y : Site (SequenceAverages.N0 S)) (X : Matrix (Fin N) (Fin N) ℂ),
      ‖Ad (U ν y) X‖ ≤ 2 * ‖X‖)
    (A : Forms[S]) (hA : ∀ i x, A i x ∈ G.lieC) (hAE : ∀ i x, x ∉ E → A i x = 0) :
    ‖pairForm1 (PairConcrete.aC S) A (hessPL hG S U A)‖ ≤
      (N : ℝ) ^ 2 * (144 * (252 * ((N : ℝ) * Real.sqrt N) * Real.sqrt N * ε)) * wnorm S A := by
  classical
  set a := PairConcrete.aC S
  set πU := piF1 hG (Set.univ : Set (Site (SequenceAverages.N0 S))) with hπU
  set T₀ : Module.End ℂ (Forms[S]) := hessPL hG S U ∘ₗ πU with hT₀
  set T : Module.End ℂ (Forms[S]) := siteCutL S E ∘ₗ T₀ ∘ₗ siteCutL S E with hT
  have hn := SFBounds.one_lt_NF S
  have ha := PairConcrete.aC_ne S
  have hnorma : ‖a‖ = a0 S := by
    simp only [a, PairConcrete.aC, Complex.norm_real, Real.norm_of_nonneg (a0_pos S).le]
  have hcA : siteCutL S E A = A := by
    funext i x
    by_cases h : x ∈ E
    · exact siteCutL_mem S A i h
    · rw [siteCutL_not S A i h, hAE i x h]
  have hTA : pairForm1 a A (T A) = pairForm1 a A (hessPL hG S U A) := by
    have e : T A = siteCutL S E (hessPL hG S U A) := by
      simp only [hT, hT₀, LinearMap.comp_apply, hcA, hπU, piF1_univ_of_lieC hG A hA]
    rw [e, ← siteCutL_symm S E A, hcA]
  -- the values of `Δ'` lie in `𝔤^c`, so `π` fixes them
  have hπfix (g : Forms[S]) : πU (hessPL hG S U g) = hessPL hG S U g := by
    refine piF1_univ_of_lieC hG _ fun i x => ?_
    rw [hessPL_apply]
    exact hessOp'_mem _ hG U g i x
  have hpairT (f φ : Forms[S]) : pairForm1 a φ (T₀ f) = hessBil a (πU f) (πU φ) U := by
    have e1 : pairForm1 a φ (T₀ f) = pairForm1 a (πU φ) (T₀ f) := by
      rw [hπU, CriticalSequence.piF1_symm hG, ← hπU]
      simp only [hT₀, LinearMap.comp_apply, hπfix]
    rw [e1, pairForm1_apply]
    simp only [hT₀, LinearMap.comp_apply, hessPL_apply]
    exact pair1_hessOp' a hG ha U (πU f) (fun μ x => QLieC.piF1_mem hG _ φ μ x)
  have hsymT₀ (f φ : Forms[S]) : pairForm1 a (T₀ f) φ = pairForm1 a f (T₀ φ) := by
    rw [pairForm1_symm, hpairT, hpairT, hessBil_comm]
  have hsymT (f φ : Forms[S]) : pairForm1 a (T f) φ = pairForm1 a f (T φ) := by
    simp only [hT, LinearMap.comp_apply]
    rw [siteCutL_symm S E, hsymT₀, siteCutL_symm S E]
  -- the cells are the sites
  set k : Site (SequenceAverages.N0 S) → Site (SequenceAverages.N0 S) → ℝ :=
    fun x z => if z ∈ starS S x then 252 * ((N : ℝ) * Real.sqrt N) * Real.sqrt N * ε else 0 with hk
  set K0 := 252 * ((N : ℝ) * Real.sqrt N) * Real.sqrt N * ε with hK0
  have hK00 : 0 ≤ K0 := by positivity
  have hk0 (x z : Site (SequenceAverages.N0 S)) : 0 ≤ k x z := by simp only [hk]; split_ifs <;> positivity
  have hrow (x : Site (SequenceAverages.N0 S)) : ∑ z, k x z ≤ 144 * K0 := by
    simp only [hk]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hc : ((Finset.univ.filter fun z => z ∈ starS S x).card : ℝ) ≤ 144 := by
      have : (Finset.univ.filter fun z => z ∈ starS S x) = starS S x := by ext; simp
      rw [this]; exact_mod_cast card_starS S x
    exact mul_le_mul_of_nonneg_right hc hK00
  have hcol (z : Site (SequenceAverages.N0 S)) : ∑ x, k x z ≤ 144 * K0 := by
    simp only [hk]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hc : ((Finset.univ.filter fun x => z ∈ starS S x).card : ℝ) ≤ 144 := by
      have hsub : (Finset.univ.filter fun x => z ∈ starS S x) ⊆ starS S z := by
        intro x hx; exact mem_starS_comm S (Finset.mem_filter.1 hx).2
      exact_mod_cast (Finset.card_le_card hsub).trans (card_starS S z)
    exact mul_le_mul_of_nonneg_right hc hK00
  have hcell : ∀ x : Site (SequenceAverages.N0 S), ∃! p, x ∈ ({p} : Finset _) :=
    fun x => ⟨x, Finset.mem_singleton_self x, fun p hp => (Finset.mem_singleton.1 hp).symm⟩
  have h := UnitSchur.cell_quadratic_le T (sym_sum_of_pairForm1 S T hsymT) (fun p => ({p} : Finset _)) hcell
    (fun x => (WalkLocal.vectorBlockSpacing S x)⁻¹) k hk0 ?_ hrow hcol A
  · rw [← hTA]
    refine pairForm1_le_of_cell S T A (h.trans_eq ?_)
    simp only [Finset.sum_singleton, inv_pow]
  · intro x z f' M hf' hfs' y hy i
    rw [Finset.mem_singleton.1 hy]
    have hM : 0 ≤ M := (norm_nonneg _).trans (hf' i x)
    by_cases hxE : x ∈ E
    swap
    · rw [show T f' i x = 0 from siteCutL_not S _ i hxE, norm_zero]
      have h1 := hk0 x z
      have h2 := WalkLocal.vectorBlockSpacing_pos S x
      positivity
    obtain ⟨f, hfd⟩ : ∃ f, f = siteCutL S E f' := ⟨_, rfl⟩
    have hfe (j : Fin 4) (y' : Site (SequenceAverages.N0 S)) : f j y' = f' j y' ∨ f j y' = 0 := by
      by_cases h : y' ∈ E
      · exact Or.inl (by rw [hfd, siteCutL_mem S f' j h])
      · exact Or.inr (by rw [hfd, siteCutL_not S f' j h])
    have hf (j : Fin 4) (y' : Site (SequenceAverages.N0 S)) : ‖f j y'‖ ≤ M := by
      rcases hfe j y' with h | h
      · rw [h]; exact hf' j y'
      · rw [h, norm_zero]; exact hM
    have hfs (j : Fin 4) (y' : Site (SequenceAverages.N0 S)) (h' : y' ∉ ({z} : Finset _)) : f j y' = 0 :=
      (hfe j y').elim (fun h => h.trans (hfs' j y' h')) id
    rw [show T f' i x = T₀ f i x from by rw [hfd]; exact siteCutL_mem S _ i hxE]
    have hπf (j : Fin 4) (y' : Site (SequenceAverages.N0 S)) : ‖πU f j y'‖ ≤ Real.sqrt N * M :=
      (norm_piF1_le hG _ f j y').trans (mul_le_mul_of_nonneg_left (hf j y') (Real.sqrt_nonneg _))
    have hπ0 (j : Fin 4) (y' : Site (SequenceAverages.N0 S)) (hy' : y' ≠ z) : πU f j y' = 0 := by
      have := norm_piF1_le hG Set.univ f j y'
      rw [hfs j y' (fun h' => hy' (Finset.mem_singleton.1 h')), norm_zero, mul_zero] at this
      exact norm_le_zero_iff.1 this
    show ‖hessPL hG S U (πU f) i x‖ ≤ _
    rw [hessPL_apply]
    by_cases hz : z ∈ starS S x
    · simp only [hk, if_pos hz]
      have hb := norm_hessOp'_le (a := a) hG ha hn U (πU f) i x (m₀ := Real.sqrt N * M)
        (ω := ε * (a0 S / WalkLocal.vectorBlockSpacing S x) ^ 2)
        (fun μ' ν' y' h1 h2 => hPl i x hxE μ' ν' y' h1 h2) (fun μ' ν' y' _ _ X => ⟨hAd μ' y' X, hAd ν' y' X⟩)
        (fun μ' ν' y' _ _ => ⟨hπf _ _, hπf _ _, hπf _ _, hπf _ _⟩)
      refine hb.trans (le_of_eq ?_)
      rw [hnorma]
      have hv := (WalkLocal.vectorBlockSpacing_pos S x).ne'
      have ha0 := (a0_pos S).ne'
      field_simp
      ring
    · simp only [hk, if_neg hz, zero_mul]
      have hloc := hessOp'_local (a := a) hG ha U U (πU f) 0 i x
        (fun _ _ _ _ _ => ⟨rfl, rfl, rfl, rfl⟩) (fun μ' ν' y' _ hc => by
          obtain ⟨⟨a1, b1, s1, t1, e1⟩, ⟨a2, b2, s2, t2, e2⟩, ⟨a3, b3, s3, t3, e3⟩, -⟩ :=
            SFBounds.corners_nbz S hc
          have n1 : y' ≠ z := fun h' => hz (h' ▸ e1 ▸ mem_starS S x a1 b1 s1 t1)
          have n2 : y' + unit _ μ' ≠ z := fun h' => hz (h' ▸ e2 ▸ mem_starS S x a2 b2 s2 t2)
          have n3 : y' + unit _ ν' ≠ z := fun h' => hz (h' ▸ e3 ▸ mem_starS S x a3 b3 s3 t3)
          exact ⟨hπ0 _ _ n1, hπ0 _ _ n2, hπ0 _ _ n3, hπ0 _ _ n1⟩)
      rw [hloc, ← hessPL_apply, map_zero]
      simp

/-- **`eq:unit-poincare` from its inputs**, as an inequality between numbers: from the bound of Poincaré
`a ≤ C_G(Q + b)` for the form `Q = ⟨A, (Δ − Δ^{(2)})A⟩`, with `a = ‖a⁻¹A‖₂²`, `b = ‖B‖₂²`, and from
`|Q − X| ≤ Ka`, `X = ‖D_UA‖₂²` (the bounds of `Δ'` and `Δ^{(2)}`), with `C_GK ≤ ½`, follow
`a ≤ 2C_G(X + b)` and `Q ≥ X − Ka`. -/
theorem unit_poincare_numbers {a b Q X CG K : ℝ} (hCG : 0 ≤ CG) (hP : a ≤ CG * (Q + b))
    (hQ : |Q - X| ≤ K * a) (hsmall : CG * K ≤ 1 / 2) (ha : 0 ≤ a) :
    a ≤ 2 * CG * (X + b) ∧ X - K * a ≤ Q := by
  have h1 := (abs_le.1 hQ).1
  have h2 := (abs_le.1 hQ).2
  refine ⟨?_, by linarith⟩
  have : CG * Q ≤ CG * (X + K * a) := mul_le_mul_of_nonneg_left (by linarith) hCG
  nlinarith

end RetainedUnit
end CoreLean
