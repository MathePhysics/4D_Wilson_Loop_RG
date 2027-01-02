module

import Mathlib.Analysis.Normed.Lp.lpHolder
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.PairNorm
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Module.PiTensorProduct.Isometry
public import CoreLean.WilsonLoop.Proof.GroupInsertion
public import CoreLean.WilsonLoop.Proof.GroupWeightProduct

/-!
# The insertion of a step group on two tori

## Main statements

* `StepGroup.lp_pairNorm_contraction_le` bounds the tensor contraction by the product
  of the pair norms of the transports, untouched members and marked polymers.
* `StepGroup.pairNorm_termFactor_le` compares the numerical factors at matching points.
* `StepGroup.ofReal_pairNorm_insertion_le_groupProduct` gives [WL] `eq:group-sup` for pairs.

## Implementation notes

The two domains are compared along an arbitrary map. Only the weights of clusters in the
group’s links must agree along this map. Old cluster numbers may differ.

## References

[WL] `eq:pair-norm`, `lem:pair-norm`(ii), `eq:group-product`, `prop:torus-consistency`(iii).
-/

public section

open Finset PiTensorProduct
open scoped ENNReal NNReal TensorProduct Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop

section Bounds

variable {S T E F G V : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup G] [NormedSpace ℂ G] [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- Pointwise application of a contractive bilinear map in [WL] `lem:pair-norm`(ii). -/
private noncomputable def mapBilinear (B : E →ₗ[ℂ] F →ₗ[ℂ] G)
    (hB : ∀ x y, ‖B x y‖ ≤ ‖x‖ * ‖y‖) :
    lp (fun _ : S ↦ E) ∞ →L[ℂ] lp (fun _ : S ↦ F) ∞ →L[ℂ] lp (fun _ : S ↦ G) ∞ :=
  lp.holderL ∞ (K := 1)
    (fun _ ↦ B.mkContinuous₂ 1 fun x y ↦ by rw [one_mul]; exact hB x y)
    (fun _ ↦ B.mkContinuous₂_norm_le zero_le_one _)

/-- The two-factor bound of [WL] `lem:pair-norm`(ii) for a curried map. -/
private theorem lp_pairNorm_mapBilinear_le (ρ : ℝ≥0) (e : S → T) (B : E →ₗ[ℂ] F →ₗ[ℂ] G)
    (hB : ∀ x y, ‖B x y‖ ≤ ‖x‖ * ‖y‖)
    (f : lp (fun _ : S ↦ E) ∞) (f' : lp (fun _ : T ↦ E) ∞)
    (g : lp (fun _ : S ↦ F) ∞) (g' : lp (fun _ : T ↦ F) ∞) :
    lp.pairNorm ℂ ρ e (mapBilinear B hB f g, mapBilinear B hB f' g') ≤
      lp.pairNorm ℂ ρ e (f, f') * lp.pairNorm ℂ ρ e (g, g') :=
  B.lp_pairNorm_le₂ hB ρ e f f' g g' (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- [WL] `eq:group-sup`, before taking the elementary tensors of the two families. -/
private theorem exists_pairNorm_trilinear_le (ρ : ℝ≥0) (e : S → T)
    (K : E →ₗ[ℂ] F →ₗ[ℂ] G →ₗ[ℂ] V) (hK : ∀ x y z, ‖K x y z‖ ≤ ‖x‖ * ‖y‖ * ‖z‖)
    (u : lp (fun _ : S ↦ E) ∞) (u' : lp (fun _ : T ↦ E) ∞)
    (v : lp (fun _ : S ↦ F) ∞) (v' : lp (fun _ : T ↦ F) ∞)
    (w : lp (fun _ : S ↦ G) ∞) (w' : lp (fun _ : T ↦ G) ∞) :
    ∃ (Y : lp (fun _ : S ↦ V) ∞) (Y' : lp (fun _ : T ↦ V) ∞),
      (∀ s, Y s = K (u s) (v s) (w s)) ∧ (∀ s, Y' s = K (u' s) (v' s) (w' s)) ∧
      lp.pairNorm ℂ ρ e (Y, Y') ≤ lp.pairNorm ℂ ρ e (u, u') *
        lp.pairNorm ℂ ρ e (v, v') * lp.pairNorm ℂ ρ e (w, w') := by
  let B : E →ₗ[ℂ] F →ₗ[ℂ] G →L[ℂ] V :=
    LinearMap.mk₂ ℂ (fun x y ↦ (K x y).mkContinuous (‖x‖ * ‖y‖) (hK x y))
      (by intros; ext; simp) (by intros; ext; simp)
      (by intros; ext; simp) (by intros; ext; simp)
  have hB (x : E) (y : F) : ‖B x y‖ ≤ ‖x‖ * ‖y‖ :=
    LinearMap.mkContinuous_norm_le _ (by positivity) (hK x y)
  let ev : (G →L[ℂ] V) →ₗ[ℂ] G →ₗ[ℂ] V := ContinuousLinearMap.coeLM ℂ
  have hev (L : G →L[ℂ] V) (z : G) : ‖ev L z‖ ≤ ‖L‖ * ‖z‖ := L.le_opNorm z
  refine ⟨mapBilinear ev hev (mapBilinear B hB u v) w,
    mapBilinear ev hev (mapBilinear B hB u' v') w', fun _ ↦ rfl, fun _ ↦ rfl, ?_⟩
  exact (lp_pairNorm_mapBilinear_le ρ e ev hev (mapBilinear B hB u v)
    (mapBilinear B hB u' v') w w').trans (mul_le_mul_of_nonneg_right
      (lp_pairNorm_mapBilinear_le ρ e B hB u u' v v') (apply_nonneg _ _))

/-- Elementary tensors in the pair norm ([WL] `eq:projective-norm`, `lem:pair-norm`(ii)). -/
private theorem lp_pairNorm_tprod_le {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℂ (X i)] [∀ i, FiniteDimensional ℂ (X i)]
    (ρ : ℝ≥0) (e : S → T) (f : ∀ i, lp (fun _ : S ↦ X i) ∞)
    (g : ∀ i, lp (fun _ : T ↦ X i) ∞) :
    lp.pairNorm ℂ ρ e ((tprodL ℂ).mapBounded f, (tprodL ℂ).mapBounded g) ≤
      ∏ i, lp.pairNorm ℂ ρ e (f i, g i) := by
  have h := (tprodL ℂ (E := X)).lp_pairNorm_le ρ e f g
  refine h.trans (mul_le_of_le_one_left (prod_nonneg fun _ _ ↦ apply_nonneg _ _) ?_)
  exact opNorm_tprodL_le ℂ X

/-- [WL] `eq:group-sup` for a trilinear contraction with two families of tensor factors. -/
private theorem exists_pairNorm_tprod_trilinear_le {ι J : Type*} [Fintype ι] [Fintype J]
    {X : ι → Type*} {Z : J → Type*}
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℂ (X i)] [∀ i, FiniteDimensional ℂ (X i)]
    [∀ j, NormedAddCommGroup (Z j)] [∀ j, NormedSpace ℂ (Z j)] [∀ j, FiniteDimensional ℂ (Z j)]
    (ρ : ℝ≥0) (e : S → T)
    (K : E →ₗ[ℂ] (⨂[ℂ] i, X i) →ₗ[ℂ] (⨂[ℂ] j, Z j) →ₗ[ℂ] V)
    (hK : ∀ x y z, ‖K x y z‖ ≤ ‖x‖ * ‖y‖ * ‖z‖)
    (u : lp (fun _ : S ↦ E) ∞) (u' : lp (fun _ : T ↦ E) ∞)
    (y : ∀ i, lp (fun _ : S ↦ X i) ∞) (y' : ∀ i, lp (fun _ : T ↦ X i) ∞)
    (h : ∀ j, lp (fun _ : S ↦ Z j) ∞) (h' : ∀ j, lp (fun _ : T ↦ Z j) ∞) :
    ∃ (Y : lp (fun _ : S ↦ V) ∞) (Y' : lp (fun _ : T ↦ V) ∞),
      (∀ s, Y s = K (u s) (⨂ₜ[ℂ] i, y i s) (⨂ₜ[ℂ] j, h j s)) ∧
      (∀ s, Y' s = K (u' s) (⨂ₜ[ℂ] i, y' i s) (⨂ₜ[ℂ] j, h' j s)) ∧
      lp.pairNorm ℂ ρ e (Y, Y') ≤ lp.pairNorm ℂ ρ e (u, u') *
        (∏ i, lp.pairNorm ℂ ρ e (y i, y' i)) * ∏ j, lp.pairNorm ℂ ρ e (h j, h' j) := by
  obtain ⟨f, g, hf, hg, hbound⟩ := exists_pairNorm_trilinear_le ρ e K hK u u'
    ((tprodL ℂ (E := X)).mapBounded y) ((tprodL ℂ (E := X)).mapBounded y')
    ((tprodL ℂ (E := Z)).mapBounded h) ((tprodL ℂ (E := Z)).mapBounded h')
  refine ⟨f, g, hf, hg, hbound.trans ?_⟩
  exact mul_le_mul
    (mul_le_mul_of_nonneg_left (lp_pairNorm_tprod_le ρ e y y') (apply_nonneg _ _))
    (lp_pairNorm_tprod_le ρ e h h') (apply_nonneg _ _)
    (mul_nonneg (apply_nonneg _ _) (prod_nonneg fun _ _ ↦ apply_nonneg _ _))

/-- Multiplication by old cluster numbers and a common factor of links and vacuum
occurrences ([WL] `eq:group-product`, `prop:torus-consistency`(iii)). -/
private theorem lp_pairNorm_smul_le (ρ : ℝ≥0) (e : S → T) (a a' : ℂ)
    (b : S ⊕ T → ℂ) {c : ℝ} (hc : 0 ≤ c) (hb : ∀ x, ‖b x‖ ≤ c)
    (he : ∀ s, b (.inr (e s)) = b (.inl s))
    (f Y : lp (fun _ : S ↦ V) ∞) (f' Y' : lp (fun _ : T ↦ V) ∞)
    (h : ∀ s, Y s = (a * b (.inl s)) • f s) (h' : ∀ s, Y' s = (a' * b (.inr s)) • f' s) :
    lp.pairNorm ℂ ρ e (Y, Y') ≤ pairNorm ℂ ρ (a, a') * c * lp.pairNorm ℂ ρ e (f, f') := by
  let r : lp (fun _ : S ⊕ T ↦ ℂ) ∞ := ⟨b, memℓp_infty ⟨c, Set.forall_mem_range.2 hb⟩⟩
  have hr : ‖r‖ ≤ c := lp.norm_le_of_forall_le hc hb
  let x := a • lp.funLeftₗ ℂ Sum.inl r
  let x' := a' • lp.funLeftₗ ℂ Sum.inr r
  have hx := lp.pairNorm_const_smul_le_of_eq ρ e a a'
    ((lp.norm_funLeftₗ_le ℂ Sum.inl r).trans hr) ((lp.norm_funLeftₗ_le ℂ Sum.inr r).trans hr) he
  exact (lp.pairNorm_smul_le ρ e x x' f f' h h').trans
    (mul_le_mul_of_nonneg_right hx (apply_nonneg _ _))

/-- The old occurrences in [WL] `eq:group-product` with their multiplicities. -/
private theorem pairNorm_prod_occurrences_le {ι : Type*} (s : Finset (ι × ℕ)) (ρ : ℝ≥0)
    (ψ ψ' : ι → ℂ) {z : ι → ℝ} (hz : ∀ o ∈ s, pairNorm ℂ ρ (ψ o.1, ψ' o.1) ≤ z o.1) :
    pairNorm ℂ ρ (∏ o ∈ s, (-ψ o.1) ^ o.2 / o.2.factorial,
      ∏ o ∈ s, (-ψ' o.1) ^ o.2 / o.2.factorial) ≤ ∏ o ∈ s, z o.1 ^ o.2 / o.2.factorial := by
  refine s.val.pairNorm_prod_map_le ℂ ρ
    (x := fun o ↦ (-ψ o.1) ^ o.2 / o.2.factorial)
    (y := fun o ↦ (-ψ' o.1) ^ o.2 / o.2.factorial)
    (w := fun o ↦ z o.1 ^ o.2 / o.2.factorial) ?_
  rintro ⟨i, n⟩ hi
  have hn : pairNorm ℂ ρ (-ψ i, -ψ' i) ≤ z i := by
    rw [← Prod.neg_mk, map_neg_eq_map]
    exact hz (i, n) hi
  have hp : pairNorm ℂ ρ ((-ψ i) ^ n, (-ψ' i) ^ n) ≤ z i ^ n := by
    simpa only [Multiset.map_replicate, Multiset.prod_replicate] using
      (Multiset.replicate n i).pairNorm_prod_map_le ℂ ρ
        (x := fun _ ↦ -ψ i) (y := fun _ ↦ -ψ' i) (w := fun _ ↦ z i) (fun _ _ ↦ hn)
  change pairNorm ℂ ρ ((-ψ i) ^ n / n.factorial, (-ψ' i) ^ n / n.factorial) ≤
    z i ^ n / n.factorial
  rw [div_eq_inv_mul, div_eq_inv_mul, div_eq_inv_mul, ← smul_eq_mul, ← smul_eq_mul,
    ← Prod.smul_mk, map_smul_eq_mul, norm_inv, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left hp (by positivity)

end Bounds

namespace StepGroup

open TermConstituent

variable {C : CubeSystem} {κ : Type*} [DecidableEq κ] {γ : κ → List (Bond C.size)} {k : ℕ}
  {hk : k + 1 ≤ C.k} {N : ℕ} {G : GaugeGroup N} {t : CoreTerm C G k} {d : κ → ℕ}
  {F : DressedLoopForm t γ (d := d)} {P : Finset (Finset (C.pi (k + 1) hk).Idx)}
  [DecidableEq (TermGroup C γ t.label.ord_le)] {S T : Type*}

variable [Finite κ] in
/-- The contraction of a group in the pair norm ([WL] `lem:pair-norm`(ii), `eq:group-sup`).
Each untouched member and each marked polymer contributes one factor. -/
theorem lp_pairNorm_contraction_le (A : StepGroup hk F P) (ρ : ℝ≥0) (e : S → T)
    (u : lp (fun _ : S ↦ ⨂[ℂ] I : A.transportArcs, Matrix (Fin (d I.1.1)) (Fin (d I.1.1)) ℂ) ∞)
    (u' : lp (fun _ : T ↦ ⨂[ℂ] I : A.transportArcs, Matrix (Fin (d I.1.1)) (Fin (d I.1.1)) ℂ) ∞)
    (y : ∀ W : A.untouchedMembers, lp (fun _ : S ↦ ⨂[ℂ] I : W.1.2.intervals,
      Matrix (Fin (d I.1.1)) (Fin (d I.1.1)) ℂ) ∞)
    (y' : ∀ W : A.untouchedMembers, lp (fun _ : T ↦ ⨂[ℂ] I : W.1.2.intervals,
      Matrix (Fin (d I.1.1)) (Fin (d I.1.1)) ℂ) ∞)
    (h : ∀ M : A.constituents.toRight, lp (fun _ : S ↦ ⨂[ℂ] I : M.1.tensorPieces,
      Matrix (Fin (d I.1.1)) (Fin (d I.1.1)) ℂ) ∞)
    (h' : ∀ M : A.constituents.toRight, lp (fun _ : T ↦ ⨂[ℂ] I : M.1.tensorPieces,
      Matrix (Fin (d I.1.1)) (Fin (d I.1.1)) ℂ) ∞)
    (Y : lp (fun _ : S ↦ ⨂[ℂ] I : A.toInsertionGroup.intervals,
      Matrix (Fin (d I.1.1)) (Fin (d I.1.1)) ℂ) ∞)
    (Y' : lp (fun _ : T ↦ ⨂[ℂ] I : A.toInsertionGroup.intervals,
      Matrix (Fin (d I.1.1)) (Fin (d I.1.1)) ℂ) ∞)
    (hY : ∀ s, Y s = A.contraction (u s) (⨂ₜ[ℂ] W, y W s) (⨂ₜ[ℂ] M, h M s))
    (hY' : ∀ s, Y' s = A.contraction (u' s) (⨂ₜ[ℂ] W, y' W s) (⨂ₜ[ℂ] M, h' M s)) :
    lp.pairNorm ℂ ρ e (Y, Y') ≤ lp.pairNorm ℂ ρ e (u, u') *
      (∏ W, lp.pairNorm ℂ ρ e (y W, y' W)) * ∏ M, lp.pairNorm ℂ ρ e (h M, h' M) := by
  have hpair := exists_pairNorm_tprod_trilinear_le (y := y) (h := h)
    ρ e A.contraction A.norm_contraction_le u u' y' h'
  obtain ⟨Z, Z', hZ, hZ', hbound⟩ := hpair
  rw [show Y = Z from lp.ext (funext fun s ↦ (hY s).trans (hZ s).symm),
    show Y' = Z' from lp.ext (funext fun s ↦ (hY' s).trans (hZ' s).symm)]
  exact hbound

omit [DecidableEq (TermGroup C γ t.label.ord_le)] in
/-- The numerical factor of [WL] `eq:group-product` at matching arguments.
The old occurrences pay the pair norms with multiplicities as in `eq:old-occurrences`.
This pointwise bound applies in particular at matching reference points. The common link
and vacuum factors contribute their absolute value. -/
theorem pairNorm_termFactor_le (A : StepGroup hk F P) (ρ : ℝ≥0)
    (φ φ₀ : Multiset (Finset (C.pi (k + 1) hk).Idx) → ℂ)
    (ψ ψ' : Multiset (TermGroup C γ t.label.ord_le) → ℂ)
    {z : Multiset (TermGroup C γ t.label.ord_le) → ℝ}
    (hz : ∀ o ∈ A.constituents.toLeft.toRight, pairNorm ℂ ρ (ψ o.1, ψ' o.1) ≤ z o.1) :
    pairNorm ℂ ρ
        (termFactor (linkFactor φ φ₀) (vacuumOccurrenceFactor φ₀) ψ A.constituents,
          termFactor (linkFactor φ φ₀) (vacuumOccurrenceFactor φ₀) ψ' A.constituents) ≤
      (∏ o ∈ A.constituents.toLeft.toRight, z o.1 ^ o.2 / o.2.factorial) *
        ‖∏ M ∈ A.constituents.toRight, constituentFactor (linkFactor φ φ₀)
          (vacuumOccurrenceFactor φ₀) ψ A.constituents (.inr M)‖ := by
  rw [termFactor_eq_mul, termFactor_eq_mul, mul_comm, ← smul_eq_mul,
    mul_comm (∏ o ∈ A.constituents.toLeft.toRight, (-ψ' o.1) ^ o.2 / (o.2.factorial : ℂ)),
    ← smul_eq_mul]
  simp only [constituentFactor]
  rw [← Prod.smul_mk, map_smul_eq_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (pairNorm_prod_occurrences_le _ ρ ψ ψ' hz) (norm_nonneg _)

variable [Fintype κ] in
/-- Put the old occurrences, common links, transports and tensor factors in the vertex
order of [WL] `eq:group-product`. -/
private theorem ofReal_mul_le_groupProduct (A : StepGroup hk F P)
    (φ : S → Multiset (Finset (C.pi (k + 1) hk).Idx) → ℂ)
    (φ₀ : Multiset (Finset (C.pi (k + 1) hk).Idx) → ℂ)
    {y₀ : TermGroup C γ t.label.ord_le → ℝ≥0∞} {z : Multiset (TermGroup C γ t.label.ord_le) → ℝ}
    {H : MarkedConstituent (C.pi k t.label.ord_le) (C.pi (k + 1) hk)
      (TermGroup C γ t.label.ord_le) → ℝ≥0∞} {τ a u : ℝ}
    {y : A.untouchedMembers → ℝ} {h : A.constituents.toRight → ℝ}
    (ha : 0 ≤ a) (hu : 0 ≤ u) (hy : ∀ W, 0 ≤ y W) (hh : ∀ M, 0 ≤ h M)
    (hz : ∀ o ∈ A.constituents.toLeft.toRight, 0 ≤ z o.1)
    (ha' : a ≤ ∏ o ∈ A.constituents.toLeft.toRight, z o.1 ^ o.2 / o.2.factorial)
    (hu' : ENNReal.ofReal u ≤ ENNReal.ofReal (Real.exp (τ * #(A.toInsertionGroup.traversals C.M))))
    (hy' : ∀ W, ENNReal.ofReal (y W) ≤ y₀ W) (hh' : ∀ M, ENNReal.ofReal (h M) ≤ H M.1.forgetLinks) :
    ENNReal.ofReal (a * (A.clusterProduct Set.univ φ φ₀).toReal *
      (u * (∏ W, y W) * ∏ M, h M)) ≤
      A.groupProduct τ (A.weightProduct Set.univ φ φ₀ (constituentActivity y₀ z H)) := by
  classical
  have ho := ENNReal.ofReal_le_ofReal ha'
  rw [ENNReal.ofReal_prod_of_nonneg fun o h ↦
    div_nonneg (pow_nonneg (hz o h) _) (by positivity)] at ho
  have hy₀ : 0 ≤ ∏ W, y W := prod_nonneg fun W _ ↦ hy W
  rw [ENNReal.ofReal_mul (mul_nonneg ha ENNReal.toReal_nonneg), ENNReal.ofReal_mul ha,
    ENNReal.ofReal_mul (mul_nonneg hu hy₀), ENNReal.ofReal_mul hu,
    ENNReal.ofReal_prod_of_nonneg fun W _ ↦ hy W, ENNReal.ofReal_prod_of_nonneg fun M _ ↦ hh M,
    groupProduct, weightProduct, prod_sum_eq_prod_toLeft_mul_prod_toRight,
    prod_sum_eq_prod_toLeft_mul_prod_toRight, toLeft_toLeft_vertexSet, toLeft_toRight_vertexSet,
    toRight_vertexSet, prod_image A.forgetLinks_injOn]
  simp only [constituentActivity_member, constituentActivity_occurrence,
    constituentActivity_polymer]
  have hW := prod_le_prod (s := univ) fun W _ ↦ hy' W
  have hM := prod_le_prod (s := univ) fun M _ ↦ hh' M
  rw [prod_coe_sort] at hW
  rw [prod_coe_sort A.constituents.toRight (fun M ↦ H M.forgetLinks)] at hM
  refine le_trans (mul_le_mul' (mul_le_mul' ho ENNReal.ofReal_toReal_le)
    (mul_le_mul' (mul_le_mul' hu' hW) hM)) ?_
  exact le_of_eq (by ac_rfl)

variable [Fintype κ] in
/-- [WL] `eq:group-sup` for a pair of insertions, as used in `prop:torus-consistency`(iii).
The two insertions share the index types of `A` and the reference weight `φ₀`. Agreement
along the lift is assumed here only for the clusters in the links of `A` (expected from
`lem:action-two-tori` when these clusters embed). Finiteness of the cluster product is
assumed here (expected from `lem:group-weight` via `ClusterBounds`).
The transport bound is assumed here (expected from `eq:group-product`), the old occurrence
and member bounds are assumed here (expected from `def:dressed-loop`(vi)), and the marked
tensor bound is assumed here (expected from `prop:marked-size` for pairs). -/
theorem ofReal_pairNorm_insertion_le_groupProduct (A : StepGroup hk F P) (ρ : ℝ≥0) (e : S → T)
    (φ : S ⊕ T → Multiset (Finset (C.pi (k + 1) hk).Idx) → ℂ)
    (φ₀ : Multiset (Finset (C.pi (k + 1) hk).Idx) → ℂ)
    (hφ : ∀ s, ∀ M ∈ A.constituents.toRight, ∀ l ∈ M.links,
      φ (.inr (e s)) l.2 = φ (.inl s) l.2)
    (ψ ψ' : Multiset (TermGroup C γ t.label.ord_le) → ℂ)
    {y₀ : TermGroup C γ t.label.ord_le → ℝ≥0∞} {z : Multiset (TermGroup C γ t.label.ord_le) → ℝ}
    {H : MarkedConstituent (C.pi k t.label.ord_le) (C.pi (k + 1) hk)
      (TermGroup C γ t.label.ord_le) → ℝ≥0∞} {τ : ℝ}
    (u : lp (fun _ : S ↦ ⨂[ℂ] I : A.transportArcs, Matrix (Fin (d I.1.1)) (Fin (d I.1.1)) ℂ) ∞)
    (u' : lp (fun _ : T ↦ ⨂[ℂ] I : A.transportArcs, Matrix (Fin (d I.1.1)) (Fin (d I.1.1)) ℂ) ∞)
    (y : ∀ W : A.untouchedMembers, lp (fun _ : S ↦ ⨂[ℂ] I : W.1.2.intervals,
      Matrix (Fin (d I.1.1)) (Fin (d I.1.1)) ℂ) ∞)
    (y' : ∀ W : A.untouchedMembers, lp (fun _ : T ↦ ⨂[ℂ] I : W.1.2.intervals,
      Matrix (Fin (d I.1.1)) (Fin (d I.1.1)) ℂ) ∞)
    (h : ∀ M : A.constituents.toRight, lp (fun _ : S ↦ ⨂[ℂ] I : M.1.tensorPieces,
      Matrix (Fin (d I.1.1)) (Fin (d I.1.1)) ℂ) ∞)
    (h' : ∀ M : A.constituents.toRight, lp (fun _ : T ↦ ⨂[ℂ] I : M.1.tensorPieces,
      Matrix (Fin (d I.1.1)) (Fin (d I.1.1)) ℂ) ∞)
    (Y : lp (fun _ : S ↦ ⨂[ℂ] I : A.toInsertionGroup.intervals,
      Matrix (Fin (d I.1.1)) (Fin (d I.1.1)) ℂ) ∞)
    (Y' : lp (fun _ : T ↦ ⨂[ℂ] I : A.toInsertionGroup.intervals,
      Matrix (Fin (d I.1.1)) (Fin (d I.1.1)) ℂ) ∞)
    (hY : ∀ s, Y s = termFactor (linkFactor (φ (.inl s)) φ₀) (vacuumOccurrenceFactor φ₀) ψ
      A.constituents • A.contraction (u s) (⨂ₜ[ℂ] W, y W s) (⨂ₜ[ℂ] M, h M s))
    (hY' : ∀ s, Y' s = termFactor (linkFactor (φ (.inr s)) φ₀) (vacuumOccurrenceFactor φ₀) ψ'
      A.constituents • A.contraction (u' s) (⨂ₜ[ℂ] W, y' W s) (⨂ₜ[ℂ] M, h' M s))
    (hfin : A.clusterProduct Set.univ φ φ₀ ≠ ⊤)
    (hz : ∀ o ∈ A.constituents.toLeft.toRight, pairNorm ℂ ρ (ψ o.1, ψ' o.1) ≤ z o.1)
    (hu : ENNReal.ofReal (lp.pairNorm ℂ ρ e (u, u')) ≤
      ENNReal.ofReal (Real.exp (τ * (A.toInsertionGroup.traversals C.M).card)))
    (hy : ∀ W, ENNReal.ofReal (lp.pairNorm ℂ ρ e (y W, y' W)) ≤ y₀ W)
    (hh : ∀ M, ENNReal.ofReal (lp.pairNorm ℂ ρ e (h M, h' M)) ≤ H M.1.forgetLinks) :
    ENNReal.ofReal (lp.pairNorm ℂ ρ e (Y, Y')) ≤
      A.groupProduct τ (A.weightProduct Set.univ φ φ₀ (constituentActivity y₀ z H)) := by
  have hpair := exists_pairNorm_tprod_trilinear_le (y := y) (h := h)
    ρ e A.contraction A.norm_contraction_le u u' y' h'
  obtain ⟨Z, Z', hZ, hZ', hbound⟩ := hpair
  let b := fun x ↦ ∏ M ∈ A.constituents.toRight, constituentFactor (linkFactor (φ x) φ₀)
    (vacuumOccurrenceFactor φ₀) ψ A.constituents (.inr M)
  have hb (x) : ‖b x‖ ≤ (A.clusterProduct Set.univ φ φ₀).toReal := by
    rw [← ENNReal.ofReal_le_iff_le_toReal hfin, ofReal_norm]
    exact A.eNorm_prod_constituentFactor_le_clusterProduct φ φ₀ ψ (Set.mem_univ x)
  have he (s) : b (.inr (e s)) = b (.inl s) := by
    refine prod_congr rfl fun M hM ↦ ?_
    simp only [constituentFactor]
    refine congrArg₂ (· * ·) (prod_congr rfl fun l hl ↦ ?_) rfl
    rw [linkFactor, linkFactor, hφ s M hM l hl]
  have ho := pairNorm_prod_occurrences_le _ ρ ψ ψ' hz
  simp only [termFactor_eq_mul] at hY hY'
  have hmul := lp_pairNorm_smul_le ρ e
    (∏ o ∈ A.constituents.toLeft.toRight, (-ψ o.1) ^ o.2 / o.2.factorial)
    (∏ o ∈ A.constituents.toLeft.toRight, (-ψ' o.1) ^ o.2 / o.2.factorial)
    b ENNReal.toReal_nonneg hb he Z Y Z' Y'
    (fun s ↦ (hY s).trans (congrArg (_ • ·) (hZ s).symm))
    (fun s ↦ (hY' s).trans (congrArg (_ • ·) (hZ' s).symm))
  refine (ENNReal.ofReal_le_ofReal (hmul.trans
    (mul_le_mul_of_nonneg_left hbound
      (mul_nonneg (apply_nonneg _ _) ENNReal.toReal_nonneg)))).trans ?_
  exact A.ofReal_mul_le_groupProduct φ φ₀ (apply_nonneg _ _) (apply_nonneg _ _)
    (fun _ ↦ apply_nonneg _ _) (fun _ ↦ apply_nonneg _ _)
    (fun o h ↦ (apply_nonneg _ _).trans (hz o h)) ho hu hy hh

end StepGroup

end CoreLean.WilsonLoop
