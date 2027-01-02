module

public import CoreLean.WilsonLoop.Proof.ArcGroupTensorMembers
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.PairNorm

/-!
# The tensor of a group with touched members, for two tori

## Main results

* `IsArcFamily.norm_blockTensor_sub_le` bounds the change of the product of the factors of a group
  when its insertions are exchanged and its transports are kept.
* `IsArcFamily.norm_groupTensor_sub_le_prod_members` gives [WL] `eq:tensor-members` for the
  difference of two tensors with the same transports, and
  `IsArcFamily.pairNorm_groupTensor_le_prod_members` adds their norm `pairNorm`.
* `IsArcFamily.groupTensor_eq_of_forall_isLeft`: for a group without members the two tensors
  are equal.

## Implementation notes

The insertions are exchanged one at a time. The difference at the member `i` has the factor `δ i`,
and the other members keep their bounds `M j`. As the coefficient of the word expansion is linear,
the difference of the tensors is the coefficient of the difference of the products, and
`IsArcFamily.norm_coeff_le_of_memberDomain` applies to it as to a single product.

Both tensors are formed over the smaller torus: `I` is the family of insertions there, and `I'` is
the family of the partners on the larger torus, read at the lifts of the fields. That the loops,
arcs, block, localised field and transports of the group are the same on the two tori is assumed
here (expected from the proof of [WL] `prop:torus-consistency`(iii): the factors which the step
makes are the same functions on `ℓ` and `ℓ^♯`; for the localised field and the transports it cites
`sec:localisation-expansion` and `prop:old-regions`(i), (iv)).

## References

[WL] `lem:tensor-members`, `lem:tensor-size`, `lem:pair-norm`, `eq:pair-norm`,
`prop:torus-consistency`(iii), `sec:localisation-expansion`, `prop:old-regions`(i), (iv).
-/

@[expose] public section

noncomputable section

open Finset Function PiTensorProduct
open scoped TensorProduct Matrix.Norms.L2Operator NNReal

namespace CoreLean.WilsonLoop

open ParamExp CyclicArc

variable {N n m : ℕ} [NeZero n] [NeZero m] {G : GaugeGroup N}

namespace IsArcFamily

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {γ : κ → List (Bond n)}
  {Q : Type*} [DecidableEq Q] {ints : Q → Finset (Σ c, CyclicArc (γ c).length)} {𝔅 : Finset Q}
  {g : CubeGrid n} {bc : Bond n → Finset g.Idx} {dep : Q → Finset (Site n)}
  {S : Finset g.Idx} (P : (factorGroups (wallGraph (ZMod g.num)) S
    fun a : familyFactors ints 𝔅 ↦ g.familyFactorCubes γ bc dep a).parts)
  (h : IsArcFamily ints 𝔅)

section Block

variable {𝒜 : κ → Type*} [∀ c, NormedRing (𝒜 c)] [∀ c, NormedAlgebra ℂ (𝒜 c)]
  (u : ∀ c, Bond n → 𝒜 c) (Y Y' : ∀ W : 𝔅, ⨂[ℂ] I : ints W, 𝒜 I.1.1)

/-- At a member, two factors differ by the norm of the difference of the insertions
([WL] `lem:pair-norm`(ii)). -/
theorem norm_factorTensor_sub_eq_groupMember (j : {j : P.1 // ¬j.1.1.isLeft}) :
    ‖h.factorTensor u Y j.1.1 - h.factorTensor u Y' j.1.1‖ =
      ‖Y (groupMember P j) - Y' (groupMember P j)‖ := by
  rw [← inr_groupMember P j, h.factorTensor_inr u Y (groupMember P j).2,
    h.factorTensor_inr u Y' (groupMember P j).2, ← map_sub]
  exact (h.collapsedInsertion ℂ 𝒜 (groupMember P j).2).norm_map _

/-- **Exchange of the insertions of a group** ([WL] `prop:torus-consistency`(iii), by
`lem:pair-norm`(ii)). With the same transports `u`, bounded by `exp R`, the products of the factors
differ by at most the sum over the members `i` of the bound `δ i` of the difference of its
insertions times the bounds `M j` of the other insertions. -/
theorem norm_blockTensor_sub_le
    {R : ℝ} (hu : ∀ (x : Σ c, Fin (γ c).length) (hx : .inl x ∈ familyFactors ints 𝔅),
      ⟨.inl x, hx⟩ ∈ P.1 → ‖u x.1 ((γ x.1).get x.2)‖ ≤ Real.exp R)
    {M δ : 𝔅 → ℝ} (hM : ∀ j, ‖Y (groupMember P j)‖ ≤ M (groupMember P j))
    (hM' : ∀ j, ‖Y' (groupMember P j)‖ ≤ M (groupMember P j))
    (hδ : ∀ j, ‖Y (groupMember P j) - Y' (groupMember P j)‖ ≤ δ (groupMember P j)) :
    ‖h.blockTensor P u Y - h.blockTensor P u Y'‖ ≤
      Real.exp (Fintype.card {j : P.1 // j.1.1.isLeft} * R) *
        ∑ i, ∏ j, if j = i then δ (groupMember P j) else M (groupMember P j) := by
  have key := (tprodL ℂ).norm_image_sub_le_of_eqOn (fun j : P.1 ↦ j.1.1.isLeft)
    (x := fun j ↦ h.factorTensor u Y j.1) (y := fun j ↦ h.factorTensor u Y' j.1)
    (c := fun _ ↦ Real.exp R) (a := fun j ↦ M (groupMember P j))
    (d := fun j ↦ δ (groupMember P j))
    (fun j ↦ (h.factorTensor_of_isLeft u Y j.2).trans (h.factorTensor_of_isLeft u Y' j.2).symm)
    (h.norm_factorTensor_le_of_isLeft P u Y hu)
    (fun j ↦ (h.norm_factorTensor_eq_groupMember P u Y j).trans_le (hM j))
    (fun j ↦ (h.norm_factorTensor_eq_groupMember P u Y' j).trans_le (hM' j))
    (fun j ↦ (h.norm_factorTensor_sub_eq_groupMember P u Y Y' j).trans_le (hδ j))
  simp only [prod_const, card_univ, ← Real.exp_nat_mul] at key
  refine key.trans (mul_le_of_le_one_left (mul_nonneg (Real.exp_pos _).le
    (sum_nonneg fun i _ ↦ prod_nonneg fun j _ ↦ ?_)) (opNorm_tprodL_le ℂ _))
  split_ifs
  exacts [(norm_nonneg _).trans (hδ j), (norm_nonneg _).trans (hM j)]

variable {Y Y'} in
/-- A group without members does not see the insertions ([WL] `lem:tensor-size`). -/
theorem blockTensor_eq_of_forall_isLeft (hf : ∀ j : P.1, j.1.1.isLeft) :
    h.blockTensor P u Y = h.blockTensor P u Y' :=
  congrArg (PiTensorProduct.tprod ℂ) (funext fun j ↦
    (h.factorTensor_of_isLeft u Y (hf j)).trans (h.factorTensor_of_isLeft u Y' (hf j)).symm)

end Block

/-- **The tensor of a group without members is the same for any two families of insertions**
([WL] `prop:torus-consistency`(iii): such a polymer has the same activity on the two tori). The
transports are the same in both tensors. -/
theorem groupTensor_eq_of_forall_isLeft {𝒜 : κ → Type*} [∀ c, NormedRing (𝒜 c)]
    [∀ c, NormedAlgebra ℂ (𝒜 c)] [∀ c, FiniteDimensional ℂ (𝒜 c)]
    (hf : ∀ j : P.1, j.1.1.isLeft) (τ : ∀ c, 𝒜 c →L[ℂ] ℂ) (u : (g.Idx → ℂ) → ∀ c, Bond n → 𝒜 c)
    (Y Y' : (g.Idx → ℂ) → ∀ W : 𝔅, ⨂[ℂ] I : ints W, 𝒜 I.1.1) :
    h.groupTensor g bc dep τ u Y S P = h.groupTensor g bc dep τ u Y' S P := by
  rw [h.groupTensor_eq_coeff P τ, h.groupTensor_eq_coeff P τ]
  exact congrArg (coeff _ · 0) (funext fun s ↦ h.blockTensor_eq_of_forall_isLeft P (u s) hf)

/-- **The difference of two tensors of a group** ([WL] `lem:tensor-members` for the differences
in `prop:torus-consistency`(iii)). The tensors have the same transports and the insertions `I`,
`I'`. If `M W` bounds both insertions of each member `W` on the domain of the moves and `δ W` their
difference, the tensors differ by at most the bound of `eq:tensor-members`, with the product of the
suprema replaced by the sum over the members `i` of `δ i` times the `M j` of the others. -/
theorem norm_groupTensor_sub_le_prod_members {d : κ → ℕ} {H : LocalisationField G n m g.Idx}
    {Δ : Fin 4 → Site n → g.Idx} {Δ' : Fin 4 → Site m → g.Idx}
    (hH : H.IsLocal (wallGraph (ZMod g.num)) Δ Δ') (hG : G.LieInput) (η : ℂ)
    (U : GField G n) (a : Form1 N n) (π : ∀ c, UnitaryRep G (d c))
    (τ : ∀ c, Matrix (Fin (d c)) (Fin (d c)) ℂ →L[ℂ] ℂ)
    (B : (GroupComponent P → ℂ) → Form1 N m)
    (I I' : Form1 N n → ∀ W : 𝔅, ⨂[ℂ] i : ints W, Matrix (Fin (d i.1.1)) (Fin (d i.1.1)) ℂ)
    {k ρ A R : ℝ} (hk : 1 ≤ k) (hρ : 0 < ρ) {x : GroupComponent P → ℝ}
    (hscale : ∀ t C, ‖cubeIndicator Δ' (C.1 : Set g.Idx) (B t)‖ = ‖t C‖ * x C)
    (hB : ∀ t ∈ tensorDisc x ρ, ‖B t‖ < H.fieldRadius)
    (hW : ∀ z ∈ memberDomain P x ρ k, AnalyticAt ℂ (fun w ↦ H w.2 (B w.1)) z)
    (hI : ∀ z ∈ memberDomain P x ρ k, ∀ W, AnalyticAt ℂ (fun w ↦ I (H w.2 (B w.1)) W) z)
    (hI' : ∀ z ∈ memberDomain P x ρ k, ∀ W, AnalyticAt ℂ (fun w ↦ I' (H w.2 (B w.1)) W) z)
    (hu : ∀ z ∈ memberDomain P x ρ k,
      ∀ (i : Σ c, Fin (γ c).length) (hi : .inl i ∈ familyFactors ints 𝔅), ⟨.inl i, hi⟩ ∈ P.1 →
        ‖H.moveTransportOver hG η U a (B z.1) π z.2 i.1 ((γ i.1).get i.2)‖ ≤ Real.exp R)
    (hcost : Fintype.card {j : P.1 // j.1.1.isLeft} * R ≤ (1 + A) * #(groupCubes P))
    {M δ : 𝔅 → ℝ}
    (hM : ∀ z ∈ memberDomain P x ρ k, ∀ j,
      ‖I (H z.2 (B z.1)) (groupMember P j)‖ ≤ M (groupMember P j) ∧
      ‖I' (H z.2 (B z.1)) (groupMember P j)‖ ≤ M (groupMember P j) ∧
      ‖I (H z.2 (B z.1)) (groupMember P j) - I' (H z.2 (B z.1)) (groupMember P j)‖ ≤
        δ (groupMember P j)) :
    ‖h.groupTensor g bc dep τ (H.moveTransportOver hG η U a (B 1) π)
        (fun s ↦ I (H s (B 1))) S P -
      h.groupTensor g bc dep τ (H.moveTransportOver hG η U a (B 1) π)
        (fun s ↦ I' (H s (B 1))) S P‖ ≤ Real.exp (A * #(groupCubes P)) *
        (∏ C, x C / ρ * Real.exp (-(k - 2) * #C.1)) *
          ∑ i, ∏ j, if j = i then δ (groupMember P j) else M (groupMember P j) := by
  have h₁ := one_zero_mem_memberDomain P x ρ k
  have hbox {s} (hs : s ∈ unitBox (groupCubes P) 0) : (1, s) ∈ memberDomain P x ρ k :=
    ⟨h₁.1, unitBox_subset_openPolydisc (Real.one_lt_exp_iff.2 (by linarith)) hs⟩
  rw [h.groupTensor_eq_coeff P τ, h.groupTensor_eq_coeff P τ, ← coeff_sub
    (fun s hs ↦ h.analyticAt_blockTensor_moveTransportOver_right P hG η U a π I
      (hW _ (hbox hs)) (hI _ (hbox hs)))
    (fun s hs ↦ h.analyticAt_blockTensor_moveTransportOver_right P hG η U a π I'
      (hW _ (hbox hs)) (hI' _ (hbox hs)))]
  refine norm_coeff_le_of_memberDomain P hH (fun w ↦
    h.blockTensor P (fun c ↦ (π c).bondTransportC hG U [η • w, η • a]) (I w) -
      h.blockTensor P (fun c ↦ (π c).bondTransportC hG U [η • w, η • a]) (I' w))
    B hk hρ hscale hB (fun z hz ↦
      (h.analyticAt_blockTensor_moveTransportOver P hG η U a π I (hW z hz) (hI z hz)).sub
      (h.analyticAt_blockTensor_moveTransportOver P hG η U a π I' (hW z hz) (hI' z hz)))
    fun z hz ↦ (h.norm_blockTensor_sub_le P _ _ _ (hu z hz) (fun j ↦ (hM z hz j).1)
      (fun j ↦ (hM z hz j).2.1) fun j ↦ (hM z hz j).2.2).trans ?_
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hcost)
    (sum_nonneg fun i _ ↦ prod_nonneg fun j _ ↦ ?_)
  split_ifs
  exacts [(norm_nonneg _).trans (hM _ h₁ j).2.2, (norm_nonneg _).trans (hM _ h₁ j).1]

/-- **[WL] `eq:tensor-members` for two families of insertions** `I`, `I'` with the same
transports, as used in `prop:torus-consistency`(iii). Let `M W` bound both insertions of each
member `W` on the domain of the moves, and let `δ W` bound their difference there. The first claim
bounds the difference of the two tensors, with the factor `δ` at one member and `M` at the others.
The second bounds the norm `pairNorm` of [WL] `eq:pair-norm` of the two tensors, with `M + r δ` in
place of the suprema of `eq:tensor-members`. It bounds this norm at one field; for the supremum
norm, the supremum of the partner over the larger torus comes from
`norm_groupTensor_le_prod_members` there, together with the first claim.

The hypotheses are those of `norm_groupTensor_le_prod_members` for each of the two families. That
the loops, arcs, block, localised field and transports of the group are the same on the two tori is
assumed here (expected from the proof of `prop:torus-consistency`(iii), which cites
`sec:localisation-expansion` and `prop:old-regions`(i), (iv)). -/
theorem pairNorm_groupTensor_le_prod_members {d : κ → ℕ} {H : LocalisationField G n m g.Idx}
    {Δ : Fin 4 → Site n → g.Idx} {Δ' : Fin 4 → Site m → g.Idx}
    (hH : H.IsLocal (wallGraph (ZMod g.num)) Δ Δ') (hG : G.LieInput) (η : ℂ)
    (U : GField G n) (a : Form1 N n) (π : ∀ c, UnitaryRep G (d c))
    (τ : ∀ c, Matrix (Fin (d c)) (Fin (d c)) ℂ →L[ℂ] ℂ)
    (B : (GroupComponent P → ℂ) → Form1 N m)
    (I I' : Form1 N n → ∀ W : 𝔅, ⨂[ℂ] i : ints W, Matrix (Fin (d i.1.1)) (Fin (d i.1.1)) ℂ)
    {k ρ A R : ℝ} (hk : 1 ≤ k) (hρ : 0 < ρ) {x : GroupComponent P → ℝ}
    (hscale : ∀ t C, ‖cubeIndicator Δ' (C.1 : Set g.Idx) (B t)‖ = ‖t C‖ * x C)
    (hB : ∀ t ∈ tensorDisc x ρ, ‖B t‖ < H.fieldRadius)
    (hW : ∀ z ∈ memberDomain P x ρ k, AnalyticAt ℂ (fun w ↦ H w.2 (B w.1)) z)
    (hI : ∀ z ∈ memberDomain P x ρ k, ∀ W, AnalyticAt ℂ (fun w ↦ I (H w.2 (B w.1)) W) z)
    (hI' : ∀ z ∈ memberDomain P x ρ k, ∀ W, AnalyticAt ℂ (fun w ↦ I' (H w.2 (B w.1)) W) z)
    (hu : ∀ z ∈ memberDomain P x ρ k,
      ∀ (i : Σ c, Fin (γ c).length) (hi : .inl i ∈ familyFactors ints 𝔅), ⟨.inl i, hi⟩ ∈ P.1 →
        ‖H.moveTransportOver hG η U a (B z.1) π z.2 i.1 ((γ i.1).get i.2)‖ ≤ Real.exp R)
    (hcost : Fintype.card {j : P.1 // j.1.1.isLeft} * R ≤ (1 + A) * #(groupCubes P))
    (r : ℝ≥0) {M δ : 𝔅 → ℝ}
    (hM : ∀ z ∈ memberDomain P x ρ k, ∀ j,
      ‖I (H z.2 (B z.1)) (groupMember P j)‖ ≤ M (groupMember P j) ∧
      ‖I' (H z.2 (B z.1)) (groupMember P j)‖ ≤ M (groupMember P j) ∧
      ‖I (H z.2 (B z.1)) (groupMember P j) - I' (H z.2 (B z.1)) (groupMember P j)‖ ≤
        δ (groupMember P j)) :
    (‖h.groupTensor g bc dep τ (H.moveTransportOver hG η U a (B 1) π)
        (fun s ↦ I (H s (B 1))) S P -
      h.groupTensor g bc dep τ (H.moveTransportOver hG η U a (B 1) π)
        (fun s ↦ I' (H s (B 1))) S P‖ ≤ Real.exp (A * #(groupCubes P)) *
        (∏ C, x C / ρ * Real.exp (-(k - 2) * #C.1)) *
          ∑ i, ∏ j, if j = i then δ (groupMember P j) else M (groupMember P j)) ∧
    pairNorm ℂ r (h.groupTensor g bc dep τ (H.moveTransportOver hG η U a (B 1) π)
        (fun s ↦ I (H s (B 1))) S P,
      h.groupTensor g bc dep τ (H.moveTransportOver hG η U a (B 1) π)
        (fun s ↦ I' (H s (B 1))) S P) ≤ Real.exp (A * #(groupCubes P)) *
        (∏ C, x C / ρ * Real.exp (-(k - 2) * #C.1)) *
          ∏ j, (M (groupMember P j) + r * δ (groupMember P j)) := by
  have h₁ := one_zero_mem_memberDomain P x ρ k
  have hM₀ (j) : 0 ≤ M (groupMember P j) := (norm_nonneg _).trans (hM _ h₁ j).1
  have hδ₀ (j) : 0 ≤ δ (groupMember P j) := (norm_nonneg _).trans (hM _ h₁ j).2.2
  have hx (C) : 0 ≤ x C := by
    simpa using (norm_nonneg _).trans_eq (hscale 1 C)
  have hdiff := h.norm_groupTensor_sub_le_prod_members P hH hG η U a π τ B I I' hk hρ hscale hB
    hW hI hI' hu hcost hM
  have hK : 0 ≤ Real.exp (A * #(groupCubes P)) *
      ∏ C, x C / ρ * Real.exp (-(k - 2) * #C.1) :=
    mul_nonneg (Real.exp_pos _).le (prod_nonneg fun C _ ↦
      mul_nonneg (div_nonneg (hx C) hρ.le) (Real.exp_pos _).le)
  -- `Finset.prod_add_mul_sum_le_prod_add_mul` has the difference at `i`, not at `j = i`
  have hsum : (∑ i, ∏ j, if j = i then δ (groupMember P j) else M (groupMember P j)) =
      ∑ i, ∏ j, if j = i then δ (groupMember P i) else M (groupMember P j) :=
    sum_congr rfl fun i _ ↦ prod_congr rfl fun j _ ↦
      ite_congr rfl (fun hj ↦ congrArg (δ <| groupMember P ·) hj) fun _ ↦ rfl
  refine ⟨hdiff, (add_le_add (max_le
    (h.norm_groupTensor_le_prod_members P hH hG η U a π τ B I hk hρ hscale hB hW hI hu hcost
      fun z hz j ↦ (hM z hz j).1)
    (h.norm_groupTensor_le_prod_members P hH hG η U a π τ B I' hk hρ hscale hB hW hI' hu hcost
      fun z hz j ↦ (hM z hz j).2.1)) (mul_le_mul_of_nonneg_left hdiff r.coe_nonneg)).trans ?_⟩
  rw [mul_left_comm (r : ℝ), ← mul_add, hsum]
  exact mul_le_mul_of_nonneg_left
    (Finset.prod_add_mul_sum_le_prod_add_mul _ (fun i _ ↦ hM₀ i) (fun i _ ↦ hδ₀ i)
      r.coe_nonneg) hK

end IsArcFamily

end CoreLean.WilsonLoop
