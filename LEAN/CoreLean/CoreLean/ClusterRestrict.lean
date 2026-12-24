/-
The logarithm of a polymer sum on the grid (`thm:polymer-logarithm` of BALABAN_CORE.tex): two complements.

* `EX_analytic`: the terms are holomorphic in a parameter of a normed space;
* `EX_restrict`: the term of `X` depends on the activities of the polymers contained in `X` only;
-/
module

public import CoreLean.ClusterGrid
public import CoreLean.AnalyticSeries

@[expose] public section

open Finset
open scoped Classical

noncomputable section

namespace CoreLean

open TreeGraph

namespace TreeGraph

variable {C : Type*} [Fintype C] [DecidableEq C]

/-- The sum of the clusters of `m` polymers of `P` with the union `X`, over the sequences of sets. -/
lemma union_sum_eq (P : Finset (Finset C)) (R : Finset C → Finset C → Prop) (H : Finset C → ℂ) (X : Finset C) (m : ℕ) :
    ∑ Z : Fin m → P, (if unionOf (Subtype.val : P → Finset C) Z = X then
        (ursS (fun a b : P => R a.1 b.1) Z : ℂ) * ∏ i, H (Z i).1 else 0) =
      ∑ Z : Fin m → Finset C, if (∀ i, Z i ∈ P) ∧ univ.sup Z = X then (ursS R Z : ℂ) * ∏ i, H (Z i) else 0 := by
  refine Finset.sum_of_injOn (fun Z i => (Z i).1) (fun Z _ Z' _ h => funext fun i => Subtype.ext (congrFun h i))
    (fun _ _ => Finset.mem_coe.2 (mem_univ _)) (fun Z _ hZ => ite_eq_right fun h => hZ ?_) fun Z _ => ?_
  · exact ⟨fun i => ⟨Z i, h.1 i⟩, Finset.mem_coe.2 (mem_univ _), rfl⟩
  · have e : ((∀ i, (Z i).1 ∈ P) ∧ (univ.sup fun i => (Z i).1) = X) ↔ unionOf (Subtype.val : P → Finset C) Z = X :=
      ⟨fun h => h.2, fun h => ⟨fun i => (Z i).2, h⟩⟩
    by_cases h : unionOf (Subtype.val : P → Finset C) Z = X
    · rw [ite_eq_left h, ite_eq_left (e.2 h)]; rfl
    · rw [ite_eq_right h, ite_eq_right fun h' => h (e.1 h')]

/-- **The term of `X`** depends on the polymers contained in `X` only. -/
theorem EX_restrict {P P' : Finset (Finset C)} (R : Finset C → Finset C → Prop) (H : Finset C → ℂ) {X : Finset C}
    (h : ∀ Z, Z ⊆ X → (Z ∈ P ↔ Z ∈ P')) :
    EX (fun a b : P => R a.1 b.1) Subtype.val (fun Z => H Z.1) X = EX (fun a b : P' => R a.1 b.1) Subtype.val (fun Z => H Z.1) X := by
  unfold EX
  refine tsum_congr fun k => ?_
  unfold unionTerm
  rw [union_sum_eq P R H X, union_sum_eq P' R H X]
  refine congrArg _ (sum_congr rfl fun Z _ => ?_)
  have e : ((∀ i, Z i ∈ P) ∧ univ.sup Z = X) ↔ ((∀ i, Z i ∈ P') ∧ univ.sup Z = X) := and_congr_left fun hX =>
    forall_congr' fun i => h _ (hX ▸ le_sup (f := Z) (mem_univ i))
  simp only [e]

omit [Fintype C] in
/-- The term of a set which is not contained in the union of the polymers vanishes. -/
theorem EX_eq_zero {Q : Type*} [Fintype Q] {inc : Q → Q → Prop} (u : Q → Finset C) (H : Q → ℂ) {X : Finset C}
    (hX : X ∉ (Finset.univ.sup u).powerset) : EX inc u H X = 0 := by
  unfold EX
  refine (tsum_congr fun k => ?_).trans tsum_zero
  unfold unionTerm
  have h0 : ∀ Z : Fin (k + 1) → Q, (if unionOf u Z = X then (ursS inc Z : ℂ) * ∏ i, H (Z i) else 0) = 0 := fun Z =>
    ite_eq_right fun h : unionOf u Z = X => hX (h ▸ unionOf_mem u Z)
  rw [Finset.sum_eq_zero fun Z _ => h0 Z, mul_zero]

end TreeGraph

namespace PolymerGrid

variable {s : ℝ} {N : ℕ} [NeZero N] (hs : 0 < s)

include hs in
/-- **The terms of the logarithm are holomorphic** in a parameter of a normed space. -/
theorem EX_analytic (P : Finset (Finset (Cube N))) (hP : ∀ Z ∈ P, IsConn Z) {κ ε : ℝ} (hκ : kappa2 ≤ κ) (hε0 : 0 ≤ ε)
    (hε : ε ≤ c7 * Real.exp (-3 * κ)) {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] {O : Set W} (hO : IsOpen O)
    {H : W → P → ℂ} (hHa : ∀ Z, AnalyticOnNhd ℂ (fun l => H l Z) O)
    (hH : ∀ l ∈ O, ∀ Z, ‖H l Z‖ ≤ ε * Real.exp (-κ * size s N Z.1)) (X : Finset (Cube N)) :
    AnalyticOnNhd ℂ (fun l => EX (incP P) Subtype.val (H l) X) O := by
  obtain ⟨hε'0, -, hrefl, hsymm, hKP⟩ := setup hs P hP hκ hε0 hε
  have hw : ∀ Z : P, 0 ≤ ε * Real.exp (3 * κ) * Real.exp (-kappa2 * size s N Z.1) := fun Z => mul_nonneg hε'0 (Real.exp_pos _).le
  have hsum := summable_clusterTerm hrefl hsymm _ _ hw hKP Finset.univ
  intro v hv
  obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.1 hO v hv
  refine AnalyticSeries.analyticAt_tsum hR (fun k => ?_) (fun k x hx => norm_unionTerm_le Subtype.val _ (H x)
    (fun Z => (hH x (hball hx) Z).trans (bound_le_hbar hs P hκ hε0 Z)) X k) hsum
  unfold unionTerm
  refine analyticOnNhd_const.mul (Finset.analyticOnNhd_fun_sum _ fun Z _ => ?_)
  split_ifs
  · exact analyticOnNhd_const.mul (Finset.analyticOnNhd_fun_prod _ fun i _ => (hHa (Z i)).mono hball)
  · exact analyticOnNhd_const

end PolymerGrid
end CoreLean

end
