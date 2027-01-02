module

public import CoreLean.WilsonLoop.Proof.GroupWeight

/-!
# The product of a group for arbitrary vertex activities — [WL] `eq:group-product`

The count of the groups of a step uses the norms of the old members, the cluster numbers and the
bounds of the marked polymers only through the product of one number per vertex. Here these numbers
are arbitrary, so that the count also applies to other activities than those of one dressed form,
such as the differences of two runs in [WL] `prop:torus-consistency`(iii).

## Main definitions

* `StepGroup.constituentActivity`: the activity of a vertex, from a number for each old member, a
  number for each old cluster and a number for each marked polymer.
* `StepGroup.weightProduct`: the product of the activities of the vertices of a group and of the
  factors of its links and vacuum occurrences.

## Main statements

* `StepGroup.tsum_weightProduct_le_prod` and its specialisation `StepGroup.tsum_weightProduct_le`
  show that the products of the groups with a given vertex set sum to at
  most the product of the activities, each marked polymer charged for the clusters it carries.
* `StepGroup.tsum_factorProduct_le`: the same for the factor product of a dressed form.
* `StepGroup.tsum_weight_vertexSet_le`: the weight of the groups with a given vertex set.

## References

[WL] `eq:vertex-weights`, `eq:group-product`, `lem:group-weight`, `eq:group-weight`.
-/

@[expose] public section

open Finset
open scoped ENNReal

noncomputable section

namespace CoreLean.WilsonLoop

namespace StepGroup

open TermConstituent

variable {C : CubeSystem} {κ : Type*} [DecidableEq κ] {γ : κ → List (Bond C.size)}
  {k : ℕ} {hk : k + 1 ≤ C.k}

/-! ### Activities of the vertices -/

/-- The activity of a vertex of [WL] `eq:vertex-weights`, before the factor of its size, from
arbitrary numbers: `y W` at a member, `z Γ ^ n / n!` at an old cluster `Γ` of multiplicity `n`, and
`R M` at a marked polymer. A negative `z Γ ^ n` is replaced by zero. -/
def constituentActivity {h₀ : k ≤ C.k} (y : TermGroup C γ h₀ → ℝ≥0∞)
    (z : Multiset (TermGroup C γ h₀) → ℝ)
    (R : MarkedConstituent (C.pi k h₀) (C.pi (k + 1) hk) (TermGroup C γ h₀) → ℝ≥0∞) :
    TermConstituent γ h₀ hk → ℝ≥0∞
  | .inl (.inl W) => y W
  | .inl (.inr o) => ENNReal.ofReal (z o.1 ^ o.2 / o.2.factorial)
  | .inr M => R M

section Activity

variable {h₀ : k ≤ C.k} (y : TermGroup C γ h₀ → ℝ≥0∞) (z : Multiset (TermGroup C γ h₀) → ℝ)
  (R : MarkedConstituent (C.pi k h₀) (C.pi (k + 1) hk) (TermGroup C γ h₀) → ℝ≥0∞)

omit [DecidableEq κ]

@[simp]
theorem constituentActivity_member (W : TermGroup C γ h₀) :
    constituentActivity y z R (.inl (.inl W)) = y W :=
  rfl

@[simp]
theorem constituentActivity_occurrence (o : Multiset (TermGroup C γ h₀) × ℕ) :
    constituentActivity y z R (.inl (.inr o)) = ENNReal.ofReal (z o.1 ^ o.2 / o.2.factorial) :=
  rfl

@[simp]
theorem constituentActivity_polymer
    (M : MarkedConstituent (C.pi k h₀) (C.pi (k + 1) hk) (TermGroup C γ h₀)) :
    constituentActivity y z R (.inr M) = R M :=
  rfl

end Activity

variable {N : ℕ} {G : GaugeGroup N} {t : CoreTerm C G k} {d : κ → ℕ}
  {F : DressedLoopForm t γ (d := d)} {P : Finset (Finset (C.pi (k + 1) hk).Idx)}

/-- The activities of a dressed form are those of its step norms and of the absolute values of its
cluster numbers ([WL] `eq:vertex-weights`). -/
theorem vertexActivity_eq_constituentActivity
    (R : MarkedConstituent (C.pi k t.label.ord_le) (C.pi (k + 1) hk)
      (TermGroup C γ t.label.ord_le) → ℝ≥0∞) :
    vertexActivity F R = constituentActivity F.stepNorm (fun Γ ↦ ‖F.clusterNumber Γ‖) R := by
  funext v
  rcases v with ((W | o) | M) <;> rfl

/-! ### The product of a group -/

section Product

variable {X : Type*} (D : Set X)
  (φ : X → Multiset (Finset (C.pi (k + 1) hk).Idx) → ℂ)
  (φ₀ : Multiset (Finset (C.pi (k + 1) hk).Idx) → ℂ)

/-- The product of [WL] `eq:group-product` without the transports, for an arbitrary activity `act`
of the vertices. The links and vacuum occurrences keep their factors, the links with suprema over
`D`. -/
def weightProduct (act : TermConstituent γ t.label.ord_le hk → ℝ≥0∞) (A : StepGroup hk F P) :
    ℝ≥0∞ :=
  (∏ v ∈ A.vertexSet, act v) * A.clusterProduct D φ φ₀

/-- The factor product of a dressed form ([WL] `eq:group-product`) is the product for its own
activities, with the suprema over `D` at the marked polymers. -/
theorem factorProduct_eq_weightProduct
    (H : MarkedConstituent (C.pi k t.label.ord_le) (C.pi (k + 1) hk)
      (TermGroup C γ t.label.ord_le) → X → ℝ≥0∞) (A : StepGroup hk F P) :
    A.factorProduct D φ φ₀ H =
      A.weightProduct D φ φ₀ (vertexActivity F fun M ↦ ⨆ x ∈ D, H M x) :=
  rfl

variable {D φ φ₀} in
/-- [WL] `lem:group-weight`, the sum over the groups with the vertex set `S`, for arbitrary
activities. These groups differ by the links and vacuum occurrences of their marked polymers, whose
factors sum to at most one charge for each cluster that a polymer carries. -/
theorem tsum_weightProduct_le_prod {φb : Multiset (Finset (C.pi (k + 1) hk).Idx) → ℝ}
    (hb : ClusterBounds P D φ φ₀ φb)
    (act : TermConstituent γ t.label.ord_le hk → ℝ≥0∞)
    (S : Finset (TermConstituent γ t.label.ord_le hk)) :
    ∑' g : {g : StepGroup hk F P // g.vertexSet = S}, g.1.weightProduct D φ φ₀ act ≤
      ∏ v ∈ S, act v * Sum.elim (fun _ ↦ 1)
        (fun M ↦ ∏ Γ ∈ M.clusters, clusterCharge φb Γ) v := by
  have hS (g : {g : StepGroup hk F P // g.vertexSet = S}) : g.1.vertexSet = S := g.property
  simp only [weightProduct, hS]
  rw [ENNReal.tsum_mul_left, prod_mul_distrib]
  refine mul_le_mul' le_rfl ((tsum_clusterProduct_le (F := F) D φ φ₀ φb S hb).trans ?_)
  simp [prod_sum_eq_prod_toLeft_mul_prod_toRight S]

variable {D φ φ₀} in
/-- In [WL] `lem:group-weight` for `constituentActivity`, the charges can be absorbed
into the activity of each marked polymer. -/
theorem tsum_weightProduct_le {φb : Multiset (Finset (C.pi (k + 1) hk).Idx) → ℝ}
    (hb : ClusterBounds P D φ φ₀ φb)
    (y : TermGroup C γ t.label.ord_le → ℝ≥0∞) (z : Multiset (TermGroup C γ t.label.ord_le) → ℝ)
    (R : MarkedConstituent (C.pi k t.label.ord_le) (C.pi (k + 1) hk)
      (TermGroup C γ t.label.ord_le) → ℝ≥0∞)
    (S : Finset (TermConstituent γ t.label.ord_le hk)) :
    ∑' g : {g : StepGroup hk F P // g.vertexSet = S},
        g.1.weightProduct D φ φ₀ (constituentActivity y z R) ≤
      ∏ v ∈ S, constituentActivity y z
        (fun M ↦ R M * ∏ Γ ∈ M.clusters, clusterCharge φb Γ) v := by
  refine (tsum_weightProduct_le_prod hb _ S).trans (prod_le_prod ?_)
  rintro ((W | o) | M) _
  · exact (mul_one _).le
  · exact (mul_one _).le
  · exact le_rfl

variable (B : Multiset (Finset (C.pi (k + 1) hk).Idx) → ℝ)
  (S : Finset (TermConstituent γ t.label.ord_le hk))
  (H : MarkedConstituent (C.pi k t.label.ord_le) (C.pi (k + 1) hk)
    (TermGroup C γ t.label.ord_le) → X → ℝ≥0∞)
  (R : MarkedConstituent (C.pi k t.label.ord_le) (C.pi (k + 1) hk)
    (TermGroup C γ t.label.ord_le) → ℝ≥0∞)

/-- `tsum_weightProduct_le` for the factor product of a dressed form, whose factors at the marked
polymers of `S` are at most `R` on `D` ([WL] `lem:group-weight`). -/
theorem tsum_factorProduct_le (hb : ClusterBounds P D φ φ₀ B)
    (hH : ∀ M ∈ S.toRight, ∀ x ∈ D, H M x ≤ R M) :
    ∑' g : {g : StepGroup hk F P // g.vertexSet = S}, g.1.factorProduct D φ φ₀ H ≤
      ∏ v ∈ S, vertexActivity F (fun M ↦ R M * ∏ Γ ∈ M.clusters, clusterCharge B Γ) v := by
  simp only [factorProduct_eq_weightProduct, vertexActivity_eq_constituentActivity]
  refine (tsum_weightProduct_le hb _ _ _ S).trans (prod_le_prod ?_)
  rintro ((W | o) | M) hM
  · exact le_rfl
  · exact le_rfl
  · exact mul_le_mul' (iSup₂_le (hH M (mem_toRight.2 hM))) le_rfl

end Product

/-! ### The weight of the groups with a given vertex set -/

variable [Fintype κ] {Λ : ℝ} {π : ∀ c, UnitaryRep G (d c)}
  {c : DressedLoopConstants Λ} {b : DressedLoopBounds} {a : ℂ} {hG : G.LieInput}
  {m : ℕ} [NeZero m] {hm : C.L ^ (k + 1) * m = C.size} {ℓ : κ → Loop m} {r : ℕ}
  (hF : F.IsDressed π c b a hG) (hP : ∀ Z ∈ P, Cubes.IsConn Z)
  (hγ : IsStepLoops γ (C.L ^ (k + 1)) m hm ℓ Λ r) {τ : ℝ} (hΛ : 2 ≤ Λ) (hτ : τ ≤ c.ν / C.M)
  {X : Type*} (D : Set X)
  (φ : X → Multiset (Finset (C.pi (k + 1) hk).Idx) → ℂ)
  (φ₀ : Multiset (Finset (C.pi (k + 1) hk).Idx) → ℂ)
  (B : Multiset (Finset (C.pi (k + 1) hk).Idx) → ℝ)
  (S : Finset (TermConstituent γ t.label.ord_le hk))
  (H : MarkedConstituent (C.pi k t.label.ord_le) (C.pi (k + 1) hk)
    (TermGroup C γ t.label.ord_le) → X → ℝ≥0∞)
  (R : MarkedConstituent (C.pi k t.label.ord_le) (C.pi (k + 1) hk)
    (TermGroup C γ t.label.ord_le) → ℝ≥0∞)

include hF hP hγ hΛ hτ in
/-- [WL] `eq:group-weight` on any evaluation set. Use `eq:polymer-activity` without
the cluster factors for `R`. The step still needs `ClusterBounds` at `B = φ̄` from Core
`lem:fluctuation-kp`(iv), the vacuum activity bound and `κ ≥ 2⁹ (2 + 16 log 2)`,
and `hH` from [WL] `prop:marked-size` and Core `lem:fluctuation-kp`(ii). -/
theorem tsum_weight_vertexSet_le (hb : ClusterBounds P D φ φ₀ B)
    (hH : ∀ M ∈ S.toRight, ∀ x ∈ D, H M x ≤ R M) :
    ∑' g : {g : StepGroup hk F P // g.vertexSet = S},
      g.1.groupWeight c τ (g.1.factorProduct D φ φ₀ H) ≤
      ENNReal.ofReal (Real.exp (2 * c.ν) / c.ν) *
        ∏ v ∈ S, (ENNReal.ofReal (Real.exp (4 * c.ν * vertexSize Λ v)) *
          vertexActivity F (fun M ↦ R M * ∏ Γ ∈ M.clusters, clusterCharge B Γ) v) := by
  refine tsum_weight_le hF hP hγ hΛ hτ S (vertexSize Λ) _
    (fun g : {g : StepGroup hk F P // g.vertexSet = S} ↦ g.1)
    (fun g ↦ g.1.factorProduct D φ φ₀ H) (fun g ↦ ?_) (tsum_factorProduct_le D φ φ₀ B S H R hb hH)
  simpa only [g.property] using g.1.size_le_sum_vertexSize hF hγ

end StepGroup

end CoreLean.WilsonLoop
