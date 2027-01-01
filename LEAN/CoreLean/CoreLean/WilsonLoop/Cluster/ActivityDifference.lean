module

public import CoreLean.WilsonLoop.Cluster.ClusterGas
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Ring.MultisetProd

/-!
# Rooted differences of cluster weights — a common positive majorant

For the two runs in Supplement `prop:dressed-loops-two-runs`, fix the incompatibility graph
and the positions of each polymer. A missing polymer has activity zero on that side
(`def:matched-groups`). Write `h i = max ‖x i‖ ‖y i‖` for the larger of the two activity norms.
At positive production distance `δ` the paper uses the majorant

`m i = h i + ‖x i - y i‖ / δ`.

We use only `h ≤ m` and `‖x i - y i‖ ≤ δ * (m i - h i)`. This also covers distance zero
with equal activities.

## Main statements

* `Multiset.norm_prod_map_sub_prod_map_le_mul_sub` controls the difference of products by
  `δ * (∏ m - ∏ h)`, counting every occurrence of each polymer.
* `HardCoreGas.norm_clusterWeight_sub_le_mul` compares the difference of the two cluster
  weights with the weight at the majorant activity, in norm.
* `HardCoreGas.summable_and_tsum_rootNorm_sub_mul_le` transfers summability and a bound
  at one root for any nonnegative multiplier on clusters.
* `HardCoreGas.summable_and_tsum_rootNorm_sub_mul_exp_le` sums this comparison at a traversal
  or cube under the Kotecký–Preiss condition for the majorant.
* `HardCoreGas.summable_and_tsum_rootNorm_sub_mul_exp_le_of_pos` uses the paper’s choice
  of `m` at positive distance and separates the two sums on the right.

## Implementation notes

On inserting a polymer `i`, charge the change at that occurrence against `∏ h` on
the remaining factors, and use `m i` for the contribution of all other changes.
Then `(m i - h i) * ∏ h + m i * (∏ m - ∏ h) = m i * ∏ m - h i * ∏ h`.
This bounds the difference directly by the increment of the positive product,
without extracting its linear coefficient. The same Ursell coefficient occurs in
all three cluster weights. Only its norm enters the comparison.

## References

* Supplement `def:matched-groups`, `eq:production-distance`, `prop:dressed-loops-two-runs`.
* [WL] `eq:kp-condition`, `lem:root-bound`.
-/

public section

namespace Multiset

variable {ι R : Type*} [SeminormedCommRing R] [NormOneClass R]

/-- The product estimate of Supplement `prop:dressed-loops-two-runs`. In a telescoping
difference we may bound the factors of the first product by `h` and those of the second
by `m`. In particular one can take `h i = max ‖x i‖ ‖y i‖` and any majorant `m ≥ h`.
No division by a factor or by the distance is needed. -/
theorem norm_prod_map_sub_prod_map_le_mul_sub (s : Multiset ι) {x y : ι → R} {h m : ι → ℝ}
    {δ : ℝ} (hx : ∀ i ∈ s, ‖x i‖ ≤ h i) (hy : ∀ i ∈ s, ‖y i‖ ≤ m i)
    (hxy : ∀ i ∈ s, ‖x i - y i‖ ≤ δ * (m i - h i)) :
    ‖(s.map x).prod - (s.map y).prod‖ ≤ δ * ((s.map m).prod - (s.map h).prod) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons i s ih =>
    simp only [mem_cons, forall_eq_or_imp] at hx hy hxy
    have hx' := s.norm_prod_map_le hx.2
    have hsub := ih hx.2 hy.2 hxy.2
    simp only [map_cons, prod_cons]
    calc
      ‖x i * (s.map x).prod - y i * (s.map y).prod‖
        = ‖(x i - y i) * (s.map x).prod + y i * ((s.map x).prod - (s.map y).prod)‖ := by
            rw [sub_mul, mul_sub, sub_add_sub_cancel]
      _ ≤ ‖x i - y i‖ * ‖(s.map x).prod‖ + ‖y i‖ * ‖(s.map x).prod - (s.map y).prod‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      _ ≤ δ * (m i - h i) * (s.map h).prod + m i * (δ * ((s.map m).prod - (s.map h).prod)) :=
        add_le_add (mul_le_mul hxy.1 hx' (norm_nonneg _) ((norm_nonneg _).trans hxy.1))
          (mul_le_mul hy.1 hsub (norm_nonneg _) ((norm_nonneg _).trans hy.1))
      _ = δ * (m i * (s.map m).prod - h i * (s.map h).prod) := by ring

end Multiset

namespace CoreLean.WilsonLoop

namespace ClusterGas

variable {K I E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

/-- A comparison of weights at a position passes to their rooted norms
(Supplement `prop:dressed-loops-two-runs`). Only weights through the root matter. -/
lemma rootNorm_mk_le_mul (J : K → Finset I) {Φ : K → E} {Ψ : K → F} {δ : ℝ} {b : I}
    (h : ∀ Γ, b ∈ J Γ → ‖Φ Γ‖ ≤ δ * ‖Ψ Γ‖) (Γ : K) :
    (mk J Φ).rootNorm b Γ ≤ δ * (mk J Ψ).rootNorm b Γ := by
  by_cases hb : b ∈ J Γ
  · rw [rootNorm_of_mem (mk J Φ) hb, rootNorm_of_mem (mk J Ψ) hb]
    exact h Γ hb
  · rw [rootNorm_of_notMem (mk J Φ) hb, rootNorm_of_notMem (mk J Ψ) hb, mul_zero]

/-- Transfer a summable rooted majorant to weights on the same positions
(Supplement `prop:dressed-loops-two-runs`). The multiplier can be any nonnegative
function of the cluster, in particular the exponential of its total size. -/
theorem summable_and_tsum_rootNorm_mul_le_of_norm_le_mul (J : K → Finset I)
    {Φ : K → E} {Ψ : K → F} {δ : ℝ} {b : I} (w : K → ℝ) (hw : ∀ Γ, 0 ≤ w Γ)
    (h : ∀ Γ, b ∈ J Γ → ‖Φ Γ‖ ≤ δ * ‖Ψ Γ‖)
    (hs : Summable fun Γ ↦ (mk J Ψ).rootNorm b Γ * w Γ) :
    (Summable fun Γ ↦ (mk J Φ).rootNorm b Γ * w Γ) ∧
      ∑' Γ, (mk J Φ).rootNorm b Γ * w Γ ≤ δ * ∑' Γ, (mk J Ψ).rootNorm b Γ * w Γ := by
  have hle : ∀ Γ, (mk J Φ).rootNorm b Γ * w Γ ≤ δ * ((mk J Ψ).rootNorm b Γ * w Γ) :=
    fun Γ ↦ (mul_le_mul_of_nonneg_right (rootNorm_mk_le_mul J h Γ) (hw Γ)).trans_eq
      (mul_assoc _ _ _)
  have hsum := Summable.of_nonneg_of_le
    (fun Γ ↦ mul_nonneg (rootNorm_nonneg (mk J Φ) b Γ) (hw Γ)) hle (hs.mul_left δ)
  exact ⟨hsum, (hsum.tsum_le_tsum hle (hs.mul_left δ)).trans_eq (hs.tsum_mul_left δ)⟩

end ClusterGas

namespace HardCoreGas

variable {Q I : Type*}

/-- For nonnegative real activities the only sign in the weight comes from the Ursell
coefficient ([WL] `sec:reference-gas`, Supplement `prop:dressed-loops-two-runs`).
The product on the right counts polymers with multiplicity. -/
lemma norm_clusterWeight_withActivity_of_nonneg (G : HardCoreGas Q) (Γ : Multiset Q)
    {m : Q → ℝ} (hm : ∀ i ∈ Γ, 0 ≤ m i) :
    ‖(G.withActivity fun i ↦ (m i : ℂ)).clusterWeight Γ‖ =
      ‖(G.ursell Γ : ℂ)‖ * (Γ.map m).prod := by
  rw [clusterWeight_withActivity, norm_mul, Multiset.norm_prod_map]
  refine congrArg (fun s : Multiset ℝ ↦ ‖(G.ursell Γ : ℂ)‖ * s.prod) ?_
  exact Multiset.map_congr rfl fun i hi ↦ (Complex.norm_real _).trans
    (Real.norm_of_nonneg (hm i hi))

/-- The cost of changing the activities is bounded by the increment in the norm of
the cluster weight between the nonnegative activities `h` and `m`
(Supplement `prop:dressed-loops-two-runs`). In particular the term with no change
need not be charged, even when a polymer occurs several times. -/
theorem norm_clusterWeight_sub_le_mul_sub (G : HardCoreGas Q) (Γ : Multiset Q)
    {x y : Q → ℂ} {h m : Q → ℝ} {δ : ℝ}
    (hx : ∀ i ∈ Γ, ‖x i‖ ≤ h i) (hy : ∀ i ∈ Γ, ‖y i‖ ≤ m i)
    (hxy : ∀ i ∈ Γ, ‖x i - y i‖ ≤ δ * (m i - h i)) :
    ‖(G.withActivity x).clusterWeight Γ - (G.withActivity y).clusterWeight Γ‖ ≤
      δ * (‖(G.withActivity fun i ↦ (m i : ℂ)).clusterWeight Γ‖ -
        ‖(G.withActivity fun i ↦ (h i : ℂ)).clusterWeight Γ‖) := by
  have hm : ∀ i ∈ Γ, 0 ≤ m i := fun i hi ↦ (norm_nonneg _).trans (hy i hi)
  have hh : ∀ i ∈ Γ, 0 ≤ h i := fun i hi ↦ (norm_nonneg _).trans (hx i hi)
  rw [G.norm_clusterWeight_withActivity_of_nonneg Γ hm,
    G.norm_clusterWeight_withActivity_of_nonneg Γ hh, ← mul_sub, mul_left_comm δ,
    clusterWeight_withActivity, clusterWeight_withActivity, ← mul_sub, norm_mul]
  exact mul_le_mul_of_nonneg_left (Γ.norm_prod_map_sub_prod_map_le_mul_sub hx hy hxy)
    (norm_nonneg _)

/-- Pointwise comparison of cluster weights in Supplement `prop:dressed-loops-two-runs`.
The graph is common to the two runs and the majorant. The hypotheses on the activities
are needed only on the polymers occurring in `Γ`. -/
theorem norm_clusterWeight_sub_le_mul (G : HardCoreGas Q) (Γ : Multiset Q)
    {x y : Q → ℂ} {m : Q → ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hm : ∀ i ∈ Γ, max ‖x i‖ ‖y i‖ ≤ m i)
    (hxy : ∀ i ∈ Γ, ‖x i - y i‖ ≤ δ * (m i - max ‖x i‖ ‖y i‖)) :
    ‖(G.withActivity x).clusterWeight Γ - (G.withActivity y).clusterWeight Γ‖ ≤
      δ * ‖(G.withActivity fun i ↦ (m i : ℂ)).clusterWeight Γ‖ := by
  have hx : ∀ i ∈ Γ, ‖x i‖ ≤ max ‖x i‖ ‖y i‖ := fun i _ ↦ le_max_left _ _
  have hy : ∀ i ∈ Γ, ‖y i‖ ≤ m i := fun i hi ↦ (le_max_right _ _).trans (hm i hi)
  exact (G.norm_clusterWeight_sub_le_mul_sub Γ hx hy hxy).trans
    (mul_le_mul_of_nonneg_left (sub_le_self _ (norm_nonneg _)) hδ)

/-- The rooted comparison in Supplement `prop:dressed-loops-two-runs` with any
nonnegative cluster weight `w`. This form also allows a restriction to a subfamily
of the clusters by setting `w` to zero elsewhere. It only needs summability of the
weighted rooted series for the majorant gas. -/
theorem summable_and_tsum_rootNorm_sub_mul_le [DecidableEq I] (G : HardCoreGas Q)
    (J : Q → Finset I) {x y : Q → ℂ} {m : Q → ℝ} {δ : ℝ} {b : I}
    (hδ : 0 ≤ δ) (hm : ∀ i, max ‖x i‖ ‖y i‖ ≤ m i)
    (hxy : ∀ i, ‖x i - y i‖ ≤ δ * (m i - max ‖x i‖ ‖y i‖))
    (w : Multiset Q → ℝ) (hw : ∀ Γ, 0 ≤ w Γ)
    (hs : Summable fun Γ ↦
      ((G.withActivity fun i ↦ (m i : ℂ)).toClusterGas J).rootNorm b Γ * w Γ) :
    (Summable fun Γ ↦ (ClusterGas.mk (G.toClusterGas J).positions
      ((G.withActivity x).clusterWeight - (G.withActivity y).clusterWeight)).rootNorm b Γ *
        w Γ) ∧
    (∑' Γ, (ClusterGas.mk (G.toClusterGas J).positions
      ((G.withActivity x).clusterWeight - (G.withActivity y).clusterWeight)).rootNorm b Γ *
        w Γ) ≤
      δ * ∑' Γ, ((G.withActivity fun i ↦ (m i : ℂ)).toClusterGas J).rootNorm b Γ * w Γ := by
  refine ClusterGas.summable_and_tsum_rootNorm_mul_le_of_norm_le_mul
    (G.toClusterGas J).positions (Ψ := (G.withActivity fun i ↦ (m i : ℂ)).clusterWeight)
    w hw ?_ hs
  exact fun Γ _ ↦ G.norm_clusterWeight_sub_le_mul Γ hδ (fun i _ ↦ hm i) (fun i _ ↦ hxy i)

/-- **Rooted cluster differences from one positive majorant**
(Supplement `prop:dressed-loops-two-runs`, `eq:production-distance`).
At a traversal or cube `b`, the differences of the cluster weights are absolutely summable
with the exponential weight for `d`. Their weighted sum of norms costs at most the production
distance `δ` times the local majorant sum of [WL] `lem:root-bound`.

Both activities are on the same graph, with the same positions `J`. In the application the
graph on the union must induce the given graph on each active side, and missing activities
are zero (`def:matched-groups`). -/
theorem summable_and_tsum_rootNorm_sub_mul_exp_le [DecidableEq I] (G : HardCoreGas Q)
    (J : Q → Finset I) (x y : Q → ℂ) (m d a : Q → ℝ) (δ : ℝ) (b : I)
    (hδ : 0 ≤ δ) (hm : ∀ i, max ‖x i‖ ‖y i‖ ≤ m i)
    (hxy : ∀ i, ‖x i - y i‖ ≤ δ * (m i - max ‖x i‖ ‖y i‖))
    (hKP : G.KP (fun i ↦ m i * Real.exp (d i)) a)
    (hs : Summable fun i : {i // b ∈ J i} ↦ m i * Real.exp (a i + d i)) :
    (Summable fun Γ ↦ (ClusterGas.mk (G.toClusterGas J).positions
      ((G.withActivity x).clusterWeight - (G.withActivity y).clusterWeight)).rootNorm b Γ *
        Real.exp (Γ.map d).sum) ∧
    (∑' Γ, (ClusterGas.mk (G.toClusterGas J).positions
      ((G.withActivity x).clusterWeight - (G.withActivity y).clusterWeight)).rootNorm b Γ *
        Real.exp (Γ.map d).sum) ≤
      δ * ∑' i : {i // b ∈ J i}, m i * Real.exp (a i + d i) := by
  let M := G.withActivity fun i ↦ (m i : ℂ)
  have hc : ∀ i, ‖M.activity i‖ ≤ m i := by
    intro i
    have hi : 0 ≤ m i := (norm_nonneg _).trans ((le_max_left _ _).trans (hm i))
    rw [withActivity_activity, Complex.norm_real, Real.norm_of_nonneg hi]
  have hM : M.KP (fun i ↦ m i * Real.exp (d i)) a := (G.kp_withActivity _).2 hKP
  have hsum := M.summable_rootNorm_mul_exp_toClusterGas (J := J) (b := b) hc hM hs
  have hle := M.tsum_rootNorm_mul_exp_toClusterGas_le (J := J) (b := b) hc hM hs
  obtain ⟨hsum', hle'⟩ := G.summable_and_tsum_rootNorm_sub_mul_le J hδ hm hxy
    (fun Γ ↦ Real.exp (Γ.map d).sum) (fun _ ↦ (Real.exp_pos _).le) hsum
  exact ⟨hsum', hle'.trans (mul_le_mul_of_nonneg_left hle hδ)⟩

/-- **The positive-distance majorant of Supplement `prop:dressed-loops-two-runs`.**
Use the larger of the two norms plus the norm of the change divided by `δ` as activity.
At the root, the required summability splits into that of the larger norms and that of
the changes. In the resulting estimate the first sum carries the factor `δ` and the
second is the sum to which `eq:production-distance` applies directly.

For distance zero and equal activities use `summable_and_tsum_rootNorm_sub_mul_exp_le`
with any common majorant satisfying the root bound. -/
theorem summable_and_tsum_rootNorm_sub_mul_exp_le_of_pos [DecidableEq I] (G : HardCoreGas Q)
    (J : Q → Finset I) (x y : Q → ℂ) (d a : Q → ℝ) {δ : ℝ} (b : I) (hδ : 0 < δ)
    (hKP : G.KP
      (fun i ↦ (max ‖x i‖ ‖y i‖ + ‖x i - y i‖ / δ) * Real.exp (d i)) a)
    (hs : Summable fun i : {i // b ∈ J i} ↦ max ‖x i‖ ‖y i‖ * Real.exp (a i + d i))
    (hsΔ : Summable fun i : {i // b ∈ J i} ↦ ‖x i - y i‖ * Real.exp (a i + d i)) :
    (Summable fun Γ ↦ (ClusterGas.mk (G.toClusterGas J).positions
      ((G.withActivity x).clusterWeight - (G.withActivity y).clusterWeight)).rootNorm b Γ *
        Real.exp (Γ.map d).sum) ∧
    (∑' Γ, (ClusterGas.mk (G.toClusterGas J).positions
      ((G.withActivity x).clusterWeight - (G.withActivity y).clusterWeight)).rootNorm b Γ *
        Real.exp (Γ.map d).sum) ≤
      δ * (∑' i : {i // b ∈ J i}, max ‖x i‖ ‖y i‖ * Real.exp (a i + d i)) +
        ∑' i : {i // b ∈ J i}, ‖x i - y i‖ * Real.exp (a i + d i) := by
  let m := fun i ↦ max ‖x i‖ ‖y i‖ + ‖x i - y i‖ / δ
  have hm : ∀ i, max ‖x i‖ ‖y i‖ ≤ m i :=
    fun i ↦ le_add_of_nonneg_right (div_nonneg (norm_nonneg _) hδ.le)
  have hxy : ∀ i, ‖x i - y i‖ ≤ δ * (m i - max ‖x i‖ ‖y i‖) := by
    intro i
    dsimp only [m]
    rw [add_sub_cancel_left, mul_div_cancel₀ _ hδ.ne']
  have hsum := (hs.hasSum.add (hsΔ.hasSum.div_const δ)).congr_fun
    (g := fun i : {i // b ∈ J i} ↦ m i * Real.exp (a i + d i))
    (fun i ↦ by simp only [m, add_mul, div_mul_eq_mul_div])
  obtain ⟨hs', hle⟩ := G.summable_and_tsum_rootNorm_sub_mul_exp_le
    J x y m d a δ b hδ.le hm hxy hKP hsum.summable
  refine ⟨hs', hle.trans_eq ?_⟩
  rw [hsum.tsum_eq, mul_add, mul_div_cancel₀ _ hδ.ne']

end HardCoreGas

end CoreLean.WilsonLoop
