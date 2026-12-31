module

public import CoreLean.WilsonLoop.Proof.CollarOccurrences
public import CoreLean.WilsonLoop.Proof.PolymerRootReduction
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Polymer vertices without members

## Main definitions

`MemberlessVertexData` encodes the vertices, their cube counts and the numerical conditions.
`PolymerFiber` records the choices at one polymer. `PolymerKPInput` collects the two
cluster estimates and the smallness conditions for `polymerMajorant`.

## Main statements

`rootedSumLE_polymer` counts vertices whose polymer contains a given cube.
`rootedSumLE_collar` applies the root reduction and adds the two totals.
`IsDressed.rootedSumLE_polymerWeight_on` supplies the reduction on occurring vertices.
`PolymerKPInput.of_forall` derives both smallness conditions from the uniform KP estimates.

## Implementation notes

Use any vertex type and restrict to the set `U` of interest. Its vertices are determined
by the polymer, the nonempty subset of fine cubes and the two sets of clusters. The count
allows dependencies between all these choices. No change to the step group is needed.

## References

[WL] `eq:vertex-constants`, `eq:polymer-activity`, `eq:count-conditions`, `eq:root-reduction`,
`prop:rooted-sums`(iv), `eq:collar-total`, `prop:collar-count`.
-/

@[expose] public section

open Finset Real SimpleGraph

noncomputable section

namespace CoreLean.WilsonLoop.Cubes

open _root_.CoreLean.PolymerGrid

variable {ι V : Type*} {m L : ℕ} {r c κ' ν Λ : ℝ}

/-- The nonempty subsets of fine cubes in [WL] `prop:rooted-sums`(iv). -/
theorem sum_exp_powerset_erase_empty [DecidableEq ι] (s : Finset ι) (κ' : ℝ) :
    ∑ Y ∈ s.powerset.erase ∅, exp (-κ' * #Y) = (1 + exp (-κ')) ^ #s - 1 := by
  rw [sum_erase_eq_sub (mem_powerset.mpr (empty_subset _))]
  have h := prod_one_add (f := fun _ : ι ↦ exp (-κ')) s
  simp only [prod_const] at h
  rw [h]
  simp [← exp_nat_mul, mul_comm (-κ')]

/-- The component factor in [WL] `prop:rooted-sums`(iv), for at most `L⁴ n` fine cubes. -/
theorem sum_exp_powerset_erase_empty_le [DecidableEq ι] (s : Finset ι) {n : ℕ}
    (hs : #s ≤ L ^ 4 * n) (hκ : (L : ℝ) ^ 4 * exp (-κ') ≤ 1) :
    ∑ Y ∈ s.powerset.erase ∅, exp (-κ' * #Y) ≤ (L : ℝ) ^ 4 * exp (-κ') * exp (2 * n) := by
  rw [sum_exp_powerset_erase_empty]
  let a := (L : ℝ) ^ 4 * exp (-κ')
  have ha : 0 ≤ a := by unfold a; positivity
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  have hp : (1 + exp (-κ')) ^ #s ≤ exp (a * n) := by
    have hp := prod_one_add_le_exp_sum s (f := fun _ ↦ exp (-κ')) (fun _ ↦ (exp_pos _).le)
    rw [prod_const, sum_const, nsmul_eq_mul] at hp
    refine hp.trans (exp_le_exp.mpr ?_)
    have h : (#s : ℝ) ≤ (L : ℝ) ^ 4 * n := by exact_mod_cast hs
    exact (mul_le_mul_of_nonneg_right h (exp_pos _).le).trans_eq (by unfold a; ring)
  refine (sub_le_sub_right hp 1).trans ((exp_sub_one_le_mul_exp _).trans ?_)
  calc
    a * n * exp (a * n) ≤ a * exp n * exp n := by
      have hne : (n : ℝ) ≤ exp n :=
        (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)
      exact mul_le_mul (mul_le_mul_of_nonneg_left hne ha)
        (exp_le_exp.mpr (mul_le_of_le_one_left hn hκ)) (exp_pos _).le (by positivity)
    _ = _ := by rw [mul_assoc, ← exp_add, two_mul]

/-- The absorption condition in [WL] `prop:collar-count` for the constant of Core
`lem:fluctuation-kp`. -/
theorem collar_cost_le_one {κ : ℝ} (hκ : 1 ≤ κ) :
    (6 * exp 1 + 1) * cKP κ + 1 / 800 ≤ 1 := by
  have h : exp (-4 * κ) ≤ 1 / 4 := by
    rw [show -4 * κ = -(4 * κ) by ring, exp_neg, ← one_div]
    apply one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 4)
    linarith [add_one_le_exp (4 * κ)]
  unfold cKP
  have h' := mul_le_mul (show 6 * exp 1 + 1 ≤ 19 by linarith [exp_one_lt_three])
    h (exp_pos _).le (by norm_num)
  linarith

/-- After paying for both cluster sums and the fine cubes, one component retains
rate `r - 3` ([WL] `prop:collar-count`). -/
theorem component_factor_le (hc : (6 * exp 1 + 1) * c + 1 / 800 ≤ 1) (n : ℕ) :
    exp (-(r - c - 1 / 800) * n) * exp (2 * n) *
      exp (2 * exp 1 * c * n) * exp (4 * exp 1 * c * n) ≤ exp (-(r - 3) * n) := by
  rw [← exp_add, ← exp_add, ← exp_add, exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α := ℝ) n)]

/-- The spare two units of decay in [WL] `prop:rooted-sums`(iv). The sharper
`PolymerGrid.sum_animal_weights` already counts the same wall-connected sets. -/
theorem sum_exp_connected_le [NeZero m] (hr : 10 ≤ r) (x : Cube m) (s : Finset (Finset (Cube m)))
    (hs : ∀ M ∈ s, x ∈ M ∧ IsConn M) :
    ∑ M ∈ s, exp (-(r - 5) * #M) ≤ 1 := by
  have h := sum_animal_weights s (fun M hM ↦ (isConn_iff M).mp (hs M hM).2)
    x (x := r - 5) (by linarith [log_two_lt_d9])
  rw [filter_true_of_mem (fun M _ ↦ (hs M.val M.property).1), univ_eq_attach] at h
  exact (sum_attach s (fun M ↦ exp (-(r - 5) * #M))).symm.trans_le
    (h.trans (by norm_num))

/-- The prefactor for a vertex without members under [WL] `eq:count-conditions`. -/
theorem exp_reserve_le_two (hΛ : 1 ≤ Λ) (hν : ν ≤ 1 / (1.2 * 10 ^ 6 * Λ)) :
    exp (198 * ν) ≤ 2 := by
  have hν' : ν ≤ 1 / (1.2 * 10 ^ 6) := hν.trans
    (one_div_le_one_div_of_le (by norm_num) (le_mul_of_one_le_right (by norm_num) hΛ))
  rw [← exp_log (by norm_num : (0 : ℝ) < 2), exp_le_exp]
  linarith [log_two_gt_d9]

variable {B B₀ : Multiset (Finset (Cube m)) → ℝ}
  {Y : V → Finset ι} {T T' : V → Finset (Multiset (Finset (Cube m)))}

/-- The display after [WL] `eq:root-reduction` with no members and the extra
collar factor of `prop:collar-count`. Here `Y` records the union of the fine cubes. -/
def polymerMajorant (B B₀ : Multiset (Finset (Cube m)) → ℝ) (ν a r c κ' : ℝ)
    (M : Finset (Cube m)) (Y : Finset ι) (T T' : Finset (Multiset (Finset (Cube m)))) : ℝ :=
  exp (198 * ν) * a * exp (-(r - c - 1 / 800) * #M) * exp (-κ' * #Y) *
    (∏ Γ ∈ T, weightedCharge (linkArgument B Γ) Γ) *
    ∏ Γ ∈ T', weightedCharge (2 * (B Γ + B₀ Γ)) Γ

/-- Nonnegativity of the majorant after [WL] `eq:root-reduction`, also for
combinations of components and clusters absent from the vertex set. -/
theorem polymerMajorant_nonneg {a : ℝ} (ha : 0 ≤ a) (hB : ∀ Γ, 0 ≤ B Γ)
    (hB₀ : ∀ Γ, 0 ≤ B₀ Γ) (P : Finset (Cube m)) (y : Finset ι)
    (t t' : Finset (Multiset (Finset (Cube m)))) :
    0 ≤ polymerMajorant B B₀ ν a r c κ' P y t t' := by
  exact mul_nonneg (mul_nonneg (by positivity)
    (prod_nonneg fun Γ _ ↦ weightedCharge_nonneg (linkArgument_nonneg (hB Γ)) Γ))
    (prod_nonneg fun Γ _ ↦ weightedCharge_nonneg
      (mul_nonneg zero_le_two (add_nonneg (hB Γ) (hB₀ Γ))) Γ)

/-- The two local cluster bounds and the smallness estimates used in
[WL] `prop:collar-count`. Uniform KP bounds supply this input by `of_forall`. -/
structure PolymerKPInput (M : Finset (Cube m)) (B B₀ : Multiset (Finset (Cube m)) → ℝ)
    (c : ℝ) : Prop where
  present : WeightedClusterBound M B (c * #M)
  reference : WeightedClusterBound M B₀ (c * #M)
  linkArgument_le_one : ∀ Γ, ClusterNotSim Γ M → linkArgument B Γ ≤ 1
  exp_two_add_le : ∀ Γ, ClusterNotSim Γ M → exp (2 * (B Γ + B₀ Γ)) ≤ exp 1

/-- Apply Core `lem:fluctuation-kp`(iv) at one cube `j` incompatible with the cluster: `Γ ≁ {j}`
and `c #({j}) = c` give `B(Γ) e^{9 log 2 N(Γ) + N(Γ)} ≤ c` ([WL] the proof of
`lem:group-weight`). -/
theorem WeightedClusterBound.mul_exp_le_of_forall
    (h : ∀ P, WeightedClusterBound P B (c * #P)) {M Γ} (hΓ : ClusterNotSim Γ M) :
    B Γ * exp (9 * log 2 * clusterVolume Γ + clusterVolume Γ) ≤ c := by
  obtain ⟨Z, hZ, i, hi, j, _, hij⟩ := hΓ
  have hj : ClusterNotSim Γ {j} := ⟨Z, hZ, i, hi, j, mem_singleton_self _, hij⟩
  simpa only [sum_singleton, card_singleton, Nat.cast_one, mul_one] using
    (h {j}).sum_le {Γ} (by simpa using hj)

/-- Apply Core `lem:fluctuation-kp`(iv) at one cube incompatible with the cluster.
The resulting bound pays for the exponential in [WL] `eq:vertex-constants`. -/
theorem WeightedClusterBound.exp_mul_le_of_forall
    (h : ∀ P, WeightedClusterBound P B (c * #P)) {M Γ} (hΓ : ClusterNotSim Γ M) :
    exp (9 * log 2 * clusterVolume Γ) * B Γ ≤ c := by
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (le_add_of_nonneg_right (clusterVolume_nonneg Γ)))
    ((h M).nonneg Γ)).trans (mul_exp_le_of_forall h hΓ)

/-- In [WL] `prop:collar-count` the uniform KP bounds on the two terms suffice
for both smallness conditions, under the existing absorption inequality. -/
theorem PolymerKPInput.of_forall (hc : (6 * exp 1 + 1) * c + 1 / 800 ≤ 1)
    (h : ∀ P, WeightedClusterBound P B (c * #P))
    (h₀ : ∀ P, WeightedClusterBound P B₀ (c * #P)) (M : Finset (Cube m)) :
    PolymerKPInput M B B₀ c := by
  have hsmall : 4 * c ≤ 1 := by
    by_contra! hc'
    nlinarith [exp_one_gt_two]
  refine ⟨h M, h₀ M, ?_, ?_⟩
  · intro Γ hΓ
    rw [linkArgument, mul_assoc]
    linarith [WeightedClusterBound.exp_mul_le_of_forall h hΓ]
  intro Γ hΓ
  have hd : 1 ≤ exp (9 * log 2 * clusterVolume Γ) :=
    one_le_exp_iff.mpr (mul_nonneg (mul_nonneg (by norm_num) (log_nonneg (by norm_num)))
      (clusterVolume_nonneg Γ))
  have hb : B Γ ≤ c := (le_mul_of_one_le_left ((h M).nonneg Γ) hd).trans
    (WeightedClusterBound.exp_mul_le_of_forall h hΓ)
  have hb₀ : B₀ Γ ≤ c := (le_mul_of_one_le_left ((h₀ M).nonneg Γ) hd).trans
    (WeightedClusterBound.exp_mul_le_of_forall h₀ hΓ)
  exact exp_le_exp.mpr (by linarith)

/-- At fixed polymer, the three choices in [WL] `prop:rooted-sums`(iv)
and `prop:collar-count`. The polymer here need not be connected. -/
structure PolymerFiber (s : Finset V) (M : Finset (Cube m)) (F : Finset ι)
    (Y : V → Finset ι) (T T' : V → Finset (Multiset (Finset (Cube m)))) : Prop where
  injOn : Set.InjOn (fun v ↦ (Y v, T v, T' v)) s
  fine : ∀ v ∈ s, (Y v).Nonempty ∧ Y v ⊆ F
  links : ∀ v ∈ s, ∀ Γ ∈ T v, ClusterNotSim Γ M
  collar : ∀ v ∈ s, ∀ Γ ∈ T' v, ClusterNotSim Γ M

/-- Encoding and numerical conditions for the vertices without members in
[WL] `prop:rooted-sums`(iv). The index type `ι` names the fine cubes. -/
structure MemberlessVertexData (U : Set V) (M : V → Finset (Cube m)) (ι : Type*)
    (L : ℕ) (ν Λ r c κ' : ℝ) where
  /-- Available fine cubes of each polymer. -/
  fine : Finset (Cube m) → Finset ι
  /-- Union of the cubes of the selected components. -/
  selected : V → Finset ι
  /-- Clusters carried by the vertex. -/
  links : V → Finset (Multiset (Finset (Cube m)))
  /-- Further clusters from `eq:collar-occurrences`. -/
  collar : V → Finset (Multiset (Finset (Cube m)))
  injOn : Set.InjOn (fun v ↦ (M v, selected v, links v, collar v)) U
  isConn : ∀ v ∈ U, IsConn (M v)
  card_fine_le : ∀ v ∈ U, #(fine (M v)) ≤ L ^ 4 * #(M v)
  fine_nonempty_subset : ∀ v ∈ U, (selected v).Nonempty ∧ selected v ⊆ fine (M v)
  link_notSim : ∀ v ∈ U, ∀ Γ ∈ links v, ClusterNotSim Γ (M v)
  collar_notSim : ∀ v ∈ U, ∀ Γ ∈ collar v, ClusterNotSim Γ (M v)
  one_le : 1 ≤ Λ
  reserve_le : ν ≤ 1 / (1.2 * 10 ^ 6 * Λ)
  ten_le_rate : 10 ≤ r
  component_le : (L : ℝ) ^ 4 * exp (-κ') ≤ 1
  cost_le : (6 * exp 1 + 1) * c + 1 / 800 ≤ 1

/-- Sum the three independent upper bounds at fixed polymer, as in the proof of
[WL] `prop:collar-count`, for any finite family `𝒴` of fine sets which contains every
`Y v` and whose exponential sum is at most `Φ`. Injectivity prevents counting the same
data twice. Both cluster sums are paid by `PolymerKPInput`. -/
theorem sum_polymerMajorant_le_of_sum_exp_le {a Φ : ℝ} (ha : 0 ≤ a) (M : Finset (Cube m))
    {F : Finset ι} (𝒴 : Finset (Finset ι)) (hΦ : ∑ y ∈ 𝒴, exp (-κ' * #y) ≤ Φ)
    (kp : PolymerKPInput M B B₀ c) {s : Finset V} (data : PolymerFiber s M F Y T T')
    (hY : ∀ v ∈ s, Y v ∈ 𝒴) :
    ∑ v ∈ s, polymerMajorant B B₀ ν a r c κ' M (Y v) (T v) (T' v) ≤
      exp (198 * ν) * a * exp (-(r - c - 1 / 800) * #M) * Φ *
        exp (2 * exp 1 * c * #M) * exp (4 * exp 1 * c * #M) := by
  classical
  let D := exp (198 * ν) * a * exp (-(r - c - 1 / 800) * #M)
  let f := fun y : Finset ι ↦ exp (-κ' * #y)
  let l := fun t : Finset (Multiset (Finset (Cube m))) ↦
    ∏ Γ ∈ t, weightedCharge (linkArgument B Γ) Γ
  let j := fun t : Finset (Multiset (Finset (Cube m))) ↦
    ∏ Γ ∈ t, weightedCharge (2 * (B Γ + B₀ Γ)) Γ
  have hl (t) : 0 ≤ l t := prod_nonneg fun Γ _ ↦
    weightedCharge_nonneg (linkArgument_nonneg (kp.present.nonneg Γ)) Γ
  have hj (t) : 0 ≤ j t := prod_nonneg fun Γ _ ↦
    weightedCharge_nonneg (mul_nonneg zero_le_two
      (add_nonneg (kp.present.nonneg Γ) (kp.reference.nonneg Γ))) Γ
  have hD : 0 ≤ D := by unfold D; positivity
  have hΦ₀ : 0 ≤ Φ := (sum_nonneg fun y _ ↦ (exp_pos _).le).trans hΦ
  have hlink := kp.present.sum_link_le kp.linkArgument_le_one (s.image T) (by
    rintro _ h
    obtain ⟨v, hv, rfl⟩ := mem_image.mp h
    exact data.links v hv)
  have hcol := kp.present.sum_collar_le kp.reference kp.exp_two_add_le (s.image T') (by
    rintro _ h
    obtain ⟨v, hv, rfl⟩ := mem_image.mp h
    exact data.collar v hv)
  calc
    _ ≤ ∑ z ∈ 𝒴 ×ˢ (s.image T ×ˢ s.image T'), D * f z.1 * l z.2.1 * j z.2.2 := by
      refine sum_le_sum_of_injOn _ data.injOn ?_ (fun _ _ ↦ le_rfl) ?_
      · intro z hz
        obtain ⟨v, hv, rfl⟩ := mem_image.mp hz
        exact mem_product.mpr ⟨hY v hv,
          mem_product.mpr ⟨mem_image_of_mem T hv, mem_image_of_mem T' hv⟩⟩
      · exact fun z _ _ ↦ polymerMajorant_nonneg (ν := ν) (r := r) (κ' := κ') (c := c)
          ha kp.present.nonneg kp.reference.nonneg M z.1 z.2.1 z.2.2
    _ = D * (∑ y ∈ 𝒴, f y) * (∑ t ∈ s.image T, l t) * (∑ t ∈ s.image T', j t) := by
      simp only [sum_product, ← mul_sum, ← sum_mul]
    _ ≤ D * Φ * exp (2 * exp 1 * c * #M) * exp (4 * exp 1 * c * #M) :=
      mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hΦ hD) hlink
        (sum_nonneg fun t _ ↦ hl t) (by positivity)) hcol
          (sum_nonneg fun t _ ↦ hj t) (by positivity)

/-- Sum the three independent upper bounds at fixed polymer, as in the proof of
[WL] `prop:collar-count`. Injectivity prevents counting the same data twice. -/
theorem sum_polymerMajorant_le {a : ℝ} (ha : 0 ≤ a) (M : Finset (Cube m)) (F : Finset ι)
    (hF : #F ≤ L ^ 4 * #M) (hκ : (L : ℝ) ^ 4 * exp (-κ') ≤ 1)
    (hc : (6 * exp 1 + 1) * c + 1 / 800 ≤ 1)
    (kp : PolymerKPInput M B B₀ c) {s : Finset V} (data : PolymerFiber s M F Y T T') :
    ∑ v ∈ s, polymerMajorant B B₀ ν a r c κ' M (Y v) (T v) (T' v) ≤
      exp (198 * ν) * a * ((L : ℝ) ^ 4 * exp (-κ')) * exp (-(r - 3) * #M) := by
  classical
  refine (sum_polymerMajorant_le_of_sum_exp_le ha M (F.powerset.erase ∅)
    (sum_exp_powerset_erase_empty_le F hF hκ) kp data fun v hv ↦
      mem_erase.mpr ⟨(data.fine v hv).1.ne_empty, mem_powerset.mpr (data.fine v hv).2⟩).trans ?_
  have hA : 0 ≤ exp (198 * ν) * a * ((L : ℝ) ^ 4 * exp (-κ')) := by positivity
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (component_factor_le (r := r) hc #M) hA)
  ring

variable {U : Set V} {M : V → Finset (Cube m)}
  (D : MemberlessVertexData U M ι L ν Λ r c κ')

/-- Restrict the encoding of [WL] `prop:rooted-sums`(iv) to a single polymer. -/
theorem MemberlessVertexData.fiber {s : Finset V} (hs : ∀ v ∈ s, v ∈ U)
    (P : Finset (Cube m)) :
    PolymerFiber (s.filter fun v ↦ M v = P) P (D.fine P) D.selected D.links D.collar := by
  have hv (v) (h : v ∈ s.filter fun i ↦ M i = P) : v ∈ U ∧ M v = P :=
    ⟨hs v (mem_filter.mp h).1, (mem_filter.mp h).2⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v h w k heq
    exact D.injOn (hv v h).1 (hv w k).1 (Prod.ext ((hv v h).2.trans (hv w k).2.symm) heq)
  · intro v h
    rw [← (hv v h).2]
    exact D.fine_nonempty_subset v (hv v h).1
  · intro v h
    rw [← (hv v h).2]
    exact D.link_notSim v (hv v h).1
  · intro v h
    rw [← (hv v h).2]
    exact D.collar_notSim v (hv v h).1

/-- The pointwise majorant of [WL] `prop:collar-count` evaluated at an encoded vertex. -/
def MemberlessVertexData.majorant (B B₀ : Multiset (Finset (Cube m)) → ℝ) (a : ℝ)
    (v : V) : ℝ :=
  polymerMajorant B B₀ ν a r c κ' (M v) (D.selected v) (D.links v) (D.collar v)

variable [NeZero m] {K : V → Finset (Cube m)} {w b g : V → ℝ}

/-- [WL] `prop:rooted-sums`(iv) at a cube of the polymer, for any amplitude and
any subclass of the vertices without members. -/
theorem rootedSumLE_polymer (kp : ∀ v ∈ U, PolymerKPInput (M v) B B₀ c)
    {a : ℝ} (ha : 0 ≤ a) {p : V → Prop}
    (hw : ∀ v ∈ U, p v → w v * exp (2 * b v + g v) ≤ D.majorant B B₀ a v) :
    RootedSumLE M (fun v ↦ v ∈ U ∧ p v) (fun v ↦ w v * exp (2 * b v + g v))
      (2 * a * (L : ℝ) ^ 4 * exp (-κ')) := by
  classical
  intro x s hs
  let A := exp (198 * ν) * a * ((L : ℝ) ^ 4 * exp (-κ'))
  have hA : 0 ≤ A := by unfold A; positivity
  have hu (v) (hv : v ∈ s) := (hs v hv).2.1
  have hconn : ∀ P ∈ s.image M, x ∈ P ∧ IsConn P := by
    intro P hP
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hP
    exact ⟨(hs v hv).1, D.isConn v (hu v hv)⟩
  rw [← sum_fiberwise_of_maps_to (g := M) (t := s.image M)
    (fun v hv ↦ mem_image_of_mem M hv)]
  calc
    _ ≤ ∑ P ∈ s.image M, A * exp (-(r - 5) * #P) := by
      refine sum_le_sum fun P hP ↦ ?_
      obtain ⟨u, hu', rfl⟩ := mem_image.mp hP
      have huU := hu u hu'
      have hf := sum_polymerMajorant_le (ν := ν) (r := r) ha (M u) _
        (D.card_fine_le u huU) D.component_le D.cost_le (kp u huU) (D.fiber hu (M u))
      refine le_trans (sum_le_sum fun v hv ↦ ?_) (hf.trans ?_)
      · have hp := (hs v (mem_filter.mp hv).1).2
        simpa only [MemberlessVertexData.majorant, (mem_filter.mp hv).2] using hw v hp.1 hp.2
      · exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
          (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))) hA
    _ ≤ A := by
      rw [← mul_sum]
      exact mul_le_of_le_one_right hA (sum_exp_connected_le D.ten_le_rate x _ hconn)
    _ ≤ _ := by
      rw [mul_assoc (2 * a)]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (exp_reserve_le_two D.one_le D.reserve_le) ha) (by positivity)

/-- The ordinary and collar totals for the vertices without members in [WL]
`prop:rooted-sums`(iv) and `eq:collar-total`. The input `hred` is `eq:root-reduction`
in the form that transports any uniform bound on the sums at polymer cubes.
With the other two classes the condition is `Eα + E'α + Eβ + Eo ≤ ν / 2`. -/
theorem rootedSumLE_collar (kp : ∀ v ∈ U, PolymerKPInput (M v) B B₀ c)
    {Croot ca ρ ϖ : ℝ} (ha : 0 ≤ ca * ρ) (hϖ : 0 ≤ ϖ) (N : Finset (Cube m))
    (hred : ∀ (p : V → Prop) (E : ℝ),
      RootedSumLE M (fun v ↦ v ∈ U ∧ p v) (fun v ↦ w v * exp (2 * b v + g v)) E →
      RootedSumLE K (fun v ↦ v ∈ U ∧ p v) (fun v ↦ w v * exp (2 * b v)) (Croot * E))
    (hplain : ∀ v ∈ U, ¬(∃ x ∈ M v, x ∈ N) → w v * exp (2 * b v + g v) ≤
      D.majorant B B₀ (ca * ρ) v)
    (hcollar : ∀ v ∈ U, (∃ x ∈ M v, x ∈ N) → w v * exp (2 * b v + g v) ≤
      D.majorant B B₀ ϖ v) :
    RootedSumLE K (fun v ↦ v ∈ U ∧ ¬(∃ x ∈ M v, x ∈ N)) (fun v ↦ w v * exp (2 * b v))
        (2 * Croot * ca * (L : ℝ) ^ 4 * exp (-κ') * ρ) ∧
    RootedSumLE K (fun v ↦ v ∈ U ∧ ∃ x ∈ M v, x ∈ N) (fun v ↦ w v * exp (2 * b v))
        (2 * Croot * (L : ℝ) ^ 4 * exp (-κ') * ϖ) ∧
    RootedSumLE K (· ∈ U) (fun v ↦ w v * exp (2 * b v))
      (2 * Croot * ca * (L : ℝ) ^ 4 * exp (-κ') * ρ +
        2 * Croot * (L : ℝ) ^ 4 * exp (-κ') * ϖ) := by
  let d := fun v ↦ ∃ x ∈ M v, x ∈ N
  have h (p : V → Prop) (a : ℝ) (ha : 0 ≤ a)
      (hw : ∀ v ∈ U, p v → w v * exp (2 * b v + g v) ≤
        D.majorant B B₀ a v) :=
    hred p _ (rootedSumLE_polymer D kp ha hw)
  have h₁ := h (¬d ·) _ ha hplain
  have h₂ := h d _ hϖ hcollar
  rw [show Croot * (2 * (ca * ρ) * (L : ℝ) ^ 4 * exp (-κ')) =
    2 * Croot * ca * L ^ 4 * exp (-κ') * ρ by ring] at h₁
  rw [show Croot * (2 * ϖ * (L : ℝ) ^ 4 * exp (-κ')) =
    2 * Croot * L ^ 4 * exp (-κ') * ϖ by ring] at h₂
  refine ⟨h₁, h₂, fun x s hs ↦ ?_⟩
  refine le_trans (le_of_eq (sum_congr rfl ?_))
    ((h₁.indicator_mul.add h₂.indicator_mul) x s fun v hv ↦ ⟨(hs v hv).1, trivial⟩)
  intro v hv
  simp only [Set.indicator_of_mem (hs v hv).2]

end CoreLean.WilsonLoop.Cubes

namespace CoreLean.WilsonLoop.DressedLoopForm.IsDressed

variable {C : CubeSystem} {κ : Type*} [DecidableEq κ] [Fintype κ]
  {γ : κ → List (Bond C.size)} {k : ℕ} {hk' : k + 1 ≤ C.k}
  {N : ℕ} {G : GaugeGroup N} {t : CoreTerm C G k} {d : κ → ℕ}
  {F : DressedLoopForm t γ (d := d)} {P : Finset (Finset (C.pi (k + 1) hk').Idx)}
  {Λ : ℝ} {σ : ∀ c, UnitaryRep G (d c)} {c : DressedLoopConstants Λ}
  {b : DressedLoopBounds} {a : ℂ} {hG : G.LieInput}
  {m : ℕ} [NeZero m] {hm : C.L ^ (k + 1) * m = C.size} {ℓ : κ → Loop m}

local notation "Vertex" => MarkedConstituent (C.pi k t.label.ord_le) (C.pi (k + 1) hk')
  (TermGroup C γ t.label.ord_le)

/-- [WL] `eq:root-reduction` on every subclass of the occurring vertices in `U`.
This supplies `hred` in `Cubes.rootedSumLE_collar` for the step geometry. -/
theorem rootedSumLE_polymerWeight_on (hF : F.IsDressed σ c b a hG)
    (hP : ∀ Z ∈ P, Cubes.IsConn Z)
    (hγ : IsStepLoops γ (C.L ^ (k + 1)) m hm ℓ Λ (C.L ^ 2 * C.M))
    (hΛ : 2 ≤ Λ) (hL : 81 * Λ ≤ C.L) {U : Set Vertex} {w : Vertex → ℝ}
    (hu : ∀ v ∈ U, ∃ A : StepGroup hk' F P, .inr v ∈ A.vertexSet)
    (hw : ∀ v ∈ U, 0 ≤ w v) (p : Vertex → Prop) (E : ℝ)
    (h : RootedSumLE (fun v : Vertex ↦ v.polymer) (fun v ↦ v ∈ U ∧ p v)
      (fun v ↦ w v * exp (2 * (c.ν * #(v.vertexCubes Λ)) + v.rootCharge c.ν)) E) :
    RootedSumLE (fun v : Vertex ↦ v.vertexCubes Λ) (fun v ↦ v ∈ U ∧ p v)
      (fun v ↦ w v * exp (2 * (c.ν * #(v.vertexCubes Λ))))
      (polymerRootCount (polymerRootRate c.ν Λ (unitConstant Λ) C.L) * E) := by
  exact hF.rootedSumLE_polymerWeight hP hγ hΛ hL (fun v hv ↦ hu v hv.1)
    (fun v hv ↦ hw v hv.1) h

end CoreLean.WilsonLoop.DressedLoopForm.IsDressed
