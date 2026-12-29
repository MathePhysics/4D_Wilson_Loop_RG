module

public import CoreLean.WilsonLoop.Core.GridCounts
public import CoreLean.WilsonLoop.Core.PlaquetteActionOnWeight
public import CoreLean.WilsonLoop.Core.TreatedCoupling
public import CoreLean.WilsonLoop.Core.WeightedAction
public import CoreLean.WilsonLoop.Core.WeightedActionCongr
public import CoreLean.WilsonLoop.Core.WeightedActionGradient
public import CoreLean.WilsonLoop.Lattice.WeightedAction

/-!
# The action in the old region — `lem:old-region-configuration`, the second display

In the old region `W_h` of a small and old component the configurations of the label are, up to a
gauge transformation, `e^{ia₀𝓗}U` with one configuration `U` and a form `𝓗` which decays across the
layers of the region (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`,
`lem:old-region-configuration`, `eq:old-region-field`).  This file proves the consequence for the
action (`eq:old-region-action`): the weighted actions of the two configurations in `W_h` differ by
a small number.

## Main definitions

* `Label.oldLayer`: the sites of `W_h` in the layer `j` of the label.
* `Label.oldInner`: the sites of `W_h` at which only plaquettes in the support `W⁺` are based.
* `Label.HasOldRegionBounds`: the bounds of `eq:old-region-field` and of the plaquettes of the base,
  at the sites of `Label.oldInner`.

## Main statements

* `CoreLean.WilsonLoop.norm_weightedAction_expMul_sub_le`: the change of a weighted action under a
  move, for a weight on a set of sites and one spacing (the integral over `[0, 1]` of
  `lem:weighted-action`).
* `CoreLean.WilsonLoop.norm_weightedAction_expMul_sub_le_sum`: the same for a family of disjoint
  sets of sites, each with its spacing.
* `Label.IsSmallOld.norm_weightedAction_sub_le`: **`eq:old-region-action`**.
* `Label.IsSmallOld.norm_weightedAction_coupling_sub_le`,
  `Label.IsSmallOld.norm_weightedAction_one_sub_le`: its two cases, the weight `g''(·)⁻²` of the
  coupling function of the term and the weight `1`.

## Implementation notes

* The bounds of the form and of the plaquettes are a hypothesis (`HasOldRegionBounds`), with any
  numbers `α` and `ω` in the place of the Core's `B₃ a_⋆` and `ω_o`; `eq:old-region-field` gives
  them.
* The layers are those of the label in `W_h`, with which the layers of the localised sequence of
  the Core agree there.
* A weight on `W_h` is the function `Set.indicator W_h w` on all sites.
* The docstrings write `𝗇` for the size of the matrices, as the Core does here, since `N` is the
  depth of the operation; in Lean the size is `N` and the depth is `P.depth`.
* The Core has the decomposition `U = (e^{ia₀𝓗}V)^u` on the bonds of `Y_h ∩ W⁺`, `Y_h = W_h^{∼3}`,
  the support of the minimal configurations, and `U = V`, the prescribed data of layer zero, on the
  other bonds of `Y_h`.  Here `U` is any configuration whose plaquettes based at the sites of
  `Label.oldInner` are those of `(e^{ia₀𝓗}V)^u`, and at the other sites of `W_h` those of `V`; at
  the latter sites the two actions cancel, and no bound of the prescribed data is needed.

## References

* Core, `lem:old-region-configuration`, `eq:old-region-action`, `lem:weighted-action`,
  `lem:treated-coupling`, `lem:action`(ii).
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open MovedPlaquette LatticePaths Cubes CubeGrid

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

/-! ### The change of a weighted action under a move -/

section Move

variable {m : ℕ} [NeZero m]

omit [NeZero N] in
/-- The weighted action for a sum of weights. -/
theorem weightedAction_sum {ι : Type*} (s : Finset ι) (w : ι → Site m → ℝ) (U : Config N m) :
    weightedAction (∑ i ∈ s, w i) U = ∑ i ∈ s, weightedAction (w i) U := by
  simp only [weightedAction, ← plaquetteAction_sum]
  congr 1
  funext p
  simp only [Finset.sum_apply]

/-- **The change of a weighted action under a move** (Core, the proof of
`lem:old-region-configuration`, "The action": `lem:weighted-action` with the function `1` in the
place of its cut-off, integrated over `[0, 1]`).  Let the weight `w` vanish off a set `Q` of sites
and `|w| ≤ w₀` on it.  If the plaquettes of the gauge field `U` based in `Q` are at most `α (η/a)²`
and `a ‖𝓗‖ + a² ‖∇_U 𝓗‖ ≤ h` in `Q`, then
`|A(w, e^{iη𝓗}U) - A(w, U)| ≤ 360 #Q (η/a)⁴ w₀ h (√𝗇 α + 20 h)`. -/
theorem norm_weightedAction_expMul_sub_le {U : Config N m} (hU : LatticeKappa.IsGField G U)
    (Q : Finset (Site m)) {w : Site m → ℝ} {w₀ : ℝ} (hw₀ : 0 ≤ w₀) (hw : ∀ x ∈ Q, |w x| ≤ w₀)
    (hwQ : ∀ x ∉ Q, w x = 0) {H : Form1 N m} {η a h α : ℝ} (hη : 0 < η) (ha : η ≤ a)
    (hh : 0 ≤ h) (hα : 0 ≤ α) (hsm : Real.sqrt N * α ≤ 1 / 512) (hhs : 2 * h ≤ 1 / 512)
    (hP : ∀ x ∈ Q, ∀ μ ν, μ ≠ ν → hs (((plaq U μ ν x : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
      Matrix (Fin N) (Fin N) ℂ) - 1) ≤ α * (η / a) ^ 2)
    (hH : ∀ x ∈ Q, ∀ μ ν, a * ‖H μ x‖ + a ^ 2 * ‖Dfw (η : ℂ) U ν (H μ) x‖ ≤ h) :
    ‖weightedAction w (expMul (η : ℂ) H U) - weightedAction w U‖ ≤
      360 * #Q * (η / a) ^ 4 * w₀ * h * (Real.sqrt N * α + 20 * h) := by
  have ha0 : 0 < a := hη.trans_le ha
  let F : ℂ → ℂ := fun z ↦ weightedAction w (expMul (η : ℂ) (z • H) U)
  have hshift (t : ℂ) : (fun τ : ℂ ↦ actionW w (expMul (η : ℂ)
      (DirectAction.zform t τ (fun _ ↦ 1) H) U)) = fun τ ↦ F (t + τ) := by
    funext τ
    have : DirectAction.zform t τ (fun _ ↦ 1) H = (t + τ) • H := by
      funext μ y
      simp [DirectAction.zform]
    rw [this]
    rfl
  have hdiff (t : ℂ) : DifferentiableAt ℂ F t :=
    DifferentiableAt.comp (g := fun A : Form1 N m ↦ weightedAction w (expMul (η : ℂ) A U))
      (f := fun z : ℂ ↦ z • H) t
      (analyticAt_actionW_expMul (η : ℂ) w U (t • H)).differentiableAt
      (differentiableAt_id.smul_const H)
  have hbound : ∀ t ∈ Metric.closedBall (0 : ℂ) 1, ‖deriv F t‖ ≤
      360 * #Q * (η / a) ^ 4 * w₀ * h * (Real.sqrt N * α + 20 * h) := by
    intro t ht
    have hDa : deriv F t = DirectAction.Da η w U H (fun _ ↦ 1) t := by
      rw [DirectAction.Da, hshift, deriv_comp_const_add, add_zero]
    rw [hDa]
    have hval (x : Site m) (hx : x ∈ Q) (μ : Fin 4) : a * ‖H μ x‖ ≤ h :=
      (le_add_of_nonneg_right (by positivity)).trans (hH x hx μ 0)
    have hAd (x : Site m) (μ : Fin 4) (Z : Matrix (Fin N) (Fin N) ℂ) :
        ‖Ad (U μ x) Z‖ ≤ 2 * ‖Z‖ := by
      rw [G.opNorm_Ad (hU μ x)]
      linarith [norm_nonneg Z]
    refine (weighted_action_bound (NeZero.pos N) Q hw₀ hw hwQ U H (fun _ ↦ 1) hη ha hh le_rfl hα
      hsm (by simpa using hhs) (fun x _ μ ↦ hAd x μ) hP hval
      (fun x hx μ ν _ ↦ (mul_norm_apply_add_unit_le hU H μ ν x hη ha).trans (hH x hx ν μ))
      (fun x hx μ ν _ ↦ (le_add_of_nonneg_left (by positivity)).trans (hH x hx ν μ))
      (fun _ ↦ ⟨zero_le_one, le_rfl⟩) (fun _ _ _ ↦ by simp)
      (mem_closedBall_zero_iff.1 ht)).trans_eq (by ring)
  have := (convex_closedBall (0 : ℂ) 1).norm_image_sub_le_of_norm_deriv_le (fun t _ ↦ hdiff t)
    hbound (x := 0) (y := 1) (by simp) (by simp)
  have h₀ : expMul (η : ℂ) (0 : Form1 N m) U = U := by
    funext μ x
    simp [expMul]
  simpa [F, h₀] using this

/-- **The change of a weighted action under a move, by the layers**: a weight on the union of
disjoint sets `Q_i` of sites, where the form and the plaquettes have bounds in the units of a
spacing `a_i` of the set. -/
theorem norm_weightedAction_expMul_sub_le_sum {U : Config N m} (hU : LatticeKappa.IsGField G U)
    {ι : Type*} (s : Finset ι) (Q : ι → Finset (Site m))
    (hQ : (s : Set ι).PairwiseDisjoint Q) {w : Site m → ℝ} {w₀ : ι → ℝ}
    (hw₀ : ∀ i ∈ s, 0 ≤ w₀ i) (hw : ∀ i ∈ s, ∀ x ∈ Q i, |w x| ≤ w₀ i)
    (hwQ : ∀ x ∉ s.biUnion Q, w x = 0) {H : Form1 N m} {η α : ℝ} {a h : ι → ℝ} (hη : 0 < η)
    (ha : ∀ i ∈ s, η ≤ a i) (hh : ∀ i ∈ s, 0 ≤ h i) (hα : 0 ≤ α)
    (hsm : Real.sqrt N * α ≤ 1 / 512) (hhs : ∀ i ∈ s, 2 * h i ≤ 1 / 512)
    (hP : ∀ i ∈ s, ∀ x ∈ Q i, ∀ μ ν, μ ≠ ν → hs (((plaq U μ ν x :
      (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1) ≤ α * (η / a i) ^ 2)
    (hH : ∀ i ∈ s, ∀ x ∈ Q i, ∀ μ ν,
      a i * ‖H μ x‖ + a i ^ 2 * ‖Dfw (η : ℂ) U ν (H μ) x‖ ≤ h i) :
    ‖weightedAction w (expMul (η : ℂ) H U) - weightedAction w U‖ ≤
      ∑ i ∈ s, 360 * #(Q i) * (η / a i) ^ 4 * w₀ i * h i * (Real.sqrt N * α + 20 * h i) := by
  have hsum : w = ∑ i ∈ s, (Q i : Set (Site m)).indicator w :=
    calc w = (⋃ i ∈ s, (Q i : Set (Site m))).indicator w :=
          (Set.indicator_eq_self.2 fun x hx ↦ by_contra fun h ↦ hx (hwQ x (by simpa using h))).symm
      _ = _ := by
          rw [Finset.indicator_biUnion s _ fun i hi j hj hij ↦ disjoint_coe.2 (hQ hi hj hij)]
          funext x
          rw [Finset.sum_apply]
  rw [hsum, weightedAction_sum, weightedAction_sum, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i hi ↦ ?_)
  refine norm_weightedAction_expMul_sub_le hU (Q i) (hw₀ i hi) (fun x hx ↦ ?_) (fun x hx ↦ ?_) hη
    (ha i hi) (hh i hi) hα hsm (hhs i hi) (hP i hi) (hH i hi)
  · rw [Set.indicator_of_mem (mem_coe.2 hx)]
    exact hw i hi x hx
  · exact Set.indicator_of_notMem (by simpa using hx) _

end Move

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
  {X : Finset (C.pi n ℓ.ord_le).Idx}

/-! ### The layers of the old region -/

variable (ℓ) in
/-- **The sites of the old region `W_h` in the layer `j` of the label**: `W_h ∩ (Ω_j ∖ Ω_{j+1})`. -/
def oldLayer (P : OperationParams) (X : Finset (C.pi n ℓ.ord_le).Idx) (j : ℕ) :
    Finset (Site C.size) :=
  ℓ.oldNbhd X (P.oldOrder n) 0 ∩ (ℓ.Ω j \ ℓ.Ω (j + 1))

theorem mem_oldLayer {j : ℕ} {x : Site C.size} : x ∈ ℓ.oldLayer P X j ↔
    x ∈ ℓ.oldNbhd X (P.oldOrder n) 0 ∧ x ∈ ℓ.Ω j ∧ x ∉ ℓ.Ω (j + 1) := by
  rw [oldLayer, mem_inter, mem_sdiff]

theorem pairwiseDisjoint_oldLayer (s : Set (Fin (P.oldOrder n + 1))) :
    s.PairwiseDisjoint fun j ↦ ℓ.oldLayer P X j := by
  have key : ∀ i j : ℕ, i < j → Disjoint (ℓ.oldLayer P X i) (ℓ.oldLayer P X j) := fun i j h ↦
    disjoint_left.2 fun x hx hx' ↦ (mem_oldLayer.1 hx).2.2
      (ℓ.toDomainSeq.Ω_anti (Nat.succ_le_of_lt h) (mem_oldLayer.1 hx').2.1)
  intro i _ j _ hij
  obtain h | h := lt_or_gt_of_ne (Fin.val_ne_of_ne hij)
  · exact key _ _ h
  · exact (key _ _ h).symm

/-- **The layers `j ≤ h` cover the old region**: `W_h` does not meet `Ω_{h+1}` (Core,
`def:treated-components`(iii)). -/
theorem IsSmallOld.biUnion_oldLayer (hX : ℓ.IsSmallOld P X) :
    (univ : Finset (Fin (P.oldOrder n + 1))).biUnion (fun j ↦ ℓ.oldLayer P X j) =
      ℓ.oldNbhd X (P.oldOrder n) 0 := by
  classical
  have hh := hX.oldOrder_lt
  refine Subset.antisymm (biUnion_subset.2 fun j _ ↦ inter_subset_left) fun x hx ↦ ?_
  have hxΩ : x ∉ ℓ.Ω (P.oldOrder n + 1) := by
    have : x ∈ ℓ.oldNbhd X (P.oldOrder n) 8 := oldNbhd_mono (by norm_num) hx
    rw [← hX.sdiff_Ω _ le_rfl hh] at this
    exact (mem_sdiff.1 this).2
  -- the layer is that of the scale of `x`
  have hsc := mem_sdiff.1 (ℓ.toDomainSeq.mem_sdiff_sc x)
  have hle : ℓ.toDomainSeq.toDomSeq.sc x ≤ P.oldOrder n := by
    by_contra h
    exact hxΩ (ℓ.toDomainSeq.Ω_anti (not_le.1 h) hsc.1)
  exact mem_biUnion.2 ⟨⟨_, Nat.lt_succ_of_le hle⟩, mem_univ _, mem_oldLayer.2 ⟨hx, hsc⟩⟩

/-- **The sites of a layer of the old region, in the unit of the layer**, are at most the number
`N_j`. -/
theorem IsSmallOld.card_oldLayer_mul_le (hX : ℓ.IsSmallOld P X) (j : Fin (P.oldOrder n + 1)) :
    (#(ℓ.oldLayer P X j) : ℝ) * (C.spacing 0 / C.spacing j) ^ 4 ≤ #(ℓ.oldLayerPoints P X j) := by
  have hh := hX.oldOrder_lt
  have hjk := ℓ.fin_oldOrder_le_k P j
  have hj : (j : ℕ) ≤ P.oldOrder n := Nat.lt_succ_iff.1 j.2
  have hr : (C.cells j hjk).side ∣ (C.r (P.oldOrder n + 1) (hh.trans_le ℓ.ord_le)).side :=
    (C.cells_side_dvd_r hjk).trans (C.r_side_dvd_r_of_le (by omega) _)
  have hU : (C.cells j hjk).IsUnion (ℓ.oldLayer P X j) :=
    ((isUnion_oldNbhd hh 0).of_dvd hr).inter
      (((ℓ.isUnion_Ω j (by omega)).of_dvd (C.cells_side_dvd_pi hjk)).sdiff
        ((ℓ.isUnion_Ω (j + 1) (by omega)).of_dvd (C.cells_side_dvd_pi_succ _)))
  have hcard : #(ℓ.oldLayer P X j) =
      #((C.cells j hjk).pointsIn (ℓ.oldLayer P X j)) * (C.L ^ (j : ℕ)) ^ 4 := by
    conv_lhs => rw [← hU.unionSites_inner]
    rw [card_unionSites, hU.card_pointsIn dvd_rfl, Nat.div_self (C.cells j hjk).side_pos, one_pow,
      mul_one, Scales.cells_side]
  have hL : (0 : ℝ) < C.L := by exact_mod_cast C.L_pos
  have hsp : (C.spacing 0 / C.spacing j : ℝ) = ((C.L : ℝ) ^ (j : ℕ))⁻¹ := by
    rw [Scales.spacing_div_spacing]
    simp
  rw [hcard, hsp]
  push_cast
  rw [inv_pow, mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]
  exact_mod_cast card_le_card fun z hz ↦ mem_pointsIn.2
    (inter_subset_inter_right (oldNbhd_mono (Nat.zero_le 3)) (mem_pointsIn.1 hz))

/-! ### The action in the old region -/

variable (ℓ) in
/-- **The sites of the old region `W_h` at which only plaquettes in `W⁺` are based** (Core,
`def:label`, the action: every other plaquette has only bonds of layer zero, on which the
configurations are the prescribed data). -/
def oldInner (P : OperationParams) (X : Finset (C.pi n ℓ.ord_le).Idx) : Finset (Site C.size) :=
  (ℓ.oldNbhd X (P.oldOrder n) 0).filter fun x ↦
    ∀ μ ν : Fin 4, μ ≠ ν → plaqCorners x μ ν ⊆ ℓ.supportPlus

theorem mem_oldInner {x : Site C.size} : x ∈ ℓ.oldInner P X ↔ x ∈ ℓ.oldNbhd X (P.oldOrder n) 0 ∧
    ∀ μ ν : Fin 4, μ ≠ ν → plaqCorners x μ ν ⊆ ℓ.supportPlus :=
  mem_filter

variable (ℓ) in
/-- **The bounds of the old region**: at the sites `x` of `W_h` in the layer `j ≤ h` at which only
plaquettes in `W⁺` are based, `U` has plaquettes of at most `α (a₀/a_j)²` (a field of `𝔘(α)` of the
localised sequence, Core `def:regular-fields`), and `𝓗` decays across the layers,
`a_j ‖𝓗‖ + a_j² ‖∇_U 𝓗‖ ≤ λ_j ω` (Core, `eq:old-region-field`). -/
structure HasOldRegionBounds (P : OperationParams) (X : Finset (C.pi n ℓ.ord_le).Idx)
    (U : Config N C.size) (H : Form1 N C.size) (α ω : ℝ) : Prop where
  /-- The plaquettes of the base. -/
  plaquette : ∀ j ≤ P.oldOrder n, ∀ x ∈ ℓ.oldLayer P X j, x ∈ ℓ.oldInner P X → ∀ μ ν, μ ≠ ν →
    hs (((plaq U μ ν x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1) ≤
      α * (C.spacing 0 / C.spacing j) ^ 2
  /-- `eq:old-region-field`. -/
  field : ∀ j ≤ P.oldOrder n, ∀ x ∈ ℓ.oldLayer P X j, x ∈ ℓ.oldInner P X → ∀ μ ν,
    C.spacing j * ‖H μ x‖ + C.spacing j ^ 2 * ‖Dfw (C.spacing 0 : ℂ) U ν (H μ) x‖ ≤
      oldLayerDecay C.L (P.oldOrder n) j * ω

section Action

variable {U V : Config N C.size} {H : Form1 N C.size} {α ω : ℝ}

/-- **`eq:old-region-action`** (Core, `lem:old-region-configuration`).  Let the gauge field `V` and
the form `𝓗` have the bounds of the old region (`eq:old-region-field`).  Let the plaquettes of `U`
based in `W_h` be those of `(e^{ia₀𝓗}V)^u` at the sites at which only plaquettes in `W⁺` are based,
and those of `V` at the other sites.  Then for a weight with `|w| ≤ w_j` on the layer `j`,
`|A(w χ_{W_h}, U) - A(w χ_{W_h}, V)| ≤ 360 ∑_{j ≤ h} N_j w_j λ_j ω (√𝗇 α + 20 ω)`. -/
theorem IsSmallOld.norm_weightedAction_sub_le (hX : ℓ.IsSmallOld P X)
    (hV : LatticeKappa.IsGField G V) (hα : 0 ≤ α) (hω : 0 ≤ ω)
    (hsm : Real.sqrt N * α ≤ 1 / 512) (hωs : 2 * ω ≤ 1 / 512)
    (hVH : ℓ.HasOldRegionBounds P X V H α ω)
    {u : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (hin : ∀ x ∈ ℓ.oldInner P X, ∀ μ ν, μ < ν →
      plaq U μ ν x = plaq ((expMul (C.spacing 0 : ℂ) H V).gauge u) μ ν x)
    (hout : ∀ x ∈ ℓ.oldNbhd X (P.oldOrder n) 0, x ∉ ℓ.oldInner P X → ∀ μ ν, μ < ν →
      plaq U μ ν x = plaq V μ ν x)
    {w : Site C.size → ℝ} {w₀ : ℕ → ℝ} (hw₀ : ∀ j ≤ P.oldOrder n, 0 ≤ w₀ j)
    (hw : ∀ j ≤ P.oldOrder n, ∀ x ∈ ℓ.oldLayer P X j, |w x| ≤ w₀ j) :
    ‖weightedAction ((ℓ.oldNbhd X (P.oldOrder n) 0 : Set (Site C.size)).indicator w) U -
      weightedAction ((ℓ.oldNbhd X (P.oldOrder n) 0 : Set (Site C.size)).indicator w) V‖ ≤
      360 * (∑ j : Fin (P.oldOrder n + 1), (#(ℓ.oldLayerPoints P X j) : ℝ) *
        oldLayerDecay C.L (P.oldOrder n) j * w₀ j) * ω * (Real.sqrt N * α + 20 * ω) := by
  classical
  have hle (j : Fin (P.oldOrder n + 1)) : (j : ℕ) ≤ P.oldOrder n := Nat.lt_succ_iff.1 j.2
  have hL1 : (1 : ℝ) ≤ C.L := by exact_mod_cast C.L_pos
  have hdecay (j : ℕ) : oldLayerDecay C.L (P.oldOrder n) j ≤ 1 :=
    inv_le_one_of_one_le₀ (one_le_pow₀ hL1)
  have hdω (j : ℕ) : oldLayerDecay C.L (P.oldOrder n) j * ω ≤ ω :=
    mul_le_of_le_one_left hω (hdecay j)
  -- the part of the weight at the other sites cancels
  have hsplit : (ℓ.oldNbhd X (P.oldOrder n) 0 : Set (Site C.size)).indicator w =
      (ℓ.oldInner P X : Set (Site C.size)).indicator w +
        ((ℓ.oldNbhd X (P.oldOrder n) 0 \ ℓ.oldInner P X : Finset _) : Set (Site C.size)).indicator
          w := by
    funext x
    simp only [Pi.add_apply, Set.indicator, mem_coe, mem_sdiff]
    by_cases h : x ∈ ℓ.oldInner P X
    · simp [h, (mem_oldInner.1 h).1]
    · by_cases h' : x ∈ ℓ.oldNbhd X (P.oldOrder n) 0 <;> simp [h, h']
  have h₁ : weightedAction ((ℓ.oldInner P X : Set (Site C.size)).indicator w) U =
      weightedAction ((ℓ.oldInner P X : Set (Site C.size)).indicator w)
        (expMul (C.spacing 0 : ℂ) H V) :=
    (weightedAction_congr_of_plaq fun x hx ↦
      hin x (mem_coe.1 (Set.mem_of_indicator_ne_zero hx))).trans (weightedAction_gauge _ _ u)
  have h₂ := weightedAction_congr_of_plaq (w := ((ℓ.oldNbhd X (P.oldOrder n) 0 \ ℓ.oldInner P X :
      Finset _) : Set (Site C.size)).indicator w) (U := U) (U' := V) fun x hx ↦
    have h := mem_sdiff.1 (mem_coe.1 (Set.mem_of_indicator_ne_zero hx))
    hout x h.1 h.2
  rw [hsplit, weightedAction_add, weightedAction_add, h₁, h₂, add_sub_add_right_eq_sub]
  refine (norm_weightedAction_expMul_sub_le_sum hV univ (fun j : Fin (P.oldOrder n + 1) ↦
    ℓ.oldLayer P X j ∩ ℓ.oldInner P X) ((pairwiseDisjoint_oldLayer _).mono fun _ ↦
      inter_subset_left) (w₀ := fun j ↦ w₀ j)
    (a := fun j ↦ C.spacing j) (h := fun j ↦ oldLayerDecay C.L (P.oldOrder n) j * ω)
    (fun j _ ↦ hw₀ j (hle j)) (fun j _ x hx ↦ ?_) (fun x hx ↦ ?_) (C.spacing_pos 0)
    (fun j _ ↦ C.spacing_monotone (Nat.zero_le _))
    (fun j _ ↦ mul_nonneg (oldLayerDecay_nonneg _ _ _) hω) hα hsm
    (fun j _ ↦ (mul_le_mul_of_nonneg_left (hdω j) zero_le_two).trans hωs)
    (fun j _ x hx ↦ hVH.plaquette j (hle j) x (mem_inter.1 hx).1 (mem_inter.1 hx).2)
    (fun j _ x hx ↦ hVH.field j (hle j) x (mem_inter.1 hx).1 (mem_inter.1 hx).2)).trans ?_
  · rw [Set.indicator_of_mem (mem_coe.2 (mem_inter.1 hx).2)]
    exact hw j (hle j) x (mem_inter.1 hx).1
  · refine Set.indicator_of_notMem (fun h ↦ hx ?_) _
    have hx₀ := (mem_oldInner.1 (mem_coe.1 h)).1
    rw [← hX.biUnion_oldLayer] at hx₀
    obtain ⟨j, hj, hxj⟩ := mem_biUnion.1 hx₀
    exact mem_biUnion.2 ⟨j, hj, mem_inter.2 ⟨hxj, mem_coe.1 h⟩⟩
  · rw [mul_sum, sum_mul, sum_mul]
    refine sum_le_sum fun j _ ↦ ?_
    have h₀ : (#(ℓ.oldLayer P X j ∩ ℓ.oldInner P X) : ℝ) ≤ #(ℓ.oldLayer P X j) := by
      exact_mod_cast card_le_card inter_subset_left
    have h₁ := hX.card_oldLayer_mul_le j
    have h₂ := hw₀ j (hle j)
    have h₃ := oldLayerDecay_nonneg C.L (P.oldOrder n) j
    have h₄ := hdω j
    have h₅ : (#(ℓ.oldLayer P X j ∩ ℓ.oldInner P X) : ℝ) * (C.spacing 0 / C.spacing j) ^ 4 ≤
        #(ℓ.oldLayerPoints P X j) := (mul_le_mul_of_nonneg_right h₀ (by positivity)).trans h₁
    calc _ = 360 * ((#(ℓ.oldLayer P X j ∩ ℓ.oldInner P X) : ℝ) *
          (C.spacing 0 / C.spacing j) ^ 4) * w₀ j * (oldLayerDecay C.L (P.oldOrder n) j * ω) *
          (Real.sqrt N * α + 20 * (oldLayerDecay C.L (P.oldOrder n) j * ω)) := by ring
      _ ≤ 360 * (#(ℓ.oldLayerPoints P X j) : ℝ) * w₀ j *
          (oldLayerDecay C.L (P.oldOrder n) j * ω) * (Real.sqrt N * α + 20 * ω) := by gcongr
      _ = _ := by ring

/-- **`eq:old-region-action` for the coupling function of the term** (Core,
`lem:old-region-configuration`: the number `ω'`), for an admissible system of parameters:
`|A(g''(·)⁻² χ_{W_h}, U) - A(g''(·)⁻² χ_{W_h}, V)| ≤
  360 C_cp N g_n⁻² (L M R_{h+1})⁴ ω (√𝗇 α + 20 ω)`. -/
theorem IsSmallOld.norm_weightedAction_coupling_sub_le (hX : ℓ.IsSmallOld P X)
    (hV : LatticeKappa.IsGField G V) (hα : 0 ≤ α) (hω : 0 ≤ ω)
    (hsm : Real.sqrt N * α ≤ 1 / 512) (hωs : 2 * ω ≤ 1 / 512)
    (hVH : ℓ.HasOldRegionBounds P X V H α ω)
    {u : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (hin : ∀ x ∈ ℓ.oldInner P X, ∀ μ ν, μ < ν →
      plaq U μ ν x = plaq ((expMul (C.spacing 0 : ℂ) H V).gauge u) μ ν x)
    (hout : ∀ x ∈ ℓ.oldNbhd X (P.oldOrder n) 0, x ∉ ℓ.oldInner P X → ∀ μ ν, μ < ν →
      plaq U μ ν x = plaq V μ ν x) (hℓ : ℓ.Separated)
    {φ : ℕ → Site C.size → ℝ} (hφ : ℓ.AreCutoffs φ)
    {s : StepNumbers} {D : ThresholdData} (hs : s.IsAdmissible D C) :
    ‖weightedAction ((ℓ.oldNbhd X (P.oldOrder n) 0 : Set (Site C.size)).indicator
          (invCouplingSq s.g φ n)) U -
      weightedAction ((ℓ.oldNbhd X (P.oldOrder n) 0 : Set (Site C.size)).indicator
          (invCouplingSq s.g φ n)) V‖ ≤
      360 * (treatedCouplingConst C.L * P.depth * (s.g n ^ 2)⁻¹ *
        (C.L * C.M * C.R (P.oldOrder n + 1) : ℝ) ^ 4) * ω * (Real.sqrt N * α + 20 * ω) := by
  have hN := hX.isActive.depth_lt
  refine (hX.norm_weightedAction_sub_le hV hα hω hsm hωs hVH hin hout
    (w₀ := oldCouplingBound (s.g n) P.depth (P.oldOrder n))
    (fun j _ ↦ oldCouplingBound_nonneg _ _ _ _) fun j hj x hx ↦ ?_).trans ?_
  · obtain ⟨-, hx, hx'⟩ := mem_oldLayer.1 hx
    have hle := invCouplingSq_le_oldCouplingBound hℓ hφ hs P.one_le_depth hN.le hj hx hx'
    have h₀ : 0 ≤ invCouplingSq s.g φ n x := by
      have := (invCouplingSq_mem_uIcc_of_mem_layer hℓ hφ s.g
        (hj.trans (Nat.sub_le _ _)) hx hx').1
      exact (le_min (by positivity) (by positivity)).trans this
    rwa [abs_of_nonneg h₀]
  · have := hX.sum_card_oldLayerPoints_mul_le (s.g n)
    gcongr

/-- **`eq:old-region-action` for the weight `1`** (Core, `lem:old-region-configuration`):
`|A(χ_{W_h}, U) - A(χ_{W_h}, V)| ≤ C (L M R_{h+1})⁴ ω (√𝗇 α + 20 ω)`, with a number `C` which
depends on `L` only. -/
theorem IsSmallOld.norm_weightedAction_one_sub_le (hX : ℓ.IsSmallOld P X)
    (hV : LatticeKappa.IsGField G V) (hα : 0 ≤ α) (hω : 0 ≤ ω)
    (hsm : Real.sqrt N * α ≤ 1 / 512) (hωs : 2 * ω ≤ 1 / 512)
    (hVH : ℓ.HasOldRegionBounds P X V H α ω)
    {u : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (hin : ∀ x ∈ ℓ.oldInner P X, ∀ μ ν, μ < ν →
      plaq U μ ν x = plaq ((expMul (C.spacing 0 : ℂ) H V).gauge u) μ ν x)
    (hout : ∀ x ∈ ℓ.oldNbhd X (P.oldOrder n) 0, x ∉ ℓ.oldInner P X → ∀ μ ν, μ < ν →
      plaq U μ ν x = plaq V μ ν x) :
    ‖weightedAction ((ℓ.oldNbhd X (P.oldOrder n) 0 : Set (Site C.size)).indicator 1) U -
      weightedAction ((ℓ.oldNbhd X (P.oldOrder n) 0 : Set (Site C.size)).indicator 1) V‖ ≤
      360 * (16 * 100 ^ 4 * (C.L : ℝ) ^ 8 * (C.L * C.M * C.R (P.oldOrder n + 1) : ℝ) ^ 4) * ω *
        (Real.sqrt N * α + 20 * ω) := by
  refine (hX.norm_weightedAction_sub_le hV hα hω hsm hωs hVH hin hout (w₀ := fun _ ↦ 1)
    (fun _ _ ↦ zero_le_one) fun _ _ _ _ ↦ by simp).trans ?_
  have := hX.sum_card_oldLayerPoints_mul_decay_le
  simp only [mul_one]
  gcongr

end Action

end Label

end WilsonLoop

end CoreLean
