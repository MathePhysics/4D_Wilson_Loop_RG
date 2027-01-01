module

public import CoreLean.NearActionBound
public import CoreLean.WilsonLoop.Core.BasePointPartition
public import CoreLean.WilsonLoop.Core.BoxShellWeight
public import CoreLean.WilsonLoop.Core.CellEnergy
public import CoreLean.WilsonLoop.Core.CollectedFamily
public import CoreLean.WilsonLoop.Core.CubeAction
public import CoreLean.WilsonLoop.Core.LinearSizeCard
public import CoreLean.WilsonLoop.Core.PairHolomorphicNear
public import CoreLean.WilsonLoop.Core.PairSpaceGauge
public import CoreLean.WilsonLoop.Core.ScalesPlaquetteFactor
public import CoreLean.WilsonLoop.Core.SiteNeighbourhood
public import CoreLean.WilsonLoop.Core.WeightedActionCongr

/-!
# The counterterm as a family of regular terms — Core `lem:cell-energy`

The counterterm `β_j A(h_z, ·)` of a base point `z` (Core `eq:base-point-partition`,
`Continuum Limit Drafts/BALABAN_CORE.tex`) is a function of the configuration near `z`.  Given to
the domain of the cubes which touch the cube of `z`, the functions `A(h_z, ·)` form a family of
regular terms (`def:regular-terms`), as the Core says in `lem:action-coefficient`.  So a family of
regular terms less its counterterm is again one, and what holds for the terms of a family (the
bounds of `prop:near-derivatives`, the Ward identity, the covariance under the translations and the
permutations) holds for both parts of the sum of a cell at once.

## Main definitions

* `RegularFamily.actionFamily N π c`: the functions `A(h_z, ·)` as a family.
* `RegularFamily.subAction E β`: the family `E` less the counterterm with the coefficient `β`.

## Main statements

* `PairOn.holomorphicOn_weightedAction`, `PairOn.weightedAction_toConfig_gauge`,
  `PairOn.weightedAction_toConfig_transport`: the weighted action as a function of the pairs.
* `norm_weightedAction_hat_le`: `|A(h_z, U)| ≤ 96 ε²` for plaquettes within `ε / s²` of `1`.
* `RegularFamily.isRegular_actionFamily`: the family of the action is regular.
* `RegularFamily.IsRegular.add`, `RegularFamily.IsRegular.smul`: sums and multiples.
* `RegularFamily.IsRegular.subAction_pairSpace`: a family of regular terms on the spaces
  `𝔘^c_j(X; α₀, α₁)` less its counterterm is one, for `√N α₀ ≤ ½`.
* `RegularFamily.cellSum_eq_sum_sumIn`, `RegularFamily.cellSum_siteBox_eq_sum_sumIn`: the sum of a
  cell is the sum of the terms of this family.

## References

* Core `lem:cell-energy`, `lem:action-coefficient`, `def:regular-terms`, `def:pair-space`,
  `eq:base-point-partition`.
-/

@[expose] public section

open Matrix Finset Set
open scoped Matrix.Norms.L2Operator Pointwise Topology

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N n : ℕ} [NeZero n]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### The weighted action of a pair -/

namespace PairOn

variable {X Y : Finset (Site n)} {G : GaugeGroup N} {D : Set (PairOn N X)}

/-- The value of the configuration of a pair at a bond is holomorphic. -/
theorem holomorphicOn_toConfig (μ : Fin 4) (x : Site n) :
    HolomorphicOn G D fun q ↦ (q.toConfig μ x : Mat) := by
  by_cases h : (μ, x) ∈ bondsIn X
  · refine ⟨univ, isOpen_univ, subset_univ _, _, fun _ _ ↦ rfl, fun q _ _ ↦
      ⟨univ, Filter.univ_mem, fun A ↦ A.1 ⟨(μ, x), h⟩, by fun_prop, fun p _ _ _ ↦ ?_⟩⟩
    simp only [toConfig_of_mem p (b := (μ, x)) h, toAmbient_fst]
  · simp only [toConfig, h, ↓reduceDIte, Units.val_one]
    exact holomorphicOnSet_const _

/-- The inverse of the value of the configuration of a pair at a bond is holomorphic. -/
theorem holomorphicOn_toConfig_inv (μ : Fin 4) (x : Site n) :
    HolomorphicOn G D fun q ↦ (((q.toConfig μ x)⁻¹ : GLN) : Mat) := by
  by_cases h : (μ, x) ∈ bondsIn X
  · refine ⟨univ, isOpen_univ, subset_univ _, _, fun _ _ ↦ rfl, fun q _ _ ↦
      ⟨{A | IsUnit (A.1 ⟨(μ, x), h⟩)}, ?_, fun A ↦ Ring.inverse (A.1 ⟨(μ, x), h⟩),
        fun A hA ↦ ?_, fun p _ _ _ ↦ ?_⟩⟩
    · exact (Units.isOpen.preimage (by fun_prop)).mem_nhds (q.U _).isUnit
    · obtain ⟨u, hu⟩ := hA
      refine DifferentiableAt.differentiableWithinAt ?_
      refine DifferentiableAt.comp (g := Ring.inverse) A ?_ (by fun_prop)
      rw [← hu]
      exact differentiableAt_inverse u.isUnit
    · simp only [toConfig_of_mem p (b := (μ, x)) h, toAmbient_fst, Ring.inverse_unit]
  · simp only [toConfig, h, ↓reduceDIte, inv_one, Units.val_one]
    exact holomorphicOnSet_const _

/-- **The weighted action is holomorphic on every set of pairs**: it is a polynomial of the values
of the configuration and their inverses. -/
theorem holomorphicOn_weightedAction (w : Site n → ℝ) :
    HolomorphicOn G D fun q ↦ weightedAction w q.toConfig := by
  have hntr : Differentiable ℂ (ntr : Mat → ℂ) := by
    unfold ntr
    exact ((traceLinearMap (Fin N) ℂ ℂ).toContinuousLinearMap.differentiable).const_mul _
  unfold weightedAction plaquetteAction
  refine HolomorphicOnSet.sum _ fun x _ ↦ HolomorphicOnSet.sum _ fun μ _ ↦
    HolomorphicOnSet.sum _ fun ν _ ↦ ?_
  split_ifs
  · refine (holomorphicOnSet_const _).mul ((holomorphicOnSet_const 1).sub ?_)
    refine HolomorphicOnSet.comp_differentiable (h := ntr) ?_ hntr
    refine HolomorphicOnSet.comp_differentiable (h := fun A : Mat ↦ (1 / 2 : ℂ) • A) ?_
      (by fun_prop)
    refine HolomorphicOnSet.add ?_ ?_
    · simp only [plaq_eq, Units.val_mul]
      exact (((holomorphicOn_toConfig _ _).mul (holomorphicOn_toConfig _ _)).mul
        (holomorphicOn_toConfig_inv _ _)).mul (holomorphicOn_toConfig_inv _ _)
    · simp only [plaq_eq, _root_.mul_inv_rev, inv_inv, Units.val_mul]
      exact (holomorphicOn_toConfig _ _).mul ((holomorphicOn_toConfig _ _).mul
        ((holomorphicOn_toConfig_inv _ _).mul (holomorphicOn_toConfig_inv _ _)))
  · exact holomorphicOnSet_const 0

/-- **The weighted action of a pair is invariant under the complex gauge transformations**, if the
plaquettes of nonzero weight have their corners in the set. -/
theorem weightedAction_toConfig_gauge {w : Site n → ℝ}
    (hw : ∀ x, w x ≠ 0 → ∀ μ ν : Fin 4, μ < ν → plaqCorners x μ ν ⊆ X) (q : PairOn N X)
    (u : Site n → GLN) :
    weightedAction w (q.gauge u).toConfig = weightedAction w q.toConfig :=
  (weightedAction_congr_of_bondsIn (q.eqOnBondsIn_toConfig_gauge u) hw).trans
    (weightedAction_gauge _ _ _)

/-- The configuration of the transport of a pair along a symmetry without reflections. -/
theorem toConfig_transport_site {h : LatticeSymm n} (hs : ∀ μ, h.sign μ = true)
    {hY : Y = X.image h.site} (q : PairOn N X) (μ : Fin 4) (x : Site n) :
    (q.transport h hY).toConfig (h.perm μ) (h.site x) = q.toConfig μ x := by
  have hb : h.preBond (h.perm μ, h.site x) = (μ, x) := by simp [LatticeSymm.preBond, hs]
  have hiff : (h.perm μ, h.site x) ∈ bondsIn Y ↔ (μ, x) ∈ bondsIn X := by
    refine ⟨fun hm ↦ hb ▸ h.preBond_mem_bondsIn (hY ▸ hm), fun hm ↦ ?_⟩
    have := h.imageBond_mem_bondsIn hm
    rw [hY]
    simpa [LatticeSymm.imageBond, hs] using this
  by_cases hm : (μ, x) ∈ bondsIn X
  · rw [toConfig_of_mem q (b := (μ, x)) hm,
      toConfig_of_mem _ (b := (h.perm μ, h.site x)) (hiff.2 hm), transport_U]
    simp only [hs, ↓reduceIte]
    exact congrArg q.U (Subtype.ext hb)
  · rw [toConfig, toConfig, dite_eq_right hm, dite_eq_right (mt hiff.1 hm)]

/-- **The weighted action of the transport of a pair** along a symmetry without reflections, with
the transported weight. -/
theorem weightedAction_toConfig_transport {h : LatticeSymm n} (hs : ∀ μ, h.sign μ = true)
    {hY : Y = X.image h.site} (q : PairOn N X) {w w' : Site n → ℝ}
    (hw : ∀ x, w' (h.site x) = w x) :
    weightedAction w' (q.transport h hY).toConfig = weightedAction w q.toConfig := by
  have key : ∀ μ ν x, actionTerm (q.transport h hY).toConfig (h.perm μ) (h.perm ν) (h.site x) =
      actionTerm q.toConfig μ ν x := fun μ ν x ↦ by
    have hu : ∀ μ, h.site x + unit n (h.perm μ) = h.site (x + unit n μ) := fun μ ↦ by
      rw [h.site_add_unit, LatticeSymm.eps, hs]
      simp
    simp only [actionTerm, plaq_eq, hu, toConfig_transport_site hs]
  unfold weightedAction plaquetteAction
  rw [← h.siteEquiv.sum_comp]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [LatticeSymm.siteEquiv_apply, hw]
  rw [← sum_lt_comp_perm
    (fun μ ν ↦ (w x : ℂ) * actionTerm (q.transport h hY).toConfig μ ν (h.site x))
    (fun μ ν ↦ by rw [actionTerm_comm]) h.perm]
  simp only [key]

end PairOn

/-! ### The functions `h_z` -/

namespace CubeGrid

variable {c : CubeGrid n}

/-- **The functions `h_z` are covariant under the isometries of the lattice**, also under
the reflections. -/
theorem hat_site (h : LatticeSymm n) {z z' : c.Idx} (hz : c.centre z' = h.site (c.centre z))
    (x : Site n) : c.hat z' (h.site x) = c.hat z x := by
  unfold hat
  rw [← Equiv.prod_comp h.perm]
  refine Finset.prod_congr rfl fun μ _ ↦ ?_
  rw [hz, h.site_apply_perm, h.site_apply_perm, add_sub_add_right_eq_sub, ← mul_sub,
    LatticeSymm.eps_eq]
  cases h.sign μ
  · simp only [Bool.false_eq_true, ↓reduceIte, neg_one_mul, Blocks.cd_neg]
  · simp only [↓reduceIte, one_mul]

/-- The plaquettes with their base point in the support of `h_z` have their corners in the cubes
which touch the cube of `z`. -/
theorem plaqCorners_subset_of_hat_ne_zero {π : CubeGrid n} (hπ : c.side ≤ π.side) {z : c.Idx}
    {x : Site n} (hx : c.hat z x ≠ 0) {μ ν : Fin 4} (hμν : μ < ν) :
    plaqCorners x μ ν ⊆ π.unionSites (Cubes.enlarge {π.cubeOf (c.centre z)}) := fun y hy ↦ by
  refine siteNbhd_unionSites_subset_enlarge π hπ (mem_siteNbhd.2 ⟨c.centre z, ?_, ?_⟩)
  · exact mem_unionSites.2 (by simp)
  · have h1 := dinf_lt_of_hat_ne_zero hx
    have h2 := dinf_le_one_of_mem_plaqCorners hμν.ne hy (mem_plaqCorners_self x μ ν)
    have h3 := Blocks.dinf_triangle y x (c.centre z)
    omega

/-- `h_z` is nonzero at no more than `(2s)⁴` sites, `s` the side. -/
theorem card_filter_hat_ne_zero_le (z : c.Idx) :
    #{x | c.hat z x ≠ 0} ≤ (2 * c.side) ^ 4 := by
  have h : c.hat z = hBase c.side 1 (c.centre z) := by
    funext x
    simp only [hat, hBase, pow_one]
  rw [h]
  simpa only [pow_one] using card_hBase_support c.side_pos 1 (c.centre z)

end CubeGrid

/-- The weighted action estimate with a cutoff of absolute value at most one,
as used in Core `prop:lower-scale-chain`, "The second family". The plaquettes need to be small
only in the support of the weight. `norm_weightedAction_mul_hat_le` (Proof/CellTermBound.lean) is the
case of a nonnegative weight. -/
theorem norm_weightedAction_mul_hat_le_of_abs_le [NeZero N] {c : CubeGrid n} {z : c.Idx}
    {U : Config N n} {φ : Site n → ℝ} (hφ : ∀ x, |φ x| ≤ 1)
    {ε : ℝ} (hε₂ : ε ≤ 1 / 2)
    (hU : ∀ x, (φ * c.hat z) x ≠ 0 → ∀ μ ν : Fin 4, μ < ν →
      ‖((plaq U μ ν x : GLN) : Mat) - 1‖ ≤ ε / (c.side : ℝ) ^ 2) :
    ‖weightedAction (φ * c.hat z) U‖ ≤ 96 * ε ^ 2 := by
  have hs : (1 : ℝ) ≤ c.side := by exact_mod_cast c.side_pos
  set t : ℝ := ε / (c.side : ℝ) ^ 2
  have hterm : ∀ x, (φ * c.hat z) x ≠ 0 → ∀ μ ν : Fin 4, μ < ν → ‖actionTerm U μ ν x‖ ≤ t ^ 2 :=
    fun x hx μ ν hμν ↦ by
    have h := hU x hx μ ν hμν
    have ht : t ≤ 1 / 2 := by
      have h0 : 0 ≤ ε := by
        by_contra h0
        exact absurd ((norm_nonneg _).trans h) (not_le.2 (div_neg_of_neg_of_pos (not_le.1 h0)
          (by positivity)))
      exact (div_le_self h0 (one_le_pow₀ hs)).trans hε₂
    exact (one_sub_ntr_reW_le_sq (h.trans ht)).trans (pow_le_pow_left₀ (norm_nonneg _) h 2)
  have hsite : ∀ x, ‖∑ μ : Fin 4, ∑ ν : Fin 4,
      if μ < ν then ((φ * c.hat z) x : ℂ) * actionTerm U μ ν x else 0‖ ≤
        if c.hat z x ≠ 0 then 6 * t ^ 2 else 0 := fun x ↦ by
    by_cases hx : (φ * c.hat z) x = 0
    · simp only [hx, Complex.ofReal_zero, zero_mul, ite_self, sum_const_zero, norm_zero]
      positivity
    · rw [ite_eq_left (right_ne_zero_of_mul (show φ x * c.hat z x ≠ 0 from hx))]
      have : ∀ μ ν : Fin 4, ‖if μ < ν then ((φ * c.hat z) x : ℂ) * actionTerm U μ ν x else 0‖ ≤
          if μ < ν then t ^ 2 else 0 := fun μ ν ↦ by
        split_ifs with hμν
        · have hw : |(φ * c.hat z) x| ≤ 1 := by
            rw [Pi.mul_apply, abs_mul, abs_of_nonneg (CubeGrid.hat_nonneg z x)]
            exact (mul_le_of_le_one_left (CubeGrid.hat_nonneg z x) (hφ x)).trans
              (CubeGrid.hat_le_one z x)
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact (mul_le_of_le_one_left (norm_nonneg _) hw).trans
            (hterm x hx μ ν hμν)
        · simp
      refine (norm_sum_le_of_le _ fun μ _ ↦ norm_sum_le_of_le _ fun ν _ ↦ this μ ν).trans_eq ?_
      simp only [Fin.sum_univ_four]
      simp only [Fin.isValue, lt_self_iff_false, ↓reduceIte, Fin.reduceLT]
      ring
  refine (norm_sum_le_of_le _ fun x _ ↦ hsite x).trans ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hcard : (#{x | c.hat z x ≠ 0} : ℝ) ≤ (2 * c.side) ^ 4 := by
    exact_mod_cast CubeGrid.card_filter_hat_ne_zero_le z
  refine (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq ?_
  have : (c.side : ℝ) ≠ 0 := by positivity
  simp only [t]
  field_simp
  ring

/-- **The bound of the action weighted by `h_z`** (Core `lem:cell-energy`, the counterterm): if the
plaquettes in the support of `h_z` are within `ε / s²` of `1`, `s` the side and `ε ≤ ½`, then
`|A(h_z, U)| ≤ 96 ε²`. -/
theorem norm_weightedAction_hat_le [NeZero N] {c : CubeGrid n} {z : c.Idx} {U : Config N n}
    {ε : ℝ} (hε₂ : ε ≤ 1 / 2)
    (hU : ∀ x, c.hat z x ≠ 0 → ∀ μ ν : Fin 4, μ < ν →
      ‖((plaq U μ ν x : GLN) : Mat) - 1‖ ≤ ε / (c.side : ℝ) ^ 2) :
    ‖weightedAction (c.hat z) U‖ ≤ 96 * ε ^ 2 := by
  simpa using norm_weightedAction_mul_hat_le_of_abs_le (φ := 1) (by simp) hε₂ (by simpa using hU)

/-! ### The family of the action -/

namespace RegularFamily

variable {π c : CubeGrid n} {G : GaugeGroup N}

variable (N π c) in
/-- **The action as a family of regular terms** (Core `lem:action-coefficient`: "the polarisation
of the family of the functions `A(h_z, ·)` of the counterterm"): the function `A(h_z, 𝐔)` of the
base point `z`, given to the domain of the cubes which touch the cube of `z`; the terms of the other
domains vanish. -/
def actionFamily : RegularFamily N π c :=
  ⟨fun X q z ↦ if X = Cubes.enlarge {π.cubeOf (c.centre z)} then
    weightedAction (c.hat z) q.toConfig else 0⟩

theorem actionFamily_apply (X : Finset π.Idx) (q : PairOn N (π.unionSites X)) (z : c.Idx) :
    actionFamily N π c X q z = if X = Cubes.enlarge {π.cubeOf (c.centre z)} then
      weightedAction (c.hat z) q.toConfig else 0 :=
  rfl

/-- The covariance of the family of the action under the isometries which preserve the grid and
reflect no coordinate, at every pair. -/
theorem actionFamily_transport {k : LatticeSymm π.num} (hk : ∀ μ, k.sign μ = true)
    {X Y : Finset π.Idx} (hY : Y = X.image k.site)
    (hY' : π.unionSites Y = (π.unionSites X).image (π.liftSymm k).site)
    (q : PairOn N (π.unionSites X)) {z z' : c.Idx}
    (hz : c.centre z' = (π.liftSymm k).site (c.centre z)) :
    actionFamily N π c Y (q.transport (π.liftSymm k) hY') z' = actionFamily N π c X q z := by
  subst hY
  have hiff : X.image k.site = Cubes.enlarge {π.cubeOf (c.centre z')} ↔
      X = Cubes.enlarge {π.cubeOf (c.centre z)} := by
    rw [hz, CubeGrid.cubeOf_liftSymm_site, ← Finset.image_singleton, Cubes.enlarge_image_site]
    exact (Finset.image_injective k.site_injective).eq_iff
  simp only [actionFamily_apply, hiff]
  split_ifs
  · exact PairOn.weightedAction_toConfig_transport (h := π.liftSymm k) hk q
      (CubeGrid.hat_site (π.liftSymm k) hz)
  · rfl

/-- **The family of the action is a family of regular terms** (Core `def:regular-terms`), on spaces
of pairs whose plaquettes are within `ε / s²` of `1`, `s` the side of the cells and `ε ≤ ½`, with
the bound `96 ε² e^{80 κ}` for every `κ ≥ 0`: a domain of at most `3⁴` cubes has a linear size of at
most `80`. -/
theorem isRegular_actionFamily [NeZero N] (hπ : c.side ≤ π.side) {𝔘 : PairSets N π} {ε κ : ℝ}
    (hε : ε ≤ 1 / 2) (hκ : 0 ≤ κ)
    (h𝔘 : ∀ X, ∀ q ∈ 𝔘 X, ∀ (x : Site n) (μ ν : Fin 4), μ < ν →
      plaqCorners x μ ν ⊆ π.unionSites X →
      ‖((plaq q.toConfig μ ν x : GLN) : Mat) - 1‖ ≤ ε / (c.side : ℝ) ^ 2) :
    (actionFamily N π c).IsRegular G 𝔘 (96 * ε ^ 2 * Real.exp (80 * κ)) κ where
  holomorphicNear X _ z _ := by
    simp only [actionFamily_apply]
    split_ifs
    · exact (PairOn.holomorphicOn_weightedAction _).holomorphicNear
    · exact PairOn.holomorphicNear_const 0
  gauge_invariant X _ z _ q _ w _ := by
    simp only [actionFamily_apply]
    split_ifs with h
    · subst h
      exact PairOn.weightedAction_toConfig_gauge (fun x hx μ ν hμν ↦
        CubeGrid.plaqCorners_subset_of_hat_ne_zero hπ hx hμν) q w
    · rfl
  norm_le X hX z _ q hq := by
    rw [actionFamily_apply]
    split_ifs with h
    · subst h
      refine (norm_weightedAction_hat_le hε fun x hx μ ν hμν ↦ h𝔘 _ q hq x μ ν hμν
        (CubeGrid.plaqCorners_subset_of_hat_ne_zero hπ hx hμν)).trans ?_
      rw [mul_assoc, ← Real.exp_add]
      refine le_mul_of_one_le_right (by positivity) (Real.one_le_exp ?_)
      have h1 := CubeGrid.linSize_le_card_sub_one
        (CubeGrid.isConn_enlarge_singleton (π.cubeOf (c.centre z)))
      have h2 : (#(Cubes.enlarge {π.cubeOf (c.centre z)}) : ℝ) ≤ 3 ^ 4 := by
        exact_mod_cast CubeGrid.card_enlarge_singleton_le (π.cubeOf (c.centre z))
      nlinarith
    · rw [norm_zero]
      positivity
  translationCovariant X _ _ u z _ z' hz q _ _ := by
    rw [← PairOn.transport_translation]
    exact actionFamily_transport (k := LatticeSymm.translation u) (fun _ ↦ rfl)
      (LatticeSymm.image_translation_site u X).symm _ q
      (by rw [hz, CubeGrid.liftSymm_translation, LatticeSymm.translation_site, add_comm])
  permutationCovariant σ X _ z _ z' hz q _ _ _ :=
    actionFamily_transport (k := LatticeSymm.coordPerm σ) (fun _ ↦ rfl) rfl _ q
      (by rw [hz, CubeGrid.liftSymm_signedPerm])

/-- **The sum of the family of the action over the domains of a base point** is the action weighted
by `h_z`, if the cubes which touch the cube of `z` lie in the region. -/
theorem sumIn_actionFamily (hπ : c.side ≤ π.side) (a : ℂ) (hG : G.LieInput) {Λ : Finset (Site n)}
    {z : c.Idx} (hz : π.unionSites (Cubes.enlarge {π.cubeOf (c.centre z)}) ⊆ Λ) (U : Config N n) :
    (actionFamily N π c).sumIn a hG Λ U z = weightedAction (c.hat z) U := by
  have hmem : Cubes.enlarge {π.cubeOf (c.centre z)} ∈ (Cubes.domains π.num).filter fun X ↦
      z ∈ c.pointsIn (π.unionSites X) ∧ π.unionSites X ⊆ Λ := by
    refine Finset.mem_filter.2 ⟨Cubes.mem_domains.2 (CubeGrid.isConn_enlarge_singleton _), ?_, hz⟩
    exact CubeGrid.mem_pointsIn.2 (CubeGrid.mem_unionSites.2
      (Cubes.subset_enlarge _ (Finset.mem_singleton_self _)))
  rw [sumIn, Finset.sum_eq_single_of_mem _ hmem fun X _ hX ↦ by
    rw [actionFamily_apply, ite_eq_right hX], actionFamily_apply, ite_eq_left rfl]
  refine weightedAction_congr_of_bondsIn (fun b hb ↦ ?_) fun x hx μ ν hμν ↦
    CubeGrid.plaqCorners_subset_of_hat_ne_zero hπ hx hμν
  rw [PairOn.toConfig_of_mem _ hb]
  rfl

/-! ### Sums and multiples of families of regular terms -/

namespace IsRegular

variable {E E' : RegularFamily N π c} {𝔘 : PairSets N π} {E₀ E₀' κ : ℝ}

/-- The sum of two families of regular terms. -/
theorem add (h : E.IsRegular G 𝔘 E₀ κ) (h' : E'.IsRegular G 𝔘 E₀' κ) :
    (E + E').IsRegular G 𝔘 (E₀ + E₀') κ where
  holomorphicNear X hX z hz := (h.holomorphicNear X hX z hz).add (h'.holomorphicNear X hX z hz)
  gauge_invariant X hX z hz q hq w hw := congrArg₂ (· + ·) (h.gauge_invariant X hX z hz q hq w hw)
    (h'.gauge_invariant X hX z hz q hq w hw)
  norm_le X hX z hz q hq := (norm_add_le _ _).trans <|
    (add_le_add (h.norm_le X hX z hz q hq) (h'.norm_le X hX z hz q hq)).trans_eq
      (add_mul _ _ _).symm
  translationCovariant X hX hXs u z hz z' hz' q hq hq' := congrArg₂ (· + ·)
    (h.translationCovariant X hX hXs u z hz z' hz' q hq hq')
    (h'.translationCovariant X hX hXs u z hz z' hz' q hq hq')
  permutationCovariant σ X hX z hz z' hz' q hq hqr hq' := congrArg₂ (· + ·)
    (h.permutationCovariant σ X hX z hz z' hz' q hq hqr hq')
    (h'.permutationCovariant σ X hX z hz z' hz' q hq hqr hq')

/-- A multiple of a family of regular terms. -/
theorem smul (h : E.IsRegular G 𝔘 E₀ κ) (r : ℂ) : (r • E).IsRegular G 𝔘 (‖r‖ * E₀) κ where
  holomorphicNear X hX z hz := (h.holomorphicNear X hX z hz).const_mul r
  gauge_invariant X hX z hz q hq w hw := congrArg (r • ·) (h.gauge_invariant X hX z hz q hq w hw)
  norm_le X hX z hz q hq := by
    rw [smul_apply, norm_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.norm_le X hX z hz q hq) (norm_nonneg r)
  translationCovariant X hX hXs u z hz z' hz' q hq hq' :=
    congrArg (r • ·) (h.translationCovariant X hX hXs u z hz z' hz' q hq hq')
  permutationCovariant σ X hX z hz z' hz' q hq hqr hq' :=
    congrArg (r • ·) (h.permutationCovariant σ X hX z hz z' hz' q hq hqr hq')

end IsRegular

/-! ### The family less the counterterm -/

variable (E : RegularFamily N π c) (β : ℂ)

/-- **A family less its counterterm** (Core `lem:cell-energy`; `def:density`(ii)): the family with
the terms `𝐄(X, ·, z) − β A(h_z, ·)`, the second term at the domain of the cubes which touch the
cube of `z`. -/
def subAction : RegularFamily N π c := E + (-β) • actionFamily N π c

/-- **A family less its counterterm is a family of regular terms**, on spaces of pairs whose
plaquettes are within `ε / s²` of `1`, `ε ≤ ½`, with the bound `E₀ + 96 |β| ε² e^{80 κ}`. -/
theorem IsRegular.subAction [NeZero N] {E : RegularFamily N π c} (hπ : c.side ≤ π.side)
    {𝔘 : PairSets N π} {E₀ ε κ : ℝ} (hE : E.IsRegular G 𝔘 E₀ κ) (hε : ε ≤ 1 / 2) (hκ : 0 ≤ κ)
    (h𝔘 : ∀ X, ∀ q ∈ 𝔘 X, ∀ (x : Site n) (μ ν : Fin 4), μ < ν →
      plaqCorners x μ ν ⊆ π.unionSites X →
      ‖((plaq q.toConfig μ ν x : GLN) : Mat) - 1‖ ≤ ε / (c.side : ℝ) ^ 2) (β : ℂ) :
    (E.subAction β).IsRegular G 𝔘 (E₀ + ‖β‖ * (96 * ε ^ 2 * Real.exp (80 * κ))) κ := by
  have h := hE.add ((isRegular_actionFamily (N := N) hπ hε hκ h𝔘).smul (-β))
  rwa [norm_neg] at h

/-- The sum of a family less its counterterm over the domains of a base point. -/
theorem sumIn_subAction (hπ : c.side ≤ π.side) (a : ℂ) (hG : G.LieInput) {Λ : Finset (Site n)}
    {z : c.Idx} (hz : π.unionSites (Cubes.enlarge {π.cubeOf (c.centre z)}) ⊆ Λ) (U : Config N n) :
    (E.subAction β).sumIn a hG Λ U z =
      E.sumIn a hG Λ U z - β * weightedAction (c.hat z) U := by
  rw [subAction, sumIn_add, ← sumIn_actionFamily hπ a hG hz, sub_eq_add_neg, ← neg_mul]
  congr 1
  simp only [sumIn, smul_apply, smul_eq_mul, Finset.mul_sum]

/-- **The sum of a cell is that of one family of regular terms** (Core `lem:cell-energy`): the
counterterm is a part of the family, so that the clauses of `def:regular-terms` hold for the terms
of the cell and the counterterm at once. -/
theorem cellSum_eq_sum_sumIn (hπ : c.side ≤ π.side) (a : ℝ) (hG : G.LieInput) (β : ℝ)
    {Q S : Finset (Site n)}
    (hS : ∀ z ∈ c.pointsIn S, π.unionSites (Cubes.enlarge {π.cubeOf (c.centre z)}) ⊆ Q)
    (U : Config N n) :
    E.cellSum a hG β Q S U = ∑ z ∈ c.pointsIn S, (E.subAction β).sumIn a hG Q U z :=
  Finset.sum_congr rfl fun z hz ↦ (E.sumIn_subAction β hπ a hG (hS z hz) U).symm

end RegularFamily

/-- The cubes which touch the cube `b` lie within `2 s` of its centre, `s` the side. -/
theorem CubeGrid.unionSites_enlarge_singleton_subset_siteBox {π : CubeGrid n} (b : π.Idx) {ρ : ℕ}
    (hρ : 2 * π.side ≤ ρ) : π.unionSites (Cubes.enlarge {b}) ⊆ siteBox (π.centre b) ρ :=
  fun x hx ↦ by
  obtain ⟨b', hb', h⟩ := Cubes.mem_enlarge.1 (mem_unionSites.1 hx)
  rw [Finset.mem_singleton.1 hb'] at h
  have := near_cubeOf_iff_dinf_centre_le.1 (Cubes.near_comm.1 h)
  exact mem_siteBox.2 (this.trans (by omega))

/-- **The sum of a cell with the domains in the cube `Q_c`** (Core `lem:cell-energy`): for a cell
`b` of the grid `π` with the centre `c`, the sum over the points of the cell and the domains in
`Q_c`, less the counterterm, is the sum of the terms of the family less its counterterm, on a torus
of at least eight cells. -/
theorem RegularFamily.cellSum_siteBox_eq_sum_sumIn {π c : CubeGrid n} {G : GaugeGroup N}
    (E : RegularFamily N π c) (hπ : c.side ≤ π.side) (h8 : 8 * π.side ≤ n) (a : ℝ)
    (hG : G.LieInput) (β : ℝ) (b : π.Idx) (U : Config N n) :
    E.cellSum a hG β (siteBox (π.centre b) (n / 4)) (π.sites b) U =
      ∑ z ∈ c.pointsIn (π.sites b), (E.subAction β).sumIn a hG (siteBox (π.centre b) (n / 4)) U z :=
  E.cellSum_eq_sum_sumIn hπ a hG β (fun z hz ↦ by
    rw [CubeGrid.mem_sites.1 (CubeGrid.mem_pointsIn.1 hz)]
    exact CubeGrid.unionSites_enlarge_singleton_subset_siteBox b (by omega)) U

/-! ### The spaces of pairs of a cube system -/

section CubeSystem

variable [NeZero N] {C : CubeSystem} {G : GaugeGroup N}

/-- The plaquettes of a pair of `𝔘^c_j(X; α₀, α₁)` are within `√N α₀ (a₀/a_j)²` of `1` in the
operator norm (Core `def:pair-space`(iii)). -/
theorem norm_plaq_sub_one_le_of_mem_pairSpace {P : PairSpaceParams N C G} {j : ℕ}
    {X : Finset (Site C.size)} {α₀ α₁ γ₀ : ℝ} {q : PairOn N X} (hq : q ∈ pairSpace P j X α₀ α₁ γ₀)
    {x : Site C.size} {μ ν : Fin 4} (hμν : μ ≠ ν) (hx : plaqCorners x μ ν ⊆ X) :
    ‖((plaq q.toConfig μ ν x : GLN) : Mat) - 1‖ ≤ √N * α₀ / ((C.L : ℝ) ^ j) ^ 2 := by
  obtain ⟨U, A', h, -⟩ := mem_pairSpace.1 hq
  refine (opNorm_le_sqrt_mul_hs _).trans ?_
  refine (mul_le_mul_of_nonneg_left (h.plaq_pair_le x μ ν hμν hx) (Real.sqrt_nonneg _)).trans_eq ?_
  rw [C.spacing_zero_div_sq_eq_inv]
  ring

/-- **The family of the action is one of regular terms on the spaces of pairs of a cube system**
(Core `lem:cell-energy`; `def:regular-terms`), for `√N α₀ ≤ ½`, with the bound
`96 N α₀² e^{80 κ}`. -/
theorem RegularFamily.isRegular_actionFamily_pairSpace {P : PairSpaceParams N C G} {j : ℕ}
    {hj : j ≤ C.k} {α₀ α₁ κ : ℝ} (hα₀ : √N * α₀ ≤ 1 / 2) (hκ : 0 ≤ κ) :
    (actionFamily N (C.pi j hj) (C.cells j hj)).IsRegular G
      (fun X ↦ pairSpace P j ((C.pi j hj).unionSites X) α₀ α₁ α₀)
      (96 * (√N * α₀) ^ 2 * Real.exp (80 * κ)) κ :=
  isRegular_actionFamily (Nat.le_of_dvd (C.pi j hj).side_pos (CubeSystem.cells_side_dvd_pi hj))
    hα₀ hκ fun X q hq x μ ν hμν hx ↦ by
      have h := norm_plaq_sub_one_le_of_mem_pairSpace hq hμν.ne hx
      rwa [← Nat.cast_pow] at h

/-- **A family of regular terms of a cube system less its counterterm is one** (Core
`lem:cell-energy`; `def:regular-terms`), for `√N α₀ ≤ ½`, with the bound
`E₀ + 96 N |β| α₀² e^{80 κ}`. -/
theorem RegularFamily.IsRegular.subAction_pairSpace {P : PairSpaceParams N C G} {j : ℕ}
    {hj : j ≤ C.k} {E : RegularFamily N (C.pi j hj) (C.cells j hj)} {α₀ α₁ E₀ κ : ℝ}
    (hE : E.IsRegular G (fun X ↦ pairSpace P j ((C.pi j hj).unionSites X) α₀ α₁ α₀) E₀ κ)
    (hα₀ : √N * α₀ ≤ 1 / 2) (hκ : 0 ≤ κ) (β : ℂ) :
    (E.subAction β).IsRegular G
      (fun X ↦ pairSpace P j ((C.pi j hj).unionSites X) α₀ α₁ α₀)
      (E₀ + ‖β‖ * (96 * (√N * α₀) ^ 2 * Real.exp (80 * κ))) κ := by
  have h := hE.add ((isRegular_actionFamily_pairSpace hα₀ hκ).smul (-β))
  rwa [norm_neg] at h

end CubeSystem

end WilsonLoop

end CoreLean
