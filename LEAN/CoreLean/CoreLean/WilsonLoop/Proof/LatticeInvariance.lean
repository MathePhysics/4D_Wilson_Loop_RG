import CoreLean.WilsonLoop.Proof.LatticeSymmetry

/-!
# The lattice theory is invariant under the symmetries of the lattice

This file proves [WL] `lem:lattice-invariance`: for a symmetry `h` of the lattice and every
function `F` of the gauge field, `𝔼[F ∘ h] = 𝔼[F]`.

## Main results

* `CoreLean.WilsonLoop.LatticeSymm.measurePreserving_pullback`: the map `U ↦ hU` preserves the
  product `dU` of the Haar measures.
* `CoreLean.ntr_reW_hol_squarePath`: the real part of the trace of the transport around a
  plaquette depends neither on the starting corner nor on the orientation.
* `CoreLean.WilsonLoop.LatticeSymm.action_pullback`: the action is invariant.
* `CoreLean.WilsonLoop.LatticeSymm.expect_comp_pullback`: `𝔼[F ∘ h] = 𝔼[F]`.
* `CoreLean.WilsonLoop.LatticeSymm.measurePreserving_pullback_gibbsMeasure`: the Gibbs measure
  is invariant.

## Implementation notes

* [WL] states the lemma for bounded measurable `F`.  Since `U ↦ hU` is a homeomorphism, the
  identity holds for every `F`, with the convention that the integral of a function which is
  not integrable is zero.
-/

open MeasureTheory

noncomputable section

namespace MeasureTheory

/-- Reindexing the coordinates of a product of copies of one measure preserves the product
measure. -/
theorem measurePreserving_comp_equiv {ι ι' α : Type*} [Fintype ι] [Fintype ι']
    [MeasurableSpace α] (μ : Measure α) [SigmaFinite μ] (e : ι ≃ ι') :
    MeasurePreserving (fun f : ι' → α ↦ f ∘ e) (Measure.pi fun _ ↦ μ) (Measure.pi fun _ ↦ μ) :=
  (measurePreserving_piCongrLeft (fun _ : ι' ↦ μ) e).symm

end MeasureTheory

namespace CoreLean

section Square

variable {N n : ℕ} [NeZero n]

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### Plaquettes in all orientations -/

/-- `Re W⁻¹ = Re W`. -/
theorem reW_inv (W : GLN) : reW W⁻¹ = reW W := by
  unfold reW; rw [inv_inv, add_comm]

/-- `tr Re (g W g⁻¹) = tr Re W`. -/
theorem ntr_reW_conj (g W : GLN) : ntr (reW (g * W * g⁻¹)) = ntr (reW W) := by
  rw [reW_conj]; unfold ntr; rw [trace_conj]

/-- The closed path around a plaquette which starts at `y` in the direction `± e_α` and
continues in the direction `± e_β`, the signs being given by `a` and `b`. -/
def squarePath (y : Site n) (α : Fin 4) (a : Bool) (β : Fin 4) (b : Bool) : List (Bond n) :=
  [⟨y, α, a⟩, ⟨(⟨y, α, a⟩ : Bond n).plus, β, b⟩,
    ⟨(⟨(⟨y, α, a⟩ : Bond n).plus, β, b⟩ : Bond n).plus, α, !a⟩, ⟨(⟨y, β, b⟩ : Bond n).plus, β, !b⟩]

/-- The corner of the plaquette of `squarePath` with the least coordinates. -/
def squareBase (y : Site n) (α : Fin 4) (a : Bool) (β : Fin 4) (b : Bool) : Site n :=
  y - ((if a then 0 else unit n α) + (if b then 0 else unit n β))

/-- The real part of the trace of the transport around a plaquette does not depend on the
corner at which the path starts or on its orientation. -/
theorem ntr_reW_hol_squarePath (U : Config N n) (y : Site n) (α β : Fin 4) (a b : Bool) :
    ntr (reW (U.hol (squarePath y α a β b))) =
      ntr (reW (plaq U α β (squareBase y α a β b))) := by
  cases a <;> cases b
  · -- both negative
    obtain ⟨z, rfl⟩ : ∃ z, y = z + unit n α + unit n β := ⟨y - unit n α - unit n β, by abel⟩
    have e : U.hol (squarePath (z + unit n α + unit n β) α false β false) =
        ((U α (z + unit n β))⁻¹ * (U β z)⁻¹) * plaq U α β z *
          ((U α (z + unit n β))⁻¹ * (U β z)⁻¹)⁻¹ := by
      rw [plaq_eq]
      simp only [squarePath, Config.hol, Config.val, Bond.plus, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil, ite_true, Bool.false_eq_true, ite_false, Bool.not_false]
      rw [show z + unit n α + unit n β - unit n α = z + unit n β by abel,
        show z + unit n β - unit n β = z by abel,
        show z + unit n α + unit n β - unit n β = z + unit n α by abel]
      group
    rw [e, ntr_reW_conj, squareBase]
    congr 3
    simp only [Bool.false_eq_true, ite_false]; abel
  · -- `α` negative, `β` positive
    obtain ⟨z, rfl⟩ : ∃ z, y = z + unit n α := ⟨y - unit n α, by abel⟩
    have e : U.hol (squarePath (z + unit n α) α false β true) =
        (U α z)⁻¹ * (plaq U α β z)⁻¹ * ((U α z)⁻¹)⁻¹ := by
      rw [plaq_eq]
      simp only [squarePath, Config.hol, Config.val, Bond.plus, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil, ite_true, Bool.false_eq_true, ite_false, Bool.not_false,
        Bool.not_true, add_sub_cancel_right]
      group
    rw [e, ntr_reW_conj, reW_inv, squareBase]
    congr 3
    simp only [Bool.false_eq_true, ite_false, ite_true]; abel
  · -- `α` positive, `β` negative
    obtain ⟨z, rfl⟩ : ∃ z, y = z + unit n β := ⟨y - unit n β, by abel⟩
    have e : U.hol (squarePath (z + unit n β) α true β false) =
        (U β z)⁻¹ * (plaq U α β z)⁻¹ * ((U β z)⁻¹)⁻¹ := by
      rw [plaq_eq]
      simp only [squarePath, Config.hol, Config.val, Bond.plus, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil, ite_true, Bool.false_eq_true, ite_false, Bool.not_false,
        Bool.not_true, add_sub_cancel_right]
      rw [show z + unit n β + unit n α - unit n β = z + unit n α by abel,
        show z + unit n α - unit n α = z by abel]
      group
    rw [e, ntr_reW_conj, reW_inv, squareBase]
    congr 3
    simp only [Bool.false_eq_true, ite_false, ite_true]; abel
  · -- both positive
    have e : squarePath y α true β true = plaqPath α β y := by
      simp [squarePath, plaqPath, Bond.plus]
    rw [e, squareBase]
    simp [plaq]

/-- The summand of the action does not depend on the order of the two directions. -/
theorem actionTerm_comm (U : Config N n) (μ ν : Fin 4) (x : Site n) :
    actionTerm U ν μ x = actionTerm U μ ν x := by
  have e : plaq U ν μ x = (plaq U μ ν x)⁻¹ := by
    rw [plaq_eq, plaq_eq]; group
  rw [actionTerm, e, reW_inv, actionTerm]

/-- A sum over the pairs `μ < ν` of a symmetric function is invariant under a permutation of
the indices. -/
theorem sum_lt_comp_perm {M : Type*} [AddCommGroup M] [Module ℚ M] (F : Fin 4 → Fin 4 → M)
    (hF : ∀ μ ν, F ν μ = F μ ν) (σ : Equiv.Perm (Fin 4)) :
    (∑ μ, ∑ ν, if μ < ν then F (σ μ) (σ ν) else 0) = ∑ μ, ∑ ν, if μ < ν then F μ ν else 0 := by
  have key : ∀ H : Fin 4 → Fin 4 → M, (∀ μ ν, H ν μ = H μ ν) →
      (2 : ℚ) • (∑ μ, ∑ ν, if μ < ν then H μ ν else 0) = ∑ μ, ∑ ν, if μ ≠ ν then H μ ν else 0 := by
    intro H hH
    have h1 : (∑ μ, ∑ ν, if μ ≠ ν then H μ ν else 0) =
        (∑ μ, ∑ ν, if μ < ν then H μ ν else 0) + ∑ μ, ∑ ν, if ν < μ then H μ ν else 0 := by
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦ ?_
      rcases lt_trichotomy μ ν with h | h | h
      · simp [h, h.ne, h.not_gt]
      · simp [h]
      · simp [h, h.ne', h.not_gt]
    have h2 : (∑ μ, ∑ ν, if ν < μ then H μ ν else 0) = ∑ μ, ∑ ν, if μ < ν then H μ ν else 0 := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦ by rw [hH]
    rw [h1, h2, two_smul]
  have h2 : (2 : ℚ) • (∑ μ, ∑ ν, if μ < ν then F (σ μ) (σ ν) else 0) =
      (2 : ℚ) • ∑ μ, ∑ ν, if μ < ν then F μ ν else 0 := by
    rw [key _ fun μ ν ↦ hF _ _, key _ hF,
      ← Equiv.sum_comp σ fun μ ↦ ∑ ν, if μ ≠ ν then F μ ν else 0]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [← Equiv.sum_comp σ fun ν ↦ if σ μ ≠ ν then F (σ μ) ν else 0]
    simp
  exact smul_right_injective M (two_ne_zero) h2

end Square

namespace WilsonLoop

variable {N n : ℕ} [NeZero n] {G : GaugeGroup N}

namespace LatticeSymm

variable (h : LatticeSymm n)

/-- The action of a symmetry on the sites, as a permutation of the sites. -/
def siteEquiv : Site n ≃ Site n := Equiv.ofBijective h.site
  (Finite.injective_iff_bijective.1 h.site_injective)

@[simp] theorem siteEquiv_apply (x : Site n) : h.siteEquiv x = h.site x := rfl

variable [CompactSpace G.carrier]

/-- The map `U ↦ hU` preserves the product of the Haar measures: `h` permutes the unoriented
bonds, and the Haar measure is invariant under inversion ([WL] `lem:lattice-invariance`). -/
theorem measurePreserving_pullback :
    MeasurePreserving (h.pullback : GField G n → GField G n) (haarField G n) (haarField G n) := by
  -- the action on the fields of one direction
  let Φ : Fin 4 → (Site n → G.carrier) → Site n → G.carrier := fun μ W x ↦
    if h.sign μ then W (h.site x) else (W (h.site x - unit n (h.perm μ)))⁻¹
  have hΦ : ∀ μ, MeasurePreserving (Φ μ) (Measure.pi fun _ ↦ haar G)
      (Measure.pi fun _ ↦ haar G) := by
    intro μ
    by_cases hs : h.sign μ
    · simpa [Φ, hs, Function.comp_def] using measurePreserving_comp_equiv (haar G) h.siteEquiv
    · have h1 := measurePreserving_comp_equiv (haar G)
        (h.siteEquiv.trans (Equiv.subRight (unit n (h.perm μ))))
      have h2 : MeasurePreserving (fun (W : Site n → G.carrier) x ↦ (W x)⁻¹)
          (Measure.pi fun _ ↦ haar G) (Measure.pi fun _ ↦ haar G) :=
        measurePreserving_pi _ _ fun _ ↦ Measure.measurePreserving_inv (haar G)
      simpa [Φ, hs, Function.comp_def] using h2.comp h1
  have h1 : MeasurePreserving (fun (V : GField G n) μ ↦ V (h.perm μ)) (haarField G n)
      (haarField G n) :=
    measurePreserving_comp_equiv (Measure.pi fun _ : Site n ↦ haar G) h.perm
  have h2 : MeasurePreserving (fun (V : GField G n) μ ↦ Φ μ (V μ)) (haarField G n)
      (haarField G n) :=
    measurePreserving_pi _ _ hΦ
  convert h2.comp h1 using 1
  funext V μ x
  by_cases hs : h.sign μ
  · simp [pullback, bond, Φ, hs, GField.val, Config.val, GField.toConfig]
  · refine Subtype.ext ?_
    simp [pullback, bond, Φ, hs, GField.val, Config.val, GField.toConfig]

/-! ### The invariance of the action -/

omit [NeZero n] [CompactSpace G.carrier] in
/-- The image of the boundary of a plaquette is the boundary of a plaquette, started at one of
its corners in one of its two orientations. -/
theorem map_bond_plaqPath (μ ν : Fin 4) (x : Site n) :
    (plaqPath μ ν x).map h.bond =
      squarePath (h.site x) (h.perm μ) (h.sign μ) (h.perm ν) (h.sign ν) := by
  have h1 := h.bond_plus ⟨x, μ, true⟩
  have h2 := h.bond_plus ⟨x + unit n μ, ν, true⟩
  have h3 := h.bond_plus ⟨x, ν, true⟩
  simp only [bond, Bond.plus, ite_true, Bool.true_beq] at h1 h2 h3
  simp only [plaqPath, squarePath, List.map_cons, List.map_nil, bond, Bool.true_beq,
    Bool.false_beq, Bond.plus, h1, h2, h3]

omit [CompactSpace G.carrier] in
/-- The summand of the action of `hU` for a plaquette `p` is that of `U` for `hp`
([WL] l.4428). -/
theorem actionTerm_pullback (V : GField G n) (μ ν : Fin 4) (x : Site n) :
    actionTerm (h.pullback V).toConfig μ ν x =
      actionTerm V.toConfig (h.perm μ) (h.perm ν)
        (squareBase (h.site x) (h.perm μ) (h.sign μ) (h.perm ν) (h.sign ν)) := by
  have e : plaq (h.pullback V).toConfig μ ν x = V.toConfig.hol ((plaqPath μ ν x).map h.bond) :=
    congrArg Subtype.val (h.hol_pullback V (plaqPath μ ν x))
  rw [actionTerm, e, map_bond_plaqPath, ntr_reW_hol_squarePath, actionTerm]

omit [CompactSpace G.carrier] in
/-- The action is invariant under the symmetries of the lattice
([WL] `lem:lattice-invariance`). -/
theorem action_pullback (V : GField G n) :
    action (h.pullback V).toConfig = action V.toConfig := by
  unfold action
  simp only [actionTerm_pullback]
  rw [Finset.sum_comm]
  conv_lhs => enter [2, μ]; rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]; enter [2, μ]; rw [Finset.sum_comm]
  have hsum : ∀ μ ν : Fin 4, (∑ x : Site n, if μ < ν then
      actionTerm V.toConfig (h.perm μ) (h.perm ν)
        (squareBase (h.site x) (h.perm μ) (h.sign μ) (h.perm ν) (h.sign ν)) else 0) =
      if μ < ν then ∑ y : Site n, actionTerm V.toConfig (h.perm μ) (h.perm ν) y else 0 := by
    intro μ ν
    split_ifs
    · exact Equiv.sum_comp (h.siteEquiv.trans (Equiv.subRight _))
        fun y ↦ actionTerm V.toConfig (h.perm μ) (h.perm ν) y
    · simp
  have hsum' : ∀ μ ν : Fin 4, (∑ x : Site n, if μ < ν then actionTerm V.toConfig μ ν x else 0) =
      if μ < ν then ∑ y : Site n, actionTerm V.toConfig μ ν y else 0 := by
    intro μ ν
    split_ifs <;> simp
  simp only [hsum, hsum']
  exact sum_lt_comp_perm (fun μ ν ↦ ∑ y : Site n, actionTerm V.toConfig μ ν y)
    (fun μ ν ↦ Finset.sum_congr rfl fun y _ ↦ actionTerm_comm _ μ ν y) h.perm

/-! ### The invariance of the expectation -/

omit [CompactSpace G.carrier] in
theorem bond_surjective : Function.Surjective (h.bond : Bond n → Bond n) :=
  have : Finite (Bond n) := Finite.of_injective (fun b : Bond n ↦ (b.site, b.dir, b.pos))
    fun ⟨_, _, _⟩ ⟨_, _, _⟩ e ↦ by simp_all
  Finite.injective_iff_surjective.1 h.bond_injective

omit [CompactSpace G.carrier] in
theorem pullback_injective : Function.Injective (h.pullback : GField G n → GField G n) := by
  intro V W e
  funext μ x
  obtain ⟨b, hb⟩ := h.bond_surjective ⟨x, μ, true⟩
  rw [← GField.val_pos V, ← GField.val_pos W, ← hb, ← val_pullback, ← val_pullback, e]

/-- The map `U ↦ hU` is a measurable embedding of the space of the gauge fields. -/
theorem measurableEmbedding_pullback :
    MeasurableEmbedding (h.pullback : GField G n → GField G n) :=
  (h.continuous_pullback.isClosedEmbedding h.pullback_injective).measurableEmbedding

omit [CompactSpace G.carrier] in
@[simp] theorem gibbsWeight_pullback (β : ℝ) (V : GField G n) :
    gibbsWeight G β (h.pullback V) = gibbsWeight G β V := by
  rw [gibbsWeight, action_pullback, gibbsWeight]

/-- **[WL] `lem:lattice-invariance`**: `𝔼[F ∘ h] = 𝔼[F]` for every symmetry `h` of the lattice
and every function `F` of the gauge field. -/
theorem expect_comp_pullback (β : ℝ) (f : GField G n → ℂ) :
    expect G n β (fun V ↦ f (h.pullback V)) = expect G n β f := by
  unfold expect
  congr 1
  simpa only [action_pullback] using (h.measurePreserving_pullback (G := G)).integral_comp
    h.measurableEmbedding_pullback
    fun V ↦ (Real.exp (-β * (action V.toConfig).re) : ℂ) * f V

/-- The Gibbs measure is invariant under the symmetries of the lattice. -/
theorem measurePreserving_pullback_gibbsMeasure (β : ℝ) :
    MeasurePreserving (h.pullback : GField G n → GField G n) (gibbsMeasure G n β)
      (gibbsMeasure G n β) := by
  refine ⟨h.measurableEmbedding_pullback.measurable, ?_⟩
  have hw : Measurable fun V : GField G n ↦ ((gibbsWeight G β V).toNNReal : ENNReal) :=
    (continuous_gibbsWeight G β).measurable.real_toNNReal.coe_nnreal_ennreal
  ext s hs
  rw [Measure.map_apply h.measurableEmbedding_pullback.measurable hs]
  simp only [gibbsMeasure, FunLike.coe_smul, Pi.smul_apply,
    withDensity_apply _ (h.measurableEmbedding_pullback.measurable hs), withDensity_apply _ hs]
  congr 1
  rw [← (h.measurePreserving_pullback (G := G)).setLIntegral_comp_preimage hs hw]
  simp

end LatticeSymm

end WilsonLoop

end CoreLean
