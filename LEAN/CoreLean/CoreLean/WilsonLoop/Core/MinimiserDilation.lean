module

public import CoreLean.WilsonLoop.Core.BondsInEmpty
public import CoreLean.WilsonLoop.Core.ScalesDilation
public import CoreLean.WilsonLoop.Core.StepBackground
public import CoreLean.WilsonLoop.Lattice.ConfigCastSupport
public import CoreLean.WilsonLoop.Lattice.SpacingHomogeneity

/-!
# The minimiser is the same field in two readings of the lattices

Two readings of the same lattices in two units (`Scales.IsDilation S S'`: the same `L`, the same
fine lattice, every length multiplied by `λ = L^{k-k'}`) carry the same variational problem
(Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, `def:regular-fields`, `def:minimal`,
`def:axial-gauge`): the conditions `|U(∂p) - 1| ≤ α (a₀/a_j)²` read the spacings through their
ratios, the condition `‖J(U)(b)‖ ≤ α a_j⁻³` has both sides of degree `-3` (the current is of degree
`-3` in the spacing, `current_mul_spacing`), and the constraints, the data, the action and the
axial gauge read the lattices only.  This file shows it, and that the minimiser in the axial gauge
(`axialMinimiser`, `thm:minimiser`) of the transported data is the transported minimiser.  It is
the step "the minimiser is the same field in both readings" of the dilation covariance behind
`ZeroCouplingSetting.levelMoment_eq_zeroCouplingMoment` ([WL], the proof of
`lem:infinite-volume`, the change of units).

## Main definitions

* `CoreLean.WilsonLoop.TransportRule.IsDilation h 𝔱 𝔱'`: the rule `𝔱'` of `S'` transports the
  transported fields as `𝔱` transports the fields.

## Main statements

* `CoreLean.WilsonLoop.cast_mem_regularFields_iff`: `𝔘_W(α)` is invariant.
* `CoreLean.WilsonLoop.cast_mem_fieldsWithData_iff`, `cast_mem_constraintSet_iff`: `𝔙_W(V)` and
  the constraint set are invariant.
* `CoreLean.WilsonLoop.isRegularData_cast_iff`: the regularity of the data is invariant.
* `CoreLean.WilsonLoop.isMinimal_cast_iff`: the minimal fields are invariant.
* `CoreLean.WilsonLoop.TransportRule.IsDilation.chainStep_cast`,
  `CoreLean.WilsonLoop.DomainSeq.IsDilation.isAxialGauge_cast_iff`,
  `CoreLean.WilsonLoop.DomainSeq.IsDilation.isAxialGaugeOn_cast_iff`: the transports along the
  chains and the axial gauge are invariant.
* `CoreLean.WilsonLoop.axialMinimiser_cast`: **the minimiser of the transported data is the
  transported minimiser**, by uniqueness in the axial gauge in the second reading.
  `DomainSeq.MinimiserUniquenessHyp.axialMinimiser_cast`: the same under the bundled hypotheses;
  `stepBackgroundField_cast`, `DomainSeq.MinimiserUniquenessHyp.stepBackgroundField_cast`: the same
  for the configuration `U_{n+1}` of a step.

## Implementation notes

* **Uniqueness, not transport of the choice.**  The minimiser is a choice
  (`Classical.choose`); the two readings choose among the same fields, and the minimiser of the
  second reading is identified with the transported one by its uniqueness (`eq_axialMinimiser`),
  which needs the uniqueness hypotheses in the second reading only.  Where the minimiser
  is not defined in one reading it is not defined in the other (`isAxialMinimiserDefined_cast_iff`)
  and both are the junk value `1`.
* **The scales beyond `k'`.**  The conditions of the problem at the scales `j > min(k, k')` are
  vacuous on both sides, the domains there being empty
  (`DomainSeq.IsDilation.Ω_eq_empty_of_lt`).

## References

* Core, `def:regular-fields`, `def:regular-data`, `def:minimal`, `def:transports`,
  `def:axial-gauge`, `thm:minimiser`(i), (ii), `def:support`, `def:step-setting`(iii).
* [WL], the proof of `lem:infinite-volume` (the change of units).
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

/-- Two statements about the scales `j ≤ k` and `j ≤ k'` agree when they agree at the common
scales and are vacuous at the others. -/
private theorem forall_le_congr {k k' : ℕ} {P : ∀ j, j ≤ k → Prop} {P' : ∀ j, j ≤ k' → Prop}
    (h : ∀ j hj hj', P j hj ↔ P' j hj') (hP : ∀ j hj, k' < j → P j hj)
    (hP' : ∀ j hj', k < j → P' j hj') : (∀ j hj, P j hj) ↔ ∀ j hj', P' j hj' := by
  refine ⟨fun H j hj' ↦ ?_, fun H j hj ↦ ?_⟩
  · by_cases hj : j ≤ k
    exacts [(h j hj hj').1 (H j hj), hP' j hj' (Nat.lt_of_not_ge hj)]
  · by_cases hj' : j ≤ k'
    exacts [(h j hj hj').2 (H j hj'), hP j hj (Nat.lt_of_not_ge hj')]

variable {G : GaugeGroup N} {S S' : Scales} {h : S.IsDilation S'} {e e' : ℕ} {he : e ≤ S.mT}
  {he' : e' ≤ S'.mT} {R R' : ℕ} {D : DomainSeq S e he R} {D' : DomainSeq S' e' he' R'}
  {W : Finset (Site S.size)} {W' : Finset (Site S'.size)}

/-! ### The regular fields -/

section Regular

/-- The plaquette condition of `𝔘_W(α)` at one scale is invariant. -/
private theorem plaq_cond_cast_iff (hD : D.IsDilation h D')
    (hW : W' = W.map (Site.castEquiv h.size_eq).toEmbedding) (α : ℝ) (U : SupportField G W)
    (j : ℕ) :
    (∀ p ∈ plaquettesIn (W' ∩ D'.Ω j),
        (plaqDev ((U.cast h.size_eq hW).extend 1) p : ℝ) ≤
          α * (S'.spacing 0 / S'.spacing j) ^ 2) ↔
      ∀ p ∈ plaquettesIn (W ∩ D.Ω j),
        (plaqDev (U.extend 1) p : ℝ) ≤ α * (S.spacing 0 / S.spacing j) ^ 2 := by
  subst hW
  rw [hD.Ω_eq, ← map_inter, h.spacing_div_spacing, SupportField.extend_one_cast]
  refine ⟨fun H p hp ↦ ?_, fun H p hp ↦ ?_⟩
  · obtain ⟨x, μ, ν⟩ := p
    have := H (x.cast h.size_eq, μ, ν) ((cast_mem_plaquettesIn_map_iff _).2 hp)
    rwa [plaqDev_cast_apply_cast] at this
  · obtain ⟨y, μ, ν⟩ := p
    obtain ⟨x, rfl⟩ := Site.cast_surjective h.size_eq y
    rw [plaqDev_cast_apply_cast]
    exact H _ ((cast_mem_plaquettesIn_map_iff _).1 hp)

/-- The current condition of `𝔘_W(α)` at one scale is invariant: `J` is of degree `-3` in the
spacing, as is `α a_j⁻³`. -/
private theorem current_cond_cast_iff (hD : D.IsDilation h D')
    (hW : W' = W.map (Site.castEquiv h.size_eq).toEmbedding) (hG : G.LieInput) (α : ℝ)
    (U : SupportField G W) (j : ℕ) :
    (∀ b ∈ innerBondsIn W', b ∈ bondsIn (D'.Ω j) →
        ‖current (S'.spacing 0 : ℂ) hG ((U.cast h.size_eq hW).extend 1).toConfig b.1 b.2‖ ≤
          α / S'.spacing j ^ 3) ↔
      ∀ b ∈ innerBondsIn W, b ∈ bondsIn (D.Ω j) →
        ‖current (S.spacing 0 : ℂ) hG (U.extend 1).toConfig b.1 b.2‖ ≤ α / S.spacing j ^ 3 := by
  have hfac := S.dilationFactor_pos S'
  have hcur (μ : Fin 4) (x : Site S.size) :
      ‖current (S'.spacing 0 : ℂ) hG ((U.extend 1).toConfig.cast h.size_eq) μ
          (x.cast h.size_eq)‖ ≤ α / S'.spacing j ^ 3 ↔
        ‖current (S.spacing 0 : ℂ) hG (U.extend 1).toConfig μ x‖ ≤ α / S.spacing j ^ 3 := by
    have hfac3 : (0 : ℝ) < S.dilationFactor S' ^ 3 := by positivity
    rw [current_cast, h.spacing_eq, h.spacing_eq, Complex.ofReal_mul, current_mul_spacing,
      Pi.smul_apply, Pi.smul_apply, norm_smul, norm_inv, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hfac.le, mul_pow, inv_mul_le_iff₀ hfac3, mul_div_assoc', ← div_div,
      mul_div_cancel_left₀ _ hfac3.ne']
  subst hW
  rw [hD.Ω_eq, SupportField.extend_one_cast, GField.toConfig_cast]
  refine ⟨fun H b hb hbj ↦ ?_, fun H b hb hbj ↦ ?_⟩
  · obtain ⟨μ, x⟩ := b
    have H' := H (μ, x.cast h.size_eq) ((cast_mem_innerBondsIn_map_iff _).2 hb)
      ((cast_mem_bondsIn_map_iff _).2 hbj)
    exact (hcur μ x).1 H'
  · obtain ⟨μ, y⟩ := b
    obtain ⟨x, rfl⟩ := Site.cast_surjective h.size_eq y
    exact (hcur μ x).2 (H (μ, x) ((cast_mem_innerBondsIn_map_iff _).1 hb)
      ((cast_mem_bondsIn_map_iff _).1 hbj))

/-- **`𝔘_W(α)` is invariant under the change of units** (Core, `def:regular-fields`(i),
`def:support`(i)): a field on `W` is regular iff its transport is, for two readings `S`, `S'` of
the same lattices and the transported sequence of domains. -/
theorem cast_mem_regularFields_iff (hD : D.IsDilation h D')
    (hW : W' = W.map (Site.castEquiv h.size_eq).toEmbedding) (hG : G.LieInput) (α : ℝ)
    (U : SupportField G W) :
    U.cast h.size_eq hW ∈ regularFields D' W' hG α ↔ U ∈ regularFields D W hG α := by
  refine and_congr ?_ ?_
  · refine forall_le_congr (P := fun j _ ↦ _) (P' := fun j _ ↦ _)
      (fun j _ _ ↦ plaq_cond_cast_iff hD hW α U j) (fun j _ hj ↦ ?_) (fun j _ hj ↦ ?_)
    · simp [hD.symm.Ω_eq_empty_of_lt hj]
    · simp [hD.Ω_eq_empty_of_lt hj]
  · refine forall_le_congr (P := fun j _ ↦ _) (P' := fun j _ ↦ _)
      (fun j _ _ ↦ current_cond_cast_iff hD hW hG α U j) (fun j _ hj ↦ ?_) (fun j _ hj ↦ ?_)
    · simp [hD.symm.Ω_eq_empty_of_lt hj]
    · simp [hD.Ω_eq_empty_of_lt hj]

end Regular

/-! ### The data and the minimal fields -/

section Minimal

variable [CompactSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r)

/-- The constraint of `𝔙_W(V)` at one scale `j ≤ k, k'` is invariant. -/
private theorem data_cond_cast_iff (hD : D.IsDilation h D')
    (hW : W' = W.map (Site.castEquiv h.size_eq).toEmbedding) (V : Data G S)
    (U : SupportField G W) {j : ℕ} (hj : j ≤ S.k) (hj' : j ≤ S'.k) :
    (∀ b ∈ D'.layerBonds j hj', (S'.cells j hj').centre b.2 ∈ W' →
        (S'.cells j hj').centre (b.2 + unit _ b.1) ∈ W' →
          fieldAverage S' hr j hj' ((U.cast h.size_eq hW).extend (V.cast h).background) b.1 b.2 =
            V.cast h j b.1 b.2) ↔
      ∀ b ∈ D.layerBonds j hj, (S.cells j hj).centre b.2 ∈ W →
        (S.cells j hj).centre (b.2 + unit _ b.1) ∈ W →
          fieldAverage S hr j hj (U.extend V.background) b.1 b.2 = V j b.1 b.2 := by
  rw [Data.background_cast, SupportField.extend_cast, h.fieldAverage_cast hr hj hj']
  subst hW
  refine ⟨fun H b hb h1 h2 ↦ ?_, fun H b hb h1 h2 ↦ ?_⟩
  · obtain ⟨μ, y⟩ := b
    have H' := H (μ, y.cast (h.cellNum_eq j)) ((hD.cast_mem_layerBonds_iff hj hj').2 hb)
    simp only [h.centre_cells_cast hj hj', h.centre_cells_cast_add_unit hj hj',
      Site.cast_mem_map_castEquiv, Data.cast_apply, GField.cast_apply_cast] at H'
    exact H' h1 h2
  · obtain ⟨μ, y'⟩ := b
    obtain ⟨y, rfl⟩ := Site.cast_surjective (h.cellNum_eq j) y'
    simp only [h.centre_cells_cast hj hj', h.centre_cells_cast_add_unit hj hj',
      Site.cast_mem_map_castEquiv] at h1 h2
    simp only [Data.cast_apply, GField.cast_apply_cast]
    exact H (μ, y) ((hD.cast_mem_layerBonds_iff hj hj').1 hb) h1 h2

/-- **`𝔙_W(V)` is invariant under the change of units** (Core, `def:regular-fields`(ii),
`def:support`(ii)): a field on `W` has the data `V` iff its transport has the transported
data. -/
theorem cast_mem_fieldsWithData_iff (hD : D.IsDilation h D')
    (hW : W' = W.map (Site.castEquiv h.size_eq).toEmbedding) (V : Data G S)
    (U : SupportField G W) :
    U.cast h.size_eq hW ∈ fieldsWithData hr D' W' (V.cast h) ↔ U ∈ fieldsWithData hr D W V :=
  forall_le_congr (P := fun j hj ↦ ∀ b ∈ D'.layerBonds j hj, _)
    (P' := fun j hj ↦ ∀ b ∈ D.layerBonds j hj, _)
    (fun _ hj' hj ↦ data_cond_cast_iff hr hD hW V U hj hj')
    (fun j hj hlt ↦ by
      rw [D'.layerBonds_eq_empty_of_Ω_eq_empty hj (hD.symm.Ω_eq_empty_of_lt hlt)]
      simp)
    (fun j hj hlt ↦ by
      rw [D.layerBonds_eq_empty_of_Ω_eq_empty hj (hD.Ω_eq_empty_of_lt hlt)]
      simp)

/-- The constraint set `𝔘_W(α) ∩ 𝔙_W(V)` is invariant under the change of units. -/
theorem cast_mem_constraintSet_iff (hD : D.IsDilation h D')
    (hW : W' = W.map (Site.castEquiv h.size_eq).toEmbedding) (hG : G.LieInput) (α : ℝ)
    (V : Data G S) (U : SupportField G W) :
    U.cast h.size_eq hW ∈ constraintSet hr D' W' hG α (V.cast h) ↔
      U ∈ constraintSet hr D W hG α V :=
  and_congr (cast_mem_regularFields_iff hD hW hG α U) (cast_mem_fieldsWithData_iff hr hD hW V U)

/-- **The minimal fields are invariant under the change of units** (Core, `def:minimal`(ii)):
the constraint sets correspond and the action `A_W` is invariant (`SupportField.action_cast`). -/
theorem isMinimal_cast_iff (hD : D.IsDilation h D')
    (hW : W' = W.map (Site.castEquiv h.size_eq).toEmbedding) (hG : G.LieInput) (ε₀ : ℝ)
    (V : Data G S) (U : SupportField G W) :
    IsMinimal hr D' W' hG ε₀ (V.cast h) (U.cast h.size_eq hW) ↔ IsMinimal hr D W hG ε₀ V U := by
  refine and_congr (cast_mem_constraintSet_iff hr hD hW hG ε₀ V U) ?_
  rw [isMinOn_iff, isMinOn_iff, ← (SupportField.castEquiv h.size_eq hW).forall_congr_right]
  simp only [SupportField.castEquiv_apply, cast_mem_constraintSet_iff hr hD hW,
    SupportField.action_cast]

/-- The plaquette condition of the regularity of the data at one scale `j ≤ k, k'` is
invariant. -/
private theorem dataPlaq_cond_cast_iff (hD : D.IsDilation h D')
    (hW : W' = W.map (Site.castEquiv h.size_eq).toEmbedding) (V : Data G S) (ε₁ : ℝ) {j : ℕ}
    (hj : j ≤ S.k) (hj' : j ≤ S'.k) :
    (∀ p ∈ D'.layerPlaquettes j hj', DomainSeq.plaqCornerSites j hj' p ⊆ W' →
        (plaqDev (dataPlaqField hr D' (V.cast h) j hj') p : ℝ) ≤ ε₁) ↔
      ∀ p ∈ D.layerPlaquettes j hj, DomainSeq.plaqCornerSites j hj p ⊆ W →
        (plaqDev (dataPlaqField hr D V j hj) p : ℝ) ≤ ε₁ := by
  rw [hD.dataPlaqField_cast hr V hj hj']
  subst hW
  refine ⟨fun H p hp hpW ↦ ?_, fun H p hp hpW ↦ ?_⟩
  · obtain ⟨y, μ, ν⟩ := p
    have H' := H (y.cast (h.cellNum_eq j), μ, ν) ((hD.cast_mem_layerPlaquettes_iff hj hj').2 hp)
    rw [h.plaqCornerSites_cast hj hj', map_subset_map, plaqDev_cast_apply_cast] at H'
    exact H' hpW
  · obtain ⟨y', μ, ν⟩ := p
    obtain ⟨y, rfl⟩ := Site.cast_surjective (h.cellNum_eq j) y'
    rw [h.plaqCornerSites_cast hj hj', map_subset_map] at hpW
    rw [plaqDev_cast_apply_cast]
    exact H _ ((hD.cast_mem_layerPlaquettes_iff hj hj').1 hp) hpW

/-- **The regularity of the data is invariant under the change of units** (Core,
`def:regular-data`, `def:support`(ii)): the data are regular on `W` with the constant `ε₁` iff the
transported data are regular on the transported support. -/
theorem isRegularData_cast_iff (hD : D.IsDilation h D')
    (hW : W' = W.map (Site.castEquiv h.size_eq).toEmbedding) (V : Data G S) (ε₁ : ℝ) :
    IsRegularData hr D' W' (V.cast h) ε₁ ↔ IsRegularData hr D W V ε₁ :=
  forall_le_congr (P := fun j hj ↦ ∀ p ∈ D'.layerPlaquettes j hj, _)
    (P' := fun j hj ↦ ∀ p ∈ D.layerPlaquettes j hj, _)
    (fun _ hj' hj ↦ dataPlaq_cond_cast_iff hr hD hW V ε₁ hj hj')
    (fun j hj hlt ↦ by
      rw [D'.layerPlaquettes_eq_empty_of_Ω_eq_empty hj (hD.symm.Ω_eq_empty_of_lt hlt)]
      simp)
    (fun j hj hlt ↦ by
      rw [D.layerPlaquettes_eq_empty_of_Ω_eq_empty hj (hD.Ω_eq_empty_of_lt hlt)]
      simp)

end Minimal

/-! ### The transports and the axial gauge -/

namespace TransportRule

/-- **The rule `𝔱'` of `S'` is the rule `𝔱` of `S` read in the units of `S'`** (Core,
`def:transports`): at every order `n < k, k'` the transport of the transported field from the
centre of the block of the transported point is the transport of the field.  The Core's rules
`ax` and `m` (`TransportRule.ax`, `TransportRule.mean`) are built from the lattices only, and each
is related to itself on two readings (`TransportRule.isDilation_mean`). -/
structure IsDilation {S S' : Scales} (h : S.IsDilation S') (𝔱 : TransportRule G S)
    (𝔱' : TransportRule G S') : Prop where
  /-- The transports of the transported fields are the transports. -/
  transport_cast : ∀ n (hn : n + 1 ≤ S.k) (hn' : n + 1 ≤ S'.k) (V : GField G (S.cellNum n))
    (z : Site (S.cellNum n)),
    𝔱'.transport n hn' (V.cast (h.cellNum_eq n)) (z.cast (h.cellNum_eq n)) = 𝔱.transport n hn V z

variable [CompactSpace G.carrier] {r : ℝ} {𝔱 : TransportRule G S} {𝔱' : TransportRule G S'}

/-- **The transports of the averages along the chains are invariant** (Core, `def:axial-gauge`):
the step `n < k, k'` of the chain of a transported fine site, for the transported field, is the
step of the chain of the site. -/
theorem IsDilation.chainStep_cast (h𝔱 : 𝔱.IsDilation h 𝔱') (hr : G.IsLogRadius r)
    (F : GField G S.size) {n : ℕ} (hn : n + 1 ≤ S.k) (hn' : n + 1 ≤ S'.k) (x : Site S.size) :
    𝔱'.chainStep hr (F.cast h.size_eq) n (x.cast h.size_eq) = 𝔱.chainStep hr F n x := by
  rw [chainStep_of_lt _ _ hn', chainStep_of_lt _ _ hn, h.fieldAverage_cast hr (by omega) (by omega)]
  exact (congrArg _ (h.cubeOf_cells_cast (by omega) (by omega) x)).trans
    (h𝔱.transport_cast n hn hn' _ _)

end TransportRule

namespace DomainSeq.IsDilation

variable [CompactSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r) {𝔱 : TransportRule G S}
  {𝔱' : TransportRule G S'}

/-- **The axial gauge is invariant under the change of units** (Core, `def:axial-gauge`): a fine
field is in the axial gauge of `𝔱` iff its transport is in the axial gauge of `𝔱'`. -/
theorem isAxialGauge_cast_iff (hD : D.IsDilation h D') (h𝔱 : 𝔱.IsDilation h 𝔱')
    (F : GField G S.size) :
    D'.IsAxialGauge 𝔱' hr (F.cast h.size_eq) ↔ D.IsAxialGauge 𝔱 hr F := by
  rw [isAxialGauge_iff, isAxialGauge_iff, Site.forall_cast h.size_eq]
  refine forall_congr' fun x ↦ ?_
  rw [hD.sc_cast]
  refine forall₂_congr fun n hn ↦ ?_
  have hn' : n < D'.toDomSeq.sc (x.cast h.size_eq) := by rwa [hD.sc_cast]
  rw [h𝔱.chainStep_cast hr F (D.lt_k_of_lt_sc hn) (D'.lt_k_of_lt_sc hn')]

/-- **The axial gauge of a field on a support is invariant under the change of units** (Core,
`def:axial-gauge` on a support): the field, continued by the datum `V₀`, is in the axial gauge
iff its transport, continued by the transported datum, is. -/
theorem isAxialGaugeOn_cast_iff (hD : D.IsDilation h D') (h𝔱 : 𝔱.IsDilation h 𝔱')
    (hW : W' = W.map (Site.castEquiv h.size_eq).toEmbedding) (V : Data G S)
    (U : SupportField G W) :
    D'.IsAxialGaugeOn W' 𝔱' hr (V.cast h) (U.cast h.size_eq hW) ↔ D.IsAxialGaugeOn W 𝔱 hr V U := by
  rw [IsAxialGaugeOn, IsAxialGaugeOn, Data.background_cast, SupportField.extend_cast]
  exact hD.isAxialGauge_cast_iff hr h𝔱 _

end DomainSeq.IsDilation

/-! ### The minimiser -/

section Minimiser

variable [CompactSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r) {𝔱 : TransportRule G S}
  {𝔱' : TransportRule G S'}

/-- **The minimiser is defined in one reading iff in the other** (`IsAxialMinimiserDefined`). -/
theorem isAxialMinimiserDefined_cast_iff (hD : D.IsDilation h D') (h𝔱 : 𝔱.IsDilation h 𝔱')
    (hW : W' = W.map (Site.castEquiv h.size_eq).toEmbedding) (hG : G.LieInput) (a₀v a₁v : ℝ)
    (V : Data G S) :
    IsAxialMinimiserDefined hr D' W' hG 𝔱' a₀v a₁v (V.cast h) ↔
      IsAxialMinimiserDefined hr D W hG 𝔱 a₀v a₁v V := by
  refine and_congr (isRegularData_cast_iff hr hD hW V a₁v) ?_
  rw [← (SupportField.castEquiv h.size_eq hW).exists_congr_right]
  simp only [SupportField.castEquiv_apply, isMinimal_cast_iff hr hD hW,
    hD.isAxialGaugeOn_cast_iff hr h𝔱 hW]

/-- **The minimiser of the transported data is the transported minimiser** (Core,
`thm:minimiser`(i), (ii) with `lem:axial-representative`, in two readings `S`, `S'` of the same
lattices; [WL], the proof of `lem:infinite-volume`, the change of units): for the transported
sequence of domains, support and rule, the minimal field in the axial gauge of the transported
data is the transport of the minimal field in the axial gauge of the data. The hypotheses give
uniqueness in the second reading (`eq_axialMinimiser`). Off regular data both minimisers are
the junk value `1`. -/
theorem axialMinimiser_cast [NeZero R'] (hD : D.IsDilation h D') (h𝔱 : 𝔱.IsDilation h 𝔱')
    (hW : W' = W.map (Site.castEquiv h.size_eq).toEmbedding) (hG : G.LieInput) {a₀v a₁v B₃ : ℝ}
    (hRM : 2 * S'.L ≤ R' * S'.L ^ e') (hWL : D'.ContainsLayerBlocks W')
    (hWΩ : D'.ContainsΩOneBonds W') (H : MinimalOrbit hr D' W' hG a₀v a₁v B₃) (ha₁ : 0 ≤ a₁v)
    (V : Data G S) :
    axialMinimiser hr D' W' hG 𝔱' a₀v a₁v (V.cast h) =
      (axialMinimiser hr D W hG 𝔱 a₀v a₁v V).cast h.size_eq hW := by
  by_cases hV : IsAxialMinimiserDefined hr D W hG 𝔱 a₀v a₁v V
  · obtain ⟨hmin, hax⟩ := axialMinimiser_spec hV.1 hV.2
    exact (eq_axialMinimiser hRM hWL hWΩ H ha₁ ((isRegularData_cast_iff hr hD hW V a₁v).2 hV.1)
      ((isMinimal_cast_iff hr hD hW hG a₀v V _).2 hmin)
      ((hD.isAxialGaugeOn_cast_iff hr h𝔱 hW V _).2 hax)).symm
  · rw [axialMinimiser_of_not hV, axialMinimiser_of_not
      (mt (isAxialMinimiserDefined_cast_iff hr hD h𝔱 hW hG a₀v a₁v V).1 hV),
      SupportField.cast_one]

/-- **The minimiser of the transported data is the transported minimiser**
(`axialMinimiser_cast`) under `DomainSeq.MinimiserUniquenessHyp` in the second reading. -/
theorem DomainSeq.MinimiserUniquenessHyp.axialMinimiser_cast [NeZero N] [NeZero R']
    {a₀v a₁v B₃ : ℝ} {hG : G.LieInput} (H : D'.MinimiserUniquenessHyp hr W' hG a₀v a₁v B₃)
    (hD : D.IsDilation h D') (h𝔱 : 𝔱.IsDilation h 𝔱')
    (hW : W' = W.map (Site.castEquiv h.size_eq).toEmbedding) (V : Data G S) :
    axialMinimiser hr D' W' hG 𝔱' a₀v a₁v (V.cast h) =
      (axialMinimiser hr D W hG 𝔱 a₀v a₁v V).cast h.size_eq hW :=
  WilsonLoop.axialMinimiser_cast hr hD h𝔱 hW hG H.two_mul_L_le H.containsLayerBlocks
    H.containsΩOneBonds H.minimalOrbit H.a₁v_nonneg V

/-- **The configuration `U_{n+1}` about which a step expands is the same field in the two
readings** (Core, `def:step-setting`(iii)): the minimiser continued by the datum `V₀`
(`stepBackgroundField`) of the transported data is the transported field. -/
theorem stepBackgroundField_cast [NeZero R'] (hD : D.IsDilation h D') (h𝔱 : 𝔱.IsDilation h 𝔱')
    (hW : W' = W.map (Site.castEquiv h.size_eq).toEmbedding) (hG : G.LieInput) {a₀v a₁v B₃ : ℝ}
    (hRM : 2 * S'.L ≤ R' * S'.L ^ e') (hWL : D'.ContainsLayerBlocks W')
    (hWΩ : D'.ContainsΩOneBonds W') (H : MinimalOrbit hr D' W' hG a₀v a₁v B₃) (ha₁ : 0 ≤ a₁v)
    (V : Data G S) :
    stepBackgroundField hr D' W' hG 𝔱' a₀v a₁v (V.cast h) =
      (stepBackgroundField hr D W hG 𝔱 a₀v a₁v V).cast h.size_eq := by
  rw [stepBackgroundField, stepBackgroundField, axialMinimiser_cast hr hD h𝔱 hW hG hRM hWL hWΩ H
    ha₁, Data.background_cast, SupportField.extend_cast]

/-- **The configuration `U_{n+1}` is the same field in the two readings**
(`stepBackgroundField_cast`) under `DomainSeq.MinimiserUniquenessHyp` in the second reading. -/
theorem DomainSeq.MinimiserUniquenessHyp.stepBackgroundField_cast [NeZero N] [NeZero R']
    {a₀v a₁v B₃ : ℝ} {hG : G.LieInput} (H : D'.MinimiserUniquenessHyp hr W' hG a₀v a₁v B₃)
    (hD : D.IsDilation h D') (h𝔱 : 𝔱.IsDilation h 𝔱')
    (hW : W' = W.map (Site.castEquiv h.size_eq).toEmbedding) (V : Data G S) :
    stepBackgroundField hr D' W' hG 𝔱' a₀v a₁v (V.cast h) =
      (stepBackgroundField hr D W hG 𝔱 a₀v a₁v V).cast h.size_eq :=
  WilsonLoop.stepBackgroundField_cast hr hD h𝔱 hW hG H.two_mul_L_le H.containsLayerBlocks
    H.containsΩOneBonds H.minimalOrbit H.a₁v_nonneg V

end Minimiser

end WilsonLoop

end CoreLean
