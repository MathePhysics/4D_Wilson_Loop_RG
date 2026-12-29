module

public import CoreLean.WilsonLoop.Core.AverageLatticeSymm
public import CoreLean.WilsonLoop.Core.CurrentLatticeSymm
public import CoreLean.WilsonLoop.Core.StepBackgroundCovariance

/-!
# The minimiser of the torus sequence under the symmetries of the lattice

The torus sequence of the order `p` (`DomainSeq.torus`, `Ω_0 = ⋯ = Ω_p = 𝕋`, `Ω_j = ∅` after
`p`) has the single layer `Γ_p = T^{(p)}`, and its variational problem is symmetric under the
isometries of the torus which preserve `T^{(p)}` (Core, the proof of `prop:polarisation`(ii): "by
`lem:average`(iv) for the averages of all orders, `rU_j(e^{iB})` has the data `e^{irB}`; it is
minimal for them, the action and the sets `𝔘(ε₀)` of the sequence, all of whose domains are the
torus, being invariant under `r`; so it is in the orbit of `U_j(e^{irB})` under `𝒢_𝐁`, by
`thm:minimiser`(ii) and the remark after it").  For a symmetry `g` of `T^{(p)}`, lifted to the fine
lattice as `ĝ = (S.cells p).liftSymm g`, and data `V'` with `V'_p = gV_p`:

* the action is invariant (`SupportField.action_restrict_univ_pullback`, [WL]
  `lem:lattice-invariance`), and so is `𝔘(α)`
  (`DomainSeq.restrict_univ_pullback_mem_torus_regularFields`: the plaquettes,
  `LatticeSymm.plaqDev_pullback_le`, and the current, `LatticeSymm.norm_current_pullback`);
* `M^p(ĝU) = gM^p(U)` (`fieldAverage_pullback`, `lem:average`(iv)), so `ĝ` maps the constraint set
  of `V` into that of `V'`, and the minimal fields of `V` to those of `V'`
  (`DomainSeq.isMinimal_restrict_univ_pullback_torus`); the regularity of the data is invariant
  (`DomainSeq.torus_isRegularData_pullback`);
* by the uniqueness of the minimal orbit (`MinimalOrbit`), the minimal configuration of `V'` in
  the axial gauge is `(ĝU)^u` for some `u ∈ 𝒢_𝐁`, `U` that of `V`
  (`DomainSeq.torus_stepBackgroundField_pullback`).  Off the regular data both are the junk value
  `1`.  The rule of the axial gauge is not symmetric, which is why `u` is needed.

## Main statements

* `CoreLean.WilsonLoop.DomainSeq.mem_torus_layerBonds`, `DomainSeq.mem_torus_layerPlaquettes`: the
  layers of the torus sequence.
* `CoreLean.WilsonLoop.DomainSeq.torus_mem_fieldsWithData_univ_iff`,
  `DomainSeq.torus_isRegularData_univ_iff`: the constraints and the regularity of the data of the
  torus sequence read the layer `p` only; `DomainSeq.eventually_isRegularData_torus_ofLayer`: so
  data regular with `ε₀ < ε` stay regular with `ε` along continuous families.
* `CoreLean.WilsonLoop.DomainSeq.torus_stepBackgroundField_pullback`: `U(V') = (ĝU(V))^u` with
  `u ∈ 𝒢_𝐁`.

## Implementation notes

* **The group.**  The statements do not assume the group connected; the Core's group is compact and
  connected (`sec:group`).  Where `thm:minimiser` enters, it is the hypothesis `MinimalOrbit`, which
  `exists_isMinimalOrbit` proves for a connected group.

## References

* Core `prop:polarisation`(ii) and its proof, `thm:minimiser`(ii), `lem:axial-representative`,
  `lem:average`(iv), `lem:problem-covariance`, `def:regular-fields`, `def:regular-data`,
  `def:grid-maps`(iii); [WL] `lem:lattice-invariance`.
-/

@[expose] public section

open Finset hiding restrict

open scoped Topology

noncomputable section

namespace CoreLean.WilsonLoop

open SupportField (restrict)

variable {N : ℕ}

/-! ### Fields of the whole lattice -/

namespace SupportField

variable {n : ℕ} [NeZero n] {G : GaugeGroup N}

/-- The restriction of the gauge transform of a gauge field is the gauge transform of its
restriction. -/
theorem restrict_gauge (D : Finset (Site n)) (V : GField G n) (u : Site n → G.carrier) :
    restrict D (V.gauge u) = (restrict D V).gauge u :=
  rfl

/-- **The action of the whole lattice is invariant under the symmetries of the lattice** ([WL]
`lem:lattice-invariance`; `LatticeSymm.action_pullback`). -/
theorem action_restrict_univ_pullback (h : LatticeSymm n) (V : GField G n) :
    (restrict univ (h.pullback V)).action = (restrict univ V).action := by
  rw [action_univ, action_univ, LatticeSymm.action_pullback]

end SupportField

/-! ### The torus sequence -/

namespace DomainSeq

variable {G : GaugeGroup N} {r : ℝ} {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} {p : ℕ}
  {hp : p ≤ S.k}

/-- **The bonds of the layers of the torus sequence**: the layer `Γ_p = T^{(p)}` has all the bonds
of `T^{(p)}`, the other layers none. -/
theorem mem_torus_layerBonds {j : ℕ} {hj : j ≤ S.k} {b : Fin 4 × Site (S.cellNum j)} :
    b ∈ (torus S e he R p hp).layerBonds j hj ↔ j = p := by
  simp only [mem_layerBonds, torus_Ω]
  split_ifs <;> simp <;> omega

/-- **The plaquettes of the data of the torus sequence**: the positive plaquettes of
`T^{(p)}`. -/
theorem mem_torus_layerPlaquettes {j : ℕ} {hj : j ≤ S.k}
    {q : Site (S.cellNum j) × Fin 4 × Fin 4} :
    q ∈ (torus S e he R p hp).layerPlaquettes j hj ↔ j = p ∧ q.2.1 < q.2.2 := by
  rw [mem_layerPlaquettes]
  rcases lt_trichotomy j p with hjp | rfl | hjp
  · simp only [hjp.ne, false_and, iff_false, not_and]
    rw [torus_Ω_of_le (Nat.succ_le_of_lt hjp)]
    exact fun _ ⟨x, hx, _⟩ hno ↦ hno x hx (mem_univ _)
  · rw [torus_Ω_of_le le_rfl, torus_Ω_of_lt (Nat.lt_succ_self j)]
    simp [plaqCornerSites]
  · simp only [hjp.ne', false_and, iff_false, not_and]
    rw [torus_Ω_of_lt hjp]
    exact fun _ ⟨x, _, hx⟩ ↦ absurd hx (notMem_empty x)

/-- **`𝔘(α)` of the torus sequence is invariant under the symmetries of the fine lattice** (Core,
the proof of `prop:polarisation`(ii): "the sets `𝔘(ε₀)` of the sequence, all of whose domains are
the torus, being invariant under `r`"): the plaquettes are carried to plaquettes
(`LatticeSymm.plaqDev_pullback_le`) and the norm of the current to that at the image bond
(`LatticeSymm.norm_current_pullback`), and the domains are `𝕋` or `∅`. -/
theorem restrict_univ_pullback_mem_torus_regularFields [NeZero N] {hG : G.LieInput} {α : ℝ}
    (k : LatticeSymm S.size) {V : GField G S.size}
    (hV : restrict univ V ∈ regularFields (torus S e he R p hp) univ hG α) :
    restrict univ (k.pullback V) ∈ regularFields (torus S e he R p hp) univ hG α := by
  obtain ⟨h₁, h₂⟩ := hV
  simp only [SupportField.extend_restrict_univ] at h₁ h₂
  refine ⟨fun j hj q hq ↦ ?_, fun j hj b _ hbj ↦ ?_⟩ <;>
    simp only [SupportField.extend_restrict_univ] <;> by_cases hjp : j ≤ p
  · refine k.plaqDev_pullback_le (fun q' hq' ↦ h₁ j hj q' ?_) (mem_plaquettesIn.1 hq).1
    rw [torus_Ω_of_le hjp, inter_univ]
    exact mem_plaquettesIn.2 ⟨hq', subset_univ _⟩
  · rw [torus_Ω_of_lt (not_le.1 hjp), inter_empty] at hq
    exact absurd ((mem_plaquettesIn.1 hq).2 (mem_plaqCorners_self _ _ _)) (notMem_empty _)
  · rw [k.norm_current_pullback]
    refine h₂ j hj _ (mem_innerBondsIn.2 fun _ _ ↦ ⟨subset_univ _, subset_univ _⟩) ?_
    rw [torus_Ω_of_le hjp, bondsIn_univ]
    exact mem_univ _
  · rw [torus_Ω_of_lt (not_le.1 hjp)] at hbj
    exact absurd (mem_bondsIn.1 hbj).1 (notMem_empty _)

variable [CompactSpace G.carrier] (hr : G.IsLogRadius r)

/-- **The constraints of the torus sequence on the whole torus** (Core `def:regular-fields`(ii)):
`U ∈ 𝔙(V)` iff `M^p(U) = V_p`, the single layer being `Γ_p = T^{(p)}`. -/
theorem torus_mem_fieldsWithData_univ_iff {V : Data G S} {U : SupportField G univ} :
    U ∈ fieldsWithData hr (torus S e he R p hp) univ V ↔
      fieldAverage S hr p hp (U.extend V.background) = V p := by
  refine ⟨fun h ↦ funext fun μ ↦ funext fun y ↦
    h p hp (μ, y) (mem_torus_layerBonds.2 rfl) (mem_univ _) (mem_univ _), ?_⟩
  rintro h j hj b hb - -
  obtain rfl := mem_torus_layerBonds.1 hb
  rw [h]

/-- **The regular data of the torus sequence on the whole torus** (Core `def:regular-data`): the
data are regular with the constant `ε` iff the positive plaquettes of `V_p` satisfy
`|V_p(∂p') - 1| ≤ ε`; on `Γ_p` the data of the plaquettes are `V_p`, `Ω_p` being the torus. -/
theorem torus_isRegularData_univ_iff {V : Data G S} {ε : ℝ} :
    IsRegularData hr (torus S e he R p hp) univ V ε ↔
      ∀ q : Site (S.cellNum p) × Fin 4 × Fin 4, q.2.1 < q.2.2 → (plaqDev (V p) q : ℝ) ≤ ε := by
  have hdata : ∀ q, plaqDev (dataPlaqField hr (torus S e he R p hp) V p hp) q = plaqDev (V p) q :=
    fun q ↦ plaqDev_dataPlaqField_of_subset hr _ V hp (by
      rw [torus_Ω_of_le le_rfl]
      exact subset_univ _)
  refine ⟨fun h q hq ↦ ?_, fun h j hj q hq _ ↦ ?_⟩
  · rw [← hdata]
    exact h p hp q (mem_torus_layerPlaquettes.2 ⟨rfl, hq⟩) (subset_univ _)
  · obtain ⟨rfl, hq'⟩ := mem_torus_layerPlaquettes.1 hq
    rw [hdata]
    exact h q hq'

/-- **Along a continuous family, data regular on a torus stay regular with a larger constant**
(Core `def:regular-data`): on the torus sequence of the order `p` the regularity of the data of the
layer `p` reads the plaquettes of the layer (`torus_isRegularData_univ_iff`), which are continuous
in the field (`continuous_plaqDev`); so if the data `W(p₀)` are regular with the constant
`ε₀ < ε`, then the data `W(q)` are regular with the constant `ε` for `q` near `p₀`. -/
theorem eventually_isRegularData_torus_ofLayer {E : Type*} [TopologicalSpace E]
    {W : E → GField G (S.cellNum p)} {p₀ : E} (hW : ContinuousAt W p₀) {ε₀ ε : ℝ}
    (h₀ : IsRegularData hr (torus S e he R p hp) univ (Data.ofLayer p (W p₀)) ε₀) (hε : ε₀ < ε) :
    ∀ᶠ q in 𝓝 p₀, IsRegularData hr (torus S e he R p hp) univ (Data.ofLayer p (W q)) ε := by
  rw [torus_isRegularData_univ_iff, Data.ofLayer_same] at h₀
  simp only [torus_isRegularData_univ_iff, Data.ofLayer_same]
  refine Filter.eventually_all.2 fun x ↦ ?_
  by_cases hx : x.2.1 < x.2.2
  · have hc : ContinuousAt (fun q ↦ (plaqDev (W q) x : ℝ)) p₀ :=
      (NNReal.continuous_coe.comp (continuous_plaqDev x)).continuousAt.comp hW
    exact (hc.eventually (gt_mem_nhds ((h₀ x hx).trans_lt hε))).mono fun _ h _ ↦ h.le
  · exact .of_forall fun _ h ↦ absurd h hx

/-- **The regularity of the data of the torus sequence is invariant under the symmetries of
`T^{(p)}`** (Core `def:regular-data`, the proof of `prop:polarisation`(ii)): if `V'_p = gV_p`, then
`V'` is regular with the constant `ε` when `V` is (`LatticeSymm.plaqDev_pullback_le`). -/
theorem torus_isRegularData_pullback (g : LatticeSymm (S.cellNum p)) {V V' : Data G S}
    (hV : V' p = g.pullback (V p)) {ε : ℝ}
    (h : IsRegularData hr (torus S e he R p hp) univ V ε) :
    IsRegularData hr (torus S e he R p hp) univ V' ε := by
  rw [torus_isRegularData_univ_iff] at h ⊢
  intro q hq
  rw [hV]
  exact g.plaqDev_pullback_le h hq

/-- **The symmetries of `T^{(p)}` map the constraint sets of the torus sequence into each other**
(Core, the proof of `prop:polarisation`(ii), `lem:average`(iv)): if `V'_p = gV_p`, then for a field
`U` of `𝔘(α) ∩ 𝔙(V)` on the torus, `ĝU` lies in `𝔘(α) ∩ 𝔙(V')`, `ĝ` being the lift of `g` to the
fine lattice: `M^p(ĝU) = gM^p(U) = gV_p` (`fieldAverage_pullback`). -/
theorem restrict_univ_pullback_mem_torus_constraintSet [NeZero N] {hG : G.LieInput} {α : ℝ}
    (g : LatticeSymm (S.cellNum p)) {V V' : Data G S} (hV : V' p = g.pullback (V p))
    {F : GField G S.size}
    (hF : restrict univ F ∈ constraintSet hr (torus S e he R p hp) univ hG α V) :
    restrict univ (((S.cells p hp).liftSymm g).pullback F) ∈
      constraintSet hr (torus S e he R p hp) univ hG α V' := by
  refine ⟨restrict_univ_pullback_mem_torus_regularFields _ hF.1, ?_⟩
  have h := (torus_mem_fieldsWithData_univ_iff hr).1 hF.2
  rw [SupportField.extend_restrict_univ] at h
  rw [torus_mem_fieldsWithData_univ_iff, SupportField.extend_restrict_univ, fieldAverage_pullback,
    h, hV]

/-- **The symmetries of `T^{(p)}` map the minimal fields of the torus sequence to minimal fields**
(Core, the proof of `prop:polarisation`(ii)): if `V'_p = gV_p` and `U` is minimal in
`𝔘(α) ∩ 𝔙(V)` on the torus, then `ĝU` is minimal in `𝔘(α) ∩ 𝔙(V')`.  The inverse `ĝ⁻¹` maps the
constraint set of `V'` into that of `V`, and the action is invariant. -/
theorem isMinimal_restrict_univ_pullback_torus [NeZero N] {hG : G.LieInput} {α : ℝ}
    (g : LatticeSymm (S.cellNum p)) {V V' : Data G S} (hV : V' p = g.pullback (V p))
    {F : GField G S.size}
    (hF : IsMinimal hr (torus S e he R p hp) univ hG α V (restrict univ F)) :
    IsMinimal hr (torus S e he R p hp) univ hG α V'
      (restrict univ (((S.cells p hp).liftSymm g).pullback F)) := by
  have hV' : V p = g⁻¹.pullback (V' p) := by
    rw [hV, ← LatticeSymm.pullback_mul, mul_inv_cancel, LatticeSymm.pullback_one]
  refine ⟨restrict_univ_pullback_mem_torus_constraintSet hr g hV hF.1, fun U hU ↦ ?_⟩
  have hU' := restrict_univ_pullback_mem_torus_constraintSet hr g⁻¹ hV'
    (F := U.extend 1) (by rwa [SupportField.restrict_extend])
  have key := hF.2 hU'
  simp only [Set.mem_ofPred_eq, SupportField.action_restrict_univ_pullback,
    SupportField.restrict_extend] at key ⊢
  exact key

variable [NeZero N] [NeZero R] {hG : G.LieInput} {𝔱 : TransportRule G S} {a₀v a₁v B₃ : ℝ}

/-- **The minimal configuration of the torus sequence is covariant under the symmetries of
`T^{(p)}`, up to `𝒢_𝐁`** (Core, the proof of `prop:polarisation`(ii), with `thm:minimiser`(ii),
`lem:axial-representative` and the remark after `thm:minimiser`): if `V'_p = gV_p`, then the
minimal configuration `U(V')` in the axial gauge (`stepBackgroundField`) is `(ĝU(V))^u` for some
`u ∈ 𝒢_𝐁`, `ĝ` being the lift of `g` to the fine lattice, under the hypotheses of `thm:minimiser`
on the torus.  At data regular with the constant `a^v_1`, `ĝU(V)` is minimal for `V'`
(`isMinimal_restrict_univ_pullback_torus`) and so in the orbit of `U(V')` (`MinimalOrbit`); off
them both sides are the junk value `1` (`torus_isRegularData_pullback`), with `u = 1`. -/
theorem torus_stepBackgroundField_pullback
    (hRM : 2 * S.L ≤ R * S.L ^ e) (H : MinimalOrbit hr (torus S e he R p hp) univ hG a₀v a₁v B₃)
    (ha₁ : 0 ≤ a₁v) (g : LatticeSymm (S.cellNum p)) {V V' : Data G S}
    (hV : V' p = g.pullback (V p)) :
    ∃ u ∈ (torus S e he R p hp).detGauges G,
      stepBackgroundField hr (torus S e he R p hp) univ hG 𝔱 a₀v a₁v V' =
        (((S.cells p hp).liftSymm g).pullback
          (stepBackgroundField hr (torus S e he R p hp) univ hG 𝔱 a₀v a₁v V)).gauge u := by
  have hV' : V p = g⁻¹.pullback (V' p) := by
    rw [hV, ← LatticeSymm.pullback_mul, mul_inv_cancel, LatticeSymm.pullback_one]
  by_cases hreg : IsRegularData hr (torus S e he R p hp) univ V a₁v
  · have hreg' := torus_isRegularData_pullback hr g hV hreg
    have hmin := (axialMinimiser_isMinimal_isAxialGaugeOn (𝔱 := 𝔱) hRM
      (torus S e he R p hp).containsLayerBlocks_univ (torus S e he R p hp).containsΩOneBonds_univ
      H ha₁ hreg).1
    have hmin' := (axialMinimiser_isMinimal_isAxialGaugeOn (𝔱 := 𝔱) hRM
      (torus S e he R p hp).containsLayerBlocks_univ (torus S e he R p hp).containsΩOneBonds_univ
      H ha₁ hreg').1
    rw [← SupportField.restrict_extend V.background (axialMinimiser _ _ _ _ _ _ _ V)] at hmin
    obtain ⟨u, hu, hU⟩ := mem_orbit_detGauges_iff.1 (H.isMinimal_orbit V' a₁v ha₁ le_rfl hreg' _ _
      (isMinimal_restrict_univ_pullback_torus hr g hV hmin) hmin')
    have e : ∀ X B : GField G S.size, ((restrict univ X).gauge ⇑u).extend B = X.gauge ⇑u :=
      fun X B ↦ by rw [← SupportField.restrict_gauge, SupportField.extend_restrict_univ]
    exact ⟨u, hu, (congrArg (SupportField.extend V'.background) hU).trans (e _ _)⟩
  · have hreg' : ¬IsRegularData hr (torus S e he R p hp) univ V' a₁v :=
      fun h ↦ hreg (torus_isRegularData_pullback hr g⁻¹ hV' h)
    refine ⟨1, Subgroup.one_mem _, ?_⟩
    have h₁ : ∀ B : GField G S.size, (1 : SupportField G univ).extend B = 1 := fun B ↦ by
      rw [← SupportField.extend_restrict_univ 1 B]
      rfl
    rw [stepBackgroundField, stepBackgroundField, axialMinimiser_of_not_isRegularData hreg,
      axialMinimiser_of_not_isRegularData hreg', h₁, h₁, LatticeSymm.pullback_trivial]
    exact (GField.gauge_one _).symm

end DomainSeq

end CoreLean.WilsonLoop
