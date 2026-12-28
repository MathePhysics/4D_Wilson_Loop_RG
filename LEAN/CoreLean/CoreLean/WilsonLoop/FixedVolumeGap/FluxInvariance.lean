module

public import CoreLean.WilsonLoop.FixedVolumeGap.Flux

/-!
# The flux classes do not depend on the lift, and are gauge invariant

[FV] §4 (upstream's `drafts/FINITE_VOLUME_MASS_GAP.tex`, fv:226): "Changing the bond lifts adds a
coboundary to `z`.  Since vertex gauges act on plaquettes by conjugation, `j = dz` is gauge
invariant and independent of these choices."  This file proves the corresponding statements for
the flux classes of `UniversalCover.fluxClasses`.

Two lifts `Ũ`, `Ũ'` of a field differ by a `Γ`-valued `1`-cochain `a`, `Ũ' = Ũ · ι(a)`
(`IsLift.exists_eq_twist`), and the plaquettes of `Ũ · ι(a)` are those of `Ũ` times `ι(da)`
(`plaq_twist`), as `Γ` is central.  So `w` is a flux cocycle for `Ũ` exactly when `w + da` is one
for `Ũ · ι(a)` (`isFluxCocycle_twist_iff`), and the periods of `da` vanish: the flux classes are
read from any one lift (`fluxClasses_eq_of_isLift`).  A gauge transformation conjugates the
plaquettes (`TorusField.plaq_gauge`), which preserves the marks (the plaquette weight is a class
function) and the sheet `V_δ` (`mul_mul_inv_mem_sheet_iff`); lifting it to the cover, the flux
cocycles of a gauge transform are those of the field (`IsFluxCocycle.gauge`), and the flux classes
are gauge invariant (`fluxClasses_gauge`).

## Main definitions

* `CoreLean.GaugeGroup.UniversalCover.twist Ũ a`: the lift `Ũ · ι(a)`.

## Main statements

* `CoreLean.GaugeGroup.UniversalCover.exists_isLift`: every field has a lift.
* `CoreLean.GaugeGroup.UniversalCover.IsLift.exists_eq_twist`: two lifts differ by a twist.
* `CoreLean.GaugeGroup.UniversalCover.isFluxCocycle_twist_iff`: twisting the lift by `a` changes
  the flux cocycles by `da`.
* `CoreLean.GaugeGroup.UniversalCover.fluxClasses_eq_of_isLift`: the flux classes are read from
  any one lift.
* `CoreLean.GaugeGroup.UniversalCover.fluxClasses_gauge`: the flux classes are gauge invariant.
-/

@[expose] public section

noncomputable section

namespace CoreLean

namespace WilsonLoop.TorusField

variable {N : ℕ} {G : GaugeGroup N} {d : ℕ} {n : Fin d → ℕ}

/-- The marks are gauge invariant. -/
@[simp]
theorem isMarked_gauge {δ : ℝ} (U : TorusField G n) (u : TorusSite n → G.carrier) (μ ν : Fin d)
    (x : TorusSite n) : (U.gauge u).IsMarked δ μ ν x ↔ U.IsMarked δ μ ν x := by
  rw [IsMarked, IsMarked, plaq_gauge, wilsonTerm_mul_mul_inv]

/-- The sites near a mark are gauge invariant. -/
@[simp]
theorem isNearMark_gauge {δ : ℝ} {D : ℕ} (U : TorusField G n) (u : TorusSite n → G.carrier)
    (x : TorusSite n) : (U.gauge u).IsNearMark δ D x ↔ U.IsNearMark δ D x := by
  simp only [IsNearMark, isMarked_gauge]

end WilsonLoop.TorusField

namespace GaugeGroup.UniversalCover

open WilsonLoop

variable {N : ℕ} {G : GaugeGroup N} (c : G.UniversalCover) {d : ℕ} {n : Fin d → ℕ}

/-! ### The sheet is invariant under conjugation -/

/-- **Conjugation preserves the sheet** `V_δ`: it fixes `1` and preserves `π⁻¹{s < δ}`, as `s` is
a class function, so it maps the connected component of `1` into itself. -/
theorem mul_mul_inv_mem_sheet {δ : ℝ} (g : c.cover.carrier) {h : c.cover.carrier}
    (hh : h ∈ c.sheet δ) : g * h * g⁻¹ ∈ c.sheet δ := by
  have h1 : (1 : c.cover.carrier) ∈ c.proj ⁻¹' {g | wilsonTerm g < δ} :=
    connectedComponentIn_nonempty_iff.1 ⟨h, hh⟩
  have hmaps : ∀ k ∈ c.proj ⁻¹' {g | wilsonTerm g < δ},
      g * k * g⁻¹ ∈ c.proj ⁻¹' {g | wilsonTerm g < δ} := fun k hk ↦ by
    simpa [map_mul, map_inv, wilsonTerm_mul_mul_inv] using hk
  exact (isPreconnected_connectedComponentIn.image (fun k ↦ g * k * g⁻¹)
    (by fun_prop)).subset_connectedComponentIn (x := 1) ⟨1, mem_connectedComponentIn h1, by simp⟩
    (F := c.proj ⁻¹' {g | wilsonTerm g < δ})
    (Set.image_subset_iff.2 fun k hk ↦ hmaps k (connectedComponentIn_subset _ _ hk))
    ⟨h, hh, rfl⟩

@[simp]
theorem mul_mul_inv_mem_sheet_iff {δ : ℝ} (g : c.cover.carrier) {h : c.cover.carrier} :
    g * h * g⁻¹ ∈ c.sheet δ ↔ h ∈ c.sheet δ :=
  ⟨fun hh ↦ by simpa [mul_assoc] using c.mul_mul_inv_mem_sheet g⁻¹ hh,
    c.mul_mul_inv_mem_sheet g⟩

/-! ### Changing the lift -/

/-- **Every field has a lift** to the cover (`π` is surjective). -/
theorem exists_isLift (U : TorusField G n) : ∃ Ũ, c.IsLift Ũ U :=
  ⟨fun μ x ↦ (c.surjective_proj (U μ x)).choose,
    fun μ x ↦ (c.surjective_proj (U μ x)).choose_spec⟩

/-- **The twist of a lift** by a `Γ`-valued `1`-cochain `a`: `Ũ_μ(x) ι(a({μ}, x))`. -/
def twist (Ũ : TorusField c.cover n) (a : TorusCochain c.Γ n) : TorusField c.cover n :=
  fun μ x ↦ Ũ μ x * c.ι (a {μ} x)

@[simp]
theorem twist_apply (Ũ : TorusField c.cover n) (a : TorusCochain c.Γ n) (μ : Fin d)
    (x : TorusSite n) : c.twist Ũ a μ x = Ũ μ x * c.ι (a {μ} x) :=
  rfl

/-- **The plaquettes of a twisted lift**: twisting by `a` multiplies the plaquette `p_{μν}(x)`,
`μ < ν`, by `ι(da)`, the circulation of `a` around it (`Γ` is central). -/
theorem plaq_twist (Ũ : TorusField c.cover n) (a : TorusCochain c.Γ n) {μ ν : Fin d} (h : μ < ν)
    (x : TorusSite n) :
    (c.twist Ũ a).plaq μ ν x = Ũ.plaq μ ν x * c.ι (TorusCochain.coboundary a {μ, ν} x) := by
  have hm (g h : c.cover.carrier) (γ : c.Γ) : g * c.ι γ * h = g * h * c.ι γ := by
    rw [mul_assoc, c.ι_mul_comm, mul_assoc]
  have hm' (g h : c.cover.carrier) (γ : c.Γ) : g * (c.ι γ)⁻¹ * h = g * h * (c.ι γ)⁻¹ := by
    rw [← ι_neg, hm]
  simp only [TorusField.plaq, twist, TorusCochain.coboundary_pair a h, sub_eq_add_neg, ι_add,
    ι_neg, mul_inv_rev, ← mul_assoc]
  simp only [hm _ (Ũ ν _), hm _ (Ũ μ _)⁻¹, hm _ (Ũ ν _)⁻¹, hm' _ (Ũ μ _)⁻¹, hm' _ (Ũ ν _)⁻¹]

variable {c}

/-- A twisted lift is a lift. -/
theorem IsLift.twist {Ũ : TorusField c.cover n} {U : TorusField G n} (h : c.IsLift Ũ U)
    (a : TorusCochain c.Γ n) : c.IsLift (c.twist Ũ a) U := fun μ x ↦ by
  simp [h μ x]

/-- **Two lifts of a field differ by a twist** ([FV] fv:226). -/
theorem IsLift.exists_eq_twist {Ũ Ũ' : TorusField c.cover n} {U : TorusField G n}
    (h : c.IsLift Ũ U) (h' : c.IsLift Ũ' U) : ∃ a, Ũ' = c.twist Ũ a := by
  have hk (μ : Fin d) (x : TorusSite n) : c.proj ((Ũ μ x)⁻¹ * Ũ' μ x) = 1 := by
    simp [h μ x, h' μ x]
  refine ⟨fun S x ↦ ∑ μ ∈ S, (c.exists_ι_eq_iff.2 (hk μ x)).choose, ?_⟩
  ext1 μ; ext1 x
  simp [(c.exists_ι_eq_iff.2 (hk μ x)).choose_spec]

/-- Twisting the lift by `a` turns a flux cocycle `w` into the flux cocycle `w + da`. -/
theorem IsFluxCocycle.twist {δ : ℝ} {D : ℕ} {U : TorusField G n} {Ũ : TorusField c.cover n}
    {w : TorusCochain c.Γ n} (hw : c.IsFluxCocycle δ D U Ũ w) (a : TorusCochain c.Γ n) :
    c.IsFluxCocycle δ D U (c.twist Ũ a) (w + TorusCochain.coboundary a) := by
  refine ⟨fun S hS ↦ ?_, fun μ ν x hμν hx ↦ ?_⟩
  · rw [map_add, TorusCochain.coboundary_coboundary, add_zero]
    exact hw.1 S hS
  · convert hw.2 μ ν x hμν hx using 1
    rw [c.plaq_twist Ũ a hμν, ← c.ι_mul_comm _ (Ũ.plaq μ ν x)]
    simp only [← mul_assoc, ← ι_neg, ← ι_add, Pi.add_apply]
    congr 2
    abel

/-- **Changing the lift adds a coboundary to the flux cocycles** ([FV] fv:226): `w + da` is a
flux cocycle for the twisted lift `Ũ · ι(a)` exactly when `w` is one for `Ũ`. -/
theorem isFluxCocycle_twist_iff {δ : ℝ} {D : ℕ} {U : TorusField G n} {Ũ : TorusField c.cover n}
    {w : TorusCochain c.Γ n} (a : TorusCochain c.Γ n) :
    c.IsFluxCocycle δ D U (c.twist Ũ a) (w + TorusCochain.coboundary a) ↔
      c.IsFluxCocycle δ D U Ũ w := by
  refine ⟨fun hw ↦ ?_, fun hw ↦ hw.twist a⟩
  have ht : c.twist (c.twist Ũ a) (-a) = Ũ := by
    ext1 μ; ext1 x
    simp [mul_assoc]
  simpa only [ht, map_neg, add_neg_cancel_right] using hw.twist (-a)

/-! ### Gauge transformations -/

/-- A lift of a gauge transformation transforms the lifts. -/
theorem IsLift.gauge {Ũ : TorusField c.cover n} {U : TorusField G n} (h : c.IsLift Ũ U)
    {ũ : TorusSite n → c.cover.carrier} {u : TorusSite n → G.carrier}
    (hu : ∀ x, c.proj (ũ x) = u x) : c.IsLift (Ũ.gauge ũ) (U.gauge u) := fun μ x ↦ by
  simp [h μ x, hu]

/-- **The flux cocycles are gauge invariant** ([FV] fv:226, "vertex gauges act on plaquettes by
conjugation"): a flux cocycle of `U` with the lift `Ũ` is one of `U^u` with the lift `Ũ^ũ`, for
any gauge transformations `u` of `G` and `ũ` of the cover. -/
theorem IsFluxCocycle.gauge {δ : ℝ} {D : ℕ} {U : TorusField G n} {Ũ : TorusField c.cover n}
    {w : TorusCochain c.Γ n} (hw : c.IsFluxCocycle δ D U Ũ w) (u : TorusSite n → G.carrier)
    (ũ : TorusSite n → c.cover.carrier) :
    c.IsFluxCocycle δ D (U.gauge u) (Ũ.gauge ũ) w := by
  refine ⟨hw.1, fun μ ν x hμν hx ↦ ?_⟩
  rw [TorusField.isNearMark_gauge] at hx
  rw [TorusField.plaq_gauge, ← mul_assoc, ← mul_assoc, ← ι_neg, c.ι_mul_comm,
    mul_assoc (ũ x), mul_mul_inv_mem_sheet_iff, ι_neg]
  exact hw.2 μ ν x hμν hx

variable [∀ i, NeZero (n i)]

/-- **The flux classes are read from any one lift**: for a lift `Ũ` of `U`, they are the periods
of the flux cocycles of `U` with the lift `Ũ`. -/
theorem fluxClasses_eq_of_isLift {δ : ℝ} {D : ℕ} {U : TorusField G n}
    {Ũ : TorusField c.cover n} (hŨ : c.IsLift Ũ U) :
    c.fluxClasses δ D U = {m | ∃ w, c.IsFluxCocycle δ D U Ũ w ∧ TorusCochain.periods w = m} := by
  refine Set.Subset.antisymm ?_ fun m ⟨w, hw, hm⟩ ↦ ⟨Ũ, hŨ, w, hw, hm⟩
  rintro m ⟨Ũ', hŨ', w', hw', rfl⟩
  obtain ⟨a, rfl⟩ := hŨ.exists_eq_twist hŨ'
  refine ⟨w' - TorusCochain.coboundary a, ?_, ?_⟩
  · rw [← isFluxCocycle_twist_iff a, sub_add_cancel]
    exact hw'
  · rw [map_sub, TorusCochain.periods_coboundary, sub_zero]

theorem fluxClasses_subset_gauge (δ : ℝ) (D : ℕ) (U : TorusField G n)
    (u : TorusSite n → G.carrier) : c.fluxClasses δ D U ⊆ c.fluxClasses δ D (U.gauge u) := by
  rintro m ⟨Ũ, hŨ, w, hw, rfl⟩
  choose ũ hũ using fun x ↦ c.surjective_proj (u x)
  exact ⟨Ũ.gauge ũ, hŨ.gauge hũ, w, hw.gauge u ũ, rfl⟩

/-- **The flux classes are gauge invariant** ([FV] fv:226). -/
@[simp]
theorem fluxClasses_gauge (δ : ℝ) (D : ℕ) (U : TorusField G n) (u : TorusSite n → G.carrier) :
    c.fluxClasses δ D (U.gauge u) = c.fluxClasses δ D U := by
  refine Set.Subset.antisymm ?_ (fluxClasses_subset_gauge δ D U u)
  simpa using fluxClasses_subset_gauge (c := c) δ D (U.gauge u) u⁻¹

end GaugeGroup.UniversalCover

end CoreLean
