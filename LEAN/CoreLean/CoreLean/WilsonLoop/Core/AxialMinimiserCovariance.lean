module

public import CoreLean.WilsonLoop.Core.AxialMinimiser
public import CoreLean.WilsonLoop.Core.VariationalCovariance

/-!
# What the axial minimiser reads, and its gauge covariance

The minimiser in the axial gauge (`CoreLean.WilsonLoop.axialMinimiser`, Core
`Continuum Limit Drafts/BALABAN_CORE.tex`, `thm:minimiser` with `lem:axial-representative`) is a
function of the data `V`.  It reads them only through the regularity of `V` (`IsRegularData`), the
values of `V` on the layer bonds with both ends in the support (the constraints `𝔙_W(V)`), and
the datum `V₀` off the bonds of the support (by which a field on the support is continued).  This
file proves that, and that the minimiser is covariant under the gauge transformations which
preserve the axial gauge: `U(V^u) = U(V)^u` (`lem:problem-covariance` with the uniqueness of the
minimal field in the axial gauge, `eq_axialMinimiser`).  The proof of
`lem:boundary-covariance`(i) uses both, for data which agree with a gauge transform of the data
of `𝐔` only where the problem reads them.

## Main statements

* `CoreLean.WilsonLoop.isAxialMinimiserDefined_congr`,
  `CoreLean.WilsonLoop.axialMinimiser_congr_of_fieldsWithData_eq`: data with the same regularity,
  the same constraints `𝔙_W` and the same fields in the axial gauge on `W` have the same minimiser.
* `CoreLean.WilsonLoop.isMinimal_congr`, `DomainSeq.isAxialGaugeOn_congr`,
  `axialMinimiser_congr`: the minimal fields, the axial gauge on the support and the minimiser read
  the data only where the problem does (`CoreLean.WilsonLoop.Data.EqOnProblem`; for the
  constraint set, `CoreLean.WilsonLoop.fieldsWithData_congr`, `Core/ConstraintLocality.lean`).
  On a union of cells, the data up to an order on the bonds in it suffice
  (`Data.EqOnBondsUpTo.axialMinimiser_eq`, `Core/MinimiserLocality.lean`); on a set containing
  `Ω₁`, the axial gauge does not depend on the background at all
  (`DomainSeq.isAxialGaugeOn_congr_of_Ω_one_subset`).
* `CoreLean.WilsonLoop.axialMinimiser_gauge`: the minimiser of `V^u` is the transform by `u` of the
  minimiser of `V`, for every gauge transformation `u` which preserves the axial gauge.

## Implementation notes

* **The group.**  The statements do not assume the group connected; the Core's group is compact and
  connected (`sec:group`).  Where `thm:minimiser` enters, it is the hypothesis `MinimalOrbit`, which
  `exists_isMinimalOrbit` proves for a connected group.

## References

* Core, `def:regular-fields`(ii), `def:minimal`, `lem:problem-covariance`, `thm:minimiser`,
  `def:axial-gauge`, `lem:axial-representative`, the proof of `lem:boundary-covariance`(i).
-/

@[expose] public section

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

section Congr

variable {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {S : Scales} {e : ℕ}
  {he : e ≤ S.mT} {R : ℕ} {hr : G.IsLogRadius r} {D : DomainSeq S e he R}
  {W : Finset (Site S.size)} {V V' : Data G S}

/-- Data with the same constraints `𝔙_W` have the same minimal fields. -/
theorem isMinimal_congr {hG : G.LieInput} {ε₀ : ℝ}
    (h : fieldsWithData hr D W V = fieldsWithData hr D W V') (U : SupportField G W) :
    IsMinimal hr D W hG ε₀ V U ↔ IsMinimal hr D W hG ε₀ V' U := by
  simp only [IsMinimal, constraintSet, h]

/-- The axial gauge of a field on `W` reads the background off the bonds of `W` only. -/
theorem DomainSeq.isAxialGaugeOn_congr {𝔱 : TransportRule G S}
    (hB : ∀ b ∉ bondsIn W, V.background b.1 b.2 = V'.background b.1 b.2) (U : SupportField G W) :
    D.IsAxialGaugeOn W 𝔱 hr V U ↔ D.IsAxialGaugeOn W 𝔱 hr V' U := by
  rw [IsAxialGaugeOn, IsAxialGaugeOn, SupportField.extend_congr_background hB U]

/-- **The domain of the minimiser reads the data through the problem only** (Core,
`thm:minimiser`, `def:regular-fields`(ii), `def:axial-gauge`, `def:support`): data which are
regular on `W` with the constant `a^v_1` together, have the same constraints `𝔙_W` and the same
fields in the axial gauge on `W` are in the domain of the minimiser in the axial gauge together. -/
theorem isAxialMinimiserDefined_congr {hG : G.LieInput} {𝔱 : TransportRule G S} {a₀v a₁v : ℝ}
    (hreg : IsRegularData hr D W V a₁v ↔ IsRegularData hr D W V' a₁v)
    (hV : fieldsWithData hr D W V = fieldsWithData hr D W V')
    (hA : ∀ U, D.IsAxialGaugeOn W 𝔱 hr V U ↔ D.IsAxialGaugeOn W 𝔱 hr V' U) :
    IsAxialMinimiserDefined hr D W hG 𝔱 a₀v a₁v V ↔
      IsAxialMinimiserDefined hr D W hG 𝔱 a₀v a₁v V' :=
  and_congr hreg (exists_congr fun U ↦ and_congr (isMinimal_congr hV U) (hA U))

/-- **The minimiser reads the data through the problem only** (Core, `thm:minimiser`,
`def:regular-fields`(ii), `def:axial-gauge`, `def:support`): data which are regular on `W` with
the constant `a^v_1` together, have the same constraints `𝔙_W` and the same fields in the axial
gauge on `W` have the same minimiser in the axial gauge.  No uniqueness of the minimiser is used:
the two minimisers are the same choice among the same fields. -/
theorem axialMinimiser_congr_of_fieldsWithData_eq {hG : G.LieInput} {𝔱 : TransportRule G S}
    {a₀v a₁v : ℝ} (hreg : IsRegularData hr D W V a₁v ↔ IsRegularData hr D W V' a₁v)
    (hV : fieldsWithData hr D W V = fieldsWithData hr D W V')
    (hA : ∀ U, D.IsAxialGaugeOn W 𝔱 hr V U ↔ D.IsAxialGaugeOn W 𝔱 hr V' U) :
    axialMinimiser hr D W hG 𝔱 a₀v a₁v V = axialMinimiser hr D W hG 𝔱 a₀v a₁v V' := by
  have h : (fun U ↦ IsMinimal hr D W hG a₀v V U ∧ D.IsAxialGaugeOn W 𝔱 hr V U) =
      fun U ↦ IsMinimal hr D W hG a₀v V' U ∧ D.IsAxialGaugeOn W 𝔱 hr V' U :=
    funext fun U ↦ propext (and_congr (isMinimal_congr hV U) (hA U))
  have hdef := isAxialMinimiserDefined_congr (hG := hG) (𝔱 := 𝔱) (a₀v := a₀v) hreg hV hA
  have hchoose : ∀ (p q : SupportField G W → Prop) (hp : ∃ U, p U) (hq : ∃ U, q U), p = q →
      hp.choose = hq.choose := by
    rintro p q hp hq rfl
    rfl
  unfold axialMinimiser
  split_ifs with ha hb hb'
  · exact hchoose _ _ ha.2 hb.2 h
  · exact absurd (hdef.1 ha) hb
  · exact absurd (hdef.2 hb') ha
  · rfl

/-- **The minimiser reads the data only where the problem does**: data which are regular on `W`
with the constant `a^v_1` together and agree where the problem on `W` reads them
(`Data.EqOnProblem`) have the same minimiser in the axial gauge. -/
theorem axialMinimiser_congr {hG : G.LieInput} {𝔱 : TransportRule G S} {a₀v a₁v : ℝ}
    (hreg : IsRegularData hr D W V a₁v ↔ IsRegularData hr D W V' a₁v)
    (h : V.EqOnProblem D W V') :
    axialMinimiser hr D W hG 𝔱 a₀v a₁v V = axialMinimiser hr D W hG 𝔱 a₀v a₁v V' :=
  axialMinimiser_congr_of_fieldsWithData_eq hreg (fieldsWithData_congr h)
    (DomainSeq.isAxialGaugeOn_congr h.background)

end Congr

/-! ### The covariance of the minimiser -/

section Covariance

variable {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {S : Scales} {e : ℕ}
  {he : e ≤ S.mT} {R : ℕ} [NeZero R] {hr : G.IsLogRadius r} {D : DomainSeq S e he R}
  {W : Finset (Site S.size)} {hG : G.LieInput} {𝔱 : TransportRule G S} {a₀v a₁v B₃ : ℝ}

/-- **The minimiser in the axial gauge is covariant** (Core, `lem:problem-covariance` with the
uniqueness of `thm:minimiser`(ii) and `lem:axial-representative`, as in the proof of
`lem:boundary-covariance`(i)): for data `V` regular on `W` with the constant `a^v_1` and a gauge
transformation `u` of the fine lattice which preserves the axial gauge (for instance one constant
on the blocks of the points of the determining set, `DomainSeq.isAxialGauge_gauge_stepCentre`),
the minimiser of the data `V^u` is the transform by `u` of the minimiser of `V`.  The hypotheses
are those of `eq_axialMinimiser`. -/
theorem axialMinimiser_gauge (hRM : 2 * S.L ≤ R * S.L ^ e)
    (hWL : D.ContainsLayerBlocks W) (hW : D.ContainsΩOneBonds W)
    (H : MinimalOrbit hr D W hG a₀v a₁v B₃) (ha₁ : 0 ≤ a₁v) {V : Data G S}
    (hV : IsRegularData hr D W V a₁v) (u : Site S.size → G.carrier)
    (hu : ∀ F : GField G S.size, D.IsAxialGauge 𝔱 hr F → D.IsAxialGauge 𝔱 hr (F.gauge u)) :
    axialMinimiser hr D W hG 𝔱 a₀v a₁v (V.gauge u) =
      (axialMinimiser hr D W hG 𝔱 a₀v a₁v V).gauge u := by
  obtain ⟨hmin, hax⟩ := axialMinimiser_isMinimal_isAxialGaugeOn (𝔱 := 𝔱) hRM hWL hW H
    ha₁ hV
  refine (eq_axialMinimiser hRM hWL hW H ha₁
    ((isRegularData_gauge_iff hr D W V u a₁v).2 hV)
    ((isMinimal_gauge_iff hr D W hG a₀v V _ u).2 hmin) ?_).symm
  rw [DomainSeq.IsAxialGaugeOn, Data.background_gauge, SupportField.extend_gauge]
  exact hu _ hax

/-- **The minimiser in the axial gauge is covariant** (`axialMinimiser_gauge`) under the hypotheses
`DomainSeq.MinimiserUniquenessHyp`. -/
theorem DomainSeq.MinimiserUniquenessHyp.axialMinimiser_gauge [NeZero N]
    (H : D.MinimiserUniquenessHyp hr W hG a₀v a₁v B₃) {V : Data G S}
    (hV : IsRegularData hr D W V a₁v) (u : Site S.size → G.carrier)
    (hu : ∀ F : GField G S.size, D.IsAxialGauge 𝔱 hr F → D.IsAxialGauge 𝔱 hr (F.gauge u)) :
    axialMinimiser hr D W hG 𝔱 a₀v a₁v (V.gauge u) =
      (axialMinimiser hr D W hG 𝔱 a₀v a₁v V).gauge u :=
  WilsonLoop.axialMinimiser_gauge H.two_mul_L_le H.containsLayerBlocks
    H.containsΩOneBonds H.minimalOrbit H.a₁v_nonneg hV u hu

end Covariance

end WilsonLoop

end CoreLean

end
