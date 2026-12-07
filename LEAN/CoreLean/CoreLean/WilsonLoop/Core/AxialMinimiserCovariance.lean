import CoreLean.WilsonLoop.Core.AxialMinimiser
import CoreLean.WilsonLoop.Core.VariationalCovariance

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

* `CoreLean.WilsonLoop.isMinimal_congr`, `DomainSeq.isAxialGaugeOn_congr`,
  `axialMinimiser_congr`: the minimal fields, the axial gauge on the support and the minimiser read
  the data only where the problem does (`CoreLean.WilsonLoop.Data.EqOnProblem`; for the
  constraint set, `CoreLean.WilsonLoop.fieldsWithData_congr`, `Core/ConstraintLocality.lean`).
* `CoreLean.WilsonLoop.axialMinimiser_gauge`: the minimiser of `V^u` is the transform by `u` of the
  minimiser of `V`, for every gauge transformation `u` which preserves the axial gauge.

## References

* Core, `def:regular-fields`(ii), `def:minimal`, `lem:problem-covariance`, `thm:minimiser`,
  `def:axial-gauge`, `lem:axial-representative`, the proof of `lem:boundary-covariance`(i).
-/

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

/-- **The minimiser reads the data only where the problem does**: data which are regular on `W`
with the constant `a^v_1` together and agree where the problem on `W` reads them
(`Data.EqOnProblem`) have the same minimiser in the axial gauge. -/
theorem axialMinimiser_congr {hG : G.LieInput} {𝔱 : TransportRule G S} {a₀v a₁v : ℝ}
    (hreg : IsRegularData hr D W V a₁v ↔ IsRegularData hr D W V' a₁v)
    (h : V.EqOnProblem D W V') :
    axialMinimiser hr D W hG 𝔱 a₀v a₁v V = axialMinimiser hr D W hG 𝔱 a₀v a₁v V' := by
  have h1 : IsMinimal hr D W hG a₀v V = IsMinimal hr D W hG a₀v V' :=
    funext fun U ↦ propext (isMinimal_congr (fieldsWithData_congr h) U)
  have h2 : D.IsAxialGaugeOn W 𝔱 hr V = D.IsAxialGaugeOn W 𝔱 hr V' :=
    funext fun U ↦ propext (DomainSeq.isAxialGaugeOn_congr h.background U)
  have hchoose : ∀ (p q : SupportField G W → Prop) (hp : ∃ U, p U) (hq : ∃ U, q U), p = q →
      hp.choose = hq.choose := by
    rintro p q hp hq rfl
    rfl
  unfold axialMinimiser
  split_ifs with ha hb hb'
  · exact hchoose _ _ _ _ (by rw [h1, h2])
  · exact absurd ⟨hreg.1 ha.1, by rw [← h1, ← h2]; exact ha.2⟩ hb
  · exact absurd ⟨hreg.2 hb'.1, by rw [h1, h2]; exact hb'.2⟩ ha
  · rfl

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
theorem axialMinimiser_gauge [NeZero N] (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set GLN)) (hRM : 2 * S.L ≤ R * S.L ^ e)
    (hWL : D.ContainsLayerBlocks W) (hW : D.ContainsΩOneBonds W)
    (H : MinimalOrbit hr D W hG a₀v a₁v B₃) (ha₁ : 0 ≤ a₁v) {V : Data G S}
    (hV : IsRegularData hr D W V a₁v) (u : Site S.size → G.carrier)
    (hu : ∀ F : GField G S.size, D.IsAxialGauge 𝔱 hr F → D.IsAxialGauge 𝔱 hr (F.gauge u)) :
    axialMinimiser hr D W hG 𝔱 a₀v a₁v (V.gauge u) =
      (axialMinimiser hr D W hG 𝔱 a₀v a₁v V).gauge u := by
  obtain ⟨hmin, hax⟩ := axialMinimiser_isMinimal_isAxialGaugeOn (𝔱 := 𝔱) hGc hconn hRM hWL hW H
    ha₁ hV
  refine (eq_axialMinimiser hGc hconn hRM hWL hW H ha₁
    ((isRegularData_gauge_iff hr D W V u a₁v).2 hV)
    ((isMinimal_gauge_iff hr D W hGc hconn hG a₀v V _ u).2 hmin) ?_).symm
  rw [DomainSeq.IsAxialGaugeOn, Data.background_gauge, SupportField.extend_gauge]
  exact hu _ hax

end Covariance

end WilsonLoop

end CoreLean

end
