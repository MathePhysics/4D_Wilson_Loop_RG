module

public import CoreLean.WilsonLoop.Core.CentralBondClose
public import CoreLean.WilsonLoop.Core.CloseFieldAverages
public import CoreLean.WilsonLoop.Core.FluctCoordRadius

/-!
# The coordinates of a field near the reference field off the central bonds

The coordinates `Ψ(W, B̃)` of the fluctuation (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`,
`thm:fluctuation-coordinates`) give on the bonds `𝖻'^*` off the central bonds the field
`e^{iB̃} V^ref_W`, and at the central bonds the values for which the averages on `𝖼'` are `W`.  So a
field `V` with the averages `W` which is near `V^ref_W` on `𝖻'^*` should be `Ψ(W, B̃)` with
`B̃ = (1/i) log(V (V^ref_W)⁻¹)` on `𝖻'^*`.  This is the way the coordinates are read in
`lem:stage-coordinates`(ii), `eq:preparatory-field`.  This file proves it on the unit lattice, for
every setting of the coordinates in which the loops of the bonds of `𝖼'` for the reference field are
small.

By `lem:central-bond` the field `V` is near `V^ref_W` at the central bonds as well, since the two
fields have the same averages on `𝖼'` (`exists_norm_mul_inv_sub_one_le_of_coarseAverage_eq`).  Then
`V` is in the image of `Ψ` by `thm:fluctuation-coordinates`(ii), and its coordinates are read off on
`𝖻'^*`.

## Main statements

* `CoreLean.WilsonLoop.exists_norm_mul_inv_sub_one_le_of_coarseAverage_eq`: two fields with the
  same averages on `𝖼'` which are close on `𝖻'^*` and equal on `𝖿'` are close on `𝖻'`.
* `CoreLean.WilsonLoop.exists_fluctCoord_logChartAt_eq`: such a field is `Ψ(W, B̃)` with the
  logarithm `B̃` of its deviation on `𝖻'^*`.

## References

* Core, `thm:fluctuation-coordinates`(ii), `lem:central-bond`, `lem:stage-coordinates`(ii),
  `eq:preparatory-field`, `lem:logarithm`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open GaugeGroup GaugeGroup.LieSpace

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {L : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **Two fields with the same averages on `𝖼'` which are close off the central bonds are close**
(Core, `lem:central-bond`, `eq:old-tests-central`): for odd `L` there are numbers `c > 0` and `C`,
which depend on `L`, `G` and `r_G` only, with the following property.  Let `V`, `V'` be gauge fields
of the unit lattice `(ℤ/Lm)⁴` with `m ≥ 3`, which are equal on the bonds of `𝖿'`, have the same
averages on `𝖼'`, and satisfy `‖V(b) V'(b)⁻¹ - 1‖ ≤ δ ≤ c` on `𝖻'^*`, and let the loops of the bonds
of `𝖼'` for `V'` be within `c` of `1`.  Then `‖V(b) V'(b)⁻¹ - 1‖ ≤ C δ` on `𝖻'`.  As `m ≥ 3`, the
central bond of `c ∈ 𝖼'` is the only central bond of a bond of `𝖼'` in the two blocks of `c`
(`not_blockPair_unitCentralBond`), so that
`exists_norm_unitCentralBond_sub_one_le_of_blockAverage_eq` applies at `c`. -/
theorem exists_norm_mul_inv_sub_one_le_of_coarseAverage_eq (hr : G.IsLogRadius r) (hL : Odd L) :
    ∃ c > 0, ∃ C ≥ (0 : ℝ), ∀ {m : ℕ} [NeZero (L * m)], 3 ≤ m → ∀ {S : CoordinateSets L m}
      {V V' : GField G (L * m)} {δ : ℝ}, 0 ≤ δ → δ ≤ c →
      (∀ b ∈ S.fixedBonds, V b.1 b.2 = V' b.1 b.2) →
      (∀ b ∈ S.starBonds, ‖(((V b.1 b.2 * (V' b.1 b.2)⁻¹ : G.carrier) : GLN) : Mat) - 1‖ ≤ δ) →
      (∀ c' ∈ S.coarse, V'.toConfig.AvgLoopsAt c L c'.1 c'.2) →
      coarseAverage hr S V = coarseAverage hr S V' →
        ∀ b ∈ S.fine, ‖(((V b.1 b.2 * (V' b.1 b.2)⁻¹ : G.carrier) : GLN) : Mat) - 1‖ ≤ C * δ := by
  obtain ⟨c, hc, C, hC, H⟩ := exists_norm_unitCentralBond_sub_one_le_of_blockAverage_eq hr hL
  refine ⟨c, hc, max C 1, le_max_of_le_left hC, ?_⟩
  intro m _ hm S V V' δ hδ₀ hδ hF hstar hloop hW b hb
  have : NeZero m := ⟨by omega⟩
  by_cases hbs : b ∈ S.starBonds
  · exact (hstar b hbs).trans (le_mul_of_one_le_left hδ₀ (le_max_right _ _))
  obtain ⟨c', hc', rfl⟩ : ∃ c' ∈ S.coarse, unitCentralBond L c' = b := by
    simpa [CoordinateSets.mem_starBonds, hb] using hbs
  refine (H (by omega) c' V V' hδ₀ hδ (fun b' hb' hne ↦ ?_) (hloop c' hc')
    (congrFun hW ⟨c', hc'⟩)).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hδ₀)
  rcases S.mem_fine_or_mem_fixedBonds hc' hb' with h | h
  · refine hstar b' (CoordinateSets.mem_starBonds.2 ⟨h, fun c'' _ he ↦ ?_⟩)
    subst he
    exact not_blockPair_unitCentralBond hL hm (fun h ↦ hne (congrArg (unitCentralBond L) h)) hb'
  · rw [hF b' h, mul_inv_cancel]
    simpa using hδ₀

/-- **A field near the reference field off the central bonds is `Ψ(W, B̃)` with its logarithm**
(Core, `lem:stage-coordinates`(ii), `eq:preparatory-field`; `thm:fluctuation-coordinates`(ii)): for
odd `L` there is a number `c > 0`, which depends on `L`, `G` and `r_G` only, with the following
property.  Let a gauge field `V'` of the unit lattice `(ℤ/Lm)⁴` with `m ≥ 3` form a setting of the
coordinates with the gauge field `V` as the fixed field, let its loops at the bonds of `𝖼'` be
within `c` of `1`, let `V` and `V'` have the same averages `W` on `𝖼'`, and let
`‖V(b) V'(b)⁻¹ - 1‖ ≤ c` on `𝖻'^*`.  Then `V = Ψ(W, B̃)` on `𝖻'`, with the coordinates about `V'`
and `B̃(b) = (1/i) log(V(b) V'(b)⁻¹)` on `𝖻'^*`. -/
theorem exists_fluctCoord_logChartAt_eq (hr : G.IsLogRadius r) (hG : G.LieInput) (hL : Odd L) :
    ∃ c > (0 : ℝ), ∀ {m : ℕ} [NeZero (L * m)], 3 ≤ m → ∀ {S : CoordinateSets L m}
      {V V' : GField G (L * m)}, IsCoordinateSetting G r S V.toConfig V'.toConfig →
      (∀ c' ∈ S.coarse, V'.toConfig.AvgLoopsAt c L c'.1 c'.2) →
      coarseAverage hr S V = coarseAverage hr S V' →
      (∀ b ∈ S.starBonds, ‖(((V b.1 b.2 * (V' b.1 b.2)⁻¹ : G.carrier) : GLN) : Mat) - 1‖ ≤ c) →
        fluctCoord hG r L S V' (logChartAt hG (GField.restrict S.starBonds V')
          (GField.restrict S.starBonds V)) = GField.restrict S.fine V := by
  obtain ⟨c₀, hc₀, C, hC, H⟩ := exists_norm_mul_inv_sub_one_le_of_coarseAverage_eq hr hL
  have hπ := Real.pi_pos
  have ha := fluctCoordRadius_pos hr.pos hL.pos
  set a := fluctCoordRadius r L
  refine ⟨min c₀ (a / (2 * Real.pi) / (C + 1)), by positivity, ?_⟩
  intro m _ hm S V V' hS hloop hW hstar
  set c := min c₀ (a / (2 * Real.pi) / (C + 1))
  have hc : 0 < c := by positivity
  have hcC : C * c ≤ a / (2 * Real.pi) := by
    have := (le_div_iff₀ (by positivity)).1 (min_le_right c₀ (a / (2 * Real.pi) / (C + 1)))
    change c * (C + 1) ≤ _ at this
    linarith
  have hnear b (hb : b ∈ S.fine) :=
    (H hm hc.le (min_le_left _ _) (fun b hb ↦ Subtype.ext (hS.eq_fixed b hb).symm) hstar
      (fun c' hc' x Γ Γ' ↦ (hloop c' hc' x Γ Γ').trans (min_le_left _ _)) hW b hb).trans hcC
  -- `V` is in the image of the coordinates about `V'`
  have hV : GField.glue S.fine (GField.restrict S.fine V) V = V := GField.glue_restrict ..
  obtain ⟨B, hB, hBV⟩ := exists_fluctCoord_eq hL hm (hS.isReferenceFamily_singleton hr) ha
    (mul_fluctCoordRadius_le hr.pos hL.pos) (Vj := GField.restrict S.fine V)
    (by rw [hV]; exact hW) fun b ↦ ⟨logChart hG (V b.1.1 b.1.2 * (V' b.1.1 b.1.2)⁻¹),
      norm_val_logChart_le_fluctCoordRadius_div_four hG hr hL.pos (hnear b b.2), by
      rw [expChart_logChart _ hr
        ((hnear b b.2).trans (fluctCoordRadius_div_two_pi_le hr.pos hL.pos)),
        inv_mul_cancel_right]
      rfl⟩
  -- the coordinates are the logarithm on the bonds off the central bonds
  convert hBV using 2
  funext b
  have h := congrFun hBV ⟨b.1, S.starBonds_subset b.2⟩
  rw [fluctCoord_apply_of_mem_starBonds _ _ _ b.2] at h
  rw [logChartAt_apply, GField.restrict_apply, GField.restrict_apply]
  rw [show V b.1.1 b.1.2 = _ from h.symm, mul_inv_cancel_right]
  exact logChart_expChart (((norm_val_le_norm_lieForm B b).trans hB).trans_lt
    (fluctCoordRadius_lt_pi hr.pos hL.pos))

end WilsonLoop

end CoreLean
