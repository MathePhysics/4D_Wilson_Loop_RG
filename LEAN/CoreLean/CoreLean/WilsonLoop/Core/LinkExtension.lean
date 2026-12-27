module

public import CoreLean.WilsonLoop.Core.LabelBackgroundLocality
public import CoreLean.WilsonLoop.Core.LinkRestriction
public import CoreLean.WilsonLoop.Core.SupportMovedMinimiser

/-!
# The minimiser of a sequence on a set which its support does not contain

The third configuration of the chain at a pair (`def:chain-pair`(v) of the Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`) is formed on `Y₁ ∩ (W⁺ ∪ 𝒵)`, while the background of the
label, to which `prop:chain-real` compares it, is a minimal configuration on the support `W⁺` of the
label only.  Off its support `W` a minimal configuration is continued by its datum of the layer `0`.
This file shows that the continued field has the data on every bond of the layers, and that it is
the minimiser in the axial gauge for a localised sequence on every set `Y'` on which
`thm:minimiser` holds, also if `Y'` is not contained in `W`: the bonds of `Y'` off `W` have no end
in the first domain, so that a minimal configuration on `Y'` is there its datum, too.

## Main statements

* `CoreLean.WilsonLoop.DomainSeq.averages_extend_background_of_mem_layerBonds`: the averages of a
  field with the data `V`, continued by its datum, are `V` on all bonds of the layers.
* `restrict_eq_axialMinimiser_averages` in the namespace
  `CoreLean.WilsonLoop.DomainSeq.MinimiserUniquenessHyp`: the minimiser in the axial gauge on `W` is
  on a smaller set the one of a sequence with smaller domains, for its own averages.
* `restrict_extend_background_eq_axialMinimiser` in the namespace
  `CoreLean.WilsonLoop.DomainSeq.MinimiserUniquenessHyp`: the minimiser in the axial gauge on `W`,
  continued by its datum, is on `Y'` the minimiser in the axial gauge of a sequence with smaller
  domains, for its own averages.

## References

* Core, the proof of `prop:chain-real`, `def:chain-pair`(v), `def:regular-fields`(ii),
  `thm:minimiser`(ii), `lem:axial-representative`, `prop:comparison`(i), `lem:support`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop.DomainSeq

open SupportField

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r}
  {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ} {D : DomainSeq S e he R}
  {D' : DomainSeq S e' he' R'} {W W' Y' : Finset (Site S.size)} {𝔱 : TransportRule G S}
  {V : Data G S}

/-- **A field with the data `V`, continued by its datum, has the data `V` on all bonds of the
layers** (Core, `def:regular-fields`(ii)), also on those which are not bonds of `W`: by the collar
of `W` they are bonds of `Γ₀` with no end in `Ω₁`, on which the continued field is the datum. -/
theorem averages_extend_background_of_mem_layerBonds {X : SupportField G W}
    (hX : X ∈ fieldsWithData hr D W V) (hW : D.HasCollar W) (hRM : 2 * S.L ≤ R * S.L ^ e) {i : ℕ}
    {hi : i ≤ S.k} {b : Fin 4 × Site (S.cellNum i)} (hb : b ∈ D.layerBonds i hi) :
    Data.averages hr (X.extend V.background) i b.1 b.2 = V i b.1 b.2 := by
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · obtain ⟨μ, y⟩ := b
    have key : ∀ V' : Data G S, V'.background μ (y.cast S.cellNum_zero) = V' 0 μ y := fun V' ↦
      (GField.cast_apply_eq S.cellNum_zero (V' 0) μ _).trans (congrArg (V' 0 μ) (by simp))
    have hb' := (mem_layerBonds_zero_cast_iff (D := D) (μ := μ) (x := y.cast S.cellNum_zero)).1
      (by simpa using hb)
    rw [← key (Data.averages hr _), Data.background_averages,
      extend_background_apply_of_notMem_Ω_one hX hb'.1 hb'.2, key]
  · have hcells := hW.bondCells_subset hRM hi hi0 le_rfl
      (Scales.mem_bondsMeeting.2 (D.mem_layerBonds.1 hb).1)
    rw [Data.averages_apply_of_le _ _ hi]
    exact hX i hi b hb (hcells (Scales.mem_bondCells.2 (Or.inl (CubeGrid.cubeOf_centre _))))
      (hcells (Scales.mem_bondCells.2 (Or.inr (CubeGrid.cubeOf_centre _))))

variable [NeZero N] [NeZero R] [NeZero R'] {hG : G.LieInput} {a₀v a₁v B₃ : ℝ}

/-- **A minimal configuration is on a smaller set the one of a localised sequence for its own
averages** (Core, the proofs of `prop:chain-real` and `lem:wilson-part`: it "is minimal for them and
in the axial gauge").  Let the domains of `D'` lie in those of `D`, let `thm:minimiser` hold for `D`
on `W` and for `D'` on `W' ⊆ W`, with the collars, and let a field `F` be on `W` the minimiser of
`D` in the axial gauge for regular data.  If the averages of `F` are regular on `W'` for `D'`, then
`F` is on `W'` the minimiser of `D'` in the axial gauge for them. -/
theorem MinimiserUniquenessHyp.restrict_eq_axialMinimiser_averages
    (H : D.MinimiserUniquenessHyp hr W hG a₀v a₁v B₃) (hW : D.HasCollar W)
    (H' : D'.MinimiserUniquenessHyp hr W' hG a₀v a₁v B₃) (hW' : D'.HasCollar W')
    (hWW : W' ⊆ W) (hΩ : ∀ j, D'.Ω j ⊆ D.Ω j) (hV : IsRegularData hr D W V a₁v)
    {F : GField G S.size} (hF : restrict W F = axialMinimiser hr D W hG 𝔱 a₀v a₁v V)
    (hreg : IsRegularData hr D' W' (Data.averages hr F) a₁v) :
    restrict W' F = axialMinimiser hr D' W' hG 𝔱 a₀v a₁v (Data.averages hr F) := by
  refine H.restrict_eq_axialMinimiser_of_restrict_eq H' hΩ hV hF hreg ?_
  refine H'.minimalOrbit.criticalOrbit.isMinimal_restrict_of_Ω_subset (V := V) hΩ H.two_mul_L_le
    H'.two_mul_L_le hW hW' hWW H'.containsLayerBlocks ?_
      (restrict_mem_fieldsWithData_averages _ _ _ _) H.a₁v_nonneg le_rfl hreg
  rw [hF]
  exact H.minimalOrbit.isCritical_of_isMinimal H.a₁v_nonneg le_rfl hV
    (H.isMinimal_axialMinimiser 𝔱 hV)

/-- **The minimiser in the axial gauge, continued by its datum, is the one of a localised sequence**
(Core, the proof of `prop:chain-real`), on a set `Y'` which its support `W` need not contain.  Let
the domains of `D'` lie in those of `D`, let `thm:minimiser` hold for `D` on `W` and for `D'` on
`Y'` and on `W' ⊆ W ∩ Y'`, with the collars, and let `F` be the minimiser of `D` on `W` in the axial
gauge for regular data `V`, continued by the datum.  If its averages are regular on `Y'`, then `F`
is on `Y'` the minimiser of `D'` in the axial gauge for them.

On `W'` this is `prop:comparison`(i) with `restrict_eq_axialMinimiser_of_restrict_eq`, and the
minimiser on `Y'` restricts to that on `W'` (`MinimalOrbit.axialMinimiser_eq_restrict_extend`).  The
other bonds of `Y'` have no end in the first domain of `D'`, and there both fields are the average
of `F` of the order `0`. -/
theorem MinimiserUniquenessHyp.restrict_extend_background_eq_axialMinimiser
    (H : D.MinimiserUniquenessHyp hr W hG a₀v a₁v B₃) (hW : D.HasCollar W)
    (H' : D'.MinimiserUniquenessHyp hr W' hG a₀v a₁v B₃) (hW' : D'.HasCollar W')
    (HY : D'.MinimiserUniquenessHyp hr Y' hG a₀v a₁v B₃) (hY' : D'.HasCollar Y')
    (hWW : W' ⊆ W) (hWY : W' ⊆ Y') (hΩ : ∀ j, D'.Ω j ⊆ D.Ω j) (hV : IsRegularData hr D W V a₁v)
    (hreg : IsRegularData hr D' Y' (Data.averages hr
      ((axialMinimiser hr D W hG 𝔱 a₀v a₁v V).extend V.background)) a₁v) :
    restrict Y' ((axialMinimiser hr D W hG 𝔱 a₀v a₁v V).extend V.background) =
      axialMinimiser hr D' Y' hG 𝔱 a₀v a₁v (Data.averages hr
        ((axialMinimiser hr D W hG 𝔱 a₀v a₁v V).extend V.background)) := by
  set F := (axialMinimiser hr D W hG 𝔱 a₀v a₁v V).extend V.background with hF
  have hreg' := hreg.of_forall_mem_Ω_iff (D' := D') (fun _ _ _ ↦ Iff.rfl) hWY
  -- on `W'` the field is the minimiser of the smaller sequence
  have h₁ : restrict W' F = axialMinimiser hr D' W' hG 𝔱 a₀v a₁v (Data.averages hr F) :=
    H.restrict_eq_axialMinimiser_averages hW H' hW' hWW hΩ hV (restrict_extend _ _) hreg'
  have h₂ := HY.minimalOrbit.axialMinimiser_eq_restrict_extend (𝔱 := 𝔱) H'.minimalOrbit
    HY.two_mul_L_le hY' hW' hWY HY.a₁v_nonneg hreg
  have hY := (HY.isMinimal_axialMinimiser 𝔱 hreg).1.2
  funext ⟨⟨μ, y⟩, hb⟩
  by_cases hbW : (μ, y) ∈ bondsIn W'
  · have h := congrFun (h₁.trans h₂) ⟨(μ, y), hbW⟩
    exact h.trans (extend_of_mem _ _ hb)
  · -- a bond with an end in the first domain is one of `W'`
    have hy : y ∉ D'.Ω 1 := fun h ↦ hbW (H'.containsΩOneBonds (μ, y) (Or.inl h))
    have hye : y + unit _ μ ∉ D'.Ω 1 := fun h ↦ hbW (H'.containsΩOneBonds (μ, y) (Or.inr h))
    have h := extend_background_apply_of_notMem_Ω_one hY hy hye
    rw [extend_of_mem _ _ hb, Data.background_averages] at h
    exact h.symm

end CoreLean.WilsonLoop.DomainSeq
