module

public import CoreLean.WilsonLoop.Core.ComparisonMove
public import CoreLean.WilsonLoop.Core.PairSpaceGauge
public import CoreLean.WilsonLoop.Core.RegularDataPerturbation
public import CoreLean.WilsonLoop.Core.RegularFieldsMove

/-!
# The plaquettes of two minimisers with close averages

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) bounds the plaquettes of a minimal
configuration `U₂` by those of another one, `U₁`, in the proof of `lem:old-tests`(i), "The
comparison" and "The plaquettes": the restrictions of both to a set `W` are minimal configurations
of one sequence of domains with the support `W`, for their averages `𝖵₂` and `𝖵₁`
(`prop:comparison`(i)); if `𝖵₂ = e^{iB}𝖵₁`, the first restriction is a gauge transform of the
configuration `(e^{ia₀𝓗'}U₁)^w` of `prop:comparison`(ii), (iii), and `cor:moved-plaquette` bounds
its plaquettes at the points where `𝓗'` is small by `eq:comparison`.  This file has this argument
for any two settings of `prop:comparison` with the same second sequence.

## Main statements

* `CoreLean.WilsonLoop.IsComparisonMove.isCritical_restrict`: `prop:comparison`(i) for the
  restriction of the first minimiser, from its move for `B = 0`.
* `CoreLean.WilsonLoop.IsComparisonMove.restrict_mem_orbit`: a second minimiser, with the averages
  `e^{iB}V'₀`, is on the support a gauge transform of the move of `V` for `B`.
* `CoreLean.WilsonLoop.IsComparisonMove.plaqDev_spacingMove_le`: `cor:moved-plaquette` for the move
  of `prop:comparison`.
* `CoreLean.WilsonLoop.ComparisonConstants.ComparesAt.exists_isComparisonMove_and_mem_orbit`: `U₂`
  is on `W` a gauge transform of `(e^{ia₀𝓗'}U₁)^w`, if its averages are `e^{iB}` times those of
  `U₁`.
* `CoreLean.WilsonLoop.ComparisonConstants.ComparesAt.exists_plaqDev_le`: the plaquettes of `U₂` are
  at most `(α + 5πC (β + e^{-δd/2} β'))(a₀/a_n)²`, where those of `U₁` are at most `α (a₀/a_n)²`, if
  the averages deviate by at most `β` at the bonds nearer than `d`, and by at most `β'` at the
  others.

## References

* Core, `prop:comparison`, `eq:comparison`, `cor:moved-plaquette`, the proof of
  `lem:old-tests`(i); `def:axial-gauge` (`𝒢_𝐁`).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

open Finset _root_.CoreLean.GaugeGroup

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {G : GaugeGroup N} {S : Scales}

/-- The first two terms of `comparisonFieldSize`, for one component each, are at most the whole. -/
theorem mul_norm_add_sq_mul_norm_Dfw_le_comparisonFieldSize (U : GField G S.size)
    (H : Form1 N S.size) {a : ℝ} (ha : 0 ≤ a) (x : Site S.size) (μ κ : Fin 4) :
    a * ‖H μ x‖ + a ^ 2 * ‖Dfw (S.spacing 0 : ℂ) U.toConfig κ (H μ) x‖ ≤
      comparisonFieldSize U H a x := by
  refine le_trans ?_ (localisedFieldSize_le_comparisonFieldSize U H ha le_rfl x μ κ μ 0)
  exact le_add_of_nonneg_right (by positivity)

/-- The second term of `comparisonFieldSize` is at most the whole. -/
theorem sq_mul_norm_Dfw_le_comparisonFieldSize (U : GField G S.size) (H : Form1 N S.size) {a : ℝ}
    (ha : 0 ≤ a) (x : Site S.size) (κ κ' : Fin 4) :
    a ^ 2 * ‖Dfw (S.spacing 0 : ℂ) U.toConfig κ (H κ') x‖ ≤ comparisonFieldSize U H a x :=
  (le_add_of_nonneg_left (by positivity)).trans
    (mul_norm_add_sq_mul_norm_Dfw_le_comparisonFieldSize U H ha x κ' κ)

/-- The left side of `eq:comparison` increases with the unit `a ≥ 0`. -/
theorem comparisonFieldSize_mono (U : GField G S.size) (H : Form1 N S.size) {a a' : ℝ}
    (ha : 0 ≤ a) (h : a ≤ a') (x : Site S.size) :
    comparisonFieldSize U H a x ≤ comparisonFieldSize U H a' x := by
  rw [comparisonFieldSize, comparisonFieldSize]
  gcongr

variable [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput}
  {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R} {W : Finset (Site S.size)}

/-- **The critical configurations on a support depend only on the data at the bonds of the layers in
it** (Core, `def:minimal`(i), `def:support`): `DomainSeq.ContainsLayerBlocks.fieldsWithData_congr`
for `IsCritical`. -/
theorem DomainSeq.ContainsLayerBlocks.isCritical_congr (hW : D.ContainsLayerBlocks W) {ε₀ : ℝ}
    {V V' : Data G S} (h : V.EqOnLayers D W V') {U : SupportField G W} :
    IsCritical hr D W hG ε₀ V U ↔ IsCritical hr D W hG ε₀ V' U := by
  rw [isCritical_iff, isCritical_iff, constraintSet, constraintSet, hW.fieldsWithData_congr h]

namespace IsComparisonMove

variable {V : GField G S.size} {a₀ δ C C' : ℝ}
  {B : (j : ℕ) → Fin 4 × Site (S.cellNum j) → LieSpace hG} {H : Form1 N S.size}
  {hH : ∀ μ x, H μ x ∈ G.lie} {w : Site S.size → G.carrier}

/-- **`prop:comparison`(i)** (Core), from the move for `B = 0`: the form and the gauge
transformation of this move are `0` and `1` by `eq:comparison`, so that the restriction of the first
minimiser `V` to the support is critical for its averages. -/
theorem isCritical_restrict (h : IsComparisonMove hr hG D W V a₀ δ C C' (fun _ _ ↦ 0) H hH w) :
    IsCritical hr D W hG a₀ (Data.averages hr V) (SupportField.restrict W V) := by
  have hrow : ∀ x, D.RowSplitLE (fun _ _ ↦ (0 : LieSpace hG)) 0 0 0 x := fun _ _ _ _ _ ↦
    Or.inl (by rw [map_zero, norm_zero])
  have hH₀ : ∀ μ x, H μ x = 0 := fun μ x ↦ by
    have ha := S.spacing_pos (D.toDomSeq.sc x)
    have h₁ := (mul_norm_le_comparisonFieldSize V H ha.le x μ).trans
      (h.size_le x 0 0 0 le_rfl le_rfl (hrow _))
    rw [mul_zero, zero_add, mul_zero] at h₁
    exact norm_le_zero_iff.1 (nonpos_of_mul_nonpos_right h₁ ha)
  have hw₀ : ∀ x, w x = 1 := fun x ↦ by
    have h₁ := h.norm_gauge_sub_one_le x 0 0 0 le_rfl le_rfl (hrow _)
    rw [mul_zero, zero_add, mul_zero, mul_zero] at h₁
    exact Subtype.ext (Units.ext (sub_eq_zero.1 (norm_le_zero_iff.1 h₁)))
  have hV : V.spacingMove hH w = V := by
    funext μ x
    refine Subtype.ext (Units.ext ?_)
    simp [GField.spacingMove, GField.gauge, GField.move, hH₀, hw₀]
  rw [← Data.expMul_zero (hG := hG) (Data.averages hr V)]
  exact (h.isCritical_iff (SupportField.restrict W V)).2 (by rw [hV]; exact ⟨1, one_smul _ _⟩)

/-- **A second minimiser with the averages `e^{iB}V'₀` is a gauge transform of the moved field**
(Core, `prop:comparison`(i) with `thm:minimiser`(ii) on the support): if the averages of `U` are
`e^{iB}` times those of `V` on the layers in `W`, and `U` has a move for `B = 0`, then `U` is on `W`
in the orbit under `𝒢_𝐁` of the move of `V` for `B`.

The restriction of `U` to `W` is critical for its averages (`isCritical_restrict`), and the critical
fields of the data `e^{iB}V'₀` are one orbit (`isCritical_iff`). -/
theorem restrict_mem_orbit (h : IsComparisonMove hr hG D W V a₀ δ C C' B H hH w)
    (hW : D.ContainsLayerBlocks W) {U : GField G S.size} {δ₀ C₀ C₀' : ℝ} {H₀ : Form1 N S.size}
    {hH₀ : ∀ μ x, H₀ μ x ∈ G.lie} {w₀ : Site S.size → G.carrier}
    (h₀ : IsComparisonMove hr hG D W U a₀ δ₀ C₀ C₀' (fun _ _ ↦ 0) H₀ hH₀ w₀)
    (hB : (Data.averages hr U).EqOnLayers D W (Data.expMul hG B (Data.averages hr V))) :
    SupportField.restrict W U ∈ MulAction.orbit (D.detGauges G)
      (SupportField.restrict W (V.spacingMove hH w)) :=
  (h.isCritical_iff _).1 ((hW.isCritical_congr hB).1 h₀.isCritical_restrict)

omit [CompactSpace G.carrier] in
/-- **`cor:moved-plaquette` for the move of `prop:comparison`** (Core, the proof of
`lem:old-tests`(i), "The plaquettes"): let `p = p_{μν}(x)` be a plaquette with `x`, `x + μ`, `x + ν`
of the scale `n`, and `ρ ≤ 1/512` a bound of the left side of `eq:comparison` at these three
points.  If `|V(∂p) - 1| ≤ α (a₀/a_n)²`, `√N α ≤ 1/512`, then
`|(e^{ia₀𝓗'}V)^w(∂p) - 1| ≤ (α + 10ρ)(a₀/a_n)²`. -/
theorem plaqDev_spacingMove_le [NeZero N] {ρ α : ℝ} {n : ℕ} {x : Site S.size} {μ ν : Fin 4}
    (hx : ∀ z ∈ ({x, x + unit _ μ, x + unit _ ν} : Finset (Site S.size)),
      comparisonFieldSize V H (S.spacing n) z ≤ ρ) (hα : 0 ≤ α)
    (hp : (plaqDev V (x, μ, ν) : ℝ) ≤ α * (S.spacing 0 / S.spacing n) ^ 2)
    (hαN : Real.sqrt N * α ≤ 1 / 512) (hρ : ρ ≤ 1 / 512) :
    (plaqDev (V.spacingMove hH w) (x, μ, ν) : ℝ) ≤
      (α + 10 * ρ) * (S.spacing 0 / S.spacing n) ^ 2 := by
  have ha := (S.spacing_pos n).le
  simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq] at hx
  obtain ⟨h₀, h₁, h₂⟩ := hx
  rw [GField.spacingMove, plaqDev_gauge]
  exact plaqDev_move_le_of_norm_le V hH (S.spacing_pos 0) (S.spacing_monotone n.zero_le)
    ((mul_norm_le_comparisonFieldSize V H ha _ μ).trans h₀)
    ((mul_norm_le_comparisonFieldSize V H ha _ ν).trans h₀)
    ((mul_norm_le_comparisonFieldSize V H ha _ ν).trans h₁)
    ((mul_norm_le_comparisonFieldSize V H ha _ μ).trans h₂)
    ((sq_mul_norm_Dfw_le_comparisonFieldSize V H ha _ μ ν).trans h₀)
    ((sq_mul_norm_Dfw_le_comparisonFieldSize V H ha _ ν μ).trans h₀) hα hp hαN hρ

end IsComparisonMove

/-- **A second minimiser with the averages `e^{iB}𝖵₁` is a gauge transform of the moved field**
(Core, `prop:comparison`, as used in the proofs of `lem:old-tests`(i), "The comparison", and of
`lem:old-region-configuration`): if `prop:comparison` holds at the numbers `Q`, the block size
`M₁ = L^{m₁}` and a width `R₂ ≥ 2L`, there are numbers `ϱ` and `C ≥ 0` with the following
property.  Let `U₁`, `U₂` be the critical fields of two settings of the proposition
(`IsComparisonSetting`) with the same second sequence `D'` on the support `W`, `R'M' ≥ ϱ`, and let
the averages of `U₂` be `e^{iB}` times those of `U₁` at the bonds of the layers of `D'` in `W`, with
`‖B‖_∞ ≤ ρ`.  Then there is a move of `U₁`
for `B` (`IsComparisonMove`), and `U₂` is on `W` in the orbit of the moved field under `𝒢_𝐁`.

The argument is `IsComparisonMove.restrict_mem_orbit`. -/
theorem ComparisonConstants.ComparesAt.exists_isComparisonMove_and_mem_orbit [NeZero N]
    {L m₁ R₂ : ℕ} {Q : ComparisonConstants} (h : Q.ComparesAt hG hr L m₁ R₂) (hR₂ : 2 * L ≤ R₂) :
    ∃ ϱ C : ℝ, 0 ≤ C ∧
      HoldsOnSupportsAt L m₁ R₂ fun {S e' _ R' _} D' W ↦ ϱ ≤ ((R' * S.L ^ e' : ℕ) : ℝ) →
        ∀ ⦃e₁ : ℕ⦄ ⦃he₁ : e₁ ≤ S.mT⦄ ⦃R₁ : ℕ⦄ [NeZero R₁] ⦃D₁ : DomainSeq S e₁ he₁ R₁⦄
          ⦃W₁ : Finset (Site S.size)⦄ ⦃V₁ : Data G S⦄ ⦃U₁ : SupportField G W₁⦄ ⦃ε₁ : ℝ⦄
          ⦃e₂ : ℕ⦄ ⦃he₂ : e₂ ≤ S.mT⦄ ⦃R₂ : ℕ⦄ [NeZero R₂] ⦃D₂ : DomainSeq S e₂ he₂ R₂⦄
          ⦃W₂ : Finset (Site S.size)⦄ ⦃V₂ : Data G S⦄ ⦃U₂ : SupportField G W₂⦄ ⦃ε₂ : ℝ⦄,
          IsComparisonSetting hG hr D₁ W₁ D' W V₁ U₁ Q ε₁ →
          IsComparisonSetting hG hr D₂ W₂ D' W V₂ U₂ Q ε₂ →
          ∀ ⦃B : (j : ℕ) → Fin 4 × Site (S.cellNum j) → LieSpace hG⦄,
          (∀ j b, ‖LieSpace.val (B j b)‖ ≤ Q.ρ) →
          (Data.averages hr (U₂.extend 1)).EqOnLayers D' W
            (Data.expMul hG B (Data.averages hr (U₁.extend 1))) →
          ∃ H hH w, IsComparisonMove hr hG D' W (U₁.extend 1) Q.a₀ Q.δ₂ C Q.Ctm B H hH w ∧
            SupportField.restrict W (U₂.extend 1) ∈ MulAction.orbit (D'.detGauges G)
              (SupportField.restrict W ((U₁.extend 1).spacingMove hH w)) := by
  obtain ⟨ϱ, C, hC, h⟩ := h.exists_isComparisonMove hR₂
  refine ⟨ϱ, C, hC, fun S e' he' R' _ D' hD' heM₁ W hϱ e₁ he₁ R₁ _ D₁ W₁ V₁ U₁ ε₁ e₂ he₂ R₂' _ D₂ W₂
    V₂ U₂ ε₂ hX₁ hX₂ B hB hBeq ↦ ?_⟩
  -- the support contains the blocks of the bonds of the layers in it
  have hL : S.L = L := hD'.L_eq
  have hpow : 0 < L ^ m₁ := hL ▸ pow_pos S.L_pos m₁
  have hR₂pos : 2 ≤ R₂ * L ^ m₁ :=
    (by have := S.L_pos; omega : 2 ≤ R₂).trans (Nat.le_mul_of_pos_right _ hpow)
  have hRM' : 2 * S.L ≤ R' * S.L ^ e' := by
    rw [hL]
    exact (hR₂.trans (Nat.le_mul_of_pos_right _ hpow)).trans (hL ▸ hD'.R₂_mul_pow_le)
  have hW : D'.ContainsLayerBlocks W.sites := (W.hasCollar (hL ▸ hR₂pos)).containsLayerBlocks hRM'
  -- the move of `U₂` for its own averages, and that of `U₁` for `B`
  obtain ⟨H₀, hH₀, w₀, hmove₀⟩ := h D' hD' heM₁ W hϱ hX₂ (B := fun _ _ ↦ 0)
    (fun _ _ ↦ by rw [map_zero, norm_zero]; exact Q.ρ_pos.le)
  obtain ⟨H, hH, w, hmove⟩ := h D' hD' heM₁ W hϱ hX₁ hB
  exact ⟨H, hH, w, hmove, hmove.restrict_mem_orbit hW hmove₀ hBeq⟩

/-- **The plaquettes of two minimisers with close averages** (Core, the proof of `lem:old-tests`(i),
"The comparison" and "The plaquettes"): if `prop:comparison` holds at the numbers `Q`, the block
size `M₁ = L^{m₁}` and a width `R₂ ≥ 2L`, there are numbers `ϱ` and `C ≥ 0` with the following
property.  Let `U₁`, `U₂` be the critical fields of two settings of the proposition
(`IsComparisonSetting`) with the same second sequence `D'` on the support `W`, `R'M' ≥ ϱ`.  Suppose
that

* the averages of `U₂` deviate from those of `U₁` at the bonds of the layers of `D'` in `W` by at
  most `β'`, `β' ≤ r_G`, `(π/2)β' ≤ ρ`;
* `p = p_{μν}(x)` is a plaquette with its corners in `W`, the points `x`, `x + μ`, `x + ν` having
  scales `≥ n`, and, seen from the centres of their blocks, the bonds of the layers in `W` at which
  the averages deviate by more than `β` have a weighted distance `≥ d`;
* `|U₁(∂p) - 1| ≤ α (a₀/a_n)²`, with `√N α ≤ 1/512`, and `(π/2)C(β + e^{-δ₂d/2}β') ≤ 1/512`.

Then `|U₂(∂p) - 1| ≤ (α + 5πC(β + e^{-δ₂d/2}β'))(a₀/a_n)²`.

The restrictions of `U₁` and `U₂` to `W` are critical for their averages `𝖵₁`, `𝖵₂`
(`prop:comparison`(i)), and `𝖵₂ = e^{iB}𝖵₁` with `‖B‖ ≤ (π/2)‖𝖵₂𝖵₁⁻¹ - 1‖` (`lem:logarithm`(ii)), so
that `U₂` is on `W` a gauge transform of the configuration `(e^{ia₀𝓗'}U₁)^w` of `B`
(`thm:minimiser`(ii) on the support). -/
theorem ComparisonConstants.ComparesAt.exists_plaqDev_le [NeZero N] {L m₁ R₂ : ℕ}
    {Q : ComparisonConstants} (h : Q.ComparesAt hG hr L m₁ R₂) (hR₂ : 2 * L ≤ R₂) :
    ∃ ϱ C : ℝ, 0 ≤ C ∧
      HoldsOnSupportsAt L m₁ R₂ fun {S e' _ R' _} D' W ↦ ϱ ≤ ((R' * S.L ^ e' : ℕ) : ℝ) →
        ∀ ⦃e₁ : ℕ⦄ ⦃he₁ : e₁ ≤ S.mT⦄ ⦃R₁ : ℕ⦄ [NeZero R₁] ⦃D₁ : DomainSeq S e₁ he₁ R₁⦄
          ⦃W₁ : Finset (Site S.size)⦄ ⦃V₁ : Data G S⦄ ⦃U₁ : SupportField G W₁⦄ ⦃ε₁ : ℝ⦄
          ⦃e₂ : ℕ⦄ ⦃he₂ : e₂ ≤ S.mT⦄ ⦃R₂ : ℕ⦄ [NeZero R₂] ⦃D₂ : DomainSeq S e₂ he₂ R₂⦄
          ⦃W₂ : Finset (Site S.size)⦄ ⦃V₂ : Data G S⦄ ⦃U₂ : SupportField G W₂⦄ ⦃ε₂ : ℝ⦄,
          IsComparisonSetting hG hr D₁ W₁ D' W V₁ U₁ Q ε₁ →
          IsComparisonSetting hG hr D₂ W₂ D' W V₂ U₂ Q ε₂ →
          ∀ ⦃α β β' d : ℝ⦄, 0 ≤ α → 0 ≤ β → 0 ≤ β' → β' ≤ r → Real.pi / 2 * β' ≤ Q.ρ →
          (Data.averages hr (U₂.extend 1)).DeviationOnLayersLe D' W
            (Data.averages hr (U₁.extend 1)) β' →
          ∀ ⦃n : ℕ⦄ ⦃x : Site S.size⦄ ⦃μ ν : Fin 4⦄, plaqCorners x μ ν ⊆ W →
          (∀ z ∈ ({x, x + unit _ μ, x + unit _ ν} : Finset (Site S.size)),
            n ≤ D'.toDomSeq.sc z ∧ ∀ j (hj : j ≤ S.k), ∀ b ∈ D'.layerBonds j hj,
              b ∈ S.bondsWithin j hj W →
              (bondDeviation (Data.averages hr (U₂.extend 1) j)
                (Data.averages hr (U₁.extend 1) j) b).toReal ≤ β ∨
              d ≤ D'.siteDist (SmallFieldBlocks.bc D'.toDomSeq z) ((S.cells j hj).centre b.2)) →
          (plaqDev (U₁.extend 1) (x, μ, ν) : ℝ) ≤ α * (S.spacing 0 / S.spacing n) ^ 2 →
          Real.sqrt N * α ≤ 1 / 512 →
          Real.pi / 2 * C * (β + Real.exp (-(Q.δ₂ / 2 * d)) * β') ≤ 1 / 512 →
          (plaqDev (U₂.extend 1) (x, μ, ν) : ℝ) ≤
            (α + 5 * Real.pi * C * (β + Real.exp (-(Q.δ₂ / 2 * d)) * β')) *
              (S.spacing 0 / S.spacing n) ^ 2 := by
  obtain ⟨ϱ, C, hC, h⟩ := h.exists_isComparisonMove_and_mem_orbit hR₂
  refine ⟨ϱ, C, hC, fun S e' he' R' _ D' hD' heM₁ W hϱ e₁ he₁ R₁ _ D₁ W₁ V₁ U₁ ε₁ e₂ he₂ R₂' _ D₂ W₂
    V₂ U₂ ε₂ hX₁ hX₂ α β β' d hα hβ hβ' hβr hβρ hdev n x μ ν hp hx hpU hαN hρ ↦ ?_⟩
  -- the averages of `U₂` are `e^{iB}𝖵₁`, so `U₂` is a gauge transform of the moved field of `U₁`
  obtain ⟨B, hBeq, hBn, hBd, hB₀⟩ := hdev.exists_eqOnLayers_expMul_bondDeviation hr hG hβ' hβr
  obtain ⟨H, hH, w, hmove, horb⟩ :=
    h D' hD' heM₁ W hϱ hX₁ hX₂ (fun j b ↦ (hBn j b).trans hβρ) hBeq
  obtain ⟨u, -, hu⟩ := DomainSeq.mem_orbit_detGauges_iff.1 horb
  have hrestr : ∀ V : GField G S.size,
      plaqDev ((SupportField.restrict W.sites V).extend 1) (x, μ, ν) = plaqDev V (x, μ, ν) :=
    fun V ↦ plaqDev_congr fun b hb ↦ by
    simp only [GField.toConfig, SupportField.extend_of_mem 1 _ (bondsIn_mono hp hb),
      SupportField.restrict]
  have heq : plaqDev (U₂.extend 1) (x, μ, ν) =
      plaqDev ((U₁.extend 1).spacingMove hH w) (x, μ, ν) := by
    rw [← hrestr, hu, plaqDev_extend_gauge_of_subset (p := (x, μ, ν)) u hp, hrestr]
  rw [heq]
  refine (IsComparisonMove.plaqDev_spacingMove_le (ρ := Real.pi / 2 * C *
    (β + Real.exp (-(Q.δ₂ / 2 * d)) * β')) (fun z hz ↦ ?_) hα hpU hαN hρ).trans_eq (by ring)
  -- `eq:comparison` with the two sets of bonds
  obtain ⟨hzn, hz⟩ := hx z hz
  refine (comparisonFieldSize_mono _ H (S.spacing_pos n).le (S.spacing_monotone hzn) z).trans ?_
  refine (hmove.size_le z (Real.pi / 2 * β) d (Real.pi / 2 * β') (by positivity) (by positivity)
    fun j hj b hb ↦ ?_).trans_eq (by ring)
  by_cases hbW : b ∈ S.bondsWithin j hj W.sites
  · refine (hz j hj b hb hbW).imp (fun h' ↦ (hBd j b).trans ?_) fun h' ↦ ⟨h', hBn j b⟩
    exact mul_le_mul_of_nonneg_left h' (by positivity)
  · rw [hB₀ j hj b fun h' ↦ hbW (Scales.mem_bondsWithin.2 h'), map_zero, norm_zero]
    exact Or.inl (by positivity)

end WilsonLoop

end CoreLean
