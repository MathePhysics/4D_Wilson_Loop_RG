module

public import CoreLean.WilsonLoop.Core.SmallerSupportExistence
public import CoreLean.WilsonLoop.Core.TwoMinimisersComparison

/-!
# The averages of two minimisers — `lem:two-averages`

Let `U₁` and `U₂` be critical configurations of a sequence of domains `{Ω_j}` on a support `W`, in
the axial gauge of the mean transports, for data `V₁` and `V₂ = e^{iB} V₁`, where `‖B‖ ≤ b₁` off a
set `S₂` of bonds and `‖B‖ ≤ b₂` on it: the setting of `lem:two-minimisers`(ii).  The Core's
`lem:two-averages` compares their averages at a bond `b` of `T^{(i)}` whose blocks lie in cells of
the layers of indices `≥ i`, at the weighted distance `≥ d` from `S₂`:

`‖M^i(U₂)(b) M^i(U₁)(b)⁻¹ - 1‖ ≤ 2 K₃ C_c (b₁ + e^{-½ δ₂ d} b₂)`.

The proof is that of the Core.  By the uniqueness of `thm:minimiser`(ii) and of the axial gauge both
configurations are the minimisers of their data, and `prop:comparison`(ii), (iii) gives a form `𝓗`
and a gauge transformation `w` with `U₂ = (e^{ia₀𝓗} U₁)^w`, small at the points at the distance `d`
from `S₂`; the average of `e^{ia₀𝓗} U₁` is near that of `U₁` by `prop:relative-average-order`(vi),
and the transformation `w` changes it by its values at the two ends of the bond.

## Main definitions

* `MinimiserConstants.IsTwoMinimisersSetting`: the setting of `lem:two-minimisers`(ii).
* `MinimiserConstants.IsTwoAveragesSmall`: the smallness conditions.
* `MinimiserConstants.TwoAveragesComparison`: `lem:two-averages` at given numbers.

## Main statements

* `bondDeviation_fieldAverage_le_of_eq_spacingMove`: the average of `(e^{ia₀𝓗} U)^w` against that of
  `U`, the last step of `lem:two-averages` and of `lem:localised-background`(iii).
* `MinimiserConstants.IsMinimalOrbit.exists_twoAveragesComparison`: **`lem:two-averages`**, at
  numbers which do not depend on the block size `M_c`, for every large `M_c`.
* `MinimiserConstants.IsMinimalOrbit.exists_forall_twoAveragesComparison`: numbers which serve
  `lem:localised-background`, `lem:two-minimisers`(ii) and `lem:two-averages` together.
* `MinimiserConstants.exists_forall_isTwoAveragesSmall`: the smallness conditions hold for all small
  `α`, `b₁` and `b₂`.

## Implementation notes

* **The threshold** `c` is the Core's `min {c_gm, c'_4}`.  The bound of `w` (`lem:gauged-bound`) is
  part of `prop:comparison` in the form of `IsComparisonMove`.
* **The plaquettes of `U₁`.**  The Core bounds them by `α (a₀/a_l)²` in every `Ω_l`; the proof reads
  those in the two blocks of `b` only, and the hypothesis is asked there.
* `lem:two-minimisers`(ii) itself, the bound of the plaquettes, is not used.

## References

* Core, `lem:two-averages`, `eq:two-averages`, `lem:two-minimisers`, `prop:comparison`,
  `lem:gauged-bound`, `prop:relative-average-order`(vi), `lem:axial-representative`,
  `thm:minimiser`(ii), `lem:average`(iii), `lem:localised-background`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

open Filter Finset _root_.CoreLean.GaugeGroup

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### The average of a moved field -/

/-- **The average of `(e^{ia₀𝓗} U)^w` against that of `U`** (Core, the last step of the proofs of
`lem:two-averages` and `lem:localised-background`(iii)): if a field `F` is `(e^{ia₀𝓗} U)^w` on the
bonds of the blocks `B^n(b)` of a bond `b` of `T^{(n)}`, `‖w - 1‖ ≤ g` at the two ends of `b`, and
`‖M^n(e^{ia₀𝓗} U)(b) M^n(U)(b)⁻¹ - 1‖ ≤ δ`, then `‖M^n(F)(b) M^n(U)(b)⁻¹ - 1‖ ≤ 2 g + δ`: by
`lem:average`(iii) `M^n(F)(b) = w(b₋) M^n(e^{ia₀𝓗} U)(b) w(b₊)⁻¹`, and the matrices are unitary. -/
theorem bondDeviation_fieldAverage_le_of_eq_spacingMove [NeZero N] {G : GaugeGroup N}
    [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r} {S : Scales} {n : ℕ} {hn : n ≤ S.k}
    {F U : GField G S.size} {H : Form1 N S.size} {hH : ∀ μ x, H μ x ∈ G.lie}
    {w : Site S.size → G.carrier} {b : Fin 4 × Site (S.cellNum n)}
    (hF : ∀ μ x, x ∈ S.bondCells hn b → x + unit _ μ ∈ S.bondCells hn b →
      F μ x = U.spacingMove hH w μ x) {g δ : ℝ} (hδ : 0 ≤ δ)
    (hw : ∀ z ∈ bondEnds b, ‖((w ((S.cells n hn).centre z) : GLN) : Mat) - 1‖ ≤ g)
    (h : bondDeviation
      (fieldAverage S hr n hn (U.move ((S.spacing 0 : ℂ) • H) (smul_mem_lie_of_forall hH _)))
      (fieldAverage S hr n hn U) b ≤ ENNReal.ofReal δ) :
    bondDeviation (fieldAverage S hr n hn F) (fieldAverage S hr n hn U) b ≤
      ENNReal.ofReal (2 * g + δ) := by
  have havg := fieldAverage_apply_congr_of_bondCells S hr hn b hF
  rw [GField.spacingMove, fieldAverage_gauge] at havg
  rw [bondDeviation_congr havg rfl]
  refine (bondDeviation_le_add _ _ _ b).trans ((add_le_add (bondDeviation_gauge_self_le _
    (fun y ↦ w ((S.cells n hn).centre y)) b) h).trans ?_)
  rw [← ENNReal.ofReal_add (add_nonneg (norm_nonneg _) (norm_nonneg _)) hδ, two_mul]
  exact ENNReal.ofReal_le_ofReal (add_le_add
    (add_le_add (hw _ (Sym2.mem_mk_left _ _)) (hw _ (Sym2.mem_mk_right _ _))) le_rfl)

namespace MinimiserConstants

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {L : ℕ}

/-! ### The setting -/

/-- **The setting of `lem:two-minimisers`(ii)** (Core), as in `TwoMinimisersComparison`: a sequence
of domains with a block size `≥ M_c` and a separation `≥ 27` which fits the numbers `K` of
`thm:minimiser`, a support `W` of it, configurations `U₁`, `U₂` on `W` critical in `𝔘_W(a^v_0)` for
data `V₁`, `V₂`, where `V₁` is regular with the constant `ε_⋆` and `V₂ = e^{iB} V₁` on the layers in
`W`, `‖B‖ ≤ b₁` on the bonds of the layers off `S₂` and `‖B‖ ≤ b₂` on those of `S₂`.  The bound
`b₁ + b₂ ≤ 8 C_s B₃ a_∘` is with the smallness conditions (`IsTwoAveragesSmall`). -/
structure IsTwoMinimisersSetting (K : MinimiserConstants G r L) (hr : G.IsLogRadius r)
    (hG : G.LieInput) (eMc : ℕ) (Kd : BackgroundFieldNumbers) {S : Scales} {e : ℕ}
    {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R}
    {heM₁ : K.eM₁ ≤ S.mT + S.k} (W : D.Support K.eM₁ heM₁ K.R₂) (V₁ V₂ : Data G S)
    (U₁ U₂ : SupportField G W.sites) (B : (j : ℕ) → Fin 4 × Site (S.cellNum j) → LieSpace hG)
    (S₂ : (j : ℕ) → Set (Fin 4 × Site (S.cellNum j))) (b₁ b₂ : ℝ) : Prop where
  /-- The sequence is one of `thm:minimiser` at the numbers `K`. -/
  fits : K.Fits D
  /-- The block size is at least `M_c`. -/
  eMc_le : eMc ≤ e
  /-- The separation is at least `27`. -/
  twentySeven_le : 27 ≤ R
  isCritical_left : IsCritical hr D W.sites hG K.a₀v V₁ U₁
  isCritical_right : IsCritical hr D W.sites hG K.a₀v V₂ U₂
  /-- `V₁` is regular with the constant `ε_⋆`. -/
  isRegularData : IsRegularData hr D W.sites V₁ (K.εStar Kd eMc)
  b₁_nonneg : 0 ≤ b₁
  b₂_nonneg : 0 ≤ b₂
  /-- `V₂ = e^{iB} V₁` on the layers in `W`. -/
  eqOnLayers : V₂.EqOnLayers D W.sites (Data.expMul hG B V₁)
  norm_le_of_notMem : ∀ j (hj : j ≤ S.k), ∀ b ∈ D.layerBonds j hj, b ∉ S₂ j →
    ‖LieSpace.val (B j b)‖ ≤ b₁
  norm_le_of_mem : ∀ j (hj : j ≤ S.k), ∀ b ∈ D.layerBonds j hj, b ∈ S₂ j →
    ‖LieSpace.val (B j b)‖ ≤ b₂

/-- **The smallness conditions of `lem:two-averages`** (Core) on the numbers `α`, `b₁`, `b₂`, for
the threshold `c` (the Core's `min {c_gm, c'_4}`), with that of `lem:two-minimisers`(ii). -/
structure IsTwoAveragesSmall (K : MinimiserConstants G r L) (Q : LocalisedBackgroundConstants)
    (c α b₁ b₂ : ℝ) : Prop where
  α_le : α ≤ c
  /-- `b₁ + b₂ ≤ 8 C_s B₃ a_∘`. -/
  add_le : b₁ + b₂ ≤ 8 * Q.Cs * K.B₃ * Q.aCirc
  /-- `2 C_c (b₁ + b₂) < c`. -/
  mul_add_lt : 2 * Q.Cc * (b₁ + b₂) < c

/-- **`lem:two-averages`** (Core, `eq:two-averages`) at the numbers `K` of `thm:minimiser`, the
block size `M_c = L^{eMc}`, the numbers `Kd` of `thm:background-field`, the numbers `Q` of
`lem:localised-background` and the threshold `c`, the Core's `min {c_gm, c'_4}`.  In the setting of
`lem:two-minimisers`(ii) (`IsTwoMinimisersSetting`) let `U₁` and `U₂` be in the axial gauge of the
mean transports, and let `α`, `b₁` and `b₂` be small (`IsTwoAveragesSmall`).  Let `b` be a bond of
`T^{(i)}` whose blocks `B^i(b)` lie in `W`, where the plaquettes of `U₁` are at most
`α (a₀/a_i)²`, and let the ends of `b` (with their blocks) lie in cells of points `y` of layers of
indices `≥ i`, at a weighted distance `≥ d` from the ends of the bonds of `S₂`.  Then

`‖M^i(U₂)(b) M^i(U₁)(b)⁻¹ - 1‖ ≤ 2 K₃ C_c (b₁ + e^{-½ δ₂ d} b₂)`, `K₃ = 2 C_gm + C'_3`.

The configurations are continued off `W` by the datum `V₀` of their data; the averages at `b` read
the bonds of `B^i(b) ⊆ W` only. -/
def TwoAveragesComparison (K : MinimiserConstants G r L) (hr : G.IsLogRadius r)
    (hG : G.LieInput) (eMc : ℕ) (Kd : BackgroundFieldNumbers) (Q : LocalisedBackgroundConstants)
    (c : ℝ) : Prop :=
  ∀ ⦃S : Scales⦄ ⦃e : ℕ⦄ ⦃he : e ≤ S.mT⦄ ⦃R : ℕ⦄ [NeZero R] ⦃D : DomainSeq S e he R⦄
    ⦃heM₁ : K.eM₁ ≤ S.mT + S.k⦄ (W : D.Support K.eM₁ heM₁ K.R₂) ⦃V₁ V₂ : Data G S⦄
    ⦃U₁ U₂ : SupportField G W.sites⦄ ⦃B : (j : ℕ) → Fin 4 × Site (S.cellNum j) → LieSpace hG⦄
    ⦃S₂ : (j : ℕ) → Set (Fin 4 × Site (S.cellNum j))⦄ ⦃b₁ b₂ : ℝ⦄,
    K.IsTwoMinimisersSetting hr hG eMc Kd W V₁ V₂ U₁ U₂ B S₂ b₁ b₂ →
    D.IsAxialGaugeOn W.sites (TransportRule.mean S hr hG) hr V₁ U₁ →
    D.IsAxialGaugeOn W.sites (TransportRule.mean S hr hG) hr V₂ U₂ →
    ∀ (i : ℕ) (hi : i ≤ S.k) (b : Fin 4 × Site (S.cellNum i)) (α d : ℝ),
      K.IsTwoAveragesSmall Q c α b₁ b₂ →
      S.bondCells hi b ⊆ W.sites →
      (∀ p ∈ plaquettesIn (S.bondCells hi b),
        (plaqDev (U₁.extend V₁.background) p : ℝ) ≤ α * (S.spacing 0 / S.spacing i) ^ 2) →
      (∀ z ∈ bondEnds b, i ≤ D.toDomSeq.sc ((S.cells i hi).centre z)) →
      (∀ z ∈ bondEnds b, ∀ j (hj : j ≤ S.k), ∀ b' ∈ D.layerBonds j hj, b' ∈ S₂ j →
        ∀ y ∈ bondEnds b', d ≤ D.siteDist
          (SmallFieldBlocks.bc D.toDomSeq ((S.cells i hi).centre z)) ((S.cells j hj).centre y)) →
      bondDeviation (fieldAverage S hr i hi (U₂.extend V₂.background))
          (fieldAverage S hr i hi (U₁.extend V₁.background)) b ≤
        ENNReal.ofReal (2 * Q.K₃ * Q.Cc * (b₁ + Real.exp (-(Q.δ₂ / 2 * d)) * b₂))

variable {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ}
  {Kd : BackgroundFieldNumbers} {Q Q' : LocalisedBackgroundConstants}

/-- **`lem:two-averages` at weaker numbers**: larger `C_c` and `K₃`, a smaller room `C_s a_∘` for
`b₁ + b₂`, a smaller rate `δ₂` and a smaller threshold. -/
theorem TwoAveragesComparison.mono {c c' : ℝ} (h : K.TwoAveragesComparison hr hG eMc Kd Q c)
    (hCc : Q.Cc ≤ Q'.Cc) (hK₃ : Q.K₃ ≤ Q'.K₃) (ha : Q'.Cs * Q'.aCirc ≤ Q.Cs * Q.aCirc)
    (hδ : Q'.δ₂ ≤ Q.δ₂) (hc : c' ≤ c) : K.TwoAveragesComparison hr hG eMc Kd Q' c' := by
  intro S e he R _ D heM₁ W V₁ V₂ U₁ U₂ B S₂ b₁ b₂ hX hax₁ hax₂ i hi b α d hsm hbW hp hsc hd
  have hb₁ := hX.b₁_nonneg
  have hb₂ := hX.b₂_nonneg
  have := Q.Cc_nonneg
  have := Q'.Cc_nonneg
  have := Q.K₃_nonneg
  have := Q'.K₃_nonneg
  have hsm' : K.IsTwoAveragesSmall Q c α b₁ b₂ :=
    { α_le := hsm.α_le.trans hc
      add_le := hsm.add_le.trans (by nlinarith [mul_le_mul_of_nonneg_left ha K.B₃_nonneg])
      mul_add_lt := lt_of_le_of_lt (by gcongr) (hsm.mul_add_lt.trans_le hc) }
  refine (h W hX hax₁ hax₂ i hi b α (max d 0) hsm' hbW hp hsc fun z hz j hj b' hb' hS y hy ↦
      max_le (hd z hz j hj b' hb' hS y hy) (D.siteDist_nonneg _ _)).trans
    (ENNReal.ofReal_le_ofReal ?_)
  have hexp : Real.exp (-(Q.δ₂ / 2 * max d 0)) ≤ Real.exp (-(Q'.δ₂ / 2 * d)) := by
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    have h₁ : Q'.δ₂ * d ≤ Q'.δ₂ * max d 0 :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) Q'.δ₂_pos.le
    have h₂ : Q'.δ₂ * max d 0 ≤ Q.δ₂ * max d 0 := mul_le_mul_of_nonneg_right hδ (le_max_right _ _)
    linarith
  gcongr

/-- **The smallness conditions hold for all small `α`, `b₁` and `b₂`** (Core,
`lem:two-averages`). -/
theorem exists_forall_isTwoAveragesSmall (K : MinimiserConstants G r L)
    (Q : LocalisedBackgroundConstants) {c : ℝ} (hc : 0 < c) :
    ∃ a > (0 : ℝ), ∀ ⦃α b₁ b₂ : ℝ⦄, α ≤ a → b₁ ≤ a → b₂ ≤ a → K.IsTwoAveragesSmall Q c α b₁ b₂ := by
  have hQ : 0 < 8 * Q.Cs * K.B₃ * Q.aCirc :=
    mul_pos (mul_pos (mul_pos (by norm_num) Q.Cs_pos) K.B₃_pos) Q.aCirc_pos
  have hCc := Q.Cc_nonneg
  refine ⟨min c (min (8 * Q.Cs * K.B₃ * Q.aCirc / 2) (c / (4 * Q.Cc + 1))), by positivity,
    fun α b₁ b₂ hα h₁ h₂ ↦ ⟨hα.trans (min_le_left _ _), ?_, ?_⟩⟩
  · linarith [h₁.trans ((min_le_right _ _).trans (min_le_left _ _)),
      h₂.trans ((min_le_right _ _).trans (min_le_left _ _))]
  · set m := min c (min (8 * Q.Cs * K.B₃ * Q.aCirc / 2) (c / (4 * Q.Cc + 1)))
    have hm : m * (4 * Q.Cc + 1) ≤ c :=
      (le_div_iff₀ (by positivity)).1 ((min_le_right _ _).trans (min_le_right _ _))
    have hm₀ : 0 < m := by positivity
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hCc]

/-! ### The lemma -/

/-- **A configuration critical for the data `e^{iB} M^j(U₁)` in the axial gauge is the moved field**
(Core, the proof of `lem:two-averages`: "`U₂ = (e^{ia₀𝓗'} U₁)^w`"): let `V₂ = e^{iB} V₁` on the
layers in a support `W`, regular with a constant `0 ≤ ε₁ ≤ a^v_1`, `B₃ ε₁ ≤ a₀`, let `U₁` have the
averages `V₁` on the layers and be in the axial gauge, and `U₂` be critical in `𝔘_W(a^v_0)` for `V₂`
and in the axial gauge.  Then the move `(𝓗, w)` of `prop:comparison` takes `U₁` to `U₂`
(`IsComparisonMove.axialMinimiser_eq`). -/
theorem IsMinimalOrbit.eq_restrict_spacingMove (hK : K.IsMinimalOrbit hr hG) {S : Scales} {e : ℕ}
    {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R} (hD : K.Fits D)
    {heM₁ : K.eM₁ ≤ S.mT + S.k} (W : D.Support K.eM₁ heM₁ K.R₂) {V₁ V₂ : Data G S}
    {U₁ U₂ : SupportField G W.sites} {B : (j : ℕ) → Fin 4 × Site (S.cellNum j) → LieSpace hG}
    {a₀ δ C C' : ℝ} {H : Form1 N S.size} {hH : ∀ μ x, H μ x ∈ G.lie} {w : Site S.size → G.carrier}
    (hmove : IsComparisonMove hr hG D W.sites (U₁.extend 1) a₀ δ C C' B H hH w)
    (hU₁ : U₁ ∈ fieldsWithData hr D W.sites V₁)
    (hax₁ : D.IsAxialGaugeOn W.sites (TransportRule.mean S hr hG) hr V₁ U₁)
    (hU₂ : IsCritical hr D W.sites hG K.a₀v V₂ U₂)
    (hax₂ : D.IsAxialGaugeOn W.sites (TransportRule.mean S hr hG) hr V₂ U₂)
    (hV : V₂.EqOnLayers D W.sites (Data.expMul hG B V₁)) {ε₁ : ℝ} (hε₁₀ : 0 ≤ ε₁)
    (hε₁ : ε₁ ≤ K.a₁v) (ha₀ : K.B₃ * ε₁ ≤ a₀) (hreg : IsRegularData hr D W.sites V₂ ε₁) :
    U₂ = SupportField.restrict W.sites ((U₁.extend 1).spacingMove hH w) := by
  have hM := hK.minimiserHyp hD W
  have hW : D.HasCollar W.sites := W.hasCollar hD.two_le_R₂_mul
  -- the averages of `U₁`, continued by `1`, are `V₁` on the layers
  have havg : V₁.EqOnLayers D W.sites (Data.averages hr (U₁.extend 1)) := ⟨fun j hj b hb h₁ h₂ ↦ by
    rw [Data.averages_apply_of_le _ _ hj, ← hU₁ j hj b hb h₁ h₂]
    exact hM.containsLayerBlocks.fieldAverage_extend_eq hr subset_rfl U₁ _ _ hb h₁ h₂⟩
  have hV' := hV.trans (havg.expMul hG B)
  have hiff : ∀ {ε : ℝ}, IsRegularData hr D W.sites V₂ ε ↔ IsRegularData hr D W.sites
      (Data.expMul hG B (Data.averages hr (U₁.extend 1))) ε :=
    hV'.isRegularData_iff hD.two_mul_L_le hW
  rw [eq_axialMinimiser_of_isCritical hD.two_mul_L_le hM.containsLayerBlocks hM.containsΩOneBonds
      hM.minimalOrbit K.a₁v_pos.le (hreg.mono hε₁) hU₂ hax₂,
    axialMinimiser_congr_of_fieldsWithData_eq hiff (hM.containsLayerBlocks.fieldsWithData_congr hV')
      (DomainSeq.isAxialGaugeOn_congr_of_Ω_one_subset W.Ω_one_subset _ _)]
  exact hmove.axialMinimiser_eq ((DomainSeq.isAxialGauge_congr W.Ω_one_subset
    fun _ hb ↦ SupportField.extend_congr _ _ _ hb).1 hax₁) hM hε₁₀ hε₁ (hiff.1 hreg) ha₀

/-- **`lem:two-averages`** (Core): for a compact connected group and numbers `K` at which
`thm:minimiser` holds, there are numbers `Q` (of which the lemma reads `a_∘`, `C_c`, `C_s`, `C_gm`,
`C'_3` and the rate `δ₂` of `prop:comparison`) and a threshold `c > 0` such that, for all numbers
`Kd` of `thm:background-field` and every block size `M_c = L^{eMc}` beyond a bound, the lemma holds
(`TwoAveragesComparison`).  The numbers `Q` and `c` depend on `K` only.

The proof is the Core's.  `U₁` and `U₂` are the minimisers of their data in the axial gauge.  For
large `M_c` the constant `ε_⋆` is below the threshold `ε₁` of `prop:comparison`, and
`‖B‖ ≤ b₁ + b₂ ≤ ε₁`, so that the data `e^{iB} V₁` are regular (`thm:background-field`(iii)) and
`U₂ = (e^{ia₀𝓗} U₁)^w` (`eq_restrict_spacingMove`).  At the points of the blocks of `b`, by
`eq:comparison` with the two sets of bonds (`DomainSeq.RowSplitLE`), `a_i ‖𝓗‖ ≤ ρ` and
`‖w - 1‖ ≤ C_gm ρ`, `ρ = 2 C_c (b₁ + e^{-½ δ₂ d} b₂) < c`; and by
`prop:relative-average-order`(vi) and `bondDeviation_fieldAverage_le_of_eq_spacingMove` the
deviation is at most `(2 C_gm + C'_3) ρ`. -/
theorem IsMinimalOrbit.exists_twoAveragesComparison [ConnectedSpace G.carrier]
    (hK : K.IsMinimalOrbit hr hG) :
    ∃ (Q : LocalisedBackgroundConstants) (c : ℝ), 0 < c ∧ ∀ Kd : BackgroundFieldNumbers,
      ∀ᶠ eMc in atTop, K.TwoAveragesComparison hr hG eMc Kd Q c := by
  classical
  have hL := K.one_lt_L
  have hL₀ : (1 : ℝ) < L := by exact_mod_cast hL
  have hR₂ := K.twentyOne_mul_le_R₂
  have hB₃ := K.B₃_pos
  obtain ⟨Qc, hQc⟩ := K.hasRestrictionComparison hG hr
  obtain ⟨ϱ, C, hC, hcomp⟩ := hQc.exists_isComparisonMove (by omega)
  obtain ⟨cA, CA, hcA, hCA, hA⟩ := exists_isRegularData_expMul hr hG L
  obtain ⟨c, hc, C₃, hC₃, havg⟩ := exists_bondDeviation_fieldAverage_move_le hr L
  -- the threshold `ε₁` of the data
  obtain ⟨ε₁, hε₁, h₁, h₂, h₃, h₄, h₅, h₆⟩ : ∃ ε₁ > (0 : ℝ), ε₁ ≤ cA ∧ ε₁ ≤ Qc.ρ ∧
      CA * ε₁ ≤ K.a₁v ∧ K.B₃ * (CA * ε₁) ≤ Qc.a₀ ∧
      (L : ℝ) ^ 2 * (K.B₃ * ε₁) ≤ regAvgSmallConst G r L ∧
      2 * ((L : ℝ) ^ 2 * (K.B₃ * ε₁)) ≤ Qc.εMax := by
    have hsmall : ∀ (a : ℝ) {b : ℝ}, 0 < b → ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), a * ε ≤ b := by
      intro a b hb
      have h : Tendsto (fun ε : ℝ ↦ a * ε) (nhds 0) (nhds 0) := by
        simpa using (continuous_const_mul a).tendsto 0
      exact (tendsto_nhdsWithin_of_tendsto_nhds h).eventually_le_const hb
    obtain ⟨ε, h₀, h₁, h₂, h₃, h₄, h₅, h₆⟩ := ((eventually_mem_nhdsWithin (a := (0 : ℝ))
      (s := Set.Ioi 0)).and ((hsmall 1 hcA).and ((hsmall 1 Qc.ρ_pos).and ((hsmall CA K.a₁v_pos).and
      ((hsmall (K.B₃ * CA) Qc.a₀_pos).and ((hsmall ((L : ℝ) ^ 2 * K.B₃)
      (regAvgSmallConst_pos G hr.pos (zero_lt_one.trans hL))).and
      (hsmall (2 * (L : ℝ) ^ 2 * K.B₃) Qc.εMax_pos))))))).exists
    exact ⟨ε, h₀, by linarith, by linarith, h₃, by linarith, by linarith, by linarith⟩
  refine ⟨⟨ε₁ / (8 * K.B₃), C, 1, Qc.Ctm, C₃, Qc.δ₂, by positivity, hC, le_rfl, Qc.Ctm_pos.le, hC₃,
    Qc.δ₂_pos⟩, c, hc, fun Kd ↦ ?_⟩
  -- the block size: `27 M_c ≥ ϱ` and `ε_⋆ ≤ ε₁`
  have hpow : Tendsto (fun m : ℕ ↦ (L : ℝ) ^ m) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt hL₀
  have hstar : ∀ᶠ eMc in atTop, K.εStar Kd eMc ≤ ε₁ := by
    have : Tendsto (fun m : ℕ ↦ K.εStar Kd m) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        ((hpow.const_mul_atTop (by norm_num : (0 : ℝ) < 40)).atTop_mul_const Kd.Cd'_pos)
    exact this.eventually_le_const hε₁
  filter_upwards [hstar, hpow.eventually_ge_atTop ϱ] with eMc hε hϱ
  intro S e he R _ D heM₁ W V₁ V₂ U₁ U₂ B S₂ b₁ b₂ hX hax₁ hax₂ i hi b α d hsm hbW hp hsc hd
  obtain rfl : S.L = L := hX.fits.L_eq
  have hb₁ := hX.b₁_nonneg
  have hb₂ := hX.b₂_nonneg
  have hCA₀ : 0 ≤ CA := by linarith
  have hε₀ := (K.εStar_pos Kd eMc).le
  have hεa : K.εStar Kd eMc ≤ K.a₁v := by nlinarith
  have hsum : b₁ + b₂ ≤ ε₁ := hsm.add_le.trans_eq (by field_simp)
  have hM := hK.minimiserHyp hX.fits W
  -- the function `B`, taken `0` off the bonds of the layers
  let P : (j : ℕ) → Fin 4 × Site (S.cellNum j) → Prop := fun j b ↦ ∃ hj, b ∈ D.layerBonds j hj
  set B' : (j : ℕ) → Fin 4 × Site (S.cellNum j) → LieSpace hG := fun j b ↦
    if P j b then B j b else 0
  have hBon : ∀ j (hj : j ≤ S.k), ∀ b ∈ D.layerBonds j hj, B' j b = B j b := fun j hj b hb ↦
    ite_eq_left ⟨hj, hb⟩
  have hBle : ∀ j b, ‖LieSpace.val (B' j b)‖ ≤ b₁ + b₂ := fun j b ↦ by
    by_cases hb : P j b
    · obtain ⟨hj, hb⟩ := hb
      rw [hBon j hj b hb]
      by_cases hS : b ∈ S₂ j
      · linarith [hX.norm_le_of_mem j hj b hb hS]
      · linarith [hX.norm_le_of_notMem j hj b hb hS]
    · rw [show B' j b = 0 from ite_eq_right hb, map_zero, norm_zero]
      positivity
  have hV : V₂.EqOnLayers D W.sites (Data.expMul hG B' V₁) := ⟨fun j hj b hb h₁ h₂ ↦ by
    rw [hX.eqOnLayers.layer j hj b hb h₁ h₂, Data.expMul_apply, Data.expMul_apply, hBon j hj b hb]⟩
  -- the data `V₂` are regular
  have hR₂' : 5 < K.R₂ := by omega
  have hreg : IsRegularData hr D W.sites V₂ (CA * ε₁) :=
    (hV.isRegularData_iff hX.fits.two_mul_L_le (W.hasCollar hX.fits.two_le_R₂_mul)).2
      (hA rfl D hX.fits.two_mul_L_le W (one_le_two.trans K.two_le_eM₁) hR₂' hε₁.le h₁
        (hX.isRegularData.mono hε) B' fun j _ b _ _ _ ↦ (hBle j b).trans hsum)
  -- the move of `U₁`
  have hU₁ : U₁ = axialMinimiser hr D W.sites hG (TransportRule.mean S hr hG) K.a₀v K.a₁v V₁ :=
    eq_axialMinimiser_of_isCritical hX.fits.two_mul_L_le hM.containsLayerBlocks hM.containsΩOneBonds
      hM.minimalOrbit K.a₁v_pos.le (hX.isRegularData.mono hεa) hX.isCritical_left hax₁
  have hBε : K.B₃ * K.εStar Kd eMc ≤ K.B₃ * ε₁ := mul_le_mul_of_nonneg_left hε hB₃.le
  have hLsq : (0 : ℝ) < (S.L : ℝ) ^ 2 := by positivity
  have hset := hK.isComparisonSetting_axialMinimiser hX.fits hX.fits W W (fun _ ↦ subset_rfl)
    subset_rfl (TransportRule.mean S hr hG) (Q := Qc) hε₀ hεa (by nlinarith [mul_pos hB₃ hε₁])
    (by nlinarith) (by nlinarith) hX.isRegularData
  rw [← hU₁] at hset
  have hϱ' : ϱ ≤ ((R * S.L ^ e : ℕ) : ℝ) := hϱ.trans (by
    exact_mod_cast (Nat.pow_le_pow_right S.L_pos hX.eMc_le).trans
      (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero (NeZero.ne R))))
  obtain ⟨H, hH, w, hmove⟩ := hcomp D hX.fits heM₁ W hϱ' hset
    fun j b ↦ (hBle j b).trans (hsum.trans h₂)
  have hU₂ := hK.eq_restrict_spacingMove hX.fits W hmove hX.isCritical_left.1.2 hax₁
    hX.isCritical_right hax₂ hV (by positivity) h₃ h₄ hreg
  -- the points of the blocks of `b`, with the distance `max d 0`
  set ρ : ℝ := C * (b₁ + Real.exp (-(Qc.δ₂ / 2 * max d 0)) * b₂) with hρ
  have hsplit : ∀ z ∈ bondEnds b, ∀ x, (S.cells i hi).cubeOf x = z → i ≤ D.toDomSeq.sc x ∧
      D.RowSplitLE B' b₁ (max d 0) b₂ (SmallFieldBlocks.bc D.toDomSeq x) := by
    rintro z hz x rfl
    have hzW : (S.cells i hi).centre ((S.cells i hi).cubeOf x) ∈ W.sites := hbW (by
      rcases mem_bondEnds.1 hz with h | h <;> rw [h]
      exacts [S.centre_mem_bondCells_left hi b, S.centre_mem_bondCells_right hi b])
    have hsc' : i ≤ D.toDomSeq.sc x := (DomainSeq.IsDeep.of_cubeOf_eq (r := 0) (d := 0) hi
      W.Ω_one_subset ⟨hzW, hsc _ hz, DomainSeq.collarDistGE_zero _⟩ rfl).le_sc
    refine ⟨hsc', fun j hj b' hb' ↦ ?_⟩
    rw [hBon j hj b' hb', ← D.bc_centre_cubeOf hsc']
    by_cases hS : b' ∈ S₂ j
    · exact Or.inr ⟨max_le (hd _ hz j hj b' hb' hS _ (Sym2.mem_mk_left _ _))
        (D.siteDist_nonneg _ _), hX.norm_le_of_mem j hj b' hb' hS⟩
    · exact Or.inl (hX.norm_le_of_notMem j hj b' hb' hS)
  have hsplit' : ∀ x ∈ S.bondCells hi b, i ≤ D.toDomSeq.sc x ∧
      D.RowSplitLE B' b₁ (max d 0) b₂ (SmallFieldBlocks.bc D.toDomSeq x) := fun x hx ↦
    (Scales.mem_bondCells.1 hx).elim (hsplit _ (Sym2.mem_mk_left _ _) x)
      (hsplit _ (Sym2.mem_mk_right _ _) x)
  have hexp : Real.exp (-(Qc.δ₂ / 2 * max d 0)) ≤ 1 := Real.exp_le_one_iff.2 (by
    have := Qc.δ₂_pos
    have := le_max_right d 0
    simpa using by positivity)
  have hρ₀ : 0 ≤ ρ := by positivity
  have hρc : ρ < c := by
    have h₁ : ρ ≤ C * (b₁ + b₂) := by
      rw [hρ]
      gcongr
      exact mul_le_of_le_one_left hb₂ hexp
    have h₂ : 0 ≤ C * (b₁ + b₂) := by positivity
    have h₃ : 2 * C * (b₁ + b₂) < c := hsm.mul_add_lt
    linarith
  have hHρ : ∀ μ x, x ∈ S.bondCells hi b → x + unit _ μ ∈ S.bondCells hi b →
      S.spacing i * ‖H μ x‖ ≤ ρ := fun μ x hx _ ↦ by
    obtain ⟨hsc, hB⟩ := hsplit' x hx
    exact (mul_le_mul_of_nonneg_right (S.spacing_monotone hsc) (norm_nonneg _)).trans
      ((mul_norm_le_comparisonFieldSize _ H (S.spacing_pos _).le x μ).trans
        (hmove.size_le x b₁ _ b₂ hb₁ hb₂ hB))
  refine (bondDeviation_fieldAverage_le_of_eq_spacingMove (hH := hH) (w := w)
    (g := Qc.Ctm * ρ) (δ := C₃ * ρ) (fun μ x hx hx' ↦ ?_) (by positivity) (fun z hz ↦ ?_)
    (havg rfl hi _ b hsm.α_le hp H hH hHρ hρc)).trans (ENNReal.ofReal_le_ofReal ?_)
  · -- `U₂ = (e^{ia₀𝓗} U₁)^w` on the bonds of the blocks, which lie in `W`
    have hb : (μ, x) ∈ bondsIn W.sites := mem_bondsIn.2 ⟨hbW hx, hbW hx'⟩
    have h := congrFun (hU₂.trans (GField.restrict_spacingMove_congr
      (fun b hb ↦ SupportField.extend_congr 1 V₁.background U₁ hb) hH w)) ⟨(μ, x), hb⟩
    rw [SupportField.extend_of_mem _ _ hb, h]
    rfl
  · have hz' := hsplit z hz _ ((S.cells i hi).cubeOf_centre z)
    exact hmove.norm_gauge_sub_one_le _ b₁ _ b₂ hb₁ hb₂ hz'.2
  · have hK₃ : 0 ≤ 2 * Qc.Ctm + C₃ := by
      have := Qc.Ctm_pos
      positivity
    have hexp' : Real.exp (-(Qc.δ₂ / 2 * max d 0)) ≤ Real.exp (-(Qc.δ₂ / 2 * d)) :=
      Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left (le_max_left _ _)
        (half_pos Qc.δ₂_pos).le))
    change 2 * (Qc.Ctm * ρ) + C₃ * ρ ≤
      2 * (2 * Qc.Ctm + C₃) * C * (b₁ + Real.exp (-(Qc.δ₂ / 2 * d)) * b₂)
    calc 2 * (Qc.Ctm * ρ) + C₃ * ρ = (2 * Qc.Ctm + C₃) * ρ := by ring
      _ ≤ (2 * Qc.Ctm + C₃) * (2 * (C * (b₁ + Real.exp (-(Qc.δ₂ / 2 * d)) * b₂))) := by
          refine mul_le_mul_of_nonneg_left ?_ hK₃
          have : ρ ≤ C * (b₁ + Real.exp (-(Qc.δ₂ / 2 * d)) * b₂) := by rw [hρ]; gcongr
          linarith [hρ₀.trans this]
      _ = _ := by ring

/-- **Numbers which serve `lem:localised-background`, `lem:two-minimisers`(ii) and
`lem:two-averages` together** (Core, where these are the same numbers): for numbers `K` at which
`thm:minimiser` holds there are a rate `δ > 0` and a threshold `c > 0` such that, for all numbers
`Kd` of `thm:background-field` and every block size `M_c` beyond a bound, any numbers `Q` of
`lem:localised-background` can be weakened, with the rate `min δ₂ δ`, to numbers `Q'` of this lemma
at which `lem:two-averages` holds, and `lem:two-minimisers`(ii) if it holds at `Q`
(`eventually_exists_twoMinimisersComparison` has it at such `Q`). -/
theorem IsMinimalOrbit.exists_forall_twoAveragesComparison [ConnectedSpace G.carrier]
    (hK : K.IsMinimalOrbit hr hG) :
    ∃ δ > (0 : ℝ), ∃ c > (0 : ℝ), ∀ Kd : BackgroundFieldNumbers, ∀ᶠ eMc in atTop,
      ∀ Q : LocalisedBackgroundConstants, K.IsLocalisedBackgroundConstants hr hG eMc Q →
        ∃ Q' : LocalisedBackgroundConstants, Q'.δ₂ = min Q.δ₂ δ ∧
          K.IsLocalisedBackgroundConstants hr hG eMc Q' ∧
          (K.TwoMinimisersComparison hr hG eMc Kd Q → K.TwoMinimisersComparison hr hG eMc Kd Q') ∧
          K.TwoAveragesComparison hr hG eMc Kd Q' c := by
  obtain ⟨Q₀, c, hc, h⟩ := hK.exists_twoAveragesComparison
  obtain ⟨C₃, hC₃, c₃, hc₃, hB⟩ := hK.exists_movedAverageLe
  refine ⟨Q₀.δ₂, Q₀.δ₂_pos, c, hc, fun Kd ↦ ?_⟩
  filter_upwards [h Kd] with eMc h Q hQ
  have hB₃ := K.B₃_pos
  have := Q.Cs_pos
  have := Q₀.Cs_pos
  have := Q.Cc_nonneg
  have := Q.aCirc_pos
  have := Q₀.aCirc_pos
  have := Q₀.C₃'_nonneg
  set Cs := max Q.Cs Q₀.Cs with hCs
  set Cc := max Q.Cc Q₀.Cc with hCc
  have hCs₀ : 0 < Cs := lt_max_of_lt_left Q.Cs_pos
  have hCc₀ : 0 ≤ Cc := le_max_of_le_left Q.Cc_nonneg
  -- the threshold `a_∘`
  set a := min (min (Q.Cs * Q.aCirc / Cs) (Q₀.Cs * Q₀.aCirc / Cs))
    (min c₃ (c₃ / (4 * Cc * Cs * K.B₃ + 1))) with ha
  have ha₀ : 0 < a := by positivity
  have h₁ : Cs * a ≤ Q.Cs * Q.aCirc :=
    (le_div_iff₀' hCs₀).1 ((min_le_left _ _).trans (min_le_left _ _))
  have h₂ : Cs * a ≤ Q₀.Cs * Q₀.aCirc :=
    (le_div_iff₀' hCs₀).1 ((min_le_left _ _).trans (min_le_right _ _))
  have h₃ : a * (4 * Cc * Cs * K.B₃ + 1) ≤ c₃ :=
    (le_div_iff₀ (by positivity)).1 ((min_le_right _ _).trans (min_le_right _ _))
  have h₄ : a ≤ Q.aCirc := le_of_mul_le_mul_left
    (h₁.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) Q.aCirc_pos.le)) hCs₀
  let Q' : LocalisedBackgroundConstants :=
    { aCirc := a, Cc := Cc, Cs := Cs, Cgm := max Q.Cgm (Q₀.Cgm + Q₀.C₃' / 2), C₃' := C₃
      δ₂ := min Q.δ₂ Q₀.δ₂, aCirc_pos := ha₀, Cc_nonneg := hCc₀
      one_le_Cs := le_max_of_le_left Q.one_le_Cs, Cgm_nonneg := le_max_of_le_left Q.Cgm_nonneg
      C₃'_nonneg := hC₃, δ₂_pos := lt_min Q.δ₂_pos Q₀.δ₂_pos }
  refine ⟨Q', rfl,
    { mixedDataRegular := hQ.mixedDataRegular.mono h₄
      comparison := hQ.comparison.mono h₄ (le_max_left _ _) (le_max_left _ _) (le_max_left _ _)
        (min_le_left _ _)
      movedAverage := (hB eMc).mono ((min_le_right _ _).trans (min_le_left _ _)) ?_ },
    fun hT ↦ hT.mono (le_max_left _ _) h₁ (min_le_left _ _),
    h.mono (le_max_right _ _) ?_ h₂ (min_le_right _ _) le_rfl⟩
  · change 4 * Cc * Cs * (K.B₃ * a) * Real.exp (-(min Q.δ₂ Q₀.δ₂ / 2 * 0)) ≤ c₃
    rw [mul_zero, neg_zero, Real.exp_zero, mul_one]
    linarith
  · change 2 * Q₀.Cgm + Q₀.C₃' ≤ 2 * max Q.Cgm (Q₀.Cgm + Q₀.C₃' / 2) + C₃
    linarith [le_max_right Q.Cgm (Q₀.Cgm + Q₀.C₃' / 2)]

end MinimiserConstants

end WilsonLoop

end CoreLean

end
