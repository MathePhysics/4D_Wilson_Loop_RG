module

public import CoreLean.WilsonLoop.Core.CriticalFields
public import CoreLean.WilsonLoop.Core.MinimiserBoundaryParams
public import CoreLean.WilsonLoop.Core.MinimiserRegime
public import CoreLean.WilsonLoop.Core.PlaquetteComparison
public import CoreLean.WilsonLoop.Core.ScalesPlaquetteFactor
public import CoreLean.WilsonLoop.Core.SmallerSupport
public import CoreLean.WilsonLoop.Core.SmallerSupportExistence
public import CoreLean.WilsonLoop.Core.StepWorldThresholds

/-!
# Two minimisers of one sequence — `lem:two-minimisers`(ii)

The Core's `lem:two-minimisers`(ii) compares the plaquettes of two critical configurations `U₁`,
`U₂` on one support `W` of one sequence of domains, whose data differ by a small factor
`V₂ = e^{iB} V₁`: if `V₁` is regular with the constant `ε_⋆`, `‖B‖_∞ ≤ b₁` on a set `S₁` of the
bonds of the layers and `‖B‖_∞ ≤ b₂` on the others, `S₂`, with `b₁ + b₂ ≤ 8 C_s B₃ a_∘`, then for a
plaquette `p` of `W` whose corners lie in cells `Δ(y)` of points `y` of the layers of indices
at least `j`, with `(a_j/a_0)² |U₁(∂p) - 1| ≤ c_p`,

`(a_j/a_0)² |U₂(∂p) - 1| ≤ (a_j/a_0)² |U₁(∂p) - 1| + C_p C_c (b₁ + e^{-½ δ₂ d(p, S₂)} b₂)`,

with `C_p = 10`, `c_p = (512 √𝗇)⁻¹` and the weighted distance `d(p, S₂)` from the points `y` to the
ends of the bonds of `S₂` (`eq:two-minimisers`).  It is used by `lem:step-plaquettes` and
`lem:join-plaquettes`, the increments of the induction of `prop:history-regular`(ii).

The proof is that of the Core: the two fields are in the setting of `prop:comparison`, and their
plaquettes compare by `ComparisonConstants.ComparesAt.exists_plaqDev_le`.

## Main definitions

* `twoMinimisersThreshold`: the number `c_p = (512 √𝗇)⁻¹`.
* `MinimiserConstants.TwoMinimisersComparison`: `lem:two-minimisers`(ii) holds at the numbers
  `K` of `thm:minimiser`, the block size `M_c = L^{eMc}`, the numbers `Kd` of
  `thm:background-field` (through `ε_⋆`, `MinimiserConstants.εStar`) and the numbers `Q` of
  `lem:localised-background` (the threshold `a_∘`, `C_c`, `C_s` and the rate `δ₂`).

## Main statements

* `MinimiserConstants.TwoMinimisersComparison.mono`: the lemma at weaker numbers.
* `MinimiserConstants.TwoMinimisersComparison.withCs`: the lemma at a larger number `C_s`, with the
  threshold `a_∘` lowered (`LocalisedBackgroundConstants.withCs`).
* `MinimiserConstants.IsMinimalOrbit.exists_twoMinimisersComparison`: the lemma, for numbers `K` at
  which `thm:minimiser` holds and all numbers of `thm:background-field`.
* `MinimiserConstants.eventually_exists_twoMinimisersComparison`: the numbers of the lemma exist.

## Implementation notes

* **The sequences.**  The Core states the lemma for a sequence with the block size `M_c` and the
  separation `27`; its proof of `lem:step-plaquettes` applies it to the old sequence of a step,
  with a block size `M ≥ M_c` and a separation `R ≥ 27`, as "a sequence with the block size `M_c`
  and a separation of at least `27`".  The sequences `DomainSeq` carry their block size and
  separation, so the statement here is for every sequence with `M ≥ M_c` and `R ≥ 27` which fits
  the numbers `K` (`MinimiserConstants.Fits`), as `IsLocalisedBackgroundSetting` is.
* **The data.**  "Let `V₁` and `V₂` be their averages on the layers": a critical configuration for
  data `V` (`IsCritical`) has the averages `V` on the bonds of the layers with ends in `W`, which is
  all that the lemma reads of them.  The identity `V₂ = e^{iB} V₁` is asked on these bonds
  (`Data.EqOnLayers`).
* **The numbers.**  The Core's `ε_⋆`, `a_∘`, `C_c`, `C_s` and `δ₂` are those of results which are
  not formalised as numbers.  They are carried by `BackgroundFieldNumbers` and
  `LocalisedBackgroundConstants`, and proved to exist, as `IsLocalisedBackgroundConstants` is
  (`MinimiserConstants.IsMinimalOrbit.exists_isLocalisedBackgroundConstants`); the theorem names one
  threshold `a_∘` for this lemma and for `lem:localised-background`, as the Core does ("the
  threshold of this lemma and of `lem:localised-background`").  As in the Core, `Q` may depend on
  the block size `M_c`; the numbers `Kd` and the rate `δ₂` of `thm:background-field` do not.
  The numbers `Q` of `IsMinimalOrbit.exists_twoMinimisersComparison` do not depend on it either:
  only the bound of `M_c` depends on `Kd`, through `ε_⋆`.  The lemma is monotone in the numbers
  (`TwoMinimisersComparison.mono`).
* **The plaquettes** are measured by `plaqDev` and in the units `(a_j/a_0)² = L^{2j}` of
  `Label.LayerPlaquettesLE`; the configurations on `W` are continued off `W` by the datum `V₀`, as
  the backgrounds of the labels are (`Label.backgroundField`).

## References

* Core, `lem:two-minimisers`, `eq:a-star`, `eq:two-minimisers`, `thm:background-field`,
  `thm:minimiser`, `lem:localised-background`, `def:distance`.
-/

@[expose] public section

noncomputable section

open scoped Matrix.Norms.L2Operator
open _root_.CoreLean.GaugeGroup

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

/-- **The number `c_p = (512 √𝗇)⁻¹` of `lem:two-minimisers`** (Core): the bound
`(a_j/a_0)² |U₁(∂p) - 1| ≤ c_p` of the plaquette of the first configuration in (ii). -/
def twoMinimisersThreshold (N : ℕ) : ℝ :=
  (512 * Real.sqrt N)⁻¹

/-- `c_p > 0` for matrices of a positive size. -/
theorem twoMinimisersThreshold_pos [NeZero N] : 0 < twoMinimisersThreshold N := by
  have : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne N))
  unfold twoMinimisersThreshold
  positivity

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {L : ℕ}

/-- **The numbers of `lem:two-minimisers`(ii) with a larger `C_s`** (Core): the threshold `a_∘`
decreases so that `C_s a_∘` stays, as the comparison allows
(`MinimiserConstants.TwoMinimisersComparison.withCs`).  So `(Q.withCs c).Cs` is a number at least
the `C_s` of the Core, with the same room `C_s a_∘`.  The rate and `C_c` do not change. -/
def LocalisedBackgroundConstants.withCs (Q : LocalisedBackgroundConstants) (c : ℝ) :
    LocalisedBackgroundConstants :=
  { Q with
    Cs := max Q.Cs c
    aCirc := Q.Cs * Q.aCirc / max Q.Cs c
    aCirc_pos := div_pos (mul_pos Q.Cs_pos Q.aCirc_pos) (Q.Cs_pos.trans_le (le_max_left _ _))
    one_le_Cs := Q.one_le_Cs.trans (le_max_left _ _) }

namespace LocalisedBackgroundConstants

variable (Q : LocalisedBackgroundConstants) (c : ℝ)

@[simp]
theorem withCs_Cs : (Q.withCs c).Cs = max Q.Cs c :=
  rfl

@[simp]
theorem withCs_Cc : (Q.withCs c).Cc = Q.Cc :=
  rfl

@[simp]
theorem withCs_δ₂ : (Q.withCs c).δ₂ = Q.δ₂ :=
  rfl

/-- The room `C_s a_∘` of `lem:two-minimisers`(ii) (Core) stays. -/
theorem Cs_mul_aCirc_withCs : (Q.withCs c).Cs * (Q.withCs c).aCirc = Q.Cs * Q.aCirc :=
  mul_div_cancel₀ _ (Q.Cs_pos.trans_le (le_max_left _ _)).ne'

end LocalisedBackgroundConstants

namespace MinimiserConstants

/-- **`lem:two-minimisers`(ii)** (Core, `eq:two-minimisers`) at the numbers `K` of `thm:minimiser`,
the block size `M_c = L^{eMc}`, the numbers `Kd` of `thm:background-field` and the numbers `Q` of
`lem:localised-background`.  Let `D` be a sequence of domains with a block size `M ≥ M_c` and a
separation `R ≥ 27` which fits `K`, and `W` a support of it.  Let `U₁`, `U₂` be configurations on
`W` which are critical in `𝔘_W(a^v_0)` for data `V₁`, `V₂`, where `V₁` is regular with the constant
`ε_⋆` (`MinimiserConstants.εStar`) and `V₂ = e^{iB} V₁` on the bonds of the layers in `W`, for a
function `B` on the bonds with values in `𝔤` with `‖B‖_∞ ≤ b₁` on the bonds of the layers off a set
`S₂` and `‖B‖_∞ ≤ b₂` on those of `S₂`, `b₁, b₂ ≥ 0`, `b₁ + b₂ ≤ 8 C_s B₃ a_∘` (`a_∘ = Q.aCirc`).
The Core's `b₁`, `b₂` are bounds of norms, nonnegative; without the sign the statement would be
false when `S₂` holds all the bonds of the layers (or none), with `B = 0` and `b₁ < 0` (or
`b₂ < 0`).  Let `p` be a
plaquette with its corners in `W` and in cells of points `y` of the layers of indices at least `j`,
with `(a_j/a_0)² |U₁(∂p) - 1| ≤ c_p`, and let `d` be at most the weighted distance from the points
`y` (the centres of the blocks of the corners, `SmallFieldBlocks.bc`) to the ends of the bonds of
`S₂`.  Then

`(a_j/a_0)² |U₂(∂p) - 1| ≤ (a_j/a_0)² |U₁(∂p) - 1| + 10 C_c (b₁ + e^{-½ δ₂ d} b₂)`.

The configurations are continued off `W` by the datum `V₀` of their data. -/
def TwoMinimisersComparison (K : MinimiserConstants G r L) (hr : G.IsLogRadius r)
    (hG : G.LieInput) (eMc : ℕ) (Kd : BackgroundFieldNumbers) (Q : LocalisedBackgroundConstants) :
    Prop :=
  ∀ ⦃S : Scales⦄ ⦃e : ℕ⦄ ⦃he : e ≤ S.mT⦄ ⦃R : ℕ⦄ [NeZero R] ⦃D : DomainSeq S e he R⦄
    ⦃heM₁ : K.eM₁ ≤ S.mT + S.k⦄ (W : D.Support K.eM₁ heM₁ K.R₂), K.Fits D → eMc ≤ e → 27 ≤ R →
    ∀ ⦃V₁ V₂ : Data G S⦄ ⦃U₁ U₂ : SupportField G W.sites⦄,
      IsCritical hr D W.sites hG K.a₀v V₁ U₁ → IsCritical hr D W.sites hG K.a₀v V₂ U₂ →
      IsRegularData hr D W.sites V₁ (K.εStar Kd eMc) →
      ∀ (B : (j : ℕ) → Fin 4 × Site (S.cellNum j) → LieSpace hG)
        (S₂ : (j : ℕ) → Set (Fin 4 × Site (S.cellNum j))) (b₁ b₂ : ℝ), 0 ≤ b₁ → 0 ≤ b₂ →
        V₂.EqOnLayers D W.sites (Data.expMul hG B V₁) →
        (∀ i (hi : i ≤ S.k), ∀ b ∈ D.layerBonds i hi, b ∉ S₂ i → ‖LieSpace.val (B i b)‖ ≤ b₁) →
        (∀ i (hi : i ≤ S.k), ∀ b ∈ D.layerBonds i hi, b ∈ S₂ i → ‖LieSpace.val (B i b)‖ ≤ b₂) →
        b₁ + b₂ ≤ 8 * Q.Cs * K.B₃ * Q.aCirc →
        ∀ (j : ℕ) (x : Site S.size) (μ ν : Fin 4) (d : ℝ), plaqCorners x μ ν ⊆ W.sites →
          (∀ z ∈ plaqCorners x μ ν, j ≤ D.toDomSeq.sc z) →
          ((S.L : ℝ) ^ j) ^ 2 * plaqDev (U₁.extend V₁.background) (x, μ, ν) ≤
            twoMinimisersThreshold N →
          (∀ z ∈ plaqCorners x μ ν, ∀ i (hi : i ≤ S.k), ∀ b ∈ D.layerBonds i hi, b ∈ S₂ i →
            ∀ y ∈ bondEnds b,
              d ≤ D.siteDist (SmallFieldBlocks.bc D.toDomSeq z) ((S.cells i hi).centre y)) →
          ((S.L : ℝ) ^ j) ^ 2 * plaqDev (U₂.extend V₂.background) (x, μ, ν) ≤
            ((S.L : ℝ) ^ j) ^ 2 * plaqDev (U₁.extend V₁.background) (x, μ, ν) +
              10 * Q.Cc * (b₁ + Real.exp (-(Q.δ₂ / 2 * d)) * b₂)

/-- **`lem:two-minimisers`(ii) at weaker numbers**: a larger `C_c`, a smaller room `C_s a_∘` for
`b₁ + b₂` and a smaller rate `δ₂`.  For the rate, (ii) is applied at the distance `max d 0`, the
weighted distance being nonnegative, and `b₂ ≥ 0`. -/
theorem TwoMinimisersComparison.mono {K : MinimiserConstants G r L} {hr : G.IsLogRadius r}
    {hG : G.LieInput} {eMc : ℕ} {Kd : BackgroundFieldNumbers} {Q Q' : LocalisedBackgroundConstants}
    (h : K.TwoMinimisersComparison hr hG eMc Kd Q) (hCc : Q.Cc ≤ Q'.Cc)
    (ha : Q'.Cs * Q'.aCirc ≤ Q.Cs * Q.aCirc) (hδ : Q'.δ₂ ≤ Q.δ₂) :
    K.TwoMinimisersComparison hr hG eMc Kd Q' := by
  intro S e he R _ D heM₁ W hD heMc hR V₁ V₂ U₁ U₂ hU₁ hU₂ hV₁ B S₂ b₁ b₂ hb₁ hb₂ hEq hB₁ hB₂
    hsum j x μ ν d hW hj hp hd
  have hroom : 8 * Q'.Cs * K.B₃ * Q'.aCirc ≤ 8 * Q.Cs * K.B₃ * Q.aCirc := by
    nlinarith [mul_le_mul_of_nonneg_left ha (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) K.B₃_nonneg)]
  refine (h W hD heMc hR hU₁ hU₂ hV₁ B S₂ b₁ b₂ hb₁ hb₂ hEq hB₁ hB₂ (hsum.trans hroom) j x μ ν
    (max d 0) hW hj hp fun z hz i hi b hb hbS y hy ↦
      max_le (hd z hz i hi b hb hbS y hy) (D.siteDist_nonneg _ _)).trans ?_
  have hexp : Real.exp (-(Q.δ₂ / 2 * max d 0)) ≤ Real.exp (-(Q'.δ₂ / 2 * d)) := by
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    have h₁ : Q'.δ₂ * d ≤ Q'.δ₂ * max d 0 :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) Q'.δ₂_pos.le
    have h₂ : Q'.δ₂ * max d 0 ≤ Q.δ₂ * max d 0 := mul_le_mul_of_nonneg_right hδ (le_max_right _ _)
    linarith
  have hb : 0 ≤ b₁ + Real.exp (-(Q.δ₂ / 2 * max d 0)) * b₂ := by positivity
  have hmul : 10 * Q.Cc * (b₁ + Real.exp (-(Q.δ₂ / 2 * max d 0)) * b₂) ≤
      10 * Q'.Cc * (b₁ + Real.exp (-(Q'.δ₂ / 2 * d)) * b₂) :=
    mul_le_mul (by linarith) (by gcongr) hb (by linarith [Q.Cc_nonneg])
  linarith

/-- `lem:two-minimisers`(ii) at the numbers with a larger `C_s`. -/
theorem TwoMinimisersComparison.withCs {K : MinimiserConstants G r L} {hr : G.IsLogRadius r}
    {hG : G.LieInput} {eMc : ℕ} {Kd : BackgroundFieldNumbers} {Q : LocalisedBackgroundConstants}
    (h : K.TwoMinimisersComparison hr hG eMc Kd Q) (c : ℝ) :
    K.TwoMinimisersComparison hr hG eMc Kd (Q.withCs c) :=
  h.mono le_rfl (Q.Cs_mul_aCirc_withCs c).le le_rfl

/-- **A critical field for regular data is in the setting of `prop:comparison`** (Core, the proof of
`lem:two-minimisers`(ii), with `thm:minimiser`(ii) on the support): at numbers `K` at which
`thm:minimiser` holds, a critical field of `𝔘_W(a^v_0)` for data regular with `ε ≤ a^v_1` is a gauge
transform of a field of `𝔘_W(B₃ε)`, so that it is critical in the class of the comparison and its
averages are regular with the constant `2L²B₃ε`. -/
theorem IsMinimalOrbit.isComparisonSetting_of_isCritical {K : MinimiserConstants G r L}
    {hr : G.IsLogRadius r} {hG : G.LieInput} (hK : K.IsMinimalOrbit hr hG) {S : Scales} {e : ℕ}
    {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R} (hD : K.Fits D)
    {heM₁ : K.eM₁ ≤ S.mT + S.k} (W : D.Support K.eM₁ heM₁ K.R₂) {V : Data G S}
    {U : SupportField G W.sites} (hU : IsCritical hr D W.sites hG K.a₀v V U) {ε : ℝ}
    {Q : ComparisonConstants} (hε : 0 ≤ ε) (hε₁ : ε ≤ K.a₁v) (h₁ : K.B₃ * ε ≤ Q.a₀)
    (h₂ : (S.L : ℝ) ^ 2 * (K.B₃ * ε) ≤ regAvgSmallConst G r S.L)
    (h₃ : 2 * ((S.L : ℝ) ^ 2 * (K.B₃ * ε)) ≤ Q.εMax) (hV : IsRegularData hr D W.sites V ε) :
    IsComparisonSetting hG hr D W.sites D W.sites V U Q (2 * ((S.L : ℝ) ^ 2 * (K.B₃ * ε))) := by
  obtain ⟨U₀, hU₀, -, horb⟩ := (hK.minimiserHyp hD W).minimalOrbit.criticalOrbit V ε hε hε₁ hV
  have hmem : U ∈ MulAction.orbit (D.detGauges G) U₀ := horb ▸ hU
  obtain ⟨u, -, hu⟩ := DomainSeq.mem_orbit_detGauges_iff.1 hmem
  have hreg : U ∈ regularFields D W.sites hG (K.B₃ * ε) := hu ▸ gauge_mem_regularFields hU₀ u
  have h0 : 0 ≤ K.B₃ * ε := mul_nonneg K.B₃_nonneg hε
  exact ⟨hD.two_mul_L_le, fun _ ↦ subset_rfl, W.hasCollar hD.two_le_R₂_mul, subset_rfl,
    hU.of_mem_regularFields (regularFields_mono h₁ hreg), by positivity, h₃,
    isRegularData_averages_extend_of_mem_regularFields hr D hD.two_mul_L_le
      (W.hasCollar hD.two_le_R₂_mul) D (fun _ ↦ subset_rfl) subset_rfl hG h0 h₂ hreg 1⟩

/-- **`lem:two-minimisers`(ii)** (Core): for a compact connected group and numbers `K` at which
`thm:minimiser` holds there are numbers `Q` of `lem:localised-background`, with
`8 C_s B₃ a_∘ ≤ r_G`, such that for all numbers `Kd` of `thm:background-field` and every block size
`M_c = L^{eMc}` beyond a bound, (ii) holds with them (`TwoMinimisersComparison`), and
`lem:localised-background` too (`IsLocalisedBackgroundConstants`).

The two fields are in the setting of `prop:comparison` (`isComparisonSetting_of_isCritical`): the
data `V₁` are regular with `ε_⋆`, which is small for a large `M_c`, and `V₂ = e^{iB}V₁` with a small
`B` are regular by `thm:background-field`(iii) (`exists_isRegularData_expMul`).  So the plaquettes
of the two fields compare by `ComparisonConstants.ComparesAt.exists_plaqDev_le`, with the bonds
outside `S₂` as the bonds of the deviation `b₁` and the others at the weighted distance `d`. -/
theorem IsMinimalOrbit.exists_twoMinimisersComparison [ConnectedSpace G.carrier]
    {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}
    (hK : K.IsMinimalOrbit hr hG) :
    ∃ Q : LocalisedBackgroundConstants, 8 * Q.Cs * K.B₃ * Q.aCirc ≤ r ∧
      ∀ Kd : BackgroundFieldNumbers, ∀ᶠ eMc in Filter.atTop,
        K.IsLocalisedBackgroundConstants hr hG eMc Q ∧
          K.TwoMinimisersComparison hr hG eMc Kd Q := by
  have hL := K.one_lt_L
  have hL₀ : (1 : ℝ) < L := by exact_mod_cast hL
  have hR₂ := K.twentyOne_mul_le_R₂
  have hB₃ := K.B₃_pos
  obtain ⟨Qc, hQc⟩ := K.hasRestrictionComparison hG hr
  obtain ⟨ϱ, C, hC, hcomp⟩ := hQc.exists_plaqDev_le (by omega)
  obtain ⟨cA, CA, hcA, hCA, hA⟩ := exists_isRegularData_expMul hr hG L
  obtain ⟨a', ha', hreg⟩ := hK.exists_mixedDataRegular
  obtain ⟨Q₀, eMc₀, hδ, hQ₀⟩ := hK.exists_localisedComparison_of_comparesAt hQc
  obtain ⟨C₃', hC₃', c, hc, hmov⟩ := hK.exists_movedAverageLe
  -- the threshold `ε₁` of the data
  obtain ⟨ε₁, hε₁, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ : ∃ ε₁ > (0 : ℝ), ε₁ ≤ cA ∧ 2 * ε₁ ≤ Qc.ρ ∧
      CA * ε₁ ≤ K.a₁v ∧ K.B₃ * (CA * ε₁) ≤ Qc.a₀ ∧
      (L : ℝ) ^ 2 * (K.B₃ * (CA * ε₁)) ≤ regAvgSmallConst G r L ∧
      2 * ((L : ℝ) ^ 2 * (K.B₃ * (CA * ε₁))) ≤ Qc.εMax ∧ ε₁ ≤ r ∧ 4 * C * ε₁ ≤ 1 / 512 := by
    obtain ⟨ε, h₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ := ((eventually_mem_nhdsWithin (a := (0 : ℝ))
      (s := Set.Ioi 0)).and ((eventually_mul_le_nhdsGT 1 hcA).and
      ((eventually_mul_le_nhdsGT 2 Qc.ρ_pos).and ((eventually_mul_le_nhdsGT CA K.a₁v_pos).and
      ((eventually_mul_le_nhdsGT (K.B₃ * CA) Qc.a₀_pos).and
      ((eventually_mul_le_nhdsGT ((L : ℝ) ^ 2 * K.B₃ * CA)
        (regAvgSmallConst_pos G hr.pos (zero_lt_one.trans hL))).and
      ((eventually_mul_le_nhdsGT (2 * (L : ℝ) ^ 2 * K.B₃ * CA) Qc.εMax_pos).and
      ((eventually_mul_le_nhdsGT 1 hr.pos).and (eventually_mul_le_nhdsGT (4 * C)
        (by norm_num : (0 : ℝ) < 1 / 512)))))))))).exists
    exact ⟨ε, h₀, by linarith only [h₁], h₂, h₃, by linarith only [h₄], by linarith only [h₅],
      by linarith only [h₆], by linarith only [h₇], h₈⟩
  -- the numbers
  have hCs := Q₀.Cs_pos
  set Cc := max Q₀.Cc (4 * C) with hCc
  have hCc₀ : 0 ≤ Cc := Q₀.Cc_nonneg.trans (le_max_left _ _)
  set a := min (min Q₀.aCirc a')
    (min c (min (c / (4 * Cc * Q₀.Cs * K.B₃ + 1)) (ε₁ / (8 * Q₀.Cs * K.B₃)))) with ha
  have ha₀ : 0 < a := lt_min (lt_min Q₀.aCirc_pos ha')
    (lt_min hc (lt_min (by positivity) (by positivity)))
  have haε : 8 * Q₀.Cs * K.B₃ * a ≤ ε₁ := by
    have : a ≤ ε₁ / (8 * Q₀.Cs * K.B₃) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    rwa [le_div_iff₀' (by positivity)] at this
  have hac : 4 * Cc * Q₀.Cs * (K.B₃ * a) ≤ c := by
    have : a ≤ c / (4 * Cc * Q₀.Cs * K.B₃ + 1) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    rw [le_div_iff₀' (by positivity)] at this
    linarith only [this, ha₀]
  refine ⟨⟨a, Cc, Q₀.Cs, Q₀.Cgm, C₃', Q₀.δ₂, ha₀, hCc₀, Q₀.one_le_Cs, Q₀.Cgm_nonneg, hC₃',
    Q₀.δ₂_pos⟩, haε.trans h₇, fun Kd ↦ ?_⟩
  -- the block size: `27 M_c ≥ ϱ` and `ε_⋆ ≤ ε₁`
  have hpow : Filter.Tendsto (fun m : ℕ ↦ (L : ℝ) ^ m) Filter.atTop Filter.atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hL₀
  have hstar : ∀ᶠ eMc in Filter.atTop, K.εStar Kd eMc ≤ ε₁ :=
    (tendsto_const_nhds.div_atTop ((hpow.const_mul_atTop
      (by norm_num : (0 : ℝ) < 40)).atTop_mul_const Kd.Cd'_pos)).eventually_le_const hε₁
  filter_upwards [hstar, hpow.eventually_ge_atTop ϱ, Filter.eventually_ge_atTop eMc₀]
    with eMc hε hϱ heMc₀
  refine ⟨⟨(hreg eMc).mono ((min_le_left _ _).trans (min_le_right _ _)),
    (hQ₀ eMc heMc₀).mono ((min_le_left _ _).trans (min_le_left _ _)) (le_max_left _ _) le_rfl le_rfl
      le_rfl, (hmov eMc).mono ((min_le_right _ _).trans (min_le_left _ _)) ?_⟩, ?_⟩
  · simpa only [LocalisedBackgroundConstants.ρ, mul_zero, neg_zero, Real.exp_zero, mul_one]
      using hac
  intro S e he R _ D heM₁ W hD heMc hR V₁ V₂ U₁ U₂ hU₁ hU₂ hV₁ B S₂ b₁ b₂ hb₁ hb₂ hEq hB₁ hB₂ hsum
    j x μ ν d hpW hj hp hd
  obtain rfl : S.L = L := hD.L_eq
  have hRM := hD.two_mul_L_le
  have hcol := W.hasCollar hD.two_le_R₂_mul
  have hblocks := hcol.containsLayerBlocks hRM
  replace hsum : b₁ + b₂ ≤ ε₁ := hsum.trans haε
  have hCε : ε₁ ≤ CA * ε₁ := le_mul_of_one_le_left hε₁.le (by linarith only [hCA])
  -- both data are regular
  have hV₁' : IsRegularData hr D W.sites V₁ ε₁ := hV₁.mono hε
  have hV₂' : IsRegularData hr D W.sites V₂ (CA * ε₁) := by
    refine (hEq.isRegularData_iff hRM hcol).2 (hA rfl D hRM W (one_le_two.trans K.two_le_eM₁)
      (by have := S.L_pos; omega) hε₁.le h₁ hV₁' B fun i hi b hb _ _ ↦ ?_)
    by_cases hS : b ∈ S₂ i
    · exact (hB₂ i hi b hb hS).trans (by linarith only [hsum, hb₁])
    · exact (hB₁ i hi b hb hS).trans (by linarith only [hsum, hb₂])
  have hC0 : 0 ≤ CA * ε₁ := hε₁.le.trans hCε
  have hX₁ := hK.isComparisonSetting_of_isCritical hD W hU₁ hC0 h₃ h₄ h₅ h₆ (hV₁'.mono hCε)
  have hX₂ := hK.isComparisonSetting_of_isCritical hD W hU₂ hC0 h₃ h₄ h₅ h₆ hV₂'
  -- the averages of the two fields are the data, so that they differ by `e^{iB}`
  have hav : ∀ {V : Data G S} {U : SupportField G W.sites}, IsCritical hr D W.sites hG K.a₀v V U →
      V.EqOnLayers D W.sites (Data.averages hr (U.extend 1)) := fun {V U} hU ↦
    Data.EqOnLayers.trans ⟨fun i hi b hb hc₁ hc₂ ↦ by
      rw [Data.averages_apply_of_le hr _ hi]
      exact (hU.1.2 i hi b hb hc₁ hc₂).symm⟩
      (hblocks.averages_extend_eqOnLayers hr subset_rfl U V.background 1)
  have hdev : ∀ i (hi : i ≤ S.k), ∀ b ∈ D.layerBonds i hi, (S.cells i hi).centre b.2 ∈ W.sites →
      (S.cells i hi).centre (b.2 + unit _ b.1) ∈ W.sites →
      bondDeviation (Data.averages hr (U₂.extend 1) i) (Data.averages hr (U₁.extend 1) i) b ≤
        ENNReal.ofReal ‖LieSpace.val (B i b)‖ := fun i hi b hb hc₁ hc₂ ↦ by
    have e₂ := (hav hU₂).layer i hi b hb hc₁ hc₂
    have e₁ := (hav hU₁).layer i hi b hb hc₁ hc₂
    have e₃ := hEq.layer i hi b hb hc₁ hc₂
    rw [bondDeviation_eq_ofReal, ← e₂, ← e₁, e₃, Data.expMul_apply, mul_inv_cancel_right]
    exact ENNReal.ofReal_le_ofReal (LieSpace.norm_expChart_sub_one_le _)
  -- the plaquettes read the bonds of `W` only
  have hext : ∀ (U : SupportField G W.sites) (E : GField G S.size),
      plaqDev (U.extend E) (x, μ, ν) = plaqDev (U.extend 1) (x, μ, ν) := fun U E ↦
    plaqDev_congr fun b hb ↦ by
      simp only [GField.toConfig, SupportField.extend_of_mem _ _ (bondsIn_mono hpW hb)]
  rw [hext, hext U₁] at *
  set α := ((S.L : ℝ) ^ j) ^ 2 * (plaqDev (U₁.extend 1) (x, μ, ν) : ℝ) with hα
  have hLj : (0 : ℝ) < ((S.L : ℝ) ^ j) ^ 2 := by have := S.L_pos; positivity
  have hsp : (S.spacing 0 / S.spacing j) ^ 2 = (((S.L : ℝ) ^ j) ^ 2)⁻¹ := by
    rw [Scales.spacing_zero_div_sq_eq_inv, pow_right_comm]
  set E := Real.exp (-(Qc.δ₂ / 2 * max d 0)) with hE
  have hE₀ : 0 < E := Real.exp_pos _
  have hδp := Qc.δ₂_pos
  have hE₁ : E ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
  have hE₂ : E ≤ Real.exp (-(Q₀.δ₂ / 2 * d)) := by
    rw [hδ]
    exact Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left (le_max_left _ _)
      (by positivity)))
  have hEb : b₁ + E * (b₁ + b₂) ≤ 2 * (b₁ + E * b₂) := by
    have h1 := mul_le_mul_of_nonneg_right hE₁ hb₁
    have h2 := mul_nonneg hE₀.le hb₂
    linarith only [h1, h2]
  have hEb₂ : E * b₂ ≤ b₂ := mul_le_of_le_one_left hb₂ hE₁
  have hπ := Real.pi_le_four
  have hEb₀ : 0 ≤ b₁ + E * b₂ := by positivity
  have hαN : Real.sqrt N * α ≤ 1 / 512 := by
    have hN : (0 : ℝ) < Real.sqrt N := Real.sqrt_pos.2 (Nat.cast_pos.2 (NeZero.pos N))
    refine (mul_le_mul_of_nonneg_left hp hN.le).trans_eq ?_
    rw [twoMinimisersThreshold]
    field_simp
  have hρ : Real.pi / 2 * C * (b₁ + E * (b₁ + b₂)) ≤ 1 / 512 := by
    have h1 : Real.pi / 2 * C * (b₁ + E * (b₁ + b₂)) ≤ 2 * C * (2 * ε₁) := by
      refine mul_le_mul (mul_le_mul_of_nonneg_right (by linarith only [hπ]) hC) ?_ (by positivity)
        (by positivity)
      linarith only [hEb, hEb₂, hsum]
    linarith only [h1, h₈]
  have key := hcomp D hD heM₁ W (hϱ.trans (by
      exact_mod_cast (Nat.pow_le_pow_right S.L_pos heMc).trans
        (Nat.le_mul_of_pos_left _ (by omega : 0 < R)))) hX₁ hX₂ (α := α) (β := b₁) (β' := b₁ + b₂)
    (d := max d 0) (by positivity) hb₁ (by positivity) (hsum.trans h₇)
    ((mul_le_mul (by linarith only [hπ]) hsum (by positivity) zero_le_two).trans h₂)
    (fun i hi b hb hc₁ hc₂ ↦ (hdev i hi b hb hc₁ hc₂).trans (ENNReal.ofReal_le_ofReal (by
      by_cases hS : b ∈ S₂ i
      · exact (hB₂ i hi b hb hS).trans (by linarith only [hb₁])
      · exact (hB₁ i hi b hb hS).trans (by linarith only [hb₂]))))
    (n := j) (x := x) (μ := μ) (ν := ν) hpW (fun z hz ↦ ?_) ?_ hαN hρ
  · -- the bound of the lemma
    rw [hsp] at key
    have h1 : ((S.L : ℝ) ^ j) ^ 2 * (plaqDev (U₂.extend 1) (x, μ, ν) : ℝ) ≤
        α + 5 * Real.pi * C * (b₁ + E * (b₁ + b₂)) := by
      rwa [← div_eq_mul_inv, le_div_iff₀' hLj] at key
    have h2 : 5 * Real.pi * C * (b₁ + E * (b₁ + b₂)) ≤ 5 * 4 * C * (2 * (b₁ + E * b₂)) :=
      mul_le_mul (mul_le_mul_of_nonneg_right (by linarith only [hπ]) hC) hEb (by positivity)
        (by positivity)
    have h3 : 4 * C * (b₁ + E * b₂) ≤ Cc * (b₁ + Real.exp (-(Q₀.δ₂ / 2 * d)) * b₂) :=
      mul_le_mul (le_max_right _ _) (by gcongr) hEb₀ hCc₀
    change _ ≤ α + 10 * Cc * (b₁ + Real.exp (-(Q₀.δ₂ / 2 * d)) * b₂)
    linarith only [h1, h2, h3]
  · -- the scales of the corners and the two sets of bonds
    have hz' : z ∈ plaqCorners x μ ν := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> simp [plaqCorners]
    refine ⟨hj z hz', fun i hi b hb hbW ↦ ?_⟩
    obtain ⟨hc₁, hc₂⟩ := Scales.mem_bondsWithin.1 hbW
    by_cases hS : b ∈ S₂ i
    · exact Or.inr (max_le (hd z hz' i hi b hb hS _ (Sym2.mem_mk_left _ _)) (D.siteDist_nonneg _ _))
    · exact Or.inl (ENNReal.toReal_le_of_le_ofReal hb₁
        ((hdev i hi b hb hc₁ hc₂).trans (ENNReal.ofReal_le_ofReal (hB₁ i hi b hb hS))))
  · rw [hsp, hα, mul_comm (((S.L : ℝ) ^ j) ^ 2), mul_assoc,
      mul_inv_cancel₀ hLj.ne', mul_one]

/-- **The numbers of `lem:two-minimisers`(ii)** (Core): for a compact connected group, the numbers
`K` of `thm:minimiser` beyond some thresholds have numbers `Kd` of `thm:background-field` and a
rate `δ₂`, and for every block size `M_c = L^{eMc}` beyond a bound numbers `Q` of
`lem:localised-background` with the rate `δ₂`, with which (ii) holds (`TwoMinimisersComparison`),
and `lem:localised-background` with them (`IsLocalisedBackgroundConstants`).  As in the Core, the
threshold `a_∘` and the numbers `C_c`, `C_s` may depend on `M_c` (`eq:a-star` has the entries
`ε_⋆/L²` and `C_d ε_⋆`, with `ε_⋆` decreasing in `M_c`); the rate `δ₂` of `thm:background-field`
does not, and is fixed before `M_c`, which `lem:step-plaquettes` needs for its condition
`32 log L ≤ 27 δ₂ M_c`.  The threshold satisfies `8 C_s B₃ a_∘ ≤ r_G`, the entry `r_G` of
`eq:a-star`, with which the functions `B` of `lem:join-plaquettes`, `‖B‖ ≤ (π/2) C_s σ` for
`σ ≤ 4 B₃ a_∘`, lie in the radius of the logarithm.

It is `IsMinimalOrbit.exists_twoMinimisersComparison`, where the numbers `Q` do not depend on `M_c`
and `Kd` is arbitrary. -/
theorem eventually_exists_twoMinimisersComparison [ConnectedSpace G.carrier]
    (hr : G.IsLogRadius r) (hG : G.LieInput) :
    ∀ᶠ K in orbitRegime L hr hG, ∃ (Kd : BackgroundFieldNumbers) (δ₂ : ℝ),
      ∀ᶠ eMc in Filter.atTop, ∃ Q : LocalisedBackgroundConstants, Q.δ₂ = δ₂ ∧
        8 * Q.Cs * K.B₃ * Q.aCirc ≤ r ∧ K.IsLocalisedBackgroundConstants hr hG eMc Q ∧
          K.TwoMinimisersComparison hr hG eMc Kd Q := by
  filter_upwards [eventually_isMinimalOrbit] with K hK
  obtain ⟨Q, hQ, h⟩ := hK.exists_twoMinimisersComparison
  refine ⟨⟨1, 5, 1, 0, 0, 1, le_rfl, by norm_num, one_pos, le_rfl, le_rfl, one_pos⟩, Q.δ₂, ?_⟩
  exact (h _).mono fun _ h' ↦ ⟨Q, rfl, hQ, h'.1, h'.2⟩

end MinimiserConstants

end WilsonLoop

end CoreLean
