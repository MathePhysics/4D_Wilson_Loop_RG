module

public import CoreLean.WilsonLoop.Core.CriticalFields
public import CoreLean.WilsonLoop.Core.MinimiserBoundaryParams
public import CoreLean.WilsonLoop.Core.MinimiserRegime
public import CoreLean.WilsonLoop.Core.SmallerSupport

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

The lemma is in the maintainers' area (H1).  This file states it as the interface which the history
induction uses (`MinimiserConstants.TwoMinimisersComparison`), and claims its numbers
(`MinimiserConstants.eventually_exists_twoMinimisersComparison`, `sorry`), to be replaced by their
theorem.  The part (i) is `isRegularData_averages` (`Core/AveragesRegularData.lean`).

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
* `MinimiserConstants.eventually_exists_twoMinimisersComparison`: the numbers of the lemma exist
  (`sorry`: the maintainers' area).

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
  `LocalisedBackgroundConstants`, and claimed to exist, as `IsLocalisedBackgroundConstants` is
  (`MinimiserConstants.IsMinimalOrbit.exists_isLocalisedBackgroundConstants`); the claim names one
  threshold `a_∘` for this lemma and for `lem:localised-background`, as the Core does ("the
  threshold of this lemma and of `lem:localised-background`").  As in the Core, `Q` may depend on
  the block size `M_c`; the numbers `Kd` and the rate `δ₂` of `thm:background-field` do not.
  The interface is monotone in the numbers (`TwoMinimisersComparison.mono`), so that numbers of
  the maintainers' theorem can be enlarged to those of `lem:localised-background`.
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

`sorry`: the maintainers' area (H1): stated here as the interface the history induction uses; to be
replaced by their theorem.  The Core's proof: by `thm:minimiser`(ii) on the support `W`, `U₁` is in
the orbit of the minimal configurations for `V₁`, so `thm:background-field` applies on `W` with the
base `U₁` and `ε₁ = ε_⋆`; as `‖B‖_∞ ≤ b₁ + b₂ ≤ C_d ε_⋆` (`eq:a-star`), its part (iii) gives a form
`𝓗` with `(e^{i a₀ 𝓗} U₁)^{w_B}` minimal for `V₂`, and by the uniqueness of `thm:minimiser`(ii)
`U₂` is a gauge transform of `e^{i a₀ 𝓗} U₁`; `prop:comparison`(ii) bounds `𝓗` by `eq:comparison`
with `C_c`, and `lem:plaquette-fields` bounds the change of the plaquette by `C_p C_c` times it,
below the threshold `c_p`. -/
theorem eventually_exists_twoMinimisersComparison [ConnectedSpace G.carrier]
    (hr : G.IsLogRadius r) (hG : G.LieInput) :
    ∀ᶠ K in orbitRegime L hr hG, ∃ (Kd : BackgroundFieldNumbers) (δ₂ : ℝ),
      ∀ᶠ eMc in Filter.atTop, ∃ Q : LocalisedBackgroundConstants, Q.δ₂ = δ₂ ∧
        8 * Q.Cs * K.B₃ * Q.aCirc ≤ r ∧ K.IsLocalisedBackgroundConstants hr hG eMc Q ∧
          K.TwoMinimisersComparison hr hG eMc Kd Q := by
  sorry

end MinimiserConstants

end WilsonLoop

end CoreLean
