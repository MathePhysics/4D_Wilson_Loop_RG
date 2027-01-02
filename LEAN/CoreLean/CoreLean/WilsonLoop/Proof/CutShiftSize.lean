module

public import CoreLean.WilsonLoop.Core.LayerGain
public import CoreLean.WilsonLoop.Core.PairSpaceGauge
public import CoreLean.WilsonLoop.Core.SpaceStability
import CoreLean.WilsonLoop.Core.DeepMembershipPairs
import CoreLean.WilsonLoop.Core.PairSpaceInterior
import CoreLean.WilsonLoop.Core.ScalesShift
import CoreLean.WilsonLoop.Proof.CutFieldExtension
import CoreLean.WilsonLoop.Proof.CutStripDecay
import CoreLean.WilsonLoop.Proof.CutVariationDecay

/-!
# The data change at the cut as a shift — five numbers in the unit `a_h`, covariance

Supplement `eq:cut-variation` bounds the field `A` of a change of the data at the cut on each layer
below the cut, in the unit of the layer. The text after it extends `A` by zero through the cut,
passes to another frame by covariance, and concludes that the change of the current is `O(Δ)` in the
five numbers in the unit `a_h`. This file states the bounds of the extension as the five numbers of
Core `eq:shift-domain` at the scale `h` (`IsShiftOfSize`), which is the hypothesis of Core
`prop:space-stability`, and proves that they do not depend on the frame.

## Main statements

* `IsShiftOfSize.gauge`: the five numbers of a shift in another frame.
* `IsPairSpaceRep.hasDivergenceSize_move_gauge`: the size `γ₀ + C₂₂ ρ` of the second entry of a
  pair moved by a shift whose size `ρ` is known in another frame (Core `prop:space-stability`(i)).
* `IsPairSpaceConfigRep.hasDivergenceSize_move_gauge_sub`: the size `C₂₂ ρ` of the difference of the
  second entries of the moved pair and of the pair, which is linear in the shift.
* `Scales.isShiftOfSize_indicator_of_layer_decay`: the extension by zero of a field with the bounds
  of `eq:cut-variation` on the layers is a shift of the size `2 c^{-D} L⁸ K` at the scale `h`.
* `IsComparisonMove.isShiftOfSize_indicator_at_cut`: the same for the field of a move of Core
  `eq:comparison`, whose supremum bounds on the layers are proved.

## Implementation notes

The layers above the cut are included: there the decay factor is at most one and `a_h ≤ a_j`. The
set `Y` from which the field is extended may be the whole outer side of the cut. The hypotheses are
asked at the sites of the domain `X` of the shift only, in the source a block or cube near the cut:
the layers of `Y` are refined again at its outer boundary, where the bounds are not expected.

## References

Supplement `eq:cut-variation`, `eq:cut-holder`; Core `eq:shift-domain`, `prop:space-stability`,
`lem:covariance`, `lem:norms`, `eq:comparison`, `def:minimal-sequence`.
-/

public section

open scoped Matrix.Norms.L2Operator NNReal
open Finset CoreLean.Blocks CoreLean.GaugeGroup CoreLean.LatticePaths

namespace CoreLean.WilsonLoop

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-! ### The frame -/

section Gauge

variable {S : Scales} {U : Config N S.size} {X : Finset (Site S.size)} {j : ℕ} {β ρ : ℝ}
  {A : Form1 N S.size} {ψ : Form0 N S.size}

/-- **The forms of a shift are covariant** (Core `lem:covariance`). -/
theorem SecondEntryForms.gradForms_gauge {n : ℕ} [NeZero n] (a : ℂ) (U : Config N n)
    (A : Form1 N n) (ψ : Form0 N n) (u : Site n → Matˣ) :
    SecondEntryForms.gradForms a (U.gauge u) (AdF1 u A) (AdF0 u ψ) =
      (SecondEntryForms.gradForms a U A ψ).gauge u := by
  refine SecondEntryForms.ext ?_ rfl ?_
  · funext μ ν
    exact Dfw_gauge a U u μ (A ν)
  · funext μ x
    simp [AdF1, Ad]

/-- **The size of a shift does not depend on the frame** (Core `lem:covariance`, `lem:norms`(iii);
the passage to the frame `V` after Supplement `eq:cut-variation`): the transforms of the field and
of the function by `u`, unitary at the sites of `X`, have the size `ρ` with respect to `U^u`. -/
theorem IsShiftOfSize.gauge (h : IsShiftOfSize S U X j β ρ A ψ) {u : Site S.size → Matˣ}
    (hu : ∀ x ∈ X, (u x : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ) :
    IsShiftOfSize S (U.gauge u) X j β ρ (AdF1 u A) (AdF0 u ψ) where
  A_le b hb := by
    rw [AdF1, SupportCont.opNorm_Ad_unitary (hu _ (mem_bondsIn.1 hb).1)]
    exact h.A_le b hb
  forms := by
    rw [SecondEntryForms.gradForms_gauge]
    exact h.forms.gauge hu

end Gauge

/-- **The size of the moved second entry, the shift in another frame** (Core
`prop:space-stability`(i)). Let `(𝐀, ψ')` be a shift of the size
`ρ ≤ c₁₃` with respect to `V`, and let the real part `U` of a pair be the transform of `V` by `u`
on the bonds of `X`. Then the second entry of the pair moved by `(Ad_u 𝐀, Ad_u ψ')` is of the size
`γ₀ + C₂₂ ρ` with respect to `U`. That the pair is a representative with the real part `U`
(`def:pair-space`) is a hypothesis. The bound of the change of the second entry is
`IsPairSpaceConfigRep.hasDivergenceSize_move_gauge_sub`. -/
theorem IsPairSpaceRep.hasDivergenceSize_move_gauge [NeZero N] {C : CubeSystem} {G : GaugeGroup N}
    [CompactSpace G.carrier] [ConnectedSpace G.carrier] (P : PairSpaceParams N C G) {j : ℕ}
    {X : Finset (Site C.size)} {α₀ α₁ γ₀ ρ : ℝ} {q : PairOn N X} {U : SupportField G X}
    {A' A : Form1 N C.size} {ψ : Form0 N C.size} {V : Config N C.size}
    {u : Site C.size → G.carrier} (hq : IsPairSpaceRep C G P.βd P.Br j α₀ α₁ γ₀ q U A')
    (hV : EqOnBondsIn X (V.gauge fun x ↦ (u x : Matˣ)) (U.extend 1).toConfig) (hj : j ≤ C.k)
    (hα₀ : 0 ≤ α₀) (hα₁ : 0 ≤ α₁) (hαc : α₀ + α₁ ≤ spaceStabilityC13 N)
    (hρc : ρ ≤ spaceStabilityC13 N) (hA : ∀ μ x, A μ x ∈ G.lieC) (hψ : ∀ x, ψ x ∈ G.lieC)
    (hs : IsShiftOfSize C.toScales V X j P.βd ρ A ψ) :
    HasDivergenceSize G C.toScales (U.extend 1).toConfig X j P.βd (γ₀ + spaceStabilityC22 N * ρ)
      (q.move (C.spacing 0) P.setting.hG (AdF1 (fun x ↦ (u x : Matˣ)) A)
        (AdF0 (fun x ↦ (u x : Matˣ)) ψ)).J :=
  (hq.hasDivergenceSize_move P hj hα₀ hα₁ hαc hρc
    (fun μ x ↦ GaugeGroup.Ad_mem_lieC_of_mem (u x).2 (hA μ x))
    (fun x ↦ GaugeGroup.Ad_mem_lieC_of_mem (u x).2 (hψ x))
    ((hs.gauge fun x _ ↦ G.unitary _ (u x).2).congr hV hj)).2

/-- **The change of the second entry, the shift in another frame** (Core `prop:space-stability`(i);
"the scaled change of current" after Supplement `eq:cut-variation`, used in `eq:cut-equal`). In the
setting of `IsPairSpaceRep.hasDivergenceSize_move_gauge`, the second entry of the moved pair minus
that of the pair is of the size `C₂₂ ρ` with respect to `U`. Only the conditions of `def:pair-space`
on the configuration are assumed: the change does not read the second entry. That the moved pair is
the joined configuration of the source with its current is not stated here. -/
theorem IsPairSpaceConfigRep.hasDivergenceSize_move_gauge_sub [NeZero N] {C : CubeSystem}
    {G : GaugeGroup N} [CompactSpace G.carrier] [ConnectedSpace G.carrier]
    (P : PairSpaceParams N C G) {j : ℕ} {X : Finset (Site C.size)} {α₀ α₁ ρ : ℝ} {q : PairOn N X}
    {U : SupportField G X} {A' A : Form1 N C.size} {ψ : Form0 N C.size} {V : Config N C.size}
    {u : Site C.size → G.carrier} (hq : IsPairSpaceConfigRep C G P.Br j α₀ α₁ q U A')
    (hV : EqOnBondsIn X (V.gauge fun x ↦ (u x : Matˣ)) (U.extend 1).toConfig) (hj : j ≤ C.k)
    (hα₀ : 0 ≤ α₀) (hα₁ : 0 ≤ α₁) (hαc : α₀ + α₁ ≤ spaceStabilityC13 N)
    (hρc : ρ ≤ spaceStabilityC13 N) (hA : ∀ μ x, A μ x ∈ G.lieC) (hψ : ∀ x, ψ x ∈ G.lieC)
    (hs : IsShiftOfSize C.toScales V X j P.βd ρ A ψ) :
    HasDivergenceSize G C.toScales (U.extend 1).toConfig X j P.βd (spaceStabilityC22 N * ρ)
      ((q.move (C.spacing 0) P.setting.hG (AdF1 (fun x ↦ (u x : Matˣ)) A)
        (AdF0 (fun x ↦ (u x : Matˣ)) ψ)).J - q.J) := by
  have h0 : IsPairSpaceRep C G P.βd P.Br j α₀ α₁ 0 { q with J := 0 } U A' :=
    { toIsPairSpaceConfigRep := hq.congr_U (q := q) rfl
      J_mem := fun _ ↦ GaugeGroup.lie_subset_lieC G.zero_mem_lie
      size := .of_norm_le le_rfl fun _ _ ↦
        ⟨GaugeGroup.lie_subset_lieC G.zero_mem_lie, by simp⟩ }
  have h := h0.hasDivergenceSize_move_gauge P hV hj hα₀ hα₁ hαc hρc hA hψ hs
  rw [zero_add] at h
  convert h using 1
  funext b
  rw [Pi.sub_apply, PairOn.move_J, PairOn.move_J, add_sub_cancel_left]
  exact (zero_add _).symm

/-! ### The extension by zero -/

namespace Scales

variable (S : Scales) {Aₑ D K c : ℝ}

/-- At or above the cut the decay factor is at most one and `a_h ≤ a_j`. -/
private theorem pow_spacing_mul_le_of_le {j h : ℕ} {t : ℝ} (hhj : h ≤ j) (n : ℕ) (ht : 0 ≤ t)
    (hA : 4 * Real.log S.L ≤ Aₑ) (hK : 0 ≤ K)
    (hv : S.spacing j ^ n * t ≤ K * Real.exp (-(Aₑ * (h - j - 2 : ℕ)))) :
    S.spacing h ^ n * t ≤ K * S.L ^ 8 := by
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.L_pos
  have hA₀ : 0 ≤ Aₑ := (mul_nonneg (by norm_num) (Real.log_nonneg hL)).trans hA
  have hh := (S.spacing_pos h).le
  calc S.spacing h ^ n * t ≤ S.spacing j ^ n * t := by gcongr; exact S.spacing_monotone hhj
    _ ≤ K * 1 := hv.trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))) hK)
    _ ≤ K * S.L ^ 8 := mul_le_mul_of_nonneg_left (one_le_pow₀ hL) hK

/-- **The field in the unit `a_h`, on every layer** (Supplement `eq:cut-variation`): a vector with
`a_j ‖v‖ ≤ K e^{-Aₑ (h - j - 2)₊}`, `Aₑ ≥ 4 log L`, satisfies `a_h ‖v‖ ≤ K L⁸`, also for
`j ≥ h`. Below the cut `spacing_mul_norm_le_of_layer_decay` is sharper. -/
theorem spacing_mul_norm_le_of_layer_decay' {j h : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    {v : E} (hA : 4 * Real.log S.L ≤ Aₑ) (hK : 0 ≤ K)
    (hv : S.spacing j * ‖v‖ ≤ K * Real.exp (-(Aₑ * (h - j - 2 : ℕ)))) :
    S.spacing h * ‖v‖ ≤ K * S.L ^ 8 := by
  rcases le_total j h with hjh | hhj
  · have hr : S.spacing j / S.spacing h ≤ 1 :=
      (div_le_one (S.spacing_pos h)).2 (S.spacing_monotone hjh)
    have hr₀ : 0 ≤ S.spacing j / S.spacing h :=
      (div_pos (S.spacing_pos j) (S.spacing_pos h)).le
    exact (S.spacing_mul_norm_le_of_layer_decay hA le_rfl zero_le_two hK hv).trans
      (mul_le_of_le_one_right (by positivity) (Real.rpow_le_one hr₀ hr (by norm_num)))
  · simpa only [pow_one] using
      S.pow_spacing_mul_le_of_le hhj 1 (norm_nonneg v) hA hK (by rwa [pow_one])

/-- **The derivative in the unit `a_h`, on every layer** (Supplement `eq:cut-variation`): a vector
with `a_j² ‖v‖ ≤ K e^{-Aₑ (h - j - 2)₊}`, `Aₑ ≥ 4 log L`, satisfies `a_h² ‖v‖ ≤ K L⁸`, also
for `j ≥ h`. Below the cut `sq_spacing_mul_norm_le_of_layer_decay` is sharper. -/
theorem sq_spacing_mul_norm_le_of_layer_decay' {j h : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    {v : E} (hA : 4 * Real.log S.L ≤ Aₑ) (hK : 0 ≤ K)
    (hv : S.spacing j ^ 2 * ‖v‖ ≤ K * Real.exp (-(Aₑ * (h - j - 2 : ℕ)))) :
    S.spacing h ^ 2 * ‖v‖ ≤ K * S.L ^ 8 := by
  rcases le_total j h with hjh | hhj
  · simpa only [Real.rpow_zero, mul_one] using
      S.sq_spacing_mul_norm_le_of_layer_decay hA le_rfl zero_le_two hK hv
  · exact S.pow_spacing_mul_le_of_le hhj 2 (norm_nonneg v) hA hK hv

/-- The Hölder bound of Core `eq:shift-domain` in the lattice distance `d`, from the bound in the
distance `a₀ d`: `a_h^{2+D} t ≤ ρ (a₀ d)^D` gives `t ≤ ρ / a_h² (d / L^h)^D`. -/
private theorem le_div_sq_mul_rpow {h : ℕ} {t ρ d : ℝ} (hd : 0 ≤ d)
    (ht : S.spacing h ^ (2 + D) * t ≤ ρ * (S.spacing 0 * d) ^ D) :
    t ≤ ρ / S.spacing h ^ 2 * (d / (S.L ^ h : ℕ)) ^ D := by
  have hh := S.spacing_pos h
  have hhD : 0 < S.spacing h ^ D := Real.rpow_pos_of_pos hh D
  have hdist : S.spacing 0 * d = S.spacing h * (d / (S.L ^ h : ℕ)) := by
    have h₀ := (div_eq_iff hh.ne').1 (S.spacing_zero_div_spacing h)
    rw [h₀]
    push_cast
    ring
  rw [hdist, Real.mul_rpow hh.le (by positivity), Real.rpow_add hh, Real.rpow_two] at ht
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  refine le_of_mul_le_mul_left ?_ hhD
  linarith

/-- **The extension by zero through the cut is a shift in the unit `a_h`** (Supplement
`eq:cut-variation` and the text after it; Core `eq:shift-domain`). Let `j z` be the layer of the
site `z`, `Aₑ ≥ 4 log L`, `0 ≤ D ≤ 2`, `0 < c ≤ 1`. The extension by zero of the field `A` from `Y`,
with the function zero, has the five numbers at most `2 c^{-D} L⁸ K` at the scale `h` on every `X`.
The following is assumed here at the sites of `X`, as in `norm_Dfw_indicator_sub_Ad_le`.

* `hcross`: the field vanishes at the translated site of each bond which starts in `X` and crosses
  the boundary of `Y` (expected from the identity strips of Core `lem:inner-regular` and
  `lem:second-pair-frame`).
* `hfield`, `hsup`: the bounds of `eq:cut-variation` for the field and its derivative at the sites
  of `X ∩ Y`, with `K` in the place of `C Δ`.
* `hsep`: a site of `X ∩ Y` with nonzero derivative is at distance at least `c a_j` from the sites
  of `X` outside `Y` (expected from Core `def:minimal-sequence`).
* `hloc`: the Hölder bound of `eq:cut-variation` with the spacing and the decay of the larger layer,
  for two sites of `X ∩ Y` at distance at most `c` times the larger spacing. -/
theorem isShiftOfSize_indicator_of_layer_decay (hA : 4 * Real.log S.L ≤ Aₑ) (hD : 0 ≤ D)
    (hD' : D ≤ 2) (hK : 0 ≤ K) (hc : 0 < c) (hc' : c ≤ 1) {U : Config N S.size}
    (hU : U.IsGaugeField) (X : Finset (Site S.size)) (h : ℕ) (Y : Set (Site S.size))
    (A : Form1 N S.size) (j : Site S.size → ℕ)
    (hcross : ∀ z ∈ X, ∀ μ ν, ¬ (z ∈ Y ↔ z + unit S.size μ ∈ Y) → A ν (z + unit S.size μ) = 0)
    (hfield : ∀ z ∈ X, z ∈ Y → ∀ ν,
      S.spacing (j z) * ‖A ν z‖ ≤ K * Real.exp (-(Aₑ * (h - j z - 2 : ℕ))))
    (hsup : ∀ z ∈ X, z ∈ Y → ∀ μ ν,
      S.spacing (j z) ^ 2 * ‖Dfw (S.spacing 0 : ℂ) U μ (A ν) z‖ ≤
        K * Real.exp (-(Aₑ * (h - j z - 2 : ℕ))))
    (hsep : ∀ z ∈ X, z ∈ Y → ∀ μ ν, Dfw (S.spacing 0 : ℂ) U μ (A ν) z ≠ 0 → ∀ y ∈ X, y ∉ Y →
      c * S.spacing (j z) ≤ S.spacing 0 * d1 z y)
    (hloc : ∀ x ∈ X, x ∈ Y → ∀ y ∈ X, y ∈ Y → ∀ γ, Transports.IsShortest x y γ → ∀ μ ν,
      S.spacing 0 * d1 x y ≤ c * S.spacing (max (j x) (j y)) →
      S.spacing (max (j x) (j y)) ^ (2 + D) * ‖Dfw (S.spacing 0 : ℂ) U μ (A ν) x -
          Ad (U.hol γ) (Dfw (S.spacing 0 : ℂ) U μ (A ν) y)‖ ≤
        K * Real.exp (-(Aₑ * (h - max (j x) (j y) - 2 : ℕ))) * (S.spacing 0 * d1 x y) ^ D) :
    IsShiftOfSize S U X h D (2 * c ^ (-D) * S.L ^ 8 * K) (fun ν ↦ Y.indicator (A ν)) 0 := by
  have hcD : 1 ≤ c ^ (-D) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hc hc' (by linarith)
  have hKL : 0 ≤ K * S.L ^ 8 := by positivity
  have hρ : K * S.L ^ 8 ≤ 2 * c ^ (-D) * S.L ^ 8 * K := by
    linarith [mul_le_mul_of_nonneg_right hcD hKL]
  have hρ₀ := hKL.trans hρ
  refine ⟨fun b hbX ↦ ?_, ⟨fun x hxX μ ν _ ↦ ?_, ?_, fun x _ _ ↦ ?_, ?_, fun b _ _ ↦ ?_⟩⟩
  · -- the field
    by_cases hb : b.2 ∈ Y
    · rw [Set.indicator_of_mem hb]
      exact (S.spacing_mul_norm_le_of_layer_decay' hA hK
        (hfield b.2 (mem_bondsIn.1 hbX).1 hb b.1)).trans hρ
    · rwa [Set.indicator_of_notMem hb, norm_zero, mul_zero]
  · -- the supremum of the derivative
    simp only [SecondEntryForms.gradForms_K]
    rw [Dfw_indicator_of_crossing_zero _ U μ _ Y x (hcross x hxX μ ν)]
    by_cases hx : x ∈ Y
    · rw [Set.indicator_of_mem hx]
      exact (S.sq_spacing_mul_norm_le_of_layer_decay' hA hK (hsup x hxX hx μ ν)).trans hρ
    · rwa [Set.indicator_of_notMem hx, norm_zero, mul_zero]
  · -- the Hölder quotient of the derivative
    rintro ⟨μ, ν⟩ x y γ hxX hyX hγ - - -
    have hmem : ∀ z ∈ ({x, y} : Set (Site S.size)), z ∈ X := by
      rintro z (rfl | rfl) <;> assumption
    rw [SecondEntryForms.gradForms_K, norm_sub_rev]
    refine S.le_div_sq_mul_rpow (Nat.cast_nonneg _) ?_
    refine S.norm_Dfw_indicator_sub_Ad_le hA hD hD' hK hc hc'
      (mul_nonneg (S.spacing_pos 0).le (Nat.cast_nonneg _)) _ U μ (A ν) Y j x y (hol_isU hU γ)
      (fun z hz ↦ hcross z (hmem z hz) μ ν) (fun z hz hzY ↦ hsup z (hmem z hz) hzY μ ν) ?_
      (fun hx hy hd ↦ hloc x hxX hx y hyX hy γ hγ μ ν hd)
    rintro z (rfl | rfl) hz hne hout
    · exact hsep z hxX hz μ ν hne y hyX (hout.resolve_left (not_not_intro hz))
    · rw [Transports.d1_comm]
      exact hsep z hyX hz μ ν hne x hxX (hout.resolve_right (not_not_intro hz))
  · simpa using hρ₀
  · exact HolderBoundOn.zero (div_nonneg hρ₀ (sq_nonneg _))
  · simpa using hρ₀

end Scales

/-! ### The move at the cut -/

section Comparison

variable {G : GaugeGroup N} {S : Scales} {e R : ℕ} {he : e ≤ S.mT} {D : DomainSeq S e he R}
  {h : ℕ} [CompactSpace G.carrier] [NeZero R] {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput}
  {W : Finset (Site S.size)} {V : GField G S.size}
  {B : (j : ℕ) → Fin 4 × Site (S.cellNum j) → LieSpace hG} {a₀ δ C C' : ℝ} {H : Form1 N S.size}
  {hH : ∀ μ x, H μ x ∈ G.lie} {w : Site S.size → G.carrier} {β : ℝ≥0}

/-- The constant of a move of Core `eq:comparison` times a bound of the data on the layer bonds is
nonnegative. -/
theorem IsComparisonMove.mul_nonneg_of_layerBonds
    (hm : IsComparisonMove hr hG D W V a₀ δ C C' B H hH w)
    (hβ : ∀ j (hj : j ≤ S.k), ∀ b ∈ D.layerBonds j hj, ‖LieSpace.val (B j b)‖ ≤ β) :
    0 ≤ C * β := by
  have h₁ := hm.size_le 0 β 0 0 β.coe_nonneg le_rfl (fun j hj b hb ↦ Or.inl (hβ j hj b hb))
  simpa using (comparisonFieldSize_nonneg V H (S.spacing_pos _).le 0).trans h₁

/-- **The data change at the cut is a shift in the unit `a_h`** (Supplement `eq:cut-variation` and
the text after it). Let `H` be the field of a move of Core `eq:comparison` for data bounded by `β`
on the layer bonds (in the source `β = 2 Δ`), and `X`, `Y` sets of sites such that every path from a
site of `X ∩ Y` to a changed row meets `Ω (h - 1)` (in the source `Y` is the outer side of the cut
and `X` lies in the strip of width `11 M_c a_h`). The extension by zero of `H` from `Y` has the five
numbers of Core `eq:shift-domain` at most `2 c^{-D} L⁸ C β` at the scale `h` on `X`. The supremum
bounds on the layers are those of `IsComparisonMove.cut_layer_bounds`. The path condition (`hp`),
the zeros at the crossing bonds (`hcross`), the separation (`hsep`) and the local Hölder bound at
the larger layer (`hloc`) are assumed here at the sites of `X`, as in
`Scales.isShiftOfSize_indicator_of_layer_decay`.

`IsShiftOfSize.gauge` gives the same bound in the frame of Supplement `eq:cut-holder`, and
`IsPairSpaceConfigRep.hasDivergenceSize_move_gauge_sub` the size of the change of the second entry
of a pair moved by it. -/
theorem IsComparisonMove.isShiftOfSize_indicator_at_cut
    (hm : IsComparisonMove hr hG D W V a₀ δ C C' B H hH w) (X : Finset (Site S.size))
    {Y : Set (Site S.size)}
    (hp : ∀ x ∈ X, x ∈ Y → D.RowPathsMeet B (h - 1) (SmallFieldBlocks.bc D.toDomSeq x))
    (hβ : ∀ j (hj : j ≤ S.k), ∀ b ∈ D.layerBonds j hj, ‖LieSpace.val (B j b)‖ ≤ β)
    (hlog : 4 * Real.log S.L ≤ δ / 2 * ((R * S.L ^ e : ℕ) : ℝ))
    {Dh c : ℝ} (hD : 0 ≤ Dh) (hD' : Dh ≤ 2) (hc : 0 < c) (hc' : c ≤ 1)
    (hcross : ∀ z ∈ X, ∀ μ ν, ¬ (z ∈ Y ↔ z + unit S.size μ ∈ Y) → H ν (z + unit S.size μ) = 0)
    (hsep : ∀ z ∈ X, z ∈ Y → ∀ μ ν, Dfw (S.spacing 0 : ℂ) V.toConfig μ (H ν) z ≠ 0 →
      ∀ y ∈ X, y ∉ Y → c * S.spacing (D.toDomSeq.sc z) ≤ S.spacing 0 * d1 z y)
    (hloc : ∀ x ∈ X, x ∈ Y → ∀ y ∈ X, y ∈ Y → ∀ γ, Transports.IsShortest x y γ → ∀ μ ν,
      S.spacing 0 * d1 x y ≤ c * S.spacing (max (D.toDomSeq.sc x) (D.toDomSeq.sc y)) →
      S.spacing (max (D.toDomSeq.sc x) (D.toDomSeq.sc y)) ^ (2 + Dh) *
          ‖Dfw (S.spacing 0 : ℂ) V.toConfig μ (H ν) x -
            Ad (V.toConfig.hol γ) (Dfw (S.spacing 0 : ℂ) V.toConfig μ (H ν) y)‖ ≤
        C * β * Real.exp (-((δ / 2 * ((R * S.L ^ e : ℕ) : ℝ)) *
          ((h - max (D.toDomSeq.sc x) (D.toDomSeq.sc y) - 2 : ℕ) : ℝ))) *
          (S.spacing 0 * d1 x y) ^ Dh) :
    IsShiftOfSize S V.toConfig X h Dh (2 * c ^ (-Dh) * S.L ^ 8 * (C * β))
      (fun ν ↦ Y.indicator (H ν)) 0 :=
  S.isShiftOfSize_indicator_of_layer_decay hlog hD hD' (hm.mul_nonneg_of_layerBonds hβ) hc hc'
    V.isGaugeField_toConfig X h Y H D.toDomSeq.sc hcross
    (fun z hzX hz ν ↦ (hm.cut_layer_bounds (hp z hzX hz) hβ ν 0).1)
    (fun z hzX hz μ ν ↦ (hm.cut_layer_bounds (hp z hzX hz) hβ ν μ).2) hsep hloc

end Comparison

end CoreLean.WilsonLoop
