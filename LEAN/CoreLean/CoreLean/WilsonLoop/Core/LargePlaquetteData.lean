module

public import CoreLean.WilsonLoop.Core.LayerComparison

/-!
# A large plaquette of a minimiser has a large plaquette of its data nearby

Let `U` be the minimal configuration for regular data `V`, and `p` a plaquette of the fine lattice in
the layer `n` which exceeds `τ` in the unit of the layer.  If the points near `p` lie in the layer
`n`, then a plaquette of `V_n` near `p` exceeds `τ/(2B₃)` (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`, `lem:large-plaquette-data`).

The proof compares `U` with the minimal configuration `U_Y` of the minimal sequence of a set `Y`
about `p`, for the averages of the straight extension of `V_n` (`Core/LayerComparison.lean`).  Their
plaquettes at `p` differ by little.  The plaquettes of the data of `U_Y` are trivial or plaquettes of
`V_n`.  If all of these were at most `τ/(2B₃)`, the plaquette of `U_Y` at `p` would be at most `τ/2`.

## Main definitions

* `CoreLean.WilsonLoop.MinimiserConstants.IsLargePlaqDataConstants`: `lem:large-plaquette-data` at
  given numbers.

## Main statements

* `CoreLean.WilsonLoop.MinimiserConstants.IsLayerComparisonConstants.isLargePlaqDataConstants`: the
  lemma holds at the numbers of the comparison in the interior of one layer, which exist
  (`exists_isLayerComparisonConstants`).

## Implementation notes

* **One layer.**  The Core allows a set `Y` in `Ω_{i-1} ∖ Ω_{i+2}`, but its proof applies
  `lem:localised-background`, which asks for `Y ⊆ Ω_i`.  The statement here is for a set `Y` in one
  layer `Ω_n ∖ Ω_{n+1}`.  This is the case in which the Core uses the lemma: part (f) of the proof of
  `prop:operation-failures`, where the sequence has the layer `n` only near the plaquette.
* **The distance.**  With `Y` in one layer all lengths are in the unit `a_n`: the corners of `p` have
  the distance `(d + 22 M_c) a_n` from the complement of `Y`.

## References

* Core, `lem:large-plaquette-data`, `lem:localised-background`, `lem:two-minimisers`(ii),
  `thm:minimiser`, `cor:axial-straight`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.MinimiserConstants

open Blocks

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {L : ℕ}

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **A large plaquette of a minimiser** (Core, `lem:large-plaquette-data`) at the numbers `c`, `Cα`,
`δ`: let `U` be the minimal configuration in the axial gauge for data `V` which are regular on a
support `W` with a constant `ε ≤ c`, `Y ⊆ W ∩ (Ω_n ∖ Ω_{n+1})` a union of cubes of the side
`M_c a_n`, and `p` a plaquette of the fine lattice with `(a_n/a_0)²|U(∂p) - 1| > τ` whose corners
have the distance `(d + 22 M_c) a_n` at least from the complement of `Y`.  If `Cα e^{-δd} ε ≤ τ/4`,
then a plaquette of `V_n` in `Y` exceeds `τ/(2B₃)`. -/
def IsLargePlaqDataConstants (K : MinimiserConstants G r L) (hr : G.IsLogRadius r) (hG : G.LieInput)
    (eMc : ℕ) (c Cα δ : ℝ) : Prop :=
  0 < c ∧ 0 < Cα ∧ 0 < δ ∧ ∀ {S : Scales}, S.L = L → ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R]
    (D : DomainSeq S e he R), eMc ≤ e → 27 ≤ R →
    ∀ {heM₁ : K.eM₁ ≤ S.mT + S.k} (W : D.Support K.eM₁ heM₁ K.R₂) {V : Data G S} {ε : ℝ}, 0 ≤ ε →
    ε ≤ c → IsRegularData hr D W.sites V ε → ∀ F : GField G S.size,
    F = (axialMinimiser hr D W.sites hG (TransportRule.mean S hr hG) K.a₀v K.a₁v V).extend
      V.background →
    ∀ {n : ℕ} (hn : n ≤ S.k) {hc : eMc + n ≤ S.mT + S.k} {Y : Finset (Site S.size)},
    (S.grid (eMc + n) hc).IsUnion Y → Y ⊆ W.sites ∩ (D.Ω n \ D.Ω (n + 1)) →
    ∀ (μ ν : Fin 4) (x : Site S.size) {τ d : ℝ}, 0 ≤ d →
    (∀ w ∈ plaqCorners x μ ν, ∀ z ∉ Y, (d + 22 * (S.L : ℝ) ^ eMc) * (S.L : ℝ) ^ n ≤ dinf w z) →
    Cα * Real.exp (-δ * d) * ε ≤ τ / 4 →
    τ < (S.spacing n / S.spacing 0) ^ 2 * plaqDev F (x, μ, ν) →
    ∃ p ∈ plaquettesIn ((S.cells n hn).pointsIn Y), τ / (2 * K.B₃) < plaqDev (V n) p

/-- **`lem:large-plaquette-data` at the numbers of the comparison in the interior of one layer**. -/
theorem IsLayerComparisonConstants.isLargePlaqDataConstants [ConnectedSpace G.carrier]
    {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ} {c Cα δ : ℝ}
    (H : K.IsLayerComparisonConstants hr hG eMc c Cα δ) (hK : K.IsMinimalOrbit hr hG)
    (hMc : K.R₂ * L ^ K.eM₁ ≤ L ^ eMc) (h3 : K.eM₁ + 3 ≤ eMc) :
    K.IsLargePlaqDataConstants hr hG eMc c Cα δ := by
  obtain ⟨hc0, hc, hCα, hδ, H⟩ := H
  refine ⟨hc0, hCα, hδ, ?_⟩
  intro S hSL e he R _ D hle hR heM₁ W V ε hε hεc hV F hF n hn hcn Y hY hYW μ ν x τ d hd hdist hsmall
    hlarge
  have hB0 : 0 < K.B₃ := one_pos.trans_le K.one_le_B₃
  have hτ0 : 0 ≤ τ := by
    have : 0 ≤ Cα * Real.exp (-δ * d) * ε := by positivity
    linarith only [this, hsmall]
  by_contra! hcon
  -- the sizes
  have h3L := S.three_le_L
  have hple : ∀ {a b : ℕ}, a ≤ b → S.L ^ a ≤ S.L ^ b := fun h ↦ Nat.pow_le_pow_right S.L_pos h
  have hRe : 27 * S.L ^ eMc ≤ R * S.L ^ e := Nat.mul_le_mul hR (hple hle)
  have hLe : 6 * S.L ≤ R * S.L ^ e := by
    have h1 : S.L ≤ S.L ^ eMc := Nat.le_self_pow (by omega) _
    omega
  have hTen : 10 * S.L ^ K.eM₁ < S.L ^ S.mT := by
    have h27 : 3 ^ 3 ≤ S.L ^ 3 := Nat.pow_le_pow_left h3L 3
    calc 10 * S.L ^ K.eM₁ < S.L ^ 3 * S.L ^ K.eM₁ :=
          Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos S.L_pos _)
      _ = S.L ^ (3 + K.eM₁) := (pow_add _ _ _).symm
      _ ≤ _ := hple (by omega)
  subst hSL
  have hKR := K.twentyOne_mul_le_R₂
  have hR2 : 2 ≤ K.R₂ * S.L ^ K.eM₁ :=
    (by omega : 2 ≤ K.R₂).trans (Nat.le_mul_of_pos_right _ (pow_pos S.L_pos _))
  have hKe := (Nat.mul_le_mul_left 27 hMc).trans hRe
  obtain ⟨hmin, hax⟩ := axialMinimiser_isMinimal_isAxialGaugeOn (𝔱 := TransportRule.mean S hr hG)
    (le_trans (by omega) hLe) (W.containsLayerBlocks (le_trans (by omega) hLe) hR2)
    (W.containsΩOneBonds (by omega : 0 < K.R₂))
    (hK D ⟨rfl, by omega, (Nat.le_mul_of_pos_left _ (by norm_num)).trans hKe, hTen⟩ heM₁ W)
    K.a₁v_pos.le (hV.mono (hεc.trans hc))
  have hε' : 0 ≤ min (τ / (2 * K.B₃)) ε := le_min (by positivity) hε
  obtain ⟨h1, h2⟩ := H rfl (hle.trans he) D hle hR W hε hεc hV _ hmin hax hn hY hYW
    (fun _ _ ↦ rfl) hε' ((min_le_right _ _).trans hεc) (fun p hp ↦ le_min (hcon p hp)
      (plaqDev_le_of_isRegularData hV hYW hp)) μ ν x hd hdist
  rw [← hF] at h1
  -- the plaquette at `p`
  have ha0 : 0 < S.spacing 0 := S.spacing_pos 0
  have han : 0 < S.spacing n := S.spacing_pos n
  have hratio : (S.spacing n / S.spacing 0) ^ 2 * (S.spacing 0 / S.spacing n) ^ 2 = 1 := by
    rw [← mul_pow, div_mul_div_cancel₀ ha0.ne', div_self han.ne', one_pow]
  have hB : K.B₃ * min (τ / (2 * K.B₃)) ε ≤ τ / 2 := by
    calc K.B₃ * min (τ / (2 * K.B₃)) ε ≤ K.B₃ * (τ / (2 * K.B₃)) :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) hB0.le
      _ = τ / 2 := by field_simp
  have hq : 0 ≤ (S.spacing 0 / S.spacing n) ^ 2 := sq_nonneg _
  have h3 : (plaqDev F (x, μ, ν) : ℝ) ≤ (τ / 2 + τ / 4) * (S.spacing 0 / S.spacing n) ^ 2 := by
    linarith only [(abs_le.1 h1).2, h2, mul_le_mul_of_nonneg_right hB hq,
      mul_le_mul_of_nonneg_right hsmall hq]
  have h4 := mul_le_mul_of_nonneg_left h3 (sq_nonneg (S.spacing n / S.spacing 0))
  have h5 : (S.spacing n / S.spacing 0) ^ 2 * ((τ / 2 + τ / 4) *
      (S.spacing 0 / S.spacing n) ^ 2) = τ / 2 + τ / 4 := by
    rw [mul_left_comm, hratio, mul_one]
  linarith only [h4, h5, hlarge, hτ0]

end CoreLean.WilsonLoop.MinimiserConstants

end

end
