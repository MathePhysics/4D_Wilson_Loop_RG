module

public import CoreLean.WilsonLoop.Core.AwayFromOldStageAction
public import CoreLean.WilsonLoop.Core.CollarLayers

/-!
# The response of the action in the outer collar — `prop:wilson-local-complex`, Step B

The plaquettes of a small and old component `X` with a corner at a distance of less than half the
side `M R_n a_n` of the cubes of `𝗋_n` from the complement of `X` are those where `χ_in` vanishes.
Their action changes by an exponentially small amount with the data at the bonds whose distance from
the complement is at least the side, at any complex data near those of a regular centre, and
uniformly in the scale `n`: the sum over the fine layers next to the complement of `X` is beaten by
the growth of the weighted distance (`Core/CollarLayers.lean`).

## Main statements

* `CoreLean.WilsonLoop.HasSupportMovedMinimiser.exists_norm_action_collar_sub_le`.

## References

* Core, `prop:wilson-local-complex` (Step B), `lem:wilson-tail`(5), `lem:layer-gain`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks RetainedVariational

variable {N : ℕ} {G : GaugeGroup N} [NeZero N] [CompactSpace G.carrier] {r : ℝ} {L : ℕ}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}
  {Kd : BackgroundFieldNumbers}

/-- **The action in the outer collar of a component responds little to data inside** (Core,
`prop:wilson-local-complex`, Step B, and the complex analogue of `lem:wilson-tail`(5)): there are
`C₁ ≥ 0`, `δ > 0`, `ϱ` and `c₀ > 0`, depending on the numbers `K` and `Kd` only, with the following
property.  Let `M_c ≥ ϱ`, let the data at the real centre `Z` be regular with the constant
`a ≤ c₀`, and let `W₁` and `W₂ = e^{iY}W₁`, `‖Y‖ ≤ κ`, be data of the stage `m` near those of the
centre (`Label.IsSmallOld.IsStageMovePair`), which agree at the bonds whose first end is at a
distance of less than `M R_n a_n` from the complement of `X`.  Let `|ζ| ≤ w₀` be a weight which
vanishes at the plaquettes with `χ_in = 1`, that is with all corners at a distance of at least
`½ M R_n a_n` from the complement of `X`.  Then

`|A(ζ, U^{ax}_X(W₂)) - A(ζ, U^{ax}_X(W₁))| ≤ C₁ w₀ κ (L M R_n)⁴ e^{-δ M R_n}`.

The number of the sites of the collar in the units of their layers, which is not bounded in `n`
(`Label.IsSmallOld.pow_three_le_scaledSiteCount`), does not occur. -/
theorem HasSupportMovedMinimiser.exists_norm_action_collar_sub_le
    [ConnectedSpace G.carrier] (hS : HasSupportMovedMinimiser K hr hG Kd)
    (hK : K.IsMinimalOrbit hr hG) :
    ∃ C₁ δ ϱ c₀ : ℝ, 0 ≤ C₁ ∧ 0 < δ ∧ 0 < c₀ ∧ ∀ {eMc : ℕ}, L * K.R₂ * K.M₁ ≤ L ^ eMc →
      ϱ ≤ (L : ℝ) ^ eMc → ∀ {C : CubeSystem} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G},
      𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports →
      ∀ {n : ℕ} {ℓ : Label C n} {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
        {hX : ℓ.IsSmallOld P X} {Z : ℓ.RealCentre P X 𝔫.cubeTest.hG} {a : ℝ}, 0 ≤ a → a ≤ c₀ →
      hX.IsRegularCentre hL 𝔫 Kd a Z → ∀ {m : ℕ}, m ≤ P.depth →
      ∀ {W₁ W₂ : ComplexData N C.toScales} {s κ : ℝ}, 0 ≤ s → 9 * s ≤ a →
      hX.IsStageMovePair hL 𝔫 Z m W₁ W₂ s κ → κ ≤ c₀ →
      (∀ i (hi : i ≤ C.k), ∀ b ∈ (hX.stageLocalSeq hL 𝔫 m).layerBonds i hi,
        W₂ i b.1 b.2 ≠ W₁ i b.1 b.2 → ∀ y ∉ (C.pi n ℓ.ord_le).unionSites X,
          C.M * C.R n * C.L ^ n ≤ dinf ((C.cells i hi).centre b.2) y) →
      ∀ {ζ : Site C.size × Fin 4 × Fin 4 → ℝ} {w₀ : ℝ}, 0 ≤ w₀ →
      (∀ p ∈ plaquettesIn ((C.pi n ℓ.ord_le).unionSites X), |ζ p| ≤ w₀) →
      (∀ p ∈ plaquettesIn ((C.pi n ℓ.ord_le).unionSites X), ζ p ≠ 0 →
        ℓ.wilsonInnerWeight X p = 0) →
      ‖plaquetteActionOn ((C.pi n ℓ.ord_le).unionSites X) ζ (hX.pairMinimiser hL 𝔫 Z m W₂) -
          plaquetteActionOn ((C.pi n ℓ.ord_le).unionSites X) ζ (hX.pairMinimiser hL 𝔫 Z m W₁)‖ ≤
        C₁ * w₀ * κ * (C.L * C.M * C.R n) ^ 4 * Real.exp (-(δ * (C.M * C.R n))) := by
  classical
  obtain ⟨δ, C₂, ϱ, c₁, hδ, hC₂, hc₁, H₁⟩ := hS.exists_norm_action_pairMinimiser_sub_le_sum hK
  refine ⟨C₂ * 48 * L ^ 8 * 100 ^ 4, δ / 8, max ϱ (Real.log L * (8 / δ)), min c₁ (1 / 16),
    by positivity, by positivity, by positivity, ?_⟩
  intro eMc hMc hϱ C hL 𝔫 h𝔫 h𝔱 n ℓ P X hX Z a ha hac hZ m hm W₁ W₂ s κ hs hsa h hκc hdiff ζ w₀ hw₀
    hζ hζc
  have hκ := h.nonneg
  simp only [le_min_iff] at hac hκc
  obtain ⟨hϱ₁, hϱ₂⟩ := max_le_iff.1 hϱ
  have hRM : (L : ℝ) ^ eMc ≤ ((27 * L ^ 𝔫.cubeTest.eMc : ℕ) : ℝ) := by
    rw [h𝔫.eMc_eq]
    push_cast
    linarith [show (0 : ℝ) ≤ (L : ℝ) ^ eMc by positivity]
  obtain rfl := h𝔫.L_eq
  have hlog : 8 * Real.log C.L ≤ δ * ((27 * C.L ^ 𝔫.cubeTest.eMc : ℕ) : ℝ) := by
    rw [mul_div, div_le_iff₀ hδ] at hϱ₂
    nlinarith
  have hn : (hX.stageLocalSeq hL 𝔫 m).Ω (n + 1) = ∅ :=
    DomainSeq.localisedSeq_Ω_of_lt (Nat.lt_succ_self n)
  have hD := hX.mem_stageLocalSeq_Ω_of_collar hL 𝔫 m
  have hLinv : 0 ≤ 1 - (C.L : ℝ)⁻¹ :=
    sub_nonneg.2 (inv_le_one_of_one_le₀ (by exact_mod_cast C.L_pos))
  -- the plaquettes of the collar are based in the collar
  let Q := ((C.pi n ℓ.ord_le).unionSites X).filter fun x ↦
    ∃ y ∉ (C.pi n ℓ.ord_le).unionSites X, 2 * dinf x y ≤ C.M * C.R n * C.L ^ n + 2
  have hQ (p) (hp : p ∈ plaquettesIn ((C.pi n ℓ.ord_le).unionSites X)) (h0 : ζ p ≠ 0) : p.1 ∈ Q :=
    mem_filter.2 ⟨(mem_plaquettesIn.1 hp).2 (mem_plaqCorners_self ..),
      Label.exists_dinf_le_of_wilsonInnerWeight_eq_zero (mem_plaquettesIn.1 hp).1.ne (hζc p hp h0)
        (mem_plaqCorners_self ..)⟩
  -- the growth of the rows of the difference, with the gain of the layers
  have hrow (x) (hx : x ∈ Q) :=
    DomainSeq.rowGrowthLE_of_layer_gain (D := hX.stageLocalSeq hL 𝔫 m) (J := n) (κ := 48 * κ)
      (ρ := C.M * C.R n / 4) (x := x) (b := hX.stageRows hL 𝔫 Z m W₂ - hX.stageRows hL 𝔫 Z m W₁)
      hδ.le hlog (by positivity) fun c hc ↦ by
        have hu := hdiff _ c.2.1 _ ((hX.stageLocalSeq hL 𝔫 m).mem_layerBonds_lbondSite c) fun e ↦
          hc (Label.IsSmallOld.stageRows_sub_eq_zero e)
        have hz := (mem_filter.1 hx).2
        refine ⟨h.norm_stageRows_sub_le (by linarith [hac.2]) hκc.2 c, le_trans
          (le_add_of_nonneg_right (by positivity))
          (Label.le_siteDist_of_collar (ℓ := ℓ) (X := X) hL hn hD hz hu), ?_⟩
        obtain hle | hlt := le_or_gt n (2 + (hX.stageLocalSeq hL 𝔫 m).toDomSeq.sc x)
        · rw [show n - 2 - (hX.stageLocalSeq hL 𝔫 m).toDomSeq.sc x = 0 by omega, Nat.cast_zero,
            mul_zero]
          exact (hX.stageLocalSeq hL 𝔫 m).siteDist_nonneg _ _
        · refine le_trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
            ((Label.pathsMeet_of_collar (ℓ := ℓ) (X := X) hL hn hD hz hu).le_siteDist
              ((hX.stageLocalSeq hL 𝔫 m).bc_notMem_Ω_sc_succ x))
          have : ((n - 2 - (hX.stageLocalSeq hL 𝔫 m).toDomSeq.sc x : ℕ) : ℝ) +
              (hX.stageLocalSeq hL 𝔫 m).toDomSeq.sc x + 1 ≤ n := by
            exact_mod_cast (by omega : n - 2 - (hX.stageLocalSeq hL 𝔫 m).toDomSeq.sc x +
              (hX.stageLocalSeq hL 𝔫 m).toDomSeq.sc x + 1 ≤ n)
          linarith
  refine (H₁ hMc hϱ₁ h𝔫 h𝔱 ha hac.1 hZ hm hs hsa h hw₀ hζ hQ (fun x _ ↦ ?_) hrow).trans ?_
  · have := C.spacing_pos ((hX.stageLocalSeq hL 𝔫 m).toDomSeq.sc x)
    have := C.spacing_pos n
    positivity
  have hcard : (#Q : ℝ) * (C.spacing 0 / C.spacing n) ^ 4 ≤ (100 * (C.L * C.M * C.R n)) ^ 4 := by
    exact_mod_cast (hX.inCube.mono (filter_subset _ _)).card_mul_le le_rfl (Nat.le_succ n)
  rw [show δ / 2 * ((C.M : ℝ) * C.R n / 4) = δ / 8 * (C.M * C.R n) by ring]
  calc _ = C₂ * w₀ * (48 * κ * C.L ^ 8 * Real.exp (-(δ / 8 * (C.M * C.R n)))) *
        (#Q * (C.spacing 0 / C.spacing n) ^ 4) := by
        rw [mul_assoc _ _ (_ * _), ← mul_assoc _ (#Q : ℝ), mul_comm _ (#Q : ℝ), mul_assoc (#Q : ℝ),
          ← nsmul_eq_mul (#Q), ← sum_const]
        congr 1
        refine sum_congr rfl fun x _ ↦ ?_
        have := C.spacing_pos ((hX.stageLocalSeq hL 𝔫 m).toDomSeq.sc x)
        have := C.spacing_pos n
        field_simp
    _ ≤ C₂ * w₀ * (48 * κ * C.L ^ 8 * Real.exp (-(δ / 8 * (C.M * C.R n)))) *
        (100 * (C.L * C.M * C.R n)) ^ 4 := by gcongr
    _ = _ := by ring

end CoreLean.WilsonLoop
