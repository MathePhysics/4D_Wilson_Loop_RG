module

public import CoreLean.WilsonLoop.Core.BoxFirstOrderComparison

/-!
# The action of the last stage to the second order in the fluctuation field

Steps (3), (4), (5a) and (6) of the proof of `prop:wilson-terms` of the Core
(`Continuum Limit Drafts/BALABAN_CORE.tex`): the action `A(ζ, ·)` of the configuration of the last
stage at the data `e^{iB'}W₀`, against its expansion to the second order at the configuration for
`W₀`.

## Main statements

* `CoreLean.WilsonLoop.HasSupportMovedMinimiser.exists_norm_boxShellAction_expansion_le`: the
  expansion, with a remainder of the order `δ³ + αδ²`, for data with any small constant of
  regularity.

## Implementation notes

* **The radius of the base.** The Core takes the background field at the base `U_0` on the polydisc
  of radius `2C_d a_⋆`, and bounds the part `𝓗_2` of the second order by `B_6 δ²/(C_d a_⋆)`.  This
  gives the term `(MR)⁴ N M⁶ε δ²/a_⋆`, which is within the third number of `η_W` only with a
  constant which depends on `a_⋆`.  Data which are regular with the constant `2a_⋆` are regular with
  the largest constant `a^v_1/C'_d` of `lem:support-moved-minimiser` too, and the part of the first
  order does not depend on the radius
  (`DomainSeq.IsSupportBackgroundBase.supportBackgroundDeriv_eq`).  With this radius the remainder
  does not contain `a_⋆`.

## References

* Core, `prop:wilson-terms`, `lem:support-moved-minimiser`, `thm:background-field`.
-/

@[expose] public section

noncomputable section

open Finset
open scoped Matrix.Norms.L2Operator Topology

namespace CoreLean.WilsonLoop

open GaugeGroup SequenceIndex RetainedVariational

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput}
  {L : ℕ} {K : MinimiserConstants G r L} {Kd : BackgroundFieldNumbers} {eMc : ℕ}

/-- **The expansion of the action of the last stage to the second order** (Core,
`prop:wilson-terms`, steps (3), (4), (5a) and (6)).  Let `K` and `Kd` be numbers of `thm:minimiser`
and `lem:support-moved-minimiser`.  There are `ε₀ > 0`, `s₀ > 0` and `C₀ ≥ 0`, which depend on none
of `M`, the lattice, the label and the fields, with the following property.  Let the data `W₀` and
`W` be regular on `X ∩ W⁺` with the constant `ε ≤ ε₀`, `W = e^{iB'}W₀` on the bonds of the layers
for a field `B'` on `𝐁_0` with `‖B'‖ ≤ δ ≤ s₀`, let `U₀` be minimal on `X ∩ W⁺` for `W₀`, and let
its plaquettes with `ζ(p) ≠ 0` be at most `α (a₀/a_{j(p)})²`.  Then, with the part `K` of the first
order at the base `(W₀, U₀)` for the rows of `B'`,

`|A(ζ, U(W)) - A(ζ, U₀) - d/dt A(ζ, e^{ia₀tK}U₀)|_{t=0} - ½ Σ_p ζ(p)|a₀²(D_{U₀}K)(p)|²| ≤
  C₀ (M R_{h+1})⁴ N (δ³ + α δ²)`. -/
theorem HasSupportMovedMinimiser.exists_norm_boxShellAction_expansion_le
    (hS : HasSupportMovedMinimiser K hr hG Kd) (hMc : L * K.R₂ * K.M₁ ≤ L ^ eMc) :
    ∃ ε₀ s₀ C₀ : ℝ, 0 < ε₀ ∧ 0 < s₀ ∧ 0 ≤ C₀ ∧
      ∀ (C : CubeSystem) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G),
      𝔫.MinimiserSetting K hr hG eMc →
      ∀ (n : ℕ) (ℓ : Label C n) (P : ROperationParams) (X : Finset (C.pi n ℓ.ord_le).Idx)
        (hX : ℓ.IsSmallOld P.toOperationParams X),
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ (W₀ W : Data G C.toScales) (U₀ : GField G C.size),
      IsRegularData 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 P.depth)
        (ℓ.componentSupport X) W₀ ε →
      IsRegularData 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 P.depth)
        (ℓ.componentSupport X) W ε →
      IsMinimal 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 P.depth) (ℓ.componentSupport X)
        𝔫.cubeTest.hG 𝔫.cubeTest.a₀v W₀ (SupportField.restrict _ U₀) →
      ∀ (B' : ∀ i, Fin 4 × Site (C.cellNum i) → Mat) (δ : ℝ), 0 < δ → δ ≤ s₀ →
      (∀ i (hi : i ≤ C.k), ∀ b ∈ hX.boxBonds hL i hi, B' i b ∈ G.lie ∧ ‖B' i b‖ ≤ δ) →
      W.EqOnLayers (hX.stageLocalSeq hL 𝔫 P.depth) (ℓ.componentSupport X)
        (Data.expMul 𝔫.cubeTest.hG (hX.boxLieField hL 𝔫.cubeTest.hG B') W₀) →
      ∀ α : ℝ, 0 ≤ α → Real.sqrt N * α ≤ 1 / 512 →
      (∀ p ∈ plaquettesIn ((C.pi n ℓ.ord_le).unionSites X),
        ℓ.boxShellActionWeight P.toOperationParams X p ≠ 0 → (plaqDev U₀ p : ℝ) ≤
          α * (C.spacing 0 / C.spacing ((hX.stageLocalSeq hL 𝔫 P.depth).plaqMinLayer p)) ^ 2) →
      ‖plaquetteActionOn ((C.pi n ℓ.ord_le).unionSites X)
            (ℓ.boxShellActionWeight P.toOperationParams X)
            ((hX.localMinimiser hL 𝔫 P.depth W).extend 1).toConfig -
          plaquetteActionOn ((C.pi n ℓ.ord_le).unionSites X)
            (ℓ.boxShellActionWeight P.toOperationParams X) U₀.toConfig -
          (hX.stageLocalSeq hL 𝔫 P.depth).actionFirstOrder 𝔫.cubeTest.hG
            (ℓ.componentSupport X) W₀ U₀ (Kd.Cd * ε) Kd.B₆
            (ℓ.boxShellActionWeight P.toOperationParams X) (hX.boxFieldRows hL 𝔫 B') -
          ((1 / 2 * ∑ p ∈ plaquettesIn ((C.pi n ℓ.ord_le).unionSites X),
            ℓ.boxShellActionWeight P.toOperationParams X p * (C.spacing 0 ^ 2 *
              hs (D1 ((C.spacing 0 : ℝ) : ℂ) U₀.toConfig
                ((hX.stageLocalSeq hL 𝔫 P.depth).supportBackgroundDeriv 𝔫.cubeTest.hG
                  (ℓ.componentSupport X) W₀ U₀ (Kd.Cd * ε) Kd.B₆
                  (hX.boxFieldRows hL 𝔫 B')) p.2.1 p.2.2 p.1)) ^ 2 : ℝ) : ℂ)‖ ≤
        C₀ * (C.M * C.R (P.oldOrder n + 1)) ^ 4 * P.depth * (δ ^ 3 + α * δ ^ 2) := by
  have hB₆ := Kd.B₆_nonneg
  have hCd := Kd.Cd_pos
  have hCd' := Kd.Cd'_pos
  have ha₁ := K.a₁v_pos
  set b := Kd.B₆ + 1 with hb
  have hb₀ : 0 < b := by positivity
  set ε₁ := K.a₁v / Kd.Cd' with hε₁
  have hε₁₀ : 0 < ε₁ := by positivity
  have hε₁' : Kd.Cd' * ε₁ ≤ K.a₁v := (mul_div_cancel₀ _ hCd'.ne').le
  set ρ := Kd.Cd * ε₁ with hρ
  have hρ₀ : 0 < ρ := by positivity
  set C₁ := 2 * 512 ^ 3 * b ^ 3 + 8 * b ^ 2 + (4 * b + 8 * b ^ 2) / ρ with hC₁
  have hC₁₀ : 0 ≤ C₁ := by positivity
  refine ⟨ε₁, min (ρ / 2) (min (1 / 4) (1 / (1024 * b))), C₁ * (12 * (100 * (L : ℝ) ^ 2) ^ 4),
    hε₁₀, by positivity, by positivity, ?_⟩
  intro C hL 𝔫 h𝔫 n ℓ P X hX ε hε hεε₁ W₀ W U₀ hW₀ hW hU₀ B' δ hδ hδs hB' hWW₀ α hα hαs hP
  obtain ⟨hδρ, hδ₄, hδb⟩ := by simpa only [le_min_iff] using hδs
  have H := h𝔫.minimiserHyp_stageLocalSeq hX hL P.depth
  have base {ε' : ℝ} (hε' : 0 ≤ ε') (h : Kd.Cd' * ε' ≤ K.a₁v)
      (hreg : IsRegularData 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 P.depth)
        (ℓ.componentSupport X) W₀ ε') :
      (hX.stageLocalSeq hL 𝔫 P.depth).IsSupportBackgroundBase 𝔫.cubeTest.hG
        (ℓ.componentSupport X) 𝔫.cubeTest.a₀v W₀ U₀ (Kd.Cd * ε') Kd.B₆ :=
    hS.isSupportBackgroundBase_of_isMinimal hMc h𝔫 h𝔫.eMc_eq.ge le_rfl
      (h𝔫.stageSupport hX hL P.depth) hε' h hreg hU₀
  have hεa : Kd.Cd' * ε ≤ K.a₁v := (mul_le_mul_of_nonneg_left hεε₁ hCd'.le).trans hε₁'
  have hbase := base hε.le hεa hW₀
  have hbase₁ := base hε₁₀.le hε₁' (hW₀.mono hεε₁)
  have hεa₁ : ε ≤ K.a₁v :=
    (le_mul_of_one_le_left hε.le (by linarith [Kd.one_add_four_mul_Cd_le])).trans hεa
  set D := hX.stageLocalSeq hL 𝔫 P.depth with hD
  rw [hX.plaquetteActionOn_boxShellActionWeight_eq, hX.plaquetteActionOn_boxShellActionWeight_eq,
    hX.sum_boxShellActionWeight_mul_eq]
  replace hP := fun p hp ↦ hP p (plaquettesIn_mono (ℓ.componentSupport_subset X) hp)
  set Z := ℓ.componentSupport X with hZ
  set β := hX.boxLieField hL 𝔫.cubeTest.hG B' with hβ
  have hrows : D.lieRows 𝔫.cubeTest.hG β = hX.boxFieldRows hL 𝔫 B' :=
    hX.lieRows_boxLieField hL 𝔫 fun i hi b hb ↦ (hB' i hi b hb).1
  have hβn : ‖D.lieRows 𝔫.cubeTest.hG β‖ ≤ δ := (pi_norm_le_iff_of_nonneg hδ.le).2 fun c ↦
    hX.norm_val_boxLieField_le hL hδ.le hB' _ _
  have hβg (c) : D.lieRows 𝔫.cubeTest.hG β c ∈ G.lie := DomainSeq.lieRows_mem_lie β c
  have hreg : IsRegularData 𝔫.cubeTest.hr D Z (Data.expMul 𝔫.cubeTest.hG β W₀) ε :=
    (hWW₀.isRegularData_iff H.two_mul_L_le H.hasCollar).1 hW
  rw [hX.localMinimiser_congr hL 𝔫 hWW₀, ← hrows, DomainSeq.actionFirstOrder,
    hbase.supportBackgroundDeriv_eq hbase₁ (by positivity) hρ₀ hβg]
  obtain ⟨hrow, hact⟩ := Label.IsSmallOld.plaquetteActionOn_localMinimiser_expMul h𝔫 hεa₁
    hbase₁ hβn (by linarith) hδ₄ hreg (ℓ.boxShellActionWeight P.toOperationParams X)
  have hexp := hbase₁.norm_plaquetteActionOn_minimiser_sub_le hrow hβg hβn (by linarith) hB₆
    (ρ := b * δ) (by positivity) (mul_le_mul_of_nonneg_right (by linarith) hδ.le)
    (by
      rw [le_div_iff₀ (by positivity)] at hδb
      linarith) hα hαs hP
  rw [hact] at hexp
  refine hexp.trans ((mul_le_mul (b := C₁ * (δ ^ 3 + α * δ ^ 2)) ?_
    (hX.sum_boxShellActionWeight_mul_le hL 𝔫 Z) (sum_nonneg fun _ _ ↦ by positivity)
      (by positivity)).trans_eq ?_)
  · have hB₆b : Kd.B₆ ≤ b := by linarith
    have e₁ : 4 * Kd.B₆ * δ ^ 2 * α / ρ ≤ 4 * b / ρ * (α * δ ^ 2) := by
      rw [div_mul_eq_mul_div]
      gcongr ?_ / _
      nlinarith [mul_nonneg hα (sq_nonneg δ)]
    have e₂ : 8 * (b * δ) * Kd.B₆ * δ ^ 2 / ρ ≤ 8 * b ^ 2 / ρ * δ ^ 3 := by
      rw [div_mul_eq_mul_div]
      gcongr ?_ / _
      nlinarith [mul_le_mul_of_nonneg_left hB₆b (by positivity : 0 ≤ 8 * b * δ ^ 3)]
    have e₃ : 0 ≤ 8 * b ^ 2 * δ ^ 3 := by positivity
    have e₄ : 0 ≤ 2 * 512 ^ 3 * b ^ 3 * (α * δ ^ 2) := by positivity
    have e₅ : 0 ≤ 4 * b / ρ * δ ^ 3 := by positivity
    have e₆ : 0 ≤ 8 * b ^ 2 / ρ * (α * δ ^ 2) := by positivity
    rw [hC₁, add_div]
    linarith
  · rw [h𝔫.L_eq]
    ring

end CoreLean.WilsonLoop
