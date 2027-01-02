module

public import CoreLean.WilsonLoop.Core.StepBoundaryFamily
public import CoreLean.WilsonLoop.Core.StepRegionPolymers
public import CoreLean.WilsonLoop.Core.StepSymmetric
public import CoreLean.WilsonLoop.Core.StepWorldAction
public import CoreLean.WilsonLoop.Core.TrivialStepSymm

@[expose] public section

/-!
# The step on a density

Core (`BALABAN_CORE.tex`), `thm:step-density`. For constants chosen in the order of the core and small `γ` there are data of the construction (`StepFrame`) such that the density `ϱ₀` lies in the class
`IsStepDensity` and is invariant under the isometries of the grids (`IsSymmetric`), and the average of an invariant density of the order `n` of this class, times the factor of `c_{n+1} = g_n⁻² - g_{n+1}⁻² - β_{n+1} - β^c_{n+1}`, is an invariant density of the order `n + 1` of the class. The
families of the new scale depend on the families of the old density only, not on its labels, and `β_{n+1}`, `β^c_{n+1}` are any reference coefficients of them.

The step needs the invariance of the sums of the collected `𝐑`-terms under the isometries of the torus. It follows from the invariance of the density, which every step hands on: the measure of the term
without large-field regions stays invariant, and at the end of the order `n + 1` the sums of its `𝐑`-terms are invariant, too (Core, `lem:collected-terms`(iii); `StepSymmetric`).
-/

open Set Filter MeasureTheory

open scoped Classical Matrix Matrix.Norms.L2Operator Topology ENNReal NNReal

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedUnit Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage WalkLocal PairConcrete WalkFamilies WalkBridge RetainedSmallField SequenceOperators BlockFormDirichlet BlockFormDirichlet.LayerBump
open Cubes CubeGrid Blocks
open DensityTerm.ComponentForm HistoryTests CoreTerm

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem}

/-- **The constants on all tori, with the numbers of an operation** (Core `thm:step-density`, `thm:r-operation`, the constants of the construction): as `exists_stepWorld_tori_uniform`, with the numbers which the operation `𝐑` reads, in the order of the choices. The constants of the
minimiser have any given property `Q` which holds for all of them beyond some thresholds, and the block size `M_c` lies above a given number `m₀`, which may depend on the constants of the minimiser. The constant `K_reg` of the currents depends on `L` and `G`, and the lower bound `ϖ₀` of the number `ϖ` of the regularity depends also on the ratio of the
thresholds. The factor `f` of the radii is as large, and the number `c` of the radii of the rotations, of the boundary fields, and of the anchors is as small as we like, after the block size. -/
theorem exists_stepWorld_tori_radii (G : GaugeGroup N) [CompactSpace G.carrier]
    [ConnectedSpace G.carrier] (hG : G.LieInput) (hsimple : G.IsSimple) {L : ℕ} (hL : 49 ≤ L)
    (hLo : Odd L) {Q : ∀ r : ℝ, G.IsLogRadius r → MinimiserConstants G r L → Prop}
    (hQ : ∀ (r : ℝ) (hr : G.IsLogRadius r), ∀ᶠ K in MinimiserConstants.orbitRegime L hr hG, Q r hr K)
    (m₀ : ∀ (r : ℝ) (hr : G.IsLogRadius r) (K : MinimiserConstants G r L), K.IsMinimalOrbit hr hG → Q r hr K → ℕ) :
    ∃ (r : ℝ) (hr : G.IsLogRadius r) (Kₘ : MinimiserConstants G r L) (hKₘ : Kₘ.IsMinimalOrbit hr hG) (hQₘ : Q r hr Kₘ) (eMc : ℕ), m₀ r hr Kₘ hKₘ hQₘ ≤ eMc ∧
    ∃ (Kreg : ℝ) (ϖ₀ : ℝ → ℝ), 1 ≤ Kreg ∧ ((∃ c₁ : ℝ, 0 < c₁ ∧ LayerCurrentHold (N := N) hG L c₁ (Kreg / 2)) ∧ 6 * (N : ℝ) ≤ Kreg) ∧ (∀ Cα : ℝ, 1 ≤ Cα → 0 < ϖ₀ Cα) ∧
    ∃ κ₁ : ℝ, ∀ κ κ₀ : ℝ, κ₁ ≤ κ → 8 < κ₀ → ∃ e₀ : ℕ, ∀ e : ℕ, e₀ ≤ e →
      eMc + 2 ≤ e ∧ ∃ cA : ℝ, 0 < cA ∧
    ∀ (D : ThresholdData), 1 / 2 < D.p₀ → D.p₀ + 2 < D.q₀ →
      D.p₀ + D.r * Real.log 4 / Real.log L + 1 < D.q₀ → D.q₁ = D.q₀ → D.A₁ ≤ cA * D.A₀ →
      ∀ b : ℝ, 0 ≤ b → ∀ f₁ c₁ : ℝ, 0 < c₁ →
    ∃ E₀c c f ϖ γ₅ : ℝ, 0 < E₀c ∧ (0 < c ∧ c ≤ c₁) ∧ (1 ≤ f ∧ f₁ ≤ f) ∧ (ϖ₀ (max 1 (D.Cα₀ / D.Cα₁)) ≤ ϖ ∧ 32 * ϖ ≤ 1) ∧ 0 < γ₅ ∧ ∀ (γ : ℝ) (hγ : 0 < γ), γ ≤ γ₅ →
    ∀ (C : CubeSystem) (s : StepNumbers), s.IsAdmissible { D with γ := γ, γ_pos := hγ } C →
      C.L = L → C.eM = e → eMc ≤ C.eM₂ → 20 * C.M * C.L ^ C.k < C.size →
      (∀ i ≤ C.k, 516 * C.M * C.R i * C.L ^ i ≤ C.size) → s.κs ≤ 1 / 4 →
    ∀ ℓr : ∀ m, C.mT ≤ m → ℝ, (∀ m h, (C.M : ℝ) ≤ ℓr m h ∧ ℓr m h ≤ Lattices.ellT C.L m) →
    ∀ 𝓕 : ∀ m h, RelicClasses N (C.onTorus m h), ∀ (op : ℕ → ROperationParams) (s₀ : ℝ)
      (nb : BaseNumbers),
    ∃ Φ : ∀ m (h : C.mT ≤ m), StepFrame (C.onTorus m h) G,
      (∀ m h, (Φ m h).IsFor s κ κ₀ E₀c c c ∧ (Φ m h).HasOperationRadii f c ϖ 1 (max 1 (D.Cα₀ / D.Cα₁)) Kreg ∧ (Φ m h).c.HasMinimiser Kₘ eMc ∧
        (Φ m h).ℓr = ℓr m h ∧ (Φ m h).Sp.relicFamilies = 𝓕 m h ∧ (Φ m h).c.op = op ∧
        (Φ m h).c.boxSmallness = s₀ ∧ (Φ m h).nb = nb ∧
        ∀ q, (Φ m h).Sp.relicNumber q = relicCount (C.onTorus m h) s.ĝ q.1) ∧
      ∃ K : StepConsts G, ∀ n (hk : n < C.k), ∀ m h,
        (Φ m h).SeqAgree (.torus (C.onTorus m h).toScales (C.onTorus m h).eM
          (C.onTorus m h).eM_le_mT (Φ m h).R₁ (n + 1) hk) ∧
        ∃ 𝒲 : StepWorld ((Φ m h).withSeq (.torus (C.onTorus m h).toScales (C.onTorus m h).eM
          (C.onTorus m h).eM_le_mT (Φ m h).R₁ (n + 1) hk)), 𝒲.consts = K ∧
          StepRegionNums 𝒲 hk b := by
  obtain ⟨R₀, rfl⟩ : ∃ R₀ : SeqDom, R₀.L = L :=
    ⟨{  L := L
        L_odd := hLo
        three_le_L := by omega
        k := 0
        mT := 1
        one_le_mT := le_rfl
        mM := 0
        mM_le := zero_le_one
        R := 1
        one_le_R := le_rfl
        Ω := fun j => if j = 0 then univ else ∅
        Ω_zero := ite_eq_left rfl
        Ω_succ := fun j => by rw [ite_eq_right (Nat.succ_ne_zero j)]; exact empty_subset _
        Ω_top := fun j hj => ite_eq_right (by omega)
        cubes := fun j h1 h2 => absurd h2 (by omega)
        sep := fun j h1 h2 => absurd h2 (by omega) }, rfl⟩
  have hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ) := isConnected_iff_connectedSpace.2 inferInstance
  obtain ⟨W, hWQ, hWm, hWK⟩ := exists_groundStage hG hconn hsimple R₀ hL hQ m₀
  obtain ⟨κ₁, H⟩ := W.exists_actionStage
  have hKr : 1 ≤ W.Kroot := W.roots.2.1
  have hKr₀ : 0 < 32 * W.Kroot := by linarith only [hKr]
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  refine ⟨W.r, W.hr, W.K, W.hK, hWQ, W.eMc, hWm, 32 * W.Kroot, fun Cα ↦ min (1 / 16) (min (1 / (2 * (|W.Cgau| + 1))) (1 / Cα)) / (32 * W.Kroot), by linarith only [hKr],
    ⟨⟨W.croot, W.roots.1, W.roots.2.2.1.mono (by linarith only [hKr])⟩, by linarith only [hWK, hN]⟩, fun Cα hCα ↦ ?_, κ₁, fun κ κ₀ hκ hκ₀ => ?_⟩
  · have h₁ : 0 < Cα := one_pos.trans_le hCα
    positivity
  obtain ⟨e₀, H⟩ := H κ hκ
  refine ⟨e₀, fun e he => ?_⟩
  obtain ⟨S, ⟨hSK, hSe, hSc, hSr⟩, ⟨Z⟩⟩ := H e he
  have h6 := S.eMc_le
  refine ⟨by omega, min S.O.c₈ (Real.pi / 2 * S.O.C₁₂), lt_min S.O.c₈_pos (mul_pos (half_pos Real.pi_pos) S.C₁₂_pos), fun D hp₀ hq hqr hq₁ hA b hb f₁ c₁ hc₁ => ?_⟩
  obtain ⟨T, ⟨Y⟩, ⟨hTf, hTc, hTθ, hTh⟩, hTJ, hTα, hTr⟩ := exists_thresholdStage Z D hp₀ hq hq₁ hA hκ₀ hb (f₁ := f₁) (c₁ := c₁) hc₁
  have hTK : T.Kτ = W.Kroot := T.Kτ_eq.trans hSr
  have hcr : 16 * T.cr ≤ 1 := by
    have h := T.cr_CJ
    rwa [hTJ, mul_one] at h
  have hϖ : T.cr / (32 * W.Kroot) ≤ T.cr / 32 := div_le_div_of_nonneg_left T.cr_pos.le (by norm_num) (by linarith only [hKr])
  obtain ⟨γ₅, hγ₅, H⟩ := T.exists_gamma_stepWorld Y hp₀ hq hqr hq₁
  refine ⟨T.E₀c, T.cρ, T.f, T.cr / (32 * W.Kroot), γ₅, T.E₀c_pos, ⟨T.cρ_pos, hTc⟩, ⟨T.one_le_f, hTf⟩, ⟨div_le_div_of_nonneg_right (hSc ▸ hTr) hKr₀.le, by linarith only [hϖ, hcr]⟩, hγ₅, fun γ hγ hle C s hs a1 a2 a3 a4
      a5 a6 ℓr hℓ 𝓕 op s₀ nb => ?_⟩
  have hM : (C.L + 9) * C.M₂ ≤ C.M := by
    refine le_trans (Nat.mul_le_mul_right _ ?_) C.L_sq_mul_M₂_le_M
    rw [a1, pow_two]
    calc R₀.L + 9 ≤ 2 * R₀.L := by omega
      _ ≤ R₀.L * R₀.L := Nat.mul_le_mul_right _ (by omega)
  have hsize : ∀ m (h : C.mT ≤ m), C.size ≤ (C.onTorus m h).size := fun m h =>
    Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right C.L_pos (Nat.add_le_add_right h C.k))
  have key := fun m (h : C.mT ≤ m) => H γ hγ hle (C.onTorus m h) s { hs with } a1 a2
      (by change S.eMc ≤ C.eM₂; omega) hM (a4.trans_le (hsize m h)) (fun i hi =>
      (a5 i hi).trans (hsize m h)) a6 (ℓr m h) (hℓ m h) (𝓕 m h) op s₀ nb
  choose hα Φ h1 hrad hmin h2 h3 hop hbox hnb h4 h5 using key
  rw [hTθ, hTh] at h1
  rw [hTJ, hTα, hTK] at hrad
  refine ⟨Φ, fun m h => ⟨h1 m h, hrad m h, ⟨(hmin m h).isSame.trans hSK, (hmin m h).eMc_eq.trans hSe⟩,
      h2 m h, h3 m h, hop m h, hbox m h, hnb m h, h4 m h⟩,
      T.stepConsts C s ((T.collection C s (hα C.mT le_rfl)).depth C) S.A.Br, fun n hk m h =>
      ⟨(h5 m h n hk).1, ?_⟩⟩
  obtain ⟨𝒲, hc, hN⟩ := (h5 m h n hk).2
  exact ⟨𝒲, hc.trans (congrArg (fun d => T.stepConsts C s d S.A.Br) (CollectionRadii.depth_onTorus _ C m h)), hN⟩

/-- **The constants on all tori, for every block size** (Core `thm:step-density`): one choice of
the constants for the systems on all larger tori, for given reference lengths of the coefficients.
The numbers `op` of the operations and the smallness `s₀` of the boxes, which the histories read
(`def:history` (iii)(c)), are fixed before the step (`def:admissible`): the frame carries the given
ones. The block size `M₂` is any one with `M_c ≤ M₂` and `L² M₂ ≤ M` (`def:parameters`), with
`M_c = L^{eMc}` and `L² M_c ≤ M`, and one choice of the constants `K` serves all the steps on all
the tori (`sec:labels`). It implies `exists_stepWorld_tori`, which fixes one exponent of `M₂` and
chooses the constants per step. The constants of the minimiser are known before `κ`, and so before
`γ`, and have any given property `Q` which holds for all of them beyond some thresholds. -/
theorem exists_stepWorld_tori_uniform (G : GaugeGroup N) [CompactSpace G.carrier]
    [ConnectedSpace G.carrier] (hG : G.LieInput) (hsimple : G.IsSimple) {L : ℕ} (hL : 49 ≤ L)
    (hLo : Odd L) {Q : ∀ r : ℝ, G.IsLogRadius r → MinimiserConstants G r L → Prop}
    (hQ : ∀ (r : ℝ) (hr : G.IsLogRadius r), ∀ᶠ K in MinimiserConstants.orbitRegime L hr hG, Q r hr K) :
    ∃ (r : ℝ) (hr : G.IsLogRadius r) (Kₘ : MinimiserConstants G r L) (eMc : ℕ),
      Kₘ.IsMinimalOrbit hr hG ∧ Q r hr Kₘ ∧
    ∃ κ₁ : ℝ, ∀ κ κ₀ : ℝ, κ₁ ≤ κ → 8 < κ₀ → ∃ e₀ : ℕ, ∀ e : ℕ, e₀ ≤ e →
      eMc + 2 ≤ e ∧ ∃ cA : ℝ, 0 < cA ∧
    ∀ (D : ThresholdData), 1 / 2 < D.p₀ → D.p₀ + 2 < D.q₀ →
      D.p₀ + D.r * Real.log 4 / Real.log L + 1 < D.q₀ → D.q₁ = D.q₀ → D.A₁ ≤ cA * D.A₀ →
      ∀ b : ℝ, 0 ≤ b →
    ∃ E₀c cθ ch γ₅ : ℝ, 0 < E₀c ∧ 0 < cθ ∧ 0 < ch ∧ 0 < γ₅ ∧ ∀ (γ : ℝ) (hγ : 0 < γ), γ ≤ γ₅ →
    ∀ (C : CubeSystem) (s : StepNumbers), s.IsAdmissible { D with γ := γ, γ_pos := hγ } C →
      C.L = L → C.eM = e → eMc ≤ C.eM₂ → 20 * C.M * C.L ^ C.k < C.size →
      (∀ i ≤ C.k, 516 * C.M * C.R i * C.L ^ i ≤ C.size) → s.κs ≤ 1 / 4 →
    ∀ ℓr : ∀ m, C.mT ≤ m → ℝ, (∀ m h, (C.M : ℝ) ≤ ℓr m h ∧ ℓr m h ≤ Lattices.ellT C.L m) →
    ∀ 𝓕 : ∀ m h, RelicClasses N (C.onTorus m h), ∀ (op : ℕ → ROperationParams) (s₀ : ℝ)
      (nb : BaseNumbers),
    ∃ Φ : ∀ m (h : C.mT ≤ m), StepFrame (C.onTorus m h) G,
      (∀ m h, (Φ m h).IsFor s κ κ₀ E₀c cθ ch ∧ (Φ m h).c.HasMinimiser Kₘ eMc ∧
        (Φ m h).ℓr = ℓr m h ∧ (Φ m h).Sp.relicFamilies = 𝓕 m h ∧ (Φ m h).c.op = op ∧
        (Φ m h).c.boxSmallness = s₀ ∧ (Φ m h).nb = nb ∧
        ∀ q, (Φ m h).Sp.relicNumber q = relicCount (C.onTorus m h) s.ĝ q.1) ∧
      ∃ K : StepConsts G, ∀ n (hk : n < C.k), ∀ m h,
        (Φ m h).SeqAgree (.torus (C.onTorus m h).toScales (C.onTorus m h).eM
          (C.onTorus m h).eM_le_mT (Φ m h).R₁ (n + 1) hk) ∧
        ∃ 𝒲 : StepWorld ((Φ m h).withSeq (.torus (C.onTorus m h).toScales (C.onTorus m h).eM
          (C.onTorus m h).eM_le_mT (Φ m h).R₁ (n + 1) hk)), 𝒲.consts = K ∧
          StepRegionNums 𝒲 hk b := by
  obtain ⟨r, hr, Kₘ, hKₘ, hQₘ, eMc, _, Kreg, ϖ₀, _, _, _, κ₁, H⟩ := exists_stepWorld_tori_radii G hG hsimple hL hLo (Q := Q) hQ (fun _ _ _ _ _ ↦ 0)
  refine ⟨r, hr, Kₘ, eMc, hKₘ, hQₘ, κ₁, fun κ κ₀ hκ hκ₀ ↦ ?_⟩
  obtain ⟨e₀, H⟩ := H κ κ₀ hκ hκ₀
  refine ⟨e₀, fun e he ↦ ?_⟩
  obtain ⟨he₂, cA, hcA, H⟩ := H e he
  refine ⟨he₂, cA, hcA, fun D h1 h2 h3 h4 h5 b hb ↦ ?_⟩
  obtain ⟨E₀c, c, f, ϖ, γ₅, k1, ⟨k2, _⟩, _, _, k4, H⟩ := H D h1 h2 h3 h4 h5 b hb 1 1 one_pos
  refine ⟨E₀c, c, c, γ₅, k1, k2, k2, k4, fun γ hγ hle C s hs a1 a2 a3 a4 a5 a6 ℓr hℓ 𝓕 op s₀ nb ↦ ?_⟩
  obtain ⟨Φ, hΦ, K, hK⟩ := H γ hγ hle C s hs a1 a2 a3 a4 a5 a6 ℓr hℓ 𝓕 op s₀ nb
  exact ⟨Φ, fun m h ↦ ⟨(hΦ m h).1, (hΦ m h).2.2⟩, K, hK⟩

/-- **The constants on all tori**: one choice of the constants for the systems on all larger tori,
for given reference lengths of the coefficients. The numbers `op` of the operations and the
smallness `s₀` of the boxes, which the histories read (`def:history` (iii)(c)), are fixed before the
step (`def:admissible`): the frame carries the given ones. The exponent of `M₂` is that of `M_c`; see
`exists_stepWorld_tori_uniform` for every compatible `M₂` and one choice of constants for all the
steps. The constants of the minimiser have any given property `Q` which holds for all of them beyond
some thresholds. -/
theorem exists_stepWorld_tori (G : GaugeGroup N) [CompactSpace G.carrier]
    [ConnectedSpace G.carrier] (hG : G.LieInput) (hsimple : G.IsSimple) {L : ℕ} (hL : 49 ≤ L)
    (hLo : Odd L) {Q : ∀ r : ℝ, G.IsLogRadius r → MinimiserConstants G r L → Prop}
    (hQ : ∀ (r : ℝ) (hr : G.IsLogRadius r), ∀ᶠ K in MinimiserConstants.orbitRegime L hr hG, Q r hr K) :
    ∃ (r : ℝ) (hr : G.IsLogRadius r) (Kₘ : MinimiserConstants G r L) (eMc : ℕ),
      Kₘ.IsMinimalOrbit hr hG ∧ Q r hr Kₘ ∧
    ∃ κ₁ : ℝ, ∀ κ κ₀ : ℝ, κ₁ ≤ κ → 8 < κ₀ → ∃ e₀ : ℕ, ∀ e : ℕ, e₀ ≤ e →
      ∃ (e₂ : ℕ) (cA : ℝ), 0 < cA ∧
    ∀ (D : ThresholdData), 1 / 2 < D.p₀ → D.p₀ + 2 < D.q₀ →
      D.p₀ + D.r * Real.log 4 / Real.log L + 1 < D.q₀ → D.q₁ = D.q₀ → D.A₁ ≤ cA * D.A₀ →
      ∀ b : ℝ, 0 ≤ b →
    ∃ E₀c cθ ch γ₅ : ℝ, 0 < E₀c ∧ 0 < cθ ∧ 0 < ch ∧ 0 < γ₅ ∧ ∀ (γ : ℝ) (hγ : 0 < γ), γ ≤ γ₅ →
    ∀ (C : CubeSystem) (s : StepNumbers), s.IsAdmissible { D with γ := γ, γ_pos := hγ } C →
      C.L = L → C.eM = e → C.eM₂ = e₂ → 20 * C.M * C.L ^ C.k < C.size →
      (∀ i ≤ C.k, 516 * C.M * C.R i * C.L ^ i ≤ C.size) → s.κs ≤ 1 / 4 →
    ∀ ℓr : ∀ m, C.mT ≤ m → ℝ, (∀ m h, (C.M : ℝ) ≤ ℓr m h ∧ ℓr m h ≤ Lattices.ellT C.L m) →
    ∀ 𝓕 : ∀ m h, RelicClasses N (C.onTorus m h), ∀ (op : ℕ → ROperationParams) (s₀ : ℝ)
      (nb : BaseNumbers),
    ∃ Φ : ∀ m (h : C.mT ≤ m), StepFrame (C.onTorus m h) G,
      (∀ m h, (Φ m h).IsFor s κ κ₀ E₀c cθ ch ∧ (Φ m h).c.HasMinimiser Kₘ eMc ∧
        (Φ m h).ℓr = ℓr m h ∧ (Φ m h).Sp.relicFamilies = 𝓕 m h ∧ (Φ m h).c.op = op ∧
        (Φ m h).c.boxSmallness = s₀ ∧ (Φ m h).nb = nb ∧
        ∀ q, (Φ m h).Sp.relicNumber q = relicCount (C.onTorus m h) s.ĝ q.1) ∧
      ∀ n (hk : n < C.k), ∃ K : StepConsts G, ∀ m h,
        (Φ m h).SeqAgree (.torus (C.onTorus m h).toScales (C.onTorus m h).eM
          (C.onTorus m h).eM_le_mT (Φ m h).R₁ (n + 1) hk) ∧
        ∃ 𝒲 : StepWorld ((Φ m h).withSeq (.torus (C.onTorus m h).toScales (C.onTorus m h).eM
          (C.onTorus m h).eM_le_mT (Φ m h).R₁ (n + 1) hk)), 𝒲.consts = K ∧
          StepRegionNums 𝒲 hk b := by
  obtain ⟨r, hr, Kₘ, eMc, hKₘ, hQₘ, κ₁, H⟩ := exists_stepWorld_tori_uniform G hG hsimple hL hLo (Q := Q) hQ
  refine ⟨r, hr, Kₘ, eMc, hKₘ, hQₘ, κ₁, fun κ κ₀ hκ hκ₀ => ?_⟩
  obtain ⟨e₀, H⟩ := H κ κ₀ hκ hκ₀
  refine ⟨e₀, fun e he => ?_⟩
  obtain ⟨-, cA, hcA, H⟩ := H e he
  refine ⟨eMc, cA, hcA, fun D h1 h2 h3 h4 h5 b hb => ?_⟩
  obtain ⟨E₀c, cθ, ch, γ₅, k1, k2, k3, k4, H⟩ := H D h1 h2 h3 h4 h5 b hb
  refine ⟨E₀c, cθ, ch, γ₅, k1, k2, k3, k4,
    fun γ hγ hle C s hs a1 a2 a3 a4 a5 a6 ℓr hℓ 𝓕 op s₀ nb => ?_⟩
  obtain ⟨Φ, hΦ, K, hK⟩ := H γ hγ hle C s hs a1 a2 a3.ge a4 a5 a6 ℓr hℓ 𝓕 op s₀ nb
  exact ⟨Φ, hΦ, fun n hk => ⟨K, hK n hk⟩⟩

/-- **The constants**: for constants chosen in the order of the core and small `γ` there is a frame
of the construction which belongs to the system of parameters, with the objects common to all the
steps, for the reference sequence of every step, and with the numbers for the terms of the regions
(`StepRegionNums`); the spaces of pairs do not depend on this sequence (`exists_agreeAt`). The
classes `𝓕` of the families of the relic terms are arbitrary, and the number of these terms is
`𝒩_X`. The numbers `op` of the operations and the smallness `s₀` of the boxes, which the histories
read (`def:history` (iii)(c)), are fixed before the step (`def:admissible`): the frame carries the
given ones. -/
theorem exists_stepWorld (G : GaugeGroup N) [CompactSpace G.carrier] [ConnectedSpace G.carrier] (hG : G.LieInput) (hsimple : G.IsSimple) {L : ℕ} (hL : 49 ≤ L) (hLo : Odd L) :
    ∃ (r : ℝ) (hr : G.IsLogRadius r) (Kₘ : MinimiserConstants G r L) (eMc : ℕ), Kₘ.IsMinimalOrbit hr hG ∧
    ∃ κ₁ : ℝ, ∀ κ κ₀ : ℝ, κ₁ ≤ κ → 8 < κ₀ → ∃ e₀ : ℕ, ∀ e : ℕ, e₀ ≤ e → ∃ (e₂ : ℕ) (cA : ℝ), 0 < cA ∧
    ∀ (D : ThresholdData), 1 / 2 < D.p₀ → D.p₀ + 2 < D.q₀ → D.p₀ + D.r * Real.log 4 / Real.log L + 1 < D.q₀ → D.q₁ = D.q₀ → D.A₁ ≤ cA * D.A₀ → ∀ b : ℝ, 0 ≤ b →
    ∃ E₀c cθ ch γ₅ : ℝ, 0 < E₀c ∧ 0 < cθ ∧ 0 < ch ∧ 0 < γ₅ ∧ ∀ (γ : ℝ) (hγ : 0 < γ), γ ≤ γ₅ →
    ∀ (C : CubeSystem) (s : StepNumbers), s.IsAdmissible { D with γ := γ, γ_pos := hγ } C → C.L = L → C.eM = e → C.eM₂ = e₂ → 20 * C.M * C.L ^ C.k < C.size →
      (∀ i ≤ C.k, 516 * C.M * C.R i * C.L ^ i ≤ C.size) → s.κs ≤ 1 / 4 → ∀ 𝓕 : RelicClasses N C,
    ∀ (op : ℕ → ROperationParams) (s₀ : ℝ) (nb : BaseNumbers),
    ∃ Φ : StepFrame C G, Φ.IsFor s κ κ₀ E₀c cθ ch ∧ Φ.c.HasMinimiser Kₘ eMc ∧ Φ.Sp.relicFamilies = 𝓕 ∧ Φ.c.op = op ∧
        Φ.c.boxSmallness = s₀ ∧ Φ.nb = nb ∧ (∀ q, Φ.Sp.relicNumber q = relicCount C s.ĝ q.1) ∧ ∀ n
        (hk : n < C.k), Φ.SeqAgree (.torus C.toScales C.eM C.eM_le_mT Φ.R₁ (n + 1) hk) ∧
      ∃ 𝒲 : StepWorld (Φ.withSeq (.torus C.toScales C.eM C.eM_le_mT Φ.R₁ (n + 1) hk)), StepRegionNums 𝒲 hk b := by
  obtain ⟨r, hr, Kₘ, eMc, hKₘ, _, κ₁, h⟩ := exists_stepWorld_tori G hG hsimple hL hLo (Q := fun _ _ _ ↦ True) fun _ _ ↦ Eventually.of_forall fun _ ↦ trivial
  refine ⟨r, hr, Kₘ, eMc, hKₘ, κ₁, fun κ κ₀ hκ hκ₀ => ?_⟩
  obtain ⟨e₀, h⟩ := h κ κ₀ hκ hκ₀
  refine ⟨e₀, fun e he => ?_⟩
  obtain ⟨e₂, cA, hcA, h⟩ := h e he
  refine ⟨e₂, cA, hcA, fun D h1 h2 h3 h4 h5 b hb => ?_⟩
  obtain ⟨E₀c, cθ, ch, γ₅, k1, k2, k3, k4, h⟩ := h D h1 h2 h3 h4 h5 b hb
  refine ⟨E₀c, cθ, ch, γ₅, k1, k2, k3, k4, fun γ hγ hle C s hs a1 a2 a3 a4 a5 a6 𝓕 op s₀ nb => ?_⟩
  have hℓ : ∀ m, C.mT ≤ m → (C.M : ℝ) ≤ Lattices.ellT C.L m ∧ (Lattices.ellT C.L m : ℝ) ≤ Lattices.ellT C.L m := fun m h => by
    have h1 : ((C.L ^ C.eM : ℕ) : ℝ) ≤ (C.L : ℝ) ^ m := by exact_mod_cast Nat.pow_le_pow_right C.L_pos (C.eM_le_mT.trans h)
    have h2 : (0 : ℝ) ≤ (C.L : ℝ) ^ m := by positivity
    exact ⟨h1.trans (by show _ ≤ 2 * (C.L : ℝ) ^ m; linarith only [h2]), le_rfl⟩
  obtain ⟨Φ, H, H𝒲⟩ := h γ hγ hle C s hs a1 a2 a3 a4 a5 a6 (fun m _ => Lattices.ellT C.L m) hℓ
      (fun m h => if hm : C.mT = m then by subst hm; exact 𝓕 else fun _ _ => ∅) op s₀ nb
  obtain ⟨b1, bmin, -, b2, bop, bbox, bnb, b3⟩ := H C.mT le_rfl
  refine ⟨Φ C.mT le_rfl, b1, bmin, b2.trans (dite_eq_left rfl), bop, bbox, bnb, b3, fun n hk => ?_⟩
  obtain ⟨K, hK⟩ := H𝒲 n hk
  obtain ⟨c1, 𝒲, -, c2⟩ := hK C.mT le_rfl
  exact ⟨c1, 𝒲, c2⟩

namespace StepWorld

variable {Φ : StepFrame C G} (𝒲 : StepWorld Φ) {n : ℕ} {hk : n < C.k} {Rf : ∀ j (hj : j ≤ C.k), RTermFamily N (C.pi j hj)}

include 𝒲 in
/-- **The step on a density of the class**, with the new families of a step on the torus. -/
theorem stepHolds [ConnectedSpace G.carrier] (hk₀ : n + 1 ≤ Φ.D₀.toSeqDom.k) {ϱ : Density C G n} (𝒯 : TorusStep 𝒲 hk Rf ϱ.couplings) (h : Φ.IsStepDensity Rf ϱ) {b : ℝ} (hb : ∀ j, 1 ≤ j → j ≤ n → |(Φ.s.g (j - 1) ^ 2)⁻¹ - (Φ.s.g j ^ 2)⁻¹| ≤ b) (hcol : Φ.CollectedCovariant hk Rf)
    (hN : StepRegionNums 𝒲 hk b) :
    Φ.StepHoldsWith hk Rf ϱ (fun _ => 𝒯.E) (fun _ => 𝒯.Ec) (newRf Rf (n + 1) hk 𝒯.Rn) := by
  have hκ : Φ.c.κ ≤ 23 / 20 * Φ.c.κ := by
    have := 𝒲.κ_nonneg
    linarith only [this]
  have hF := h.rFamilies
  obtain ⟨R1, R2, R4⟩ := 𝒯.Rn_isBounded hF hk₀
  have R3 := R4.of_large 𝒲.classes.valid .strict
  have hϱ := 𝒲.classes.ϱ_nonneg (n + 1)
  have hRF : Φ.IsRFamily hk 𝒯.Rn :=
    { bounded := { R1 with norm_le := fun X hX q hq => (R1.norm_le X hX q hq).trans (mul_exp_linSize_le _ (half_le_self hϱ) hϱ hκ X) }
      openDomains := R2
      conj_mem := 𝒯.Rn_conj_mem
      real := fun X q _ hr => 𝒯.Rn_im hr
      defined := R3 }
  have hsub : ∀ F, Φ.Sp.derivedOver (n + 1) hk F ⊆ torusOver Φ.D₀ hk (Φ.openOver Rf (n + 1)) F :=
    𝒲.classes.derivedOver_subset hk fun j hj h1 h2 => hF j hj h1 (Nat.lt_succ_iff.1 h2)
  have hsub' : ∀ F, Φ.Sp.derived (n + 1) hk F ⊆ overPairs (torusOver Φ.D₀ hk (Φ.openOver Rf (n + 1))) F := fun F _ ⟨U, hU⟩ => ⟨U, hsub F hU⟩
  have hEc := 𝒯.Ec_isRegularAlong hF
  have hEcS := 𝒯.Ec_sumCovariant hF hcol
  have hRn : newRf Rf (n + 1) hk 𝒯.Rn (n + 1) hk = 𝒯.Rn := newRf_self Rf hk 𝒯.Rn
  have hRnf : newRf Rf (n + 1) hk 𝒯.Rn (n + 1) = fun _ => 𝒯.Rn := funext fun _ => hRn
  have hRf : ∀ j (hj : j ≤ C.k), j ≤ n → newRf Rf (n + 1) hk 𝒯.Rn j hj = Rf j hj := fun j hj h1 => newRf_of_ne Rf hk 𝒯.Rn hj (by omega)
  refine StepFrame.stepHolds_of_terms (Rf' := newRf Rf (n + 1) hk 𝒯.Rn) h (E := fun _ => 𝒯.E) (Ec := fun _ => 𝒯.Ec) hk₀ hRf (fun m hm => 𝒲.classes.openOver_congr hk hRf hm) (hRn.symm ▸ hRF)
    { regular := 𝒯.E_isRegular.weaken le_rfl 𝒲.E₀_pos.le hκ
      regular_rate := 𝒯.E_isRegular.weaken 𝒲.E₀_le (𝒲.E₀_pos.le.trans 𝒲.E₀_le) le_rfl
      regular_sum := 𝒯.E_sumCovariant
      regular_real := RegularFamily.realPart_isRealOnReal _ _
      regularC := (hEc.mono hsub).weaken le_rfl (𝒲.Ec_nonneg _ hk) hκ
      regularC_rate := hEc.mono hsub
      regularC_sum := hEcS.mono hsub'
      regularC_real := fun X z q hq hr => 𝒯.Ec_isRealOnReal hF X z q (hsub' X hq) hr
      second := hEc.weaken le_rfl (𝒲.Ec_nonneg _ hk) hκ
      second_sum := hEcS }
    (𝒯.exists_coefficient rfl hk₀) (𝒯.exists_coefficientC hF hcol rfl hk₀) (hRn.symm ▸ R1) (hRn.symm ▸ ⟨_, R4⟩) fun β βc _ _ t ht => ?_
  obtain ⟨f, hf, T, t', hs, hW, hε, hεb, hεs, hg, hΩD, h0, ht'⟩ := 𝒲.exists_splitSetting hk h ht
  -- the numbers of the plaquettes of `V_n`
  have hεn : (C.L : ℝ) ^ 2 * (Φ.c.historyTests.ε n).toReal ≤ regAvgSmallConst G Φ.c.r C.L := by
    have H := 𝒲.split n hk
    have h1 := H.data_le.trans (min_le_right _ _)
    have h2 := H.hyp.numbers.κs_pos.le
    have h3 : 0 < H.ε := ENNReal.ofReal_pos.1 (H.hyp.numbers.ε_pos.trans_le H.ε_le)
    have h4 := ENNReal.toReal_le_of_le_ofReal h3.le H.ε_le
    have hL : 0 ≤ (C.L : ℝ) ^ 2 := by positivity
    have h5 : (C.L : ℝ) ^ 2 * H.ε ≤ 2 * (C.L : ℝ) ^ 2 * (1 + Φ.c.historyTests.κs) * H.ε := by
      have h6 : 0 ≤ (C.L : ℝ) ^ 2 * H.ε := mul_nonneg hL h3.le
      have h7 := mul_nonneg h6 h2
      linarith only [h6, h7]
    have h6 : 0 ≤ 𝒲.cs := (mul_nonneg hL h3.le).trans (h5.trans h1)
    exact ((mul_le_mul_of_nonneg_left h4 hL).trans (h5.trans h1)).trans ((le_mul_of_one_le_left h6 (Φ.c.minimiser.one_le_B₃.trans 𝒲.minB₃)).trans 𝒲.cs_avg)
  have key : ∀ (Ω : t.label.newRegions hk) (R : Finset (C.s (n + 1) hk).Idx), R ⊆ t.label.regionInnerCubes Ω → ∀ Λ : Finset (C.r (n + 1) hk).Idx,
      (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).newΛ = Λ → Λ ⊆ C.cascadeStart hk Ω R →
      ∃ u, Φ.IsNewSummandTerm hk hk₀ (newRf Rf (n + 1) hk 𝒯.Rn) (ϱ.couplings.extend n β βc (fun _ => 𝒯.E) fun _ => 𝒯.Ec) ((Φ.s.g n ^ 2)⁻¹ - (Φ.s.g (n + 1) ^ 2)⁻¹ - β - βc) t (.ofCascade Ω R Λ)
        (fun F => ∫ y, t.stepTermIntegrand Φ.c f T hs.reference Ω R t' Λ y • (F
            (t.stepTermToBlock Φ.c f T Ω R Λ y) : ℂ) ∂t.stepTermMeasure Φ.c f T Ω R Λ) u ∧
          StepFrame.CarriesSymmetry ((Φ.s.g n ^ 2)⁻¹ - (Φ.s.g (n + 1) ^ 2)⁻¹ - β - βc) t u := by
    intro Ω R hR Λ hΛ hΛc
    have hreg : IsRegionStep 𝒲 ϱ.couplings f T t' Ω R Λ :=
      ⟨hf, hs, hW Ω R Λ, hε, hεb, hεs, h0, hR, hg, ht'.le, hΩD Ω R Λ, hΛ, hΛc⟩
    obtain ⟨P⟩ := 𝒯.exists_regionPolymers hreg ht hF h.isDensity.real (by rw [h.coupling_eq n hk.le])
      (fun j hj => by
        rw [h.coupling_eq j (hj.le.trans hk.le), h.coupling_eq (j + 1) (hj.trans hk)]
        exact hb (j + 1) (Nat.succ_le_succ (Nat.zero_le _)) hj) hN
    have hm := t.measurable_stepTermIntegrand Φ.c f T hs.reference Ω R t' Λ hs.isBoundaryChange
        hs.numbers ((StepIdentitySetting.containsBoundaryHull_iff_stepOuter_subset
        _ Ω).2 (hs.outer Ω))
    have hfl := fun (y) (hy : y ∈ stepNewHistory hs.reference t' P.Q) =>
      have hy0 := (CoreTerm.mem_of_mem_stepNewHistory hy).1
      have hyS := by_contra fun h => hy0 (CoreTerm.stepTermIntegrand_eq_zero_of_notMem h)
      CoreTerm.stepFluct_mem_fluctClass hf hΛ hs.isBoundaryChange hs.numbers (hs.outer Ω) hR hs.threshold ht.fluct_mem hg (𝒲.split n hk).hyp.g_pos
      (𝒲.split n hk).region_nonneg ht'.le (𝒲.split n hk).outer_le (hasOldField_of_mem ht.isTerm hs
          hR hy) hyS (CoreTerm.outerTests_ne_zero hyS.1 hy0)
    obtain ⟨φ, Bn, b1, b2, b3, b4, b5⟩ := P.exists_boundaryFamily (hs := hs) ht hf hF hR hεb (hW Ω R Λ) hε h0 hfl hm ((Φ.s.g n ^ 2)⁻¹ - (Φ.s.g (n + 1) ^ 2)⁻¹ - β - βc)
    suffices hsum : Φ.IsNewSummand hk hk₀ (newRf Rf (n + 1) hk 𝒯.Rn) (ϱ.couplings.extend n β βc (fun _ => 𝒯.E) fun _ => 𝒯.Ec) ((Φ.s.g n ^ 2)⁻¹ - (Φ.s.g (n + 1) ^ 2)⁻¹ - β - βc) t (.ofCascade Ω R Λ)
        fun F => ∫ y, t.stepTermIntegrand Φ.c f T hs.reference Ω R t' Λ y • (F
            (t.stepTermToBlock Φ.c f T Ω R Λ y) : ℂ) ∂t.stepTermMeasure Φ.c f T Ω R Λ by
      obtain ⟨u, hu⟩ := hsum
      exact ⟨u, hu, hu.carriesSymmetry ht hf hs hR hΛ hΛc 𝒲.mean h.isDensity.real
        (h.isDensity.real.extend (fun _ => RegularFamily.realPart_isRealOnReal _ _) fun _ X z q hq hr => 𝒯.Ec_isRealOnReal hF X z q (hsub' X hq) hr) hεn⟩
    refine StepFrame.isNewSummand_of_polymers hΛ hm φ Bn (fun _ => 𝒯.E) (fun _ => 𝒯.Ec) 𝒯.Eg β βc ht hf hs 𝒲.spaces (fun i hi => (by norm_num : 11 ≤ 24).trans (𝒲.R24 i (hi.trans hk))) hRf hR
      (hW Ω R Λ) hε P.ae_mem ?_ P.Pt P.value ?_ ?_ P.outside ?_ ?_ ?_ ?_ (fun y hy i μ x => (boundaryFields_step_lt ht hf hs hR hεb y hy i μ x).1) (regularLayers_newTerm (hs := hs) ht hf hR (hW Ω R Λ) hε hεb h0 hm _ _ _ _ _) (𝒲.layNew_le (n + 1) hk)
      hfl (hRn.symm ▸ ⟨_, R3⟩) b5 ?_
    · rw [h.coupling_eq n hk.le, h.coupling_eq (n + 1) hk]
    · intro y _ V _ X _ _ z
      refine congrArg (fun a : ℂ => 𝒯.Eg X (PairOn.ofCurrent (C.spacing 0) Φ.c.hG _ V) z + a) ?_
      simp only [RegularFamily.sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs with h'
      · rw [ht.rTerms_eq (j + 1) (t.label.succ_le_k j) (Nat.succ_le_succ (Nat.zero_le _)) j.2]
      · rfl
    · rw [hRn]; exact b1
    · rw [hRn]; exact P.inside
    · rw [hRn]; exact 𝒯.trivialSum_im ht T
    · rw [hRnf]; exact b2
    · rw [hRnf]; exact b4
    · rw [hRnf]; exact b3
  refine StepFrame.termSplits_of_setting ht.isTerm ht.integrable hf hs
    (fun Ω R hR Λ => (stepTermIntegrand_eq_zero_or (Λ := Λ) (t' := t') (f :=
        f) hs.reference hR).imp_right fun h1 => key Ω R hR Λ h1.1 h1.2) fun h1 => ?_
  let Ω : t.label.newRegions hk := ⟨Finset.univ, h1.univ_mem_newRegions⟩
  have h2 : (C.cascadeStart hk Ω ∅) = Finset.univ := Finset.univ_subset_iff.1 ((C.cascadeRegion_univ ∅).symm.subset.trans CubeSystem.cascadeRegion_subset_cascadeStart)
  exact ⟨Ω, ∅, Finset.univ, Finset.empty_subset _, key Ω ∅ (Finset.empty_subset _) Finset.univ (Label.newΛ_ofCascade_univ rfl) h2.symm.subset, fun _ => Label.noLargeFields_step_univ rfl⟩

end StepWorld

/-- **`thm:step-density`** (see the module documentation). The numbers `op` of the operations and
the smallness `s₀` of the boxes, which the histories read (`def:history` (iii)(c)), are fixed before
the step (`def:admissible`): the frame carries the given ones. -/
theorem step_density (G : GaugeGroup N) [CompactSpace G.carrier] [ConnectedSpace G.carrier] (hG : G.LieInput) (hsimple : G.IsSimple) {L : ℕ} (hL : 49 ≤ L) (hLo : Odd L) :
    ∃ (r : ℝ) (hr : G.IsLogRadius r) (Kₘ : MinimiserConstants G r L) (eMc : ℕ), Kₘ.IsMinimalOrbit hr hG ∧
    ∃ κ₁ : ℝ, ∀ κ κ₀ : ℝ, κ₁ ≤ κ → 8 < κ₀ → ∃ e₀ : ℕ, ∀ e : ℕ, e₀ ≤ e → ∃ (e₂ : ℕ) (cA : ℝ), 0 < cA ∧
    ∀ (D : ThresholdData), 1 / 2 < D.p₀ → D.p₀ + 2 < D.q₀ → D.p₀ + D.r * Real.log 4 / Real.log L + 1 < D.q₀ → D.q₁ = D.q₀ → D.A₁ ≤ cA * D.A₀ → ∀ b : ℝ, 0 ≤ b →
    ∃ E₀c cθ ch γ₅ : ℝ, 0 < E₀c ∧ 0 < cθ ∧ 0 < ch ∧ 0 < γ₅ ∧ ∀ (γ : ℝ) (hγ : 0 < γ), γ ≤ γ₅ →
    ∀ (C : CubeSystem) (s : StepNumbers), s.IsAdmissible { D with γ := γ, γ_pos := hγ } C → C.L = L → C.eM = e → C.eM₂ = e₂ → 20 * C.M * C.L ^ C.k < C.size →
      (∀ i ≤ C.k, 516 * C.M * C.R i * C.L ^ i ≤ C.size) → s.κs ≤ 1 / 4 → ∀ 𝓕 : RelicClasses N C,
    ∀ (op : ℕ → ROperationParams) (s₀ : ℝ) (nb : BaseNumbers),
    ∃ Φ : StepFrame C G, Φ.IsFor s κ κ₀ E₀c cθ ch ∧ Φ.c.HasMinimiser Kₘ eMc ∧ Φ.Sp.relicFamilies = 𝓕 ∧ Φ.c.op = op ∧
        Φ.c.boxSmallness = s₀ ∧ Φ.nb = nb ∧ (∀ q, Φ.Sp.relicNumber q = relicCount C s.ĝ q.1) ∧ (∀ Rf,
        Φ.IsStepDensity Rf (Density.initial (C := C) (G := G) s.g) ∧ Φ.IsSymmetric Rf
        (Density.initial (C := C) (G := G) s.g)) ∧
      ∀ {n : ℕ} (hk : n < C.k) (Rf : ∀ j (hj : j ≤ C.k), RTermFamily N (C.pi j hj)) (ϱ : Density C G n), Φ.IsStepDensity Rf ϱ → Φ.IsSymmetric Rf ϱ →
        (∀ j, 1 ≤ j → j ≤ n → |(s.g (j - 1) ^ 2)⁻¹ - (s.g j ^ 2)⁻¹| ≤ b) → Φ.HasStep hk Rf ϱ := by
  obtain ⟨r, hr, Kₘ, eMc, hKₘ, κ₁, h⟩ := exists_stepWorld G hG hsimple hL hLo
  refine ⟨r, hr, Kₘ, eMc, hKₘ, κ₁, fun κ κ₀ hκ hκ₀ => ?_⟩
  obtain ⟨e₀, h⟩ := h κ κ₀ hκ hκ₀
  refine ⟨e₀, fun e he => ?_⟩
  obtain ⟨e₂, cA, hcA, h⟩ := h e he
  refine ⟨e₂, cA, hcA, fun D h1 h2 h3 h4 h5 b hb => ?_⟩
  obtain ⟨E₀c, cθ, ch, γ₅, k1, k2, k3, k4, h⟩ := h D h1 h2 h3 h4 h5 b hb
  refine ⟨E₀c, cθ, ch, min γ₅ (1 / 2), k1, k2, k3, lt_min k4 (by norm_num),
      fun γ hγ hγ₅ C s hs a1 a2 a3 a4 a5 a6 𝓕 op s₀ nb => ?_⟩
  obtain ⟨Φ, hΦ, hmin, hΦ₁, hop, hbox, hnb, hΦ₂, H𝒲⟩ := h γ hγ (hγ₅.trans
      (min_le_left _ _)) C s hs a1 a2 a3 a4 a5 a6 𝓕 op s₀ nb
  obtain rfl := hΦ.s_eq
  refine ⟨Φ, hΦ, hmin, hΦ₁, hop, hbox, hnb, hΦ₂, fun Rf => ⟨isStepDensity_initial Φ Rf,
      isSymmetric_initial Φ Rf⟩, fun {n} hk Rf ϱ hϱ hsym hbn => ?_⟩
  -- the threshold of the new scale is positive
  have hε : 0 < Φ.c.ε (n + 1) := by
    have hg := hs.ĝ_pos (n + 1) hk
    have hg1 : Φ.s.ĝ (n + 1) < 1 := ((hs.ĝ_le (n + 1) hk).trans (hγ₅.trans (min_le_right _ _))).trans_lt (by norm_num)
    have hl : 0 < logInv (Φ.s.ĝ (n + 1)) := Real.log_pos (one_lt_pow₀ ((one_lt_inv₀ hg).2 hg1) two_ne_zero)
    rw [hΦ.ε_eq (n + 1) hk, ENNReal.ofReal_pos, hs.ε_eq (n + 1) hk]
    exact mul_pos (mul_pos D.A₀_pos hg) (Real.rpow_pos_of_pos hl _)
  -- the step over its own reference sequence
  obtain ⟨hD, 𝒲, hN⟩ := H𝒲 n hk
  have hsym' : (Φ.withSeq (.torus C.toScales C.eM C.eM_le_mT Φ.R₁ (n + 1) hk)).IsSymmetric Rf ϱ := { hsym with }
  obtain ⟨hk₀, ⟨𝒯⟩⟩ := 𝒲.exists_torusStep hk rfl (hϱ.withSeq hD)
  exact ⟨_, _, _, _, ⟨𝒲, rfl, 𝒯, fun _ => rfl, fun _ => rfl, rfl⟩, (𝒲.hasStep hsym' hε (𝒲.stepHolds hk₀ 𝒯 (hϱ.withSeq hD) hbn (hsym'.collectedCovariant 𝒲 (hϱ.withSeq hD)) hN)).of_withSeq hD⟩

end CoreLean.WilsonLoop

end
