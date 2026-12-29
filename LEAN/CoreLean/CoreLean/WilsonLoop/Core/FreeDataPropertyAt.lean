module

public import CoreLean.WilsonLoop.Core.FreeDataOrbit

/-!
# `prop:free-data` at one outer field

For one outer field `V₀` with an extension `V` whose plaquettes in `Z` are at most `ε`, the
conclusions of Core `prop:free-data` follow from the analytic data of its proof: the least action
near `V` is a holomorphic function `Φ` (`CubeTestParams.IsFreeDataAction`), coercive in the fields
of the box, with a small gradient at the fields which vanish on the box. The numbers are related by
inequalities; that they can be chosen uniformly is a separate step.

The Core splits the variations at the critical field into those of the box and the gauge
directions. Here the critical field is instead shown to be a minimum among all small extensions,
since each of them is a gauge transform of a field of the ball, and a minimum with strictly smaller
plaquettes is critical (`FreeDataOrbit`).

## Main statements

* `CubeTestParams.IsFreeDataAction.freeDataProperty`: the conclusions (i)-(iii).

## References

Core, `prop:free-data`(i)-(iii) and its proof.
-/

@[expose] public section

open Filter Topology Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open GaugeGroup GaugeGroup.LieSpace RetainedVariational

variable {N : ℕ} {G : GaugeGroup N} [NeZero N] [CompactSpace G.carrier] {C : CubeSystem}
  {P : CubeTestParams C G} {𝔱 : TransportRule G C.toScales} {n : ℕ} {hn : n ≤ C.k}
  {Z Λ : Finset (Site C.size)} {m R₁ : ℕ} {V₀ V : GField G (C.cellNum n)}
  {α r Cg κ ρ Γ a ε σ s B₃ B₈ : ℝ}
  {Φ : (Fin 4 × Site (C.cellNum n) → Matrix (Fin N) (Fin N) ℂ) → ℂ}

namespace CubeTestParams.IsFreeDataAction

/-- **`prop:free-data` at one outer field** (Core), from a coercive holomorphic least action near
the extension `V` of `V₀`: `ε` bounds the plaquettes of `V`, `a` is the radius of the ball which
contains a gauge transform of every small extension, and `σ` the bound of the critical field. -/
theorem freeDataProperty (h : P.IsFreeDataAction 𝔱 n hn Z Λ m R₁ V α r Cg Φ)
    (hR : C.IsFreeDataRegion n hn Z Λ)
    (H : (P.freeSeq n hn Z).MinimiserUniquenessHyp P.hr Z P.hG P.a₀v P.a₁v B₃)
    (hV : V ∈ GField.extensions (C.bondsMeeting n hn Λ) V₀) (hVε : C.PlaqSmallOn n hn Z ε V)
    (hc : (bondForm P.hG (C.freeBonds n hn Λ)).IsCoerciveHolomorphic
      {y | ∀ c, (y c : Matrix (Fin N) (Fin N) ℂ) ∈ G.lie} (Φ ∘ P.boxVariation n hn Z Λ) ρ Γ κ)
    (hκ : 0 < κ) (ha : 3 * a < ρ) (hΓ : 18 * Γ * a ≤ κ * ρ ^ 2)
    (hρ : Real.sqrt (2 * N) * ρ ≤ r) (hρ₁ : Real.sqrt (2 * N) * ρ ≤ 1 / 20) (hεσ : ε ≤ σ)
    (hσ : σ ≤ a) (hg : ∀ y, ‖y‖ ≤ ε →
      ‖RealForm.partialDual (Φ ∘ P.boxVariation n hn Z Λ) (0, y)‖ ≤ κ * σ / 2)
    (hsa : s ≤ P.a₁v) (hsr : Real.sqrt N * (4 * ((100 * C.M : ℕ) : ℝ) ^ 2 * s) ≤ P.r)
    (hs : Real.sqrt #(C.bondsMeeting n hn Λ) *
      (Real.pi / 2 * (Real.sqrt N * (4 * ((100 * C.M : ℕ) : ℝ) ^ 2 * s))) ≤ a)
    (hσs : ε + 4 * (Real.sqrt (2 * N) * σ) < s)
    (hB₈ : ε + 4 * (Real.sqrt (2 * N) * σ) ≤ B₈ * (C.M : ℝ) ^ 6 * ε) :
    P.FreeDataProperty 𝔱 n hn Z Λ V₀ V ε s B₈ := by
  have hε₀ : 0 ≤ ε := hR.plaqSmallOn_nonneg hVε
  have hσ₀ : 0 ≤ σ := hε₀.trans hεσ
  have ha₀ : 0 ≤ a := hσ₀.trans hσ
  have hsqrt : 0 < Real.sqrt (2 * N) := Real.sqrt_pos.2 (by
    have : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
    linarith)
  have hB₈' : Real.sqrt (2 * N) * σ ≤ B₈ * (C.M : ℝ) ^ 6 * ε := by
    have : 0 ≤ Real.sqrt (2 * N) * σ := by positivity
    linarith
  obtain ⟨f, hf, hfσ, hreal⟩ := h.exists_boxField_critical hc hκ ha₀ ha hΓ hρ hρ₁
    (hεσ.trans hσ) hσ hg
  -- the critical orbit at each real outer field
  have key (y : C.outerBonds n hn Z Λ → G.lie) (hy : ‖lieFieldC P.hG y‖ ≤ ε) :
      ∃ b, (bondForm P.hG (C.freeBonds n hn Λ)).inclₗᵢ b = f (lieFieldC P.hG y) ∧ ‖b‖ ≤ σ ∧
        P.boxField V b y ∈ P.freeCriticalSet 𝔱 n hn Z Λ s (GField.vary _ y 1 V₀) ∧
        P.freeCriticalSet 𝔱 n hn Z Λ s (GField.vary _ y 1 V₀) =
          C.boxOrbit n hn G Λ (P.boxField V b y) ∧
        P.freeCriticalSet 𝔱 n hn Z Λ s (GField.vary _ y 1 V₀) =
          P.freeMinSet 𝔱 n hn Z Λ s (GField.vary _ y 1 V₀) := by
    obtain ⟨b, hb, hmin⟩ := hreal y hy
    have hbσ : ‖b‖ ≤ σ := by
      rw [← (bondForm P.hG (C.freeBonds n hn Λ)).inclₗᵢ.norm_map, hb]
      exact hfσ _ hy
    have hD : ∀ W ∈ C.smallExtensions n hn Z Λ s (GField.vary _ y 1 V₀),
        ∃ u ∈ C.boxGauges n hn G Λ, u • W ∈ {W | ∃ c, ‖c‖ ≤ a ∧ W = P.boxField V c y} :=
      fun W hW ↦ exists_boxGauges_smul_eq_boxField hR hV
        ((plaqSmallOn_boxField hVε (norm_zero.trans_le hσ₀) (hy.trans hεσ)).mono hσs.le) hsr hs hW
    have hW₀ : P.boxField V b y ∈ C.smallExtensions n hn Z Λ (ε + 4 * (Real.sqrt (2 * N) * σ))
        (GField.vary _ y 1 V₀) :=
      ⟨boxField_mem_extensions hV, plaqSmallOn_boxField hVε hbσ (hy.trans hεσ)⟩
    have hle := norm_val_glueLie_le (hbσ.trans hσ) (hy.trans (hεσ.trans hσ))
    have haρ : Real.sqrt (2 * N) * a < Real.sqrt (2 * N) * ρ := by gcongr; linarith
    have hcrit : P.boxField V b y ∈ P.freeCriticalSet 𝔱 n hn Z Λ s (GField.vary _ y 1 V₀) := by
      refine ⟨⟨hW₀.1, hW₀.2.mono hσs.le⟩, h.isCriticalOn_of_isMinOn
        ((hle.trans_lt haρ).trans_le hρ) (fun b' ↦ ((norm_le_pi_norm
          (fun b' ↦ LieSpace.val (glueLie b y b')) b').trans_lt (hle.trans_lt haρ)).trans_le hρ₁)
        hσs hW₀ fun W hW ↦ ?_⟩
      obtain ⟨u, -, c, hca, hu⟩ := hD W hW
      exact ((hmin c hca).1.trans_eq (congrArg _ hu.symm)).trans_eq (freeAction_smul H u W)
    exact ⟨b, hb, hbσ, hcrit, freeCriticalSet_eq_boxOrbit H hcrit hD
      (by rintro _ ⟨c, hca, rfl⟩; exact (hmin c hca).1)
      (by rintro _ ⟨c, hca, rfl⟩ hc'; rw [(hmin c hca).2 hc'])⟩
  -- the outer field `V₀` itself
  have hy₀ : ‖lieFieldC P.hG (fun _ : C.outerBonds n hn Z Λ ↦ ⟨0, G.zero_mem_lie⟩)‖ ≤ ε :=
    (pi_norm_le_iff_of_nonneg hε₀).2 fun _ ↦ norm_zero.trans_le hε₀
  obtain ⟨b₀, -, hb₀, hcrit₀, horb₀, hmin₀⟩ := key _ hy₀
  rw [GField.vary_zero_left] at hcrit₀ horb₀ hmin₀
  -- the exponent of the critical field on `𝖻_Λ`
  have hsize (b : LieSpace.L2 P.hG (C.freeBonds n hn Λ)) (hb : ‖b‖ ≤ σ) (c) :
      ‖LieSpace.val (glueLie b
        (fun _ : C.outerBonds n hn Z Λ ↦ (⟨0, G.zero_mem_lie⟩ : G.lie)) c)‖ ≤
        B₈ * (C.M : ℝ) ^ 6 * ε :=
    ((norm_le_pi_norm _ c).trans (norm_val_glueLie_le hb (hy₀.trans hεσ))).trans hB₈'
  refine ⟨fun W hW ↦ hR.isFreeDefined_of_plaqSmallOn H hW.2 hsa, ⟨_, horb₀⟩, hmin₀,
    ⟨_, hcrit₀, fun b hb ↦ boxField_apply_of_mem_entryBonds hb⟩, fun W hW hent ↦ ?_,
    fun W hW ↦ ?_, ?_⟩
  · have e : W = P.boxField V b₀ _ :=
      (HasFreeCriticalOrbit.existsUnique_eq_on_entryBonds ⟨_, horb₀⟩ hR V).unique ⟨hW, hent⟩
        ⟨hcrit₀, fun b hb ↦ boxField_apply_of_mem_entryBonds hb⟩
    refine ⟨fun c ↦ ⟨_, LieSpace.val_mem (glueLie b₀ (fun _ : C.outerBonds n hn Z Λ ↦
      (⟨0, G.zero_mem_lie⟩ : G.lie)) c)⟩, fun c ↦ hsize b₀ hb₀ c, e.trans ?_⟩
    exact boxField_eq_vary.trans (congrArg _ (GField.vary_zero_left _ _))
  · rw [horb₀] at hW
    obtain ⟨u, -, rfl⟩ := Scales.mem_boxOrbit_iff.1 hW
    exact (Scales.plaqSmallOn_smul_iff u).2
      ((plaqSmallOn_boxField hVε hb₀ (hy₀.trans hεσ)).mono hB₈)
  · classical
    refine ⟨fun B' c ↦ if hc : c.1 ∈ C.freeBonds n hn Λ then (f B').ofInner ⟨c.1, hc⟩ else 0,
      differentiableOn_pi.2 fun c ↦ ?_,
      fun B' _ c hc ↦ dite_eq_right fun h' ↦ (Finset.mem_sdiff.1 h').2 hc,
      fun B' hB' ↦ (pi_norm_le_iff_of_nonneg
        ((mul_nonneg hsqrt.le hσ₀).trans hB₈')).2 fun c ↦ ?_, fun B' hB' ↦ ?_⟩
    · by_cases hc : c.1 ∈ C.freeBonds n hn Λ
      · simp only [hc, ↓reduceDIte]
        let L : (bondForm P.hG (C.freeBonds n hn Λ)).WithInner →L[ℂ] G.lieCSubmodule P.hG :=
          .proj ⟨c.1, hc⟩ ∘L
            (bondForm P.hG
              (C.freeBonds n hn Λ)).toWithInner.symm.toLinearMap.toContinuousLinearMap
        exact L.differentiable.comp_differentiableOn (hf.mono fun B' hB' ↦
          mem_closedBall_zero_iff.1 hB')
      · simp only [hc, ↓reduceDIte]
        exact differentiableOn_const _
    · by_cases hc : c.1 ∈ C.freeBonds n hn Λ
      · simp only [hc, ↓reduceDIte]
        refine (norm_ofInner_apply_le _ _).trans (le_trans ?_ hB₈')
        exact mul_le_mul_of_nonneg_left (hfσ _ hB') hsqrt.le
      · simp only [hc, ↓reduceDIte]
        exact norm_zero.trans_le ((mul_nonneg hsqrt.le hσ₀).trans hB₈')
    · obtain ⟨b, hb, hbσ, hcrit, -, -⟩ := key B' ((pi_norm_le_iff_of_nonneg hε₀).2 hB')
      rw [boxField_eq_vary] at hcrit
      refine ⟨_, fun c ↦ ?_, hcrit⟩
      by_cases hc : c.1 ∈ C.freeBonds n hn Λ
      · simp only [hc, ↓reduceDIte]
        rw [glueLie_of_mem hc, ← coe_ofInner_inclₗᵢ_apply, hb]
        rfl
      · simp only [hc, ↓reduceDIte]
        rw [glueLie_of_notMem hc (Scales.notMem_outerBonds_of_mem_bondsMeeting c.2), map_zero]
        rfl

end CubeTestParams.IsFreeDataAction

end CoreLean.WilsonLoop
