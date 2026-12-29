module

public import CoreLean.WilsonLoop.Core.BoxPairBase
public import CoreLean.WilsonLoop.Core.FreeDataAction
public import CoreLean.WilsonLoop.Core.OldRegionBoxAction

/-!
# The box of a component at real averages near `V` — `prop:wilson-local-complex`, (B0)

The proof of `prop:wilson-local-complex` of the Core uses the estimate on the real slice in the
averages `e^{i𝔠}V`.  At a real `𝔠` these are a gauge field `V'` whose plaquettes in `X` are at most
`5ε`, and the objects of the box which are formed about `V` are there those formed about `V'`
(`Core/BoxPairBase.lean`).  So the estimates for one gauge field apply on the whole real slice.

## Main statements

* `CoreLean.WilsonLoop.Label.OuterCoordinates.toConfig_vary`: the averages `e^{i𝔠}V` at a
  real `𝔠` are a gauge field.
* `CoreLean.WilsonLoop.HasSupportMovedMinimiser.exists_pairBoxConfig_move_eq`: the background of
  the box and the reference field at these averages.

## References

* Core, `prop:wilson-local-complex`, Step B, (B0), `def:box-pair`, `lem:holomorphic-estimates`(v).
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open AverageHolo _root_.CoreLean.GaugeGroup

variable {N : ℕ} {G : GaugeGroup N} {hG : G.LieInput}

/-- **The averages `e^{i𝔠}V` at a real `𝔠` are a gauge field** (Core, `prop:wilson-local-complex`,
the real slice): the variation of `V` by `𝔠` on the bonds of `T^{(n)}` in `X` with no end in
`Λ_X`. -/
theorem Label.OuterCoordinates.toConfig_vary {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
    {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} (𝔠 : ℓ.OuterCoordinates P X hG)
    (h𝔠 : ∀ b, (𝔠 b : Matrix (Fin N) (Fin N) ℂ) ∈ G.lie) (V : GField G (C.cellNum n)) :
    (GField.vary _ (fun b ↦ (⟨𝔠 b, h𝔠 b⟩ : G.lie)) 1 V).toConfig = 𝔠.move V := by
  funext μ y
  rw [Label.OuterCoordinates.move, moveC, GField.toConfig]
  by_cases h : (μ, y) ∈ C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
      (ℓ.treatedBox P X)
  · rw [extendLieC_apply_of_mem 𝔠 h, GField.vary_of_mem _ _ _ h]
    simp [GField.toConfig]
  · rw [extendLieC_apply_of_notMem 𝔠 h, GField.vary_of_notMem _ _ _ h]
    simp [GField.toConfig]

variable [NeZero N] [CompactSpace G.carrier] {r : ℝ} {L : ℕ}
  {hr : G.IsLogRadius r} {K : MinimiserConstants G r L} {Kd : BackgroundFieldNumbers}

/-- **The box at real averages near `V`** (Core, `prop:wilson-local-complex`, Step B, (B0), on the
real slice; `def:box-pair`): there are `0 < c₁₀'' ≤ min (c₁₀, c₁₀')` and `c > 0`, chosen before the
lattice, the label and the fields, with the following property.  Let `ε` satisfy
`eq:box-general-smallness` with `c₁₀''/5` and `C₂₄M⁷ε ≤ c`, let the plaquettes of `V` in `X` be at
most `ε`, and let `𝔠` have values in `𝔤` and `‖𝔠‖_∞ ≤ ε`.  Then `e^{i𝔠}V` is a gauge field `V'`
whose plaquettes in `X` are at most `5ε`; the background `U^r_0[·]` formed about `V` is at `V'` on
the bonds of `X` that formed about `V'`, with no gauge transformation; and the reference field
`V_0[·]` formed about `V` is at `V'` that formed about `V'`. -/
theorem HasSupportMovedMinimiser.exists_pairBoxConfig_move_eq (hL28 : 28 ≤ L)
    (hS : HasSupportMovedMinimiser K hr hG Kd) (hK : K.IsMinimalOrbit hr hG) {eMc : ℕ}
    (hMc : L * K.R₂ * K.M₁ ≤ L ^ eMc) {c₉ B₈ c₁₀ C₁₄ c₁₀' c₁₄ C₂₄ : ℝ}
    (hc : K.IsFreeDataConstants hr hG eMc c₉ B₈)
    (hb : K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀ C₁₄) (hc₁₀' : 0 < c₁₀') (hc₁₄ : 0 < c₁₄)
    (hC₂₄ : 1 ≤ C₂₄) (hbox : K.IsBoxPairConstants hr hG Kd eMc c₉ B₈ c₁₀' c₁₄ C₂₄) :
    ∃ c₁₀'' c : ℝ, 0 < c₁₀'' ∧ c₁₀'' ≤ c₁₀ ∧ c₁₀'' ≤ c₁₀' ∧ 0 < c ∧
      ∀ {C : CubeSystem}, 28 ≤ C.L → ∀ {𝔫 : StageNumbers C G},
      𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports →
      ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx},
      ℓ.IsSmallOld P.toOperationParams X → ∀ {ε : ℝ}, 0 < ε →
      (C.M : ℝ) ^ 16 * ε ≤ c₁₀'' → (C.M : ℝ) ^ 5 * C.R n * ε ≤ c₁₀'' →
      C₂₄ * (C.M : ℝ) ^ 7 * ε ≤ c → ∀ {V : GField G (C.cellNum n)},
      C.PlaqSmallOn n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) ε V →
      ∀ (R : SignedPerm (Fin 4)) {𝔠 : ℓ.OuterCoordinates P.toOperationParams X hG}, ‖𝔠‖ ≤ ε →
      (∀ b, (𝔠 b : Matrix (Fin N) (Fin N) ℂ) ∈ G.lie) →
      ∃ V' : GField G (C.cellNum n), V'.toConfig = 𝔠.move V ∧
        C.PlaqSmallOn n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) (5 * ε) V' ∧
        (∀ b ∈ bondsIn ((C.pi n ℓ.ord_le).unionSites X),
          ℓ.pairBoxConfig P X 𝔫 K Kd R c₉ B₈ ε V (𝔠.move V) b.1 b.2 =
            ℓ.pairBoxConfig P X 𝔫 K Kd R c₉ B₈ (5 * ε) V' V'.toConfig b.1 b.2) ∧
        ℓ.pairReference P X 𝔫 K Kd R c₉ B₈ ε V (𝔠.move V) =
          ℓ.pairReference P X 𝔫 K Kd R c₉ B₈ (5 * ε) V' V'.toConfig := by
  obtain ⟨a₀, ha₀, ha₀', H₀⟩ := hS.exists_isBoxPairCentreAt hL28 hK hMc hc hb
  obtain ⟨b₂, hb₂, H₃⟩ := hbox.exists_isMoveOn_boxPairBackgroundAt (by linarith)
  have hrad : 0 < Kd.trivialRadius K.a₁v := mul_pos (zero_lt_one.trans_le Kd.one_le_Cd)
    (div_pos K.a₁v_pos (by linarith [Kd.one_add_four_mul_Cd_le, Kd.one_le_Cd]))
  refine ⟨min a₀ c₁₀', min (min b₂ c₁₄) (min (1 / 8) (Kd.trivialRadius K.a₁v / 2)), by positivity,
    (min_le_left _ _).trans ha₀', min_le_right _ _, by positivity, ?_⟩
  intro C hL 𝔫 h𝔫 h𝔱 n ℓ P X hX ε hε h16 h5 hsm V hV R 𝔠 h𝔠 hreal
  simp only [le_min_iff] at hsm h16 h5
  obtain ⟨⟨hs₂, hs₁₄⟩, hs₃, hs₄⟩ := hsm
  have ht : 𝔫.𝔱 = TransportRule.ofRetained C.toScales hr hG .mean := by
    rw [TransportRule.ofRetained_mean, h𝔱.transport_eq, h𝔫.mean_eq]
  have hM : (1 : ℝ) ≤ C₂₄ * (C.M : ℝ) ^ 7 := one_le_mul_of_one_le_of_one_le hC₂₄
    (one_le_pow₀ (by exact_mod_cast (Nat.one_le_iff_ne_zero.2 (pow_pos C.L_pos _).ne')))
  have hε8 : ε ≤ 1 / 8 := (le_mul_of_one_le_left hε.le hM).trans hs₃
  have h𝔠b (b) : ‖(𝔠 b : Matrix (Fin N) (Fin N) ℂ)‖ ≤ ε := (norm_le_pi_norm 𝔠 b).trans h𝔠
  obtain ⟨B', hB'⟩ : ∃ B' : C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
    (ℓ.treatedBox P.toOperationParams X) → G.lie, B' = fun b ↦ ⟨𝔠 b, hreal b⟩ := ⟨_, rfl⟩
  obtain ⟨V', hV'⟩ : ∃ V', V' = GField.vary _ B' 1 V := ⟨_, rfl⟩
  have hV'c : V'.toConfig = 𝔠.move V := by rw [hV', hB', 𝔠.toConfig_vary hreal]
  have hplaq : C.PlaqSmallOn n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) (5 * ε) V' := by
    refine (hV.of_expU (V' := V') (t := ε) (B := extendLieC hG _ 𝔠)
      ⟨fun b ↦ extendLieC_mem_lie hreal b, (norm_extendLieC_le 𝔠).trans h𝔠⟩ fun b ↦ ?_).mono
        (by linarith)
    exact congrFun₂ hV'c b.1 b.2
  -- the two centres
  have hz := (H₀ C 𝔫 h𝔫.toUsesMinimiserConstants h𝔫.eMc_le_eM₂ .mean ht n ℓ P X hX ε hε
    (by linarith) (by linarith) V hV R).1
  have hz' := (H₀ C 𝔫 h𝔫.toUsesMinimiserConstants h𝔫.eMc_le_eM₂ .mean ht n ℓ P X hX (5 * ε)
    (by positivity) (by linarith) (by linarith) V' hplaq R).1
  have hmove : G.IsMoveOn (C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
      (ℓ.treatedBox P.toOperationParams X)) V.toConfig ε (𝔠.move V) := fun b _ ↦
    ⟨_, extendLieC_mem_lieC 𝔠 b, (norm_le_pi_norm _ b).trans ((norm_extendLieC_le 𝔠).trans h𝔠), rfl⟩
  have hbg := H₃ C hL 𝔫 h𝔫.toUsesMinimiserConstants h𝔫.eMc_le_eM₂ .mean ht n ℓ P X hX ε ε hε le_rfl
    (by linarith) (by linarith) hs₁₄ hs₂ V hV R _ hmove
  have hbg₀ : ℓ.boxPairBackgroundAt P X 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10)
      (ℓ.boxPairCentreAt P X 𝔫 R c₉ B₈ (Kd.trivialRadius K.a₁v) Kd.B₆ ε V) V.toConfig =
        (𝔫.cubeTest.boxBackground 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
          (ℓ.treatedBox P.toOperationParams X) (c₉ * (C.M : ℝ)⁻¹ ^ 10)
            (LatticeSymm.ofSignedPerm R) V).toConfig := hz.boxPairBackground_eq
  rw [hbg₀, ← hV'c] at hbg
  have H := h𝔫.minimiserHyp_freeSeq ℓ.ord_le (CubeGrid.isUnion_unionSites X)
  have hB₂ (c) : ‖(B' c : Matrix (Fin N) (Fin N) ℂ)‖ ≤ 2 * ε := by
    rw [hB']
    exact (h𝔠b c).trans (by linarith)
  have hB₃ (c) : ‖(B' c : Matrix (Fin N) (Fin N) ℂ)‖ < Real.log 2 :=
    (hB₂ c).trans_lt (by linarith [Real.log_two_gt_d9])
  have hconf (b) (hb : b ∈ bondsIn ((C.pi n ℓ.ord_le).unionSites X)) :
      ℓ.pairBoxConfig P X 𝔫 K Kd R c₉ B₈ ε V V'.toConfig b.1 b.2 =
        ℓ.pairBoxConfig P X 𝔫 K Kd R c₉ B₈ (5 * ε) V' V'.toConfig b.1 b.2 := by
    refine (hz.boxPairConfig_eq_of_vary hz' h𝔱.transport_eq H.toMinimiserUniquenessHyp H.hasCollar
      hB₂ hB₃ hV' (η := 2 * (C₂₄ * (C.M : ℝ) ^ 7 * ε)) (by positivity) (by linarith)
        (show _ ≤ Kd.trivialRadius K.a₁v by linarith) hbg hb).trans ?_
    exact (congrFun₂ hz'.boxPairConfig_eq b.1 b.2).symm
  refine ⟨V', hV'c, hplaq, hV'c ▸ hconf, ?_⟩
  rw [← hV'c]
  refine CubeTestParams.boxPairReference_congr hX.isFreeDataRegion rfl rfl ?_ fun b hb ↦
    hconf b (bondsIn_mono hX.isFreeDataRegion.subset hb)
  exact (hz.boxPairBackground_eq_of_vary hz' hB₂ hB₃ hV').trans hz'.boxPairBackground_eq.symm

end CoreLean.WilsonLoop
