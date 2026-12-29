module

public import CoreLean.WilsonLoop.Core.LumpedActionBoxCount
public import CoreLean.WilsonLoop.Core.LumpedActionRealFirstOrder
public import CoreLean.WilsonLoop.Core.HolomorphicRealSlice

/-!
# The first order far from the old region at complex averages — `prop:wilson-local-complex`

Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, the proof of `prop:wilson-local-complex`, Step B,
(B1)(ii): the derivative of the action of `c^{(0)}_X[e^{i𝔠}V; ·]` on all the plaquettes of `X`, at
vanishing fields, in the direction of a field `B'` far from the old region, is at most
`C T⁴Ne^{-δT}‖B'‖`, `T = LMR_{h+1}`, for `‖𝔠‖_∞ ≤ ¼r_⋄`.  It is holomorphic in `𝔠`, at most
`C T⁴N‖B'‖` on the polydisc (`Core/LumpedActionBoxCount.lean`), and small for real `𝔠`
(`Core/LumpedActionRealFirstOrder.lean`).

## Main statements

* `CoreLean.WilsonLoop.Label.IsSmallOld.BoxCoordinates.exists_eq_add_I_smul`: the real and the
  imaginary part of `B'`.
* `CoreLean.WilsonLoop.HasSupportMovedMinimiser.exists_norm_fderiv_lumpedAction_one_le_of_far`.

## References

* Core, `prop:wilson-local-complex` (Step B, (B1)(ii)), `lem:holomorphic-estimates`(v).
-/

@[expose] public section

noncomputable section

open Finset
open scoped Matrix.Norms.L2Operator ComplexStarModule

namespace CoreLean.WilsonLoop

open Blocks _root_.CoreLean.GaugeGroup

variable {N : ℕ} {G : GaugeGroup N}

namespace Label.IsSmallOld

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
  {X : Finset (C.pi n ℓ.ord_le).Idx} {hX : ℓ.IsSmallOld P X} {hL : 28 ≤ C.L} {hG : G.LieInput}

/-- A map of the matrices which carries `𝔤^c` to `𝔤` and does not increase the norm, applied to the
rows of a field `B'`. -/
private theorem BoxCoordinates.exists_toField_eq (B : hX.BoxCoordinates hL hG)
    {f : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ} (hf₀ : f 0 = 0)
    (hf : ∀ Y ∈ G.lieC, f Y ∈ G.lie) (hfn : ∀ Y, ‖f Y‖ ≤ ‖Y‖) :
    ∃ A : hX.BoxCoordinates hL hG, (∀ i b, (A i b : Matrix (Fin N) (Fin N) ℂ) = f (B i b)) ∧
      ‖A‖ ≤ ‖B‖ ∧ ∀ i (hi : i ≤ C.k), ∀ b ∈ hX.boxBonds hL i hi,
        A.toField i b ∈ G.lie ∧ (A.toField i b ≠ 0 → B.toField i b ≠ 0) := by
  refine ⟨fun i b ↦ LieSpace.toLieC hG (LieSpace.mk (f (B i b)) (hf _ (B i b).2)), fun _ _ ↦ rfl,
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i ↦
      (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun b ↦ (hfn _).trans
        ((norm_le_pi_norm (B i) b).trans (norm_le_pi_norm B i)), fun i hi b hb ↦ ?_⟩
  simp only [toField, dite_eq_left hi, extendLieC_apply_of_mem _ hb]
  exact ⟨hf _ (Subtype.prop _), fun h h₀ ↦ h ((congrArg f h₀).trans hf₀)⟩

/-- **The real and the imaginary part of a field `B'` on `𝐁_0`** (Core, `def:group`(i)):
`B' = B₁ + iB₂`, where `B₁` and `B₂` have values in `𝔤`, are at most `‖B'‖_∞`, and vanish where `B'`
does. -/
theorem BoxCoordinates.exists_eq_add_I_smul (B : hX.BoxCoordinates hL hG) :
    ∃ A : Fin 2 → hX.BoxCoordinates hL hG, B = A 0 + Complex.I • A 1 ∧
      ∀ j, ‖A j‖ ≤ ‖B‖ ∧ ∀ i (hi : i ≤ C.k), ∀ b ∈ hX.boxBonds hL i hi,
        (A j).toField i b ∈ G.lie ∧ ((A j).toField i b ≠ 0 → B.toField i b ≠ 0) := by
  obtain ⟨A₁, h₁, h₁'⟩ := B.exists_toField_eq (f := fun Y ↦ (ℜ Y : Matrix (Fin N) (Fin N) ℂ))
    (by simp) (fun _ ↦ realPart_mem_lie) realPart.norm_le
  obtain ⟨A₂, h₂, h₂'⟩ := B.exists_toField_eq (f := fun Y ↦ (ℑ Y : Matrix (Fin N) (Fin N) ℂ))
    (by simp) (fun _ ↦ imaginaryPart_mem_lie) imaginaryPart.norm_le
  refine ⟨![A₁, A₂], ?_, Fin.forall_fin_two.2 ⟨h₁', h₂'⟩⟩
  funext i b
  refine Subtype.ext ?_
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply, Pi.smul_apply,
    Submodule.coe_add, Submodule.coe_smul, h₁, h₂]
  exact (realPart_add_I_smul_imaginaryPart _).symm

end Label.IsSmallOld

variable [NeZero N] [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput}
  {L : ℕ} {K : MinimiserConstants G r L} {Kd : BackgroundFieldNumbers}

/-- **The first order far from the old region at complex averages** (Core,
`prop:wilson-local-complex`, Step B, (B1)(ii)): there are `δ > 0` and `ϱ`, depending on the numbers
`K` and `Kd` only; for `M_c ≥ ϱ` and the numbers of `prop:free-data`, `prop:box-general` and
`prop:box-pair` there are `K_⋄ ≥ 1`, `C₀ ≥ 0` and `a₀ > 0`; and for `a_⋆ ≤ a₀` there are
`0 < c₁₀'' ≤ min (c₁₀, c₁₀')` and `c > 0`, chosen before the lattice, the label and the fields, with
the following property.  Let `Z` be the real centre of the pair at vanishing fields, with the radius
`ε`, let the real fields `V`, `F` have the bounds of `lem:label-data-real`, `M⁷ε ≤ c`, `δ'_n ≤ c`,
let `0 < r_⋄ ≤ ε` with `K_⋄^{N+1}(1 + C₂₄M⁷)r_⋄ ≤ c`, and `‖𝔠‖_∞ ≤ ¼r_⋄`.  For a complex
field `B'` on `𝐁_0` which vanishes at the bonds within less than `½σ` of `W_h^{∼2}`, the derivative
of the action of `c^{(0)}_X[e^{i𝔠}V; ·]` on all the plaquettes of `X`, at vanishing fields and in
the direction `(B', 0)`, is at most `C₀T⁴Ne^{-δT}‖B'‖/a_⋆`, `T = LMR_{h+1}`.

The estimate on the real slice multiplies the power ¾ of the bound `C T⁴N‖B'‖` on the polydisc with
the power ¼ of the bound at real `𝔠`.  `‖B'‖` is the sup norm: the sum over the bonds of `𝐁_0` is in
the number `T⁴N`. -/
theorem HasSupportMovedMinimiser.exists_norm_fderiv_lumpedAction_one_le_of_far
    [ConnectedSpace G.carrier] (hL28 : 28 ≤ L) (hS : HasSupportMovedMinimiser K hr hG Kd)
    (hK : K.IsMinimalOrbit hr hG) :
    ∃ δ ϱ : ℝ, 0 < δ ∧ ∀ {eMc : ℕ} {c₉ B₈ c₁₀ C₁₄ c₁₀' c₁₄ C₂₄ : ℝ},
      L * K.R₂ * K.M₁ ≤ L ^ eMc → ϱ ≤ (L : ℝ) ^ eMc → K.IsFreeDataConstants hr hG eMc c₉ B₈ →
      K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀ C₁₄ → 0 < c₁₀' → 0 < c₁₄ → 1 ≤ C₂₄ →
      K.IsBoxPairConstants hr hG Kd eMc c₉ B₈ c₁₀' c₁₄ C₂₄ →
      ∃ Kc C₀ a₀ : ℝ, 1 ≤ Kc ∧ 0 ≤ C₀ ∧ 0 < a₀ ∧ ∀ a : ℝ, 0 < a → a ≤ a₀ →
      ∃ c₁₀'' c : ℝ, 0 < c₁₀'' ∧ c₁₀'' ≤ c₁₀ ∧ c₁₀'' ≤ c₁₀' ∧ 0 < c ∧
      ∀ {C : CubeSystem} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G},
      𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports →
      ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
        {hX : ℓ.IsSmallOld P.toOperationParams X}, P.aStar = a →
      ∀ {R : SignedPerm (Fin 4)} {ε rd : ℝ} {V : GField G (C.cellNum n)} {F : Data G C.toScales}
        {Z : ℓ.RealCentre P.toOperationParams X 𝔫.cubeTest.hG},
      hX.IsPairCentre hL 𝔫 K Kd R c₉ B₈ c₁₀'' ε (2 * a) V F.toComplex Z → 0 < rd → rd ≤ ε →
      hX.IsRealFields hL 𝔫 ε V F 0 (fun _ _ ↦ 0) → (C.M : ℝ) ^ 7 * ε ≤ c → P.δ' n ≤ c →
      labelMoveSize C P.toOperationParams Kc C₂₄ rd ≤ c →
      ∀ {𝔠 : ℓ.OuterCoordinates P.toOperationParams X hG}, ‖𝔠‖ ≤ rd / 4 →
      ∀ {B' : hX.BoxCoordinates hL hG},
      (∀ i (hi : i ≤ C.k), ∀ b ∈ hX.boxBonds hL i hi, B'.toField i b ≠ 0 →
        ∀ x ∈ ℓ.oldNbhd X (P.oldOrder n) 2, C.M * C.R (P.oldOrder n + 1) *
          C.L ^ (P.oldOrder n + 1) ≤ 2 * dinf x ((C.cells i hi).centre b.2)) →
      ‖fderiv ℂ (fun x ↦ hX.lumpedAction hL 𝔫 Z V (ℓ.pairReference P X 𝔫 K Kd R c₉ B₈ ε V)
          F.toComplex 1 (𝔠, x)) 0 (B', 0)‖ ≤
        C₀ * ((C.L * C.M * C.R (P.oldOrder n + 1)) ^ 4 * P.depth *
          Real.exp (-(δ * (C.L * C.M * C.R (P.oldOrder n + 1))))) * (‖B'‖ / a) := by
  obtain ⟨δ, ϱ₁, hδ, Hreal⟩ := hS.exists_norm_fderiv_lumpedAction_one_le_real hL28 hK
  obtain ⟨C₂, ϱ₂, hC₂, Hbd⟩ := hS.exists_norm_fderiv_lumpedAction_box_le_card hK
  refine ⟨δ / 4, max ϱ₁ ϱ₂, by positivity, ?_⟩
  intro eMc c₉ B₈ c₁₀ C₁₄ c₁₀' c₁₄ C₂₄ hMc hϱ hc hb hc₁₀' hc₁₄ hC₂₄ hbox
  obtain ⟨hϱ₁, hϱ₂⟩ := max_le_iff.1 hϱ
  obtain ⟨K₁, C₁, a₁, hK₁, hC₁, ha₁, Hreal⟩ := Hreal hMc hϱ₁ hc hb hc₁₀' hc₁₄ hC₂₄ hbox
  obtain ⟨K₂, a₂, hK₂, ha₂, Hbd⟩ := Hbd hMc hϱ₂ hc₁₄ hC₂₄ hbox
  obtain ⟨K₃, a₃, hK₃, ha₃, Han⟩ := hS.exists_analyticOnNhd_lumpedAction hK hMc hc₁₄ hC₂₄ hbox
  have hC₂₄' : 0 < C₂₄ := by linarith
  refine ⟨max K₁ (max K₂ K₃), 2 * ((2 + C₁) * (C₂ + 1)),
    min (min a₁ 1) (min (a₂ / 2) (a₃ / 2)), hK₁.trans (le_max_left _ _), by positivity,
    by positivity, fun a ha haa ↦ ?_⟩
  simp only [le_min_iff] at haa
  obtain ⟨⟨haa₁, haa⟩, haa₂, haa₃⟩ := haa
  obtain ⟨e₁, x₁, he₁, he₁', he₁'', hx₁, Hreal⟩ := Hreal a ha haa₁
  obtain ⟨x₂, hx₂, Hbd⟩ := Hbd a ha (by linarith)
  obtain ⟨x₃, hx₃, Han⟩ := Han a ha (by linarith)
  refine ⟨e₁, min x₁ (min (min x₂ x₃ / C₂₄) (min x₂ x₃)), he₁, he₁', he₁'', by positivity, ?_⟩
  intro C hL 𝔫 h𝔫 h𝔱 n ℓ P X hX hPa R ε rd V F Z hZ hrd hrdε hF hsm hδ' hs 𝔠 h𝔠 B' hfar
  simp only [le_min_iff] at hsm hδ' hs
  obtain ⟨hsm₁, hsm₂, -⟩ := hsm
  obtain ⟨hs₁, -, hs₂, hs₃⟩ := hs
  rw [le_div_iff₀ hC₂₄'] at hsm₂
  have hsm₂' : C₂₄ * (C.M : ℝ) ^ 7 * ε ≤ min x₂ x₃ := by
    calc _ = (C.M : ℝ) ^ 7 * ε * C₂₄ := by ring
      _ ≤ _ := hsm₂
  obtain ⟨hsm₂, hsm₃⟩ := le_min_iff.1 hsm₂'
  have hKK {K' c' : ℝ} (h₁ : 1 ≤ K') (h₂ : K' ≤ max K₁ (max K₂ K₃))
      (h : labelMoveSize C P.toOperationParams (max K₁ (max K₂ K₃)) C₂₄ rd ≤ c') :
      labelMoveSize C P.toOperationParams K' C₂₄ rd ≤ c' := by
    refine le_trans ?_ h
    unfold labelMoveSize
    gcongr
  have hs₁ := hKK hK₁ (le_max_left _ _) hs₁
  have hs₂ := hKK hK₂ ((le_max_left _ _).trans (le_max_right _ _)) hs₂
  have hs₃ := hKK hK₃ ((le_max_right _ _).trans (le_max_right _ _)) hs₃
  have hZ' := hZ.mono he₁''
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℓ.OuterCoordinates P.toOperationParams X hG × hX.OrderCoordinates hL hG →
    ℂ, Φ = hX.lumpedAction hL 𝔫 Z V (ℓ.pairReference P X 𝔫 K Kd R c₉ B₈ ε V) F.toComplex 1 :=
    ⟨_, rfl⟩
  have hana : AnalyticOnNhd ℂ Φ (Metric.ball 0 rd ×ˢ Metric.ball 0 rd) := by
    rw [hΦ]
    exact Han hL h𝔫 h𝔱 hX hrd hrdε hZ'.pow_sixteen hZ'.pow_five hsm₃ hs₃ hZ.plaqSmallOn hZ.data_eq
      hZ.coord_eq hZ.isRegularCentre 1
  -- the number `T⁴N`
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = C.L * C.M * C.R (P.oldOrder n + 1) := ⟨_, rfl⟩
  have hT₀ : 0 ≤ T := by rw [hT]; positivity
  -- a field with values in `𝔤`
  have key {B : hX.BoxCoordinates hL hG}
      (hB : ∀ i (hi : i ≤ C.k), ∀ b ∈ hX.boxBonds hL i hi, B.toField i b ∈ G.lie)
      (hBfar : ∀ i (hi : i ≤ C.k), ∀ b ∈ hX.boxBonds hL i hi, B.toField i b ≠ 0 →
        ∀ x ∈ ℓ.oldNbhd X (P.oldOrder n) 2, C.M * C.R (P.oldOrder n + 1) *
          C.L ^ (P.oldOrder n + 1) ≤ 2 * dinf x ((C.cells i hi).centre b.2)) :
      ‖fderiv ℂ (fun x ↦ Φ (𝔠, x)) 0 (B, 0)‖ ≤ (2 + C₁) * ((C₂ + 1) *
        (‖B‖ / a) * (T ^ 4 * P.depth)) * Real.exp (-(δ * T / 4)) := by
    have hBa : ‖B‖ ≤ ‖B‖ / a := le_div_self (norm_nonneg _) ha haa
    have hq₀ : 0 ≤ ‖B‖ / a := by positivity
    refine norm_le_of_real_bonds_exp hrd (g := fun 𝔠' ↦ fderiv ℂ (fun x ↦ Φ (𝔠', x)) 0 (B, 0))
      ?_ (by positivity) (by positivity) (fun 𝔠' h ↦ ?_) (fun 𝔠' h hreal ↦ ?_) h𝔠
    · -- the derivative is holomorphic in `𝔠`
      have hmem {𝔠' : ℓ.OuterCoordinates P.toOperationParams X hG} (h : 𝔠' ∈ Metric.ball 0 rd) :
          (𝔠', (0 : hX.OrderCoordinates hL hG)) ∈ Metric.ball 0 rd ×ˢ Metric.ball 0 rd :=
        ⟨h, Metric.mem_ball_self hrd⟩
      have hg : Set.EqOn (fun 𝔠' ↦ fderiv ℂ (fun x ↦ Φ (𝔠', x)) 0 (B, 0))
          (fun 𝔠' ↦ fderiv ℂ Φ (𝔠', 0) (0, (B, 0))) (Metric.ball 0 rd) := fun 𝔠' h ↦ by
        have := (hana _ (hmem h)).differentiableAt.hasFDerivAt.comp (0 : hX.OrderCoordinates hL hG)
          (hasFDerivAt_prodMk_right 𝔠' 0)
        exact congrArg (· (B, 0)) this.fderiv
      refine DifferentiableOn.congr ?_ hg
      exact ((hana.fderiv.differentiableOn.comp (differentiableOn_id.prodMk
        (differentiableOn_const 0)) fun 𝔠' h ↦ hmem h).clm_apply (differentiableOn_const _))
    · -- the bound on the polydisc
      rw [hΦ]
      refine (Hbd h𝔫 h𝔱 hZ' hrd hrdε hsm₂ hs₂ (mem_ball_zero_iff.1 h).le zero_le_one
        fun p _ ↦ by simp).trans ?_
      rw [← hT]
      calc _ ≤ C₂ * 1 * (T ^ 4 * P.depth) * (‖B‖ / a) := by gcongr
        _ ≤ 2 * ((C₂ + 1) * (‖B‖ / a) * (T ^ 4 * P.depth)) := by
          have : 0 ≤ ‖B‖ / a * (T ^ 4 * P.depth) := by positivity
          nlinarith
    · -- the bound at real averages
      rw [hΦ]
      refine (Hreal h𝔫 h𝔱 hPa hZ hrd hrdε hF hsm₁ hδ'.1 hs₁ (mem_ball_zero_iff.1 h) hreal hB
        hBfar).trans ?_
      rw [← hT]
      calc _ = C₁ * (1 * (‖B‖ / a) * (T ^ 4 * P.depth)) * Real.exp (-(δ * T)) := by ring
        _ ≤ _ := by
          gcongr
          linarith
  -- the real and the imaginary part of `B'`
  obtain ⟨A, hA, hA'⟩ := B'.exists_eq_add_I_smul
  have hA₀ j := (key (fun i hi b hb ↦ ((hA' j).2 i hi b hb).1) fun i hi b hb h ↦
    hfar i hi b hb (((hA' j).2 i hi b hb).2 h)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hA' j).1 ha.le) (by positivity))
          (by positivity)) (by positivity)) (Real.exp_pos _).le)
  have hsplit : ((B', 0) : hX.OrderCoordinates hL hG) = (A 0, 0) + Complex.I • (A 1, 0) := by
    rw [Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero, ← hA]
  rw [← hΦ, ← hT, hsplit, map_add, map_smul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Complex.norm_I, one_mul]
  refine (add_le_add (hA₀ 0) (hA₀ 1)).trans_eq ?_
  rw [show δ / 4 * T = δ * T / 4 by ring]
  ring

end CoreLean.WilsonLoop
