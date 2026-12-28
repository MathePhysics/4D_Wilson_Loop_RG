module

public import CoreLean.WilsonLoop.Core.LumpedActionFirstOrderSum
public import CoreLean.WilsonLoop.Core.WilsonComplexPoint
public import CoreLean.WilsonLoop.Core.WilsonComplexSplit
public import CoreLean.WilsonLoop.Core.WilsonLocalComplex

/-!
# The local Wilson part away from the old region — `prop:wilson-local-complex`, Step B

Step B of the proof of `prop:wilson-local-complex` (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`) as statements on the class `IsWilsonComplexTerm`.  With
`γ = g''(·)⁻²`, `e = γ - g_n⁻²` and `Y_h = W_h^{∼3}`, `χ'_h` is the indicator of the plaquettes of
`X` which are not in `Y_h`, and `χ_in` that of the inner plaquettes.

## Main definitions

* `CoreLean.WilsonLoop.WilsonComplexPoint.farInner`: the weight `γ'χ'_hχ_in`.

## Main statements

In the namespace `CoreLean.WilsonLoop.HasSupportMovedMinimiser`:

* `isWilsonComplexTerm_quadraticTail`: (B2).
* `isWilsonComplexTerm_fderiv`: (B1).
* `isWilsonComplexTerm_far`, `isWilsonComplexTerm_decrement`: (B0).
* `isWilsonComplexTerm_collar`: the outer collar.

## References

* Core, `prop:wilson-local-complex`, `cor:label-data-orders`, `lem:treated-coupling`,
  `lem:wilson-tail`.
-/

@[expose] public section

open Finset Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open AverageHolo Blocks _root_.CoreLean.GaugeGroup

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {L : ℕ}
  {hr : G.IsLogRadius r} {hG : G.LieInput} {K : MinimiserConstants G r L}
  {Kd : BackgroundFieldNumbers} {eMc : ℕ} {c₉ B₈ : ℝ}

/-! ### The numbers and the weights at a point -/

namespace WilsonComplexPoint

variable (p : WilsonComplexPoint hr hG K Kd eMc c₉ B₈)

/-- The inner sites of `X` outside `W_h`. -/
abbrev innerSites : Finset (Site p.C.size) :=
  p.ℓ.wilsonInnerSites p.X \ p.ℓ.oldNbhd p.X (p.P.oldOrder p.n) 0

/-- **The weight `γ'χ'_hχ_in`** for a function `γ'` of the sites. -/
abbrev farInner (γ' : Site p.C.size → ℝ) : Site p.C.size × Fin 4 × Fin 4 → ℝ :=
  p.ℓ.farWeight p.P.toOperationParams p.X γ' * p.ℓ.wilsonInnerWeight p.X

variable {p}

/-- The weight `γ'χ'_hχ_in` vanishes on the plaquettes of `X` which are not in `𝖷_⋆`. -/
theorem farInner_eq_zero (γ' : Site p.C.size → ℝ) {q : Site p.C.size × Fin 4 × Fin 4}
    (hq : q ∈ plaquettesIn ((p.C.pi p.n p.ℓ.ord_le).unionSites p.X))
    (h : q ∉ plaquettesIn (p.ℓ.oldFarSites p.P.toOperationParams p.X)) : p.farInner γ' q = 0 :=
  Label.farWeight_mul_eq_zero γ' _ <| by_contra fun h' ↦
    h (p.hX.mem_plaquettesIn_oldFarSites p.hL hq h')

/-- The plaquettes of the weight `γ'χ'_hχ_in` have their base in the inner sites outside `W_h`. -/
theorem fst_mem_innerSites (γ' : Site p.C.size → ℝ) {q : Site p.C.size × Fin 4 × Fin 4}
    (hq : q ∈ plaquettesIn ((p.C.pi p.n p.ℓ.ord_le).unionSites p.X)) (h : p.farInner γ' q ≠ 0) :
    q.1 ∈ p.innerSites :=
  p.hX.fst_mem_of_wilsonInnerWeight_ne_zero p.hL hq
    (fun h' ↦ h (Label.farWeight_mul_eq_zero γ' _ h')) (right_ne_zero_of_mul h)

/-- `0 ≤ γ'χ'_hχ_in ≤ w₀`, if `0 ≤ γ'`, and `γ' ≤ w₀` on `X` outside `W_h`. -/
theorem farInner_mem_Icc {γ' : Site p.C.size → ℝ} (hγ₀ : ∀ z, 0 ≤ γ' z) {w₀ : ℝ} (hw₀ : 0 ≤ w₀)
    (hγ : ∀ z ∈ (p.C.pi p.n p.ℓ.ord_le).unionSites p.X,
      z ∉ p.ℓ.oldNbhd p.X (p.P.oldOrder p.n) 0 → γ' z ≤ w₀)
    (q) (hq : q ∈ plaquettesIn ((p.C.pi p.n p.ℓ.ord_le).unionSites p.X)) :
    0 ≤ p.farInner γ' q ∧ p.farInner γ' q ≤ w₀ := by
  refine ⟨mul_nonneg ?_ (Label.wilsonInnerWeight_nonneg q),
    (le_abs_self _).trans (p.hX.abs_farWeight_mul_le p.hL hw₀
      (fun z hz hzW ↦ (abs_of_nonneg (hγ₀ z)).trans_le (hγ z hz hzW))
      (fun q _ ↦ Label.abs_wilsonInnerWeight_le_one q) q hq)⟩
  unfold Label.farWeight
  split_ifs
  exacts [le_rfl, hγ₀ _]

/-- **The number `S` for the inner sites outside `W_h`** (Core, `cor:label-data-orders`(i)), with a
constant which depends on `L`, `B₆` and `C_X` only. -/
theorem IsSmall.lumpedActionBoundOn_le {C₂₄ Kc δ a c : ℝ} (h : p.IsSmall C₂₄ Kc δ a c)
    (hC₂₄ : 1 ≤ C₂₄) (hKc : 1 ≤ Kc) {Kc₁ δ₁ CX w : ℝ} (hδ : δ ≤ δ₁) (hKc₁ : 1 ≤ Kc₁)
    (hK : Kc₁ ≤ Kc) (hCX : 1 ≤ CX) (hw : 0 ≤ w) :
    p.hX.lumpedActionBoundOn p.hL p.𝔫 p.innerSites Kd.B₆ C₂₄ Kc₁ CX δ₁ p.rd p.rd w ≤
      720 * 100 ^ 4 * (L : ℝ) ^ 8 * Kd.B₆ * (4 * √N * CX + 20 * Kd.B₆) *
        (w * (p.C.L * p.C.M * p.C.R p.n : ℝ) ^ 4 * p.P.depth *
          labelMoveSize p.C p.P.toOperationParams Kc C₂₄ p.rd ^ 2) := by
  have hL : (p.C.L : ℝ) = L := by rw [p.setting.L_eq]
  refine (h.isWilsonComplexSmall.lumpedActionBoundOn_le hC₂₄ hKc p.rd_pos p.hX p.hL p.𝔫 subset_rfl
    hδ (by linarith) hK Kd.B₆_nonneg (by linarith) hw).trans_eq ?_
  rw [hL]

/-- The coupling outside `W_h` is at most `2g_n⁻²`. -/
theorem IsSmall.weight_le {C₂₄ Kc δ a c : ℝ} (h : p.IsSmall C₂₄ Kc δ a c) (hc : c ≤ 1) (z)
    (hz : z ∈ (p.C.pi p.n p.ℓ.ord_le).unionSites p.X)
    (hzW : z ∉ p.ℓ.oldNbhd p.X (p.P.oldOrder p.n) 0) : p.weight z ≤ 2 * p.lastWeight := by
  have h₁ := (abs_le.1 (p.abs_invCouplingSq_sub_le z hz hzW)).2
  have h₂ := h.isWilsonComplexSmall.decrement_le
  have h₃ : p.lastWeight * p.εh ≤ p.lastWeight * 1 :=
    mul_le_mul_of_nonneg_left (h.isWilsonComplexSmall.threshold_le.trans hc) p.lastWeight_nonneg
  linarith

end WilsonComplexPoint

/-! ### The terms -/

variable {c₁₀ C₁₄ c₁₀' c₁₄ C₂₄ : ℝ} {Kd' : BackgroundFieldNumbers}
  {Q : LocalisedBackgroundConstants}

/-- **(B2)** (Core, `prop:wilson-local-complex`): the change of the part of order at least two of
the action with the weight `γχ'_hχ_in`.  It is in the third term of `η_c`. -/
theorem HasSupportMovedMinimiser.isWilsonComplexTerm_quadraticTail
    (hS : HasSupportMovedMinimiser K hr hG Kd) (hK : K.IsMinimalOrbit hr hG)
    (hMc : L * K.R₂ * K.M₁ ≤ L ^ eMc) (hc : K.IsFreeDataConstants hr hG eMc c₉ B₈)
    (hb : K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀ C₁₄) (hc₁₀' : 0 < c₁₀') (hc₁₄ : 0 < c₁₄)
    (hC₂₄ : 1 ≤ C₂₄) (hbox : K.IsBoxPairConstants hr hG Kd eMc c₉ B₈ c₁₀' c₁₄ C₂₄)
    (hQ : K.TwoMinimisersComparison hr hG eMc Kd' Q) :
    IsWilsonComplexTerm C₂₄ fun p : WilsonComplexPoint hr hG K Kd eMc c₉ B₈ ↦
      ‖quadraticTail (p.action (p.farInner p.weight)) p.𝔠 p.x -
        quadraticTail (p.action (p.farInner p.weight)) 0 p.x‖ := by
  obtain ⟨Kc₁, CX, a₁, δ₁, hKc₁, hCX, ha₁, hδ₁, H⟩ :=
    hS.exists_quadraticTail_action_sub_le_of_base_mem hK hMc hc hb hc₁₀' hc₁₄ hC₂₄ hbox hQ
  obtain ⟨A, hA⟩ : ∃ A, A = 720 * 100 ^ 4 * (L : ℝ) ^ 8 * Kd.B₆ * (4 * √N * CX + 20 * Kd.B₆) :=
    ⟨_, rfl⟩
  have hB₆ := Kd.B₆_nonneg
  have hA₀ : 0 ≤ A := by rw [hA]; positivity
  refine ⟨Kc₁, 48 * A * (4 * C₂₄ ^ 2), δ₁, a₁, hKc₁, by positivity, hδ₁, ha₁,
    fun Kc hKc δ _ hδ a ha haa ↦ ?_⟩
  obtain ⟨c₁, cX, c₀, hc₁, -, -, hcX, hc₀, H⟩ := H a ha haa
  refine ⟨min (min c₁ cX) (min c₀ 1), by positivity, fun c hc p hp ↦ ?_⟩
  simp only [le_min_iff] at hc
  obtain ⟨⟨hd₁, hdX⟩, hd₀, hd⟩ := hc
  have hsm := hp.isWilsonComplexSmall
  have hZ := hp.isPairCentre hd₁
  have hΓ := p.lastWeight_nonneg
  obtain ⟨-, -, -, h⟩ := H p.hL p.setting p.usesMean p.hX hp.aStar_eq p.rd_pos le_rfl
    hZ.pow_sixteen hZ.pow_five (hp.size_le hδ hdX)
    (hp.move_le (by linarith) (by linarith) hKc hd₀)
    p.isRealFields_zero hZ.data_eq hZ.coord_eq hZ.isRegularCentre
    (w₀ := 2 * p.lastWeight) (by positivity)
    (p.farInner_mem_Icc p.invCouplingSq_nonneg (by positivity) (hp.weight_le hd))
    (fun _ hq hq' ↦ p.farInner_eq_zero _ hq hq') (fun _ hq hq' ↦ p.fst_mem_innerSites _ hq hq')
    (p.action (p.farInner p.weight)) rfl
  have hS' := hp.lumpedActionBoundOn_le hC₂₄ (hKc₁.trans hKc) hδ hKc₁ hKc hCX
    (by positivity : 0 ≤ 2 * p.lastWeight)
  have hq := wilsonQuadratic_le (C := p.C) (P := p.P) (n := p.n) (δ := δ)
    (g := p.𝔫.g p.n) hC₂₄ (hKc₁.trans hKc) p.κs_nonneg p.εh_nonneg p.β_nonneg p.ε_pos.le p.rd_pos
    p.ρ_pos.le
  have hrd := p.rd_pos
  have hρ := p.ρ_pos
  refine (h hsm.δ'_le hsm.δ'_le_half p.norm_𝔠_le p.ρ_le p.norm_fst_le p.norm_snd_apply_le).trans ?_
  rw [← hA] at hS'
  calc _ ≤ 24 * (A * (2 * p.lastWeight * (p.C.L * p.C.M * p.C.R p.n : ℝ) ^ 4 * p.P.depth *
          labelMoveSize p.C p.P.toOperationParams Kc C₂₄ p.rd ^ 2)) * (p.P.δ' p.n / p.rd) ^ 2 *
        p.ρ / p.rd := by gcongr
    _ = 48 * A * (p.lastWeight * (p.C.L * p.C.M * p.C.R p.n : ℝ) ^ 4 * p.P.depth *
          labelMoveSize p.C p.P.toOperationParams Kc C₂₄ p.rd ^ 2 * (p.P.δ' p.n / p.rd) ^ 2 *
        p.ρ / p.rd) := by ring
    _ ≤ 48 * A * (4 * C₂₄ ^ 2 * p.bound C₂₄ Kc δ) := by
        gcongr
        exact hq
    _ = _ := by ring

/-- **The absorption of the bound of (B1)** (Core, `prop:wilson-local-complex`): the parts (ii) and
(iii) and the collar are in the last term of `η_c`, the part (iv) in the first, and the part (v) in
the second.  Here `d₁`, `d₂`, `d` are the sizes of `B'_1`, of `B'_2` and of the fields. -/
theorem WilsonComplexPoint.IsSmall.firstOrder_le {p : WilsonComplexPoint hr hG K Kd eMc c₉ B₈}
    {C₂₄ Kc δ a c : ℝ} (h : p.IsSmall C₂₄ Kc δ a c) (hc : c ≤ 1) (hC₂₄ : 1 ≤ C₂₄)
    {Kc₁ C₁ C₂ CX δ₁ δ₂ d₁ d₂ d : ℝ} (hKc₁ : 1 ≤ Kc₁) (hK : Kc₁ ≤ Kc) (hCX : 1 ≤ CX) (hC₁ : 0 ≤ C₁)
    (hC₂ : 0 ≤ C₂) (hδ₁₀ : 0 ≤ δ₁) (hδ₁ : δ ≤ δ₁) (hδL : δ * (p.C.L : ℝ) ^ 2 ≤ δ₁) (hδ₂ : δ ≤ δ₂)
    (hd₁₀ : 0 ≤ d₁) (hd₁ : d₁ ≤ p.P.δ' p.n) (hd₂₀ : 0 ≤ d₂) (hd₂ : d₂ ≤ p.P.δ' p.n)
    (hd : d ≤ p.P.δ' p.n) :
    p.lastWeight * wilsonFarBound p.C p.P.toOperationParams p.n C₂ δ₂ +
        C₁ * p.lastWeight * (p.hX.stageLocalSeq p.hL p.𝔫 0).scaledSiteCount p.innerSites *
          Real.exp (-(δ₁ * (p.C.L * p.C.M * p.C.R (p.P.oldOrder p.n + 1)))) * d₁ +
        C₁ * p.lastWeight * (p.C.L * p.C.M * p.C.R (p.P.oldOrder p.n + 1)) ^ 4 *
          ((p.C.M : ℝ) ^ 7 * (((p.C.L : ℝ) ^ p.P.depth)⁻¹) ^ 2 * p.ε +
            C₂₄ * (p.C.M : ℝ) ^ 7 * p.ρ * ((p.C.L : ℝ) ^ p.P.depth)⁻¹ +
            Real.exp (-(δ₁ * (p.C.L * p.C.M * p.C.R (p.P.oldOrder p.n + 1))))) * d₂ +
        C₁ * p.lastWeight * (Kc₁ ^ (p.P.depth + 1) * (1 + C₂₄ * (p.C.M : ℝ) ^ 7)) *
          (p.C.L * p.C.M * p.C.R p.n) ^ 4 * Real.exp (-(δ₁ * (p.C.M * p.C.R p.n))) * d₂ +
        2 * p.hX.lumpedActionBoundOn p.hL p.𝔫 p.innerSites Kd.B₆ C₂₄ Kc₁ CX δ₁ p.rd p.rd
          ((p.P.depth + 1) * p.β) / p.rd * d ≤
      (C₂ + 2 * 100 ^ 4 * C₁ + 3 * C₁ +
        720 * 100 ^ 4 * (L : ℝ) ^ 8 * Kd.B₆ * (4 * √N * CX + 20 * Kd.B₆)) * p.bound C₂₄ Kc δ := by
  have hsm := h.isWilsonComplexSmall
  have hKc := hKc₁.trans hK
  have hrd := p.rd_pos
  have hε := p.ε_pos
  have hρ := p.ρ_pos
  have hβ := p.β_nonneg
  have hΓ := p.lastWeight_nonneg
  have hC₂₄₀ : 0 ≤ C₂₄ := by linarith
  have hd' := hsm.δ'_le_half
  have hdn := p.P.δ'_pos p.n
  have hrd₁ : p.rd ≤ 1 := by
    refine le_trans ?_ ((le_labelMoveSize (C := p.C) (P := p.P.toOperationParams)
      hKc hC₂₄₀ hrd.le).trans (hsm.move_le.trans hc))
    exact le_mul_of_one_le_left hrd.le (le_add_of_nonneg_right (by positivity))
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = ((p.C.L : ℝ) ^ p.P.depth)⁻¹ := ⟨_, rfl⟩
  have hθ₀ : 0 ≤ θ := by rw [hθ]; positivity
  have hθ₁ : θ ≤ 1 := by
    rw [hθ]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast p.C.L_pos))
  have hfar := fun {C₀ δ' : ℝ} (hδ' : δ ≤ δ') (hC₀ : 0 ≤ C₀) ↦
    wilsonFarBound_le (C := p.C) (P := p.P) (n := p.n)
      (g := p.𝔫.g p.n) hC₂₄ hKc p.κs_nonneg p.εh_nonneg hβ hε.le hrd hρ.le hδ' hC₀
  have hKc₀ := zero_le_one.trans hKc
  have h₁ := wilsonOldRegionTerm_le_wilsonComplexBound (C := p.C) (P := p.P) (n := p.n) (δ := δ)
    (κ := p.𝔫.κs) (g := p.𝔫.g p.n) (εh := p.εh) zero_le_one hC₂₄₀ hKc₀ hβ hε.le hrd.le hρ.le
  have h₄ := wilsonExpTerm_le_wilsonComplexBound (C := p.C) (P := p.P) (n := p.n) (δ := δ)
    (g := p.𝔫.g p.n) zero_le_one hC₂₄₀ hKc₀ p.κs_nonneg p.εh_nonneg hβ hε.le hrd.le hρ.le
  rw [wilsonOldRegionTerm, one_mul] at h₁
  rw [wilsonExpTerm, one_mul] at h₄
  have t₁ := hfar hδ₂ hC₂
  -- the sites `B'_1` sees
  have t₂ : C₁ * p.lastWeight * (p.hX.stageLocalSeq p.hL p.𝔫 0).scaledSiteCount p.innerSites *
      Real.exp (-(δ₁ * (p.C.L * p.C.M * p.C.R (p.P.oldOrder p.n + 1)))) * d₁ ≤
        2 * 100 ^ 4 * C₁ * p.bound C₂₄ Kc δ := by
    have hn := (p.hX.stageLocalSeq p.hL p.𝔫 0).scaledSiteCount_nonneg p.innerSites
    calc _ ≤ C₁ * p.lastWeight * (2 * p.P.depth *
            (100 * (p.C.L * p.C.M * p.C.R (p.P.oldOrder p.n + 1)) : ℝ) ^ 4) *
          Real.exp (-(δ₁ * (p.C.L * p.C.M * p.C.R (p.P.oldOrder p.n + 1)))) * 1 := by
          gcongr
          · exact p.hX.scaledSiteCount_sdiff_oldNbhd_le p.hL p.𝔫 subset_rfl
          · linarith
      _ = 2 * 100 ^ 4 * C₁ *
          (p.lastWeight * wilsonFarBound p.C p.P.toOperationParams p.n 1 δ₁) := by
          rw [wilsonFarBound]
          ring
      _ ≤ 2 * 100 ^ 4 * C₁ * (1 * p.bound C₂₄ Kc δ) :=
          mul_le_mul_of_nonneg_left (hfar hδ₁ zero_le_one) (by positivity)
      _ = _ := by ring
  have t₃ : C₁ * p.lastWeight * (p.C.L * p.C.M * p.C.R (p.P.oldOrder p.n + 1)) ^ 4 *
      ((p.C.M : ℝ) ^ 7 * θ ^ 2 * p.ε + C₂₄ * (p.C.M : ℝ) ^ 7 * p.ρ * θ +
        Real.exp (-(δ₁ * (p.C.L * p.C.M * p.C.R (p.P.oldOrder p.n + 1))))) * d₂ ≤
      2 * C₁ * p.bound C₂₄ Kc δ := by
    have e₁ : (p.C.M : ℝ) ^ 7 * θ ^ 2 * p.ε ≤ C₂₄ * (p.C.M : ℝ) ^ 7 * p.ε * θ := by
      calc _ = 1 * (θ * ((p.C.M : ℝ) ^ 7 * p.ε * θ)) := by ring
        _ ≤ C₂₄ * (1 * ((p.C.M : ℝ) ^ 7 * p.ε * θ)) := by gcongr
        _ = _ := by ring
    have e₂ : p.lastWeight * (p.C.L * p.C.M * p.C.R (p.P.oldOrder p.n + 1)) ^ 4 *
        (p.P.δ' p.n * (C₂₄ * (p.C.M : ℝ) ^ 7 * p.ε + C₂₄ * (p.C.M : ℝ) ^ 7 * p.ρ) * θ) ≤
          p.bound C₂₄ Kc δ := by
      refine le_trans ?_ h₁
      rw [← hθ]
      gcongr
      have : 0 ≤ wilsonOldPlaquetteBound p.C p.P p.n 1 C₂₄ p.𝔫.κs p.εh p.ε := by
        have := p.κs_nonneg
        have := p.εh_nonneg
        have := sum_nonneg fun j (_ : j ∈ Ico (p.P.oldOrder p.n) p.n) ↦ (p.P.δ'_pos j).le
        unfold wilsonOldPlaquetteBound
        positivity
      exact le_add_of_nonneg_left (by positivity)
    have e₃ : p.lastWeight * wilsonFarBound p.C p.P.toOperationParams p.n 1 δ₁ ≤
        1 * p.bound C₂₄ Kc δ :=
      hfar hδ₁ zero_le_one
    have hN : (1 : ℝ) ≤ p.P.depth := by exact_mod_cast p.P.one_le_depth
    calc _ ≤ C₁ * p.lastWeight * (p.C.L * p.C.M * p.C.R (p.P.oldOrder p.n + 1)) ^ 4 *
          (C₂₄ * (p.C.M : ℝ) ^ 7 * p.ε * θ + C₂₄ * (p.C.M : ℝ) ^ 7 * p.ρ * θ) * p.P.δ' p.n +
          C₁ * p.lastWeight * (p.C.L * p.C.M * p.C.R (p.P.oldOrder p.n + 1)) ^ 4 *
            Real.exp (-(δ₁ * (p.C.L * p.C.M * p.C.R (p.P.oldOrder p.n + 1)))) * 1 := by
          rw [mul_add _ _ (Real.exp _), add_mul]
          gcongr
          linarith
      _ ≤ C₁ * (p.lastWeight * (p.C.L * p.C.M * p.C.R (p.P.oldOrder p.n + 1)) ^ 4 *
          (p.P.δ' p.n * (C₂₄ * (p.C.M : ℝ) ^ 7 * p.ε + C₂₄ * (p.C.M : ℝ) ^ 7 * p.ρ) * θ)) +
          C₁ * p.lastWeight * (p.C.L * p.C.M * p.C.R (p.P.oldOrder p.n + 1)) ^ 4 *
            Real.exp (-(δ₁ * (p.C.L * p.C.M * p.C.R (p.P.oldOrder p.n + 1)))) * p.P.depth := by
          refine add_le_add (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left hN (by positivity))
      _ = C₁ * (p.lastWeight * (p.C.L * p.C.M * p.C.R (p.P.oldOrder p.n + 1)) ^ 4 *
          (p.P.δ' p.n * (C₂₄ * (p.C.M : ℝ) ^ 7 * p.ε + C₂₄ * (p.C.M : ℝ) ^ 7 * p.ρ) * θ)) +
          C₁ * (p.lastWeight * wilsonFarBound p.C p.P.toOperationParams p.n 1 δ₁) := by
          rw [wilsonFarBound]
          ring
      _ ≤ C₁ * p.bound C₂₄ Kc δ + C₁ * (1 * p.bound C₂₄ Kc δ) := by gcongr
      _ = _ := by ring
  have t₄ : C₁ * p.lastWeight * (Kc₁ ^ (p.P.depth + 1) * (1 + C₂₄ * (p.C.M : ℝ) ^ 7)) *
      (p.C.L * p.C.M * p.C.R p.n) ^ 4 * Real.exp (-(δ₁ * (p.C.M * p.C.R p.n))) * d₂ ≤
        C₁ * p.bound C₂₄ Kc δ := by
    refine le_trans ?_ (hsm.collar_le hc hC₂₄ hKc p.κs_nonneg p.εh_nonneg hβ hε.le hrd hρ.le
      p.ℓ.ord_le p.hX.oldOrder_lt hδ₁₀ hδL hC₁ (by linarith) hK)
    calc _ ≤ C₁ * p.lastWeight * (Kc₁ ^ (p.P.depth + 1) * (1 + C₂₄ * (p.C.M : ℝ) ^ 7)) *
          (p.C.L * p.C.M * p.C.R p.n) ^ 4 * Real.exp (-(δ₁ * (p.C.M * p.C.R p.n))) * p.rd := by
          gcongr
          linarith
      _ = _ := by
          rw [labelMoveSize]
          ring
  have t₅ : 2 * p.hX.lumpedActionBoundOn p.hL p.𝔫 p.innerSites Kd.B₆ C₂₄ Kc₁ CX δ₁ p.rd p.rd
      ((p.P.depth + 1) * p.β) / p.rd * d ≤
        720 * 100 ^ 4 * (L : ℝ) ^ 8 * Kd.B₆ * (4 * √N * CX + 20 * Kd.B₆) * p.bound C₂₄ Kc δ := by
    have hS := h.lumpedActionBoundOn_le hC₂₄ hKc hδ₁ hKc₁ hK hCX
      (by positivity : 0 ≤ (p.P.depth + 1) * p.β)
    have hS₀ : 0 ≤ p.hX.lumpedActionBoundOn p.hL p.𝔫 p.innerSites Kd.B₆ C₂₄ Kc₁ CX δ₁ p.rd p.rd
        ((p.P.depth + 1) * p.β) := by
      have := (p.hX.stageLocalSeq p.hL p.𝔫 0).scaledSiteCount_nonneg p.innerSites
      have := Label.labelDataSize_nonneg (C := p.C) (P := p.P) (n := p.n) (δ := δ₁) hrd.le
      have := Kd.B₆_nonneg
      unfold Label.IsSmallOld.lumpedActionBoundOn
      positivity
    have hB₆ := Kd.B₆_nonneg
    calc _ ≤ 2 * p.hX.lumpedActionBoundOn p.hL p.𝔫 p.innerSites Kd.B₆ C₂₄ Kc₁ CX δ₁ p.rd p.rd
          ((p.P.depth + 1) * p.β) / p.rd * (p.rd / 2) := by
          gcongr
          exact hd.trans hd'
      _ = p.hX.lumpedActionBoundOn p.hL p.𝔫 p.innerSites Kd.B₆ C₂₄ Kc₁ CX δ₁ p.rd p.rd
          ((p.P.depth + 1) * p.β) := by field_simp
      _ ≤ _ := hS
      _ ≤ _ := by
          gcongr
          exact wilsonDecrement_le hC₂₄ hKc p.κs_nonneg p.εh_nonneg hβ hε.le
            hrd hρ.le
  rw [← hθ]
  refine (add_le_add (add_le_add (add_le_add (add_le_add t₁ t₂) t₃) t₄) t₅).trans_eq ?_
  rw [WilsonComplexPoint.bound]
  ring

/-- **(B1)** (Core, `prop:wilson-local-complex`): the first orders in the fields of the action with
the weight `γχ'_hχ_in`, at the averages `e^{i𝔠}V` and `V`.  Each of them is in `η_c`: the field `B'`
is split at the distance `½σ` from `W_h^{∼2}`. -/
theorem HasSupportMovedMinimiser.isWilsonComplexTerm_fderiv [ConnectedSpace G.carrier]
    (hL28 : 28 ≤ L) (hS : HasSupportMovedMinimiser K hr hG Kd) (hK : K.IsMinimalOrbit hr hG) :
    ∃ ϱ : ℝ, ∀ {eMc : ℕ} {c₉ B₈ c₁₀ C₁₄ c₁₀' c₁₄ C₂₄ : ℝ}, L * K.R₂ * K.M₁ ≤ L ^ eMc →
      ϱ ≤ (L : ℝ) ^ eMc → K.IsFreeDataConstants hr hG eMc c₉ B₈ →
      K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀ C₁₄ → 0 < c₁₀' → 0 < c₁₄ → 1 ≤ C₂₄ →
      K.IsBoxPairConstants hr hG Kd eMc c₉ B₈ c₁₀' c₁₄ C₂₄ →
      ∀ {Kd' : BackgroundFieldNumbers} {Q : LocalisedBackgroundConstants},
      K.TwoMinimisersComparison hr hG eMc Kd' Q →
      IsWilsonComplexTerm C₂₄ fun p : WilsonComplexPoint hr hG K Kd eMc c₉ B₈ ↦
        ‖fderiv ℂ (fun y ↦ p.action (p.farInner p.weight) (p.𝔠, y)) 0 p.x‖ +
          ‖fderiv ℂ (fun y ↦ p.action (p.farInner p.weight) (0, y)) 0 p.x‖ := by
  obtain ⟨ϱ₁, H₁⟩ := hS.exists_norm_fderiv_lumpedAction_farWeight_inner_le hL28 hK
  obtain ⟨ϱ₂, H₂⟩ := hS.exists_norm_fderiv_lumpedAction_one_le hL28 hK
  refine ⟨max ϱ₁ ϱ₂, ?_⟩
  intro eMc c₉ B₈ c₁₀ C₁₄ c₁₀' c₁₄ C₂₄ hMc hϱ hc hb hc₁₀' hc₁₄ hC₂₄ hbox Kd' Q hQ
  obtain ⟨hϱ₁, hϱ₂⟩ := max_le_iff.1 hϱ
  obtain ⟨Kc₁, CX, C₁, a₁, δ₁, hKc₁, hCX, hC₁, ha₁, hδ₁, H₁⟩ :=
    H₁ hMc hϱ₁ hc hb hc₁₀' hc₁₄ hC₂₄ hbox hQ
  obtain ⟨Kc₂, C₂, a₂, δ₂, hKc₂, hC₂, ha₂, hδ₂, H₂⟩ := H₂ hMc hϱ₂ hc hb hc₁₀' hc₁₄ hC₂₄ hbox
  obtain ⟨A, hA⟩ : ∃ A, A = C₂ + 2 * 100 ^ 4 * C₁ + 3 * C₁ +
      720 * 100 ^ 4 * (L : ℝ) ^ 8 * Kd.B₆ * (4 * √N * CX + 20 * Kd.B₆) := ⟨_, rfl⟩
  have hB₆ := Kd.B₆_nonneg
  have hL₀ : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  refine ⟨max Kc₁ Kc₂, 2 * A, min (δ₁ / (L : ℝ) ^ 2) δ₂, min a₁ a₂, hKc₁.trans (le_max_left _ _),
    by rw [hA]; positivity, by positivity, by positivity, fun Kc hKc δ _ hδ a ha haa ↦ ?_⟩
  obtain ⟨hK₁, hK₂⟩ := max_le_iff.1 hKc
  obtain ⟨hδL, hδ₂'⟩ := le_min_iff.1 hδ
  obtain ⟨haa₁, haa₂⟩ := le_min_iff.1 haa
  obtain ⟨c₁, cX, c₀, hc₁, -, -, hcX, hc₀, H₁⟩ := H₁ a ha haa₁
  obtain ⟨d₁, dX, d₀, hd₁, -, -, hdX, hd₀, H₂⟩ := H₂ a ha haa₂
  refine ⟨min (min (min c₁ cX) (min d₁ dX)) (min (min c₀ d₀) 1), by positivity,
    fun c hc p hp ↦ ?_⟩
  simp only [le_min_iff] at hc
  obtain ⟨⟨⟨hc₁, hcX⟩, hd₁, hdX⟩, ⟨hc₀, hd₀⟩, hc'⟩ := hc
  have hδ₁' : δ ≤ δ₁ := hδL.trans (div_le_self hδ₁.le (one_le_pow₀ hL₀))
  have hF := p.isRealFields_zero
  have hrd := p.rd_pos
  choose B hB using fun j b ↦ (p.snd_apply j b).1
  obtain ⟨B₁, B₂, hB', hB₁, hB₂, hB₁', hB₂'⟩ := Label.IsSmallOld.BoxCoordinates.exists_add_eq p.x.1
  have hx : p.x = (B₁ + B₂, p.x.2) := by rw [hB']
  have hx₂ : ‖((B₂, p.x.2) : p.hX.OrderCoordinates p.hL hG)‖ ≤ p.P.δ' p.n :=
    max_le (hB₂.trans p.norm_fst_le) ((norm_snd_le p.x).trans hp.norm_le)
  have key {𝔠 : p.ℓ.OuterCoordinates p.P.toOperationParams p.X hG} (h𝔠 : ‖𝔠‖ ≤ p.ρ) :
      ‖fderiv ℂ (fun y ↦ p.action (p.farInner p.weight) (𝔠, y)) 0 p.x‖ ≤ A * p.bound C₂₄ Kc δ := by
    have h₁ := H₁ p.setting p.usesMean (hX := p.hX) hp.aStar_eq (hp.isPairCentre hc₁) hrd le_rfl
      p.ε_pos p.ε_le p.isRealFields.zero (hp.size_le hδ₁' hcX)
      (hp.move_le (by linarith) (by linarith) hK₁ hc₀) p.ρ_pos p.ρ_lt h𝔠 (γ := p.weight)
      p.lastWeight_nonneg
      (mul_nonneg (by positivity) p.β_nonneg) p.abs_invCouplingSq_sub_le hB₁' hB₂' B
      (A := p.x.2) (funext₂ fun j b ↦ (hB j b).symm)
    have h₂ := H₂ p.setting p.usesMean (hX := p.hX) hp.aStar_eq (hp.isPairCentre hd₁) hrd le_rfl hF
      (hp.size_le hδ₂' hdX) (hp.move_le (by linarith) (by linarith) hK₂ hd₀)
      (h𝔠.trans p.ρ_le) hB₂'
    have h₃ : wilsonFarBound p.C p.P.toOperationParams p.n C₂ δ₂ * (‖B₂‖ / p.rd) ≤
        wilsonFarBound p.C p.P.toOperationParams p.n C₂ δ₂ := by
      refine mul_le_of_le_one_right (by unfold wilsonFarBound; positivity) ?_
      rw [div_le_one hrd]
      linarith [hB₂.trans p.norm_fst_le, hp.isWilsonComplexSmall.δ'_le_half]
    have h₄ := hp.firstOrder_le hc' hC₂₄ hKc₁ hK₁ hCX (zero_le_one.trans hC₁) hC₂ hδ₁.le hδ₁'
      (by rwa [p.setting.L_eq, ← le_div_iff₀ (by positivity)]) hδ₂' (norm_nonneg _)
      (hB₁.trans p.norm_fst_le)
      (norm_nonneg _) hx₂ hp.norm_le
    rw [← hx] at h₁
    rw [← hA] at h₄
    refine h₁.trans (le_trans ?_ h₄)
    gcongr
    exact h₂.trans h₃
  exact (add_le_add (key p.norm_𝔠_le) (key (norm_zero.trans_le p.ρ_pos.le))).trans_eq (by ring)

/-- **The change of the coupling at vanishing fields** (Core, `prop:wilson-local-complex`, (B0)):
the change of the action with the weight `eχ'_hχ_in`.  It is in the second term of `η_c`. -/
theorem HasSupportMovedMinimiser.isWilsonComplexTerm_decrement
    (hS : HasSupportMovedMinimiser K hr hG Kd) (hK : K.IsMinimalOrbit hr hG)
    (hMc : L * K.R₂ * K.M₁ ≤ L ^ eMc) (hc : K.IsFreeDataConstants hr hG eMc c₉ B₈)
    (hb : K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀ C₁₄) (hc₁₀' : 0 < c₁₀') (hc₁₄ : 0 < c₁₄)
    (hC₂₄ : 1 ≤ C₂₄) (hbox : K.IsBoxPairConstants hr hG Kd eMc c₉ B₈ c₁₀' c₁₄ C₂₄)
    (hQ : K.TwoMinimisersComparison hr hG eMc Kd' Q) :
    IsWilsonComplexTerm C₂₄ fun p : WilsonComplexPoint hr hG K Kd eMc c₉ B₈ ↦
      ‖p.action (p.farInner fun z ↦ p.weight z - p.lastWeight) (p.𝔠, 0) -
        p.action (p.farInner fun z ↦ p.weight z - p.lastWeight) (0, 0)‖ := by
  obtain ⟨Kc₁, CX, a₁, δ₁, hKc₁, hCX, ha₁, hδ₁, H⟩ :=
    hS.exists_quadraticTail_action_sub_le_of_base_mem hK hMc hc hb hc₁₀' hc₁₄ hC₂₄ hbox hQ
  obtain ⟨A, hA⟩ : ∃ A, A = 720 * 100 ^ 4 * (L : ℝ) ^ 8 * Kd.B₆ * (4 * √N * CX + 20 * Kd.B₆) :=
    ⟨_, rfl⟩
  have hB₆ := Kd.B₆_nonneg
  have hA₀ : 0 ≤ A := by rw [hA]; positivity
  refine ⟨Kc₁, 2 * A, δ₁, a₁, hKc₁, by positivity, hδ₁, ha₁, fun Kc hKc δ _ hδ a ha haa ↦ ?_⟩
  obtain ⟨c₁, cX, c₀, hc₁, -, -, hcX, hc₀, H⟩ := H a ha haa
  refine ⟨min (min c₁ cX) c₀, by positivity, fun c hc p hp ↦ ?_⟩
  simp only [le_min_iff] at hc
  obtain ⟨⟨hd₁, hdX⟩, hd₀⟩ := hc
  have hZ := hp.isPairCentre hd₁
  have hβ := p.β_nonneg
  -- the bound for a weight which is not negative
  have key {γ' : Site p.C.size → ℝ} (hγ₀ : ∀ z, 0 ≤ γ' z)
      (hγ : ∀ z ∈ (p.C.pi p.n p.ℓ.ord_le).unionSites p.X,
        z ∉ p.ℓ.oldNbhd p.X (p.P.oldOrder p.n) 0 → γ' z ≤ (p.P.depth + 1) * p.β) :
      ‖p.action (p.farInner γ') (p.𝔠, 0) - p.action (p.farInner γ') (0, 0)‖ ≤
        A * p.bound C₂₄ Kc δ := by
    obtain ⟨-, -, h, -⟩ := H p.hL p.setting p.usesMean p.hX hp.aStar_eq p.rd_pos le_rfl
      hZ.pow_sixteen hZ.pow_five (hp.size_le hδ hdX)
      (hp.move_le (by linarith) (by linarith) hKc hd₀)
      p.isRealFields_zero hZ.data_eq hZ.coord_eq hZ.isRegularCentre
      (by positivity) (p.farInner_mem_Icc hγ₀ (by positivity) hγ)
      (fun _ hq hq' ↦ p.farInner_eq_zero _ hq hq') (fun _ hq hq' ↦ p.fst_mem_innerSites _ hq hq')
      (p.action (p.farInner γ')) rfl
    refine (h (p.𝔠, 0) ⟨mem_ball_zero_iff.2 (p.norm_𝔠_le.trans_lt p.ρ_lt),
      mem_ball_self p.rd_pos⟩).trans ((hp.lumpedActionBoundOn_le hC₂₄ (hKc₁.trans hKc) hδ hKc₁ hKc
        hCX (by positivity)).trans ?_)
    rw [← hA]
    exact mul_le_mul_of_nonneg_left (wilsonDecrement_le (C := p.C) (P := p.P)
      (n := p.n) hC₂₄ (hKc₁.trans hKc) p.κs_nonneg p.εh_nonneg hβ p.ε_pos.le p.rd_pos p.ρ_pos.le)
      hA₀
  have hpos (z) : p.weight z - p.lastWeight =
      max (p.weight z - p.lastWeight) 0 - max (-(p.weight z - p.lastWeight)) 0 :=
    (max_zero_sub_eq_self _).symm
  have hsplit : p.farInner (fun z ↦ p.weight z - p.lastWeight) =
      p.farInner (fun z ↦ max (p.weight z - p.lastWeight) 0) -
        p.farInner fun z ↦ max (-(p.weight z - p.lastWeight)) 0 := by
    funext q
    simp only [WilsonComplexPoint.farInner, Label.farWeight, Pi.mul_apply, Pi.sub_apply]
    split_ifs
    · ring
    · rw [← sub_mul, ← hpos]
  have h₁ := key (γ' := fun z ↦ max (p.weight z - p.lastWeight) 0) (fun _ ↦ le_max_right _ _)
    fun z hz hzW ↦
      max_le ((le_abs_self _).trans (p.abs_invCouplingSq_sub_le z hz hzW)) (by positivity)
  have h₂ := key (γ' := fun z ↦ max (-(p.weight z - p.lastWeight)) 0) (fun _ ↦ le_max_right _ _)
    fun z hz hzW ↦
      max_le ((neg_le_abs _).trans (p.abs_invCouplingSq_sub_le z hz hzW)) (by positivity)
  beta_reduce
  rw [hsplit, WilsonComplexPoint.action, p.hX.lumpedAction_sub_weight, Pi.sub_apply, Pi.sub_apply,
    sub_sub_sub_comm]
  refine (norm_sub_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

/-- **(B0)** (Core, `prop:wilson-local-complex`): the actions of `c^{(0)}_X` at vanishing fields and
of the field of the box on the plaquettes of `χ'_h`, at the averages `e^{i𝔠}V` and `V`.  They are in
the last term of `η_c`. -/
theorem HasSupportMovedMinimiser.isWilsonComplexTerm_far [ConnectedSpace G.carrier]
    (hL28 : 28 ≤ L) (hS : HasSupportMovedMinimiser K hr hG Kd) (hK : K.IsMinimalOrbit hr hG) :
    ∃ ϱ : ℝ, ∀ {eMc : ℕ} {c₉ B₈ c₁₀ C₁₄ c₁₀' c₁₄ C₂₄ : ℝ}, L * K.R₂ * K.M₁ ≤ L ^ eMc →
      ϱ ≤ (L : ℝ) ^ eMc → K.IsFreeDataConstants hr hG eMc c₉ B₈ →
      K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀ C₁₄ → 0 < c₁₀' → 0 < c₁₄ → 1 ≤ C₂₄ →
      K.IsBoxPairConstants hr hG Kd eMc c₉ B₈ c₁₀' c₁₄ C₂₄ →
      IsWilsonComplexTerm C₂₄ fun p : WilsonComplexPoint hr hG K Kd eMc c₉ B₈ ↦
        p.lastWeight * (‖p.action (p.ℓ.farWeight p.P.toOperationParams p.X 1) (p.𝔠, 0) -
            plaquetteActionOn ((p.C.pi p.n p.ℓ.ord_le).unionSites p.X)
              (p.ℓ.farWeight p.P.toOperationParams p.X 1) (p.boxConfig p.𝔠)‖ +
          ‖p.action (p.ℓ.farWeight p.P.toOperationParams p.X 1) (0, 0) -
            plaquetteActionOn ((p.C.pi p.n p.ℓ.ord_le).unionSites p.X)
              (p.ℓ.farWeight p.P.toOperationParams p.X 1) (p.boxConfig 0)‖) := by
  obtain ⟨ϱ, H⟩ := hS.exists_norm_lumpedAction_sub_pairBoxConfig_le hL28 hK
  refine ⟨ϱ, ?_⟩
  intro eMc c₉ B₈ c₁₀ C₁₄ c₁₀' c₁₄ C₂₄ hMc hϱ hc hb hc₁₀' hc₁₄ hC₂₄ hbox
  obtain ⟨Kc₁, C₁, a₁, δ₁, hKc₁, hC₁, ha₁, hδ₁, H⟩ := H hMc hϱ hc hb hc₁₀' hc₁₄ hC₂₄ hbox
  refine ⟨Kc₁, 2 * C₁, δ₁, a₁, hKc₁, by positivity, hδ₁, ha₁, fun Kc hKc δ _ hδ a ha haa ↦ ?_⟩
  obtain ⟨c₁, cX, c₀, hc₁, -, -, hcX, hc₀, H⟩ := H a ha haa
  refine ⟨min (min c₁ cX) c₀, by positivity, fun c hc p hp ↦ ?_⟩
  simp only [le_min_iff] at hc
  obtain ⟨⟨hd₁, hdX⟩, hd₀⟩ := hc
  have key {𝔠 : p.ℓ.OuterCoordinates p.P.toOperationParams p.X hG} (h𝔠 : ‖𝔠‖ ≤ p.rd / 4) :=
    H p.setting p.usesMean hp.aStar_eq (hp.isPairCentre hd₁) p.rd_pos le_rfl
      p.isRealFields_zero (hp.size_le hδ hdX)
      (hp.move_le (by linarith) (by linarith) hKc hd₀) h𝔠
  have h := wilsonFarBound_le (C := p.C) (P := p.P) (n := p.n)
    (g := p.𝔫.g p.n) hC₂₄ (hKc₁.trans hKc) p.κs_nonneg p.εh_nonneg p.β_nonneg p.ε_pos.le p.rd_pos
    p.ρ_pos.le hδ hC₁
  refine (mul_le_mul_of_nonneg_left (add_le_add (key (p.norm_𝔠_le.trans p.ρ_le))
    (key (norm_zero.trans_le (by linarith [p.rd_pos])))) p.lastWeight_nonneg).trans ?_
  rw [← two_mul, mul_left_comm, mul_assoc 2 C₁]
  exact mul_le_mul_of_nonneg_left h zero_le_two

/-- **The outer collar** (Core, `prop:wilson-local-complex`, Step B): the change of the action with
the weight `g_n⁻²(1 - χ_in)` from vanishing fields to `x`, at the averages `e^{i𝔠}V` and `V`.  It is
in the last term of `η_c`. -/
theorem HasSupportMovedMinimiser.isWilsonComplexTerm_collar [ConnectedSpace G.carrier]
    (hS : HasSupportMovedMinimiser K hr hG Kd) (hK : K.IsMinimalOrbit hr hG) (hL₀ : 0 < L) :
    ∃ ϱ : ℝ, ∀ {eMc : ℕ}, L * K.R₂ * K.M₁ ≤ L ^ eMc → ϱ ≤ (L : ℝ) ^ eMc →
      ∀ {c₉ B₈ c₁₀' c₁₄ C₂₄ : ℝ}, 0 < c₁₀' → 0 < c₁₄ → 1 ≤ C₂₄ →
      K.IsBoxPairConstants hr hG Kd eMc c₉ B₈ c₁₀' c₁₄ C₂₄ →
      IsWilsonComplexTerm C₂₄ fun p : WilsonComplexPoint hr hG K Kd eMc c₉ B₈ ↦
        ‖p.action (fun q ↦ p.lastWeight * (1 - p.ℓ.wilsonInnerWeight p.X q)) (p.𝔠, p.x) -
            p.action (fun q ↦ p.lastWeight * (1 - p.ℓ.wilsonInnerWeight p.X q)) (p.𝔠, 0)‖ +
          ‖p.action (fun q ↦ p.lastWeight * (1 - p.ℓ.wilsonInnerWeight p.X q)) (0, p.x) -
            p.action (fun q ↦ p.lastWeight * (1 - p.ℓ.wilsonInnerWeight p.X q)) (0, 0)‖ := by
  obtain ⟨C₁, δ₁, ϱ, hC₁, hδ₁, H⟩ := hS.exists_norm_lumpedAction_collar_sub_le hK
  refine ⟨ϱ, ?_⟩
  intro eMc hMc hϱ c₉ B₈ c₁₀' c₁₄ C₂₄ hc₁₀' hc₁₄ hC₂₄ hbox
  obtain ⟨Kc₁, a₁, hKc₁, ha₁, H⟩ := H hMc hϱ hc₁₄ hC₂₄ hbox
  have hL₀' : (0 : ℝ) < L := by exact_mod_cast hL₀
  refine ⟨Kc₁, 2 * C₁, δ₁ / (L : ℝ) ^ 2, a₁, hKc₁, by positivity, by positivity, ha₁,
    fun Kc hKc δ _ hδ a ha haa ↦ ?_⟩
  obtain ⟨c₀, hc₀, H⟩ := H a ha haa
  refine ⟨min c₁₀' (min c₀ 1), by positivity, fun c hc p hp ↦ ?_⟩
  simp only [le_min_iff] at hc
  obtain ⟨hd₁, hd₀, hd⟩ := hc
  have hΓ := p.lastWeight_nonneg
  have hC₂₄₀ : 0 ≤ C₂₄ := by linarith
  have hL : (p.C.L : ℝ) = L := by rw [p.setting.L_eq]
  have hM₇ : C₂₄ * (p.C.M : ℝ) ^ 7 * p.rd ≤ c₀ := by
    refine le_trans ?_ ((le_labelMoveSize (C := p.C) (P := p.P.toOperationParams)
      (hKc₁.trans hKc) hC₂₄₀ p.rd_pos.le).trans (hp.isWilsonComplexSmall.move_le.trans hd₀))
    linarith [p.rd_pos]
  have key {𝔠 : p.ℓ.OuterCoordinates p.P.toOperationParams p.X hG} (h𝔠 : ‖𝔠‖ < p.rd) :=
    (H p.setting p.usesMean (hX := p.hX) ((hp.isPairCentre hd₁)) p.rd_pos le_rfl hM₇
      (hp.move_le hC₂₄₀ (by linarith) hKc hd₀) h𝔠
      (ζ := fun q ↦ p.lastWeight * (1 - p.ℓ.wilsonInnerWeight p.X q)) hΓ
      (fun q _ ↦ by
        have h₁ := Label.wilsonInnerWeight_le_one (ℓ := p.ℓ) (X := p.X) q
        rw [abs_of_nonneg (mul_nonneg hΓ (sub_nonneg.2 h₁))]
        exact mul_le_of_le_one_right hΓ (sub_le_self _ (Label.wilsonInnerWeight_nonneg q)))
      (fun q _ ↦ by
        rcases Label.wilsonInnerWeight_eq_zero_or_one (ℓ := p.ℓ) (X := p.X) q with h | h <;>
          simp [h])).1 hp.norm_lt
  have h := hp.isWilsonComplexSmall.collar_le hd hC₂₄ (hKc₁.trans hKc) p.κs_nonneg p.εh_nonneg
    p.β_nonneg p.ε_pos.le p.rd_pos p.ρ_pos.le p.ℓ.ord_le p.hX.oldOrder_lt hδ₁.le
    (by rwa [hL, ← le_div_iff₀ (by positivity)]) hC₁ (by linarith) hKc
  refine (add_le_add ((key (p.norm_𝔠_le.trans_lt p.ρ_lt)).trans h)
    ((key (norm_zero.trans_lt p.rd_pos)).trans h)).trans_eq ?_
  rw [← two_mul, ← mul_assoc]
  rfl

end CoreLean.WilsonLoop
