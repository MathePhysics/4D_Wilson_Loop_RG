module

public import CoreLean.WilsonLoop.Core.FarPlaquetteBound
public import CoreLean.WilsonLoop.Core.FarPlaquetteReal
public import CoreLean.WilsonLoop.Core.HolomorphicRealSlice
public import CoreLean.WilsonLoop.Core.LabelDataNearRealPair
public import CoreLean.WilsonLoop.Core.LabelDataRealExists
public import CoreLean.WilsonLoop.Core.PairBoxRealSlice
public import CoreLean.WilsonLoop.Core.WilsonBasePlaquettes

/-!
# One far plaquette of the two configurations — `prop:wilson-local-complex`, (B0)

Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, the proof of `prop:wilson-local-complex`, Step B,
(B0).  Where the averages `e^{i𝔠}V` have values in `G`, the lumped action at vanishing fields and
the action of the background of the box are the actions of the configuration of the last stage and
of the reference field `U^♮_0` at the gauge field `e^{i𝔠}V`.  So the terms of one far plaquette
differ by `C₀(a₀/a_i)⁴e^{-δd}`, `d` the distance `Label.IsSmallOld.boxHoleDist`.  On the polydisc
`‖𝔠‖_∞ < r_⋄` each is at most `(a₀/a_i)⁴`, so that the estimate on the real slice gives the same
bound for `‖𝔠‖_∞ ≤ ¼r_⋄` with the rate `¼δ`.  It is used for one plaquette at a time, with the same
polydisc for all, as the number of the sites of `X` in the units of the layers is not bounded in the
order `n`.

## Main statements

* `CoreLean.WilsonLoop.Label.actionTerm_boxReferenceField`: the terms of `U^♮_0` are those of the
  field `U^r_0` of the centre of the box.
* `CoreLean.WilsonLoop.HasSupportMovedMinimiser.exists_norm_actionTerm_pairMinimiser_sub_le`: the
  two terms at real averages.
* `…HasSupportMovedMinimiser.exists_norm_actionTerm_pairMinimiser_sub_le_complex`: the two terms on
  the polydisc.

## References

* Core, `prop:wilson-local-complex` (Step B, (B0)), `prop:wilson-terms`, `lem:label-data-real`,
  the remarks after `def:chain-pair` and `def:box-pair`, `lem:holomorphic-estimates`(v).
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open AverageHolo _root_.CoreLean.GaugeGroup

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}
  {hr : G.IsLogRadius r} {hG : G.LieInput} {L : ℕ} {K : MinimiserConstants G r L}
  {Kd : BackgroundFieldNumbers}

omit [NeZero N] in
/-- The term of a plaquette in `X` in the action of `U^♮_0`, a gauge transform of `U^r_0`, is that
of the field of the centre of the box, a continuation of `U^r_0`. -/
theorem Label.actionTerm_boxReferenceField {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
    {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} {𝔫 : StageNumbers C G}
    {R : SignedPerm (Fin 4)} {c₉ B₈ ρ B₆ ε : ℝ} {V : GField G (C.cellNum n)}
    {p : Site C.size × Fin 4 × Fin 4} (hp : p ∈ plaquettesIn ((C.pi n ℓ.ord_le).unionSites X)) :
    actionTerm (ℓ.boxReferenceField P X 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) V).toConfig p.2.1 p.2.2 p.1 =
      actionTerm (ℓ.boxPairCentreAt P X 𝔫 R c₉ B₈ ρ B₆ ε V).field.toConfig p.2.1 p.2.2 p.1 := by
  have h : SupportField.restrict ((C.pi n ℓ.ord_le).unionSites X)
      (ℓ.boxPairCentreAt P X 𝔫 R c₉ B₈ ρ B₆ ε V).field =
        ℓ.boxMinimiserAt P X 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) V := SupportField.restrict_extend _ _
  rw [boxReferenceField, GField.toConfig_gauge, actionTerm_gauge, ← h,
    actionTerm_extend_restrict hp]

/-- **One far plaquette at real averages** (Core, `prop:wilson-local-complex`, Step B, (B0), on the
real slice; the step (2) of `prop:wilson-terms`): there are `δ > 0`, `C₀ ≥ 0`, `ϱ` and `c₀ > 0`,
depending on the numbers `K` and `Kd` only, and for `M_c ≥ ϱ`, the numbers of `prop:free-data`,
`prop:box-general` and `prop:box-pair` and `2a_⋆ ≤ c₀` there are `0 < c₁₀'' ≤ min (c₁₀, c₁₀')` and
`c > 0`, chosen before the lattice, the label and the fields, with the following property.  Let `Z`
be the real centre of the pair at vanishing fields, with the radius `ε`, let the real fields `V`,
`F` have the bounds of `lem:label-data-real`, `M⁷ε ≤ c` and `δ'_n ≤ c`, and let `𝔠` have values in
`𝔤` and `‖𝔠‖_∞ ≤ ε`.  For a plaquette `p` of `X` which is not in `W_h^{∼3}`, based at `x` of the
layer `i` of `{Ω^Y_i}`, the terms of `p` in the actions of the last stage at the averages `e^{i𝔠}V`
and vanishing fields, and of `U^r_0[e^{i𝔠}V]`, differ by at most `C₀(a₀/a_i)⁴e^{-δd_x}`. -/
theorem HasSupportMovedMinimiser.exists_norm_actionTerm_pairMinimiser_sub_le
    [ConnectedSpace G.carrier] (hL28 : 28 ≤ L) (hS : HasSupportMovedMinimiser K hr hG Kd)
    (hK : K.IsMinimalOrbit hr hG) :
    ∃ δ C₀ ϱ c₀ : ℝ, 0 < δ ∧ 0 ≤ C₀ ∧ 0 < c₀ ∧ ∀ {eMc : ℕ} {c₉ B₈ c₁₀ C₁₄ c₁₀' c₁₄ C₂₄ : ℝ},
      L * K.R₂ * K.M₁ ≤ L ^ eMc → ϱ ≤ (L : ℝ) ^ eMc → K.IsFreeDataConstants hr hG eMc c₉ B₈ →
      K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀ C₁₄ → 0 < c₁₀' → 0 < c₁₄ → 1 ≤ C₂₄ →
      K.IsBoxPairConstants hr hG Kd eMc c₉ B₈ c₁₀' c₁₄ C₂₄ → ∀ a : ℝ, 0 < a → 2 * a ≤ c₀ →
      ∃ c₁₀'' c : ℝ, 0 < c₁₀'' ∧ c₁₀'' ≤ c₁₀ ∧ c₁₀'' ≤ c₁₀' ∧ 0 < c ∧
      ∀ {C : CubeSystem} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G},
      𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports →
      ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
        {hX : ℓ.IsSmallOld P.toOperationParams X}, P.aStar = a →
      ∀ {R : SignedPerm (Fin 4)} {ε : ℝ} {V : GField G (C.cellNum n)} {F : Data G C.toScales}
        {Z : ℓ.RealCentre P.toOperationParams X 𝔫.cubeTest.hG},
      hX.IsPairCentre hL 𝔫 K Kd R c₉ B₈ c₁₀'' ε (2 * a) V F.toComplex Z →
      hX.IsRealFields hL 𝔫 ε V F 0 (fun _ _ ↦ 0) → (C.M : ℝ) ^ 7 * ε ≤ c → P.δ' n ≤ c →
      ∀ {𝔠 : ℓ.OuterCoordinates P.toOperationParams X hG}, ‖𝔠‖ ≤ ε →
      (∀ b, (𝔠 b : Matrix (Fin N) (Fin N) ℂ) ∈ G.lie) → ∀ {p : Site C.size × Fin 4 × Fin 4},
      p ∈ plaquettesIn ((C.pi n ℓ.ord_le).unionSites X) →
      ℓ.farWeight P.toOperationParams X 1 p ≠ 0 →
      ‖actionTerm (hX.pairMinimiser hL 𝔫 Z P.depth (hX.lastStageDataAt hL 𝔫 K Kd c₉ B₈ ε R V
            (𝔠.move V) 0 F.toComplex)) p.2.1 p.2.2 p.1 -
          actionTerm (ℓ.pairBoxConfig P X 𝔫 K Kd R c₉ B₈ ε V (𝔠.move V)) p.2.1 p.2.2 p.1‖ ≤
        C₀ * (C.spacing 0 / C.spacing ((hX.boxHoleSeq hL 𝔫).toDomSeq.sc p.1)) ^ 4 *
          Real.exp (-(δ * hX.boxHoleDist hL 𝔫 p.1)) := by
  obtain ⟨δ, C₀, ϱ, c₁, hδ, hC₀, hc₁, Hreal⟩ := hS.exists_norm_actionTerm_lastStage_sub_le hK
  have hB₃ := K.B₃_pos
  have ha₁ := K.a₁v_pos
  have hCd := Kd.one_le_Cd
  have hCd' : 0 < |Kd.Cd'| + 1 := by positivity
  refine ⟨δ, C₀, ϱ, min (min c₁ K.a₁v) (K.a₁v / (|Kd.Cd'| + 1)), hδ, hC₀, by positivity, ?_⟩
  intro eMc c₉ B₈ c₁₀ C₁₄ c₁₀' c₁₄ C₂₄ hMc hϱ hc hb hc₁₀' hc₁₄ hC₂₄ hbox a ha hac
  simp only [le_min_iff] at hac
  obtain ⟨⟨hac₁, hac₂⟩, hac₃⟩ := hac
  rw [le_div_iff₀ hCd'] at hac₃
  have hB₈ : 0 < B₈ := zero_lt_one.trans_le hc.one_le
  obtain ⟨e₁, x₁, he₁, he₁', he₁'', hx₁, Hmove⟩ :=
    hS.exists_pairBoxConfig_move_eq hL28 hK hMc hc hb hc₁₀' hc₁₄ hC₂₄ hbox
  obtain ⟨e₂, C₂, he₂, he₂', hC₂, Href⟩ :=
    hS.exists_lastStageReference_of_isRealFields hL28 hK hMc hc hb
  obtain ⟨x₂, hx₂, Href⟩ := Href a ha
  obtain ⟨x₃, hx₃, Hlast⟩ := hbox.exists_isMoveOn_of_isPairCentre hc₁₄ hC₂₄
  obtain ⟨e₃, he₃, he₃', Hz⟩ := hS.exists_isBoxPairCentreAt hL28 hK hMc hc hb
  obtain ⟨D, hD⟩ : ∃ D, D = C₂₄ + 5 + 5 * (K.B₃ * B₈) + 5 * C₂ + 6 * C₂₄ := ⟨_, rfl⟩
  have hD₀ : 0 < D := by rw [hD]; positivity
  refine ⟨min (min (e₁ / 5) (e₂ / 5)) (e₃ / 5), min (min c₁ x₂)
    (min (min (min x₁ x₂) (min x₃ c₁)) (min (1 / 4) (2 * a)) / D), by positivity, ?_, ?_,
    by positivity, ?_⟩
  · exact (min_le_left _ _).trans ((min_le_left _ _).trans (by linarith))
  · exact (min_le_left _ _).trans ((min_le_left _ _).trans (by linarith))
  intro C hL 𝔫 h𝔫 h𝔱 n ℓ P X hX hPa R ε V F Z hZ hF hsm hδ' 𝔠 h𝔠 hreal p hp hfar
  have hε := hZ.pos
  have h16 := hZ.pow_sixteen
  have h5 := hZ.pow_five
  have hmin : min (min (e₁ / 5) (e₂ / 5)) (e₃ / 5) ≤ min (min (e₁ / 5) (e₂ / 5)) (e₃ / 5) := le_rfl
  have hle : min (min (e₁ / 5) (e₂ / 5)) (e₃ / 5) ≤ e₁ :=
    (min_le_left _ _).trans ((min_le_left _ _).trans (by linarith))
  simp only [le_min_iff] at hmin hδ' hsm
  obtain ⟨⟨hm₁, hm₂⟩, hm₃⟩ := hmin
  obtain ⟨-, hsm⟩ := hsm
  obtain ⟨⟨hδ₁, hδ₂⟩, -⟩ := hδ'
  rw [le_div_iff₀ hD₀] at hsm
  simp only [le_min_iff] at hsm
  obtain ⟨⟨⟨hs₁, hs₂⟩, hs₃, hs₄⟩, hs₅, hs₆⟩ := hsm
  obtain ⟨x, hx⟩ : ∃ x, x = (C.M : ℝ) ^ 7 * ε := ⟨_, rfl⟩
  rw [← hx] at hs₁ hs₂ hs₃ hs₄ hs₅ hs₆
  have hM : (1 : ℝ) ≤ C.M := by exact_mod_cast (Nat.one_le_iff_ne_zero.2 (pow_pos C.L_pos _).ne')
  have hx₀ : 0 ≤ x := by rw [hx]; positivity
  have hxD : x * D = x * C₂₄ + 5 * x + 5 * (x * (K.B₃ * B₈)) + 5 * (x * C₂) + 6 * (x * C₂₄) := by
    rw [hD]; ring
  have t₁ : 0 ≤ x * C₂₄ := by positivity
  have t₂ : 0 ≤ x * (K.B₃ * B₈) := by positivity
  have t₃ : 0 ≤ x * C₂ := by positivity
  have hx₂₄ : C₂₄ * (C.M : ℝ) ^ 7 * ε = x * C₂₄ := by rw [hx]; ring
  have h6 : (C.M : ℝ) ^ 6 * ε ≤ x := by
    rw [hx]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hM (by norm_num)) hε.le
  -- the gauge field `V' = e^{i𝔠}V`
  obtain ⟨V', hV', hplaq, hconf, href⟩ := Hmove hL h𝔫 h𝔱 hX hε (h16.trans (by linarith))
    (h5.trans (by linarith)) (by linarith) hZ.plaqSmallOn R h𝔠 hreal
  have hε₅ : 0 < 5 * ε := by positivity
  have h16' : (C.M : ℝ) ^ 16 * (5 * ε) ≤ 5 * e₂ := by linarith
  have h5' : (C.M : ℝ) ^ 5 * C.R n * (5 * ε) ≤ 5 * e₂ := by linarith
  have hF' : hX.IsRealFields hL 𝔫 (5 * ε) V' F 0 (fun _ _ ↦ 0) := { hF with plaqSmallOn := hplaq }
  obtain ⟨W, hW, hWr⟩ := Href C hL 𝔫 h𝔫 h𝔱 n ℓ P X hX hPa (5 * ε) hε₅ h16' h5'
    (by linarith) hδ₂ R V' F 0 _ hF'
  have hdata : hX.lastStageDataAt hL 𝔫 K Kd c₉ B₈ ε R V (𝔠.move V) 0 F.toComplex =
      W.toComplex := by
    rw [hW]
    exact congrArg₂ (hX.lastStageData hL 𝔫 · · 0 F.toComplex) hV'.symm href
  -- the last stage at the real data `W`
  have hmove (i) (hi : i ≤ C.k) := ((Hlast h𝔫 h𝔱 (hZ.mono (hle.trans he₁'')) (by linarith) hε le_rfl
    h𝔠).2 i hi).1
  rw [hdata] at hmove ⊢
  have hdepth : P.oldOrder n + P.depth = n := Nat.sub_add_cancel hX.isActive.depth_lt.le
  have hZd : hX.realLabelData hL 𝔫 Z.data Z.coord P.depth = Z.data :=
    hX.realLabelData_of_not_lt hL 𝔫 (by omega)
  rw [actionTerm_congr_of_bondsIn (U := hX.pairMinimiser hL 𝔫 Z P.depth W.toComplex)
      (U' := ((hX.localMinimiser hL 𝔫 P.depth W).extend 1).toConfig) hp fun b hb ↦ by
        rw [hS.pairMinimiser_toComplex_eq hMc h𝔫 h𝔱 (by positivity)
          ((mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)).trans (by linarith))
          hZ.isRegularCentre hdepth.le (hWr.isRegularData.mono (by linarith))
          (η := 6 * (C₂₄ * (C.M : ℝ) ^ 7 * ε)) (by positivity) (by linarith) (by nlinarith)
          (by rw [hZd]; exact hmove) hb, GField.toConfig_apply, SupportField.extend_of_mem 1 _ hb],
    actionTerm_congr_of_bondsIn hp hconf]
  -- the background of the box about `V'`
  have ht : 𝔫.𝔱 = TransportRule.ofRetained C.toScales hr hG .mean := by
    rw [TransportRule.ofRetained_mean, h𝔱.transport_eq, h𝔫.mean_eq]
  have hz' := (Hz C 𝔫 h𝔫.toUsesMinimiserConstants h𝔫.eMc_le_eM₂ .mean ht n ℓ P X hX (5 * ε) hε₅
    (by linarith) (by linarith) V' hplaq R).1
  rw [show ℓ.pairBoxConfig P X 𝔫 K Kd R c₉ B₈ (5 * ε) V' V'.toConfig = _ from hz'.boxPairConfig_eq,
    ← Label.actionTerm_boxReferenceField hp]
  -- the comparison on `X ∩ (W_h^{∼1})ᶜ`
  obtain ⟨hlt, hpX⟩ := mem_plaquettesIn.1 hp
  have hcor := Label.plaqCorners_subset_of_farWeight_ne_zero hlt hfar
  have hWr' : hX.LastStageReference hL 𝔫 _ _ 0 _ (fun _ _ ↦ 0) W _ :=
    { hWr with
      δ_nonneg := le_rfl
      box := fun _ _ _ _ ↦ ⟨G.zero_mem_lie, norm_zero.le⟩ }
  have hθ : ((C.L : ℝ) ^ P.depth)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast C.L_pos))
  refine Hreal hMc hϱ h𝔫 h𝔱 hWr' ?_ (by linarith) ?_
    (mem_plaquettesIn.2 ⟨hlt, subset_inter hpX (hcor.trans hX.siteNbhd_compl_oldNbhd_two_subset)⟩)
    fun i hi b hb ↦ hX.boxHoleDist_le_siteDist hL 𝔫 (hpX (mem_plaqCorners_self ..))
      (hcor (mem_plaqCorners_self ..)) hi hb
  · have := mul_le_mul_of_nonneg_left h6 (by positivity : 0 ≤ 5 * (K.B₃ * B₈))
    calc K.B₃ * B₈ * (C.M : ℝ) ^ 6 * (5 * ε) = 5 * (K.B₃ * B₈) * ((C.M : ℝ) ^ 6 * ε) := by ring
      _ ≤ _ := by linarith
  · calc C₂ * ((C.M : ℝ) ^ 7 * ((C.L : ℝ) ^ P.depth)⁻¹ * (5 * ε)) =
          5 * (x * C₂) * ((C.L : ℝ) ^ P.depth)⁻¹ := by rw [hx]; ring
      _ ≤ 5 * (x * C₂) * 1 := by gcongr
      _ ≤ _ := by linarith

/-- The estimate on the real slice for a bound `2q` on the polydisc and `C₀qe^{-x}` at the real
points (Core, `lem:holomorphic-estimates`(iv), (v)). -/
theorem rpow_mul_rpow_exp_le {q C₀ x : ℝ} (hq : 0 ≤ q) (hC₀ : 0 ≤ C₀) :
    (2 * q) ^ (3 / 4 : ℝ) * (C₀ * q * Real.exp (-x)) ^ (1 / 4 : ℝ) ≤
      (2 + C₀) * q * Real.exp (-(x / 4)) := by
  have hy : 0 ≤ (2 + C₀) * q := by positivity
  calc _ ≤ ((2 + C₀) * q) ^ (3 / 4 : ℝ) * ((2 + C₀) * q * Real.exp (-x)) ^ (1 / 4 : ℝ) := by
        gcongr <;> linarith
    _ = ((2 + C₀) * q) ^ (3 / 4 : ℝ) * ((2 + C₀) * q) ^ (1 / 4 : ℝ) * Real.exp (-(x / 4)) := by
        rw [Real.mul_rpow hy (Real.exp_pos _).le, ← Real.exp_mul, mul_assoc]
        congr 3
        ring
    _ = _ := by
        rw [← Real.rpow_add_of_nonneg hy (by norm_num) (by norm_num)]
        norm_num

/-- **One far plaquette on the polydisc** (Core, `prop:wilson-local-complex`, Step B, (B0);
`lem:holomorphic-estimates`(v)): there are `δ > 0`, `C₀ ≥ 0` and `ϱ`, depending on the numbers `K`
and `Kd` only; for `M_c ≥ ϱ` and the numbers of `prop:free-data`, `prop:box-general` and
`prop:box-pair` there are `K_⋄ ≥ 1` and `c₀ > 0`; and for `2a_⋆ ≤ c₀` there are
`0 < c₁₀'' ≤ min (c₁₀, c₁₀')` and `c > 0`, chosen before the lattice, the label and the fields, with
the following property.  Let `Z` be the real centre of the pair at vanishing fields, with the radius
`ε`, let the real fields `V`, `F` have the bounds of `lem:label-data-real`, `M⁷ε ≤ c`, `δ'_n ≤ c`,
let `0 < r_⋄ ≤ ε` with `K_⋄^{N+1}(1 + C₂₄M⁷)r_⋄ ≤ c`, and let `‖𝔠‖_∞ ≤ ¼r_⋄`.  Then for every weight
the lumped action at `(𝔠, 0)` is the action of the minimiser of the last stage; and for a plaquette
`p` of `X` which is not in `W_h^{∼3}`, based at `x` of the layer `i` of `{Ω^Y_i}`, the terms of `p`
in this action and in that of `U^r_0[e^{i𝔠}V]` differ by at most `C₀(a₀/a_i)⁴e^{-δd_x}`. -/
theorem HasSupportMovedMinimiser.exists_norm_actionTerm_pairMinimiser_sub_le_complex
    [ConnectedSpace G.carrier] (hL28 : 28 ≤ L) (hS : HasSupportMovedMinimiser K hr hG Kd)
    (hK : K.IsMinimalOrbit hr hG) :
    ∃ δ C₀ ϱ : ℝ, 0 < δ ∧ 0 ≤ C₀ ∧ ∀ {eMc : ℕ} {c₉ B₈ c₁₀ C₁₄ c₁₀' c₁₄ C₂₄ : ℝ},
      L * K.R₂ * K.M₁ ≤ L ^ eMc → ϱ ≤ (L : ℝ) ^ eMc → K.IsFreeDataConstants hr hG eMc c₉ B₈ →
      K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀ C₁₄ → 0 < c₁₀' → 0 < c₁₄ → 1 ≤ C₂₄ →
      K.IsBoxPairConstants hr hG Kd eMc c₉ B₈ c₁₀' c₁₄ C₂₄ →
      ∃ Kc c₀ : ℝ, 1 ≤ Kc ∧ 0 < c₀ ∧ ∀ a : ℝ, 0 < a → 2 * a ≤ c₀ →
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
      (∀ w, hX.lumpedAction hL 𝔫 Z V (ℓ.pairReference P X 𝔫 K Kd R c₉ B₈ ε V) F.toComplex w (𝔠, 0) =
        plaquetteActionOn ((C.pi n ℓ.ord_le).unionSites X) w (hX.pairMinimiser hL 𝔫 Z P.depth
          (hX.lastStageDataAt hL 𝔫 K Kd c₉ B₈ ε R V (𝔠.move V) 0 F.toComplex))) ∧
      ∀ {p : Site C.size × Fin 4 × Fin 4}, p ∈ plaquettesIn ((C.pi n ℓ.ord_le).unionSites X) →
      ℓ.farWeight P.toOperationParams X 1 p ≠ 0 →
      ‖actionTerm (hX.pairMinimiser hL 𝔫 Z P.depth (hX.lastStageDataAt hL 𝔫 K Kd c₉ B₈ ε R V
            (𝔠.move V) 0 F.toComplex)) p.2.1 p.2.2 p.1 -
          actionTerm (ℓ.pairBoxConfig P X 𝔫 K Kd R c₉ B₈ ε V (𝔠.move V)) p.2.1 p.2.2 p.1‖ ≤
        C₀ * (C.spacing 0 / C.spacing ((hX.boxHoleSeq hL 𝔫).toDomSeq.sc p.1)) ^ 4 *
          Real.exp (-(δ * hX.boxHoleDist hL 𝔫 p.1)) := by
  obtain ⟨δ, C₀, ϱ, c₁, hδ, hC₀, hc₁, Hreal⟩ :=
    hS.exists_norm_actionTerm_pairMinimiser_sub_le hL28 hK
  refine ⟨δ / 4, 2 + C₀, ϱ, by positivity, by positivity, ?_⟩
  intro eMc c₉ B₈ c₁₀ C₁₄ c₁₀' c₁₄ C₂₄ hMc hϱ hc hb hc₁₀' hc₁₄ hC₂₄ hbox
  obtain ⟨K₁, y₁, hK₁, hy₁, Hbd⟩ := hS.exists_lumpedAction_zero_eq_and_norm_le hMc hc₁₄ hC₂₄ hbox
  obtain ⟨K₂, y₂, hK₂, hy₂, Han⟩ := hS.exists_analyticOnNhd_lumpedAction hK hMc hc₁₄ hC₂₄ hbox
  obtain ⟨e₂, x₂, he₂, he₂', he₂'', hx₂, Hbox⟩ :=
    hS.exists_norm_actionTerm_pairBoxConfig_le hK hL28 hMc hc hb hc₁₀' hc₁₄ hC₂₄ hbox
  refine ⟨max K₁ K₂, min c₁ (min y₁ y₂), hK₁.trans (le_max_left _ _), by positivity,
    fun a ha hac ↦ ?_⟩
  simp only [le_min_iff] at hac
  obtain ⟨hac₁, hac₂, hac₃⟩ := hac
  obtain ⟨e₁, x₁, he₁, he₁', he₁'', hx₁, Hreal⟩ :=
    Hreal hMc hϱ hc hb hc₁₀' hc₁₄ hC₂₄ hbox a ha hac₁
  obtain ⟨x₃, hx₃, Hbd⟩ := Hbd a ha hac₂
  obtain ⟨x₄, hx₄, Han⟩ := Han a ha hac₃
  have hC₂₄' : 0 < C₂₄ := by linarith
  refine ⟨min e₁ e₂, min (min x₁ (min x₂ (min x₃ x₄) / C₂₄)) (min x₃ x₄), by positivity,
    (min_le_left _ _).trans he₁', (min_le_left _ _).trans he₁'', by positivity, ?_⟩
  intro C hL 𝔫 h𝔫 h𝔱 n ℓ P X hX hPa R ε rd V F Z hZ hrd hrdε hF hsm hδ' hs 𝔠 h𝔠
  have hε := hZ.pos
  simp only [le_min_iff] at hsm hδ' hs
  obtain ⟨⟨hsm₁, hsm₂⟩, -⟩ := hsm
  obtain ⟨-, hs₃, hs₄⟩ := hs
  rw [le_div_iff₀ hC₂₄'] at hsm₂
  have hsm₂' : C₂₄ * (C.M : ℝ) ^ 7 * ε ≤ min x₂ (min x₃ x₄) := by
    calc _ = (C.M : ℝ) ^ 7 * ε * C₂₄ := by ring
      _ ≤ _ := hsm₂
  simp only [le_min_iff] at hsm₂'
  obtain ⟨hsm₂, hsm₃, hsm₄⟩ := hsm₂'
  have hKK (K' : ℝ) (h₁ : 1 ≤ K') (h₂ : K' ≤ max K₁ K₂) :
      labelMoveSize C P.toOperationParams K' C₂₄ rd ≤
        labelMoveSize C P.toOperationParams (max K₁ K₂) C₂₄ rd := by
    unfold labelMoveSize
    gcongr
  have hZ₁ := hZ.mono (min_le_left e₁ e₂)
  have hZ₂ := hZ.mono (min_le_right e₁ e₂)
  have hZ' := hZ₁.mono he₁''
  have Hbd' {𝔠' : ℓ.OuterCoordinates P.toOperationParams X hG} (h : ‖𝔠'‖ ≤ rd) :=
    Hbd h𝔫 h𝔱 hZ' hrd hrdε hsm₃ ((hKK _ hK₁ (le_max_left _ _)).trans hs₃) h
  have Hbox' {𝔠' : ℓ.OuterCoordinates P.toOperationParams X hG} (h : ‖𝔠'‖ ≤ rd) :=
    Hbox (hL := hL) h𝔫 h𝔱.usesAxialOrMeanTransports hX hε hZ₂.pow_sixteen hZ₂.pow_five hsm₂
      hZ.plaqSmallOn R (h.trans hrdε)
  refine ⟨(Hbd' (h𝔠.trans (by linarith))).1, fun {p} hp hfar ↦ ?_⟩
  obtain ⟨q, hq⟩ : ∃ q, q =
    (C.spacing 0 / C.spacing ((hX.boxHoleSeq hL 𝔫).toDomSeq.sc p.1)) ^ 4 := ⟨_, rfl⟩
  have hq₀ : 0 ≤ q := by
    have := C.spacing_pos 0
    have := C.spacing_pos ((hX.boxHoleSeq hL 𝔫).toDomSeq.sc p.1)
    rw [hq]
    positivity
  -- the difference of the two terms as a holomorphic function of `𝔠`
  obtain ⟨f, hf⟩ : ∃ f : ℓ.OuterCoordinates P.toOperationParams X hG → ℂ, f = fun 𝔠' ↦
      hX.lumpedAction hL 𝔫 Z V (ℓ.pairReference P X 𝔫 K Kd R c₉ B₈ ε V) F.toComplex
          (Pi.single p 1) (𝔠', 0) -
        plaquetteActionOn ((C.pi n ℓ.ord_le).unionSites X) (Pi.single p 1)
          (ℓ.pairBoxConfig P X 𝔫 K Kd R c₉ B₈ ε V (𝔠'.move V)) := ⟨_, rfl⟩
  have hfe {𝔠' : ℓ.OuterCoordinates P.toOperationParams X hG} (h : ‖𝔠'‖ ≤ rd) :
      f 𝔠' = actionTerm (hX.pairMinimiser hL 𝔫 Z P.depth (hX.lastStageDataAt hL 𝔫 K Kd c₉ B₈ ε R V
            (𝔠'.move V) 0 F.toComplex)) p.2.1 p.2.2 p.1 -
          actionTerm (ℓ.pairBoxConfig P X 𝔫 K Kd R c₉ B₈ ε V (𝔠'.move V)) p.2.1 p.2.2 p.1 := by
    rw [hf]
    simp only
    rw [(Hbd' h).1, plaquetteActionOn_single hp, plaquetteActionOn_single hp]
  have hball {𝔠' : ℓ.OuterCoordinates P.toOperationParams X hG} (h : 𝔠' ∈ Metric.ball 0 rd) :
      ‖𝔠'‖ ≤ rd := (mem_ball_zero_iff.1 h).le
  have hdiff : DifferentiableOn ℂ f (Metric.ball 0 rd) := by
    rw [hf]
    refine DifferentiableOn.fun_sub ?_ ?_
    · refine (Han hL h𝔫 h𝔱 hX hrd hrdε hZ'.pow_sixteen hZ'.pow_five hsm₄
        ((hKK _ hK₂ (le_max_right _ _)).trans hs₄) hZ.plaqSmallOn hZ.data_eq hZ.coord_eq
        hZ.isRegularCentre _).differentiableOn.comp
          (differentiableOn_id.prodMk (differentiableOn_const 0)) fun 𝔠' h ↦ ?_
      exact ⟨h, Metric.mem_ball_self hrd⟩
    · refine (analyticOnNhd_plaquetteActionOn _ _ fun μ x hx 𝔠' h ↦ ?_).differentiableOn
      exact (Hbox' (hball h)).1.analyticAt_boxPairConfig (b := (μ, x))
        (W := fun 𝔠' : ℓ.OuterCoordinates P.toOperationParams X hG ↦ 𝔠'.move V)
        (fun b _ ↦ Label.OuterCoordinates.analyticAt_move analyticAt_id V b) hx
  have hpart (g : Matrix (Fin N) (Fin N) ℂ → selfAdjoint (Matrix (Fin N) (Fin N) ℂ))
      (hg : ∀ Y, ‖g Y‖ ≤ ‖Y‖) : ‖fun b ↦ g (𝔠 b : Matrix (Fin N) (Fin N) ℂ)‖ ≤ rd / 4 :=
    (pi_norm_le_iff_of_nonneg (by positivity)).2 fun b ↦
      (hg _).trans ((norm_le_pi_norm 𝔠 b).trans h𝔠)
  have key := norm_le_of_real_bonds hrd hdiff (M := 2 * q)
    (ε := C₀ * q * Real.exp (-(δ * hX.boxHoleDist hL 𝔫 p.1)))
    (fun 𝔠' h ↦ by
      rw [hfe (hball h), two_mul, hq]
      exact (norm_sub_le _ _).trans (add_le_add ((Hbd' (hball h)).2 hp) ((Hbox' (hball h)).2 hp)))
    (fun 𝔠' h hreal ↦ by
      rw [hfe (hball h), hq]
      exact Hreal h𝔫 h𝔱 hPa hZ₁ hF hsm₁ hδ'.1.1 ((hball h).trans hrdε) hreal hp hfar)
    (hpart _ realPart.norm_le) (hpart _ imaginaryPart.norm_le)
  rw [hfe (h𝔠.trans (by linarith))] at key
  rw [← hq]
  refine (key.trans (rpow_mul_rpow_exp_le hq₀ hC₀)).trans_eq ?_
  rw [div_mul_eq_mul_div]

end CoreLean.WilsonLoop
