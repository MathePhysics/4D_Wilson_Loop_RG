module

public import CoreLean.WilsonLoop.Core.BoxOldAction
public import CoreLean.WilsonLoop.Core.BoxPairCentreExists
public import CoreLean.WilsonLoop.Core.BoxPairReferenceMove
public import CoreLean.WilsonLoop.Core.OldRegionLabelAction

/-!
# The action of the background of the box near the old region — `prop:wilson-local-complex`, Step A

The local Wilson part has the action of the background `U^r_0[𝐔]` of the box with the coupling
`g_n⁻²`.  On the plaquettes in `W_h^{∼3}`, which lie deep in the box, the configurations at the
averages `e^{i𝔠}V` and `V` are close to `1` in the unit `a_n`, so that this action is small with the
factor `L^{-4N}`.  We bound its change by the size of `𝔠`, which is a bound of the first order: the
Core bounds each of the two actions by the square of `ϑ`.

## Main statements

* `CoreLean.WilsonLoop.Label.pairBoxConfig`: `U^r_0[𝐔]` for a component of a label.
* `CoreLean.WilsonLoop.Label.IsSmallOld.norm_action_gauge_moveC_sub_le`: the change of the action
  under a move of a field in the Landau gauge.
* `CoreLean.WilsonLoop.HasSupportMovedMinimiser.exists_norm_action_pairBoxConfig_sub_le`: the change
  of its action on the plaquettes in `W_h^{∼3}`.

## References

* Core, `prop:wilson-local-complex` (Step A, "The plaquettes of the background of the box"),
  `prop:box-pair`(i), (ii), `prop:box-background`(iv).
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open AverageHolo _root_.CoreLean.GaugeGroup

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {L : ℕ}
  {hr : G.IsLogRadius r} {hG : G.LieInput} {K : MinimiserConstants G r L}
  {Kd : BackgroundFieldNumbers}

/-- **The configuration `U^r_0[𝐔]` of the box of a component** (Core, `def:box-pair`(ii)) at the
averages `W = M^n(𝐔)`, for the centre at the gauge field `V` with the radius `ε`, the numbers `K`,
`Kd`, `c₉`, `B₈` and the isometry `R`. -/
abbrev Label.pairBoxConfig {C : CubeSystem} {n : ℕ} (ℓ : Label C n) (P : ROperationParams)
    (X : Finset (C.pi n ℓ.ord_le).Idx) (𝔫 : StageNumbers C G) (K : MinimiserConstants G r L)
    (Kd : BackgroundFieldNumbers) (R : SignedPerm (Fin 4)) (c₉ B₈ ε : ℝ)
    (V : GField G (C.cellNum n)) (W : Config N (C.cellNum n)) : Config N C.size :=
  𝔫.cubeTest.boxPairConfig 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
    (ℓ.treatedBox P.toOperationParams X) (c₉ * (C.M : ℝ)⁻¹ ^ 10) (LatticeSymm.ofSignedPerm R)
      (ℓ.boxPairCentreAt P X 𝔫 R c₉ B₈ (Kd.trivialRadius K.a₁v) Kd.B₆ ε V) W

/-- **The action of a move of the background of the box near the old region** (Core,
`prop:wilson-local-complex`, Step A): let `U₀` be a field with the Landau gauge of
`prop:box-background`(iv) and the bound `b`, and `U = (e^{ia₀H}U₀)^g` with `a_n|H|` and
`a_n²|∇H|` at most `t` in `Λ_X`.  Then the actions of `U` and `U₀` on the plaquettes in
`W_h^{∼3}` differ by at most `6 (100 L M R_{h+1})⁴ L^{-4N} · 42 t (10 √N b + 20 t)`. -/
theorem Label.IsSmallOld.norm_action_gauge_moveC_sub_le {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
    {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
    (hX : ℓ.IsSmallOld P.toOperationParams X)
    {Kt : CubeTestParams C G} {U₀ : GField G C.size} {ρ B₆ b t : ℝ}
    (hland : Kt.BoxLandauProperty n ℓ.ord_le (ℓ.treatedBox P.toOperationParams X)
      (ℓ.reducedRegion P.toOperationParams X n) U₀ ρ B₆ b)
    (hb₀ : 0 ≤ b) (hb : b ≤ 1 / 512) (hbN : Real.sqrt N * (10 * b) ≤ 1 / 512) {H : Form1 N C.size}
    {g : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} (ht₀ : 0 ≤ t) (ht : 2 * t ≤ 1 / 512)
    (hH : ∀ μ, ∀ x ∈ ℓ.treatedBox P.toOperationParams X, C.spacing n * ‖H μ x‖ ≤ t)
    (hDH : ∀ ν μ, ∀ x ∈ ℓ.treatedBox P.toOperationParams X,
      C.spacing n ^ 2 * ‖Dfw ((C.spacing 0 : ℝ) : ℂ) U₀.toConfig ν (H μ) x‖ ≤ t) :
    ‖plaquetteActionOn (ℓ.oldNbhd X (P.oldOrder n) 3) 1
          ((moveC U₀.toConfig (((C.spacing 0 : ℝ) : ℂ) • H)).gauge g) -
        plaquetteActionOn (ℓ.oldNbhd X (P.oldOrder n) 3) 1 U₀.toConfig‖ ≤
      6 * (100 * (C.L * C.M * C.R (P.oldOrder n + 1)) : ℝ) ^ 4 * (((C.L : ℝ) ^ P.depth)⁻¹) ^ 4 *
        (42 * t * (Real.sqrt N * (10 * b) + 20 * t)) := by
  have hYΛ := hX.oldNbhd_oldOrder_three_subset_treatedBox
  have hh₀ := C.spacing_pos (P.oldOrder n)
  have ha₀ := C.spacing_pos 0
  have hq : 0 ≤ C.spacing 0 / C.spacing n := div_nonneg ha₀.le (C.spacing_pos n).le
  rw [plaquetteActionOn_eq_of_eqOnBondsIn_gauge (u := g) (fun _ _ ↦ rfl)]
  have hm₀ : 0 ≤ 21 * (2 * t) * (Real.sqrt N * (10 * b) + 10 * (2 * t)) *
      (C.spacing 0 / C.spacing n) ^ 4 := by positivity
  have key := norm_plaquetteActionOn_sub_le_sum (W := ℓ.oldNbhd X (P.oldOrder n) 3) (w := 1)
    (w₀ := fun _ ↦ 1) (fun _ _ ↦ zero_le_one) (fun _ _ ↦ by simp) (fun _ _ ↦ hm₀)
    (U := moveC U₀.toConfig (((C.spacing 0 : ℝ) : ℂ) • H)) (V := U₀.toConfig) (fun p hp _ ↦ by
      have hpY := (mem_plaquettesIn.1 hp).2
      refine norm_actionTerm_moveC_sub_le _ H ha₀ (C.spacing_monotone (Nat.zero_le n)) ht₀
        (by positivity) hbN ht p.1 p.2.1 p.2.2 ?_ (fun z hzp σ ↦ hH σ z (hYΛ (hpY hzp)))
        (fun σ τ ↦ hDH σ τ p.1 (hYΛ (hpY (mem_plaqCorners_self ..))))
      exact hland.plaqDev_le hX.reducedRegion_self_subset_treatedBox hb (hpY.trans (by
        rw [← hX.reducedRegion_oldOrder_add_one]
        exact hX.reducedRegion_mono (Nat.le_succ _) hX.oldOrder_lt)))
  refine key.trans ?_
  have hθ : C.spacing 0 / C.spacing n =
      C.spacing 0 / C.spacing (P.oldOrder n) * ((C.L : ℝ) ^ P.depth)⁻¹ := by
    rw [← hX.spacing_oldOrder_div, div_mul_div_cancel₀ hh₀.ne']
  rw [sum_const, nsmul_eq_mul, hθ]
  calc _ = 6 * (#(ℓ.oldNbhd X (P.oldOrder n) 3) * (C.spacing 0 / C.spacing (P.oldOrder n)) ^ 4) *
        (((C.L : ℝ) ^ P.depth)⁻¹) ^ 4 * (42 * t * (Real.sqrt N * (10 * b) + 20 * t)) := by ring
    _ ≤ _ := by
      gcongr
      exact hX.card_oldNbhd_mul_le (by norm_num)

/-- **The action of the background of the box near the old region at the averages `e^{i𝔠}V`** (Core,
`prop:wilson-local-complex`, Step A, "`g_n⁻²A(χ_h, U^r_0[·])` is at most
`C g_n⁻²(L M R_{h+1})⁴ϑ²L^{-4N}` at each").  There are `c₁₀'', c > 0` and `C₀ ≥ 0`, chosen before
the lattice, the label and the fields, with the following property.  Let `r_⋄` satisfy
`eq:box-general-smallness` with `c₁₀''` and `M⁷ r_⋄ ≤ c`, let the plaquettes of `V` in `X` be at
most `ε ≤ r_⋄`, and let `W = e^{i𝔠}V` with `‖𝔠‖_∞ ≤ ρ ≤ r_⋄` on the bonds of `T^{(n)}` in `X` with
no end in `Λ_X`.  Then the actions of `U^r_0` at `W` and at `V` on the plaquettes in `W_h^{∼3}`
differ by at most `C₀ (L M R_{h+1})⁴ L^{-4N} M⁷(ε + ρ) M⁷ρ`. -/
theorem HasSupportMovedMinimiser.exists_norm_action_pairBoxConfig_sub_le (hL28 : 28 ≤ L)
    (hS : HasSupportMovedMinimiser K hr hG Kd) (hK : K.IsMinimalOrbit hr hG) {eMc : ℕ}
    (hMc : L * K.R₂ * K.M₁ ≤ L ^ eMc) {c₉ B₈ c₁₀ C₁₄ c₁₀' c₁₄ C₂₄ : ℝ}
    (hc : K.IsFreeDataConstants hr hG eMc c₉ B₈)
    (hb : K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀ C₁₄) (hc₁₀' : 0 < c₁₀') (hc₁₄ : 0 < c₁₄)
    (hC₂₄ : 1 ≤ C₂₄) (hbox : K.IsBoxPairConstants hr hG Kd eMc c₉ B₈ c₁₀' c₁₄ C₂₄) :
    ∃ c₁₀'' c C₀ : ℝ, 0 < c₁₀'' ∧ c₁₀'' ≤ c₁₀ ∧ c₁₀'' ≤ c₁₀' ∧ 0 < c ∧ 0 ≤ C₀ ∧
      ∀ {C : CubeSystem}, 28 ≤ C.L → ∀ {𝔫 : StageNumbers C G},
      𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports →
      ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx},
      ℓ.IsSmallOld P.toOperationParams X → ∀ {ε rd ρ : ℝ}, 0 < ε → ε ≤ rd → 0 < ρ → ρ ≤ rd →
      (C.M : ℝ) ^ 16 * rd ≤ 5 * c₁₀'' → (C.M : ℝ) ^ 5 * C.R n * rd ≤ 5 * c₁₀'' →
      (C.M : ℝ) ^ 7 * rd ≤ c → ∀ {V : GField G (C.cellNum n)},
      C.PlaqSmallOn n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) ε V →
      ∀ (R : SignedPerm (Fin 4)) {W : Config N (C.cellNum n)},
      G.IsMoveOn (C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
        (ℓ.treatedBox P.toOperationParams X)) V.toConfig ρ W →
      ‖plaquetteActionOn (ℓ.oldNbhd X (P.oldOrder n) 3) 1
            (ℓ.pairBoxConfig P X 𝔫 K Kd R c₉ B₈ rd V W) -
          plaquetteActionOn (ℓ.oldNbhd X (P.oldOrder n) 3) 1
            (ℓ.pairBoxConfig P X 𝔫 K Kd R c₉ B₈ rd V V.toConfig)‖ ≤
        C₀ * ((C.L * C.M * C.R (P.oldOrder n + 1) : ℝ) ^ 4 * (((C.L : ℝ) ^ P.depth)⁻¹) ^ 4 *
          ((C.M : ℝ) ^ 7 * (ε + ρ)) * ((C.M : ℝ) ^ 7 * ρ)) := by
  obtain ⟨c₁, D₁, hcle, -, hb', hl⟩ := hS.exists_isBoxLandauConstants hL28 hK hMc hc.one_le hb
  obtain ⟨a₀, ha₀, ha₀', H₀⟩ := hS.exists_isBoxPairCentreAt hL28 hK hMc hc hb'
  obtain ⟨cq, Cq, hcq, hCq, H₂⟩ := CubeTestParams.exists_boxPairConfig_eq_gauge_moveC hG L
  obtain ⟨a₁, b₁, D, ha₁, ha₁', hb₁, hD, H₁⟩ := hb'.exists_boxPairData Kd hMc hc hcq
  obtain ⟨b₂, hb₂, H₃⟩ := hbox.exists_isMoveOn_boxPairBackgroundAt (by linarith)
  have hB₆ := Kd.B₆_nonneg
  obtain ⟨E, hE, hDE⟩ : ∃ E : ℝ, 0 < E ∧ D₁ ≤ E := ⟨max D₁ 1, by positivity, le_max_left _ _⟩
  obtain ⟨k, hk⟩ : ∃ k, k = Kd.B₆ * (2 * C₂₄) := ⟨_, rfl⟩
  have hk₀ : 0 ≤ k := by rw [hk]; positivity
  have hsN : 0 ≤ Real.sqrt N := Real.sqrt_nonneg _
  have hrad : 0 < Kd.trivialRadius K.a₁v := mul_pos (zero_lt_one.trans_le Kd.one_le_Cd)
    (div_pos K.a₁v_pos (by linarith [Kd.one_add_four_mul_Cd_le, Kd.one_le_Cd]))
  refine ⟨min (min a₀ a₁) c₁₀', min (min b₁ (min b₂ c₁₄ / C₂₄))
      (min (min cq (1 / 1024) / (2 * k + 1)) (min (min (Kd.trivialRadius K.a₁v) (1 / 2) / (2 * C₂₄))
        (1 / 1024 / (10 * (Real.sqrt N + 1) * E)))),
    6 * 100 ^ 4 * (42 * k * (Real.sqrt N * (10 * E) + 20 * k)), by positivity,
    ((min_le_left _ _).trans (min_le_left _ _)).trans (ha₀'.trans hcle), min_le_right _ _,
    by positivity, by positivity, ?_⟩
  intro C hL 𝔫 h𝔫 h𝔱 n ℓ P X hX ε rd ρ hε hεrd hρ hρrd h16 h5 hsm V hV R W hW
  have hrd := hε.trans_le hεrd
  have hmin : min (min a₀ a₁) c₁₀' ≤ min (min a₀ a₁) c₁₀' := le_rfl
  simp only [le_min_iff] at hsm hmin
  obtain ⟨⟨hm₀, hm₁⟩, hm₂⟩ := hmin
  obtain ⟨⟨hs₁, hs₂⟩, hs₃, hs₄, hs₅⟩ := hsm
  rw [le_div_iff₀ (by positivity)] at hs₂ hs₃ hs₄ hs₅
  simp only [le_min_iff] at hs₂ hs₃ hs₄
  have hVrd := hV.mono hεrd
  have ht : 𝔫.𝔱 = TransportRule.ofRetained C.toScales hr hG .mean := by
    rw [TransportRule.ofRetained_mean, h𝔱.transport_eq, h𝔫.mean_eq]
  obtain ⟨x, hx⟩ : ∃ x, x = (C.M : ℝ) ^ 7 * ε := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = (C.M : ℝ) ^ 7 * ρ := ⟨_, rfl⟩
  have hx₀ : 0 ≤ x := by rw [hx]; positivity
  have hy₀ : 0 ≤ y := by rw [hy]; positivity
  have hxr : x ≤ (C.M : ℝ) ^ 7 * rd := by rw [hx]; gcongr
  have hyr : y ≤ (C.M : ℝ) ^ 7 * rd := by rw [hy]; gcongr
  have hz := (H₀ C 𝔫 h𝔫.toUsesMinimiserConstants h𝔫.eMc_le_eM₂ .mean ht n ℓ P X hX rd hrd
    (h16.trans (by linarith)) (h5.trans (by linarith)) V hVrd R).1
  obtain ⟨hcol, ⟨α, hα, hαc, hreg⟩, -⟩ := H₁ C 𝔫 h𝔫.toUsesMinimiserConstants h𝔫.eMc_le_eM₂ n ℓ P X
    hX rd hrd (h16.trans (by linarith)) (h5.trans (by linarith)) hs₁ V hVrd R hz _
      (.self hG hrd.le)
  -- the form `𝓗` of `U^r_0[𝐔]`
  have hCy : 2 * (C₂₄ * (C.M : ℝ) ^ 7 * ρ) = 2 * C₂₄ * y := by rw [hy]; ring
  have hmv := H₃ C hL 𝔫 h𝔫.toUsesMinimiserConstants h𝔫.eMc_le_eM₂ .mean ht n ℓ P X hX rd ρ hρ hρrd
    (h16.trans (by linarith)) (h5.trans (by linarith)) (by linarith [hs₂.2]) (by linarith [hs₂.1])
    V hVrd R W hW
  have hbg : ℓ.boxPairBackgroundAt P X 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10)
      (ℓ.boxPairCentreAt P X 𝔫 R c₉ B₈ (Kd.trivialRadius K.a₁v) Kd.B₆ rd V) V.toConfig =
        (𝔫.cubeTest.boxBackground 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
          (ℓ.treatedBox P.toOperationParams X) (c₉ * (C.M : ℝ)⁻¹ ^ 10)
            (LatticeSymm.ofSignedPerm R) V).toConfig := hz.boxPairBackground_eq
  rw [hCy, hbg] at hmv
  have hCyr : 2 * C₂₄ * y ≤ 2 * C₂₄ * ((C.M : ℝ) ^ 7 * rd) := by gcongr
  have hkr : k * y ≤ k * ((C.M : ℝ) ^ 7 * rd) := by gcongr
  have hMr : 0 ≤ (C.M : ℝ) ^ 7 * rd := by positivity
  obtain ⟨⟨H, g, -, -, he, hH, hDH, -⟩, -⟩ := H₂ C h𝔫.L_eq 𝔫.cubeTest 𝔫.𝔱 n ℓ.ord_le _ _ _ _ _ _ hz
    hcol α hα hαc hreg W (2 * C₂₄ * y) (k * y) (by positivity)
    (by linarith [Real.log_two_gt_d9, hs₄.2])
    (show 2 * C₂₄ * y ≤ Kd.trivialRadius K.a₁v by linarith [hs₄.1]) hmv hB₆
    (show Kd.B₆ * (2 * C₂₄ * y) ≤ k * y from (by rw [hk]; ring : _ = k * y).le)
    (by linarith [hs₃.1])
  -- the plaquettes of `U^r_0`
  have hland := (hl C h𝔫.L_eq h𝔫.eMc_le_mT h𝔫.eMc_le_eM₂ .mean n ℓ P.toOperationParams X hX ε hε
    ((mul_le_mul_of_nonneg_left hεrd (by positivity)).trans (h16.trans (by linarith)))
    ((mul_le_mul_of_nonneg_left hεrd (by positivity)).trans (h5.trans (by linarith))) V hV R.perm
    (fun μ ↦ decide (R.sign μ = 1))
    (ℓ.boxPairCentreAt P X 𝔫 R c₉ B₈ (Kd.trivialRadius K.a₁v) Kd.B₆ rd V).field (by
      rw [← h𝔫.cubeTest_eq, ← ht]
      exact hz.restrict_field)).mono (show _ ≤ E * x by
        rw [mul_assoc, ← hx]
        nlinarith [mul_le_mul_of_nonneg_right hDE hx₀, mul_nonneg hE.le hx₀])
  have hEx : E * x ≤ E * ((C.M : ℝ) ^ 7 * rd) := by gcongr
  have hEr : 0 ≤ E * ((C.M : ℝ) ^ 7 * rd) := by positivity
  have hEN : 0 ≤ Real.sqrt N * (E * ((C.M : ℝ) ^ 7 * rd)) := by positivity
  have hEN' := mul_le_mul_of_nonneg_left hEx hsN
  have hconf : ℓ.pairBoxConfig P X 𝔫 K Kd R c₉ B₈ rd V V.toConfig =
      (ℓ.boxPairCentreAt P X 𝔫 R c₉ B₈ (Kd.trivialRadius K.a₁v) Kd.B₆ rd V).field.toConfig :=
    hz.boxPairConfig_eq
  rw [hconf, show ℓ.pairBoxConfig P X 𝔫 K Kd R c₉ B₈ rd V W = _ from he]
  refine (hX.norm_action_gauge_moveC_sub_le hland (by positivity) (by linarith) (by linarith)
    (by positivity) (by linarith [hs₃.2]) hH hDH).trans ?_
  rw [mul_add ((C.M : ℝ) ^ 7), ← hx, ← hy]
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = C.L * C.M * C.R (P.oldOrder n + 1) := ⟨_, rfl⟩
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = ((C.L : ℝ) ^ P.depth)⁻¹ := ⟨_, rfl⟩
  have hθ₀ : 0 ≤ θ := by rw [hθ]; positivity
  rw [← hT, ← hθ]
  calc _ = 6 * (100 * T) ^ 4 * θ ^ 4 * (42 * (k * y) * (Real.sqrt N * (10 * E) * x +
        20 * k * y)) := by ring
    _ ≤ 6 * (100 * T) ^ 4 * θ ^ 4 * (42 * (k * y) * ((Real.sqrt N * (10 * E) + 20 * k) *
        (x + y))) := by
      gcongr
      have h₁ : 0 ≤ Real.sqrt N * (10 * E) * y := by positivity
      have h₂ := mul_nonneg hk₀ hx₀
      linarith
    _ = _ := by ring

end CoreLean.WilsonLoop
