module

public import CoreLean.WilsonLoop.Core.LabelDataStageResponse
public import CoreLean.WilsonLoop.Core.LumpedActionCentre

/-!
# The lumped action at one direction of the fields — `prop:wilson-local-complex`, Step B

In Step B the first order of the action of `c^{(0)}_X` in the fields `(B', (g_jB_j)_j)` of a small
and old component is taken at the averages `e^{i𝔠}V` and vanishing fields.  Along a direction `B'`,
or one field `B_j`, the action is that of the configuration of one stage at two complex data near
those of the real centre: the last stage for `B'`, and the stage of the scale `j` for `B_j`.  Here
these data are found, with the bounds which `Core/OldRegionStageAction.lean` and
`Core/AwayFromOldStageAction.lean` ask for.

## Main definitions

* `CoreLean.WilsonLoop.Label.IsSmallOld.IsLumpedPair`: the lumped action at `(𝔠, x)` and `(𝔠, 0)`
  as the action of the configuration of a stage at two data.

## Main statements

* `CoreLean.WilsonLoop.HasSupportMovedMinimiser.exists_plaquetteActionOn_pairLabelConfig_zero_eq`:
  at vanishing fields `B_j` the action is that of the last stage.
* `CoreLean.WilsonLoop.HasSupportMovedMinimiser.exists_isLumpedPair`: the data in the directions
  `B'` and `B_j`.

## References

* Core, `prop:wilson-local-complex` (Step 1 and Step B, (B1)), `lem:label-data-complex`,
  `prop:box-pair`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open AverageHolo Blocks _root_.CoreLean.GaugeGroup

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput}
  {L : ℕ}

namespace Label.IsSmallOld

section Setting

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L)
  (𝔫 : StageNumbers C G)

/-- **The lumped action at the fields `x` and at `0` as actions of the configuration of one stage**
(Core, `prop:wilson-local-complex`, Step B, (B1)): for every weight the values at `(𝔠, x)` and
`(𝔠, 0)` are the actions of the minimisers of the stage `m` at the data `W₂` and `W₁`, which are
within `s` of those of the centre and differ by a move of at most `κ`; and `W₁` has the rows of
Step 1 with the number `β`. -/
structure IsLumpedPair (Z : ℓ.RealCentre P.toOperationParams X 𝔫.cubeTest.hG)
    (V : GField G (C.cellNum n)) (V₀ : Config N (C.cellNum n) → ComplexData N C.toScales)
    (F : ComplexData N C.toScales) (𝔠 : ℓ.OuterCoordinates P.toOperationParams X hG)
    (x : hX.OrderCoordinates hL hG) (m : ℕ) (W₁ W₂ : ComplexData N C.toScales) (s κ β : ℝ) :
    Prop where
  /-- The value at `(𝔠, x)` is the action at the data `W₂`. -/
  apply_eq : ∀ w, hX.lumpedAction hL 𝔫 Z V V₀ F w (𝔠, x) =
    plaquetteActionOn ((C.pi n ℓ.ord_le).unionSites X) w (hX.pairMinimiser hL 𝔫 Z m W₂)
  /-- The value at `(𝔠, 0)` is the action at the data `W₁`. -/
  apply_zero_eq : ∀ w, hX.lumpedAction hL 𝔫 Z V V₀ F w (𝔠, 0) =
    plaquetteActionOn ((C.pi n ℓ.ord_le).unionSites X) w (hX.pairMinimiser hL 𝔫 Z m W₁)
  /-- The two data are near those of the centre and differ by a small move. -/
  isStageMovePair : hX.IsStageMovePair hL 𝔫 Z m W₁ W₂ s κ
  /-- The first data have the rows of Step 1. -/
  hasSpacedStageRows : hX.HasSpacedStageRows hL 𝔫 Z m W₁ β

variable {hX hL 𝔫}

/-- The lumped pair with a larger number `κ`. -/
theorem IsLumpedPair.mono {Z : ℓ.RealCentre P.toOperationParams X 𝔫.cubeTest.hG}
    {V : GField G (C.cellNum n)} {V₀ : Config N (C.cellNum n) → ComplexData N C.toScales}
    {F : ComplexData N C.toScales} {𝔠 : ℓ.OuterCoordinates P.toOperationParams X hG}
    {x : hX.OrderCoordinates hL hG} {m : ℕ} {W₁ W₂ : ComplexData N C.toScales} {s κ κ' β : ℝ}
    (h : hX.IsLumpedPair hL 𝔫 Z V V₀ F 𝔠 x m W₁ W₂ s κ β) (hκ : κ ≤ κ') :
    hX.IsLumpedPair hL 𝔫 Z V V₀ F 𝔠 x m W₁ W₂ s κ' β :=
  { h with
    isStageMovePair :=
      { h.isStageMovePair with
        nonneg := h.isStageMovePair.nonneg.trans hκ
        step := fun i hi b hb ↦ (h.isStageMovePair.step i hi b hb).imp fun _ hY ↦
          ⟨hY.1.trans hκ, hY.2⟩ } }

end Setting

end Label.IsSmallOld

omit [NeZero N] [CompactSpace G.carrier] in
/-- **The data of the last stage at `B'`** (Core, `def:label-data`(i)): off the bonds of `𝐁_0` with
`B' ≠ 0` they are those at `B' = 0`, and everywhere they are a move of these by `B'` or `0`. -/
theorem Label.IsSmallOld.exists_lastStageData_eq {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
    {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P X)
    (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G) (Vn : Config N (C.cellNum n))
    (V₀ : ComplexData N C.toScales) (B : hX.BoxCoordinates hL hG) (F : ComplexData N C.toScales)
    {i : ℕ} (hi : i ≤ C.k) (b : Fin 4 × Site (C.cellNum i)) :
    (∃ Y : Matrix (Fin N) (Fin N) ℂ, ‖Y‖ ≤ ‖B‖ ∧ hX.lastStageData hL 𝔫 Vn V₀ B.toField F i b.1 b.2 =
      expU (Complex.I • Y) * hX.lastStageData hL 𝔫 Vn V₀ 0 F i b.1 b.2) ∧
    (hX.lastStageData hL 𝔫 Vn V₀ B.toField F i b.1 b.2 ≠
      hX.lastStageData hL 𝔫 Vn V₀ 0 F i b.1 b.2 → b ∈ hX.boxBonds hL i hi ∧ B.toField i b ≠ 0) := by
  obtain ⟨v, h⟩ | ⟨hb, h⟩ | ⟨b', -, h⟩ := hX.lastStageData_apply_cases hL 𝔫 F hi b
  · rw [h, h]
    exact ⟨⟨0, by simp, by simp⟩, fun h ↦ absurd rfl h⟩
  · rw [h, h]
    refine ⟨⟨B.toField i b, ?_, by simp⟩, fun h ↦ ⟨hb, fun h0 ↦ h (by rw [h0]; rfl)⟩⟩
    rw [Label.IsSmallOld.BoxCoordinates.toField, dite_eq_left hi]
    exact (norm_le_pi_norm _ b).trans ((norm_extendLieC_le _).trans (norm_le_pi_norm B _))
  · rw [h, h]
    exact ⟨⟨0, by simp, by simp⟩, fun h ↦ absurd rfl h⟩

section Pairs

variable {K : MinimiserConstants G r L} {Kd : BackgroundFieldNumbers}

/-- **At vanishing fields of the stages the action of `c^{(0)}_X` is that of the last stage** (Core,
`prop:wilson-local-complex`, Step 1 and Step B; `def:label-data`(iii)): there are `K_⋄ ≥ 1`,
`c₀ > 0`, and for every `a > 0` with `2a ≤ c₀` a number `c_⋄ > 0`, chosen before the lattice, the
label and the fields, with the following property.  Let `Z` be a real centre with vanishing fields
`B_j` whose data are regular with the constant `2a` at every stage, and let the data `W` of the last
stage be moves of those of `Z` by at most `y`, `K_⋄^N y ≤ c_⋄`.  Then for every weight the action of
the configuration of the first stage at `W` and `B_j = 0` is that of the minimiser of the last stage
at `W`. -/
theorem HasSupportMovedMinimiser.exists_plaquetteActionOn_pairLabelConfig_zero_eq {eMc : ℕ}
    (hS : HasSupportMovedMinimiser K hr hG Kd) (hMc : L * K.R₂ * K.M₁ ≤ L ^ eMc) :
    ∃ Kc c₀ : ℝ, 1 ≤ Kc ∧ 0 < c₀ ∧ ∀ a : ℝ, 0 < a → 2 * a ≤ c₀ →
      ∃ c : ℝ, 0 < c ∧ ∀ {C : CubeSystem} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G},
      𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports →
      ∀ {n : ℕ} {ℓ : Label C n} {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
        {hX : ℓ.IsSmallOld P X} {Z : ℓ.RealCentre P X 𝔫.cubeTest.hG},
      hX.IsRegularCentre hL 𝔫 Kd (2 * a) Z → (Z.coord = fun _ _ ↦ 0) →
      ∀ {y : ℝ}, 0 < y → Kc ^ P.depth * y ≤ c → ∀ {W : ComplexData N C.toScales},
      (∀ i (hi : i ≤ C.k), G.IsMoveOn ((hX.stageLocalSeq hL 𝔫 P.depth).layerBonds i hi)
        (Z.data.toComplex i) y (W i)) →
      ∀ w, plaquetteActionOn ((C.pi n ℓ.ord_le).unionSites X) w
          (hX.pairLabelConfig hL 𝔫 Z W (fun _ _ ↦ 0) 0) =
        plaquetteActionOn ((C.pi n ℓ.ord_le).unionSites X) w
          (hX.pairMinimiser hL 𝔫 Z P.depth W) := by
  obtain ⟨Kc, c₀, hKc, hc₀, H⟩ := hS.exists_pairLabelConfig_zero_eq_of_forall_lt hMc
  refine ⟨Kc, c₀, hKc, hc₀, fun a ha hac ↦ ?_⟩
  obtain ⟨c, hc, H⟩ := H a ha hac
  refine ⟨c, hc, ?_⟩
  intro C hL 𝔫 h𝔫 h𝔱 n ℓ P X hX Z hZ hZc y hy hyc W hW w
  have hdepth : P.oldOrder n + P.depth = n := Nat.sub_add_cancel hX.isActive.depth_lt.le
  have h0 : Label.StageCoordinates.toForms (ℓ := ℓ) (P := P) (X := X)
      (hG := 𝔫.cubeTest.hG) (fun _ _ ↦ 0) = fun _ _ ↦ 0 :=
    funext₂ fun _ _ ↦ map_zero (lieForm 𝔫.cubeTest.hG _)
  have hZ0 : Z.coord.toForms = fun _ _ ↦ 0 := by rw [hZc, h0]
  -- the action reads the configurations on `X` only
  refine plaquetteActionOn_eq_of_eqOnBondsIn_gauge (u := 1) fun b hb ↦ ?_
  have := H h𝔫 h𝔱 hZ (fun m hm ↦ by rw [hZ0, norm_zero]; exact hc₀.le) hy hyc hW
    (B := fun _ _ ↦ 0) (fun k hk ↦ by rw [h0, hZ0, sub_zero, norm_zero]; exact hy.le) hdepth.le
    (fun _ _ _ ↦ rfl) b hb
  rw [h0, show hX.pairLabelConfig hL 𝔫 Z W (fun _ _ ↦ 0) P.depth =
    hX.pairMinimiser hL 𝔫 Z P.depth (hX.pairLabelData hL 𝔫 Z W (fun _ _ ↦ 0) P.depth) from rfl,
    hX.pairLabelData_of_not_lt hL 𝔫 Z (by omega)] at this
  rw [this]
  simp [Config.gauge]

/-- **The lumped action in the directions `B'` and `B_j`** (Core, `prop:wilson-local-complex`, Step
1 and Step B, (B1)): there are `C₁ ≥ 1` and `ϱ`, depending on the numbers `K` and `Kd` only, and for
`M_c ≥ ϱ` and numbers of `prop:box-pair` there are `K_⋄ ≥ 1`, `c₀ > 0`, and for every `a > 0` with
`2a ≤ c₀` a number `c_⋄ > 0`, chosen before the lattice, the label and the fields, with the
following property.  Let `Z` be the real centre of the pair at vanishing fields
(`Label.IsSmallOld.IsPairCentre`, with the radius `ε` and the constant `2a`), with `C₂₄M⁷ε ≤ c_⋄`,
let `0 < r_⋄ ≤ ε` with `s = K_⋄^{N+1}(1 + C₂₄M⁷)r_⋄ ≤ c_⋄`, and let `0 < ρ ≤ r_⋄` and `‖𝔠‖_∞ ≤ ρ`.
With `β = C₁C₂₄M⁷ρ/a_n`:

* for a (complex) field `B'` on `𝐁_0` with `‖B'‖_∞ ≤ r_⋄` the lumped actions at `(𝔠, (B', 0))` and
  `(𝔠, 0)` are those of the configurations of the last stage at two data within `s` of those of
  the centre, which differ by a move of at most `C₁‖B'‖_∞`, and only at bonds of `𝐁_0` with
  `B' ≠ 0`; the data at `0` have the rows of Step 1 with the number `β`;
* for a stage `j = h + m < n` and real coordinates `B` which vanish outside this stage, with
  `g_j‖B_j‖_∞ ≤ r_⋄`, the same holds for the stage `m`, with the move of at most `C₁g_j‖B_j‖_∞`,
  and the data differ only at bonds of the layer `j` which start at least `½σ` from `W_h^{∼2}`. -/
theorem HasSupportMovedMinimiser.exists_isLumpedPair [ConnectedSpace G.carrier]
    (hS : HasSupportMovedMinimiser K hr hG Kd) (hK : K.IsMinimalOrbit hr hG) :
    ∃ C₁ ϱ : ℝ, 1 ≤ C₁ ∧ ∀ {eMc : ℕ}, L * K.R₂ * K.M₁ ≤ L ^ eMc → ϱ ≤ (L : ℝ) ^ eMc →
      ∀ {c₉ B₈ c₁₀ c₁₄ C₂₄ : ℝ}, 0 < c₁₄ → 1 ≤ C₂₄ →
      K.IsBoxPairConstants hr hG Kd eMc c₉ B₈ c₁₀ c₁₄ C₂₄ →
      ∃ Kc c₀ : ℝ, 1 ≤ Kc ∧ 0 < c₀ ∧ ∀ a : ℝ, 0 < a → 2 * a ≤ c₀ → ∃ c : ℝ, 0 < c ∧
      ∀ {C : CubeSystem} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G},
      𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports →
      ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
        {hX : ℓ.IsSmallOld P.toOperationParams X} {R : SignedPerm (Fin 4)} {ε rd : ℝ}
        {V : GField G (C.cellNum n)} {F : ComplexData N C.toScales}
        {Z : ℓ.RealCentre P.toOperationParams X 𝔫.cubeTest.hG},
      hX.IsPairCentre hL 𝔫 K Kd R c₉ B₈ c₁₀ ε (2 * a) V F Z → 0 < rd → rd ≤ ε →
      C₂₄ * (C.M : ℝ) ^ 7 * ε ≤ c →
      ∀ {s : ℝ}, s = Kc ^ (P.depth + 1) * ((1 + C₂₄ * (C.M : ℝ) ^ 7) * rd) → s ≤ c →
      ∀ {ρ : ℝ}, 0 < ρ → ρ ≤ rd → ∀ {𝔠 : ℓ.OuterCoordinates P.toOperationParams X hG}, ‖𝔠‖ ≤ ρ →
      (∀ {B' : hX.BoxCoordinates hL hG}, ‖B'‖ ≤ rd → ∃ W₁ W₂,
        hX.IsLumpedPair hL 𝔫 Z V (ℓ.pairReference P X 𝔫 K Kd R c₉ B₈ ε V) F 𝔠 (B', 0) P.depth
          W₁ W₂ s (C₁ * ‖B'‖) (C₁ * (C₂₄ * (C.M : ℝ) ^ 7 * ρ / C.spacing n)) ∧
        ∀ i (hi : i ≤ C.k) (b : Fin 4 × Site (C.cellNum i)), W₂ i b.1 b.2 ≠ W₁ i b.1 b.2 →
          b ∈ hX.boxBonds hL i hi ∧ B'.toField i b ≠ 0) ∧
      ∀ {m : ℕ} (hm : P.oldOrder n + m < n)
        {B : ℓ.StageCoordinates P.toOperationParams X 𝔫.cubeTest.hG}
        {A : ℓ.ComplexStageCoordinates P.toOperationParams X hG},
      A.toForms = B.toForms → (∀ k hk, k ≠ m → B k hk = 0) → ‖B.toForms m hm‖ ≤ rd → ∃ W₁ W₂,
        hX.IsLumpedPair hL 𝔫 Z V (ℓ.pairReference P X 𝔫 K Kd R c₉ B₈ ε V) F 𝔠 (0, A) m
          W₁ W₂ s (C₁ * ‖B.toForms m hm‖) (C₁ * (C₂₄ * (C.M : ℝ) ^ 7 * ρ / C.spacing n)) ∧
        ∀ i (hi : i ≤ C.k), ∀ b ∈ (hX.stageLocalSeq hL 𝔫 m).layerBonds i hi,
          W₂ i b.1 b.2 ≠ W₁ i b.1 b.2 →
          i = P.oldOrder n + m ∧ ∀ w ∈ ℓ.oldNbhd X (P.oldOrder n) 2,
            C.M * C.R (P.oldOrder n + 1) * C.L ^ (P.oldOrder n + 1) ≤
              2 * dinf w ((C.cells i hi).centre b.2) := by
  obtain ⟨C₂, ϱ₁, hC₂, hstage⟩ := hS.exists_isStageMovePair_pairLabelData hK
  obtain ⟨C₃, ϱ₂, hC₃, hrow⟩ := hS.exists_hasSpacedStageRows_pairLabelData hK
  refine ⟨6 * max C₂ C₃, max ϱ₁ ϱ₂, by linarith [le_max_left C₂ C₃], ?_⟩
  intro eMc hMc hϱ c₉ B₈ c₁₀ c₁₄ C₂₄ hc₁₄ hC₂₄ hbox
  obtain ⟨hϱ₁, hϱ₂⟩ := max_le_iff.1 hϱ
  obtain ⟨c₁, hc₁, hlast⟩ := hbox.exists_isMoveOn_of_isPairCentre hc₁₄ hC₂₄
  obtain ⟨Kc₁, c₂, hKc₁, hc₂, hstage⟩ := hstage hMc hϱ₁
  obtain ⟨Kc₂, c₃, hKc₂, hc₃, hrow⟩ := hrow hMc hϱ₂
  obtain ⟨Kc₃, c₄, hKc₃, hc₄, hconf⟩ := hS.exists_plaquetteActionOn_pairLabelConfig_zero_eq hMc
  obtain ⟨Kc, hKc⟩ : ∃ Kc, Kc = max 32 (max Kc₁ (max Kc₂ Kc₃)) := ⟨_, rfl⟩
  have h32 : (32 : ℝ) ≤ Kc := hKc ▸ le_max_left _ _
  have hK₁ : Kc₁ ≤ Kc := hKc ▸ (le_max_left _ _).trans (le_max_right _ _)
  have hK₂ : Kc₂ ≤ Kc :=
    hKc ▸ (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hK₃ : Kc₃ ≤ Kc :=
    hKc ▸ (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨Kc, min c₂ (min c₃ c₄), by linarith, by positivity, fun a ha hac ↦ ?_⟩
  simp only [le_min_iff] at hac
  obtain ⟨hac₂, hac₃, hac₄⟩ := hac
  obtain ⟨c₂', hc₂', hstage⟩ := hstage a ha hac₂
  obtain ⟨c₃', hc₃', hrow⟩ := hrow a ha hac₃
  obtain ⟨c₄', hc₄', hconf⟩ := hconf a ha hac₄
  refine ⟨min c₁ (min c₂' (min c₃' c₄')), by positivity, ?_⟩
  intro C hL 𝔫 h𝔫 h𝔱 n ℓ P X hX R ε rd V F Z hZ hrd hrdε hM₇ s hs hsc ρ hρ hρr 𝔠 h𝔠
  simp only [le_min_iff] at hsc
  obtain ⟨hsc₁, hsc₂, hsc₃, hsc₄⟩ := hsc
  have hsn := C.spacing_pos n
  have hdepth : P.oldOrder n + P.depth = n := Nat.sub_add_cancel hX.isActive.depth_lt.le
  -- the size `y` of the moves of the data of the last stage
  obtain ⟨y, hy⟩ : ∃ y, y = 32 * (1 + C₂₄ * (C.M : ℝ) ^ 7) * rd := ⟨_, rfl⟩
  have hM : (1 : ℝ) ≤ (C.M : ℝ) ^ 7 :=
    one_le_pow₀ (by exact_mod_cast (Nat.one_le_iff_ne_zero.2 (pow_pos C.L_pos _).ne'))
  have hx₁ : 1 ≤ C₂₄ * (C.M : ℝ) ^ 7 := one_le_mul_of_one_le_of_one_le hC₂₄ hM
  have hy₀ : 0 < y := by rw [hy]; positivity
  have hKc₀ : 0 ≤ Kc := by linarith
  have hys : Kc ^ P.depth * y ≤ s := by
    calc Kc ^ P.depth * y = Kc ^ P.depth * 32 * ((1 + C₂₄ * (C.M : ℝ) ^ 7) * rd) := by rw [hy]; ring
      _ ≤ s := by
        rw [hs, pow_succ]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h32 (by positivity))
          (by positivity)
  have hyy : y ≤ s := (le_mul_of_one_le_left hy₀.le (one_le_pow₀ (by linarith))).trans hys
  have hrdy : rd ≤ y := by rw [hy]; nlinarith
  have hpow {K' z : ℝ} (h1 : 1 ≤ K') (hK' : K' ≤ Kc) (hz : 0 ≤ z) (hzy : z ≤ y) :
      K' ^ P.depth * z ≤ s :=
    (mul_le_mul (pow_le_pow_left₀ (by linarith) hK' _) hzy hz (by positivity)).trans hys
  have hxs : C₂₄ * (C.M : ℝ) ^ 7 * ε ≤ c₁ := hM₇.trans (min_le_left _ _)
  -- the number `β₀` of the rows
  obtain ⟨β₀, hβ₀⟩ : ∃ β₀, β₀ = 6 * (C₂₄ * (C.M : ℝ) ^ 7 * ρ) / C.spacing n := ⟨_, rfl⟩
  have hβ : 0 < β₀ := by rw [hβ₀]; positivity
  have hβn : β₀ * C.spacing n = 6 * (C₂₄ * (C.M : ℝ) ^ 7 * ρ) := by rw [hβ₀]; field_simp
  have hβy : β₀ * C.spacing n ≤ y := by
    rw [hβn, hy]
    have := mul_le_mul_of_nonneg_left hρr (by positivity : 0 ≤ C₂₄ * (C.M : ℝ) ^ 7)
    nlinarith
  have hβC {C' : ℝ} (hC' : C' ≤ max C₂ C₃) : C' * β₀ ≤
      6 * max C₂ C₃ * (C₂₄ * (C.M : ℝ) ^ 7 * ρ / C.spacing n) := by
    refine (mul_le_mul_of_nonneg_right hC' hβ.le).trans_eq ?_
    rw [hβ₀]
    ring
  have hlast₀ := (hlast h𝔫 h𝔱 hZ hxs hρ (hρr.trans hrdε) h𝔠).2
  have hlastB {B' : hX.BoxCoordinates hL hG} (hB' : ‖B'‖ ≤ rd) (i) (hi : i ≤ C.k) :=
    (hlast h𝔫 h𝔱 hZ hxs hrd hrdε (h𝔠.trans hρr)).1 hB' i hi
  rw [← hy] at hlastB
  obtain ⟨W, hW⟩ : ∃ W : hX.BoxCoordinates hL hG → ComplexData N C.toScales,
    W = fun B' ↦ hX.lastStageDataAt hL 𝔫 K Kd c₉ B₈ ε R V (𝔠.move V) B'.toField F := ⟨_, rfl⟩
  have hW₀ : W 0 = hX.lastStageDataAt hL 𝔫 K Kd c₉ B₈ ε R V (𝔠.move V) 0 F := by
    rw [hW]
    simp only [Label.IsSmallOld.BoxCoordinates.toField_zero]
  rw [← hW₀] at hlast₀
  replace hlastB {B' : hX.BoxCoordinates hL hG} (hB' : ‖B'‖ ≤ rd) (i) (hi : i ≤ C.k) :
      G.IsMoveOn ((hX.stageLocalSeq hL 𝔫 P.depth).layerBonds i hi) (Z.data.toComplex i) y
        (W B' i) := by
    rw [hW]
    exact hlastB hB' i hi
  -- the action reads the configurations on `X` only
  have hact (w) {U U' : Config N C.size} (h : ∀ b ∈ bondsIn ((C.pi n ℓ.ord_le).unionSites X),
      U b.1 b.2 = U' b.1 b.2) : plaquetteActionOn ((C.pi n ℓ.ord_le).unionSites X) w U =
        plaquetteActionOn ((C.pi n ℓ.ord_le).unionSites X) w U' :=
    plaquetteActionOn_eq_of_eqOnBondsIn_gauge (u := 1) fun b hb ↦ by
      rw [h b hb]
      simp [Config.gauge]
  have hA0 : (0 : ℓ.ComplexStageCoordinates P.toOperationParams X hG).toForms = fun _ _ ↦ 0 :=
    funext₂ fun m hm ↦ Label.ComplexStageCoordinates.toForms_zero m hm
  have hrows := hrow h𝔫 h𝔱 hZ.isRegularCentre hZ.coord_eq hβ
    ((hpow hKc₂ hK₂ (by positivity) hβy).trans hsc₃)
    (fun i hi ↦ ((hlast₀ i hi).1).mono subset_rfl hβn.ge)
    (fun i hi ↦ ((hlast₀ i hi).2).mono subset_rfl (by rw [← hβn]; field_simp; exact le_rfl))
  have hlump (w B') (A : ℓ.ComplexStageCoordinates P.toOperationParams X hG) :
      hX.lumpedAction hL 𝔫 Z V (ℓ.pairReference P X 𝔫 K Kd R c₉ B₈ ε V) F w (𝔠, (B', A)) =
        plaquetteActionOn ((C.pi n ℓ.ord_le).unionSites X) w
          (hX.pairLabelConfig hL 𝔫 Z (W B') A.toForms 0) := by
    rw [hW]
    rfl
  have hB0 : ‖(0 : hX.BoxCoordinates hL hG)‖ ≤ rd := by rw [norm_zero]; exact hrd.le
  -- at vanishing coordinates of the stages the configuration is that of the last stage
  have hbox (w) {B' : hX.BoxCoordinates hL hG} (hB' : ‖B'‖ ≤ rd) :
      hX.lumpedAction hL 𝔫 Z V (ℓ.pairReference P X 𝔫 K Kd R c₉ B₈ ε V) F w (𝔠, (B', 0)) =
        plaquetteActionOn ((C.pi n ℓ.ord_le).unionSites X) w
          (hX.pairMinimiser hL 𝔫 Z P.depth (W B')) := by
    rw [hlump, hA0]
    exact hconf h𝔫 h𝔱 hZ.isRegularCentre hZ.coord_eq hy₀
      ((hpow hKc₃ hK₃ hy₀.le le_rfl).trans hsc₄) (hlastB hB') w
  have hdata : hX.realLabelData hL 𝔫 Z.data Z.coord P.depth = Z.data :=
    hX.realLabelData_of_not_lt hL 𝔫 (by omega)
  have hC₁ : 1 ≤ 6 * max C₂ C₃ := by linarith [le_max_left C₂ C₃]
  refine ⟨fun {B'} hB' ↦ ⟨W 0, W B', ⟨(hbox · hB'), (hbox · hB0), ⟨by positivity, fun i hi ↦ ?_,
    fun i hi ↦ ?_, fun i hi b hb ↦ ?_⟩, ?_⟩, fun i hi b hne ↦ ?_⟩, fun {m} hm {B A} hAB hB hBr ↦ ?_⟩
  · rw [hdata]
    exact (hlastB hB0 i hi).mono subset_rfl hyy
  · rw [hdata]
    exact (hlastB hB' i hi).mono subset_rfl hyy
  · obtain ⟨⟨Y, hY, e⟩, -⟩ := hX.exists_lastStageData_eq hL 𝔫 (𝔠.move V)
      (ℓ.pairReference P X 𝔫 K Kd R c₉ B₈ ε V (𝔠.move V)) B' F hi b
    refine ⟨Y, hY.trans (le_mul_of_one_le_left (norm_nonneg _) hC₁), ?_⟩
    rw [hW₀, hW]
    exact e
  · have := hrows P.depth le_rfl
    rw [hX.pairLabelData_of_not_lt hL 𝔫 Z (by omega)] at this
    exact this.mono (hβC (le_max_right _ _))
  · rw [hW₀, hW] at hne
    exact (hX.exists_lastStageData_eq hL 𝔫 (𝔠.move V)
      (ℓ.pairReference P X 𝔫 K Kd R c₉ B₈ ε V (𝔠.move V)) B' F hi b).2 hne
  · obtain ⟨hc, hpair, -, hfar⟩ := hstage h𝔫 h𝔱 hZ.isRegularCentre hZ.coord_eq hβ hβy
      ((hpow hKc₁ hK₁ hy₀.le le_rfl).trans hsc₂)
      (fun i hi ↦ ((hlast₀ i hi).1).mono subset_rfl hβn.ge)
      (fun i hi ↦ ((hlast₀ i hi).2).mono subset_rfl (by rw [← hβn]; field_simp; exact le_rfl))
      hm hB (hBr.trans hrdy)
    refine ⟨_, _, ⟨fun w ↦ ?_, fun w ↦ ?_, ⟨by positivity, fun i hi ↦ ?_, fun i hi ↦ ?_,
      fun i hi b hb ↦ ?_⟩, (hrows m (by omega)).mono (hβC (le_max_right _ _))⟩, hfar⟩
    · rw [hlump, hAB]
      exact hact w fun b hb ↦ (hc b hb).1
    · rw [show (0 : hX.OrderCoordinates hL hG) = (0, 0) from rfl, hlump, hA0]
      exact hact w fun b hb ↦ (hc b hb).2
    · exact (hpair.isMoveOn_left i hi).mono subset_rfl (hpow hKc₁ hK₁ hy₀.le le_rfl)
    · exact (hpair.isMoveOn_right i hi).mono subset_rfl (hpow hKc₁ hK₁ hy₀.le le_rfl)
    · obtain ⟨Y, hY, e⟩ := hpair.step i hi b hb
      refine ⟨Y, hY.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)), e⟩
      linarith [le_max_left C₂ C₃]

end Pairs

end CoreLean.WilsonLoop
