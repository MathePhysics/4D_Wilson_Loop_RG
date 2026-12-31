module

public import CoreLean.WilsonLoop.Core.OldRegionStageAction
public import CoreLean.WilsonLoop.Core.WilsonLocalComplexData

/-!
# The data of a stage as a move by its field `B_j` — `prop:wilson-local-complex`, Step B

Let the fields of the stages below `j = h + m` of a small and old component vanish.  Then the
configuration `c^{(0)}_X` is `c^{(m)}_X`, and `eq:label-data` moves the data of the stage `m` at the
bonds of `𝖻(D_j)` by a field of the size of `g_jB_j`.  So the response of the action to `B_j` is
that of the configuration of one stage to its data (`Core/OldRegionStageAction.lean`).

## Main statements

* `CoreLean.WilsonLoop.exists_linearisedMove_eq`: the linearised move at a small form is a move by
  at most a multiple of its norm.
* `CoreLean.WilsonLoop.Label.IsSmallOld.pairLabelData_congr_forms`: the data of a stage do not
  depend on the forms of the lower stages.
* `CoreLean.WilsonLoop.HasSupportMovedMinimiser.exists_hasSpacedStageRows_pairLabelData`: the rows
  of Step 1 at vanishing coordinates.
* `CoreLean.WilsonLoop.HasSupportMovedMinimiser.exists_isStageMovePair_pairLabelData`: the data of
  the stage at `B_j` and at `0`.

## References

* Core, `prop:wilson-local-complex` (Step 1 and Step B, (B1)), `def:label-data`, `eq:label-data`,
  `prop:unit-linearising`, `lem:label-data-complex`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open AverageHolo Blocks Lattices RetainedVariational SequenceIndex _root_.CoreLean.GaugeGroup

variable {N : ℕ} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The linearised move is a small move** (Core, `eq:label-data`, `prop:unit-linearising`): at a
configuration near a trivial one on the blocks of the bonds of `𝖼'`, and a form `B` with
`‖CB‖ ≤ a_7`, `e^{i[CB - hD̃(CB)]}V = e^{iY}V` with `‖Y‖ ≤ 2(1 + 2L³C_ul)‖B‖`. -/
theorem exists_linearisedMove_eq {r : ℝ} {L m : ℕ} [NeZero m] [NeZero (L * m)]
    (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m) {cs : Finset (Fin 4 × Site m)}
    {V : Config N (L * m)}
    (hV : ∀ c ∈ cs, ∃ ρ < unitNearRadius r L, ∃ u A, IsNearTrivialWith L G V c ρ u A)
    {B : Form1 N (L * m)} (hB : ‖unitProj r L V cs B‖ ≤ unitFixedRadius r L) (σ : Fin 4)
    (w : Site (L * m)) :
    ∃ Y : Mat, ‖Y‖ ≤ 2 * (1 + 2 * L ^ 3 * unitConst r L) * ‖B‖ ∧
      linearisedMove r L cs V B σ w = expU (Complex.I • Y) * V σ w := by
  have hS := IsCoordinateSetting.of_near (r := r) (V := V) (cs := cs) (G := G) fun c hc ↦ by
    obtain ⟨ρ, hρ, u, A, h⟩ := hV c hc
    exact ⟨u, A, { h with blockNorm_le := h.blockNorm_le.trans hρ.le }⟩
  refine ⟨unitLinearising r L V cs (unitProj r L V cs B) σ w, ?_, rfl⟩
  have h₁ := hS.norm_unitProj_le hr hL hm B
  have h₂ := hS.norm_unitLinearising_sub_le_div_six hr hL hm hB
  have h₃ := norm_le_norm_add_norm_sub' (unitLinearising r L V cs (unitProj r L V cs B))
    (unitProj r L V cs B)
  refine ((norm_le_pi_norm _ w).trans (norm_le_pi_norm _ σ)).trans (h₃.trans ?_)
  have := norm_nonneg (unitProj r L V cs B)
  dsimp only at h₁ h₂
  linarith

/-- **The data of a stage do not depend on the forms of the lower stages** (Core, `def:label-data`):
the recursion goes down from the last stage. -/
theorem Label.IsSmallOld.pairLabelData_congr_forms [NeZero N] [CompactSpace G.carrier]
    {C : CubeSystem} {𝔫 : StageNumbers C G} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
    {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P X) (hL : 28 ≤ C.L)
    (Z : ℓ.RealCentre P X 𝔫.cubeTest.hG) (W : ComplexData N C.toScales)
    {A A' : Label.StageForms N C n P} {m : ℕ} (h : ∀ k hk, m ≤ k → A k hk = A' k hk) :
    hX.pairLabelData hL 𝔫 Z W A m = hX.pairLabelData hL 𝔫 Z W A' m := by
  obtain ⟨d, hd⟩ : ∃ d, d = n - m := ⟨_, rfl⟩
  induction d generalizing m with
  | zero => rw [hX.pairLabelData_of_not_lt hL 𝔫 Z (by omega),
      hX.pairLabelData_of_not_lt hL 𝔫 Z (by omega)]
  | succ d ih =>
    by_cases hm : P.oldOrder n + m < n
    · rw [hX.pairLabelData_of_lt hL 𝔫 Z hm, hX.pairLabelData_of_lt hL 𝔫 Z hm, h m hm le_rfl,
        pairLabelConfig, pairLabelConfig, ih (fun k hk hkm ↦ h k hk (by omega)) (by omega)]
    · rw [hX.pairLabelData_of_not_lt hL 𝔫 Z hm, hX.pairLabelData_of_not_lt hL 𝔫 Z hm]

/-- The rows of Step 1 with a larger number. -/
theorem Label.IsSmallOld.HasSpacedStageRows.mono [CompactSpace G.carrier] {C : CubeSystem}
    {𝔫 : StageNumbers C G} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
    {X : Finset (C.pi n ℓ.ord_le).Idx} {hX : ℓ.IsSmallOld P X} {hL : 28 ≤ C.L}
    {Z : ℓ.RealCentre P X 𝔫.cubeTest.hG} {m : ℕ} {W : ComplexData N C.toScales} {β β' : ℝ}
    (h : hX.HasSpacedStageRows hL 𝔫 Z m W β) (hβ : β ≤ β') :
    hX.HasSpacedStageRows hL 𝔫 Z m W β' where
  nonneg := h.nonneg.trans hβ
  isMoveOn i hi := (h.isMoveOn i hi).mono subset_rfl
    (mul_le_mul_of_nonneg_right hβ (C.spacing_pos n).le)
  near i hi b hb hn := by
    obtain ⟨Y, hY, e⟩ := h.near i hi b hb hn
    exact ⟨Y, hY.trans (mul_le_mul_of_nonneg_right hβ (C.spacing_pos i).le), e⟩

variable [NeZero N] [CompactSpace G.carrier] {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L}
  {hr : G.IsLogRadius r} {hG : G.LieInput} {Kd : BackgroundFieldNumbers}

/-- **At fields `B_k = 0` of the stages `k < j` the configuration `c^{(0)}_X` is that of the stage
`j = h + m`** (Core, `prop:wilson-local-complex`, Step 1 and Step B, (B1)): the setting is that of
`HasSupportMovedMinimiser.exists_pairLabelConfig_eq_succ`. -/
theorem HasSupportMovedMinimiser.exists_pairLabelConfig_zero_eq_of_forall_lt {eMc : ℕ}
    (hS : HasSupportMovedMinimiser K hr hG Kd) (hMc : L * K.R₂ * K.M₁ ≤ L ^ eMc) :
    ∃ Kc c₀ : ℝ, 1 ≤ Kc ∧ 0 < c₀ ∧ ∀ a : ℝ, 0 < a → 2 * a ≤ c₀ →
      ∃ c : ℝ, 0 < c ∧ ∀ {C : CubeSystem} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G},
      𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports →
      ∀ {n : ℕ} {ℓ : Label C n} {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
        {hX : ℓ.IsSmallOld P X} {Z : ℓ.RealCentre P X 𝔫.cubeTest.hG},
      hX.IsRegularCentre hL 𝔫 Kd (2 * a) Z → (∀ m hm, ‖Z.coord.toForms m hm‖ ≤ c₀) →
      ∀ {y : ℝ}, 0 < y → Kc ^ P.depth * y ≤ c → ∀ {W : ComplexData N C.toScales},
      (∀ i (hi : i ≤ C.k), G.IsMoveOn ((hX.stageLocalSeq hL 𝔫 P.depth).layerBonds i hi)
        (Z.data.toComplex i) y (W i)) →
      ∀ {B : ℓ.StageCoordinates P X 𝔫.cubeTest.hG},
      (∀ m hm, ‖B.toForms m hm - Z.coord.toForms m hm‖ ≤ y) →
      ∀ {m : ℕ}, P.oldOrder n + m ≤ n → (∀ k hk, k < m → B k hk = 0) →
      ∀ b ∈ bondsIn ((C.pi n ℓ.ord_le).unionSites X),
        hX.pairLabelConfig hL 𝔫 Z W B.toForms 0 b.1 b.2 =
          hX.pairLabelConfig hL 𝔫 Z W B.toForms m b.1 b.2 := by
  obtain ⟨Kc, c₀, hKc, hc₀, H⟩ := hS.exists_pairLabelConfig_eq_succ
  replace H := @H eMc hMc
  refine ⟨Kc, c₀, hKc, hc₀, fun a ha hac ↦ ?_⟩
  obtain ⟨c, hc, H⟩ := H a ha hac
  refine ⟨c, hc, ?_⟩
  intro C hL 𝔫 h𝔫 h𝔱 n ℓ P X hX Z hZ hZc y hy hyc W hW B hB m hm hBm b hb
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [ih (by omega) fun k hk hkm ↦ hBm k hk (by omega)]
    exact H h𝔫 h𝔱 hZ hZc hy hyc hW hB (by omega) (hBm m (by omega) (Nat.lt_succ_self m)) b hb

/-- **The rows of Step 1 at vanishing coordinates** (Core, `prop:wilson-local-complex`, Step 1):
there are `C₁ ≥ 1` and `ϱ`, depending on the numbers `K` and `Kd` only, and for `M_c ≥ ϱ` numbers
`K_⋄ ≥ 1`, `c₀ > 0` and for every `a > 0` with `2a ≤ c₀` a number `c_⋄ > 0`, chosen before the
lattice, the label and the fields, with the following property.  Let the data at the real centre
`Z`, with vanishing coordinates, be regular with the constant `2a` at every stage, and let `W` be
data of the last stage which are moves of those of `Z` by at most `β a_n`, and by at most `β a_i` at
the bonds of the layer `i` with an end in `Λ_X`, with `K_⋄^N β a_n ≤ c_⋄`.  Then the data of every
stage at `W` have the rows of Step 1 with the number `C₁ β`
(`Label.IsSmallOld.HasSpacedStageRows`). -/
theorem HasSupportMovedMinimiser.exists_hasSpacedStageRows_pairLabelData
    [ConnectedSpace G.carrier] (hS : HasSupportMovedMinimiser K hr hG Kd)
    (hK : K.IsMinimalOrbit hr hG) :
    ∃ C₁ ϱ : ℝ, 1 ≤ C₁ ∧ ∀ {eMc : ℕ}, L * K.R₂ * K.M₁ ≤ L ^ eMc → ϱ ≤ (L : ℝ) ^ eMc →
      ∃ Kc c₀ : ℝ, 1 ≤ Kc ∧ 0 < c₀ ∧ ∀ a : ℝ, 0 < a → 2 * a ≤ c₀ → ∃ c : ℝ, 0 < c ∧
      ∀ {C : CubeSystem} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G},
      𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports →
      ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
        {hX : ℓ.IsSmallOld P.toOperationParams X}
        {Z : ℓ.RealCentre P.toOperationParams X 𝔫.cubeTest.hG},
      hX.IsRegularCentre hL 𝔫 Kd (2 * a) Z → Z.coord = (fun _ _ ↦ 0) →
      ∀ {W : ComplexData N C.toScales} {β : ℝ}, 0 < β → Kc ^ P.depth * (β * C.spacing n) ≤ c →
      (∀ i (hi : i ≤ C.k), G.IsMoveOn ((hX.stageLocalSeq hL 𝔫 P.depth).layerBonds i hi)
        (Z.data.toComplex i) (β * C.spacing n) (W i)) →
      (∀ i (hi : i ≤ C.k), G.IsMoveOn ((hX.stageLocalSeq hL 𝔫 P.depth).layerBonds i hi ∩
          C.bondsMeeting i hi (ℓ.treatedBox P.toOperationParams X))
        (Z.data.toComplex i) (β * C.spacing i) (W i)) →
      ∀ m ≤ P.depth, hX.HasSpacedStageRows hL 𝔫 Z m (hX.pairLabelData hL 𝔫 Z W (fun _ _ ↦ 0) m)
        (C₁ * β) := by
  obtain ⟨C₂, ϱ, hC₂, hrow⟩ := hS.exists_pairLabelData_zero_eq hK
  refine ⟨C₂, ϱ, hC₂, fun {eMc} hMc hϱ ↦ ?_⟩
  obtain ⟨Kc₁, c₁, hKc₁, hc₁, hrow⟩ := hrow hMc hϱ
  obtain ⟨c₄, hc₄, hcent⟩ := Label.IsSmallOld.exists_pairLabelData_eq K hr hG
  have hCd' : 0 < Kd.Cd' := by linarith [Kd.one_add_four_mul_Cd_le, Kd.one_le_Cd]
  have ha₁v := K.a₁v_pos
  refine ⟨Kc₁, min c₁ (min c₄ (K.a₁v / Kd.Cd')), hKc₁, by positivity, fun a ha hac ↦ ?_⟩
  simp only [le_min_iff] at hac
  obtain ⟨hac₁, hac₄, hacK⟩ := hac
  rw [le_div_iff₀' hCd'] at hacK
  obtain ⟨c, hc, hrow⟩ := hrow a ha hac₁
  refine ⟨c, hc, ?_⟩
  intro C hL 𝔫 h𝔫 h𝔱 n ℓ P X hX Z hZ hZc W β hβ hβc hW hWΛ m hm
  have hdepth : P.oldOrder n + P.depth = n := Nat.sub_add_cancel hX.isActive.depth_lt.le
  have hsn := C.spacing_pos n
  have hZ0 : Z.coord.toForms = fun _ _ ↦ 0 := by
    rw [hZc]
    exact funext₂ fun _ _ ↦ map_zero (lieForm 𝔫.cubeTest.hG _)
  have hZn {c' : ℝ} (hc' : 0 ≤ c') (k hk) : ‖Z.coord.toForms k hk‖ ≤ c' := by
    rw [hZ0, norm_zero]; exact hc'
  -- the data of the centre
  have hreal : hX.pairLabelData hL 𝔫 Z Z.data.toComplex (fun _ _ ↦ 0) m =
      (hX.realLabelData hL 𝔫 Z.data Z.coord m).toComplex := by
    rw [← hZ0]
    exact (hcent 𝔫 h𝔫 hX hL (hS.isBackgroundCentre hMc h𝔫 (by positivity) hacK hZ)
      (fun m hm ↦ (hZ.isRegularData (m + 1) hm).mono hac₄) (hZn hc₄.le) m).1
  have hrow := hrow h𝔫 h𝔱 hZ hβ hβc (hZn (by positivity)) hW hWΛ m hm
  refine ⟨by positivity, fun i hi b hb ↦ ?_, fun i hi b hb hbn ↦ ?_⟩
  · obtain ⟨Y, hY, hYn, -, hYe⟩ := hrow i hi b hb
    have hsn := C.spacing_pos n
    refine ⟨Y, hY, hYn.trans_eq (mul_assoc _ _ _).symm, hreal ▸ hYe⟩
  · have hsi := C.spacing_pos i
    have h₁ := hX.isActive.oldOrder_lt_baseOrder
    have h₂ := hX.isActive.baseOrder_add_one_lt
    obtain hi₀ | hi₀ := lt_or_ge i (P.baseOrder C n)
    · -- below the order `n₀` the bond meets the box
      obtain ⟨Y, -, -, hYΛ, hYe⟩ := hrow i hi b hb
      refine ⟨Y, (hYΛ hi₀ (hbn.elim (fun h ↦ ?_) fun h ↦ h.2)).trans_eq
        (mul_assoc _ _ _).symm, hreal ▸ hYe⟩
      exact Scales.mem_bondsMeeting.2 (.inl (Label.oldNbhd_mono (Nat.zero_le _)
          (hX.oldNbhd_subset_oldNbhd le_rfl h₁ (by omega) (by norm_num) h)))
    · -- above it the data are those of the last stage
      have hb₇ := hbn.resolve_right fun h ↦ absurd h.1 (by omega)
      have hbW : b ∈ C.bondsMeeting i hi (ℓ.oldNbhd X (P.oldOrder n) 7) :=
        Scales.mem_bondsMeeting.2 (.inl hb₇)
      obtain ⟨hb', e₁⟩ := hX.pairLabelData_apply_of_mem_oldNbhd_seven hL 𝔫 Z W (fun _ _ ↦ 0)
        (by omega) hi (by omega) hb hbW
      have e₂ := (hX.pairLabelData_apply_of_mem_oldNbhd_seven hL 𝔫 Z Z.data.toComplex
        (fun _ _ ↦ 0) (by omega) hi (by omega) hb hbW).2
      obtain ⟨Y, -, hYn, hYe⟩ := hWΛ i hi b (mem_inter.2 ⟨hb', Scales.mem_bondsMeeting.2 (.inl
        (Label.oldNbhd_mono (Nat.zero_le _)
          (hX.oldNbhd_subset_oldNbhd le_rfl h₁ (by omega) (by norm_num) hb₇)))⟩)
      refine ⟨Y, hYn.trans ?_, by rw [e₁, ← hreal, e₂, hYe]⟩
      rw [mul_assoc]
      exact le_mul_of_one_le_left (by positivity) hC₂

/-- **The data of one stage at its field `B_j` and at `0`** (Core, `prop:wilson-local-complex`,
Step 1 and Step B, (B1)): there are `C₁ ≥ 1` and `ϱ`, depending on the numbers `K` and `Kd` only,
and for `M_c ≥ ϱ` numbers `K_⋄ ≥ 1`, `c₀ > 0` and for every `a > 0` with `2a ≤ c₀` a number
`c_⋄ > 0`, chosen before the lattice, the label and the fields, with the following property.  Let
the data at the real centre `Z`, with vanishing coordinates, be regular with the constant `2a` at
every stage, and let `W` be data of the last stage which are moves of those of `Z` by at most
`β a_n`, and by at most `β a_i` at the bonds of the layer `i` with an end in `Λ_X`; let `β a_n ≤ y`
and `K_⋄^N y ≤ c_⋄`.  Let `B` be real coordinates which vanish outside the stage `j = h + m`, at
most `y`.  Then on `X` the configurations `c^{(0)}_X` at `W` and the coordinates `B` and `0`
are the minimisers of the stage `m` at the data `D_B`, `D_0` of this stage, and

* `D_0` and `D_B` are moves of the data of the centre by at most `K_⋄^N y`, and
  `D_B = e^{iY}D_0` with `‖Y‖ ≤ C₁ ‖g_jB_j‖`;
* `D_0` has the rows of Step 1 with the number `C₁ β`;
* `D_B` and `D_0` differ only at bonds of `𝖻(D_j)`, which start at least `½σ` from `W_h^{∼2}`. -/
theorem HasSupportMovedMinimiser.exists_isStageMovePair_pairLabelData [ConnectedSpace G.carrier]
    (hS : HasSupportMovedMinimiser K hr hG Kd) (hK : K.IsMinimalOrbit hr hG) :
    ∃ C₁ ϱ : ℝ, 1 ≤ C₁ ∧ ∀ {eMc : ℕ}, L * K.R₂ * K.M₁ ≤ L ^ eMc → ϱ ≤ (L : ℝ) ^ eMc →
      ∃ Kc c₀ : ℝ, 1 ≤ Kc ∧ 0 < c₀ ∧ ∀ a : ℝ, 0 < a → 2 * a ≤ c₀ → ∃ c : ℝ, 0 < c ∧
      ∀ {C : CubeSystem} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G},
      𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports →
      ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
        {hX : ℓ.IsSmallOld P.toOperationParams X}
        {Z : ℓ.RealCentre P.toOperationParams X 𝔫.cubeTest.hG},
      hX.IsRegularCentre hL 𝔫 Kd (2 * a) Z → Z.coord = (fun _ _ ↦ 0) →
      ∀ {W : ComplexData N C.toScales} {β y : ℝ}, 0 < β → β * C.spacing n ≤ y →
      Kc ^ P.depth * y ≤ c →
      (∀ i (hi : i ≤ C.k), G.IsMoveOn ((hX.stageLocalSeq hL 𝔫 P.depth).layerBonds i hi)
        (Z.data.toComplex i) (β * C.spacing n) (W i)) →
      (∀ i (hi : i ≤ C.k), G.IsMoveOn ((hX.stageLocalSeq hL 𝔫 P.depth).layerBonds i hi ∩
          C.bondsMeeting i hi (ℓ.treatedBox P.toOperationParams X))
        (Z.data.toComplex i) (β * C.spacing i) (W i)) →
      ∀ {m : ℕ} (hm : P.oldOrder n + m < n)
        {B : ℓ.StageCoordinates P.toOperationParams X 𝔫.cubeTest.hG},
      (∀ k hk, k ≠ m → B k hk = 0) → ‖B.toForms m hm‖ ≤ y →
      (∀ b ∈ bondsIn ((C.pi n ℓ.ord_le).unionSites X),
        hX.pairLabelConfig hL 𝔫 Z W B.toForms 0 b.1 b.2 = hX.pairMinimiser hL 𝔫 Z m
            (hX.pairLabelData hL 𝔫 Z W B.toForms m) b.1 b.2 ∧
        hX.pairLabelConfig hL 𝔫 Z W (fun _ _ ↦ 0) 0 b.1 b.2 = hX.pairMinimiser hL 𝔫 Z m
            (hX.pairLabelData hL 𝔫 Z W (fun _ _ ↦ 0) m) b.1 b.2) ∧
      hX.IsStageMovePair hL 𝔫 Z m (hX.pairLabelData hL 𝔫 Z W (fun _ _ ↦ 0) m)
        (hX.pairLabelData hL 𝔫 Z W B.toForms m) (Kc ^ P.depth * y) (C₁ * ‖B.toForms m hm‖) ∧
      hX.HasSpacedStageRows hL 𝔫 Z m (hX.pairLabelData hL 𝔫 Z W (fun _ _ ↦ 0) m) (C₁ * β) ∧
      ∀ i (hi : i ≤ C.k), ∀ b ∈ (hX.stageLocalSeq hL 𝔫 m).layerBonds i hi,
        hX.pairLabelData hL 𝔫 Z W B.toForms m i b.1 b.2 ≠
          hX.pairLabelData hL 𝔫 Z W (fun _ _ ↦ 0) m i b.1 b.2 →
        i = P.oldOrder n + m ∧ ∀ w ∈ ℓ.oldNbhd X (P.oldOrder n) 2,
          C.M * C.R (P.oldOrder n + 1) * C.L ^ (P.oldOrder n + 1) ≤
            2 * dinf w ((C.cells i hi).centre b.2) := by
  obtain ⟨C₂, ϱ, hC₂, hrow⟩ := hS.exists_hasSpacedStageRows_pairLabelData hK
  obtain ⟨C₃, hC₃⟩ : ∃ C₃ : ℝ, C₃ = 2 * (1 + 2 * L ^ 3 * unitConst r L) := ⟨_, rfl⟩
  refine ⟨max C₂ C₃, ϱ, hC₂.trans (le_max_left _ _), fun {eMc} hMc hϱ ↦ ?_⟩
  obtain ⟨Kc₁, c₁, hKc₁, hc₁, hrow⟩ := hrow hMc hϱ
  obtain ⟨Kc₂, Cgm, c₂, hKc₂, -, hc₂, hmove⟩ := hS.exists_isMovedStage
  replace hmove := @hmove eMc hMc
  obtain ⟨Kc₃, c₃, hKc₃, hc₃, hconf⟩ := hS.exists_pairLabelConfig_zero_eq_of_forall_lt hMc
  refine ⟨max Kc₁ (max Kc₂ Kc₃), min c₁ (min c₂ c₃),
    hKc₁.trans (le_max_left _ _), by positivity, fun a ha hac ↦ ?_⟩
  simp only [le_min_iff] at hac
  obtain ⟨hac₁, hac₂, hac₃⟩ := hac
  obtain ⟨c₁', hc₁', hrow⟩ := hrow a ha hac₁
  obtain ⟨c₂', hc₂', hmove⟩ := hmove a ha hac₂
  obtain ⟨c₃', hc₃', hconf⟩ := hconf a ha hac₃
  refine ⟨min c₁' (min c₂' c₃'), by positivity, ?_⟩
  intro C hL 𝔫 h𝔫 h𝔱 n ℓ P X hX Z hZ hZc W β y hβ hβy hyc hW hWΛ m hm B hB hBy
  have hy : 0 < y := (mul_pos hβ (C.spacing_pos n)).trans_le hβy
  obtain ⟨Kc, hKc⟩ : ∃ Kc, Kc = max Kc₁ (max Kc₂ Kc₃) := ⟨_, rfl⟩
  rw [← hKc] at hyc ⊢
  have hK₁ : Kc₁ ≤ Kc := hKc ▸ le_max_left _ _
  have hK₂ : Kc₂ ≤ Kc := hKc ▸ (le_max_left _ _).trans (le_max_right _ _)
  have hK₃ : Kc₃ ≤ Kc := hKc ▸ (le_max_right _ _).trans (le_max_right _ _)
  simp only [le_min_iff] at hyc
  obtain ⟨hyc₁, hyc₂, hyc₃⟩ := hyc
  have hpow {K' : ℝ} (h1 : 1 ≤ K') (hK' : K' ≤ Kc) {k : ℕ} (hk : k ≤ P.depth) :
      K' ^ k * y ≤ Kc ^ P.depth * y :=
    mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (by linarith) hK' _).trans
      (pow_le_pow_right₀ (h1.trans hK') hk)) hy.le
  have hdepth : P.oldOrder n + P.depth = n := Nat.sub_add_cancel hX.isActive.depth_lt.le
  have h0 : Label.StageCoordinates.toForms (ℓ := ℓ) (P := P.toOperationParams) (X := X)
      (hG := 𝔫.cubeTest.hG) (fun _ _ ↦ 0) = fun _ _ ↦ 0 :=
    funext₂ fun _ _ ↦ map_zero (lieForm 𝔫.cubeTest.hG _)
  have hZ0 : Z.coord.toForms = fun _ _ ↦ 0 := by rw [hZc, h0]
  have hZn {c' : ℝ} (hc' : 0 ≤ c') (k hk) : ‖Z.coord.toForms k hk‖ ≤ c' := by
    rw [hZ0, norm_zero]; exact hc'
  have hB0 (k hk) (hkm : k ≠ m) : B.toForms k hk = 0 := by
    rw [Label.StageCoordinates.toForms, hB k hk hkm, map_zero]
  have hBn (k hk) : ‖B.toForms k hk - Z.coord.toForms k hk‖ ≤ y := by
    rw [hZ0, sub_zero]
    obtain rfl | hkm := eq_or_ne k m
    · exact hBy
    · rw [hB0 k hk hkm, norm_zero]
      exact hy.le
  have hWy (i) (hi : i ≤ C.k) := (hW i hi).mono subset_rfl hβy
  have hzn (k hk) : ‖(fun _ _ ↦ 0 : Label.StageForms N C n P.toOperationParams) k hk -
      Z.coord.toForms k hk‖ ≤ y := by
    rw [hZ0, sub_zero, norm_zero]
    exact hy.le
  -- the recursion at the two coordinates
  obtain ⟨hdefB, hmB⟩ := hmove h𝔫 hZ (hZn hc₂.le) hy ((hpow hKc₂ hK₂ le_rfl).trans hyc₂) hWy
    (A := B.toForms) (fun k hk μ x ↦ G.lie_subset_lieC (lieForm_apply_mem _ _ _)) hBn
  obtain ⟨-, hm0⟩ := hmove h𝔫 hZ (hZn hc₂.le) hy ((hpow hKc₂ hK₂ le_rfl).trans hyc₂) hWy
    (A := fun _ _ ↦ 0) (fun k hk μ x ↦ (G.lieCSubmodule hG).zero_mem) hzn
  have hsucc : hX.pairLabelData hL 𝔫 Z W B.toForms (m + 1) =
      hX.pairLabelData hL 𝔫 Z W (fun _ _ ↦ 0) (m + 1) :=
    hX.pairLabelData_congr_forms hL Z W fun k hk hkm ↦ hB0 k hk (by omega)
  have hrow := hrow h𝔫 h𝔱 hZ hZc hβ (((mul_le_mul_of_nonneg_left hβy (by positivity)).trans
    (hpow hKc₁ hK₁ le_rfl)).trans hyc₁) hW hWΛ m (by omega)
  -- a bond of a layer of the stage is one of `𝖻(D_j)`, or the data there do not depend on `B_j`
  have hfine (i) (hi : i ≤ C.k) (b) (hb : b ∈ (hX.stageLocalSeq hL 𝔫 m).layerBonds i hi) :
      (∃ e : i = P.oldOrder n + m, (b.1, b.2.cast (congrArg C.cellNum e)) ∈
        ℓ.stageFineBonds P.toOperationParams X (P.oldOrder n + m) hm) ∨
      hX.pairLabelData hL 𝔫 Z W B.toForms m i b.1 b.2 =
        hX.pairLabelData hL 𝔫 Z W (fun _ _ ↦ 0) m i b.1 b.2 := by
    refine or_iff_not_imp_left.2 fun h ↦ ?_
    rw [not_exists] at h
    rw [(hX.pairLabelData_apply_of_notMem hL Z W B.toForms hm hb h).2,
      (hX.pairLabelData_apply_of_notMem hL Z W (fun _ _ ↦ 0) hm hb h).2, hsucc]
  refine ⟨fun b hb ↦ ⟨?_, ?_⟩, ⟨by positivity, fun i hi ↦ ?_, fun i hi ↦ ?_, fun i hi b hb ↦ ?_⟩,
    hrow.mono (mul_le_mul_of_nonneg_right (le_max_left _ _) hβ.le), fun i hi b hb hne ↦ ?_⟩
  · exact hconf h𝔫 h𝔱 hZ (hZn hc₃.le) hy ((hpow hKc₃ hK₃ le_rfl).trans hyc₃) hWy hBn hm.le
      (fun k hk hkm ↦ hB k hk hkm.ne) b hb
  · rw [← h0]
    exact hconf h𝔫 h𝔱 hZ (hZn hc₃.le) hy ((hpow hKc₃ hK₃ le_rfl).trans hyc₃) hWy
      (by rw [h0]; exact hzn) hm.le (fun _ _ _ ↦ rfl) b hb
  · exact ((hm0 m (by omega)).isMoveOn i hi).mono subset_rfl (hpow hKc₂ hK₂ (Nat.sub_le _ _))
  · exact ((hmB m (by omega)).isMoveOn i hi).mono subset_rfl (hpow hKc₂ hK₂ (Nat.sub_le _ _))
  · obtain ⟨rfl, hbf⟩ | e := hfine i hi b hb
    · replace hbf : b ∈ ℓ.stageFineBonds P.toOperationParams X (P.oldOrder n + m) hm := hbf
      have h3 := C.three_le_cellNum_succ (hm.trans_le ℓ.ord_le)
      have : NeZero (C.cellNum (P.oldOrder n + m + 1)) := ⟨by omega⟩
      have : NeZero (C.L * C.cellNum (P.oldOrder n + m + 1)) := ⟨by
        have := C.L_pos; positivity⟩
      have hstep := hdefB.step m hm
      obtain ⟨Y, hY, hYe⟩ := exists_linearisedMove_eq 𝔫.cubeTest.hr C.odd_L (by omega) hstep.near
        hstep.norm_unitProj_lt.le b.1 (b.2.cast (ℓ.cellNum_eq_of_lt hm))
      refine ⟨Y, hY.trans ?_, ?_⟩
      · obtain rfl := h𝔫.L_eq
        obtain rfl := h𝔫.r_eq
        rw [← hC₃]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
      · rw [hX.pairLabelData_apply_of_mem hL 𝔫 Z hm hbf,
          hX.pairLabelData_apply_of_mem hL 𝔫 Z hm hbf, linearisedMove_zero, hYe,
          Label.IsSmallOld.pairLabelConfig, Label.IsSmallOld.pairLabelConfig, hsucc]
    · exact ⟨0, by rw [norm_zero]; positivity, by rw [e]; simp⟩
  · obtain ⟨rfl, hbf⟩ | e := hfine i hi b hb
    · exact ⟨rfl, fun w hw ↦ hX.le_two_mul_dinf_centre_of_mem_stageFineBonds hL
        (Nat.le_add_right _ _) hm hbf hw⟩
    · exact absurd e hne

end CoreLean.WilsonLoop
