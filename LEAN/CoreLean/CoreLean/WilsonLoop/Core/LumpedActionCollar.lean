module

public import CoreLean.WilsonLoop.Core.ChainFieldParameters
public import CoreLean.WilsonLoop.Core.CollarStageAction
public import CoreLean.WilsonLoop.Core.LumpedActionPair
public import CoreLean.WilsonLoop.Core.WilsonTailAtData
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Complex.CauchyEstimates
public import CoreLean.WilsonLoop.Lattice.ConfigMoveMove

/-!
# The lumped action in the outer collar of a component — `prop:wilson-local-complex`, Step B

Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, the proof of `prop:wilson-local-complex`, Step B.
The fields `x = (B', (g_jB_j)_j)` of a small and old component `X` change the data of the stages at
bonds with an end in `X^{∼-2}` only: the box `Λ_X` and the sets `D_j` lie there.  So the data at
`(𝔠, x)` and at `(𝔠, 0)` agree within `M R_n a_n` of the complement of `X`, and the action of the
plaquettes with `χ_in = 0` depends on `x` through the exponential `e^{-δMR_n}` only.

## Main statements

* `CoreLean.GaugeGroup.IsMoveOn.exists_eq_expU_mul`: the quotient of two moves of one configuration.
* `CoreLean.WilsonLoop.Label.IsSmallOld.mem_bondsMeeting_of_labelDataFamily_ne` and
  `CoreLean.WilsonLoop.Label.IsSmallOld.le_dinf_of_labelDataFamily_ne`: the bonds at which the data
  depend on `x`, and their distance from the complement of `X`.
* `CoreLean.WilsonLoop.HasSupportMovedMinimiser.exists_norm_lumpedAction_collar_sub_le`: the action
  of the collar at `(𝔠, x)` and `(𝔠, 0)`, and its derivative at `x = 0`.

## References

* Core, `prop:wilson-local-complex` (Step B), `lem:wilson-tail`(5), `def:label-data`,
  `def:reduced-regions`.
-/

@[expose] public section

open Finset Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks _root_.CoreLean.GaugeGroup

variable {N : ℕ} {G : GaugeGroup N}

/-- **The quotient of two moves of one configuration** (Core, `lem:product`): if `W₁` and `W₂` are
moves of `V` by at most `ε₁` and `ε₂` with `ε₁ + ε₂ ≤ 1/256`, then `W₂ = e^{iY}W₁` with
`‖Y‖ ≤ (5/4)(ε₁ + ε₂)`. -/
theorem _root_.CoreLean.GaugeGroup.IsMoveOn.exists_eq_expU_mul [NeZero N] {m : ℕ}
    {T : Finset (Fin 4 × Site m)} {V W₁ W₂ : Config N m} {ε₁ ε₂ : ℝ} (h₁ : G.IsMoveOn T V ε₁ W₁)
    (h₂ : G.IsMoveOn T V ε₂ W₂) (hε : ε₁ + ε₂ ≤ 1 / 256) {b : Fin 4 × Site m} (hb : b ∈ T) :
    ∃ Y : Matrix (Fin N) (Fin N) ℂ, ‖Y‖ ≤ 5 / 4 * (ε₁ + ε₂) ∧
      W₂ b.1 b.2 = expU (Complex.I • Y) * W₁ b.1 b.2 := by
  obtain ⟨Y₁, -, hY₁, e₁⟩ := h₁ b hb
  obtain ⟨Y₂, -, hY₂, e₂⟩ := h₂ b hb
  have hle : ‖Y₂‖ + ‖-Y₁‖ ≤ ε₁ + ε₂ := by rw [norm_neg]; linarith
  obtain ⟨e, hY⟩ := LatticeKappa.expU_mul_expU_of_add_le (hle.trans hε)
  refine ⟨_, hY.trans (by gcongr), ?_⟩
  rw [← e, e₁, e₂, smul_neg, ← expU_inv, mul_assoc, inv_mul_cancel_left]

namespace Label

/-! ### The bonds at which the data depend on the fields of the component -/

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
  {X : Finset (C.pi n ℓ.ord_le).Idx}

/-- **The bonds with an end in `X^{∼-2}`** of the layers `i ≤ n` start at a distance of at least
`M R_n a_n` from the complement of `X`. -/
theorem le_dinf_centre_of_mem_bondsMeeting_componentInterior_two {i : ℕ} (hi : i ≤ C.k)
    (hin : i ≤ n) {b : Fin 4 × Site (C.cellNum i)}
    (hb : b ∈ C.bondsMeeting i hi (ℓ.componentInterior X 2)) {y : Site C.size}
    (hy : y ∉ (C.pi n ℓ.ord_le).unionSites X) :
    C.M * C.R n * C.L ^ n ≤ dinf ((C.cells i hi).centre b.2) y := by
  have hd {x : Site C.size} (hx : x ∈ ℓ.componentInterior X 2) :
      2 * (C.M * C.R n * C.L ^ n) ≤ dinf x y :=
    (distGE_componentInterior X 2 x hx y (mem_compl.2 hy)).trans (Nat.sub_le _ _)
  rcases Scales.mem_bondsMeeting.1 hb with h | h
  · have := hd h
    omega
  · have h₁ := hd h
    have h₂ : dinf ((C.cells i hi).centre b.2) ((C.cells i hi).centre (b.2 + unit _ b.1)) ≤
        C.L ^ i := (C.cells i hi).dinf_centre_add_unit_le b.2 b.1
    have h₃ := dinf_triangle ((C.cells i hi).centre (b.2 + unit _ b.1))
      ((C.cells i hi).centre b.2) y
    rw [dinf_comm] at h₂
    have h₄ := C.two_mul_pow_le_M_mul_R_mul_pow n n
    have h₅ := Nat.pow_le_pow_right C.L_pos hin
    omega

namespace IsSmallOld

variable [NeZero N] [CompactSpace G.carrier] {hG : G.LieInput}

/-- **The data of the stages depend on the fields `(B', (g_jB_j)_j)` at the bonds with an end in
`X^{∼-2}` only** (Core, `def:label-data`, `def:reduced-regions`): the field `B'` lives on the bonds
which meet the box `Λ_X`, and the stage `j` changes the data on the bonds which meet `D_j`. -/
theorem mem_bondsMeeting_of_labelDataFamily_ne (hX : ℓ.IsSmallOld P X) (hL : 28 ≤ C.L)
    (𝔫 : StageNumbers C G) (Z : ℓ.RealCentre P X 𝔫.cubeTest.hG) (V : GField G (C.cellNum n))
    (V₀ : Config N (C.cellNum n) → ComplexData N C.toScales) (F : ComplexData N C.toScales) {m : ℕ}
    (hm : m ≤ P.depth) {i : ℕ} (hi : i ≤ C.k) {b : Fin 4 × Site (C.cellNum i)}
    (hb : b ∈ (hX.stageLocalSeq hL 𝔫 m).layerBonds i hi) {𝔠 : ℓ.OuterCoordinates P X hG}
    {x x' : hX.OrderCoordinates hL hG}
    (h : hX.labelDataFamily hL 𝔫 Z V V₀ F m (𝔠, x) i b.1 b.2 ≠
      hX.labelDataFamily hL 𝔫 Z V V₀ F m (𝔠, x') i b.1 b.2) :
    b ∈ C.bondsMeeting i hi (ℓ.componentInterior X 2) := by
  by_contra hbI
  have hbf (m') (hm' : P.oldOrder n + m' < n) (e : i = P.oldOrder n + m') :
      (b.1, b.2.cast (congrArg C.cellNum e)) ∉ ℓ.stageFineBonds P X (P.oldOrder n + m') hm' := by
    subst e
    exact fun hbf ↦ hbI (Scales.bondsMeeting_mono
      (hX.stageDomain_subset_componentInterior_two (Nat.le_add_right _ _) hm')
      (mem_stageFineBonds.1 hbf).1)
  have hlast (B : hX.BoxCoordinates hL hG) :
      hX.lastStageData hL 𝔫 (𝔠.move V) (V₀ (𝔠.move V)) B.toField F i b.1 b.2 =
        hX.lastStageData hL 𝔫 (𝔠.move V) (V₀ (𝔠.move V)) 0 F i b.1 b.2 := by
    by_contra hne
    have hbox := ((hX.exists_lastStageData_eq hL 𝔫 _ _ B F hi b).2 hne).1
    exact hbI (Scales.bondsMeeting_mono (sdiff_subset.trans
      hX.treatedBox_subset_componentInterior_two) ((hX.mem_boxBonds hL).1 hbox).2.1)
  refine h ?_
  rw [labelDataFamily, labelDataFamily,
    (hX.pairLabelData_apply_of_forall_notMem hL 𝔫 Z _ _ hm hi hb hbf).2,
    (hX.pairLabelData_apply_of_forall_notMem hL 𝔫 Z _ _ hm hi hb hbf).2]
  exact (hlast _).trans (hlast _).symm

/-- **The data at `(𝔠, x)` and at `(𝔠, x')` agree within `M R_n a_n` of the complement of `X`**
(Core, `prop:wilson-local-complex`, Step B), at every stage. -/
theorem le_dinf_of_labelDataFamily_ne (hX : ℓ.IsSmallOld P X) (hL : 28 ≤ C.L)
    (𝔫 : StageNumbers C G) (Z : ℓ.RealCentre P X 𝔫.cubeTest.hG) (V : GField G (C.cellNum n))
    (V₀ : Config N (C.cellNum n) → ComplexData N C.toScales) (F : ComplexData N C.toScales) {m : ℕ}
    (hm : m ≤ P.depth) {i : ℕ} (hi : i ≤ C.k) {b : Fin 4 × Site (C.cellNum i)}
    (hb : b ∈ (hX.stageLocalSeq hL 𝔫 m).layerBonds i hi) {𝔠 : ℓ.OuterCoordinates P X hG}
    {x x' : hX.OrderCoordinates hL hG}
    (h : hX.labelDataFamily hL 𝔫 Z V V₀ F m (𝔠, x) i b.1 b.2 ≠
      hX.labelDataFamily hL 𝔫 Z V V₀ F m (𝔠, x') i b.1 b.2) {y : Site C.size}
    (hy : y ∉ (C.pi n ℓ.ord_le).unionSites X) :
    C.M * C.R n * C.L ^ n ≤ dinf ((C.cells i hi).centre b.2) y :=
  le_dinf_centre_of_mem_bondsMeeting_componentInterior_two hi
    (DomainSeq.le_of_mem_layerBonds (DomainSeq.localisedSeq_Ω_of_lt (Nat.lt_succ_self n)) hb)
    (hX.mem_bondsMeeting_of_labelDataFamily_ne hL 𝔫 Z V V₀ F hm hi hb h) hy

end IsSmallOld

end Label

/-! ### The action of the collar -/

variable [NeZero N] [CompactSpace G.carrier] [ConnectedSpace G.carrier] {r : ℝ} {L : ℕ}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}
  {Kd : BackgroundFieldNumbers}

/-- **The lumped action in the outer collar depends little on the fields of the component** (Core,
`prop:wilson-local-complex`, Step B, and the complex analogue of `lem:wilson-tail`(5)).  There are
`C₀ ≥ 0`, `δ > 0` and `ϱ`, depending on the numbers `K` and `Kd` only, for `M_c ≥ ϱ` and the numbers
of `prop:box-pair` there are `K_⋄ ≥ 1` and `a₀ > 0`, and for every `0 < a ≤ a₀` a number `c_⋄ > 0`,
chosen before the lattice, the label and the fields, with the following property.  Let `Z` be the
real centre of the pair at vanishing fields, with `C₂₄M⁷ε ≤ c_⋄`, and `0 < r_⋄ ≤ ε` with
`K_⋄^{N+1}(1 + C₂₄M⁷)r_⋄ ≤ c_⋄`.  Let `|ζ| ≤ w₀` be a weight on the plaquettes of `X` which vanishes
at those with `χ_in = 1`.  Then for `‖𝔠‖_∞ < r_⋄`

* the lumped actions with the weight `ζ` at `(𝔠, x)`, `‖x‖_∞ < r_⋄`, and at `(𝔠, 0)` differ by at
  most `C₀w₀K_⋄^{N+1}(1 + C₂₄M⁷)r_⋄(LMR_n)⁴e^{-δMR_n}`;
* the derivative of `x ↦ A(ζ, c^{(0)}_X(𝔠, x))` at `0` is at most
  `C₀w₀K_⋄^{N+1}(1 + C₂₄M⁷)(LMR_n)⁴e^{-δMR_n}`. -/
theorem HasSupportMovedMinimiser.exists_norm_lumpedAction_collar_sub_le
    (hS : HasSupportMovedMinimiser K hr hG Kd) (hK : K.IsMinimalOrbit hr hG) :
    ∃ C₀ δ ϱ : ℝ, 0 ≤ C₀ ∧ 0 < δ ∧ ∀ {eMc : ℕ}, L * K.R₂ * K.M₁ ≤ L ^ eMc → ϱ ≤ (L : ℝ) ^ eMc →
      ∀ {c₉ B₈ c₁₀ c₁₄ C₂₄ : ℝ}, 0 < c₁₄ → 1 ≤ C₂₄ →
      K.IsBoxPairConstants hr hG Kd eMc c₉ B₈ c₁₀ c₁₄ C₂₄ →
      ∃ Kc a₀ : ℝ, 1 ≤ Kc ∧ 0 < a₀ ∧ ∀ a : ℝ, 0 < a → a ≤ a₀ → ∃ c : ℝ, 0 < c ∧
      ∀ {C : CubeSystem} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G},
      𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports →
      ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
        {hX : ℓ.IsSmallOld P.toOperationParams X} {R : SignedPerm (Fin 4)} {ε rd : ℝ}
        {V : GField G (C.cellNum n)} {F : ComplexData N C.toScales}
        {Z : ℓ.RealCentre P.toOperationParams X 𝔫.cubeTest.hG},
      hX.IsPairCentre hL 𝔫 K Kd R c₉ B₈ c₁₀ ε (2 * a) V F Z → 0 < rd → rd ≤ ε →
      C₂₄ * (C.M : ℝ) ^ 7 * ε ≤ c →
      Kc ^ (P.depth + 1) * ((1 + C₂₄ * (C.M : ℝ) ^ 7) * rd) ≤ c →
      ∀ {𝔠 : ℓ.OuterCoordinates P.toOperationParams X hG}, ‖𝔠‖ < rd →
      ∀ {ζ : Site C.size × Fin 4 × Fin 4 → ℝ} {w₀ : ℝ}, 0 ≤ w₀ →
      (∀ p ∈ plaquettesIn ((C.pi n ℓ.ord_le).unionSites X), |ζ p| ≤ w₀) →
      (∀ p ∈ plaquettesIn ((C.pi n ℓ.ord_le).unionSites X), ζ p ≠ 0 →
        ℓ.wilsonInnerWeight X p = 0) →
      (∀ {x : hX.OrderCoordinates hL hG}, ‖x‖ < rd →
        ‖hX.lumpedAction hL 𝔫 Z V (ℓ.pairReference P X 𝔫 K Kd R c₉ B₈ ε V) F ζ (𝔠, x) -
            hX.lumpedAction hL 𝔫 Z V (ℓ.pairReference P X 𝔫 K Kd R c₉ B₈ ε V) F ζ (𝔠, 0)‖ ≤
          C₀ * w₀ * (Kc ^ (P.depth + 1) * ((1 + C₂₄ * (C.M : ℝ) ^ 7) * rd)) *
            (C.L * C.M * C.R n) ^ 4 * Real.exp (-(δ * (C.M * C.R n)))) ∧
      ‖fderiv ℂ (fun x ↦ hX.lumpedAction hL 𝔫 Z V (ℓ.pairReference P X 𝔫 K Kd R c₉ B₈ ε V) F ζ
          (𝔠, x)) 0‖ ≤
        C₀ * w₀ * (Kc ^ (P.depth + 1) * (1 + C₂₄ * (C.M : ℝ) ^ 7)) *
          (C.L * C.M * C.R n) ^ 4 * Real.exp (-(δ * (C.M * C.R n))) := by
  obtain ⟨C₁, δ, ϱ, c₀, hC₁, hδ, hc₀, H⟩ := hS.exists_norm_action_collar_sub_le hK
  refine ⟨C₁ * (5 / 2), δ, ϱ, by positivity, hδ, ?_⟩
  intro eMc hMc hϱ c₉ B₈ c₁₀ c₁₄ C₂₄ hc₁₄ hC₂₄ hbox
  obtain ⟨Kc₁, Cgm, c₁, hKc₁, -, hc₁, hstage⟩ := hS.exists_isMovedStage hMc
  obtain ⟨Kc₂, c₂, hKc₂, hc₂, hana⟩ := hS.exists_analyticOnNhd_lumpedAction hK hMc hc₁₄ hC₂₄ hbox
  obtain ⟨c₃, hc₃, hlast⟩ := hbox.exists_isMoveOn_of_isPairCentre hc₁₄ hC₂₄
  obtain ⟨Kc, hKc⟩ : ∃ Kc, Kc = max 32 (max Kc₁ Kc₂) := ⟨_, rfl⟩
  have h32 : (32 : ℝ) ≤ Kc := hKc ▸ le_max_left _ _
  have hK₁ : Kc₁ ≤ Kc := hKc ▸ (le_max_left _ _).trans (le_max_right _ _)
  have hK₂ : Kc₂ ≤ Kc := hKc ▸ (le_max_right _ _).trans (le_max_right _ _)
  have hKc₀ : 0 ≤ Kc := by linarith
  refine ⟨Kc, min (c₀ / 2) (min (c₁ / 2) (c₂ / 2)), by linarith, by positivity, fun a ha haa ↦ ?_⟩
  simp only [le_min_iff] at haa
  obtain ⟨haa₀, haa₁, haa₂⟩ := haa
  obtain ⟨d₁, hd₁, hstage⟩ := hstage a ha (by linarith)
  obtain ⟨d₂, hd₂, hana⟩ := hana a ha (by linarith)
  refine ⟨min (min d₁ d₂) (min c₃ (min (2 * a / 9) (min (2 / 5 * c₀) (1 / 512)))),
    by positivity, ?_⟩
  intro C hL 𝔫 h𝔫 h𝔱 n ℓ P X hX R ε rd V F Z hZ hrd hrdε hM₇ hsm 𝔠 h𝔠 ζ w₀ hw₀ hζ hζc
  simp only [le_min_iff] at hM₇ hsm
  obtain ⟨⟨-, hM₂⟩, hM₃, -⟩ := hM₇
  obtain ⟨⟨hsm₁, hsm₂⟩, -, hsma, hsm₀, hsm₅⟩ := hsm
  have hx₁ : 0 ≤ C₂₄ * (C.M : ℝ) ^ 7 := by positivity
  obtain ⟨s, hs⟩ : ∃ s, s = Kc ^ (P.depth + 1) * ((1 + C₂₄ * (C.M : ℝ) ^ 7) * rd) := ⟨_, rfl⟩
  rw [← hs] at hsm₁ hsma hsm₀ hsm₅
  have hs₀ : 0 < s := by rw [hs]; positivity
  -- the size `y` of the moves of the data of the last stage
  obtain ⟨y, hy⟩ : ∃ y, y = 32 * (1 + C₂₄ * (C.M : ℝ) ^ 7) * rd := ⟨_, rfl⟩
  have hy₀ : 0 < y := by rw [hy]; positivity
  have hrdy : rd ≤ y := by rw [hy]; nlinarith [mul_nonneg hx₁ hrd.le]
  have hys : Kc₁ ^ P.depth * y ≤ s := by
    calc Kc₁ ^ P.depth * y ≤ Kc ^ P.depth * y := by gcongr
      _ = Kc ^ P.depth * 32 * ((1 + C₂₄ * (C.M : ℝ) ^ 7) * rd) := by rw [hy]; ring
      _ ≤ s := by
        rw [hs, pow_succ]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h32 (by positivity))
          (by positivity)
  -- the data at `(𝔠, x)` are moves of those of the centre
  have hmove {x : hX.OrderCoordinates hL hG} (hx : ‖x‖ < rd) (i) (hi : i ≤ C.k) :
      G.IsMoveOn ((hX.stageLocalSeq hL 𝔫 0).layerBonds i hi)
        ((hX.realLabelData hL 𝔫 Z.data Z.coord 0).toComplex i) s
        (hX.labelDataFamily hL 𝔫 Z V (ℓ.pairReference P X 𝔫 K Kd R c₉ B₈ ε V) F 0 (𝔠, x) i) := by
    have hZc (m hm) : Z.coord.toForms m hm = 0 := by
      simp only [hZ.coord_eq, Label.StageCoordinates.toForms, map_zero]
    have h := (hstage h𝔫 hZ.isRegularCentre (fun m hm ↦ by rw [hZc, norm_zero]; exact hc₁.le) hy₀
      (hys.trans hsm₁) (A := x.2.toForms) (fun i hi ↦ hy ▸ (hlast h𝔫 h𝔱 hZ hM₃ hrd hrdε h𝔠.le).1
        ((norm_fst_le x).trans hx.le) i hi) (fun m hm μ z ↦ ?_) fun m hm ↦ ?_).2 0 (Nat.zero_le _)
    · exact (h.isMoveOn i hi).mono subset_rfl hys
    · exact extendLieC_mem_lieC _ _
    · rw [hZc, sub_zero]
      exact ((x.2.norm_toForms_le m hm).trans (norm_snd_le x)).trans (hx.le.trans hrdy)
  have hzero : ‖(0 : hX.OrderCoordinates hL hG)‖ < rd := by rwa [norm_zero]
  have key {x : hX.OrderCoordinates hL hG} (hx : ‖x‖ < rd) :
      ‖hX.lumpedAction hL 𝔫 Z V (ℓ.pairReference P X 𝔫 K Kd R c₉ B₈ ε V) F ζ (𝔠, x) -
          hX.lumpedAction hL 𝔫 Z V (ℓ.pairReference P X 𝔫 K Kd R c₉ B₈ ε V) F ζ (𝔠, 0)‖ ≤
        C₁ * (5 / 2) * w₀ * s * (C.L * C.M * C.R n) ^ 4 * Real.exp (-(δ * (C.M * C.R n))) :=
    (H hMc hϱ h𝔫 h𝔱 (by positivity) (by linarith) hZ.isRegularCentre (Nat.zero_le _) hs₀.le
      (by linarith) (κ := 5 / 4 * (s + s)) ⟨by positivity, hmove hzero, hmove hx, fun i hi b hb ↦
        (hmove hzero i hi).exists_eq_expU_mul (hmove hx i hi) (by linarith) hb⟩ (by linarith)
      (fun i hi b hb hne y hyX ↦ hX.le_dinf_of_labelDataFamily_ne hL 𝔫 Z V _ F (Nat.zero_le _) hi hb
        hne hyX) hw₀ hζ hζc).trans_eq (by ring)
  refine ⟨fun hx ↦ hs ▸ key hx, ?_⟩
  have hd (x) (hx : x ∈ ball (0 : hX.OrderCoordinates hL hG) rd) : DifferentiableAt ℂ (fun x ↦
      hX.lumpedAction hL 𝔫 Z V (ℓ.pairReference P X 𝔫 K Kd R c₉ B₈ ε V) F ζ (𝔠, x)) x :=
    (hana hL h𝔫 h𝔱 hX hrd hrdε hZ.pow_sixteen hZ.pow_five hM₂ (le_trans (by gcongr) hsm₂)
      hZ.plaqSmallOn hZ.data_eq hZ.coord_eq hZ.isRegularCentre ζ (𝔠, x)
      ⟨mem_ball_zero_iff.2 h𝔠, hx⟩).differentiableAt.comp x
        ((differentiableAt_const 𝔠).prodMk differentiableAt_id)
  rw [← fderiv_sub_const (hX.lumpedAction (hG := hG) hL 𝔫 Z V
    (ℓ.pairReference P X 𝔫 K Kd R c₉ B₈ ε V) F ζ (𝔠, 0))]
  refine (norm_fderiv_le_of_forall_mem_ball_norm_le hrd
    (fun x hx ↦ ((hd x hx).sub_const _).differentiableWithinAt)
    fun x hx ↦ key (mem_ball_zero_iff.1 hx)).trans_eq ?_
  rw [hs]
  field_simp

end CoreLean.WilsonLoop
