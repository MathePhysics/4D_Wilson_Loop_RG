module

public import CoreLean.WilsonLoop.Core.ChainSecondMove
public import CoreLean.WilsonLoop.Core.StepLayerIncrement
public import CoreLean.WilsonLoop.Core.TrivialisedField
public import CoreLean.WilsonLoop.Core.TwoMovesCurl

/-!
# The frame of the pair of the second configuration

Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), `lem:second-pair-frame`: the gauge transformation
`ṽ`, which is `v_X` in the box `Λ_X` of each component `X ⊆ Y₂` and `1` elsewhere; the gauge field
`U'`, which is `e^{ia₀(1 - θ_♭)A_X}` on the bonds of a box and `U^ṽ` on the others; and the form
`𝔞''` with `W₂^ṽ = e^{ia₀𝔞''}U'` for the second configuration `W₂ = e^{ia₀𝔶₂}e^{ia₀𝐒₀}U`.

**The bonds at the boundary of a box.**  There `ṽ` jumps from `v_X` to `1`, so that `U^ṽ` is not
small.  These bonds are not bonds of a box, and `U' = U^ṽ` on them.  The Core takes
`e^{ia₀(1 - θ_♭)A_X}` at the bonds of the box with an end within `10M_c a_h` of `𝒲₂` only, and `U^ṽ`
on the others.  The two prescriptions agree, since `θ_♭ = 0` farther from `𝒲₂`; and a bond of `Y₂`
with an end within `10M_c a_h` of `𝒲₂` is a bond of a box, since the boxes contain the sites within
`12M_c a_h` of `𝒲₂` (`AreSmallOld.exists_mem_bondsIn_treatedBox`,
`AreSmallOld.secondFrameField_eq`).

**The units.**  The form `A` of the boxes is bounded in the unit `a_n`.  The bounds of `U'` are in
the unit `a(x)` of the old sequence, which is `a_h` near `𝒲₂`, as in the Core.  They do not depend
on the flow of the second link: the hypotheses are those of `prop:second-configuration` on the
reference field, (a) and (b).

## Main definitions

* `Label.secondFrameGauge`: `ṽ`.
* `Label.secondBoxForm`: the form `A` of the boxes, zero elsewhere.
* `Label.secondFrameField`: `U'`.
* `Label.secondFrameForm`: `𝔞''`.

## Main statements

* `Label.AreSmallOld.secondFrameField_eq`: `U'` as in the Core;
  `Label.AreSmallOld.secondFrameField_eq_one`: it is trivial next to `𝒲₂`.
* `Label.AreSmallOld.gauge_eq_expMul_secondFrameForm`: `W₂^ṽ = e^{ia₀𝔞''}U'` on the bonds of
  `Y₂ ∖ 𝒲₂`.
* `Label.AreSmallOld.hs_plaq_secondFrameField_sub_one_le`,
  `Label.AreSmallOld.norm_current_secondFrameField_le`: the plaquettes and the current of `U'` in
  the domains `Ω_j` of the old sequence; with the unit of a site,
  `Label.AreSmallOld.hs_plaq_secondFrameField_sub_one_le_spacingAt` and
  `Label.AreSmallOld.norm_current_secondFrameField_le_spacingAt`.

## References

* Core, `lem:second-pair-frame`, (i) and (ii), and `prop:second-configuration`, (a) and (b).
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks CubeGrid LatticeKappa SmallFieldBlocks

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {Y : Finset (C.pi n ℓ.ord_le).Idx}
  {v : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {A : Form1 N C.size} {θ : Site C.size → ℝ}

namespace Label

variable (ℓ P 𝒳) in
open Classical in
/-- **The gauge transformation `ṽ`** (Core, `prop:third-pair` and `lem:second-pair-frame`): `v` in
the boxes of the components in the domain `Y`, and `1` elsewhere. -/
def secondFrameGauge (Y : Finset (C.pi n ℓ.ord_le).Idx) (v : Site C.size → GLN)
    (x : Site C.size) : GLN :=
  if ∃ X ∈ 𝒳, X ⊆ Y ∧ x ∈ ℓ.treatedBox P.toOperationParams X then v x else 1

variable (ℓ P 𝒳) in
open Classical in
/-- **The form `A` of the boxes** (Core, `prop:second-configuration`(b)), on the bonds of the boxes
of the components in the domain `Y`, and zero on the other bonds. -/
def secondBoxForm (Y : Finset (C.pi n ℓ.ord_le).Idx) (A : Form1 N C.size) : Form1 N C.size :=
  fun μ x ↦
    if ∃ X ∈ 𝒳, X ⊆ Y ∧ (μ, x) ∈ bondsIn (ℓ.treatedBox P.toOperationParams X) then A μ x else 0

theorem secondFrameGauge_of_mem {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ 𝒳) (hXY : X ⊆ Y)
    {x : Site C.size} (hx : x ∈ ℓ.treatedBox P.toOperationParams X) :
    ℓ.secondFrameGauge P 𝒳 Y v x = v x :=
  ite_eq_left ⟨X, hX, hXY, hx⟩

/-- `ṽ = 1` outside the boxes. -/
theorem secondFrameGauge_eq_one {x : Site C.size}
    (hx : ∀ X ∈ 𝒳, X ⊆ Y → x ∉ ℓ.treatedBox P.toOperationParams X) :
    ℓ.secondFrameGauge P 𝒳 Y v x = 1 :=
  ite_eq_right fun ⟨X, hX, hXY, h⟩ ↦ hx X hX hXY h

theorem secondBoxForm_of_mem {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ 𝒳) (hXY : X ⊆ Y)
    {b : Fin 4 × Site C.size} (hb : b ∈ bondsIn (ℓ.treatedBox P.toOperationParams X)) :
    ℓ.secondBoxForm P 𝒳 Y A b.1 b.2 = A b.1 b.2 :=
  ite_eq_left ⟨X, hX, hXY, hb⟩

/-- `ṽ` has its values in `G`. -/
theorem secondFrameGauge_mem {G : GaugeGroup N} (hv : ∀ x, v x ∈ G.carrier) (x : Site C.size) :
    ℓ.secondFrameGauge P 𝒳 Y v x ∈ G.carrier := by
  unfold secondFrameGauge
  split_ifs
  exacts [hv x, one_mem _]

variable (ℓ P 𝒳) in
/-- **The gauge field `U'` of the frame** (Core, `lem:second-pair-frame`), for the function
`θ = θ_♭`: `e^{ia₀(1 - θ)A}` on the bonds of the boxes, and `U^ṽ` on the others
(`secondFrameField_of_mem`, `AreSmallOld.secondFrameField_eq`). -/
def secondFrameField (Y : Finset (C.pi n ℓ.ord_le).Idx) (θ : Site C.size → ℝ)
    (v : Site C.size → GLN) (A : Form1 N C.size) (U : Config N C.size) : Config N C.size :=
  trivialisedField C.toScales θ (ℓ.secondBoxForm P 𝒳 Y A) (U.gauge (ℓ.secondFrameGauge P 𝒳 Y v))

variable (ℓ P 𝒳) in
/-- **The form `𝔞''` of the frame** (Core, `lem:second-pair-frame`), for the field `y = 𝔶₂` of the
second link and the form `S₀ = 𝐒₀` of the base:
`e^{ia₀𝔞''} = e^{ia₀Ad_ṽ𝔶₂}e^{ia₀Ad_ṽ𝐒₀}e^{ia₀θ_♭A}`, with `A = 0` outside the boxes. -/
def secondFrameForm (Y : Finset (C.pi n ℓ.ord_le).Idx) (θ : Site C.size → ℝ) (v : Site C.size → GLN)
    (y S₀ A : Form1 N C.size) : Form1 N C.size :=
  frameForm C.toScales (ℓ.secondFrameGauge P 𝒳 Y v) y S₀
    (scaleForm (fun z ↦ (θ z : ℂ)) (ℓ.secondBoxForm P 𝒳 Y A))

namespace IsSecondBoxes

variable {G : GaugeGroup N} {β t : ℝ} {U : Config N C.size}
  {h₀ : Finset (C.pi n ℓ.ord_le).Idx → GaugeTransform G.carrier (C.cellNum n)}

/-- `ṽ` and the form of the boxes are a gauge as in the hypothesis (b) in every box. -/
theorem isBoxFrame_secondFrameGauge (hv : ℓ.IsSecondBoxes P 𝒳 Y β t U h₀ v A)
    {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ 𝒳) (hXY : X ⊆ Y) :
    IsBoxFrame C.toScales G n β t (ℓ.treatedBox P.toOperationParams X) U
      (ℓ.secondFrameGauge P 𝒳 Y v) (ℓ.secondBoxForm P 𝒳 Y A) :=
  (hv.isBoxFrame X hX hXY).congr (fun _ hx ↦ secondFrameGauge_of_mem hX hXY hx)
    fun _ hb ↦ secondBoxForm_of_mem hX hXY hb

/-- The form of the boxes has its values in `𝔤`. -/
theorem secondBoxForm_mem (hv : ℓ.IsSecondBoxes P 𝒳 Y β t U h₀ v A) (μ : Fin 4) (x : Site C.size) :
    ℓ.secondBoxForm P 𝒳 Y A μ x ∈ G.lie := by
  unfold secondBoxForm
  split_ifs with h
  · obtain ⟨X, hX, hXY, hb⟩ := h
    exact (hv.isBoxFrame X hX hXY).form_mem (μ, x) hb
  · exact G.zero_mem_lie

/-- `a_n‖A‖ ≤ t` on all the bonds. -/
theorem spacing_mul_norm_secondBoxForm_le (hv : ℓ.IsSecondBoxes P 𝒳 Y β t U h₀ v A) (ht : 0 ≤ t)
    (μ : Fin 4) (x : Site C.size) : C.spacing n * ‖ℓ.secondBoxForm P 𝒳 Y A μ x‖ ≤ t := by
  unfold secondBoxForm
  split_ifs with h
  · obtain ⟨X, hX, hXY, hb⟩ := h
    exact (hv.isBoxFrame X hX hXY).norm_le (μ, x) hb
  · simpa

/-- `U'` is a gauge field. -/
theorem isGField_secondFrameField (hv : ℓ.IsSecondBoxes P 𝒳 Y β t U h₀ v A) (hU : IsGField G U)
    (θ : Site C.size → ℝ) : IsGField G (ℓ.secondFrameField P 𝒳 Y θ v A U) :=
  isGField_trivialisedField (Config.gauge_mem hU (secondFrameGauge_mem hv.gauge_mem))
    hv.secondBoxForm_mem

/-- **`U' = e^{ia₀(1 - θ_♭)A}` on the bonds of the boxes.** -/
theorem secondFrameField_of_mem (hv : ℓ.IsSecondBoxes P 𝒳 Y β t U h₀ v A)
    {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ 𝒳) (hXY : X ⊆ Y) {b : Fin 4 × Site C.size}
    (hb : b ∈ bondsIn (ℓ.treatedBox P.toOperationParams X)) :
    ℓ.secondFrameField P 𝒳 Y θ v A U b.1 b.2 =
      expU ((Complex.I * (C.spacing 0 : ℂ)) • ((1 - θ b.2 : ℝ) : ℂ) • A b.1 b.2) := by
  refine ((hv.isBoxFrame_secondFrameGauge hX hXY).eqOnBondsIn_trivialisedField θ b hb).trans ?_
  rw [expMul, scaleForm_apply, secondBoxForm_of_mem hX hXY hb, Pi.one_apply, Pi.one_apply, mul_one]

end IsSecondBoxes

/-- **`U' = U^ṽ`** on the bonds whose first end is farther than the outer radius of `θ_♭` from
`𝒲₂`. -/
theorem secondFrameField_of_notMem {h r₀ r₁ : ℕ} {W : Finset (Site C.size)}
    (hθ : IsSiteCutoff C.toScales h r₀ r₁ W θ) {x : Site C.size} (hx : x ∉ siteNbhd W r₁)
    (μ : Fin 4) (U : Config N C.size) :
    ℓ.secondFrameField P 𝒳 Y θ v A U μ x = U.gauge (ℓ.secondFrameGauge P 𝒳 Y v) μ x :=
  trivialisedField_of_eq_zero (by rw [scaleForm_apply, hθ.eq_zero x hx]; simp)

namespace AreSmallOld

variable {G : GaugeGroup N} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L}
  {𝔟 : BoundaryParams C G} {β t tΛ : ℝ} {r₀ r₁ : ℕ} {V : GField G C.size}
  {h₀ : Finset (C.pi n ℓ.ord_le).Idx → GaugeTransform G.carrier (C.cellNum n)}

/-- The setting of the second link. -/
local notation "𝔖₂" => secondSetting h𝒳 𝔟 hL (CubeGrid.unionSites (C.pi n ℓ.ord_le) Y)

/-! ### The bonds near the hole -/

/-- **The function `θ_♭` exists** (Core, `lem:second-pair-frame`), with the radii `9M_c a_h` and
`10M_c a_h` around `𝒲₂`. -/
theorem exists_isSiteCutoff_chainNbhd (hL : 28 ≤ C.L) {eMc : ℕ} (heMc : 1 ≤ eMc) :
    ∃ θ, IsSiteCutoff C.toScales (P.oldOrder n) (9 * C.L ^ eMc * C.L ^ P.oldOrder n)
      (10 * C.L ^ eMc * C.L ^ P.oldOrder n) (ℓ.chainNbhd P.toOperationParams 𝒳 2) θ := by
  refine exists_isSiteCutoff _ _ _ ?_
  have h := Nat.mul_le_mul_right (C.L ^ P.oldOrder n)
    ((by omega : 4 ≤ C.L).trans (Nat.le_self_pow (Nat.one_le_iff_ne_zero.1 heMc) _))
  rw [mul_assoc, mul_assoc]
  omega

/-- **A bond of the domain with an end within `10M_c a_h` of `𝒲₂` is a bond of the box of a
component in the domain** (Core, `lem:second-pair-frame`): so no such bond is cut by the boundary of
a box, where `ṽ` jumps. -/
theorem exists_mem_bondsIn_treatedBox (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳) (hL : 28 ≤ C.L)
    {eMc : ℕ} (heMc : eMc + 2 ≤ C.eM) (hY : ∀ X ∈ 𝒳, (X ∩ Y).Nonempty → X ⊆ Y)
    {b : Fin 4 × Site C.size} (hb : b ∈ bondsIn ((C.pi n ℓ.ord_le).unionSites Y))
    (hW : b.2 ∈ siteNbhd (ℓ.chainNbhd P.toOperationParams 𝒳 2)
        (10 * C.L ^ eMc * C.L ^ P.oldOrder n) ∨
      b.2 + unit _ b.1 ∈ siteNbhd (ℓ.chainNbhd P.toOperationParams 𝒳 2)
        (10 * C.L ^ eMc * C.L ^ P.oldOrder n)) :
    ∃ X ∈ 𝒳, X ⊆ Y ∧ b ∈ bondsIn (ℓ.treatedBox P.toOperationParams X) := by
  have h₀ : 0 < C.L ^ eMc * C.L ^ P.oldOrder n := mul_pos (pow_pos C.L_pos _) (pow_pos C.L_pos _)
  obtain ⟨p, hp, h₁, h₂⟩ : ∃ p ∈ siteNbhd (ℓ.chainNbhd P.toOperationParams 𝒳 2)
      (10 * C.L ^ eMc * C.L ^ P.oldOrder n), dinf p b.2 ≤ 1 ∧ dinf p (b.2 + unit _ b.1) ≤ 1 := by
    rcases hW with h | h
    · exact ⟨_, h, by simp, dinf_self_add_unit _ _⟩
    · exact ⟨_, h, dinf_add_unit _ _, by simp⟩
  obtain ⟨X, hX, hbox⟩ := h𝒳.exists_treatedBox_of_mem_siteNbhd hL heMc hp
  rw [mul_assoc] at hbox
  have m₁ := (hbox b.2 (by omega)).1
  refine ⟨X, hX, hY X hX ⟨(C.pi n ℓ.ord_le).cubeOf b.2, mem_inter.2 ⟨?_, ?_⟩⟩,
    mem_bondsIn.2 ⟨m₁, (hbox _ (by omega)).1⟩⟩
  · exact mem_unionSites.1 ((h𝒳 X hX).treatedBox_subset_unionSites m₁)
  · exact mem_unionSites.1 (mem_bondsIn.1 hb).1

open Classical in
/-- **The gauge field `U'` as in the Core** (`lem:second-pair-frame`), on the bonds of the domain:
at a bond with an end within `10M_c a_h` of `𝒲₂`, which is a bond of a box `Λ_X`
(`exists_mem_bondsIn_treatedBox`), it is `e^{ia₀(1 - θ_♭)A_X}`, and at the other bonds it is
`U^ṽ`. -/
theorem secondFrameField_eq (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳) (hL : 28 ≤ C.L)
    {eMc : ℕ} (heMc : eMc + 2 ≤ C.eM) (hY : ∀ X ∈ 𝒳, (X ∩ Y).Nonempty → X ⊆ Y)
    {U : Config N C.size} (hv : ℓ.IsSecondBoxes P 𝒳 Y β tΛ U h₀ v A)
    (hθ : IsSiteCutoff C.toScales (P.oldOrder n) r₀ (10 * C.L ^ eMc * C.L ^ P.oldOrder n)
      (ℓ.chainNbhd P.toOperationParams 𝒳 2) θ)
    {b : Fin 4 × Site C.size} (hb : b ∈ bondsIn ((C.pi n ℓ.ord_le).unionSites Y)) :
    ℓ.secondFrameField P 𝒳 Y θ v A U b.1 b.2 =
      if b.2 ∈ siteNbhd (ℓ.chainNbhd P.toOperationParams 𝒳 2)
            (10 * C.L ^ eMc * C.L ^ P.oldOrder n) ∨
          b.2 + unit _ b.1 ∈ siteNbhd (ℓ.chainNbhd P.toOperationParams 𝒳 2)
            (10 * C.L ^ eMc * C.L ^ P.oldOrder n)
      then expU ((Complex.I * (C.spacing 0 : ℂ)) • ((1 - θ b.2 : ℝ) : ℂ) • A b.1 b.2)
      else U.gauge (ℓ.secondFrameGauge P 𝒳 Y v) b.1 b.2 := by
  split_ifs with hW
  · obtain ⟨X, hX, hXY, hbX⟩ := h𝒳.exists_mem_bondsIn_treatedBox hL heMc hY hb hW
    exact hv.secondFrameField_of_mem hX hXY hbX
  · exact secondFrameField_of_notMem hθ (not_or.1 hW).1 _ _

/-- **`U'` is trivial next to the hole** (Core, `lem:second-pair-frame`(i)): at the bonds of the
domain whose first end is within the inner radius `r₀` of `θ_♭` from `𝒲₂`, `r₀ = 9M_c a_h` in the
Core. -/
theorem secondFrameField_eq_one (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳) (hL : 28 ≤ C.L)
    {eMc : ℕ} (heMc : eMc + 2 ≤ C.eM) (hY : ∀ X ∈ 𝒳, (X ∩ Y).Nonempty → X ⊆ Y)
    {U : Config N C.size} (hv : ℓ.IsSecondBoxes P 𝒳 Y β tΛ U h₀ v A)
    (hθ : IsSiteCutoff C.toScales (P.oldOrder n) r₀ r₁ (ℓ.chainNbhd P.toOperationParams 𝒳 2) θ)
    (hr₀ : r₀ ≤ 10 * C.L ^ eMc * C.L ^ P.oldOrder n) {b : Fin 4 × Site C.size}
    (hb : b ∈ bondsIn ((C.pi n ℓ.ord_le).unionSites Y))
    (hW : b.2 ∈ siteNbhd (ℓ.chainNbhd P.toOperationParams 𝒳 2) r₀) :
    ℓ.secondFrameField P 𝒳 Y θ v A U b.1 b.2 = 1 := by
  obtain ⟨X, hX, hXY, hbX⟩ := h𝒳.exists_mem_bondsIn_treatedBox hL heMc hY hb
    (.inl (siteNbhd_mono subset_rfl hr₀ hW))
  exact trivialisedField_eq_one (hθ.eq_one _ hW) ((hv.isBoxFrame_secondFrameGauge hX hXY).gauge_eq
    b hbX)

/-! ### The pair in the frame -/

/-- **`W₂^ṽ = e^{ia₀𝔞''}U'`** (Core, `lem:second-pair-frame`) on the bonds of `Y₂ ∖ 𝒲₂`, for the
second configuration `W₂ = e^{ia₀𝔶₂}W₀` over the base `W₀ = e^{ia₀𝐒₀}U`; and `𝔞''` has its values in
`𝔤^c` there. -/
theorem gauge_eq_expMul_secondFrameForm [NeZero N] {hG : G.LieInput} {βd τ₀ : ℝ}
    {W₀ : Config N C.size} {S₀ y : Form1 N C.size}
    (hB : IsBaseRep 𝔖₂ hG βd τ₀ ((SupportField.restrict (𝔖₂).X V).extend 1).toConfig S₀ W₀)
    (hv : ℓ.IsSecondBoxes P 𝒳 Y β tΛ V.toConfig h₀ v A)
    (hθ : ∀ x, θ x ∈ Set.Icc 0 1) (hτ₀ : τ₀ ≤ 1 / 256) (htΛ₀ : 0 ≤ tΛ) (htΛ : tΛ ≤ 1 / 256)
    {b : Fin 4 × Site C.size} (hb : b ∈ bondsIn (𝔖₂).Y) (hy : y b.1 b.2 ∈ G.lieC)
    (hy' : C.spacing 0 * ‖y b.1 b.2‖ ≤ 1 / 256) :
    (expMul (C.spacing 0 : ℂ) y W₀).gauge (ℓ.secondFrameGauge P 𝒳 Y v) b.1 b.2 =
        expMul (C.spacing 0 : ℂ) (ℓ.secondFrameForm P 𝒳 Y θ v y S₀ A)
          (ℓ.secondFrameField P 𝒳 Y θ v A V.toConfig) b.1 b.2 ∧
      ℓ.secondFrameForm P 𝒳 Y θ v y S₀ A b.1 b.2 ∈ G.lieC := by
  have h₀' := C.spacing_pos 0
  have hbX := bondsIn_mono (𝔖₂).Y_subset_X hb
  have hθA : C.spacing 0 * ‖scaleForm (fun z ↦ (θ z : ℂ)) (ℓ.secondBoxForm P 𝒳 Y A) b.1 b.2‖ ≤
      1 / 256 := by
    rw [scaleForm_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg (hθ _).1]
    calc _ ≤ C.spacing n * (1 * ‖ℓ.secondBoxForm P 𝒳 Y A b.1 b.2‖) := by
          have := (hθ b.2).1
          exact mul_le_mul (C.spacing_monotone n.zero_le)
            (mul_le_mul_of_nonneg_right (hθ _).2 (norm_nonneg _)) (by positivity)
            (C.spacing_pos n).le
      _ ≤ _ := by rw [one_mul]; exact (hv.spacing_mul_norm_secondBoxForm_le htΛ₀ _ _).trans htΛ
  have hS₀ : C.spacing 0 * ‖S₀ b.1 b.2‖ ≤ 1 / 256 :=
    ((mul_le_mul_of_nonneg_right (C.spacing_monotone (Nat.zero_le _)) (norm_nonneg _)).trans
      (mul_norm_le_unitNorm ((𝔖₂).D.spacingAt_pos b.2).le b.1)).trans
        ((hB.unitNorm_le b.2 (mem_bondsIn.1 hb).1).trans hτ₀)
  have key := gauge_eq_expU_frameForm_mul (S := C.toScales) (U := V.toConfig)
    (V := ℓ.secondFrameField P 𝒳 Y θ v A V.toConfig b.1 b.2) hG
    (secondFrameGauge_mem (ℓ := ℓ) (P := P) (𝒳 := 𝒳) (Y := Y) hv.gauge_mem b.2)
    (expU_mul_trivialisedField θ _ _ b.1 b.2).symm hy (hB.form_mem b hbX)
    ((G.lieCSubmodule hG).smul_mem _ (G.lie_subset_lieC (hv.secondBoxForm_mem b.1 b.2))) hy' hS₀ hθA
  refine ⟨Eq.trans ?_ key.1, key.2⟩
  have hU := SupportField.eqOnBondsIn_toConfig_extend_restrict (𝔖₂).X V 1 b hbX
  simp only [Config.gauge, expMul, hB.eq b hbX, hU]

/-! ### The plaquettes and the current of `U'` -/

/-- **The two kinds of sites of `Y₂ ∖ 𝒲₂`** (Core, the proof of `lem:second-pair-frame`(ii)): the
form `θ_♭A` vanishes on the bonds which leave the sites next to `x`; or these sites lie in the
interior of a box, and the unit of the old sequence at `x` is `a_h`. -/
theorem scaleForm_secondBoxForm_eq_zero_or_isInnerSite
    (hθ : IsSiteCutoff C.toScales (P.oldOrder n) r₀ r₁ (ℓ.chainNbhd P.toOperationParams 𝒳 2) θ)
    (hr₁ : r₁ ≤ 10 * C.L ^ 𝔟.eMc * C.L ^ P.oldOrder n) (heMc : 1 ≤ 𝔟.eMc)
    {x : Site C.size} (hx : x ∈ (𝔖₂).Y) :
    (∀ μ p, dinf x p ≤ 1 → scaleForm (fun z ↦ (θ z : ℂ)) (ℓ.secondBoxForm P 𝒳 Y A) μ p = 0) ∨
    ((𝔖₂).D.toDomSeq.sc x = P.oldOrder n ∧ ∃ X ∈ 𝒳, X ⊆ Y ∧
      ∀ p, dinf x p ≤ 1 → IsInnerSite (ℓ.treatedBox P.toOperationParams X) p) := by
  by_cases hfar : ∀ μ p, dinf x p ≤ 1 →
      scaleForm (fun z ↦ (θ z : ℂ)) (ℓ.secondBoxForm P 𝒳 Y A) μ p = 0
  · exact .inl hfar
  push Not at hfar
  obtain ⟨μ, p, hxp, hp⟩ := hfar
  have hpW : p ∈ siteNbhd (ℓ.chainNbhd P.toOperationParams 𝒳 2)
      (10 * C.L ^ 𝔟.eMc * C.L ^ P.oldOrder n) := siteNbhd_mono subset_rfl hr₁ (by
    by_contra hpW
    exact hp (by rw [scaleForm_apply, hθ.eq_zero p hpW]; simp))
  obtain ⟨X, hX, hXY, hpX⟩ : ∃ X ∈ 𝒳, X ⊆ Y ∧
      (μ, p) ∈ bondsIn (ℓ.treatedBox P.toOperationParams X) := by
    by_contra hne
    exact hp (by rw [scaleForm_apply, secondBoxForm, ite_eq_right hne, smul_zero])
  have hMh : 4 ≤ C.L ^ 𝔟.eMc * C.L ^ P.oldOrder n :=
    ((by omega : 4 ≤ C.L).trans (Nat.le_self_pow (Nat.one_le_iff_ne_zero.1 heMc) _)).trans
      (Nat.le_mul_of_pos_right _ (pow_pos C.L_pos _))
  have hbox {z} (hz : dinf x z ≤ 3) : z ∈ ℓ.treatedBox P.toOperationParams X ∧
      z ∈ ℓ.chainNbhd P.toOperationParams 𝒳 3 := by
    refine h𝒳.mem_treatedBox_of_add_dinf_le hL 𝔟.eMc_add_two_le hX (p := p)
      (mem_bondsIn.1 hpX).1 hpW ?_
    have := dinf_triangle p x z
    rw [dinf_comm p x] at this
    rw [mul_assoc]
    omega
  refine .inr ⟨h𝒳.sc_chainOldSeq_eq hL (hbox (by simp)).2 fun hx₁ ↦
    (mem_sdiff.1 hx).2 (chainNbhd_mono one_le_two hx₁), X, hX, hXY, fun z hz ν ↦ ?_⟩
  have h₁ (σ) := (dinf_triangle x z (z + unit _ σ)).trans
    (Nat.add_le_add hz (dinf_self_add_unit z σ))
  have h₂ (σ κ) := (dinf_triangle x (z + unit _ σ) (z + unit _ σ + unit _ κ)).trans
    (Nat.add_le_add (h₁ σ) (dinf_self_add_unit _ κ))
  exact ⟨mem_bondsIn.2 ⟨(hbox (hz.trans (by omega))).1, (hbox ((h₁ ν).trans (by omega))).1⟩,
    fun μ ↦ mem_bondsIn.2 ⟨(hbox ((h₁ μ).trans (by omega))).1, (hbox (h₂ μ ν)).1⟩⟩

/-- The two kinds of sites of `Y₂ ∖ 𝒲₂` for the field `U'`: on the bonds which leave the sites next
to `x` it is `U^ṽ`; or these sites lie in the interior of a box, and the unit of the old sequence at
`x` is `a_h`. -/
theorem secondFrameField_eq_gauge_or_isInnerSite
    (hθ : IsSiteCutoff C.toScales (P.oldOrder n) r₀ r₁ (ℓ.chainNbhd P.toOperationParams 𝒳 2) θ)
    (hr₁ : r₁ ≤ 10 * C.L ^ 𝔟.eMc * C.L ^ P.oldOrder n) (heMc : 1 ≤ 𝔟.eMc)
    (U : Config N C.size) {x : Site C.size} (hx : x ∈ (𝔖₂).Y) :
    (∀ μ p, dinf x p ≤ 1 → ℓ.secondFrameField P 𝒳 Y θ v A U μ p =
      U.gauge (ℓ.secondFrameGauge P 𝒳 Y v) μ p) ∨
    ((𝔖₂).D.toDomSeq.sc x = P.oldOrder n ∧ ∃ X ∈ 𝒳, X ⊆ Y ∧
      ∀ p, dinf x p ≤ 1 → IsInnerSite (ℓ.treatedBox P.toOperationParams X) p) :=
  (scaleForm_secondBoxForm_eq_zero_or_isInnerSite hθ hr₁ heMc hx).imp_left
    fun h μ p hp ↦ trivialisedField_of_eq_zero (h μ p hp)

variable [NeZero N] {hG : G.LieInput}

/-- **The plaquettes of `U'`** (Core, `lem:second-pair-frame`(ii)): for a plaquette of `Y₂ ∖ 𝒲₂` in
the domain `Ω_j` of the old sequence, `|U'(∂p) - 1| ≤ (t + 30 t_Λ)(a₀/a_j)²`.  Here `t` is the
constant of the reference field `U` for the old sequence, in the unit `a_j`, and `t_Λ` that of the
form `A` of the boxes in the unit `a_n`.  No hypothesis on the second link is necessary. -/
theorem hs_plaq_secondFrameField_sub_one_le
    (hU : SupportField.restrict (𝔖₂).X V ∈ regularFields (𝔖₂).D (𝔖₂).X hG t)
    (hv : ℓ.IsSecondBoxes P 𝒳 Y β tΛ V.toConfig h₀ v A)
    (hθ : IsSiteCutoff C.toScales (P.oldOrder n) r₀ r₁ (ℓ.chainNbhd P.toOperationParams 𝒳 2) θ)
    (hr₁ : r₁ ≤ 10 * C.L ^ 𝔟.eMc * C.L ^ P.oldOrder n) (heMc : 1 ≤ 𝔟.eMc) (ht : 0 ≤ t)
    (htΛ₀ : 0 ≤ tΛ) (htΛ : tΛ ≤ 1 / 1536) {j : ℕ} (hj : j ≤ C.k) {x : Site C.size} {μ ν : Fin 4}
    (hx : plaqCorners x μ ν ⊆ (𝔖₂).Y ∩ (𝔖₂).D.Ω j) :
    hs (((plaq (ℓ.secondFrameField P 𝒳 Y θ v A V.toConfig) μ ν x : GLN) : Mat) - 1) ≤
      (t + 30 * tΛ) * (C.spacing 0 / C.spacing j) ^ 2 := by
  obtain ⟨hxY, hxΩ⟩ := mem_inter.1 (hx (mem_plaqCorners_self x μ ν))
  rcases secondFrameField_eq_gauge_or_isInnerSite (v := v) (A := A) hθ hr₁ heMc V.toConfig hxY with
    hfar | ⟨hsc, X, hX, hXY, hin⟩
  · have e : plaq (ℓ.secondFrameField P 𝒳 Y θ v A V.toConfig) μ ν x =
        plaq (V.toConfig.gauge (ℓ.secondFrameGauge P 𝒳 Y v)) μ ν x := by
      have h₁ (κ) := hfar κ x (by simp)
      have h₂ (κ σ) := hfar κ (x + unit _ σ) (dinf_self_add_unit x σ)
      rw [plaq_eq, plaq_eq, h₁, h₁, h₂, h₂]
    have hp := plaqDev_extend_le_of_mem_regularFields _ hG ht hU 1 hj
      (hx.trans (inter_subset_inter (𝔖₂).Y_subset_X subset_rfl))
    rw [e, hs_plaq_gauge_sub_one (secondFrameGauge_mem hv.gauge_mem x),
      ← plaq_congr_of_bondsIn (SupportField.eqOnBondsIn_toConfig_extend_restrict (𝔖₂).X V 1)
        ((hx.trans inter_subset_left).trans (𝔖₂).Y_subset_X)]
    refine le_trans (le_of_eq ?_) (hp.trans (mul_le_mul_of_nonneg_right (by linarith)
      (sq_nonneg _)))
    rfl
  · have hjh : j ≤ P.oldOrder n :=
      hsc ▸ ((𝔖₂).D.toDomSeq.mem_iff x _).1 ((𝔖₂).D.mem_toDomSeq_Ω.2 hxΩ)
    exact ((hv.isBoxFrame_secondFrameGauge hX hXY).hs_plaq_trivialisedField_sub_one_le hθ
      (h𝒳 X hX).oldOrder_lt.le (C.spacing_monotone j.zero_le) (C.spacing_monotone hjh) htΛ
      (hin x (by simp)) μ ν).trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))

/-- **The current of `U'`** (Core, `lem:second-pair-frame`(ii)): at an interior bond of `Y₂ ∖ 𝒲₂` in
the domain `Ω_j` of the old sequence, `‖J(U')(b)‖ ≤ (t + 100√N t_Λ) a_j⁻³`.  Here `t` is the
constant of the reference field `U` for the old sequence, in the unit `a_j`, and `t_Λ` that of the
form `A` of the boxes in the unit `a_n`.  In the zone the Core has
`‖J(e^{ia₀A})‖ = ‖J(U)‖ ≤ t a_n⁻³`; the bound in the unit `a_j` of the result is sufficient, and
follows from the regularity of `U` for the old sequence.  No hypothesis on the second link is
necessary. -/
theorem norm_current_secondFrameField_le
    (hU : SupportField.restrict (𝔖₂).X V ∈ regularFields (𝔖₂).D (𝔖₂).X hG t)
    (hv : ℓ.IsSecondBoxes P 𝒳 Y β tΛ V.toConfig h₀ v A)
    (hθ : IsSiteCutoff C.toScales (P.oldOrder n) r₀ r₁ (ℓ.chainNbhd P.toOperationParams 𝒳 2) θ)
    (hr₁ : r₁ ≤ 10 * C.L ^ 𝔟.eMc * C.L ^ P.oldOrder n) (heMc : 1 ≤ 𝔟.eMc)
    (htΛ₀ : 0 ≤ tΛ) (htΛ : √N * tΛ ≤ 1 / 144) {j : ℕ} (hj : j ≤ C.k) {b : Fin 4 × Site C.size}
    (hb : b ∈ innerBondsIn (𝔖₂).Y) (hbΩ : b ∈ bondsIn ((𝔖₂).D.Ω j)) :
    ‖current (C.spacing 0 : ℂ) hG (ℓ.secondFrameField P 𝒳 Y θ v A V.toConfig) b.1 b.2‖ ≤
      (t + 100 * √N * tΛ) / C.spacing j ^ 3 := by
  have hj₀ := C.spacing_pos j
  have hbY := mem_bondsIn.1 (innerBondsIn_subset_bondsIn _ hb)
  have hbX := innerBondsIn_mono (𝔖₂).Y_subset_X hb
  have hVU : ‖current (C.spacing 0 : ℂ) hG V.toConfig b.1 b.2‖ ≤ t / C.spacing j ^ 3 := by
    rw [← current_congr_of_eqOnBondsIn _ hG
      (SupportField.eqOnBondsIn_toConfig_extend_restrict (𝔖₂).X V 1) hbX]
    exact hU.2 j hj b hbX hbΩ
  have hK : 0 ≤ 100 * √N * tΛ := by positivity
  rcases secondFrameField_eq_gauge_or_isInnerSite (v := v) (A := A) hθ hr₁ heMc V.toConfig hbY.1
    with hfar | ⟨hsc, X, hX, hXY, hin⟩
  · have hD : EqOnBondsIn (siteNbhd {b.2} 1) (ℓ.secondFrameField P 𝒳 Y θ v A V.toConfig)
        (V.toConfig.gauge (ℓ.secondFrameGauge P 𝒳 Y v)) := fun c hc ↦ hfar _ _ (by
      obtain ⟨y, hy, hcy⟩ := mem_siteNbhd.1 (mem_bondsIn.1 hc).1
      rwa [mem_singleton.1 hy, dinf_comm] at hcy)
    rw [current_congr_of_eqOnBondsIn _ hG hD
      (mk_mem_innerBondsIn_siteNbhd (mem_singleton_self b.2) b.1),
      current_gauge_of_mem_carrier _ hG _ (secondFrameGauge_mem hv.gauge_mem), AdF1,
      G.opNorm_Ad (secondFrameGauge_mem hv.gauge_mem _)]
    exact hVU.trans (by gcongr; linarith)
  · have hjh : j ≤ P.oldOrder n :=
      hsc ▸ ((𝔖₂).D.toDomSeq.mem_iff b.2 _).1 ((𝔖₂).D.mem_toDomSeq_Ω.2 (mem_bondsIn.1 hbΩ).1)
    rw [le_div_iff₀' (by positivity)] at hVU ⊢
    exact ((hv.isBoxFrame_secondFrameGauge hX hXY).pow_mul_norm_current_trivialisedField_le hG hθ
      (secondFrameGauge_mem hv.gauge_mem) hv.secondBoxForm_mem (h𝒳 X hX).oldOrder_lt.le
      (C.spacing_monotone j.zero_le) (C.spacing_monotone hjh) htΛ hin).trans
        (by gcongr)

/-! ### In the unit of a site -/

/-- If the layers of the sites of `T` are at most one below that of `z`, then `T` lies in a domain
`Ω_j` with `a(z) ≤ L a_j`. -/
private theorem exists_subset_Ω {S : Scales} {e R : ℕ} {he : e ≤ S.mT} (D : DomainSeq S e he R)
    {z : Site S.size} {T : Finset (Site S.size)}
    (hT : ∀ y ∈ T, D.toDomSeq.sc z ≤ D.toDomSeq.sc y + 1) :
    ∃ j ≤ S.k, D.spacingAt z ≤ S.L * S.spacing j ∧ T ⊆ D.Ω j := by
  refine ⟨D.toDomSeq.sc z - 1, (Nat.sub_le _ _).trans (D.toDomSeq.sc_le z), ?_, fun y hy ↦ ?_⟩
  · rw [← S.spacing_succ]
    exact S.spacing_monotone (by omega)
  · exact D.mem_toDomSeq_Ω.1 ((D.toDomSeq.mem_iff y _).2 (by have := hT y hy; omega))

/-- **The plaquettes of `U'` with a corner at `z`, in the unit `a(z)`** (Core,
`lem:second-pair-frame`(ii)): `|U'(∂p) - 1| ≤ L²(t + 30 t_Λ)(a₀/a(z))²`, with the unit of the old
sequence. -/
theorem hs_plaq_secondFrameField_sub_one_le_spacingAt
    (hU : SupportField.restrict (𝔖₂).X V ∈ regularFields (𝔖₂).D (𝔖₂).X hG t)
    (hv : ℓ.IsSecondBoxes P 𝒳 Y β tΛ V.toConfig h₀ v A)
    (hθ : IsSiteCutoff C.toScales (P.oldOrder n) r₀ r₁ (ℓ.chainNbhd P.toOperationParams 𝒳 2) θ)
    (hr₁ : r₁ ≤ 10 * C.L ^ 𝔟.eMc * C.L ^ P.oldOrder n) (heMc : 1 ≤ 𝔟.eMc) (ht : 0 ≤ t)
    (htΛ₀ : 0 ≤ tΛ) (htΛ : tΛ ≤ 1 / 1536) {x z : Site C.size} {μ ν : Fin 4}
    (hx : plaqCorners x μ ν ⊆ (𝔖₂).Y) (hz : z ∈ plaqCorners x μ ν) :
    hs (((plaq (ℓ.secondFrameField P 𝒳 Y θ v A V.toConfig) μ ν x : GLN) : Mat) - 1) ≤
      (C.L : ℝ) ^ 2 * (t + 30 * tΛ) * (C.spacing 0 / (𝔖₂).D.spacingAt z) ^ 2 := by
  have h₀ := C.spacing_pos 0
  have hz₀ := (𝔖₂).D.spacingAt_pos z
  rcases eq_or_ne μ ν with rfl | hμν
  · have e : plaq (ℓ.secondFrameField P 𝒳 Y θ v A V.toConfig) μ μ x = 1 := by
      rw [plaq_eq]; group
    rw [e, Units.val_one, sub_self, SupportCont.hs_zero]
    positivity
  have hRM : (1 : ℝ) ≤ (𝔖₂).D.toDomSeq.RM := by
    rw [DomainSeq.toDomSeq_RM]
    exact_mod_cast Nat.mul_pos (by norm_num) (pow_pos C.L_pos _)
  obtain ⟨j, hj, hzj, hΩ⟩ := exists_subset_Ω (𝔖₂).D (z := z) fun y hy ↦
    (𝔖₂).D.toDomSeq.sc_le_succ_of_mem_plaqCorners hRM hμν hy hz
  have hj₀ := C.spacing_pos j
  refine (hs_plaq_secondFrameField_sub_one_le hU hv hθ hr₁ heMc ht htΛ₀ htΛ hj
    (subset_inter hx hΩ)).trans ?_
  have : C.spacing 0 / C.spacing j ≤ C.L * (C.spacing 0 / (𝔖₂).D.spacingAt z) := by
    rw [mul_div_assoc', div_le_div_iff₀ hj₀ hz₀]
    nlinarith
  calc _ ≤ (t + 30 * tΛ) * (C.L * (C.spacing 0 / (𝔖₂).D.spacingAt z)) ^ 2 := by gcongr
    _ = _ := by ring

/-- **The current of `U'` at the bonds with an end `z`, in the unit `a(z)`** (Core,
`lem:second-pair-frame`(ii)): `‖J(U')(b)‖ ≤ L³(t + 100√N t_Λ) a(z)⁻³`, with the unit of the old
sequence. -/
theorem norm_current_secondFrameField_le_spacingAt
    (hU : SupportField.restrict (𝔖₂).X V ∈ regularFields (𝔖₂).D (𝔖₂).X hG t)
    (hv : ℓ.IsSecondBoxes P 𝒳 Y β tΛ V.toConfig h₀ v A)
    (hθ : IsSiteCutoff C.toScales (P.oldOrder n) r₀ r₁ (ℓ.chainNbhd P.toOperationParams 𝒳 2) θ)
    (hr₁ : r₁ ≤ 10 * C.L ^ 𝔟.eMc * C.L ^ P.oldOrder n) (heMc : 1 ≤ 𝔟.eMc) (ht : 0 ≤ t)
    (htΛ₀ : 0 ≤ tΛ) (htΛ : √N * tΛ ≤ 1 / 144) {b : Fin 4 × Site C.size}
    (hb : b ∈ innerBondsIn (𝔖₂).Y) {z : Site C.size} (hz : z = b.2 ∨ z = b.2 + unit _ b.1) :
    ‖current (C.spacing 0 : ℂ) hG (ℓ.secondFrameField P 𝒳 Y θ v A V.toConfig) b.1 b.2‖ ≤
      (C.L : ℝ) ^ 3 * (t + 100 * √N * tΛ) / (𝔖₂).D.spacingAt z ^ 3 := by
  have hz₀ := (𝔖₂).D.spacingAt_pos z
  have hRM : (C.L : ℝ) ≤ (𝔖₂).D.toDomSeq.RM := by
    rw [DomainSeq.toDomSeq_RM]
    exact_mod_cast (Nat.le_self_pow (by have := C.eM₂_add_two_le; omega) _).trans
      (Nat.le_mul_of_pos_left _ (by norm_num))
  obtain ⟨j, hj, hzj, hΩ⟩ := exists_subset_Ω (𝔖₂).D (z := z) (T := {b.2, b.2 + unit _ b.1})
    fun y hy ↦ (𝔖₂).D.toDomSeq.sc_le_succ_of_dinf_le_pow hRM (by
      refine le_trans ?_ (Nat.one_le_pow _ _ C.L_pos)
      rcases mem_insert.1 hy with rfl | hy
      · rcases hz with rfl | rfl
        exacts [by simp, dinf_self_add_unit _ _]
      · rw [mem_singleton.1 hy]
        rcases hz with rfl | rfl
        exacts [dinf_add_unit _ _, by simp])
  have hj₀ := C.spacing_pos j
  refine (norm_current_secondFrameField_le hU hv hθ hr₁ heMc htΛ₀ htΛ hj hb
    (mem_bondsIn.2 ⟨hΩ (by simp), hΩ (by simp)⟩)).trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc _ ≤ (t + 100 * √N * tΛ) * (C.L * C.spacing j) ^ 3 := by gcongr
    _ = _ := by ring

end AreSmallOld

end Label

end CoreLean.WilsonLoop

end
