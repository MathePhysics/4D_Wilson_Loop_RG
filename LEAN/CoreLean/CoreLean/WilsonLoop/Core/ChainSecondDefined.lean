module

public import CoreLean.WilsonLoop.Core.BoxPairObjectsReal
public import CoreLean.WilsonLoop.Core.ChainFirstBoxes
public import CoreLean.WilsonLoop.Core.ChainSecondCentre
public import CoreLean.WilsonLoop.Core.FinerSecondOrder

/-!
# The data of the second link are holomorphic and real

The data of the second link of the chain (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`,
`prop:second-configuration`) contain the form `𝒜°`, the function `E°` and the transformation `h`.
Where they are defined, they are holomorphic in the configurations and the box fields which they
are formed from, and they are real for real ones:

* `𝔞 = (ia₀)⁻¹log(W₃^v)` in the boxes, and `𝒜° = -θ_∂Ad_v⁻¹𝔞`;
* `E°(c) = -i log(h(c₋)⁻¹𝖵^c[𝐔](c)h(c₊)M^i(e^{ia₀𝒜°}W₃)(c)⁻¹)` on the bonds with an end in `𝒵''`,
  where the data `𝖵^c[𝐔]` are `1` or the reference data `V₀[𝐔]` of the boxes;
* `h` is `v` on `𝒵''` and `u₀[𝐔]k₃` elsewhere.

## Main definitions

* `Label.AreSmallOld.IsSecondExponentDefined`: the averages and the logarithms of the function `E°`
  of the second link are defined.

## Main statements

* `Label.AreSmallOld.analyticAt_boxForm`, `boxForm_mem_lie`: the form `𝔞`.
* `Label.AreSmallOld.analyticAt_innerForm`, `innerForm_mem_lie`: the form `𝒜°`.
* `Label.AreSmallOld.analyticAt_referenceTransform`, `referenceTransform_mem`: `u₀[𝐔]`.
* `Label.AreSmallOld.IsSecondExponentDefined.analyticAt_secondExponent`, `secondExponent_mem_lie`:
  the function `E°`.
* `Label.AreSmallOld.exists_isSecondExponentDefined`: `E°` is defined for a frame with small
  constants.

## References

* Core, `prop:second-configuration` (the last sentence, and the proof), `eq:second-objects`,
  `def:box-pair`, `lem:average-domain`, `lem:logarithm`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop

open AverageHolo Blocks SequenceIndex SmallFieldBlocks

variable {N : ℕ} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### The form of a configuration near `1` -/

section Form

variable {S : Scales} {V : Config N S.size} {𝔞 : Form1 N S.size} {d : Fin 4 × Site S.size}

/-- The rows of `e^{ia₀𝔞}` are `a₀𝔞`, for `a₀‖𝔞‖ < log 2`. -/
theorem bondRows_eq_spacing_smul (hV : V d.1 d.2 = moveC 1 (((S.spacing 0 : ℝ) : ℂ) • 𝔞) d.1 d.2)
    (h𝔞 : S.spacing 0 * ‖𝔞 d.1 d.2‖ < Real.log 2) :
    bondRows V 1 d = ((S.spacing 0 : ℝ) : ℂ) • 𝔞 d.1 d.2 := by
  refine bondRows_eq_of_eq_expU_mul ?_ ?_
  · rwa [norm_smul, Complex.norm_real, Real.norm_of_nonneg (S.spacing_pos 0).le]
  · rw [hV, moveC_one_smul_apply, smul_smul]
    exact (mul_one _).symm

/-- The value of such a configuration is within `1` of `1`. -/
theorem norm_mul_inv_one_sub_one_lt
    (hV : V d.1 d.2 = moveC 1 (((S.spacing 0 : ℝ) : ℂ) • 𝔞) d.1 d.2)
    (h𝔞 : S.spacing 0 * ‖𝔞 d.1 d.2‖ < Real.log 2) :
    ‖((V d.1 d.2 * ((1 : Config N S.size) d.1 d.2)⁻¹ : GLN) : Mat) - 1‖ < 1 := by
  rw [hV, moveC_one_smul_apply]
  simp only [Pi.one_apply, inv_one, mul_one, expU_val]
  refine norm_exp_sub_one_lt_one ?_
  rwa [mul_smul, norm_I_smul, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (S.spacing_pos 0).le]

/-- **The form of a holomorphic family of configurations near `1` is holomorphic** (Core
`lem:logarithm`): if `V = e^{ia₀𝔞}` at a bond for all parameters near a point, and `a₀‖𝔞‖ < log 2`.
-/
theorem analyticAt_form_of_eq_moveC {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {e₀ : E}
    {V : E → Config N S.size} {𝔞 : E → Form1 N S.size}
    (hV : AnalyticAt ℂ (fun e ↦ (V e d.1 d.2 : Mat)) e₀)
    (h : ∀ᶠ e in nhds e₀, V e d.1 d.2 = moveC 1 (((S.spacing 0 : ℝ) : ℂ) • 𝔞 e) d.1 d.2 ∧
      S.spacing 0 * ‖𝔞 e d.1 d.2‖ < Real.log 2) :
    AnalyticAt ℂ (fun e ↦ 𝔞 e d.1 d.2) e₀ := by
  have h₀ : ((S.spacing 0 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (S.spacing_pos 0).ne'
  refine ((analyticAt_bondRows (V₀ := fun _ ↦ (1 : Config N S.size)) hV analyticAt_const
    (norm_mul_inv_one_sub_one_lt h.self_of_nhds.1 h.self_of_nhds.2)).fun_const_smul
      (c := ((S.spacing 0 : ℝ) : ℂ)⁻¹)).congr (h.mono fun e he ↦ ?_)
  beta_reduce
  rw [bondRows_eq_spacing_smul he.1 he.2, smul_smul, inv_mul_cancel₀ h₀, one_smul]

/-- The form of a unitary configuration near `1` has values in `𝔤`, where it has values in
`𝔤^c`. -/
theorem form_mem_lie_of_eq_moveC (hG : G.LieInput)
    (hV : V d.1 d.2 = moveC 1 (((S.spacing 0 : ℝ) : ℂ) • 𝔞) d.1 d.2)
    (h𝔞 : S.spacing 0 * ‖𝔞 d.1 d.2‖ < Real.log 2) (hmem : 𝔞 d.1 d.2 ∈ G.lieC)
    (hu : (V d.1 d.2 : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ) : 𝔞 d.1 d.2 ∈ G.lie := by
  have h₀ := (S.spacing_pos 0).ne'
  have h := bondRows_mem_lie (G := G)
    (bondRows_eq_spacing_smul hV h𝔞 ▸ (G.lieCSubmodule hG).smul_mem _ hmem)
      (norm_mul_inv_one_sub_one_lt hV h𝔞) hu (one_mem _)
  rw [bondRows_eq_spacing_smul hV h𝔞] at h
  have := G.smul_mem_lie h (S.spacing 0)⁻¹
  rwa [smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ h₀, Complex.ofReal_one, one_smul] at this

end Form

namespace Label.AreSmallOld

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳}
  {Y : Finset (C.pi n ℓ.ord_le).Idx}

/-! ### The forms `𝔞` and `𝒜°` -/

section Inner

variable {eMc : ℕ} {θ : Site C.size → ℝ} {v : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {X : Finset (C.pi n ℓ.ord_le).Idx}

/-- The box of a component in `Y` lies in `Y ∩ (W' ∪ 𝒵)`. -/
theorem treatedBox_subset_inter (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳) (hX : X ∈ 𝒳)
    (hXY : X ⊆ Y) : ℓ.treatedBox P.toOperationParams X ⊆
      (C.pi n ℓ.ord_le).unionSites Y ∩ (ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳) := fun _ hx ↦
  have hx' := (h𝒳 X hX).treatedBox_subset_unionSites hx
  mem_inter.2 ⟨CubeGrid.unionSites_mono hXY hx',
    mem_union_right _ (mem_treatedRegion.2 ⟨X, hX, hx'⟩)⟩

/-- **The form `𝔞` is holomorphic in `W₃`** (Core, `prop:second-configuration`(iv)) on the bonds of
the box of a component, for the forms with `W₃^v = e^{ia₀𝔞}` and `a₀‖𝔞‖ < log 2` there. -/
theorem analyticAt_boxForm (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳) (hX : X ∈ 𝒳) (hXY : X ⊆ Y)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {e₀ : E} {W : E → Config N C.size}
    {𝔞 : E → Form1 N C.size} (hW : ∀ d ∈ bondsIn ((C.pi n ℓ.ord_le).unionSites Y ∩ (ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳)),
      AnalyticAt ℂ (fun e ↦ (W e d.1 d.2 : Mat)) e₀) {d : Fin 4 × Site C.size}
    (hd : d ∈ bondsIn (ℓ.treatedBox P.toOperationParams X))
    (h : ∀ᶠ e in nhds e₀,
      (W e).gauge v d.1 d.2 = moveC 1 (((C.spacing 0 : ℝ) : ℂ) • 𝔞 e) d.1 d.2 ∧
        C.spacing 0 * ‖𝔞 e d.1 d.2‖ < Real.log 2) :
    AnalyticAt ℂ (fun e ↦ 𝔞 e d.1 d.2) e₀ := by
  refine analyticAt_form_of_eq_moveC (V := fun e ↦ (W e).gauge v) ?_ h
  simp only [Config.gauge, Units.val_mul]
  exact (analyticAt_const.fun_mul (hW d (bondsIn_mono (h𝒳.treatedBox_subset_inter hX hXY) hd))).fun_mul analyticAt_const

/-- **The form `𝔞` has values in `𝔤` for a gauge field `W₃`** (Core,
`prop:second-configuration`(iv)), on the bonds of the box of a component. -/
theorem boxForm_mem_lie (hG : G.LieInput) (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳) (hX : X ∈ 𝒳)
    (hXY : X ⊆ Y) (hv : ∀ x, v x ∈ G.carrier) {W : Config N C.size} {𝔞 : Form1 N C.size}
    (hW : ∀ d ∈ bondsIn ((C.pi n ℓ.ord_le).unionSites Y ∩ (ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳)),
      W d.1 d.2 ∈ G.carrier)
    {d : Fin 4 × Site C.size} (hd : d ∈ bondsIn (ℓ.treatedBox P.toOperationParams X))
    (h : W.gauge v d.1 d.2 = moveC 1 (((C.spacing 0 : ℝ) : ℂ) • 𝔞) d.1 d.2 ∧
      C.spacing 0 * ‖𝔞 d.1 d.2‖ < Real.log 2 ∧ 𝔞 d.1 d.2 ∈ G.lieC) : 𝔞 d.1 d.2 ∈ G.lie :=
  form_mem_lie_of_eq_moveC hG h.1 h.2.1 h.2.2 (G.unitary _ (mul_mem (mul_mem (hv _)
    (hW d (bondsIn_mono (h𝒳.treatedBox_subset_inter hX hXY) hd))) (inv_mem (hv _))))

/-- **The form `𝒜°` is holomorphic in `W₃`** (Core, `prop:second-configuration`), for the forms `𝔞`
with `W₃^v = e^{ia₀𝔞}` and `a₀‖𝔞‖ < log 2` in the boxes. -/
theorem analyticAt_innerForm (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳) (hL : 28 ≤ C.L)
    (he : eMc + 2 ≤ C.eM) (hθ : IsHoleCutoff C.toScales eMc (P.oldOrder n)
      (ℓ.chainNbhd P.toOperationParams 𝒳 2) θ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {e₀ : E} {W : E → Config N C.size} {𝔞 : E → Form1 N C.size}
    (h𝔞 : ∀ e x, (∀ X ∈ 𝒳, X ⊆ Y → x ∉ ℓ.treatedBox P.toOperationParams X) → ∀ μ, 𝔞 e μ x = 0)
    (hW : ∀ d ∈ bondsIn ((C.pi n ℓ.ord_le).unionSites Y ∩ (ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳)),
      AnalyticAt ℂ (fun e ↦ (W e d.1 d.2 : Mat)) e₀)
    (h : ∀ᶠ e in nhds e₀, ∀ X ∈ 𝒳, X ⊆ Y → ∀ d ∈ bondsIn (ℓ.treatedBox P.toOperationParams X),
      (W e).gauge v d.1 d.2 = moveC 1 (((C.spacing 0 : ℝ) : ℂ) • 𝔞 e) d.1 d.2 ∧
        C.spacing 0 * ‖𝔞 e d.1 d.2‖ < Real.log 2) (d : Fin 4 × Site C.size) :
    AnalyticAt ℂ (fun e ↦ innerForm θ v (𝔞 e) d.1 d.2) e₀ := by
  rcases mem_bondsIn_or_innerForm_eq_zero (Y := Y) h𝒳 hL he hθ v d with ⟨X, hX, hXY, hd⟩ | h₀
  · have h𝔞' := analyticAt_boxForm h𝒳 hX hXY hW hd (h.mono fun e he ↦ he X hX hXY d hd)
    simp only [innerForm, Ad]
    exact ((analyticAt_const.fun_mul h𝔞').fun_mul analyticAt_const).fun_const_smul.fun_neg
  · simp only [fun e ↦ h₀ (𝔞 e) (h𝔞 e)]
    exact analyticAt_const

/-- **The form `𝒜°` has values in `𝔤` for a gauge field `W₃`** (Core,
`prop:second-configuration`). -/
theorem innerForm_mem_lie (hG : G.LieInput) (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳)
    (hL : 28 ≤ C.L) (he : eMc + 2 ≤ C.eM) (hθ : IsHoleCutoff C.toScales eMc (P.oldOrder n)
      (ℓ.chainNbhd P.toOperationParams 𝒳 2) θ) (hv : ∀ x, v x ∈ G.carrier) {W : Config N C.size}
    {𝔞 : Form1 N C.size}
    (h𝔞 : ∀ x, (∀ X ∈ 𝒳, X ⊆ Y → x ∉ ℓ.treatedBox P.toOperationParams X) → ∀ μ, 𝔞 μ x = 0)
    (hW : ∀ d ∈ bondsIn ((C.pi n ℓ.ord_le).unionSites Y ∩ (ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳)),
      W d.1 d.2 ∈ G.carrier)
    (h : ∀ X ∈ 𝒳, X ⊆ Y → ∀ d ∈ bondsIn (ℓ.treatedBox P.toOperationParams X),
      W.gauge v d.1 d.2 = moveC 1 (((C.spacing 0 : ℝ) : ℂ) • 𝔞) d.1 d.2 ∧
        C.spacing 0 * ‖𝔞 d.1 d.2‖ < Real.log 2 ∧ 𝔞 d.1 d.2 ∈ G.lieC) (d : Fin 4 × Site C.size) :
    innerForm θ v 𝔞 d.1 d.2 ∈ G.lie := by
  rcases mem_bondsIn_or_innerForm_eq_zero (Y := Y) h𝒳 hL he hθ v d with ⟨X, hX, hXY, hd⟩ | h₀
  · have h𝔞' := boxForm_mem_lie hG h𝒳 hX hXY hv hW hd (h X hX hXY d hd)
    exact G.neg_mem_lie (G.smul_mem_lie (GaugeGroup.Ad_mem_lie (inv_mem (hv _)) h𝔞') _)
  · rw [h₀ 𝔞 h𝔞]
    exact G.zero_mem_lie

end Inner

variable [NeZero N] [CompactSpace G.carrier]

/-! ### The transformation `u₀[𝐔]` -/

section Reference

variable {𝔫 : StageNumbers C G} {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ}
  {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G}

/-- **The transformation `u₀[𝐔]` of the boxes is holomorphic in the averages of `𝐔`** (Core,
`def:box-pair`(iii)), at a site of a domain which contains the components which it meets. -/
theorem analyticAt_referenceTransform (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳)
    (hY : Cubes.IsUnionOfComponents 𝒳 Y) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {e₀ : E} {U : E → Config N C.size}
    (H : ∀ X ∈ 𝒳, X ⊆ Y → 𝔫.cubeTest.IsBoxPairDefined 𝔫.𝔱 n ℓ.ord_le
      ((C.pi n ℓ.ord_le).unionSites X) (ℓ.treatedBox P.toOperationParams X) s
        (LatticeSymm.ofSignedPerm (R X)) (z X) (C.complexAverages (U e₀) n))
    (hU : ∀ X ∈ 𝒳, X ⊆ Y → ∀ b ∈ C.bondsWithin n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X),
      AnalyticAt ℂ (fun e ↦ (C.complexAverages (U e) n b.1 b.2 : Mat)) e₀) {x : Site C.size}
    (hx : x ∈ (C.pi n ℓ.ord_le).unionSites Y) :
    AnalyticAt ℂ (fun e ↦ (ℓ.referenceTransform P 𝒳 𝔫 R s z (U e) x : Mat)) e₀ := by
  by_cases h : ∃ X ∈ 𝒳, x ∈ (C.pi n ℓ.ord_le).unionSites X
  · obtain ⟨X, hX, hxX⟩ := h
    have hXY := subset_of_mem_unionSites (ℓ := ℓ) hY hX hxX hx
    simp only [referenceTransform, h𝒳.glueTransform_of_mem hX hxX]
    exact (H X hX hXY).analyticAt_boxPairGauge (W := fun e ↦ C.complexAverages (U e) n)
      (hU X hX hXY) _
  · push Not at h
    simp only [referenceTransform, glueTransform_of_notMem h]
    exact analyticAt_const

/-- The transformation `u₀[𝐔]` of the boxes has values in `G` at averages with values in `G`. -/
theorem referenceTransform_mem (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳)
    (hY : Cubes.IsUnionOfComponents 𝒳 Y) {U : Config N C.size}
    (H : ∀ X ∈ 𝒳, X ⊆ Y → 𝔫.cubeTest.IsBoxPairDefined 𝔫.𝔱 n ℓ.ord_le
      ((C.pi n ℓ.ord_le).unionSites X) (ℓ.treatedBox P.toOperationParams X) s
        (LatticeSymm.ofSignedPerm (R X)) (z X) (C.complexAverages U n))
    (hU : ∀ X ∈ 𝒳, X ⊆ Y → ∀ b ∈ C.bondsWithin n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X),
      C.complexAverages U n b.1 b.2 ∈ G.carrier) {x : Site C.size}
    (hx : x ∈ (C.pi n ℓ.ord_le).unionSites Y) :
    ℓ.referenceTransform P 𝒳 𝔫 R s z U x ∈ G.carrier :=
  h𝒳.glueTransform_induction (p := (· ∈ G.carrier)) (one_mem _) fun X hX hxX ↦
    have hXY := subset_of_mem_unionSites (ℓ := ℓ) hY hX hxX hx
    (H X hX hXY).boxPairGauge_mem (hU X hX hXY) _

end Reference

/-! ### The function `E°` -/

section Exponent

variable {𝔟 : BoundaryParams C G} {hL : 28 ≤ C.L} {i : ℕ} {hi : i ≤ C.k}
  {b : Fin 4 × Site (C.cellNum i)}

omit [NeZero N] in
/-- The data `𝖵^c[𝐔]` on the bonds of the layers of the second link with an end in `𝒵''` (Core, the
proof of `prop:second-configuration`): they are `1` on the layers `i < n`, and the reference data
of the boxes on the layer `n`.  In the form of an induction principle for families. -/
theorem pairCutData_induction (h1 : 1 ≤ P.oldOrder n) (hn : P.oldOrder n < n) (hYc : Y.Nonempty)
    (hY : Cubes.IsUnionOfComponents 𝒳 Y) {ι : Type*} {V₀ : ι → ComplexData N C.toScales}
    {U : ι → Config N C.size} {p : (ι → GLN) → Prop} (hp : p fun _ ↦ 1)
    (hV : ∀ X ∈ 𝒳, X ⊆ Y → ∀ c ∈ ℓ.treatedBoxBonds P X, p fun e ↦ V₀ e n c.1 c.2)
    (hb : b ∈ (h𝒳.outerSeqOn 𝔟 hL ((C.pi n ℓ.ord_le).unionSites Y)).layerBonds i hi)
    (hbY : b ∈ C.bondsWithin i hi ((C.pi n ℓ.ord_le).unionSites Y \
      ℓ.chainNbhd P.toOperationParams 𝒳 2))
    (hbZ : b ∈ C.bondsMeeting i hi (ℓ.chainReducedRegion P.toOperationParams 𝒳)) :
    p fun e ↦ ℓ.pairCutData P.toOperationParams 𝒳 (V₀ e) (U e) i b.1 b.2 := by
  have hin := le_of_mem_layerBonds_outerSeqOn hb
  have hbY' := Scales.mem_bondsWithin.1 hbY
  have hbD := mem_layerBonds_chainOuterSeq_of_mem_bondsMeeting h1 hn hYc hY hin hb
    (Scales.bondsWithin_mono sdiff_subset hbY) hbZ
  rcases hin.lt_or_eq with hlt | rfl
  · have h := (mem_bondsWithin_chainReducedRegion_of_lt hlt hbD (Scales.mem_bondsWithin.2
      ⟨mem_compl.2 (mem_sdiff.1 hbY'.1).2, mem_compl.2 (mem_sdiff.1 hbY'.2).2⟩) hbZ).2
    simpa only [pairCutData_of_mem_chainCutTrivialBonds h] using hp
  · obtain ⟨X, hX, hbX, -⟩ := h𝒳.exists_bondCells_subset_treatedBox le_rfl hbZ
    have hbX' := Scales.mem_bondsWithin.1 hbX
    have hXY : X ⊆ Y := hY.subset_of_mem_unionSites hX
      ((h𝒳 X hX).treatedBox_subset_unionSites hbX'.1) (mem_sdiff.1 hbY'.1).1
    have hbm : b ∈ ℓ.treatedBoxBonds P X := Scales.mem_bondsMeeting.2 (.inl hbX'.1)
    have hbB : b ∈ ℓ.chainBoxBonds P.toOperationParams 𝒳 i hi := mem_chainBoxBonds.2 ⟨rfl,
      Scales.bondsMeeting_mono (subset_biUnion_of_mem (ℓ.treatedBox P.toOperationParams) hX) hbm⟩
    simpa only [pairCutData, ComplexData.piecewise_apply_of_mem hi hbB] using hV X hX hXY b hbm

variable (h𝒳 Y 𝔟 hL) in
/-- **The function `E°` of the second link is defined** (Core, `prop:second-configuration`(ii)), for
the transformation `h`, the reference data `V₀`, the configuration `𝐔` and the configuration
`W = e^{ia₀𝒜°}W₃`: on the bonds of the layers in `Y₂ ∖ 𝒲₂` with an end in `𝒵''` the average of `W`
is defined, and `h(c₋)⁻¹𝖵^c[𝐔](c)h(c₊)M^i(W)(c)⁻¹` is within `1` of `1`. -/
structure IsSecondExponentDefined (h : Site C.size → GLN) (V₀ : ComplexData N C.toScales)
    (U W : Config N C.size) : Prop where
  isAverageDefined : ∀ i hi,
    ∀ b ∈ (h𝒳.outerSeqOn 𝔟 hL ((C.pi n ℓ.ord_le).unionSites Y)).layerBonds i hi,
    b ∈ C.bondsWithin i hi
      (((C.pi n ℓ.ord_le).unionSites Y \ ℓ.chainNbhd P.toOperationParams 𝒳 2) ∩ ℓ.linkSupport) →
    b ∈ C.bondsMeeting i hi (ℓ.chainReducedRegion P.toOperationParams 𝒳) →
      C.IsAverageDefined i hi W b
  norm_sub_one_lt : ∀ i hi,
    ∀ b ∈ (h𝒳.outerSeqOn 𝔟 hL ((C.pi n ℓ.ord_le).unionSites Y)).layerBonds i hi,
    b ∈ C.bondsWithin i hi
      (((C.pi n ℓ.ord_le).unionSites Y \ ℓ.chainNbhd P.toOperationParams 𝒳 2) ∩ ℓ.linkSupport) →
    b ∈ C.bondsMeeting i hi (ℓ.chainReducedRegion P.toOperationParams 𝒳) →
      ‖(((ℓ.pairCutData P.toOperationParams 𝒳 V₀ U).transform (fun x ↦ (h x)⁻¹) i b.1 b.2 *
        (C.complexAverages W i b.1 b.2)⁻¹ : GLN) : Mat) - 1‖ < 1

omit [NeZero N] in
/-- **The function `E°` is holomorphic** in the transformation `h`, the reference data of the boxes
and the configuration `W` (Core, `prop:second-configuration`), on the bonds of the layers in
`Y₂ ∖ 𝒲₂`. -/
theorem IsSecondExponentDefined.analyticAt_secondExponent (h1 : 1 ≤ P.oldOrder n)
    (hn : P.oldOrder n < n) (hYc : Y.Nonempty) (hY : Cubes.IsUnionOfComponents 𝒳 Y)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {e₀ : E} {h : E → Site C.size → GLN}
    {V₀ : E → ComplexData N C.toScales} {U W : E → Config N C.size}
    (H : h𝒳.IsSecondExponentDefined Y 𝔟 hL (h e₀) (V₀ e₀) (U e₀) (W e₀))
    (hh : ∀ x ∈ (C.pi n ℓ.ord_le).unionSites Y ∩ (ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳),
      AnalyticAt ℂ (fun e ↦ (h e x : Mat)) e₀)
    (hV : ∀ X ∈ 𝒳, X ⊆ Y → ∀ c ∈ ℓ.treatedBoxBonds P X,
      AnalyticAt ℂ (fun e ↦ (V₀ e n c.1 c.2 : Mat)) e₀)
    (hW : ∀ d ∈ bondsIn ((C.pi n ℓ.ord_le).unionSites Y ∩ (ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳)),
      AnalyticAt ℂ (fun e ↦ (W e d.1 d.2 : Mat)) e₀)
    (hb : b ∈ (h𝒳.outerSeqOn 𝔟 hL ((C.pi n ℓ.ord_le).unionSites Y)).layerBonds i hi)
    (hbY : b ∈ C.bondsWithin i hi
      (((C.pi n ℓ.ord_le).unionSites Y \ ℓ.chainNbhd P.toOperationParams 𝒳 2) ∩ ℓ.linkSupport)) :
    AnalyticAt ℂ (fun e ↦ ℓ.secondExponent P.toOperationParams 𝒳 (h e) (V₀ e) (U e) (W e) i b.1 b.2)
      e₀ := by
  by_cases hbZ : b ∈ C.bondsMeeting i hi (ℓ.chainReducedRegion P.toOperationParams 𝒳)
  swap
  · simp only [secondExponent_of_notMem hbZ]
    exact analyticAt_const
  have hbY₂ : b ∈ C.bondsWithin i hi
      ((C.pi n ℓ.ord_le).unionSites Y ∩ (ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳)) :=
    Scales.bondsWithin_mono (inter_subset_inter sdiff_subset subset_union_left) hbY
  have hbY' := Scales.mem_bondsWithin.1 hbY₂
  have hbY₀ := Scales.bondsWithin_mono inter_subset_left hbY
  have hcut : AnalyticAt ℂ (fun e ↦
      (ℓ.pairCutData P.toOperationParams 𝒳 (V₀ e) (U e) i b.1 b.2 : Mat)) e₀ :=
    pairCutData_induction (V₀ := V₀) (U := U)
      (p := fun f ↦ AnalyticAt ℂ (fun e ↦ (f e : Mat)) e₀) h1 hn hYc hY analyticAt_const hV hb
        hbY₀ hbZ
  simp only [secondExponent_of_mem hbZ]
  refine analyticAt_bondRows
    (V := fun e ↦
      (ℓ.pairCutData P.toOperationParams 𝒳 (V₀ e) (U e)).transform (fun x ↦ (h e x)⁻¹) i)
    (V₀ := fun e ↦ C.complexAverages (W e) i) ?_ ?_ (H.norm_sub_one_lt i hi b hb hbY hbZ)
  · simp only [ComplexData.transform, dite_eq_left hi, inv_inv, Units.val_mul]
    exact ((RelativeAverage.inv_analyticAt (hh _ hbY'.1)).fun_mul hcut).fun_mul (hh _ hbY'.2)
  · simp only [Scales.complexAverages_of_le _ hi]
    exact (H.isAverageDefined i hi b hb hbY hbZ).analyticAt fun d hd ↦
      hW d (bondsIn_mono (bondCells_subset_of_outerSeqOn hb hbY₂) hd)

omit [NeZero N] in
/-- **The function `E°` has values in `𝔤`** for transformations, reference data and configurations
with values in `G`, where it has values in `𝔤^c` (Core, `prop:second-configuration`). -/
theorem IsSecondExponentDefined.secondExponent_mem_lie (h1 : 1 ≤ P.oldOrder n)
    (hn : P.oldOrder n < n) (hYc : Y.Nonempty) (hY : Cubes.IsUnionOfComponents 𝒳 Y)
    {h : Site C.size → GLN} {V₀ : ComplexData N C.toScales} {U W : Config N C.size}
    (H : h𝒳.IsSecondExponentDefined Y 𝔟 hL h V₀ U W)
    (hh : ∀ x ∈ (C.pi n ℓ.ord_le).unionSites Y ∩ (ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳), h x ∈ G.carrier)
    (hV : ∀ X ∈ 𝒳, X ⊆ Y → ∀ c ∈ ℓ.treatedBoxBonds P X, V₀ n c.1 c.2 ∈ G.carrier)
    (hW : ∀ d ∈ bondsIn ((C.pi n ℓ.ord_le).unionSites Y ∩ (ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳)), W d.1 d.2 ∈ G.carrier)
    (hb : b ∈ (h𝒳.outerSeqOn 𝔟 hL ((C.pi n ℓ.ord_le).unionSites Y)).layerBonds i hi)
    (hbY : b ∈ C.bondsWithin i hi
      (((C.pi n ℓ.ord_le).unionSites Y \ ℓ.chainNbhd P.toOperationParams 𝒳 2) ∩ ℓ.linkSupport))
    (hE : ℓ.secondExponent P.toOperationParams 𝒳 h V₀ U W i b.1 b.2 ∈ G.lieC) :
    ℓ.secondExponent P.toOperationParams 𝒳 h V₀ U W i b.1 b.2 ∈ G.lie := by
  by_cases hbZ : b ∈ C.bondsMeeting i hi (ℓ.chainReducedRegion P.toOperationParams 𝒳)
  swap
  · rw [secondExponent_of_notMem hbZ]
    exact G.zero_mem_lie
  have hbY₂ : b ∈ C.bondsWithin i hi
      ((C.pi n ℓ.ord_le).unionSites Y ∩ (ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳)) :=
    Scales.bondsWithin_mono (inter_subset_inter sdiff_subset subset_union_left) hbY
  have hbY' := Scales.mem_bondsWithin.1 hbY₂
  have hbY₀ := Scales.bondsWithin_mono inter_subset_left hbY
  have hcut : ℓ.pairCutData P.toOperationParams 𝒳 V₀ U i b.1 b.2 ∈ G.carrier :=
    pairCutData_induction (ι := Unit) (V₀ := fun _ ↦ V₀) (U := fun _ ↦ U)
      (p := fun f ↦ f () ∈ G.carrier) h1 hn hYc hY (one_mem _) hV hb hbY₀ hbZ
  rw [secondExponent_of_mem hbZ] at hE ⊢
  refine bondRows_mem_lie hE (H.norm_sub_one_lt i hi b hb hbY hbZ) (G.unitary _ ?_) ?_
  · simp only [ComplexData.transform, dite_eq_left hi, inv_inv]
    exact mul_mem (mul_mem (inv_mem (hh _ hbY'.1)) hcut) (hh _ hbY'.2)
  · rw [Scales.complexAverages_of_le _ hi]
    exact (H.isAverageDefined i hi b hb hbY hbZ).mem_unitaryGroup fun d hd ↦
      G.unitary _ (hW d (bondsIn_mono (bondCells_subset_of_outerSeqOn hb hbY₂) hd))

/-- **The function `E°` of the second link is defined for a frame with small constants** (Core, the
proof of `prop:second-configuration`, "The form of the data", with `lem:average-domain`(ii)): there
is `c > 0`, depending on `G`, `r` and `L`, such that this holds for a frame `IsSecondFrame` with the
constants `t` and `δ`, if `W₃ = e^{ia₀A}U` on `Y₂` for a gauge field `U` which is regular near `Y₂`
with the constant `α ≤ c`, `a_i‖A‖ ≤ q`, and `q + t + δ ≤ c`. -/
theorem exists_isSecondExponentDefined {r : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∃ c > (0 : ℝ), ∀ {C : CubeSystem}, C.L = L → 2 ≤ C.mT → ∀ {n : ℕ} {ℓ : Label C n}
      {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
      {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {𝔟 : BoundaryParams C G} {hL : 28 ≤ C.L}
      {Y : Finset (C.pi n ℓ.ord_le).Idx} {Y₃ X₀ : Finset (Site C.size)}
      {W c₃ U : Config N C.size} {VΛ : Config N (C.cellNum n)} {V₀ : ComplexData N C.toScales}
      {θ : Site C.size → ℝ} {u₀ k₃ v : Site C.size → GLN} {𝔞 A : Form1 N C.size}
      {U₀ : GField G C.size} {t δ α q : ℝ},
      1 ≤ 𝔟.eMc → 1 ≤ P.oldOrder n → P.oldOrder n < n → Y.Nonempty →
      Cubes.IsUnionOfComponents 𝒳 Y →
      (C.pi n ℓ.ord_le).enlargeSites 1 ((C.pi n ℓ.ord_le).unionSites Y) ⊆ Y₃ →
      h𝒳.IsSecondFrame 𝔟 hL Y Y₃ W c₃ U VΛ V₀ θ u₀ k₃ v 𝔞 t δ →
      (∀ x, (∀ X ∈ 𝒳, X ⊆ Y → x ∉ ℓ.treatedBox P.toOperationParams X) → ∀ μ, 𝔞 μ x = 0) →
      (C.pi n ℓ.ord_le).unionSites Y ∩ (ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳) ⊆ X₀ → 0 ≤ α → α ≤ c →
      SupportField.restrict X₀ U₀ ∈ regularFields (h𝒳.chainNewSeq hL) X₀ hG α →
      EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites Y ∩ (ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳)) W
        (expMul (C.spacing 0 : ℂ) A U₀.toConfig) →
      (∀ d ∈ bondsIn ((C.pi n ℓ.ord_le).unionSites Y ∩ (ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳)), A d.1 d.2 ∈ G.lieC ∧
        (h𝒳.chainNewSeq hL).spacingAt d.2 * ‖A d.1 d.2‖ ≤ q) →
      0 ≤ q → 0 ≤ t → 0 ≤ δ → q + t + δ ≤ c →
      h𝒳.IsSecondExponentDefined Y 𝔟 hL (ℓ.secondTransform P.toOperationParams 𝒳 u₀ k₃ v) V₀ U
        (expMul (C.spacing 0 : ℂ) (innerForm θ v 𝔞) W) := by
  obtain ⟨c₁, hc₁, K, hK, htwo⟩ := DomainSeq.exists_complexAverage_eq_of_two_moves hr hG L
  obtain ⟨c₂, hc₂, K₂, hK₂, hexp⟩ := IsSecondFrame.exists_secondExponent hG L
  refine ⟨min c₁ (min c₂ (1 / (4 * K₂))), by positivity, ?_⟩
  intro C hCL hmT n ℓ P 𝒳 h𝒳 𝔟 hL Y Y₃ X₀ W c₃ U VΛ V₀ θ u₀ k₃ v 𝔞 A U₀ t δ α q he h1 hn hYc hY hY₃
    F h𝔞 hYX hα hαc hU₀ hWA hA hq ht hδ hσ
  simp only [le_min_iff] at hαc hσ
  obtain ⟨hσ₁, hσ₂, hσ₃⟩ := hσ
  rw [le_div_iff₀ (by positivity)] at hσ₃
  have hM : 2 * C.L ≤ 27 * C.L ^ C.eM := Nat.mul_le_mul (by norm_num)
    (Nat.le_self_pow (by have := C.eM₂_add_two_le; omega) _)
  refine ⟨fun i hi b hb hbY hbZ ↦ ?_, fun i hi b hb hbY hbZ ↦ ?_⟩
  · have hbT : b ∈ C.bondsWithin i hi
        ((C.pi n ℓ.ord_le).unionSites Y ∩ (ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳)) :=
      Scales.bondsWithin_mono (inter_subset_inter sdiff_subset subset_union_left) hbY
    have hb₁ := (mem_bondsMeeting_chainNewSeq_of_outerSeqOn hb
      (Scales.bondsWithin_mono inter_subset_left hbT)).1
    have hb₂ := bondCells_subset_of_outerSeqOn hb hbT
    exact (htwo (S := C.toScales) hCL hmT (h𝒳.chainNewSeq hL) hM hα hαc.1 hU₀ hq ht (by linarith) hA
      (fun d _ ↦ ⟨F.innerForm_mem_lieC hG h𝔞 d.1 d.2,
        (mul_le_mul_of_nonneg_right (spacingAt_chainNewSeq_le _) (norm_nonneg _)).trans
          (F.mul_norm_innerForm_le ht h𝔞 d.1 d.2)⟩) (hWA.expMul (C.spacing 0 : ℂ) _) hi hb₁
      (hb₂.trans hYX) hb₂).1
  · obtain ⟨-, -, h₁, h₂, h₃⟩ := hexp hCL hmT he h1 hn hYc hY hY₃ F ht (by linarith) hδ
      (by linarith) b hb hbY _ rfl
    have hin := le_of_mem_layerBonds_outerSeqOn hb
    set E := ℓ.secondExponent P.toOperationParams 𝒳
      (ℓ.secondTransform P.toOperationParams 𝒳 u₀ k₃ v) V₀ U
        (expMul (C.spacing 0 : ℂ) (innerForm θ v 𝔞) W) i b.1 b.2
    have hE : ‖E‖ ≤ 1 / 4 := by
      rcases hin.lt_or_eq with hlt | heq
      · refine (h₁ hlt).trans ((mul_le_of_le_one_right (by positivity)
          ((div_le_one (C.spacing_pos n)).2 (C.spacing_monotone hin))).trans ?_)
        nlinarith
      · refine (h₂ heq).trans ?_
        nlinarith
    rw [ComplexData.transform, dite_eq_left hi, h₃ (mem_layerBonds_chainOuterSeq_of_mem_bondsMeeting
      h1 hn hYc hY hin hb
        (Scales.bondsWithin_mono (inter_subset_left.trans sdiff_subset) hbY) hbZ),
      Scales.complexAverages_of_le _ hi]
    have e : ∀ x y w q : GLN, x⁻¹ * (x * (y * w) * q⁻¹) * q⁻¹⁻¹ * w⁻¹ = y := fun x y w q ↦ by group
    rw [e, expU_val]
    exact norm_exp_sub_one_lt_one (by rw [norm_I_smul]; linarith [Real.log_two_gt_d9])

end Exponent

end Label.AreSmallOld

end CoreLean.WilsonLoop
