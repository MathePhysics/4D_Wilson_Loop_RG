module

public import CoreLean.WilsonLoop.Core.BoundaryFieldFirst
public import CoreLean.WilsonLoop.Core.BoundaryFieldFrame
public import CoreLean.WilsonLoop.Core.ChainBoxRegularData
public import CoreLean.WilsonLoop.Core.ChainFieldsNonempty
public import CoreLean.WilsonLoop.Core.ChainOuterBase
public import CoreLean.WilsonLoop.Core.ChainSettingSupport
public import CoreLean.WilsonLoop.Core.SecondConstraintBound

/-!
# The second field of the chain near the boundary of its domain

The second field `𝐇₂` of the chain (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`,
`eq:chain-fields`) is formed at the first configuration `c₃`, in the frame `(W₃, 𝕁_{W₃}, k₃)`.  The
field which `prop:second-configuration` uses is that of the frame, `𝐇'₂ = Ad_{k₃}⁻¹𝐇₂`.  This file
proves `lem:boundary-field-second`: `𝐇₂` is defined, and near the boundary of the domain `Y₂` the
field `𝐇'₂` is at most `C₃₇ e^{112κ₁ - δ₅M} Mς₃ 4^{-(n-m)}` in the units of the lattice.

The bound of the constraint field is `Label.AreSmallOld.exists_secondFieldRows_le`, and the decay
that of `Label.AreSmallOld.IsSourceRegion.unit_paramCubeField_le`.

## Main statements

* `Label.AreSmallOld.isSourceRegion_outerWalkSeq`: the boxes are regions of sources for the outer
  part of the cut sequence.
* `Label.AreSmallOld.sc_outerWalkSeq`: near the boundary of a domain its layers are those of the old
  sequence.
* `exists_secondField_boundary`: `lem:boundary-field-second`.
* `Label.AreSmallOld.secondField_boundary_hypotheses_one`: its hypotheses hold at the trivial pair.

## References

* Core, `lem:boundary-field-second`, `eq:boundary-field-second`, `eq:boundary-room-second`,
  `eq:boundary-field-condition`, `def:chain-fields`, `prop:second-configuration`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open AverageHolo Blocks Lattices SequenceIndex Transports WalkLocal

open scoped Label

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier]

namespace Label.AreSmallOld

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳}
  {hL : 28 ≤ C.L} {𝔟 : BoundaryParams C G} {eW : ℕ} {hw : eW ≤ 𝔟.eMc}
  {Y₂ : Finset (C.pi n ℓ.ord_le).Idx}

variable (h𝒳 hL 𝔟 hw) in
omit [CompactSpace G.carrier] in
/-- **The boxes are regions of sources for the outer part of the cut sequence** (Core
`lem:boundary-field-second`, "The distance": "the cut sequence has near `x` the layers of the old
one"). -/
theorem isSourceRegion_outerWalkSeq :
    h𝒳.IsSourceRegion hL (ℓ.treatedBox P.toOperationParams) outerWalkSeq[h𝒳, hL, 𝔟, hw] :=
  h𝒳.isSourceRegion_treatedBox hL
    (h𝒳.chainOuterSeq_Ω_subset_chainNewSeq_Ω hL 𝔟.M₁_le 𝔟.eMc_add_two_le)
    fun _ hx i ↦ (h𝒳.mem_chainOuterSeq_Ω_iff hL 𝔟.M₁_le 𝔟.eMc_add_two_le hx i).2

omit [CompactSpace G.carrier] in
/-- **Near the boundary of a domain the layers of the outer part of the cut sequence are those of
the old sequence** (Core `lem:boundary-field-second`, "The distance"). -/
theorem sc_outerWalkSeq (hY₂ : Cubes.IsUnionOfComponents 𝒳 Y₂) {y : Site C.size}
    (hy : y ∈ siteNbhd ((C.pi n ℓ.ord_le).unionSites Y₂) (7 * (C.L ^ 𝔟.eMc * C.L ^ n)))
    (hy' : y ∈ siteNbhd ((C.pi n ℓ.ord_le).unionSites Y₂)ᶜ (7 * (C.L ^ 𝔟.eMc * C.L ^ n))) :
    outerWalkSeq[h𝒳, hL, 𝔟, hw].toDomSeq.sc y = (h𝒳.chainOldSeq hL).toDomSeq.sc y := by
  have hyΛ : y ∉ ℓ.treatedBoxRegion P.toOperationParams 𝒳 := fun h ↦ by
    obtain ⟨X, hX, hyX⟩ := mem_treatedBoxRegion.1 h
    have h₁ := (h𝒳.isSourceRegion_outerWalkSeq hL 𝔟 hw).le_dinf hY₂ hX hyX hy hy'
    rw [dinf_self] at h₁
    have h₂ := C.seven_mul_add_le hL 𝔟.eMc_add_two_le n
    have h₃ : 0 < C.M * C.L ^ n := Nat.mul_pos (Nat.pow_pos C.L_pos) (Nat.pow_pos C.L_pos)
    omega
  have key (i : ℕ) : i ≤ outerWalkSeq[h𝒳, hL, 𝔟, hw].toDomSeq.sc y ↔
      i ≤ (h𝒳.chainOldSeq hL).toDomSeq.sc y := by
    rw [← DomSeq.mem_iff, ← DomSeq.mem_iff, DomainSeq.mem_toDomSeq_Ω, DomainSeq.mem_toDomSeq_Ω]
    refine (h𝒳.mem_chainOuterSeq_Ω_iff hL 𝔟.M₁_le 𝔟.eMc_add_two_le hyΛ i).trans ?_
    rw [chainNewSeq_Ω]
    exact h𝒳.mem_chainNewΩ_iff_of_notMem_chainReducedRegion hL fun h ↦
      hyΛ (h𝒳.chainReducedRegion_subset_treatedBoxRegion h)
  exact le_antisymm ((key _).1 le_rfl) ((key _).2 le_rfl)

omit [CompactSpace G.carrier] in
variable (h𝒳 hL 𝔟 hw) in
/-- **The sites near a site of a layer `m ≥ 1` at the boundary of a domain lie in the support `W`**:
there the layers are those of the old sequence, and its region `Ω₁` has the collar of
`def:support`. -/
theorem mem_linkSupport_of_sc_outerWalkSeq_ne_zero (hY₂ : Cubes.IsUnionOfComponents 𝒳 Y₂)
    {y x : Site C.size}
    (hy : y ∈ siteNbhd ((C.pi n ℓ.ord_le).unionSites Y₂) (7 * (C.L ^ 𝔟.eMc * C.L ^ n)))
    (hy' : y ∈ siteNbhd ((C.pi n ℓ.ord_le).unionSites Y₂)ᶜ (7 * (C.L ^ 𝔟.eMc * C.L ^ n)))
    (h₀ : outerWalkSeq[h𝒳, hL, 𝔟, hw].toDomSeq.sc y ≠ 0)
    (hx : dinf y x ≤ C.L ^ outerWalkSeq[h𝒳, hL, 𝔟, hw].toDomSeq.sc y + 1) : x ∈ ℓ.linkSupport := by
  rw [sc_outerWalkSeq (h𝒳 := h𝒳) (hL := hL) (𝔟 := 𝔟) (hw := hw) hY₂ hy hy'] at h₀ hx
  exact ℓ.mem_linkSupport_of_sc_ne_zero (R := 27) (h𝒳.chainOldSeq hL) (h𝒳.chainOldΩ_one).subset
    (by omega) (by have := 𝔟.eMc_add_two_le; omega) h₀ hx

omit [CompactSpace G.carrier] in
variable (h𝒳 hL 𝔟 hw) in
/-- **These sites lie in the support `W` of the label**: `W` contains the sites within `M a₁` of `Ω₁`
(Core, `def:label`). -/
theorem mem_support_of_sc_outerWalkSeq_ne_zero (hY₂ : Cubes.IsUnionOfComponents 𝒳 Y₂)
    {y x : Site C.size}
    (hy : y ∈ siteNbhd ((C.pi n ℓ.ord_le).unionSites Y₂) (7 * (C.L ^ 𝔟.eMc * C.L ^ n)))
    (hy' : y ∈ siteNbhd ((C.pi n ℓ.ord_le).unionSites Y₂)ᶜ (7 * (C.L ^ 𝔟.eMc * C.L ^ n)))
    (h₀ : outerWalkSeq[h𝒳, hL, 𝔟, hw].toDomSeq.sc y ≠ 0)
    (hx : dinf y x ≤ C.L ^ outerWalkSeq[h𝒳, hL, 𝔟, hw].toDomSeq.sc y + 1) : x ∈ ℓ.support := by
  rw [sc_outerWalkSeq (h𝒳 := h𝒳) (hL := hL) (𝔟 := 𝔟) (hw := hw) hY₂ hy hy'] at h₀ hx
  have hpos : 0 < C.L ^ (h𝒳.chainOldSeq hL).toDomSeq.sc y := Nat.pow_pos C.L_pos
  refine (h𝒳.chainOldSeq hL).mem_of_dinf_le_of_mem_Ω (by norm_num) (e' := 1)
    (by have := 𝔟.eMc_add_two_le; omega) (Z := ℓ.support)
    (fun z w hw' hzw ↦ ℓ.mem_support_of_mem_Ω_one (h𝒳.chainOldΩ_one.subset hw') hzw)
    (Nat.one_le_iff_ne_zero.2 h₀) ((h𝒳.chainOldSeq hL).toDomSeq.sc_le y) (x := y)
    ((h𝒳.chainOldSeq hL).toDomSeq.mem_sc y) ?_
  have h₁ : 28 * C.L ^ (h𝒳.chainOldSeq hL).toDomSeq.sc y ≤
    C.L * C.L ^ (h𝒳.chainOldSeq hL).toDomSeq.sc y := Nat.mul_le_mul_right _ hL
  rw [dinf_comm, pow_one]
  omega

omit [CompactSpace G.carrier] in
/-- The constraint field of `𝐇₂` vanishes on the bonds with no end in a box (Core
`def:chain-fields`). -/
theorem exists_mem_bondsMeeting_of_secondFieldRows_ne_zero {W₀ : ComplexData N C.toScales}
    {V c₃ : Config N C.size} {c : LBond outerWalkSeq[h𝒳, hL, 𝔟, hw].toSeqDom}
    (hc : h𝒳.secondFieldRows hL 𝔟 hw W₀ V c₃ c ≠ 0) :
    ∃ X ∈ 𝒳, (c.1.2.2, outerWalkSeq[h𝒳, hL, 𝔟, hw].lbondSite c) ∈
      C.bondsMeeting c.scale c.2.1 (ℓ.treatedBox P.toOperationParams X) := by
  unfold secondFieldRows DomainSeq.cutRows at hc
  split_ifs at hc with h
  · exact exists_mem_bondsMeeting_treatedBox (mem_inter.1 h).1
  · exact (hc rfl).elim

end Label.AreSmallOld

variable [NeZero N] {hG : G.LieInput}

variable (G hG) in
/-- **The second field of the chain near the boundary of its domain** (Core
`lem:boundary-field-second`): let `K = (9/4)²` in the Core and let `C_𝔟` be a number which depends
on `L` and `G` only.  There are `c₀ > 0` and `K_𝔟`, which depend on `L`, `G`, `K` and `C_𝔟` only,
and for the numbers `C₁₉` and `δ₅ = θ/2` of `prop:parameter-field` a number `C₃₇`, chosen before the
block size, the label and the fields, with the following property.  Let the domains `Y₂` and `Y₃`
contain every component of `𝒳` which they meet, let `δ₅M ≥ 2`, and let `ς₃` be a number with
`Mς₃ ≤ c₀`.  Let `F = (W₃, 𝕁_{W₃}, k₃)` be a frame of the pair `(c₃, 𝕁₃)` with
`Ad_{k₃}𝔤ᶜ = 𝔤ᶜ` and `‖Ad_{k₃}⁻¹‖ ≤ 16` on the cubes of `Y₃⁻`, admissible on the cubes of the field,
which is `lem:first-frame-admissible`(iii), and let `c₃` and the reference data `W₀ = V₀[𝐔]` be near
the trivial configuration in the boxes in `Y₃`, with the numbers `C_𝔟Mς₃`
(`Label.AreSmallOld.IsFirstConfigNearBoxes`).  Let `2⁴e^{112κ₁}K_𝔟Mς₃ ≤ c₁₂`.  Then

* the field `𝐇₂` of `eq:chain-fields` is defined, with room for a factor `a ≥ 1` in `c₁₂`;
* let near the boundary of `Y₂`, in the support `W`, be `W₃ = e^{ia₀A₃}U` over a gauge field `U`, with `a‖A₃‖` and
  `a²‖∇_U A₃‖` at most one.  At the sites `y` within `7M_c a_n` of `Y₂` and of its complement,
  in the layer `m` of the old sequence, the field `𝐇'₂ = Ad_{k₃}⁻¹𝐇₂` of the frame satisfies
  `N(𝐇'₂; y) + [𝐇'₂]_β(y) ≤ C₃₇ e^{112κ₁ - δ₅M} Mς₃ 4^{-(n-m)}` (`eq:boundary-field-second`,
  `LocalisedSetting.DecaysNearBoundary`; at these sites the layers of the sequence of the field are
  those of the old one, `Label.AreSmallOld.sc_outerWalkSeq`);
* if `C₃₇Me^{112κ₁ - δ₅M} ≤ 1`, then this is at most `ς₃`, so that the number `ς` of
  `eq:second-smallness` is at most `2ς₃`;
* for admissible radii `ρ_{0,i} = cĝ_i(log ĝ_i^{-2})^q`, `eq:boundary-field-condition` holds for
  `𝐇'₂` with a number `b`, `c_∂ν₁` in the Core, if `C₃₇Me^{112κ₁ - δ₅M}ς₃ ≤ bρ_{0,n}`
  (`eq:boundary-room-second`).

In the Core `ς₃` is the number `eq:first-link-smallness`, and the properties of `c₃` are proved from
`prop:first-configuration`, `prop:box-pair`, `lem:collar-flow` and `lem:chain-link`; here they are
hypotheses, and `ς₃` is any number for which they hold.  The condition `IsFirstConfigNearBoxes`
holds by `Label.AreSmallOld.exists_isFirstConfigNearBoxes`; the statement for the first
configuration is `Label.AreSmallOld.exists_secondField_boundary_firstConfig`.  The hypotheses hold
together at the trivial pair (`Label.AreSmallOld.secondField_boundary_hypotheses_one`). -/
theorem exists_secondField_boundary (L : ℕ) {K C𝔟 : ℝ} (hK : 1 ≤ K) (hC𝔟 : 0 ≤ C𝔟) :
    ∃ c₀ > (0 : ℝ), ∃ K𝔟 ≥ (0 : ℝ), ∀ C₁₉ θ : ℝ, 0 ≤ C₁₉ → ∃ C₃₇ ≥ (0 : ℝ),
      ∀ (C : CubeSystem), C.L = L →
      ∀ (n : ℕ) (ℓ : Label C n) (P : ROperationParams)
        (𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)) (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳)
        (hL : 28 ≤ C.L) (𝔟 : BoundaryParams C G) (Y₂ Y₃ : Finset (C.pi n ℓ.ord_le).Idx),
      Cubes.IsUnionOfComponents 𝒳 Y₂ → Cubes.IsUnionOfComponents 𝒳 Y₃ →
      ∀ (eW : ℕ) (hw : eW ≤ 𝔟.eMc) (κ : ℝ)
        (E : ParameterFamilies outerWalkSeq[h𝒳, hL, 𝔟, hw].toSeqDom hG C.eM n κ),
      E.C₁₉ = C₁₉ → E.θ = θ → E.β ≤ 1 → 2 ≤ θ / 2 * C.M →
      ∀ (V : Config N C.size) (W₀ : ComplexData N C.toScales) (F : PairFrame N C.size) (ς₃ : ℝ),
      0 ≤ ς₃ → C.M * ς₃ ≤ c₀ →
      h𝒳.IsFirstConfigNearBoxes hL 𝔟 Y₃ W₀ F.pairConfig K (C𝔟 * (C.M * ς₃)) (C𝔟 * (C.M * ς₃))
        (C𝔟 * (C.M * ς₃)) →
      F.IsBoundedOn G ((C.pi n ℓ.ord_le).unionSites (Cubes.shrink 1 Y₃)) →
      ∀ s₂ : (C.pi n ℓ.ord_le).Idx → ℂ, outerWalkSeq[h𝒳, hL, 𝔟, hw].IsCubeFieldDefined E
        (ℓ.chainFieldCentre P.toOperationParams 𝒳 Y₃) s₂ F (Cubes.shrink 1 Y₃) →
      ∀ a : ℝ, 1 ≤ a → 16 * a * Real.exp (112 * κ) * (K𝔟 * (C.M * ς₃)) ≤ E.c₁₂ →
      outerWalkSeq[h𝒳, hL, 𝔟, hw].IsSmallCubeData E
        (ℓ.chainFieldCentre P.toOperationParams 𝒳 Y₃) s₂ F a
        (h𝒳.secondFieldRows hL 𝔟 hw W₀ V F.pairConfig) ∧
      ∀ (U : GField G C.size) (α : ℝ) (A : Form1 N C.size), α ≤ 1 →
      F.IsOverOn outerWalkSeq[h𝒳, hL, 𝔟, hw] U.toConfig α A
        (siteNbhd ((C.pi n ℓ.ord_le).unionSites Y₂) (9 * (C.L ^ 𝔟.eMc * C.L ^ n)) ∩
          siteNbhd ((C.pi n ℓ.ord_le).unionSites Y₂)ᶜ (9 * (C.L ^ 𝔟.eMc * C.L ^ n)) ∩
          ℓ.support) →
      ∀ (e' R' : ℕ) (he' : e' ≤ C.mT)
        (𝔖 : LocalisedSetting (hw.trans (by have := 𝔟.eMc_add_two_le; have := C.eM_le_mT; omega))
          (27 * C.L ^ (𝔟.eMc - eW)) he' R'),
      𝔖.D = outerWalkSeq[h𝒳, hL, 𝔟, hw] →
      𝔖.DecaysNearBoundary E.β U.toConfig
        (AdF1 F.gauge⁻¹ (h𝒳.secondField hL 𝔟 Y₃ s₂ E W₀ V F))
        ((C.pi n ℓ.ord_le).unionSites Y₂) (7 * (C.L ^ 𝔟.eMc * C.L ^ n)) n
        (C₃₇ * Real.exp (112 * κ - θ / 2 * C.M) * C.M * ς₃) ∧
      (C₃₇ * C.M * Real.exp (112 * κ - θ / 2 * C.M) ≤ 1 →
        ∀ y ∈ siteNbhd ((C.pi n ℓ.ord_le).unionSites Y₂) (7 * (C.L ^ 𝔟.eMc * C.L ^ n)),
        y ∈ siteNbhd ((C.pi n ℓ.ord_le).unionSites Y₂)ᶜ (7 * (C.L ^ 𝔟.eMc * C.L ^ n)) →
        unitNorm U.toConfig (AdF1 F.gauge⁻¹ (h𝒳.secondField hL 𝔟 Y₃ s₂ E W₀ V F))
            (𝔖.D.spacingAt y) y +
          𝔖.unitHolder E.β U.toConfig
            (AdF1 F.gauge⁻¹ (h𝒳.secondField hL 𝔟 Y₃ s₂ E W₀ V F)) y ≤ ς₃) ∧
      ∀ (s : StepNumbers) (D : ThresholdData), s.IsAdmissible D C → D.γ < 1 →
      ∀ c q b : ℝ, 0 ≤ c → 0 ≤ q → 0 ≤ b →
      C₃₇ * C.M * Real.exp (112 * κ - θ / 2 * C.M) * ς₃ ≤ b * (c * s.ĝ n * logInv (s.ĝ n) ^ q) →
      𝔖.IsBoundarySmall E.β U.toConfig
        (AdF1 F.gauge⁻¹ (h𝒳.secondField hL 𝔟 Y₃ s₂ E W₀ V F))
        ((C.pi n ℓ.ord_le).unionSites Y₂) (7 * (C.L ^ 𝔟.eMc * C.L ^ n)) n b
        fun i ↦ c * s.ĝ i * logInv (s.ĝ i) ^ q := by
  obtain ⟨c₁, hc₁, K₁, hK₁, H⟩ := Label.AreSmallOld.exists_secondFieldRows_le G L hK
  refine ⟨c₁ / (C𝔟 + 1), by positivity, K₁ * (3 * C𝔟), by positivity, fun C₁₉ θ hC₁₉ ↦
    ⟨boundaryFieldConst L C₁₉ θ * (K₁ * (3 * C𝔟)), by
      have := boundaryFieldConst_nonneg L hC₁₉ θ
      positivity, ?_⟩⟩
  intro C hCL n ℓ P 𝒳 h𝒳 hL 𝔟 Y₂ Y₃ hY₂ hY₃ eW hw κ E hE₁₉ hEθ hEβ hθM V W₀ F ς₃ hς₀ hς hbox hF
    s₂ hdef a ha hc₁₂
  subst hCL hE₁₉ hEθ
  rw [le_div_iff₀ (by positivity)] at hς
  have hς' : 0 ≤ C.M * ς₃ := by positivity
  have hr₀ : 0 ≤ K₁ * (3 * C𝔟) * (C.M * ς₃) := by positivity
  have hsub₁ := CubeGrid.unionSites_mono (g := C.pi n ℓ.ord_le)
    (h𝒳.fieldCubes_subset_shrink hY₃ hdef.parameters)
  have hsub := hsub₁.trans (CubeGrid.unionSites_mono (Cubes.shrink_subset 1 Y₃))
  have hrow (c : LBond outerWalkSeq[h𝒳, hL, 𝔟, hw].toSeqDom)
      (hc : (C.cells c.scale c.2.1).centre (outerWalkSeq[h𝒳, hL, 𝔟, hw].lbondSite c) ∈
        (C.pi n ℓ.ord_le).unionSites
          (CubeSystem.fieldCubes (ℓ.chainFieldCentre P.toOperationParams 𝒳 Y₃) s₂)) :
      h𝒳.secondFieldRows hL 𝔟 hw W₀ V F.pairConfig c ∈ G.lieC ∧
        c.ac * ‖h𝒳.secondFieldRows hL 𝔟 hw W₀ V F.pairConfig c‖ ≤
          K₁ * (3 * C𝔟) * (C.M * ς₃) := by
    have h₁ : 0 ≤ C𝔟 * (C.M * ς₃) := by positivity
    have h₂ : C𝔟 * (C.M * ς₃) ≤ c₁ := by linarith
    obtain ⟨h₃, h₄⟩ := H rfl (U := V) hY₃ hbox h₁ h₂ h₁ h₂ h₁ h₂ c (hsub hc)
    exact ⟨h₃, h₄.trans_eq (by ring)⟩
  refine ⟨.of_isBoundedOn (hF.mono hsub₁) hrow (zero_le_one.trans ha) hr₀ hc₁₂, ?_⟩
  intro U α A hα hFU e' R' he' 𝔖 h𝔖
  have hS := h𝒳.isSourceRegion_outerWalkSeq hL 𝔟 hw
  have hbound : 𝔖.DecaysNearBoundary E.β U.toConfig
      (AdF1 F.gauge⁻¹ (h𝒳.secondField hL 𝔟 Y₃ s₂ E W₀ V F))
      ((C.pi n ℓ.ord_le).unionSites Y₂) (7 * (C.L ^ 𝔟.eMc * C.L ^ n)) n
      (boundaryFieldConst C.L E.C₁₉ E.θ * (K₁ * (3 * C𝔟)) *
        Real.exp (112 * κ - E.θ / 2 * C.M) * C.M * ς₃) := fun y hy hy' ↦
    (hS.unit_paramCubeField_le 𝔟.eMc_add_two_le hY₂ hEβ hθM hdef (hF.mono hsub₁) hrow
      (fun c hc ↦ Label.AreSmallOld.exists_mem_bondsMeeting_of_secondFieldRows_ne_zero hc) hr₀
      U.isGaugeField_toConfig hα hFU
      (fun h₀ x hx ↦ h𝒳.mem_support_of_sc_outerWalkSeq_ne_zero hL 𝔟 hw hY₂ hy hy' h₀ hx) 𝔖 h𝔖 hy hy' ((by
        have h₁ : 0 ≤ 16 * Real.exp (112 * κ) * (K₁ * (3 * C𝔟) * (C.M * ς₃)) := by positivity
        nlinarith : _ ≤ _).trans hc₁₂)).trans_eq (by ring)
  have hC₃₇ : 0 ≤ boundaryFieldConst C.L E.C₁₉ E.θ * (K₁ * (3 * C𝔟)) := by
    have := boundaryFieldConst_nonneg C.L hC₁₉ E.θ
    positivity
  refine ⟨hbound, fun hroom y hy hy' ↦ (hbound y hy hy').trans ?_,
    fun s D hs hγ c q b hc hq hb hroom ↦ ?_⟩
  · calc _ = boundaryFieldConst C.L E.C₁₉ E.θ * (K₁ * (3 * C𝔟)) * C.M *
          Real.exp (112 * κ - E.θ / 2 * C.M) * ς₃ * (1 / 4) ^ (n - 𝔖.D.toDomSeq.sc y) := by ring
      _ ≤ 1 * ς₃ * 1 := by
        gcongr
        exact pow_le_one₀ (by norm_num) (by norm_num)
      _ = ς₃ := by ring
  · refine hbound.isBoundarySmall_of_isAdmissible ?_ hs hγ hc hq ℓ.ord_le hb
      (le_trans (le_of_eq (by ring)) hroom)
    rw [h𝔖]
    exact hS.Ω_succ

/-! ### The trivial pair -/

/-- **The hypotheses of `lem:boundary-field-second` on the fields can be met** (Core
`lem:boundary-field-second`): they hold together at the trivial pair `(1, 0)` with the frame of
transformation `1`, over the gauge field `1`, with the reference data `1`, for all numbers `σ` and
`α ≥ 0` and all parameters which live on the cubes of `Y₃⁻`, if the radii of the families are
positive.  The remaining conditions of `exists_secondField_boundary` ask that `ς₃` be small. -/
theorem Label.AreSmallOld.secondField_boundary_hypotheses_one {C : CubeSystem} {n : ℕ}
    {ℓ : Label C n} {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
    (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳) (hL : 28 ≤ C.L) (𝔟 : BoundaryParams C G)
    (Y₃ : Finset (C.pi n ℓ.ord_le).Idx) {eW : ℕ} {hw : eW ≤ 𝔟.eMc} {κ : ℝ}
    {E : ParameterFamilies outerWalkSeq[h𝒳, hL, 𝔟, hw].toSeqDom hG C.eM n κ}
    (hc : 0 < E.ccube) (hE : 0 < E.cE) (hγ : 0 < E.γ) {s₂ : (C.pi n ℓ.ord_le).Idx → ℂ}
    (hs : CubeSystem.IsCubeParameters κ (ℓ.chainFieldCentre P.toOperationParams 𝒳 Y₃)
      (Cubes.shrink 1 Y₃) s₂) {K σ α : ℝ} (hK : 1 ≤ K) (hσ : 0 ≤ σ) (hα : 0 ≤ α)
    (V : Finset (Site C.size)) :
    h𝒳.IsFirstConfigNearBoxes hL 𝔟 Y₃ 1 (PairFrame.ofPair (1 : Config N C.size) 0).pairConfig K σ σ
        σ ∧
      (PairFrame.ofPair (1 : Config N C.size) 0).IsBoundedOn G ((C.pi n ℓ.ord_le).unionSites Y₃) ∧
      outerWalkSeq[h𝒳, hL, 𝔟, hw].IsCubeFieldDefined E
        (ℓ.chainFieldCentre P.toOperationParams 𝒳 Y₃) s₂ (.ofPair 1 0) (Cubes.shrink 1 Y₃) ∧
      (PairFrame.ofPair (1 : Config N C.size) 0).IsOverOn outerWalkSeq[h𝒳, hL, 𝔟, hw]
        (1 : GField G C.size).toConfig α 0 V := by
  refine ⟨?_, .of_gauge_eq_one _ rfl, DomainSeq.isCubeFieldDefined_one _ _ hs hc hE hγ, ?_⟩
  · rw [PairFrame.pairConfig_ofPair]
    exact .one hK hσ hσ hσ
  · rw [GField.toConfig_one]
    exact PairFrame.isOverOn_one rfl _ hα V

end CoreLean.WilsonLoop
