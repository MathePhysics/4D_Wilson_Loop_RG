module

public import CoreLean.WilsonLoop.Core.ChainCutoffs
public import CoreLean.WilsonLoop.Core.ChainFirstFields
public import CoreLean.WilsonLoop.Core.ChainPairSource
public import CoreLean.WilsonLoop.Core.PairQuadAdmissible

/-!
# The third field of the chain with parameters

Core `def:chain-fields` forms the field `𝐇₁` of the chain for the sequence of the label at the pair
of `Core/ChainPairSource.lean`, the configuration `c₂` continued to `𝒲₂` by `U₂` with its current,
for the data `𝖵^{(0)}[𝐔]` against the averages of this configuration.  No value is subtracted, and
the source is `𝔧` of `eq:cut-source`.

## Main definitions

* `PairFrame.pairEntry`: the second entry of the pair of a frame.
* `Label.AreSmallOld.smoothPairSource`: the source `𝔧`, with the functions `θ`, `θ₁` of the Core.
* `Label.thirdFieldRows`: the constraint field of `𝐇₁`.
* `Label.AreSmallOld.thirdField`: the field `𝐇₁`.

## Main statements

* `PairFrame.pairEntry_eq_cast`: the second entry of the pair of a frame is the one with which
  upstream's functions with parameters are formed.
* `Label.thirdFieldRows_apply`: the constraint field is `(i a_j)⁻¹ log(V(c) V₀(c)⁻¹)` where the
  factors `m_j` are `1`.
* `Label.AreSmallOld.thirdField_eq_of_cutPair`: the field at the pair of `def:chain-fields`.
* `Label.AreSmallOld.thirdField_congr`: the field depends on the pair in the domain `Y₂` only, and
  not on the frame.

## Implementation notes

* **The block size of the walks** `M_w = L^{eW}` is a parameter, as for the first two fields
  (`Core/ChainFirstFields.lean`): the families are those of the sequence of the label read with this
  block size, `ℓ.toDomainSeq.reblock eW hw`.
* **The parameters** `s₁` live on the cubes of `Y₂⁻`, and the centre consists of the cubes of `Y₂`
  with a point in common with a set `X^{∼-2}` (`Label.labelFieldCentre`,
  `Label.IsChainParameters`).
* **The frame** `F₁` is that of the pair `(𝐔₂, 𝐉)` with `𝐔₂ = Label.cutPairConfig` and
  `𝐉 = Label.cutPairEntry`; the field reads the pair through the frame, as `𝐇₃` and `𝐇₂` do.  If the
  frame gives this pair in `Y₂`, the source and the averages are those of `(𝐔₂, 𝐉)`
  (`Label.AreSmallOld.thirdField_eq_of_cutPair`).  That the pair has a frame is
  `lem:boundary-field-third`, and that its quadruple is admissible is `lem:glued-admissible`; the
  statements ask for the latter (`DomainSeq.IsCubeFieldDefined`).
* **The averages** `𝖵^{(0)}_{c₂}` are those of the configuration `𝐔₂`: the bonds with both ends in a
  set `X^{∼-1}` include bonds in `𝒲₂`, where `c₂` is not defined.

## References

* Core `def:chain-fields`, `eq:chain-fields`, `eq:cut-source`, `lem:boundary-field-third`,
  `prop:parameter-field`(iv), (vi), (vii).
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedGauge SequenceIndex

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-! ### The second entry of the pair of a frame -/

namespace PairFrame

section

variable {m : ℕ} [NeZero m] {G : GaugeGroup N} {X : Finset (Site m)} {F F' : PairFrame N m}

/-- **The second entry of the pair of a frame** (Core `def:chain-entries`(i)): the transform by `k`
of `D^*K + Dψ + p`, with the differences at the configuration `W` of the frame and the spacing
`a`. -/
def pairEntry (a : ℂ) (F : PairFrame N m) : Form1 N m :=
  AdF1 F.gauge (SecondEntryForms.secondEntry ⟨F.K, F.ψ, F.p⟩ a F.config)

/-- The second entry of the pair of a frame is that of the transforms of its forms, with the
differences at the configuration of the pair. -/
theorem pairEntry_eq (a : ℂ) (F : PairFrame N m) : F.pairEntry a =
    Ds2 a F.pairConfig (AdF2 F.gauge F.K) + D0 a F.pairConfig (AdF0 F.gauge F.ψ) +
      AdF1 F.gauge F.p := by
  rw [pairConfig, Ds2_gauge, D0_gauge]
  funext μ x
  simp only [pairEntry, SecondEntryForms.secondEntry, AdF1, Pi.add_apply, Ad_add]

omit [NeZero m] in
/-- A frame is a frame of its pair. -/
theorem AgreeOn.refl (F : PairFrame N m) : PairFrame.AgreeOn G X F F where
  config _ _ _ _ := rfl
  p _ _ _ _ := rfl
  ψ _ _ := rfl
  K _ _ _ _ _ _ _ := rfl
  mem_complexified _ _ := by
    rw [inv_mul_cancel]
    exact one_mem _
  norm_Ad_le _ _ Z := by
    rw [inv_mul_cancel, Ad_one]
    linarith [norm_nonneg Z]

/-- **Frames of one pair on `X` have one second entry at the interior bonds of `X`.** -/
theorem AgreeOn.pairEntry_eq (h : PairFrame.AgreeOn G X F F') (a : ℂ) {b : Fin 4 × Site m}
    (hb : b ∈ innerBondsIn X) : F.pairEntry a b.1 b.2 = F'.pairEntry a b.1 b.2 := by
  have hb' := innerBondsIn_subset_bondsIn X hb
  obtain ⟨h₁, h₂⟩ := mem_bondsIn.1 hb'
  rw [PairFrame.pairEntry_eq, PairFrame.pairEntry_eq]
  simp only [Pi.add_apply]
  rw [Ds2_congr a h.eqOnBondsIn _ hb, D0_congr a h.eqOnBondsIn _ hb',
    SecondEntryForms.Ds2_congr_K a _ (K := AdF2 F'.gauge F'.K) (fun x μ ν hx ↦ ?_) hb]
  · refine congrArg₂ (· + ·) (congrArg (_ + ·) ?_) (h.p _ _ h₁ h₂)
    simp only [D0, Dfw, AdF0, h.ψ _ h₁, h.ψ _ h₂]
  · obtain ⟨h₀, h₁, h₂, h₃⟩ := plaqCorners_subset_iff.1 hx
    exact h.K μ ν x h₀ h₁ h₂ h₃

end

/-- **The second entry of the pair of a frame is the one of upstream's quadruple**, with which the
functions with parameters are formed, transformed by the gauge transformation of the frame. -/
theorem pairEntry_eq_cast {S : Scales} {e R : ℕ} {he : e ≤ S.mT} [NeZero R]
    (D : DomainSeq S e he R) (F : PairFrame N S.size) :
    Form1.cast D.size_eq_N0 (F.pairEntry (S.spacing 0 : ℂ)) =
      AdF1 (F.toGauge D) (F.toQuad D).J := by
  have key (m : ℕ) [NeZero m] (h : S.size = m) : Form1.cast h (F.pairEntry (S.spacing 0 : ℂ)) =
      AdF1 (fun x ↦ F.gauge (x.cast h.symm)) (Ds2 (S.spacing 0 : ℂ) (F.config.cast h)
        (fun μ ν x ↦ F.K μ ν (x.cast h.symm)) + D0 (S.spacing 0 : ℂ) (F.config.cast h)
          (fun x ↦ F.ψ (x.cast h.symm)) + Form1.cast h F.p) := by
    subst h
    rfl
  rw [key, WalkFamilies.Quad.J, PairConcrete.aC, D.a0_toSeqDom]
  rfl

end PairFrame

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {G : GaugeGroup N}

/-- **The bonds on which the constraint field of `𝐇₁` is taken** (Core `def:chain-fields`): the
bonds of `T^{(i)}` with both ends in a set `X^{∼-1}`, `X ∈ 𝒳`. -/
def interiorBonds (ℓ : Label C n) (𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)) (i : ℕ)
    (hi : i ≤ C.k) : Finset (Fin 4 × Site (C.cellNum i)) :=
  𝒳.biUnion fun X ↦ C.bondsWithin i hi (ℓ.componentInterior X)

/-- **The constraint field `𝖻(𝖵^{(0)}[𝐔], 𝖵^{(0)}_{c₂})` of `𝐇₁`** (Core `eq:chain-fields`), on the
bonds of the layers of the sequence of the label, for the data `V₀ = 𝖵^{(0)}[𝐔]`
(`Label.ChainCentre.pairLabelData`) and the averages of the configuration `U₂` of the pair of the
third field.  By definition it is zero on the bonds which do not have both ends in a set `X^{∼-1}`,
`X ∈ 𝒳`. -/
def thirdFieldRows (ℓ : Label C n) {eW : ℕ} (hw : eW ≤ C.eM)
    (𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx))
    (V₀ : ComplexData N C.toScales) (U₂ : Config N C.size) :
    LBond (ℓ.toDomainSeq.reblock eW hw).toSeqDom → Mat :=
  (ℓ.toDomainSeq.reblock eW hw).cutRows (ℓ.interiorBonds 𝒳)
    (principalConstraintField (ℓ.toDomainSeq.reblock eW hw).toSeqDom
      (V₀.toLayer (ℓ.toDomainSeq.reblock eW hw))
      (ComplexData.toLayer (ℓ.toDomainSeq.reblock eW hw) (C.complexAverages U₂)))

/-- The sets `X^{∼-d}` are unions of cells of the order `n`: they are unions of cubes of `𝗋_n`. -/
theorem isUnion_cells_componentInterior (X : Finset (C.pi n ℓ.ord_le).Idx) (d : ℕ) :
    (C.cells n ℓ.ord_le).IsUnion (ℓ.componentInterior X d) :=
  (CubeGrid.isUnion_shrinkSites _ _).of_dvd (C.cells_side_dvd_r ℓ.ord_le)

variable [NeZero N]

/-- **The source `𝔧` of the third field at a pair** (Core `eq:cut-source`), with the functions `θ`
and `θ₁` of `def:chain-fields`, the smoothed indicators of the neighbourhoods of `𝒲₂` of the radii
`11/2 M_c a_h` and `15/2 M_c a_h`. -/
def AreSmallOld.smoothPairSource (h𝒳 : ℓ.AreSmallOld P 𝒳) (𝔟 : BoundaryParams C G)
    (hL : 28 ≤ C.L) (U : Config N C.size) (J : Form1 N C.size) : Form1 N C.size :=
  h𝒳.pairSource 𝔟 hL (ℓ.chainCutoff P 𝒳 𝔟.eMc (11 / 2)) (ℓ.chainCutoff P 𝒳 𝔟.eMc (15 / 2)) U J

/-- **The field `𝐇₁ = 𝓗^{(0)}_𝔧(s₁; 𝖻(𝖵^{(0)}[𝐔], 𝖵^{(0)}_{c₂}))`** (Core `eq:chain-fields`): the
function `𝓗(s; 𝔟)` of the sequence of the label at the pair of the third field, with the source `𝔧`
of `eq:cut-source` in the place of the second entry, and no value subtracted.  The pair is the
transform by `𝗄₂` of the pair of the frame `F₁`, and the function is formed in this frame, "with the
transformed constraint field and source" (`ParameterFamilies.framedSourceSolution`).  Its centre is
in `Y₂`, and its parameters `s₁` live on the cubes of `Y₂⁻` (`Label.IsChainParameters`). -/
def AreSmallOld.thirdField (h𝒳 : ℓ.AreSmallOld P 𝒳) (hL : 28 ≤ C.L)
    (𝔟 : BoundaryParams C G) {hG : G.LieInput} {κ : ℝ} {eW : ℕ} {hw : eW ≤ C.eM}
    (Y₂ : Finset (C.pi n ℓ.ord_le).Idx)
    (s₁ : (C.pi n ℓ.ord_le).Idx → ℂ)
    (E : ParameterFamilies (ℓ.toDomainSeq.reblock eW hw).toSeqDom hG C.eM n κ)
    (V₀ : ComplexData N C.toScales) (F₁ : PairFrame N C.size) : Form1 N C.size :=
  (ℓ.toDomainSeq.reblock eW hw).paramCubeSourceField E (ℓ.labelFieldCentre 𝒳 Y₂) s₁ F₁
    (h𝒳.smoothPairSource 𝔟 hL F₁.pairConfig (F₁.pairEntry (C.spacing 0 : ℂ)))
    (ℓ.thirdFieldRows hw 𝒳 V₀ F₁.pairConfig)

/-- **The constraint field of `𝐇₁` is `(i a_j)⁻¹ log(𝖵^{(0)}[𝐔](c) 𝖵^{(0)}_{c₂}(c)⁻¹)`** on the
bonds in a set `X^{∼-1}` which have both ends in the domain `Ω_j` of their layer, where the factors
`m_j` are `1` (Core `eq:constraint-field`). -/
theorem thirdFieldRows_apply {eW : ℕ} {hw : eW ≤ C.eM} {V₀ : ComplexData N C.toScales}
    {U₂ : Config N C.size} {c : LBond (ℓ.toDomainSeq.reblock eW hw).toSeqDom}
    (h : (c.1.2.2, (ℓ.toDomainSeq.reblock eW hw).lbondSite c) ∈ ℓ.interiorBonds 𝒳 c.scale c.2.1)
    (h₀ : (C.cells c.scale c.2.1).centre ((ℓ.toDomainSeq.reblock eW hw).lbondSite c) ∈
      ℓ.Ω c.scale)
    (h₁ : (C.cells c.scale c.2.1).centre
      ((ℓ.toDomainSeq.reblock eW hw).lbondSite c + unit _ c.1.2.2) ∈ ℓ.Ω c.scale) :
    ℓ.thirdFieldRows hw 𝒳 V₀ U₂ c = (Complex.I * (c.ac : ℂ))⁻¹ • Logarithm.principalLog
      ((V₀.toLayer (ℓ.toDomainSeq.reblock eW hw) c *
        (ComplexData.toLayer (ℓ.toDomainSeq.reblock eW hw) (C.complexAverages U₂) c)⁻¹ :
          (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat) :=
  (ite_eq_left h).trans (ComplexData.principalConstraintField_toLayer_eq _ _ h₀ h₁)

namespace AreSmallOld

variable {h𝒳 : ℓ.AreSmallOld P 𝒳} {hL : 28 ≤ C.L} {𝔟 : BoundaryParams C G}
  {V₀ V₀' : ComplexData N C.toScales} {U₂ U₂' : Config N C.size}
  {Y : Finset (C.pi n ℓ.ord_le).Idx}

omit [NeZero N] in
/-- **The constraint field of `𝐇₁` reads the configuration in `Y₂`**, and the data `𝖵^{(0)}` at the
bonds of the layers with both ends in a set `X^{∼-1}`, `X ⊆ Y₂`, at the bonds of the layers which
begin in `Y₂` (Core, after `def:chain-fields`). -/
theorem thirdFieldRows_congr {eW : ℕ} {hw : eW ≤ C.eM}
    (hY : ∀ X ∈ 𝒳, (X ∩ Y).Nonempty → X ⊆ Y)
    (hV : ∀ X ∈ 𝒳, X ⊆ Y → ∀ i hi, ∀ b ∈ ℓ.toDomainSeq.layerBonds i hi,
      b ∈ C.bondsWithin i hi (ℓ.componentInterior X) → V₀ i b.1 b.2 = V₀' i b.1 b.2)
    (hU : EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites Y) U₂ U₂')
    {c : LBond (ℓ.toDomainSeq.reblock eW hw).toSeqDom}
    (hc : (C.cells c.scale c.2.1).centre ((ℓ.toDomainSeq.reblock eW hw).lbondSite c) ∈
      (C.pi n ℓ.ord_le).unionSites Y) :
    ℓ.thirdFieldRows hw 𝒳 V₀ U₂ c = ℓ.thirdFieldRows hw 𝒳 V₀' U₂' c := by
  unfold thirdFieldRows DomainSeq.cutRows
  refine ite_congr rfl (fun h ↦ ?_) fun _ ↦ rfl
  have hin : c.scale ≤ n := DomainSeq.le_of_mem_layerBonds (ℓ.Ω_of_lt (n + 1) n.lt_succ_self)
    ((ℓ.toDomainSeq.reblock eW hw).mem_layerBonds_lbondSite c)
  obtain ⟨X, hX, hbX⟩ := mem_biUnion.1 h
  have hbX' := Scales.bondsWithin_mono (componentInterior_subset X) hbX
  have hXY := hY X hX ⟨_, mem_inter.2 ⟨CubeGrid.mem_unionSites.1 (Scales.mem_bondsWithin.1 hbX').1,
    CubeGrid.mem_unionSites.1 hc⟩⟩
  refine ComplexData.principalConstraintField_toLayer_congr
    ((isUnion_cells_componentInterior X 1).of_dvd
      (Scales.cells_side_dvd_cells c.2.1 ℓ.ord_le hin)) hbX
    (fun i hi _ ↦ hV X hX hXY i hi) fun i hi hi' b _ hb ↦ ?_
  exact Scales.complexAverages_congr (isUnion_cells_unionSites ℓ X)
    (hU.mono (CubeGrid.unionSites_mono hXY)) (hi'.trans hin)
      (Scales.bondsWithin_mono (componentInterior_subset (ℓ := ℓ) X) hb)

section FieldCongr

variable {hG : G.LieInput} {κ : ℝ} {eW : ℕ} {hw : eW ≤ C.eM} {t t' : (C.pi n ℓ.ord_le).Idx → ℂ}
  {F F' : PairFrame N C.size}
  {E : ParameterFamilies (ℓ.toDomainSeq.reblock eW hw).toSeqDom hG C.eM n κ}

/-- The cubes of a field with its centre at the sets `X^{∼-2}` in `Y` and its parameters on `Y⁻` lie
in `Y`. -/
theorem unionSites_labelFieldCubes_subset (h : CubeSystem.IsCubeParameters κ
      (ℓ.labelFieldCentre 𝒳 Y) (Cubes.shrink 1 Y) t) :
    (C.pi n ℓ.ord_le).unionSites (CubeSystem.fieldCubes (ℓ.labelFieldCentre 𝒳 Y) t) ⊆
      (C.pi n ℓ.ord_le).unionSites Y :=
  CubeGrid.unionSites_mono <| h.fieldCubes_subset.trans <|
    union_subset inter_subset_left (Cubes.shrink_subset 1 Y)

/-- **The field `𝐇₁` at its pair** (Core `def:chain-fields`): for a frame whose pair in `Y₂`, here
`Y`, consists of the configuration `𝐔₂` which is `c₂` on the bonds of `𝒴` and `U₂` on the other
bonds, and of the second entry `𝐉 = θJ_𝖢 + (1 - θ)𝕁₂`, the source and the averages in `𝐇₁` are those
of `(𝐔₂, 𝐉)`. -/
theorem thirdField_eq_of_cutPair {c₂ : Config N C.size} {J₂ : Form1 N C.size} (he : 1 ≤ 𝔟.eMc)
    (hY : ∀ X ∈ 𝒳, (X ∩ Y).Nonempty → X ⊆ Y)
    (h : (ℓ.toDomainSeq.reblock eW hw).IsCubeFieldDefined E
      (ℓ.labelFieldCentre 𝒳 Y) t F (Cubes.shrink 1 Y))
    (hU : EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites Y) F.pairConfig (ℓ.cutPairConfig P 𝒳 c₂ U₂))
    (hJ : ∀ b ∈ innerBondsIn ((C.pi n ℓ.ord_le).unionSites Y),
      F.pairEntry (C.spacing 0 : ℂ) b.1 b.2 =
        ℓ.cutPairEntry P 𝒳 hG (ℓ.chainCutoff P 𝒳 𝔟.eMc (11 / 2)) c₂ U₂ J₂ b.1 b.2)
    (h𝔟 : (ℓ.toDomainSeq.reblock eW hw).IsSmallCubeSource E (ℓ.labelFieldCentre 𝒳 Y) t F 16
      (h𝒳.smoothPairSource 𝔟 hL F.pairConfig (F.pairEntry (C.spacing 0 : ℂ)))
      (ℓ.thirdFieldRows hw 𝒳 V₀ F.pairConfig))
    (h𝔟' : (ℓ.toDomainSeq.reblock eW hw).IsSmallCubeSource E (ℓ.labelFieldCentre 𝒳 Y) t F 1
      (h𝒳.smoothPairSource 𝔟 hL (ℓ.cutPairConfig P 𝒳 c₂ U₂)
        (ℓ.cutPairEntry P 𝒳 hG (ℓ.chainCutoff P 𝒳 𝔟.eMc (11 / 2)) c₂ U₂ J₂))
      (ℓ.thirdFieldRows hw 𝒳 V₀ (ℓ.cutPairConfig P 𝒳 c₂ U₂))) :
    h𝒳.thirdField hL 𝔟 Y t E V₀ F =
      (ℓ.toDomainSeq.reblock eW hw).paramCubeSourceField E (ℓ.labelFieldCentre 𝒳 Y) t F
        (h𝒳.smoothPairSource 𝔟 hL (ℓ.cutPairConfig P 𝒳 c₂ U₂)
          (ℓ.cutPairEntry P 𝒳 hG (ℓ.chainCutoff P 𝒳 𝔟.eMc (11 / 2)) c₂ U₂ J₂))
        (ℓ.thirdFieldRows hw 𝒳 V₀ (ℓ.cutPairConfig P 𝒳 c₂ U₂)) :=
  DomainSeq.paramCubeSourceField_eq h h (fun _ _ ↦ rfl) (.refl F)
    (fun μ _ hx ↦ pairSource_congr isChainCut_chainCutoff he hY hU hJ
      (unionSites_labelFieldCubes_subset h.parameters hx) μ)
    (fun _ hc ↦ thirdFieldRows_congr hY (fun _ _ _ _ _ _ _ _ ↦ rfl) hU
      (unionSites_labelFieldCubes_subset h.parameters hc)) h𝔟 h𝔟'

/-- **The field `𝐇₁` depends on the pair in `Y₂` only** (Core, after `def:chain-fields`, with
`prop:parameter-field`(iv), (vi), (vii)), here `Y`: it is the same for two frames of one pair on the
sites of `Y₂`, the same data `𝖵^{(0)}` on the bonds of the layers in the sets `X^{∼-1}` in `Y₂`, and
the same parameters off the centre.  The parameters live on `Y₂⁻`. -/
theorem thirdField_congr (he : 1 ≤ 𝔟.eMc)
    (hY : ∀ X ∈ 𝒳, (X ∩ Y).Nonempty → X ⊆ Y)
    (h : (ℓ.toDomainSeq.reblock eW hw).IsCubeFieldDefined E
      (ℓ.labelFieldCentre 𝒳 Y) t F (Cubes.shrink 1 Y))
    (h' : (ℓ.toDomainSeq.reblock eW hw).IsCubeFieldDefined E
      (ℓ.labelFieldCentre 𝒳 Y) t' F' (Cubes.shrink 1 Y))
    (hs : ∀ i ∉ ℓ.labelFieldCentre 𝒳 Y, t i = t' i)
    (hV : ∀ X ∈ 𝒳, X ⊆ Y → ∀ i hi, ∀ b ∈ ℓ.toDomainSeq.layerBonds i hi,
      b ∈ C.bondsWithin i hi (ℓ.componentInterior X) → V₀ i b.1 b.2 = V₀' i b.1 b.2)
    (hF : PairFrame.AgreeOn G ((C.pi n ℓ.ord_le).unionSites Y) F F')
    (h𝔟 : (ℓ.toDomainSeq.reblock eW hw).IsSmallCubeSource E (ℓ.labelFieldCentre 𝒳 Y) t F 16
      (h𝒳.smoothPairSource 𝔟 hL F.pairConfig (F.pairEntry (C.spacing 0 : ℂ)))
      (ℓ.thirdFieldRows hw 𝒳 V₀ F.pairConfig))
    (h𝔟' : (ℓ.toDomainSeq.reblock eW hw).IsSmallCubeSource E (ℓ.labelFieldCentre 𝒳 Y) t' F' 1
      (h𝒳.smoothPairSource 𝔟 hL F'.pairConfig (F'.pairEntry (C.spacing 0 : ℂ)))
      (ℓ.thirdFieldRows hw 𝒳 V₀' F'.pairConfig)) :
    h𝒳.thirdField hL 𝔟 Y t E V₀ F = h𝒳.thirdField hL 𝔟 Y t' E V₀' F' := by
  have hsub := unionSites_labelFieldCubes_subset h.parameters
  exact DomainSeq.paramCubeSourceField_eq h h' hs (hF.mono hsub)
    (fun μ x hx ↦ pairSource_congr isChainCut_chainCutoff he hY hF.eqOnBondsIn
      (fun _ hb ↦ hF.pairEntry_eq _ hb) (hsub hx) μ)
    (fun _ hc ↦ thirdFieldRows_congr hY hV hF.eqOnBondsIn (hsub hc)) h𝔟 h𝔟'

end FieldCongr

end AreSmallOld

end Label

end CoreLean.WilsonLoop
