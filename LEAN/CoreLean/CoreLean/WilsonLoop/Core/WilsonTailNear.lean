module

public import CoreLean.WilsonLoop.Core.CentredMinimiserPairBound
public import CoreLean.WilsonLoop.Core.WilsonPartMoves
public import CoreLean.WilsonLoop.Core.WilsonTailPairData

/-!
# The configurations of the Wilson part are minimisers near regular data

The brackets of `lem:wilson-tail-complex` compare minimisers at complex data which are near regular
data (`DomainSeq.IsCentredMinimiserNear`).  This file shows it for the five configurations of
`def:wilson-part` at a pair, where they are defined and move from the centres at the gauge field of
the base (`lem:wilson-configurations`).

A minimiser about a centre is defined only where the rows of its data lie in the polydisc of the
centre.  So its data are a move of the regular data by at most the radius, and nothing else is
needed for `c₁`, `c₃^full`, `c^{(0)}_X` and `U_{n,X}`.  The polydisc of the box has a fixed radius;
there the size of the move is the one of `prop:box-pair`.

## Main statements

* `CoreLean.WilsonLoop.DomainSeq.IsCentredMinimiserDefined.isMoveOn`: the data at which a minimiser
  is defined are a move of the data of the centre by at most the radius.
* `CoreLean.WilsonLoop.DomainSeq.IsCentreAt.isCentredMinimiserNear`: such a minimiser is one near
  regular data.
* `CoreLean.WilsonLoop.Label.AreSmallOld.IsWilsonPartNear`: the five configurations are minimisers
  near regular data.
* `CoreLean.WilsonLoop.Label.AreSmallOld.HasWilsonPartMoves.isWilsonPartNear`: this holds where the
  configurations are defined and move from the centres.

## References

* Core, `lem:wilson-tail-complex`, `lem:wilson-configurations`, `def:wilson-part`,
  `def:chain-pair`(ii), `prop:box-pair`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

section Defined

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R}
  {hG : G.LieInput} {W : Finset (Site S.size)}

/-- **The data at which a minimiser is defined are a move of those of its centre** (Core,
`def:chain-pair`(ii)), by at most the radius of the polydisc, on the bonds of the layers in the
support. -/
theorem DomainSeq.IsCentredMinimiserDefined.isMoveOn {a₀v : ℝ} {Z : MinimiserCentre G S}
    {V : ComplexData N S} (h : D.IsCentredMinimiserDefined hG W a₀v Z V) (i : ℕ) (hi : i ≤ S.k) :
    G.IsMoveOn (D.layerBonds i hi ∩ S.bondsWithin i hi W) (Z.data.toComplex i) Z.radius (V i) := by
  intro b hb
  obtain ⟨hb, hbW⟩ := mem_inter.1 hb
  let c := D.toLBond hi b hb
  refine ⟨_, h.layerRows_mem.1 c, (norm_le_pi_norm _ c).trans h.layerRows_mem.2, ?_⟩
  have := expU_I_smul_layerRows_mul (h.norm_mul_inv_sub_one_lt c)
  rw [ComplexData.toLayer_toLBond, ComplexData.piecewise_apply_of_mem hi hbW] at this
  refine this.symm.trans (congrArg _ ?_)
  rw [← ComplexData.toLayer_toComplex, ComplexData.toLayer_toLBond]

variable [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r} {L : ℕ}
  {K : MinimiserConstants G r L} {Kd : BackgroundFieldNumbers}

/-- **A minimiser about a centre is one near regular data where it is defined and its data are a
small move of those of the centre** (Core, `lem:wilson-tail-complex`, `def:chain-pair`(ii)): if the
data of the centre are regular with the constant `ε`, and the move is at most `C_dε`.  The radius
of the centre is arbitrary, as for the box. -/
theorem DomainSeq.IsCentreAt.isCentredMinimiserNear_of_isMoveOn {V₀ : Data G S}
    {Z : MinimiserCentre G S} {V : ComplexData N S} {ε ε' : ℝ}
    (hZ : D.IsCentreAt hr hG W K.a₀v K.a₁v Kd ε' V₀ Z) (hD : K.Fits D)
    (hM : L * K.R₂ * K.M₁ ≤ S.L ^ e) (hR : 27 ≤ R)
    (hW : ∃ (heM₁ : K.eM₁ ≤ S.mT + S.k) (W' : D.Support K.eM₁ heM₁ K.R₂), W'.sites = W)
    (hV₀ : IsRegularData hr D W V₀ ε)
    (hV : ∀ i hi, G.IsMoveOn (D.layerBonds i hi ∩ S.bondsWithin i hi W) (V₀.toComplex i)
      (Kd.Cd * ε) (V i))
    (hdef : D.IsCentredMinimiserDefined hG W K.a₀v Z V) :
    D.IsCentredMinimiserNear K Kd hr hG W (fun i hi ↦ D.layerBonds i hi ∩ S.bondsWithin i hi W) ε
      V₀ Z V where
  fits := hD
  mul_le := hM
  le_R := hR
  support := hW
  regular := hV₀
  centre := ⟨ε', hZ⟩
  layerBonds_subset _ _ := subset_rfl
  move := hV
  defined := hdef

/-- **A minimiser about a centre is one near regular data where it is defined** (Core,
`lem:wilson-tail-complex`, `def:chain-pair`(ii)): if the radius `C_dε'` of the centre has
`ε' ≤ ε`, and its data are regular with the constant `ε`. -/
theorem DomainSeq.IsCentreAt.isCentredMinimiserNear {V₀ : Data G S} {Z : MinimiserCentre G S}
    {V : ComplexData N S} {ε ε' : ℝ} (hZ : D.IsCentreAt hr hG W K.a₀v K.a₁v Kd ε' V₀ Z)
    (hD : K.Fits D) (hM : L * K.R₂ * K.M₁ ≤ S.L ^ e) (hR : 27 ≤ R)
    (hW : ∃ (heM₁ : K.eM₁ ≤ S.mT + S.k) (W' : D.Support K.eM₁ heM₁ K.R₂), W'.sites = W)
    (hV₀ : IsRegularData hr D W V₀ ε) (hε : ε' ≤ ε)
    (hdef : D.IsCentredMinimiserDefined hG W K.a₀v Z V) :
    D.IsCentredMinimiserNear K Kd hr hG W (fun i hi ↦ D.layerBonds i hi ∩ S.bondsWithin i hi W) ε
      V₀ Z V :=
  hZ.isCentredMinimiserNear_of_isMoveOn hD hM hR hW hV₀ (fun i hi ↦
    (hZ.data_eq ▸ hdef.isMoveOn i hi).mono subset_rfl (hZ.radius_eq.trans_le
      (mul_le_mul_of_nonneg_left hε (zero_le_one.trans Kd.one_le_Cd)))) hdef

end Defined

variable [CompactSpace G.carrier]

/-! ### The data of the label off the component -/

namespace Label.IsSmallOld

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L)
  (𝔫 : StageNumbers C G)

omit [NeZero N] in
/-- **The recursion leaves the real data at a bond which belongs to no `𝖻(D_j)`** (Core,
`def:label-data`(iii)): if a bond is in none of the sets `𝖻(D_j)`, `j ≥ h + m`, the datum of the
stage `m` there is that of the last stage. -/
theorem realLabelData_apply_of_forall_notMem (W : Data G C.toScales)
    (B : ℓ.StageCoordinates P.toOperationParams X 𝔫.cubeTest.hG) (m : ℕ) {i : ℕ}
    {b : Fin 4 × Site (C.cellNum i)}
    (hb : ∀ m' (hm' : P.oldOrder n + m' < n) (e : i = P.oldOrder n + m'),
      (b.1, b.2.cast (congrArg C.cellNum e)) ∉
        ℓ.stageFineBonds P.toOperationParams X (P.oldOrder n + m') hm') :
    hX.realLabelData hL 𝔫 W B m i b.1 b.2 = W i b.1 b.2 := by
  by_cases hm : P.oldOrder n + m < n
  · rw [hX.realLabelData_of_lt hL 𝔫 hm, realStageStep]
    refine Eq.trans ?_ (realLabelData_apply_of_forall_notMem W B (m + 1) hb)
    rcases eq_or_ne i (P.oldOrder n + m) with rfl | hij
    · refine stageFieldData_apply_of_notMem fun hmem ↦ ?_
      rw [hX.fine_stageCoordinateSets] at hmem
      exact hb m hm rfl ((mem_map' _).1 hmem)
    · exact congrFun₂ (stageFieldData_of_ne hij) _ _
  · rw [hX.realLabelData_of_not_lt hL 𝔫 hm]
termination_by n - m
decreasing_by omega

/-- **Off `X` the data of the label are those of its centre** (Core, `def:label-data`(i), (iii)): on
the bonds of the layers of `𝒮^X_0` which do not lie in `X` both are `1`.  So the data of the stage
`0` may be read on the bonds in `X` only. -/
theorem piecewise_pairLabelData_toLayer {Z : ℓ.RealCentre P.toOperationParams X 𝔫.cubeTest.hG}
    {Vn Vn' : Config N (C.cellNum n)} {V₀ V₀' : ComplexData N C.toScales}
    {B B' : ∀ i, Fin 4 × Site (C.cellNum i) → Matrix (Fin N) (Fin N) ℂ}
    {F F' : ComplexData N C.toScales}
    (hZ : Z.data.toComplex = hX.lastStageData hL 𝔫 Vn' V₀' B' F')
    (A : StageForms N C n P.toOperationParams) :
    ((ComplexData.piecewise (fun i hi ↦ C.bondsWithin i hi ((C.pi n ℓ.ord_le).unionSites X))
      (hX.pairLabelData hL 𝔫 Z (hX.lastStageData hL 𝔫 Vn V₀ B F) A 0)
        (hX.realLabelData hL 𝔫 Z.data Z.coord 0).toComplex).toLayer (hX.stageLocalSeq hL 𝔫 0)) =
      (hX.pairLabelData hL 𝔫 Z (hX.lastStageData hL 𝔫 Vn V₀ B F) A 0).toLayer
        (hX.stageLocalSeq hL 𝔫 0) := by
  refine ComplexData.toLayer_eq_toLayer_iff.2 fun i hi b hb ↦ ?_
  by_cases hbX : b ∈ C.bondsWithin i hi ((C.pi n ℓ.ord_le).unionSites X)
  · rw [ComplexData.piecewise_apply_of_mem hi hbX]
  have hbf : ∀ m' (hm' : P.oldOrder n + m' < n) (e : i = P.oldOrder n + m'),
      (b.1, b.2.cast (congrArg C.cellNum e)) ∉
        ℓ.stageFineBonds P.toOperationParams X (P.oldOrder n + m') hm' := fun m' hm' e h ↦ by
    subst e
    exact hbX (hX.stageFineBonds_subset_bondsWithin _ hm' h)
  rw [ComplexData.piecewise_apply_of_notMem hi hbX,
    (hX.pairLabelData_apply_of_forall_notMem hL 𝔫 Z _ A (Nat.zero_le _) hi hb hbf).2]
  refine (congrArg Subtype.val (hX.realLabelData_apply_of_forall_notMem hL 𝔫 Z.data Z.coord 0
    hbf)).trans ((congrFun₂ (congrFun hZ i) b.1 b.2).trans ?_)
  have h' : b ∉ hX.stageDataBonds hL 𝔫 P.depth i hi := fun h ↦ hbX (mem_inter.1 h).2
  rw [lastStageData, lastStageData, ComplexData.piecewise_apply_of_notMem hi h',
    ComplexData.piecewise_apply_of_notMem hi h']

end Label.IsSmallOld

/-! ### The five configurations -/

namespace Label.AreSmallOld

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳)
  (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)
  (R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)) (s : ℝ)
  {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ 𝒳)
  (𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG)
  (f : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n P.toOperationParams G)

local notation "W" => CubeGrid.unionSites (C.pi n ℓ.ord_le) X
local notation "Y₁" => Label.bodyDomain ℓ X 0
local notation "Y₃" => Label.bodyDomain ℓ X 2
local notation "D" => Label.labelSeqOn ℓ (StageNumbers.toBoundaryParams 𝔫) W
local notation "B" => Label.labelSeqOn ℓ (StageNumbers.toBoundaryParams 𝔫) Y₁
local notation "E" => h𝒳.newSeqOn (StageNumbers.toBoundaryParams 𝔫) hL Y₃
local notation "S" => 𝔫.cubeTest.freeSeq n ℓ.ord_le W

/-- **The configurations of the Wilson part at a pair are minimisers near regular data** (Core,
`lem:wilson-tail-complex`, `def:wilson-part`), at the configuration `𝐔`, the fields `f` and the
forms `𝐇₁`, `𝐇₂`, `𝐇₃`, with the constant `ε`: the regular data are those of the centres at the
gauge field `U₀` of the base (`DomainSeq.IsCentredMinimiserNear`), and the complex data those of the
configurations at the pair. -/
structure IsWilsonPartNear {r : ℝ} {L : ℕ} (K : MinimiserConstants G r L)
    (Kd : BackgroundFieldNumbers) (hr : G.IsLogRadius r) (hG : G.LieInput) (ε : ℝ)
    (U₀ : GField G C.size) (U : Config N C.size) (H₁ H₂ H₃ : Form1 N C.size) : Prop where
  /-- The configuration `c₁`. -/
  body : (B).IsCentredMinimiserNear K Kd hr hG (Y₁ ∩ ℓ.chainNewSupport 𝒳)
    (fun i hi ↦ (B).layerBonds i hi ∩ C.bondsWithin i hi (Y₁ ∩ ℓ.chainNewSupport 𝒳)) ε
      (bodyCentre 𝒳 𝔫 X 𝒵 f).data (bodyCentre 𝒳 𝔫 X 𝒵 f) (h𝒳.bodyData hL 𝔫 R s X 𝒵 f U H₁ H₂ H₃)
  /-- The configuration `c₃^full`. -/
  full : (E).IsCentredMinimiserNear K Kd hr hG (Y₃ ∩ ℓ.chainNewSupport 𝒳)
    (fun i hi ↦ (E).layerBonds i hi ∩ C.bondsWithin i hi (Y₃ ∩ ℓ.chainNewSupport 𝒳)) ε
      (Data.averages 𝔫.cubeTest.hr U₀) 𝒵.full (C.complexAverages U)
  /-- The configuration `c^{(0)}_X[𝐔]`. -/
  label : (D).IsCentredMinimiserNear K Kd hr hG W
    (fun i hi ↦ (D).layerBonds i hi ∩ C.bondsWithin i hi W) ε
      ((h𝒳 X hX).realLabelData hL 𝔫 (𝒵.label X).data (𝒵.label X).coord 0)
        ((h𝒳 X hX).stageCentre hL 𝔫 (𝒵.label X) 0)
          ((h𝒳.pairArguments hL 𝔫 R s 𝒵 U f H₁ H₂ H₃).labelData X)
  /-- The configuration `U^r_0[𝐔]`. -/
  box : (S).IsCentredMinimiserNear K Kd hr hG W
    (fun i hi ↦ (S).layerBonds i hi ∩ C.bondsWithin i hi W) ε
      (cubeData C 𝔫.cubeTest.hr n ℓ.ord_le
        (ℓ.boxBackgroundAt P X 𝔫 (R X) s (Data.averages 𝔫.cubeTest.hr U₀ n)))
        ((𝒵.box X).minimiserCentre 𝔫.cubeTest 𝔫.𝔱 ℓ.ord_le W (ℓ.treatedBox P.toOperationParams X) s
          (LatticeSymm.ofSignedPerm (R X)))
          (C.complexStraightData n ℓ.ord_le
            (ℓ.boxPairBackgroundAt P X 𝔫 (R X) s (𝒵.box X) (C.complexAverages U n)))
  /-- The configuration `U_{n,X}(M^n(𝐔))`. -/
  free : (S).IsCentredMinimiserNear K Kd hr hG W
    (fun i hi ↦ (S).layerBonds i hi ∩ C.bondsWithin i hi W) ε
      (cubeData C 𝔫.cubeTest.hr n ℓ.ord_le (Data.averages 𝔫.cubeTest.hr U₀ n)) 𝒵.free
        (C.complexStraightData n ℓ.ord_le (C.complexAverages U n))

variable {h𝒳 hL 𝔫 R s hX 𝒵 f} {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L}
  {Kd : BackgroundFieldNumbers} {hr : G.IsLogRadius r} {hG : G.LieInput} {c₉ B₈ ε₀ εs ε : ℝ}
  {U₀ : GField G C.size} {U : Config N C.size} {H₁ H₂ H₃ : Form1 N C.size}

/-- **`c^{(0)}_X[𝐔]` is the minimiser about the centre of the stage `0` at the data
`𝖵^{(0)}_X[𝐔]`**, for the label localised to `X` (Core, `def:label-data`(ii), `def:chain-pair`(ii)).
-/
theorem IsLabelCentreAt.labelConfig_eq_centredMinimiser {V : GField G (C.cellNum n)}
    (h : h𝒳.IsLabelCentreAt hL 𝔫 R hX 𝒵 f K Kd c₉ B₈ ε₀ V) :
    h𝒳.labelConfig hL 𝔫 R s hX 𝒵 U f = (D).centredMinimiser 𝔫.cubeTest.hG W
      ((h𝒳 X hX).stageCentre hL 𝔫 (𝒵.label X) 0)
        ((h𝒳.pairArguments hL 𝔫 R s 𝒵 U f H₁ H₂ H₃).labelData X) := by
  have hdata := h.data_eq
  rw [Label.IsSmallOld.lastStageDataAt_eq] at hdata
  rw [h𝒳.labelConfig_eq_pairMinimiser hL 𝔫 R s hX 𝒵 U f (H₁ := H₁) (H₂ := H₂) (H₃ := H₃),
    ← (h𝒳 X hX).stageLocalSeq_zero hL 𝔫]
  simp only [pairArguments, dite_eq_left hX]
  exact congrArg (((h𝒳 X hX).stageLocalSeq hL 𝔫 0).complexAxialMinimiser 𝔫.cubeTest.hG W _ _ _ _)
    ((h𝒳 X hX).piecewise_pairLabelData_toLayer hL 𝔫 hdata _).symm

/-- **The configurations at a pair where they move from their centres are minimisers near regular
data** (Core, `lem:wilson-tail-complex`), for a constant `ε` which is not below the constants of the
centres.  The regularity of the data at the base is `exists_wilsonTailRegular`, and the size of the
move of the box is that of `prop:box-pair`; the other four moves are at most the radii of the
centres. -/
theorem HasWilsonPartMoves.isWilsonPartNear {eMc : ℕ} {t : ℝ}
    (h : h𝒳.HasWilsonPartMoves hL 𝔫 R s hX 𝒵 f t U H₁ H₂ H₃)
    (h𝔫 : 𝔫.MinimiserSetting K hr hG eMc) (h𝔱 : 𝔫.UsesMeanTransports)
    (hMc : L * K.R₂ * K.M₁ ≤ L ^ eMc)
    (h𝒵 : h𝒳.IsWilsonPartCentreAt hL 𝔫 R hX 𝒵 f K Kd c₉ B₈ ε₀ εs U₀)
    (hreg : h𝒳.WilsonTailRegular hL 𝔫.toBoundaryParams X ε U₀ (bodyCentre 𝒳 𝔫 X 𝒵 f).data
      ((h𝒳 X hX).realLabelData hL 𝔫 (𝒵.label X).data (𝒵.label X).coord 0)
      (ℓ.boxBackgroundAt P X 𝔫 (R X) s (Data.averages 𝔫.cubeTest.hr U₀ n)))
    (hz : ℓ.IsBoxPairCentreAt P X 𝔫 (R X) s (𝒵.box X) K.B₃)
    (hbox : G.IsMoveOn (C.bondsWithin n ℓ.ord_le W)
      (ℓ.boxBackgroundAt P X 𝔫 (R X) s (Data.averages 𝔫.cubeTest.hr U₀ n)).toConfig (Kd.Cd * ε)
        (ℓ.boxPairBackgroundAt P X 𝔫 (R X) s (𝒵.box X) (C.complexAverages U n)))
    (hε : 0 ≤ ε) (hε₀ : ε₀ ≤ ε) (hεs : εs ≤ ε) (ha : 2 * P.aStar ≤ ε) :
    h𝒳.IsWilsonPartNear hL 𝔫 R s hX 𝒵 f K Kd hr hG ε U₀ U H₁ H₂ H₃ := by
  obtain rfl := h𝔫.L_eq
  obtain rfl := h𝔫.r_eq
  obtain rfl := h𝔫.eMc_eq
  have h𝔟 : 𝔫.toBoundaryParams.IsOfMinimiser K := ⟨h𝔫.cubeTest_eq, hMc⟩
  have hcells := isUnion_cells_unionSites ℓ X
  have hdata := h𝒵.label.data_eq
  rw [Label.IsSmallOld.lastStageDataAt_eq] at hdata
  have hSW : ∃ (heM₁ : K.eM₁ ≤ C.mT + C.k) (W' : (S).Support K.eM₁ heM₁ K.R₂), W'.sites = W :=
    ⟨h𝔫.eM₁_le, 𝔫.cubeTest.freeSeqSupport K.R₂_pos h𝔫.cubeTest_M₁_pos h𝔫.R₂_mul_M₁_le
      h𝔫.eMc_le_eM₂ (CubeGrid.isUnion_unionSites X), rfl⟩
  have hlab := h.label_defined.config 0 (h𝒳 X hX).oldOrder_lt.le
  have hcentre := h𝒵.label.isRegularCentre
  have hlabel : ((h𝒳 X hX).stageLocalSeq hL 𝔫 0).IsCentreAt 𝔫.cubeTest.hr 𝔫.cubeTest.hG W K.a₀v
      K.a₁v Kd (2 * P.aStar)
        ((h𝒳 X hX).realLabelData hL 𝔫 (𝒵.label X).data (𝒵.label X).coord 0)
          ((h𝒳 X hX).stageCentre hL 𝔫 (𝒵.label X) 0) := by
    refine ⟨rfl, (hcentre.restrict_field 0 (h𝒳 X hX).oldOrder_lt.le).trans ?_, hcentre.radius_eq,
      hcentre.bound_eq⟩
    rw [← h𝔫.a₀v_eq, ← h𝔫.a₁v_eq]
    exact h𝔫.localMinimiser_eq_axialMinimiser h𝔱 (h𝒳 X hX) hL 0 _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine DomainSeq.IsCentreAt.isCentredMinimiserNear (ε' := εs) (h𝔫.a₀v_eq ▸ h𝔫.a₁v_eq ▸ h𝒵.body)
      (h𝔫.fits le_rfl (by norm_num) _) hMc le_rfl ?_ hreg.body hεs (h𝔫.a₀v_eq ▸ h.body_defined)
    exact ⟨_, h𝔟.exists_support_labelSeqOn_chainNewSupport h𝒳 hL
      (𝔫.toBoundaryParams.isUnion_grid_of_isUnion_pi isUnion_bodyDomain)⟩
  · refine DomainSeq.IsCentreAt.isCentredMinimiserNear (ε' := ε₀) (h𝔫.a₀v_eq ▸ h𝔫.a₁v_eq ▸ h𝒵.full)
      (h𝔫.fits le_rfl (by norm_num) _) hMc le_rfl ?_ hreg.full hε₀ (h𝔫.a₀v_eq ▸ h.full_defined)
    obtain ⟨W', hW'⟩ := h𝔟.exists_support_chainNewSeq_eq_chainNewSupport h𝒳 hL
    exact ⟨_, W'.localisedInter (𝔫.toBoundaryParams.isUnion_grid_of_isUnion_pi isUnion_bodyDomain)
      (h𝔟.eM₁_le_eMc.trans (Nat.le_succ _)) h𝔫.cubeTest_M₁_pos h𝔟.R₂_mul_M₁_le,
        congrArg (Y₃ ∩ ·) hW'⟩
  · rw [← (h𝒳 X hX).stageLocalSeq_zero hL 𝔫]
    refine hlabel.isCentredMinimiserNear
      (h𝔫.fits le_rfl (by norm_num) _) hMc le_rfl ?_ ?_ ha ?_
    · exact ⟨_, h𝔫.stageSupport (h𝒳 X hX) hL 0, h𝔫.stageSupport_sites (h𝒳 X hX) hL 0⟩
    · rw [(h𝒳 X hX).stageLocalSeq_zero hL 𝔫]
      exact hreg.label
    · rw [DomainSeq.IsCentredMinimiserDefined]
      simp only [pairArguments, dite_eq_left hX]
      rw [← h𝔫.a₀v_eq]
      exact (h𝒳 X hX).piecewise_pairLabelData_toLayer hL 𝔫 hdata _ ▸ hlab
  · have hrad : (𝒵.box X).radius = Kd.Cd * (K.a₁v / Kd.Cd') := congrArg _ h𝒵.label.box_eq
    have hbd : (𝒵.box X).bound = Kd.B₆ := congrArg _ h𝒵.label.box_eq
    have hout : (𝒵.box X).outer = Data.averages 𝔫.cubeTest.hr U₀ n := congrArg _ h𝒵.label.box_eq
    refine DomainSeq.IsCentreAt.isCentredMinimiserNear_of_isMoveOn (ε' := K.a₁v / Kd.Cd')
      ⟨by rw [BoxPairCentre.minimiserCentre, hout], ?_, hrad, hbd⟩
        (h𝔫.fits le_rfl (by norm_num) _) hMc le_rfl hSW hreg.box (fun i hi ↦ ?_)
        (h𝔫.a₀v_eq ▸ h.box_defined.config)
    · refine hz.restrict_field.trans ?_
      rw [← h𝔫.a₀v_eq, ← h𝔫.a₁v_eq, ← h𝔱.transport_eq, hout]
      rfl
    · intro b hb
      obtain ⟨hb, hbX⟩ := mem_inter.1 hb
      have hin := CubeTestParams.le_of_mem_layerBonds_freeSeq hb
      rw [toComplex_cubeData_apply 𝔫.cubeTest.hr C _ _ hin]
      exact hbox.complexStraightData hG (mul_nonneg (zero_le_one.trans Kd.one_le_Cd) hε) hcells hin
        b hbX
  · refine DomainSeq.IsCentreAt.isCentredMinimiserNear (ε' := ε₀) (h𝔫.a₀v_eq ▸ h𝔫.a₁v_eq ▸ h𝒵.free)
      (h𝔫.fits le_rfl (by norm_num) _) hMc le_rfl hSW hreg.free hε₀ (h𝔫.a₀v_eq ▸ h.free_defined)

end Label.AreSmallOld

end CoreLean.WilsonLoop
