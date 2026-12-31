module

public import CoreLean.WilsonLoop.Core.LumpedValueLocal
public import CoreLean.WilsonLoop.Core.LumpedRotation
public import CoreLean.WilsonLoop.Core.PairFrameGauge
public import CoreLean.WilsonLoop.Core.ReadPart
public import CoreLean.WilsonLoop.Core.RelicAnchors
public import CoreLean.WilsonLoop.Core.WilsonTail
public import CoreLean.WilsonLoop.Core.RLabel

/-!
# Reading the lumped term at a rotation

Core (`BALABAN_CORE.tex`), `prop:lumped-rotations`(iii) and `def:left-behind`.
The twist acts simultaneously on the pair, the rotation and the boundary
field. The resulting rotation is the identity at the anchors. Two choices
of the twist differ by a transformation fixing those anchors.
-/

@[expose] public section

open Finset
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Label

variable {N : ℕ} [NeZero N] {C : CubeSystem} {n : ℕ}

namespace LumpedRotation

variable (C) (n) (𝒜 : Finset (Site C.size))
  (v : Site C.size → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ)

/-- The interpolation of `prop:lumped-rotations` on the sites of the cube system. -/
def bodyTwist (g : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (x : Site C.size) : (Matrix (Fin N) (Fin N) ℂ)ˣ :=
  rotation (S := C.seqDom) n (𝒜.image (Site.cast C.size_eq_N0))
    (fun y z ↦ v (y.cast C.size_eq_N0.symm) (z.cast C.size_eq_N0.symm))
    (fun y ↦ g (y.cast C.size_eq_N0.symm)) (x.cast C.size_eq_N0)

omit [NeZero N] in
/-- Only the values of the rotation at the anchors enter the interpolation. -/
theorem bodyTwist_congr {g g' : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (h : ∀ x ∈ 𝒜, g x = g' x) : bodyTwist C n 𝒜 v g = bodyTwist C n 𝒜 v g' := by
  funext x
  unfold bodyTwist rotation twistGauge form twistInterp
  congr 2
  refine sum_congr rfl fun y hy ↦ ?_
  obtain ⟨z,hz,rfl⟩ := mem_image.1 hy
  rw [invExponent,invExponent,Site.cast_symm_cast,h z hz]

omit [NeZero N] in
/-- The identity rotation leaves all the sites fixed. -/
theorem bodyTwist_one : bodyTwist C n 𝒜 v 1 = 1 := by
  funext x
  apply Units.ext
  have hzero : ∀ y : Site (SequenceAverages.N0 C.seqDom),
      invExponent (fun _ ↦ (1 : (Matrix (Fin N) (Fin N) ℂ)ˣ)) y = 0 := fun _ ↦ invExponent_one
  simp [bodyTwist, rotation, twistGauge, form, twistInterp, twistAt, hzero, Ad]

/-- The value of the interpolant prescribed by the anchors. -/
theorem bodyTwist_anchor {G : GaugeGroup N} (hG : G.LieInput)
    (hs : ScaleRoom C.seqDom n)
    (h𝒜 : ScalePoints C.seqDom n (𝒜.image (Site.cast C.size_eq_N0)))
    (hv : ∀ y ∈ 𝒜, ∀ x, v y x ∈ G.carrier) {r ν : ℝ} (hr : G.IsExponentRadius r)
    (hν : ν ≤ r) {g : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (hg : ∀ y ∈ 𝒜, AnchorBound (g y) ν) (hc : ∀ y ∈ 𝒜, g y ∈ G.complexified)
    {x : Site C.size} (hx : x ∈ 𝒜) : bodyTwist C n 𝒜 v g x = (g x)⁻¹ := by
  have he := (rotation_spec (v := fun y z ↦ v (y.cast C.size_eq_N0.symm)
    (z.cast C.size_eq_N0.symm)) (g := fun y ↦ g (y.cast C.size_eq_N0.symm))
    hG hs h𝒜 (by
      intro y hy z
      obtain ⟨a,ha,rfl⟩ := mem_image.1 hy
      rw [Site.cast_symm_cast]
      exact hv _ ha _) hr hν (by
      intro y hy
      obtain ⟨a,ha,rfl⟩ := mem_image.1 hy
      rw [Site.cast_symm_cast]
      exact hg _ ha) (by
      intro y hy
      obtain ⟨a,ha,rfl⟩ := mem_image.1 hy
      rw [Site.cast_symm_cast]
      exact hc _ ha)).2.1 _ (mem_image_of_mem _ hx)
  rw [Site.cast_symm_cast] at he
  exact he

omit [NeZero N] in
/-- Analyticity of the chosen twist in the rotation at the anchors. -/
theorem analyticAt_bodyTwist {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {z : E} {g : E → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (ha : ∀ y ∈ 𝒜, AnalyticAt ℂ (fun u ↦ (g u y : Matrix (Fin N) (Fin N) ℂ)) z)
    {ν : ℝ} (hν : ν < 1) (hg : ∀ y ∈ 𝒜, AnchorBound (g z y) ν) (x : Site C.size) :
    AnalyticAt ℂ (fun u ↦ (bodyTwist C n 𝒜 v (g u) x : Matrix (Fin N) (Fin N) ℂ)) z := by
  unfold bodyTwist
  refine analyticAt_rotation (b := fun u y ↦ g u (y.cast C.size_eq_N0.symm)) ?_ hν ?_ _
  · intro y hy
    obtain ⟨a,h,rfl⟩ := mem_image.1 hy
    simp only [Site.cast_symm_cast]
    exact ha a h
  · intro y hy
    obtain ⟨a,h,rfl⟩ := mem_image.1 hy
    rw [Site.cast_symm_cast]
    exact hg a h

omit [NeZero N] in
/-- The transition in `prop:lumped-rotations`(iii) between independently
chosen twists of the original and the transformed argument. -/
theorem bodyTwist_transition {Y : Finset (Site C.size)} (q : BdArgs N C.size n Y)
    (a w w' : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (hw : ∀ y ∈ 𝒜, w y = (q.2.1 y)⁻¹)
    (hw' : ∀ y ∈ 𝒜, w' y = ((q.gauge a).2.1 y)⁻¹) :
    let u := w' * a * w⁻¹
    (∀ y ∈ 𝒜, u y = 1) ∧ (q.gauge a).gauge w' = (q.gauge w).gauge u := by
  intro u
  refine ⟨fun y hy ↦ ?_, ?_⟩
  · simp only [u,Pi.mul_apply,Pi.inv_apply,hw y hy,hw' y hy,BdArgs.gauge]
    group
  · rw [BdArgs.gauge_gauge,BdArgs.gauge_gauge,show u * w = w' * a by unfold u; group]

end LumpedRotation

/-- The entire input set for the body belongs to the last layer of
the new label (Core, `lem:component-hypotheses`(i)). -/
theorem Label.IsSmallOld.bodyDomain_subset_rLabel_Ω {ℓ : Label C n} {ρ : ℓ.RChoice}
    {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
    (h : ℓ.IsSmallOld P X) (hX : X ∈ ρ.treated) (hLR : 27 < C.L * C.R n) :
    ℓ.bodyDomain X 3 ⊆ (ℓ.rLabel ρ hLR).Ω n := by
  rw [rLabel_Ω_of_le _ _ le_rfl]
  intro x hx
  by_cases hxX : x ∈ (C.pi n ℓ.ord_le).unionSites X
  · exact mem_union_right _ (ρ.mem_region.2 ⟨X,hX,hxX⟩)
  · exact mem_union_left _ (h.mem_Ω_of_mem_bodyDomain_of_notMem le_rfl hx hxX)

/-- Restriction to the new support retains all the bonds of the body. -/
theorem Label.IsSmallOld.bodyDomain_subset_rLabel_support {ℓ : Label C n} {ρ : ℓ.RChoice}
    {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
    (h : ℓ.IsSmallOld P X) (hX : X ∈ ρ.treated) (hLR : 27 < C.L * C.R n) :
    ℓ.bodyDomain X 3 ⊆ (ℓ.rLabel ρ hLR).support := by
  have hn := Nat.one_le_of_lt h.oldOrder_lt
  exact (h.bodyDomain_subset_rLabel_Ω hX hLR).trans
    (((ℓ.rLabel ρ hLR).toDomainSeq.Ω_anti hn).trans ((ℓ.rLabel ρ hLR).Ω_one_subset_support hn))

namespace CoreTerm

open LumpedRotation

variable {G : GaugeGroup N} [CompactSpace G.carrier] (t : CoreTerm C G n)
  (D : DensityCouplings N C) (c : DensityConstants C G)
variable {P' : Type*} (T' : TermAction N C P') (ℓ' : Label C n) (g : ℕ → ℝ)
  (op : ℕ → ROperationParams) (γr : ℝ) {𝒳 : Finset (Finset (C.pi n t.label.ord_le).Idx)}
  (h𝒳 : t.label.AreSmallOld (op n).toOperationParams 𝒳) (hL : 28 ≤ C.L)
  (R : Finset (C.pi n t.label.ord_le).Idx → SignedPerm (Fin 4)) (s : ℝ)
  {X : Finset (C.pi n t.label.ord_le).Idx} (hX : X ∈ 𝒳)
  (𝒵 : t.label.BodyCentre (op n).toOperationParams G (c.stageNumbers g).cubeTest.hG)
  (I : (bondsIn ((C.pi n t.label.ord_le).unionSites X) →
    (Matrix (Fin N) (Fin N) ℂ)ˣ) → ℂ)

  {κ : ℝ} (E : ChainFamilies h𝒳 hL (c.stageNumbers g).toBoundaryParams κ)
  (f : Finset (C.pi n t.label.ord_le).Idx → ComponentFields C n (op n).toOperationParams G)
  (u : t.label.ChainParameters) (F : ScaleForms N C.size) (p : t.Pending)
  (Rb : Fin n → Set (Fin 4 × Site C.size))
  (k : PairOn N (t.label.bodyDomain X 3) → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ)
  (𝔣 : PairOn N (t.label.bodyDomain X 3) → ChainFrames N C.size)
  (b : (Fin n → Form1 N C.size) → TermPieceReading N C)

/-- Evaluation at a pair in the frame with entries `(0,0,p)` of
`PairFrame.ofPairGauge`. The twist `w` acts before the frame is taken.
The boundary field determines the reading at the third configuration.
Only the indicated bonds of the field and the interior second entry of
the pair are retained, as in `def:other-terms`. -/
def lumpedAtTwist (w : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (q : BdArgs N C.size n (t.label.bodyDomain X 3)) : ℂ :=
  let a := (q.gauge w).normal ℓ'.support Rb
  let A := PairFrame.ofPairGauge a.1.toConfig a.1.toForm (k a.1)
  t.lumpedAtFrame D c T' ℓ' g op γr h𝒳 hL R s hX 𝒵 I E A f u (𝔣 a.1)
    { b a.2.2 with inputRotation := a.2.1 } F p

variable (v : Site C.size → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ)

/-- The value using the point gauges of `prop:lumped-rotations`(i). -/
def lumpedAtPair (q : BdArgs N C.size n (t.label.bodyDomain X 3)) : ℂ :=
  t.lumpedAtTwist D c T' ℓ' g op γr h𝒳 hL R s hX 𝒵 I E f u F p Rb k 𝔣 b
    (bodyTwist C n (C.relicAnchors (n,(C.pi n t.label.ord_le).unionSites X)) v q.2.1) q

/-- At rotation one the interpolation is unnecessary. -/
theorem lumpedAtPair_one (q : BdArgs N C.size n (t.label.bodyDomain X 3)) (hq : q.2.1 = 1) :
    t.lumpedAtPair D c T' ℓ' g op γr h𝒳 hL R s hX 𝒵 I E f u F p Rb k 𝔣 b v q =
      t.lumpedAtTwist D c T' ℓ' g op γr h𝒳 hL R s hX 𝒵 I E f u F p Rb k 𝔣 b 1 q := by
  rw [lumpedAtPair,hq,bodyTwist_one]

/-- The locality of the reading on the support of the new label,
including the rotation sites and the bonds of the boundary fields. -/
theorem lumpedAtPair_congr
    {q q' : BdArgs N C.size n (t.label.bodyDomain X 3)}
    (h : BdArgs.Agree ℓ'.support Rb q q') :
    t.lumpedAtPair D c T' ℓ' g op γr h𝒳 hL R s hX 𝒵 I E f u F p Rb k 𝔣 b v q =
      t.lumpedAtPair D c T' ℓ' g op γr h𝒳 hL R s hX 𝒵 I E f u F p Rb k 𝔣 b v q' := by
  have hA : C.relicAnchors (n,(C.pi n t.label.ord_le).unionSites X) ⊆ t.label.bodyDomain X 3 := by
    refine (CubeSystem.relicAnchors_subset_relicPlus (h𝒳 X hX).isRelicBox).trans
      (Subset.trans ?_ componentNbhd_two_subset_bodyDomain)
    simp only [CubeSystem.relicPlus, t.label.ord_le, ↓reduceDIte, componentNbhd,
      CubeGrid.enlargeSites, (h𝒳 X hX).isUnion_r.meeting_eq_inner]
    exact Subset.rfl
  have he := bodyTwist_congr C n _ v (fun y hy ↦ h.r y (hA hy))
  unfold lumpedAtPair lumpedAtTwist
  rw [he,(h.gauge _).normal_eq]

/-- Simultaneous gauge covariance with the transported twist.
At an anchor where `w = g⁻¹`, the new twist is `(a g)⁻¹`. -/
theorem lumpedAtTwist_gauge (q : BdArgs N C.size n (t.label.bodyDomain X 3))
    (a w : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) :
    t.lumpedAtTwist D c T' ℓ' g op γr h𝒳 hL R s hX 𝒵 I E f u F p Rb k 𝔣 b
      (w * a⁻¹) (q.gauge a) =
    t.lumpedAtTwist D c T' ℓ' g op γr h𝒳 hL R s hX 𝒵 I E f u F p Rb k 𝔣 b w q := by
  unfold lumpedAtTwist
  rw [BdArgs.gauge_gauge,inv_mul_cancel_right]

/-- At the identity rotation and real configurations, the reading of
the real chain at the pair gives the original value. The gauge field
`U` is the continuation by the identity of the configuration on the body.
The fields `H₁,H₂,H₃` are those of the pair itself. -/
theorem lumpedAtPair_real (q : BdArgs N C.size n (t.label.bodyDomain X 3)) (hg : q.2.1 = 1)
    (hs : t.label.bodyDomain X 3 ⊆ ℓ'.support)
    {r K : ℝ} {hr : G.IsLogRadius r}
    {S : Set (PairOn N ((C.pi n t.label.ord_le).unionSites X))}
    (hI : t.label.IsBoxRemainderExtension (op n) X (c.stageNumbers g) (R X) s hr c.hG S K I)
    (hq : q.1.restrict (unionSites_subset_bodyDomain (k := 3)) ∈ S)
    (U c₁ : GField G C.size) (hU : q.1.toConfig = U.toConfig) :
    let a := q.normal ℓ'.support Rb
    let A := PairFrame.ofPairGauge a.1.toConfig a.1.toForm (k a.1)
    let 𝔫 := c.stageNumbers g
    let H₁ := h𝒳.bodyThirdField hL 𝔫 R s X 𝒵 E A f u (𝔣 a.1)
    let H₂ := h𝒳.bodySecondField hL 𝔫 R s X 𝒵 E A f u (𝔣 a.1)
    let H₃ := h𝒳.bodyFirstField hL 𝔫 R s X 𝒵 E A u
    h𝒳.bodyConfig hL 𝔫 R s X 𝒵 U.toConfig f H₁ H₂ H₃ = c₁.toConfig →
    (b a.2.2).gauge c₁.toConfig = 1 →
    (b a.2.2).boundary c₁.toConfig = t.formation.boundaryFields c.boundaryParams c₁ →
    t.lumpedAtPair D c T' ℓ' g op γr h𝒳 hL R s hX 𝒵 I E f u F p Rb k 𝔣 b v q =
      t.lumpedValue D c T' ℓ' g op γr h𝒳 hL R s hX 𝒵 U c₁ f H₁ H₂ H₃ F p
        (h𝒳.lastStageDataAt hL 𝔫 R s hX 𝒵 f U.toConfig)
        (fieldAverage C.toScales hr n t.label.ord_le U) := by
  intro a A 𝔫 H₁ H₂ H₃ hc hg' hb
  have hpair : A.pairConfig = U.toConfig := by
    unfold A
    rw [PairFrame.pairConfig_ofPairGauge,← hU]
    have he : a.1.U = q.1.U := by
      funext e
      apply (BdArgs.agree_normal (W := ℓ'.support) (Rb := Rb) q).U
      rw [inter_eq_left.2 hs]
      exact e.property
    funext μ x
    simp only [PairOn.toConfig, he]
  have hr₁ : a.2.1 = 1 := by
    funext x
    simp [a,BdArgs.normal,hg]
  have hbox : ∀ e, (q.1.restrict (unionSites_subset_bodyDomain (k := 3)
      (ℓ := t.label) (X := X))).U e = U e.1.1 e.1.2 := by
    intro e
    change _ = U.toConfig _ _
    rw [← hU,PairOn.toConfig_of_mem _ (bondsIn_mono unionSites_subset_bodyDomain e.2)]
    rfl
  rw [lumpedAtPair,hg,bodyTwist_one,
    lumpedAtTwist,BdArgs.gauge_one]
  change t.complexLumpedValue D c T' ℓ' g op γr h𝒳 hL R s hX 𝒵 I A.pairConfig
    (h𝒳.bodyConfig hL 𝔫 R s X 𝒵 A.pairConfig f H₁ H₂ H₃)
    { b a.2.2 with inputRotation := a.2.1 } f H₁ H₂ H₃ F p
    (h𝒳.lastStageDataAt hL 𝔫 R s hX 𝒵 f A.pairConfig) = _
  rw [hpair,hc,complexLumpedValue,lumpedValue,← hI.eq_boxRemainder _ hq U hbox,funext hbox,
    ← oldBodyValue_real]
  simp only [oldBodyValue,bodyTermValue,bodyRelicValue,Label.TermPieceChain.TermPieceRead.pieceRep,
    realBodyReading,hg',hb,hr₁]
  rfl

end CoreTerm

end CoreLean.WilsonLoop

end
