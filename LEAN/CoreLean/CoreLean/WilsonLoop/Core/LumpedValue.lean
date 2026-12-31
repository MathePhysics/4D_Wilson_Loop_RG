module

public import CoreLean.WilsonLoop.Core.TermPiece
public import CoreLean.WilsonLoop.Core.BoxRemainderExtension
public import CoreLean.WilsonLoop.Core.BoxRemainderChart
public import CoreLean.WilsonLoop.Core.PairAnalytic

/-!
# The lumped term at the configurations of a complex chain

Core (`BALABAN_CORE.tex`), `def:left-behind`, `cor:left-behind-pairs` and
`lem:lumped-oscillation`. The old terms use the representative and the
rotation of `def:term-pieces`. A relic has its own marked cube and the same
rotation. As in `CoreTerm.lumpedValue`, the measure already includes (K5)
and the Jacobians of (K6).
-/

@[expose] public section

open Finset
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Label Label.TermPieceChain Blocks

namespace CoreTerm

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  {C : CubeSystem} {n : ℕ} (t : CoreTerm C G n) (D : DensityCouplings N C)
  (c : DensityConstants C G)

/-- The domains in the body in (K1) and (K2), apart from the relics. -/
def bodyIndices (Y : Finset (Site C.size)) : Finset t.label.TermIdx :=
  (t.action.termIdx t.label).filter fun τ ↦ t.action.termSet τ ⊆ Y

/-- The old relics in the component in (K2). -/
def bodyRelics (X : Finset (Site C.size)) : Finset t.label.relics :=
  t.label.relics.attach.filter fun q ↦ q.val.2 ⊆ X

/-- The reading of an old term in the body, with the same rotation as in
`StepFrame.termPieceFunction`. -/
def bodyTermValue (U : Config N C.size) (b : TermPieceReading N C)
    (F : ScaleForms N C.size) (p : t.Pending) (τ : t.label.TermIdx) : ℂ :=
  (t.action.withPieceRotation (b.gauge U * b.inputRotation)).termValue D (C.spacing 0)
    c.hG (b.pieceRep U) F p (b.boundary U) τ

/-- The reading of an old relic at its marked cube (Core, `def:other-terms`(iii)). -/
def bodyRelicValue (U : Config N C.size) (b : TermPieceReading N C)
    (F : ScaleForms N C.size) (p : t.Pending) (q : t.label.relics) : ℂ :=
  let T := t.relicTerm q.val q.property
  T.term {T.cube} (PairOn.ofCurrent (C.spacing 0) c.hG _ (b.pieceRep U)) F p
    (b.gauge U * b.inputRotation) fun i ↦ b.boundary U (i + 1)

/-- The positive readings of (K1) and (K2) at the third configuration. -/
def oldBodyValue (Y X : Finset (Site C.size)) (U : Config N C.size)
    (b : TermPieceReading N C) (F : ScaleForms N C.size) (p : t.Pending) : ℂ :=
  (∑ τ ∈ t.bodyIndices Y, t.bodyTermValue D c U b F p τ) +
    ∑ q ∈ t.bodyRelics X, t.bodyRelicValue c U b F p q

/-- The representative at a real argument of `CoreTerm.termsIn`. -/
def realBodyReading (U : GField G C.size) : TermPieceReading N C where
  gauge := fun _ ↦ 1
  boundary := fun _ ↦ t.formation.boundaryFields c.boundaryParams U

/-- At a real argument, (K1) and (K2) have precisely the old real reading. -/
theorem oldBodyValue_real (Y X : Finset (Site C.size)) (U : GField G C.size)
    (F : ScaleForms N C.size) (p : t.Pending) :
    t.oldBodyValue D c Y X U.toConfig (t.realBodyReading c U) F p = t.termsIn D c Y X U F p := by
  rw [termsIn, TermAction.partIn_eq_sum]
  simp only [oldBodyValue, bodyIndices, bodyRelics, bodyTermValue, bodyRelicValue,
    realBodyReading, TermPieceRead.pieceRep, Config.gauge_one, mul_one,
    TermAction.withPieceRotation_one]
  rfl

variable {P' : Type*} (T' : TermAction N C P') (ℓ' : Label C n) (g : ℕ → ℝ)
  (op : ℕ → ROperationParams) (γr : ℝ) {𝒳 : Finset (Finset (C.pi n t.label.ord_le).Idx)}
  (h𝒳 : t.label.AreSmallOld (op n).toOperationParams 𝒳) (hL : 28 ≤ C.L)
  (R : Finset (C.pi n t.label.ord_le).Idx → SignedPerm (Fin 4)) (s : ℝ)
  {X : Finset (C.pi n t.label.ord_le).Idx} (hX : X ∈ 𝒳)
  (𝒵 : t.label.BodyCentre (op n).toOperationParams G (c.stageNumbers g).cubeTest.hG)
  (I : (bondsIn ((C.pi n t.label.ord_le).unionSites X) →
    (Matrix (Fin N) (Fin N) ℂ)ˣ) → ℂ)

/-- The sum of (K0)–(K7) at the configurations of the chain over the twisted
pair of `prop:lumped-rotations`. Here `U` is its configuration, `c₁` the third
configuration, `b` its reading, `W` the last stage and `I` the extension of
`prop:box-denominator`. -/
def complexLumpedValue (U c₁ : Config N C.size) (b : TermPieceReading N C)
    (f : Finset (C.pi n t.label.ord_le).Idx → ComponentFields C n (op n).toOperationParams G)
    (H₁ H₂ H₃ : Form1 N C.size) (F : ScaleForms N C.size) (p : t.Pending)
    (W : ComplexData N C.toScales) : ℂ :=
  (t.attachedNumbers c g op γr ((C.pi n t.label.ord_le).unionSites X) : ℝ) +
    (t.oldBodyValue D c (t.label.bodyDomain X 0) ((C.pi n t.label.ord_le).unionSites X) c₁ b F p -
      (T'.regularPartIn D ℓ' (C.spacing 0) c.hG (t.label.bodyDomain X 0) U +
        T'.rPartIn ℓ' (C.spacing 0) c.hG (t.label.bodyDomain X 0) U)) +
    (h𝒳.wilsonPart hL (c.stageNumbers g) R s X t.action.cutoff 𝒵 U f H₁ H₂ H₃ +
      h𝒳.bodyOuterAction hL (c.stageNumbers g) R s X t.action.cutoff 𝒵 U f H₁ H₂ H₃) +
    (h𝒳 X hX).stageGaugeLog hL (c.stageNumbers g) (𝒵.label X) (𝒵.label X).coord
      (fun j ↦ (c.historyTests.ε j).toReal) W +
    I (fun b ↦ U b.val.1 b.val.2)

/-- The real specialisation in `prop:r-local-terms`(iv) at the order-`n`
averages of the gauge field. Only the first entry of the box pair is used. -/
theorem complexLumpedValue_real {r K : ℝ} {hr : G.IsLogRadius r}
    {A : Set (PairOn N ((C.pi n t.label.ord_le).unionSites X))}
    (hI : t.label.IsBoxRemainderExtension (op n) X (c.stageNumbers g) (R X) s hr c.hG A K I)
    (U c₁ : GField G C.size) {q : PairOn N ((C.pi n t.label.ord_le).unionSites X)}
    (hq : q ∈ A) (hU : ∀ b, q.U b = U b.val.1 b.val.2)
    (f : Finset (C.pi n t.label.ord_le).Idx → ComponentFields C n (op n).toOperationParams G)
    (H₁ H₂ H₃ : Form1 N C.size) (F : ScaleForms N C.size) (p : t.Pending)
    (W : ComplexData N C.toScales) :
    t.complexLumpedValue D c T' ℓ' g op γr h𝒳 hL R s hX 𝒵 I U.toConfig c₁.toConfig
      (t.realBodyReading c c₁) f H₁ H₂ H₃ F p W =
      t.lumpedValue D c T' ℓ' g op γr h𝒳 hL R s hX 𝒵 U c₁ f H₁ H₂ H₃ F p W
        (fieldAverage C.toScales hr n t.label.ord_le U) := by
  rw [complexLumpedValue, lumpedValue, oldBodyValue_real, ← hI.eq_boxRemainder q hq U hU,
    funext hU]
  rfl

/-- The version with an exterior field as in `StepFrame.IsLumpedAt.average_eq`.
The agreement of the two averages is `exists_fieldAverage_eq_complexAverages`. -/
theorem complexLumpedValue_real_of_outer {r K : ℝ} {hr : G.IsLogRadius r}
    {A : Set (PairOn N ((C.pi n t.label.ord_le).unionSites X))}
    (hI : t.label.IsBoxRemainderExtension (op n) X (c.stageNumbers g) (R X) s hr c.hG A K I)
    (U c₁ : GField G C.size) {q : PairOn N ((C.pi n t.label.ord_le).unionSites X)}
    (hq : q ∈ A) (hU : ∀ b, q.U b = U b.val.1 b.val.2)
    (V : GField G (C.cellNum n))
    (hbg : (c.stageNumbers g).cubeTest.HasBoxBackground (c.stageNumbers g).𝔱 n t.label.ord_le
      ((C.pi n t.label.ord_le).unionSites X) (t.label.treatedBox (op n).toOperationParams X)
      s (LatticeSymm.ofSignedPerm (R X)) V)
    (hav : ∀ b ∈ C.bondsWithin n t.label.ord_le ((C.pi n t.label.ord_le).unionSites X),
      (fieldAverage C.toScales hr n t.label.ord_le U).toConfig b.1 b.2 =
        C.complexAverages U.toConfig n b.1 b.2)
    (hout : ∀ b ∈ C.outerBonds n t.label.ord_le ((C.pi n t.label.ord_le).unionSites X)
      (t.label.treatedBox (op n).toOperationParams X), C.complexAverages U.toConfig n b.1 b.2 =
        V b.1 b.2)
    (f : Finset (C.pi n t.label.ord_le).Idx → ComponentFields C n (op n).toOperationParams G)
    (H₁ H₂ H₃ : Form1 N C.size) (F : ScaleForms N C.size) (p : t.Pending)
    (W : ComplexData N C.toScales) :
    t.complexLumpedValue D c T' ℓ' g op γr h𝒳 hL R s hX 𝒵 I U.toConfig c₁.toConfig
      (t.realBodyReading c c₁) f H₁ H₂ H₃ F p W =
      t.lumpedValue D c T' ℓ' g op γr h𝒳 hL R s hX 𝒵 U c₁ f H₁ H₂ H₃ F p W V := by
  have eq := (h𝒳 X hX).remainderOn_eq (hG := c.hG) hbg
    (v := GField.restrict _ (fieldAverage C.toScales hr n t.label.ord_le U)) fun b hb ↦
      Subtype.ext ((hav _ b.property).trans (hout _ (Scales.mem_outerBonds.2 ⟨b.property, hb⟩)))
  rw [IsSmallOld.remainderOn_restrict (h𝒳 X hX)] at eq
  rw [complexLumpedValue_real t D c T' ℓ' g op γr h𝒳 hL R s hX 𝒵 I hI U c₁ hq hU,
    lumpedValue, lumpedValue, eq]

/-- Holomorphy along a family of chains (`cor:left-behind-pairs`). The
hypotheses on the old action are on its individual readings, including
the readings at the marked cubes. For (K7) it suffices to check the pair
on the component. -/
theorem analyticOnNhd_complexLumpedValue {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {S : Set E} (hS : IsOpen S)
    (U c₁ : E → Config N C.size) (b : E → TermPieceReading N C)
    (f : Finset (C.pi n t.label.ord_le).Idx → ComponentFields C n (op n).toOperationParams G)
    (H₁ H₂ H₃ : E → Form1 N C.size) (F : ScaleForms N C.size) (p : t.Pending)
    (W : E → ComplexData N C.toScales)
    (ho : ∀ τ ∈ t.bodyIndices (t.label.bodyDomain X 0),
      AnalyticOnNhd ℂ (fun z ↦ t.bodyTermValue D c (c₁ z) (b z) F p τ) S)
    (hrl : ∀ q ∈ t.bodyRelics ((C.pi n t.label.ord_le).unionSites X),
      AnalyticOnNhd ℂ (fun z ↦ t.bodyRelicValue c (c₁ z) (b z) F p q) S)
    (hn : AnalyticOnNhd ℂ (fun z ↦ T'.regularPartIn D ℓ' (C.spacing 0) c.hG
      (t.label.bodyDomain X 0) (U z)) S)
    (hR : AnalyticOnNhd ℂ (fun z ↦ T'.rPartIn ℓ' (C.spacing 0) c.hG
      (t.label.bodyDomain X 0) (U z)) S)
    (hw : AnalyticOnNhd ℂ (fun z ↦ h𝒳.wilsonPart hL (c.stageNumbers g) R s X
      t.action.cutoff 𝒵 (U z) f (H₁ z) (H₂ z) (H₃ z)) S)
    (he : AnalyticOnNhd ℂ (fun z ↦ h𝒳.bodyOuterAction hL (c.stageNumbers g) R s X
      t.action.cutoff 𝒵 (U z) f (H₁ z) (H₂ z) (H₃ z)) S)
    (hg : AnalyticOnNhd ℂ (fun z ↦ (h𝒳 X hX).stageGaugeLog hL (c.stageNumbers g)
      (𝒵.label X) (𝒵.label X).coord (fun j ↦ (c.historyTests.ε j).toReal) (W z)) S)
    {r K : ℝ} {hr : G.IsLogRadius r}
    {A : Set (PairOn N ((C.pi n t.label.ord_le).unionSites X))}
    (hI : t.label.IsBoxRemainderExtension (op n) X (c.stageNumbers g) (R X) s hr c.hG A K I)
    (J : E → Form1 N C.size)
    (ha : DifferentiableOn ℂ (fun z ↦ (PairOn.ofConfig
      ((C.pi n t.label.ord_le).unionSites X) (U z) (J z)).toAmbient) S)
    (hm : Set.MapsTo (fun z ↦ PairOn.ofConfig _ (U z) (J z)) S
      (A ∩ {q | q.MemComplexified G})) :
    AnalyticOnNhd ℂ (fun z ↦ t.complexLumpedValue D c T' ℓ' g op γr h𝒳 hL R s hX 𝒵 I
      (U z) (c₁ z) (b z) f (H₁ z) (H₂ z) (H₃ z) F p (W z)) S := by
  have hi := hI.holomorphicOn.analyticOnNhd_comp hS ha hm
  unfold complexLumpedValue oldBodyValue
  refine (((analyticOnNhd_const.add ((AnalyticOnNhd.add ?_ ?_).sub (hn.add hR))).add
    (hw.add he)).add hg).add hi
  · exact Finset.analyticOnNhd_fun_sum _ ho
  · exact Finset.analyticOnNhd_fun_sum _ hrl

end CoreTerm

end CoreLean.WilsonLoop

end
