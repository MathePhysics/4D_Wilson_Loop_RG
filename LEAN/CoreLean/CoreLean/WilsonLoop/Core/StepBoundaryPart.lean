module

public import CoreLean.WilsonLoop.Core.BoundaryTermsLink
public import CoreLean.WilsonLoop.Core.StepBoundaryValues
public import CoreLean.WilsonLoop.Core.StepTermParts

@[expose] public section

/-! # The boundary terms and the relic terms as a part of the exponent at a step

Core, the proof of `prop:inner-exponent`, the hypothesis (e), and `prop:boundary-potentials`. The boundary part and the relic part of the action of a term are
one sum over the pairs `(j, X)` of the boundary domains and the relic regions of the label.

* `TermAction.bIdx`, `bdIdx`, `bdFam`: the index set, the domains, and the families.
* `TermAction.boundaryPart_add_relicPart`: the sum.
* `HistoryTests.BoundaryChangeStep.isExponentPart_boundaryPart`: the part of the exponent. -/

open Matrix Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid GaugeGroup GaugeGroup.LieSpace Blocks LatticePaths
open Lattices SeqDom SequenceIndex SequenceAverages MultiscaleAverages RetainedUnit RetainedGauge RetainedVariational RelativeAverage WalkFamilies
open RetainedSmallField WalkLocal SequenceOperators DomainSeq

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

namespace TermAction

variable {C : CubeSystem} {P : Type*} (T : TermAction N C P) {n : ℕ} (ℓ : Label C n) {R₀ : ℕ} [NeZero R₀]
  (D : DomainSeq C.toScales C.eM C.eM_le_mT R₀) (hn : n ≤ D.toSeqDom.k)

/-- The pairs `(j, X)` of the boundary domains of a label. -/
def bIdx : Finset (FinerIdx (S := D.toSeqDom) hn) :=
  Finset.univ.sigma fun i : Fin (n + 1) => Fin.cases (motive := fun i => Finset (Finset (FinerIdx.grid (S := D.toSeqDom) hn i).Idx)) ∅
    (fun j => ℓ.boundaryDomains j) i

/-- The scale and the domain of a boundary term or of a relic term. -/
def bdIdx : FinerIdx (S := D.toSeqDom) hn ⊕ {r // r ∈ ℓ.relics} → FinerIdx (S := D.toSeqDom) hn := Sum.elim id (T.relicIdx ℓ D hn)

/-- The family of a boundary term or of a relic term, on the lattice of the sequence. -/
def bdFam : (i : FinerIdx (S := D.toSeqDom) hn ⊕ {r // r ∈ ℓ.relics}) →
    BoundaryFamily N (FinerIdx.grid (S := D.toSeqDom) hn (T.bdIdx ℓ D hn i).1) (T.bdIdx ℓ D hn i).1 P
  | .inl i => T.bFam D hn i
  | .inr r => (T.relic r.1 (ℓ.relic_scale_le_k r.2)).term.castGrid D.size_eq_N0 (FinerIdx.grid hn (T.relicIdx ℓ D hn r).1) rfl

/-- The index set of the boundary terms and the relic terms. -/
def bdSet : Finset (FinerIdx (S := D.toSeqDom) hn ⊕ {r // r ∈ ℓ.relics}) := (bIdx ℓ D hn).disjSum ℓ.relics.attach

/-- **The boundary part and the relic part of the action are one sum.** -/
theorem boundaryPart_add_relicPart (hG : G.LieInput) (a : ℂ) (U : Config N C.size) (F : ScaleForms N C.size) (p : P) (h : ScaleForms N C.size) :
    T.boundaryPart ℓ a hG U F p h + T.relicPart ℓ a hG U F p h = ∑ i ∈ bdSet ℓ D hn,
      T.bdFam ℓ D hn i (T.bdIdx ℓ D hn i).2 (pairRestrict _ (U.cast D.size_eq_N0, current a hG (U.cast D.size_eq_N0)))
        (fun l => Form1.cast D.size_eq_N0 (F l)) p 1 fun l => Form1.cast D.size_eq_N0 (h (l + 1)) := by
  rw [T.boundaryPart_eq_sum ℓ D hn hG, T.relicPart_eq_sum ℓ D hn hG, bdSet, Finset.sum_disjSum]
  refine congrArg₂ (fun a b : ℂ => a + b) ?_ rfl
  rw [bIdx, Finset.sum_sigma, Fin.sum_univ_succ]
  refine Eq.symm (Eq.trans (congrArg₂ (fun a b : ℂ => a + b) (Finset.sum_empty) rfl) (zero_add _))

end TermAction

section Step

variable [CompactSpace G.carrier] {C : CubeSystem} {H : HistoryTests C G} {n : ℕ} {hk : n < C.k}
  {eM₁ R₂ : ℕ} {t : CoreTerm C G n} {σ : t.label.StepChoice hk} {S : H.BoundaryChangeStep eM₁ R₂ σ} {c : DensityConstants C G}

namespace HistoryTests.BoundaryChangeStep

/-- The numbers of the boundary fields of a term are those of the step. -/
theorem boundaryParams_eq (S : H.BoundaryChangeStep eM₁ R₂ σ) (hc : c.cubeTest = H.cubeTest) (h𝔱 : c.𝔱 = H.𝔱) : c.boundaryParams = S.P := by
  have h1 : c.boundaryParams.toCubeTestParams = S.P.toCubeTestParams := hc.trans S.toCubeTestParams_eq.symm
  have h2 : c.boundaryParams.𝔱 = S.P.𝔱 := h𝔱.trans S.𝔱_eq.symm
  revert h1 h2
  generalize c.boundaryParams = P
  generalize S.P = P'
  intro h1 h2
  cases P
  cases P'
  congr

/-- The old sequence of the step is the sequence of the old label. -/
theorem oldSeq_seqDom_eq {ℓ : Label C n} {σ : ℓ.StepChoice hk} (S : H.BoundaryChangeStep eM₁ R₂ σ) : oldSeq S.seqDom n = ℓ.toDomainSeq.toSeqDom :=
  ((ℓ.step σ S.hLR).toDomainSeq.oldSeq_toSeqDom n).trans
    (congrArg (fun D : DomainSeq C.toScales C.eM C.eM_le_mT 27 => D.toSeqDom) (Label.truncate_toDomainSeq_step ℓ σ S.hLR))

/-- The axial gauge of the tests is that of the boundary field. -/
theorem isAxialGauge_params {ℓ : Label C n} {σ : ℓ.StepChoice hk} (S : H.BoundaryChangeStep eM₁ R₂ σ)
    (h𝔱 : H.𝔱 = TransportRule.mean C.toScales H.cubeTest.hr H.cubeTest.hG) {F : GField G C.size}
    (h : ℓ.toDomainSeq.IsAxialGauge (TransportRule.mean C.toScales H.cubeTest.hr H.cubeTest.hG) H.cubeTest.hr F) :
    ℓ.toDomainSeq.IsAxialGauge S.P.𝔱 S.P.hr F := by
  rw [S.𝔱_eq, h𝔱]
  have key : ∀ (r' : ℝ) (hr' : G.IsLogRadius r'), r' = H.cubeTest.r →
      ℓ.toDomainSeq.IsAxialGauge (TransportRule.mean C.toScales H.cubeTest.hr H.cubeTest.hG) hr' F := by
    rintro _ hr' rfl
    exact h
  exact key _ S.P.hr S.r_eq

end HistoryTests.BoundaryChangeStep

variable {R₀ : SeqDom} {P₀ : DerivedConstants S.P.hG R₀.L} {ν : SettingNumbers} {κ mm B₃ εBF cloc ε₁ : ℝ} {ΩD : Set (Tor (ellT S.seqDom.L S.seqDom.mT))}
  (hst : S.W.IsStepSupport H.cubeTest.hr S.P.hG H.cubeTest.a₀v H.cubeTest.a₁v B₃ εBF cloc (Data.afterStep H.cubeTest.hr n hk S.V S.Vn) ε₁ n ν.mc ν.mw ν.RW
    ΩD) (hL : C.L = R₀.L) (Q : PairSetting S.P.hG S.seqDom) (hQ : Q.HasNumbers P₀ ν κ)

open Classical in
/-- **The boundary part and the relic part of the exponent at a step** (Core, the proof of `prop:inner-exponent`, the hypothesis (e)): the terms satisfy the
hypotheses of `prop:boundary-potentials`; the boundary fields are those of the formation at the two backgrounds. -/
theorem HistoryTests.BoundaryChangeStep.isExponentPart_boundaryPart (h𝔱 : H.𝔱 = TransportRule.mean C.toScales H.cubeTest.hr H.cubeTest.hG)
    (OD : OldTermData S.seqDom n) (hNt : IsLeast {m : ℕ | ((C.L : ℝ) ^ m)⁻¹ ≤ mm} OD.Nt)
    {rM : ℝ} {F : WalkNums} {hj : n < S.seqDom.k} {mw : ℕ} {hmw' : mw ≤ (oldSeq S.seqDom n).mM} {hC : RetainedBaseCells (oldSeq S.seqDom n) mw}
    {γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇ : ℝ}
    {O : StepObjs S.P.hG rM F (S := (hst.toStepGeometry hL Q hQ OD hNt).S) hj hmw' hC (hst.toStepGeometry hL Q hQ OD hNt).ΩD
      (hst.toStepGeometry hL Q hQ OD hNt).Q (hst.toStepGeometry hL Q hQ OD hNt).D.U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇} {g : ℝ}
    {𝒜 : Set (hst.toStepGeometry hL Q hQ OD hNt).Fld} {Bb ε : ℝ}
    {ℋ : (hst.toStepGeometry hL Q hQ OD hNt).Fld → Form1 N (SequenceAverages.N0 (hst.toStepGeometry hL Q hQ OD hNt).S)}
    (h : StepWalkField O g 𝒜 Bb ε ℋ)
    (hmin : ∀ B ∈ 𝒜, SupportedMinimalField (oldSeq (hst.toStepGeometry hL Q hQ OD hNt).S n) S.P.hG (hst.toStepGeometry hL Q hQ OD hNt).W H.cubeTest.a₀v
      (movedData (hst.toStepGeometry hL Q hQ OD hNt).S n (hst.toStepGeometry hL Q hQ OD hNt).D.U (Bprime O.σ ((g : ℂ) • B)))
      (restrictSupport (oldSeq (hst.toStepGeometry hL Q hQ OD hNt).S n) (hst.toStepGeometry hL Q hQ OD hNt).W (S.oldField B)))
    {m₁ R₁ : ℕ} {CS δ₀ : ℝ} (hsz : StepSizes S.seqDom n mw hmw' hC (F.δ / 4) m₁ R₁ CS δ₀) (hC₁₉ : 0 ≤ C₁₉) (hβ : 0 ≤ F.β)
    (hβ1 : F.β ≤ 1) (hL11 : 11 ≤ C.L) (hR : 8 ≤ S.seqDom.R) {κ' : ℝ} (hκ : 5 * (kappaC + 7) ≤ κ') (hκp : 2 ^ 10 * κ' ≤ κp) {cζ : ℝ} (hcζ : 0 ≤ cζ)
    (hζ : ∀ (k : Fin 4 → Fin (StepCubes.stepQ S.seqDom n)) X, ZetaBounds S.seqDom X n cζ (StepCubes.stepZeta S.seqDom n k)) {ts η : ℝ}
    (hη0 : 0 < η) (hη : 2 * η ≤ ts) (hη₀ : 2 * (C.L : ℝ) ^ 3 * FieldNums.η₀ hmw' hC F κp C₁₉ Bb ≤ η)
    -- the geometry and the functions of the terms
    {τ : FinerIdx (S := S.seqDom) hj.le ⊕ {r // r ∈ t.label.relics} → BoundaryTerm N S.seqDom n hj.le}
    {near : FinerIdx (S := S.seqDom) hj.le ⊕ {r // r ∈ t.label.relics} → Prop}
    {w : FinerIdx (S := S.seqDom) hj.le ⊕ {r // r ∈ t.label.relics} → ℝ} {d₀ : ℕ} {Nc : Fin (n + 1) → ℝ} {B₀ : ℝ}
    (hlay : ∀ i ∈ TermAction.bdSet t.label (t.label.step σ S.hLR).toDomainSeq hj.le, ∀ x ∈ fineSet S.seqDom (τ i).dom,
      oldScale S.seqDom n mw hmw' hC x ≤ (τ i).lay)
    (hterm : ∀ i ∈ TermAction.bdSet t.label (t.label.step σ S.hLR).toDomainSeq hj.le,
      GuardedFam S.P.hG S.seqDom (τ i).dom (τ i).inner n F.β (hst.toStepGeometry hL Q hQ OD hNt).D.U ts (nearFactor S.seqDom n F d₀) (τ i).Φ
        (w i * Real.exp (-(κ' * (τ i).idx.size))))
    (hw : ∀ i ∈ TermAction.bdSet t.label (t.label.step σ S.hLR).toDomainSeq hj.le, 0 ≤ w i) (hd₀ : 0 < d₀)
    (hball : ∀ x, ∀ z ∈ S.seqDom.Ω (n + 1), dist x z < ((d₀ + S.seqDom.L ^ n : ℕ) : ℝ) * eta S.seqDom.L S.seqDom.k → x ∈ S.seqDom.Ω n)
    (hnear : ∀ i ∈ TermAction.bdSet t.label (t.label.step σ S.hLR).toDomainSeq hj.le, near i → ∀ x ∈ fineSet S.seqDom (τ i).dom,
      ∀ z ∈ S.seqDom.Ω (n + 1), ((d₀ + 2 * S.seqDom.L ^ n : ℕ) : ℝ) * eta S.seqDom.L S.seqDom.k ≤ dist (S.seqDom.ef x) z)
    (hinner : ∀ i ∈ TermAction.bdSet t.label (t.label.step σ S.hLR).toDomainSeq hj.le, ∀ x ∈ fineSet S.seqDom (τ i).inner, ∀ z ∈ S.seqDom.Ω (n + 1),
      ((d₀ + 2 * S.seqDom.L ^ n : ℕ) : ℝ) * eta S.seqDom.L S.seqDom.k ≤ dist (S.seqDom.ef x) z)
    (hcount : ∀ (i : Fin (n + 1)) (Δ : (FinerIdx.grid (S := S.seqDom) hj.le i).Idx),
      ∑ s ∈ (TermAction.bdSet t.label (t.label.step σ S.hLR).toDomainSeq hj.le).filter near with max (τ s).lay (τ s).idx.1 = (i : ℕ) ∧
        Δ ∈ CubeGrid.cover (FinerIdx.grid (S := S.seqDom) hj.le (τ s).idx.1) (FinerIdx.grid (S := S.seqDom) hj.le i) (τ s).idx.2,
          w s * Real.exp (-((kappaC + 1) * (τ s).idx.size)) ≤ Nc i)
    (hfar : ∀ i ∈ TermAction.bdSet t.label (t.label.step σ S.hLR).toDomainSeq hj.le, ¬ near i →
      6 * (S.seqDom.L : ℝ) ^ (n + 1 - ((τ i).idx.1 : ℕ)) ≤ (τ i).idx.size)
    (hinj : ∀ i ∈ TermAction.bdSet t.label (t.label.step σ S.hLR).toDomainSeq hj.le, ∀ i' ∈ TermAction.bdSet t.label (t.label.step σ S.hLR).toDomainSeq hj.le,
      ¬ near i → ¬ near i' → (τ i).idx = (τ i').idx → i = i')
    (hB : ∀ i ∈ TermAction.bdSet t.label (t.label.step σ S.hLR).toDomainSeq hj.le, ¬ near i → w i ≤ B₀) (hB₀ : 0 ≤ B₀)
    -- the move
    {h₀ : ℕ} {cm Cm α : ℝ} (K : MoveConst G h₀ cm Cm) (hMS : MoveSeq h₀ (oldSeq S.seqDom n))
    (hcm : 2 * (C.L : ℝ) ^ 3 * FieldNums.η₀ hmw' hC F κp C₁₉ Bb ≤ cm)
    (hbase : SmallMove G (oldSeq S.seqDom n) cm (hst.toStepGeometry hL Q hQ OD hNt).D.U 0 0 α Set.univ)
    (hplaq : ∀ i ≤ (oldSeq S.seqDom n).k, ∀ μ ν x, μ ≠ ν → PlaqIn ((hst.toStepGeometry hL Q hQ OD hNt).W ∩ (oldSeq S.seqDom n).ef ⁻¹' (oldSeq S.seqDom n).Ω i) μ ν x →
      hs ((plaq (hst.toStepGeometry hL Q hQ OD hNt).D.U μ ν x : Matrix (Fin N) (Fin N) ℂ) - 1) ≤
        α * (a0 (oldSeq S.seqDom n) / sp (oldSeq S.seqDom n).L (oldSeq S.seqDom n).k i) ^ 2)
    -- the two backgrounds
    (hcP : c.boundaryParams = S.P)
    (hax : ∀ B ∈ 𝒜, t.label.toDomainSeq.IsAxialGauge (TransportRule.mean C.toScales H.cubeTest.hr H.cubeTest.hG) H.cubeTest.hr (S.oldBackground (S.ofForm B)))
    (hreg : ∀ B ∈ 𝒜, SupportField.restrict S.W.sites (S.oldBackground (S.ofForm B)) ∈ regularFields t.label.toDomainSeq S.W.sites H.cubeTest.hG H.cubeTest.a₀v)
    (hdata : ∀ B ∈ 𝒜, SupportField.restrict S.W.sites (S.oldBackground (S.ofForm B)) ∈
      fieldsWithData H.cubeTest.hr t.label.toDomainSeq S.W.sites (S.fieldData (S.ofForm B)))
    (hsupp : n ≠ 0 → S.W.sites = t.label.supportPlus) (hRM : 2 * C.L ≤ 27 * C.L ^ S.P.eMc) (ha₁ : 0 ≤ S.P.a₁v) (ha₀ : 0 ≤ S.P.a₀v)
    (hac : S.P.a₀v ≤ regAvgSmallConst G S.P.r C.L) (hBε : B₃ * ε₁ ≤ regAvgSmallConst G S.P.r C.L) (hM₂ : (C.L + 9) * C.M₂ ≤ C.M)
    (hd : t.formation.IsBoundaryDefined S.P S.background) (hd' : ∀ B ∈ 𝒜, t.formation.IsBoundaryDefined S.P (S.oldBackground (S.ofForm B)))
    -- the families of the terms
    {Wb : FinerIdx (S := S.seqDom) hj.le ⊕ {r // r ∈ t.label.relics} → Set (Fin 4 × Site (SequenceAverages.N0 S.seqDom))}
    {geo : (i : FinerIdx (S := S.seqDom) hj.le ⊕ {r // r ∈ t.label.relics}) →
      BoundaryGeometry (FinerIdx.grid (S := S.seqDom) hj.le (t.action.bdIdx t.label (t.label.step σ S.hLR).toDomainSeq hj.le i).1)}
    (hlink : ∀ i ∈ TermAction.bdSet t.label (t.label.step σ S.hLR).toDomainSeq hj.le,
      BoundaryLink (oldSeq S.seqDom n) G (hst.toStepGeometry hL Q hQ OD hNt).W (t.action.bdFam t.label (t.label.step σ S.hLR).toDomainSeq hj.le i)
        (t.action.bdIdx t.label (t.label.step σ S.hLR).toDomainSeq hj.le i).2 (Wb i) (geo i)
          fun l => {b | (b.1, b.2.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0.symm) ∈ t.formation.boundaryBonds l})
    (x : t.Field) (hFl : ∀ i μ y, t.fluct x i μ y ∈ G.lie)
    (hbl : ∀ B ∈ 𝒜, ∀ i μ y, t.formation.boundaryFields c.boundaryParams (S.oldBackground (S.ofForm B)) i μ y ∈ G.lie)
    (hsmall : ∀ i ∈ TermAction.bdSet t.label (t.label.step σ S.hLR).toDomainSeq hj.le,
      ∀ (l : Fin (t.action.bdIdx t.label (t.label.step σ S.hLR).toDomainSeq hj.le i).1) μ y,
        (μ, y) ∈ (geo i).boundaryBondsIn (fun l => {b | (b.1, b.2.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0.symm) ∈ t.formation.boundaryBonds l})
            ((t.action.bdFam t.label (t.label.step σ S.hLR).toDomainSeq hj.le i).support
              (t.action.bdIdx t.label (t.label.step σ S.hLR).toDomainSeq hj.le i).2) (l + 1) →
          ‖((averaged (oldSeq S.seqDom n) (hst.toStepGeometry hL Q hQ OD hNt).D.U l μ (crd (oldSeq S.seqDom n) l ((oldSeq S.seqDom n).ef y)) *
              (t.formation.localFields S.P S.background (l + 1) μ (y.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0.symm) :
                (Matrix (Fin N) (Fin N) ℂ)ˣ)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ < 1 ∧
            Form1.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0 (t.formation.boundaryFields S.P S.background (l + 1)) μ y ∈ G.lieC ∧
            ‖Form1.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0 (t.formation.boundaryFields S.P S.background (l + 1)) μ y‖ ≤ 1 / 16)
    (hdom : ∀ B ∈ 𝒜, ∀ i ∈ TermAction.bdSet t.label (t.label.step σ S.hLR).toDomainSeq hj.le,
      boundaryTriple (S := oldSeq S.seqDom n) S.P.hG (hst.toStepGeometry hL Q hQ OD hNt).D.U 0 0 (Wb i)
        ((t.action.bdFam t.label (t.label.step σ S.hLR).toDomainSeq hj.le i).support (t.action.bdIdx t.label (t.label.step σ S.hLR).toDomainSeq hj.le i).2)
        ((geo i).boundaryBondsIn (fun l => {b | (b.1, b.2.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0.symm) ∈ t.formation.boundaryBonds l})
          ((t.action.bdFam t.label (t.label.step σ S.hLR).toDomainSeq hj.le i).support (t.action.bdIdx t.label (t.label.step σ S.hLR).toDomainSeq hj.le i).2))
        1 (fun l => Form1.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0 (t.formation.boundaryFields S.P S.background (l + 1))) (ℋ B) ∈
        (t.action.bdFam t.label (t.label.step σ S.hLR).toDomainSeq hj.le i).domain (t.action.bdIdx t.label (t.label.step σ S.hLR).toDomainSeq hj.le i).2
          (fun l => Form1.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0 (t.fluct x l)) (t.pending x))
    (hΦ : ∀ i ∈ TermAction.bdSet t.label (t.label.step σ S.hLR).toDomainSeq hj.le, ∃ z : ℂ, ∀ H', (τ i).Φ H' =
      boundaryMoveFn (S := oldSeq S.seqDom n) S.P.hG (t.action.bdFam t.label (t.label.step σ S.hLR).toDomainSeq hj.le i)
        (t.action.bdIdx t.label (t.label.step σ S.hLR).toDomainSeq hj.le i).2 (fun l => Form1.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0 (t.fluct x l))
        (t.pending x) (hst.toStepGeometry hL Q hQ OD hNt).D.U 0 0 (Wb i)
        ((geo i).boundaryBondsIn (fun l => {b | (b.1, b.2.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0.symm) ∈ t.formation.boundaryBonds l})
          ((t.action.bdFam t.label (t.label.step σ S.hLR).toDomainSeq hj.le i).support (t.action.bdIdx t.label (t.label.step σ S.hLR).toDomainSeq hj.le i).2))
        1 (fun l => Form1.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0 (t.formation.boundaryFields S.P S.background (l + 1))) H' - z) :
      IsExponentPart 𝒜 κ' (2 ^ 27 * (1 + 3 * cζ) * (η / ts) *
          (nearFactor S.seqDom n F d₀ * ∑ i : Fin (n + 1), (S.seqDom.L : ℝ) ^ (4 * (n - (i : ℕ))) *
            ((S.seqDom.L : ℝ) ^ 3 * layerOmega S.seqDom F) ^ (n -
                (i : ℕ) - 1) * Nc i + PolymerGrid.D7 * B₀))
        (fun B => (t.action.boundaryPart t.label (C.spacing 0) c.hG (S.oldBackground (S.ofForm B)).toConfig (t.fluct x) (t.pending x)
              (t.formation.boundaryFields c.boundaryParams (S.oldBackground (S.ofForm B))) +
            t.action.relicPart t.label (C.spacing 0) c.hG (S.oldBackground (S.ofForm B)).toConfig (t.fluct x) (t.pending x)
              (t.formation.boundaryFields c.boundaryParams (S.oldBackground (S.ofForm B)))) -
          (t.action.boundaryPart t.label (C.spacing 0) c.hG S.background.toConfig (t.fluct x) (t.pending x)
              (t.formation.boundaryFields c.boundaryParams S.background) +
            t.action.relicPart t.label (C.spacing 0) c.hG S.background.toConfig (t.fluct x) (t.pending x)
              (t.formation.boundaryFields c.boundaryParams S.background)))
        fun Y A => boundaryPot O (Quad.move (hst.toStepGeometry hL Q hQ OD hNt).D.U (bgV S.P.hG (WalkFamilies.walkSeq S.seqDom n mw hmw' hC) (hst.toStepGeometry hL Q hQ OD hNt).D.U)) g A
          (TermAction.bdSet t.label (t.label.step σ S.hLR).toDomainSeq hj.le) τ Y := by
  have hU := S.toStepGeometry_U h𝔱 hst hL Q hQ OD hNt
  have hT := S.oldSeq_seqDom_eq
  obtain ⟨-, -, hbax, hbreg⟩ := S.background_facts h𝔱 hst
  have hΩ : ∀ i, t.label.toDomainSeq.Ω i ⊆ (t.label.step σ S.hLR).toDomainSeq.Ω i := Label.Ω_subset_step_Ω t.label σ S.hLR
  have hB0 : 0 ≤ B₃ * ε₁ := mul_nonneg (zero_le_one.trans hst.one_le_B₃) hst.nonneg
  have hac' : H.cubeTest.a₀v ≤ regAvgSmallConst G S.P.r C.L := congrArg CubeTestParams.a₀v S.toCubeTestParams_eq ▸ hac
  have hW2 : ∀ {p₁ p₂ : BPt (oldSeq S.seqDom n)}, twoBlocks (oldSeq S.seqDom n) p₁ p₂ ⊆ (hst.toStepGeometry hL Q hQ OD hNt).W →
      ∀ z : Site C.size, z.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0 ∈ twoBlocks (oldSeq S.seqDom n) p₁ p₂ → z ∈ S.W.sites := fun hZ z hz =>
    Finset.mem_coe.1 (Site.cast_mem_image_cast.1 (hZ hz))
  -- the boundary fields of the two backgrounds
  have hval₁ : ∀ i ∈ TermAction.bdSet t.label (t.label.step σ S.hLR).toDomainSeq hj.le,
      ∀ (l : Fin (t.action.bdIdx t.label (t.label.step σ S.hLR).toDomainSeq hj.le i).1) μ y,
        (μ, y) ∈ (geo i).boundaryBondsIn (fun l => {b | (b.1, b.2.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0.symm) ∈ t.formation.boundaryBonds l})
            ((t.action.bdFam t.label (t.label.step σ S.hLR).toDomainSeq hj.le i).support
              (t.action.bdIdx t.label (t.label.step σ S.hLR).toDomainSeq hj.le i).2) (l + 1) →
          Form1.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0 (t.formation.boundaryFields S.P S.background (l + 1)) μ y =
            boundaryValue 1 1 (averaged (oldSeq S.seqDom n) (hst.toStepGeometry hL Q hQ OD hNt).D.U l μ
              (crd (oldSeq S.seqDom n) l ((oldSeq S.seqDom n).ef y)))
                (t.formation.localFields S.P S.background (l + 1) μ (y.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0.symm)) := fun i hi l μ y hy => by
    obtain ⟨-, -, p₁, p₂, hbb, hZ, -⟩ := (hlink i hi).field l μ y hy
    have hy1 : (μ, y.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0.symm) ∈ t.formation.boundaryBonds (l + 1) := hy.1
    obtain ⟨z, rfl⟩ := Site.cast_surjective (t.label.step σ S.hLR).toDomainSeq.size_eq_N0 y
    rw [Site.cast_symm_cast] at hy1 ⊢
    refine (t.formation.boundaryFields_cast_eq hT (t.label.step σ S.hLR).toDomainSeq.size_eq_N0 (S.isAxialGauge_params h𝔱 (hbax.mono hΩ)) hB0 hBε
      (mem_regularFields_of_Ω_subset hΩ hbreg) hy1 hbb (hW2 hZ)).trans ?_
    refine congrArg (fun M => boundaryValue 1 1 M (t.formation.localFields S.P S.background (l + 1) μ z : (Matrix (Fin N) (Fin N) ℂ)ˣ))
      (averaged_congr_of_bondBlocks hMS.mT_le hbb fun ρ x h1 h2 => ?_)
    rw [hU]
    exact (S.supportBackground_cast_apply (hZ h1) (hZ h2)).symm
  have hV := h.isExponentPart_boundaryTerms hsz hC₁₉ hβ hβ1 hL11 hR hκ hκp hcζ hζ hη0 hη hη₀ hlay hterm hw hd₀ hball hnear hinner hcount hfar hinj
    hB hB₀ K hMS hcm hbase hplaq hmin
    (fun B hB' => by rw [hU]; exact S.inAxialGauge_oldField h𝔱 hst (hax B hB') (hreg B hB')) hlink
    (Fl := fun l => Form1.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0 (t.fluct x l))
    (fun l μ y => by
      obtain ⟨z, rfl⟩ := Site.cast_surjective (t.label.step σ S.hLR).toDomainSeq.size_eq_N0 y
      exact (congrArg (· ∈ G.lie) (Form1.cast_apply_cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0 (t.fluct x l) μ z)).mpr (hFl l μ z))
    (p := t.pending x) (b := fun l => Form1.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0 (t.formation.boundaryFields S.P S.background (l + 1)))
    (b' := fun B l => Form1.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0
      (t.formation.boundaryFields S.P (S.oldBackground (S.ofForm B)) (l + 1)))
    (fun B hB' l μ y => by
      obtain ⟨z, rfl⟩ := Site.cast_surjective (t.label.step σ S.hLR).toDomainSeq.size_eq_N0 y
      refine (congrArg (· ∈ G.lie) (Form1.cast_apply_cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0
        (t.formation.boundaryFields S.P (S.oldBackground (S.ofForm B)) (l + 1)) μ z)).mpr ?_
      rw [← hcP]
      exact hbl B hB' (l + 1) μ z)
    (𝔳 := fun l μ y => t.formation.localFields S.P S.background (l + 1) μ (y.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0.symm))
    (fun i hi l μ y hy => ⟨hval₁ i hi l μ y hy, hsmall i hi l μ y hy⟩)
    (fun B hB' i hi l μ y hy => by
      obtain ⟨-, -, p₁, p₂, hbb, hZ, -⟩ := (hlink i hi).field l μ y hy
      have hy1 : (μ, y.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0.symm) ∈ t.formation.boundaryBonds (l + 1) := hy.1
      obtain ⟨z, rfl⟩ := Site.cast_surjective (t.label.step σ S.hLR).toDomainSeq.size_eq_N0 y
      rw [Site.cast_symm_cast] at hy1 ⊢
      rw [S.localFields_oldBackground_eq h𝔱 hst hsupp (hdata B hB') hRM ha₁ ha₀ hac hM₂ t.formation hd (hd' B hB') hy1]
      exact t.formation.boundaryFields_cast_eq hT (t.label.step σ S.hLR).toDomainSeq.size_eq_N0 (S.isAxialGauge_params h𝔱 (hax B hB')) hst.a₀v_nonneg
        hac' (hreg B hB') hy1 hbb (hW2 hZ))
    hdom hΦ
  refine ⟨fun B hB' => (hV.sum B hB').trans ?_, hV.bound, hV.cont, hV.congr⟩
  have e : PairConcrete.aC S.seqDom = ((C.spacing 0 : ℝ) : ℂ) := congrArg _ (t.label.step σ S.hLR).toDomainSeq.a0_toSeqDom
  rw [t.action.boundaryPart_add_relicPart t.label (t.label.step σ S.hLR).toDomainSeq hj.le c.hG,
    t.action.boundaryPart_add_relicPart t.label (t.label.step σ S.hLR).toDomainSeq hj.le c.hG, ← Finset.sum_sub_distrib, hcP, ← e]
  refine Finset.sum_congr rfl fun i hi => congrArg₂ (fun a b : ℂ => a - b) rfl ?_
  have hag : ∀ μ, ∀ y ∈ SequenceOperators.bondsOf (((t.action.bdFam t.label (t.label.step σ S.hLR).toDomainSeq hj.le i).support
      (t.action.bdIdx t.label (t.label.step σ S.hLR).toDomainSeq hj.le i).2 : Finset _) : Set (Site (SequenceAverages.N0 S.seqDom))) μ,
      (hst.toStepGeometry hL Q hQ OD hNt).D.U μ y = S.background.toConfig.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0 μ y := fun μ y hy => by
    rw [hU]
    exact S.supportBackground_cast_apply ((hlink i hi).support y hy.1) ((hlink i hi).support _ hy.2)
  exact ((hlink i hi).interior _ _ _ _ 1 _ (funext fun b => hag _ _ ⟨(mem_bondsIn.1 b.2).1, (mem_bondsIn.1 b.2).2⟩) fun b hb =>
    current_congr_interior S.P.hG hag hb).2

end Step

end WilsonLoop

end CoreLean

end
