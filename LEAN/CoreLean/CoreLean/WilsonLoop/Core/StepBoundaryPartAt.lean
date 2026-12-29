module

public import CoreLean.WilsonLoop.Core.StepFinerPart
public import CoreLean.WilsonLoop.Core.DensityTermLink
public import CoreLean.WilsonLoop.Core.ArgDensityTerms
public import CoreLean.WilsonLoop.Core.StepBoundaryValues

@[expose] public section

/-!
# The old boundary and relic terms as a part of the exponent at a background where they are defined

Core, the proof of `prop:inner-exponent`, with `prop:boundary-potentials`: at a background whose arguments lie in the set at which the old boundary and relic terms of the step are defined, their functions are
holomorphic, the forms of the fluctuation lie in their domains, and the averages of the background are close to the localised fields of the old label.

* `OldTerm.congr_scales`: the function of an old term reads the fields of its own scales only.
* `TermGeometry.withΦ`: the geometry of the terms does not depend on their functions.
* `HistoryTests.BoundaryChangeStep.exists_isExponentPart_oldBoundary`: the difference of the boundary and relic parts at the old background and at the background of the step is the sum of the potentials.
-/

open Set Filter

open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedUnit Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage WalkLocal PairConcrete WalkFamilies WalkBridge RetainedSmallField SequenceOperators BlockFormDirichlet BlockFormDirichlet.LayerBump
open Cubes CubeGrid Blocks

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {H : HistoryTests C G} {n : ℕ} {hk : n < C.k}
  {eM₁ R₂ : ℕ} {t : CoreTerm C G n} {σ : t.label.StepChoice hk} {S : H.BoundaryChangeStep eM₁ R₂ σ} {c : DensityConstants C G} {Dc : DensityCouplings N C} {Sp : DensitySpaces N C}

variable {R₀ : SeqDom} {P₀ : DerivedConstants S.P.hG R₀.L} {ν : SettingNumbers} {κ mm B₃ εBF cloc ε₁ : ℝ} {ΩD : Set (Tor (ellT S.seqDom.L S.seqDom.mT))}
  (hst : S.W.IsStepSupport H.cubeTest.hr S.P.hG H.cubeTest.a₀v H.cubeTest.a₁v B₃ εBF cloc (Data.afterStep H.cubeTest.hr n hk S.V S.Vn) ε₁ n ν.mc ν.mw ν.RW
    ΩD) (hL : C.L = R₀.L) (Q : PairSetting S.P.hG S.seqDom) (hQ : Q.HasNumbers P₀ ν κ)

/-- **The function of an old term reads the fields of the scales `i ≤ j` of the term only**, and so do the conditions at the arguments of a background. -/
theorem OldTerm.congr_scales {hG : G.LieInput} {S : SeqDom} {n j : ℕ} {P : Type*} {o : OldTerm N S n P} {Ω : ℕ → Finset (Site (SequenceAverages.N0 (oldSeq S n)))} {ρ : BoundaryRadii}
    (h : o.B.HasShapeAt G o.X Ω ρ o.geo o.Sd o.ad o.An) (hj : o.j ≤ j) {F F' : ScaleForms N (SequenceAverages.N0 S)} (hF : ∀ i ≤ o.j, F i = F' i) {U : Config N (SequenceAverages.N0 S)}
    {b b' : Fin j → Form1 N (SequenceAverages.N0 S)} (hb : ∀ i : Fin j, (i : ℕ) < o.j → b i = b' i) (p : P) (Xd : Set (Tor (ellT S.L S.mT))) :
    (o.fn hG hj F p Xd (RepArgs.ofBackground hG (PairConcrete.aC S) U b) = o.fn hG hj F' p Xd (RepArgs.ofBackground hG (PairConcrete.aC S) U b')) ∧
      ∀ {c α β ts E : ℝ} {Zs : Set (Tor (ellT S.L S.mT))}, o.IsRead hG hj c α F p Xd Zs β ts E (RepArgs.ofBackground hG (PairConcrete.aC S) U b) →
        o.IsRead hG hj c α F' p Xd Zs β ts E (RepArgs.ofBackground hG (PairConcrete.aC S) U b') := by
  obtain ⟨𝒟, 𝔘, adm, anchors, hB, -, hX, -⟩ := h.shape
  obtain ⟨k1, k2⟩ := hB.scale_local o.X hX F F' hF p
  have hm : (RepArgs.ofBackground hG (PairConcrete.aC S) U b).moveBase hG hj = (RepArgs.ofBackground hG (PairConcrete.aC S) U b').moveBase hG hj := by
    rw [RepArgs.moveBase_ofBackground hj, RepArgs.moveBase_ofBackground hj]
    exact congrArg (fun q => (⟨U, 0, 0, 1, q⟩ : MoveBase N (SequenceAverages.N0 S) o.j)) (funext fun i => hb (Fin.castLE hj i) i.2)
  have hf : ∀ (e : MoveBase N (SequenceAverages.N0 S) o.j) H, e.fn hG o.B o.geo o.Sd o.X F p (bondsSet S Xd) H = e.fn hG o.B o.geo o.Sd o.X F' p (bondsSet S Xd) H := fun e H => k2 _ _ _
  refine ⟨funext fun H => ?_, fun hx => ?_⟩
  · unfold OldTerm.fn
    refine congrArg₂ (fun a c : ℂ => a - c) ((congrArg (fun e => MoveBase.fn hG o.B o.geo o.Sd o.X F p (bondsSet S Xd) e H) hm).trans (hf _ H)) ?_
    split_ifs
    · exact (congrArg (fun e => MoveBase.fn hG o.B o.geo o.Sd o.X F p (bondsSet S Xd) e 0) hm).trans (hf _ 0)
    · rfl
  · unfold OldTerm.IsRead at hx ⊢
    rw [hm] at hx
    exact ⟨hx.support, hx.D_mem, hx.r_mem, hx.field, hx.bonds, fun H hH t ht h1 h2 => ⟨(hx.dom H hH t ht h1 h2).1, k1.subset (hx.dom H hH t ht h1 h2).2.1, (hx.dom H hH t ht h1 h2).2.2⟩⟩

/-- The geometry of the terms does not depend on their functions. -/
theorem TermGeometry.withΦ {S : SeqDom} {n mw : ℕ} {hmw' : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw} {hn : n ≤ S.k} {ι : Type*} {T : Finset ι} {τ : ι → BoundaryTerm N S n hn}
    {near : ι → Prop} {w : ι → ℝ} {d₀ : ℕ} {Nc : Fin (n + 1) → ℝ} {B₀ : ℝ} (h : TermGeometry hmw' hC T τ near w d₀ Nc B₀) {Φ : ι → Form1 N (SequenceAverages.N0 S) → ℂ} (hr : ∀ i, FormReads (τ i).dom (Φ i)) :
    TermGeometry hmw' hC T (fun i => (τ i).withΦ (Φ i) (hr i)) near w d₀ Nc B₀ :=
  ⟨h.layer, h.w_nonneg, h.d₀_pos, h.ball, h.near_dist, h.inner_dist, h.near_count, h.far_size, h.far_inj, h.far_w, h.B₀_nonneg⟩

/-- **The old boundary and relic terms as a part of the exponent**, at a background with the arguments in `oldDomain`. -/
theorem HistoryTests.BoundaryChangeStep.exists_isExponentPart_oldBoundary (h𝔱 : H.𝔱 = TransportRule.mean C.toScales H.cubeTest.hr H.cubeTest.hG)
    (OD : OldTermData S.seqDom n) (hNt : IsLeast {m : ℕ | ((C.L : ℝ) ^ m)⁻¹ ≤ mm} OD.Nt) (hden : t.IsDensityTerm c Dc Sp)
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
    (hβ1 : F.β ≤ 1) (hL11 : 11 ≤ C.L) (hR : 8 ≤ S.seqDom.R) (hκ : 5 * (kappaC + 7) ≤ c.κ) (hκp : 2 ^ 10 * c.κ ≤ κp) {cζ : ℝ} (hcζ : 0 ≤ cζ)
    (hζ : ∀ (k : Fin 4 → Fin (StepCubes.stepQ S.seqDom n)) X, ZetaBounds S.seqDom X n cζ (StepCubes.stepZeta S.seqDom n k)) {ts η : ℝ}
    (hη0 : 0 < η) (hη : 2 * η ≤ ts) (hη₀ : 2 * (C.L : ℝ) ^ 3 * FieldNums.η₀ hmw' hC F κp C₁₉ Bb ≤ η)
    -- the move
    {h₀ : ℕ} {cm Cm αm : ℝ} (K : MoveConst G h₀ cm Cm) (hMS : MoveSeq h₀ (oldSeq S.seqDom n)) (hcm : η ≤ cm) (hαm : (C.L : ℝ) ^ 2 * cloc ≤ cm) (hα0 : 0 ≤ cloc)
    -- the two backgrounds
    (hcP : c.boundaryParams = S.P)
    (hax : ∀ B ∈ 𝒜, t.label.toDomainSeq.IsAxialGauge (TransportRule.mean C.toScales H.cubeTest.hr H.cubeTest.hG) H.cubeTest.hr (S.oldBackground (S.ofForm B)))
    (hreg : ∀ B ∈ 𝒜, SupportField.restrict S.W.sites (S.oldBackground (S.ofForm B)) ∈ regularFields t.label.toDomainSeq S.W.sites H.cubeTest.hG H.cubeTest.a₀v)
    (hdata : ∀ B ∈ 𝒜, SupportField.restrict S.W.sites (S.oldBackground (S.ofForm B)) ∈
      fieldsWithData H.cubeTest.hr t.label.toDomainSeq S.W.sites (S.fieldData (S.ofForm B)))
    (hsupp : n ≠ 0 → S.W.sites = t.label.supportPlus) (hRM : 2 * C.L ≤ 27 * C.L ^ S.P.eMc) (ha₁ : 0 ≤ S.P.a₁v) (ha₀ : 0 ≤ S.P.a₀v)
    (hac : S.P.a₀v ≤ regAvgSmallConst G S.P.r C.L) (hBε : B₃ * ε₁ ≤ regAvgSmallConst G S.P.r C.L) (hM₂ : (C.L + 9) * C.M₂ ≤ C.M)
    (hd : t.formation.IsBoundaryDefined S.P S.background) (hd' : ∀ B ∈ 𝒜, t.formation.IsBoundaryDefined S.P (S.oldBackground (S.ofForm B)))
    (hle : G.carrier ≤ G.complexified) (hc : t.HasCountableBoundaryTerms) (hB₀ : 0 ≤ c.B₀) (hR11 : ∀ i ≤ n + 1, 11 ≤ C.R i) (hRR : ∀ m, m + 2 ≤ n → C.eR m ≤ C.eR (m + 2) + 1)
    {h15 : 15 ≤ C.L} {h11 : 11 ≤ C.R (n + 1)} {hΩ : DistGE (8 * (C.M * C.R (n + 1) * C.L ^ (n + 1))) ((t.label.step σ S.hLR).toDomainSeq.Ω (n + 1)) (t.label.Z n)}
    (hZ : 1 ≤ n → ∀ z ∈ t.label.support, (z.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0 : Site (SequenceAverages.N0 S.seqDom)) ∈ (hst.toStepGeometry hL Q hQ OD hNt).W)
    (x : t.Field) (hFl : ∀ i μ y, t.fluct x i μ y ∈ G.lie)
    (hbl : ∀ B ∈ 𝒜, ∀ i μ y, t.formation.boundaryFields c.boundaryParams (S.oldBackground (S.ofForm B)) i μ y ∈ G.lie)
    (hclose : ∀ {m : ℕ} (hm : m < n) {μ : Fin 4} {y : Site C.size}, (μ, y) ∈ t.formation.boundaryBonds (m + 1) →
      ‖(((fieldAverage C.toScales S.P.hr m (hm.le.trans hk.le) S.background μ ((C.cells m (hm.le.trans hk.le)).cubeOf y) *
        (t.formation.localFields S.P S.background (m + 1) μ y)⁻¹ : G.carrier) : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ < 1)
    -- the old terms at the arguments of the background
    {lam : FinerIdx (S := S.seqDom) hj.le ⊕ {r // r ∈ t.label.relics} → ℝ} {Ωb : ℕ → Finset (Site (SequenceAverages.N0 S.seqDom))} {Kb : ℕ → ℝ} (hKb : ∀ m, 0 ≤ Kb m)
    (hlam : ∀ i ∈ TermAction.bdSet t.label (t.label.step σ S.hLR).toDomainSeq hj.le, (t.oldTerm c (t.label.step σ S.hLR).toDomainSeq hj.le (lam i) Ωb i).B.HasShapeAt G (t.oldTerm c (t.label.step σ S.hLR).toDomainSeq hj.le (lam i) Ωb i).X Ωb ⟨c.rotationRadius, lam i, c.boundaryFieldRadius⟩ (t.oldTerm c (t.label.step σ S.hLR).toDomainSeq hj.le (lam i) Ωb i).geo (t.oldTerm c (t.label.step σ S.hLR).toDomainSeq hj.le (lam i) Ωb i).Sd (t.oldTerm c (t.label.step σ S.hLR).toDomainSeq hj.le (lam i) Ωb i).ad (t.oldTerm c (t.label.step σ S.hLR).toDomainSeq hj.le (lam i) Ωb i).An)
    (hread : ∀ i ∈ TermAction.bdSet t.label (t.label.step σ S.hLR).toDomainSeq hj.le, (t.oldTerm c (t.label.step σ S.hLR).toDomainSeq hj.le (lam i) Ωb i).IsRead S.P.hG (oldTerm_scale_le (hj := hj) i) cm αm (fun l => Form1.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0 (t.fluct x l)) (t.pending x) (hden.bdTerm hj h15 h11 hΩ i).dom
      (hden.bdTerm hj h15 h11 hΩ i).inner F.β ts (nearFactor S.seqDom n F (4 * Label.reach C n)) (RepArgs.ofBackground S.P.hG (PairConcrete.aC S.seqDom) (hst.toStepGeometry hL Q hQ OD hNt).D.U (fun l : Fin (n + 1) => Form1.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0 (t.formation.boundaryFields S.P S.background (l + 1)))))
    (hvar : ∀ r, .inr r ∈ TermAction.bdSet t.label (t.label.step σ S.hLR).toDomainSeq hj.le → (t.oldTerm c (t.label.step σ S.hLR).toDomainSeq hj.le (lam (.inr r)) Ωb (.inr r)).IsLe S.P.hG (oldTerm_scale_le (hj := hj) (.inr r)) (fun l => Form1.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0 (t.fluct x l)) (t.pending x)
      (hden.bdTerm hj h15 h11 hΩ (.inr r)).dom (hden.bdTerm hj h15 h11 hΩ (.inr r)).inner F.β ts (nearFactor S.seqDom n F (4 * Label.reach C n)) (Kb r.1.1) (RepArgs.ofBackground S.P.hG (PairConcrete.aC S.seqDom) (hst.toStepGeometry hL Q hQ OD hNt).D.U (fun l : Fin (n + 1) => Form1.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0 (t.formation.boundaryFields S.P S.background (l + 1))))) :
    ∃ ε' : ℝ, IsExponentPart 𝒜 c.κ ε'
        (fun B => (t.action.boundaryPart t.label (C.spacing 0) c.hG (S.oldBackground (S.ofForm B)).toConfig (t.fluct x) (t.pending x)
              (t.formation.boundaryFields c.boundaryParams (S.oldBackground (S.ofForm B))) +
            t.action.relicPart t.label (C.spacing 0) c.hG (S.oldBackground (S.ofForm B)).toConfig (t.fluct x) (t.pending x)
              (t.formation.boundaryFields c.boundaryParams (S.oldBackground (S.ofForm B)))) -
          (t.action.boundaryPart t.label (C.spacing 0) c.hG S.background.toConfig (t.fluct x) (t.pending x)
              (t.formation.boundaryFields c.boundaryParams S.background) +
            t.action.relicPart t.label (C.spacing 0) c.hG S.background.toConfig (t.fluct x) (t.pending x)
              (t.formation.boundaryFields c.boundaryParams S.background)))
        fun Y A => boundaryPot O (Quad.move (hst.toStepGeometry hL Q hQ OD hNt).D.U (bgV S.P.hG (WalkFamilies.walkSeq S.seqDom n mw hmw' hC) (hst.toStepGeometry hL Q hQ OD hNt).D.U)) g A
          (TermAction.bdSet t.label (t.label.step σ S.hLR).toDomainSeq hj.le) (S.oldBoundaryTerm (hj := hj) S.P.hG hden h15 h11 hΩ lam Ωb (fun l => Form1.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0 (t.fluct x l)) (t.pending x) (RepArgs.ofBackground S.P.hG (PairConcrete.aC S.seqDom) (hst.toStepGeometry hL Q hQ OD hNt).D.U (fun l : Fin (n + 1) => Form1.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0 (t.formation.boundaryFields S.P S.background (l + 1))))) Y := by
  classical
  have hκp0 : 0 < κp := lt_of_lt_of_le (by have : (0 : ℝ) ≤ kappaC := by unfold kappaC; positivity
                                           linarith only [hκ, this]) hκp
  have hUG := (hst.toStepGeometry hL Q hQ OD hNt).D.U_G
  have hΩs : ∀ i, t.label.toDomainSeq.Ω i ⊆ (t.label.step σ S.hLR).toDomainSeq.Ω i := Label.Ω_subset_step_Ω t.label σ S.hLR
  obtain ⟨-, -, hbax, hbreg⟩ := S.background_facts h𝔱 hst
  haveI : Fact (S.seqDom.IsWide (hst.toStepGeometry hL Q hQ OD hNt).ΩD) := ⟨(hst.toStepGeometry hL Q hQ OD hNt).isWide⟩
  -- the background as the base of the move
  have hcol : SupportCollar (oldSeq S.seqDom n) (hst.toStepGeometry hL Q hQ OD hNt).W :=
    supportCollar_oldSeq (S.W.supportCollar (hst.two_le_R₂.trans (Nat.le_mul_of_pos_right _ (pow_pos C.L_pos _))))
  have hbd : RetainedBaseFieldBounds (S := oldSeq S.seqDom n) S.P.hG (hst.toStepGeometry hL Q hQ OD hNt).W (hst.toStepGeometry hL Q hQ OD hNt).D.U cloc :=
    WalkFamilies.baseFieldBounds_oldSeq S.P.hG S.seqDom n (hst.toStepGeometry hL Q hQ OD hNt).field_bounds
  have hbase : SmallMove G (oldSeq S.seqDom n) cm (hst.toStepGeometry hL Q hQ OD hNt).D.U 0 0 cloc Set.univ :=
    ⟨hα0, hαm, hUG, fun p _ hp => retained_support_continued_determining_plaquettes _ S.P.hG hcol (by exact_mod_cast hMS.RM_le) _ hα0 hbd p hp,
      fun _ _ => ⟨(G.lieCSubmodule S.P.hG).zero_mem, (G.lieCSubmodule S.P.hG).zero_mem⟩, fun μ x _ _ => by
        have e : vectorBlockSpacing (oldSeq S.seqDom n) x * ‖(0 : Form1 N (SequenceAverages.N0 (oldSeq S.seqDom n))) μ x‖ ≤ cm := by
          rw [Pi.zero_apply, Pi.zero_apply, norm_zero, mul_zero]; exact K.c_pos.le
        exact ⟨e, e⟩⟩
  -- the geometry and the numbers of the terms
  have geo := hden.bdTerm_geometry (D := (t.label.step σ S.hLR).toDomainSeq) (hn1 := hj) (hL := h15) (hR := h11) (hΩ := hΩ) (hmw' := hmw') (hC := hC) (w := t.oldWeight (t.label.step σ S.hLR).toDomainSeq hj.le c.B₀ Kb) hc t.formation.confinedRelics hR11 hRR
    (fun l hl => Label.step_Ω_of_ne σ S.hLR (Nat.ne_of_lt (Nat.lt_succ_of_le hl))) (CoreTerm.oldWeight_nonneg hB₀ hKb) hKb hB₀ (fun i => CoreTerm.oldWeight_inl_le hB₀ i) (fun j' X hv => ite_eq_left hv) fun r => le_rfl
  have hidx : ∀ i ∈ TermAction.bdSet t.label (t.label.step σ S.hLR).toDomainSeq hj.le, (hden.bdTerm hj h15 h11 hΩ i).idx = t.action.bdIdx t.label (t.label.step σ S.hLR).toDomainSeq hj.le i := fun i hi =>
    (congrArg BoundaryTerm.idx (hden.bdTerm_eq (hn1 := hj) (hL := h15) (hR := h11) (hΩ := hΩ) hi)).trans rfl
  have hlink := fun i (hi : i ∈ TermAction.bdSet t.label (t.label.step σ S.hLR).toDomainSeq hj.le) => hden.boundaryLink (hn1 := hj) (lam := 1) (Ωb := fun _ => ∅) (hL := h15) (hR := h11) (hΩ := hΩ) hM₂ S.oldSeq_seqDom_eq hi (hZ (CoreTerm.one_le_of_mem_bdSet hi))
  -- the conditions of the terms at the background
  have hrd := fun i (hi : i ∈ TermAction.bdSet t.label (t.label.step σ S.hLR).toDomainSeq hj.le) => by
    have k := hread i hi
    unfold OldTerm.IsRead at k
    rw [RepArgs.moveBase_ofBackground (hG := S.P.hG) (S := S.seqDom) (U := (hst.toStepGeometry hL Q hQ OD hNt).D.U) (h := (fun l : Fin (n + 1) => Form1.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0 (t.formation.boundaryFields S.P S.background (l + 1)))) (oldTerm_scale_le (hj := hj) i)] at k
    exact k
  have hterm : ∀ i ∈ TermAction.bdSet t.label (t.label.step σ S.hLR).toDomainSeq hj.le, GuardedFam S.P.hG S.seqDom (hden.bdTerm hj h15 h11 hΩ i).dom (hden.bdTerm hj h15 h11 hΩ i).inner n F.β (hst.toStepGeometry hL Q hQ OD hNt).D.U ts
      (nearFactor S.seqDom n F (4 * Label.reach C n)) ((t.oldTerm c (t.label.step σ S.hLR).toDomainSeq hj.le (lam i) Ωb i).fn S.P.hG (oldTerm_scale_le (hj := hj) i)
        (fun l => Form1.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0 (t.fluct x l)) (t.pending x) (hden.bdTerm hj h15 h11 hΩ i).dom (RepArgs.ofBackground S.P.hG (PairConcrete.aC S.seqDom) (hst.toStepGeometry hL Q hQ OD hNt).D.U (fun l : Fin (n + 1) => Form1.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0 (t.formation.boundaryFields S.P S.background (l + 1)))))
      (t.oldWeight (t.label.step σ S.hLR).toDomainSeq hj.le c.B₀ Kb i * Real.exp (-(c.κ * (hden.bdTerm hj h15 h11 hΩ i).idx.size))) := fun i hi => by
    refine OldTerm.guardedFam_fn K hMS hle (OldTerm.isShaped_of_hasShapeAt (hlam i hi)) (Real.exp_pos _) (hread i hi) ?_
    rw [hidx i hi]
    rcases i with i | r
    · exact hden.oldTerm_isLe hi (hread _ hi)
    · have h0 : (t.action.bdIdx t.label (t.label.step σ S.hLR).toDomainSeq hj.le (.inr r)).size = 0 := by
        refine le_antisymm ?_ (FinerIdx.size_nonneg _)
        have h1 := linSize_le_card (g := FinerIdx.grid (S := S.seqDom) hj.le (t.action.bdIdx t.label (t.label.step σ S.hLR).toDomainSeq hj.le (.inr r)).1) (hden.oldFamily_facts hi).1
        have h2 : ((t.action.bdIdx t.label (t.label.step σ S.hLR).toDomainSeq hj.le (.inr r)).2.card : ℝ) = 1 := by exact_mod_cast Finset.card_singleton _
        rw [h2, sub_self, mul_zero] at h1
        exact h1
      rw [h0, mul_zero, neg_zero, Real.exp_zero, mul_one]
      exact hvar r hi
  -- the averages of the background are close to the localised fields
  have hsmall : ∀ i ∈ TermAction.bdSet t.label (t.label.step σ S.hLR).toDomainSeq hj.le, ∀ (l : Fin (t.action.bdIdx t.label (t.label.step σ S.hLR).toDomainSeq hj.le i).1) μ y,
      (μ, y) ∈ (t.oldTerm c (t.label.step σ S.hLR).toDomainSeq hj.le 1 (fun _ => ∅) i).geo.boundaryBondsIn (fun l => {b | (b.1, b.2.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0.symm) ∈ t.formation.boundaryBonds l})
        ((t.cutAction.action.bdFam t.label (t.label.step σ S.hLR).toDomainSeq hj.le i).support (t.action.bdIdx t.label (t.label.step σ S.hLR).toDomainSeq hj.le i).2) (l + 1) →
      ‖((averaged (oldSeq S.seqDom n) (hst.toStepGeometry hL Q hQ OD hNt).D.U l μ (crd (oldSeq S.seqDom n) l ((oldSeq S.seqDom n).ef y)) *
          (t.formation.localFields S.P S.background (l + 1) μ (y.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0.symm) : (Matrix (Fin N) (Fin N) ℂ)ˣ)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ < 1 ∧
        Form1.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0 (t.formation.boundaryFields S.P S.background (l + 1)) μ y ∈ G.lieC ∧
        ‖Form1.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0 (t.formation.boundaryFields S.P S.background (l + 1)) μ y‖ ≤ 1 / 16 := fun i hi l μ y hy => by
    refine ⟨?_, ((hrd i hi).field l μ y hy).2⟩
    obtain ⟨-, -, p₁, p₂, hbb, hZ', -⟩ := (hlink i hi).field l μ y hy
    have hy1 : (μ, y.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0.symm) ∈ t.formation.boundaryBonds (l + 1) := hy.1
    have hl : (l : ℕ) < n := l.2.trans_le (Nat.lt_succ_iff.1 (t.action.bdIdx t.label (t.label.step σ S.hLR).toDomainSeq hj.le i).1.2)
    obtain ⟨z, rfl⟩ := Site.cast_surjective (t.label.step σ S.hLR).toDomainSeq.size_eq_N0 y
    rw [Site.cast_symm_cast] at hy1 ⊢
    obtain ⟨m, hm, e, hz, -⟩ := t.formation.boundaryFields_eq_of_isAxialGauge (P := S.P) (F := S.background) (S.isAxialGauge_params h𝔱 (hbax.mono hΩs)) hy1
    obtain rfl : (l : ℕ) = m := Nat.succ_injective e
    have e1 : averaged (oldSeq S.seqDom n) (hst.toStepGeometry hL Q hQ OD hNt).D.U l μ (crd (oldSeq S.seqDom n) l ((oldSeq S.seqDom n).ef (z.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0))) =
        averaged (oldSeq S.seqDom n) (S.background.toConfig.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0) l μ (crd (oldSeq S.seqDom n) l ((oldSeq S.seqDom n).ef (z.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0))) :=
      averaged_congr_of_bondBlocks hMS.mT_le hbb fun ρ x h1 h2 => by
        rw [S.toStepGeometry_U h𝔱 hst hL Q hQ OD hNt]
        exact S.supportBackground_cast_apply (hZ' h1) (hZ' h2)
    have e2 := averaged_eq_of_bondBlocks S.oldSeq_seqDom_eq (t.label.step σ S.hLR).toDomainSeq.size_eq_N0 S.P.hr S.P.hG (mul_nonneg (zero_le_one.trans hst.one_le_B₃) hst.nonneg) hBε
      (mem_regularFields_of_Ω_subset hΩs hbreg) (hl.le.trans hk.le) hz hbb fun w hw => Finset.mem_coe.1 (Site.cast_mem_image_cast.1 (hZ' hw))
    exact (congrArg (fun M : (Matrix (Fin N) (Fin N) ℂ)ˣ => ‖((M * (t.formation.localFields S.P S.background (l + 1) μ z : (Matrix (Fin N) (Fin N) ℂ)ˣ)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
      Matrix (Fin N) (Fin N) ℂ) - 1‖) (e1.trans e2)).trans_lt (hclose hl hy1)
  -- the forms of the fluctuation lie in the domains of the terms
  have hinn : ∀ B ∈ 𝒜, ∀ i ∈ TermAction.bdSet t.label (t.label.step σ S.hLR).toDomainSeq hj.le, FieldBounds S.seqDom (hden.bdTerm hj h15 h11 hΩ i).inner n (hst.toStepGeometry hL Q hQ OD hNt).D.U F.β (η * nearFactor S.seqDom n F (4 * Label.reach C n)) (ℋ B) := fun B hB i hi => by
    have hdat := StepObjs.fieldData_background O (X := Finset.univ) (Z := Finset.univ \ Finset.univ) (h.rows B hB) Finset.sdiff_disjoint
    haveI : Fact ((WalkFamilies.walkSeq (hst.toStepGeometry hL Q hQ OD hNt).S n mw hmw' hC).IsWide (hst.toStepGeometry hL Q hQ OD hNt).ΩD) := ⟨isWide_oldSeq n (hst.toStepGeometry hL Q hQ OD hNt).isWide⟩
    have hL11' : 11 ≤ (hst.toStepGeometry hL Q hQ OD hNt).S.L := hL11
    have hnum := StepObjs.fieldNums_background O hsz hC₁₉ hβ (by omega) (h.rows_le B hB)
    have hb := rangedField_pairBounds_far (S := (hst.toStepGeometry hL Q hQ OD hNt).S) (W := (hden.bdTerm hj h15 h11 hΩ i).inner) (V := (hst.toStepGeometry hL Q hQ OD hNt).D.U) (A' := 0) (α := 0) (i := n) (p := fun _ => 1) (d₀ := 4 * Label.reach C n) hdat hnum hL11 hβ1
      (cube_layerOmega_le (by
        have h := hsz.exp4; rw [← layerOmega_eq_walkSeq _ n mw hmw' hC F] at h; exact h))
            (fun μ x => G.unitary _ (hUG μ x)) le_rfl (fun x _ => (mem_Omega_sc_walk S.seqDom n mw
            hmw' hC x).2) le_rfl (by rw [mul_zero]; exact zero_le_one)
      (by rw [O.bg.conf]; exact pairOver_zero _ _) (fun _ => by rw [norm_one]; exact Real.one_lt_exp_iff.2 hκp0) geo.d₀_pos geo.ball (geo.inner_dist i hi)
    rw [h.one B hB Finset.univ] at hb
    have hδ := hnum.δ_pos
    have hd : Real.exp (-(1 / 2 * (F.δ / 4 / 2) * (((4 * Label.reach C n : ℕ) : ℝ) / (S.seqDom.L : ℝ) ^ n))) ≤ nearFactor S.seqDom n F (4 * Label.reach C n) :=
      Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (by linarith only [hδ]) (div_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _))))
    refine hb.mono_h ?_
    rw [show n - n - 1 = 0 by omega, pow_zero, mul_one, ← mul_assoc]
    exact mul_le_mul hη₀ hd (Real.exp_pos _).le hη0.le
  have hdom : ∀ B ∈ 𝒜, ∀ i ∈ TermAction.bdSet t.label (t.label.step σ S.hLR).toDomainSeq hj.le,
      boundaryTriple (S := oldSeq S.seqDom n) S.P.hG (hst.toStepGeometry hL Q hQ OD hNt).D.U 0 0 (bondsSet S.seqDom (hden.bdTerm hj h15 h11 hΩ i).dom)
        ((t.cutAction.action.bdFam t.label (t.label.step σ S.hLR).toDomainSeq hj.le i).support (t.action.bdIdx t.label (t.label.step σ S.hLR).toDomainSeq hj.le i).2)
        ((t.oldTerm c (t.label.step σ S.hLR).toDomainSeq hj.le 1 (fun _ => ∅) i).geo.boundaryBondsIn (fun l => {b | (b.1, b.2.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0.symm) ∈ t.formation.boundaryBonds l})
          ((t.cutAction.action.bdFam t.label (t.label.step σ S.hLR).toDomainSeq hj.le i).support (t.action.bdIdx t.label (t.label.step σ S.hLR).toDomainSeq hj.le i).2))
        1 (fun l => Form1.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0 (t.formation.boundaryFields S.P S.background (l + 1))) (ℋ B) ∈
        (t.cutAction.action.bdFam t.label (t.label.step σ S.hLR).toDomainSeq hj.le i).domain (t.action.bdIdx t.label (t.label.step σ S.hLR).toDomainSeq hj.le i).2
          (fun l => Form1.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0 (t.fluct x l)) (t.pending x) := fun B hB i hi => by
    have hF := (FieldBounds.restrict_set (Set.subset_univ (hden.bdTerm hj h15 h11 hΩ i).dom) hβ (h.fieldBounds_univ hsz hC₁₉ hβ hβ1 hL11 hκp0 hB)).mono_h hη₀
    exact ((hrd i hi).dom (ℋ B) (fun ν x => GaugeGroup.lie_subset_lieC (h.lie B hB ν x)) η (by linarith only [hη, hη0]) hF (hinn B hB i hi)).2.1.1
  have geo' : TermGeometry (S := S.seqDom) hmw' hC (TermAction.bdSet t.label (t.label.step σ S.hLR).toDomainSeq hj.le) (S.oldBoundaryTerm (hj := hj) S.P.hG hden h15 h11 hΩ lam Ωb (fun l => Form1.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0 (t.fluct x l)) (t.pending x) (RepArgs.ofBackground S.P.hG (PairConcrete.aC S.seqDom) (hst.toStepGeometry hL Q hQ OD hNt).D.U (fun l : Fin (n + 1) => Form1.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0 (t.formation.boundaryFields S.P S.background (l + 1))))) (t.IsNearTerm (t.label.step σ S.hLR).toDomainSeq hj) (t.oldWeight (t.label.step σ S.hLR).toDomainSeq hj.le c.B₀ Kb) (4 * Label.reach C n) _ c.B₀ := geo.withΦ _
  have hterm' : ∀ i ∈ TermAction.bdSet t.label (t.label.step σ S.hLR).toDomainSeq hj.le, GuardedFam S.P.hG S.seqDom ((S.oldBoundaryTerm (hj := hj) S.P.hG hden h15 h11 hΩ lam Ωb (fun l => Form1.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0 (t.fluct x l)) (t.pending x) (RepArgs.ofBackground S.P.hG (PairConcrete.aC S.seqDom) (hst.toStepGeometry hL Q hQ OD hNt).D.U (fun l : Fin (n + 1) => Form1.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0 (t.formation.boundaryFields S.P S.background (l + 1))))) i).dom ((S.oldBoundaryTerm (hj := hj) S.P.hG hden h15 h11 hΩ lam Ωb (fun l => Form1.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0 (t.fluct x l)) (t.pending x) (RepArgs.ofBackground S.P.hG (PairConcrete.aC S.seqDom) (hst.toStepGeometry hL Q hQ OD hNt).D.U (fun l : Fin (n + 1) => Form1.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0 (t.formation.boundaryFields S.P S.background (l + 1))))) i).inner n F.β (hst.toStepGeometry hL Q hQ OD hNt).D.U ts (nearFactor S.seqDom n F (4 * Label.reach C n)) ((S.oldBoundaryTerm (hj := hj) S.P.hG hden h15 h11 hΩ lam Ωb (fun l => Form1.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0 (t.fluct x l)) (t.pending x) (RepArgs.ofBackground S.P.hG (PairConcrete.aC S.seqDom) (hst.toStepGeometry hL Q hQ OD hNt).D.U (fun l : Fin (n + 1) => Form1.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0 (t.formation.boundaryFields S.P S.background (l + 1))))) i).Φ
      (t.oldWeight (t.label.step σ S.hLR).toDomainSeq hj.le c.B₀ Kb i * Real.exp (-(c.κ * ((S.oldBoundaryTerm (hj := hj) S.P.hG hden h15 h11 hΩ lam Ωb (fun l => Form1.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0 (t.fluct x l)) (t.pending x) (RepArgs.ofBackground S.P.hG (PairConcrete.aC S.seqDom) (hst.toStepGeometry hL Q hQ OD hNt).D.U (fun l : Fin (n + 1) => Form1.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0 (t.formation.boundaryFields S.P S.background (l + 1))))) i).idx.size))) := hterm
  have hbd' := fun i hi μ ν x (_ : μ ≠ ν) hx => (hbd i hi).1 μ ν x hx
  clear hterm geo hrd hread hvar hinn hclose hlam hidx
  have k := HistoryTests.BoundaryChangeStep.isExponentPart_boundaryPart (t := t.cutAction) (S := S) (Wb := fun i => bondsSet S.seqDom (hden.bdTerm hj h15 h11 hΩ i).dom)
    (geo := fun i => (t.oldTerm c (t.label.step σ S.hLR).toDomainSeq hj.le 1 (fun _ => ∅) i).geo) (τ := S.oldBoundaryTerm (hj := hj) S.P.hG hden h15 h11 hΩ lam Ωb (fun l => Form1.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0 (t.fluct x l)) (t.pending x)
      (RepArgs.ofBackground S.P.hG (PairConcrete.aC S.seqDom) (hst.toStepGeometry hL Q hQ OD hNt).D.U (fun l : Fin (n + 1) => Form1.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0 (t.formation.boundaryFields S.P S.background (l + 1)))))
    (near := t.IsNearTerm (t.label.step σ S.hLR).toDomainSeq hj) (w := t.oldWeight (t.label.step σ S.hLR).toDomainSeq hj.le c.B₀ Kb)
    hst hL Q hQ h𝔱 OD hNt h hmin hsz hC₁₉ hβ hβ1 hL11 hR hκ hκp hcζ hζ hη0 hη hη₀ geo'.layer hterm' geo'.w_nonneg geo'.d₀_pos geo'.ball geo'.near_dist geo'.inner_dist geo'.near_count geo'.far_size geo'.far_inj geo'.far_w
    geo'.B₀_nonneg K hMS (hη₀.trans hcm) hbase hbd' hcP hax hreg hdata hsupp hRM ha₁ ha₀ hac hBε hM₂ hd hd'
    hlink x hFl hbl hsmall hdom (fun i hi => OldTerm.fn_ofBackground (t.oldTerm c (t.label.step σ S.hLR).toDomainSeq hj.le (lam i) Ωb i) (oldTerm_scale_le (hj := hj) i) _ _ _)
  refine ⟨_, fun B hB => (k.sum B hB).trans ?_, k.bound, k.cont, k.congr⟩
  exact congrArg₂ (· - ·) (congrArg₂ (· + ·) (hden.boundaryPart_cutAction _ _ _ _) (hden.relicPart_cutAction _ _ _ _)) (congrArg₂ (· + ·) (hden.boundaryPart_cutAction _ _ _ _) (hden.relicPart_cutAction _ _ _ _))

end CoreLean.WilsonLoop

end

end
