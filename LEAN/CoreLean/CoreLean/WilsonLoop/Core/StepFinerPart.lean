module

public import CoreLean.WilsonLoop.Core.StepTermParts
public import CoreLean.WilsonLoop.Core.DensityStepValue
public import CoreLean.WilsonLoop.Core.StepBoundaryTerm
public import CoreLean.WilsonLoop.Core.DensityRTermsDomain

@[expose] public section

/-!
# The old `𝐑`-terms as a part of the exponent at a background where they are defined

Core, the proof of `prop:inner-exponent`, with `cor:layer-r-potentials`: at a background whose arguments lie in the set at which the old `𝐑`-terms of the step are defined, the terms are holomorphic at the
moves of the background, and the old background lies in their domains, because it is a gauge transform of a move on the support.

* `HistoryTests.BoundaryChangeStep.exists_isExponentPart_finerPot`: the difference of the `𝐑`-parts at the old background and at the background of the step is the sum of the potentials `finerPot`.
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

/-- The configuration of the move by the background is the background. -/
theorem StepObjs.move_U {hG : G.LieInput} {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L} {ν : SettingNumbers} {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ}
    {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM} {rM : ℝ} {F : WalkNums} {hj : n < 𝒢.S.k} {mw : ℕ}
    {hmw' : mw ≤ (oldSeq 𝒢.S n).mM} {hC : RetainedBaseCells (oldSeq 𝒢.S n) mw} {γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇ : ℝ}
    (O : StepObjs hG rM F hj hmw' hC 𝒢.ΩD 𝒢.Q 𝒢.D.U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇) :
    (Quad.move 𝒢.D.U (bgV hG (WalkFamilies.walkSeq 𝒢.S n mw hmw' hC) 𝒢.D.U)).U = 𝒢.D.U := O.bg.conf

/-- The potentials of the old `𝐑`-terms, as the sum of those of two complementary sets, at a configuration equal to the background. -/
theorem finerPot_add_eq {hG : G.LieInput} {S : SeqDom} {n : ℕ} {rM : ℝ} {F : WalkNums} {hj : n < S.k} {mw : ℕ} {hmw' : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw}
    {Q : PairSetting hG S} {U₀ : Config N (SequenceAverages.N0 S)} {γ B₀ κp c₁₂ C₁₉ a₃ a₅ αb C₁₇ : ℝ} {ΩD : Set (Tor (ellT S.L S.mT))} [Fact (S.IsWide ΩD)]
    (O : StepObjs hG rM F hj hmw' hC ΩD Q U₀ γ B₀ κp c₁₂ C₁₉ a₃ a₅ αb C₁₇) (q : Quad (WalkFamilies.walkSeq S n mw hmw' hC) N) (g : ℝ) (A : Fd N S n)
    {V V' : Config N (SequenceAverages.N0 S)} (hV : V' = V) {T T₁ T₂ : Finset (FinerIdx hj.le)} {p : FinerIdx hj.le → Prop} (h₁ : T₁ = T.filter p) (h₂ : T₂ = T.filter fun i => ¬ p i)
    {f : FinerIdx hj.le → Config N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) → ℂ} (hT : ∀ i ∈ T, Cubes.IsConn i.2 ∧ ReadsOn i.dom (f i))
    (hT₁ : ∀ i ∈ T₁, Cubes.IsConn i.2 ∧ ReadsOn i.dom (f i)) (hT₂ : ∀ i ∈ T₂, Cubes.IsConn i.2 ∧ FormReads i.dom (moveFn hG V (f i))) (Y : Finset (scaleGrid S n).Idx) :
    finerPot O q g A V' T₁ f hT₁ Y + layerPot O q g A T₂ (fun i => moveFn hG V (f i)) hT₂ Y = finerPot O q g A V T f hT Y := by
  subst hV h₁ h₂
  exact finerPot_filter_add q g A V' T p f hT Y

/-- The potentials of a part of the exponent can be replaced by equal functions. -/
theorem IsExponentPart.sum_congr_pot {S : SeqDom} {n : ℕ} {𝒜 : Set (Form1 N (nn (hS S) S.mT S.k n))} {κ ε : ℝ} {E : Form1 N (nn (hS S) S.mT S.k n) → ℂ}
    {V V' : Finset (scaleGrid S n).Idx → Form1 N (nn (hS S) S.mT S.k n) → ℂ} (h : IsExponentPart 𝒜 κ ε E V) (e : ∀ Y A, V Y A = V' Y A) : IsExponentPart 𝒜 κ ε E V' :=
  (funext fun Y => funext fun A => e Y A : V = V') ▸ h

variable {R₀ : SeqDom} {P₀ : DerivedConstants S.P.hG R₀.L} {ν : SettingNumbers} {κ mm B₃ εBF cloc ε₁ : ℝ} {ΩD : Set (Tor (ellT S.seqDom.L S.seqDom.mT))}
  (hst : S.W.IsStepSupport H.cubeTest.hr S.P.hG H.cubeTest.a₀v H.cubeTest.a₁v B₃ εBF cloc (Data.afterStep H.cubeTest.hr n hk S.V S.Vn) ε₁ n ν.mc ν.mw ν.RW
    ΩD) (hL : C.L = R₀.L) (Q : PairSetting S.P.hG S.seqDom) (hQ : Q.HasNumbers P₀ ν κ)

/-- **The old `𝐑`-terms as a part of the exponent**, at a background with the arguments in `rDomain`. -/
theorem HistoryTests.BoundaryChangeStep.exists_isExponentPart_finerPot (h𝔱 : H.𝔱 = TransportRule.mean C.toScales H.cubeTest.hr H.cubeTest.hG)
    (OD : OldTermData S.seqDom n) (hNt : IsLeast {m : ℕ | ((C.L : ℝ) ^ m)⁻¹ ≤ mm} OD.Nt) (hden : t.IsDensityTerm c Dc Sp)
    {rM : ℝ} {F : WalkNums} {hj1 : n + 1 ≤ S.seqDom.k} {hj : n < S.seqDom.k} {mw : ℕ} {hmw' : mw ≤ (oldSeq S.seqDom n).mM} {hC : RetainedBaseCells (oldSeq S.seqDom n) mw}
    {γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇ : ℝ}
    {O : StepObjs S.P.hG rM F (S := (hst.toStepGeometry hL Q hQ OD hNt).S) hj hmw' hC (hst.toStepGeometry hL Q hQ OD hNt).ΩD
      (hst.toStepGeometry hL Q hQ OD hNt).Q (hst.toStepGeometry hL Q hQ OD hNt).D.U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇} {g : ℝ}
    {𝒜 : Set (hst.toStepGeometry hL Q hQ OD hNt).Fld} {Bb ε : ℝ}
    {ℋ : (hst.toStepGeometry hL Q hQ OD hNt).Fld → Form1 N (SequenceAverages.N0 (hst.toStepGeometry hL Q hQ OD hNt).S)}
    (h : StepWalkField O g 𝒜 Bb ε ℋ)
    (hmin : ∀ B ∈ 𝒜, SupportedMinimalField (oldSeq (hst.toStepGeometry hL Q hQ OD hNt).S n) S.P.hG (hst.toStepGeometry hL Q hQ OD hNt).W H.cubeTest.a₀v
      (movedData (hst.toStepGeometry hL Q hQ OD hNt).S n (hst.toStepGeometry hL Q hQ OD hNt).D.U (Bprime O.σ ((g : ℂ) • B)))
      (restrictSupport (oldSeq (hst.toStepGeometry hL Q hQ OD hNt).S n) (hst.toStepGeometry hL Q hQ OD hNt).W (S.oldField B)))
    (hsimple : G.IsSimple) {m₁ R₁ : ℕ} {CS δ₀ : ℝ} (hsz : StepSizes S.seqDom n mw hmw' hC (F.δ / 4) m₁ R₁ CS δ₀) (hC₁₉ : 0 ≤ C₁₉) (hβ : 0 ≤ F.β)
    (hβ1 : F.β ≤ 1) (hL11 : 11 ≤ C.L) (hR : 8 ≤ S.seqDom.R) (hκ : 5 * (kappaC + 6) ≤ c.κ) (hκp : 2 ^ 10 * c.κ ≤ κp) {cζ : ℝ} (hcζ : 0 ≤ cζ)
    (hζ : ∀ (k : Fin 4 → Fin (StepCubes.stepQ S.seqDom n)) X, ZetaBounds S.seqDom X n cζ (StepCubes.stepZeta S.seqDom n k))
    {ts η : ℝ} (hη0 : 0 < η) (hη : 2 * η ≤ ts) (hts : ts ≤ 1 / 2) (hη₀ : 2 * (C.L : ℝ) ^ 3 * FieldNums.η₀ hmw' hC F κp C₁₉ Bb ≤ η)
    (hϱ : ∀ j : Fin (n + 1), 0 ≤ c.ϱ j) (hR24 : ∀ j ≤ n, 24 ≤ C.R j) (hle : G.carrier ≤ G.complexified)
    (hZ : 1 ≤ n → ∀ z ∈ t.label.support, (z.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0 : Site (SequenceAverages.N0 S.seqDom)) ∈ (hst.toStepGeometry hL Q hQ OD hNt).W)
    {b : Fin (n + 1) → Form1 N (SequenceAverages.N0 S.seqDom)}
    (hread : ∀ i ∈ t.action.rIdx t.label (t.label.step σ S.hLR).toDomainSeq hj.le, RepArgs.ofBackground S.P.hG (PairConcrete.aC S.seqDom) (hst.toStepGeometry hL Q hQ OD hNt).D.U b ∈
      moveRead S.P.hG i.dom n F.β ts ((t.action.rFam (t.label.step σ S.hLR).toDomainSeq hj.le i).pairSet i.2)) :
    ∃ ε' : ℝ, IsExponentPart 𝒜 c.κ ε'
      (fun B => t.action.rPart t.label (C.spacing 0) c.hG (S.oldBackground (S.ofForm B)).toConfig - t.action.rPart t.label (C.spacing 0) c.hG S.background.toConfig)
      fun Y A => finerPot O (Quad.move (hst.toStepGeometry hL Q hQ OD hNt).D.U (bgV S.P.hG (WalkFamilies.walkSeq S.seqDom n mw hmw' hC) (hst.toStepGeometry hL Q hQ OD hNt).D.U)) g A
        (hst.toStepGeometry hL Q hQ OD hNt).D.U (t.action.rIdx t.label (t.label.step σ S.hLR).toDomainSeq hj.le)
        (fun i => (t.action.rFam (t.label.step σ S.hLR).toDomainSeq hj.le i).onPairs i.2) hden.rIdx_reads Y := by
  have hκp0 : 0 < κp := lt_of_lt_of_le (by have : (0 : ℝ) ≤ kappaC := by unfold kappaC; positivity
                                           linarith only [hκ, this]) hκp
  have hUG := (hst.toStepGeometry hL Q hQ OD hNt).D.U_G
  have hpair : ((RepArgs.ofBackground S.P.hG (PairConcrete.aC S.seqDom) (hst.toStepGeometry hL Q hQ OD hNt).D.U b).config (PairConcrete.aC S.seqDom),
      (RepArgs.ofBackground S.P.hG (PairConcrete.aC S.seqDom) (hst.toStepGeometry hL Q hQ OD hNt).D.U b).current (PairConcrete.aC S.seqDom)) =
        ((hst.toStepGeometry hL Q hQ OD hNt).D.U, _root_.CoreLean.current (PairConcrete.aC S.seqDom) S.P.hG (hst.toStepGeometry hL Q hQ OD hNt).D.U) :=
    Prod.ext RepArgs.config_ofBackground RepArgs.current_ofBackground
  -- the pairs of the moves lie in the domains
  have hmv : ∀ i ∈ t.action.rIdx t.label (t.label.step σ S.hLR).toDomainSeq hj.le, ∀ A : Form1 N (SequenceAverages.N0 S.seqDom), (∀ ν x, A ν x ∈ G.lieC) →
      FieldBounds S.seqDom i.dom n (hst.toStepGeometry hL Q hQ OD hNt).D.U F.β ts A →
        movePair S.P.hG (hst.toStepGeometry hL Q hQ OD hNt).D.U A ∈ (t.action.rFam (t.label.step σ S.hLR).toDomainSeq hj.le i).pairSet i.2 := fun i hi A hA hF => by
    have e : movePair S.P.hG (hst.toStepGeometry hL Q hQ OD hNt).D.U A = pairMove S.P.hG ((hst.toStepGeometry hL Q hQ OD hNt).D.U,
        _root_.CoreLean.current (PairConcrete.aC S.seqDom) S.P.hG (hst.toStepGeometry hL Q hQ OD hNt).D.U) A := Prod.ext rfl (movedSecond_current S.P.hG _ _).symm
    exact Set.mem_of_eq_of_mem (e.trans (congrArg (fun q => pairMove S.P.hG q A) hpair.symm)) (hread i hi A hA hF)
  have hterm : ∀ i ∈ t.action.rIdx t.label (t.label.step σ S.hLR).toDomainSeq hj.le,
      LayerTerm S.P.hG (hst.toStepGeometry hL Q hQ OD hNt).D.U F.β ts i ((t.action.rFam (t.label.step σ S.hLR).toDomainSeq hj.le i).pairSet i.2)
        ((t.action.rFam (t.label.step σ S.hLR).toDomainSeq hj.le i).onPairs i.2) (c.ϱ i.1 * Real.exp (-(c.κ * i.size))) := fun i hi => by
    obtain ⟨f1, f2, f3, -⟩ := hden.rTerm_facts hi
    obtain ⟨h1, h2, -⟩ := (t.action.mem_rIdx t.label (t.label.step σ S.hLR).toDomainSeq hj.le).1 hi
    obtain ⟨𝔘, r, hB, -⟩ := hden.rFam_isBounded (hn := hj.le) (D := (t.label.step σ S.hLR).toDomainSeq) (i := i) h2
    have hF : FormFam S.P.hG S.seqDom i.dom n F.β (hst.toStepGeometry hL Q hQ OD hNt).D.U ts
        (moveFn S.P.hG (hst.toStepGeometry hL Q hQ OD hNt).D.U ((t.action.rFam (t.label.step σ S.hLR).toDomainSeq hj.le i).onPairs i.2)) (c.ϱ i.1 * Real.exp (-(c.κ * i.size))) :=
      Eq.mp (congrArg (fun Φ => FormFam S.P.hG S.seqDom i.dom n F.β (hst.toStepGeometry hL Q hQ OD hNt).D.U ts Φ (c.ϱ i.1 * Real.exp (-(c.κ * i.size))))
        ((congrArg (fun q => pairFn S.P.hG q ((t.action.rFam (t.label.step σ S.hLR).toDomainSeq hj.le i).onPairs i.2)) hpair).trans (pairFn_current _ _)))
        (formFam_of_moveRead f3 hle (RepArgs.isBase_ofBackground hUG)
          ⟨fun _ _ => (G.lieCSubmodule S.P.hG).zero_mem, fun μ x => current_mem_lieC (PairConcrete.aC S.seqDom) S.P.hG (fun μ x => hle (hUG μ x)) μ x⟩ (hread i hi))
    refine ⟨f1, f2, fun q q' hs hq => (f3.congr q q' hs.1 hs.2).1 hq, ⟨hF.holo, fun A hA t' ht hb => ?_, fun A hA t' ht hb => hmv i hi A (fun ν x => G.lie_subset_lieC (hA ν x)) (hb.mono_h ht.le)⟩,
      fun q hq hr q' u hu k1 k2 => hB.onPairs_gauge (mem_domains.2 h1) hB.sites_subset hq hr hu k1 k2⟩
    exact f3.bound _ (hmv i hi A hA (hb.mono_h ht.le))
  -- the old background is a transform of a move on the support
  have hW : ∀ i ∈ t.action.rIdx t.label (t.label.step σ S.hLR).toDomainSeq hj.le, fineSet S.seqDom i.dom ⊆ (hst.toStepGeometry hL Q hQ OD hNt).W := fun i hi z hz => by
    obtain ⟨z, rfl⟩ := exists_cast_eq (t.label.step σ S.hLR).toDomainSeq z
    exact hZ (((t.action.mem_rIdx t.label (t.label.step σ S.hLR).toDomainSeq hj.le).1 hi).2.1.trans (Nat.lt_succ_iff.1 i.1.2)) z (CoreTerm.rSites_subset_support hi (hR24 _ (Nat.lt_succ_iff.1 i.1.2)) (CoreTerm.mem_rSites.2 hz))
  have hmem : ∀ B ∈ 𝒜, ∀ i ∈ t.action.rIdx t.label (t.label.step σ S.hLR).toDomainSeq hj.le,
      (S.oldField B, _root_.CoreLean.current (PairConcrete.aC S.seqDom) S.P.hG (S.oldField B)) ∈ (t.action.rFam (t.label.step σ S.hLR).toDomainSeq hj.le i).pairSet i.2 := fun B hB i hi => by
    obtain ⟨u, hu, -, hV⟩ := (h.minimal B hB _ (hmin B hB)).1
    obtain ⟨-, -, f3, -⟩ := hden.rTerm_facts hi
    obtain ⟨h1, h2, -⟩ := (t.action.mem_rIdx t.label (t.label.step σ S.hLR).toDomainSeq hj.le).1 hi
    obtain ⟨𝔘, r, hBd, -⟩ := hden.rFam_isBounded (hn := hj.le) (D := (t.label.step σ S.hLR).toDomainSeq) (i := i) h2
    have hF := FieldBounds.restrict_set (Set.subset_univ i.dom) hβ (h.fieldBounds_univ hsz hC₁₉ hβ hβ1 hL11 hκp0 hB)
    have k1 := hmv i hi (ℋ B) (fun ν x => G.lie_subset_lieC (h.lie B hB ν x)) (hF.mono_h (hη₀.trans (by linarith only [hη0, hη])))
    have k2 : ((expMul (PairConcrete.aC S.seqDom) (ℋ B) (hst.toStepGeometry hL Q hQ OD hNt).D.U).gauge u, fun μ x => Ad (u x)
        (_root_.CoreLean.current (PairConcrete.aC S.seqDom) S.P.hG (expMul (PairConcrete.aC S.seqDom) (ℋ B) (hst.toStepGeometry hL Q hQ OD hNt).D.U) μ x)) ∈
          (t.action.rFam (t.label.step σ S.hLR).toDomainSeq hj.le i).pairSet i.2 := hBd.gauge_mem i.2 (mem_domains.2 h1) _ k1 u hu
    have hs : SamePair S.seqDom i.dom (S.oldField B, _root_.CoreLean.current (PairConcrete.aC S.seqDom) S.P.hG (S.oldField B))
        ((expMul (PairConcrete.aC S.seqDom) (ℋ B) (hst.toStepGeometry hL Q hQ OD hNt).D.U).gauge u,
          _root_.CoreLean.current (PairConcrete.aC S.seqDom) S.P.hG ((expMul (PairConcrete.aC S.seqDom) (ℋ B) (hst.toStepGeometry hL Q hQ OD hNt).D.U).gauge u)) :=
      samePair_current S.P.hG fun μ x hx => hV μ x ⟨hW i hi hx.1, hW i hi hx.2⟩
    exact (f3.congr _ _ hs.1 hs.2).2 ((f3.congr ((expMul (PairConcrete.aC S.seqDom) (ℋ B) (hst.toStepGeometry hL Q hQ OD hNt).D.U).gauge u, fun μ x => Ad (u x)
        (_root_.CoreLean.current (PairConcrete.aC S.seqDom) S.P.hG (expMul (PairConcrete.aC S.seqDom) (ℋ B) (hst.toStepGeometry hL Q hQ OD hNt).D.U) μ x))
        ((expMul (PairConcrete.aC S.seqDom) (ℋ B) (hst.toStepGeometry hL Q hQ OD hNt).D.U).gauge u,
          _root_.CoreLean.current (PairConcrete.aC S.seqDom) S.P.hG ((expMul (PairConcrete.aC S.seqDom) (ℋ B) (hst.toStepGeometry hL Q hQ OD hNt).D.U).gauge u)) (fun _ _ _ => rfl)
          fun μ x _ => (congrFun (congrFun (current_gauge_of_mem_carrier _ S.P.hG _ hu) μ) x).symm).1 k2)
  have hη₀0 : FieldNums.η₀ hmw' hC F κp C₁₉ Bb ≤ η := by
    by_contra hlt
    have h1 : (1 : ℝ) ≤ 2 * (C.L : ℝ) ^ 3 := by
      have : (1 : ℝ) ≤ C.L := by exact_mod_cast (by omega : 1 ≤ C.L)
      linarith only [one_le_pow₀ (n := 3) this]
    have h2 := mul_le_mul_of_nonneg_right h1 (hη0.le.trans (not_le.1 hlt).le)
    linarith only [h2, hη₀, not_le.1 hlt]
  classical
  obtain ⟨p, hp⟩ : ∃ p : FinerIdx (S := S.seqDom) hj.le → Prop, ∀ i, ¬ p i := ⟨fun _ => False, fun _ h => h⟩
  have k := HistoryTests.BoundaryChangeStep.isExponentPart_rPart hst hL Q hQ h𝔱 OD hNt h hmin hsimple hsz hC₁₉ hβ hβ1 hL11 hR hκ hκp hcζ hζ (m := ⟨0, 0, 1 / 2, 1, 1⟩)
    ⟨one_pos, le_rfl, zero_le_one, zero_le_one, by norm_num, one_pos⟩ hη0 (hη.trans hts) hη hη₀ hη₀0 (c := c) (t := t) (ϱ := fun j => if hj : j < n + 1 then c.ϱ j else 0)
    (fun j => by split_ifs with hj; exacts [hϱ ⟨j, hj⟩, le_rfl]) p (lay := fun _ => n) (fun i _ hf => (hp i hf).elim)
    (fun i hi _ => ⟨by rw [dite_eq_left i.1.2]; exact hterm i hi, le_rfl, fun x _ => (mem_Omega_sc_walk S.seqDom n mw hmw' hC x).2⟩)
    (ε' := fun _ => 1) (fun _ => zero_le_one) (fun i _ _ => by rw [show n - n - 1 = 0 by omega, pow_zero]) hW hmem rfl rfl
    (fun i hi => hden.rIdx_reads i (Finset.mem_filter.1 hi).1) (fun i hi => ⟨(hden.rIdx_reads i (Finset.mem_filter.1 hi).1).1, fun _ _ hH => (hden.rIdx_reads i (Finset.mem_filter.1 hi).1).2.moveFn _ hH⟩)
  have hU : (Quad.move (hst.toStepGeometry hL Q hQ OD hNt).D.U (bgV S.P.hG (WalkFamilies.walkSeq S.seqDom n mw hmw' hC) (hst.toStepGeometry hL Q hQ OD hNt).D.U)).U = (hst.toStepGeometry hL Q hQ OD hNt).D.U :=
    StepObjs.move_U (𝒢 := hst.toStepGeometry hL Q hQ OD hNt) O
  haveI : Fact (S.seqDom.IsWide (hst.toStepGeometry hL Q hQ OD hNt).ΩD) := ⟨(hst.toStepGeometry hL Q hQ OD hNt).isWide⟩
  exact ⟨_, k.sum_congr_pot fun Y A => finerPot_add_eq (S := S.seqDom) O _ g A hU rfl rfl hden.rIdx_reads _ _ Y⟩

end CoreLean.WilsonLoop

end
