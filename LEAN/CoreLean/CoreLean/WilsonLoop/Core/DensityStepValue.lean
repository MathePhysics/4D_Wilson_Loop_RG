module

public import CoreLean.WilsonLoop.Core.DensityStepPending
public import CoreLean.WilsonLoop.Core.FieldAtBackground

@[expose] public section

/-!
# The potentials of a step from the density as functions of the arguments

Core, `eq:step-potentials`: the potentials of a step in a term `P(X)` with the old terms and the coupling weight of a density, and their values at the arguments of a background.

* `finerPot_filter_add`: the potentials of the old `𝐑`-terms are the sum of those of two complementary sets of terms.
* `HistoryTests.BoundaryChangeStep.densityPot`: the potentials.
* `HistoryTests.BoundaryChangeStep.densityPot_pending`: they do not depend on the pending variables away from the relic regions.
* `HistoryTests.BoundaryChangeStep.densityRest`: the potentials of the exponent of a step other than those of the localised action, at a background.
* `HistoryTests.BoundaryChangeStep.densityPot_ofBackground`: the values of the potentials at a background.
-/

open Set Filter

open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedUnit Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal BlockPaths
  AverageHolo ParamExp WalkFamilies WalkBridge RetainedSmallField SequenceOperators RetainedAdmissiblePair
open Cubes CubeGrid Blocks

/-- A sum over a finite set, whose summands need a property of the members, is the sum of those over two complementary subsets. -/
theorem sum_attach_filter_add {ι : Type*} {C : ι → Prop} (L : ∀ i, C i → ℂ) (T : Finset ι) (p : ι → Prop) (hT : ∀ i ∈ T, C i) :
    ∑ i ∈ (T.filter p).attach, L i.1 (hT i.1 (Finset.mem_filter.1 i.2).1) + ∑ i ∈ (T.filter fun i => ¬ p i).attach, L i.1 (hT i.1 (Finset.mem_filter.1 i.2).1) =
      ∑ i ∈ T.attach, L i.1 (hT i.1 i.2) := by
  obtain ⟨M, hM⟩ : ∃ M : ι → ℂ, M = fun i => if h : C i then L i h else 0 := ⟨_, rfl⟩
  have h2 : ∀ i (h : C i), L i h = M i := fun i h => by rw [hM]; exact (dite_eq_left h).symm
  simp only [h2]
  rw [Finset.sum_attach _ M, Finset.sum_attach _ M, Finset.sum_attach _ M]
  exact Finset.sum_filter_add_sum_filter_not T p M

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

section Finer

variable {hG : G.LieInput} {S : SeqDom} {n : ℕ} {rM : ℝ} {F : WalkNums} {hj : n < S.k} {mw : ℕ} {hmw' : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw} {Q : PairSetting hG S}
  {U₀ : Config N (SequenceAverages.N0 S)} {γ B₀ κp c₁₂ C₁₉ a₃ a₅ αb C₁₇ : ℝ} {ΩD : Set (Tor (ellT S.L S.mT))} [Fact (S.IsWide ΩD)] {O : StepObjs hG rM F hj hmw' hC ΩD Q U₀ γ B₀ κp c₁₂ C₁₉ a₃ a₅ αb C₁₇}

/-- **The potentials of the old `𝐑`-terms are the sum of those of two complementary sets of terms**, the terms with a domain in the last layer and the others. -/
theorem finerPot_filter_add (q : Quad (WalkFamilies.walkSeq S n mw hmw' hC) N) (g : ℝ) (A : Fd N S n) (V : Config N (SequenceAverages.N0 S)) (T : Finset (FinerIdx hj.le)) (p : FinerIdx hj.le → Prop)
    (f : FinerIdx hj.le → Config N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) → ℂ) (hT : ∀ i ∈ T, Cubes.IsConn i.2 ∧ ReadsOn i.dom (f i)) (Y : Finset (scaleGrid S n).Idx) :
    finerPot O q g A V (T.filter p) f (fun i hi => hT i (Finset.mem_filter.1 hi).1) Y +
      layerPot O q g A (T.filter fun i => ¬ p i) (fun i => moveFn hG V (f i)) (fun i hi => ⟨(hT i (Finset.mem_filter.1 hi).1).1, fun _ _ hH => (hT i (Finset.mem_filter.1 hi).1).2.moveFn V hH⟩) Y =
        finerPot O q g A V T f hT Y := by
  have hT' : ∀ i ∈ T, Cubes.IsConn i.2 ∧ FormReads i.dom (moveFn hG V (f i)) := fun i hi => ⟨(hT i hi).1, fun _ _ hH => (hT i hi).2.moveFn V hH⟩
  obtain ⟨L, hL⟩ : ∃ L : ∀ i : FinerIdx hj.le, Cubes.IsConn i.2 ∧ FormReads i.dom (moveFn hG V (f i)) → ℂ, L = fun i h => constituentPot O q g A (stepActive S n i.natural)
    (fun k => (layerCauchyTerm i h.1 (moveFn hG V (f i)) h.2).constituent (mem_stepSupp hj.le) k) Y := ⟨_, rfl⟩
  have key : ∀ (T' : Finset (FinerIdx hj.le)) (h' : ∀ i ∈ T', Cubes.IsConn i.2 ∧ FormReads i.dom (moveFn hG V (f i))),
      layerPot O q g A T' (fun i => moveFn hG V (f i)) h' Y = ∑ i ∈ T'.attach, L i.1 (h' i.1 i.2) := fun T' h' => by
    rw [hL]
    exact layerPot_eq_sum q g A T' (fun i => moveFn hG V (f i)) h' Y
  have e := sum_attach_filter_add L T p hT'
  exact (congrArg₂ (· + ·) (key _ fun i hi => hT' i (Finset.mem_filter.1 hi).1) (key _ fun i hi => hT' i (Finset.mem_filter.1 hi).1)).trans (e.trans (key T hT').symm)

end Finer

variable [CompactSpace G.carrier] {C : CubeSystem} {H : HistoryTests C G} {n : ℕ} {hk : n < C.k} {eM₁ R₂ : ℕ}
  {t : CoreTerm C G n} {σ : t.label.StepChoice hk} {S : H.BoundaryChangeStep eM₁ R₂ σ} {c : DensityConstants C G} {Dc : DensityCouplings N C} {Sp : DensitySpaces N C}

namespace HistoryTests.BoundaryChangeStep

variable {R₀ : SeqDom} {P₀ : DerivedConstants S.P.hG R₀.L} {ν : SettingNumbers} {κ mm B₃ εBF cloc ε₁ : ℝ}
  (hst : S.W.IsStepSupport H.cubeTest.hr S.P.hG H.cubeTest.a₀v H.cubeTest.a₁v B₃ εBF cloc (Data.afterStep H.cubeTest.hr n hk S.V S.Vn) ε₁ n ν.mc ν.mw ν.RW
    S.seqDom.collarDomain) (hLR : C.L = R₀.L) (Q : PairSetting S.P.hG S.seqDom) (hQ : Q.HasNumbers P₀ ν κ)
  (OD : OldTermData S.seqDom n) (hNt : IsLeast {m : ℕ | ((C.L : ℝ) ^ m)⁻¹ ≤ mm} OD.Nt)
  {ρr : RefNumbers} {α₀ α₁ E₀ : ℝ} {𝔫 : FluctNums}
  (𝒱 : LAPots 𝔫 S.P.hG R₀ P₀ ν κ mm H.cubeTest.a₀v H.cubeTest.a₁v B₃ εBF cloc C.k n C.eM ρr α₀ α₁ E₀)
  (𝒞 : StepCouplings ρr (hst.toStepGeometry hLR Q hQ OD hNt) α₀ α₁ E₀)
  {rM : ℝ} {F : WalkNums} {hj : n < S.seqDom.k} {mw : ℕ} {hmw' : mw ≤ (oldSeq S.seqDom n).mM} {hC : RetainedBaseCells (oldSeq S.seqDom n) mw}
  {γ Bv κp c₁₂ C₁₉ a₃ a₅ αb C₁₇ : ℝ}
  (O : StepObjs S.P.hG rM F (S := (hst.toStepGeometry hLR Q hQ OD hNt).S) hj hmw' hC (hst.toStepGeometry hLR Q hQ OD hNt).ΩD
    (hst.toStepGeometry hLR Q hQ OD hNt).Q (hst.toStepGeometry hLR Q hQ OD hNt).D.U γ Bv κp c₁₂ C₁₉ a₃ a₅ αb C₁₇)
  (Λ : Finset (C.r (n + 1) hk).Idx) (Λ₀ : Finset (scaleGrid (hst.toStepGeometry hLR Q hQ OD hNt).S (n + 1)).Idx) (X : Finset (C.pi (n + 1) hk).Idx)
  (h : t.IsDensityTerm c Dc Sp) (hL : 15 ≤ C.L) (hRn : 11 ≤ C.R (n + 1))
  (hΩ : DistGE (8 * (C.M * C.R (n + 1) * C.L ^ (n + 1))) ((t.label.step σ S.hLR).toDomainSeq.Ω (n + 1)) (t.label.Z n))
  (lam : FinerIdx (S := S.seqDom) (Nat.le_of_succ_le hj) ⊕ {r // r ∈ t.label.relics} → ℝ) (Ωb : ℕ → Finset (Site (SequenceAverages.N0 S.seqDom)))

/-- **The potentials of a step in `P(X)`** (`eq:step-potentials`) with the old terms and the coupling weight of a density, as functions of the arguments and of the inner field; the outer field is
that of the bonds outside `Λ`. -/
def densityPot : ScaleForms N (SequenceAverages.N0 S.seqDom) → t.Pending → RepArgs N (SequenceAverages.N0 S.seqDom) (n + 1) → Finset (scaleGrid S.seqDom n).Idx → Fd N S.seqDom n → ℂ :=
  cutStepPot (𝒢 := hst.toStepGeometry hLR Q hQ OD hNt) 𝒱 𝒞 O Λ₀ (fun Y => coarseSet S.seqDom hj Y ⊆ (X : Finset (stepGrid S.seqDom hj).Idx))
    (fun Fl Y x => x.cutOuterFd S.P.hG hmw' hC 𝒞.g (H.ϑ n).toReal {b | b ∈ S.castBonds S.boundaryBonds} (S.castBonds ↑(C.fluctTestBonds hk σ.region))
      (bondsOf (S := S.seqDom) S.size_eq (σ.outerBonds Λ)) (S₀ S.seqDom n (bStarO S.seqDom n) Y) (Fin.last n) Fl)
    (t.action.rIdx t.label (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj)) (fun i => (t.action.rFam (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) i).onPairs i.2) h.rIdx_reads
    (fun x => nearWeight ((t.label.step σ S.hLR).toDomainSeq.Ω 1) (couplingWeight Dc.coupling t.action.cutoff n) (x.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0.symm))
    (TermAction.bdSet t.label (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj)) (S.oldBoundaryTerm (hj := hj) S.P.hG h hL hRn hΩ lam Ωb)

/-- **The potentials do not depend on the pending variables**, if no relic region is near the domain. -/
theorem densityPot_pending (hfree : (t.label.step σ S.hLR).bdRelics (Fin.last n) X = ∅) (Fl : ScaleForms N (SequenceAverages.N0 S.seqDom)) (p p' : t.Pending) :
    S.densityPot hst hLR Q hQ OD hNt 𝒱 𝒞 O Λ Λ₀ X h hL hRn hΩ lam Ωb Fl p = S.densityPot hst hLR Q hQ OD hNt 𝒱 𝒞 O Λ Λ₀ X h hL hRn hΩ lam Ωb Fl p' :=
  cutStepPot_congr_terms (𝒢 := hst.toStepGeometry hLR Q hQ OD hNt) (τ := S.oldBoundaryTerm (hj := hj) S.P.hG h hL hRn hΩ lam Ωb) 𝒱 𝒞 O Λ₀ _ _ _ _ _ (fun _ _ => rfl)
    fun _ hY x _ hi hiY => oldBoundaryTerm_pending_of_hat h hfree Fl p p' hY x hi hiY

section Rest

variable {D : StepData S.P.hG S.seqDom H.cubeTest.a₀v H.cubeTest.a₁v B₃ εBF (hst.toStepGeometry hLR Q hQ OD hNt).W} (hD : B₃ * D.ε₁ ≤ cloc) {γ' Bv' κp' c₁₂' C₁₉' αb' C₁₇' : ℝ}
    (O' : StepObjs S.P.hG rM F (S := (hst.toStepGeometry hLR Q hQ OD hNt).S) hj hmw' hC (hst.toStepGeometry hLR Q hQ OD hNt).ΩD
      (hst.toStepGeometry hLR Q hQ OD hNt).Q D.U γ' Bv' κp' c₁₂' C₁₉' a₃ a₅ αb' C₁₇')

/-- **The potentials of the exponent of a step at the background `D` other than those of the localised action**: the old `𝐑`-terms, the coupling weight, and the old
boundary and relic terms, as functions of the field. -/
def densityRest (Fl : ScaleForms N (SequenceAverages.N0 S.seqDom)) (p : t.Pending) (hb : Fin (n + 1) → Form1 N (SequenceAverages.N0 S.seqDom)) (Y : Finset (scaleGrid S.seqDom n).Idx) (A : Fd N S.seqDom n) : ℂ :=
  finerPot O' (Quad.move D.U (bgV S.P.hG (WalkFamilies.walkSeq S.seqDom n mw hmw' hC) D.U)) 𝒞.g A D.U
      (t.action.rIdx t.label (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj))
      (fun i => (t.action.rFam (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) i).onPairs i.2) h.rIdx_reads Y +
    weightedPot O' (Quad.move D.U (bgV S.P.hG (WalkFamilies.walkSeq S.seqDom n mw hmw' hC) D.U)) 𝒞.g A
      (fun x => nearWeight ((t.label.step σ S.hLR).toDomainSeq.Ω 1) (couplingWeight Dc.coupling t.action.cutoff n) (x.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0.symm)) Y +
    boundaryPot O' (Quad.move D.U (bgV S.P.hG (WalkFamilies.walkSeq S.seqDom n mw hmw' hC) D.U)) 𝒞.g A
      (TermAction.bdSet t.label (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj))
      (S.oldBoundaryTerm (hj := hj) S.P.hG h hL hRn hΩ lam Ωb Fl p (RepArgs.ofBackground S.P.hG (PairConcrete.aC S.seqDom) D.U hb)) Y

/-- **The values of the potentials at a background** with the data `D`, the outer field `A^{out}` of a step `S'` on the same label, and the boundary fields `hb`: the potentials of the exponent
of the step at the field `B + A^{out}`. -/
theorem densityPot_ofBackground {S' : H.BoundaryChangeStep eM₁ R₂ σ} {Λ' : Finset (scaleGrid S.seqDom (n + 1)).Idx}
    {hb : Fin (n + 1) → Form1 N (SequenceAverages.N0 S.seqDom)} {Y : Finset (scaleGrid S.seqDom n).Idx} {B : Fd N S.seqDom n} {Fl : ScaleForms N (SequenceAverages.N0 S.seqDom)} {p : t.Pending}
    {A' : σ.outerBonds Λ → GaugeGroup.LieSpace S'.P.hG} (hA : S'.OuterArgs Λ hmw' hC (Fin.last n) Fl hb A') (hg : S'.g = 𝒞.g)
    (h3L : 3 * C.L ≤ C.L ^ mw) (hR8 : 8 ≤ S.seqDom.R) (hlev : ∀ l, 4 * hS S.seqDom + 4 ≤ nn (hS S.seqDom) S.seqDom.mT S.seqDom.k l)
    (hargs : BgArgs OD 𝒞.T D.U) (hΛ₀ : gset S.seqDom (n + 1) Λ₀ = (hst.toStepGeometry hLR Q hQ OD hNt).Λ) (hQY : coarseSet S.seqDom hj Y ⊆ (X : Finset (stepGrid S.seqDom hj).Idx)) {tin tout : ℝ}
    (hεf : 0 < 𝔫.εf) (hin : 𝒞.g * tin ≤ 𝔫.εf) (hout : 𝒞.g * tout ≤ 𝔫.εf)
    (hAout : WalkFamilies.ActStep.formOf (S := S.seqDom) S.size_eq (σ.outerBonds Λ) (S'.outerField Λ A') ∈ SmallFd G (bStarO S.seqDom n \ innerBonds (hst.toStepGeometry hLR Q hQ OD hNt) Λ') tout)
    (hB : B ∈ SmallFd G (S₀ S.seqDom n (innerBonds (hst.toStepGeometry hLR Q hQ OD hNt) Λ') Y) tin) :
    S.densityPot hst hLR Q hQ OD hNt 𝒱 𝒞 O Λ Λ₀ X h hL hRn hΩ lam Ωb Fl p (RepArgs.ofBackground S.P.hG (PairConcrete.aC S.seqDom) D.U hb) Y B =
      (if Meets Λ₀ Y then bgPotential 𝒱 ((hst.toStepGeometry hLR Q hQ OD hNt).withBg D hD) (𝒞.withBg D hD) Y
          (B + WalkFamilies.ActStep.formOf (S := S.seqDom) S.size_eq (σ.outerBonds Λ) (S'.outerField Λ A')) else 0) +
        S.densityRest hst hLR Q hQ OD hNt 𝒞 h hL hRn hΩ lam Ωb O' Fl p hb Y (B + WalkFamilies.ActStep.formOf (S := S.seqDom) S.size_eq (σ.outerBonds Λ) (S'.outerField Λ A')) := by
  have k := cutOuterFd_ofBackground (S := S') (a := PairConcrete.aC S.seqDom) (U := D.U) hA (S₀ S.seqDom n (bStarO S.seqDom n) Y)
  rw [hg] at k
  exact cutStepPot_ofBackground (𝒢 := hst.toStepGeometry hLR Q hQ OD hNt) (𝒞 := 𝒞) (O := O) (D := D) (hD := hD) (Λ₀ := Λ₀) (Λ' := Λ') (Q := fun Y => coarseSet S.seqDom hj Y ⊆ (X : Finset (stepGrid S.seqDom hj).Idx))
    (Fl := Fl) (p := p) (h := hb) (τ := S.oldBoundaryTerm (hj := hj) S.P.hG h hL hRn hΩ lam Ωb Fl p (RepArgs.ofBackground S.P.hG (PairConcrete.aC S.seqDom) D.U hb))
    (Φ := fun Fl p x i => (S.oldBoundaryTerm (hj := hj) S.P.hG h hL hRn hΩ lam Ωb Fl p x i).Φ) O' h.rIdx_reads (fun Fl p x i => (S.oldBoundaryTerm (hj := hj) S.P.hG h hL hRn hΩ lam Ωb Fl p x i).reads)
    (fun i => ⟨0, fun H => (sub_zero _).symm⟩) h3L hR8 hlev rfl hargs hΛ₀ hQY k hεf hin hout hAout hB

end Rest

end HistoryTests.BoundaryChangeStep

end CoreLean.WilsonLoop

end
