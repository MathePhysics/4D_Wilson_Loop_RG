module

public import CoreLean.WilsonLoop.Core.DensityStepParts
public import CoreLean.WilsonLoop.Core.StepPending
public import CoreLean.WilsonLoop.Core.OldTermPending
public import CoreLean.WilsonLoop.Core.NewBoundaryFamily

@[expose] public section

/-!
# The potentials of a step do not depend on the pending variables away from the relic regions

Core, `def:other-terms`(iii) for a new boundary term: if no relic region is near the domain `X`, the old terms contained in `X` are boundary terms which do not depend on the pending variables, so
that the set of the arguments and the potentials of the step in `P(X)` do not depend on them.

* `HistoryTests.BoundaryChangeStep.oldTerm_pendingFree`: the old terms.
* `HistoryTests.BoundaryChangeStep.oldTermsDomain_pending`: the set of the arguments.
* `cutStepPot_congr_terms`, `HistoryTests.BoundaryChangeStep.oldBoundaryTerm_pending_of_hat`: the potentials.
-/

open Set Filter

open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedUnit Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal BlockPaths
  AverageHolo ParamExp WalkFamilies WalkBridge RetainedSmallField SequenceOperators RetainedAdmissiblePair
open Cubes CubeGrid Blocks

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

section Family

variable {n j : ℕ} [NeZero n] {π : CubeGrid n} {P : Type*} {B : BoundaryFamily N π j P} {X : Finset π.Idx}

omit [NeZero N] in
theorem BoundaryFamily.PendingFree.onRotations (h : B.PendingFree X) (Ω : ℕ → Finset (Site n)) (ρ : BoundaryRadii) : (B.onRotations G Ω ρ).PendingFree X := fun F p p' =>
  ⟨congrArg (fun D => D ∩ {t : BdArgs N n j (B.support X) | IsRotation G Ω ρ j (B.support X) t.2.1}) (h F p p').1, (h F p p').2⟩

omit [NeZero N] in
theorem BoundaryFamily.PendingFree.castGrid (h : B.PendingFree X) {n' : ℕ} [NeZero n'] (e : n = n') (π' : CubeGrid n') (hs : π'.side = π.side) {X' : Finset π'.Idx}
    (hX : SameCubes (π := π) e π' X X') : (B.castGrid e π' hs).PendingFree X' := by
  subst e
  obtain rfl := CubeGrid.eq_of_side hs
  obtain rfl := hX.eq
  exact h

end Family

section Potential

variable {S : SeqDom} {n : ℕ} {hG : G.LieInput} {rM : ℝ} {F : WalkNums} {hj : n < S.k} {mw : ℕ} {hmw' : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw}
  {Q : PairSetting hG S} {U : Config N (SequenceAverages.N0 S)} {γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇ : ℝ} {ΩD : Set (Tor (ellT S.L S.mT))} [Fact (S.IsWide ΩD)]
  {O : StepObjs hG rM F hj hmw' hC ΩD Q U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇}

/-- The boundary potential with the domain `Y` depends on the terms with `X̂ ⊂ Y` only. -/
theorem boundaryPot_congr_terms (q : Quad (WalkFamilies.walkSeq S n mw hmw' hC) N) (g : ℝ) (A : Fd N S n) {ι : Type*} {T : Finset ι} {τ τ' : ι → BoundaryTerm N S n hj.le}
    {Y : Finset (scaleGrid S n).Idx} (hi : ∀ i, (τ i).idx = (τ' i).idx) (h : ∀ i ∈ T, (τ i).idx.hat ⊆ Y → τ i = τ' i) : boundaryPot O q g A T τ Y = boundaryPot O q g A T τ' Y := by
  have h1 : ∀ (T : Finset ι) (τ : ι → BoundaryTerm N S n hj.le), boundaryPot O q g A T τ Y =
      ∑ i ∈ T, reachPot O q g A (stepActive S n (τ i).nat) (fun k => (τ i).reachTerm.constituent (mem_stepSupp hj.le) k) Y := fun T τ => Finset.sum_sigma _ _ _
  rw [boundaryPot_filter q g A T τ, boundaryPot_filter q g A T τ']
  simp only [← hi]
  rw [h1, h1]
  exact Finset.sum_congr rfl fun i hiT => by rw [h i (Finset.mem_filter.1 hiT).1 (Finset.mem_filter.1 hiT).2]

variable [CompactSpace G.carrier] {j : ℕ} {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L} {ν : SettingNumbers} {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ}
  {ρ : RefNumbers} {α₀ α₁ E₀ : ℝ} {𝔫 : FluctNums} {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM}
  {rM : ℝ} {F : WalkNums} {hj : n < 𝒢.S.k} {mw : ℕ} {hmw' : mw ≤ (oldSeq 𝒢.S n).mM} {hC : RetainedBaseCells (oldSeq 𝒢.S n) mw}
  {γ Bv κp c₁₂ C₁₉ a₃ a₅ αb C₁₇ : ℝ} {P ι : Type*}

/-- **The potentials of a step in `P(X)` depend on the old boundary terms with `X̂ ⊂ Y` only**, for the domains `Y` with the property `Q`. -/
theorem cutStepPot_congr_terms (𝒱 : LAPots 𝔫 hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ E₀)
    (𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀) (O : StepObjs hG rM F (S := 𝒢.S) hj hmw' hC 𝒢.ΩD 𝒢.Q 𝒢.D.U γ Bv κp c₁₂ C₁₉ a₃ a₅ αb C₁₇)
    (Λ₀ : Finset (scaleGrid 𝒢.S (n + 1)).Idx) {Q : Finset (scaleGrid 𝒢.S n).Idx → Prop}
    (a : ScaleForms N (SequenceAverages.N0 𝒢.S) → Finset (scaleGrid 𝒢.S n).Idx → RepArgs N (SequenceAverages.N0 𝒢.S) j → 𝒢.Fld)
    (T : Finset (FinerIdx hj.le)) (f : FinerIdx hj.le → Config N (SequenceAverages.N0 𝒢.S) × Form1 N (SequenceAverages.N0 𝒢.S) → ℂ)
    (hT : ∀ i ∈ T, Cubes.IsConn i.2 ∧ ReadsOn i.dom (f i)) (w : Site (SequenceAverages.N0 𝒢.S) → ℝ) {Tb : Finset ι}
    {τ : ScaleForms N (SequenceAverages.N0 𝒢.S) → P → RepArgs N (SequenceAverages.N0 𝒢.S) j → ι → BoundaryTerm N 𝒢.S n hj.le} {Fl : ScaleForms N (SequenceAverages.N0 𝒢.S)} {p p' : P}
    (hi : ∀ x i, (τ Fl p x i).idx = (τ Fl p' x i).idx) (h : ∀ Y, Q Y → ∀ x, ∀ i ∈ Tb, (τ Fl p x i).idx.hat ⊆ Y → τ Fl p x i = τ Fl p' x i) :
    cutStepPot 𝒱 𝒞 O Λ₀ Q a T f hT w Tb τ Fl p = cutStepPot 𝒱 𝒞 O Λ₀ Q a T f hT w Tb τ Fl p' := by
  funext x Y B
  unfold cutStepPot stepArgPot
  by_cases hQ : Q Y
  · rw [ite_eq_left hQ, ite_eq_left hQ]
    exact congrArg (fun z => _ + (_ + z)) (boundaryPot_congr_terms _ _ _ (hi x) (h Y hQ x))
  · rw [ite_eq_right hQ, ite_eq_right hQ]

end Potential

variable [CompactSpace G.carrier] {C : CubeSystem} {H : HistoryTests C G} {n : ℕ} {hk : n < C.k} {eM₁ R₂ : ℕ}
  {t : CoreTerm C G n} {σ : t.label.StepChoice hk} {S : H.BoundaryChangeStep eM₁ R₂ σ} {c : DensityConstants C G} {Dc : DensityCouplings N C} {Sp : DensitySpaces N C}

namespace HistoryTests.BoundaryChangeStep

section Terms

variable {hj : n + 1 ≤ S.seqDom.k} {X : Finset (C.pi (n + 1) hk).Idx}

/-- **There are no relic terms in a domain without near relic regions.** -/
theorem inr_notMem_oldIn (h : t.IsDensityTerm c Dc Sp) (hfree : (t.label.step σ S.hLR).bdRelics (Fin.last n) X = ∅) (r : {r // r ∈ t.label.relics}) : .inr r ∉ S.oldIn hj X := fun hi => by
  obtain ⟨hib, hiX⟩ := Finset.mem_filter.1 hi
  have h1 := (oldTerm_domain_mem h hib subset_rfl hiX).2
  obtain ⟨y, hy⟩ : ∃ y, (C.pi r.1.1 (t.label.relic_scale_le_k r.2)).cubeOf y = (t.relicTerm r.1 r.2).cube := ⟨_, CubeGrid.cubeOf_centre _⟩
  have h2 := h1 y (CubeGrid.mem_unionSites.2 (Cubes.subset_enlargeIter _ _ (Finset.mem_singleton.2 hy))) y rfl
  have h3 := CubeSystem.subset_relicPlus (t.label.relic_box r.1 r.2) (CubeGrid.mem_inner.1 (h.relic_cube r.1 r.2).1 (CubeGrid.mem_sites.2 hy))
  exact Finset.notMem_empty r.1 (hfree ▸ (t.label.step σ S.hLR).mem_nearRelics_of_mem (j := n + 1) r.2 ((t.label.relic_scale r.1 r.2).2.trans (Nat.le_succ n)) h2 h3)

/-- **The old terms in a domain without near relic regions do not depend on the pending variables.** -/
theorem oldTerm_pendingFree (h : t.IsDensityTerm c Dc Sp) (hfree : (t.label.step σ S.hLR).bdRelics (Fin.last n) X = ∅)
    {i : FinerIdx (S := S.seqDom) (Nat.le_of_succ_le hj) ⊕ {r // r ∈ t.label.relics}} (hi : i ∈ S.oldIn hj X) (lam : ℝ) (Ωb : ℕ → Finset (Site (SequenceAverages.N0 S.seqDom))) :
    (t.oldTerm c (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) lam Ωb i).B.PendingFree (t.oldTerm c (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) lam Ωb i).X := by
  rcases i with i | r
  · obtain ⟨hib, hiX⟩ := Finset.mem_filter.1 hi
    have h1 := (oldTerm_domain_mem h hib subset_rfl hiX).2
    obtain ⟨j, X', hX', rfl⟩ := CoreTerm.exists_of_mem_bdSet_inl hib
    have h2 : (t.bFamily j).PendingFree X' := IsDensityTerm.pendingFree_of_nearRelics h (ℓ' := t.label.step σ S.hLR) (j' := n + 1)
      (S' := (C.pi (n + 1) hk).unionSites (Cubes.enlargeIter 0 X)) subset_rfl hfree j (Nat.succ_le_succ j.2.le) hX' (fun u hu => h1 u hu u rfl)
    have h3 := (h2.cut (W := t.label.support)).castGrid (t.label.step σ S.hLR).toDomainSeq.size_eq_N0 (FinerIdx.grid (S := S.seqDom) (Nat.le_of_succ_le hj) j.succ) rfl
      (TermAction.sameCubes_grid (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) ⟨j.succ, X'⟩)
    exact h3.onRotations Ωb ⟨c.rotationRadius, lam, c.boundaryFieldRadius⟩
  · exact absurd hi (inr_notMem_oldIn h hfree r)

variable {hG : G.LieInput} {hL : 15 ≤ C.L} {hRn : 11 ≤ C.R (n + 1)}
  {hΩ : DistGE (8 * (C.M * C.R (n + 1) * C.L ^ (n + 1))) ((t.label.step σ S.hLR).toDomainSeq.Ω (n + 1)) (t.label.Z n)}
  {lam : FinerIdx (S := S.seqDom) (Nat.le_of_succ_le hj) ⊕ {r // r ∈ t.label.relics} → ℝ} {Ωb : ℕ → Finset (Site (SequenceAverages.N0 S.seqDom))} {c₀ αm β ts E : ℝ} {Kb : ℕ → ℝ}
  {𝒜r : Set (RepArgs N (SequenceAverages.N0 S.seqDom) (n + 1))}

/-- **The set of the arguments does not depend on the pending variables** in a domain without near relic regions. -/
theorem oldTermsDomain_pending (h : t.IsDensityTerm c Dc Sp) (hfree : (t.label.step σ S.hLR).bdRelics (Fin.last n) X = ∅) (fl : ScaleForms N (SequenceAverages.N0 S.seqDom)) (p p' : t.Pending) :
    S.oldTermsDomain (hj := hj) hG h hL hRn hΩ lam Ωb X c₀ αm β ts E Kb 𝒜r fl p = S.oldTermsDomain (hj := hj) hG h hL hRn hΩ lam Ωb X c₀ αm β ts E Kb 𝒜r fl p' := by
  have key : ∀ p p', S.oldTermsDomain (hj := hj) hG h hL hRn hΩ lam Ωb X c₀ αm β ts E Kb 𝒜r fl p ⊆ S.oldTermsDomain (hj := hj) hG h hL hRn hΩ lam Ωb X c₀ αm β ts E Kb 𝒜r fl p' := fun p p' x hx =>
    ⟨⟨⟨fun i hi => (Set.ext_iff.1 (OldTerm.isRead_pending (hG := hG) (hj := oldTerm_scale_le (hj := hj) i) (oldTerm_pendingFree h hfree hi (lam i) Ωb) fl p p') x).1 (hx.1.1.1 i hi),
      fun r hr => absurd hr (inr_notMem_oldIn h hfree r)⟩, hx.1.2⟩, hx.2⟩
  exact (key p p').antisymm (key p' p)

/-- **The old boundary terms in a domain without near relic regions do not depend on the pending variables.** -/
theorem oldBoundaryTerm_pending (h : t.IsDensityTerm c Dc Sp) (hfree : (t.label.step σ S.hLR).bdRelics (Fin.last n) X = ∅) (fl : ScaleForms N (SequenceAverages.N0 S.seqDom)) (p p' : t.Pending)
    (x : RepArgs N (SequenceAverages.N0 S.seqDom) (n + 1)) {i : FinerIdx (S := S.seqDom) (Nat.le_of_succ_le hj) ⊕ {r // r ∈ t.label.relics}} (hi : i ∈ S.oldIn hj X) :
    S.oldBoundaryTerm (hj := hj) hG h hL hRn hΩ lam Ωb fl p x i = S.oldBoundaryTerm (hj := hj) hG h hL hRn hΩ lam Ωb fl p' x i := by
  have h1 := OldTerm.fn_pending (hG := hG) (hj := oldTerm_scale_le (hj := hj) i) (Xd := (h.bdTerm hj hL hRn hΩ i).dom) (oldTerm_pendingFree h hfree hi (lam i) Ωb) fl p p' x
  unfold oldBoundaryTerm
  simp only [h1]

/-- The potentials of a step ask for the old terms with `X̂ ⊂ Y` for a domain `Y` contained in `X`; these are contained in `X`, and do not depend on the pending variables. -/
theorem oldBoundaryTerm_pending_of_hat (h : t.IsDensityTerm c Dc Sp) (hfree : (t.label.step σ S.hLR).bdRelics (Fin.last n) X = ∅) (fl : ScaleForms N (SequenceAverages.N0 S.seqDom))
    (p p' : t.Pending) {Y : Finset (scaleGrid S.seqDom n).Idx} (hY : coarseSet S.seqDom hj Y ⊆ (X : Finset (stepGrid S.seqDom hj).Idx)) (x : RepArgs N (SequenceAverages.N0 S.seqDom) (n + 1))
    {i : FinerIdx (S := S.seqDom) (Nat.le_of_succ_le hj) ⊕ {r // r ∈ t.label.relics}} (hi : i ∈ TermAction.bdSet t.label (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj))
    (hiY : (S.oldBoundaryTerm (hj := hj) hG h hL hRn hΩ lam Ωb fl p x i).idx.hat ⊆ Y) :
    S.oldBoundaryTerm (hj := hj) hG h hL hRn hΩ lam Ωb fl p x i = S.oldBoundaryTerm (hj := hj) hG h hL hRn hΩ lam Ωb fl p' x i := by
  have h1 : (S.oldBoundaryTerm (hj := hj) hG h hL hRn hΩ lam Ωb fl p x i).idx = t.action.bdIdx t.label (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) i :=
    (congrArg BoundaryTerm.idx (h.bdTerm_eq (hn1 := hj) (hL := hL) (hR := hRn) (hΩ := hΩ) hi)).trans rfl
  rw [h1] at hiY
  exact oldBoundaryTerm_pending h hfree fl p p' x (Finset.mem_filter.2 ⟨hi, (CubeGrid.activityCentre_mono hiY).trans ((coarseSet_eq_activityCentre hj Y).symm.trans_subset hY)⟩)

end Terms

end HistoryTests.BoundaryChangeStep

end CoreLean.WilsonLoop

end
