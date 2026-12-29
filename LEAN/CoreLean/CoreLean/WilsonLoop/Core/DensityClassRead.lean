module

public import CoreLean.WilsonLoop.Core.ClassNearJoined
public import CoreLean.WilsonLoop.Core.LabelInterior
public import CoreLean.WilsonLoop.Core.DensityStepOld

@[expose] public section

/-!
# The arguments of a new boundary term and the classes of the second family

Core, `cor:second-family-pairs` with the hypothesis (d′), and the proof of `thm:step-density` ("the weight at a base"): a new boundary term reads the terms of the second family at the restrictions
of its pair to the domains `X' ⊂ Λ_j`, `j ≤ n`. These domains are interior for the label, so that the restrictions of the joined pairs of the new term are bases of the moves (`cor:sets-second-family`), and
near a joined pair all arguments have their restrictions in the open classes.

* `readsClass_of_classRead`: arguments with their pairs in the classes satisfy the condition `ReadsClass`.
* `HistoryTests.BoundaryChangeStep.classArgs`: the arguments of a new term with this property.
* `HistoryTests.BoundaryChangeStep.readsClass_classArgs`: they satisfy the condition of the second family.
* `HistoryTests.BoundaryChangeStep.isGoodAt_classArgs`: they contain the arguments near the joined pairs of the new term.
-/

open Set Filter

open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedUnit Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage WalkLocal PairConcrete WalkFamilies WalkBridge RetainedSmallField SequenceOperators BlockFormDirichlet BlockFormDirichlet.LayerBump
open Cubes CubeGrid Blocks

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

section Reads

variable {hG : G.LieInput} {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L} {ν : SettingNumbers} {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM i : ℕ} {α₀ α₁ E₀ : ℝ}
  {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM}

/-- **Arguments whose pairs on the domains of the old terms in `Y` lie in the classes satisfy the condition of the second family.** -/
theorem readsClass_of_classRead {T : ∀ i : ℕ, OldFamily 𝒢.Q i α₀ α₁ E₀ κ} {𝒪 : ℕ → RealPairSets 𝒢.S N} (hT : ∀ j, 1 ≤ j → j ≤ n → ∀ X, 𝒪 j X ⊆ (T j).dom.arg X)
    {Y : Set 𝒢.Tr} {𝒟 : Set (RepArgs N (SequenceAverages.N0 𝒢.S) i)}
    (h : ∀ x ∈ 𝒟, ∀ j X' z, (OldTerm.triple j X' z).Mem 𝒢.OD → X' ⊆ Y → x ∈ RepArgs.classRead G (𝒪 j) X') : ReadsClass 𝒢 T Y 𝒟 := fun x hx hb hl j X' z hz hX => by
  have hXY : X' ⊆ tilde 𝒢.S 𝒢.side Y := hX.trans subset_union_left
  have e : ∀ {μ : Fin 4} {y : Site (SequenceAverages.N0 𝒢.S)}, y ∈ bondsOf (RetainedSmallField.fineSet 𝒢.S X') μ → y ∈ bondsOf (RetainedSmallField.fineSet 𝒢.S (tilde 𝒢.S 𝒢.side Y)) μ :=
    fun hy => ⟨hXY hy.1, hXY hy.2⟩
  refine hT j hz.1 hz.2.1 X' (Set.mem_of_eq_of_mem (Prod.ext (Prod.ext (funext fun b => ?_) (funext fun b => ?_)) (funext fun b => ?_)) (h x hx j X' z hz hX hb hl))
  · exact configValue_on 𝒢.S _ (e b.property)
  · exact formValue_on 𝒢.S _ (e b.property)
  · exact configValue_on 𝒢.S _ (e b.property)

end Reads

variable [CompactSpace G.carrier] {C : CubeSystem} {H : HistoryTests C G} {n : ℕ} {hk : n < C.k} {eM₁ R₂ : ℕ}
  {t : CoreTerm C G n} {σ : t.label.StepChoice hk}

namespace HistoryTests.BoundaryChangeStep

/-- **The arguments of the new term on `X` whose pairs on the domains of the old terms lie in the classes.** -/
def classArgs (S : H.BoundaryChangeStep eM₁ R₂ σ) (hj : n + 1 ≤ S.seqDom.k) (OD : OldTermData S.seqDom n) (𝒪 : ℕ → RealPairSets S.seqDom N) (X : Finset (C.pi (n + 1) hk).Idx) :
    Set (RepArgs N (SequenceAverages.N0 S.seqDom) (n + 1)) :=
  {x | ∀ j X' z, (OldTerm.triple j X' z).Mem OD → (∃ Y : Finset (scaleGrid S.seqDom n).Idx, coarseSet S.seqDom hj Y ⊆ (X : Finset (stepGrid S.seqDom hj).Idx) ∧ X' ⊆ gset S.seqDom n Y) →
    x ∈ RepArgs.classRead G (𝒪 j) X'}

variable {S : H.BoundaryChangeStep eM₁ R₂ σ} {hj : n + 1 ≤ S.seqDom.k} {OD : OldTermData S.seqDom n} {𝒪 : ℕ → RealPairSets S.seqDom N} {X : Finset (C.pi (n + 1) hk).Idx}

/-- **The arguments `classArgs` satisfy the condition of the second family** on every domain which is contained in `X`. -/
theorem readsClass_classArgs {R₀ : SeqDom} {P₀ : DerivedConstants S.P.hG R₀.L} {ν : SettingNumbers} {κ mm B₃ εBF cloc ε₁ : ℝ}
    (hst : S.W.IsStepSupport H.cubeTest.hr S.P.hG H.cubeTest.a₀v H.cubeTest.a₁v B₃ εBF cloc (Data.afterStep H.cubeTest.hr n hk S.V S.Vn) ε₁ n ν.mc ν.mw ν.RW S.seqDom.collarDomain)
    (hLR : C.L = R₀.L) (Q : PairSetting S.P.hG S.seqDom) (hQ : Q.HasNumbers P₀ ν κ) (hNt : IsLeast {m : ℕ | ((C.L : ℝ) ^ m)⁻¹ ≤ mm} OD.Nt)
    {ρr : RefNumbers} {α₀ α₁ E₀ : ℝ} {𝒞 : StepCouplings ρr (hst.toStepGeometry hLR Q hQ OD hNt) α₀ α₁ E₀} (hT : ∀ j, 1 ≤ j → j ≤ n → ∀ X', 𝒪 j X' ⊆ (𝒞.T j).dom.arg X') :
    ∀ X, ∀ Y : Finset (scaleGrid S.seqDom n).Idx, coarseSet S.seqDom hj Y ⊆ (X : Finset (stepGrid S.seqDom hj).Idx) →
      ReadsClass (hst.toStepGeometry hLR Q hQ OD hNt) 𝒞.T (gset S.seqDom n Y) (S.classArgs hj OD 𝒪 X) := fun _ Y hY =>
  readsClass_of_classRead (𝒢 := hst.toStepGeometry hLR Q hQ OD hNt) (T := 𝒞.T) (𝒪 := 𝒪) hT fun _ hx j X' z hz hX' => hx j X' z hz ⟨Y, hY, hX'⟩

/-- The sites of a set of the torus in a domain of the scale `n` which is contained in `X` lie in the cubes of `X`. -/
theorem sites_subset_of_coarse {Y : Finset (scaleGrid S.seqDom n).Idx} (hY : coarseSet S.seqDom hj Y ⊆ (X : Finset (stepGrid S.seqDom hj).Idx)) {A : Finset (Site C.size)}
    (hA : C.toScales.toTorus A ⊆ gset S.seqDom n Y) : A ⊆ (C.pi (n + 1) hk).unionSites X := fun x hx => by
  have h1 : S.seqDom.ef (x.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0) ∈ gset S.seqDom n (Cubes.enlargeIter 3 Y) :=
    (gset_subset_iff (Nat.le_of_succ_le hj)).2 (Cubes.subset_enlargeIter 3 Y) (hA
        (by rw [DomainSeq.ef_cast_eq_emb]; exact Scales.emb_mem_toTorus.2 hx))
  have h2 := (gset_subset_iff hj).2 hY (gset_enlarge_subset hj _ h1)
  rw [DomainSeq.ef_cast_eq_emb, gset_eq_toTorus (t.label.step σ S.hLR).toDomainSeq hk] at h2
  exact Scales.emb_mem_toTorus.1 h2

/-- **Near the joined pairs of a new boundary term the arguments have their pairs on the domains of the old terms in the classes**, if the classes are open and contain the bases of the moves. -/
theorem isGoodAt_classArgs {R₁ : ℕ} [NeZero R₁] {D₀ : DomainSeq C.toScales C.eM C.eM_le_mT R₁} (h28 : 28 ≤ C.L) (hR : ∀ j ≤ n, 24 ≤ C.R j) (hle : G.carrier ≤ G.complexified)
    {hG : G.LieInput} {Q : PairSetting hG D₀.toSeqDom} {ρ : StepRadii} {r₀ r₁ cJ : ℝ} {𝓡 𝓡₀ : Set (Root D₀.toSeqDom N)} (hρ : ρ.IsValid N C.L)
    (hr₀ : ∀ i ≤ n, 4 * ρ.ρ₀ i ≤ r₀) (hr₁ : ∀ i ≤ n, 4 * ρ.ρ₁ i ≤ r₁) (hΛ : ∀ j, 1 ≤ j → j ≤ n → OD.Λ j = C.toScales.toTorus (t.label.Λ j))
    -- the classes
    (h𝒪 : ∀ j, 1 ≤ j → j ≤ n → IsPairClass G (𝒪 j))
    (hbase : ∀ j, 1 ≤ j → j ≤ n → ∀ (X' : Set (Tor (ellT S.seqDom.L S.seqDom.mT))) (P' : PairData D₀.toSeqDom N), IsMoveBase Q ρ r₀ r₁ cJ 𝓡 𝓡₀ j X' P' →
      ((restrictPair S.seqDom X' P'.Ub P'.J, restrictSupport S.seqDom (RetainedSmallField.fineSet S.seqDom X') P'.U) :
        RetainedSmallField.PairOn (N := N) S.seqDom X' × SupportedConfig S.seqDom (RetainedSmallField.fineSet S.seqDom X') N) ∈ 𝒪 j X')
    {τ : ℕ → ℝ}
    (hgauge : ∀ j ≤ n, ∀ A ⊆ t.label.support, ∀ U : Config N (SequenceAverages.N0 S.seqDom), (∀ μ x, U μ x ∈ G.carrier) → IsRegularIn hG S.seqDom τ j S.seqDom.Ω
        (extSet S.seqDom (C.toScales.toTorus A) (24 * ((S.seqDom.L : ℝ) ^ S.seqDom.mM * sp S.seqDom.L S.seqDom.k j)) ∩
          latSupport S.seqDom (Site.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0 '' (t.label.supportPlus : Set (Site C.size)))) U →
        LayerGauges S.seqDom G Q.Br S.seqDom.Ω j (C.toScales.toTorus A) (fun l => ρ.θ * ρ.ρ₀ l) U)
    -- the pair
    {k : ℕ} {P : PairData D₀.toSeqDom N} {F : BaseForms N D₀.toSeqDom} (hP : JoinedToReal G (formedSet Q ρ 𝓡 .large) (P, F)) (hsep : P.IsSeparated) (hPj : P.j = n + 1)
    (hPΩ : ∀ l ≤ n + 1, P.Ω l = S.seqDom.Ω l) (hPX : P.X = C.toScales.toTorus (S.termSet k X)) (hreg : IsRegularIn hG S.seqDom τ P.j P.Ω (S.newMargin k X) P.U)
    {t₀ ν₁ γ₀ : ℝ} {Yt Ys : Set (Tor (ellT S.seqDom.L S.seqDom.mT))} {Rb : Fin (n + 1) → Set (Fin 4 × Site (SequenceAverages.N0 S.seqDom))} {Ωb : ℕ → Finset (Site (SequenceAverages.N0 S.seqDom))}
    {rb : BoundaryRadii} {Sb : ℕ → Set (Fin 4 × Site (SequenceAverages.N0 S.seqDom))} {ad : Set (Site (SequenceAverages.N0 S.seqDom) → (Matrix (Fin N) (Fin N) ℂ)ˣ)} :
    IsGoodAt (S := S.seqDom) (R' := D₀.toSeqDom.R) (hR' := D₀.toSeqDom.one_le_R) (Ω' := D₀.toSeqDom.Ω) (h0 := D₀.toSeqDom.Ω_zero) (h1 := D₀.toSeqDom.Ω_succ) (h2 := D₀.toSeqDom.Ω_top)
      (h3 := D₀.toSeqDom.cubes) (h4 := D₀.toSeqDom.sep) Q (S.classArgs hj OD 𝒪 X) (S.termSites k X) S.labelSites Rb Yt Ys t₀ ν₁ γ₀ Ωb rb Sb ad P F := by
  have hU : ∀ μ x, P.U μ x ∈ G.carrier := (ExplicitConditions.of_setDomains (S := S.seqDom) (R' := D₀.toSeqDom.R) (hR' := D₀.toSeqDom.one_le_R) (Ω' := D₀.toSeqDom.Ω) (h0 := D₀.toSeqDom.Ω_zero) (h1 := D₀.toSeqDom.Ω_succ)
      (h2 := D₀.toSeqDom.Ω_top) (h3 := D₀.toSeqDom.cubes) (h4 := D₀.toSeqDom.sep) hP.mem.2).real_mem
  -- one domain
  have key : ∀ j X' z, (OldTerm.triple j X' z).Mem OD → (∃ Y : Finset (scaleGrid S.seqDom n).Idx, coarseSet S.seqDom hj Y ⊆ (X : Finset (stepGrid S.seqDom hj).Idx) ∧ X' ⊆ gset S.seqDom n Y) →
      IsGoodAt (S := S.seqDom) (R' := D₀.toSeqDom.R) (hR' := D₀.toSeqDom.one_le_R) (Ω' := D₀.toSeqDom.Ω) (h0 := D₀.toSeqDom.Ω_zero) (h1 := D₀.toSeqDom.Ω_succ) (h2 := D₀.toSeqDom.Ω_top)
        (h3 := D₀.toSeqDom.cubes) (h4 := D₀.toSeqDom.sep) Q (RepArgs.classRead G (𝒪 j) X') (S.termSites k X) S.labelSites Rb Yt Ys t₀ ν₁ γ₀ Ωb rb Sb ad P F := by
    rintro j X' z ⟨hj1, hjn, -, hloc, -, hX'Λ⟩ ⟨Y, hY, hX'Y⟩
    obtain ⟨A, rfl⟩ : ∃ A : Finset (Site C.size), X' = C.toScales.toTorus A := by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hj1
      obtain ⟨F', -, e⟩ := ((t.label.step σ S.hLR).toDomainSeq.isLocDomain_iff (hjn.trans (Nat.le_of_succ_le hj))).1 hloc
      exact ⟨_, e⟩
    have hAX := sites_subset_of_coarse hY hX'Y
    have hAΛ : A ⊆ t.label.Λ j := fun x hx => Scales.emb_mem_toTorus.1 ((hΛ j hj1 hjn).subset (hX'Λ (Scales.emb_mem_toTorus.2 hx)))
    have hAW : A ⊆ t.label.support := hAΛ.trans ((t.label.Λ_subset_Ω j).trans ((t.label.toDomainSeq.Ω_anti hj1).trans (t.label.Ω_one_subset_support (hj1.trans hjn))))
    have hAt : A ⊆ S.termSet k X := fun x hx => Finset.mem_inter.2 ⟨((t.label.step σ S.hLR).mem_boundarySupport).2 (.inl (hAX hx)), by
      rw [Label.step_support σ S.hLR (hj1.trans hjn)]
      exact hAW hx⟩
    have hΩt : S.seqDom.Ω j = C.toScales.toTorus (t.label.Ω j) := congrArg C.toScales.toTorus (Label.step_Ω_of_ne σ S.hLR (Nat.ne_of_lt (Nat.lt_succ_of_le hjn)))
    have hjP : j < P.j := (Nat.lt_succ_of_le hjn).trans_eq hPj.symm
    have hXP : C.toScales.toTorus A ⊆ P.X := by
      rw [hPX]
      exact Scales.toTorus_mono hAt
    -- the margin of the domain lies in that of the new term
    have hmar : extSet S.seqDom (C.toScales.toTorus A) (24 * ((S.seqDom.L : ℝ) ^ S.seqDom.mM * sp S.seqDom.L S.seqDom.k j)) ∩
        latSupport S.seqDom (Site.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0 '' (t.label.supportPlus : Set (Site C.size))) ⊆ S.newMargin k X := by
      rintro p ⟨⟨y, hy, hpy⟩, hp⟩
      refine ⟨⟨y, Scales.toTorus_mono (fun z hz => ((t.label.step σ S.hLR).mem_boundarySupport).2 (.inl (hAX hz))) hy, hpy.trans ?_⟩, fun x hx => ?_⟩
      · have h2 := S.seqDom.sp_mono (hjn.trans (Nat.le_succ n))
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (by positivity)) (by norm_num)
      · rw [Label.step_supportPlus σ S.hLR (hj1.trans hjn)]
        exact hp x hx
    have hg := hgauge j hjn A hAW P.U hU (hreg.mono hjP.le (fun l hl => (hPΩ l (hl.trans (hjn.trans (Nat.le_succ n)))).ge) hmar)
    have hg' : LayerGauges D₀.toSeqDom G Q.Br P.Ω j (C.toScales.toTorus A) (fun l => ρ.θ * ρ.ρ₀ l) P.U := by
      refine ⟨fun l hl B hB => hg.box_class l hl B ?_, fun B hB hB' => hg.box_top B hB fun z hz => (hPΩ j (hjn.trans (Nat.le_succ n))).subset (hB' z hz)⟩
      have e : ∀ m ≤ n + 1, sitesOf S.seqDom (P.Ω m) = sitesOf S.seqDom (S.seqDom.Ω m) := fun m hm => congrArg (sitesOf S.seqDom) (hPΩ m hm)
      have i1 : l + 1 ≤ n := hl.trans_le hjn
      obtain ⟨b1, b2, z, hz, b3⟩ := hB
      refine ⟨b1, fun y hy => ?_, z, hz, ?_⟩
      · obtain ⟨c1, c2⟩ := Finset.mem_sdiff.1 (b2 y hy)
        exact Finset.mem_sdiff.2 ⟨(e l (by omega)).subset c1, fun h => c2 ((e (l + 2) (by omega)).ge h)⟩
      · obtain ⟨c1, c2⟩ := Finset.mem_sdiff.1 b3
        exact Finset.mem_sdiff.2 ⟨(e l (by omega)).subset c1, fun h => c2 ((e (l + 1) (by omega)).ge h)⟩
    have hB := hP.isMoveBase_third (r₀ := r₀) (r₁ := r₁) (c := cJ) (𝓡₀ := 𝓡₀) h28 hρ hsep hjP hXP (fun x hx y hxy => (hPΩ j (hjn.trans (Nat.le_succ n))).ge (hΩt.ge
      (t.formation.mem_Ω_of_dist_le hR hjn (t.label.step σ S.hLR).toDomainSeq (Scales.toTorus_mono hAΛ hx) hxy))) hg' (fun i hi => hr₀ i (hi.trans hjn)) fun i hi => hr₁ i (hi.trans hjn)
    refine isGoodAt_classRead (S := S.seqDom) (R' := D₀.toSeqDom.R) (hR' := D₀.toSeqDom.one_le_R) (Ω' := D₀.toSeqDom.Ω) (h0 := D₀.toSeqDom.Ω_zero) (h1 := D₀.toSeqDom.Ω_succ) (h2 := D₀.toSeqDom.Ω_top)
      (h3 := D₀.toSeqDom.cubes) (h4 := D₀.toSeqDom.sep) hle (h𝒪 j hj1 hjn) hXP (fun y hy => ?_) (hbase j hj1 hjn _ (P.restrict j P.Ω (C.toScales.toTorus A)) hB)
    obtain ⟨y, rfl⟩ := exists_cast_eq (t.label.step σ S.hLR).toDomainSeq y
    have hyA : y ∈ A := Scales.emb_mem_toTorus.1 ((DomainSeq.ef_cast_eq_emb
        (t.label.step σ S.hLR).toDomainSeq y).subst (motive := fun p =>
        p ∈ C.toScales.toTorus A) hy)
    obtain ⟨k1, k2⟩ := Finset.mem_inter.1 (hAt hyA)
    exact Finset.mem_inter.2 ⟨Finset.mem_image_of_mem _ k1, Finset.mem_image_of_mem _ k2⟩
  intro r f hr hrot hf u hu hur x hx hst hxr hxh hxU
  have c1 : ∀ j ∈ Set.Iic n, ∀ᶠ y in 𝓝 (x.coords hG), ∀ X' ∈ {X' : Set (Tor (ellT S.seqDom.L S.seqDom.mT)) | IsLocDomain S.seqDom j X'}, ∀ z, (OldTerm.triple j X' z).Mem OD →
      (∃ Y : Finset (scaleGrid S.seqDom n).Idx, coarseSet S.seqDom hj Y ⊆ (X : Finset (stepGrid S.seqDom hj).Idx) ∧ X' ⊆ gset S.seqDom n Y) → x.ofCoords y ∈ RepArgs.classRead G (𝒪 j) X' := fun j hjn => by
    refine (Set.Finite.eventually_all (locDomains_finite S.seqDom (le_trans hjn (Nat.le_of_succ_le hj)))).2 fun X' _ => ?_
    by_cases hX' : ∃ z, (OldTerm.triple j X' z).Mem OD ∧ ∃ Y : Finset (scaleGrid S.seqDom n).Idx, coarseSet S.seqDom hj Y ⊆ (X : Finset (stepGrid S.seqDom hj).Idx) ∧ X' ⊆ gset S.seqDom n Y
    · obtain ⟨z, hz, hY⟩ := hX'
      exact (key j X' z hz hY r f hr hrot hf u hu hur x hx hst hxr hxh hxU).mono fun _ hy _ _ _ => hy
    · exact Eventually.of_forall fun _ z hz hY => absurd ⟨z, hz, hY⟩ hX'
  exact ((Set.Finite.eventually_all (Set.finite_Iic n)).2 c1).mono fun y hy j X' z hz hY => hy j hz.2.1 X' hz.2.2.2.1 z hz hY

end HistoryTests.BoundaryChangeStep

end CoreLean.WilsonLoop

end
