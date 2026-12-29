module

public import CoreLean.WilsonLoop.Core.DensityRTerms
public import CoreLean.WilsonLoop.Core.DensityTermsDomain
public import CoreLean.WilsonLoop.Core.JoinedUsers
public import CoreLean.WilsonLoop.Core.MoveRead
public import CoreLean.WilsonLoop.Core.StepLayerSets

@[expose] public section

/-!
# The domain of the old `𝐑`-terms at the arguments of a new boundary term

Core, `prop:r-potentials-pairs` with `thm:step-density`(iii): the old `𝐑`-terms which a new boundary term with the domain `X` contains are defined, with the forms of the moves, near the
arguments of the joined pairs of the new term.

* `CoreTerm.rSites`: the sites of `X^{∼3}`.
* `CoreTerm.mem_Ω_of_dist_le_dom`: the points near `X^{∼3}` lie in `Ω_j`.
* `HistoryTests.BoundaryChangeStep.rIn`, `HistoryTests.BoundaryChangeStep.rDomain`: the terms and the set of the arguments.
* `HistoryTests.BoundaryChangeStep.rSites_subset_termSet`, `HistoryTests.BoundaryChangeStep.rMargin_subset`: the sites and the margin of a term in those of the new term.
* `HistoryTests.BoundaryChangeStep.isGoodAt_rDomain`: the theorem.
-/

open Set Filter

open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedUnit Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage WalkLocal PairConcrete WalkFamilies WalkBridge RetainedSmallField SequenceOperators BlockFormDirichlet BlockFormDirichlet.LayerBump
open Cubes CubeGrid Blocks

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem}

namespace CoreTerm

variable {n : ℕ} {R₀ : ℕ} [NeZero R₀] {t : CoreTerm C G n} {D : DomainSeq C.toScales C.eM C.eM_le_mT R₀} {hn : n ≤ D.toSeqDom.k}

/-- The sites of `X^{∼3}` for a set `X` of cubes of a scale `j ≤ n`. -/
def rSites (D : DomainSeq C.toScales C.eM C.eM_le_mT R₀) (hn : n ≤ D.toSeqDom.k) (i : FinerIdx (S := D.toSeqDom) hn) : Finset (Site C.size) :=
  (C.pi i.1 ((Nat.lt_succ_iff.1 i.1.2).trans hn)).unionSites (Cubes.enlargeIter 3 i.2)

theorem dom_eq_toTorus (i : FinerIdx (S := D.toSeqDom) hn) : i.dom = C.toScales.toTorus (rSites D hn i) := gset_eq_toTorus D ((Nat.lt_succ_iff.1 i.1.2).trans hn) _

theorem mem_rSites {i : FinerIdx (S := D.toSeqDom) hn} {x : Site C.size} :
    x ∈ rSites D hn i ↔ (x.cast D.size_eq_N0 : Site (SequenceAverages.N0 D.toSeqDom)) ∈ RetainedSmallField.fineSet D.toSeqDom i.dom := by
  change _ ↔ D.toSeqDom.ef (x.cast D.size_eq_N0) ∈ i.dom
  rw [dom_eq_toTorus, DomainSeq.ef_cast_eq_emb D x]
  exact Scales.emb_mem_toTorus.symm

variable {i : FinerIdx (S := D.toSeqDom) hn}

theorem rSites_subset_Ω (hi : i ∈ t.action.rIdx t.label D hn) (hR : 24 ≤ C.R i.1) : rSites D hn i ⊆ t.label.Ω i.1 := fun x hx =>
  rTerm_mem_Ω hi hR (mem_rSites.1 hx) ((dinf_self x).trans_le (Nat.zero_le _))

theorem rSites_subset_support (hi : i ∈ t.action.rIdx t.label D hn) (hR : 24 ≤ C.R i.1) : rSites D hn i ⊆ t.label.support := by
  have h1 := ((t.action.mem_rIdx t.label D hn).1 hi).2.1
  exact (rSites_subset_Ω hi hR).trans ((t.label.toDomainSeq.Ω_anti h1).trans (t.label.Ω_one_subset_support (h1.trans (Nat.lt_succ_iff.1 i.1.2))))

omit [CompactSpace G.carrier] t in
/-- A point within the distance `20Ma_j` of a set of sites lies in the cell of a site within `21ML^j` lattice units of a site of the set. -/
theorem exists_dinf_le_of_dist {A : Finset (Site C.size)} {j : ℕ} {p z : Tor (ellT D.toSeqDom.L D.toSeqDom.mT)} (hp : p ∈ C.toScales.toTorus A)
    (hz : dist p z ≤ 20 * ((D.toSeqDom.L : ℝ) ^ D.toSeqDom.mM * sp D.toSeqDom.L D.toSeqDom.k j)) :
    ∃ x ∈ A, ∃ w, dinf x w ≤ 21 * (C.M * C.L ^ j) ∧ ∀ B : Finset (Site C.size), w ∈ B → z ∈ C.toScales.toTorus B := by
  have ha := SequenceAverages.a0_pos D.toSeqDom
  obtain ⟨x, hx, hpx⟩ := Scales.mem_toTorus.1 hp
  obtain ⟨w, -, hzw⟩ := Scales.mem_toTorus.1 ((congrArg (z ∈ ·) C.toScales.toTorus_univ).mpr (mem_univ z))
  refine ⟨x, hx, w, ?_, fun B hw => Scales.mem_toTorus.2 ⟨w, hw, hzw⟩⟩
  have hsp : sp C.L C.k 0 = SequenceAverages.a0 D.toSeqDom := by
    change (C.L : ℝ) ^ 0 * _ = _
    rw [pow_zero, one_mul]
    rfl
  have h1 : dist p (D.toSeqDom.ef (x.cast D.size_eq_N0)) ≤ SequenceAverages.a0 D.toSeqDom / 2 := by
    rw [DomainSeq.ef_cast_eq_emb D x]
    exact (Metric.mem_closedBall.1 hpx).trans_eq (congrArg (· / 2) hsp)
  have h2 : dist z (D.toSeqDom.ef (w.cast D.size_eq_N0)) ≤ SequenceAverages.a0 D.toSeqDom / 2 := by
    rw [DomainSeq.ef_cast_eq_emb D w]
    exact (Metric.mem_closedBall.1 hzw).trans_eq (congrArg (· / 2) hsp)
  have h3 : dist (D.toSeqDom.ef (x.cast D.size_eq_N0)) (D.toSeqDom.ef (w.cast D.size_eq_N0)) ≤
      20 * ((D.toSeqDom.L : ℝ) ^ D.toSeqDom.mM * sp D.toSeqDom.L D.toSeqDom.k j) + SequenceAverages.a0 D.toSeqDom := by
    have k1 := dist_triangle4 (D.toSeqDom.ef (x.cast D.size_eq_N0)) p z (D.toSeqDom.ef (w.cast D.size_eq_N0))
    rw [dist_comm _ p] at k1
    linarith only [k1, h1, h2, hz]
  rw [dist_ef_eq, dinf_cast] at h3
  have e : 20 * ((D.toSeqDom.L : ℝ) ^ D.toSeqDom.mM * sp D.toSeqDom.L D.toSeqDom.k j) + SequenceAverages.a0 D.toSeqDom =
      ((20 * (C.M * C.L ^ j) + 1 : ℕ) : ℝ) * SequenceAverages.a0 D.toSeqDom := by
    change 20 * ((C.L : ℝ) ^ C.eM * ((C.L : ℝ) ^ j * eta C.L C.k)) + eta C.L C.k = ((20 * (C.L ^ C.eM * C.L ^ j) + 1 : ℕ) : ℝ) * eta C.L C.k
    push_cast
    ring
  rw [e] at h3
  have h4 : dinf x w ≤ 20 * (C.M * C.L ^ j) + 1 := by exact_mod_cast le_of_mul_le_mul_right h3 ha
  have h5 : 1 ≤ C.M * C.L ^ j := Nat.mul_pos (Nat.pow_pos C.L_pos) (Nat.pow_pos C.L_pos)
  omega

/-- **The points near the domain of a term of the `𝐑`-part lie in `Ω_j`**: those within the distance `20Ma_j` of `X^{∼3}`. -/
theorem mem_Ω_of_dist_le_dom (hi : i ∈ t.action.rIdx t.label D hn) (hR : 24 ≤ C.R i.1) {p z : Tor (ellT D.toSeqDom.L D.toSeqDom.mT)} (hp : p ∈ i.dom)
    (hz : dist p z ≤ 20 * ((D.toSeqDom.L : ℝ) ^ D.toSeqDom.mM * sp D.toSeqDom.L D.toSeqDom.k i.1)) : z ∈ C.toScales.toTorus (t.label.Ω i.1) := by
  rw [dom_eq_toTorus] at hp
  obtain ⟨x, hx, w, hd, hw⟩ := exists_dinf_le_of_dist hp hz
  exact hw _ (rTerm_mem_Ω hi hR (mem_rSites.1 hx) hd)

end CoreTerm

variable {H : HistoryTests C G} {n : ℕ} {hk : n < C.k} {eM₁ R₂ : ℕ} {t : CoreTerm C G n} {σ : t.label.StepChoice hk} {S : H.BoundaryChangeStep eM₁ R₂ σ} {hj : n + 1 ≤ S.seqDom.k}
  {c : DensityConstants C G} {Dc : DensityCouplings N C} {Sp : DensitySpaces N C}

namespace HistoryTests.BoundaryChangeStep

variable (S hj) in
/-- **The old `𝐑`-terms which are contained in the domain `X`.** -/
def rIn (X : Finset (C.pi (n + 1) hk).Idx) : Finset (FinerIdx (S := S.seqDom) (Nat.le_of_succ_le hj)) :=
  (t.action.rIdx t.label (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj)).filter fun i =>
    CubeGrid.activityCentre (stepGrid S.seqDom (Nat.le_of_succ_le hj)) (stepGrid S.seqDom hj) i.hat ⊆ (X : Finset (stepGrid S.seqDom hj).Idx)

/-- **The set of the arguments at which the old `𝐑`-terms of `X` are defined** with the forms with numbers at most `s`. -/
def rDomain (hG : G.LieInput) (X : Finset (C.pi (n + 1) hk).Idx) (β s : ℝ) : Set (RepArgs N (SequenceAverages.N0 S.seqDom) (n + 1)) :=
  {x | ∀ i ∈ S.rIn hj X, x ∈ moveRead hG i.dom n β s ((t.action.rFam (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) i).pairSet i.2)}

variable {X : Finset (C.pi (n + 1) hk).Idx} {i : FinerIdx (S := S.seqDom) (Nat.le_of_succ_le hj)}

/-- The sites of an old `𝐑`-term which is contained in `X` lie in the cubes of `X`. -/
theorem rSites_subset_unionSites (hi : i ∈ S.rIn hj X) : CoreTerm.rSites (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) i ⊆ (C.pi (n + 1) hk).unionSites X := fun x hx => by
  have h1 := i.dom_subset_coarse (hj := hj) (X' := X) ((coarseSet_eq_activityCentre hj i.hat).trans_subset (Finset.mem_filter.1 hi).2) (CoreTerm.mem_rSites.1 hx)
  rw [DomainSeq.ef_cast_eq_emb, gset_eq_toTorus (t.label.step σ S.hLR).toDomainSeq hk] at h1
  exact Scales.emb_mem_toTorus.1 h1

/-- **The sites of an old `𝐑`-term which is contained in `X` lie in `X^♮ ∩ W`.** -/
theorem rSites_subset_termSet (hi : i ∈ S.rIn hj X) (hR : 24 ≤ C.R i.1) (k : ℕ) :
    CoreTerm.rSites (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) i ⊆ S.termSet k X := fun x hx => by
  have hir := (Finset.mem_filter.1 hi).1
  have h1 := ((t.action.mem_rIdx t.label _ _).1 hir).2.1.trans (Nat.lt_succ_iff.1 i.1.2)
  refine Finset.mem_inter.2 ⟨((t.label.step σ S.hLR).mem_boundarySupport).2 (.inl (rSites_subset_unionSites hi hx)), ?_⟩
  rw [Label.step_support σ S.hLR h1]
  exact CoreTerm.rSites_subset_support hir hR hx

/-- **The margin of an old `𝐑`-term lies in the margin of the new term.** -/
theorem rMargin_subset (hi : i ∈ S.rIn hj X) (k : ℕ) :
    extSet S.seqDom (C.toScales.toTorus (CoreTerm.rSites (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) i)) (24 * ((S.seqDom.L : ℝ) ^ S.seqDom.mM * sp S.seqDom.L S.seqDom.k i.1)) ∩
      latSupport S.seqDom (Site.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0 '' (t.label.supportPlus : Set (Site C.size))) ⊆ S.newMargin k X := by
  have hjn : (i.1 : ℕ) ≤ n := Nat.lt_succ_iff.1 i.1.2
  have h1 := ((t.action.mem_rIdx t.label _ _).1 (Finset.mem_filter.1 hi).1).2.1.trans hjn
  rintro p ⟨⟨y, hy, hpy⟩, hp⟩
  refine ⟨⟨y, Scales.toTorus_mono (fun z hz => ((t.label.step σ S.hLR).mem_boundarySupport).2 (.inl (rSites_subset_unionSites hi hz))) hy, hpy.trans ?_⟩, fun x hx => ?_⟩
  · have h2 := S.seqDom.sp_mono (hjn.trans (Nat.le_succ n))
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (by positivity)) (by norm_num)
  · rw [Label.step_supportPlus σ S.hLR h1]
    exact hp x hx

/-- **The old `𝐑`-terms contained in a new term are defined near the arguments of the joined pairs of the new term** (`prop:r-potentials-pairs`), if the terms of the density are defined at the
joined pairs of their scales (`hdef`). -/
theorem isGoodAt_rDomain {R₁ : ℕ} [NeZero R₁] {D₀ : DomainSeq C.toScales C.eM C.eM_le_mT R₁} {hn₀ : n ≤ D₀.toSeqDom.k} (h : t.IsDensityTerm c Dc Sp) (h28 : 28 ≤ C.L) (hM1 : 1 ≤ C.eM)
    (hR : ∀ j ≤ n, 24 ≤ C.R j)
    {hG : G.LieInput} {Q : PairSetting hG D₀.toSeqDom} {ρ : StepRadii} {𝓡 : Set (Root D₀.toSeqDom N)}
    (hdef : ∀ i : FinerIdx (S := D₀.toSeqDom) hn₀, 1 ≤ (i.1 : ℕ) → ∃ r, (t.action.rFam D₀ hn₀ i).IsDefinedOnJoined (hj := (Nat.lt_succ_iff.1 i.1.2).trans hn₀) r Q ρ 𝓡)
    (hle : G.carrier ≤ G.complexified) (hbig : 2 * (C.L ^ n + 2) < SequenceAverages.N0 S.seqDom) (hρ : ρ.IsValid N C.L) {s ts : ℝ} (hts2 : ts ≤ ρ.ρ₂ n) (hs : s < ts) {τ : ℕ → ℝ}
    (hgauge : ∀ (i : FinerIdx (S := S.seqDom) (Nat.le_of_succ_le hj)) (U : Config N (SequenceAverages.N0 S.seqDom)), i ∈ t.action.rIdx t.label (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) →
      (∀ μ x, U μ x ∈ G.carrier) → IsRegularIn hG S.seqDom τ i.1 S.seqDom.Ω
        (extSet S.seqDom (C.toScales.toTorus (CoreTerm.rSites (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) i)) (24 * ((S.seqDom.L : ℝ) ^ S.seqDom.mM * sp S.seqDom.L S.seqDom.k i.1)) ∩
          latSupport S.seqDom (Site.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0 '' (t.label.supportPlus : Set (Site C.size)))) U →
        LayerGauges S.seqDom G Q.Br S.seqDom.Ω i.1 i.dom (fun l => ρ.θ * ρ.ρ₀ l) U)
    {k : ℕ} {P : PairData D₀.toSeqDom N} {F : BaseForms N D₀.toSeqDom} (hP : JoinedToReal G (formedSet Q ρ 𝓡 .large) (P, F)) (hsep : P.IsSeparated) (hPj : P.j = n + 1)
    (hPΩ : ∀ l ≤ n + 1, P.Ω l = S.seqDom.Ω l) (hPX : P.X = C.toScales.toTorus (S.termSet k X)) (hreg : IsRegularIn hG S.seqDom τ P.j P.Ω (S.newMargin k X) P.U)
    {t₀ ν₁ γ₀ : ℝ} {Yt Ys : Set (Tor (ellT S.seqDom.L S.seqDom.mT))} {Rb : Fin (n + 1) → Set (Fin 4 × Site (SequenceAverages.N0 S.seqDom))} {Ωb : ℕ → Finset (Site (SequenceAverages.N0 S.seqDom))}
    {rb : BoundaryRadii} {Sb : ℕ → Set (Fin 4 × Site (SequenceAverages.N0 S.seqDom))} {ad : Set (Site (SequenceAverages.N0 S.seqDom) → (Matrix (Fin N) (Fin N) ℂ)ˣ)} :
    IsGoodAt (S := S.seqDom) (R' := D₀.toSeqDom.R) (hR' := D₀.toSeqDom.one_le_R) (Ω' := D₀.toSeqDom.Ω) (h0 := D₀.toSeqDom.Ω_zero) (h1 := D₀.toSeqDom.Ω_succ) (h2 := D₀.toSeqDom.Ω_top)
      (h3 := D₀.toSeqDom.cubes) (h4 := D₀.toSeqDom.sep) Q (S.rDomain (hj := hj) hG X Q.βd s) (S.termSites k X) S.labelSites Rb Yt Ys t₀ ν₁ γ₀ Ωb rb Sb ad P F := by
  have hU : ∀ μ x, P.U μ x ∈ G.carrier := (ExplicitConditions.of_setDomains (S := S.seqDom) (R' := D₀.toSeqDom.R) (hR' := D₀.toSeqDom.one_le_R) (Ω' := D₀.toSeqDom.Ω) (h0 := D₀.toSeqDom.Ω_zero) (h1 := D₀.toSeqDom.Ω_succ)
      (h2 := D₀.toSeqDom.Ω_top) (h3 := D₀.toSeqDom.cubes) (h4 := D₀.toSeqDom.sep) hP.mem.2).real_mem
  refine IsGoodAt.forall (S := S.seqDom) (R' := D₀.toSeqDom.R) (hR' := D₀.toSeqDom.one_le_R) (Ω' := D₀.toSeqDom.Ω) (h0 := D₀.toSeqDom.Ω_zero) (h1 := D₀.toSeqDom.Ω_succ) (h2 := D₀.toSeqDom.Ω_top)
      (h3 := D₀.toSeqDom.cubes) (h4 := D₀.toSeqDom.sep) (S.rIn hj X) fun i hi => ?_
  have hir := (Finset.mem_filter.1 hi).1
  have hjn : (i.1 : ℕ) ≤ n := Nat.lt_succ_iff.1 i.1.2
  have hRi := hR i.1 hjn
  obtain ⟨hconn, h1, -⟩ := (t.action.mem_rIdx t.label _ _).1 hir
  obtain ⟨-, -, ho, -⟩ := h.rTerm_facts hir
  obtain ⟨𝔘, r', hB, -⟩ := h.rFam_isBounded (i := i) h1
  have hX' : i.2 ∈ Cubes.domains (FinerIdx.grid (S := S.seqDom) (Nat.le_of_succ_le hj) i.1).num := mem_domains.2 hconn
  have hdomP : i.dom ⊆ P.X := by
    rw [hPX, CoreTerm.dom_eq_toTorus]
    exact Scales.toTorus_mono (rSites_subset_termSet hi hRi k)
  have hΩt : ∀ l ≤ n, S.seqDom.Ω l = C.toScales.toTorus (t.label.Ω l) := fun l hl => congrArg C.toScales.toTorus (Label.step_Ω_of_ne σ S.hLR (Nat.ne_of_lt (Nat.lt_succ_of_le hl)))
  have hg := hgauge i P.U hir hU (hreg.mono (hjn.trans ((Nat.le_succ n).trans hPj.ge)) (fun l hl => (hPΩ l ((hl.trans hjn).trans (Nat.le_succ n))).ge) (rMargin_subset hi k))
  refine isGoodAt_moveRead (S := S.seqDom) (R' := D₀.toSeqDom.R) (hR' := D₀.toSeqDom.one_le_R) (Ω' := D₀.toSeqDom.Ω) (h0 := D₀.toSeqDom.Ω_zero) (h1 := D₀.toSeqDom.Ω_succ) (h2 := D₀.toSeqDom.Ω_top)
      (h3 := D₀.toSeqDom.cubes) (h4 := D₀.toSeqDom.sep) (Ω := S.seqDom.Ω) (j := i.1) ho (fun q hq u hu => hB.gauge_mem i.2 hX' _ hq u hu) (Nat.le_of_succ_le hj) hbig
      ⟨hle, h28, hM1, hρ, hj, hjn, ⟨F, hP⟩, hsep, hPj, S.seqDom.Ω_zero, fun l _ => S.seqDom.Ω_succ l, fun l hl => (hPΩ l ((hl.trans hjn).trans (Nat.le_succ n))).ge,
        hdomP, ⟨hg.box_class, hg.box_top⟩, hts2⟩
      (fun P₁ F₁ hJ e1 e2 e3 => ?_) (fun y hy => ?_) hs
  · obtain ⟨r, hr⟩ := hdef i h1
    obtain ⟨𝔘₀, r₀, hB₀, -⟩ := h.rFam_isBounded (D := D₀) (hn := hn₀) (i := i) h1
    have hl2 : ∀ l < (i.1 : ℕ), l + 1 ≤ n + 1 := fun l hl => Nat.succ_le_succ (hl.le.trans hjn)
    refine hr.mem_pairSet (S := D₀.toSeqDom) (i := i) h28 hρ hB₀ hX' (Ω := S.seqDom.Ω) S.seqDom.Ω_zero (fun l hl y hy z hz => ?_) (fun p hp z hz => ?_) P₁ F₁ hJ e1 e2 e3
    · exact (hPΩ l ((Nat.le_succ l).trans (hl2 l hl))).le (hsep.sep l ((hl2 l hl).trans hPj.ge) y ((hPΩ (l + 1) (hl2 l hl)).ge hy) z hz)
    exact (hΩt i.1 hjn).ge (CoreTerm.mem_Ω_of_dist_le_dom hir hRi hp hz)
  · obtain ⟨y, rfl⟩ := exists_cast_eq (t.label.step σ S.hLR).toDomainSeq y
    obtain ⟨k1, k2⟩ := Finset.mem_inter.1 (rSites_subset_termSet hi hRi k (CoreTerm.mem_rSites.2 hy))
    exact Finset.mem_inter.2 ⟨Finset.mem_image_of_mem _ k1, Finset.mem_image_of_mem _ k2⟩

end HistoryTests.BoundaryChangeStep

end CoreLean.WilsonLoop

end
