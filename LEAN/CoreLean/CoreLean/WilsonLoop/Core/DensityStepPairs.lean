module

public import CoreLean.WilsonLoop.Core.DensityStepGood
public import CoreLean.WilsonLoop.Core.StepNewPairs
public import CoreLean.WilsonLoop.Core.NewTermDefined
public import CoreLean.WilsonLoop.Core.JoinedUsers

@[expose] public section

/-!
# The joined pairs lie in the set of the pairs of the new boundary term

Core, `thm:step-density`(iii): the new `𝐑`-term which is subtracted from `P(X)`, and the older `𝐑`-terms which are collected into `X`, are defined at the pairs of the constructions of the scale
`n + 1` on `X^♮ ∩ W`.

* `StepPairRead.exists_restrict`: the restriction of a joined pair to a set in the domains of a finer scale is joined at this scale, if the gauge field has the gauges there.
* `Label.isInterior_of_innerΛ`: a union of cubes in `Λ_j^{∼-1}` is an interior domain of `Ω_j`.
* `HistoryTests.BoundaryChangeStep.mem_newTermPairs_of_joined`: the theorem.
-/

open Set Filter

open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedUnit Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage WalkLocal PairConcrete WalkFamilies WalkBridge RetainedSmallField SequenceOperators BlockFormDirichlet BlockFormDirichlet.LayerBump
open Cubes CubeGrid Blocks

section Finer

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : SeqDom} {hG : G.LieInput} {Q : PairSetting hG S} {ρ : StepRadii} {𝓡 : Set (Root S N)} {P : PairData S N} {n j : ℕ}
  {Ω : ℕ → Set (Tor (ellT S.L S.mT))} {Y : Set (Tor (ellT S.L S.mT))} {ts : ℝ}

/-- **The restriction of a joined pair to a set at a finer scale** is joined at this scale: the case of the zero form of the moved pairs. -/
theorem StepPairRead.exists_restrict (h : StepPairRead Q ρ 𝓡 P n j Ω Y ts) (ht : 0 < ts) : ∃ F, JoinedToReal G (formedSet Q ρ 𝓡 .strict) (⟨j, Ω, Y, P.Ub, P.J, P.U⟩, F) := by
  obtain ⟨F, hF⟩ := h.joined (A := 0) (fun _ _ => (G.lieCSubmodule hG).zero_mem) ht (FieldBounds.zero_form S Y n P.U Q.βd)
  have e1 : expMul (aC S) 0 P.Ub = P.Ub := funext fun μ => funext fun x => by
    change expU ((Complex.I * aC S) • (0 : Matrix (Fin N) (Fin N) ℂ)) * P.Ub μ x = P.Ub μ x
    rw [smul_zero, expU_zero, one_mul]
  have e2 : movedSecond S hG P.Ub P.J 0 0 = P.J := funext fun μ => funext fun x => by
    rw [movedSecond_zero, e1, sub_self, add_zero]
  have e : stepPair hG P 0 = (P.Ub, P.J) := Prod.ext e1 e2
  exact ⟨F, by rw [e] at hF; exact hF⟩

end Finer

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem}

omit [NeZero N] [CompactSpace G.carrier] in
/-- **A union of cubes in `Λ_j^{∼-1}` is interior in `Ω_j`**: the points within the distance `20Ma_j` lie in `Ω_j`. -/
theorem Label.isInterior_of_innerΛ {m R₀ : ℕ} [NeZero R₀] (ℓ : Label C m) (D : DomainSeq C.toScales C.eM C.eM_le_mT R₀) {j : ℕ} (hj : j ≤ C.k) (hR : 24 ≤ C.R j) {A : Finset (Site C.size)} (hA : A ⊆ ℓ.innerΛ j hj)
    {p z : Tor (ellT D.toSeqDom.L D.toSeqDom.mT)} (hp : p ∈ C.toScales.toTorus A) (hz : dist p z ≤ 20 * ((D.toSeqDom.L : ℝ) ^ D.toSeqDom.mM * sp D.toSeqDom.L D.toSeqDom.k j)) :
    z ∈ C.toScales.toTorus (ℓ.Ω j) := by
  obtain ⟨x, hx, w, hd, hw⟩ := CoreTerm.exists_dinf_le_of_dist hp hz
  refine hw _ (ℓ.Λ_subset_Ω _ (CubeGrid.unionSites_inner_subset _ (CubeGrid.mem_unionSites_of_mem_shrink (hA hx) (hd.trans ?_))))
  rw [CubeSystem.r_side]
  calc 21 * (C.M * C.L ^ j) ≤ C.R j * (C.M * C.L ^ j) := Nat.mul_le_mul_right _ ((by norm_num : 21 ≤ 24).trans hR)
    _ = C.M * C.R j * C.L ^ j := by ring

variable {H : HistoryTests C G} {n : ℕ} {hk : n < C.k} {eM₁ R₂ : ℕ} {t : CoreTerm C G n} {σ : t.label.StepChoice hk} {S : H.BoundaryChangeStep eM₁ R₂ σ} {hj : n + 1 ≤ S.seqDom.k}
  {c : DensityConstants C G} {Dc : DensityCouplings N C} {Sp : DensitySpaces N C}

namespace HistoryTests.BoundaryChangeStep

/-- **The joined pairs of the new term lie in the set of the pairs at which the subtracted and the collected `𝐑`-terms are defined**, if the `𝐑`-terms of the density and the new `𝐑`-term are defined
at the joined pairs of their scales (`hdefR`, `hnew`). -/
theorem mem_newTermPairs_of_joined {R₁ : ℕ} [NeZero R₁] {D₀ : DomainSeq C.toScales C.eM C.eM_le_mT R₁} {hn₀ : n ≤ D₀.toSeqDom.k} (h : t.IsDensityTerm c Dc Sp) (hj : n + 1 ≤ S.seqDom.k) (h28 : 28 ≤ C.L) (hM1 : 1 ≤ C.eM)
    (hR24 : ∀ j ≤ n + 1, 24 ≤ C.R j) (hle : G.carrier ≤ G.complexified) {hG : G.LieInput} {Q : PairSetting hG D₀.toSeqDom} {ρ : StepRadii} {𝓡 : Set (Root D₀.toSeqDom N)} (hρ : ρ.IsValid N C.L) (hρ₂ : 0 < ρ.ρ₂ n)
    (hRM : 3 * (C.L : ℝ) ≤ ((S.seqDom.R * C.L ^ C.eM : ℕ) : ℝ))
    -- the terms
    (hdefR : ∀ i : FinerIdx (S := D₀.toSeqDom) hn₀, 1 ≤ (i.1 : ℕ) → ∃ r, (t.action.rFam D₀ hn₀ i).IsDefinedOnJoined (hj := (Nat.lt_succ_iff.1 i.1.2).trans hn₀) r Q ρ 𝓡)
    {R : RTermFamily N (C.pi (n + 1) hk)} (hw : R.width = 0) (hnew : ∃ r, (R.castGrid D₀.size_eq_N0 (stepGrid D₀.toSeqDom hk) rfl).IsDefinedOnJoined (hj := hk) r Q ρ 𝓡 .large)
    -- the gauges
    {τ : ℕ → ℝ} (hgaugeA : ∀ j ≤ n, ∀ A ⊆ t.label.support, ∀ U : Config N (SequenceAverages.N0 S.seqDom), (∀ μ x, U μ x ∈ G.carrier) → IsRegularIn hG S.seqDom τ j S.seqDom.Ω
      (extSet S.seqDom (C.toScales.toTorus A) (24 * ((S.seqDom.L : ℝ) ^ S.seqDom.mM * sp S.seqDom.L S.seqDom.k j)) ∩
        latSupport S.seqDom (Site.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0 '' (t.label.supportPlus : Set (Site C.size)))) U →
      LayerGauges S.seqDom G Q.Br S.seqDom.Ω j (C.toScales.toTorus A) (fun l => ρ.θ * ρ.ρ₀ l) U)
    -- the domain
    {X : Finset (C.pi (n + 1) hk).Idx} (hX : Cubes.IsConn X) {k : ℕ} {Λi Y : Finset (Site C.size)} (hΛi : (C.pi (n + 1) hk).unionSites X ⊆ Λi → (C.pi (n + 1) hk).unionSites X ⊆ (t.label.step σ S.hLR).innerΛ (n + 1) hk)
    -- the pair
    {P : PairData D₀.toSeqDom N} {F : BaseForms N D₀.toSeqDom} (hP : JoinedToReal G (formedSet Q ρ 𝓡 .large) (P, F)) (hPj : P.j = n + 1) (hPΩ : ∀ l ≤ n + 1, P.Ω l = S.seqDom.Ω l)
    (hPX : P.X = C.toScales.toTorus (S.termSet k X)) (hreg : IsRegularIn hG S.seqDom τ P.j P.Ω (S.newMargin k X) P.U) :
    pairRestrict Y ((fun μ x => P.Ub μ (x.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0)), fun μ x => P.J μ (x.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0)) ∈
      newTermPairs (Λi := Λi) R (t.label.step σ S.hLR) (c.collection.depth C) (fun i => t.rFamily i) X Y := by
  have hsep := isSeparated_of_seqDom hj hPj hPΩ hRM
  have hXs : (C.pi (n + 1) hk).unionSites X ⊆ (t.label.step σ S.hLR).boundarySupport (n + 1) hk 0 k X := (t.label.step σ S.hLR).enlargeIter_subset_boundarySupport (n + 1) hk 0 k X
  refine ⟨fun hRY hc => ?_, Set.mem_iInter.2 fun i => Set.mem_iInter.2 fun X' hY hX' => ?_⟩
  · -- the new term
    obtain ⟨r, hr⟩ := hnew
    have hs : R.sites X = (C.pi (n + 1) hk).unionSites X := by
      change (C.pi (n + 1) hk).unionSites (Cubes.enlargeIter R.width X) = _
      rw [hw]
      rfl
    have hin := hΛi hc
    have hsub : C.toScales.toTorus (R.sites X) ⊆ P.X := by
      rw [hPX, hs]
      refine Scales.toTorus_mono fun x hx => Finset.mem_inter.2 ⟨hXs hx, ?_⟩
      have h1 : x ∈ (t.label.step σ S.hLR).Ω (n + 1) := (t.label.step σ S.hLR).Λ_subset_Ω _ (CubeGrid.shrinkSites_subset _ _ (hin hx))
      exact (t.label.step σ S.hLR).Ω_one_subset_support (Nat.le_add_left 1 n) ((t.label.step σ S.hLR).toDomainSeq.Ω_anti (Nat.le_add_left 1 n) h1)
    refine RTermFamily.IsDefinedOnJoined.deep D₀ hk hr X hX ⟨P.j, P.Ω, C.toScales.toTorus (R.sites X), P.Ub, P.J, P.U⟩ F (hP.restrict_set (S := D₀.toSeqDom) h28 hρ hsep hsub) (fun p hp z hz => ?_)
      ⟨hsep.zero, hsep.sep⟩ hPj rfl
    have hz' : dist p z ≤ 20 * ((D₀.toSeqDom.L : ℝ) ^ D₀.toSeqDom.mM * sp D₀.toSeqDom.L D₀.toSeqDom.k (n + 1)) := hPj ▸ hz
    have k1 := Label.isInterior_of_innerΛ (t.label.step σ S.hLR) (t.label.step σ S.hLR).toDomainSeq hk (hR24 (n + 1) le_rfl) (hs.subset.trans hin) hp hz'
    have k2 : z ∈ P.Ω (n + 1) := (hPΩ (n + 1) le_rfl).ge k1
    exact Eq.mpr (congrArg (fun l => z ∈ P.Ω l) hPj) k2
  · -- the collected terms
    obtain ⟨hD, hXc, hXΛ, hXX⟩ := hX'
    have hin : (i : ℕ) + 1 ≤ n := i.2
    have hXΛ' : (C.pi (i + 1) (Nat.succ_le_of_lt (i.2.trans hk))).unionSites X' ⊆ t.label.innerΛ (i + 1) (Nat.succ_le_of_lt (i.2.trans hk)) :=
      hXΛ.trans (Label.step_innerΛ_of_ne σ S.hLR (Nat.succ_le_of_lt (i.2.trans hk)) (Nat.ne_of_lt (Nat.lt_succ_of_le hin))).subset
    have hir : (⟨⟨i + 1, Nat.lt_succ_of_le hin⟩, X'⟩ : FinerIdx (S := S.seqDom) (Nat.le_of_succ_le hj)) ∈ t.action.rIdx t.label (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) := by
      refine (t.action.mem_rIdx t.label _ _).2 ⟨mem_domains.1 hXc, Nat.le_add_left 1 i, hXΛ', fun hc => ?_⟩
      have h1 : X' ∈ t.label.collectedDomains c.collection (i + 1) (Nat.succ_le_of_lt (i.2.trans hk)) := (h.collection (i + 1) (Nat.succ_le_of_lt (i.2.trans hk)) (Nat.le_add_left 1 i) hin) ▸ hc
      obtain ⟨h2, -⟩ := h1
      exact absurd (hD.symm.trans_le h2) (Nat.not_succ_le_self n)
    have hRi := hR24 (i + 1) (hin.trans (Nat.le_succ n))
    -- the sites of the term
    have hsd : (t.rFamily i).sites X' ⊆ CoreTerm.rSites (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) ⟨⟨i + 1, Nat.lt_succ_of_le hin⟩, X'⟩ := by
      have h3 : (t.rFamily i).width ≤ 3 := (h.rTerm i).width_eq.elim (fun e => e.trans_le (Nat.zero_le 3)) fun e => e.le
      exact CubeGrid.unionSites_mono (Cubes.enlargeIter_mono_left h3 X')
    have hsW : (t.rFamily i).sites X' ⊆ t.label.support := hsd.trans (CoreTerm.rSites_subset_support hir hRi)
    have hsub : C.toScales.toTorus ((t.rFamily i).sites X') ⊆ P.X := by
      rw [hPX]
      refine Scales.toTorus_mono fun x hx => Finset.mem_inter.2 ⟨hXs (hXX hx), ?_⟩
      rw [Label.step_support σ S.hLR ((Nat.le_add_left 1 i).trans hin)]
      exact hsW hx
    have hU : ∀ μ x, P.U μ x ∈ G.carrier := (ExplicitConditions.of_setDomains (S := S.seqDom) (R' := D₀.toSeqDom.R) (hR' := D₀.toSeqDom.one_le_R) (Ω' := D₀.toSeqDom.Ω) (h0 := D₀.toSeqDom.Ω_zero) (h1 := D₀.toSeqDom.Ω_succ)
      (h2 := D₀.toSeqDom.Ω_top) (h3 := D₀.toSeqDom.cubes) (h4 := D₀.toSeqDom.sep) (hP.large hρ hsep).mem.2).real_mem
    have hle' : (i : ℕ) + 1 ≤ n + 1 := hin.trans (Nat.le_succ n)
    have hg := hgaugeA (i + 1) hin _ hsW P.U hU (hreg.mono (hle'.trans hPj.ge) (fun l hl => (hPΩ l (hl.trans hle')).ge) fun p hp => by
      obtain ⟨⟨y, hy, hpy⟩, hp'⟩ := hp
      refine ⟨⟨y, Scales.toTorus_mono (hXX.trans hXs) hy, hpy.trans ?_⟩, fun x hx => ?_⟩
      · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (S.seqDom.sp_mono hle') (by positivity)) (by norm_num)
      · rw [Label.step_supportPlus σ S.hLR ((Nat.le_add_left 1 i).trans hin)]
        exact hp' x hx)
    obtain ⟨F', hF'⟩ := StepPairRead.exists_restrict (S := D₀.toSeqDom) (Q := Q) (ρ := ρ) (𝓡 := 𝓡) (P := P) (n := n) (j := i + 1) (Ω := S.seqDom.Ω) (Y := C.toScales.toTorus ((t.rFamily i).sites X')) (ts := ρ.ρ₂ n)
      ⟨hle, h28, hM1, hρ, hj, hin, ⟨F, hP.large hρ hsep⟩, hsep, hPj, S.seqDom.Ω_zero, fun l _ => S.seqDom.Ω_succ l, fun l hl => (hPΩ l (hl.trans hle')).ge, hsub, ⟨hg.box_class, hg.box_top⟩, le_rfl⟩ hρ₂
    obtain ⟨r, hr⟩ := hdefR ⟨⟨i + 1, Nat.lt_succ_of_le hin⟩, X'⟩ (Nat.le_add_left 1 i)
    have hΩt : ∀ l ≤ n, S.seqDom.Ω l = C.toScales.toTorus (t.label.Ω l) := fun l hl => congrArg C.toScales.toTorus (Label.step_Ω_of_ne σ S.hLR (Nat.ne_of_lt (Nat.lt_succ_of_le hl)))
    refine RTermFamily.IsDefinedOnJoined.deep D₀ (m := i) (Nat.succ_le_of_lt (i.2.trans hk)) hr X' (mem_domains.1 hXc) ⟨i + 1, S.seqDom.Ω, C.toScales.toTorus ((t.rFamily i).sites X'), P.Ub, P.J, P.U⟩ F' hF'
      (fun p hp z hz => ?_) ⟨S.seqDom.Ω_zero, fun l hl y hy z hz => ?_⟩ rfl rfl
    · refine (hΩt (i + 1) hin).ge (CoreTerm.mem_Ω_of_dist_le_dom hir hRi ?_ hz)
      rw [CoreTerm.dom_eq_toTorus]
      exact Scales.toTorus_mono hsd hp
    · have hl2 : l + 1 ≤ n + 1 := (Nat.succ_le_of_lt hl).trans hle'
      exact (hPΩ l ((Nat.le_succ l).trans hl2)).le (hsep.sep l (hl2.trans hPj.ge) y ((hPΩ (l + 1) hl2).ge hy) z hz)

end HistoryTests.BoundaryChangeStep

end CoreLean.WilsonLoop

end
