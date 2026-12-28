module

public import CoreLean.WilsonLoop.Core.StepWalkSupports
public import CoreLean.WilsonLoop.Core.StepSplitSets
public import CoreLean.PairTerms6

@[expose] public section

/-!
# The boxes of the coarse bonds and the cubes of the determinant lie in the two supports

Core, `def:component-weight`(iii) and the proof of `thm:step-density`. The terms `𝖹(X)` read the gauge field in the boxes of the bonds `c` of `𝖼(Ω_{n+1})` with `X_c = X`, and the
terms `𝖤^d(X)` in the cubes of `X` which the walks meet. Both sets lie in the support `X^♮` of the new boundary term and in the support `W` of the label.

* `Label.mem_support_of_dist_le`: the sites within `3a_{n+1}` of `Ω_{n+1}` lie in `W`.
* `HistoryTests.BoundaryChangeStep.jacBox_spec`: the box of a bond `c` with `X_c = X` lies in `X^♮ ∩ W`.
* `HistoryTests.BoundaryChangeStep.gset_inter_walkZone_spec`: the sites of `X` in the zone of the walks lie in `X^♮ ∩ W`.
* `StepRep.eventually_tailDom`: the splittings near a representative with the bounds of a step lie in the sets of the potentials of the tail.
-/

open Finset
open scoped Classical Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Lattices Blocks SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages RetainedGauge RetainedUnit
  RetainedVariational RetainedSmallField GaugeGroup GaugeGroup.LieSpace WalkFamilies Cubes CubeGrid DomainSeq PairConcrete
open WalkFamilies.ActStep GridMaps

/-- **The sites within `3a_{n+1}` of `Ω_{n+1}` lie in the support of the label**: for `n ≥ 1` they lie in `Ω_n`, and for `n = 0` they lie within `Ma₁` of `Ω₁`. -/
theorem Label.mem_support_of_dist_le {C : CubeSystem} {ord : ℕ} (ℓ' : Label C ord) (h : 1 ≤ ord) {n : ℕ} (hn : n < C.k) (hM3 : 3 ≤ C.L ^ C.eM)
    (hRM : 4 * C.L ≤ ℓ'.toDomainSeq.toSeqDom.R * C.L ^ C.eM) {v : Tor (ellT C.L C.mT)} (hv : v ∈ ℓ'.toDomainSeq.toSeqDom.Ω (n + 1))
    {x : Site (SequenceAverages.N0 ℓ'.toDomainSeq.toSeqDom)} (hx : dist (ℓ'.toDomainSeq.toSeqDom.ef x) v ≤ 3 * (C.L * sp C.L C.k n)) :
    x.cast ℓ'.toDomainSeq.size_eq_N0.symm ∈ ℓ'.support := by
  have hsp : 0 < sp C.L C.k n := Lattices.sp_pos C.L_pos n
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · subst h0
    have h1 : dist (ℓ'.toDomainSeq.toSeqDom.ef x) v ≤ ((C.L ^ C.eM : ℕ) : ℝ) * sp C.L C.k 1 := by
      refine hx.trans ((congrArg (3 * ·) (sp_succ C.L C.k 0)).symm.trans_le ?_)
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hM3) (Lattices.sp_pos C.L_pos 1).le
    obtain ⟨z, hz, hzx⟩ := DomainSeq.Support.near_one (D := ℓ'.toDomainSeq) (W := ℓ'.support) (fun _ _ hy hxy => ℓ'.mem_support_of_dinf_le h hy hxy) x v hv h1
    rw [← hzx, Site.cast_cast_symm]
    exact hz
  · refine ℓ'.Ω_one_subset_support h (ℓ'.toDomainSeq.Ω_anti h0 ((ℓ'.toDomainSeq.ef_mem_toSeqDom_Ω).1 ?_))
    by_contra hxn
    have h1 := ℓ'.toDomainSeq.toSeqDom.sep n h0 hn ⟨_, hxn⟩ ⟨_, hv⟩
    have h2 := setDist_le (A := (ℓ'.toDomainSeq.toSeqDom.Ω n)ᶜ) hxn hv
    have h3 : (4 * C.L : ℝ) * sp C.L C.k n ≤ ((ℓ'.toDomainSeq.toSeqDom.R * C.L ^ C.eM : ℕ) : ℝ) * sp C.L C.k n :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hRM) hsp.le
    have h4 : 0 < (C.L : ℝ) * sp C.L C.k n := mul_pos (by exact_mod_cast C.L_pos) hsp
    have h5 := (h1.le.trans h2).trans hx
    have h6 := h3.trans h5
    linarith only [h4, h6]

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {H : HistoryTests C G} {n : ℕ} {hk : n < C.k} {eM₁ R₂ : ℕ}
  {ℓ : Label C n} {σ : ℓ.StepChoice hk} {S : H.BoundaryChangeStep eM₁ R₂ σ} {k : ℕ} {X : Finset (C.pi (n + 1) hk).Idx}

namespace HistoryTests.BoundaryChangeStep

/-- **The box of a bond `c` of `𝖼(Ω_{n+1})` with `X_c = X`** lies in the support `X^♮` of the new boundary term and in the support of the label. -/
theorem jacBox_spec (hj : n + 1 ≤ S.seqDom.k) (hM2 : 2 * C.L ≤ C.L ^ C.eM) (hM3 : 3 ≤ C.L ^ C.eM) (hRM : 4 * C.L ≤ S.seqDom.R * C.L ^ C.eM)
    {c : Bd S.seqDom (n + 1)} (hc : c ∈ cO S.seqDom n) (hX : PairTerms.Xc S.seqDom n (levelPoint S.seqDom (n + 1) c.2) = gset S.seqDom (n + 1) X)
    {x : Site (SequenceAverages.N0 S.seqDom)} (hx : x ∈ jacBox S.seqDom n (cm (hS S.seqDom) S.seqDom.mT S.seqDom.k n c)) :
    x.cast (ℓ.step σ S.hLR).toDomainSeq.size_eq_N0.symm ∈ (ℓ.step σ S.hLR).boundarySupport (n + 1) hk 0 k X ∧
      x.cast (ℓ.step σ S.hLR).toDomainSeq.size_eq_N0.symm ∈ (ℓ.step σ S.hLR).support := by
  have hsp : 0 < sp C.L C.k n := Lattices.sp_pos C.L_pos n
  have h1 : dist (S.seqDom.ef x) (levelPoint S.seqDom (n + 1) c.2) ≤ 2 * C.L * sp C.L C.k n := PairTerms.dist_box_le S.seqDom hk c hx
  refine ⟨((ℓ.step σ S.hLR).mem_boundarySupport).2 (Or.inl (cast_mem_unionSites_of_mem_gset hj (hX.le (PairTerms.Xc_ball n _ _ (h1.trans ?_))))), ?_⟩
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hM2) hsp.le
  · have h2 : 0 ≤ (C.L : ℝ) * sp C.L C.k n := mul_nonneg (Nat.cast_nonneg _) hsp.le
    rcases hc with hc | hc
    · exact (ℓ.step σ S.hLR).mem_support_of_dist_le (Nat.succ_pos n) hk hM3 hRM hc (h1.trans (by linarith only [h2]))
    · refine (ℓ.step σ S.hLR).mem_support_of_dist_le (Nat.succ_pos n) hk hM3 hRM hc ((dist_triangle _ (levelPoint S.seqDom (n + 1) c.2) _).trans
        ((add_le_add h1 ((RetainedUnit.dist_levelPoint_succ S.seqDom hj c.2 c.1).trans_eq (sp_succ C.L C.k n))).trans (by linarith only [h2])))

/-- **The sites of the cubes of `X` in the zone of the walks** lie in the support `X^♮` of the new boundary term and in the support of the label. -/
theorem gset_inter_walkZone_spec {hj : n + 1 ≤ S.seqDom.k} {mw RW : ℕ} {hmw : mw ≤ (oldSeq S.seqDom n).mM} {hC : RetainedBaseCells (oldSeq S.seqDom n) mw}
    {hM : 12 ≤ (walkSeq S.seqDom n mw hmw hC).L ^ (walkSeq S.seqDom n mw hmw hC).mM} {hR : 12 * (walkSeq S.seqDom n mw hmw hC).L ≤ (walkSeq S.seqDom n mw hmw hC).R}
    {hD : GridDirichlet (walkSeq S.seqDom n mw hmw hC) hM hR S.seqDom.collarDomain} (hMw : (24 + 2 * RW) * C.L ^ mw * C.L ≤ C.L ^ C.eM) (hL6 : 6 ≤ C.L)
    {x : Site (SequenceAverages.N0 (walkSeq S.seqDom n mw hmw hC))} (hx : S.seqDom.ef x ∈ gset S.seqDom (n + 1) X) (hz : x ∈ walkZone hD RW) :
    x.cast (ℓ.step σ S.hLR).toDomainSeq.size_eq_N0.symm ∈ (ℓ.step σ S.hLR).boundarySupport (n + 1) hk 0 k X ∧
      x.cast (ℓ.step σ S.hLR).toDomainSeq.size_eq_N0.symm ∈ (ℓ.step σ S.hLR).support :=
  ⟨((ℓ.step σ S.hLR).mem_boundarySupport).2 (Or.inl (cast_mem_unionSites_of_mem_gset hj hx)),
    (ℓ.step σ S.hLR).mem_support_of_dinf_walkZone (Nat.succ_pos n) hk.le hMw hL6 hz
      ((congrArg (fun q => dinf q x) (Site.cast_cast_symm (ℓ.step σ S.hLR).toDomainSeq.size_eq_N0 x)).trans_le ((dinf_self x).trans_le (Nat.zero_le _)))⟩

end HistoryTests.BoundaryChangeStep

section Tail

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : SeqDom} {hG : G.LieInput} {rM : ℝ} {f : ActNums} {n : ℕ} {hj : n + 1 ≤ S.k} {mw : ℕ} {hmw : mw ≤ (oldSeq S n).mM}
  {hC : RetainedBaseCells (oldSeq S n) mw} {γ CD : ℝ} {ΩD : Set (Tor (ellT S.L S.mT))} [Fact (S.IsWide ΩD)] {A : ActStep hG rM f hj hmw hC ΩD γ CD} {j : ℕ}
  {Yt Ys Ysh : Set (Tor (ellT S.L S.mT))} {βd t n' γ₀ θ R' : ℝ} {Bo : Fin j → Set (Fin 4 × Site (SequenceAverages.N0 S))} {δ : Fin j → ℝ} {g ϑ φ₁ φ₂ : ℝ}
  {i : Fin j} {Nb : Set (Fin 4 × Site (SequenceAverages.N0 S))} {F : ScaleForms N (SequenceAverages.N0 S)}
  {𝒟' : Set (RepArgs N (SequenceAverages.N0 S) j)} {x : RepArgs N (SequenceAverages.N0 S) j} {Sc Tc Bw : Set (Bd S n)}

/-- **The splittings near a representative with the bounds of a step lie in the sets of the potentials of the tail.** -/
theorem StepRep.eventually_tailDom (hx : StepRep hG S Yt Ys βd t n' γ₀ θ Bo δ g i 𝒟' F x) (hF : StepOuter G g φ₁ φ₂ i (Bo i) Nb F)
    (hle : G.carrier ≤ G.complexified) (hA : StepAdm Yt Ys βd t n' γ₀ A Ysh R' j) (hR : 1 ≤ R')
    (hBw : ∀ b ∈ Bw, fineRec hmw hC b ∈ Bo i) (hg0 : 0 < g) (hφ : 0 ≤ φ₂) (hδ : 0 ≤ δ i) (hθ : 0 ≤ θ) {Y : Finset A.cubes.Idx}
    (hY : IsReadable S Ysh (CoreLean.WilsonLoop.cubeSet A.cubes Y)) {tO : ℝ} (htO : (1 + θ) * (φ₂ + 5 * (g⁻¹ * δ i)) < tO) :
    ∀ᶠ z in 𝓝 (x.coords hG), (x.ofCoords z).splitArgs A g ϑ Sc Tc Bw i F ∈ A.tailDom Y tO :=
  RepArgs.eventually_tailDom hg0 hx.base hx.forms hx.field_mem (fun b hb => (hx.bonds _ (hBw b hb)).1)
    (((hA x hx.base hx.forms hx.arg).quad hle hx.base hR).mono fun _ hz => hz _ hY)
    fun c _ => (RepArgs.norm_lif_outerFd_le hg0 hφ hδ (fun b hb => (hx.bonds _ (hBw b hb)).1) (by linarith only [hθ]) (fun b hb => (hx.bonds _ (hBw b hb)).2.1)
      (fun b hb => hF.far _ (hBw b hb)) (fun b hb => (hx.bonds _ (hBw b hb)).2.2) c).trans_lt htO

end Tail

end WilsonLoop

end CoreLean
