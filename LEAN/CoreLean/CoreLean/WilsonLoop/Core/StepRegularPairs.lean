module

public import CoreLean.WilsonLoop.Core.StepTermZones
public import CoreLean.WilsonLoop.Core.StepArgPairSpace
public import CoreLean.WilsonLoop.Core.StepClassRead
public import CoreLean.WilsonLoop.Core.StepSet
public import CoreLean.WilsonLoop.Core.StepWalkSupports
public import CoreLean.WilsonLoop.Core.DensityRTermsDomain
public import CoreLean.WilsonLoop.Core.DensityMargin
public import CoreLean.AA2b

@[expose] public section

/-!
# The arguments of a step in the spaces of the regular terms

Core (`BALABAN_CORE.tex`), `eq:new-boundary-term` and the proof of `thm:step-density`: the new regular term of a domain `X ⊆ Λ_{n+1}` is subtracted from `P(X)`; it is defined at the pairs of
the space `𝔓_{n+1}(X)`. The arguments of the new boundary term, restricted to `X`, lie in this space, since the bounds of a step hold on the cubes of `π_n` which touch `X`.

* `HistoryTests.BoundaryChangeStep.extSet_subset_fieldZone`: the points near a set of sites of the support lie in the zone of the bounds of the gauge field.
* `HistoryTests.BoundaryChangeStep.exists_restrict_mem_regular`: **the restrictions of the arguments of a step to `X` lie in the space of the regular terms.**
* `HistoryTests.BoundaryChangeStep.exists_restrict_mem_class`: they lie with a neighbourhood in the class of the second family.
-/

open Set Filter

open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedUnit Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage WalkLocal PairConcrete WalkFamilies WalkBridge RetainedSmallField SequenceOperators BlockFormDirichlet BlockFormDirichlet.LayerBump
open Cubes CubeGrid Blocks

variable {N : ℕ} [NeZero N]

namespace HistoryTests.BoundaryChangeStep

/-- **The points near a set of sites of the support of the term lie in the zone of the bounds of the gauge field**: the points within a distance `d < Ma_n` of a set `A ⊆ X^♮` in `Ω_{n+1}`. -/
theorem extSet_subset_fieldZone {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {H : HistoryTests C G} {n : ℕ} {hk : n < C.k} {eM₁ R₂ : ℕ} {ℓ : Label C n} {σ : ℓ.StepChoice hk}
    {S : H.BoundaryChangeStep eM₁ R₂ σ} {k : ℕ} {X : Finset (C.pi (n + 1) hk).Idx} {A : Finset (Site C.size)} (hL : 21 ≤ C.L)
    (hA : A ⊆ (ℓ.step σ S.hLR).boundarySupport (n + 1) hk 0 k X) (hΩ : A ⊆ (ℓ.step σ S.hLR).Ω (n + 1)) {d : ℝ} (hd : d < gridSide S.seqDom (S.seqDom.L ^ S.seqDom.mM) n) :
    extSet S.seqDom (C.toTorus A) d ⊆ S.fieldZone k X := by
  have hs := gridSide_pos S.seqDom S.seqDom.mM n
  have hmT : S.seqDom.mM + n ≤ S.seqDom.mT + S.seqDom.k := Nat.add_le_add S.seqDom.mM_le hk.le
  have hell := ellT_eq_gridSide S.seqDom hmT
  have hM0 : 0 < 2 * S.seqDom.L ^ (S.seqDom.mT + S.seqDom.k - (S.seqDom.mM + n)) := Nat.mul_pos two_pos (pow_pos S.seqDom.Lpos _)
  have hcu : IsCubeUnion S.seqDom (gridSide S.seqDom (S.seqDom.L ^ S.seqDom.mM) n) (S.boundZone k X) := isCubeUnion_readZone (S := S.seqDom) hk.le _
  have hsub : C.toTorus A ⊆ S.boundZone k X := toTorus_subset_readZone (D := (ℓ.step σ S.hLR).toDomainSeq) hk.le fun x hx => Finset.mem_coe.2 (mem_termSites.2 (by
    rw [Site.cast_cast_symm]
    exact hA hx))
  rintro z ⟨p, hp, hzp⟩
  have h1 : z ∈ tilde S.seqDom (gridSide S.seqDom (S.seqDom.L ^ S.seqDom.mM) n) (S.boundZone k X) := mem_tilde_of_near S.seqDom hs hM0 hell hcu (hsub hp) (hzp.trans_lt hd)
  refine ⟨h1, fun x' hx' => ?_⟩
  obtain ⟨y, rfl⟩ := exists_cast_eq (ℓ.step σ S.hLR).toDomainSeq x'
  have h20 : dist p z ≤ 20 * ((S.seqDom.L : ℝ) ^ S.seqDom.mM * sp S.seqDom.L S.seqDom.k n) := by
    unfold gridSide at hs hd
    push_cast at hs hd
    rw [dist_comm]
    linarith only [hzp, hd, hs]
  obtain ⟨x, hx, w, hdw, hB⟩ := CoreTerm.exists_dinf_le_of_dist (D := (ℓ.step σ S.hLR).toDomainSeq) (j := n) hp h20
  have hy : y = w := by
    have h1 := hB {w} (Finset.mem_singleton_self w)
    rw [← hx', DomainSeq.ef_cast_eq_emb] at h1
    exact Finset.mem_singleton.1 (Scales.emb_mem_toTorus.1 h1)
  rw [hy]
  refine ⟨w, Finset.mem_coe.2 ?_, rfl⟩
  have hdw' : dinf w x ≤ 21 * (C.M * C.L ^ n) := (Blocks.dinf_comm w x).trans_le hdw
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · subst h0
    refine (ℓ.step σ S.hLR).mem_support_of_dinf_le le_rfl (hΩ hx) (hdw'.trans ?_)
    rw [pow_zero, mul_one, mul_comm]
    exact Nat.mul_le_mul_left _ hL
  · refine (ℓ.step σ S.hLR).Ω_one_subset_support (Nat.succ_pos n) ((ℓ.step σ S.hLR).toDomainSeq.Ω_anti h0 ((ℓ.step σ S.hLR).mem_Ω_of_dinf_le le_rfl (hΩ hx) (hdw'.trans ?_)))
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by norm_num))

/-- The margin of the bounds about a domain of the scale `n + 1` is smaller than the cubes of the scale `n`. -/
theorem margin_lt_gridSide {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {H : HistoryTests C G} {n : ℕ} {hk : n < C.k} {eM₁ R₂ : ℕ} {ℓ : Label C n} {σ : ℓ.StepChoice hk}
    (S : H.BoundaryChangeStep eM₁ R₂ σ) {R₁ m₁ : ℕ} (hR₁ : C.L * (R₁ * C.L ^ m₁) < C.L ^ C.eM) :
    ((R₁ * S.seqDom.L ^ m₁ : ℕ) : ℝ) * sp S.seqDom.L S.seqDom.k (n + 1) < gridSide S.seqDom (S.seqDom.L ^ S.seqDom.mM) n := by
  have e : ((R₁ * S.seqDom.L ^ m₁ : ℕ) : ℝ) * sp S.seqDom.L S.seqDom.k (n + 1) = ((C.L * (R₁ * C.L ^ m₁) : ℕ) : ℝ) * sp S.seqDom.L S.seqDom.k n := by
    change ((R₁ * C.L ^ m₁ : ℕ) : ℝ) * ((C.L : ℝ) ^ (n + 1) * eta C.L C.k) = ((C.L * (R₁ * C.L ^ m₁) : ℕ) : ℝ) * ((C.L : ℝ) ^ n * eta C.L C.k)
    push_cast
    ring
  rw [e]
  exact mul_lt_mul_of_pos_right (Nat.cast_lt.2 hR₁) (Lattices.sp_pos S.seqDom.Lpos _)

/-- **The restrictions of the arguments of a step to a domain `X ⊆ Λ_{n+1}` lie in the space of the regular terms** (Core, the proof of `thm:step-density`). -/
theorem exists_restrict_mem_regular {G : GaugeGroup N} [CompactSpace G.carrier] {hG : G.LieInput} (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) {R₀ : SeqDom}
    (hR₀ : 28 ≤ R₀.L) {P₀ : DerivedConstants hG R₀.L} (hP₀ : P₀.Good) {m₁ R₁ : ℕ} (hSize : 2 ≤ R₁ * R₀.L ^ m₁) (hBox : RetainedBoxGaugeTheorem hG R₀.L m₁ R₁) {h : ℕ} (hLh : R₀.L = 2 * h + 1) (hh : 1 ≤ h)
    (hpg : PairGridGood G hG hGc hconn h hh P₀) :
    ∃ c₅ cdl Crm cα : ℝ, 0 < c₅ ∧ 0 < cdl ∧ 0 < Crm ∧ 0 < cα ∧
      ∀ {C : CubeSystem} (P : PairSpaceParams N C G) {H : HistoryTests C G} {n : ℕ} {hk : n < C.k} {eM₁ R₂ : ℕ} {ℓ : Label C n} {σ : ℓ.StepChoice hk} {S : H.BoundaryChangeStep eM₁ R₂ σ},
      C.L = R₀.L → P.setting.pair.P.SameNumbers P₀ →
      P.setting.pair.P.ϱ ≤ P.setting.pair.layer.ϱb → 2 * (27 + C.L) * C.L ^ P.setting.pair.mc ≤ C.L ^ C.eM → m₁ ≤ C.eM → C.L * (R₁ * C.L ^ m₁) < C.L ^ C.eM →
      4 * (C.L ^ (n + 1) + 2) < SequenceAverages.N0 S.seqDom →
      ∀ {t n' γ₀ : ℝ}, 0 < t → 0 < n' → 0 ≤ γ₀ → 20 * (C.L : ℝ) ^ 4 * (C.L : ℝ) ^ C.eM * t ≤ c₅ → (C.L : ℝ) ^ C.eM * (t + n') ≤ cdl → Real.sqrt N * t ≤ 1 / 512 →
      n' ≤ 1 / 512 → ∀ {α₀ α₁ γ₀' rG : ℝ}, Crm * (t + n') ≤ α₀ → n' ≤ α₁ → γ₀ ≤ γ₀' → (C.L : ℝ) ^ 2 * α₀ ≤ cα → (C.L : ℝ) * α₁ ≤ cα → G.IsLogRadius rG →
        Real.exp (20 * C.L * C.M * P.Br * α₀) - 1 ≤ rG →
      ∀ {k : ℕ} {X : Finset (C.pi (n + 1) hk).Idx} (hXY : (C.pi (n + 1) hk).unionSites X ⊆ (ℓ.step σ S.hLR).boundarySupport (n + 1) hk 0 k X),
        (C.pi (n + 1) hk).unionSites X ⊆ (ℓ.step σ S.hLR).Λ (n + 1) →
      ∀ {Pa : Type*} {θ g φ₁ φ₂ : ℝ} {Bo : Fin (n + 1) → Set (Fin 4 × Site (SequenceAverages.N0 S.seqDom))} {δ : Fin (n + 1) → ℝ} {i : Fin (n + 1)}
        {Nb : Set (Fin 4 × Site (SequenceAverages.N0 S.seqDom))} {𝒬 : Set (PairOn N (S.termSites k X))}
        {𝒟 : ScaleForms N (SequenceAverages.N0 S.seqDom) → Pa → Set (RepArgs N (SequenceAverages.N0 S.seqDom) (n + 1))} {F : ScaleForms N (SequenceAverages.N0 S.seqDom)} {p : Pa}
        {s : BdArgs N C.size (n + 1) ((ℓ.step σ S.hLR).boundarySupport (n + 1) hk 0 k X)},
        BdArgs.cast (ℓ.step σ S.hLR).toDomainSeq.size_eq_N0 (rfl : S.termSites k X = _) s ∈
          stepSet hG S.seqDom S.labelSites (S.fieldZone k X) (S.formZone k X) P.setting.pair.βd t n' γ₀ θ Bo δ g φ₁ φ₂ i Nb 𝒬 𝒟 F p →
        s.1.restrict hXY ∈ WilsonLoop.pairSpace P (n + 1) ((C.pi (n + 1) hk).unionSites X) α₀ α₁ γ₀' := by
  obtain ⟨c₅, cdl, Crm, cα, h1, h2, h3, h7, K⟩ := exists_restrict_mem_pairSpace hGc hconn hR₀ hP₀ hSize hBox hLh hh hpg
  refine ⟨c₅, cdl, Crm, cα, h1, h2, h3, h7, ?_⟩
  intro C P H n hk eM₁ R₂ ℓ σ S hL hPn hϱ hmc hm₁ hR₁ hN0 t n' γ₀ ht hn hγ e1 e2 e3 e4 α₀ α₁ γ₀' rG a1 a2 a3 a4 a5 hrG a6 k X hXY hXΛ Pa θ g φ₁ φ₂ Bo δ i Nb 𝒬 𝒟 F p s hs
  have hXΩ := hXΛ.trans ((ℓ.step σ S.hLR).Λ_subset_Ω (n + 1))
  have hXW := hXΩ.trans (((ℓ.step σ S.hLR).toDomainSeq.Ω_anti (Nat.succ_pos n)).trans ((ℓ.step σ S.hLR).Ω_one_subset_support (Nat.succ_pos n)))
  have hL21 : 21 ≤ C.L := by rw [hL]; exact (by norm_num : 21 ≤ 28).trans hR₀
  exact K P (ℓ.step σ S.hLR).toDomainSeq hL hPn hϱ le_rfl hmc hm₁ hR₁.le (j := n + 1) hk
    (fun l hl => (congrArg C.toTorus ((ℓ.step σ S.hLR).Ω_of_lt l hl)).trans C.toScales.toTorus_empty) hN0 hXY rfl (Scales.toTorus_mono hXΩ) (Finset.image_subset_image hXW)
    (extSet_subset_fieldZone hL21 hXY hXΩ (S.margin_lt_gridSide hR₁)) ((Scales.toTorus_mono (Finset.subset_inter hXY hXW)).trans toTorus_termSet_subset) ht hn hγ e1 e2 e3 e4 a1 a2 a3 a4 a5 hrG a6
    (stepSet_subset_stepDat hs)

/-- **The restrictions of the arguments of a step to a domain `X ⊆ Λ_{n+1}` lie with a neighbourhood in the class of the second family** (Core, the proof of `thm:step-density`). The class is
given by a condition `𝒪`, which holds at the arguments, and by a representative in the space of the scale `n + 1` of the reference sequence. -/
theorem exists_restrict_mem_class {G : GaugeGroup N} [CompactSpace G.carrier] {hG : G.LieInput} (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) {R₀ : SeqDom}
    (hR₀ : 28 ≤ R₀.L) {P₀ : DerivedConstants hG R₀.L} (hP₀ : P₀.Good) {m₁ R₁ : ℕ} (hSize : 2 ≤ R₁ * R₀.L ^ m₁) (hBox : RetainedBoxGaugeTheorem hG R₀.L m₁ R₁) :
    ∃ c₅ cdl Crm cα : ℝ, 0 < c₅ ∧ 0 < cdl ∧ 0 < Crm ∧ 0 < cα ∧
      ∀ {C : CubeSystem} {Rr : ℕ} [NeZero Rr] (D₀ : DomainSeq C.toScales C.eM C.eM_le_mT Rr) (Q : PairSetting hG D₀.toSeqDom) {H : HistoryTests C G} {n : ℕ} {hk : n < C.k} {eM₁ R₂ : ℕ} {ℓ : Label C n}
        {σ : ℓ.StepChoice hk} {S : H.BoundaryChangeStep eM₁ R₂ σ},
      C.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb → 2 * (27 + C.L) * C.L ^ Q.mc ≤ C.L ^ C.eM → m₁ ≤ C.eM → C.L * (R₁ * C.L ^ m₁) < C.L ^ C.eM →
      4 * (C.L ^ (n + 1) + 2) < SequenceAverages.N0 S.seqDom →
      ∀ {t n' γ₀ : ℝ}, 0 < t → 0 < n' → 0 ≤ γ₀ → 20 * (C.L : ℝ) ^ 4 * (C.L : ℝ) ^ C.eM * t ≤ c₅ → (C.L : ℝ) ^ C.eM * (t + n') ≤ cdl → Real.sqrt N * t ≤ 1 / 512 →
      n' ≤ 1 / 1024 → ∀ {α₀ α₁ γ₀' : ℝ}, 0 ≤ α₀ → 0 < α₁ → Crm * (t + n') ≤ α₀ → n' ≤ α₁ → γ₀ ≤ γ₀' → (C.L : ℝ) ^ 2 * α₀ ≤ cα → (C.L : ℝ) * α₁ ≤ cα →
      ∀ {k : ℕ} {X : Finset (C.pi (n + 1) hk).Idx} (hXY : (C.pi (n + 1) hk).unionSites X ⊆ (ℓ.step σ S.hLR).boundarySupport (n + 1) hk 0 k X),
        (C.pi (n + 1) hk).unionSites X ⊆ (ℓ.step σ S.hLR).Λ (n + 1) →
      ∀ {𝒪 𝔒 : RealPairSets D₀.toSeqDom N}, IsPairClass G 𝒪 →
        (∀ p ∈ 𝒪 (C.toTorus ((C.pi (n + 1) hk).unionSites X)), (∃ A', PairSpaceRep Q (n + 1) (C.toTorus ((C.pi (n + 1) hk).unionSites X)) α₀ α₁ γ₀' p.1 p.2 A') →
          p ∈ 𝔒 (C.toTorus ((C.pi (n + 1) hk).unionSites X))) →
      ∀ {Pa : Type*} {θ g φ₁ φ₂ : ℝ} {Bo : Fin (n + 1) → Set (Fin 4 × Site (SequenceAverages.N0 S.seqDom))} {δ : Fin (n + 1) → ℝ} {i : Fin (n + 1)}
        {Nb : Set (Fin 4 × Site (SequenceAverages.N0 S.seqDom))} {𝒬 : Set (PairOn N (S.termSites k X))}
        {𝒟 : ScaleForms N (SequenceAverages.N0 S.seqDom) → Pa → Set (RepArgs N (SequenceAverages.N0 S.seqDom) (n + 1))} {F : ScaleForms N (SequenceAverages.N0 S.seqDom)} {p : Pa},
        𝒟 F p ⊆ RepArgs.classRead (S := S.seqDom) G 𝒪 (C.toTorus ((C.pi (n + 1) hk).unionSites X)) →
      ∀ {s : BdArgs N C.size (n + 1) ((ℓ.step σ S.hLR).boundarySupport (n + 1) hk 0 k X)},
        BdArgs.cast (ℓ.step σ S.hLR).toDomainSeq.size_eq_N0 (rfl : S.termSites k X = _) s ∈
          stepSet hG S.seqDom S.labelSites (S.fieldZone k X) (S.formZone k X) Q.βd t n' γ₀ θ Bo δ g φ₁ φ₂ i Nb 𝒬 𝒟 F p →
        s.1.restrict hXY ∈ innerPairs G (torusOver D₀ hk 𝔒) X := by
  obtain ⟨c₅, cdl, Crm, cα, h1, h2, h3, h7, K⟩ := exists_restrict_mem_innerPairs (hG := hG) hGc hconn hR₀ hP₀ hSize hBox
  refine ⟨c₅, cdl, Crm, cα, h1, h2, h3, h7, ?_⟩
  intro C Rr _ D₀ Q H n hk eM₁ R₂ ℓ σ S hL hPn hϱ hmc hm₁ hR₁ hN0 t n' γ₀ ht hn hγ e1 e2 e3 e4 α₀ α₁ γ₀' p0 p1 a1 a2 a3 a4 a5 k X hXY hXΛ 𝒪 𝔒 h𝒪 h𝔒 Pa θ g φ₁ φ₂ Bo δ i Nb 𝒬 𝒟 F p h𝒟 s hs
  have hXΩ := hXΛ.trans ((ℓ.step σ S.hLR).Λ_subset_Ω (n + 1))
  have hXW := hXΩ.trans (((ℓ.step σ S.hLR).toDomainSeq.Ω_anti (Nat.succ_pos n)).trans ((ℓ.step σ S.hLR).Ω_one_subset_support (Nat.succ_pos n)))
  have hL21 : 21 ≤ C.L := by rw [hL]; exact (by norm_num : 21 ≤ 28).trans hR₀
  exact K D₀ (ℓ.step σ S.hLR).toDomainSeq Q hL hPn hϱ le_rfl hmc hm₁ hR₁.le (j := n + 1) hk
    (fun l hl => (congrArg C.toTorus ((ℓ.step σ S.hLR).Ω_of_lt l hl)).trans C.toScales.toTorus_empty) hN0 hXY rfl (Scales.toTorus_mono hXΩ) (Finset.image_subset_image hXW)
    (extSet_subset_fieldZone hL21 hXY hXΩ (S.margin_lt_gridSide hR₁)) ((Scales.toTorus_mono (Finset.subset_inter hXY hXW)).trans toTorus_termSet_subset) ht hn hγ e1 e2 e3 e4 p0 p1 a1 a2 a3 a4 a5
    h𝒪 h𝔒 h𝒟 hs.2

end HistoryTests.BoundaryChangeStep

end CoreLean.WilsonLoop

end
