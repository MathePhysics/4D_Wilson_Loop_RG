module

public import CoreLean.WilsonLoop.Core.LabelSourceProfile
public import CoreLean.WilsonLoop.Core.OperationSources

/-!
# The numbers of the sources on the reading set

Core, the proof of `prop:membership-moves` with `eq:excess-room`: the source of the second link of an operation with small couplings, in the unit of the layer of the label.

* `IsPieceGeometry.outerSecondSeqDomain`, `IsPieceGeometry.outerReadingUnits`: on the reading set the refinement has the layers of the label, and the sequence of the second link those of the old sequence.
* `forSmall_boxes`: lower bound of the numbers `R_i`.
* `forSmall_sourceNumbers`: a bound of the source near a site which is small in the unit of the label.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Label Cubes Blocks Lattices SeqDom SequenceAverages PairConcrete ParamExp

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

namespace Label.TermPieceChain

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {A : TermPieceChain ℓ G P 𝒳}

/-- The localised sequence of the second link contains the domains of the old sequence at every site of the reading set (Core, `eq:third-sequence`, `def:chain-pair`(iv)). -/
theorem IsPieceGeometry.outerSecondSeqDomain (hg : A.IsPieceGeometry) {Y₂ : Finset (Site C.size)} (hY : A.Y₁ ⊆ Y₂) {x : Site C.size} (hx : x ∈ A.outerReadingSet) {i : ℕ} (hi : i ≤ n)
    (hxi : x ∈ ℓ.chainOldΩ P.toOperationParams 𝒳 i) : x ∈ (A.h𝒳.outerSeqOn A.𝔫.toBoundaryParams A.hL Y₂).Ω i := by
  obtain ⟨b, hb⟩ : ∃ b, b = A.𝔫.toBoundaryParams := ⟨_, rfl⟩
  have hL : 11 ≤ C.L := le_trans (by decide : 11 ≤ 28) A.hL
  have hp : 1 ≤ C.L ^ n := Nat.one_le_pow _ _ C.L_pos
  have hY' : x ∈ minimalDomain C.toScales b.eMc b.M₁ Y₂ i :=
    CubeSystem.mem_minimalDomain_of_le_dinf (C := C) (n := n) (eMc := b.eMc) (M₁ := b.M₁) (Y' := Y₂) (x := x) (y := x) (m := i)
      hL b.M₁_le b.eMc_add_two_le ℓ.ord_le (fun z hz ↦ hb ▸ hg.outerReadingMargin hx z fun h ↦ hz (hY h)) (by rw [dinf_self]; omega) hi
  rw [← hb]
  change x ∈ cutΩ C.toScales b.eMc b.M₁ (ℓ.chainOldΩ P.toOperationParams 𝒳) (ℓ.chainOuterRegion P.toOperationParams 𝒳) ∅ (P.oldOrder n) i ∩ minimalΩ C.toScales b.eMc b.M₁ Y₂ n i
  rw [minimalΩ_of_le (S := C.toScales) (eMc := b.eMc) (M₁ := b.M₁) (X := Y₂) hi]
  refine mem_inter.2 ⟨?_, hY'⟩
  unfold cutΩ
  split_ifs with hih
  · refine mem_inter.2 ⟨hxi, mem_union_left _ ?_⟩
    by_contra hm
    obtain ⟨z, hz, hzx⟩ : ∃ z ∈ (ℓ.chainOuterRegion P.toOperationParams 𝒳)ᶜ, dinf z x ≤ 4 * C.L ^ b.eMc * C.L ^ P.oldOrder n :=
      exists_dinf_le_four_mul_of_notMem_minimalDomain (S := C.toScales) (eMc := b.eMc) (M₁ := b.M₁) (m := i) (p := P.oldOrder n)
        (X := ℓ.chainOuterRegion P.toOperationParams 𝒳) (x := x) hL b.M₁_le hih (Nat.add_le_add b.heMc (hi.trans ℓ.ord_le)) hm
    rw [chainOuterRegion, compl_compl] at hz
    refine (mem_sdiff.1 hx).2 (mem_siteNbhd.2 ⟨z, hz, ?_⟩)
    rw [dinf_comm, ← hb, add_mul, one_mul]
    omega
  · exact hxi

/-- **The units on the reading set** (Core, `eq:third-sequence`): the refinement has there the layers of the label, and the sequence of the second link has the layers of the old sequence. -/
theorem IsPieceGeometry.outerReadingUnits (hg : A.IsPieceGeometry) {Y₂ : Finset (Site C.size)} (hY : A.Y₁ ⊆ Y₂) {x : Site C.size} (hx : x ∈ A.outerReadingSet) :
    (A.h𝒳.commonSeqOn A.𝔫.toBoundaryParams A.hL A.Y₁).toDomSeq.sc x = ℓ.toDomainSeq.toDomSeq.sc x ∧ (A.h𝒳.outerSeqOn A.𝔫.toBoundaryParams A.hL Y₂).toDomSeq.sc x = (A.h𝒳.chainOldSeq A.hL).toDomSeq.sc x := by
  constructor
  · refine le_antisymm ?_ ?_
    · refine (ℓ.toDomainSeq.toDomSeq.mem_iff x _).1 ((DomainSeq.mem_toDomSeq_Ω ℓ.toDomainSeq).2 ?_)
      exact (A.h𝒳.thirdSetting A.𝔫.toBoundaryParams A.hL A.Y₁).Ω_subset _ ((DomainSeq.mem_toDomSeq_Ω (A.h𝒳.commonSeqOn A.𝔫.toBoundaryParams A.hL A.Y₁)).1 ((A.h𝒳.commonSeqOn A.𝔫.toBoundaryParams A.hL A.Y₁).toDomSeq.mem_sc x))
    · refine ((A.h𝒳.commonSeqOn A.𝔫.toBoundaryParams A.hL A.Y₁).toDomSeq.mem_iff x _).1 ((DomainSeq.mem_toDomSeq_Ω (A.h𝒳.commonSeqOn A.𝔫.toBoundaryParams A.hL A.Y₁)).2 ?_)
      exact hg.outerPieceDomain (x := x) (y := x) hx (by rw [dinf_self]; exact Nat.zero_le 1) (ℓ.sc_le x) ((DomainSeq.mem_toDomSeq_Ω ℓ.toDomainSeq).1 (ℓ.toDomainSeq.toDomSeq.mem_sc x))
  · refine le_antisymm ?_ ?_
    · refine ((A.h𝒳.chainOldSeq A.hL).toDomSeq.mem_iff x _).1 ((DomainSeq.mem_toDomSeq_Ω (A.h𝒳.chainOldSeq A.hL)).2 ?_)
      exact (A.h𝒳.secondSetting A.𝔫.toBoundaryParams A.hL Y₂).Ω_subset _ ((DomainSeq.mem_toDomSeq_Ω (A.h𝒳.outerSeqOn A.𝔫.toBoundaryParams A.hL Y₂)).1 ((A.h𝒳.outerSeqOn A.𝔫.toBoundaryParams A.hL Y₂).toDomSeq.mem_sc x))
    · refine ((A.h𝒳.outerSeqOn A.𝔫.toBoundaryParams A.hL Y₂).toDomSeq.mem_iff x _).1 ((DomainSeq.mem_toDomSeq_Ω (A.h𝒳.outerSeqOn A.𝔫.toBoundaryParams A.hL Y₂)).2 ?_)
      have h : x ∈ ℓ.chainOldΩ P.toOperationParams 𝒳 ((A.h𝒳.chainOldSeq A.hL).toDomSeq.sc x) := (DomainSeq.mem_toDomSeq_Ω (A.h𝒳.chainOldSeq A.hL)).1 ((A.h𝒳.chainOldSeq A.hL).toDomSeq.mem_sc x)
      refine hg.outerSecondSeqDomain hY hx (not_lt.1 fun h' ↦ ?_) h
      rw [chainOldΩ_of_gt h'] at h
      exact notMem_empty x h

end Label.TermPieceChain

open OperationFamily

/-- **Lower bound of the numbers `R_i`** (Core, `def:r-operation`), by any number which is chosen before the couplings. -/
theorem forSmall_boxes (B : OperationBase G) (ϱ : OperationConstants G B → ℝ) : ForSmallOperations B fun {K _ _ _ _ _ C n} _ ↦ ∀ i ≤ n, ϱ K ≤ C.R i := by
  refine ⟨0, 1, fun _ ↦ 1, one_pos, fun _ ↦ one_pos, fun K _ _ _ ↦ ⟨1, 1, 1, le_rfl, one_pos, one_pos, fun T f c ϖ _ _ _ _ h₁ h₂ h₃ ↦ ?_⟩⟩
  refine (forSmall_basic T (by linarith only [h₁]) (by linarith only [h₁, h₂]) h₃ one_pos ⌈ϱ K⌉₊).mono fun a C h n S _ _ _ i hi ↦ ?_
  exact (Nat.le_ceil (ϱ K)).trans (by exact_mod_cast h.2.2.2.2 i (hi.trans S.ℓ.ord_le))

/-- **The numbers of the sources against the profile of the layers** (Core, `lem:second-pair-frame`, `eq:excess-room`): the numbers of `forSmall_sourceNumbers`, which bound the profile of the source of the second link at the sites next to a site. -/
theorem forSmall_sourceNumbers_profile (B : OperationBase G) {κ τ : OperationConstants G B → ℝ} (hκ : ∀ K, 0 < κ K) (hκb : OperationConstants.IsBoundaryFree κ) (hτ : ∀ K, 0 < τ K) : ForSmallOperations B fun {K _ _ _ _ _ C _} S ↦ ∃ σ : Site C.size → ℝ,
    (∀ x, 0 ≤ σ x ∧ σ x ≤ τ K ∧ S.ℓ.toDomainSeq.spacingAt x / S.setting₂.D.spacingAt x * σ x ≤ κ K * (2⁻¹ ^ (S.n - S.ℓ.toDomainSeq.toDomSeq.sc x) * S.Φ.ρ.ρ₀ (S.ℓ.toDomainSeq.toDomSeq.sc x))) ∧
      ∀ x x' : Site C.size, d1 x' x ≤ C.L ^ S.setting₂.D.toDomSeq.sc x → S.secondProfile x' ≤ σ x := by
  have hBL : (0 : ℝ) < B.L := by exact_mod_cast (show 0 < 28 by norm_num).trans_le B.hL
  have hr : 0 < B.rate := B.hrate
  -- the factor of the move of the site
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = Real.exp (3 * B.rate / 8 * (4 * B.L)) * (4 * (B.L : ℝ) ^ 2) := ⟨_, rfl⟩
  have hM₀ : 0 < M := hM ▸ by positivity
  -- the bound of `c_b`
  obtain ⟨b₀, hb₀⟩ : ∃ b₀ : OperationConstants G B → ℝ, ∀ K, b₀ K = κ K / (2 * (M * K.sourceFactor)) := ⟨_, fun _ ↦ rfl⟩
  have hb₀₀ (K : OperationConstants G B) : 0 < b₀ K := by
    rw [hb₀]
    exact div_pos (hκ K) (mul_pos two_pos (mul_pos hM₀ K.sourceFactor_pos))
  have hcb : ForSmallOperations B fun {K _ _ _ _ _ _ _} _ ↦ M * (K.sourceFactor * K.cb) ≤ κ K / 2 := by
    refine ⟨0, 1, b₀, one_pos, hb₀₀, fun K _ _ hb ↦ ⟨1, 1, 1, le_rfl, one_pos, one_pos, fun T f c ϖ _ _ _ _ _ _ _ ↦ ⟨1 / 2, by norm_num, by norm_num, fun γ _ _ _ _ _ n S _ _ _ ↦ ?_⟩⟩⟩
    rw [hb₀, hκb K, OperationConstants.isBoundaryFree_sourceFactor K, le_div_iff₀ (mul_pos two_pos (mul_pos hM₀ K.sourceFactor_pos))] at hb
    linarith only [hb]
  -- the bound of the numbers `R_i`
  obtain ⟨w, hw⟩ : ∃ w : OperationConstants G B → ℝ, ∀ K, w K = 2 * (M * K.boxFactor) / κ K := ⟨_, fun _ ↦ rfl⟩
  have hw₀ (K : OperationConstants G B) : 0 ≤ w K := by
    rw [hw]
    exact div_nonneg (mul_nonneg zero_le_two (mul_nonneg hM₀.le K.boxFactor_nonneg)) (hκ K).le
  have hE : 0 < 1 + 1 / (B.rate / 8) := by positivity
  -- the bound of the radii
  obtain ⟨δ, hδ⟩ : ∃ δ : OperationConstants G B → ℝ, ∀ K, δ K = τ K / (M * (K.sourceFactor * K.cb + K.boxFactor)) := ⟨_, fun _ ↦ rfl⟩
  have hAB (K : OperationConstants G B) : 0 < M * (K.sourceFactor * K.cb + K.boxFactor) := mul_pos hM₀ (add_pos_of_pos_of_nonneg (mul_pos K.sourceFactor_pos K.hcb) K.boxFactor_nonneg)
  have hδ₀ (K : OperationConstants G B) : 0 < δ K := by
    rw [hδ]
    exact div_pos (hτ K) (hAB K)
  refine (((forSmall_layerKernel B).and hcb).and ((forSmall_sizes B (δ := δ) hδ₀).and (forSmall_boxes B fun K ↦ (1 + 1 / (B.rate / 8)) * (w K + 1) ^ 2))).mono
    fun {K _ _ _ _ _ C n} S ⟨⟨⟨hρ, hlog, hprof⟩, hcb⟩, ⟨_, _, hsz⟩, hR⟩ ↦ ?_
  have hrν : K.ν.rate = B.rate := K.hνr
  rw [hrν] at hlog hprof
  have hA : 0 ≤ K.sourceFactor * K.cb := mul_nonneg K.sourceFactor_pos.le K.hcb.le
  have hB : 0 ≤ K.boxFactor := K.boxFactor_nonneg
  have hw₁ : 0 < w K + 1 := by linarith only [hw₀ K]
  have hϱ : 0 < (1 + 1 / (B.rate / 8)) * (w K + 1) ^ 2 := by positivity
  have hsc (z : Site C.size) : (S.A.h𝒳.chainNewSeq S.A.hL).toDomSeq.sc z ≤ n := by
    by_contra h
    have h' : z ∈ (S.A.h𝒳.chainNewSeq S.A.hL).Ω (n + 1) := (DomainSeq.mem_toDomSeq_Ω (S.A.h𝒳.chainNewSeq S.A.hL)).1 (((S.A.h𝒳.chainNewSeq S.A.hL).toDomSeq.mem_iff z (n + 1)).2 (by omega))
    rw [Label.AreSmallOld.chainNewSeq_Ω, chainNewΩ, ite_eq_right (by omega)] at h'
    exact notMem_empty z h'
  have hP₀ (x : Site C.size) : 0 ≤ S.secondProfile x := S.A.h𝒳.sourceProfile_nonneg S.A.hL hρ hA hB x
  refine ⟨fun x ↦ M * S.secondProfile x, fun x ↦ ⟨mul_nonneg hM₀.le (hP₀ x), ?_, ?_⟩, fun x x' hx' ↦ ?_⟩
  · -- the number itself
    have h₁ : S.A.h𝒳.layerProfile S.A.hL S.Φ.ρ.ρ₀ x ≤ δ K := (mul_le_of_le_one_left (hρ _) (pow_le_one₀ (by norm_num) (by norm_num))).trans (hsz _ (hsc x)).1.2
    have h₂ := S.A.h𝒳.spacing_ratio_mem S.A.hL x
    have h₃ : K.boxFactor * S.ℓ.boxDecay (S.op S.n).toOperationParams S.ξ.treated (B.rate / 8) x ≤ K.boxFactor := mul_le_of_le_one_right hB (boxDecay_le_one (by linarith only [hr]))
    have h₄ : 0 ≤ K.boxFactor * S.ℓ.boxDecay (S.op S.n).toOperationParams S.ξ.treated (B.rate / 8) x := mul_nonneg hB boxDecay_nonneg
    have h₅ : S.secondProfile x ≤ (K.sourceFactor * K.cb + K.boxFactor) * δ K :=
      mul_le_mul ((mul_le_of_le_one_right (add_nonneg hA h₄) h₂.2).trans (by linarith only [h₃])) h₁ (S.A.h𝒳.layerProfile_nonneg S.A.hL hρ x) (add_nonneg hA hB)
    refine (mul_le_mul_of_nonneg_left h₅ hM₀.le).trans (le_of_eq ?_)
    rw [← mul_assoc, hδ, mul_div_cancel₀ _ (hAB K).ne']
  · -- in the unit of the label
    have h := S.A.h𝒳.labelUnit_mul_sourceProfile_le S.A.hL (c := B.rate / 8) (ϱ := (1 + 1 / (B.rate / 8)) * (w K + 1) ^ 2) (by linarith only [hr]) hϱ hR hρ S.hΦ.valid.growth₀ hA hB x
    have hs : Real.sqrt ((1 + 1 / (B.rate / 8)) / ((1 + 1 / (B.rate / 8)) * (w K + 1) ^ 2)) = 1 / (w K + 1) := by
      rw [div_mul_cancel_left₀ hE.ne', ← one_div, Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq hw₁.le]
    rw [hs] at h
    have h₁ : M * (K.boxFactor * (1 / (w K + 1))) ≤ κ K / 2 := by
      have e : M * K.boxFactor = w K * κ K / 2 := by
        rw [hw, div_mul_cancel₀ _ (hκ K).ne']
        ring
      rw [← mul_assoc, e, mul_one_div, div_le_iff₀ hw₁]
      linarith only [hκ K]
    have h₂ : 0 ≤ (2⁻¹ : ℝ) ^ (n - S.ℓ.toDomainSeq.toDomSeq.sc x) * S.Φ.ρ.ρ₀ (S.ℓ.toDomainSeq.toDomSeq.sc x) := mul_nonneg (by positivity) (hρ _)
    calc S.ℓ.toDomainSeq.spacingAt x / S.setting₂.D.spacingAt x * (M * S.secondProfile x) = M * (S.ℓ.toDomainSeq.spacingAt x / (S.A.h𝒳.chainOldSeq S.A.hL).spacingAt x * S.secondProfile x) := mul_left_comm _ _ _
      _ ≤ M * ((K.sourceFactor * K.cb + K.boxFactor * (1 / (w K + 1))) * (2⁻¹ ^ (n - S.ℓ.toDomainSeq.toDomSeq.sc x) * S.Φ.ρ.ρ₀ (S.ℓ.toDomainSeq.toDomSeq.sc x))) := mul_le_mul_of_nonneg_left h hM₀.le
      _ = (M * (K.sourceFactor * K.cb) + M * (K.boxFactor * (1 / (w K + 1)))) * (2⁻¹ ^ (n - S.ℓ.toDomainSeq.toDomSeq.sc x) * S.Φ.ρ.ρ₀ (S.ℓ.toDomainSeq.toDomSeq.sc x)) := by ring
      _ ≤ κ K * (2⁻¹ ^ (n - S.ℓ.toDomainSeq.toDomSeq.sc x) * S.Φ.ρ.ρ₀ (S.ℓ.toDomainSeq.toDomSeq.sc x)) := mul_le_mul_of_nonneg_right (by linarith only [hcb, h₁]) h₂
  · -- the move of the site
    have hfit : (1 + 1) * C.L ≤ 27 * C.L ^ C.eM := Nat.mul_le_mul (by norm_num) C.L_le_M
    have hd : (S.A.h𝒳.chainOldSeq S.A.hL).siteDist x x' ≤ 4 * (1 : ℕ) * C.L := by
      refine DomainSeq.siteDist_le_of_dinf_le (S.A.h𝒳.chainOldSeq S.A.hL) (c := 1) hfit ?_
      rw [one_mul, dinf_comm]
      exact (dinf_le_d1 x' x).trans hx'
    have h := S.A.h𝒳.exp_mul_sourceProfile_le S.A.hL (s := 3 * B.rate / 8) hr hlog hρ hprof hA hB hd le_rfl
    have hmove : S.secondProfile x' ≤ M * S.secondProfile x := by
      have h' := mul_le_mul_of_nonneg_left h (Real.exp_pos (3 * B.rate / 8 * (4 * B.L))).le
      rw [← mul_assoc, ← Real.exp_add, S.hCL, Nat.cast_one, mul_one, show 3 * B.rate / 8 * (4 * (B.L : ℝ)) + -(3 * B.rate / 8) * (4 * B.L) = 0 by ring, Real.exp_zero, one_mul] at h'
      rw [hM, mul_assoc]
      exact h'
    exact hmove

/-- **The source of the second link near a site is small in the unit of the label** (Core, the proof of `prop:membership-moves`, the three kinds of sites; `eq:excess-room`): for every number `κ` which is chosen before `c_b` and every number `τ` which is chosen before the couplings there is a bound `σ` of the source at the sites within a unit of `x`, along the family and at the real centre, with
`σ(x) ≤ τ` and `(a_l/a(x))σ(x) ≤ κ2^{-(n-l)}ρ_{0,l}`, where `a(x)` is the unit of the old sequence and `l` the layer of the label. -/
theorem forSmall_sourceNumbers (B : OperationBase G) {κ τ : OperationConstants G B → ℝ} (hκ : ∀ K, 0 < κ K) (hκb : OperationConstants.IsBoundaryFree κ) (hτ : ∀ K, 0 < τ K) : ForSmallOperations B fun {K _ _ _ _ _ C _} S ↦ ∃ σ : Site C.size → ℝ,
    (∀ x, 0 ≤ σ x ∧ σ x ≤ τ K ∧ S.ℓ.toDomainSeq.spacingAt x / S.setting₂.D.spacingAt x * σ x ≤ κ K * (2⁻¹ ^ (S.n - S.ℓ.toDomainSeq.toDomSeq.sc x) * S.Φ.ρ.ρ₀ (S.ℓ.toDomainSeq.toDomSeq.sc x))) ∧
      ∀ (L : S.SecondLink) (x x' : Site C.size), d1 x' x ≤ C.L ^ S.setting₂.D.toDomSeq.sc x →
        (∀ y ∈ Set.Icc (-1 : ℝ) 1, S.setting₂.linkSource K.ν.rate K.ν.βd S.realField (L.flow (y * Complex.I)).move (L.flow (y * Complex.I)).exponent x' ≤ σ x) ∧ S.setting₂.linkSource K.ν.rate K.ν.βd S.realField L.𝒜c L.Ec x' ≤ σ x := by
  refine ((forSmall_sourceNumbers_profile B hκ hκb hτ).and (forSmall_secondSource B)).mono ?_
  intro K T f c' ϖ a C n S ⟨⟨σ, hσ, hmove⟩, hsrc⟩
  exact ⟨σ, hσ, fun L x x' hx' ↦ ⟨fun y hy ↦ ((hsrc L x').1 y hy).trans (hmove x x' hx'), (hsrc L x').2.trans (hmove x x' hx')⟩⟩

end CoreLean.WilsonLoop

end
