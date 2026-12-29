module

public import CoreLean.WilsonLoop.Core.DataActionPlaquettes
public import CoreLean.WilsonLoop.Core.FaceCorrection

/-!
# The action of a stationary field in a direction with few averages

A stationary field on a support (`def:minimal`(i), `def:support`(iii)) has a vanishing first
variation in the directions `A` with `Q(U)A = 0`.  In a direction `A` whose averages vanish except
at finitely many bonds of the layers, the first variation is that of the corrections of these
averages (`SequenceOperators.IsFaceCorrection`), with the opposite sign.  The corrections live
between the two blocks of the bonds, so the first variation is bounded by the plaquettes of the
field in these blocks only, whatever the size of `A` and of the other plaquettes.

This is the first order of Step A of `prop:wilson-local-complex`: the averages next to the old
region do not change, and the plaquettes near the bonds where they do are bounded by the tests.

## Main statements

* `SequenceOperators.exists_Qseq_mem_lie_and_norm_le_of_rowBox`: the values and the size of a
  linearised average at one bond.
* `RetainedVariational.fderiv_plaquetteActionOn_expMul_zero_eq`: the first variation of the action
  of a support is the pairing with its current, for the forms which vanish on the layer `0`.
* `RetainedVariational.exists_norm_fderiv_plaquetteActionOn_le_of_critical`: the bound of the first
  variation of a stationary field.

## References

* Core, `prop:wilson-local-complex` (Step A), `lem:critical-current`, `def:minimal`(i).
-/

@[expose] public section

noncomputable section

open Finset

namespace CoreLean

open Lattices SeqDom Blocks SmallFieldBlocks SFBounds SFComponents SequenceIndex SequenceAverages
  BlockFormDirichlet BlockFormDirichlet.LayerBump LatticePaths BlockHolonomies SequenceOperators
  ConcretePairing WilsonLoop PairConcrete
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "logM" => fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ ↦ LogM (W : Matrix (Fin N) (Fin N) ℂ)

/-- **The linearised average at one bond** `c` of a layer `j ≥ 1` (Core, `eq:average-kernels`, at
one bond), at a gauge field whose plaquettes in `rowBox S c`, the box of the sites within `3a_j/2`
of the midpoint of `c`, are at most `δ (a₀/a_{j-1})²`, in the unit of the layer below: for a form
`A` with values in `𝔤` it lies in `𝔤`, and it is at most `3 L^{-4j}` times the sum of `‖A‖` over the
fine bonds in and between the blocks of `c`.
The number `δ` depends on `L` and `G` only. -/
theorem SequenceOperators.exists_Qseq_mem_lie_and_norm_le_of_rowBox (hGc : IsClosed G.mats)
    (hG : G.LieInput) {L : ℕ} (hL : 3 ≤ L) : ∃ δ > 0, ∀ S : SeqDom, S.L = L →
      ∀ U : Config N (SequenceAverages.N0 S), LatticeKappa.IsGField G U → ∀ c : LBond S,
        1 ≤ c.1.1 → PlaqBoundHS U (rowBox S c) (δ * (a0 S / sp S.L S.k (c.1.1 - 1)) ^ 2) →
          ∀ A : Form1 N (SequenceAverages.N0 S), ((∀ i x, A i x ∈ G.lie) →
            Qseq S (fun _ ↦ True) logM U A c ∈ G.lie) ∧
            ‖Qseq S (fun _ ↦ True) logM U A c‖ ≤ 3 * (((S.L : ℝ) ^ c.1.1) ^ 4)⁻¹ *
              ∑ e ∈ Bq S c.1.1 (initialFine S c) c.1.2.2, ‖A e.2 e.1‖ := by
  obtain ⟨δ₁, C₁, hδ₁, hC₁, hdiff⟩ := Qat_diff_le_of_box_logs_uniform_active G hGc
    NeZero.one_le L hL
  obtain ⟨δ₂, hδ₂, hcov⟩ := Qseq_gauge_of_box_logs_uniform_active G hGc NeZero.one_le L hL
  obtain ⟨δ₃, hδ₃, hlie⟩ := Qseq_mem_lie_of_box_logs_uniform_active G hGc hG L hL
  obtain ⟨ε, hε, hε1, hε2, hε3, hε4, hε5⟩ : ∃ ε > 0, ε ≤ 1 / 4 ∧ ε ≤ δ₁ ∧ ε ≤ δ₂ ∧ ε ≤ δ₃ ∧
      C₁ * ε ≤ 1 := by
    refine ⟨min (1 / 4) (min δ₁ (min δ₂ (min δ₃ (1 / (C₁ + 1))))), by positivity,
      by simp, by simp, by simp, by simp, ?_⟩
    calc _ ≤ (C₁ + 1) * (1 / (C₁ + 1)) := by
          gcongr
          · linarith
          · simp
      _ = 1 := by field_simp
  have hN : (0 : ℝ) < Real.sqrt N := Real.sqrt_pos.2 (by exact_mod_cast NeZero.pos N)
  have hL0 : (0 : ℝ) < (L : ℝ) ^ 2 := pow_pos (Nat.cast_pos.2 (by omega)) 2
  refine ⟨ε / (19 * Real.sqrt N * (L : ℝ) ^ 2), by positivity, fun S hSL U hU c hc hP A ↦ ?_⟩
  have hs := fun l (hl : l < S.k) ↦ RetainedInteriorAveragesStep.level_size S hl
  have e : 19 * Real.sqrt N * (S.L : ℝ) ^ 2 * (ε / (19 * Real.sqrt N * (L : ℝ) ^ 2)) = ε := by
    rw [hSL]; field_simp
  obtain ⟨u, hu, hlog⟩ := rowBox_gauge_logs_on_box S U hU (by positivity) (by linarith) c hc hP
  rw [e] at hlog
  have hB : ∀ b ∈ Bq S c.scale (initialFine S c) c.1.2.2, ∃ X : Mat,
      (U.gauge u) b.2 b.1 = expU (Complex.I • X) ∧ ‖X‖ ≤ ε * ((S.L : ℝ) ^ c.scale)⁻¹ :=
    fun b hb ↦ hlog ⟨b.1, b.2, true⟩ (Xc_subset_rowBox S c (mem_filter.1 hb).2.1)
      (Xc_subset_rowBox S c (mem_filter.1 hb).2.2)
  refine ⟨hlie S hSL hs U hU c u hu hε.le hε4 hB A, ?_⟩
  have h1 := hdiff S hSL hs (rowIndex_mem S c) (U.gauge u) hε.le hε2 hB (AdF1 u A)
  have h2 := Qat_one_le_active S (AdF1 u A) (rowIndex_mem S c) hs
  have h3 : ∑ b ∈ Bq S c.1.1 (initialFine S c) c.1.2.2, ‖AdF1 u A b.2 b.1‖ =
      ∑ b ∈ Bq S c.1.1 (initialFine S c) c.1.2.2, ‖A b.2 b.1‖ :=
    sum_congr rfl fun b _ ↦ G.opNorm_Ad (hu b.1) _
  change _ ≤ _ * ∑ b ∈ Bq S c.1.1 (initialFine S c) c.1.2.2, ‖AdF1 u A b.2 b.1‖ at h1
  change _ ≤ _ * ∑ b ∈ Bq S c.1.1 (initialFine S c) c.1.2.2, ‖AdF1 u A b.2 b.1‖ at h2
  rw [h3] at h1 h2
  rw [← G.opNorm_Ad (hu (initialFine S c)), ← hcov S hSL hs U c u hu hε.le hε3 hB, qseq_rowIndex]
  have h4 := norm_le_norm_add_norm_sub' (Qat S (U.gauge u) (AdF1 u A) (rowIndex S c))
    (Qat S RelativeAverage.oneC (AdF1 u A) (rowIndex S c))
  have h5 : (0 : ℝ) ≤ (((S.L : ℝ) ^ c.1.1) ^ 4)⁻¹ *
    ∑ b ∈ Bq S c.1.1 (initialFine S c) c.1.2.2, ‖A b.2 b.1‖ := by positivity
  have h6 := mul_le_mul_of_nonneg_right hε5 h5
  change _ ≤ C₁ * ε * (((S.L : ℝ) ^ c.1.1) ^ 4)⁻¹ * _ at h1
  change _ ≤ 2 * (((S.L : ℝ) ^ c.1.1) ^ 4)⁻¹ * _ at h2
  refine h4.trans ((add_le_add h2 h1).trans ?_)
  linarith

namespace RetainedVariational

variable {S : SeqDom} {W : Finset (Site (SequenceAverages.N0 S))}

/-- **The first variation of the action of a support is the pairing with its current** (Core,
`lem:critical-current`), in the directions with values in `𝔤^c` which vanish on the layer `0`. -/
theorem fderiv_plaquetteActionOn_expMul_zero_eq (hG : G.LieInput)
    (hW : SupportCollar S (W : Set (Site (SequenceAverages.N0 S)))) (U : SupportedConfig S W N)
    (hU : ∀ μ x, supportedConfigValue S W U μ x ∈ G.complexified)
    {A : Form1 N (SequenceAverages.N0 S)} (hA : ∀ μ x, A μ x ∈ G.lieC)
    (h0 : VanishesOnScaleZero S A) :
    fderiv ℂ (fun X ↦ plaquetteActionOn W 1 (expMul (aC S) X (supportedConfigValue S W U))) 0 A =
      pairForm1 (aC S) A (supportCurrent S hG W (supportedConfigValue S W U)) := by
  have hz := support_scale_zero_off_active S h0
  have hl : HasDerivAt (fun z : ℂ ↦ z • A) A 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).smul_const A
  have h1 := (analyticAt_plaquetteActionOn_expMul W 1 (aC S) (supportedConfigValue S W U)
    0).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (zero_smul ℂ A).symm
  have h2 := constraintChartMove_action_deriv S hG (supportedConfigValue S W U) hU A hA
  have h3 := support_active_pairing S hG W hW (supportedConfigValue S W U) A hz
  rw [support_config_restrict S W U] at h3
  rw [h3]
  refine h1.unique (((h2.sub_const (action (supportedConfigValue S W U))).add_const
    (supportActionC (W : Set _) (supportedConfigValue S W U))).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun z ↦ ?_))
  have h4 := supportActionC_sub_of_eq_off_active hW (supportedConfigValue S W U)
    (expMul (aC S) (z • A) (supportedConfigValue S W U)) fun μ x hx ↦ by
      simp [expMul, hz μ x hx]
  rw [supportActionC_eq_plaquetteActionOn] at h4
  simp only [Function.comp_apply, constraintChartMove_action, ← WalkLocal.expMul_eq_moveC] at h4 ⊢
  rw [← h4, sub_add_cancel]

/-- **The first variation of a stationary field, from the averages** (Core,
`prop:wilson-local-complex`, Step A): let `U` be a stationary field on the support `W`, `A` a form
on `W` with values in `𝔤`, and `s` a finite set of bonds of the layers `j ≥ 1` such that `Q(U)A`
vanishes at the bonds of the layers in `W` which are not in `s`.  If the plaquettes of `U` in the
two blocks of the bonds `c ∈ s`, `j` the layer of `c`, are at most `ε (a₀/a_j)²`, then

`|D A_W(U)[A]| ≤ C ε ∑_{c ∈ s} a_j ‖(Q(U)A)(c)‖`.

The other plaquettes of `U` do not enter.  The blocks of the bonds of `s` lie in `W`, and no bond of
`s` lies in or between the blocks of a coarser bond of the layers.  The numbers `δ > 0`, for the
plaquettes which the averages read, and `C` depend on `L` and `G` only. -/
theorem exists_norm_fderiv_plaquetteActionOn_le_of_critical [CompactSpace G.carrier]
    [ConnectedSpace G.carrier] (hG : G.LieInput) {L : ℕ} (hL : 3 ≤ L) :
    ∃ δ > 0, ∃ C ≥ 0, ∀ S : SeqDom, S.L = L →
      ∀ W : Finset (Site (SequenceAverages.N0 S)), SupportCollar S (W : Set _) →
      ∀ U : SupportedConfig S W N, SupportedCriticalField S hG W U → (∀ b, U b ∈ G.carrier) →
      ∀ A : Form1 N (SequenceAverages.N0 S), IsSupportedRealForm S G W A →
      ∀ s : Finset (LBond S), (∀ c ∈ retainedLayerBonds S (S.ef '' W), c ∉ s →
        Qseq S (fun _ ↦ True) logM (supportedConfigValue S W U) A c = 0) →
      (∀ c ∈ s, c ∈ retainedLayerBonds S (S.ef '' W) ∧ 1 ≤ c.1.1 ∧
        S.ef ⁻¹' S.blocks c.1.1 c.1.2.1 c.1.2.2 ⊆ W ∧
        ∀ c' ∈ retainedLayerBonds S (S.ef '' W), c.1.1 < c'.1.1 → ¬InBlocks S c c') →
      (∀ c ∈ s, PlaqBoundHS (supportedConfigValue S W U) (rowBox S c)
        (δ * (a0 S / sp S.L S.k (c.1.1 - 1)) ^ 2)) →
      ∀ ε : ℝ, 0 ≤ ε → (∀ c ∈ s, PlaqBoundHS (supportedConfigValue S W U)
        (S.ef ⁻¹' S.blocks c.1.1 c.1.2.1 c.1.2.2) (ε * (a0 S / c.ac) ^ 2)) →
      ‖fderiv ℂ (fun X ↦ plaquetteActionOn W 1 (expMul (aC S) X (supportedConfigValue S W U))) 0
        A‖ ≤ C * ε * ∑ c ∈ s, c.ac *
          ‖Qseq S (fun _ ↦ True) logM (supportedConfigValue S W U) A c‖ := by
  classical
  obtain ⟨δ₁, hδ₁, hlie⟩ :=
    SequenceOperators.exists_Qseq_mem_lie_and_norm_le_of_rowBox (G := G) G.isClosed_mats hG hL
  obtain ⟨δ₂, hδ₂, C, hC, hZ⟩ := exists_isFaceCorrection (G := G) G.isClosed_mats hG hL
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, C, hC,
    fun S hSL W hW U hcrit hU A hA s hs hsW hP ε hε hPε ↦ ?_⟩
  have hUG := supportedConfigValue_isGField S G W U hU
  have hUc : ∀ μ x, supportedConfigValue S W U μ x ∈ G.complexified :=
    fun μ x ↦ G.carrier_le_complexified (hUG μ x)
  set U₀ := supportedConfigValue S W U with hU₀
  have hmono : ∀ {δ' : ℝ}, min δ₁ δ₂ ≤ δ' → ∀ c ∈ s, PlaqBoundHS U₀ (rowBox S c)
      (δ' * (a0 S / sp S.L S.k (c.1.1 - 1)) ^ 2) := fun h c hc i k x hx ↦
    (hP c hc i k x hx).trans (mul_le_mul_of_nonneg_right h (sq_nonneg _))
  have hex : ∀ c : s, ∃ Z, IsFaceCorrection G U₀ c.1 (Qseq S (fun _ ↦ True) logM U₀ A c.1) C Z :=
    fun c ↦ hZ S hSL U₀ hUG c.1 (hsW c.1 c.2).2.1 (hmono (min_le_right _ _) c.1 c.2) _
      (hlie S hSL U₀ hUG c.1 (hsW c.1 c.2).2.1 (hmono (min_le_left _ _) c.1 c.2) A |>.1
        hA.1)
  choose Z hZ using hex
  -- the corrected form
  have hZW : ∀ c : s, IsSupportedRealForm S G W (Z c) := fun c ↦ by
    refine ⟨(hZ c).mem_lie, fun μ x hx ↦ by_contra fun h ↦ hx ?_⟩
    obtain ⟨h1, h2⟩ := (hZ c).crosses μ x h
    refine ⟨(hsW c.1 c.2).2.2.1 (Or.inl h1), (hsW c.1 c.2).2.2.1 (Or.inr ?_)⟩
    rwa [SFBounds.ef_add_unit]
  set A' := A - ∑ c : s, Z c with hA'
  have hA'W : IsSupportedRealForm S G W A' :=
    (supportedRealForms S hG W).sub_mem hA (Submodule.sum_mem _ fun c _ ↦ hZW c)
  have hsum : ∀ c' : s, ∀ d : LBond S,
      (∀ c : s, c ≠ c' → Qseq S (fun _ ↦ True) logM U₀ (Z c) d = 0) →
      Qseq S (fun _ ↦ True) logM U₀ A' d = Qseq S (fun _ ↦ True) logM U₀ A d -
        Qseq S (fun _ ↦ True) logM U₀ (Z c') d := fun c' d h ↦ by
    rw [hA', map_sub, map_sum, Pi.sub_apply, Finset.sum_apply,
      Finset.sum_eq_single c' (fun c _ hc ↦ h c hc) (fun h ↦ absurd (mem_univ _) h)]
  have hQ : ∀ c ∈ retainedLayerBonds S (S.ef '' W),
      Qseq S (fun _ ↦ True) logM U₀ A' c = 0 := by
    intro c hc
    have hoff : ∀ c' : s, c'.1 ≠ c → Qseq S (fun _ ↦ True) logM U₀ (Z c') c = 0 :=
      fun c' h ↦ (hZ c').average_eq_zero h.symm ((hsW c'.1 c'.2).2.2.2 c hc)
    by_cases hcs : c ∈ s
    · rw [hsum ⟨c, hcs⟩ c fun c' h ↦ hoff c' fun e ↦ h (Subtype.ext e),
        (hZ ⟨c, hcs⟩).average_eq, sub_self]
    · rw [hA', map_sub, map_sum, Pi.sub_apply, Finset.sum_apply, hs c hc hcs,
        Finset.sum_eq_zero fun c' _ ↦ hoff c' fun e ↦ hcs (e ▸ c'.2), sub_self]
  have hz : VanishesOnScaleZero S A' := fun c hc ↦ by
    by_cases h : c ∈ retainedLayerBonds S (S.ef '' W)
    · have h1 := hQ c h
      rwa [Qseq_scale_zero _ _ _ _ _ _ hc] at h1
    · exact hA'W.2 _ _ fun h1 ↦ h ((support_zero_row_retained S c hc).2 h1)
  have hD := fderiv_plaquetteActionOn_expMul_zero_eq hG hW U hUc
    (fun μ x ↦ G.lie_subset_lieC (hA'W.1 μ x)) hz
  rw [hcrit A' hA'W.1 hA'W.2 hQ, ← hU₀, hA', map_sub, map_sum, sub_eq_zero] at hD
  rw [hD, mul_sum, ← Finset.sum_coe_sort s]
  refine (norm_sum_le _ _).trans (sum_le_sum fun c _ ↦ ?_)
  have h := (hZ c).norm_fderiv_plaquetteActionOn_le hUG W 1 zero_le_one hε fun p _ hp ↦
    ⟨by simp, hPε c.1 c.2 _ _ _ hp⟩
  rwa [one_mul] at h

end RetainedVariational

end CoreLean
