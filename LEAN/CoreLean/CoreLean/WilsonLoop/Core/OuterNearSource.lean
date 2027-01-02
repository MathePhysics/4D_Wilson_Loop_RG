module

public import CoreLean.WilsonLoop.Core.BoundaryFieldThird
public import CoreLean.WilsonLoop.Core.ChainSecondMove
public import CoreLean.WilsonLoop.Core.CutSourceSizes
public import CoreLean.WilsonLoop.Core.OperationRowPoint
public import CoreLean.WilsonLoop.Core.SourceNumbers

/-!
# The sources of the second link next to the old region of an operation

Core, `lem:second-pair-frame`, `prop:third-configuration`: within `10M_c a_h` of `𝒲₂` the unit of the old sequence is at most `a_h`, and the sources of the second link are at most a multiple of `(a_h/a_n)ρ_{0,n}`.

* `Label.AreSmallOld.sc_chainOldSeq_le_of_mem_siteNbhd`: the unit of the old sequence there.
* `forSmall_nearSource_point`, `forSmall_nearSource`: the sources there, and their smallness everywhere, at a point and at the members and the centre.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Label Cubes Blocks Lattices SeqDom OperationFamily

/-- **The sites within `10M_c a_h` of `𝒲₂`** (Core, `lem:second-pair-frame`): they lie in the components, and their layer in the old sequence is at most `h`. -/
theorem Label.AreSmallOld.sc_chainOldSeq_le_of_mem_siteNbhd {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} (h𝒳 : ℓ.AreSmallOld P 𝒳) (hL : 28 ≤ C.L) {eMc : ℕ} (heMc : eMc + 2 ≤ C.eM)
    {x : Site C.size} (hx : x ∈ siteNbhd (ℓ.chainNbhd P 𝒳 2) (10 * C.L ^ eMc * C.L ^ P.oldOrder n)) : x ∈ ℓ.treatedRegion 𝒳 ∧ (h𝒳.chainOldSeq hL).toDomSeq.sc x ≤ P.oldOrder n := by
  obtain ⟨w, hw, hxw⟩ := mem_siteNbhd.1 hx
  have hL₀ : 0 < C.L := by omega
  have hR : 1 ≤ C.R (P.oldOrder n + 1) := Nat.one_le_pow _ _ hL₀
  have hd : dinf w x ≤ C.M * C.R (P.oldOrder n + 1) * C.L ^ (P.oldOrder n + 1) := by
    rw [Blocks.dinf_comm]
    refine hxw.trans ?_
    have h₁ : C.L ^ (eMc + 1) ≤ C.M := Nat.pow_le_pow_right hL₀ (by omega)
    calc 10 * C.L ^ eMc * C.L ^ P.oldOrder n ≤ C.L * C.L ^ eMc * C.L ^ P.oldOrder n := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
      _ = C.L ^ (eMc + 1) * 1 * C.L ^ P.oldOrder n := by rw [pow_succ', mul_one]
      _ ≤ C.M * C.R (P.oldOrder n + 1) * C.L ^ (P.oldOrder n + 1) := Nat.mul_le_mul (Nat.mul_le_mul h₁ hR) (Nat.pow_le_pow_right hL₀ (Nat.le_succ _))
  obtain ⟨X, hX, hxX⟩ := h𝒳.exists_mem_oldNbhd_three hw hd
  refine ⟨mem_treatedRegion.2 ⟨X, hX, (h𝒳 X hX).oldNbhd_subset_unionSites le_rfl (h𝒳 X hX).oldOrder_lt (by norm_num) hxX⟩, ?_⟩
  by_cases h₁ : x ∈ ℓ.chainNbhd P 𝒳 1
  · refine Label.AreSmallOld.sc_le_oldOrder h𝒳 hL heMc (x := x) (z := x) (by rw [Transports.d1_self]; exact Nat.zero_le _) ?_
    exact subset_siteNbhd _ _ (chainNbhd_mono (by norm_num) h₁)
  · exact (h𝒳.sc_chainOldSeq_eq hL (mem_chainNbhd.2 ⟨X, hX, hxX⟩) h₁).le

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-- **The source of the second link at a point** (Core, `lem:second-pair-frame`, `prop:third-configuration`): for small couplings it is at most any number `δ` which is chosen before them, and next to the old region at most a multiple of `(a_h/a_n)ρ_{0,n}`. -/
theorem forSmall_nearSource_point (B : OperationBase G) {δ : OperationConstants G B → ℝ} (hδ : ∀ K, 0 < δ K) : ∃ D : OperationConstants G B → ℝ, (∀ K, 0 < D K) ∧ ForSmallOperations B fun {K _ _ _ _ _ C n} S ↦ ∀ V : S.PointValues, V.HasSource → ∀ x : Site C.size,
    S.setting₂.linkSource K.ν.rate K.ν.βd S.realField V.𝒜 V.E x ≤ δ K ∧ (x ∈ siteNbhd (S.ℓ.chainNbhd S.ops S.ξ.treated 2) (10 * C.L ^ S.A.𝔫.toBoundaryParams.eMc * C.L ^ S.old) →
      S.setting₂.linkSource K.ν.rate K.ν.βd S.realField V.𝒜 V.E x ≤ D K * (C.spacing S.old / C.spacing n * S.Φ.ρ.ρ₀ n)) := by

  obtain ⟨D, hD⟩ : ∃ D : OperationConstants G B → ℝ, ∀ K, D K = K.sourceFactor * K.cb + K.boxFactor := ⟨_, fun _ ↦ rfl⟩
  have hA (K : OperationConstants G B) : 0 < K.sourceFactor * K.cb := mul_pos K.sourceFactor_pos K.hcb
  have hB (K : OperationConstants G B) : 0 ≤ K.boxFactor := K.boxFactor_nonneg
  have hD₀ (K : OperationConstants G B) : 0 < D K := by
    rw [hD]
    exact add_pos_of_pos_of_nonneg (hA K) (hB K)
  refine ⟨D, hD₀, (forSmall_sizes B (δ := fun K ↦ δ K / D K) fun K ↦ div_pos (hδ K) (hD₀ K)).mono ?_⟩
  intro K T f c ϖ a C n S ⟨_, _, hsz⟩ V hsrc x
  have hρ : ∀ i, 0 ≤ S.Φ.ρ.ρ₀ i := S.hΦ.valid.ρ₀_nonneg
  have hsc (z : Site C.size) : (S.A.h𝒳.chainNewSeq S.A.hL).toDomSeq.sc z ≤ n := by
    by_contra h
    have h' : z ∈ (S.A.h𝒳.chainNewSeq S.A.hL).Ω (n + 1) := (DomainSeq.mem_toDomSeq_Ω (S.A.h𝒳.chainNewSeq S.A.hL)).1 (((S.A.h𝒳.chainNewSeq S.A.hL).toDomSeq.mem_iff z (n + 1)).2 (by omega))
    rw [Label.AreSmallOld.chainNewSeq_Ω, chainNewΩ, ite_eq_right (by omega)] at h'
    exact notMem_empty z h'
  have h₃ : K.boxFactor * S.ℓ.boxDecay (S.op S.n).toOperationParams S.ξ.treated (B.rate / 8) x ≤ K.boxFactor := mul_le_of_le_one_right (hB K) (boxDecay_le_one (by linarith only [B.hrate]))
  have h₄ : 0 ≤ K.boxFactor * S.ℓ.boxDecay (S.op S.n).toOperationParams S.ξ.treated (B.rate / 8) x := mul_nonneg (hB K) boxDecay_nonneg
  have h₂ := S.A.h𝒳.spacing_ratio_mem S.A.hL x
  have hfac : K.sourceFactor * K.cb + K.boxFactor * S.ℓ.boxDecay (S.op S.n).toOperationParams S.ξ.treated (B.rate / 8) x ≤ D K := by
    rw [hD]
    linarith only [h₃]
  have hfac₀ : 0 ≤ K.sourceFactor * K.cb + K.boxFactor * S.ℓ.boxDecay (S.op S.n).toOperationParams S.ξ.treated (B.rate / 8) x := add_nonneg (hA K).le h₄
  have hall : S.secondProfile x ≤ δ K := by
    have h₁ : S.A.h𝒳.layerProfile S.A.hL S.Φ.ρ.ρ₀ x ≤ δ K / D K := (mul_le_of_le_one_left (hρ _) (pow_le_one₀ (by norm_num) (by norm_num))).trans (hsz _ (hsc x)).1.2
    have h₅ : S.secondProfile x ≤ D K * (δ K / D K) := mul_le_mul ((mul_le_of_le_one_right hfac₀ h₂.2).trans hfac) h₁ (S.A.h𝒳.layerProfile_nonneg S.A.hL hρ x) (hD₀ K).le
    rwa [mul_div_cancel₀ _ (hD₀ K).ne'] at h₅
  refine ⟨(hsrc x).trans hall, fun hx ↦ ?_⟩
  obtain ⟨hxr, hxs⟩ := S.A.h𝒳.sc_chainOldSeq_le_of_mem_siteNbhd S.A.hL S.A.𝔫.eMc_add_two_le hx
  have hnear : S.secondProfile x ≤ D K * (C.spacing S.old / C.spacing n * S.Φ.ρ.ρ₀ n) := by
    have hnew : (S.A.h𝒳.chainNewSeq S.A.hL).spacingAt x = C.spacing n := congrArg C.spacing (S.A.h𝒳.sc_chainNewSeq_of_mem S.A.hL hxr)
    have hold : (S.A.h𝒳.chainOldSeq S.A.hL).spacingAt x ≤ C.spacing S.old := C.toScales.spacing_monotone hxs
    rw [OperationFamily.secondProfile, Label.AreSmallOld.sourceProfile, S.A.h𝒳.layerProfile_of_mem S.A.hL hxr, hnew, mul_assoc]
    refine mul_le_mul hfac (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hold (C.spacing_pos n).le) (hρ n)) ?_ (hD₀ K).le
    exact mul_nonneg (div_nonneg ((S.A.h𝒳.chainOldSeq S.A.hL).spacingAt_pos x).le (C.spacing_pos n).le) (hρ n)
  exact (hsrc x).trans hnear

/-- **The sources of the second link next to the old region** (Core, `lem:second-pair-frame`, `prop:third-configuration`): they are at most `D(a_h/a_n)ρ_{0,n}` within `10M_c a_h` of `𝒲₂`, and at most any number `δ`, chosen before the couplings, everywhere. -/
theorem forSmall_nearSource (B : OperationBase G) {δ : OperationConstants G B → ℝ} (hδ : ∀ K, 0 < δ K) : ∃ D : OperationConstants G B → ℝ, (∀ K, 0 < D K) ∧ ForSmallOperations B fun {K _ _ _ _ _ C n} S ↦ ∀ (L : S.SecondLink) (x : Site C.size),
    ((∀ y ∈ Set.Icc (-1 : ℝ) 1, S.setting₂.linkSource K.ν.rate K.ν.βd S.realField (L.flow (y * Complex.I)).move (L.flow (y * Complex.I)).exponent x ≤ δ K) ∧ S.setting₂.linkSource K.ν.rate K.ν.βd S.realField L.𝒜c L.Ec x ≤ δ K) ∧
      (x ∈ siteNbhd (S.ℓ.chainNbhd S.ops S.ξ.treated 2) (10 * C.L ^ S.A.𝔫.toBoundaryParams.eMc * C.L ^ S.old) →
        (∀ y ∈ Set.Icc (-1 : ℝ) 1, S.setting₂.linkSource K.ν.rate K.ν.βd S.realField (L.flow (y * Complex.I)).move (L.flow (y * Complex.I)).exponent x ≤ D K * (C.spacing S.old / C.spacing n * S.Φ.ρ.ρ₀ n)) ∧
          S.setting₂.linkSource K.ν.rate K.ν.βd S.realField L.𝒜c L.Ec x ≤ D K * (C.spacing S.old / C.spacing n * S.Φ.ρ.ρ₀ n)) := by
  obtain ⟨D, hD, H⟩ := forSmall_nearSource_point B hδ
  refine ⟨D, hD, (H.and (forSmall_hasSource B)).mono ?_⟩
  intro K T f c ϖ a C n S ⟨H, hS⟩ L x
  exact ⟨⟨fun y hy ↦ (H (L.member (y * Complex.I)) ((hS L).1 y hy) x).1, (H L.centreValues (hS L).2 x).1⟩, fun hx ↦ ⟨fun y hy ↦ (H (L.member (y * Complex.I)) ((hS L).1 y hy) x).2 hx, (H L.centreValues (hS L).2 x).2 hx⟩⟩

end CoreLean.WilsonLoop

end
