module

public import CoreLean.WilsonLoop.Core.ComponentInterior
public import CoreLean.WilsonLoop.Core.OuterRowSizes
public import CoreLean.WilsonLoop.Core.StepFailedNumbers

/-!
# The size of the comparison of the stages in a component

Core, the proof of `prop:third-configuration`: in a component `X` the configuration of the last stage is compared with the second configuration on the sequence of the second link localised to `X`. The averages differ at the bonds of the box, next to `𝒲₂`, and next to `∂X`. The fields decay with the distance from these bonds. This file has the size at a site.

* `Label.AreSmallOld.mem_outerSeqOn_of_mem_chainOldΩ`: away from `∂X` and from `𝒲₂` the localised sequence has the domains of the old sequence.
* `forSmall_stageWeight`: **the size**: it dominates the differences of the averages with the decay of the fields, and in the interior of `X` it is small in the unit of the layer of the label.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Label Cubes Blocks LatticePaths

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-- **Away from `∂X` and from `𝒲₂` the sequence of the second link localised to a component has the domains of the old sequence** (Core, `def:chain-sequences`(iii)). -/
theorem Label.AreSmallOld.mem_outerSeqOn_of_mem_chainOldΩ {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} (h𝒳 : ℓ.AreSmallOld P 𝒳) (hL : 28 ≤ C.L) (𝔟 : BoundaryParams C G) {X : Finset (C.pi n ℓ.ord_le).Idx}
    {x : Site C.size} (hx : x ∈ ℓ.componentInterior X) (hfar : x ∉ siteNbhd (ℓ.chainNbhd P 𝒳 2) (4 * C.L ^ 𝔟.eMc * C.L ^ P.oldOrder n)) {i : ℕ} (hi : i ≤ n) (hxi : x ∈ ℓ.chainOldΩ P 𝒳 i) :
    x ∈ (h𝒳.outerSeqOn 𝔟 hL ((C.pi n ℓ.ord_le).unionSites X)).Ω i := by
  have hL₁ : 11 ≤ C.L := le_trans (by decide : 11 ≤ 28) hL
  have hp : 1 ≤ C.L ^ n := Nat.one_le_pow _ _ C.L_pos
  have hR : 1 ≤ C.R n := Nat.one_le_pow _ _ C.L_pos
  have hM : 6 * C.L ^ 𝔟.eMc ≤ C.M := by
    have h₁ : C.L ^ (𝔟.eMc + 2) ≤ C.L ^ C.eM := Nat.pow_le_pow_right C.L_pos 𝔟.eMc_add_two_le
    have h₂ : 6 * C.L ^ 𝔟.eMc ≤ C.L ^ (𝔟.eMc + 2) := by
      rw [pow_add, mul_comm]
      exact Nat.mul_le_mul_left _ (le_trans (by decide : 6 ≤ 28 ^ 2) (Nat.pow_le_pow_left hL 2))
    exact h₂.trans h₁
  have hY : x ∈ minimalDomain C.toScales 𝔟.eMc 𝔟.M₁ ((C.pi n ℓ.ord_le).unionSites X) i := by
    refine CubeSystem.mem_minimalDomain_of_le_dinf (C := C) (n := n) (eMc := 𝔟.eMc) (M₁ := 𝔟.M₁) (Y' := (C.pi n ℓ.ord_le).unionSites X) (x := x) (y := x) (m := i) hL₁ 𝔟.M₁_le 𝔟.eMc_add_two_le ℓ.ord_le (fun z hz ↦ ?_) (by rw [dinf_self]; omega) hi
    have h := distGE_componentInterior (ℓ := ℓ) X 1 x hx z (mem_compl.2 hz)
    rw [dinf_comm]
    have h₁ : (4 * C.L ^ 𝔟.eMc + 2) * C.L ^ n ≤ 1 * (C.M * C.R n * C.L ^ n) := by
      rw [one_mul]
      refine Nat.mul_le_mul_right _ (le_trans ?_ (Nat.le_mul_of_pos_right _ hR))
      have : 1 ≤ C.L ^ 𝔟.eMc := Nat.one_le_pow _ _ C.L_pos
      omega
    have h₂ : 1 ≤ (4 * C.L ^ 𝔟.eMc + 2) * C.L ^ n := Nat.mul_pos (by omega) hp
    omega
  change x ∈ cutΩ C.toScales 𝔟.eMc 𝔟.M₁ (ℓ.chainOldΩ P 𝒳) (ℓ.chainOuterRegion P 𝒳) ∅ (P.oldOrder n) i ∩ minimalΩ C.toScales 𝔟.eMc 𝔟.M₁ ((C.pi n ℓ.ord_le).unionSites X) n i
  rw [minimalΩ_of_le (S := C.toScales) (eMc := 𝔟.eMc) (M₁ := 𝔟.M₁) (X := (C.pi n ℓ.ord_le).unionSites X) hi]
  refine mem_inter.2 ⟨?_, hY⟩
  unfold cutΩ
  split_ifs with hih
  · refine mem_inter.2 ⟨hxi, mem_union_left _ ?_⟩
    by_contra hm
    obtain ⟨z, hz, hzx⟩ : ∃ z ∈ (ℓ.chainOuterRegion P 𝒳)ᶜ, dinf z x ≤ 4 * C.L ^ 𝔟.eMc * C.L ^ P.oldOrder n :=
      exists_dinf_le_four_mul_of_notMem_minimalDomain (S := C.toScales) (eMc := 𝔟.eMc) (M₁ := 𝔟.M₁) (m := i) (p := P.oldOrder n)
        (X := ℓ.chainOuterRegion P 𝒳) (x := x) hL₁ 𝔟.M₁_le hih (Nat.add_le_add 𝔟.heMc (hi.trans ℓ.ord_le)) hm
    rw [chainOuterRegion, compl_compl] at hz
    exact hfar (mem_siteNbhd.2 ⟨z, hz, by rwa [dinf_comm]⟩)
  · exact hxi

open OperationFamily

/-- **The size of the comparison of the stages in a component** (Core, the proof of `prop:third-configuration`), for small couplings. The size dominates the numbers `D(ε_n + (a(z)/a_n)ρ_{0,n})` at the sites `z` within `L^n` of the box and the number `D` at the sites next to `∂X`, with the decay of the fields. In the interior of `X`, away from `𝒲₂`, it is in the
unit of the layer `l` of the label at most `β2^{-(n-l)}ρ_{0,l} + Eε_n`. -/
theorem forSmall_stageWeight (B : OperationBase G) {δ : ℝ} (hδ : 0 < δ) {β D : OperationConstants G B → ℝ} (hβ : ∀ K, 0 < β K) (hD : ∀ K, 0 < D K) : ∃ E : OperationConstants G B → ℝ, (∀ K, 0 < E K) ∧ ForSmallOperations B fun {K _ _ _ _ a C n} S ↦
    ∀ X ∈ S.ξ.treated, ∃ κ : Site C.size → ℝ, (∀ x, 0 ≤ κ x) ∧
      (∀ x ∈ (C.pi S.n S.ℓ.ord_le).unionSites X, ∀ z ∈ (C.pi S.n S.ℓ.ord_le).unionSites X, (∃ w ∈ S.ℓ.treatedBox S.ops X, dinf w z ≤ C.L ^ S.n) →
        D K * (a.ε n + (S.A.h𝒳.outerSeqOn S.A.𝔫.toBoundaryParams S.A.hL ((C.pi S.n S.ℓ.ord_le).unionSites X)).spacingAt z / C.spacing n * S.Φ.ρ.ρ₀ n) ≤
          κ x * Real.exp (δ * (S.A.h𝒳.outerSeqOn S.A.𝔫.toBoundaryParams S.A.hL ((C.pi S.n S.ℓ.ord_le).unionSites X)).siteDist (SmallFieldBlocks.bc (S.A.h𝒳.outerSeqOn S.A.𝔫.toBoundaryParams S.A.hL ((C.pi S.n S.ℓ.ord_le).unionSites X)).toDomSeq x) z)) ∧
      (∀ x ∈ (C.pi S.n S.ℓ.ord_le).unionSites X, ∀ z, (∃ y ∉ (C.pi S.n S.ℓ.ord_le).unionSites X, 2 * dinf z y < C.M * C.R n * C.L ^ n + 2 * C.L ^ n) →
        D K ≤ κ x * Real.exp (δ * (S.A.h𝒳.outerSeqOn S.A.𝔫.toBoundaryParams S.A.hL ((C.pi S.n S.ℓ.ord_le).unionSites X)).siteDist (SmallFieldBlocks.bc (S.A.h𝒳.outerSeqOn S.A.𝔫.toBoundaryParams S.A.hL ((C.pi S.n S.ℓ.ord_le).unionSites X)).toDomSeq x) z)) ∧
      ∀ x ∈ S.ℓ.componentInterior X, κ x ≤ E K * (a.ε n + S.Φ.ρ.ρ₀ n) ∧
        (x ∉ siteNbhd (S.ℓ.chainNbhd S.ops S.ξ.treated 2) (4 * C.L ^ S.A.𝔫.toBoundaryParams.eMc * C.L ^ S.old) → (S.A.h𝒳.chainOldSeq S.A.hL).spacingAt x = (S.A.h𝒳.outerSeqOn S.A.𝔫.toBoundaryParams S.A.hL ((C.pi S.n S.ℓ.ord_le).unionSites X)).spacingAt x) ∧
        S.ℓ.toDomainSeq.spacingAt x ≤ (S.A.h𝒳.chainOldSeq S.A.hL).spacingAt x ∧
          S.ℓ.toDomainSeq.spacingAt x / (S.A.h𝒳.chainOldSeq S.A.hL).spacingAt x * κ x ≤
            β K * (2⁻¹ ^ (n - S.ℓ.toDomainSeq.toDomSeq.sc x) * S.Φ.ρ.ρ₀ (S.ℓ.toDomainSeq.toDomSeq.sc x)) + E K * a.ε n := by
  have hBL : (0 : ℝ) < B.L := by exact_mod_cast (show 0 < 28 by norm_num).trans_le B.hL
  have hδ₈ : 0 < δ / 8 := by linarith only [hδ]
  -- the constants
  obtain ⟨F, hF⟩ : ∃ F : ℝ, F = 4 * (B.L : ℝ) ^ 2 * Real.exp (2 * δ) := ⟨_, rfl⟩
  have hF₀ : 0 < F := hF ▸ by positivity
  obtain ⟨A₂, hA₂⟩ : ∃ A₂ : OperationConstants G B → ℝ, ∀ K, A₂ K = D K * Real.exp (δ / 8) * F := ⟨_, fun _ ↦ rfl⟩
  have hA₂₀ (K : OperationConstants G B) : 0 < A₂ K := by
    rw [hA₂]
    exact mul_pos (mul_pos (hD K) (Real.exp_pos _)) hF₀
  have hE₈ : 0 < 1 + 1 / (δ / 8) := by positivity
  -- the decay over the width of a cube
  have hbd : ForSmallOperations B fun {_ _ _ _ _ a C n} _ ↦ Real.exp (-(δ / 2 * ((C.M : ℝ) * C.R n))) ≤ a.ε n := by
    refine ⟨0, 1, fun _ ↦ 1, one_pos, fun _ ↦ one_pos, fun K _ _ _ ↦ ⟨1, 1, 1, le_rfl, one_pos, one_pos, fun T f c ϖ _ _ _ _ h₁ h₂ h₃ ↦ ?_⟩⟩
    have hp : 0 < T.p₀ := by linarith only [h₁]
    have hL₁ : 1 ≤ B.L := (by norm_num : 1 ≤ 28).trans B.hL
    refine ((forSmall_collar T hp (L := B.L) (M := B.L ^ K.e) hL₁ (Nat.one_le_pow _ _ hL₁) (c := δ / (2 * B.L)) (τ := 1) (by positivity) one_pos (ν := 0) le_rfl).and
      (forSmall_basic T hp (by linarith only [h₁, h₂]) h₃ one_pos 0)).mono fun a C h n S _ _ _ ↦ ?_
    obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have h : S.old < n := S.lt; omega⟩
    have hmk : m < C.k := by
      have h' : n ≤ C.k := S.ℓ.ord_le
      omega
    have hCM : C.M = B.L ^ K.e := by
      rw [CubeSystem.M, S.hCL, S.hCe]
    have h₄ := (h.1 S.hCL hCM m hmk).2.2
    have hε : 0 < a.ε m ∧ a.ε m ≤ 1 := ⟨(h.2.1 m hmk.le).2.2.1, (h.2.2.1 m hmk.le).2.1⟩
    have hx : (1 : ℝ) ≤ ((C.L * C.M * C.R (m + 1) : ℕ) : ℝ) ^ 4 := one_le_pow₀ (by exact_mod_cast Nat.mul_pos (Nat.mul_pos C.L_pos (pow_pos C.L_pos _)) (pow_pos C.L_pos _))
    have h₅ : Real.exp (-(δ / (2 * B.L) * ((C.L * C.M * C.R (m + 1) : ℕ) : ℝ))) ≤ 1 * a.ε m ^ 2 := (le_mul_of_one_le_left (Real.exp_pos _).le hx).trans h₄
    have h₆ : δ / (2 * B.L) * ((C.L * C.M * C.R (m + 1) : ℕ) : ℝ) = δ / 2 * ((C.M : ℝ) * C.R (m + 1)) := by
      push_cast
      rw [S.hCL]
      field_simp
    rw [h₆, one_mul] at h₅
    rw [hm]
    refine h₅.trans (le_trans ?_ (h.2.2.2.1 m (m + 1) (Nat.le_succ m) hmk))
    rw [pow_two]
    exact mul_le_of_le_one_right hε.1.le hε.2
  refine ⟨fun K ↦ D K * Real.exp (4 * δ) + A₂ K, fun K ↦ add_pos (mul_pos (hD K) (Real.exp_pos _)) (hA₂₀ K), ?_⟩
  refine ((((forSmall_radiusKernel B).and (forSmall_threshold_pos B)).and (forSmall_constants B (16 * Real.log B.L / δ) one_pos)).and (((forSmall_sizes B (δ := fun _ ↦ 1) fun _ ↦ one_pos).and hbd).and
    (forSmall_boxes B fun K ↦ (1 + 1 / (δ / 8)) * (A₂ K / β K + 1) ^ 2))).mono fun {K _ _ _ _ a C n} S ⟨⟨⟨hker, hε₀⟩, _, hϱ, _⟩, ⟨⟨_, _, hsz⟩, hbd⟩, hR⟩ X hX ↦ ?_
  have hD₀ := hD K
  have hA₀ := hA₂₀ K
  have hL₁ : (1 : ℝ) ≤ C.L := by exact_mod_cast C.L_pos
  have hLn : (0 : ℝ) < (C.L : ℝ) ^ n := by positivity
  have hρ₀ (i : ℕ) : 0 ≤ S.Φ.ρ.ρ₀ i := S.hΦ.valid.ρ₀_nonneg i
  have hE₄ : 1 ≤ Real.exp (4 * δ) := Real.one_le_exp (by linarith only [hδ])
  -- the sequences
  obtain ⟨W, hW⟩ : ∃ W, W = S.A.h𝒳.outerSeqOn S.A.𝔫.toBoundaryParams S.A.hL ((C.pi S.n S.ℓ.ord_le).unionSites X) := ⟨_, rfl⟩
  obtain ⟨O, hO⟩ : ∃ O, O = S.A.h𝒳.chainOldSeq S.A.hL := ⟨_, rfl⟩
  have hWO (i : ℕ) : W.Ω i ⊆ O.Ω i := by
    rw [hW, hO]
    exact (S.A.h𝒳.secondSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi S.n S.ℓ.ord_le).unionSites X)).Ω_subset i
  have hWn : W.Ω (n + 1) = ∅ := by
    rw [hW]
    exact DomainSeq.localisedSeq_Ω_of_lt n.lt_succ_self
  have hOW (x z : Site C.size) : O.siteDist x z ≤ W.siteDist x z := DomainSeq.siteDist_le_of_Ω_subset (D := O) (D' := W) hWO x z
  have hbc (x z : Site C.size) : W.siteDist x z ≤ W.siteDist (SmallFieldBlocks.bc W.toDomSeq x) z + 2 := by
    have h₁ := W.siteDist_triangle x (SmallFieldBlocks.bc W.toDomSeq x) z
    have h₂ := W.siteDist_bc_le x
    linarith only [h₁, h₂]
  have hsc (z : Site C.size) : (S.A.h𝒳.chainNewSeq S.A.hL).toDomSeq.sc z ≤ n := by
    by_contra h
    have h' : z ∈ (S.A.h𝒳.chainNewSeq S.A.hL).Ω (n + 1) := (DomainSeq.mem_toDomSeq_Ω (S.A.h𝒳.chainNewSeq S.A.hL)).1 (((S.A.h𝒳.chainNewSeq S.A.hL).toDomSeq.mem_iff z (n + 1)).2 (by omega))
    rw [Label.AreSmallOld.chainNewSeq_Ω, chainNewΩ, ite_eq_right (by omega)] at h'
    exact notMem_empty z h'
  -- the profile
  have hlog₀ : Real.log 4 ≤ Real.log C.L := Real.log_le_log (by norm_num) (by exact_mod_cast (show 4 ≤ 28 by norm_num).trans S.A.hL)
  have hlog : 16 * Real.log C.L ≤ δ * (C.L : ℝ) ^ C.eM := by
    rw [div_le_iff₀' hδ, ← S.hCL] at hϱ
    refine hϱ.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL₁ (S.heMc.trans ?_)) hδ.le)
    have h := C.eM₂_add_two_le
    omega
  have hp : 0 ≤ δ * (C.L : ℝ) ^ C.eM := mul_nonneg hδ.le (by positivity)
  have hlog₁ : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hprof (x y : Site C.size) (d : ℝ) (hd : (S.A.h𝒳.chainNewSeq S.A.hL).siteDist x y ≤ d) : Real.exp (-(δ / 8) * d) * S.A.h𝒳.layerProfile S.A.hL S.Φ.ρ.ρ₀ y ≤ 4 * S.A.h𝒳.layerProfile S.A.hL S.Φ.ρ.ρ₀ x :=
    hker (S.A.h𝒳.chainNewSeq S.A.hL) hδ₈.le (by push_cast; linarith only [hlog, hlog₀, hlog₁, hp]) x y (hsc x) (hsc y) d hd
  obtain ⟨p, hp'⟩ : ∃ p : Site C.size → ℝ, p = S.A.h𝒳.sourceProfile S.A.hL S.Φ.ρ.ρ₀ (δ / 8) 0 (A₂ K) := ⟨_, rfl⟩
  have hp₀ (x : Site C.size) : 0 ≤ p x := hp' ▸ S.A.h𝒳.sourceProfile_nonneg S.A.hL hρ₀ le_rfl hA₀.le x
  classical
  obtain ⟨κ, hκ⟩ : ∃ κ : Site C.size → ℝ, ∀ x, κ x = D K * Real.exp (4 * δ) * a.ε n + p x + if ∃ y ∉ (C.pi S.n S.ℓ.ord_le).unionSites X, dinf x y < C.M * C.R n * C.L ^ n then D K else 0 := ⟨_, fun _ ↦ rfl⟩
  have hε₁ : 0 < D K * Real.exp (4 * δ) * a.ε n := mul_pos (mul_pos hD₀ (Real.exp_pos _)) hε₀
  have hif (x : Site C.size) : 0 ≤ if ∃ y ∉ (C.pi S.n S.ℓ.ord_le).unionSites X, dinf x y < C.M * C.R n * C.L ^ n then D K else 0 := by
    split_ifs
    exacts [hD₀.le, le_rfl]
  have hκ₀ (x : Site C.size) : 0 ≤ κ x := by
    rw [hκ]
    have h₁ := hp₀ x
    have h₂ := hif x
    linarith only [h₁, h₂, hε₁]
  refine ⟨κ, hκ₀, fun x hx z hz ⟨w, hw, hwz⟩ ↦ ?_, fun x hx z ⟨y, hy, hyz⟩ ↦ ?_, fun x hx ↦ ?_⟩
  · -- the box
    rw [← hW]
    obtain ⟨d, hd⟩ : ∃ d, d = W.siteDist (SmallFieldBlocks.bc W.toDomSeq x) z := ⟨_, rfl⟩
    rw [← hd]
    have hd₀ : 0 ≤ d := hd ▸ W.siteDist_nonneg _ _
    have he : 1 ≤ Real.exp (δ * d) := Real.one_le_exp (mul_nonneg hδ.le hd₀)
    have hzr : z ∈ S.ℓ.treatedRegion S.ξ.treated := mem_treatedRegion.2 ⟨X, hX, hz⟩
    have hWz : W.spacingAt z ≤ O.spacingAt z := DomainSeq.spacingAt_le_of_Ω_subset (D := O) (D' := W) hWO z
    have hs₀ : 0 < C.spacing n := C.spacing_pos n
    -- the profile at `z`
    have hbox : Real.exp (-(δ / 8)) ≤ S.ℓ.boxDecay S.ops S.ξ.treated (δ / 8) z := by
      refine le_trans (Real.exp_le_exp.2 (neg_le_neg ?_)) (exp_le_boxDecay (z := w) (mem_biUnion.2 ⟨X, hX, hw⟩))
      refine mul_le_of_le_one_right hδ₈.le ((div_le_one hLn).2 ?_)
      rw [dinf_comm]
      exact_mod_cast hwz
    have hnew : (S.A.h𝒳.chainNewSeq S.A.hL).spacingAt z = C.spacing n := congrArg C.spacing (S.A.h𝒳.sc_chainNewSeq_of_mem S.A.hL hzr)
    have hpz : D K * (W.spacingAt z / C.spacing n * S.Φ.ρ.ρ₀ n) * F ≤ p z := by
      rw [hp', Label.AreSmallOld.sourceProfile, S.A.h𝒳.layerProfile_of_mem S.A.hL hzr, zero_add, hnew, ← hO, mul_assoc (A₂ K * _)]
      have h₁ : W.spacingAt z / C.spacing n * S.Φ.ρ.ρ₀ n ≤ O.spacingAt z / C.spacing n * S.Φ.ρ.ρ₀ n := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hWz hs₀.le) (hρ₀ n)
      have h₂ : 0 ≤ O.spacingAt z / C.spacing n * S.Φ.ρ.ρ₀ n := mul_nonneg (div_nonneg (O.spacingAt_pos z).le hs₀.le) (hρ₀ n)
      have h₃ : D K * F ≤ A₂ K * S.ℓ.boxDecay S.ops S.ξ.treated (δ / 8) z := by
        refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hbox hA₀.le)
        rw [hA₂, mul_right_comm, mul_assoc (D K), ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      calc D K * (W.spacingAt z / C.spacing n * S.Φ.ρ.ρ₀ n) * F = D K * F * (W.spacingAt z / C.spacing n * S.Φ.ρ.ρ₀ n) := mul_right_comm _ _ _
        _ ≤ D K * F * (O.spacingAt z / C.spacing n * S.Φ.ρ.ρ₀ n) := mul_le_mul_of_nonneg_left h₁ (mul_pos hD₀ hF₀).le
        _ ≤ _ := mul_le_mul_of_nonneg_right h₃ h₂
    -- the kernel
    have hk : p z ≤ F * (p x * Real.exp (δ * d)) := by
      have h := S.A.h𝒳.exp_mul_sourceProfile_le S.A.hL (r := δ) (s := δ) (A := 0) (B := A₂ K) (x := x) (y := z) (d := d + 2) hδ (hlog.trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) (by norm_num)) hδ.le)) hρ₀ hprof le_rfl hA₀.le
        (hO ▸ (hOW x z).trans (hd ▸ hbc x z)) (by linarith only [hδ])
      rw [← hp'] at h
      have h' := mul_le_mul_of_nonneg_left h (Real.exp_pos (δ * (d + 2))).le
      rw [← mul_assoc, ← Real.exp_add, show δ * (d + 2) + -δ * (d + 2) = 0 by ring, Real.exp_zero, one_mul, mul_add, Real.exp_add, S.hCL] at h'
      refine h'.trans (le_of_eq ?_)
      rw [hF, mul_comm δ 2]
      ring
    have h₁ : D K * (W.spacingAt z / C.spacing n * S.Φ.ρ.ρ₀ n) ≤ p x * Real.exp (δ * d) := by
      have h := hpz.trans hk
      rw [mul_comm F] at h
      exact le_of_mul_le_mul_right h hF₀
    have h₂ : D K * a.ε n ≤ D K * Real.exp (4 * δ) * a.ε n * Real.exp (δ * d) :=
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hD₀.le hE₄) hε₀.le).trans (le_mul_of_one_le_right hε₁.le he)
    have h₃ : 0 ≤ (if ∃ y ∉ (C.pi S.n S.ℓ.ord_le).unionSites X, dinf x y < C.M * C.R n * C.L ^ n then D K else 0) * Real.exp (δ * d) := mul_nonneg (hif x) (Real.exp_pos _).le
    rw [hκ, add_mul, add_mul, mul_add]
    linarith only [h₁, h₂, h₃]
  · -- the boundary of `X`
    rw [← hW]
    obtain ⟨d, hd⟩ : ∃ d, d = W.siteDist (SmallFieldBlocks.bc W.toDomSeq x) z := ⟨_, rfl⟩
    rw [← hd]
    have hd₀ : 0 ≤ d := hd ▸ W.siteDist_nonneg _ _
    have he : 1 ≤ Real.exp (δ * d) := Real.one_le_exp (mul_nonneg hδ.le hd₀)
    by_cases hP : ∃ y ∉ (C.pi S.n S.ℓ.ord_le).unionSites X, dinf x y < C.M * C.R n * C.L ^ n
    · have h₁ : D K ≤ κ x := by
        rw [hκ, ite_eq_left hP]
        have h₂ := hp₀ x
        linarith only [h₂, hε₁]
      exact h₁.trans (le_mul_of_one_le_right (hκ₀ x) he)
    have hxy : C.M * C.R n * C.L ^ n ≤ dinf x y := not_lt.1 fun h ↦ hP ⟨y, hy, h⟩
    have h₁ : C.M * C.R n * C.L ^ n ≤ 2 * dinf x z + 2 * C.L ^ n := by
      have h := dinf_triangle x z y
      omega
    have h₂ : (C.M : ℝ) * C.R n / 2 - 1 ≤ W.siteDist x z := by
      refine le_trans ?_ (W.d1_div_pow_le_siteDist hWn x z)
      rw [le_div_iff₀ hLn]
      have h₃ : (C.M : ℝ) * C.R n * (C.L : ℝ) ^ n ≤ 2 * (dinf x z : ℝ) + 2 * (C.L : ℝ) ^ n := by exact_mod_cast h₁
      have h₄ : (dinf x z : ℝ) ≤ d1 x z := by exact_mod_cast dinf_le_d1 x z
      linarith only [h₃, h₄]
    have h₃ : (C.M : ℝ) * C.R n / 2 - 3 ≤ d := by
      have h := hbc x z
      rw [← hd] at h
      linarith only [h, h₂]
    have h₄ : D K ≤ D K * Real.exp (4 * δ) * a.ε n * Real.exp (δ * d) := by
      have h₅ : 1 ≤ Real.exp (4 * δ) * a.ε n * Real.exp (δ * d) := by
        have h₆ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbd (Real.exp_pos (4 * δ)).le) (Real.exp_pos (δ * d)).le
        refine le_trans ?_ h₆
        rw [← Real.exp_add, ← Real.exp_add]
        refine Real.one_le_exp ?_
        have h₇ := mul_le_mul_of_nonneg_left h₃ hδ.le
        linarith only [h₇, hδ]
      have h := mul_le_mul_of_nonneg_left h₅ hD₀.le
      rw [mul_one] at h
      exact h.trans (le_of_eq (by ring))
    refine h₄.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
    rw [hκ]
    have h₅ := hp₀ x
    have h₆ := hif x
    linarith only [h₅, h₆]
  · -- the interior of `X`
    rw [← hW]
    have hP : ¬ ∃ y ∉ (C.pi S.n S.ℓ.ord_le).unionSites X, dinf x y < C.M * C.R n * C.L ^ n := fun ⟨y, hy, h⟩ ↦ by
      have h' := distGE_componentInterior (ℓ := S.ℓ) X 1 x hx y (mem_compl.2 hy)
      rw [one_mul] at h'
      change C.M * C.R n * C.L ^ n ≤ dinf x y - 1 at h'
      have hpos : 0 < C.M * C.R n * C.L ^ n := Nat.mul_pos (Nat.mul_pos (pow_pos C.L_pos _) (pow_pos C.L_pos _)) (pow_pos C.L_pos _)
      omega
    have hOx (hfar : x ∉ siteNbhd (S.ℓ.chainNbhd S.ops S.ξ.treated 2) (4 * C.L ^ S.A.𝔫.toBoundaryParams.eMc * C.L ^ S.old)) : O.spacingAt x = W.spacingAt x := by
      refine le_antisymm (C.toScales.spacing_monotone ?_) (DomainSeq.spacingAt_le_of_Ω_subset (D := O) (D' := W) hWO x)
      have h : x ∈ S.ℓ.chainOldΩ S.ops S.ξ.treated (O.toDomSeq.sc x) := by
        have h' := (DomainSeq.mem_toDomSeq_Ω O).1 (O.toDomSeq.mem_sc x)
        rw [hO] at h' ⊢
        exact h'
      refine (W.toDomSeq.mem_iff x _).1 ((DomainSeq.mem_toDomSeq_Ω W).2 ?_)
      rw [hW]
      refine S.A.h𝒳.mem_outerSeqOn_of_mem_chainOldΩ S.A.hL S.A.𝔫.toBoundaryParams hx hfar (not_lt.1 fun h' ↦ ?_) h
      rw [chainOldΩ_of_gt h'] at h
      exact notMem_empty x h
    have hℓO : S.ℓ.toDomainSeq.spacingAt x ≤ O.spacingAt x := by
      rw [hO]
      exact DomainSeq.spacingAt_le_of_Ω_subset (D := S.A.h𝒳.chainOldSeq S.A.hL) (D' := S.ℓ.toDomainSeq) (fun i ↦ S.A.h𝒳.Ω_subset_chainOldΩ i) x
    have hκx : κ x = D K * Real.exp (4 * δ) * a.ε n + p x := by rw [hκ, ite_eq_right hP, add_zero]
    have hxr : x ∈ S.ℓ.treatedRegion S.ξ.treated := mem_treatedRegion.2 ⟨X, hX, componentInterior_subset X hx⟩
    have hnew : (S.A.h𝒳.chainNewSeq S.A.hL).spacingAt x = C.spacing n := congrArg C.spacing (S.A.h𝒳.sc_chainNewSeq_of_mem S.A.hL hxr)
    have hpx : p x ≤ A₂ K * S.Φ.ρ.ρ₀ n := by
      rw [hp', Label.AreSmallOld.sourceProfile, S.A.h𝒳.layerProfile_of_mem S.A.hL hxr, zero_add, hnew, ← hO]
      have hOn : O.spacingAt x ≤ C.spacing n := by
        rw [← hnew, hO]
        exact DomainSeq.spacingAt_le_of_Ω_subset (D := S.A.h𝒳.chainNewSeq S.A.hL) (D' := S.A.h𝒳.chainOldSeq S.A.hL) (fun i ↦ by rw [Label.AreSmallOld.chainNewSeq_Ω]; exact Label.chainOldΩ_subset_chainNewΩ (ℓ := S.ℓ) i) x
      have hb₁ : S.ℓ.boxDecay S.ops S.ξ.treated (δ / 8) x ≤ 1 := boxDecay_le_one hδ₈.le
      have hb₀ : 0 ≤ S.ℓ.boxDecay S.ops S.ξ.treated (δ / 8) x := boxDecay_nonneg
      refine mul_le_mul_of_nonneg_right ?_ (hρ₀ n)
      exact (mul_le_of_le_one_right (mul_nonneg hA₀.le hb₀) ((div_le_one (C.spacing_pos n)).2 hOn)).trans (mul_le_of_le_one_right hA₀.le hb₁)
    rw [← hO]
    refine ⟨?_, hOx, hℓO, ?_⟩
    · dsimp only
      rw [hκx]
      have h₁ : 0 ≤ D K * Real.exp (4 * δ) * S.Φ.ρ.ρ₀ n := mul_nonneg (mul_pos hD₀ (Real.exp_pos _)).le (hρ₀ n)
      have h₂ := mul_pos hA₀ hε₀
      linarith only [hpx, h₁, h₂]
    rw [hκx, mul_add, add_comm]
    have hw₀ : 0 < A₂ K / β K + 1 := add_pos (div_pos hA₀ (hβ K)) one_pos
    have h := S.A.h𝒳.labelUnit_mul_sourceProfile_le S.A.hL (c := δ / 8) (ϱ := (1 + 1 / (δ / 8)) * (A₂ K / β K + 1) ^ 2) (A := 0) (B := A₂ K) hδ₈ (by positivity) hR hρ₀ S.hΦ.valid.growth₀ le_rfl hA₀.le x
    have hs : Real.sqrt ((1 + 1 / (δ / 8)) / ((1 + 1 / (δ / 8)) * (A₂ K / β K + 1) ^ 2)) = 1 / (A₂ K / β K + 1) := by
      rw [div_mul_cancel_left₀ hE₈.ne', ← one_div, Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq hw₀.le]
    rw [hs, ← hp', ← hO, zero_add] at h
    have h₁ : A₂ K * (1 / (A₂ K / β K + 1)) ≤ β K := by
      rw [mul_one_div, div_le_iff₀ hw₀, mul_add, mul_one, mul_div_cancel₀ _ (hβ K).ne']
      linarith only [hβ K]
    refine add_le_add (h.trans (mul_le_mul_of_nonneg_right h₁ (mul_nonneg (by positivity) (hρ₀ _)))) ?_
    refine (mul_le_of_le_one_left hε₁.le ((div_le_one (O.spacingAt_pos x)).2 hℓO)).trans ?_
    dsimp only
    have h₂ := mul_pos hA₀ hε₀
    linarith only [h₂]

end CoreLean.WilsonLoop

end
