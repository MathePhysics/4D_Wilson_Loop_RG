module

public import CoreLean.WilsonLoop.Core.ContinuedPlaquettes

/-!
# The third configuration on the reading neighbourhood

Core, `lem:last-test-background`(i), `lem:third-gauge-regular`.

* `forSmall_readingCentre`: the plaquettes and the current of the real third configuration near the old regions, and where it is compared with the gauge field of the argument.
-/

@[expose] public section

open Filter Topology Metric Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Label Cubes Lattices SeqDom PairConcrete SequenceAverages RetainedVariational ParamExp LatticePaths OperationFamily

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {B : OperationBase G} {K : OperationConstants G B} {T : ThresholdData} {f c ϖ : ℝ} {a : StepNumbers} {C : CubeSystem} {n : ℕ}

/-- The bounds of the argument with a part of the room increase with the layer. -/
theorem OperationFamily.numbers_monotone (S : OperationFamily G K T f c ϖ a C n) (hmono : ∀ i j, i ≤ j → S.Φ.ρ.ρ₀ i ≤ S.Φ.ρ.ρ₀ j) : Monotone fun j ↦ (S.Φ.ρ.factor .strict n j + 2⁻¹ ^ (n - j) / 128) * S.Φ.ρ.reg j := fun i j hij ↦ by
  have hreg (j : ℕ) : S.Φ.ρ.reg j = ϖ * S.Φ.ρ.ρ₀ j := by
    rw [S.hρ]
    rfl
  have hϖ : 0 < ϖ := K.hϖ₀.trans_le S.hϖ
  have hr (j : ℕ) : 0 ≤ S.Φ.ρ.reg j := by
    rw [hreg]
    exact mul_nonneg hϖ.le (S.hΦ.valid.ρ₀_nonneg j)
  have hrij : S.Φ.ρ.reg i ≤ S.Φ.ρ.reg j := by
    rw [hreg, hreg]
    exact mul_le_mul_of_nonneg_left (hmono i j hij) hϖ.le
  have hp : (2⁻¹ : ℝ) ^ (n - i) ≤ 2⁻¹ ^ (n - j) := pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.sub_le_sub_left hij n)
  have hp₀ : (0 : ℝ) < 2⁻¹ ^ (n - j) := by positivity
  have e (j : ℕ) : S.Φ.ρ.factor .strict n j = 1 / 2 * (1 - 1 / 8 * (1 - (2⁻¹ : ℝ) ^ (n - j))) := by
    rw [S.hρ]
    rfl
  have hf : S.Φ.ρ.factor .strict n i + 2⁻¹ ^ (n - i) / 128 ≤ S.Φ.ρ.factor .strict n j + 2⁻¹ ^ (n - j) / 128 := by
    rw [e, e]
    linarith only [hp]
  exact mul_le_mul hf hrij (hr i) (by linarith only [(S.factor_strict_mem n j).1, hp₀])

/-- **The third configuration on the reading neighbourhood** (Core, `lem:last-test-background`(i), `lem:third-gauge-regular`). Near the old regions it is regular with a small part of the numbers. Where it is compared with the gauge field of the argument, its plaquettes have the bounds of the argument with a part of the room.
It is critical, hence its current at a site near the reading set is bounded by its plaquettes around the site. -/
theorem forSmall_readingCentre [ConnectedSpace G.carrier] (B : OperationBase G) : ForSmallOperations B fun {K _ _ _ _ _ C n} S ↦ S.HasCentreComponents → S.HasThirdField →
    (∀ l ≤ n, ∀ (μ ν : Fin 4) (x : Site C.size), μ ≠ ν → plaqCorners x μ ν ⊆ S.near ∩ S.A.readingNbhd → x ∈ S.ℓ.Ω l →
      hs ((plaq S.link.field.toConfig μ ν x : Matrix (Fin N) (Fin N) ℂ) - 1) ≤ S.Φ.ρ.reg l / 16 * (C.spacing 0 / C.spacing l) ^ 2) ∧
    (∀ l ≤ n, ∀ (μ : Fin 4) (x : Site C.size), (μ, x) ∈ innerBondsIn (S.near ∩ S.A.readingNbhd) → x ∈ S.ℓ.Ω l →
      C.spacing l ^ 3 * ‖CoreLean.current (C.spacing 0 : ℂ) S.Φ.c.hG S.link.field.toConfig μ x‖ ≤ S.Φ.ρ.reg l / 16) ∧
    ∀ (g : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) (𝔥 : Form1 N C.size) (κ : ℝ), S.IsReadingComparison g 𝔥 κ → 0 ≤ κ → (1 + 42 * (C.L : ℝ) ^ 6) * κ ≤ 1 / 512 → 10 * ((1 + 42 * (C.L : ℝ) ^ 6) * κ) ≤ K.ϖ₀ / 256 →
      (∀ l ≤ n, ∀ (μ ν : Fin 4) (x : Site C.size), μ ≠ ν → plaqCorners x μ ν ⊆ S.A.readingNbhd ∩ S.ℓ.support → x ∈ S.ℓ.Ω l →
        hs ((plaq S.link.field.toConfig μ ν x : Matrix (Fin N) (Fin N) ℂ) - 1) ≤ (S.Φ.ρ.factor .strict n l + 2⁻¹ ^ (n - l) / 128) * S.Φ.ρ.reg l * (C.spacing 0 / C.spacing l) ^ 2) ∧
      ∀ χ : Site C.size → ℝ, S.IsReadingCutoff χ → ∀ (μ : Fin 4) (x : Site C.size), (μ, x) ∈ innerBondsIn S.ℓ.support → χ x ≠ 0 → 1 ≤ S.ℓ.toDomainSeq.toDomSeq.sc x →
        C.spacing (S.ℓ.toDomainSeq.toDomSeq.sc x) ^ 3 * ‖CoreLean.current (C.spacing 0 : ℂ) S.Φ.c.hG S.link.field.toConfig μ x‖ ≤
          K.Kreg / 2 * ((S.Φ.ρ.factor .strict n (S.ℓ.toDomainSeq.toDomSeq.sc x) + 2⁻¹ ^ (n - S.ℓ.toDomainSeq.toDomSeq.sc x) / 128) * S.Φ.ρ.reg (S.ℓ.toDomainSeq.toDomSeq.sc x)) := by
  choose c₁ hc₁ Hcur using fun K : OperationConstants G B ↦ K.hcur.1
  have hsN : 0 < Real.sqrt N := Real.sqrt_pos.2 (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N))
  refine ((((forSmall_readingRegular B).and (forSmall_regNumber B (δ := c₁) hc₁)).and ((forSmall_regNumber B (δ := fun K ↦ K.ϖ₀) fun K ↦ K.hϖ₀).and (forSmall_regNumber B (δ := fun _ ↦ 1 / (512 * Real.sqrt N)) fun _ ↦ by positivity))).and
    ((forSmall_radiusMono B).and (forSmall_constants B 0 (c₀ := B.Kₘ.a₁v) B.Kₘ.a₁v_pos))).mono ?_
  intro K T f c ϖ a C n S ⟨⟨⟨hrr, hrc⟩, hrϖ, hrN⟩, hmono, hMc, _, hεa⟩ hcc hthird
  have hL : 28 ≤ C.L := S.A.hL
  obtain ⟨m, hm⟩ : ∃ m, m = C.L ^ S.A.𝔫.toBoundaryParams.eMc := ⟨_, rfl⟩
  have hm₁ : 1 ≤ m := by rw [hm]; exact Nat.one_le_pow _ _ C.L_pos
  have hp₁ (j : ℕ) : 1 ≤ C.L ^ j := Nat.one_le_pow _ _ C.L_pos
  have heMc : S.A.𝔫.toBoundaryParams.eMc + 2 ≤ C.eM := S.A.𝔫.toBoundaryParams.eMc_add_two_le
  have hg : S.A.IsPieceGeometry := S.hv.geometry
  have hst : S.A.IsPieceStage S.D := (S.h𝒟 S.D S.hD).1
  obtain ⟨hD₁, -⟩ := hg.outerStageDomains (D := S.D) hst
  have hr₀ (l : ℕ) : 0 ≤ S.Φ.ρ.reg l := S.hΦ.valid.reg_nonneg l
  have hreg (j : ℕ) : S.Φ.ρ.reg j = ϖ * S.Φ.ρ.ρ₀ j := by
    rw [S.hρ]
    rfl
  have hR (x : Site C.size) : S.siteRadius x ≤ 1 := by
    refine (S.siteRadius_le x).trans ?_
    have h' : K.ϖ₀ * S.Φ.ρ.ρ₀ (S.ℓ.toDomainSeq.toDomSeq.sc x) ≤ K.ϖ₀ * 1 := by
      rw [mul_one]
      refine (mul_le_mul_of_nonneg_right S.hϖ (S.hΦ.valid.ρ₀_nonneg _)).trans ?_
      rw [← hreg]
      exact hrϖ _
    exact le_of_mul_le_mul_left h' K.hϖ₀
  have hregN (i : ℕ) : Real.sqrt N * S.Φ.ρ.reg i ≤ 1 / 512 := by
    have h := mul_le_mul_of_nonneg_left (hrN i) hsN.le
    refine h.trans_eq ?_
    field_simp
  have hnum₀ (l : ℕ) : S.Φ.ρ.reg l / 16 ≤ (S.Φ.ρ.factor .strict n l + 2⁻¹ ^ (n - l) / 128) * S.Φ.ρ.reg l := by
    have h₁ : (0 : ℝ) < 2⁻¹ ^ (n - l) := by positivity
    have h₂ : 1 / 16 * S.Φ.ρ.reg l ≤ (S.Φ.ρ.factor .strict n l + 2⁻¹ ^ (n - l) / 128) * S.Φ.ρ.reg l := mul_le_mul_of_nonneg_right (by linarith only [h₁, (S.factor_strict_mem n l).1]) (hr₀ l)
    linarith only [h₂]
  -- near the old regions
  have hregular := hrr hcc hthird (fun i ↦ C.toScales.toTorus (S.ℓ.Ω i)) (fun _ ↦ rfl) (S.near ∩ S.A.readingNbhd) (C.toScales.toTorus (S.near ∩ S.A.readingNbhd)) rfl Finset.Subset.rfl
  have hfine : RetainedSmallField.fineSet S.Φ.D₀.toSeqDom (C.toScales.toTorus (S.near ∩ S.A.readingNbhd)) = Site.cast S.Φ.D₀.size_eq_N0 '' ((S.near ∩ S.A.readingNbhd : Finset (Site C.size)) : Set (Site C.size)) := S.Φ.D₀.ef_preimage_toTorus _
  have hplaqN : ∀ l ≤ n, ∀ (μ ν : Fin 4) (x : Site C.size), μ ≠ ν → plaqCorners x μ ν ⊆ S.near ∩ S.A.readingNbhd → x ∈ S.ℓ.Ω l →
      hs ((plaq S.link.field.toConfig μ ν x : Matrix (Fin N) (Fin N) ℂ) - 1) ≤ S.Φ.ρ.reg l / 16 * (C.spacing 0 / C.spacing l) ^ 2 := fun l hl μ ν x hμν hc hx ↦ by
    have h := hregular.plaq l hl μ ν (x.cast S.Φ.D₀.size_eq_N0) hμν (S.Φ.D₀.ef_cast_mem_toTorus_iff.2 hx) ((plaqIn_fineSet_cast_iff hfine).2 hc)
    rwa [plaq_cast, S.Φ.D₀.a0_toSeqDom, S.Φ.D₀.sp_toSeqDom] at h
  refine ⟨hplaqN, fun l hl μ x hb hx ↦ ?_, fun g 𝔥 κ H hκ₀ hE ht ↦ ?_⟩
  · have h := hregular.current l hl μ (x.cast S.Φ.D₀.size_eq_N0) (S.Φ.D₀.ef_cast_mem_toTorus_iff.2 hx) ((isInteriorBond_fineSet_cast_iff hfine).2 hb)
    rwa [S.Φ.D₀.sp_toSeqDom, S.Φ.D₀.aC_toSeqDom, current_cast] at h
  -- the plaquettes on the reading neighbourhood
  have hY₁ {z : Site C.size} (hz : z ∈ S.A.readingNbhd) : z ∈ S.D.Y₁ := by
    rw [hD₁]
    by_contra h
    have h' : (4 * C.L ^ S.A.𝔫.toBoundaryParams.eMc + 2) * C.L ^ n < dinf z z := hg.readingMargin hz z h
    rw [dinf_self] at h'
    exact absurd h' (Nat.not_lt_zero _)
  have hplaq : ∀ l ≤ n, ∀ (μ ν : Fin 4) (x : Site C.size), μ ≠ ν → plaqCorners x μ ν ⊆ S.A.readingNbhd ∩ S.ℓ.support → x ∈ S.ℓ.Ω l →
      hs ((plaq S.link.field.toConfig μ ν x : Matrix (Fin N) (Fin N) ℂ) - 1) ≤ (S.Φ.ρ.factor .strict n l + 2⁻¹ ^ (n - l) / 128) * S.Φ.ρ.reg l * (C.spacing 0 / C.spacing l) ^ 2 := fun l hl μ ν x hμν hc hx ↦ by
    have c₁ : x ∈ plaqCorners x μ ν := by simp [plaqCorners]
    by_cases hnear : x ∈ siteNbhd S.nbhd (8 * C.L ^ S.A.𝔫.toBoundaryParams.eMc * C.L ^ S.old)
    · refine (hplaqN l hl μ ν x hμν (fun z hz ↦ ?_) hx).trans (mul_le_mul_of_nonneg_right (hnum₀ l) (sq_nonneg _))
      obtain ⟨hz₁, hz₂⟩ := Finset.mem_inter.1 (hc hz)
      refine Finset.mem_inter.2 ⟨Finset.mem_inter.2 ⟨Finset.mem_inter.2 ⟨hY₁ hz₁, S.ℓ.support_subset_linkSupport hz₂⟩, ?_⟩, hz₁⟩
      obtain ⟨w, hw, hxw⟩ := mem_siteNbhd.1 hnear
      refine mem_siteNbhd.2 ⟨w, hw, (dinf_triangle z x w).trans ?_⟩
      have h₁ : dinf z x ≤ 1 := dinf_le_one_of_mem_plaqCorners hμν hz c₁
      have h₂ : 1 ≤ m * C.L ^ S.old := Nat.mul_pos hm₁ (hp₁ _)
      have e₁ : 8 * m * C.L ^ S.old = 8 * (m * C.L ^ S.old) := mul_assoc _ _ _
      have e₂ : 9 * m * C.L ^ S.old = 9 * (m * C.L ^ S.old) := mul_assoc _ _ _
      rw [← hm, e₁] at hxw
      rw [← hm, e₂]
      omega
    · have hO : plaqCorners x μ ν ⊆ S.A.outerReadingSet := fun z hz ↦ by
        refine Finset.mem_sdiff.2 ⟨(Finset.mem_inter.1 (hc hz)).1, fun hz' ↦ hnear ?_⟩
        obtain ⟨w, hw, hzw⟩ := mem_siteNbhd.1 hz'
        refine mem_siteNbhd.2 ⟨w, hw, (dinf_triangle x z w).trans ?_⟩
        have h₁ : dinf x z ≤ 1 := dinf_le_one_of_mem_plaqCorners hμν c₁ hz
        have h₂ : C.L ^ S.old ≤ m * C.L ^ S.old := Nat.le_mul_of_pos_left _ hm₁
        have h₃ := hp₁ S.old
        have e₁ : 8 * m * C.L ^ S.old = 8 * (m * C.L ^ S.old) := mul_assoc _ _ _
        have e₂ : (4 * m + 1) * C.L ^ S.old = 4 * (m * C.L ^ S.old) + C.L ^ S.old := by ring
        rw [← hm]
        change dinf z w ≤ (4 * C.L ^ S.A.𝔫.toBoundaryParams.eMc + 1) * C.L ^ S.old at hzw
        rw [← hm, e₂] at hzw
        rw [e₁]
        omega
      obtain ⟨W, hW⟩ : ∃ W : Config N C.size, W = (expMul (C.spacing 0 : ℂ) (scaleForm (fun _ ↦ ((1 : ℝ) : ℂ)) 𝔥) S.field).gauge g := ⟨_, rfl⟩
      have hVW {σ : Fin 4} {w : Site C.size} (hw : w ∈ plaqCorners x μ ν) (hw' : w + unit _ σ ∈ plaqCorners x μ ν) : S.link.field.toConfig σ w = W σ w := by
        have e₄ : (g w)⁻¹ * S.link.field.toConfig σ w * ((g (w + unit _ σ))⁻¹)⁻¹ = expMul (C.spacing 0 : ℂ) 𝔥 S.field σ w := H.eqOn (σ, w) (mem_bondsIn.2 ⟨hO hw, hO hw'⟩)
        have e₃ : expMul (C.spacing 0 : ℂ) (scaleForm (fun _ ↦ ((1 : ℝ) : ℂ)) 𝔥) S.field σ w = expMul (C.spacing 0 : ℂ) 𝔥 S.field σ w := by
          change expU ((Complex.I * (C.spacing 0 : ℂ)) • (((1 : ℝ) : ℂ) • 𝔥 σ w)) * S.field σ w = _
          rw [Complex.ofReal_one, one_smul]
          rfl
        rw [hW]
        change _ = g w * expMul (C.spacing 0 : ℂ) (scaleForm (fun _ ↦ ((1 : ℝ) : ℂ)) 𝔥) S.field σ w * (g (w + unit _ σ))⁻¹
        rw [e₃, ← e₄]
        group
      have hplaqW : plaq S.link.field.toConfig μ ν x = plaq W μ ν x := by
        have c₂ : x + unit _ μ ∈ plaqCorners x μ ν := by simp [plaqCorners]
        have c₃ : x + unit _ ν ∈ plaqCorners x μ ν := by simp [plaqCorners]
        have c₄ : x + unit _ μ + unit _ ν ∈ plaqCorners x μ ν := by simp [plaqCorners]
        have c₅ : x + unit _ ν + unit _ μ ∈ plaqCorners x μ ν := by rw [add_right_comm]; exact c₄
        rw [plaq_eq, plaq_eq, hVW c₁ c₂, hVW c₂ c₄, hVW c₃ c₅, hVW c₁ c₃]
      have hcut : IsCutoffAt C.toScales (C.spacing (S.ℓ.toDomainSeq.toDomSeq.sc x)) (42 * (C.L : ℝ) ^ 6) (fun _ ↦ (1 : ℝ)) x := by
        refine ⟨fun _ ↦ ⟨zero_le_one, le_rfl⟩, fun y _ p ↦ ?_, fun y _ ν p ↦ ?_⟩
        · rw [sub_self, mul_zero, abs_zero, mul_zero]
          positivity
        · simp only [sub_self, mul_zero, abs_zero]
          positivity
      have hmoved := H.moved_plaq_le (χ' := fun _ ↦ (1 : ℝ)) (g' := g) (H.gauge_mem x) hcut hμν (hO c₁) (hO.trans Finset.sdiff_subset) hregN (by
        rw [← mul_assoc]
        exact (mul_le_of_le_one_right (by positivity) (hR x)).trans hE)
      rw [hplaqW, hW]
      refine hmoved.trans ?_
      exact S.add_siteRadius_mul_le (w := fun j ↦ (C.spacing 0 / C.spacing j) ^ 2) (fun j ↦ sq_nonneg _) (fun i' l' hil ↦ S.reg_mul_pow_le hil) (x := x) (q := hs ((plaq S.field μ ν x : Matrix (Fin N) (Fin N) ℂ) - 1)) (t := 10 * ((1 + 42 * (C.L : ℝ) ^ 6) * κ))
        (fun l' hl' hx' ↦ S.argument_plaq_le hl' hμν hx' ((hO.trans Finset.sdiff_subset).trans S.readingNbhd_subset_argument)) ht l hl hx
  refine ⟨hplaq, fun χ h μ x hb hχ hi₁ ↦ ?_⟩
  -- the current where the cut-off does not vanish
  obtain ⟨i, hi⟩ : ∃ i, i = S.ℓ.toDomainSeq.toDomSeq.sc x := ⟨_, rfl⟩
  rw [← hi] at hi₁ ⊢
  have hin : i ≤ n := hi ▸ S.ℓ.sc_le x
  have hxi : x ∈ S.ℓ.Ω i := hi ▸ S.ℓ.toDomainSeq.toDomSeq.mem_sc x
  obtain ⟨i', hi'n, z, hz, hzi, hzi', hxz⟩ := h.support x hχ
  obtain ⟨hz₁, hz₂⟩ := Finset.mem_inter.1 hz
  have hxz' : dinf x z ≤ C.L ^ i' := by
    refine hxz.trans ?_
    split_ifs with h0
    · exact Nat.zero_le _
    · obtain ⟨j, rfl⟩ : ∃ j, i' = j + 1 := ⟨i' - 1, by omega⟩
      rw [Nat.add_sub_cancel, pow_succ, mul_comm]
      exact Nat.mul_le_mul_left _ (by omega)
  have hii' : i ≤ min (i' + 1) n := by
    refine le_min ?_ hin
    by_contra hlt
    have h₁ : C.L ^ i' ≤ C.L ^ S.ℓ.toDomainSeq.toDomSeq.sc x := Nat.pow_le_pow_right C.L_pos (by omega)
    have h₂ := S.ℓ.sc_le_succ_of_dinf_le hL (by omega) (x := x) (y := z) (by omega)
    have h₃ : S.ℓ.toDomainSeq.toDomSeq.sc z ≤ i' := by
      by_contra h₄
      exact hzi' (S.ℓ.le_sc_iff.1 (by omega))
    omega
  have hball {y : Site C.size} (hy : y ∈ siteNbhd {x} (5 * C.L ^ S.A.𝔫.toBoundaryParams.eMc * C.L ^ i)) : dinf y z ≤ S.A.readingRadius i' := by
    obtain ⟨w, hw, hyw⟩ := mem_siteNbhd.1 hy
    rw [Finset.mem_singleton.1 hw, ← hm] at hyw
    have h₁ : C.L ^ i ≤ C.L ^ min (i' + 1) n := Nat.pow_le_pow_right C.L_pos hii'
    have h₂ : C.L ^ i' ≤ C.L ^ min (i' + 1) n := Nat.pow_le_pow_right C.L_pos (le_min (Nat.le_succ i') hi'n)
    have h₃ : 5 * m * C.L ^ i ≤ 5 * m * C.L ^ min (i' + 1) n := Nat.mul_le_mul_left _ h₁
    have h₄ : C.L ^ min (i' + 1) n ≤ m * C.L ^ min (i' + 1) n := Nat.le_mul_of_pos_left _ hm₁
    have e₁ : 5 * m * C.L ^ min (i' + 1) n = 5 * (m * C.L ^ min (i' + 1) n) := mul_assoc _ _ _
    have e₂ : 6 * m * C.L ^ min (i' + 1) n = 6 * (m * C.L ^ min (i' + 1) n) := mul_assoc _ _ _
    unfold TermPieceChain.readingRadius
    rw [← hm, e₂]
    refine (dinf_triangle y x z).trans ?_
    omega
  have hballY : siteNbhd {x} (5 * C.L ^ S.A.𝔫.toBoundaryParams.eMc * C.L ^ i) ⊆ S.D.Y₁ := fun y hy ↦ by
    rw [hD₁]
    refine hg.layer ((C.grid (C.eM - 1 + n) (C.eM_sub_one_add_le S.ℓ.ord_le)).siteNbhd_subset_enlargeSites 1 _ (mem_siteNbhd.2 ⟨z, hz₁, ?_⟩))
    have hs : (C.grid (C.eM - 1 + n) (C.eM_sub_one_add_le S.ℓ.ord_le)).side = C.L ^ (C.eM - 1 + n) := rfl
    rw [mul_one, hs, pow_add]
    refine ((hball hy).trans (S.A.readingRadius_le i')).trans (Nat.mul_le_mul_right _ ?_)
    calc 6 * C.L ^ S.A.𝔫.toBoundaryParams.eMc ≤ C.L * C.L ^ S.A.𝔫.toBoundaryParams.eMc := Nat.mul_le_mul_right _ (by omega)
      _ = C.L ^ (S.A.𝔫.toBoundaryParams.eMc + 1) := (pow_succ' _ _).symm
      _ ≤ C.L ^ (C.eM - 1) := Nat.pow_le_pow_right C.L_pos (by omega)
  have hS : S.A.𝔫.MinimiserSetting B.Kₘ B.hr B.hG K.eMc := S.minimiserSetting hMc
  obtain ⟨-, he₁, hgr⟩ := hg.outerStageCollars S.hY₁ (D := S.D) hst
  have hY : ∃ hg, (C.grid (S.A.𝔫.toBoundaryParams.eMc + 1) hg).IsUnion S.D.Y₁ := by
    rw [hD₁]
    exact ⟨he₁, hgr⟩
  obtain ⟨-, -, -, -, -, hreg₁, hcen₁⟩ := (S.hcentre S.D S.hD).1
  have hα₀ (j : ℕ) : 0 ≤ (S.Φ.ρ.factor .strict n j + 2⁻¹ ^ (n - j) / 128) * S.Φ.ρ.reg j := (div_nonneg (hr₀ j) (by norm_num)).trans (hnum₀ j)
  have hαc : (S.Φ.ρ.factor .strict n i + 2⁻¹ ^ (n - i) / 128) * S.Φ.ρ.reg i ≤ c₁ K := by
    refine (mul_le_of_le_one_left (hr₀ i) ?_).trans (hrc i)
    have h₁ : (2⁻¹ : ℝ) ^ (n - i) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith only [h₁, (S.factor_strict_mem n i).2]
  exact (Hcur K).norm_current_thirdLink_le_of_ball (Kd := K.nb.Kd) (hr := B.hr) (hG := B.hG) B.hKₘ (eMc := K.eMc) hMc (C := C) hL (𝔫 := S.A.𝔫) hS (n := n) (ℓ := S.ℓ) (P := S.op n) (𝒳 := S.ξ.treated) (Y₁ := S.D.Y₁) hY
    (Z := S.centre) (ε := K.nb.ε) K.hε.1.le hεa hreg₁ hcen₁ (i := i) hi₁ hin (x := x) hxi hballY (α := fun j ↦ (S.Φ.ρ.factor .strict n j + 2⁻¹ ^ (n - j) / 128) * S.Φ.ρ.reg j) (S.numbers_monotone hmono) (hα₀ 0) hαc (fun j hj μ' ν' y hy hyj ↦ by
      have hyc : y ∈ plaqCorners y μ' ν' := by simp [plaqCorners]
      rw [coe_plaqDev]
      rcases eq_or_ne μ' ν' with rfl | hμν
      · rw [LatticePaths.plaq_self, Units.val_one, sub_self, CoreLean.SupportCont.hs_zero]
        exact mul_nonneg (hα₀ j) (sq_nonneg _)
      · refine hplaq j hj μ' ν' y hμν (fun w hw ↦ ?_) (hyj hyc)
        obtain ⟨hw₁, hw₂⟩ := Finset.mem_inter.1 (hy hw)
        exact Finset.mem_inter.2 ⟨TermPieceChain.mem_readingNbhd.2 ⟨⟨i', hi'n, z, hz₁, hz₂, hzi, hball hw₁⟩, Finset.mem_union_left _ hw₂⟩, hw₂⟩) (μ := μ) hb

end CoreLean.WilsonLoop

end
