module

public import CoreLean.WilsonLoop.Core.ContinuedOldRegion
public import CoreLean.WilsonLoop.Core.OperationFields
public import CoreLean.WilsonLoop.Core.OperationFirstFamily
public import CoreLean.WilsonLoop.Core.OperationRowPoint
public import CoreLean.WilsonLoop.Core.OperationSecondLink
public import CoreLean.WilsonLoop.Core.OuterOperationSetup
public import CoreLean.WilsonLoop.Core.ReadingCentre
public import CoreLean.WilsonLoop.Core.ReadingComparison
public import CoreLean.WilsonLoop.Core.RealCentreRegular

/-!
# The continuation of the real centre of an operation

Core, `lem:last-test-background`, `lem:third-gauge-regular`, `prop:membership-operation`.

* `forSmall_readingField`: a gauge field which is the real centre on the reading set, and which is regular wherever the gauge field of the argument is.
* `forSmall_continuedField`: the field and the alternative for each of its plaquettes and currents, from which the first theorem follows.
-/

@[expose] public section

open Filter Topology Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Label Cubes Lattices SeqDom PairConcrete SequenceAverages RetainedVariational ParamExp LatticePaths

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {B : OperationBase G} {K : OperationConstants G B} {T : ThresholdData} {f c ϖ : ℝ} {a : StepNumbers} {C : CubeSystem} {n : ℕ}

/-- **The glued gauge field** (Core, `lem:third-gauge-regular`): there is a gauge field which is the real centre on the reading set, and every plaquette and every current of which in `W⁺` is that of the gauge field of the argument, or has the bound of the smaller class with a part `2^{-(n-l)}/64` of the room.
Near the old regions the field is the real centre, in the layer zero it is the datum of the centre, and between the reading set and the boundary of its neighbourhood the form of the comparison is cut off. -/
theorem forSmall_continuedField [ConnectedSpace G.carrier] (B : OperationBase G) : ∃ ϑc : OperationConstants G B → ℝ, (∀ K, 0 < ϑc K) ∧ ForSmallOperations B fun {K _ _ _ _ _ C _} S ↦ S.HasFirstCentre S.D (ϑc K) → S.HasCentreComponents → S.HasThirdField →
    ∃ U : Config N C.size, (∀ μ x, U μ x ∈ G.carrier) ∧ EqOnBondsIn (S.A.readSites ∩ S.ℓ.support) U S.link.field.toConfig ∧
      (∀ (μ ν : Fin 4) (x : Site C.size), μ ≠ ν → plaqCorners x μ ν ⊆ S.ℓ.supportPlus → CoreLean.plaq U μ ν x = CoreLean.plaq S.field μ ν x ∨
        ∀ l ≤ S.n, x ∈ S.ℓ.Ω l → hs ((CoreLean.plaq U μ ν x : Matrix (Fin N) (Fin N) ℂ) - 1) ≤ (S.Φ.ρ.factor .strict S.n l + 2⁻¹ ^ (S.n - l) / 64) * S.Φ.ρ.reg l * (C.spacing 0 / C.spacing l) ^ 2) ∧
      ∀ (μ : Fin 4) (x : Site C.size), (μ, x) ∈ innerBondsIn S.ℓ.supportPlus → CoreLean.current (C.spacing 0 : ℂ) S.Φ.c.hG U μ x = CoreLean.current (C.spacing 0 : ℂ) S.Φ.c.hG S.field μ x ∨
        ∀ l ≤ S.n, x ∈ S.ℓ.Ω l → C.spacing l ^ 3 * ‖CoreLean.current (C.spacing 0 : ℂ) S.Φ.c.hG U μ x‖ ≤ S.Φ.ρ.Kreg * ((S.Φ.ρ.factor .strict S.n l + 2⁻¹ ^ (S.n - l) / 64) * S.Φ.ρ.reg l) := by
  have hN₁ : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne N)
  have hsN : 0 < Real.sqrt N := Real.sqrt_pos.2 (zero_lt_one.trans_le hN₁)
  have hBL : (1 : ℝ) ≤ B.L := by exact_mod_cast (show 1 ≤ 28 by norm_num).trans B.hL
  have hBL₀ : (0 : ℝ) < B.L := zero_lt_one.trans_le hBL
  -- the size of the comparison
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 10 * (1 + 42 * (B.L : ℝ) ^ 6) + 16 * (B.L : ℝ) ^ 2 + (30 * (42 * (B.L : ℝ) ^ 6) + 512 * N * (2 + 42 * (B.L : ℝ) ^ 6)) + 180 * (N : ℝ) ^ 2 * (B.L : ℝ) ^ 3 := ⟨_, rfl⟩
  have t₁ : 0 ≤ (B.L : ℝ) ^ 6 := by positivity
  have t₂ : 0 ≤ (B.L : ℝ) ^ 2 := by positivity
  have t₃ : 0 ≤ 512 * N * (2 + 42 * (B.L : ℝ) ^ 6) := by positivity
  have t₄ : 0 ≤ 180 * (N : ℝ) ^ 2 * (B.L : ℝ) ^ 3 := by positivity
  have hM₁ : 1 ≤ M := by rw [hM]; linarith only [t₁, t₂, t₃, t₄]
  have hM₀ : 0 < M := zero_lt_one.trans_le hM₁
  obtain ⟨q, hq⟩ : ∃ q : OperationConstants G B → ℝ, ∀ K, q K = min (min 1 (1 / 512)) (min (1 / (48 * Real.sqrt N)) (K.ϖ₀ / 256)) := ⟨_, fun _ ↦ rfl⟩
  have hq₀ (K : OperationConstants G B) : 0 < q K := by
    have h := K.hϖ₀
    rw [hq]
    exact lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  obtain ⟨κ, hκ⟩ : ∃ κ : OperationConstants G B → ℝ, ∀ K, κ K = q K / M := ⟨_, fun _ ↦ rfl⟩
  have hκ₀ (K : OperationConstants G B) : 0 < κ K := by
    rw [hκ]
    exact div_pos (hq₀ K) hM₀
  have hκb : OperationConstants.IsBoundaryFree κ := fun K ↦ by
    rw [hκ, hκ, hq, hq]
    rfl
  obtain ⟨ϑc, hϑc, hcmp⟩ := forSmall_readingComparison B (κ := κ) hκ₀ hκb
  refine ⟨ϑc, hϑc, (((hcmp.and (forSmall_centreZero B)).and ((forSmall_readingCentre B).and (forSmall_oldPlaquettes B))).and (((forSmall_radiusMono B).and (forSmall_regNumber B (δ := fun K ↦ K.ϖ₀) fun K ↦ K.hϖ₀)).and
    ((forSmall_regNumber B (δ := fun _ ↦ 1 / (512 * Real.sqrt N)) fun _ ↦ by positivity).and (forSmall_regNumber B (δ := fun _ ↦ 1 / (48 * Real.sqrt N * (B.L : ℝ) ^ 2)) fun _ ↦ by positivity)))).mono ?_⟩
  intro K T f c ϖ a C n S ⟨⟨⟨hcmp, hzero⟩, hcentre, hold⟩, ⟨hmono, hrϖ⟩, hrN, hrL⟩ hfirst hcc hthird
  obtain ⟨g, 𝔥, H⟩ := hcmp hfirst hcc hthird
  obtain ⟨χ, hχ⟩ := S.exists_isReadingCutoff
  have hCL : (C.L : ℝ) = B.L := by rw [S.hCL]
  have hL : 28 ≤ C.L := S.A.hL
  have hr₀ (l : ℕ) : 0 ≤ S.Φ.ρ.reg l := S.hΦ.valid.reg_nonneg l
  have hKreg : S.Φ.ρ.Kreg = K.Kreg := by
    rw [S.hρ]
    rfl
  have hKr : 1 ≤ K.Kreg := by linarith only [K.hcur.2, hN₁]
  have ha₀ : 0 < C.spacing 0 := C.spacing_pos 0
  -- the conditions on the size of the comparison
  have hMκ : M * κ K = q K := by
    rw [hκ]
    exact mul_div_cancel₀ _ hM₀.ne'
  have hk : 0 ≤ κ K := (hκ₀ K).le
  have hq' := hq K
  have hq₁ : q K ≤ 1 := by rw [hq']; exact (min_le_left _ _).trans (min_le_left _ _)
  have hq₂ : q K ≤ 1 / 512 := by rw [hq']; exact (min_le_left _ _).trans (min_le_right _ _)
  have hq₃ : q K ≤ 1 / (48 * Real.sqrt N) := by rw [hq']; exact (min_le_right _ _).trans (min_le_left _ _)
  have hq₄ : q K ≤ K.ϖ₀ / 256 := by rw [hq']; exact (min_le_right _ _).trans (min_le_right _ _)
  have hle {A : ℝ} (hA : A ≤ M) : A * κ K ≤ q K := (mul_le_mul_of_nonneg_right hA hk).trans_eq hMκ
  have hκ₁ : κ K ≤ 1 := by
    have h := hle (A := 1) hM₁
    rw [one_mul] at h
    exact h.trans hq₁
  have hE₀ : (1 + 42 * (C.L : ℝ) ^ 6) * κ K ≤ q K := by
    rw [hCL]
    exact hle (by rw [hM]; linarith only [t₁, t₂, t₃, t₄])
  have hE₁ : 10 * ((1 + 42 * (C.L : ℝ) ^ 6) * κ K) + 16 * κ K * (C.L : ℝ) ^ 2 ≤ K.ϖ₀ / 256 := by
    rw [hCL]
    have h := hle (A := 10 * (1 + 42 * (B.L : ℝ) ^ 6) + 16 * (B.L : ℝ) ^ 2) (by rw [hM]; linarith only [t₁, t₃, t₄])
    linarith only [h, hq₄]
  have hE₂ : 10 * ((1 + 42 * (C.L : ℝ) ^ 6) * κ K) ≤ K.ϖ₀ / 256 := by
    have h : 0 ≤ 16 * κ K * (C.L : ℝ) ^ 2 := by positivity
    linarith only [h, hE₁]
  have hE₃ : (30 * (42 * (C.L : ℝ) ^ 6) + 512 * N * (2 + 42 * (C.L : ℝ) ^ 6)) * κ K + 180 * (N : ℝ) ^ 2 * κ K * (C.L : ℝ) ^ 3 ≤ K.ϖ₀ / 256 := by
    rw [hCL]
    have h := hle (A := 30 * (42 * (B.L : ℝ) ^ 6) + 512 * N * (2 + 42 * (B.L : ℝ) ^ 6) + 180 * (N : ℝ) ^ 2 * (B.L : ℝ) ^ 3) (by rw [hM]; linarith only [t₁, t₂])
    linarith only [h, hq₄]
  have hregN (i : ℕ) : Real.sqrt N * S.Φ.ρ.reg i ≤ 1 / 512 := by
    refine (mul_le_mul_of_nonneg_left (hrN i) hsN.le).trans_eq ?_
    field_simp
  have hregL (i : ℕ) : (C.L : ℝ) ^ 2 * S.Φ.ρ.reg i ≤ 1 / (48 * Real.sqrt N) := by
    rw [hCL]
    refine (mul_le_mul_of_nonneg_left (hrL i) t₂).trans_eq ?_
    field_simp
  have hR (x : Site C.size) : S.siteRadius x ≤ 1 := by
    have hreg (j : ℕ) : S.Φ.ρ.reg j = ϖ * S.Φ.ρ.ρ₀ j := by
      rw [S.hρ]
      rfl
    refine (S.siteRadius_le x).trans ?_
    have h' : K.ϖ₀ * S.Φ.ρ.ρ₀ (S.ℓ.toDomainSeq.toDomSeq.sc x) ≤ K.ϖ₀ * 1 := by
      rw [mul_one]
      refine (mul_le_mul_of_nonneg_right S.hϖ (S.hΦ.valid.ρ₀_nonneg _)).trans ?_
      rw [← hreg]
      exact hrϖ _
    exact le_of_mul_le_mul_left h' K.hϖ₀
  -- the numbers of the cases are below those of the statement
  obtain ⟨t, ht⟩ : ∃ t : ℕ → ℝ, ∀ l, t l = (S.Φ.ρ.factor .strict n l + 2⁻¹ ^ (n - l) / 64) * S.Φ.ρ.reg l := ⟨_, fun _ ↦ rfl⟩
  have h2 (l : ℕ) : (0 : ℝ) < 2⁻¹ ^ (n - l) := by positivity
  have htl (l : ℕ) : (S.Φ.ρ.factor .strict n l + 2⁻¹ ^ (n - l) / 128) * S.Φ.ρ.reg l ≤ t l := by
    rw [ht]
    exact mul_le_mul_of_nonneg_right (by linarith only [h2 l]) (hr₀ l)
  have ht₁₆ (l : ℕ) : S.Φ.ρ.reg l / 16 ≤ t l := by
    rw [ht, div_eq_mul_one_div, mul_comm]
    exact mul_le_mul_of_nonneg_right (by linarith only [h2 l, (S.factor_strict_mem n l).1]) (hr₀ l)
  have ht₆₄ (l : ℕ) : S.Φ.ρ.reg l / 64 ≤ t l := (by linarith only [hr₀ l] : S.Φ.ρ.reg l / 64 ≤ S.Φ.ρ.reg l / 16).trans (ht₁₆ l)
  have ht₀ (l : ℕ) : 0 ≤ t l := (div_nonneg (hr₀ l) (by norm_num)).trans (ht₆₄ l)
  have hz := hzero hthird
  obtain ⟨hplaqN, hcurN, hcmpV⟩ := hcentre hcc hthird
  obtain ⟨-, hcurV⟩ := hcmpV g 𝔥 (κ K) H hk (hE₀.trans hq₂) hE₂
  have hUG (μ : Fin 4) (x : Site C.size) : S.continuedCentre χ g 𝔥 μ x ∈ G.carrier := hχ.continuedCentre_mem H μ x
  have hlow {l : ℕ} {x : Site C.size} (hx : x ∈ S.ℓ.Ω l) (hx₁ : x ∉ S.ℓ.Ω 1) : l = 0 := by
    rcases Nat.eq_zero_or_pos l with h | h
    · exact h
    · exact absurd (S.ℓ.toDomainSeq.Ω_anti h hx) hx₁
  refine ⟨S.continuedCentre χ g 𝔥, hUG, hχ.continuedCentre_eqOn g 𝔥 hz, fun μ ν x hμν hc ↦ ?_, fun μ x hb ↦ ?_⟩
  · have hx : x ∈ plaqCorners x μ ν := by simp [plaqCorners]
    have hQ : ∀ z ∈ plaqCorners x μ ν, dinf z x ≤ 1 := fun z hz ↦ dinf_le_one_of_mem_plaqCorners hμν hz hx
    have hgoal {l : ℕ} {b : ℝ} (h : b ≤ t l) : b * (C.spacing 0 / C.spacing l) ^ 2 ≤ (S.Φ.ρ.factor .strict n l + 2⁻¹ ^ (n - l) / 64) * S.Φ.ρ.reg l * (C.spacing 0 / C.spacing l) ^ 2 := by
      rw [← ht]
      exact mul_le_mul_of_nonneg_right h (sq_nonneg _)
    rcases hχ.continuedCentre_cases g 𝔥 hz (x := x) (Q := plaqCorners x μ ν) hQ with hE | ⟨hsub, hE⟩ | ⟨X, hX, hQo, hE⟩ | hsub
    · exact Or.inl (hE.plaq_eq Finset.Subset.rfl)
    · refine Or.inr fun l hl hxl ↦ ?_
      rw [hE.plaq_eq Finset.Subset.rfl]
      exact (hplaqN l hl μ ν x hμν hsub hxl).trans (hgoal (ht₁₆ l))
    · refine Or.inr fun l hl hxl ↦ ?_
      obtain rfl : l = 0 := hlow hxl (hQo x hx).1
      rw [hE.plaq_eq Finset.Subset.rfl]
      refine le_trans ?_ (hgoal (ht₆₄ 0))
      rw [div_self ha₀.ne', one_pow, mul_one]
      exact hold hcc X hX μ ν x hc hQo
    · exact Or.inr fun l hl hxl ↦ (H.continuedCentre_plaq_le hχ hk hκ₁ hR hmono hregN (hE₀.trans hq₂) hE₁ hμν hsub l hl hxl).trans (hgoal (htl l))
  · obtain ⟨Q, hQe⟩ : ∃ Q : Finset (Site C.size), Q = S.ℓ.supportPlus ∩ siteNbhd {x} 1 := ⟨_, rfl⟩
    have hQ : ∀ z ∈ Q, dinf z x ≤ 1 := fun z hz ↦ by
      rw [hQe] at hz
      obtain ⟨w, hw, hzw⟩ := mem_siteNbhd.1 (Finset.mem_inter.1 hz).2
      rwa [Finset.mem_singleton.1 hw] at hzw
    have hQW : Q ⊆ S.ℓ.supportPlus := by
      rw [hQe]
      exact Finset.inter_subset_left
    have hbQ : (μ, x) ∈ innerBondsIn Q := by
      refine mem_innerBondsIn.2 fun ν hν ↦ ?_
      obtain ⟨h₁, h₂⟩ := mem_innerBondsIn.1 hb ν hν
      have hx₁ : x ∈ plaqCorners x ν μ := by simp [plaqCorners]
      have hx₂ : x ∈ plaqCorners (x - unit _ ν) ν μ := by simp [plaqCorners]
      rw [hQe]
      exact ⟨fun z hz ↦ Finset.mem_inter.2 ⟨h₁ hz, mem_siteNbhd.2 ⟨x, Finset.mem_singleton_self x, dinf_le_one_of_mem_plaqCorners hν hz hx₁⟩⟩,
        fun z hz ↦ Finset.mem_inter.2 ⟨h₂ hz, mem_siteNbhd.2 ⟨x, Finset.mem_singleton_self x, dinf_le_one_of_mem_plaqCorners hν hz hx₂⟩⟩⟩
    have hxQ : x ∈ Q := by
      obtain ⟨ν, hν⟩ : ∃ ν : Fin 4, ν ≠ μ := exists_ne μ
      exact (mem_innerBondsIn.1 hbQ ν hν).1 (by simp [plaqCorners])
    have hgoal {l : ℕ} {b : ℝ} (h : b ≤ K.Kreg * t l) : b ≤ S.Φ.ρ.Kreg * ((S.Φ.ρ.factor .strict n l + 2⁻¹ ^ (n - l) / 64) * S.Φ.ρ.reg l) := by
      rw [hKreg, ← ht]
      exact h
    rcases hχ.continuedCentre_cases g 𝔥 hz (x := x) (Q := Q) hQ with hE | ⟨hsub, hE⟩ | ⟨X, hX, hQo, hE⟩ | hsub
    · exact Or.inl (current_congr_of_eqOnBondsIn (C.spacing 0 : ℂ) S.Φ.c.hG hE hbQ)
    · refine Or.inr fun l hl hxl ↦ hgoal ?_
      have e : CoreLean.current (C.spacing 0 : ℂ) S.Φ.c.hG (S.continuedCentre χ g 𝔥) μ x = CoreLean.current (C.spacing 0 : ℂ) S.Φ.c.hG S.link.field.toConfig μ x := current_congr_of_eqOnBondsIn (C.spacing 0 : ℂ) S.Φ.c.hG hE hbQ
      rw [e]
      exact ((hcurN l hl μ x (innerBondsIn_mono hsub hbQ) hxl).trans (ht₁₆ l)).trans (le_mul_of_one_le_left (ht₀ l) hKr)
    · refine Or.inr fun l hl hxl ↦ hgoal ?_
      obtain rfl : l = 0 := hlow hxl (hQo x hxQ).1
      have hu : (S.continuedCentre χ g 𝔥).IsGaugeField := fun σ y ↦ G.unitary _ (hUG σ y)
      have hpl {ν : Fin 4} {y : Site C.size} (hy : plaqCorners y ν μ ⊆ Q) : hs ((CoreLean.plaq (S.continuedCentre χ g 𝔥) ν μ y : Matrix (Fin N) (Fin N) ℂ) - 1) ≤ S.Φ.ρ.reg 0 / 64 := by
        rw [hE.plaq_eq hy]
        exact hold hcc X hX ν μ y (hy.trans hQW) fun z hz ↦ hQo z (hy hz)
      have hh : ‖CoreLean.current (C.spacing 0 : ℂ) S.Φ.c.hG (S.continuedCentre χ g 𝔥) μ x‖ ≤ 6 * N * (S.Φ.ρ.reg 0 / 64) / ‖(C.spacing 0 : ℂ)‖ ^ 3 :=
        CoreLean.SupportCont.opNorm_current_le (C.spacing 0 : ℂ) S.Φ.c.hG (S.continuedCentre χ g 𝔥) μ x (ε := S.Φ.ρ.reg 0 / 64) (fun ν _ ↦ G.unitary _ (hUG ν _)) (fun ν _ ↦ ⟨CoreLean.plaq_mem_unitary hu ν μ x, CoreLean.plaq_mem_unitary hu ν μ _⟩)
          fun ν hν ↦ ⟨hpl (mem_innerBondsIn.1 hbQ ν hν).1, hpl (mem_innerBondsIn.1 hbQ ν hν).2⟩
      rw [Complex.norm_real, Real.norm_of_nonneg ha₀.le] at hh
      refine ((le_div_iff₀' (pow_pos ha₀ 3)).1 hh).trans ?_
      exact mul_le_mul K.hcur.2 (ht₆₄ 0) (div_nonneg (hr₀ 0) (by norm_num)) (zero_le_one.trans hKr)
    · refine Or.inr fun l hl hxl ↦ hgoal ?_
      refine (H.continuedCentre_current_le hχ hk hκ₁ hR hmono hregN hregL (hE₀.trans hq₂) (hE₀.trans hq₃) hE₁ hE₃ (innerBondsIn_mono hsub hbQ) (fun hχx hi ↦ ?_) l hl hxl).trans (mul_le_mul_of_nonneg_left (htl l) (zero_le_one.trans hKr))
      have hx₁ : x ∈ S.ℓ.Ω 1 := S.ℓ.le_sc_iff.1 hi
      have hQs : Q ⊆ S.ℓ.support := fun z hz ↦ S.ℓ.mem_support_of_mem_Ω_one hx₁ ((hQ z hz).trans (Nat.mul_pos (Nat.pow_pos C.L_pos) C.L_pos))
      exact hcurV χ hχ μ x (innerBondsIn_mono hQs hbQ) hχx hi

/-- **The continuation of the real centre beyond the reading set** (Core, `lem:third-gauge-regular`, `prop:membership-operation`): a gauge field which is the real centre on the reading set and regular in the layers of the label.
On every subset of `W⁺` on which the gauge field of the argument satisfies the condition (E2), it satisfies it as well. -/
theorem forSmall_readingField [ConnectedSpace G.carrier] (B : OperationBase G) : ∃ ϑc : OperationConstants G B → ℝ, (∀ K, 0 < ϑc K) ∧ ForSmallOperations B fun {K _ _ _ _ _ C _} S ↦ S.HasFirstCentre S.D (ϑc K) → S.HasCentreComponents → S.HasThirdField →
    ∀ (Ω : ℕ → Set (Tor (ellT S.Φ.D₀.toSeqDom.L S.Φ.D₀.toSeqDom.mT))) (Y : Set (Tor (ellT S.Φ.D₀.toSeqDom.L S.Φ.D₀.toSeqDom.mT))), (∀ i, Ω i = C.toScales.toTorus (S.ℓ.Ω i)) → Y = C.toScales.toTorus (S.A.readSites ∩ S.ℓ.support) →
    ∃ U : Config N C.size, EqOnBondsIn (S.A.readSites ∩ S.ℓ.support) U S.link.field.toConfig ∧
      IsLayerRegular S.Φ.c.hG S.Φ.D₀.toSeqDom S.Φ.ρ.Kreg (fun i ↦ S.Φ.ρ.factor .large S.n i * S.Φ.ρ.reg i) (selfRoot S.Φ.c.hG S.Φ.D₀.toSeqDom S.n Ω Y (U.cast S.Φ.D₀.size_eq_N0)).P ∧
      IsLayerRegular S.Φ.c.hG S.Φ.D₀.toSeqDom S.radii.Kreg (fun i ↦ S.radii.factor .large S.n i * S.radii.reg i) (selfRoot S.Φ.c.hG S.Φ.D₀.toSeqDom S.n Ω Y (U.cast S.Φ.D₀.size_eq_N0)).P ∧
      (∀ j ≤ S.n, ∀ Z ⊆ WalkFamilies.latSupport S.Φ.D₀.toSeqDom (Site.cast S.Φ.D₀.size_eq_N0 '' (S.ℓ.supportPlus : Set (Site C.size))),
        IsRegularIn S.Φ.c.hG S.Φ.D₀.toSeqDom S.Φ.τr j (fun l ↦ C.toScales.toTorus (S.ℓ.Ω l)) Z S.p.U → IsRegularIn S.Φ.c.hG S.Φ.D₀.toSeqDom S.Φ.τr j (fun l ↦ C.toScales.toTorus (S.ℓ.Ω l)) Z (U.cast S.Φ.D₀.size_eq_N0)) := by
  obtain ⟨ϑc, hϑc, hcont⟩ := forSmall_continuedField B
  refine ⟨ϑc, hϑc, (hcont.and (forSmall_linkData B)).mono ?_⟩
  intro K T f c ϖ a C n S ⟨hcont, hdat⟩ hfirst hcc hthird Ω Y hΩ hY
  obtain ⟨U, hUG, hUV, hplaq, hcurr⟩ := hcont hfirst hcc hthird
  obtain ⟨-, hreadY, -⟩ := hdat hthird
  refine ⟨U, hUV, ?_⟩
  have hv : S.Φ.ρ.IsValid N S.Φ.D₀.toSeqDom.L := S.hΦ.valid
  have hβ : S.Φ.ρ.β = 1 / 8 := by rw [S.hρ]; rfl
  have hθ : S.Φ.ρ.θ = 1 / 2 := by rw [S.hρ]; rfl
  have hroom : S.Φ.ρ.room = 1 / 32 := by
    rw [StepRadii.room, hβ, hθ]
    norm_num
  have hβ₀ : 0 < S.Φ.ρ.β := by rw [hβ]; norm_num
  have hKr : 1 ≤ S.Φ.ρ.Kreg := hv.one_le_Kreg
  have hr (l : ℕ) : 0 ≤ S.Φ.ρ.reg l := hv.reg_nonneg l
  have h2 (l : ℕ) : (0 : ℝ) < 2⁻¹ ^ (n - l) := by positivity
  -- the numbers of the field and those of the two classes
  obtain ⟨t, ht⟩ : ∃ t : ℕ → ℝ, ∀ l, t l = S.Φ.ρ.factor .strict n l + 2⁻¹ ^ (n - l) / 64 := ⟨_, fun _ ↦ rfl⟩
  have hst (l : ℕ) : S.Φ.ρ.factor .strict n l ≤ t l := by rw [ht]; linarith only [h2 l]
  have hs₀ (l : ℕ) (hl : l ≤ n) : 0 ≤ S.Φ.ρ.factor .strict n l := (by norm_num : (0 : ℝ) ≤ 1 / 16).trans (hv.factor_mem .strict hl).1
  have ht₀ (l : ℕ) (hl : l ≤ n) : 0 ≤ t l := (hs₀ l hl).trans (hst l)
  have hlarge (l : ℕ) : S.Φ.ρ.factor .large n l = S.Φ.ρ.factor .strict n l + 1 / 32 * 2⁻¹ ^ (n - l) := by
    have e : S.Φ.ρ.factor .large n l = S.Φ.ρ.factor .strict n l + S.Φ.ρ.room * 2⁻¹ ^ (n - l) := rfl
    rw [e, hroom]
  have htl (l : ℕ) : t l ≤ S.Φ.ρ.factor .large n l := by rw [ht, hlarge]; linarith only [h2 l]
  have ht₁ (l : ℕ) (hl : l ≤ n) : t l ≤ 1 := (htl l).trans (hv.factor_mem .large hl).2
  have hτ (l : ℕ) (hl : l ≤ n) : S.Φ.ρ.Kreg * (t l * S.Φ.ρ.reg l) ≤ S.Φ.τr l :=
    (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (hr l) (ht₁ l hl)) (zero_le_one.trans hKr)).trans (S.hnum.Kreg_le l)
  have hnar (l : ℕ) (hl : l ≤ n) : t l * S.Φ.ρ.reg l ≤ S.radii.factor .large n l * S.radii.reg l := by
    have h : S.radii.factor .large n l * (S.Φ.ρ.narrowScale (1 / 2) * S.Φ.ρ.reg l) = S.Φ.ρ.factor .large n l * S.Φ.ρ.reg l - (1 - 1 / 2) * S.Φ.ρ.room * 2⁻¹ ^ (n - l) * S.Φ.ρ.reg l :=
      hv.narrow_large (σ := 1 / 2) hβ₀ (by norm_num) (by norm_num) n l (S.Φ.ρ.reg l)
    have h' : S.Φ.ρ.narrowScale (1 / 2) * S.Φ.ρ.reg l ≤ S.Φ.ρ.reg l := mul_le_of_le_one_left (hr l) (hv.narrowScale_mem (σ := 1 / 2) hβ₀ (by norm_num) (by norm_num)).2
    have hvn : S.radii.IsValid N S.Φ.D₀.toSeqDom.L := hv.narrow (σ := 1 / 2) hβ₀ (by norm_num) (by norm_num)
    have e : S.radii.reg l = S.Φ.ρ.reg l := rfl
    have h'' : S.radii.factor .large n l * (S.Φ.ρ.narrowScale (1 / 2) * S.Φ.ρ.reg l) ≤ S.radii.factor .large n l * S.Φ.ρ.reg l := mul_le_mul_of_nonneg_left h' ((by norm_num : (0 : ℝ) ≤ 1 / 16).trans (hvn.factor_mem .large hl).1)
    rw [hroom, hlarge] at h
    rw [e, ht]
    linarith only [h, h'']
  -- the gauge field of the argument
  have hp : IsLayerRegular S.Φ.c.hG S.Φ.D₀.toSeqDom S.Φ.ρ.Kreg (fun i ↦ S.Φ.ρ.factor .strict n i * S.Φ.ρ.reg i) S.p := by
    have h := S.hv.mem 1 ⟨by norm_num, le_rfl⟩
    rw [Complex.ofReal_one, one_mul, S.hv.at_I] at h
    have h' := (outerArgumentAt h).2.1
    rw [S.hpj] at h'
    exact h'
  have hpU : S.p.U = S.field.cast S.Φ.D₀.size_eq_N0 := by rw [OperationFamily.field, Config.cast_cast]; rfl
  have hΩp (l : ℕ) {x : Site C.size} (hx : x ∈ S.ℓ.Ω l) : S.Φ.D₀.toSeqDom.ef (x.cast S.Φ.D₀.size_eq_N0) ∈ S.p.Ω l := by
    rw [S.hpΩ]
    exact S.Φ.D₀.ef_cast_mem_toTorus_iff.2 ((Label.chainOldΩ_subset_chainNewΩ l) (S.A.h𝒳.Ω_subset_chainOldΩ l hx))
  have hfine (X : Finset (Site C.size)) : RetainedSmallField.fineSet S.Φ.D₀.toSeqDom (C.toScales.toTorus X) = Site.cast S.Φ.D₀.size_eq_N0 '' (X : Set (Site C.size)) := S.Φ.D₀.ef_preimage_toTorus X
  have hsp (l : ℕ) : sp S.Φ.D₀.toSeqDom.L S.Φ.D₀.toSeqDom.k l = C.spacing l := S.Φ.D₀.sp_toSeqDom l
  have ha₀ : SequenceAverages.a0 S.Φ.D₀.toSeqDom = C.spacing 0 := S.Φ.D₀.a0_toSeqDom
  have haC : aC S.Φ.D₀.toSeqDom = (C.spacing 0 : ℂ) := S.Φ.D₀.aC_toSeqDom
  -- the domains of the label lie in the support
  have hΩW (l : ℕ) (hl : 1 ≤ l) : S.ℓ.Ω l ⊆ S.ℓ.supportPlus := fun x hx ↦ S.ℓ.hasCollar_supportPlus x x (S.ℓ.toDomainSeq.Ω_anti hl hx) (by rw [dinf_self]; exact Nat.zero_le _)
  have hinner (l : ℕ) (hl : 1 ≤ l) {μ : Fin 4} {x : Site C.size} (hx : x ∈ S.ℓ.Ω l) : (μ, x) ∈ innerBondsIn S.ℓ.supportPlus := by
    have hnear (z : Site C.size) (hz : dinf z x ≤ 2) : z ∈ S.ℓ.supportPlus := S.ℓ.hasCollar_supportPlus z x (S.ℓ.toDomainSeq.Ω_anti hl hx) (hz.trans (by have := C.L_pos; omega))
    refine mem_innerBondsIn.2 fun ν hν ↦ ⟨fun z hz ↦ hnear z ?_, fun z hz ↦ hnear z ?_⟩
    · have h : dinf z x ≤ 1 := dinf_le_one_of_mem_plaqCorners hν hz (by simp [plaqCorners])
      exact h.trans one_le_two
    · have h : dinf z (x - unit _ ν) ≤ 1 := dinf_le_one_of_mem_plaqCorners hν hz (by simp [plaqCorners])
      have h' : dinf (x - unit _ ν) x ≤ 1 := by rw [dinf_comm]; exact dinf_self_sub_unit x ν
      exact (dinf_triangle z (x - unit _ ν) x).trans (add_le_add h h')
  have hYp : S.A.readSites ∩ S.ℓ.support ⊆ (C.pi n S.ℓ.ord_le).unionSites S.Yp ∩ (S.ℓ.support ∪ S.ℓ.treatedRegion S.ξ.treated) := fun x hx ↦ by
    obtain ⟨hst', hDY⟩ := S.h𝒟 S.D S.hD
    obtain ⟨h₁, h₂, h₃, h₄, -⟩ := S.hv.geometry.outerStageDomains (D := S.D) hst'
    obtain ⟨hx₁, hx₂⟩ := Finset.mem_inter.1 hx
    have k₁ : x ∈ (C.pi n S.ℓ.ord_le).unionSites S.D.Y₂ := h₂ (h₁ ▸ hreadY hx₁)
    have k₂ : x ∈ (C.pi n S.ℓ.ord_le).unionSites S.D.Y₃ := h₃ ((C.pi n S.ℓ.ord_le).subset_enlargeSites 1 _ k₁)
    have k₃ : x ∈ (C.pi n S.ℓ.ord_le).unionSites S.D.Y := h₄ ((C.pi n S.ℓ.ord_le).subset_enlargeSites 1 _ k₂)
    exact Finset.mem_inter.2 ⟨hDY ▸ k₃, Finset.mem_union_left _ hx₂⟩
  have hYX : Y ⊆ S.p.X := by
    rw [hY, S.hpX]
    exact C.toScales.toTorus_mono hYp
  have hYW : S.A.readSites ∩ S.ℓ.support ⊆ S.ℓ.supportPlus := Finset.inter_subset_right.trans S.ℓ.support_subset_supportPlus
  -- the two alternatives on the torus
  have hplaq' (μ ν : Fin 4) (x : Site C.size) (hμ : μ ≠ ν) (hc : plaqCorners x μ ν ⊆ S.ℓ.supportPlus) : CoreLean.plaq (U.cast S.Φ.D₀.size_eq_N0) μ ν (x.cast S.Φ.D₀.size_eq_N0) = CoreLean.plaq S.p.U μ ν (x.cast S.Φ.D₀.size_eq_N0) ∨
      ∀ l ≤ n, x ∈ S.ℓ.Ω l → hs ((CoreLean.plaq (U.cast S.Φ.D₀.size_eq_N0) μ ν (x.cast S.Φ.D₀.size_eq_N0) : Matrix (Fin N) (Fin N) ℂ) - 1) ≤ t l * S.Φ.ρ.reg l * (SequenceAverages.a0 S.Φ.D₀.toSeqDom / sp S.Φ.D₀.toSeqDom.L S.Φ.D₀.toSeqDom.k l) ^ 2 := by
    rw [hpU, plaq_cast, plaq_cast]
    refine (hplaq μ ν x hμ hc).imp_right fun h l hl hx ↦ ?_
    rw [ha₀, hsp, ht]
    exact h l hl hx
  have hcurr' (μ : Fin 4) (x : Site C.size) (hb : (μ, x) ∈ innerBondsIn S.ℓ.supportPlus) :
      CoreLean.current (aC S.Φ.D₀.toSeqDom) S.Φ.c.hG (U.cast S.Φ.D₀.size_eq_N0) μ (x.cast S.Φ.D₀.size_eq_N0) = CoreLean.current (aC S.Φ.D₀.toSeqDom) S.Φ.c.hG S.p.U μ (x.cast S.Φ.D₀.size_eq_N0) ∨
      ∀ l ≤ n, x ∈ S.ℓ.Ω l → sp S.Φ.D₀.toSeqDom.L S.Φ.D₀.toSeqDom.k l ^ 3 * ‖CoreLean.current (aC S.Φ.D₀.toSeqDom) S.Φ.c.hG (U.cast S.Φ.D₀.size_eq_N0) μ (x.cast S.Φ.D₀.size_eq_N0)‖ ≤ S.Φ.ρ.Kreg * (t l * S.Φ.ρ.reg l) := by
    rw [hpU, haC, current_cast, current_cast]
    refine (hcurr μ x hb).imp_right fun h l hl hx ↦ ?_
    rw [hsp, ht]
    exact h l hl hx
  have hsq (l : ℕ) : 0 ≤ (SequenceAverages.a0 S.Φ.D₀.toSeqDom / sp S.Φ.D₀.toSeqDom.L S.Φ.D₀.toSeqDom.k l) ^ 2 := sq_nonneg _
  have hsp₀ (l : ℕ) : 0 < sp S.Φ.D₀.toSeqDom.L S.Φ.D₀.toSeqDom.k l ^ 3 := pow_pos (Lattices.sp_pos S.Φ.D₀.toSeqDom.Lpos l) 3
  have hsreg (l : ℕ) : S.Φ.ρ.factor .strict n l * S.Φ.ρ.reg l ≤ t l * S.Φ.ρ.reg l := mul_le_mul_of_nonneg_right (hst l) (hr l)
  have hUG' (μ : Fin 4) (y : Site (SequenceAverages.N0 S.Φ.D₀.toSeqDom)) : (U.cast S.Φ.D₀.size_eq_N0) μ y ∈ G.carrier := by
    obtain ⟨x, rfl⟩ : ∃ x : Site C.size, x.cast S.Φ.D₀.size_eq_N0 = y := Site.cast_surjective S.Φ.D₀.size_eq_N0 y
    rw [Config.cast_apply_cast]
    exact hUG μ x
  have hUreg : IsLayerRegular S.Φ.c.hG S.Φ.D₀.toSeqDom S.Φ.ρ.Kreg (fun i ↦ t i * S.Φ.ρ.reg i) (selfRoot S.Φ.c.hG S.Φ.D₀.toSeqDom n Ω Y (U.cast S.Φ.D₀.size_eq_N0)).P := by
    refine ⟨hKr, hUG', fun l hl hl₁ μ ν y hP ↦ ?_, fun l hl hl₁ μ y hy ↦ ?_, fun l hl μ ν y hμ hy hP ↦ ?_, fun l hl μ y hy hI ↦ ?_⟩
    · obtain ⟨x, rfl⟩ : ∃ x : Site C.size, x.cast S.Φ.D₀.size_eq_N0 = y := Site.cast_surjective S.Φ.D₀.size_eq_N0 y
      change PlaqIn (RetainedSmallField.fineSet S.Φ.D₀.toSeqDom (Ω l)) μ ν _ at hP
      rw [hΩ] at hP
      have hc : plaqCorners x μ ν ⊆ S.ℓ.Ω l := (plaqIn_fineSet_cast_iff (hfine (S.ℓ.Ω l))).1 hP
      have hx : x ∈ S.ℓ.Ω l := hc (by simp [plaqCorners])
      rcases eq_or_ne μ ν with rfl | hμ
      · have e : CoreLean.plaq (U.cast S.Φ.D₀.size_eq_N0) μ μ (x.cast S.Φ.D₀.size_eq_N0) = 1 := LatticePaths.plaq_self μ _
        change hs ((CoreLean.plaq (U.cast S.Φ.D₀.size_eq_N0) μ μ (x.cast S.Φ.D₀.size_eq_N0) : Matrix (Fin N) (Fin N) ℂ) - 1) ≤ _
        rw [e, Units.val_one, sub_self, CoreLean.SupportCont.hs_zero]
        exact mul_nonneg (mul_nonneg (ht₀ l hl) (hr l)) (hsq l)
      rcases hplaq' μ ν x hμ (hc.trans (hΩW l hl₁)) with h | h
      · change hs ((CoreLean.plaq (U.cast S.Φ.D₀.size_eq_N0) μ ν (x.cast S.Φ.D₀.size_eq_N0) : Matrix (Fin N) (Fin N) ℂ) - 1) ≤ _
        rw [h]
        refine (hp.plaq l (S.hpj.symm ▸ hl) hl₁ μ ν _ ?_).trans (mul_le_mul_of_nonneg_right (hsreg l) (hsq l))
        rw [S.hpΩ]
        exact (plaqIn_fineSet_cast_iff (hfine _)).2 (hc.trans ((S.A.h𝒳.Ω_subset_chainOldΩ l).trans (Label.chainOldΩ_subset_chainNewΩ l)))
      · exact h l hl hx
    · obtain ⟨x, rfl⟩ : ∃ x : Site C.size, x.cast S.Φ.D₀.size_eq_N0 = y := Site.cast_surjective S.Φ.D₀.size_eq_N0 y
      change _ ∈ SequenceOperators.bondsOf (RetainedSmallField.fineSet S.Φ.D₀.toSeqDom (Ω l)) μ at hy
      rw [hΩ] at hy
      have hx : x ∈ S.ℓ.Ω l := S.Φ.D₀.ef_cast_mem_toTorus_iff.1 hy.1
      rcases hcurr' μ x (hinner l hl₁ hx) with h | h
      · change ‖CoreLean.current (aC S.Φ.D₀.toSeqDom) S.Φ.c.hG (U.cast S.Φ.D₀.size_eq_N0) μ (x.cast S.Φ.D₀.size_eq_N0)‖ ≤ _
        rw [h]
        refine (hp.current l (S.hpj.symm ▸ hl) hl₁ μ _ ?_).trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hsreg l) (zero_le_one.trans hKr)) (hsp₀ l).le)
        have hsub : RetainedSmallField.fineSet S.Φ.D₀.toSeqDom (C.toScales.toTorus (S.ℓ.Ω l)) ⊆ RetainedSmallField.fineSet S.Φ.D₀.toSeqDom (S.p.Ω l) := by
          rw [S.hpΩ]
          exact Set.preimage_mono (C.toScales.toTorus_mono ((S.A.h𝒳.Ω_subset_chainOldΩ l).trans (Label.chainOldΩ_subset_chainNewΩ l)))
        exact ⟨hsub hy.1, hsub hy.2⟩
      · exact (le_div_iff₀' (hsp₀ l)).2 (h l hl hx)
    · obtain ⟨x, rfl⟩ : ∃ x : Site C.size, x.cast S.Φ.D₀.size_eq_N0 = y := Site.cast_surjective S.Φ.D₀.size_eq_N0 y
      change S.Φ.D₀.toSeqDom.ef _ ∈ Ω l at hy
      rw [hΩ] at hy
      have hx : x ∈ S.ℓ.Ω l := S.Φ.D₀.ef_cast_mem_toTorus_iff.1 hy
      change PlaqIn (RetainedSmallField.fineSet S.Φ.D₀.toSeqDom Y) μ ν _ at hP
      have hc : plaqCorners x μ ν ⊆ S.A.readSites ∩ S.ℓ.support := (plaqIn_fineSet_cast_iff (hY ▸ hfine (S.A.readSites ∩ S.ℓ.support))).1 hP
      rcases hplaq' μ ν x hμ (hc.trans hYW) with h | h
      · change hs ((CoreLean.plaq (U.cast S.Φ.D₀.size_eq_N0) μ ν (x.cast S.Φ.D₀.size_eq_N0) : Matrix (Fin N) (Fin N) ℂ) - 1) ≤ _
        rw [h]
        exact (hp.plaqIn l (S.hpj.symm ▸ hl) μ ν _ hμ (hΩp l hx) (RetainedSmallField.plaqIn_mono S.Φ.D₀.toSeqDom (Set.preimage_mono hYX) hP)).trans (mul_le_mul_of_nonneg_right (hsreg l) (hsq l))
      · exact h l hl hx
    · obtain ⟨x, rfl⟩ : ∃ x : Site C.size, x.cast S.Φ.D₀.size_eq_N0 = y := Site.cast_surjective S.Φ.D₀.size_eq_N0 y
      change S.Φ.D₀.toSeqDom.ef _ ∈ Ω l at hy
      rw [hΩ] at hy
      have hx : x ∈ S.ℓ.Ω l := S.Φ.D₀.ef_cast_mem_toTorus_iff.1 hy
      change RetainedSmallField.IsInteriorBond S.Φ.D₀.toSeqDom (RetainedSmallField.fineSet S.Φ.D₀.toSeqDom Y) μ _ at hI
      have hb : (μ, x) ∈ innerBondsIn (S.A.readSites ∩ S.ℓ.support) := (isInteriorBond_fineSet_cast_iff (hY ▸ hfine (S.A.readSites ∩ S.ℓ.support))).1 hI
      have hb' : (μ, x) ∈ innerBondsIn S.ℓ.supportPlus := mem_innerBondsIn.2 fun ν hν ↦ ⟨((mem_innerBondsIn.1 hb ν hν).1).trans hYW, ((mem_innerBondsIn.1 hb ν hν).2).trans hYW⟩
      rcases hcurr' μ x hb' with h | h
      · change _ * ‖CoreLean.current (aC S.Φ.D₀.toSeqDom) S.Φ.c.hG (U.cast S.Φ.D₀.size_eq_N0) μ (x.cast S.Φ.D₀.size_eq_N0)‖ ≤ _
        rw [h]
        exact (hp.currentIn l (S.hpj.symm ▸ hl) μ _ (hΩp l hx) (WalkFamilies.isInteriorBond_mono (Set.preimage_mono hYX) hI)).trans (mul_le_mul_of_nonneg_left (hsreg l) (zero_le_one.trans hKr))
      · exact h l hl hx
  refine ⟨hUreg.mono fun l _ ↦ mul_le_mul_of_nonneg_right (htl l) (hr l), hUreg.mono fun l hl ↦ hnar l hl, fun j hj Z hZ hreg ↦ ⟨fun l hl μ ν y hμ hy hP ↦ ?_, fun l hl μ y hy hI ↦ ?_⟩⟩
  · obtain ⟨x, rfl⟩ : ∃ x : Site C.size, x.cast S.Φ.D₀.size_eq_N0 = y := Site.cast_surjective S.Φ.D₀.size_eq_N0 y
    have hx : x ∈ S.ℓ.Ω l := S.Φ.D₀.ef_cast_mem_toTorus_iff.1 hy
    have hZ' : RetainedSmallField.fineSet S.Φ.D₀.toSeqDom Z ⊆ RetainedSmallField.fineSet S.Φ.D₀.toSeqDom (C.toScales.toTorus S.ℓ.supportPlus) := fun z hz ↦ by
      rw [hfine]
      exact WalkFamilies.ef_mem_latSupport.1 (hZ hz)
    have hc : plaqCorners x μ ν ⊆ S.ℓ.supportPlus := (plaqIn_fineSet_cast_iff (hfine S.ℓ.supportPlus)).1 (RetainedSmallField.plaqIn_mono S.Φ.D₀.toSeqDom hZ' hP)
    rcases hplaq' μ ν x hμ hc with h | h
    · rw [h]
      exact hreg.plaq l hl μ ν _ hμ hy hP
    · have h₁ : t l * S.Φ.ρ.reg l ≤ S.Φ.τr l := (le_mul_of_one_le_left (mul_nonneg (ht₀ l (hl.trans hj)) (hr l)) hKr).trans (hτ l (hl.trans hj))
      exact (h l (hl.trans hj) hx).trans (mul_le_mul_of_nonneg_right h₁ (hsq l))
  · obtain ⟨x, rfl⟩ : ∃ x : Site C.size, x.cast S.Φ.D₀.size_eq_N0 = y := Site.cast_surjective S.Φ.D₀.size_eq_N0 y
    have hx : x ∈ S.ℓ.Ω l := S.Φ.D₀.ef_cast_mem_toTorus_iff.1 hy
    have hZ' : RetainedSmallField.fineSet S.Φ.D₀.toSeqDom Z ⊆ RetainedSmallField.fineSet S.Φ.D₀.toSeqDom (C.toScales.toTorus S.ℓ.supportPlus) := fun z hz ↦ by
      rw [hfine]
      exact WalkFamilies.ef_mem_latSupport.1 (hZ hz)
    have hb : (μ, x) ∈ innerBondsIn S.ℓ.supportPlus := (isInteriorBond_fineSet_cast_iff (hfine S.ℓ.supportPlus)).1 (WalkFamilies.isInteriorBond_mono hZ' hI)
    rcases hcurr' μ x hb with h | h
    · rw [h]
      exact hreg.current l hl μ _ hy hI
    · exact (h l (hl.trans hj) hx).trans (hτ l (hl.trans hj))

end CoreLean.WilsonLoop

end
