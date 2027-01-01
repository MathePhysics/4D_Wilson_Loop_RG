module

public import CoreLean.WilsonLoop.Core.CutSourceLiftPart
public import CoreLean.WilsonLoop.Core.GrowthComparison
public import CoreLean.WilsonLoop.Core.LiftPairing
public import CoreLean.WilsonLoop.Core.SurfaceForms

/-!
# The estimate of the lifts of the cut-off source

Core, the proof of `lem:cut-source-size` ("`R³‖μ‖_∞ ≤ C_μ r`"), for the block size `L` and the gauge group: the property `Label.HasLiftEstimate` holds with numbers `C_μ` and `r₀` which depend on `N` and `L` only.

* `WilsonLoop.exists_cutoffForm`: a form with small differences on a ball, continued to the lattice.
* `WilsonLoop.Label.exists_hasLiftEstimate`: the estimate.
-/

@[expose] public section

noncomputable section

open Finset Matrix

open scoped Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

open Blocks in
/-- **A form with small values and differences on a ball, continued to the lattice**: it is multiplied by a cut-off function with the slope `1/ℓ`. -/
theorem exists_cutoffForm {n : ℕ} [NeZero n] {p : Site n} {l : ℕ} (hl : 0 < l) {A : Form1 N n} {m₀ m₁ : ℝ} (hm₀ : 0 ≤ m₀) (hm₁ : 0 ≤ m₁)
    (hA : ∀ x, dinf x p ≤ 3 * l → ∀ μ, ‖A μ x‖ ≤ m₀) (hA₁ : ∀ x, dinf x p ≤ 3 * l → ∀ μ κ, ‖A μ (x + unit n κ) - A μ x‖ ≤ m₁) :
    ∃ X : Form1 N n, (∀ x, dinf x p ≤ 2 * l → ∀ μ, X μ x = A μ x) ∧ ‖X‖ ≤ m₀ ∧ ∀ μ κ x, ‖X μ (x + unit n κ) - X μ x‖ ≤ m₁ + m₀ / l := by
  have hl₀ : (0 : ℝ) < l := by exact_mod_cast hl
  obtain ⟨χ, hχ⟩ : ∃ χ : Site n → ℝ, χ = fun x ↦ max (min (3 - (dinf x p : ℝ) / l) 1) 0 := ⟨_, rfl⟩
  have hχ₀ (x : Site n) : 0 ≤ χ x := by rw [hχ]; exact le_max_right _ _
  have hχ₁ (x : Site n) : χ x ≤ 1 := by rw [hχ]; exact max_le (min_le_right _ _) zero_le_one
  have hχ₂ (x : Site n) (hx : 3 * l ≤ dinf x p) : χ x = 0 := by
    have h₁ : (3 : ℝ) ≤ (dinf x p : ℝ) / l := (le_div_iff₀ hl₀).2 (by exact_mod_cast hx)
    rw [hχ]
    exact max_eq_right ((min_le_left _ _).trans (by linarith only [h₁]))
  have hχ₃ (x : Site n) (κ : Fin 4) : |χ (x + unit n κ) - χ x| ≤ 1 / l := by
    have h₁ : |(dinf (x + unit n κ) p : ℝ) - dinf x p| ≤ 1 := by
      have h₂ := dinf_triangle (x + unit n κ) x p
      have h₃ := dinf_triangle x (x + unit n κ) p
      rw [dinf_comm x (x + unit n κ)] at h₃
      have h₄ := dinf_add_unit x κ
      rw [abs_le]
      have h₅ : (dinf (x + unit n κ) p : ℝ) ≤ dinf x p + 1 := by exact_mod_cast (by omega : dinf (x + unit n κ) p ≤ dinf x p + 1)
      have h₆ : (dinf x p : ℝ) ≤ dinf (x + unit n κ) p + 1 := by exact_mod_cast (by omega : dinf x p ≤ dinf (x + unit n κ) p + 1)
      exact ⟨by linarith only [h₆], by linarith only [h₅]⟩
    rw [hχ]
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ (by rw [sub_self, abs_zero]; positivity))
    have h₂ : 3 - (dinf (x + unit n κ) p : ℝ) / l - (3 - (dinf x p : ℝ) / l) = -(((dinf (x + unit n κ) p : ℝ) - dinf x p) / l) := by ring
    rw [h₂, abs_neg, abs_div, abs_of_pos hl₀]
    exact div_le_div_of_nonneg_right h₁ hl₀.le
  refine ⟨fun μ x ↦ (χ x : ℂ) • A μ x, fun x hx μ ↦ ?_, ?_, fun μ κ x ↦ ?_⟩
  · have h₁ : (dinf x p : ℝ) / l ≤ 2 := (div_le_iff₀ hl₀).2 (by exact_mod_cast hx)
    have h₂ : χ x = 1 := by
      rw [hχ]
      dsimp only
      rw [min_eq_right (by linarith only [h₁]), max_eq_left zero_le_one]
    change (χ x : ℂ) • A μ x = A μ x
    rw [h₂, Complex.ofReal_one, one_smul]
  · refine (pi_norm_le_iff_of_nonneg hm₀).2 fun μ ↦ (pi_norm_le_iff_of_nonneg hm₀).2 fun x ↦ ?_
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hχ₀ x)]
    rcases le_total (dinf x p) (3 * l) with hx | hx
    · exact (mul_le_of_le_one_left (norm_nonneg _) (hχ₁ x)).trans (hA x hx μ)
    · rwa [hχ₂ x hx, zero_mul]
  · dsimp only
    rcases le_or_gt (dinf x p) (3 * l) with hx | hx
    · have h₁ : (χ (x + unit n κ) : ℂ) • A μ (x + unit n κ) - (χ x : ℂ) • A μ x = (χ (x + unit n κ) : ℂ) • (A μ (x + unit n κ) - A μ x) + ((χ (x + unit n κ) - χ x : ℝ) : ℂ) • A μ x := by
        rw [Complex.ofReal_sub, smul_sub, sub_smul]
        abel
      rw [h₁]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hχ₀ _)]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hχ₁ _)).trans (hA₁ x hx μ κ)
      · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
        exact (mul_le_mul (hχ₃ x κ) (hA x hx μ) (norm_nonneg _) (by positivity)).trans_eq (by ring)
    · have h₁ : 3 * l ≤ dinf (x + unit n κ) p := by
        have h₃ := dinf_triangle x (x + unit n κ) p
        rw [dinf_comm x (x + unit n κ)] at h₃
        have h₄ := dinf_add_unit x κ
        omega
      rw [hχ₂ x hx.le, hχ₂ _ h₁, Complex.ofReal_zero, zero_smul, zero_smul, sub_zero, norm_zero]
      positivity

namespace Label

open AverageHolo Lattices SeqDom SequenceIndex SequenceAverages SequenceOperators PairConcrete RelativeAverage Blocks

/-- **The estimate of the lifts** (Core, the proof of `lem:cut-source-size`: "`R³‖μ‖_∞ ≤ C_μr`"), for every block size `L ≥ 3`. -/
theorem exists_hasLiftEstimate [NeZero N] (G : GaugeGroup N) [CompactSpace G.carrier] [ConnectedSpace G.carrier] {L : ℕ} (hL₃ : 3 ≤ L) : ∃ Cμ r₀ : ℝ, 0 ≤ Cμ ∧ 0 < r₀ ∧ HasLiftEstimate G L Cμ r₀ := by
  obtain ⟨c₀, C₀, hc₀, hC₀, hμ⟩ := exists_norm_bondLiftAdjoint_le (N := N) hL₃
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  refine ⟨C₀ * (2058 * N), min (c₀ / 2) (1 / (96 * √N)), by positivity, by positivity, fun {C n ℓ P 𝒳 Y} hCL h𝒳 𝔟 hL he hY {β r V A} hr hrr H c hc hcells ↦ ?_⟩
  have hr₁ : 2 * r ≤ c₀ := by linarith only [hrr.trans (min_le_left _ _)]
  have hr₂ : 2 * r ≤ 1 / (48 * √N) := by
    have h₁ : 1 / (48 * √N) = 2 * (1 / (96 * √N)) := by field_simp; norm_num
    linarith only [hrr.trans (min_le_right _ _), h₁]
  have hGc : G.carrier ≤ G.complexified := G.carrier_le_complexified
  have hE := (outerSeq[h𝒳, hL, 𝔟]).size_eq_N0
  obtain ⟨W, hW⟩ : ∃ W : Finset (Site C.size), W = ℓ.chainNbhd P 𝒳 2 := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : Finset (Site C.size), T = ℓ.surfaceSites P 𝒳 Y 𝔟.eMc := ⟨_, rfl⟩
  rw [← hW, ← hT] at H
  obtain ⟨j, hj⟩ : ∃ j : ℕ, j = P.oldOrder n := ⟨_, rfl⟩
  rw [← hj] at H ⊢
  have hcj : c.1.1 = j := by rw [hj]; exact hc.1
  obtain ⟨l, hl⟩ : ∃ l : ℕ, l = C.L ^ j := ⟨_, rfl⟩
  have hl₁ : 1 ≤ l := by rw [hl]; exact Nat.one_le_pow _ _ C.L_pos
  have hl₀ : (0 : ℝ) < l := by exact_mod_cast hl₁
  have ha := C.spacing_pos 0
  have haj := C.spacing_pos j
  have hsp : C.spacing j = l * C.spacing 0 := by rw [C.spacing_eq_pow_mul j, hl, Nat.cast_pow]
  have hac : c.ac = C.spacing j := by
    rw [C.spacing_eq_pow_mul j, ← hcj, ← (outerSeq[h𝒳, hL, 𝔟]).a0_toSeqDom]
    rfl
  -- the ball about the first end of the bond
  obtain ⟨p, hp⟩ : ∃ p : Site C.size, p = (outerSeq[h𝒳, hL, 𝔟]).lbondCentre c := ⟨_, rfl⟩
  have hball (x : Site C.size) (hx : dinf x p ≤ 6 * l) : x ∈ T ∧ x ∉ siteNbhd W 3 := by
    obtain ⟨q, hq⟩ : ∃ q : ℕ, q = C.L ^ 𝔟.eMc * C.L ^ P.oldOrder n := ⟨_, rfl⟩
    have hlq : 28 * l ≤ q := by rw [hl, hq, hj]; exact AreSmallOld.twentyEight_mul_pow_le hL he (P.oldOrder n)
    have hp₁ := hc.2.1
    have hp₂ := hc.2.2
    rw [← hp, ← hW, ← hq] at hp₁ hp₂
    obtain ⟨w, hw, hpw⟩ := mem_siteNbhd.1 hp₂
    have hpT : p ∈ ℓ.surfaceSites P 𝒳 Y 𝔟.eMc := by
      refine mem_inter.2 ⟨hcells (by rw [hp]; exact C.centre_mem_bondCells_left c.2.1 (c.1.2.2, DomainSeq.lbondSite _ c)), ?_⟩
      rw [← hW, ← hq]
      exact mem_siteNbhd.2 ⟨w, hw, by omega⟩
    refine ⟨?_, fun h ↦ hp₁ ?_⟩
    · rw [hT]
      refine mem_inter.2 ⟨h𝒳.siteNbhd_subset_unionSites 𝔟 hL hY hpT (mem_siteNbhd.2 ⟨p, mem_singleton_self p, by rw [← hq]; omega⟩), ?_⟩
      rw [← hW, ← hq]
      exact mem_siteNbhd.2 ⟨w, hw, (dinf_triangle x p w).trans (by omega)⟩
    · obtain ⟨w', hw', hxw⟩ := mem_siteNbhd.1 h
      refine mem_siteNbhd.2 ⟨w', hw', (dinf_triangle p x w').trans ?_⟩
      rw [dinf_comm p x]
      omega
  have hnot {x : Site C.size} (hx : x ∉ siteNbhd W 3) {i : ℕ} (hi : i ≤ 3) : x ∉ siteNbhd W i := fun h ↦ hx (siteNbhd_mono subset_rfl hi h)
  have hV (x : Site C.size) (hx : dinf x p ≤ 6 * l) (μ : Fin 4) : V μ x = 1 := H.eq_one (μ, x) (fun h ↦ hnot (hball x hx).2 (Nat.zero_le 3) (subset_siteNbhd _ _ (mem_bondsIn.1 h).1)) (hball x hx).1
  -- the values and the differences of the form
  have hunit (x : Site C.size) (hx : dinf x p ≤ 6 * l) : (∀ μ, C.spacing j * ‖A μ x‖ ≤ r) ∧ ∀ i, C.spacing j ^ 2 * ‖Transports.gradU (C.spacing 0 : ℂ) 1 A i x‖ ≤ r := by
    have h₁ := H.unitNorm_le x (mem_sdiff.2 ⟨(hball x hx).1, hnot (hball x hx).2 (by norm_num)⟩)
    unfold unitNorm at h₁
    have h₂ : 0 ≤ C.spacing j * ‖fun μ ↦ A μ x‖ := by positivity
    have h₃ : 0 ≤ C.spacing j ^ 2 * ‖fun i ↦ Transports.gradU (C.spacing 0 : ℂ) 1 A i x‖ := by positivity
    refine ⟨fun μ ↦ ?_, fun i ↦ ?_⟩
    · exact (mul_le_mul_of_nonneg_left (norm_le_pi_norm (fun μ ↦ A μ x) μ) haj.le).trans (by linarith only [h₁, h₃])
    · exact (mul_le_mul_of_nonneg_left (norm_le_pi_norm (fun i ↦ Transports.gradU (C.spacing 0 : ℂ) 1 A i x) i) (by positivity)).trans (by linarith only [h₁, h₂])
  have hl₃ : (0 : ℝ) < 1 / l := by positivity
  have hval (x : Site C.size) (hx : dinf x p ≤ 3 * l) (μ : Fin 4) : ‖((C.spacing 0 : ℂ) • A) μ x‖ ≤ r * (1 / l) := by
    have h₁ := (hunit x (by omega)).1 μ
    rw [Pi.smul_apply, Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg ha.le, mul_one_div, le_div_iff₀' hl₀, ← mul_assoc, ← hsp]
    exact h₁
  have hdiff (x : Site C.size) (hx : dinf x p ≤ 3 * l) (μ κ : Fin 4) : ‖((C.spacing 0 : ℂ) • A) μ (x + unit C.size κ) - ((C.spacing 0 : ℂ) • A) μ x‖ ≤ r * (1 / l) ^ 2 := by
    have h₁ := (hunit x (by omega)).2 (κ, μ)
    have h₂ : Transports.gradU (C.spacing 0 : ℂ) 1 A (κ, μ) x = (C.spacing 0 : ℂ)⁻¹ • (A μ (x + unit C.size κ) - A μ x) := by
      change (C.spacing 0 : ℂ)⁻¹ • (Ad ((1 : Config N C.size) κ x) (A μ (x + unit C.size κ)) - A μ x) = _
      rw [Pi.one_apply, Pi.one_apply, Ad_one]
    rw [h₂, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg ha.le, hsp] at h₁
    rw [Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, ← smul_sub, norm_smul, Complex.norm_real, Real.norm_of_nonneg ha.le, one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀' (by positivity)]
    have h₃ : ((l : ℝ) * C.spacing 0) ^ 2 * ((C.spacing 0)⁻¹ * ‖A μ (x + unit C.size κ) - A μ x‖) = (l : ℝ) ^ 2 * (C.spacing 0 * ‖A μ (x + unit C.size κ) - A μ x‖) := by field_simp
    rwa [h₃] at h₁
  obtain ⟨X, hXA, hXn, hXd⟩ := exists_cutoffForm (by omega : 0 < l) (by positivity) (by positivity) hval hdiff
  have hXd' (μ κ : Fin 4) (x : Site C.size) : ‖X μ (x + unit C.size κ) - X μ x‖ ≤ 2 * r * (1 / l) ^ 2 := (hXd μ κ x).trans_eq (by ring)
  -- the forms of the current
  have H₀ : IsSurfaceMove G W T j 0 (2 * r) V A := by
    refine ⟨H.isGField, H.eq_one, H.form_mem, H.form_eq_zero, fun x hx ↦ (H.unitNorm_le x hx).trans (by linarith only [hr]), fun x hx _ z hz _ ↦ ?_⟩
    have h₁ (y : Site C.size) (hy : y ∈ T \ siteNbhd W 1) : C.spacing j ^ 2 * ‖fun i ↦ Transports.gradU (C.spacing 0 : ℂ) 1 A i y‖ ≤ r := by
      have h₂ := H.unitNorm_le y hy
      unfold unitNorm at h₂
      have h₃ : 0 ≤ C.spacing j * ‖fun μ ↦ A μ y‖ := by positivity
      linarith only [h₂, h₃]
    rw [Real.rpow_zero, mul_one]
    have h₂ : gradIncrement 1 A x z [] ≤ ‖fun i ↦ Transports.gradU (C.spacing 0 : ℂ) 1 A i z‖ + ‖fun i ↦ Transports.gradU (C.spacing 0 : ℂ) 1 A i x‖ := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_
      have h₃ : Ad ((1 : Config N C.size).hol []) (Transports.gradU (C.spacing 0 : ℂ) 1 A i z) = Transports.gradU (C.spacing 0 : ℂ) 1 A i z := by rw [LatticePaths.hol_nil, Ad_one]
      change ‖Ad ((1 : Config N C.size).hol []) (Transports.gradU (C.spacing 0 : ℂ) 1 A i z) - Transports.gradU (C.spacing 0 : ℂ) 1 A i x‖ ≤ _
      rw [h₃]
      exact (norm_sub_le _ _).trans (add_le_add (norm_le_pi_norm (fun i ↦ Transports.gradU (C.spacing 0 : ℂ) 1 A i z) i) (norm_le_pi_norm (fun i ↦ Transports.gradU (C.spacing 0 : ℂ) 1 A i x) i))
    have h₃ := mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ C.spacing j ^ 2)
    linarith only [h₃, h₁ x hx, h₁ z hz]
  obtain ⟨F, hF⟩ : ∃ F : SecondEntryForms N C.size, F = SecondEntryForms.ofSurfaceMove 𝔟.hG V A := ⟨_, rfl⟩
  have hsize (x : Site C.size) (hx : dinf x p ≤ 3 * l) : (∀ μ ν, C.spacing j ^ 2 * ‖F.K μ ν x‖ ≤ 2058 * N * r) ∧ ∀ μ, C.spacing j ^ 3 * ‖F.p μ x‖ ≤ 2058 * N * r := by
    have h₁ := H₀.isOfSizeOn (X := Finset.univ) (hG := 𝔟.hG) hGc (x := x) (j := j) (α := 0) le_rfl (by positivity) hr₂ le_rfl le_rfl
      (fun z hz ↦ by
        obtain ⟨w, hw, hzw⟩ := mem_siteNbhd.1 hz
        rw [mem_singleton.1 hw] at hzw
        have h₂ : C.L ^ j = l := hl.symm
        refine (hball z ((dinf_triangle z x p).trans ?_)).1
        have h₃ : dinf z x ≤ 2 * l := by rw [← h₂]; exact hzw
        omega) (fun h ↦ (hnot (hball x (by omega)).2 (by norm_num) h).elim)
    rw [← hF] at h₁
    have h₂ : 1029 * N * (2 * r) + 0 = 2058 * N * r := by ring
    rw [h₂] at h₁
    obtain ⟨hK, -, -, -, hp'⟩ := h₁
    exact ⟨fun μ ν ↦ hK x (mem_singleton_self x) μ ν (subset_univ _), fun μ ↦ hp' (μ, x) (mem_innerBondsIn.2 fun ν _ ↦ ⟨subset_univ _, subset_univ _⟩) (mem_singleton_self x)⟩
  have hcur (x : Site C.size) (hx : dinf x p ≤ 2 * l) (μ : Fin 4) : current (C.spacing 0 : ℂ) 𝔟.hG (expMul (C.spacing 0 : ℂ) A V) μ x =
      (∑ ν with ν ≠ μ, (C.spacing 0 : ℂ)⁻¹ • (F.K ν μ (x - unit C.size ν) - F.K ν μ x)) + F.p μ x := by
    have h₁ : F.p μ x = current (C.spacing 0 : ℂ) 𝔟.hG (expMul (C.spacing 0 : ℂ) A V) μ x - Ds2 (C.spacing 0 : ℂ) V (D1 (C.spacing 0 : ℂ) V A) μ x := by rw [hF]; exact IsSurfaceMove.ofSurfaceMove_p μ x
    have h₂ : Ds2 (C.spacing 0 : ℂ) V (D1 (C.spacing 0 : ℂ) V A) μ x = ∑ ν with ν ≠ μ, (C.spacing 0 : ℂ)⁻¹ • (F.K ν μ (x - unit C.size ν) - F.K ν μ x) := by
      rw [Ds2, Finset.sum_filter]
      refine Finset.sum_congr rfl fun ν _ ↦ ?_
      have h₃ : V.val ⟨x, ν, false⟩ = 1 := by
        change (V ν (x - unit C.size ν))⁻¹ = 1
        rw [hV _ ((dinf_triangle _ x p).trans (by have := dinf_sub_unit x ν; omega)) ν, _root_.inv_one]
      have h₄ (κ : Fin 4) (y : Site C.size) : F.K κ μ y = D1 (C.spacing 0 : ℂ) V A κ μ y := by
        rw [hF]
        change D1 (C.spacing 0 : ℂ) V A κ μ y + 0 = _
        rw [add_zero]
      rw [Dbw, h₃, Ad_one, h₄, h₄]
    rw [h₁, h₂]
    abel
  -- the bond on the lattice of the sequence
  have hdist {i : Fin 4} {x : Site (SequenceAverages.N0 (outerSeq[h𝒳, hL, 𝔟]).toSeqDom)} (hx : ((outerSeq[h𝒳, hL, 𝔟]).toSeqDom.ef x, i) ∈ (outerSeq[h𝒳, hL, 𝔟]).toSeqDom.Bc c.1.1 c.1.2.1 c.1.2.2) : dinf (x.cast hE.symm) p ≤ 2 * l := by
    have h₁ := C.dinf_centre_le_two_mul c.2.1 (AreSmallOld.mem_bondCells_of_mem_Bc hx).1
    have h₂ : C.L ^ c.1.1 = l := by rw [hl, hcj]
    rw [h₂] at h₁
    rw [hp]
    exact h₁
  have hsub (x : Site (SequenceAverages.N0 (outerSeq[h𝒳, hL, 𝔟]).toSeqDom)) (ν : Fin 4) : (x - unit _ ν).cast hE.symm = x.cast hE.symm - unit C.size ν := by
    refine eq_sub_of_add_eq ?_
    rw [← Site.cast_add_unit, sub_add_cancel]
  have hLl : ((L : ℝ) ^ c.1.1) = l := by rw [hcj, hl, Nat.cast_pow, hCL]
  have key := hμ (S := (outerSeq[h𝒳, hL, 𝔟]).toSeqDom) hCL (outerSeq[h𝒳, hL, 𝔟]).toSeqDom.one_le_mT 𝔟.hG c (Form1.cast hE X) ((expMul (C.spacing 0 : ℂ) A V).cast hE) (Form1.cast hE (current (C.spacing 0 : ℂ) 𝔟.hG (expMul (C.spacing 0 : ℂ) A V)))
    (fun μ x ↦ F.p μ (x.cast hE.symm)) (fun μ ν x ↦ F.K μ ν (x.cast hE.symm)) (r := 2 * r) (κ := 2058 * N * r) (by positivity) hr₁ (by positivity)
    (by
      rw [hLl]
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun ν ↦ (pi_norm_le_iff_of_nonneg (by positivity)).2 fun x ↦ ?_
      rw [Form1.cast_apply_eq]
      exact ((norm_le_pi_norm (X ν) _).trans (norm_le_pi_norm X ν)).trans (hXn.trans (mul_le_mul_of_nonneg_right (by linarith only [hr]) hl₃.le)))
    (fun ν σ x ↦ by
      rw [hLl, Form1.cast_apply_eq, Form1.cast_apply_eq, Site.cast_add_unit]
      exact hXd' ν σ _)
    (fun i x hx ↦ by
      have h₁ := hdist hx
      rw [Config.cast_apply_eq, expMul, hV _ (by omega) i, mul_one, UX, moveC, oneC, mul_one, Form1.cast_apply_eq, hXA _ h₁ i, Pi.smul_apply, Pi.smul_apply, smul_smul])
    (fun i x hx ↦ by
      have h₁ := hdist hx
      rw [Form1.cast_apply_eq, hcur _ h₁ i, aC, (outerSeq[h𝒳, hL, 𝔟]).a0_toSeqDom]
      simp only [hsub])
    (fun i x hx ν _ ↦ by
      have h₁ := hdist hx
      rw [hac, hsub]
      exact ⟨(hsize _ (by omega)).1 ν i, (hsize _ ((dinf_triangle _ (x.cast hE.symm) p).trans (by have := dinf_sub_unit (x.cast hE.symm) ν; omega))).1 ν i⟩)
    (fun i x hx ↦ by
      have h₁ := hdist hx
      rw [hac]
      exact (hsize _ (by omega)).2 i)
  rw [hac] at key
  rw [AreSmallOld.pairLiftData, Set.indicator_of_mem hc]
  exact key.trans_eq (by ring)

end Label

end CoreLean.WilsonLoop

end

end
