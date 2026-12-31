module

public import CoreLean.WilsonLoop.Core.SourceProfile
public import CoreLean.WilsonLoop.Core.UnitBoundCentre

/-!
# The field of the second link at a site

Core, `prop:chain-excess` (the proof, "The sources of the links", the source `S₂`).

The field `𝒜` of the second link is the logarithm of `e^{ia₀χ₂𝐇'₂}e^{ia₀𝒜°}e^{ia₀𝔶₃}`. The boundary field lives near the boundary of the domain, where the units of the two sequences agree. The field `𝒜°` lives in the boxes near the
old region and carries the factor `a_h/a_n`. The field `𝔶₃` is bounded in the unit of the new sequence, and the change to the unit of the old sequence gives the ratio of the two.

* `Label.AreSmallOld.spacingAt_eq_of_notMem_treatedBoxRegion`: outside the boxes the units agree.
* `Label.AreSmallOld.HasProfile.unitNorm_add_unitHolder_le`: the field `𝒜` at a site with its first differences.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.Label.AreSmallOld

open Cubes CubeGrid Blocks LatticePaths

variable {N : ℕ} {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {G : GaugeGroup N}

section Geometry

variable (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳) {y : Site C.size} {Y₂ : Finset (C.pi n ℓ.ord_le).Idx}
include h𝒳

/-- **Outside the boxes the units of the old and the new sequence agree** (Core, `def:chain-sequences`(i)): in a component the reduced domains contain the complement of the box, and elsewhere the two sequences agree. -/
theorem spacingAt_eq_of_notMem_treatedBoxRegion (hL : 28 ≤ C.L) (hy : y ∉ ℓ.treatedBoxRegion P.toOperationParams 𝒳) : (h𝒳.chainOldSeq hL).spacingAt y = (h𝒳.chainNewSeq hL).spacingAt y := by
  refine le_antisymm (h𝒳.old_spacingAt_le hL y) (C.spacing_monotone (((h𝒳.chainOldSeq hL).toDomSeq.mem_iff y _).1 ((DomainSeq.mem_toDomSeq_Ω (h𝒳.chainOldSeq hL)).2 ?_)))
  have h : y ∈ ℓ.chainNewΩ P.toOperationParams 𝒳 ((h𝒳.chainNewSeq hL).toDomSeq.sc y) := (DomainSeq.mem_toDomSeq_Ω (h𝒳.chainNewSeq hL)).1 ((h𝒳.chainNewSeq hL).toDomSeq.mem_sc y)
  change y ∈ ℓ.chainOldΩ P.toOperationParams 𝒳 ((h𝒳.chainNewSeq hL).toDomSeq.sc y)
  rw [chainNewΩ] at h
  split_ifs at h with hj
  · rcases mem_union.1 h with h | h
    · exact h
    · exact h𝒳.treatedRegion_sdiff_subset_chainOldΩ_of_le hj (mem_sdiff.2 ⟨h, hy⟩)
  · exact absurd h (notMem_empty y)

/-- **A site near the boundary of a domain which contains the components it meets lies in no box** (Core, `def:chain-pair`): a box has the distance `10MR_na_n` from the complement of its component. -/
theorem notMem_treatedBoxRegion_of_near (hc : IsUnionOfComponents 𝒳 Y₂) {m : ℕ} (hm : m ≤ 9 * (C.M * C.L ^ n)) (hy : y ∈ siteNbhd ((C.pi n ℓ.ord_le).unionSites Y₂) 1) (hy' : y ∈ siteNbhd ((C.pi n ℓ.ord_le).unionSites Y₂)ᶜ m) :
    y ∉ ℓ.treatedBoxRegion P.toOperationParams 𝒳 := by
  intro hyb
  obtain ⟨X, hX, hyX⟩ := mem_treatedBoxRegion.1 hyb
  have hX' := h𝒳 X hX
  have h₂ := hX'.isActive.baseOrder_add_one_lt
  have hy₀ : y ∈ ℓ.oldNbhd X (n - 1) 0 := hX'.oldNbhd_subset_oldNbhd hX'.isActive.oldOrder_lt_baseOrder.le (by omega) (by omega) (by norm_num) hyX
  have hpos : 0 < C.M * C.L ^ n := Nat.mul_pos (pow_pos C.L_pos _) (pow_pos C.L_pos _)
  have hR : C.M * C.L ^ n ≤ C.M * C.R n * C.L ^ n := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (pow_pos C.L_pos _))
  have hin {z : Site C.size} (hz : Blocks.dinf y z ≤ 9 * (C.M * C.L ^ n)) : z ∈ (C.pi n ℓ.ord_le).unionSites X := by
    by_contra h
    have hd := hX'.distGE_oldNbhd_last_compl y hy₀ z (mem_compl.2 h)
    omega
  obtain ⟨y', hy'Y, hyy'⟩ := mem_siteNbhd.1 hy
  obtain ⟨z, hz, hyz⟩ := mem_siteNbhd.1 hy'
  have hXY : X ⊆ Y₂ := hc X hX ⟨(C.pi n ℓ.ord_le).cubeOf y', mem_inter.2 ⟨mem_unionSites.1 (hin (by omega)), mem_unionSites.1 hy'Y⟩⟩
  exact mem_compl.1 hz (mem_unionSites.2 (hXY (mem_unionSites.1 (hin (hyz.trans hm)))))

/-- A site of a box outside `𝒲₁` lies in the domain `Ω_h` of the old sequence, so that its layer is at least the old order `h`. -/
theorem oldOrder_le_sc_of_mem_treatedBoxRegion (hL : 28 ≤ C.L) (hy : y ∈ ℓ.treatedBoxRegion P.toOperationParams 𝒳) (hy' : y ∉ ℓ.chainNbhd P.toOperationParams 𝒳 1) : P.oldOrder n ≤ (h𝒳.chainOldSeq hL).toDomSeq.sc y := by
  obtain ⟨X, hX, hyX⟩ := mem_treatedBoxRegion.1 hy
  have hX' := h𝒳 X hX
  refine ((h𝒳.chainOldSeq hL).toDomSeq.mem_iff y _).1 ((DomainSeq.mem_toDomSeq_Ω (h𝒳.chainOldSeq hL)).2 ?_)
  change y ∈ ℓ.chainOldΩ P.toOperationParams 𝒳 (P.oldOrder n)
  rw [chainOldΩ_of_le_oldOrder le_rfl]
  by_contra h
  exact hy' (mem_chainNbhd.2 ⟨X, hX, inter_Z_subset_oldNbhd hX'.oldOrder_lt 1 (mem_inter.2 ⟨ℓ.compl_Ω_subset_Z _ (mem_compl.2 h), hX'.treatedBox_subset_unionSites hyX⟩)⟩)

end Geometry

section Bound

variable [NeZero N] [CompactSpace G.carrier] {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G} {ν : FlowNumbers} {Y Y₂ : Finset (C.pi n ℓ.ord_le).Idx} {Y₁ Wp : Finset (Site C.size)} {Z : ℓ.ChainCentre G}
  {ρ₀ : ℕ → ℝ} {cb Cfl Cl e₃ Cς K ς : ℝ} {B : FlowBase N C.toScales} {𝔄 y₃ 𝒜 : Form1 N C.size} {A : ℓ.ChainArguments N} {J : LinkArgument N C.toScales} {k₂ k₃ h h₀ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {χ₂ : Site C.size → ℝ}

/-- **The field `𝒜` of the second link at a site** (Core, the proof of `prop:chain-excess`: `S₂(x) ≤ C𝔑₂(x)`, with the sites of `prop:membership-moves`): the field and its first differences with their modulus are at most the profile of the
sources with the numbers `2070(1 + 8C_fl(1 + C_l))c_b` and `2070(C₂₈ + 8C_fle^{r/4})C_ς`. -/
theorem HasProfile.unitNorm_add_unitHolder_le (hP : h𝒳.HasProfile hL 𝔫 ν.βd Y Y₂ Y₁ Z ρ₀ cb 𝔄 A J k₂ χ₂ 𝒜) (hJ : J.fluctuation = y₃) (hF : h𝒳.IsFirstConfig hL 𝔫 ν Y Z Wp Cfl Cl e₃ B 𝔄 A y₃ k₃) (hS : h𝒳.IsSecondSource hL 𝔫 ν Y₂ Z K ς J h h₀)
    (hY₂ : (C.pi n ℓ.ord_le).enlargeSites 1 ((C.pi n ℓ.ord_le).unionSites Y₂) ⊆ (C.pi n ℓ.ord_le).unionSites Y) (hc : IsUnionOfComponents 𝒳 Y₂)
    (hCfl : 0 ≤ Cfl) (hCl : 0 ≤ Cl) (hcb : 0 ≤ cb) (hK : 0 ≤ K) (hCς : 0 ≤ Cς) (he : 0 ≤ e₃) (heς : e₃ ≤ Cς * ρ₀ n) (hς : ς ≤ Cς * ρ₀ n) (hr : 0 < ν.rate) (hβ : ν.βd ∈ Set.Icc (0 : ℝ) 1) (hρ : ∀ i, 0 ≤ ρ₀ i)
    (hprof : ∀ (x y : Site C.size) (d : ℝ), (h𝒳.chainNewSeq hL).siteDist x y ≤ d → Real.exp (-(ν.rate / 8) * d) * h𝒳.layerProfile hL ρ₀ y ≤ 4 * h𝒳.layerProfile hL ρ₀ x)
    (hsm : ∀ y, ((1 + 8 * Cfl * (1 + Cl)) * cb + (K + 8 * Cfl * Real.exp (ν.rate / 4)) * Cς) * h𝒳.layerProfile hL ρ₀ y ≤ 1 / 5120)
    {y : Site C.size} (hy : y ∈ (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).plusSites) :
    let 𝔖 := h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)
    let U := ((SupportField.restrict 𝔖.X Z.base).extend 1).toConfig
    unitNorm U 𝒜 (𝔖.D.spacingAt y) y + 𝔖.unitHolder ν.βd U 𝒜 y ≤
      h𝒳.sourceProfile hL ρ₀ (ν.rate / 8) (2070 * ((1 + 8 * Cfl * (1 + Cl)) * cb)) (2070 * ((K + 8 * Cfl * Real.exp (ν.rate / 4)) * Cς)) y := by
  intro 𝔖 U
  obtain ⟨j, hj⟩ : ∃ j, 𝔖.D.toDomSeq.sc y = j := ⟨_, rfl⟩
  have hjO : (h𝒳.chainOldSeq hL).toDomSeq.sc y = j := hj
  obtain ⟨i, hi⟩ : ∃ i, (h𝒳.chainNewSeq hL).toDomSeq.sc y = i := ⟨_, rfl⟩
  have hU : LatticeKappa.IsGField G U := ((SupportField.restrict 𝔖.X Z.base).extend 1).isGField_toConfig
  have hLpos := C.L_pos
  have hLn : 0 < C.L ^ n := pow_pos hLpos n
  have hML : 28 * C.L ^ n ≤ C.M * C.L ^ n := Nat.mul_le_mul_right _ (hL.trans C.L_le_M)
  have hMc : 3 ≤ C.L ^ 𝔫.toBoundaryParams.eMc := by
    have h₁ : 2 * C.L ≤ 27 * C.L ^ 𝔫.toBoundaryParams.eMc := 𝔫.two_mul_L_le_mul_pow_eMc
    omega
  have hMcM : C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ n ≤ C.M * C.L ^ n :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hLpos ((Nat.le_add_right _ 2).trans 𝔫.toBoundaryParams.eMc_add_two_le))
  have hMcn : 3 * C.L ^ n ≤ C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ n := Nat.mul_le_mul_right _ hMc
  -- the layers of the two sequences
  have hjn : j ≤ n := by
    by_contra h
    have h' : y ∈ ℓ.chainOldΩ P.toOperationParams 𝒳 (n + 1) := (DomainSeq.mem_toDomSeq_Ω (h𝒳.chainOldSeq hL)).1 (((h𝒳.chainOldSeq hL).toDomSeq.mem_iff y (n + 1)).2 (by omega))
    rw [chainOldΩ_of_gt n.lt_succ_self] at h'
    exact notMem_empty y h'
  have hin : i ≤ n := by
    by_contra h
    have h' : y ∈ ℓ.chainNewΩ P.toOperationParams 𝒳 (n + 1) := (DomainSeq.mem_toDomSeq_Ω (h𝒳.chainNewSeq hL)).1 (((h𝒳.chainNewSeq hL).toDomSeq.mem_iff y (n + 1)).2 (by omega))
    rw [chainNewΩ, ite_eq_right (by omega)] at h'
    exact notMem_empty y h'
  have hji : j ≤ i := by
    rw [← hjO, ← hi]
    exact ((h𝒳.chainNewSeq hL).toDomSeq.mem_iff y _).1 ((DomainSeq.mem_toDomSeq_Ω (h𝒳.chainNewSeq hL)).2
      (chainOldΩ_subset_chainNewΩ _ ((DomainSeq.mem_toDomSeq_Ω (h𝒳.chainOldSeq hL)).1 ((h𝒳.chainOldSeq hL).toDomSeq.mem_sc y))))
  have hLj : C.L ^ j ≤ C.L ^ n := Nat.pow_le_pow_right hLpos hjn
  have hLi : C.L ^ i ≤ C.L ^ n := Nat.pow_le_pow_right hLpos hin
  -- the ball of the unit lies in `Y₂^∼`
  obtain ⟨y', hy'Y, hyy'⟩ := mem_siteNbhd.1 (mem_inter.1 hy).2
  have hy'₂ : y' ∈ (C.pi n ℓ.ord_le).unionSites Y₂ := (mem_sdiff.1 hy'Y).1
  have hball {p : Site C.size} (hp : Blocks.dinf y p ≤ C.L ^ n + 2) : p ∈ 𝔖.X := by
    refine (C.pi n ℓ.ord_le).siteNbhd_subset_enlargeSites 1 _ (mem_siteNbhd.2 ⟨y', hy'₂, ?_⟩)
    rw [mul_one, C.pi_side]
    have h₁ := Blocks.dinf_triangle p y y'
    rw [Blocks.dinf_comm p y] at h₁
    omega
  have hunit (p : Site C.size) (μ : Fin 4) {t : ℕ} (hp : Blocks.dinf y p ≤ t) : Blocks.dinf y (p + unit _ μ) ≤ t + 1 := by
    have h₁ := Blocks.dinf_triangle y p (p + unit _ μ)
    have h₂ := dinf_add_unit p μ
    rw [Blocks.dinf_comm] at h₂
    omega
  have hd1 {p : Site C.size} (hp : d1 y p ≤ C.L ^ j) : Blocks.dinf y p ≤ C.L ^ n := (dinf_le_d1 y p).trans (hp.trans hLj)
  have hinner (p : Site C.size) (hp : d1 y p ≤ C.L ^ j) : IsInnerSite 𝔖.X p := fun κ ↦
    ⟨mem_bondsIn.2 ⟨hball ((hd1 hp).trans (by omega)), hball ((hunit p κ (hd1 hp)).trans (by omega))⟩, fun μ ↦
      mem_bondsIn.2 ⟨hball ((hunit p μ (hd1 hp)).trans (by omega)), hball (hunit _ κ (hunit p μ (hd1 hp)))⟩⟩
  have hballj (p : Site C.size) (hp : d1 y p ≤ C.L ^ j) : p ∈ 𝔖.X := (mem_bondsIn.1 (hinner p hp 0).1).1
  -- the numbers at the site
  obtain ⟨p₀, hp₀⟩ : ∃ p₀, p₀ = h𝒳.layerProfile hL ρ₀ y := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = (h𝒳.chainOldSeq hL).spacingAt y / (h𝒳.chainNewSeq hL).spacingAt y := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = ℓ.boxDecay P.toOperationParams 𝒳 (ν.rate / 8) y := ⟨_, rfl⟩
  have hp₀' : 0 ≤ p₀ := hp₀ ▸ h𝒳.layerProfile_nonneg hL hρ y
  have hq' : 0 < q ∧ q ≤ 1 := hq ▸ h𝒳.spacing_ratio_mem hL y
  have hb' : 0 ≤ b := hb ▸ boxDecay_nonneg
  have hb₁ : b ≤ 1 := hb ▸ boxDecay_le_one (by linarith only [hr])
  have hqs : C.spacing j / C.spacing i = q := by rw [hq, ← hjO, ← hi]; rfl
  obtain ⟨ν₀, hν₀⟩ : ∃ ν₀, ν₀ = cb * q * p₀ := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = K * Cς * b * q * p₀ := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, u = q * (8 * Cfl * ((1 + Cl) * cb + Cς * Real.exp (ν.rate / 4) * b) * p₀) := ⟨_, rfl⟩
  have hν₀' : 0 ≤ ν₀ := hν₀ ▸ mul_nonneg (mul_nonneg hcb hq'.1.le) hp₀'
  have hw' : 0 ≤ w := hw ▸ mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hK hCς) hb') hq'.1.le) hp₀'
  have hF₀ : 0 ≤ 8 * Cfl * ((1 + Cl) * cb + Cς * Real.exp (ν.rate / 4) * b) * p₀ :=
    mul_nonneg (mul_nonneg (by linarith only [hCfl]) (add_nonneg (mul_nonneg (by linarith only [hCl]) hcb) (mul_nonneg (mul_nonneg hCς (Real.exp_pos _).le) hb'))) hp₀'
  have hu' : 0 ≤ u := hu ▸ mul_nonneg hq'.1.le hF₀
  have hsum : ν₀ + w + u = ((1 + 8 * Cfl * (1 + Cl)) * cb + (K + 8 * Cfl * Real.exp (ν.rate / 4)) * Cς * b) * q * p₀ := by
    rw [hν₀, hw, hu]
    ring
  have hs₁ : ν₀ + w + u ≤ 1 / 5120 := by
    refine le_trans ?_ (hsm y)
    rw [hsum, ← hp₀]
    refine mul_le_mul_of_nonneg_right ?_ hp₀'
    have k₁ : 0 ≤ (1 + 8 * Cfl * (1 + Cl)) * cb := mul_nonneg (add_nonneg zero_le_one (mul_nonneg (by linarith only [hCfl]) (by linarith only [hCl]))) hcb
    have k₂ : 0 ≤ (K + 8 * Cfl * Real.exp (ν.rate / 4)) * Cς := mul_nonneg (add_nonneg hK (mul_nonneg (by linarith only [hCfl]) (Real.exp_pos _).le)) hCς
    have k₃ : (K + 8 * Cfl * Real.exp (ν.rate / 4)) * Cς * b ≤ (K + 8 * Cfl * Real.exp (ν.rate / 4)) * Cς := mul_le_of_le_one_right k₂ hb₁
    exact (mul_le_of_le_one_right (add_nonneg k₁ (mul_nonneg k₂ hb')) hq'.2).trans (add_le_add_right k₃ _)
  -- the boundary field
  have i₁ : IsUnitBoundAt C.toScales U (CoreLean.WilsonLoop.scaleForm (fun x ↦ (χ₂ x : ℂ)) J.outer) j (C.L ^ j) ν.βd y (10 * ν₀) (16 * ν₀) := by
    by_cases hnear : y ∈ siteNbhd ((C.pi n ℓ.ord_le).unionSites Y₂)ᶜ (7 * (C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ n))
    · have hbox : y ∉ ℓ.treatedBoxRegion P.toOperationParams 𝒳 := h𝒳.notMem_treatedBoxRegion_of_near hc (by omega) (mem_siteNbhd.2 ⟨y', hy'₂, hyy'⟩) hnear
      have hq₁ : q = 1 := by rw [hq, h𝒳.spacingAt_eq_of_notMem_treatedBoxRegion hL hbox, div_self ((h𝒳.chainNewSeq hL).spacingAt_pos y).ne']
      have k := LocalisedSetting.isUnitBoundAt_of_forall_mem_X (𝔖 := 𝔖) (U := U) (c := J.outer) hU hβ.1 hj hballj (hP.second_le y hy hnear)
      have k' := k.scaleForm (φ := χ₂) (κ := 1) hU (hP.cutoff.smaller hjn) le_rfl le_rfl hβ.1 le_rfl hβ.2 (mul_nonneg hcb (h𝒳.layerProfile_nonneg hL hρ y))
      rw [div_self (C.spacing_pos j).ne', one_mul, one_mul, ← hp₀] at k'
      refine k'.mono (le_of_eq ?_) (le_of_eq ?_) <;> rw [hν₀, hq₁] <;> ring
    · refine (isUnitBoundAt_zero.congr_form fun p hp κ ↦ ?_).mono (by linarith only [hν₀']) (by linarith only [hν₀'])
      have hz {p' : Site C.size} (hp' : Blocks.dinf y p' ≤ C.L ^ n + 1) (κ : Fin 4) : (0 : Form1 N C.size) κ p' = CoreLean.WilsonLoop.scaleForm (fun x ↦ (χ₂ x : ℂ)) J.outer κ p' := by
        have h₀ : χ₂ p' = 0 := by
          refine hP.boundary_cutoff.eq_zero p' (hball (by omega)) fun h ↦ hnear ?_
          obtain ⟨z, hz, hpz⟩ := mem_siteNbhd.1 h
          refine mem_siteNbhd.2 ⟨z, hz, ?_⟩
          have h₁ := Blocks.dinf_triangle y p' z
          have h₂ : Blocks.dinf p' z ≤ 6 * (C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ n) := by rw [← mul_assoc]; exact hpz
          omega
        change (0 : Matrix (Fin N) (Fin N) ℂ) = (χ₂ p' : ℂ) • J.outer κ p'
        rw [h₀, Complex.ofReal_zero, zero_smul]
      exact ⟨hz ((hd1 hp).trans (by omega)) κ, fun μ ↦ hz (hunit p μ (hd1 hp)) κ⟩
  -- the field in the boxes
  have i₂ : IsUnitBoundAt C.toScales U J.inner j (C.L ^ j) ν.βd y (5 * w) w := by
    by_cases hbox : y ∈ ℓ.treatedBoxRegion P.toOperationParams 𝒳
    · obtain ⟨X, hX, hyX⟩ := mem_treatedBoxRegion.1 hbox
      have hyT : y ∈ ℓ.treatedRegion 𝒳 := mem_treatedRegion.2 ⟨X, hX, (h𝒳 X hX).treatedBox_subset_unionSites hyX⟩
      have hin' : i = n := hi ▸ h𝒳.sc_chainNewSeq_of_mem hL hyT
      have hpn : p₀ = ρ₀ n := hp₀ ▸ h𝒳.layerProfile_of_mem hL hyT
      have hhj : P.oldOrder n ≤ j := hjO ▸ h𝒳.oldOrder_le_sc_of_mem_treatedBoxRegion hL hbox (notMem_chainNbhd_one_of_mem_plusSites hy)
      have hb₂ : 1 ≤ b := by
        have k := exp_le_boxDecay (ℓ := ℓ) (P := P.toOperationParams) (𝒳 := 𝒳) (c := ν.rate / 8) (x := y) hbox
        rwa [Blocks.dinf_self, Nat.cast_zero, zero_div, mul_zero, neg_zero, Real.exp_zero, ← hb] at k
      have hqh : C.spacing (P.oldOrder n) / C.spacing n ≤ q := by
        rw [← hqs, hin']
        exact div_le_div_of_nonneg_right (C.spacing_monotone hhj) (C.spacing_pos n).le
      have hqh₀ : 0 ≤ C.spacing (P.oldOrder n) / C.spacing n := (div_pos (C.spacing_pos _) (C.spacing_pos n)).le
      refine LocalisedSetting.isUnitBoundAt_of_forall_mem_X (𝔖 := 𝔖) (U := U) (c := J.inner) hU hβ.1 hj hballj ((hS.inner_le y hy).trans ?_)
      calc K * (C.spacing (P.oldOrder n) / C.spacing n) * ς ≤ K * (C.spacing (P.oldOrder n) / C.spacing n) * (Cς * ρ₀ n) := mul_le_mul_of_nonneg_left hς (mul_nonneg hK hqh₀)
        _ ≤ K * q * (Cς * ρ₀ n) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hqh hK) (mul_nonneg hCς (hρ n))
        _ = K * Cς * 1 * q * p₀ := by rw [hpn]; ring
        _ ≤ K * Cς * b * q * p₀ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb₂ (mul_nonneg hK hCς)) hq'.1.le) hp₀'
        _ = w := hw.symm
    · refine (isUnitBoundAt_zero.congr_form fun p hp κ ↦ ?_).mono (by linarith only [hw']) hw'
      have hz {p' : Site C.size} (hp' : Blocks.dinf y p' ≤ C.L ^ n + 1) (κ : Fin 4) : (0 : Form1 N C.size) κ p' = J.inner κ p' := by
        refine (hS.inner_eq_zero κ p' fun h ↦ ?_).symm
        obtain ⟨z, hz, hpz⟩ := mem_siteNbhd.1 h
        have hyZ : y ∈ (ℓ.chainReducedRegion P.toOperationParams 𝒳)ᶜ := mem_compl.2 fun h' ↦ hbox (h𝒳.chainReducedRegion_subset_treatedBoxRegion h')
        have h₁ := h𝒳.distGE_chainNbhd_two_compl_chainReducedRegion z hz y hyZ
        have h₂ := Blocks.dinf_triangle z p' y
        rw [Blocks.dinf_comm z p', Blocks.dinf_comm p' y] at h₂
        have h₃ : C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ P.oldOrder n ≤ C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ n := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hLpos (P.oldOrder_le n))
        have h₄ : 28 * (C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ n) ≤ C.M * C.L ^ n := by
          rw [← mul_assoc]
          refine Nat.mul_le_mul_right _ ?_
          calc 28 * C.L ^ 𝔫.toBoundaryParams.eMc ≤ C.L * C.L ^ 𝔫.toBoundaryParams.eMc := Nat.mul_le_mul_right _ hL
            _ = C.L ^ (𝔫.toBoundaryParams.eMc + 1) := by rw [pow_succ, mul_comm]
            _ ≤ C.M := Nat.pow_le_pow_right hLpos ((Nat.le_succ _).trans 𝔫.toBoundaryParams.eMc_add_two_le)
        rw [mul_assoc] at hpz
        omega
      exact ⟨hz ((hd1 hp).trans (by omega)) κ, fun μ ↦ hz (hunit p μ (hd1 hp)) κ⟩
  -- the field of the first link
  have i₃ : IsUnitBoundAt C.toScales U J.fluctuation j (C.L ^ j) ν.βd y (5 * u) u := by
    rw [hJ]
    obtain ⟨𝔖₁, h𝔖₁⟩ : ∃ 𝔖₁, 𝔖₁ = h𝒳.firstSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y) := ⟨_, rfl⟩
    have hXY : 𝔖.X ⊆ (C.pi n ℓ.ord_le).unionSites Y := hY₂
    have hyY : y ∈ (C.pi n ℓ.ord_le).unionSites Y := hXY (mem_inter.1 hy).1
    have hX₁ : (C.pi n ℓ.ord_le).unionSites Y ⊆ 𝔖₁.X := h𝔖₁ ▸ (C.pi n ℓ.ord_le).subset_enlargeSites 1 _
    have hi₁ : 𝔖₁.D.toDomSeq.sc y = i := h𝔖₁ ▸ hi
    have hi₂ : 𝔖₁.D'.toDomSeq.sc y = i := by
      have hiff (m : ℕ) : m ≤ 𝔖₁.D'.toDomSeq.sc y ↔ m ≤ i := by
        rw [← 𝔖₁.D'.toDomSeq.mem_iff y m, ← hi, ← (h𝒳.chainNewSeq hL).toDomSeq.mem_iff y m, DomainSeq.mem_toDomSeq_Ω, DomainSeq.mem_toDomSeq_Ω]
        subst h𝔖₁
        exact mem_newSeqOn_Ω_iff hY₂ hy'₂ (hyy'.trans (by omega))
      exact le_antisymm ((hiff _).1 le_rfl) ((hiff _).2 le_rfl)
    have hFy := hF.isFormBoundAt y hyY
    rw [← h𝔖₁] at hFy
    obtain ⟨F, hFe⟩ : ∃ F, F = 8 * Cfl * ((1 + Cl) * cb + Cς * Real.exp (ν.rate / 4) * b) * p₀ := ⟨_, rfl⟩
    have hle := hP.firstBound_le hCfl hCl hcb he heς hr hρ hprof hCς y
    rw [← hb, ← hp₀, ← hFe, firstBound, ← h𝔖₁] at hle
    have hFb := hFy.mono hle
    have hF' : 0 ≤ F := hFe ▸ hF₀
    have hU₁ : LatticeKappa.IsGField G ((SupportField.restrict 𝔖₁.X Z.base).extend 1).toConfig := ((SupportField.restrict 𝔖₁.X Z.base).extend 1).isGField_toConfig
    have hsp₁ : 𝔖₁.D.spacingAt y = C.spacing i := congrArg C.spacing hi₁
    have hsp₂ : 𝔖₁.D'.spacingAt y = C.spacing i := congrArg C.spacing hi₂
    have k : IsUnitBoundAt C.toScales ((SupportField.restrict 𝔖₁.X Z.base).extend 1).toConfig y₃ i (C.L ^ j) ((1 + ν.βd) / 2) y (5 * F) F := by
      refine IsUnitBoundAt.of_centre hU₁ (by linarith only [hβ.1]) (Nat.pow_le_pow_right hLpos hji) (hsp₁ ▸ hFb.1) fun z γ hγ hz ↦ ?_
      have k := hFb.2 z (hX₁ (hXY (hballj z hz))) γ hγ (by rw [hi₂]; exact hz.trans (Nat.pow_le_pow_right hLpos hji))
      rw [hsp₁, hsp₂, hi₂] at k
      rw [sq]
      exact k
    have hUU : EqOnBondsIn 𝔖.X ((SupportField.restrict 𝔖₁.X Z.base).extend 1).toConfig U :=
      ((SupportField.eqOnBondsIn_toConfig_extend_restrict 𝔖₁.X Z.base 1).mono (hXY.trans hX₁)).trans (SupportField.eqOnBondsIn_toConfig_extend_restrict 𝔖.X Z.base 1).symm
    have k' := (k.congr_config (U' := U) (Λ := 𝔖.X) hinner hUU).smallerUnit hU hji le_rfl hβ.1 (by linarith only [hβ.2]) hβ.2 hF'
    rw [hqs] at k'
    refine k'.mono (le_of_eq ?_) (le_of_eq ?_) <;> rw [hu, hFe]
    ring
  -- the product
  have i₄ := i₂.movedForm hU le_rfl hβ.2 i₃ (by linarith only [hs₁, hν₀'])
  have i₅ := i₁.movedForm hU le_rfl hβ.2 i₄ (by linarith only [hs₁, hν₀', hw', hu'])
  have i₆ : IsUnitBoundAt C.toScales U 𝒜 j (C.L ^ j) ν.βd y (20 * (ν₀ + w + u)) (2050 * (ν₀ + w + u)) := by
    refine (i₅.congr_form fun p hp κ ↦ ⟨(hP.link_move (κ, p) (hinner p hp κ).1).symm, fun μ ↦ (hP.link_move (κ, p + unit _ μ) ((hinner p hp κ).2 μ)).symm⟩).mono ?_ ?_
    · linarith only
    · linarith only [hν₀', hw', hu']
  refine (i₆.unitNorm_add_unitHolder_le (𝔖 := 𝔖) hj (by linarith only [hν₀', hw', hu'])).trans (le_of_eq ?_)
  rw [sourceProfile, ← hp₀, ← hq, ← hb, hsum]
  ring

end Bound

end CoreLean.WilsonLoop.Label.AreSmallOld

end
