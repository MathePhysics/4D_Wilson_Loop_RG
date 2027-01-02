module

public import CoreLean.WilsonLoop.Core.ContinuedPlaquettes
public import CoreLean.WilsonLoop.Core.CurrentLocality

/-!
# The current of the continued centre

Core, `lem:third-gauge-regular`, `prop:third-pair-base`.

* `OperationFamily.IsReadingComparison.cutCentre_current_le`: the current of the moved gauge field of the argument lies, up to a small error, between that of the argument and that of the third configuration.
* `OperationFamily.IsReadingComparison.continuedCentre_current_le`: the current of the continued field.
-/

@[expose] public section

open Filter Topology Metric Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Label Cubes Lattices SeqDom PairConcrete SequenceAverages RetainedVariational ParamExp LatticePaths OperationFamily

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {B : OperationBase G} {K : OperationConstants G B} {T : ThresholdData} {f c ϖ : ℝ} {a : StepNumbers} {C : CubeSystem} {n : ℕ}

omit [NeZero N] [CompactSpace G.carrier] in
/-- No bond of a plaquette starts at its last corner, on a torus with at least three sites in each direction. -/
theorem add_unit_notMem_plaqCorners {m : ℕ} [NeZero m] (hm : 3 ≤ m) {y : Site m} {μ ν σ : Fin 4} (hν : ν ≠ μ) : y + unit m ν + unit m μ + unit m σ ∉ plaqCorners y ν μ := by
  have h₁ : (1 : ZMod m) ≠ 0 := by
    have h := (ZMod.natCast_eq_zero_iff 1 m).not.2 fun h ↦ by
      have h' := Nat.le_of_dvd one_pos h
      omega
    exact_mod_cast h
  have h₂ : (1 : ZMod m) + 1 ≠ 0 := by
    have h := (ZMod.natCast_eq_zero_iff 2 m).not.2 fun h ↦ by
      have h' := Nat.le_of_dvd two_pos h
      omega
    rw [one_add_one_eq_two]
    exact_mod_cast h
  intro hmem
  have key (c : Site m) (hc : unit m σ + c = 0) (hcσ : c σ = 0 ∨ c σ = 1) : False := by
    have h := congrFun hc σ
    have e : unit m σ σ = 1 := by simp [unit]
    rw [Pi.add_apply, e, Pi.zero_apply] at h
    rcases hcσ with k | k
    · rw [k, add_zero] at h
      exact h₁ h
    · rw [k] at h
      exact h₂ h
  have hone (τ : Fin 4) : unit m τ σ = 0 ∨ unit m τ σ = 1 := by
    by_cases k : σ = τ
    · subst k
      exact Or.inr (by simp [unit])
    · exact Or.inl (by simp [unit, Pi.single_eq_of_ne k])
  have hwy : y + unit m ν + unit m μ + unit m σ = y ∨ y + unit m ν + unit m μ + unit m σ = y + unit m ν ∨ y + unit m ν + unit m μ + unit m σ = y + unit m μ ∨ y + unit m ν + unit m μ + unit m σ = y + unit m ν + unit m μ := by
    simpa only [plaqCorners, Finset.mem_insert, Finset.mem_singleton] using hmem
  rcases hwy with h | h | h | h
  · refine key (unit m ν + unit m μ) ?_ ?_
    · have h' : y + (unit m σ + (unit m ν + unit m μ)) = y + 0 := (by abel : y + (unit m σ + (unit m ν + unit m μ)) = y + unit m ν + unit m μ + unit m σ).trans (h.trans (add_zero y).symm)
      exact add_left_cancel h'
    · rw [Pi.add_apply]
      by_cases k : σ = ν
      · have e : unit m μ σ = 0 := by simp [unit, Pi.single_eq_of_ne (k.trans_ne hν)]
        rw [e, add_zero]
        exact hone ν
      · have e : unit m ν σ = 0 := by simp [unit, Pi.single_eq_of_ne k]
        rw [e, zero_add]
        exact hone μ
  · refine key (unit m μ) ?_ (hone μ)
    have h' : (y + unit m ν) + (unit m σ + unit m μ) = (y + unit m ν) + 0 := (by abel : (y + unit m ν) + (unit m σ + unit m μ) = y + unit m ν + unit m μ + unit m σ).trans (h.trans (add_zero _).symm)
    exact add_left_cancel h'
  · refine key (unit m ν) ?_ (hone ν)
    have h' : (y + unit m μ) + (unit m σ + unit m ν) = (y + unit m μ) + 0 := (by abel : (y + unit m μ) + (unit m σ + unit m ν) = y + unit m ν + unit m μ + unit m σ).trans (h.trans (add_zero _).symm)
    exact add_left_cancel h'
  · refine key 0 ?_ (Or.inl rfl)
    have h' : (y + unit m ν + unit m μ) + (unit m σ + 0) = (y + unit m ν + unit m μ) + 0 := by rw [add_zero, add_zero]; exact h
    exact add_left_cancel h'

/-- The numbers of the plaquettes are nonnegative. -/
theorem OperationFamily.reg_nonneg (S : OperationFamily G K T f c ϖ a C n) (i : ℕ) : 0 ≤ S.Φ.ρ.reg i := by
  have e : S.Φ.ρ.reg i = ϖ * S.Φ.ρ.ρ₀ i := by
    rw [S.hρ]
    rfl
  rw [e]
  exact mul_nonneg (K.hϖ₀.trans_le S.hϖ).le (S.hΦ.valid.ρ₀_nonneg i)

/-- **The current of the gauge field of the argument moved by the cut form** (Core, `lem:third-gauge-regular`): at a bond whose plaquettes lie in the outer reading set it is the convex combination of the currents of the argument and of the third configuration, up to a small multiple of the radius at the site. -/
theorem OperationFamily.IsReadingComparison.cutCentre_current_le [ConnectedSpace G.carrier] {S : OperationFamily G K T f c ϖ a C n} {χ : Site C.size → ℝ} (h : S.IsReadingCutoff χ) {g : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {𝔥 : Form1 N C.size} {κ : ℝ} (H : S.IsReadingComparison g 𝔥 κ)
    (hκ₀ : 0 ≤ κ) (hR : ∀ x, S.siteRadius x ≤ 1) (hreg : ∀ i, (C.L : ℝ) ^ 2 * S.Φ.ρ.reg i ≤ 1 / (48 * Real.sqrt N)) (hE : (1 + 42 * (C.L : ℝ) ^ 6) * κ ≤ 1 / (48 * Real.sqrt N)) {μ : Fin 4} {x : Site C.size} (hb : (μ, x) ∈ innerBondsIn S.A.outerReadingSet) :
    C.spacing (S.ℓ.toDomainSeq.toDomSeq.sc x) ^ 3 * ‖CoreLean.current (C.spacing 0 : ℂ) S.Φ.c.hG (S.cutCentre χ g 𝔥) μ x‖ ≤
      (1 - χ x) * (C.spacing (S.ℓ.toDomainSeq.toDomSeq.sc x) ^ 3 * ‖CoreLean.current (C.spacing 0 : ℂ) S.Φ.c.hG S.field μ x‖) +
        χ x * (C.spacing (S.ℓ.toDomainSeq.toDomSeq.sc x) ^ 3 * ‖CoreLean.current (C.spacing 0 : ℂ) S.Φ.c.hG S.link.field.toConfig μ x‖) + (30 * (42 * (C.L : ℝ) ^ 6) + 512 * N * (2 + 42 * (C.L : ℝ) ^ 6)) * κ * S.siteRadius x := by
  obtain ⟨i, hi⟩ : ∃ i, i = S.ℓ.toDomainSeq.toDomSeq.sc x := ⟨_, rfl⟩
  have hin : i ≤ n := hi ▸ S.ℓ.sc_le x
  have hxi : x ∈ S.ℓ.Ω i := hi ▸ S.ℓ.toDomainSeq.toDomSeq.mem_sc x
  have hc : G.carrier ≤ G.complexified := GaugeGroup.carrier_le_complexified G
  have hL₀ : (0 : ℝ) < C.L := by exact_mod_cast C.L_pos
  have hL₁ : (1 : ℝ) ≤ C.L := by exact_mod_cast C.L_pos
  obtain ⟨ν₀, hν₀⟩ : ∃ ν₀ : Fin 4, ν₀ ≠ μ := exists_ne μ
  have hxO : x ∈ S.A.outerReadingSet := (mem_innerBondsIn.1 hb ν₀ hν₀).1 (by simp [plaqCorners])
  -- the layer below
  obtain ⟨j, hj, hij, hyj⟩ : ∃ j ≤ n, i ≤ j + 1 ∧ ∀ y, dinf y x ≤ 1 → y ∈ S.ℓ.Ω j := by
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · exact ⟨0, Nat.zero_le _, by omega, fun y _ ↦ (Finset.ext_iff.1 S.ℓ.toDomainSeq.Ω_zero y).2 (Finset.mem_univ y)⟩
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      refine ⟨j, by omega, le_rfl, fun y hy ↦ S.ℓ.mem_Ω_of_dinf_le hin hxi (hy.trans ?_)⟩
      exact Nat.mul_pos (Nat.mul_pos (by norm_num) (Nat.pow_pos C.L_pos)) (Nat.pow_pos C.L_pos)
  have hyx (ν : Fin 4) {y : Site C.size} (hy : y ∈ ({x, x - unit _ ν} : Finset (Site C.size))) : dinf y x ≤ 1 := by
    rcases Finset.mem_insert.1 hy with rfl | hy
    · rw [dinf_self]
      exact Nat.zero_le _
    · rw [Finset.mem_singleton.1 hy, dinf_comm]
      exact dinf_self_sub_unit x ν
  have hratio : C.spacing 0 / C.spacing j ≤ C.L * (C.spacing 0 / C.spacing i) := by
    have hji : C.spacing i ≤ C.L * C.spacing j := by
      have e₁ : C.spacing i = (C.L : ℝ) ^ i * C.spacing 0 := C.toScales.spacing_eq_pow_mul i
      have e₂ : C.spacing j = (C.L : ℝ) ^ j * C.spacing 0 := C.toScales.spacing_eq_pow_mul j
      rw [e₁, e₂, ← mul_assoc, ← pow_succ']
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL₁ hij) (C.spacing_pos 0).le
    rw [← mul_div_assoc, div_le_div_iff₀ (C.spacing_pos j) (C.spacing_pos i)]
    have h' := mul_le_mul_of_nonneg_left hji (C.spacing_pos 0).le
    linarith only [h']
  have hp (ν : Fin 4) (hν : ν ≠ μ) (y : Site C.size) (hy : y ∈ ({x, x - unit _ ν} : Finset (Site C.size))) :
      hs ((plaq S.field ν μ y : Matrix (Fin N) (Fin N) ℂ) - 1) ≤ (C.L : ℝ) ^ 2 * S.Φ.ρ.reg j * (C.spacing 0 / C.spacing i) ^ 2 := by
    have hcorn : plaqCorners y ν μ ⊆ S.A.outerReadingSet := plaqCorners_subset_of_mem_innerBondsIn hb hν hy
    refine (S.argument_plaq_le hj hν (Label.chainOldΩ_subset_chainNewΩ j (S.A.h𝒳.Ω_subset_chainOldΩ j (hyj y (hyx ν hy)))) ((hcorn.trans Finset.sdiff_subset).trans S.readingNbhd_subset_argument)).trans ?_
    have h₁ : S.Φ.ρ.factor .strict n j * S.Φ.ρ.reg j ≤ S.Φ.ρ.reg j := mul_le_of_le_one_left (S.reg_nonneg j) ((S.factor_strict_mem n j).2.trans (by norm_num))
    have h₂ : (C.spacing 0 / C.spacing j) ^ 2 ≤ (C.L * (C.spacing 0 / C.spacing i)) ^ 2 := pow_le_pow_left₀ (div_pos (C.spacing_pos 0) (C.spacing_pos j)).le hratio 2
    calc S.Φ.ρ.factor .strict n j * S.Φ.ρ.reg j * (C.spacing 0 / C.spacing j) ^ 2 ≤ S.Φ.ρ.reg j * (C.L * (C.spacing 0 / C.spacing i)) ^ 2 := mul_le_mul h₁ h₂ (sq_nonneg _) (S.reg_nonneg j)
      _ = (C.L : ℝ) ^ 2 * S.Φ.ρ.reg j * (C.spacing 0 / C.spacing i) ^ 2 := by ring
  have hH (ν : Fin 4) (_hν : ν ≠ μ) (y : Site C.size) (hy : y ∈ ({x, x - unit _ ν} : Finset (Site C.size))) : unitNorm (S := C.toScales) S.field 𝔥 (C.spacing i) y ≤ κ * S.siteRadius x := by
    rw [hi]
    refine H.unitNorm_le x hxO y ?_
    rcases Finset.mem_insert.1 hy with rfl | hy
    · rw [Transports.d1_self]
      exact Nat.zero_le _
    · rw [Finset.mem_singleton.1 hy]
      exact WalkLocal.d1_sub_unit_le x ν
  have hχ := h.isCutoffAt x
  rw [← hi] at hχ ⊢
  have key := centreCurrentMixAt (S := C.toScales) (U := S.field) (V := S.link.field.toConfig) (H := 𝔥) (g := g) (χ := χ) (X := S.A.outerReadingSet) (x := x) (μ := μ) (a := C.spacing i) (E := κ * S.siteRadius x) (t := (C.L : ℝ) ^ 2 * S.Φ.ρ.reg j) (κ := 42 * (C.L : ℝ) ^ 6)
    S.Φ.c.hG hc S.field_isGField H.gauge_mem hχ (C.toScales.spacing_monotone (Nat.zero_le i)) H.eqOn H.form_mem hb hH hp (mul_nonneg (sq_nonneg _) (S.reg_nonneg j)) (hreg j) (by
      rw [← mul_assoc]
      exact (mul_le_of_le_one_right (by positivity) (hR x)).trans hE)
  -- the norm of the current does not see the gauge transformation
  have hgG (y : Site C.size) : S.readingGauge χ g y ∈ G.carrier := by
    unfold OperationFamily.readingGauge
    split_ifs
    · exact H.gauge_mem y
    · exact G.carrier.one_mem
  have hnorm {u : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} (hu : ∀ y, u y ∈ G.carrier) (W : Config N C.size) :
      ‖CoreLean.current (C.spacing 0 : ℂ) S.Φ.c.hG (W.gauge u) μ x‖ = ‖CoreLean.current (C.spacing 0 : ℂ) S.Φ.c.hG W μ x‖ := by
    rw [current_gauge (C.spacing 0 : ℂ) S.Φ.c.hG W fun y ↦ hc (hu y)]
    exact CoreLean.SupportCont.opNorm_Ad_unitary (G.unitary _ (hu x)) _
  have e : ‖CoreLean.current (C.spacing 0 : ℂ) S.Φ.c.hG (S.cutCentre χ g 𝔥) μ x‖ = ‖CoreLean.current (C.spacing 0 : ℂ) S.Φ.c.hG ((expMul (C.spacing 0 : ℂ) (scaleForm (fun y ↦ (χ y : ℂ)) 𝔥) S.field).gauge g) μ x‖ := by
    rw [hnorm H.gauge_mem]
    exact hnorm hgG _
  rw [e]
  refine key.trans_eq ?_
  ring

/-- **The current of the moved gauge field of the argument in the layer `0`** (Core, `lem:third-gauge-regular`): there the form is small in the unit `a_0`, hence the field is close to that of the argument on every bond. -/
theorem OperationFamily.IsReadingComparison.cutCentre_current_le_zero [ConnectedSpace G.carrier] {S : OperationFamily G K T f c ϖ a C n} {χ : Site C.size → ℝ} (h : S.IsReadingCutoff χ) {g : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {𝔥 : Form1 N C.size} {κ : ℝ} (H : S.IsReadingComparison g 𝔥 κ)
    (hκ₁ : κ ≤ 1) (hκ₀ : 0 ≤ κ) (hR : ∀ x, S.siteRadius x ≤ 1) (hreg₁ : ∀ i, Real.sqrt N * S.Φ.ρ.reg i ≤ 1 / 512) {μ : Fin 4} {x : Site C.size} (hb : (μ, x) ∈ innerBondsIn S.A.outerReadingSet) (hx₀ : S.ℓ.toDomainSeq.toDomSeq.sc x = 0) :
    ‖CoreLean.current (C.spacing 0 : ℂ) S.Φ.c.hG (S.cutCentre χ g 𝔥) μ x‖ ≤ ‖CoreLean.current (C.spacing 0 : ℂ) S.Φ.c.hG S.field μ x‖ + 60 * (N : ℝ) ^ 2 * κ * (S.siteRadius x / C.spacing 0 ^ 3) := by
  have hc : G.carrier ≤ G.complexified := GaugeGroup.carrier_le_complexified G
  have hN₁ : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne N)
  have ha₀ : 0 < C.spacing 0 := C.spacing_pos 0
  have hsize : 3 ≤ C.size := by
    have hL : 28 ≤ C.L := S.A.hL
    have hm : 1 ≤ C.mT + C.k := by
      have h₁ := C.eM_le_mT
      have h₂ := S.A.𝔫.toBoundaryParams.eMc_add_two_le
      omega
    have h₃ : C.L ^ 1 ≤ C.L ^ (C.mT + C.k) := Nat.pow_le_pow_right C.L_pos hm
    rw [pow_one] at h₃
    change 3 ≤ 2 * C.L ^ (C.mT + C.k)
    omega
  obtain ⟨ν₀, hν₀⟩ : ∃ ν₀ : Fin 4, ν₀ ≠ μ := exists_ne μ
  have hxO : x ∈ S.A.outerReadingSet := (mem_innerBondsIn.1 hb ν₀ hν₀).1 (by simp [plaqCorners])
  have hgG (y : Site C.size) : S.readingGauge χ g y ∈ G.carrier := by
    unfold OperationFamily.readingGauge
    split_ifs
    · exact H.gauge_mem y
    · exact G.carrier.one_mem
  obtain ⟨M, hM⟩ : ∃ M : Config N C.size, M = expMul (C.spacing 0 : ℂ) (scaleForm (fun y ↦ (χ y : ℂ)) 𝔥) S.field := ⟨_, rfl⟩
  have e₁ : ‖CoreLean.current (C.spacing 0 : ℂ) S.Φ.c.hG (S.cutCentre χ g 𝔥) μ x‖ = ‖CoreLean.current (C.spacing 0 : ℂ) S.Φ.c.hG M μ x‖ := by
    change ‖CoreLean.current (C.spacing 0 : ℂ) S.Φ.c.hG ((expMul (C.spacing 0 : ℂ) (scaleForm (fun y ↦ (χ y : ℂ)) 𝔥) S.field).gauge (S.readingGauge χ g)) μ x‖ = _
    rw [← hM, current_gauge (C.spacing 0 : ℂ) S.Φ.c.hG M fun y ↦ hc (hgG y)]
    exact CoreLean.SupportCont.opNorm_Ad_unitary (G.unitary _ (hgG x)) _
  -- the form at the bonds of the star
  have hval (σ : Fin 4) {w : Site C.size} (hw : ∃ z, d1 x z ≤ 1 ∧ (w = z ∨ ∃ p, w = z + unit _ p)) : C.spacing 0 * ‖𝔥 σ w‖ ≤ κ * S.siteRadius x := by
    obtain ⟨z, hz, hwz⟩ := hw
    have k := H.unitNorm_le x hxO z hz
    rw [hx₀] at k
    rcases hwz with rfl | ⟨p, rfl⟩
    · exact (mul_norm_le_unitNorm (U := S.field) (c := 𝔥) ha₀.le σ).trans k
    · exact (mul_norm_add_unit_le (S := C.toScales) S.field_isGField le_rfl p σ).trans k
  have hbond {σ : Fin 4} {w : Site C.size} (hw : ∃ z, d1 x z ≤ 1 ∧ (w = z ∨ ∃ p, w = z + unit _ p)) : ‖(M σ w : Matrix (Fin N) (Fin N) ℂ) - (S.field σ w : Matrix (Fin N) (Fin N) ℂ)‖ ≤ 2 * (κ * S.siteRadius x) := by
    obtain ⟨X, hX⟩ : ∃ X : Matrix (Fin N) (Fin N) ℂ, X = (C.spacing 0 : ℂ) • (((χ w : ℝ) : ℂ) • 𝔥 σ w) := ⟨_, rfl⟩
    have hXn : ‖X‖ ≤ κ * S.siteRadius x := by
      have k₃ : |χ w| ≤ 1 := abs_le.2 ⟨by linarith only [(h.mem_Icc w).1], (h.mem_Icc w).2⟩
      rw [hX, norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg ha₀.le, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) k₃) ha₀.le).trans (hval σ hw)
    have hXE := (norm_expU_I_smul_sub_one_le_two_mul (hXn.trans ((mul_le_of_le_one_right hκ₀ (hR x)).trans hκ₁))).trans (mul_le_mul_of_nonneg_left hXn (by norm_num))
    have e : (M σ w : Matrix (Fin N) (Fin N) ℂ) - (S.field σ w : Matrix (Fin N) (Fin N) ℂ) = 1 * (((expU (Complex.I • X) : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1) * (S.field σ w : Matrix (Fin N) (Fin N) ℂ) := by
      have e' : M σ w = expU (Complex.I • X) * S.field σ w := by
        rw [hM]
        change expU ((Complex.I * (C.spacing 0 : ℂ)) • (((χ w : ℝ) : ℂ) • 𝔥 σ w)) * S.field σ w = _
        rw [mul_smul, ← hX]
      rw [e', Units.val_mul]
      noncomm_ring
    rw [e, opNorm_unitary_mul _ _ _ (Submonoid.one_mem _) (G.unitary _ (S.field_isGField σ w))]
    exact hXE
  -- the field which is the moved one on the outer reading set
  classical
  obtain ⟨W, hW⟩ : ∃ W : Config N C.size, W = fun σ w ↦ if (σ, w) ∈ bondsIn S.A.outerReadingSet then M σ w else S.field σ w := ⟨_, rfl⟩
  have hWM : EqOnBondsIn S.A.outerReadingSet W M := fun b hb' ↦ by
    rw [hW]
    exact ite_eq_left hb'
  have hMG {σ : Fin 4} {w : Site C.size} (hb' : (σ, w) ∈ bondsIn S.A.outerReadingSet) : M σ w ∈ G.carrier := by
    have hl : ((χ w : ℝ) : ℂ) • 𝔥 σ w ∈ G.lie := GaugeGroup.smul_mem_lie (G := G) (H.form_mem (σ, w) hb') (χ w)
    have hE : expU ((Complex.I * (C.spacing 0 : ℂ)) • (((χ w : ℝ) : ℂ) • 𝔥 σ w)) ∈ G.carrier := by
      rw [mul_smul]
      exact RetainedSmallField.expU_mem_of_lie (GaugeGroup.smul_mem_lie (G := G) hl (C.spacing 0))
    rw [hM]
    exact G.carrier.mul_mem hE (S.field_isGField σ w)
  have hWu : W.IsGaugeField := fun σ w ↦ by
    rw [hW]
    dsimp only
    split_ifs with hb'
    · exact G.unitary _ (hMG hb')
    · exact G.unitary _ (S.field_isGField σ w)
  have hPu : S.field.IsGaugeField := fun σ w ↦ G.unitary _ (S.field_isGField σ w)
  have hJW : CoreLean.current (C.spacing 0 : ℂ) S.Φ.c.hG W μ x = CoreLean.current (C.spacing 0 : ℂ) S.Φ.c.hG M μ x := current_congr_of_eqOnBondsIn (C.spacing 0 : ℂ) S.Φ.c.hG hWM hb
  have hdiff := norm_current_sub_le_of_bonds (C.spacing 0 : ℂ) S.Φ.c.hG hWu hPu (μ := μ) (x := x) (e := 2 * (κ * S.siteRadius x)) (fun ν hν y hy σ w hw hw' ↦ by
      have hcorn : plaqCorners y ν μ ⊆ S.A.outerReadingSet := plaqCorners_subset_of_mem_innerBondsIn hb hν hy
      have hbO : (σ, w) ∈ bondsIn S.A.outerReadingSet := mem_bondsIn.2 ⟨hcorn hw, hcorn hw'⟩
      have hy₁ : d1 x y ≤ 1 := by
        rcases Finset.mem_insert.1 hy with rfl | hy
        · rw [Transports.d1_self]
          exact Nat.zero_le _
        · rw [Finset.mem_singleton.1 hy]
          exact WalkLocal.d1_sub_unit_le x ν
      refine (hs_le_opNorm (NeZero.pos N) _).trans ?_
      rw [hWM (σ, w) hbO]
      refine hbond (σ := σ) (w := w) ?_
      -- a bond of a plaquette starts at the base or next to it
      have hwy : w = y ∨ w = y + unit _ ν ∨ w = y + unit _ μ ∨ w = y + unit _ ν + unit _ μ := by simpa [plaqCorners] using hw
      rcases hwy with rfl | rfl | rfl | rfl
      · exact ⟨w, hy₁, Or.inl rfl⟩
      · exact ⟨y, hy₁, Or.inr ⟨ν, rfl⟩⟩
      · exact ⟨y, hy₁, Or.inr ⟨μ, rfl⟩⟩
      · exact (add_unit_notMem_plaqCorners hsize hν hw').elim) (fun ν hν y hy ↦ by
      have hcorn : plaqCorners y ν μ ⊆ S.A.outerReadingSet := plaqCorners_subset_of_mem_innerBondsIn hb hν hy
      have hy₀ : y ∈ S.ℓ.Ω 0 := (Finset.ext_iff.1 S.ℓ.toDomainSeq.Ω_zero y).2 (Finset.mem_univ y)
      refine (S.argument_plaq_le (Nat.zero_le n) hν (Label.chainOldΩ_subset_chainNewΩ 0 (S.A.h𝒳.Ω_subset_chainOldΩ 0 hy₀)) ((hcorn.trans Finset.sdiff_subset).trans S.readingNbhd_subset_argument)).trans ?_
      rw [div_self ha₀.ne', one_pow, mul_one]
      have h₂ : S.Φ.ρ.reg 0 ≤ 1 := by
        have h' : 1 * S.Φ.ρ.reg 0 ≤ Real.sqrt N * S.Φ.ρ.reg 0 := mul_le_mul_of_nonneg_right (Real.one_le_sqrt.2 hN₁) (S.reg_nonneg 0)
        linarith only [h', hreg₁ 0]
      exact (mul_le_of_le_one_left (S.reg_nonneg 0) ((S.factor_strict_mem n 0).2.trans (by norm_num))).trans h₂)
  rw [hJW, Complex.norm_real, Real.norm_of_nonneg ha₀.le] at hdiff
  rw [e₁]
  refine (norm_le_norm_add_norm_sub' _ (CoreLean.current (C.spacing 0 : ℂ) S.Φ.c.hG S.field μ x)).trans (add_le_add le_rfl (hdiff.trans_eq ?_))
  ring

/-- **The current of the continued field on the outer reading set** (Core, `lem:third-gauge-regular`): it has the bounds of the argument with a part of the room, if the current of the third configuration has half of the constant in the layers `i ≥ 1` where the cut-off does not vanish. -/
theorem OperationFamily.IsReadingComparison.continuedCentre_current_le [ConnectedSpace G.carrier] {S : OperationFamily G K T f c ϖ a C n} {χ : Site C.size → ℝ} (h : S.IsReadingCutoff χ) {g : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {𝔥 : Form1 N C.size} {κ : ℝ} (H : S.IsReadingComparison g 𝔥 κ)
    (hκ₀ : 0 ≤ κ) (hκ₁ : κ ≤ 1) (hR : ∀ x, S.siteRadius x ≤ 1) (hmono : ∀ i j, i ≤ j → S.Φ.ρ.ρ₀ i ≤ S.Φ.ρ.ρ₀ j) (hreg₁ : ∀ i, Real.sqrt N * S.Φ.ρ.reg i ≤ 1 / 512) (hreg : ∀ i, (C.L : ℝ) ^ 2 * S.Φ.ρ.reg i ≤ 1 / (48 * Real.sqrt N))
    (hE₁ : (1 + 42 * (C.L : ℝ) ^ 6) * κ ≤ 1 / 512) (hE : (1 + 42 * (C.L : ℝ) ^ 6) * κ ≤ 1 / (48 * Real.sqrt N)) (ht₁ : 10 * ((1 + 42 * (C.L : ℝ) ^ 6) * κ) + 16 * κ * (C.L : ℝ) ^ 2 ≤ K.ϖ₀ / 256)
    (ht : (30 * (42 * (C.L : ℝ) ^ 6) + 512 * N * (2 + 42 * (C.L : ℝ) ^ 6)) * κ + 180 * (N : ℝ) ^ 2 * κ * (C.L : ℝ) ^ 3 ≤ K.ϖ₀ / 256) {μ : Fin 4} {x : Site C.size} (hb : (μ, x) ∈ innerBondsIn S.A.outerReadingSet)
    (hV : χ x ≠ 0 → 1 ≤ S.ℓ.toDomainSeq.toDomSeq.sc x → C.spacing (S.ℓ.toDomainSeq.toDomSeq.sc x) ^ 3 * ‖CoreLean.current (C.spacing 0 : ℂ) S.Φ.c.hG S.link.field.toConfig μ x‖ ≤
      K.Kreg / 2 * ((S.Φ.ρ.factor .strict n (S.ℓ.toDomainSeq.toDomSeq.sc x) + 2⁻¹ ^ (n - S.ℓ.toDomainSeq.toDomSeq.sc x) / 128) * S.Φ.ρ.reg (S.ℓ.toDomainSeq.toDomSeq.sc x))) :
    ∀ l ≤ n, x ∈ S.ℓ.Ω l → C.spacing l ^ 3 * ‖CoreLean.current (C.spacing 0 : ℂ) S.Φ.c.hG (S.continuedCentre χ g 𝔥) μ x‖ ≤ K.Kreg * ((S.Φ.ρ.factor .strict n l + 2⁻¹ ^ (n - l) / 128) * S.Φ.ρ.reg l) := by
  intro l hl hxl
  have hcut := H.cutCentre_current_le h hκ₀ hR hreg hE hb
  have hcut₀ := H.cutCentre_current_le_zero h hκ₁ hκ₀ hR hreg₁ hb
  obtain ⟨i, hi⟩ : ∃ i, i = S.ℓ.toDomainSeq.toDomSeq.sc x := ⟨_, rfl⟩
  have hin : i ≤ n := hi ▸ S.ℓ.sc_le x
  have hli : l ≤ i := hi ▸ S.ℓ.le_sc_iff.2 hxl
  have hN₁ : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne N)
  have hL₁ : (1 : ℝ) ≤ C.L := by exact_mod_cast C.L_pos
  have hKr : 1 ≤ K.Kreg := K.hKreg
  have hai : 0 < C.spacing i ^ 3 := pow_pos (C.spacing_pos i) 3
  have hal : 0 < C.spacing l ^ 3 := pow_pos (C.spacing_pos l) 3
  have ha₀ : 0 < C.spacing 0 := C.spacing_pos 0
  have hi₀ : C.spacing i ≠ 0 := (C.spacing_pos i).ne'
  have hl₀ : C.spacing l ≠ 0 := (C.spacing_pos l).ne'
  have hsR : 0 ≤ S.siteRadius x := S.siteRadius_nonneg x
  obtain ⟨ν₀, hν₀⟩ : ∃ ν₀ : Fin 4, ν₀ ≠ μ := exists_ne μ
  -- the field which is the moved one on the outer reading set, and the continued one elsewhere
  classical
  obtain ⟨W, hW⟩ : ∃ W : Config N C.size, W = fun σ w ↦ if (σ, w) ∈ bondsIn S.A.outerReadingSet then S.cutCentre χ g 𝔥 σ w else S.continuedCentre χ g 𝔥 σ w := ⟨_, rfl⟩
  have hWcut : EqOnBondsIn S.A.outerReadingSet W (S.cutCentre χ g 𝔥) := fun b hb' ↦ by
    rw [hW]
    exact ite_eq_left hb'
  have hWu : W.IsGaugeField := fun σ w ↦ by
    rw [hW]
    dsimp only
    split_ifs with hb'
    · exact G.unitary _ (H.cutCentre_mem χ hb')
    · exact G.unitary _ (h.continuedCentre_mem H σ w)
  have hUu : (S.continuedCentre χ g 𝔥).IsGaugeField := fun σ w ↦ G.unitary _ (h.continuedCentre_mem H σ w)
  have hJW : CoreLean.current (C.spacing 0 : ℂ) S.Φ.c.hG W μ x = CoreLean.current (C.spacing 0 : ℂ) S.Φ.c.hG (S.cutCentre χ g 𝔥) μ x := current_congr_of_eqOnBondsIn (C.spacing 0 : ℂ) S.Φ.c.hG hWcut hb
  have hyx (ν : Fin 4) {y : Site C.size} (hy : y ∈ ({x, x - unit _ ν} : Finset (Site C.size))) : dinf x y ≤ 1 := by
    rcases Finset.mem_insert.1 hy with rfl | hy
    · rw [dinf_self]
      exact Nat.zero_le _
    · rw [Finset.mem_singleton.1 hy]
      exact dinf_self_sub_unit x ν
  have hdiff := norm_current_sub_le_of_bonds (C.spacing 0 : ℂ) S.Φ.c.hG hWu hUu (μ := μ) (x := x) (e := 4 * κ * (S.siteRadius x * (C.L * (C.spacing 0 / C.spacing i)) ^ 3)) (fun ν hν y hy σ w hw hw' ↦ by
      have hcorn : plaqCorners y ν μ ⊆ S.A.outerReadingSet := plaqCorners_subset_of_mem_innerBondsIn hb hν hy
      have hbO : (σ, w) ∈ bondsIn S.A.outerReadingSet := mem_bondsIn.2 ⟨hcorn hw, hcorn hw'⟩
      have hwy : dinf y w ≤ 1 := dinf_le_one_of_mem_plaqCorners hν (by simp [plaqCorners]) hw
      have hd : dinf x w ≤ 2 := (dinf_triangle x y w).trans (Nat.add_le_add (hyx ν hy) hwy)
      have k := H.continuedCentre_bond_le h hκ₀ hκ₁ hR hmono 3 hbO hd
      have e : hs ((W σ w : Matrix (Fin N) (Fin N) ℂ) - (S.continuedCentre χ g 𝔥 σ w : Matrix (Fin N) (Fin N) ℂ)) = hs ((S.continuedCentre χ g 𝔥 σ w : Matrix (Fin N) (Fin N) ℂ) - (S.cutCentre χ g 𝔥 σ w : Matrix (Fin N) (Fin N) ℂ)) := by
        rw [hWcut (σ, w) hbO]
        exact CoreLean.SupportCont.hs_sub_comm _ _
      rw [e, hi]
      exact k) (fun ν hν y hy ↦ by
      have hcorn : plaqCorners y ν μ ⊆ S.A.outerReadingSet := plaqCorners_subset_of_mem_innerBondsIn hb hν hy
      have k := H.continuedCentre_plaq_le h hκ₀ hκ₁ hR hmono hreg₁ hE₁ ht₁ hν hcorn 0 (Nat.zero_le n) ((Finset.ext_iff.1 S.ℓ.toDomainSeq.Ω_zero y).2 (Finset.mem_univ y))
      refine k.trans ?_
      rw [div_self ha₀.ne', one_pow, mul_one]
      have h₁ : S.Φ.ρ.factor .strict n 0 + 2⁻¹ ^ (n - 0) / 128 ≤ 1 := by
        have h' : (2⁻¹ : ℝ) ^ (n - 0) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        linarith only [h', (S.factor_strict_mem n 0).2]
      have h₂ : S.Φ.ρ.reg 0 ≤ 1 := by
        have h' : 1 * S.Φ.ρ.reg 0 ≤ Real.sqrt N * S.Φ.ρ.reg 0 := mul_le_mul_of_nonneg_right (Real.one_le_sqrt.2 hN₁) (S.reg_nonneg 0)
        linarith only [h', hreg₁ 0]
      exact (mul_le_of_le_one_left (S.reg_nonneg 0) h₁).trans h₂)
  rw [hJW, Complex.norm_real, Real.norm_of_nonneg ha₀.le] at hdiff
  rw [← hi] at hcut hV hcut₀
  -- the bounds in the unit of the layer of the site
  obtain ⟨JU, hJU⟩ : ∃ JU, JU = ‖CoreLean.current (C.spacing 0 : ℂ) S.Φ.c.hG (S.continuedCentre χ g 𝔥) μ x‖ := ⟨_, rfl⟩
  obtain ⟨JC, hJC⟩ : ∃ JC, JC = ‖CoreLean.current (C.spacing 0 : ℂ) S.Φ.c.hG (S.cutCentre χ g 𝔥) μ x‖ := ⟨_, rfl⟩
  obtain ⟨JP, hJP⟩ : ∃ JP, JP = ‖CoreLean.current (C.spacing 0 : ℂ) S.Φ.c.hG S.field μ x‖ := ⟨_, rfl⟩
  obtain ⟨JV, hJV⟩ : ∃ JV, JV = ‖CoreLean.current (C.spacing 0 : ℂ) S.Φ.c.hG S.link.field.toConfig μ x‖ := ⟨_, rfl⟩
  have hUC : JU ≤ JC + 120 * (N : ℝ) ^ 2 * κ * (C.L : ℝ) ^ 3 * (S.siteRadius x / C.spacing i ^ 3) := by
    have k₁ : JU ≤ JC + ‖CoreLean.current (C.spacing 0 : ℂ) S.Φ.c.hG (S.cutCentre χ g 𝔥) μ x - CoreLean.current (C.spacing 0 : ℂ) S.Φ.c.hG (S.continuedCentre χ g 𝔥) μ x‖ := by
      rw [hJU, hJC, norm_sub_rev]
      exact norm_le_norm_add_norm_sub' _ _
    refine k₁.trans (add_le_add le_rfl (hdiff.trans_eq ?_))
    field_simp
    ring
  obtain ⟨tR, htR⟩ : ∃ tR : ℝ, tR = ((30 * (42 * (C.L : ℝ) ^ 6) + 512 * N * (2 + 42 * (C.L : ℝ) ^ 6)) * κ + 180 * (N : ℝ) ^ 2 * κ * (C.L : ℝ) ^ 3) := ⟨_, rfl⟩
  have htR₀ : 0 ≤ tR := by rw [htR]; positivity
  rw [← htR] at ht
  have hχ₀ : 0 ≤ χ x := (h.mem_Icc x).1
  have hχ₁ : χ x ≤ 1 := (h.mem_Icc x).2
  have hmix : JU ≤ (1 - χ x) * JP + χ x * JV + tR * (S.siteRadius x * (K.Kreg / C.spacing i ^ 3)) := by
    have k₁ : JC ≤ (1 - χ x) * JP + χ x * JV + (30 * (42 * (C.L : ℝ) ^ 6) + 512 * N * (2 + 42 * (C.L : ℝ) ^ 6)) * κ * (S.siteRadius x / C.spacing i ^ 3) := by
      rw [← hJC, ← hJP, ← hJV] at hcut
      refine le_of_mul_le_mul_left (hcut.trans_eq ?_) hai
      have e : C.spacing i ^ 3 * (S.siteRadius x / C.spacing i ^ 3) = S.siteRadius x := by field_simp
      linear_combination -((30 * (42 * (C.L : ℝ) ^ 6) + 512 * N * (2 + 42 * (C.L : ℝ) ^ 6)) * κ) * e
    have k₂ : S.siteRadius x / C.spacing i ^ 3 ≤ S.siteRadius x * (K.Kreg / C.spacing i ^ 3) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (le_mul_of_one_le_right hsR hKr) hai.le
    have k₃ := mul_le_mul_of_nonneg_left k₂ htR₀
    have k₄ : 0 ≤ 60 * (N : ℝ) ^ 2 * κ * (C.L : ℝ) ^ 3 * (S.siteRadius x / C.spacing i ^ 3) := by positivity
    rw [htR] at k₃ ⊢
    linarith only [hUC, k₁, k₃, k₄]
  -- the bound of the argument with the error
  have hw (i' l' : ℕ) (hil : i' ≤ l') : 16 ^ (l' - i') * (S.Φ.ρ.reg l' * (K.Kreg / C.spacing l' ^ 3)) ≤ S.Φ.ρ.reg i' * (K.Kreg / C.spacing i' ^ 3) := S.reg_div_pow_le hil
  have hw₀ (j : ℕ) : 0 ≤ K.Kreg / C.spacing j ^ 3 := (div_pos (one_pos.trans_le hKr) (pow_pos (C.spacing_pos j) 3)).le
  have hbN : (μ, x) ∈ innerBondsIn ((C.pi n S.ℓ.ord_le).unionSites S.Yp ∩ (S.ℓ.support ∪ S.ℓ.treatedRegion S.ξ.treated)) := mem_innerBondsIn.2 fun ν hν ↦
    ⟨(((mem_innerBondsIn.1 hb ν hν).1).trans Finset.sdiff_subset).trans S.readingNbhd_subset_argument, (((mem_innerBondsIn.1 hb ν hν).2).trans Finset.sdiff_subset).trans S.readingNbhd_subset_argument⟩
  have hfin := S.add_siteRadius_mul_le (w := fun j ↦ K.Kreg / C.spacing j ^ 3) hw₀ hw (x := x) (q := JP) (t := tR) (fun l' hl' hx' ↦ by rw [hJP]; exact S.argument_current_le hl' hx' hbN) ht l hl hxl
  rw [← hi] at hfin
  obtain ⟨Bl, hBl⟩ : ∃ Bl, Bl = (S.Φ.ρ.factor .strict n l + 2⁻¹ ^ (n - l) / 128) * S.Φ.ρ.reg l * (K.Kreg / C.spacing l ^ 3) := ⟨_, rfl⟩
  have hP : JP + tR * (S.siteRadius x * (K.Kreg / C.spacing i ^ 3)) ≤ Bl := hBl ▸ hfin
  -- the bound of the third configuration with the error
  have hVl : χ x ≠ 0 → 1 ≤ i → JV + tR * (S.siteRadius x * (K.Kreg / C.spacing i ^ 3)) ≤ Bl := fun hχ hi₁ ↦ by
    have hV' := hV hχ hi₁
    rw [← hJV] at hV'
    have hrw (j : ℕ) : 0 ≤ S.Φ.ρ.reg j * (K.Kreg / C.spacing j ^ 3) := mul_nonneg (S.reg_nonneg j) (hw₀ j)
    have hp₁ : (2⁻¹ : ℝ) ^ (n - i) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hp₂ : (0 : ℝ) < 2⁻¹ ^ (n - l) := by positivity
    have k₁ : JV ≤ 1 / 2 * (1 / 2 + 1 / 128) * (S.Φ.ρ.reg i * (K.Kreg / C.spacing i ^ 3)) := by
      have k : (S.Φ.ρ.factor .strict n i + 2⁻¹ ^ (n - i) / 128) * S.Φ.ρ.reg i ≤ (1 / 2 + 1 / 128) * S.Φ.ρ.reg i := mul_le_mul_of_nonneg_right (by linarith only [hp₁, (S.factor_strict_mem n i).2]) (S.reg_nonneg i)
      have k' := hV'.trans (mul_le_mul_of_nonneg_left k (by positivity : 0 ≤ K.Kreg / 2))
      refine le_of_mul_le_mul_left (k'.trans_eq ?_) hai
      have e : C.spacing i ^ 3 * (K.Kreg / C.spacing i ^ 3) = K.Kreg := by field_simp
      calc K.Kreg / 2 * ((1 / 2 + 1 / 128) * S.Φ.ρ.reg i) = 1 / 2 * (1 / 2 + 1 / 128) * S.Φ.ρ.reg i * K.Kreg := by ring
        _ = 1 / 2 * (1 / 2 + 1 / 128) * S.Φ.ρ.reg i * (C.spacing i ^ 3 * (K.Kreg / C.spacing i ^ 3)) := by rw [e]
        _ = C.spacing i ^ 3 * (1 / 2 * (1 / 2 + 1 / 128) * (S.Φ.ρ.reg i * (K.Kreg / C.spacing i ^ 3))) := by ring
    have k₂ : tR * (S.siteRadius x * (K.Kreg / C.spacing i ^ 3)) ≤ S.Φ.ρ.reg i * (K.Kreg / C.spacing i ^ 3) / 256 := by
      have e : S.Φ.ρ.reg i = ϖ * S.Φ.ρ.ρ₀ i := by
        rw [S.hρ]
        rfl
      have k : tR * S.siteRadius x ≤ ϖ / 256 * S.Φ.ρ.ρ₀ i := mul_le_mul (ht.trans (div_le_div_of_nonneg_right S.hϖ (by norm_num))) (hi ▸ S.siteRadius_le x) hsR (div_nonneg (K.hϖ₀.trans_le S.hϖ).le (by norm_num))
      have k' := mul_le_mul_of_nonneg_right k (hw₀ i)
      rw [e]
      linarith only [k']
    have k₃ : S.Φ.ρ.reg i * (K.Kreg / C.spacing i ^ 3) ≤ S.Φ.ρ.reg l * (K.Kreg / C.spacing l ^ 3) := by
      have k : 1 * (S.Φ.ρ.reg i * (K.Kreg / C.spacing i ^ 3)) ≤ 16 ^ (i - l) * (S.Φ.ρ.reg i * (K.Kreg / C.spacing i ^ 3)) := mul_le_mul_of_nonneg_right (one_le_pow₀ (by norm_num)) (hrw i)
      rw [one_mul] at k
      exact k.trans (hw l i hli)
    have k₄ : 7 / 16 * (S.Φ.ρ.reg l * (K.Kreg / C.spacing l ^ 3)) ≤ Bl := by
      rw [hBl, mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith only [hp₂, (S.factor_strict_mem n l).1]) (hrw l)
    linarith only [k₁, k₂, k₃, k₄, hrw l]
  have hall : JU ≤ Bl := by
    rcases Nat.eq_zero_or_pos i with h0 | hi₁
    · refine le_trans ?_ hP
      have k := hcut₀ h0
      rw [← hJC, ← hJP] at k
      rw [h0] at hUC ⊢
      have k₂ : S.siteRadius x / C.spacing 0 ^ 3 ≤ S.siteRadius x * (K.Kreg / C.spacing 0 ^ 3) := by
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right (le_mul_of_one_le_right hsR hKr) (pow_pos ha₀ 3).le
      have k₃ := mul_le_mul_of_nonneg_left k₂ htR₀
      have hL₃ : (1 : ℝ) ≤ (C.L : ℝ) ^ 3 := one_le_pow₀ hL₁
      have k₄ : 60 * (N : ℝ) ^ 2 * κ * (S.siteRadius x / C.spacing 0 ^ 3) * 1 ≤ 60 * (N : ℝ) ^ 2 * κ * (S.siteRadius x / C.spacing 0 ^ 3) * (C.L : ℝ) ^ 3 := mul_le_mul_of_nonneg_left hL₃ (by positivity)
      have k₅ : 0 ≤ (30 * (42 * (C.L : ℝ) ^ 6) + 512 * N * (2 + 42 * (C.L : ℝ) ^ 6)) * κ * (S.siteRadius x / C.spacing 0 ^ 3) := by positivity
      rw [htR] at k₃ ⊢
      linarith only [hUC, k, k₃, k₄, k₅]
    by_cases hχ : χ x = 0
    · rw [hχ, sub_zero, one_mul, zero_mul, add_zero] at hmix
      exact hmix.trans hP
    · have k₁ := mul_le_mul_of_nonneg_left hP (sub_nonneg.2 hχ₁)
      have k₂ := mul_le_mul_of_nonneg_left (hVl hχ hi₁) hχ₀
      linarith only [hmix, k₁, k₂]
  rw [← hJU]
  have hend := mul_le_mul_of_nonneg_left hall hal.le
  refine hend.trans_eq ?_
  have e : C.spacing l ^ 3 * (K.Kreg / C.spacing l ^ 3) = K.Kreg := by field_simp
  rw [hBl, mul_left_comm, e]
  ring

end CoreLean.WilsonLoop

end
