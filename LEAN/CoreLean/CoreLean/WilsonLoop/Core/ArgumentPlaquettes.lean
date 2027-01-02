module

public import CoreLean.WilsonLoop.Core.RealCentreRegular

/-!
# The numbers of a gauge field close to the argument

Core, `def:explicit-conditions`, `eq:layer-factor`, `lem:third-gauge-regular`.

* `OperationFamily.reg_mul_pow_le`: the numbers `reg_l(a_0/a_l)^2` decay by the factor `16` per layer.
* `OperationFamily.add_siteRadius_mul_le`: a quantity with the bounds of the argument in the layers of the new label has room for a small multiple of the radius at the site in the layers of the old label.
* `OperationFamily.argument_plaq_le`, `OperationFamily.argument_current_le`: the bounds of the plaquettes and of the current of the argument at the sites of its domain.
-/

@[expose] public section

open Filter Topology Metric Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Label Cubes Lattices SeqDom PairConcrete SequenceAverages RetainedVariational ParamExp LatticePaths OperationFamily

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {B : OperationBase G} {K : OperationConstants G B} {T : ThresholdData} {f c ϖ : ℝ} {a : StepNumbers} {C : CubeSystem} {n : ℕ}

/-- The factors of the strict conditions lie between `7/16` and `1/2`: they are `½(1 - ⅛(1 - 2^{-(j-i)}))`. -/
theorem OperationFamily.factor_strict_mem (S : OperationFamily G K T f c ϖ a C n) (j i : ℕ) : 7 / 16 ≤ S.Φ.ρ.factor .strict j i ∧ S.Φ.ρ.factor .strict j i ≤ 1 / 2 := by
  have e : S.Φ.ρ.factor .strict j i = 1 / 2 * (1 - 1 / 8 * (1 - (2⁻¹ : ℝ) ^ (j - i))) := by
    rw [S.hρ]
    rfl
  have h₀ : (0 : ℝ) ≤ 2⁻¹ ^ (j - i) := by positivity
  have h₁ : (2⁻¹ : ℝ) ^ (j - i) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  rw [e]
  constructor
  · linarith only [h₀]
  · linarith only [h₁]

/-- **The numbers of the plaquettes decay by the factor `16` per layer** (Core, `lem:factor-field`(i)): the radii grow at most by the factor `2` per layer, and `L² ≥ 32`. -/
theorem OperationFamily.reg_mul_pow_le (S : OperationFamily G K T f c ϖ a C n) {i l : ℕ} (hil : i ≤ l) : 16 ^ (l - i) * (S.Φ.ρ.reg l * (C.spacing 0 / C.spacing l) ^ 2) ≤ S.Φ.ρ.reg i * (C.spacing 0 / C.spacing i) ^ 2 := by
  have hv : S.Φ.ρ.IsValid N S.Φ.D₀.toSeqDom.L := S.hΦ.valid
  have hL : (28 : ℝ) ≤ C.L := by exact_mod_cast S.A.hL
  have hreg (j : ℕ) : S.Φ.ρ.reg j = ϖ * S.Φ.ρ.ρ₀ j := by
    rw [S.hρ]
    rfl
  have hϖ : 0 < ϖ := K.hϖ₀.trans_le S.hϖ
  have hρ₀ : 0 ≤ S.Φ.ρ.ρ₀ i := hv.ρ₀_nonneg i
  have h₁ : S.Φ.ρ.ρ₀ l ≤ 2 ^ (l - i) * S.Φ.ρ.ρ₀ i := by
    rcases hil.eq_or_lt with rfl | h
    · rw [Nat.sub_self, pow_zero, one_mul]
    · refine (hv.growth₀ i l h).trans (mul_le_mul_of_nonneg_right ?_ hρ₀)
      have : (0 : ℝ) < 2 ^ (l - i) := by positivity
      linarith only [this]
  have hq₀ : (0 : ℝ) < (C.L : ℝ) ^ (l - i) := pow_pos (by linarith only [hL]) _
  have h₂ : C.spacing 0 / C.spacing l = C.spacing 0 / C.spacing i * ((C.L : ℝ) ^ (l - i))⁻¹ := by
    rw [← C.spacing_div_spacing_eq_inv_pow hil, div_mul_div_cancel₀ (C.spacing_pos i).ne']
  have h₃ : (16 : ℝ) ^ (l - i) * 2 ^ (l - i) ≤ ((C.L : ℝ) ^ (l - i)) ^ 2 := by
    have h : (16 * 2 : ℝ) ≤ (C.L : ℝ) ^ 2 := by
      have h' : (28 : ℝ) ^ 2 ≤ (C.L : ℝ) ^ 2 := pow_le_pow_left₀ (by norm_num) hL 2
      linarith only [h']
    rw [← mul_pow, ← pow_mul, mul_comm (l - i) 2, pow_mul]
    exact pow_le_pow_left₀ (by norm_num) h _
  have h₄ : 16 ^ (l - i) * S.Φ.ρ.ρ₀ l * (((C.L : ℝ) ^ (l - i))⁻¹) ^ 2 ≤ S.Φ.ρ.ρ₀ i := by
    rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    calc (16 : ℝ) ^ (l - i) * S.Φ.ρ.ρ₀ l ≤ 16 ^ (l - i) * (2 ^ (l - i) * S.Φ.ρ.ρ₀ i) := mul_le_mul_of_nonneg_left h₁ (by positivity)
      _ = (16 ^ (l - i) * 2 ^ (l - i)) * S.Φ.ρ.ρ₀ i := (mul_assoc _ _ _).symm
      _ ≤ ((C.L : ℝ) ^ (l - i)) ^ 2 * S.Φ.ρ.ρ₀ i := mul_le_mul_of_nonneg_right h₃ hρ₀
      _ = S.Φ.ρ.ρ₀ i * ((C.L : ℝ) ^ (l - i)) ^ 2 := mul_comm _ _
  rw [hreg, hreg, h₂]
  calc 16 ^ (l - i) * (ϖ * S.Φ.ρ.ρ₀ l * (C.spacing 0 / C.spacing i * ((C.L : ℝ) ^ (l - i))⁻¹) ^ 2) = ϖ * (16 ^ (l - i) * S.Φ.ρ.ρ₀ l * (((C.L : ℝ) ^ (l - i))⁻¹) ^ 2) * (C.spacing 0 / C.spacing i) ^ 2 := by ring
    _ ≤ ϖ * S.Φ.ρ.ρ₀ i * (C.spacing 0 / C.spacing i) ^ 2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₄ hϖ.le) (sq_nonneg _)

/-- The same decay for the numbers `reg_l/a_l³` of the currents. -/
theorem OperationFamily.reg_div_pow_le (S : OperationFamily G K T f c ϖ a C n) {i l : ℕ} (hil : i ≤ l) : 16 ^ (l - i) * (S.Φ.ρ.reg l * (K.Kreg / C.spacing l ^ 3)) ≤ S.Φ.ρ.reg i * (K.Kreg / C.spacing i ^ 3) := by
  have hv : S.Φ.ρ.IsValid N S.Φ.D₀.toSeqDom.L := S.hΦ.valid
  have h₀ : 0 < C.spacing 0 := C.spacing_pos 0
  have hi : 0 < C.spacing i := C.spacing_pos i
  have hl : 0 < C.spacing l := C.spacing_pos l
  have hle : C.spacing i ≤ C.spacing l := by
    have h := C.spacing_div_spacing_eq_inv_pow hil
    have h' : ((C.L : ℝ) ^ (l - i))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast C.L_pos))
    rw [← h, div_le_one hl] at h'
    exact h'
  have hK : 0 ≤ K.Kreg := zero_le_one.trans K.hKreg
  have h := S.reg_mul_pow_le hil
  have hr : 0 ≤ S.Φ.ρ.reg l := by
    have e : S.Φ.ρ.reg l = ϖ * S.Φ.ρ.ρ₀ l := by
      rw [S.hρ]
      rfl
    rw [e]
    exact mul_nonneg (K.hϖ₀.trans_le S.hϖ).le (hv.ρ₀_nonneg l)
  have e (j : ℕ) (hj : 0 < C.spacing j) : K.Kreg / C.spacing j ^ 3 = K.Kreg / (C.spacing 0 ^ 2 * C.spacing j) * (C.spacing 0 / C.spacing j) ^ 2 := by
    field_simp
  have h₁ : K.Kreg / (C.spacing 0 ^ 2 * C.spacing l) ≤ K.Kreg / (C.spacing 0 ^ 2 * C.spacing i) := div_le_div_of_nonneg_left hK (by positivity) (mul_le_mul_of_nonneg_left hle (by positivity))
  have h₂ : 0 ≤ 16 ^ (l - i) * (S.Φ.ρ.reg l * (C.spacing 0 / C.spacing l) ^ 2) := by positivity
  rw [e l hl, e i hi]
  calc 16 ^ (l - i) * (S.Φ.ρ.reg l * (K.Kreg / (C.spacing 0 ^ 2 * C.spacing l) * (C.spacing 0 / C.spacing l) ^ 2)) = K.Kreg / (C.spacing 0 ^ 2 * C.spacing l) * (16 ^ (l - i) * (S.Φ.ρ.reg l * (C.spacing 0 / C.spacing l) ^ 2)) := by ring
    _ ≤ K.Kreg / (C.spacing 0 ^ 2 * C.spacing i) * (S.Φ.ρ.reg i * (C.spacing 0 / C.spacing i) ^ 2) := mul_le_mul h₁ h h₂ (by positivity)
    _ = S.Φ.ρ.reg i * (K.Kreg / (C.spacing 0 ^ 2 * C.spacing i) * (C.spacing 0 / C.spacing i) ^ 2) := by ring

/-- **The bounds of the argument have room for a small multiple of the radius at the site** (Core, `eq:layer-factor`, `lem:third-gauge-regular`): `q` has the bounds of the argument in the layers of the new label. Outside the treated components the radius at the site has the factor `2^{-(n-i)}`.
At a site of a treated component, which lies in the layer `n` of the new label, the bound of `q` is smaller than that of the layer `i < n` of the old label by the factor `16^{n-i}`. -/
theorem OperationFamily.add_siteRadius_mul_le (S : OperationFamily G K T f c ϖ a C n) {w : ℕ → ℝ} (hw₀ : ∀ i, 0 ≤ w i) (hw : ∀ i l, i ≤ l → 16 ^ (l - i) * (S.Φ.ρ.reg l * w l) ≤ S.Φ.ρ.reg i * w i)
    {x : Site C.size} {q t : ℝ} (hq : ∀ l ≤ n, x ∈ (S.A.h𝒳.chainNewSeq S.A.hL).Ω l → q ≤ S.Φ.ρ.factor .strict n l * S.Φ.ρ.reg l * w l) (ht : t ≤ K.ϖ₀ / 256) :
    ∀ l ≤ n, x ∈ S.ℓ.Ω l → q + t * (S.siteRadius x * w (S.ℓ.toDomainSeq.toDomSeq.sc x)) ≤ (S.Φ.ρ.factor .strict n l + 2⁻¹ ^ (n - l) / 128) * S.Φ.ρ.reg l * w l := by
  intro l hl hxl
  have hv : S.Φ.ρ.IsValid N S.Φ.D₀.toSeqDom.L := S.hΦ.valid
  have hreg (j : ℕ) : S.Φ.ρ.reg j = ϖ * S.Φ.ρ.ρ₀ j := by
    rw [S.hρ]
    rfl
  have hϖ : 0 < ϖ := K.hϖ₀.trans_le S.hϖ
  have hρ (j : ℕ) : 0 ≤ S.Φ.ρ.ρ₀ j := hv.ρ₀_nonneg j
  have hr (j : ℕ) : 0 ≤ S.Φ.ρ.reg j := by
    rw [hreg]
    exact mul_nonneg hϖ.le (hρ j)
  have hrw (j : ℕ) : 0 ≤ S.Φ.ρ.reg j * w j := mul_nonneg (hr j) (hw₀ j)
  obtain ⟨i, hi⟩ : ∃ i, i = S.ℓ.toDomainSeq.toDomSeq.sc x := ⟨_, rfl⟩
  have hin : i ≤ n := hi ▸ S.ℓ.sc_le x
  have hli : l ≤ i := hi ▸ S.ℓ.le_sc_iff.2 hxl
  have htr : t * S.Φ.ρ.ρ₀ i ≤ S.Φ.ρ.reg i / 256 := by
    have h : t * S.Φ.ρ.ρ₀ i ≤ ϖ / 256 * S.Φ.ρ.ρ₀ i := mul_le_mul_of_nonneg_right (ht.trans (div_le_div_of_nonneg_right S.hϖ (by norm_num))) (hρ i)
    rw [hreg]
    linarith only [h]
  have hil := hw l i hli
  have hone : 1 * (S.Φ.ρ.reg i * w i) ≤ 16 ^ (i - l) * (S.Φ.ρ.reg i * w i) := mul_le_mul_of_nonneg_right (one_le_pow₀ (by norm_num)) (hrw i)
  have hp : (0 : ℝ) < 2⁻¹ ^ (n - l) := by positivity
  have hpl : 0 ≤ (2⁻¹ : ℝ) ^ (n - l) * (S.Φ.ρ.reg l * w l) := mul_nonneg hp.le (hrw l)
  have hsl : 7 / 16 ≤ S.Φ.ρ.factor .strict n l ∧ S.Φ.ρ.factor .strict n l ≤ 1 / 2 := S.factor_strict_mem n l
  have hsn : S.Φ.ρ.factor .strict n n ≤ 1 / 2 := (S.factor_strict_mem n n).2
  by_cases hx : x ∈ S.ξ.region ∧ i < n
  · obtain ⟨hxr, hlt⟩ := hx
    have hsr : S.siteRadius x = S.Φ.ρ.ρ₀ i := by
      rw [OperationFamily.siteRadius, ite_eq_left hxr, one_mul, ← hi]
    obtain ⟨X, hX, hxX⟩ := S.ξ.mem_region.1 hxr
    have hxn : x ∈ (S.A.h𝒳.chainNewSeq S.A.hL).Ω n := S.A.h𝒳.unionSites_subset_chainNewSeq_Ω S.A.hL hX hxX
    have h₁ : q ≤ 1 / 2 * (S.Φ.ρ.reg n * w n) := by
      refine (hq n le_rfl hxn).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right hsn (hrw n)
    have h₂ : 16 * (S.Φ.ρ.reg n * w n) ≤ S.Φ.ρ.reg i * w i := by
      have h : (16 : ℝ) ^ 1 ≤ 16 ^ (n - i) := pow_le_pow_right₀ (by norm_num) (by omega)
      rw [pow_one] at h
      exact (mul_le_mul_of_nonneg_right h (hrw n)).trans (hw i n hin)
    have h₃ : t * (S.siteRadius x * w i) ≤ S.Φ.ρ.reg i * w i / 256 := by
      have h := mul_le_mul_of_nonneg_right htr (hw₀ i)
      rw [hsr]
      linarith only [h]
    have h₄ : 7 / 16 * (S.Φ.ρ.reg l * w l) ≤ S.Φ.ρ.factor .strict n l * (S.Φ.ρ.reg l * w l) := mul_le_mul_of_nonneg_right hsl.1 (hrw l)
    have e : (S.Φ.ρ.factor .strict n l + 2⁻¹ ^ (n - l) / 128) * S.Φ.ρ.reg l * w l = S.Φ.ρ.factor .strict n l * (S.Φ.ρ.reg l * w l) + 2⁻¹ ^ (n - l) * (S.Φ.ρ.reg l * w l) / 128 := by ring
    rw [← hi, e]
    linarith only [h₁, h₂, h₃, h₄, hil, hone, hpl, hrw i, hrw l]
  · have hsr : S.siteRadius x = 2⁻¹ ^ (n - i) * S.Φ.ρ.ρ₀ i := by
      rw [OperationFamily.siteRadius, ← hi]
      split_ifs with hxr
      · have h : i = n := le_antisymm hin (Nat.le_of_not_lt fun h ↦ hx ⟨hxr, h⟩)
        rw [h, Nat.sub_self, pow_zero]
      · rfl
    have h₁ : q ≤ S.Φ.ρ.factor .strict n l * S.Φ.ρ.reg l * w l := hq l hl (Label.chainOldΩ_subset_chainNewΩ l (S.A.h𝒳.Ω_subset_chainOldΩ l hxl))
    have h₂ : (2⁻¹ : ℝ) ^ (n - i) = 2⁻¹ ^ (n - l) * 2 ^ (i - l) := by
      have e : n - l = (n - i) + (i - l) := by omega
      rw [e, pow_add, mul_assoc, ← mul_pow]
      norm_num
    have h₃ : (2 : ℝ) ^ (i - l) * (S.Φ.ρ.reg i * w i) ≤ S.Φ.ρ.reg l * w l :=
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (hrw i)).trans hil
    have h₄ : t * (S.siteRadius x * w i) ≤ 2⁻¹ ^ (n - l) * (S.Φ.ρ.reg l * w l) / 256 := by
      have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right htr (hw₀ i)) (by positivity : (0 : ℝ) ≤ 2⁻¹ ^ (n - i))
      have h' := mul_le_mul_of_nonneg_left h₃ hp.le
      rw [hsr]
      have e₁ : t * (2⁻¹ ^ (n - i) * S.Φ.ρ.ρ₀ i * w i) = 2⁻¹ ^ (n - i) * (t * S.Φ.ρ.ρ₀ i * w i) := by ring
      have e₂ : (2⁻¹ : ℝ) ^ (n - i) * (S.Φ.ρ.reg i / 256 * w i) = 2⁻¹ ^ (n - l) * (2 ^ (i - l) * (S.Φ.ρ.reg i * w i)) / 256 := by
        rw [h₂]
        ring
      rw [e₁]
      rw [e₂] at h
      linarith only [h, h']
    have e : (S.Φ.ρ.factor .strict n l + 2⁻¹ ^ (n - l) / 128) * S.Φ.ρ.reg l * w l = S.Φ.ρ.factor .strict n l * S.Φ.ρ.reg l * w l + 2⁻¹ ^ (n - l) * (S.Φ.ρ.reg l * w l) / 128 := by ring
    rw [← hi, e]
    linarith only [h₁, h₄, hpl]

/-- The gauge field of the argument with its bounds on the torus of the pair (Core, `def:explicit-conditions`(E1)). -/
theorem OperationFamily.argument_isLayerRegular (S : OperationFamily G K T f c ϖ a C n) : IsLayerRegular S.Φ.c.hG S.Φ.D₀.toSeqDom S.Φ.ρ.Kreg (fun i ↦ S.Φ.ρ.factor .strict n i * S.Φ.ρ.reg i) S.p := by
  have h := S.hv.mem 1 ⟨by norm_num, le_rfl⟩
  rw [Complex.ofReal_one, one_mul, S.hv.at_I] at h
  have h' := (outerArgumentAt h).2.1
  rw [S.hpj] at h'
  exact h'

/-- **The plaquettes of the argument at the sites of its domain** (Core, `def:explicit-conditions`(E1)), in the layers of the new label. -/
theorem OperationFamily.argument_plaq_le (S : OperationFamily G K T f c ϖ a C n) {l : ℕ} (hl : l ≤ n) {μ ν : Fin 4} {x : Site C.size} (hμ : μ ≠ ν) (hx : x ∈ (S.A.h𝒳.chainNewSeq S.A.hL).Ω l)
    (hc : plaqCorners x μ ν ⊆ (C.pi n S.ℓ.ord_le).unionSites S.Yp ∩ (S.ℓ.support ∪ S.ℓ.treatedRegion S.ξ.treated)) :
    hs ((CoreLean.plaq S.field μ ν x : Matrix (Fin N) (Fin N) ℂ) - 1) ≤ S.Φ.ρ.factor .strict n l * S.Φ.ρ.reg l * (C.spacing 0 / C.spacing l) ^ 2 := by
  have hpU : S.p.U = S.field.cast S.Φ.D₀.size_eq_N0 := by rw [OperationFamily.field, Config.cast_cast]; rfl
  have hxl : S.Φ.D₀.toSeqDom.ef (x.cast S.Φ.D₀.size_eq_N0) ∈ S.p.Ω l := by
    rw [S.hpΩ]
    exact S.Φ.D₀.ef_cast_mem_toTorus_iff.2 hx
  have hP : PlaqIn (RetainedSmallField.fineSet S.Φ.D₀.toSeqDom S.p.X) μ ν (x.cast S.Φ.D₀.size_eq_N0) := by
    rw [S.hpX]
    exact (plaqIn_fineSet_cast_iff (S.Φ.D₀.ef_preimage_toTorus _)).2 hc
  have h := S.argument_isLayerRegular.plaqIn l (S.hpj.symm ▸ hl) μ ν _ hμ hxl hP
  rw [hpU, plaq_cast, S.Φ.D₀.a0_toSeqDom, S.Φ.D₀.sp_toSeqDom] at h
  exact h

/-- **The current of the argument at the interior bonds of its domain** (Core, `def:explicit-conditions`(E1)), in the layers of the new label. -/
theorem OperationFamily.argument_current_le (S : OperationFamily G K T f c ϖ a C n) {l : ℕ} (hl : l ≤ n) {μ : Fin 4} {x : Site C.size} (hx : x ∈ (S.A.h𝒳.chainNewSeq S.A.hL).Ω l)
    (hb : (μ, x) ∈ innerBondsIn ((C.pi n S.ℓ.ord_le).unionSites S.Yp ∩ (S.ℓ.support ∪ S.ℓ.treatedRegion S.ξ.treated))) :
    ‖CoreLean.current (C.spacing 0 : ℂ) S.Φ.c.hG S.field μ x‖ ≤ S.Φ.ρ.factor .strict n l * S.Φ.ρ.reg l * (K.Kreg / C.spacing l ^ 3) := by
  have hpU : S.p.U = S.field.cast S.Φ.D₀.size_eq_N0 := by rw [OperationFamily.field, Config.cast_cast]; rfl
  have hxl : S.Φ.D₀.toSeqDom.ef (x.cast S.Φ.D₀.size_eq_N0) ∈ S.p.Ω l := by
    rw [S.hpΩ]
    exact S.Φ.D₀.ef_cast_mem_toTorus_iff.2 hx
  have hI : RetainedSmallField.IsInteriorBond S.Φ.D₀.toSeqDom (RetainedSmallField.fineSet S.Φ.D₀.toSeqDom S.p.X) μ (x.cast S.Φ.D₀.size_eq_N0) := by
    rw [S.hpX]
    exact (isInteriorBond_fineSet_cast_iff (S.Φ.D₀.ef_preimage_toTorus _)).2 hb
  have h := S.argument_isLayerRegular.currentIn l (S.hpj.symm ▸ hl) μ _ hxl hI
  have hK : S.Φ.ρ.Kreg = K.Kreg := by
    rw [S.hρ]
    rfl
  rw [hpU, S.Φ.D₀.aC_toSeqDom, current_cast, S.Φ.D₀.sp_toSeqDom, hK] at h
  have h₃ : 0 < C.spacing l ^ 3 := pow_pos (C.spacing_pos l) 3
  rw [← mul_div_assoc, le_div_iff₀ h₃]
  linarith only [h]

end CoreLean.WilsonLoop

end
