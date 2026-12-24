module

public import CoreLean.RetainedCriticalCurrent

@[expose] public section

/-! The restricted test-field inverse in the physical weighted sum norm. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex BlockFormDirichlet LayerBump
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- A small first error and a nilpotent second error give an inverse
estimate in a positive, subadditive data norm. -/
theorem two_error_preimage {𝕜 V : Type*} [Field 𝕜] [AddCommGroup V]
    [Module 𝕜 V] [FiniteDimensional 𝕜 V] (n : V → ℝ)
    (hn : ∀ v, 0 ≤ n v) (hz : ∀ v, n v = 0 → v = 0)
    (hnadd : ∀ v w, n (v + w) ≤ n v + n w) (hnneg : ∀ v, n (-v) = n v)
    (E₀ E₁ : Module.End 𝕜 V) (hE₁ : ∀ v, E₁ (E₁ v) = 0)
    {C₀ C₁ : ℝ} (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hb₀ : ∀ v, n (E₀ v) ≤ C₀ * n v) (hb₁ : ∀ v, n (E₁ v) ≤ C₁ * n v)
    (hsmall : C₀ * (1 + C₁) ≤ 1 / 2) (ξ : V) :
    ∃ ν, ν + E₀ ν + E₁ ν = ξ ∧ n ν ≤ 2 * (1 + C₁) * n ξ := by
  let P : Module.End 𝕜 V := LinearMap.id - E₁
  let E := E₀.comp P
  let T : Module.End 𝕜 V := LinearMap.id + E
  have hP (v : V) : n (P v) ≤ (1 + C₁) * n v := by
    change n (v - E₁ v) ≤ _
    rw [sub_eq_add_neg]
    have h := hnadd v (-E₁ v)
    rw [hnneg] at h
    linarith only [h, hb₁ v]
  have hE (v : V) : n (E v) ≤ n v / 2 := by
    calc
      n (E v) ≤ C₀ * n (P v) := hb₀ (P v)
      _ ≤ C₀ * ((1 + C₁) * n v) := mul_le_mul_of_nonneg_left (hP v) hC₀
      _ = (C₀ * (1 + C₁)) * n v := by ring
      _ ≤ n v / 2 := by linarith only [mul_le_mul_of_nonneg_right hsmall (hn v)]
  have hT (v : V) : n v ≤ 2 * n (T v) := by
    have he : v = T v + -E v := by simp [T]
    have h := hnadd (T v) (-E v)
    rw [← he, hnneg] at h
    linarith only [h, hE v]
  have hinj : Function.Injective T := by
    intro v w hvw
    have h0 : T (v - w) = 0 := by rw [map_sub, hvw, sub_self]
    have h0n : n (0 : V) = 0 := by
      have e := hE (0 : V)
      rw [map_zero] at e
      linarith only [e, hn (0 : V)]
    have h := hT (v - w)
    rw [h0, h0n] at h
    exact sub_eq_zero.mp (hz _ (le_antisymm (by linarith only [h]) (hn _)))
  obtain ⟨z, hzξ⟩ := LinearMap.injective_iff_surjective.mp hinj ξ
  refine ⟨P z, ?_, ?_⟩
  · change z - E₁ z + E₀ (z - E₁ z) + E₁ (z - E₁ z) = ξ
    rw [map_sub E₁, hE₁, sub_zero, ← hzξ]
    change z - E₁ z + E₀ (z - E₁ z) + E₁ z = z + E₀ (z - E₁ z)
    abel
  · have h := mul_le_mul_of_nonneg_left (hT z) (add_nonneg zero_le_one hC₁)
    rw [hzξ] at h
    exact (hP z).trans (by linarith only [h])

/-- The preimages of the finite-dimensional test map form a linear inverse. -/
theorem two_error_inverse {𝕜 V : Type*} [Field 𝕜] [AddCommGroup V]
    [Module 𝕜 V] [FiniteDimensional 𝕜 V] (n : V → ℝ)
    (hn : ∀ v, 0 ≤ n v) (hz : ∀ v, n v = 0 → v = 0)
    (hnadd : ∀ v w, n (v + w) ≤ n v + n w) (hnneg : ∀ v, n (-v) = n v)
    (M E₀ E₁ : Module.End 𝕜 V) (hM : ∀ v, M v = v + E₀ v + E₁ v)
    (hE₁ : ∀ v, E₁ (E₁ v) = 0)
    {C₀ C₁ : ℝ} (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hb₀ : ∀ v, n (E₀ v) ≤ C₀ * n v) (hb₁ : ∀ v, n (E₁ v) ≤ C₁ * n v)
    (hsmall : C₀ * (1 + C₁) ≤ 1 / 2) :
    ∃ T : Module.End 𝕜 V, (∀ ξ, M (T ξ) = ξ) ∧ (∀ ν, T (M ν) = ν) ∧
      ∀ ξ, n (T ξ) ≤ 2 * (1 + C₁) * n ξ := by
  classical
  have hPre (ξ : V) : ∃ ν, M ν = ξ ∧ n ν ≤ 2 * (1 + C₁) * n ξ := by
    obtain ⟨ν, hν, hnν⟩ := two_error_preimage n hn hz hnadd hnneg E₀ E₁ hE₁ hC₀ hC₁ hb₀ hb₁ hsmall ξ
    exact ⟨ν, (hM ν).trans hν, hnν⟩
  have hsurj : Function.Surjective M := fun ξ => (hPre ξ).imp fun _ h => h.1
  have hinj : Function.Injective M := LinearMap.injective_iff_surjective.mpr hsurj
  let e := LinearEquiv.ofBijective M ⟨hinj, hsurj⟩
  have hApp (ν) : e ν = M ν := rfl
  refine ⟨e.symm.toLinearMap, fun ξ => e.apply_symm_apply ξ, fun ξ => e.symm_apply_apply ξ, ?_⟩
  intro ξ
  obtain ⟨ν, hν, hnν⟩ := hPre ξ
  have h : e.symm ξ = ν := e.injective ((e.apply_symm_apply ξ).trans ((hApp ν).trans hν).symm)
  simpa only [LinearEquiv.coe_coe, h] using hnν

/-- The physical weighted sum norm of layer data. -/
def currentDataNorm {S : SeqDom} (ν : LBond S → Mat) : ℝ :=
  ∑ c, c.ac * ‖ν c‖

private theorem currentDataNorm_nonneg {S : SeqDom} (ν : LBond S → Mat) :
    0 ≤ currentDataNorm ν := by
  exact Finset.sum_nonneg fun c _ => mul_nonneg c.ac_pos.le (norm_nonneg _)

private theorem currentDataNorm_eq_zero {S : SeqDom} (ν : LBond S → Mat)
    (h : currentDataNorm ν = 0) : ν = 0 := by
  funext c
  have h' := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ =>
    mul_nonneg (LBond.ac_pos b).le (norm_nonneg (ν b)))).mp h c (Finset.mem_univ _)
  exact norm_eq_zero.mp ((mul_eq_zero.mp h').resolve_left c.ac_pos.ne')

private theorem currentDataNorm_add_le {S : SeqDom} (ν ξ : LBond S → Mat) :
    currentDataNorm (ν + ξ) ≤ currentDataNorm ν + currentDataNorm ξ := by
  unfold currentDataNorm
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun c _ => by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_add_le _ _) c.ac_pos.le

private theorem currentDataNorm_neg {S : SeqDom} (ν : LBond S → Mat) :
    currentDataNorm (-ν) = currentDataNorm ν := by
  simp [currentDataNorm]

/-- A column estimate controls the weighted sum of the output norms. -/
theorem currentDataWeightedNorm_le_of_column {S : SeqDom}
    (w : LBond S → ℝ) (hw : ∀ b, 0 ≤ w b)
    (E : LBond S → LBond S → Mat → Mat) {C : ℝ}
    (hcol : ∀ c Z, ∑ b, w b * ‖E b c Z‖ ≤ C * (w c * ‖Z‖)) (ν : LBond S → Mat) :
    (∑ b, w b * ‖∑ c, E b c (ν c)‖) ≤ C * ∑ c, w c * ‖ν c‖ := by
  calc
    _ ≤ ∑ b, ∑ c, w b * ‖E b c (ν c)‖ := by
      apply Finset.sum_le_sum
      intro b _
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (hw b)
    _ = ∑ c, ∑ b, w b * ‖E b c (ν c)‖ := Finset.sum_comm
    _ ≤ ∑ c, C * (w c * ‖ν c‖) := Finset.sum_le_sum fun c _ => hcol c (ν c)
    _ = _ := by rw [Finset.mul_sum]

private theorem currentDataNorm_le_of_column {S : SeqDom}
    (E : LBond S → LBond S → Mat →ₗ[ℂ] Mat) {C : ℝ}
    (hcol : ∀ c Z, ∑ b, b.ac * ‖E b c Z‖ ≤ C * (c.ac * ‖Z‖)) (ν : LBond S → Mat) :
    currentDataNorm (fun b => ∑ c, E b c (ν c)) ≤ C * currentDataNorm ν :=
  currentDataWeightedNorm_le_of_column (fun b => b.ac) (fun b => b.ac_pos.le)
    (fun b c Z => E b c Z) hcol ν

open scoped Classical in
private theorem currentData_column_bound {S : SeqDom} (E : LBond S → LBond S → Mat →ₗ[ℂ] Mat)
    (c : LBond S) (Z : Mat) {r K : ℝ} (hr : 0 ≤ r) (hK : 0 ≤ K)
    (hcard : (Finset.univ.filter fun b => E b c ≠ 0).card ≤ 8)
    (hratio : ∀ b, E b c ≠ 0 → b.ac = r * c.ac)
    (hbound : ∀ b, E b c ≠ 0 → ‖E b c Z‖ ≤ K * ‖Z‖) :
    ∑ b, b.ac * ‖E b c Z‖ ≤ (8 * r * K) * (c.ac * ‖Z‖) := by
  classical
  let T := Finset.univ.filter fun b => E b c ≠ 0
  have hnon : 0 ≤ r * c.ac * (K * ‖Z‖) := by positivity [LBond.ac_pos c]
  calc
    _ = ∑ b ∈ T, b.ac * ‖E b c Z‖ := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro b _ hb
      have he : E b c = 0 := by simpa [T] using hb
      simp [he]
    _ ≤ ∑ b ∈ T, r * c.ac * (K * ‖Z‖) := by
      apply Finset.sum_le_sum
      intro b hb
      have he := (Finset.mem_filter.mp hb).2
      rw [hratio b he]
      exact mul_le_mul_of_nonneg_left (hbound b he) (mul_nonneg hr c.ac_pos.le)
    _ ≤ (8 : ℝ) * (r * c.ac * (K * ‖Z‖)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hnon
    _ = _ := by ring

private def currentDataSupport {S : SeqDom} {G : GaugeGroup N} (hG : G.LieInput)
    (D : Set (LBond S)) : Submodule ℝ (LBond S → Mat) where
  carrier := {ν | (∀ c, ν c ∈ G.lie) ∧ ∀ c ∉ D, ν c = 0}
  zero_mem' := ⟨fun _ => G.zero_mem_lie, fun _ _ => rfl⟩
  add_mem' hν hξ := ⟨fun c => hG.add_mem _ (hν.1 c) _ (hξ.1 c),
    fun c hc => by simp [hν.2 c hc, hξ.2 c hc]⟩
  smul_mem' r _ hν := ⟨fun c => G.smul_mem_lie (hν.1 c) r, fun c hc => by simp [hν.2 c hc]⟩

private def currentDataMask {S : SeqDom} (D : Set (LBond S)) :
    Module.End ℂ (LBond S → Mat) := by
  classical
  exact LinearMap.pi fun b => if b ∈ D then LinearMap.proj b else 0

private theorem currentDataMask_apply {S : SeqDom} (D : Set (LBond S)) (ν : LBond S → Mat)
    (b : LBond S) [Decidable (b ∈ D)] : currentDataMask D ν b = if b ∈ D then ν b else 0 := by
  classical
  by_cases hb : b ∈ D <;> simp [currentDataMask, hb]

private theorem currentDataNorm_mask_le {S : SeqDom} (D : Set (LBond S)) (ν : LBond S → Mat) :
    currentDataNorm (currentDataMask D ν) ≤ currentDataNorm ν := by
  classical
  apply Finset.sum_le_sum
  intro b _
  rw [currentDataMask_apply]
  split_ifs with hb
  · rfl
  · simp [mul_nonneg b.ac_pos.le (norm_nonneg _)]

private theorem currentDataMask_fixed {S : SeqDom} (D : Set (LBond S)) (ν : LBond S → Mat)
    (hν : ∀ c ∉ D, ν c = 0) : currentDataMask D ν = ν := by
  classical
  funext b
  rw [currentDataMask_apply]
  by_cases hb : b ∈ D
  · rw [if_pos hb]
  · rw [if_neg hb, hν b hb]

open scoped Classical in
private theorem currentDataMask_entries {S : SeqDom} (D : Set (LBond S))
    (E : Module.End ℂ (LBond S → Mat)) (entry : LBond S → LBond S → Mat →ₗ[ℂ] Mat)
    (hentry : ∀ ν b, E ν b = ∑ c, entry b c (ν c))
    (ν : LBond S → Mat) (hν : ∀ c ∉ D, ν c = 0) :
    currentDataMask D (E ν) =
      fun b => ∑ c, (if b ∈ D then if c ∈ D then entry b c else 0 else 0) (ν c) := by
  funext b
  rw [currentDataMask_apply]
  by_cases hb : b ∈ D
  · rw [if_pos hb, hentry]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases hc : c ∈ D <;> simp [hb, hc, hν]
  · simp [hb]

-- Restriction cuts out rows and columns of the actual test-field matrix.
/-- The physical test field has a right inverse on retained Lie-valued data.
The input bounds are the entries of its same-scale and scale-raising errors. -/
theorem criticalCurrent_test_preimage (S : SeqDom) {G : GaugeGroup N} (hG : G.LieInput)
    (D : Set (LBond S)) (U : Config N (SequenceAverages.N0 S)) (hU : LatticeKappa.IsGField G U)
    (hRM : 4 * S.L ≤ S.R * S.L ^ S.mM)
    (hn : ∀ l, l < S.k → 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    (hQ : ∀ A : Form1 N (SequenceAverages.N0 S), (∀ i x, A i x ∈ G.lie) → ∀ b ∈ D,
      Qseq S (fun _ => True) (fun W => LogM (W : Mat)) U A b ∈ G.lie)
    {K₀ K₁ : ℝ} (hK₀ : 0 ≤ K₀) (hK₁ : 0 ≤ K₁)
    (hb₀ : ∀ b ∈ D, ∀ c ∈ D, ∀ Z : Mat, ‖sameScaleEntry S U b c Z‖ ≤ K₀ * ‖Z‖)
    (hb₁ : ∀ b ∈ D, ∀ c ∈ D, ∀ Z : Mat, ‖raisingEntry S U b c Z‖ ≤ K₁ * ‖Z‖)
    (hsmall : (8 * K₀) * (1 + 8 * (S.L : ℝ) * K₁) ≤ 1 / 2)
    (ξ : LBond S → Mat) (hξ : ∀ c, ξ c ∈ G.lie) (hξD : ∀ c ∉ D, ξ c = 0) :
    ∃ ν : LBond S → Mat, (∀ c, ν c ∈ G.lie) ∧ (∀ c ∉ D, ν c = 0) ∧
      (∀ b ∈ D, Qseq S (fun _ => True) (fun W => LogM (W : Mat)) U (field S U ν) b = ξ b) ∧
      currentDataNorm ν ≤ 2 * (1 + 8 * (S.L : ℝ) * K₁) * currentDataNorm ξ := by
  classical
  let V := currentDataSupport hG D
  let P := currentDataMask (N := N) D
  let e₀ := sameScaleError S U
  let e₁ := raisingError S U
  have hsumLie (f : LBond S → Mat) (hf : ∀ c, f c ∈ G.lie) : ∑ c, f c ∈ G.lie := by
    have h (T : Finset (LBond S)) : ∑ c ∈ T, f c ∈ G.lie := by
      induction T using Finset.induction_on with
      | empty => simpa using G.zero_mem_lie
      | insert c T hc ih =>
        rw [Finset.sum_insert hc]
        exact hG.add_mem _ (hf c) _ ih
    exact h Finset.univ
  have hentry (ν : V) (b : LBond S) (hb : b ∈ D) (c : LBond S) :
      averagedBump S U b c (ν.val c) ∈ G.lie := by
    exact hQ _ (fun i x => G.smul_mem_lie
      (GaugeGroup.Ad_mem_lie (hU.hol_mem _) (ν.property.1 c)) _) b hb
  have he₀ (ν : V) : P (e₀ ν.val) ∈ V := by
    refine ⟨?_, fun b hb => by simp [P, currentDataMask_apply, hb]⟩
    intro b
    by_cases hb : b ∈ D
    · rw [show P (e₀ ν.val) b = e₀ ν.val b by simp [P, currentDataMask_apply, hb]]
      rw [sameScaleError_apply]
      apply hsumLie
      intro c
      rw [sameScaleEntry_apply]
      apply hG.add_mem _ _ _ (G.neg_mem_lie _)
      · split_ifs; exacts [hentry ν b hb c, G.zero_mem_lie]
      · split_ifs; exacts [ν.property.1 c, G.zero_mem_lie]
    · simpa [P, currentDataMask_apply, hb] using G.zero_mem_lie
  have he₁ (ν : V) : P (e₁ ν.val) ∈ V := by
    refine ⟨?_, fun b hb => by simp [P, currentDataMask_apply, hb]⟩
    intro b
    by_cases hb : b ∈ D
    · rw [show P (e₁ ν.val) b = e₁ ν.val b by simp [P, currentDataMask_apply, hb]]
      rw [raisingError_apply]
      apply hsumLie
      intro c
      by_cases hs : c.scale + 1 = b.scale
      · rw [raisingEntry_apply_of_next S U b c hs]
        exact hentry ν b hb c
      · simpa [raisingEntry, hs] using G.zero_mem_lie
    · simpa [P, currentDataMask_apply, hb] using G.zero_mem_lie
  let E₀ : Module.End ℝ V :=
    (((P.comp e₀).restrictScalars ℝ).comp V.subtype).codRestrict V he₀
  let E₁ : Module.End ℝ V :=
    (((P.comp e₁).restrictScalars ℝ).comp V.subtype).codRestrict V he₁
  have hnil (ν : V) : E₁ (E₁ ν) = 0 := by
    apply Subtype.ext
    funext b
    change P (e₁ (P (e₁ ν.val))) b = 0
    by_cases hb : b ∈ D
    · rw [show P (e₁ (P (e₁ ν.val))) b = e₁ (P (e₁ ν.val)) b by
        simp [P, currentDataMask_apply, hb]]
      rw [raisingError_apply]
      apply Finset.sum_eq_zero
      intro c _
      by_cases hc : c ∈ D
      · rw [show P (e₁ ν.val) c = e₁ ν.val c by simp [P, currentDataMask_apply, hc],
          raisingError_apply, map_sum]
        apply Finset.sum_eq_zero
        intro d _
        by_cases hbc : c.scale + 1 = b.scale
        · by_cases hcd : d.scale + 1 = c.scale
          · rw [raisingEntry_apply_of_next S U b c hbc, raisingEntry_apply_of_next S U c d hcd]
            exact averagedBump_two_raises_zero_active S hRM hn U b c d hbc hcd (ν.val d)
          · have he : raisingEntry S U c d = 0 := by simp [raisingEntry, hcd]
            simp [he, averagedBump, singleBump, Ad]
        · simp [raisingEntry, hbc]
      · simp [P, currentDataMask_apply, hc]
    · simp [P, currentDataMask_apply, hb]
  let n (ν : V) := currentDataNorm ν.val
  have hnorm₀ (ν : V) : n (E₀ ν) ≤ (8 * K₀) * n ν := by
    change currentDataNorm (P (e₀ ν.val)) ≤ _
    rw [currentDataMask_entries D e₀ (sameScaleEntry S U) (sameScaleError_apply S U)
      ν.val ν.property.2]
    refine currentDataNorm_le_of_column
      (fun b c => if b ∈ D then if c ∈ D then sameScaleEntry S U b c else 0 else 0) ?_ ν.val
    · intro c Z
      apply (currentData_column_bound _ c Z zero_le_one hK₀ ?_ ?_ ?_).trans_eq
      · rw [mul_one]
      · refine (Finset.card_le_card ?_).trans (sameScaleColumn_card_active S (by omega) hn U c)
        intro b hb
        have he := (Finset.mem_filter.mp hb).2
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _, ?_⟩
        by_cases hbd : b ∈ D <;> by_cases hcd : c ∈ D <;> simp_all
      · intro b he
        have hbd : b ∈ D := by by_contra h; simp [h] at he
        have hcd : c ∈ D := by by_contra h; simp [h] at he
        have hs : c.scale = b.scale := by
          by_contra h
          have hne : c ≠ b := fun e => h (congrArg LBond.scale e)
          simp [hbd, hcd, sameScaleEntry, h, hne] at he
        rw [one_mul]
        exact congrArg (sp S.L S.k) hs.symm
      · intro b he
        have hbd : b ∈ D := by by_contra h; simp [h] at he
        have hcd : c ∈ D := by by_contra h; simp [h] at he
        simpa [hbd, hcd] using hb₀ b hbd c hcd Z
  have hnorm₁ (ν : V) : n (E₁ ν) ≤ (8 * (S.L : ℝ) * K₁) * n ν := by
    change currentDataNorm (P (e₁ ν.val)) ≤ _
    rw [currentDataMask_entries D e₁ (raisingEntry S U) (raisingError_apply S U)
      ν.val ν.property.2]
    refine currentDataNorm_le_of_column
      (fun b c => if b ∈ D then if c ∈ D then raisingEntry S U b c else 0 else 0) ?_ ν.val
    · intro c Z
      apply currentData_column_bound _ c Z (Nat.cast_nonneg _) hK₁
      · refine (Finset.card_le_card ?_).trans (raisingColumn_card_active S hn U c)
        intro b hb
        have he := (Finset.mem_filter.mp hb).2
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _, ?_⟩
        by_cases hbd : b ∈ D <;> by_cases hcd : c ∈ D <;> simp_all
      · intro b he
        have hs : c.scale + 1 = b.scale := by
          by_contra h
          by_cases hbd : b ∈ D <;> by_cases hcd : c ∈ D <;>
            simp [hbd, hcd, raisingEntry, h] at he
        change sp S.L S.k b.scale = (S.L : ℝ) * sp S.L S.k c.scale
        rw [← hs, SeqDom.sp_succ]
      · intro b he
        have hbd : b ∈ D := by by_contra h; simp [h] at he
        have hcd : c ∈ D := by by_contra h; simp [h] at he
        simpa [hbd, hcd] using hb₁ b hbd c hcd Z
  have hξV : ξ ∈ V := ⟨hξ, hξD⟩
  obtain ⟨ν, hν, hνn⟩ := two_error_preimage n
    (fun z => currentDataNorm_nonneg z.val)
    (fun z hz => Subtype.ext (currentDataNorm_eq_zero z.val hz))
    (fun z w => currentDataNorm_add_le z.val w.val)
    (fun z => currentDataNorm_neg z.val) E₀ E₁ hnil (by positivity) (by positivity)
    hnorm₀ hnorm₁ hsmall ⟨ξ, hξV⟩
  refine ⟨ν.val, ν.property.1, ν.property.2, ?_, hνn⟩
  intro b hb
  have he := congrArg (fun z : V => z.val b) hν
  change ν.val b + (P (e₀ ν.val)) b + (P (e₁ ν.val)) b = ξ b at he
  simp only [P, currentDataMask_apply, if_pos hb] at he
  rw [averagedField_decomposition_active S (by omega) hn U]
  exact he

end

end CoreLean.RetainedVariational
