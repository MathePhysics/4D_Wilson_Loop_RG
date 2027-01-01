module

public import CoreLean.KindsData
public import CoreLean.WilsonLoop.Core.BlockSeminormKinds
public import CoreLean.WilsonLoop.Core.SourceCutoff
public import CoreLean.WilsonLoop.Core.SourceMapLocality
public import CoreLean.WilsonLoop.Core.TwoRunCubes
public import CoreLean.WilsonLoop.Core.TwoRunDefectSum
public import CoreLean.WilsonLoop.Core.WalkParametersHolomorphy

/-!
# The operators with parameters of two runs

For a step of two runs the operators with parameters `H(s)` and `H₀(s)` of the two runs differ by
`O(ε_n)` from the data on the bonds of the layer to the fields with the norm `‖·‖_{1,β}`, and the
operators `G̃(s)` differ by `O(ε_n)` from the sources in divergence form to these fields.

## Main statements

* `TwoRunStep.blk_sum_defects_le`: the block norms of a sum of defects of two close families of the
  step, for families of any kind.
* `TwoRunStep.normA_le_of_blocks`: the norm `‖·‖_{1,β}` of run A from the block norms.
* `TwoRunStep.exists_normA_lift_sub_le`: Supplement `eq:two-run-parameter-operators`, the first
  line, for `H` and `H₀`.
* `TwoRunStep.exists_normA_green_sub_le`: the second line, for `G̃` and a source in divergence form.

## References

* Supplement `def:two-run-step`, `lem:two-run-parameter-operators`.
* Core `eq:kinds-norms`, `lem:kinds-weighted`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal WalkFamilies

/-! ### The points of the two runs -/

namespace Lattices.SeqDom

variable {A : SeqDom} {n : ℕ}

/-- The sequence of run B is full of the order `n + 1` if that of run A is full of the order `n` and
the additional domain is the torus. -/
theorem IsFull.fine (h : A.IsFull n) (sh : A.IsLocalShift) (hE : sh.E = Set.univ) :
    sh.fine.IsFull (n + 1)
  | 0 => by simp
  | 1 => by simp [hE]
  | j + 2 => by
    rw [sh.fine_Ω_succ j.succ_pos, h (j + 1)]
    exact ite_congr (propext Nat.succ_le_succ_iff.symm) (fun _ ↦ rfl) fun _ ↦ rfl

/-- **The points of `𝐁` of run A are points of `𝐁` of run B**, when `Ω^B_1 = 𝕋` (Supplement
`def:two-local-sequences`(i)). -/
theorem IsLocalShift.exists_bp_ef_eq (sh : A.IsLocalShift) (hE : sh.E = Set.univ) (y : Bp A) :
    ∃ z : Bp sh.fine, sh.fine.ef z.1 = A.ef y.1 := by
  obtain ⟨z, hz⟩ := sh.exists_fine_ef_eq y.1
  obtain ⟨j, hj, hy⟩ := A.mem_BF.1 ((A.mem_detB_iff y.1).1 y.2)
  refine ⟨⟨z, (sh.fine.mem_detB_iff z).2 (sh.fine.mem_BF.2 ⟨j + 1, Nat.succ_le_succ hj, ?_⟩)⟩, hz⟩
  rw [hz, sh.fine_Γ_succ, hE, Set.inter_univ]
  exact hy

end Lattices.SeqDom

namespace WilsonLoop

/-- **The constant of the sums of the defects of a step**, for the numbers `ν`:
`N'_𝒟 e^{16κ₁} |B| |C'_fam|` times the bound of `Σ_y e^{-δ'_fam d(x, y)/2}`. -/
def TwoRunNumbers.defectConst (ν : TwoRunNumbers) : ℝ :=
  defectCount ν.RW * Real.exp (16 * ν.κ) * |ν.B| * |ν.Cfam| *
    (Real.exp (2 * (ν.δfam / 2)) * (2 / (1 - Real.exp (-(ν.δfam / 2 / 4)))) ^ 4)

theorem TwoRunNumbers.defectConst_nonneg (ν : TwoRunNumbers) : 0 ≤ ν.defectConst := by
  have := defectCount_nonneg ν.RW
  unfold defectConst
  positivity

namespace TwoRunStep

open PairConcrete

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {ν : TwoRunNumbers}
  (T : TwoRunStep hG ν)

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

theorem isFullA : T.A.IsFull T.n := isFull_of_eq_univ T.Ω_eq T.Ω_succ_eq

theorem isFullB : T.shift.fine.IsFull (T.n + 1) := T.isFullA.fine T.shift T.E_eq

/-- The setting of the parameters for run B. -/
theorem settingB : ParamSetting T.shift.fine ν.RW T.m (T.n + 1) where
  L_ge := T.setting.L_ge
  blockSize := T.setting.blockSize
  sep := T.setting.sep
  top := T.isFullB.Ω_eq_empty_of_lt (Nat.lt_succ_self _)

/-- All points of run A have the spacing `a_n`. -/
theorem vectorBlockSpacing_A (x : Site (SequenceAverages.N0 T.A)) :
    vectorBlockSpacing T.A x = T.spacing := by
  rw [vectorBlockSpacing_eq_sp, T.isFullA.sc_eq]; rfl

/-- All points of run B have the spacing `a_n`. -/
theorem vectorBlockSpacing_B (x : Site (SequenceAverages.N0 T.shift.fine)) :
    vectorBlockSpacing T.shift.fine x = T.spacing := by
  rw [vectorBlockSpacing_eq_sp, T.isFullB.sc_eq]
  exact T.A.sp_shift T.n

/-- `4L + 2 < R M_w`, by the separation. -/
theorem lt_separation : 4 * (T.A.L : ℝ) + 2 < ((T.A.R * T.A.L ^ T.A.mM : ℕ) : ℝ) := by
  have h₁ := T.setting.sep
  have h₂ := T.setting.L_ge
  have h₃ : T.A.R ≤ T.A.R * T.A.L ^ T.A.mM :=
    Nat.le_mul_of_pos_right _ (pow_pos T.A.Lpos _)
  exact_mod_cast (show 4 * T.A.L + 2 < T.A.R * T.A.L ^ T.A.mM by nlinarith)

/-- **The norm `‖·‖_{1,β}` of run A from the block norms** (Core `eq:kinds-norms`, with the weight
`1`): `‖u‖_{1,β} ≤ (2 + L²) sup_y a_n² [u]_y`. -/
theorem normA_le_of_blocks {u : Form1 N (SequenceAverages.N0 T.A)} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ y : Bp T.A, T.spacing ^ 2 * (fieldKind1 ν.β).blk T.quadA.U u y ≤ M) :
    T.normA u ≤ (2 + (ν.L : ℝ) ^ 2) * M := by
  have := responseNorm_le_of_blocks T.lt_separation T.quadA.U ν.β u le_rfl
    (retainedLinearisingWeight_one 0 le_rfl) hM fun y ↦ by
      rw [one_mul, T.vectorBlockSpacing_A]; exact h y
  rwa [zero_mul, Real.exp_zero, mul_one, T.L_eq] at this

/-! ### The sums of the defects -/

section Sum

variable {T} {E₁ E₂ F₁ F₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [NormedAddCommGroup F₁] [NormedSpace ℂ F₁]
  [NormedAddCommGroup F₂] [NormedSpace ℂ F₂] {IA IB : Type}
  {κ₁ : ObjKind (N := N) (S := T.shift.fine) F₁} {κ₂ : ObjKind (N := N) (S := T.A) E₂}
  {π₁ : F₁ → E₁} {π₂ : F₂ → E₂} {ωA : IA → RWalk T.famA.hD T.famA.RW}
  {KA : IA → Quad T.A N → E₁ →L[ℂ] E₂} {ωB : IB → RWalk T.famB.hD T.famB.RW}
  {KB : IB → Quad T.shift.fine N → F₁ →L[ℂ] F₂} {p : ℤ} {e : IA ≃ IB} {b : IA → ℝ}
  {Yc : Set (Tor (ellT T.A.L T.A.mT))} {σ : Finset (Tor (ellT T.A.L T.A.mT))}
  {s : Tor (ellT T.A.L T.A.mT) → ℂ}

/-- **The block bound of a sum of defects of a step** (Supplement, the proof of
`lem:two-run-parameter-operators`): for two close families of the step, of any kind, if the block
norms of the input are at most `t`, the sum of the defects has the block norms
`≤ C ε_n a_n^p t`. -/
theorem blk_sum_defects_le
    (h : HasDefectBounds T.shift κ₁ κ₂ π₁ π₂ T.Y ωA KA ωB KB T.quadA T.quadB p ν.B
      (ν.Cfam * T.ε) ν.δfam e b)
    (hκ₁ : κ₁.IsBlockNorm) (hκ₂ : κ₂.IsContinuousBlockSeminorm) (hs : T.IsParameter Yc σ s) {f : F₁}
    {D : E₂} (hD : HasSum (fun ι ↦ walkParam (S := T.A) T.m T.n Yc (extendParam σ fun c ↦ s c)
      (ωA ι) • (π₂ (KB (e ι) T.quadB f) - KA ι T.quadA (π₁ f))) D) {t : ℝ}
    (ht : ∀ y, κ₁.blk T.quadB.U f y ≤ t) (y : Bp T.A) :
    κ₂.blk T.quadA.U D y ≤ ν.defectConst * T.ε * T.spacing ^ p * t := by
  obtain ⟨z, hz⟩ := T.shift.exists_bp_ef_eq T.E_eq y
  have hε := T.ε_pos.le
  have hB := h.majorant_nonneg
  have hp : 0 < T.spacing ^ p := zpow_pos T.spacing_pos p
  have ht₀ : 0 ≤ t := (hκ₁.nonneg _ f z).trans (ht z)
  have h' := h.mono (ε' := |ν.Cfam| * T.ε) hκ₁
    (mul_le_mul_of_nonneg_right (le_abs_self _) hε)
  have hsum := T.isFullB.sum_exp_neg_dF_le (half_pos ν.δfam_pos) z.1
  refine (h'.blk_le_of_hasSum hκ₂ (by positivity) ν.δfam_pos T.isFullA
    (T.numB.RW_eq.symm ▸ T.settingB) ν.κ_nonneg T.rate_le (fun c hc ↦ ?_) (fun ι hι ↦ ?_)
    (hκ₁.nonneg _ f) hD y z hz).trans ?_
  · exact norm_extendParam_le (Real.exp_pos _).le (fun c ↦ hs.norm_le c.1 c.2) c
  · -- The walks with a parameter lie in `Y(σ) ⊆ Y`.
    rw [← (h.walk ι).walkParam_eq] at hι
    refine (ParameterFamilies.X_subset_ySigma hι).trans fun x hx ↦ hs.region_subset ?_
    rw [ParameterFamilies.ySigma_eq, region_fine_succ] at hx
    exact hx
  · rw [T.vectorBlockSpacing_A, T.numA.RW_eq, TwoRunNumbers.defectConst, abs_of_nonneg hB]
    have hc := defectCount_nonneg ν.RW
    calc _ ≤ defectCount ν.RW * Real.exp (16 * ν.κ) * ν.B * (|ν.Cfam| * T.ε) * T.spacing ^ p *
          ∑ y' : Bp T.shift.fine, Real.exp (-(ν.δfam / 2 * T.shift.fine.dF z.1 y'.1)) * t := by
          gcongr with y'
          exact ht y'
      _ ≤ defectCount ν.RW * Real.exp (16 * ν.κ) * ν.B * (|ν.Cfam| * T.ε) * T.spacing ^ p *
          (Real.exp (2 * (ν.δfam / 2)) * (2 / (1 - Real.exp (-(ν.δfam / 2 / 4)))) ^ 4 * t) := by
          rw [← Finset.sum_mul]
          gcongr
      _ = _ := by ring

/-- **The sum of defects of a family from the data to the fields** is at most `C ε_n ‖η‖` in the
norm `‖·‖_{1,β}` of run A (Supplement, the proof of `lem:two-run-parameter-operators`). -/
theorem normA_sum_defects_le {F E : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    {π₁ : (LBond T.shift.fine → Mat) → E} {π₂ : F → Form1 N (SequenceAverages.N0 T.A)}
    {KA : IA → Quad T.A N → E →L[ℂ] Form1 N (SequenceAverages.N0 T.A)}
    {KB : IB → Quad T.shift.fine N → (LBond T.shift.fine → Mat) →L[ℂ] F}
    (h : HasDefectBounds T.shift (dataKind T.shift.fine) (fieldKind1 ν.β) π₁ π₂ T.Y ωA KA ωB KB
      T.quadA T.quadB (-1) ν.B (ν.Cfam * T.ε) ν.δfam e b) (hs : T.IsParameter Yc σ s)
    (η : retainedTripleSetRows (S := T.shift.fine) (T.zB Yc σ) → Mat)
    {D : Form1 N (SequenceAverages.N0 T.A)}
    (hD : HasSum (fun ι ↦ walkParam (S := T.A) T.m T.n Yc (extendParam σ fun c ↦ s c) (ωA ι) •
      (π₂ (KB (e ι) T.quadB (extRows (S := T.shift.fine) (T.zB Yc σ) η)) -
        KA ι T.quadA (π₁ (extRows (S := T.shift.fine) (T.zB Yc σ) η)))) D) :
    T.normA D ≤ (2 + (ν.L : ℝ) ^ 2) * ν.defectConst * T.ε *
      retainedTripleSetLayerNorm (S := T.shift.fine) (T.zB Yc σ) (fun _ ↦ 1) η := by
  set r := retainedTripleSetLayerNorm (S := T.shift.fine) (T.zB Yc σ) (fun _ ↦ 1) η
  have ha := T.spacing_pos
  have hr : 0 ≤ r := retainedTripleSetLayerNorm_nonneg _ _ (fun _ ↦ zero_le_one) η
  have hblk (y : Bp T.shift.fine) :
      (dataKind T.shift.fine).blk T.quadB.U (extRows (S := T.shift.fine) (T.zB Yc σ) η) y ≤
        r / T.spacing := by
    have := dataBlock_le_layerNorm T.termsB.le_RM T.quadB.U (T.zB Yc σ) (fun _ ↦ one_pos) η y
    rwa [one_mul, T.vectorBlockSpacing_B, ← le_div_iff₀' ha] at this
  have hC : 0 ≤ ν.defectConst * T.ε * r :=
    mul_nonneg (mul_nonneg ν.defectConst_nonneg T.ε_pos.le) hr
  refine (T.normA_le_of_blocks hC fun y ↦ ?_).trans_eq (by ring)
  refine (mul_le_mul_of_nonneg_left (blk_sum_defects_le h
    (dataKind_isBlockNorm _ T.termsB.le_RM) (fieldKind1_isContinuousBlockSeminorm ν.β) hs hD
    hblk y) (sq_nonneg _)).trans_eq ?_
  rw [zpow_neg_one]
  field_simp

end Sum

variable (hG ν) in
/-- **The operators `H` and `H₀` with parameters of two runs** (Supplement
`lem:two-run-parameter-operators`, `eq:two-run-parameter-operators`, the first line):
`‖(Q₁H^B(s) - H^A(s))η‖_{1,β}` and `‖(Q₁H₀^B(s) - H₀^A(s))η‖_{1,β}` are at most
`C ε_n ‖η‖_{∞,(-1)}`, with a constant which depends on the numbers of the step only. -/
theorem exists_normA_lift_sub_le :
    ∃ C, 0 ≤ C ∧ ∀ (T : TwoRunStep hG ν) (Yc : Set (Tor (ellT T.A.L T.A.mT)))
      (σ : Finset (Tor (ellT T.A.L T.A.mT))) (s : Tor (ellT T.A.L T.A.mT) → ℂ),
      T.IsParameter Yc σ s → ∀ η,
        T.normA (T.shift.fieldMap T.quadB.U ((T.opsB Yc σ s).H η).val -
          ((T.opsA Yc σ s).H (T.rowsA Yc σ η)).val) ≤
            C * T.ε * retainedTripleSetLayerNorm (S := T.shift.fine) (T.zB Yc σ) (fun _ ↦ 1) η ∧
        T.normA (T.shift.fieldMap T.quadB.U ((T.opsB Yc σ s).H₀ η).val -
          ((T.opsA Yc σ s).H₀ (T.rowsA Yc σ η)).val) ≤
            C * T.ε * retainedTripleSetLayerNorm (S := T.shift.fine) (T.zB Yc σ) (fun _ ↦ 1) η := by
  refine ⟨(2 + (ν.L : ℝ) ^ 2) * ν.defectConst, mul_nonneg (by positivity) ν.defectConst_nonneg,
    fun T Yc σ s hs η ↦ ?_⟩
  obtain ⟨_, _, h, hsum⟩ := T.exists_hasSum_lift
  obtain ⟨_, _, h₀, hsum₀⟩ := T.exists_hasSum_lift₀
  exact ⟨normA_sum_defects_le h hs η (hsum Yc σ s hs η),
    normA_sum_defects_le h₀ hs η (hsum₀ Yc σ s hs η)⟩

variable (hG ν) in
/-- **The operators `G̃` with parameters of two runs**, Supplement
`eq:two-run-parameter-operators`, the second line, for every source of run B in divergence form:
the field `HasCloseOperators.green`.

The terms read the source on their last cubes, which are larger than the enlargement of `Z(σ)`.  The
currents on the bonds of `Z(σ)` read it within `6a₀` only, so it is cut off at the scale `a_n`
first (`exists_cutoff_source`). -/
theorem exists_normA_green_sub_le :
    ∃ C, 0 ≤ C ∧ ∀ (T : TwoRunStep hG ν) (Yc : Set (Tor (ellT T.A.L T.A.mT)))
      (σ : Finset (Tor (ellT T.A.L T.A.mT))) (s : Tor (ellT T.A.L T.A.mT) → ℂ),
      T.IsParameter Yc σ s → ∀ 𝔰, RetainedTripleLieSource (S := T.shift.fine) G 𝔰 →
        T.normA (T.shift.fieldMap T.quadB.U ((T.opsB Yc σ s).green (retainedTripleCompress
            (S := T.shift.fine) hG _ (retainedTripleSource (S := T.shift.fine) T.quadB.U 𝔰))).val -
          ((T.opsA Yc σ s).green (retainedTripleCompress (S := T.A) hG _
            (retainedTripleSource (S := T.A) T.quadA.U (T.shift.sourceMap T.quadB.U 𝔰)))).val) ≤
          C * T.ε * retainedTripleSetSourceNorm (S := T.shift.fine)
            (retainedTripleSetEnlargement (S := T.shift.fine) (T.zB Yc σ)) T.quadB.U (fun _ ↦ 1)
              ν.β₀ 𝔰 := by
  refine ⟨(2 + (ν.L : ℝ) ^ 2) * (ν.defectConst * 9), mul_nonneg (by positivity)
    (mul_nonneg ν.defectConst_nonneg (by norm_num)), fun T Yc σ s hs 𝔰 h𝔰 ↦ ?_⟩
  have ha := T.spacing_pos
  have hsp : sp T.shift.fine.L T.shift.fine.k (T.n + 1) = T.spacing := T.A.sp_shift T.n
  have hβ₀ : 0 ≤ ν.β₀ := (ν.β_pos.trans ν.β_lt_β₀).le
  have hβ₁ : ν.β₀ ≤ 1 := by have := ν.β_lt_one; unfold TwoRunNumbers.β₀; linarith
  obtain ⟨𝔰', -, hagree, hblk⟩ := exists_cutoff_source (S := T.shift.fine) (n := T.n + 1)
    T.shift.fine.three_le_L hβ₀ hβ₁ (T.isFullB.Ω_eq_univ_of_le le_rfl)
    (T.isFullB.Ω_eq_empty_of_lt (Nat.lt_succ_self _)) T.gauge (T.zB Yc σ) h𝔰
  have haA : a0 T.A ≤ T.spacing := T.A.sp_zero ▸ T.A.sp_mono (Nat.zero_le T.n)
  have haB := T.a0_fine_le_spacing
  -- The two currents of `𝔰` and `𝔰'` agree on the bonds of `Z(σ)`.
  have eB : retainedTripleCompress (S := T.shift.fine) hG (T.zB Yc σ)
      (retainedTripleSource (S := T.shift.fine) T.quadB.U 𝔰') =
      retainedTripleCompress (S := T.shift.fine) hG (T.zB Yc σ)
        (retainedTripleSource (S := T.shift.fine) T.quadB.U 𝔰) :=
    retainedTripleCompress_congr hG fun μ x hx ↦ retainedTripleSource_congr _ (fun z hz ↦
      hagree z ⟨_, hx.1, by
        rw [hsp]
        linarith⟩) μ
  have eA : retainedTripleCompress (S := T.A) hG (T.zA Yc σ) (retainedTripleSource (S := T.A)
      T.quadA.U (T.shift.sourceMap T.quadB.U 𝔰')) = retainedTripleCompress (S := T.A) hG (T.zA Yc σ)
        (retainedTripleSource (S := T.A) T.quadA.U (T.shift.sourceMap T.quadB.U 𝔰)) :=
    retainedTripleCompress_congr hG fun μ x hx ↦ retainedTripleSource_congr _ (fun z hz ↦
      T.shift.sourceMap_congr _ fun w hw ↦ hagree w ⟨_, zA_subset_zB hs hx.1, by
        have := dist_triangle (T.shift.fine.ef w) (T.A.ef z) (T.A.ef x)
        rw [hsp]
        linarith⟩) μ
  rw [← eB, ← eA]
  obtain ⟨_, _, h, hsum⟩ := T.exists_hasSum_green
  set r := retainedTripleSetSourceNorm (S := T.shift.fine)
    (retainedTripleSetEnlargement (S := T.shift.fine) (T.zB Yc σ)) T.quadB.U (fun _ ↦ 1) ν.β₀ 𝔰
  have hr : 0 ≤ r := sourceNorm_nonneg (S := T.shift.fine) _ _ (fun _ ↦ one_pos) _ _
  have hblk' (y : Bp T.shift.fine) :
      (divKind ν.β₀).blk T.quadB.U 𝔰' y ≤ 9 * r / T.spacing ^ 3 := by
    have := hblk y
    rwa [T.vectorBlockSpacing_B, ← le_div_iff₀' (pow_pos ha 3)] at this
  refine (T.normA_le_of_blocks (M := ν.defectConst * T.ε * (9 * r)) (mul_nonneg
    (mul_nonneg ν.defectConst_nonneg T.ε_pos.le) (by positivity)) fun y ↦ ?_).trans_eq (by ring)
  refine (mul_le_mul_of_nonneg_left (blk_sum_defects_le h (divKind_isBlockNorm _)
    (fieldKind1_isContinuousBlockSeminorm ν.β) hs (hsum Yc σ s hs 𝔰') hblk' y)
    (sq_nonneg _)).trans_eq ?_
  rw [zpow_one]
  field_simp

end TwoRunStep

end WilsonLoop
end CoreLean
