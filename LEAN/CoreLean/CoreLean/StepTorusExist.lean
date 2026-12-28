module

public import CoreLean.StepDataExist
public import CoreLean.WilsonLoop.Core.PairSettingNumbers
public import CoreLean.WilsonLoop.Core.TrivialBackgroundField
public import CoreLean.LAConsTQFamily
public import CoreLean.LAIIFC12
public import CoreLean.LAIVTerm
public import CoreLean.RefCoefBound
public import CoreLean.StepBeta
public import CoreLean.StepSumCont
public import CoreLean.StepUnitConst
public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.MeasureTheory.Measure.Haar.Disintegration
public import CoreLean.LAStepBundle
public import CoreLean.StepCov

@[expose] public section

/-! # The torus setting of `thm:small-field-step` exists

BALABAN_CORE.tex, `thm:small-field-step`: the family is formed in the setting `Ω₁ = ⋯ = Ω_{n+1} = 𝕋`, `Λ_j = 𝕋`, `φ_j = 1` with the
trivial data `V = 1`, `ε₁ = 0`.
* `torusSeq`: the sequence `Ω_i = 𝕋` for `i ≤ j`, `Ω_i = ∅` for `i > j`, for all `L`, `k`, `m_𝕋`, `m_M`, `R`.
* `exists_settingNumbers`: the numbers `ν` with the conditions of `small_field_step`.
* `firstCouplings`, `firstCouplings_isFull`, `coupling_threshold`: the couplings of the first step, and the condition on `g`.
* `exists_torus_setting`: for these numbers the torus setting with the trivial data exists for every large power `M` of `L`. -/

open Set MeasureTheory Filter
open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages RetainedGauge RetainedUnit SequenceOperators
  RetainedSmallField RetainedVariational

variable {N : ℕ} [NeZero N]

/-- **The sequence of the torus**: `Ω_i = 𝕋` for `i ≤ j`, and `Ω_i = ∅` for `i > j`. -/
def torusSeq (R₀ : SeqDom) (k mT mM R j : ℕ) (hmT : 1 ≤ mT) (hmM : mM ≤ mT) (hR : 1 ≤ R) (hj : j ≤ k) : SeqDom where
  L := R₀.L
  L_odd := R₀.L_odd
  three_le_L := R₀.three_le_L
  k := k
  mT := mT
  one_le_mT := hmT
  mM := mM
  mM_le := hmM
  R := R
  one_le_R := hR
  Ω := fun i => if i ≤ j then univ else ∅
  Ω_zero := ite_eq_left (Nat.zero_le _)
  Ω_succ := by
    intro i
    by_cases h : i + 1 ≤ j
    · simp [h, (by omega : i ≤ j)]
    · simp [h]
  Ω_top := by
    intro i hi
    show (if i ≤ j then univ else ∅) = ∅
    exact ite_eq_right (by omega)
  cubes := by
    intro i _ _
    by_cases h : i ≤ j
    · simp only [h, ↓reduceIte]
      refine ⟨Lat (ellT R₀.L mT) ((R₀.L ^ mM : ℕ) * sp R₀.L k i), subset_rfl, ?_⟩
      refine (eq_univ_of_forall fun z => ?_).symm
      have hs : 0 < ((R₀.L ^ mM : ℕ) : ℝ) * sp R₀.L k i := by
        have := Lattices.sp_pos (k := k) R₀.Lpos i
        have : (0 : ℝ) < ((R₀.L ^ mM : ℕ) : ℝ) := by exact_mod_cast pow_pos R₀.Lpos _
        positivity
      obtain ⟨c, hc, hz⟩ := cells_cover hs z
      exact mem_iUnion₂.2 ⟨c, hc, hz⟩
    · simp only [h, ↓reduceIte]
      exact ⟨∅, empty_subset _, by simp⟩
  sep := by
    intro i _ _ hc hne
    by_cases h : i ≤ j
    · simp [h] at hc
    · have h' : ¬ i + 1 ≤ j := by omega
      exact absurd hne (by
        show ¬ (if i + 1 ≤ j then (univ : Set (Tor (ellT R₀.L mT))) else ∅).Nonempty
        simp only [h', ↓reduceIte]
        exact Set.not_nonempty_empty)

/-- **The numbers `ν`** with the conditions of `small_field_step`, which carry a pair setting for every `B_r` and `κ`. -/
theorem exists_settingNumbers {G : GaugeGroup N} {hG : G.LieInput} {L : ℕ} (hL : 3 ≤ L) (P₀ : DerivedConstants hG L)
    (hR₂ : 1 ≤ P₀.R₂) (βd : ℝ) (hβ0 : 0 < βd) (hβb : βd ≤ P₀.βb) (RW mw : ℕ) (δ₁ : ℝ) (hδ₁ : 0 < δ₁) :
    ∃ ν : SettingNumbers, ν.βd = βd ∧ ν.block.L = L ∧ ν.RW = RW ∧ ν.mw = mw ∧ ν.block.rates.δM ≤ δ₁ ∧ ν.layer.ϱb = P₀.ϱ ∧
      ∀ (Br κ : ℝ), 1 ≤ Br → 1 ≤ 2 ^ (10 : ℕ) * κ → ∃ A : PairSettingNumbers P₀, A.βd = ν.βd ∧ A.Br = Br ∧ A.layer = ν.layer ∧
        A.block = ν.block ∧ A.mc = ν.mc ∧ A.κ₁ = 2 ^ (10 : ℕ) * κ := by
  let A : ∀ Br κ₁ : ℝ, 1 ≤ Br → 1 ≤ κ₁ → PairSettingNumbers P₀ := fun Br κ₁ hBr hκ₁ =>
    { three_le_L := hL
      one_le_R₂ := hR₂
      βd := βd
      βd_pos := hβ0
      βd_lt_one := hβb.trans_lt P₀.βb_lt_one
      Br := Br
      one_le_Br := hBr
      layer := ⟨(L : ℝ) ^ P₀.m₁, P₀.R₂, P₀.R₁, 1, 1, P₀.δ, 1, 1, 1, P₀.ϱ, 1, (L : ℝ) ^ mw, RW, 1, 1⟩
      layer_M₁ := rfl
      layer_R₂ := rfl
      layer_R₁ := rfl
      layer_δ₂ := rfl
      layer_δ₀_pos := one_pos
      layer_δ₁_pos := one_pos
      layer_δw_pos := one_pos
      layer_c₅'_pos := one_pos
      rates := ⟨1, δ₁, 1, 1, 1, 1, 1, 1, 1, 1, one_pos, hδ₁, one_pos, one_pos, one_pos, one_pos, one_pos, one_pos, one_pos, one_pos⟩
      κ₁ := κ₁
      one_le_κ₁ := hκ₁ }
  refine ⟨⟨βd, (A 1 1 le_rfl le_rfl).layer, (A 1 1 le_rfl le_rfl).block, (A 1 1 le_rfl le_rfl).mc, mw, RW, rfl, rfl⟩, rfl, rfl, rfl,
    rfl, (min_le_right _ _).trans (min_le_left _ _), rfl, fun Br κ hBr hκ => ⟨A Br _ hBr hκ, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

/-- **The torus setting with the trivial data exists** for every large power `M` of `L` and all `n < k`. -/
theorem exists_torus_setting {G : GaugeGroup N} {hG : G.LieInput} (R₀ : SeqDom) (h49 : 49 ≤ R₀.L) {P₀ : DerivedConstants hG R₀.L}
    {ν : SettingNumbers} {aV0 aV1 B₃ εBF : ℝ} (haV1 : 0 ≤ aV1) (hεBF : 0 ≤ εBF) (hData : StepDataExist hG R₀.L aV0 aV1 B₃ εBF)
    {κ Br : ℝ} {A : PairSettingNumbers P₀} (a1 : A.βd = ν.βd) (a2 : A.Br = Br) (a3 : A.layer = ν.layer) (a4 : A.block = ν.block)
    (a5 : A.mc = ν.mc) (a6 : A.κ₁ = 2 ^ (10 : ℕ) * κ) :
    ∃ m₀ : ℕ, ∀ mM : ℕ, m₀ ≤ mM → ∀ (mm cloc : ℝ), 0 < mm → 0 ≤ cloc → ∀ k n : ℕ, n < k →
      ∃ 𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM, 𝒢.IsTorus ∧ 𝒢.Q.Br = Br ∧ 𝒢.D.V = 1 ∧ 𝒢.D.ε₁ = 0 ∧
        𝒢.D.U = (fun _ _ => 1) := by
  have hL1 : 1 < R₀.L := by omega
  have hL1' : (1 : ℝ) < R₀.L := by exact_mod_cast hL1
  obtain ⟨m, R, a, ha, HD⟩ := hData
  obtain ⟨m₁, hm₁⟩ := pow_unbounded_of_one_lt A.blockThreshold hL1
  refine ⟨max (max m₁ (m + R)) 1, fun mM hmM mm cloc hmm hcloc k n hnk => ?_⟩
  have hM₁ : m₁ ≤ mM := (le_max_left _ _).trans ((le_max_left _ _).trans hmM)
  have hM₂ : m + R ≤ mM := (le_max_right _ _).trans ((le_max_left _ _).trans hmM)
  have hM₃ : 1 ≤ mM := (le_max_right _ _).trans hmM
  let S : SeqDom := torusSeq R₀ k (mM + 1) mM 27 (n + 1) (by omega) (by omega) (by omega) hnk
  have hthr : A.blockThreshold ≤ S.L ^ S.mM := hm₁.le.trans (Nat.pow_le_pow_right R₀.Lpos hM₁)
  have hΩ : ∀ i ≤ n + 1, S.Ω i = univ := fun i hi => ite_eq_left hi
  have hwide : 10 * S.L ^ S.mM < S.L ^ S.mT := by
    show 10 * R₀.L ^ mM < R₀.L ^ (mM + 1)
    rw [pow_succ, mul_comm]
    exact Nat.mul_lt_mul_of_pos_left (by omega) (pow_pos R₀.Lpos _)
  have hmc : S.L ^ ν.mc ≤ S.L ^ S.mM := by
    rw [← a5]; exact Nat.pow_le_pow_right R₀.Lpos (A.mc_lt_of_blockThreshold_le hthr).le
  -- the data
  obtain ⟨D₀, hDV₀, hDε₀⟩ := HD S rfl ((Nat.le_add_right _ _).trans hM₂)
    (by
      show R ≤ 27 * R₀.L ^ (mM - m)
      have h := (Nat.lt_pow_self (n := mM - m) hL1).le
      omega) hwide
    (by
      show 2 * R₀.L ≤ 27 * R₀.L ^ mM
      have h := Nat.pow_le_pow_right R₀.Lpos hM₃
      rw [pow_one] at h
      omega) 1 0 (fun _ => G.carrier.one_mem) le_rfl ha.le (regularData_one S le_rfl)
  have haV0 : 0 ≤ aV0 := by
    have h := (D₀.minimal.2.1.2 0 (Nat.zero_le _)).2 0 0 (by rw [S.Ω_zero]; exact mem_univ _) (by rw [S.Ω_zero]; exact mem_univ _)
    have h1 : 0 < sp S.L S.k 0 ^ 3 := pow_pos (Lattices.sp_pos S.Lpos 0) 3
    exact (div_nonneg_iff.1 ((norm_nonneg _).trans h)).elim (fun h => h.1) fun h => absurd h.2 (not_le.2 h1)
  let D : StepData hG S aV0 aV1 B₃ εBF :=
    .ofTorus D₀.V D₀.ε₁ D₀.ε₁_nonneg D₀.ε₁_BF D₀.ε₁_small D₀.V_G D₀.regular (fun _ _ => 1)
      (by rw [hDε₀, mul_zero]; exact regular_oneC S hG 0 le_rfl) (by rw [hDV₀]; exact minimalField_one S hG haV0)
      (criticalField_one S hG) fun p j _ x _ => transportFromParent_oneC S j x
  have hDV : D.V = 1 := hDV₀
  have hDε : D.ε₁ = 0 := hDε₀
  -- the least integer `N_t`
  have hNt : {m : ℕ | ((S.L : ℝ) ^ m)⁻¹ ≤ mm}.Nonempty := by
    obtain ⟨i, hi⟩ := pow_unbounded_of_one_lt mm⁻¹ hL1'
    exact ⟨i, inv_le_of_inv_le₀ hmm hi.le⟩
  let OD : OldTermData S n :=
    { Λ := fun j => S.Ω j
      Λ_sub := fun j _ _ => ⟨S.Ω_succ j, subset_rfl⟩
      Zs := fun j => S.TL j ∩ S.Ω j
      Zs_sub := fun _ => subset_rfl
      Zs_contains := fun j => inter_subset_inter_right _ (S.Ω_succ j)
      φ := fun j x => if S.ef x ∈ S.Ω j then 1 else 0
      φ_mem := fun j x => by split_ifs <;> norm_num
      φ_out := fun j x hx => ite_eq_right hx
      φ_one := fun j x hx => ite_eq_left (S.Ω_succ j hx)
      Nt := sInf {m : ℕ | ((S.L : ℝ) ^ m)⁻¹ ≤ mm} }
  have hside : gridSide S (S.L ^ S.mM) n ≤ (R₀.L : ℝ) ^ mM := by
    show ((R₀.L ^ mM : ℕ) : ℝ) * ((R₀.L : ℝ) ^ n * ((R₀.L : ℝ) ^ k)⁻¹) ≤ _
    have h : (R₀.L : ℝ) ^ n * ((R₀.L : ℝ) ^ k)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv]
      exact div_le_one_of_le₀ (pow_le_pow_right₀ hL1'.le hnk.le) (by positivity)
    rw [Nat.cast_pow]
    exact mul_le_of_le_one_right (by positivity) h
  have hO : stepO S n = univ := hΩ _ le_rfl
  refine ⟨{ S := S, L_eq := rfl, k_eq := rfl, mM_eq := rfl
            step := ⟨hnk, fun j hj => ite_eq_right (by omega), hmc, le_rfl⟩
            torus := ?_
            wide := hwide
            Q := PairSettingNumbers.toPairSetting S A hthr
            numbers := ⟨DerivedConstants.SameNumbers.refl P₀, a1, a3, a4, a5, a6⟩
            ΩD := univ
            isWide := Or.inl rfl
            grid := fun _ _ _ _ => Or.inl rfl
            W := univ
            Wp := univ
            Wp_sub := subset_rfl
            support := WalkFamilies.isWalkSupport_univ S n ν.mw ν.RW univ
            near_one := fun _ _ _ _ => mem_univ _
            D := D
            small := by rw [hDε, mul_zero]; exact hcloc
            OD := OD
            Nt_least := ⟨Nat.sInf_mem hNt, fun i hi => Nat.sInf_le hi⟩
            Λ := univ
            bs := bStarO S n
            region := Or.inr ⟨hO.symm, rfl⟩ }, ⟨hΩ, rfl, rfl, ?_⟩, a2, hDV, hDε, rfl⟩
  · show 32 * gridSide S (S.L ^ S.mM) n ≤ 2 * (R₀.L : ℝ) ^ (mM + 1)
    have hL : (49 : ℝ) ≤ R₀.L := by exact_mod_cast h49
    have h0 : 0 ≤ (R₀.L : ℝ) ^ mM := by positivity
    calc 32 * gridSide S (S.L ^ S.mM) n ≤ 49 * (R₀.L : ℝ) ^ mM := by linarith only [hside, h0]
      _ ≤ R₀.L * (R₀.L : ℝ) ^ mM := mul_le_mul_of_nonneg_right hL h0
      _ ≤ 2 * (R₀.L : ℝ) ^ (mM + 1) := by rw [pow_succ]; linarith only [mul_nonneg h0 (Nat.cast_nonneg (α := ℝ) R₀.L)]
  · refine ⟨fun j _ hj => hΩ j (by omega), fun j _ hj => ?_, fun j _ hj x => ite_eq_left ?_⟩
    · show S.TL j ∩ S.Ω j = S.TL j
      rw [hΩ j (by omega), inter_univ]
    · rw [hΩ j (by omega)]; exact mem_univ _

/-- **The couplings of the first step**, `n = 0`: there are no old terms, and every `g > 0` is admitted. -/
def firstCouplings {G : GaugeGroup N} {hG : G.LieInput} {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L} {ν : SettingNumbers}
    {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k mM : ℕ} (ρ : RefNumbers) (𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k 0 mM)
    (α₀ α₁ : ℝ) {E₀ : ℝ} (hE : 0 ≤ E₀) (g : ℝ) (hg : 0 < g) : StepCouplings ρ 𝒢 α₀ α₁ E₀ where
  g := g
  g_pos := hg
  T := fun j =>
    RegularTerms.toOldFamily
    { E := fun _ _ _ => 0
      holo := (zeroTerms 𝒢.Q j α₀ α₁).holo
      gauge_inv := fun _ _ _ _ _ _ _ _ => rfl
      bound := fun _ _ _ _ _ _ => by rw [norm_zero]; positivity
      sum_covariant := fun _ => ⟨1, one_pos, fun _ _ _ _ _ _ _ _ => rfl⟩
      grid_covariant := fun _ _ _ _ _ _ _ _ _ _ => rfl
      perm_covariant := fun _ _ _ _ _ _ _ _ _ _ _ => rfl
      interior_local := fun _ _ _ _ _ _ _ _ _ _ => rfl }
  β := fun _ => 0
  ℓr := 32 * gridSide 𝒢.S (𝒢.S.L ^ 𝒢.S.mM) 0
  ℓr_ge := le_rfl
  ref := fun j h1 h0 => absurd h0 (by omega)

/-- The families `0` of the first step are given on the whole spaces, as `small_field_step` asks. -/
theorem firstCouplings_isFull {G : GaugeGroup N} {hG : G.LieInput} {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L} {ν : SettingNumbers}
    {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k mM : ℕ} (ρ : RefNumbers) (𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k 0 mM)
    (α₀ α₁ : ℝ) {E₀ : ℝ} (hE : 0 ≤ E₀) (g : ℝ) (hg : 0 < g) (j : ℕ) : ((firstCouplings ρ 𝒢 α₀ α₁ hE g hg).T j).IsFull :=
  RegularTerms.isFull _

/-- **The condition `e^{-(ε^f/g)²/C₁₁} ≤ ε^f` holds for all small `g`.** -/
theorem coupling_threshold {εf C : ℝ} (hε : 0 < εf) (hC : 0 < C) :
    ∃ g₀ : ℝ, 0 < g₀ ∧ ∀ g : ℝ, 0 < g → g ≤ g₀ → Real.exp (-(εf / g) ^ (2 : ℕ) / C) ≤ εf := by
  refine ⟨εf ^ (2 : ℕ) / (C + εf), by positivity, fun g hg hgle => ?_⟩
  -- `x = ε/g ≥ 1 + C/ε`, thus `x² ≥ C/ε`, and `e^{-t} ≤ 1/t`
  have h1 : (C + εf) / εf ≤ εf / g := by
    rw [div_le_div_iff₀ hε hg]
    have h := (le_div_iff₀ (by positivity : 0 < C + εf)).1 hgle
    linarith only [h, sq εf, mul_comm g (C + εf)]
  have h2 : (C + εf) / εf = C / εf + 1 := by rw [add_div, div_self hε.ne']
  have h3 : 0 < C / εf := div_pos hC hε
  have h4 : C / εf ≤ (εf / g) ^ (2 : ℕ) := by
    have h5 : 1 ≤ εf / g := by linarith only [h1, h2, h3]
    calc C / εf ≤ εf / g := by linarith only [h1, h2]
      _ ≤ (εf / g) ^ (2 : ℕ) := le_self_pow₀ h5 two_ne_zero
  have h6 : εf⁻¹ ≤ (εf / g) ^ (2 : ℕ) / C := by
    rw [le_div_iff₀ hC, inv_mul_eq_div]; exact h4
  rw [neg_div, Real.exp_neg]
  refine inv_le_of_inv_le₀ hε (h6.trans ?_)
  linarith only [Real.add_one_le_exp ((εf / g) ^ (2 : ℕ) / C)]

end WalkFamilies
end CoreLean

end

end
