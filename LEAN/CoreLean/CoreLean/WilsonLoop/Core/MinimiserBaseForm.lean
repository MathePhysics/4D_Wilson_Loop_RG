module

public import CoreLean.WilsonLoop.Core.LocalReferenceProof
public import CoreLean.WilsonLoop.Core.PairBase
public import CoreLean.WilsonLoop.Core.InterpolatedGauge
public import CoreLean.WilsonLoop.Core.PlainChainRecursion
public import CoreLean.WilsonLoop.Core.ComparisonModulus
public import CoreLean.WilsonLoop.Core.ComparisonAverages
public import CoreLean.WilsonLoop.Core.CellSmoothGauge
public import CoreLean.WilsonLoop.Core.LayerGain

/-!
# The form of a minimiser in the comparison gauge

Core, `lem:reference-field`(ii), `lem:root-base`. The representative with a small form
is obtained by undoing the transformation of the comparison. A further transformation
with values in the compact group acts on both configurations and on the form.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Lattices LatticePaths Transports RetainedGauge WalkLocal RetainedVariational
  AverageHolo SequenceIndex LatticeKappa

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {r : ℝ} {hr : G.IsLogRadius r}
  {hG : G.LieInput} {L : ℕ} {Kd : BackgroundFieldNumbers}

section Estimates

variable {S : Scales} {e R : ℕ} {he : e ≤ S.mT} {D : DomainSeq S e he R}
  {T : Finset (Site S.size)} {H : Form1 N S.size} {x : Site S.size} {s t : ℝ}

omit [NeZero N] in
private theorem baseFormLayer {U : GField G S.size} (hRM : 4 * S.L ≤ R * S.L ^ e)
    (hH : ∀ y, comparisonFieldSize U H (D.spacingAt y) y ≤ s)
    {y : Site S.size} (hy : dinf y x ≤ 4 * S.L ^ D.toDomSeq.sc x) :
    comparisonFieldSize U H (D.spacingAt x) y ≤ (S.L : ℝ) ^ 3 * s := by
  have hsc : D.toDomSeq.sc x ≤ D.toDomSeq.sc y + 1 := by
    by_cases hz : D.toDomSeq.sc x = 0
    · omega
    apply D.toDomSeq.sc_le_succ_of_dinf_le_mul_pow_pred
    have hp : S.L ^ D.toDomSeq.sc x = S.L * S.L ^ (D.toDomSeq.sc x - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    rw [hp, ← mul_assoc] at hy
    rw [D.toDomSeq_RM]
    exact_mod_cast hy.trans (Nat.mul_le_mul_right _ hRM)
  have h := comparisonFieldSize_mono U H (S.spacing_pos _).le (S.spacing_monotone hsc) y
  rw [Scales.spacing_succ] at h
  exact h.trans ((comparisonFieldSize_mul_le U H (S.spacing_pos _).le
    (Nat.one_le_cast.2 S.L_pos) y).trans (mul_le_mul_of_nonneg_left (hH y) (by positivity)))

/-- The interior estimate above layer one and the elementary estimate in the bottom
two layers, where a nonzero distance is at least a fraction `1/L` of the spacing. -/
private theorem baseFormIncrement [NeZero R] {U : GField G S.size} {β : ℝ}
    (hβ : 0 < β) (hβ₁ : β < 1) (hs : 0 ≤ s) (hroom : 16 * S.L ^ D.toDomSeq.sc x ≤ S.size)
    (hg : 2 ≤ D.toDomSeq.sc x →
      HasSmallGauge G (S.spacing 0) U.toConfig x (S.L ^ D.toDomSeq.sc x))
    (hH : ∀ y, dinf y x ≤ 4 * S.L ^ D.toDomSeq.sc x →
      comparisonFieldSize U H (D.spacingAt x) y ≤ s)
    {z : Site S.size} {γ : List (Bond S.size)} (hγ : IsShortest x z γ)
    (hd : d1 x z ≤ S.L ^ D.toDomSeq.sc x) :
    D.spacingAt x ^ 2 * gradIncrement U.toConfig H x z γ ≤
      (InteriorSchauder.CI β + 2 * S.L) * s *
        ((d1 x z : ℝ) / S.L ^ D.toDomSeq.sc x) ^ β := by
  have hI := InteriorSchauder.CI_nonneg hβ hβ₁
  by_cases hj : 2 ≤ D.toDomSeq.sc x
  · refine ((hg hj).sq_mul_gradIncrement_le D hroom hβ hβ₁ hH hd hγ).trans ?_
    gcongr
    exact le_add_of_nonneg_right (by positivity)
  have hL : 0 < (S.L : ℝ) := by exact_mod_cast S.L_pos
  by_cases hz : d1 x z = 0
  · rw [gradIncrement_of_d1_eq_zero hγ hz, mul_zero]
    positivity
  have hω : 1 / (S.L : ℝ) ≤ ((d1 x z : ℝ) / S.L ^ D.toDomSeq.sc x) ^ β := by
    refine le_trans ?_ (Real.self_le_rpow_of_le_one (by positivity)
      ((div_le_one (by positivity)).2 (by exact_mod_cast hd)) hβ₁.le)
    exact div_le_div₀ (by positivity) (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hz)
      (by positivity)
      ((pow_le_pow_right₀ (Nat.one_le_cast.2 S.L_pos) (by omega : D.toDomSeq.sc x ≤ 1)).trans_eq
        (pow_one _))
  have ha := D.spacingAt_pos x
  have bound (y) (hy : dinf y x ≤ 4 * S.L ^ D.toDomSeq.sc x) (i : Fin 4 × Fin 4) :
      D.spacingAt x ^ 2 * ‖gradU (S.spacing 0 : ℂ) U.toConfig H i y‖ ≤ s :=
    (sq_mul_norm_Dfw_le_comparisonFieldSize U H ha.le y i.1 i.2).trans (hH y hy)
  refine le_trans (b := 2 * s) ?_ ?_
  · rw [gradIncrement, ← le_div_iff₀' (by positivity)]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ (le_div_iff₀' (by positivity)).2 ?_
    refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (sq_nonneg _)).trans ?_
    rw [mul_add, G.opNorm_Ad (U.isGField_toConfig.hol_mem γ), two_mul]
    exact add_le_add (bound z (by rw [dinf_comm]; have := dinf_le_d1 x z; omega) i)
      (bound x (by simp) i)
  · calc
      _ = 2 * S.L * s * (1 / (S.L : ℝ)) := by field_simp
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hI) hs)
        hω (by positivity) (by positivity)

private theorem baseFormCurrent {F : SupportField G T}
    (hG : G.LieInput) (hGc : G.carrier ≤ G.complexified)
    (hRM : S.L ≤ R * S.L ^ e) (ht : 0 ≤ t) (hF : F ∈ regularFields D T hG t)
    (htN : Real.sqrt N * ((S.L : ℝ) ^ 2 * t) ≤ 1 / 512)
    (hs : s ≤ 1 / (48 * Real.sqrt N)) (hmem : ∀ μ y, H μ y ∈ G.lieC)
    (hH : ∀ y, dinf y x ≤ 4 * S.L ^ D.toDomSeq.sc x →
      comparisonFieldSize (F.extend 1) H (D.spacingAt x) y ≤ s)
    {μ : Fin 4} (hb : (μ, x) ∈ innerBondsIn T) :
    D.spacingAt x ^ 3 *
        ‖current (S.spacing 0 : ℂ) hG (expMul (S.spacing 0 : ℂ) H (F.extend 1).toConfig) μ x‖ ≤
      (S.L : ℝ) ^ 3 * t + s + 512 * N * s := by
  have ha := D.spacingAt_pos x
  have hk := Nat.one_le_pow (D.toDomSeq.sc x) S.L S.L_pos
  have hsc := D.toDomSeq.sc_le_succ_of_dinf_le_pow
    (by rw [D.toDomSeq_RM]; exact_mod_cast hRM) ((dinf_add_unit x μ).trans hk)
  let j := D.toDomSeq.sc x - 1
  have hJ := hF.2 j ((Nat.sub_le _ _).trans (D.toDomSeq.sc_le x)) (μ, x) hb
    (mem_bondsIn.2 ⟨(D.toDomSeq.mem_iff x j).2 (Nat.sub_le _ _),
      (D.toDomSeq.mem_iff (x + unit _ μ) j).2 (Nat.sub_le_iff_le_add.2 hsc)⟩)
  have hJ' : D.spacingAt x ^ 3 * ‖current (S.spacing 0 : ℂ) hG (F.extend 1).toConfig μ x‖ ≤
      (S.L : ℝ) ^ 3 * t := by
    have hsp : D.spacingAt x ≤ S.L * S.spacing j := by
      rw [← S.spacing_succ]; exact S.spacing_monotone (by unfold j; omega)
    have := S.spacing_pos j
    refine (mul_le_mul (pow_le_pow_left₀ ha.le hsp 3) hJ (norm_nonneg _)
      (by positivity)).trans_eq ?_
    rw [mul_pow]
    field_simp
  have hD : D.spacingAt x ^ 3 *
      ‖Ds2 (S.spacing 0 : ℂ) (F.extend 1).toConfig
        (D1 (S.spacing 0 : ℂ) (F.extend 1).toConfig H) μ x‖ ≤ s := by
    refine le_trans ?_ (hH x (by simp))
    unfold comparisonFieldSize
    refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (fun i ↦ Ds2 (S.spacing 0 : ℂ)
      (F.extend 1).toConfig (D1 (S.spacing 0 : ℂ) (F.extend 1).toConfig H) i x) μ) (by positivity)
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hrem := pow_mul_norm_currentRemainder_expMul_le (A := 0) (c := H) (τ := 0)
    (a := D.spacingAt x) hG hGc (F.extend 1).isGField_toConfig (S.spacing_monotone (Nat.zero_le _))
    (fun _ _ ↦ (G.lieCSubmodule hG).zero_mem) (fun _ _ ↦ hmem _ _) hb
    (fun _ _ _ _ ↦ unitNorm_zero.le) (fun ν _ y hy ↦
      (unitNorm_le_comparisonFieldSize _ _ ha.le y).trans (hH y (by
        rcases mem_insert.1 hy with rfl | hy
        · simp
        rw [mem_singleton.1 hy, dinf_comm]
        exact (dinf_le_d1 _ _).trans ((WalkLocal.d1_sub_unit_le x ν).trans (by omega)))))
    (fun ν hν y hy ↦ D.plaqDev_extend_le_of_mem_plaqCorners hG ht hF 1
      (S.L_pos.trans_le hRM) hν ((mem_insert.1 hy).elim
        (fun e ↦ e ▸ (mem_innerBondsIn.1 hb ν hν).1)
        fun e ↦ (mem_singleton.1 e) ▸ (mem_innerBondsIn.1 hb ν hν).2)
      (by rcases mem_insert.1 hy with rfl | hy
          · simp [plaqCorners]
          rw [mem_singleton.1 hy]; simp [plaqCorners]))
    htN (by norm_num) (by rw [mul_zero, add_zero, le_div_iff₀ (by positivity)]
                          linarith only [htN]) hs
  rw [expMul_zero_left] at hrem
  rw [current_expMul]
  simp only [Pi.add_apply]
  refine (mul_le_mul_of_nonneg_left norm_add₃_le (pow_pos ha 3).le).trans ?_
  rw [mul_add, mul_add]
  exact add_le_add (add_le_add hJ' hD) hrem

/-- Restrict the comparison form to smaller units and spacings, as in the proof of
`lem:reference-field`(ii). The current and the increment use different powers of the two
spacings. -/
theorem isBaseRep_of_comparisonFieldSize [NeZero R] {F : SupportField G T}
    (hG : G.LieInput) (hGc : G.carrier ≤ G.complexified)
    (hRM : S.L ≤ R * S.L ^ e) (ht : 0 ≤ t) (hF : F ∈ regularFields D T hG t)
    (htN : Real.sqrt N * ((S.L : ℝ) ^ 2 * t) ≤ 1 / 512)
    (hs₀ : 0 ≤ s) (hs : s ≤ 1 / (48 * Real.sqrt N)) (hmem : ∀ μ y, H μ y ∈ G.lieC)
    {f f' R₀ R' : ℕ} {hf : f ≤ S.mT} {hf' : f' ≤ S.mT}
    {𝔖 : LocalisedSetting hf R₀ hf' R'} (hX : 𝔖.X ⊆ T)
    (hsc : ∀ x ∈ 𝔖.Y, 𝔖.D.toDomSeq.sc x ≤ D.toDomSeq.sc x)
    (hroom : ∀ x ∈ 𝔖.Y, 16 * S.L ^ D.toDomSeq.sc x ≤ S.size)
    (hg : ∀ x ∈ 𝔖.Y, 2 ≤ D.toDomSeq.sc x →
      HasSmallGauge G (S.spacing 0) (F.extend 1).toConfig x (S.L ^ D.toDomSeq.sc x))
    (hH : ∀ x ∈ 𝔖.Y, ∀ y, dinf y x ≤ 4 * S.L ^ D.toDomSeq.sc x →
      comparisonFieldSize (F.extend 1) H (D.spacingAt x) y ≤ s)
    {βd τ : ℝ} (hβ : 0 < (1 + βd) / 2) (hβ₁ : (1 + βd) / 2 < 1)
    (hJ : (S.L : ℝ) ^ 3 * t + s + 512 * N * s ≤ τ)
    (hI : (InteriorSchauder.CI ((1 + βd) / 2) + 2 * S.L) * s ≤ τ) :
    IsBaseRep 𝔖 hG βd τ (F.extend 1).toConfig H
      (expMul (S.spacing 0 : ℂ) H (F.extend 1).toConfig) := by
  have hle : s ≤ τ := (le_add_of_nonneg_left (by positivity)).trans
    ((le_add_of_nonneg_right (by positivity)).trans hJ)
  have hτ := hs₀.trans hle
  have ha (x) (hx : x ∈ 𝔖.Y) : 𝔖.D.spacingAt x ≤ D.spacingAt x :=
    S.spacing_monotone (hsc x hx)
  refine ⟨.refl _ _, fun b _ ↦ hmem _ _, fun x hx ↦ ?_, fun x hx ↦ ?_,
    fun x hx z _ γ hγ hd ↦ ?_⟩
  · exact (unitNorm_le_comparisonFieldSize _ _ (𝔖.D.spacingAt_pos x).le x).trans
      ((comparisonFieldSize_mono _ _ (𝔖.D.spacingAt_pos x).le (ha x hx) x).trans
        ((hH x hx x (by simp)).trans hle))
  · have hp := 𝔖.D'.spacingAt_pos x
    rw [← le_div_iff₀' (by positivity)]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun μ ↦ (le_div_iff₀' (by positivity)).2 ?_
    have hb := innerBondsIn_mono ((𝔖.unitCube_subset x hx).trans hX)
      (DomainSeq.mem_innerBondsIn_unitCube μ)
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.le
      ((𝔖.spacingAt_le x).trans (ha x hx)) 3) (norm_nonneg _)).trans
      ((baseFormCurrent hG hGc hRM ht hF htN hs hmem (hH x hx) hb).trans hJ)
  · have hab := (𝔖.spacingAt_le x).trans (ha x hx)
    have hidx := (𝔖.sc_le x).trans (hsc x hx)
    have hi := baseFormIncrement hβ hβ₁ hs₀ (hroom x hx) (hg x hx) (hH x hx) hγ
      (hd.trans (Nat.pow_le_pow_right S.L_pos hidx))
    have hm := mul_le_mul (ha x hx) hab (𝔖.D'.spacingAt_pos x).le (D.spacingAt_pos x).le
    rw [← sq] at hm
    refine ((mul_le_mul_of_nonneg_right hm gradIncrement_nonneg).trans hi).trans ?_
    have hL : 1 ≤ (S.L : ℝ) := Nat.one_le_cast.2 S.L_pos
    gcongr

end Estimates

variable [CompactSpace G.carrier] [ConnectedSpace G.carrier] {K : MinimiserConstants G r L}

/-- Only sites above the first layer require an interior gauge. The preceding
domain already lies in the support there. -/
private theorem baseFormGauge (hG : G.LieInput) (hL : 28 ≤ L) :
    ∃ c ϱ : ℝ, 0 < c ∧ ∀ {S : Scales}, S.L = L →
      ∀ {e R : ℕ} {he : e ≤ S.mT} [NeZero R] (D : DomainSeq S e he R),
        ϱ ≤ ((R * S.L ^ e : ℕ) : ℝ) → ∀ {T : Finset (Site S.size)}, D.Ω 1 ⊆ T →
        ∀ {F : SupportField G T} {t : ℝ}, 0 ≤ t → t ≤ c → F ∈ regularFields D T hG t →
        ∀ x : Site S.size, let j := D.toDomSeq.sc x
        2 ≤ j → 16 * S.L ^ j ≤ S.size →
          HasSmallGauge G (S.spacing 0) (F.extend 1).toConfig x (S.L ^ j) := by
  by_cases ho : Odd L
  swap
  · exact ⟨1, 1, one_pos, fun {S} h ↦ absurd (h ▸ S.odd_L) ho⟩
  obtain ⟨m₀, hbox⟩ := retained_landau_box_at_least (SeqDom.torus L ho (by omega)) G hG
    G.isClosed_mats G.isConnected_carrier
  let m := m₀ + 1
  have hM : 28 ≤ L ^ m := hL.trans (Nat.le_self_pow (Nat.succ_ne_zero _) _)
  obtain ⟨c₁, B, hc₁, hB, H⟩ := localReferenceGauge hG (by omega : 3 ≤ L) ho (m := m)
    (R₁ := 21 * L) ((show 2 ≤ L ^ m by omega).trans
      (Nat.le_mul_of_pos_left _ (by omega))) (hbox m _ (Nat.le_succ _) le_rfl)
  have h₀ : (0 : ℝ) < L := by exact_mod_cast ho.pos
  have hcut : 0 < retainedVectorSchauderGaugeCutoff N := by
    have : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
    unfold retainedVectorSchauderGaugeCutoff
    positivity
  let d := 3 * L ^ m
  have hd₀ : (0 : ℝ) < d := by unfold d; positivity
  refine ⟨min c₁ (retainedVectorSchauderGaugeCutoff N / (3 * (B + 1))) /
    (d * (L : ℝ) ^ 3), (((21 * L + 3) * L ^ m * L : ℕ) : ℝ), by positivity, ?_⟩
  intro S hSL e R he _ D hϱ T hT F t ht htc hF x j hj hroom
  subst hSL
  have hr : (21 * S.L + 3) * S.L ^ m * S.L ≤ R * S.L ^ e := by exact_mod_cast hϱ
  have hsmall := (le_div_iff₀' (by positivity)).1 htc
  rw [mul_assoc] at hsmall
  let ρ := 4 * S.L ^ j
  let x₀ : Site S.size := fun μ ↦ x μ - (ρ : ZMod S.size)
  have hk := pow_pos S.L_pos j
  have hw : 28 * S.L ^ j ≤ S.L ^ (m + j) := by
    rw [pow_add]; exact Nat.mul_le_mul_right _ hM
  have hd : 2 * ρ + 1 + 2 * S.L ^ (m + j) ≤ d * S.L ^ j := by
    unfold d ρ
    rw [mul_assoc 3, ← pow_add]
    omega
  obtain ⟨k, u, A, hk₀, hkb, hg⟩ := H rfl D ht hF (D.toDomSeq.sc_le x)
    (Nat.succ_pos _) hd (hsmall.trans (min_le_left _ _)) (z₀ := fun i ↦ (x₀ i).val) (by
      intro z hz y hy
      have hdist : dinf (ofs 0 z) x ≤ ρ :=
        dinf_le_of_mem_box_sub (ofs_mem_box (x₀ := x₀) (q := 2 * ρ + 1) hz)
      have hnear : dinf y x ≤ (21 * S.L + 3) * S.L ^ (m + j) := by
        rw [add_mul] at hy ⊢
        change dinf y (ofs 0 z) ≤ 21 * S.L * S.L ^ (m + j) + 2 * S.L ^ (m + j) at hy
        have := dinf_triangle y (ofs 0 z) x
        unfold ρ at hdist
        omega
      have hy' : y ∈ D.Ω (j - 1) := by
        have hle : j ≤ S.k := D.toDomSeq.sc_le x
        by_contra hn
        have hx : x ∈ D.Ω (j - 1 + 1) := by
          rw [Nat.sub_add_cancel (by omega)]; exact D.toDomSeq.mem_sc x
        have hsep := D.sep (j - 1) (by omega) (by omega) y (mem_compl.2 hn) x hx
        have hwidth := Nat.mul_le_mul_right (S.L ^ (j - 1)) hr
        rw [pow_add, ← mul_assoc, show S.L ^ j = S.L * S.L ^ (j - 1) by
          rw [← pow_succ', Nat.sub_add_cancel (by omega)], ← mul_assoc] at hnear
        omega
      exact mem_inter.2 ⟨hT (D.Ω_anti (by omega : 1 ≤ j - 1) hy'), hy'⟩)
  have hlim : 3 * k ≤ retainedVectorSchauderGaugeCutoff N := by
    have h := (le_div_iff₀' (by positivity)).1 (hsmall.trans (min_le_right _ _))
    rw [mul_assoc B] at hkb
    refine (mul_le_mul_of_nonneg_left hkb (by norm_num : (0 : ℝ) ≤ 3)).trans ?_
    rw [← mul_assoc]
    exact le_trans (by gcongr; linarith only [hB]) h
  obtain ⟨v, P, a, b, c, habc, hP, hgrad, -⟩ :=
    (hg.unitGaugeOfCover hk₀ (by unfold ρ; omega)).mono hlim
  have hin {y : Site S.size} (hy : dinf y x ≤ 4 * S.L ^ j) :
      y ∈ Cubes.box x₀ fun _ ↦ 2 * ρ + 1 := siteBox_subset_box x ρ (mem_siteBox.2 hy)
  have ha := a.coe_nonneg
  have hb := b.coe_nonneg
  have hc := c.coe_nonneg
  refine ⟨fun y ↦ v y, P, fun y ↦ (v y).2, fun μ y hy hy' ↦ ?_, fun μ ν y hy h₁ h₂ h₃ ↦ ?_⟩
  · obtain ⟨hmem, heq, hnorm⟩ := hP (μ, y) (mem_bondsIn.2 ⟨hin hy, hin hy'⟩)
    rw [Nat.cast_pow, ← Scales.spacing_eq_pow_mul, smul_smul]
    exact ⟨GaugeGroup.lie_subset_lieC hmem, hnorm.trans (by linarith only [habc, hb, hc]), heq⟩
  · rw [Nat.cast_pow, ← Scales.spacing_eq_pow_mul]
    exact (hgrad y ν μ (plaqCorners_subset_iff.2 ⟨hin hy, hin h₂, hin h₁, hin h₃⟩)).trans
      (by linarith only [habc, ha, hc])

/-- The form of the first representative (Core, `lem:reference-field`(ii), `lem:root-base`).
The gauge `w` is removed before estimating the form.
The same form works for all settings with units at most those of the minimiser. -/
private theorem HasSupportMovedMinimiser.exists_isBaseRep_of_centred_small
    (hS : HasSupportMovedMinimiser K hr hG Kd) (hK : K.IsMinimalOrbit hr hG)
    (hL : 28 ≤ L) {βd : ℝ} (hβ : 0 < βd) (hβ₁ : βd < 1) :
    ∃ c C ϱ : ℝ, 0 < c ∧ 1 ≤ C ∧
    ∀ {S : Scales} {e R : ℕ} {he : e ≤ S.mT} [NeZero R] {D : DomainSeq S e he R},
      2 ≤ S.mT → K.Fits D → ϱ ≤ ((R * S.L ^ e : ℕ) : ℝ) →
      L * K.R₂ * K.M₁ ≤ S.L ^ e → 27 ≤ R →
    ∀ {heM₁ : K.eM₁ ≤ S.mT + S.k} (T : D.Support K.eM₁ heM₁ K.R₂)
      {ε η : ℝ}, 0 ≤ ε → ε ≤ c → 0 ≤ η → 9 * η ≤ ε →
    ∀ {Z : MinimiserCentre G S} {V : ComplexData N S},
      IsRegularData hr D T.sites Z.data ε →
      D.IsCentreAt hr hG T.sites K.a₀v K.a₁v Kd ε Z.data Z →
      (∀ i (hi : i ≤ S.k), G.IsMoveOn (D.layerBonds i hi ∩ S.bondsWithin i hi T.sites)
        (Z.data.toComplex i) η (V i)) →
    ∃ (H : Form1 N S.size) (w : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ),
      (∀ x, w x ∈ G.complexified ∧ ‖(w x : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ C * η) ∧
      ∀ {f f' R₀ R' : ℕ} {hf : f ≤ S.mT} {hf' : f' ≤ S.mT}
        (𝔖 : LocalisedSetting hf R₀ hf' R'), 𝔖.X ⊆ T.sites →
        (∀ x ∈ 𝔖.Y, 𝔖.D.toDomSeq.sc x ≤ D.toDomSeq.sc x) →
        IsBaseRep 𝔖 hG βd (C * (ε + η)) Z.field.toConfig H
          ((D.centredMinimiser hG T.sites Z V).gauge fun x ↦ (w x)⁻¹) := by
  obtain ⟨δ, C₀, C₁, C₂, c₁, ϱ₁, hδ, -, hC₁, hC₂, hc₁, hmap⟩ :=
    hK.exists_relative_centredMinimiser hS
  obtain ⟨c₂, ϱ₂, hc₂, hgauge⟩ := baseFormGauge (G := G) hG hL
  have hb : 0 < (1 + βd) / 2 := by linarith
  have hb' : (1 + βd) / 2 < 1 := by linarith
  have hI := InteriorSchauder.CI_nonneg hb hb'
  have hB := K.B₃_pos
  have hL₀ : 0 < (L : ℝ) := by exact_mod_cast K.L_pos
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  let q := 8 * C₁ * summationC1 L (1 / 2) (δ / 2)
  let p := (L : ℝ) ^ 3 * q
  have hq : 0 ≤ q := by
    have := summationC1_nonneg L (1 / 2) (δ / 2)
    unfold q
    positivity
  have hp : 0 ≤ p := by unfold p; positivity
  let C := max (max 1 (C₂ * q)) (max ((L : ℝ) ^ 3 * K.B₃ + p + 512 * N * p)
    ((InteriorSchauder.CI ((1 + βd) / 2) + 2 * L) * p))
  have hC : 1 ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have ha := K.a₁v_pos
  refine ⟨min (min c₁ K.a₁v) (min (min (1 / 4) (c₂ / K.B₃))
    (min ((1 / 512) / (Real.sqrt N * (L : ℝ) ^ 2 * K.B₃))
      ((1 / (48 * Real.sqrt N)) / (p + 1)))), C,
    max (max ϱ₁ ϱ₂) (summationR1 L (1 / 2) (δ / 2)), by positivity, hC, ?_⟩
  intro S e R he _ D hmT hD hϱ hM hR heM₁ T ε η hε hεc hη hηε Z V hreg hZ hV
  simp only [le_min_iff] at hεc
  obtain ⟨⟨hε₁, hεa⟩, ⟨hε₀, hε₂⟩, htN, hps⟩ := hεc
  simp only [max_le_iff] at hϱ
  obtain ⟨⟨hϱ₁, hϱ₂⟩, hr₁⟩ := hϱ
  have hη₁ : η ≤ ε := by linarith only [hη, hηε]
  have hη₀ := hη₁.trans hε₀
  have hη' : η ≤ ε / 9 := by linarith only [hηε]
  have hsmall : p * η ≤ 1 / (48 * Real.sqrt N) :=
    (mul_le_mul (le_add_of_nonneg_right zero_le_one) hη₁ hη
      (add_nonneg hp zero_le_one)).trans ((le_div_iff₀' (by positivity)).1 hps)
  have ht : Real.sqrt N * ((S.L : ℝ) ^ 2 * (K.B₃ * ε)) ≤ 1 / 512 := by
    rw [hD.L_eq, ← mul_assoc, ← mul_assoc]
    exact (le_div_iff₀' (by positivity)).1 htN
  have hF := (hK.minimiserHyp hD T).toMinimiserUniquenessHyp.axialMinimiser_mem_regularFields
    (TransportRule.mean S hr hG) hε hεa hreg
  obtain ⟨H, w, hm, -⟩ := hmap hmT hD hϱ₁ hM hR T hε hε₁ hreg hZ
  let b := D.centredRows T.sites Z V
  have hbr := DomainSeq.centredRows_mem_rowPolydiscC hG hη
    (by linarith only [hη₀, Real.log_two_gt_d9]) hV
  have hmove := hm.isMove b ⟨hbr.1, hbr.2.trans hη'⟩
  have hRM : S.L ≤ R * S.L ^ e := by have := hD.four_mul_L_le; omega
  have hr₁' : summationR1 S.L (1 / 2) (δ / 2) ≤ ((R * S.L ^ e : ℕ) : ℝ) := by
    simpa only [hD.L_eq] using hr₁
  have hgrow (x) : D.RowGrowthLE b (δ / 2) η (SmallFieldBlocks.bc D.toDomSeq x) :=
    fun c ↦ ((norm_le_pi_norm b c).trans hbr.2).trans (le_mul_of_one_le_right hη
      (Real.one_le_exp (mul_nonneg (by positivity) (D.siteDist_nonneg _ _))))
  have hsize (x) := hmove.size_le_of_rowGrowthLE hδ hC₁ hRM hr₁' hη (hgrow x)
  refine ⟨H b, w b, fun x ↦ ⟨hmove.gauge_mem_complexified x, ?_⟩, ?_⟩
  · have h := hmove.norm_gauge_sub_one_le_of_rowGrowthLE hδ hC₁ hC₂ hRM hr₁' hη (hgrow x)
    rw [hD.L_eq, ← mul_assoc C₂] at h
    exact h.trans (mul_le_mul_of_nonneg_right
      ((le_max_right 1 (C₂ * q)).trans (le_max_left _ _)) hη)
  intro f f' R₀ R' hf hf' 𝔖 hX hsc
  have hroom (x) : 16 * S.L ^ D.toDomSeq.sc x ≤ S.size := by
    have hl : 8 ≤ S.L := by rw [hD.L_eq]; omega
    have h₁ : 8 ≤ S.L ^ S.mT := hl.trans (Nat.le_self_pow (by omega) _)
    calc
      _ ≤ 2 * S.L ^ S.mT * S.L ^ S.k :=
        Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right S.L_pos (D.toDomSeq.sc_le x))
      _ = S.size := by rw [mul_assoc, ← pow_add]; rfl
  have hτ := mul_nonneg hB.le hε
  have hloc := hgauge hD.L_eq D hϱ₂ T.Ω_one_subset hτ ((le_div_iff₀' hB).1 hε₂) hF
  have hJ : (S.L : ℝ) ^ 3 * (K.B₃ * ε) + p * η + 512 * N * (p * η) ≤ C * (ε + η) := by
    rw [hD.L_eq, ← mul_assoc, ← mul_assoc (512 * (N : ℝ))]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (show (L : ℝ) ^ 3 * K.B₃ + p + 512 * N * p ≤ C from
        (le_max_left _ _).trans (le_max_right _ _)) (add_nonneg hε hη))
    rw [add_mul, add_mul]
    gcongr <;> linarith only [hε, hη]
  have hinc : (InteriorSchauder.CI ((1 + βd) / 2) + 2 * S.L) * (p * η) ≤ C * (ε + η) := by
    rw [hD.L_eq, ← mul_assoc]
    exact mul_le_mul ((le_max_right _ _).trans (le_max_right _ _))
      (le_add_of_nonneg_left hε) hη (zero_le_one.trans hC)
  have hbase := isBaseRep_of_comparisonFieldSize hG (fun _ h ↦ G.carrier_le_complexified h)
    hRM hτ hF ht (mul_nonneg hp hη) hsmall hmove.mem_lieC hX hsc
    (fun x _ ↦ hroom x) (fun x _ hx ↦ hloc x hx (hroom x))
    (fun x _ y hy ↦ (baseFormLayer hD.four_mul_L_le hsize hy).trans_eq
      (by rw [hD.L_eq]; unfold p q; ring)) hb hb' hJ hinc
  refine hbase.congr ?_ ?_
  · rw [← hZ.restrict_field]
    exact (SupportField.eqOnBondsIn_toConfig_extend_restrict T.sites Z.field 1).mono hX
  · rw [DomainSeq.centredMinimiser_eq_rows_of_move hG hη hη₀ hV]
    intro a ha
    rw [Config.gauge, hmove.eq_gauge_moveC a (bondsIn_mono hX ha)]
    simp only [Config.gauge, expMul, moveC, Pi.smul_apply, mul_smul]
    group

/-- The form on the full polydisc of the first representative
(Core, `lem:reference-field`(ii), `lem:root-base`).
Enlarge the radius of the centre to use the comparison theorem, then use
`DomainSeq.centredMinimiser_eq_of_radius`. The gauge `w` is removed before estimating the form.
The same form works for all settings with units at most those of the minimiser. -/
theorem HasSupportMovedMinimiser.exists_isBaseRep_of_centred
    (hS : HasSupportMovedMinimiser K hr hG Kd) (hK : K.IsMinimalOrbit hr hG)
    (hL : 28 ≤ L) {βd : ℝ} (hβ : 0 < βd) (hβ₁ : βd < 1) :
    ∃ c C ϱ : ℝ, 0 < c ∧ 1 ≤ C ∧
    ∀ {S : Scales} {e R : ℕ} {he : e ≤ S.mT} [NeZero R] {D : DomainSeq S e he R},
      2 ≤ S.mT → K.Fits D → ϱ ≤ ((R * S.L ^ e : ℕ) : ℝ) →
      L * K.R₂ * K.M₁ ≤ S.L ^ e → 27 ≤ R →
    ∀ {heM₁ : K.eM₁ ≤ S.mT + S.k} (T : D.Support K.eM₁ heM₁ K.R₂)
      {ε η : ℝ}, 0 ≤ ε → ε ≤ c → 0 ≤ η → η ≤ Kd.Cd * ε →
    ∀ {Z : MinimiserCentre G S} {V : ComplexData N S},
      IsRegularData hr D T.sites Z.data ε →
      D.IsCentreAt hr hG T.sites K.a₀v K.a₁v Kd ε Z.data Z →
      (∀ i (hi : i ≤ S.k), G.IsMoveOn (D.layerBonds i hi ∩ S.bondsWithin i hi T.sites)
        (Z.data.toComplex i) η (V i)) →
    ∃ (H : Form1 N S.size) (w : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ),
      (∀ x, w x ∈ G.complexified ∧ ‖(w x : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ C * η) ∧
      ∀ {f f' R₀ R' : ℕ} {hf : f ≤ S.mT} {hf' : f' ≤ S.mT}
        (𝔖 : LocalisedSetting hf R₀ hf' R'), 𝔖.X ⊆ T.sites →
        (∀ x ∈ 𝔖.Y, 𝔖.D.toDomSeq.sc x ≤ D.toDomSeq.sc x) →
        IsBaseRep 𝔖 hG βd (C * (ε + η)) Z.field.toConfig H
          ((D.centredMinimiser hG T.sites Z V).gauge fun x ↦ (w x)⁻¹) := by
  obtain ⟨c₁, C, ϱ₁, hc₁, hC, H⟩ := hS.exists_isBaseRep_of_centred_small hK hL hβ hβ₁
  obtain ⟨c₂, C₂, ϱ₂, hc₂, -, H₂⟩ := hS.exists_isMinimiserPolydisc hK
  have hd := Kd.one_le_Cd
  have hd₀ := one_pos.trans_le hd
  have hC₀ := one_pos.trans_le hC
  refine ⟨min c₁ c₂ / (1 + 9 * Kd.Cd), 10 * C, max ϱ₁ ϱ₂, by positivity,
    by linarith only [hC], ?_⟩
  intro S e R he _ D hmT hD hϱ hM hR heM₁ T ε η hε hεc hη hηε Z V hreg hZ hV
  have hle : ε ≤ ε + 9 * η := le_add_of_nonneg_right (by positivity)
  have hsmall : ε + 9 * η ≤ min c₁ c₂ := by
    rw [le_div_iff₀' (by positivity)] at hεc
    linarith only [hεc, hηε]
  have hε₂ := hsmall.trans (min_le_right _ _)
  have hϱ₂ := (le_max_right _ _).trans hϱ
  let Z' : MinimiserCentre G S := ⟨Z.data, Z.field, Kd.Cd * (ε + 9 * η), Kd.B₆⟩
  have hZ' : D.IsCentreAt hr hG T.sites K.a₀v K.a₁v Kd (ε + 9 * η) Z.data Z' :=
    ⟨rfl, hZ.restrict_field, rfl, rfl⟩
  have hdef := (H₂ hmT hD hϱ₂ hM hR T hε (hle.trans hε₂) hreg hZ hη hηε).defined hV
  have hdef' := (H₂ hmT hD hϱ₂ hM hR T (hε.trans hle) hε₂ (hreg.mono hle) hZ' hη
    (hηε.trans (mul_le_mul_of_nonneg_left hle hd₀.le))).defined (V := V) hV
  have heq := DomainSeq.centredMinimiser_eq_of_radius (Z := Z) (Z' := Z') rfl rfl hdef hdef'
  obtain ⟨A, w, hw, hbase⟩ := H hmT hD ((le_max_left _ _).trans hϱ) hM hR T
    (hε.trans hle) (hsmall.trans (min_le_left _ _)) hη (le_add_of_nonneg_left hε)
    (Z := Z') (V := V) (hreg.mono hle) hZ' hV
  refine ⟨A, w, fun x ↦ ⟨(hw x).1, (hw x).2.trans
    (mul_le_mul_of_nonneg_right (by linarith only [hC]) hη)⟩, ?_⟩
  intro f f' R₀ R' hf hf' 𝔖 hX hsc
  rw [heq]
  exact (hbase 𝔖 hX hsc).mono (by linarith only [mul_nonneg hC₀.le hε])

/-- For a general base in `def:evaluation-pairs` the comparison gives the representative
of `lem:root-base` up to a small transformation. The definition bounds the transformation
itself and places no bounds on its differences. -/
theorem HasSupportMovedMinimiser.exists_isBaseRep_up_to_gauge
    (hS : HasSupportMovedMinimiser K hr hG Kd) (hK : K.IsMinimalOrbit hr hG)
    (hL : 28 ≤ L) {βd : ℝ} (hβ : 0 < βd) (hβ₁ : βd < 1) :
    ∃ c C ϱ : ℝ, 0 < c ∧ 1 ≤ C ∧ ∀ {S : Scales}, 2 ≤ S.mT →
    ∀ {ε η : ℝ}, 0 ≤ ε → ε ≤ c → 0 ≤ η → η ≤ Kd.Cd * ε →
    ∀ {j : ℕ} {Λ : ℕ → Finset (Site S.size)} {X : Finset (Site S.size)}
      {U W : Config N S.size}, K.IsMinimiserBase hr hG Kd S ϱ ε η j Λ X U W →
    ∀ {f f' R₀ R' : ℕ} {hf : f ≤ S.mT} {hf' : f' ≤ S.mT}
      (𝔖 : LocalisedSetting hf R₀ hf' R'), 𝔖.X ⊆ X →
      (∀ x ∈ 𝔖.Y, 𝔖.D.toDomSeq.sc x ≤ j ∧ x ∈ Λ (𝔖.D.toDomSeq.sc x)) →
      ∃ (A : Form1 N S.size) (W₀ : Config N S.size)
        (v : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ),
        IsBaseRep 𝔖 hG βd (C * (ε + η)) U A W₀ ∧
        EqOnBondsIn 𝔖.X W (W₀.gauge v) ∧
        ∀ x, v x ∈ G.complexified ∧ ‖(v x : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ C * η := by
  obtain ⟨c, C, ϱ, hc, hC, H⟩ := hS.exists_isBaseRep_of_centred hK hL hβ hβ₁
  have hC₀ : 0 < C := one_pos.trans_le hC
  have hd := one_pos.trans_le Kd.one_le_Cd
  refine ⟨min c ((1 / C) / Kd.Cd), 8 + 2 * C, ϱ, by positivity, by linarith only [hC], ?_⟩
  intro S hmT ε η hε hεc hη hηε j Λ X U W h f f' R₀ R' hf hf' 𝔖 hX hΛ
  obtain ⟨e, he, R, hR, D, heM₁, T, Z, V, g, u, ⟨hD, hR', hM, hϱ⟩, hΩ, hT, hreg, hZ,
    hV, hg, hU, hW⟩ := h
  obtain ⟨H₀, w, hw, hbase⟩ := H hmT hD hϱ hM hR' T hε (hεc.trans (min_le_left _ _))
    hη hηε hreg hZ hV
  have hb := hbase 𝔖 (hX.trans hT) fun x hx ↦ (D.toDomSeq.mem_iff x _).1
    (hΩ _ (hΛ x hx).1 (hΛ x hx).2)
  let q := fun x ↦ (u x : (Matrix (Fin N) (Fin N) ℂ)ˣ)
  have hu : ∀ x, q x ∈ G.carrier := fun x ↦ (u x).2
  have hb' := (hb.gauge hu).congr (hU.mono hX).symm (.refl _ _)
  refine ⟨_, _, fun x ↦ g x * (q x * w x * (q x)⁻¹),
    hb'.mono (mul_le_mul_of_nonneg_right (by linarith only [hC]) (by positivity)),
    fun b hb ↦ ?_, fun x ↦ ?_⟩
  · rw [hW b (bondsIn_mono hX hb)]
    simp only [Config.gauge, q]
    group
  · obtain ⟨l, hl, hn, hgl⟩ := hg x
    have hCη : C * η ≤ 1 := (le_div_iff₀' hC₀).1
      (hηε.trans ((le_div_iff₀' hd).1 (hεc.trans (min_le_right _ _))))
    have hη₁ : η ≤ 1 := (le_mul_of_one_le_left hη hC).trans hCη
    have hq := G.carrier_le_complexified (hu x)
    beta_reduce
    rw [hgl]
    refine ⟨G.complexified.mul_mem (Subgroup.subset_closure ⟨l, hl, rfl⟩)
      (G.complexified.mul_mem (G.complexified.mul_mem hq (hw x).1)
        (G.complexified.inv_mem hq)), ?_⟩
    have hcj : ‖((q x * w x * (q x)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
        Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ C * η := by
      have e := G.opNorm_Ad (hu x) ((w x : Matrix (Fin N) (Fin N) ℂ) - 1)
      rw [← Ad_sub_one] at e
      exact e.trans_le (hw x).2
    have he := (norm_expU_I_smul_sub_one_le_two_mul (hn.trans hη₁)).trans
      (mul_le_mul_of_nonneg_left hn zero_le_two)
    have key := norm_mul_mul_sub_one_le_of_near he hcj
      (show ‖(1 : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ 0 by simp) hCη zero_le_one norm_one.le
    rw [mul_one] at key
    exact key.trans_eq (by ring)

omit [ConnectedSpace G.carrier] in
/-- A gauge supported at one site shows why the representative in `lem:root-base`
matters. Starting with the real base (`IsMinimiserBase.real`), a logarithm `l` at `x`
is allowed by the pointwise bound in `IsMinimiserBase`. Its contribution to the unit
norm of any representing form is at least `L ^ j(x) * ‖l‖` for small `l`. -/
theorem MinimiserConstants.IsMinimiserBase.exists_gauge_not_isBaseRep
    {S : Scales} {ϱ ε η βd τ : ℝ} {j : ℕ} {Λ : ℕ → Finset (Site S.size)}
    {X : Finset (Site S.size)} {U : Config N S.size}
    (h : K.IsMinimiserBase hr hG Kd S ϱ ε 0 j Λ X U U)
    {e e' R R' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {𝔖 : LocalisedSetting he R he' R'}
    {x : Site S.size} (hx : x ∈ 𝔖.Y) {l : Matrix (Fin N) (Fin N) ℂ}
    (hl : l ∈ G.lieC) (hη : ‖l‖ ≤ η) (hl' : ‖l‖ < 1 / 4)
    (hτ : τ < (S.L : ℝ) ^ 𝔖.D.toDomSeq.sc x * ‖l‖) :
    ∃ W, K.IsMinimiserBase hr hG Kd S ϱ ε η j Λ X U W ∧
      ∀ A, ¬ IsBaseRep 𝔖 hG βd τ U A W := by
  let v := fun y : Site S.size ↦ if y = x then expU (Complex.I • l) else 1
  refine ⟨U.gauge v, ?_, fun A hA ↦ ?_⟩
  · obtain ⟨m, hm, R₁, hR, D, heM₁, T, Z, V, g, u, hfit, hD, hT, hreg, hZ,
      hV, hg, hU, hW⟩ := h
    have h₀ := (norm_nonneg l).trans hη
    have hg' (y) : g y = 1 := by
      obtain ⟨B, -, hn, heq⟩ := hg y
      rw [heq, norm_eq_zero.1 (le_antisymm hn (norm_nonneg _)), smul_zero, expU_zero]
    refine ⟨m, hm, R₁, hR, D, heM₁, T, Z, V, v, u, hfit, hD, hT, hreg, hZ,
      fun i hi ↦ (hV i hi).mono Subset.rfl h₀, fun y ↦ ?_, hU, fun b hb ↦ ?_⟩
    · by_cases hy : y = x
      · exact ⟨l, hl, hη, ite_eq_left hy⟩
      · exact ⟨0, (G.lieCSubmodule hG).zero_mem, norm_zero.trans_le h₀,
          by simp [v, hy]⟩
    · simp only [Config.gauge, hW b hb, hg', one_mul]
      group
  · have hsize : 1 < S.size := by
      have h₀ := S.four_mul_pow_lt_size (Nat.zero_le _)
      rw [pow_zero] at h₀
      omega
    have hne := add_unit_ne hsize x 0
    have he := hA.eq (0, x) (mem_bondsIn.2 ⟨𝔖.Y_subset_X hx, 𝔖.add_unit_mem_X hx 0⟩)
    simp only [Config.gauge, v, ite_eq_left rfl, ite_eq_right hne, inv_one, mul_one, expMul,
      mul_smul, mul_left_inj] at he
    have hsmall : ‖(S.spacing 0 : ℂ) • A 0 x‖ < ‖l‖ := by
      have hnorm := ((mul_norm_le_unitNorm (𝔖.D.spacingAt_pos x).le 0).trans
        (hA.unitNorm_le x hx)).trans_lt hτ
      rw [DomainSeq.spacingAt, Scales.spacing_eq_pow_mul, mul_assoc] at hnorm
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (S.spacing_pos 0).le]
      exact lt_of_mul_lt_mul_left hnorm (by positivity)
    exact hsmall.ne (congrArg norm (eq_of_expU_I_smul_eq_of_small hl'
      (hsmall.trans hl') he).symm)

end CoreLean.WilsonLoop
