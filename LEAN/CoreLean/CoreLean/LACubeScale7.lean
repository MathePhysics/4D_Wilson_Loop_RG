module

public import CoreLean.LACubeScale6

@[expose] public section

/-! # The constituent of a cube: the sum over the scales

BALABAN_CORE.tex, proof of `prop:localised-action`, "The constituents of the third kind": "The sum of `h_j^{β_d}` over
`j ≤ l − 1 − N_t` is at most `(1 − L^{−β_d})^{−1}`. Altogether, with `q_K ≔ max{p_ns, 21}` and
`L^{4N_t} ≤ (L/𝗆)⁴`, `eq:constituent-cube`".

`KCube_bound`: `𝖪_□` is the sum over the scales `j` of the sums of `KCube_scale_core` (`KCube_eq_sum_scales`); the sum
at the scale `j` vanishes unless `1 ≤ j` and `j + N_t ≤ m` (`OldTerm.scale_mem`, `InKCube.level`); with `h_j = 1/L^{m−j}`
the sums of `h_j^{β_d} = (L^{−β_d})^{m−j}` and of `h_j` are at most `(1 − L^{−β_d})^{−1}` and `(1 − L^{−1})^{−1}`
(`sum_pow_sub_le`), the scale with `m ≤ j + N_t` is `j = m − N_t` alone (`sum_ite_single_le`), and `L^{N_t} ≤ L/𝗆`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete MultiscaleAverages
  RetainedVariational RetainedGauge WalkLocal StepCubes BlockFormDirichlet Transports RetainedAxialRepresentative

/-- `Σ_{j ∈ J} r^{m−j} ≤ 1/(1 − r)` for scales `j ≤ m` and `0 ≤ r < 1`. -/
theorem sum_pow_sub_le {J : Finset ℕ} {m : ℕ} (hJ : ∀ j ∈ J, j ≤ m) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∑ j ∈ J, r ^ (m - j) ≤ 1 / (1 - r) := by
  rw [← Finset.sum_image (g := fun j => m - j) (f := fun i => r ^ i) fun j hj j' hj' h => by
    have := hJ j hj; have := hJ j' hj'; simp only at h; omega]
  refine (Finset.sum_le_sum_of_subset_of_nonneg (t := Finset.range (m + 1)) ?_ fun _ _ _ => by positivity).trans ?_
  · intro i hi
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hi
    exact Finset.mem_range.2 (by omega)
  · have := geom_sum_Ico_le_of_lt_one hr0 hr1 (m := 0) (n := m + 1)
    rw [Finset.range_eq_Ico]
    simpa using this

/-- At most one scale `j` with `j + N_t ≤ m ≤ j + N_t`. -/
theorem sum_ite_single_le {J : Finset ℕ} {m Nt : ℕ} (hJ : ∀ j ∈ J, j + Nt ≤ m) {Z : ℝ} (hZ : 0 ≤ Z) :
    ∑ j ∈ J, (if m ≤ j + Nt then Z else 0) ≤ Z := by
  classical
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have hc : (J.filter fun j => m ≤ j + Nt).card ≤ 1 := Finset.card_le_one.2 fun a ha b hb => by
    have h1 := Finset.mem_filter.1 ha
    have h2 := Finset.mem_filter.1 hb
    have := hJ a h1.1; have := hJ b h2.1
    omega
  have hc' : ((J.filter fun j => m ≤ j + Nt).card : ℝ) ≤ 1 := by exact_mod_cast hc
  nlinarith

theorem sp_div_sp (S : SeqDom) {j m : ℕ} (hjm : j ≤ m) :
    sp S.L S.k j / sp S.L S.k m = 1 / (S.L : ℝ) ^ (m - j) := by
  rw [WalkFamilies.sp_eq_a0 j, WalkFamilies.sp_eq_a0 m]
  have ha0 := a0_pos S
  have e : (S.L : ℝ) ^ m = (S.L : ℝ) ^ j * (S.L : ℝ) ^ (m - j) := by
    rw [← pow_add, Nat.add_sub_cancel' hjm]
  push_cast
  rw [e]
  have : (0 : ℝ) < (S.L : ℝ) ^ j := by have := S.Lpos; positivity
  field_simp

/-- `(1/L^i)^β = (L^{−β})^i`. -/
theorem one_div_pow_rpow {L β : ℝ} (hL : 0 < L) (i : ℕ) : (1 / L ^ i) ^ β = ((L ^ β)⁻¹) ^ i := by
  rw [one_div, Real.inv_rpow (by positivity), ← Real.rpow_natCast L i, ← Real.rpow_mul hL.le, mul_comm,
    Real.rpow_mul hL.le, Real.rpow_natCast, inv_pow]

variable {N : ℕ} [NeZero N]

open Classical in
/-- **`eq:constituent-cube`**: the bound of the constituent of a cube (see the module documentation). -/
theorem KCube_bound (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hN : 1 ≤ N) (R₀ : SeqDom)
    (hL11 : 11 ≤ R₀.L) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good)
    (hsimple : SimpleLie hG) {a₆p C₂₀p δp Ct Cs : ℝ} (ha₆p : 0 < a₆p) (hC₂₀p : 0 < C₂₀p) (hδp : 0 < δp)
    (hCt : 0 < Ct) (hCs : 1 ≤ Cs) (hPol : Cover.PolarisationProperty G hG R₀ P₀ a₆p C₂₀p δp Ct)
    (β : ℝ) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (cζ : ℝ) (hcζ : 0 ≤ cζ) :
    ∃ (c₀ a C C₂₀ c₁₅ CM : ℝ) (pns : ℕ), 0 < c₀ ∧ 0 < a ∧ 0 < C ∧ 0 < C₂₀ ∧ 0 < c₁₅ ∧ 0 < CM ∧
    ∀ (D : CubeTermsData hG R₀ P₀ c₀), D.Q.βd = β → D.cζ = cζ →
    ∀ {n : ℕ} (hn : n + 1 ≤ D.S.k), 27 ≤ D.S.R → D.S.Ω (n + 2) = ∅ → 15 ≤ D.S.L →
    ∀ (OD : OldTermData D.S n) (hDm : D.m < n + 1) (hgood : IsGood D.S D.m D.k),
      D.ζ = zetaSite (S := D.S) (n := n) (some ⟨⟨D.m, hDm⟩, ⟨D.k, hgood⟩⟩) →
    ∀ (E : ℕ → TermFamily (N := N) D.S) (βw : ℕ → ℝ)
      (cZ : ∀ (τ : OldTerm D.S) (hj : τ.scale ≤ D.S.k), ZoneChart D.S D.Q (box D.S n τ) τ.scale hj)
      (c₀' : ∀ j (hj : j ≤ D.S.k), ZoneChart D.S D.Q (cube0 D.S D.m D.k) j hj)
      (c_u : ∀ j (hj : j ≤ D.S.k), ZoneChart D.S D.Q univ j hj),
      C ≤ (D.S.L : ℝ) ^ D.S.mM → 1 ≤ P₀.δ / 4 * (D.S.L : ℝ) ^ D.S.mM →
      (∀ j ≤ D.m, 32 * (ngR D.S D.m j * sp D.S.L D.S.k j) ≤ ellT D.S.L D.S.mT) →
      (∀ j ≤ D.m, 3 * stepSide D.S D.m + sp D.S.L D.S.k j ≤ ellT D.S.L D.S.mT / 2) →
    ∀ {α₀ α₁ E₀ κ Bβ : ℝ}, 0 < α₀ → 0 < α₁ → α₀ ≤ a → α₁ ≤ a → 0 < E₀ → 0 ≤ Bβ →
      2 ^ 9 * (6 * Real.log 2 + 1) + 3 ≤ κ →
      CM * Real.exp (-(1 / 2) * (P₀.δ / 2) * (D.S.L : ℝ) ^ D.S.mM) ≤ min α₀ α₁ →
    ∀ (T : ∀ j : ℕ, RegularTerms (S := D.S) D.Q j α₀ α₁ E₀ κ), (∀ j, E j = (T j).E) →
    ∀ (βj ℓr : ℕ → ℝ),
      (∀ j (hj : j ≤ D.S.k), Cover.IsRefCoefficient a₆p C₂₀p δp Ct Cs D.S D.Q hj (c_u j hj) (T j) (βj j) (ℓr j)) →
      (∀ j, 32 * (ngR D.S D.m j * sp D.S.L D.S.k j) ≤ ℓr j) → (∀ j, βw j = (N : ℝ) * βj j) →
      (∀ j, 1 ≤ j → j + OD.Nt ≤ D.m → |βw j| ≤ Bβ) →
      C * (D.η + D.γ₀) ≤ 1 →
      (∀ j, 1 ≤ j → j + OD.Nt ≤ D.m →
        C * (sp D.S.L D.S.k j / sp D.S.L D.S.k D.m) * (D.η + D.γ₀) ≤ min α₀ α₁) →
      (D.S.L : ℝ) ^ OD.Nt ≤ D.S.L / min α₀ α₁ →
      ‖KCube D.Q OD E βw ⟨D.m, hDm⟩ ⟨D.k, hgood⟩ cZ D.h D.Θ D.H‖ ≤
        C * (1 + C₂₀ / min α₀ α₁) ^ 6 * ((D.S.L : ℝ) ^ D.S.mM) ^ pns * E₀ * D.η *
            (1 / (1 - ((D.S.L : ℝ) ^ β)⁻¹)) +
          scaleW κ C C₂₀ (min α₀ α₁) P₀.δ (D.S.L : ℝ) ((D.S.L : ℝ) ^ D.S.mM) *
            (E₀ + Bβ * (1600 * (c₁₅ * min α₀ α₁) ^ 2)) * D.η * (1 / (1 - ((D.S.L : ℝ))⁻¹)) +
          C / min α₀ α₁ * (E₀ + Bβ * (1600 * (c₁₅ * min α₀ α₁) ^ 2)) * D.η *
            (tailC * (10 ^ 4 * ((D.S.L : ℝ) ^ D.S.mM) ^ 4 * ((D.S.L : ℝ) / min α₀ α₁) ^ 4)) := by
  obtain ⟨c₀, a, C, C₂₀, c₁₅, CM, pns, hc₀, ha, hC, hC₂₀, hc₁₅, hCM, hKC⟩ :=
    KCube_scale_core G hG hGc hconn hN R₀ hL11 P₀ hP₀ hsimple ha₆p hC₂₀p hδp hCt hCs hPol β hβ0 hβ1 cζ hcζ
  refine ⟨c₀, a, C, C₂₀, c₁₅, CM, pns, hc₀, ha, hC, hC₂₀, hc₁₅, hCM, fun D hβ hcD n hn hR hΩ hL OD hDm hgood hDζ E βw
    cZ c₀' c_u hCM_M hδM hℓ hsmall α₀ α₁ E₀ κ Bβ hα₀ hα₁ hα₀a hα₁a hE₀ hBβp hκ hCM' T hET βj ℓr hRef hℓr hβw hBβ hC1 hC2
    hNt => ?_⟩
  have hmk : D.m ≤ D.S.k := Nat.le_of_succ_le D.hm
  have hL1 : (1 : ℝ) < D.S.L := by exact_mod_cast (show 1 < D.S.L by omega)
  have hL0 : (0 : ℝ) < D.S.L := by linarith
  have hmin : 0 < min α₀ α₁ := lt_min hα₀ hα₁
  have hη := D.hη
  set P : ℝ := 1600 * (c₁₅ * min α₀ α₁) ^ 2 with hPd
  have hP : 0 ≤ P := by positivity
  -- the scales
  rw [KCube_eq_sum_scales D.Q (by omega) OD E βw ⟨D.m, hDm⟩ ⟨D.k, hgood⟩ cZ D.h D.Θ D.H]
  set F : ℕ → ℂ := fun j => ∑ τ ∈ (oldTerms_finite (by omega : n ≤ D.S.k) OD).toFinset.filter
      (fun τ => InKCube OD ⟨D.m, hDm⟩ ⟨D.k, hgood⟩ τ ∧ τ.scale = j),
    termWeight βw τ * cubeTermValue D.Q OD E ⟨D.m, hDm⟩ ⟨D.k, hgood⟩ cZ D.h D.Θ D.H τ with hFd
  set J := (Finset.range (n + 1)).filter (fun j => 1 ≤ j ∧ j + OD.Nt ≤ D.m) with hJd
  have hF0 : ∑ j ∈ Finset.range (n + 1), F j = ∑ j ∈ J, F j := by
    rw [hJd, Finset.sum_filter_of_ne]
    intro j _ hFj
    obtain ⟨τ, hτ, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hFj
    obtain ⟨hK, hsc⟩ := (Finset.mem_filter.1 hτ).2
    have h1 := (OldTerm.scale_mem hK.1).1
    obtain ⟨hl1, -, hl2, -⟩ := InKCube.level hn hR hΩ hL hK
    exact ⟨hsc ▸ h1, by rw [← hsc]; simp only at hl1 hl2; omega⟩
  rw [hF0]
  have hJ : ∀ j ∈ J, 1 ≤ j ∧ j + OD.Nt ≤ D.m := fun j hj => (Finset.mem_filter.1 hj).2
  -- the bound at each scale
  set X : ℝ := C * (1 + C₂₀ / min α₀ α₁) ^ 6 * ((D.S.L : ℝ) ^ D.S.mM) ^ pns * E₀ * D.η with hXd
  set W : ℝ := scaleW κ C C₂₀ (min α₀ α₁) P₀.δ (D.S.L : ℝ) ((D.S.L : ℝ) ^ D.S.mM) with hWd
  set Zt : ℝ := C / min α₀ α₁ * (E₀ + Bβ * P) * D.η *
    (tailC * (10 ^ 4 * ((D.S.L : ℝ) ^ D.S.mM) ^ 4 * ((D.S.L : ℝ) ^ OD.Nt) ^ 4)) with hZtd
  have hW : 0 ≤ W := by
    rw [hWd]; unfold scaleW
    have := one_le_tailC
    have hκc : 0 < κ - 2 ^ 9 * (6 * Real.log 2 + 1) := by linarith
    have hδ := P₀.δ_pos
    positivity
  have hBβ0 : ∀ j ∈ J, |βw j| ≤ Bβ := fun j hj => hBβ j (hJ j hj).1 (hJ j hj).2
  have hscale : ∀ j ∈ J, ‖F j‖ ≤ X * (sp D.S.L D.S.k j / sp D.S.L D.S.k D.m) ^ β +
      W * (E₀ + Bβ * P) * D.η * (sp D.S.L D.S.k j / sp D.S.L D.S.k D.m) +
      (if D.m ≤ j + OD.Nt then Zt else 0) := by
    intro j hj
    obtain ⟨hj1, hjN⟩ := hJ j hj
    have hjm : j ≤ D.m := by omega
    have hjk : j ≤ D.S.k := hjm.trans hmk
    have hb := hKC D hβ hcD hn hR hΩ hL OD hDm hgood hDζ E βw cZ hj1 hjm (c₀' j hjk) (c_u j hjk) hCM_M hδM
      (hℓ j hjm) (hsmall j hjm) hα₀ hα₁ hα₀a hα₁a hE₀ hκ hCM' (T j) (hET j) (βj j) (ℓr j) (hRef j hjk) (hℓr j)
      (hβw j) hC1 (hC2 j hj1 hjN)
    refine hb.trans ?_
    have hh : 0 ≤ sp D.S.L D.S.k j / sp D.S.L D.S.k D.m :=
      div_nonneg (Lattices.sp_pos (k := D.S.k) D.S.Lpos j).le (Lattices.sp_pos (k := D.S.k) D.S.Lpos D.m).le
    have hEB : E₀ + |βw j| * P ≤ E₀ + Bβ * P := by
      have := mul_le_mul_of_nonneg_right (hBβ0 j hj) hP; linarith
    have hEB0 : 0 ≤ E₀ + |βw j| * P := by positivity
    have h2 : W * (E₀ + |βw j| * P) * D.η * (sp D.S.L D.S.k j / sp D.S.L D.S.k D.m) ≤
        W * (E₀ + Bβ * P) * D.η * (sp D.S.L D.S.k j / sp D.S.L D.S.k D.m) := by
      have := mul_le_mul_of_nonneg_left hEB hW
      have := mul_le_mul_of_nonneg_right this hη.le
      exact mul_le_mul_of_nonneg_right this hh
    have h3 : (if D.m ≤ j + OD.Nt then C / min α₀ α₁ * (E₀ + |βw j| * P) * D.η *
          (tailC * (10 ^ 4 * ((D.S.L : ℝ) ^ D.S.mM) ^ 4 * ((D.S.L : ℝ) ^ OD.Nt) ^ 4)) else 0) ≤
        (if D.m ≤ j + OD.Nt then Zt else 0) := by
      split_ifs
      · rw [hZtd]
        have h0 : 0 ≤ tailC * (10 ^ 4 * ((D.S.L : ℝ) ^ D.S.mM) ^ 4 * ((D.S.L : ℝ) ^ OD.Nt) ^ 4) := by
          have := one_le_tailC; positivity
        have := mul_le_mul_of_nonneg_left hEB (div_nonneg hC.le hmin.le)
        have := mul_le_mul_of_nonneg_right this hη.le
        exact mul_le_mul_of_nonneg_right this h0
      · exact le_rfl
    linarith
  -- the sums over the scales
  have hr0 : 0 ≤ ((D.S.L : ℝ) ^ β)⁻¹ := by positivity
  have hLβ : 1 < (D.S.L : ℝ) ^ β := Real.one_lt_rpow hL1 hβ0
  have hr1 : ((D.S.L : ℝ) ^ β)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hLβ
  have hJm : ∀ j ∈ J, j ≤ D.m := fun j hj => by have := hJ j hj; omega
  have hs1 : ∑ j ∈ J, (sp D.S.L D.S.k j / sp D.S.L D.S.k D.m) ^ β ≤ 1 / (1 - ((D.S.L : ℝ) ^ β)⁻¹) := by
    rw [Finset.sum_congr rfl fun j hj => by rw [sp_div_sp D.S (hJm j hj), one_div_pow_rpow hL0]]
    exact sum_pow_sub_le hJm hr0 hr1
  have hs2 : ∑ j ∈ J, sp D.S.L D.S.k j / sp D.S.L D.S.k D.m ≤ 1 / (1 - ((D.S.L : ℝ))⁻¹) := by
    rw [Finset.sum_congr rfl fun j hj => by rw [sp_div_sp D.S (hJm j hj), one_div, ← inv_pow]]
    exact sum_pow_sub_le hJm (by positivity) (inv_lt_one_of_one_lt₀ hL1)
  have hZt0 : 0 ≤ Zt := by rw [hZtd]; have := one_le_tailC; positivity
  have hs3 := sum_ite_single_le (fun j hj => (hJ j hj).2) hZt0 (m := D.m)
  have hX0 : 0 ≤ X := by rw [hXd]; positivity
  have hWE : 0 ≤ W * (E₀ + Bβ * P) * D.η := by positivity
  have hZt : Zt ≤ C / min α₀ α₁ * (E₀ + Bβ * P) * D.η *
      (tailC * (10 ^ 4 * ((D.S.L : ℝ) ^ D.S.mM) ^ 4 * ((D.S.L : ℝ) / min α₀ α₁) ^ 4)) := by
    rw [hZtd]
    have h4 : ((D.S.L : ℝ) ^ OD.Nt) ^ 4 ≤ ((D.S.L : ℝ) / min α₀ α₁) ^ 4 := pow_le_pow_left₀ (by positivity) hNt 4
    have := one_le_tailC
    have h0 : 0 ≤ C / min α₀ α₁ * (E₀ + Bβ * P) * D.η * (tailC * (10 ^ 4 * ((D.S.L : ℝ) ^ D.S.mM) ^ 4)) := by
      positivity
    have := mul_le_mul_of_nonneg_left h4 h0
    linarith
  calc ‖∑ j ∈ J, F j‖ ≤ ∑ j ∈ J, ‖F j‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ J, (X * (sp D.S.L D.S.k j / sp D.S.L D.S.k D.m) ^ β +
          W * (E₀ + Bβ * P) * D.η * (sp D.S.L D.S.k j / sp D.S.L D.S.k D.m) +
          (if D.m ≤ j + OD.Nt then Zt else 0)) := Finset.sum_le_sum hscale
    _ = X * ∑ j ∈ J, (sp D.S.L D.S.k j / sp D.S.L D.S.k D.m) ^ β +
          W * (E₀ + Bβ * P) * D.η * ∑ j ∈ J, sp D.S.L D.S.k j / sp D.S.L D.S.k D.m +
          ∑ j ∈ J, (if D.m ≤ j + OD.Nt then Zt else 0) := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ X * (1 / (1 - ((D.S.L : ℝ) ^ β)⁻¹)) + W * (E₀ + Bβ * P) * D.η * (1 / (1 - ((D.S.L : ℝ))⁻¹)) + Zt :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left hs1 hX0) (mul_le_mul_of_nonneg_left hs2 hWE)) hs3
    _ ≤ _ := by rw [hXd]; linarith

end RetainedSmallField
end CoreLean
