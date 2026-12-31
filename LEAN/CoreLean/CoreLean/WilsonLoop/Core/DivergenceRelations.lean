module

public import CoreLean.WilsonLoop.Core.FaceAverage
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Ring.UnitsConj

/-!
# Local relations of the divergence and the average

For a configuration `V` of `T^{(j)}` with small plaquettes, the divergence of the average `Q(V)v` of
a `1`-form is the average of its divergence, up to the divergence of a small form and up to the
curvature (Supplement, `Continuum Limit Manuscripts/BALABAN_SUPPLEMENT.tex`,
`lem:divergence-relations`):

`D*_{M(V)}Q(V)v - Q'(V)D*_V v = D*_{M(V)}𝔢(v) + 𝔢₀(v)`, `𝔢(v) = (Q(V) - 𝖥(V))v`,

where `𝖥(V)v` is the mean of `v` over the bonds which cross the face of a bond of `T^{(j+1)}`
(`CoreLean.MultiscaleAverages.faceAverage`). The form `𝔢(v)` is a combination of
first differences of `v`, up to the curvature.

## Main statements

* `CoreLean.MultiscaleAverages.exists_norm_Ds1_sub_le`: **`lem:divergence-relations`**, the relation
  with the bound of `𝔢₀(v)`.
* `CoreLean.MultiscaleAverages.exists_norm_Qstep_sub_faceAverage_sub_le`: **the form of `𝔢(v)`**,
  with `sum_norm_lineCoeff_le` and `mem_readers_of_lineCoeff_ne_zero` for the kernel.

## Implementation notes

* **The kernel** is `k(c, b) = a w(c, b) Ad_{V(τ_b)}` with a number `w(c, b)` (`lineCoeff`) and the
  axial path `τ_b` from `c_-` to `b_-`; the Supplement has the paths of the lines. The two differ by
  holonomies of closed paths in the box, which are part of `𝔢₁`.
* **The proof** compares both sides with their values at the trivial configuration, in the axial
  gauge of the two blocks of a bond, as that of `lem:curl-average` (`CoreLean.exists_axialGauge`).

## References

* Supplement, `lem:divergence-relations`, `eq:divergence-relation`.
* Core, `eq:block-average`, `eq:backward-difference`, `prop:relative-average`(v), (vii).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator Matrix
open Finset

noncomputable section

namespace CoreLean

open RelativeAverage BlockPaths LatticePaths AxialReference AverageHolo RegularAverages
  BlockHolonomies RetainedUnit WilsonLoop SequenceOperators

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The block average in a gauge**: if `U^u = W` on the bonds of a set `R` which contains the
block of `y`, and `lam' = Ad_u lam` on the block, then `Q'(W)lam' = Ad_{u(y)} Q'(U)lam` at `y`. -/
theorem blockAvg_eq_of_gauge {n : ℕ} [NeZero n] {h : ℕ} {y : Site n} {R : Set (Site n)}
    {U W : Config N n} {u : Site n → Matrix.GeneralLinearGroup (Fin N) ℂ} (hn : 4 * h + 2 ≤ n)
    (hU : U.IsGaugeField)
    (hu : ∀ z, (u z : Matrix (Fin N) (Fin N) ℂ) ∈ Matrix.unitaryGroup (Fin N) ℂ) {ω : ℝ}
    (hω : 4096 * Real.sqrt N * (2 * h + 1) ^ 2 * ω ≤ 1) (hP : PlaqBoundHS U R ω)
    (hW : ∀ ρ z, z ∈ R → z + unit n ρ ∈ R → U.gauge u ρ z = W ρ z) (h₀ : RegB y h ⊆ R)
    {lam lam' : Form0 N n} (hlam : ∀ z ∈ RegB y h, lam' z = Ad (u z) (lam z)) :
    blockAvg W lam' y h = Ad (u y) (blockAvg U lam y h) := by
  have hm {z : Site n} (hz : Bm y h z) : z ∈ R :=
    h₀ ⟨_, hz, (StraightExtension.ofs_rep y h z).symm⟩
  rw [← blockAvg_gauge U u lam y h
    (fun X ↦ by rw [SupportCont.opNorm_Ad_unitary (hu y)]; linarith [norm_nonneg X])
    (goodAt_of_plaqBoundHS hU (hP.mono h₀ le_rfl) hω).expsG_le]
  exact blockAvg_congr hn (fun ρ z hz hz' ↦ (hW ρ z (hm hz) (hm hz')).symm) hlam

/-- The adjoint action of the inverse of a matrix near `1` is near the identity. -/
theorem norm_Ad_inv_sub_le_of_norm_sub_one_le (P : Matrix.GeneralLinearGroup (Fin N) ℂ)
    (Z : Matrix (Fin N) (Fin N) ℂ) {a : ℝ} (hP : ‖(P : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ a)
    (ha : a ≤ 1 / 4) : ‖Ad P⁻¹ Z - Z‖ ≤ 8 * a * ‖Z‖ := by
  exact (norm_Ad_sub_le_of_norm_sub_one_le P⁻¹ Z (P.norm_inv_sub_one_le_two_mul hP (by linarith))
    (by linarith)).trans_eq (by ring)

/-- **`Q'(W) - Q'(1)` for a configuration near `1`**: at most `C a sup ‖lam‖` if `W` is within `a`
of `1` on every bond (upstream's `RelativeAverage.uniform_blockAvg_lip`). -/
theorem exists_norm_blockAvg_sub_blockAvg_one_le (N h : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ {n : ℕ} [NeZero n] {W : Config N n} {lam : Form0 N n} {a M : ℝ},
      a ≤ c → 0 ≤ M → (∀ ρ z, ‖(W ρ z : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ a) →
      (∀ z, ‖lam z‖ ≤ M) →
      ∀ y, ‖blockAvg W lam y h - blockAvg 1 lam y h‖ ≤ C * a * M := by
  obtain ⟨r, C, hr, hC, hlip⟩ := uniform_blockAvg_lip (N := N) h 0
  refine ⟨min (r / 2) (1 / 2), 2 * C, by positivity, by positivity, ?_⟩
  intro n _ W lam a M hac hM hW hlam y
  have ha : 0 ≤ a := (norm_nonneg _).trans (hW 0 0)
  have h₁ (ρ z) := MultiscaleAverages.eq_expU_Apos_and_norm_le (hW ρ z)
    (hac.trans (min_le_right _ _))
  have h₂ : ‖fun ρ z ↦ Apos W ρ z‖ ≤ 2 * a :=
    (pi_norm_le_iff_of_nonneg (by positivity)).2 fun ρ ↦
      (pi_norm_le_iff_of_nonneg (by positivity)).2 fun z ↦ (h₁ ρ z).2
  have e : UX (fun ρ z ↦ Apos W ρ z) = W := by
    funext ρ z
    simp only [UX, moveC, oneC, mul_one]
    exact (h₁ ρ z).1.symm
  have := hlip y lam (fun ρ z ↦ Apos W ρ z) 0
    (h₂.trans (by linarith [hac.trans (min_le_left _ _)])) (by rw [norm_zero]; exact hr.le)
  rw [e, UX, RelativeAverage.moveC_zero, sub_zero, oneC_eq_one] at this
  refine this.trans ?_
  calc _ ≤ C * (2 * a) * M := by gcongr; exact (pi_norm_le_iff_of_nonneg hM).2 hlam
    _ = 2 * C * a * M := by ring

namespace MultiscaleAverages

variable {h m k j : ℕ}

/-! ### Near the trivial configuration -/

/-- `Q'(1)` does not increase the supremum norm. -/
theorem norm_QpStep_one_apply_le {lam : Form0 N (nn h m k j)} {M : ℝ} (hlam : ∀ z, ‖lam z‖ ≤ M)
    (y : Site (nn h m k (j + 1))) : ‖QpStep h m k j 1 lam y‖ ≤ M := by
  rw [QpStep_apply, ← oneC_eq_one, ← UX_zero]
  exact norm_blockAvg_zero_le h _ fun x ↦ hlam _

/-- `𝖥(W) - 𝖥(1)` for a configuration near `1`, and the size of `𝖥(1)`. -/
theorem exists_norm_faceAverage_sub_le (N h : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ {m k j : ℕ}, 4 * h + 4 ≤ nn h m k j →
      ∀ {W : Config N (nn h m k j)} {v : Form1 N (nn h m k j)} {κ : Fin 4} {a M : ℝ}, a ≤ c →
      0 ≤ M → (∀ ρ z, ‖(W ρ z : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ a) → (∀ z, ‖v κ z‖ ≤ M) →
      ∀ y, ‖faceAverage h m k j W v κ y - faceAverage h m k j 1 v κ y‖ ≤ C * a * M ∧
        ‖faceAverage h m k j 1 v κ y‖ ≤ (2 * h + 1 : ℕ) * M := by
  obtain ⟨c, C, hc, hC, hb⟩ := exists_norm_blockAvg_sub_blockAvg_one_le N h
  refine ⟨c, (2 * h + 1 : ℕ) * C, hc, by positivity, ?_⟩
  intro m k j hn W v κ a M hac hM hW hv y
  have hcut (z) : ‖faceCut v κ y z‖ ≤ M := by
    rw [faceCut]
    split_ifs
    · exact hv z
    · rwa [norm_zero]
  constructor
  · rw [faceAverage_eq_blockAvg hn, faceAverage_eq_blockAvg hn, ← smul_sub, norm_smul,
      Complex.norm_natCast, mul_assoc, mul_assoc, ← mul_assoc C]
    exact mul_le_mul_of_nonneg_left (hb hac hM hW hcut _) (by positivity)
  · rw [faceAverage_eq_blockAvg hn, norm_smul, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left (norm_QpStep_one_apply_le hcut _) (by positivity)

/-- The backward difference at a configuration near `1`. -/
theorem norm_Dbw_one_sub_le {n : ℕ} [NeZero n] {W : Config N n} {l : Form0 N n} {κ : Fin 4}
    {z : Site n} {a M : ℝ} (ha : a ≤ 1 / 4) (hW : ‖(W κ (z - unit n κ) : Mat) - 1‖ ≤ a)
    (hl : ‖l (z - unit n κ)‖ ≤ M) : ‖Dbw 1 W κ l z - Dbw 1 1 κ l z‖ ≤ 8 * a * M := by
  have ha₀ : 0 ≤ a := (norm_nonneg _).trans hW
  have e : Dbw 1 W κ l z - Dbw 1 1 κ l z =
      Ad (W κ (z - unit n κ))⁻¹ (l (z - unit n κ)) - l (z - unit n κ) := by
    simp [Dbw, Config.val]
  rw [e]
  exact (norm_Ad_inv_sub_le_of_norm_sub_one_le _ _ hW ha).trans
    (mul_le_mul_of_nonneg_left hl (by positivity))

/-- The decomposition of the flux through the two faces of a block into its differences from the
values at the trivial configuration, which cancel (`faceAverage_one_sub`). -/
theorem flux_sub_eq (hj : j < k) (W : Config N (nn h m k j)) (W' : Config N (nn h m k (j + 1)))
    (v : Form1 N (nn h m k j)) (κ : Fin 4) (y : Site (nn h m k (j + 1))) :
    Dbw 1 W' κ (faceAverage h m k j W v κ) (y + unit _ κ) -
      ((2 * h + 1 : ℕ) : ℂ) • QpStep h m k j W (Dbw 1 W κ (v κ)) (y + unit _ κ) =
      (Ad (W' κ y)⁻¹ (faceAverage h m k j W v κ y) - faceAverage h m k j W v κ y) +
        (faceAverage h m k j W v κ y - faceAverage h m k j 1 v κ y) -
        (faceAverage h m k j W v κ (y + unit _ κ) - faceAverage h m k j 1 v κ (y + unit _ κ)) -
        ((2 * h + 1 : ℕ) : ℂ) • ((QpStep h m k j W (Dbw 1 W κ (v κ)) (y + unit _ κ) -
            QpStep h m k j 1 (Dbw 1 W κ (v κ)) (y + unit _ κ)) +
          QpStep h m k j 1 (Dbw 1 W κ (v κ) - Dbw 1 1 κ (v κ)) (y + unit _ κ)) := by
  have e₁ := faceAverage_one_sub hj v κ y
  have e₂ : Dbw 1 W' κ (faceAverage h m k j W v κ) (y + unit _ κ) =
      Ad (W' κ y)⁻¹ (faceAverage h m k j W v κ y) - faceAverage h m k j W v κ (y + unit _ κ) := by
    simp only [Dbw, _root_.inv_one, one_smul, Config.val, Bool.false_eq_true, ite_false,
      add_sub_cancel_right]
  simp only [map_sub, Pi.sub_apply, sub_add_sub_cancel]
  rw [smul_sub, ← e₁, e₂]
  abel

/-- **The flux through the two faces of a block, near the trivial configuration.** -/
theorem exists_norm_flux_sub_le (N h : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ {m k j : ℕ}, j < k → 4 * h + 4 ≤ nn h m k j →
      ∀ {W : Config N (nn h m k j)} {W' : Config N (nn h m k (j + 1))} {v : Form1 N (nn h m k j)}
        {κ : Fin 4} {y : Site (nn h m k (j + 1))} {a M : ℝ}, a ≤ c → 0 ≤ M →
      (∀ ρ z, ‖(W ρ z : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ a) → (∀ z, ‖v κ z‖ ≤ M) →
      W' κ y = avgM W (up h m k j y) κ h →
      ‖Dbw 1 W' κ (faceAverage h m k j W v κ) (y + unit _ κ) -
          ((2 * h + 1 : ℕ) : ℂ) • QpStep h m k j W (Dbw 1 W κ (v κ)) (y + unit _ κ)‖ ≤
        C * a * M := by
  obtain ⟨c₁, C₁, hc₁, hC₁, hF⟩ := exists_norm_faceAverage_sub_le N h
  obtain ⟨c₂, C₂, hc₂, hC₂, hb⟩ := exists_norm_blockAvg_sub_blockAvg_one_le N h
  have hL := Lr_pos h
  refine ⟨min (min c₁ c₂) (1 / (1024 * Lr h)),
    8 * (40 * Lr h) * ((2 * h + 1 : ℕ) + C₁ * c₁) + 2 * C₁ +
      (2 * h + 1 : ℕ) * (C₂ * 3 + 8), by positivity, by positivity, ?_⟩
  intro m k j hj hn W W' v κ y a M hac hM hW hv hW'
  have ha : 0 ≤ a := (norm_nonneg _).trans (hW 0 0)
  have h₁ : a ≤ c₁ := (hac.trans (min_le_left _ _)).trans (min_le_left _ _)
  have h₂ : a ≤ c₂ := (hac.trans (min_le_left _ _)).trans (min_le_right _ _)
  have h₃ : 1024 * Lr h * a ≤ 1 := by
    have := hac.trans (min_le_right _ _)
    rwa [le_div_iff₀ (by positivity), mul_comm] at this
  have hL1 : (1 : ℝ) ≤ Lr h := by exact_mod_cast (by omega : 1 ≤ 2 * h + 1)
  have ha₂ : a ≤ 1 / 1024 := by nlinarith
  -- the four comparisons
  have hf := hF hn h₁ hM hW hv
  have hfW : ‖faceAverage h m k j W v κ y‖ ≤ ((2 * h + 1 : ℕ) + C₁ * c₁) * M := by
    calc _ ≤ ‖faceAverage h m k j 1 v κ y‖ +
          ‖faceAverage h m k j W v κ y - faceAverage h m k j 1 v κ y‖ :=
          norm_le_norm_add_norm_sub' _ _
      _ ≤ (2 * h + 1 : ℕ) * M + C₁ * c₁ * M :=
          add_le_add (hf y).2 ((hf y).1.trans (by gcongr))
      _ = _ := by ring
  have hA : ‖Ad (W' κ y)⁻¹ (faceAverage h m k j W v κ y) - faceAverage h m k j W v κ y‖ ≤
      8 * (40 * (Lr h * a)) * (((2 * h + 1 : ℕ) + C₁ * c₁) * M) := by
    rw [hW']
    exact (norm_Ad_inv_sub_le_of_norm_sub_one_le _ _ (norm_avgM_sub_one_le _ κ hW h₃).2
      (by linarith)).trans (mul_le_mul_of_nonneg_left hfW (by positivity))
  have hD (z) : ‖Dbw 1 W κ (v κ) z - Dbw 1 1 κ (v κ) z‖ ≤ 8 * a * M :=
    norm_Dbw_one_sub_le (by linarith) (hW _ _) (hv _)
  have hD₁ (z) : ‖Dbw 1 W κ (v κ) z‖ ≤ 3 * M := by
    have : ‖Dbw 1 1 κ (v κ) z‖ ≤ M + M := by
      simpa [Dbw, Config.val] using norm_sub_le_of_le (hv (z - unit _ κ)) (hv z)
    refine (norm_le_norm_add_norm_sub' _ _).trans ((add_le_add this (hD z)).trans ?_)
    nlinarith
  have hQ₁ := hb h₂ (by positivity) hW hD₁ (up h m k j (y + unit _ κ))
  have hQ₂ : ‖QpStep h m k j 1 (Dbw 1 W κ (v κ) - Dbw 1 1 κ (v κ)) (y + unit _ κ)‖ ≤
      8 * a * M := norm_QpStep_one_apply_le hD _
  rw [flux_sub_eq hj]
  refine (norm_sub_le_of_le (norm_sub_le_of_le (norm_add_le_of_le hA (hf y).1) (hf _).1)
    ((norm_smul_le _ _).trans (mul_le_mul_of_nonneg_left (norm_add_le_of_le hQ₁ hQ₂)
      (norm_nonneg _)))).trans_eq ?_
  rw [Complex.norm_natCast]
  ring

/-! ### The reduction to the axial gauge -/

/-- `𝖥` in a gauge. -/
theorem faceAverage_eq_of_gauge (hn : 4 * h + 4 ≤ nn h m k j) {V W : Config N (nn h m k j)}
    (hV : V.IsGaugeField) {u : Site (nn h m k j) → Matrix.GeneralLinearGroup (Fin N) ℂ}
    (hu : ∀ z, (u z : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ) {ω : ℝ}
    (hω : 4096 * Real.sqrt N * (2 * h + 1) ^ 2 * ω ≤ 1) {R : Set (Site (nn h m k j))}
    (hP : PlaqBoundHS V R ω)
    (hW : ∀ ρ z, z ∈ R → z + unit _ ρ ∈ R → V.gauge u ρ z = W ρ z) {κ : Fin 4}
    {y : Site (nn h m k (j + 1))} (h₀ : RegB (up h m k j y) h ⊆ R) {v B : Form1 N (nn h m k j)}
    (hB : ∀ z ∈ RegB (up h m k j y) h, B κ z = Ad (u z) (v κ z)) :
    faceAverage h m k j W B κ y = Ad (u (up h m k j y)) (faceAverage h m k j V v κ y) := by
  rw [faceAverage_eq_blockAvg hn, faceAverage_eq_blockAvg hn, Ad_smul,
    blockAvg_eq_of_gauge (by omega) hV hu hω hP hW h₀ fun z hz ↦ ?_]
  simp only [faceCut]
  split_ifs
  · exact hB z hz
  · simp [Ad]

/-- **The flux through the two faces of a block** (Supplement, `lem:divergence-relations`, one
direction of `eq:divergence-relation`, at the spacing `1`): at the end of a bond `(y, κ)` of
`T^{(j+1)}`, if the plaquettes of `V` in the box of the bond are at most `ω ≤ c`, and `‖v‖ ≤ M` on
the bonds in the direction `κ` which start in the box. -/
theorem exists_norm_flux_le (N h : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ {m k j : ℕ}, j < k → 4 * h + 4 ≤ nn h m k j →
      ∀ {V : Config N (nn h m k j)}, V.IsGaugeField → ∀ {V' : Config N (nn h m k (j + 1))}
        {v : Form1 N (nn h m k j)} {κ : Fin 4} {y : Site (nn h m k (j + 1))} {ω M : ℝ},
      0 ≤ ω → ω ≤ c → 0 ≤ M → PlaqBoundHS V (boxR (up h m k j y) (loD h) (hiD h κ κ)) ω →
      V' κ y = avgM V (up h m k j y) κ h →
      (∀ z ∈ boxR (up h m k j y) (loD h) (hiD h κ κ), ‖v κ z‖ ≤ M) →
      ‖Dbw 1 V' κ (faceAverage h m k j V v κ) (y + unit _ κ) -
          ((2 * h + 1 : ℕ) : ℂ) • QpStep h m k j V (Dbw 1 V κ (v κ)) (y + unit _ κ)‖ ≤
        C * ω * M := by
  obtain ⟨c, C, hc, hC, H⟩ := exists_norm_flux_sub_le N h
  obtain ⟨c', hc', hω'⟩ := exists_axialGauge_threshold N h hc
  set K : ℝ := (8 * h + 2 : ℕ) * Real.sqrt N with hK
  have hK₀ : 0 ≤ K := by positivity
  refine ⟨c', C * K, hc', by positivity, ?_⟩
  intro m k j hj hn V hV V' v κ y ω M hω hωc hM hP hV' hv
  obtain ⟨hω₁, hω₂⟩ := hω' ω hω hωc
  set R := boxR (up h m k j y) (loD h) (hiD h κ κ)
  obtain ⟨W, B, hW, hW₁, hB', hB₁⟩ := exists_axialGauge_form hn hV hω hP hM
    (fun ρ ↦ {z | ρ = κ ∧ z ∈ R}) (A := v) fun ρ z ⟨hρ, hz⟩ ↦ hρ ▸ hv z hz
  set u := uG V (up h m k j y) h
  rw [← mul_assoc, ← hK] at hW₁ hω₁
  have hu (z) : (u z : Matrix (Fin N) (Fin N) ℂ) ∈ Matrix.unitaryGroup (Fin N) ℂ :=
    hol_unitary' V hV _
  have hB {z} (hz : z ∈ R) : B κ z = Ad (u z) (v κ z) := hB' κ z ⟨rfl, hz⟩
  have hplus := cPlus_up hj y κ
  have h₀ : RegB (up h m k j y) h ⊆ R := regB_subset_boxR _ κ
  have h₁ : RegB (up h m k j (y + unit _ κ)) h ⊆ R := hplus ▸ regB_cPlus_subset_boxR _ κ
  -- the two sides in the axial gauge
  have hF := faceAverage_eq_of_gauge hn hV hu hω₂ hP hW h₀ fun z hz ↦ hB (h₀ hz)
  have hF' := faceAverage_eq_of_gauge hn hV hu hω₂ hP hW h₁ fun z hz ↦ hB (h₁ hz)
  have hQ : QpStep h m k j W (Dbw 1 W κ (B κ)) (y + unit _ κ) =
      Ad (u (up h m k j (y + unit _ κ))) (QpStep h m k j V (Dbw 1 V κ (v κ)) (y + unit _ κ)) := by
    refine blockAvg_eq_of_gauge (by omega) hV hu hω₂ hP hW h₁ fun z hz ↦ ?_
    have hz' : z - unit _ κ ∈ R := sub_unit_mem_boxR (hplus ▸ hz)
    have hWz := hW κ (z - unit _ κ) hz' (by rw [sub_add_cancel]; exact h₁ hz)
    simp only [Dbw, _root_.inv_one, one_smul, Config.val, Bool.false_eq_true, ite_false, Ad_sub,
      hB hz', hB (h₁ hz), ← hWz, Config.gauge, sub_add_cancel, mul_inv_rev, inv_inv, ← Ad_mul,
      mul_assoc, inv_mul_cancel, mul_one]
  have hM₁ : avgM W (up h m k j y) κ h = u (up h m k j y) * V' κ y *
      (u (up h m k j (y + unit _ κ)))⁻¹ := by
    rw [hV', ← hplus]
    exact avgM_eq_of_gauge (by omega) hW h₀ (hplus ▸ h₁)
  have key := H hj hn (W' := fun ρ z ↦ avgM W (up h m k j z) ρ h) hω₁ hM hW₁ (hB₁ κ)
    (y := y) (κ := κ) rfl
  have e : Dbw 1 (fun ρ z ↦ avgM W (up h m k j z) ρ h) κ (faceAverage h m k j W B κ)
        (y + unit _ κ) -
      ((2 * h + 1 : ℕ) : ℂ) • QpStep h m k j W (Dbw 1 W κ (B κ)) (y + unit _ κ) =
      Ad (u (up h m k j (y + unit _ κ)))
        (Dbw 1 V' κ (faceAverage h m k j V v κ) (y + unit _ κ) -
          ((2 * h + 1 : ℕ) : ℂ) • QpStep h m k j V (Dbw 1 V κ (v κ)) (y + unit _ κ)) := by
    rw [hQ]
    simp only [Dbw, _root_.inv_one, one_smul, Config.val, Bool.false_eq_true, ite_false, Ad_sub,
      Ad_smul, add_sub_cancel_right, hF, hF', hM₁, mul_inv_rev, inv_inv, ← Ad_mul,
      mul_assoc, inv_mul_cancel, mul_one]
  rw [e, SupportCont.opNorm_Ad_unitary (hu _)] at key
  exact key.trans_eq (by ring)

/-! ### The local relation of the divergence -/

/-- **The local relation of the divergence** (Supplement, `lem:divergence-relations`,
`eq:divergence-relation`). There are numbers `c > 0` and `C`, which depend on `N` and `L = 2h + 1`
only, with the following property. Let `V` be a gauge field of `T^{(j)}`, of the spacing `a`, whose
plaquettes in the boxes of the bonds of `T^{(j+1)}` which end at `y` are at most `ω ≤ c`, let `V'`
be equal to the average `M(V)` on these bonds, and `‖v‖ ≤ M` on the bonds which start in the boxes.
Then, with `𝔢(v) = Q(V)v - 𝖥(V)v`,
`‖(D*_{V'}Q(V)v - Q'(V)D*_V v - D*_{V'}𝔢(v))(y)‖ ≤ C ω |a|⁻¹ M`. -/
theorem exists_norm_Ds1_sub_le (N h : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ {m k j : ℕ}, j < k → 4 * h + 4 ≤ nn h m k j →
      ∀ {V : Config N (nn h m k j)}, V.IsGaugeField → ∀ {V' : Config N (nn h m k (j + 1))}
        {v : Form1 N (nn h m k j)} {y : Site (nn h m k (j + 1))} (a : ℂ) {ω M : ℝ},
      0 ≤ ω → ω ≤ c → 0 ≤ M →
      (∀ κ, PlaqBoundHS V (boxR (up h m k j (y - unit _ κ)) (loD h) (hiD h κ κ)) ω) →
      (∀ κ, V' κ (y - unit _ κ) = avgM V (up h m k j (y - unit _ κ)) κ h) →
      (∀ κ, ∀ z ∈ boxR (up h m k j (y - unit _ κ)) (loD h) (hiD h κ κ), ‖v κ z‖ ≤ M) →
      ‖Ds1 (a * (2 * h + 1 : ℕ)) V' (Qstep h m k j V v) y - QpStep h m k j V (Ds1 a V v) y -
          Ds1 (a * (2 * h + 1 : ℕ)) V' (Qstep h m k j V v - faceAverage h m k j V v) y‖ ≤
        C * ω * ‖a‖⁻¹ * M := by
  obtain ⟨c, C, hc, hC, H⟩ := exists_norm_flux_le N h
  refine ⟨c, 4 * C, hc, by positivity, ?_⟩
  intro m k j hj hn V hV V' v y a ω M hω hωc hM hP hV' hv
  have hL : ((2 * h + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hL₁ : (1 : ℝ) ≤ (2 * h + 1 : ℕ) := by exact_mod_cast Nat.succ_pos (2 * h)
  have hDs {n : ℕ} [NeZero n] (b : ℂ) (U : Config N n) (A : Form1 N n) (z : Site n) :
      Ds1 b U A z = ∑ κ, b⁻¹ • Dbw 1 U κ (A κ) z := by
    simp only [Ds1, Dbw, _root_.inv_one, one_smul]
  have hQ : QpStep h m k j V (Ds1 a V v) y =
      ∑ κ, a⁻¹ • QpStep h m k j V (Dbw 1 V κ (v κ)) y := by
    have : Ds1 a V v = ∑ κ, a⁻¹ • Dbw 1 V κ (v κ) := by
      funext z
      rw [hDs, Finset.sum_apply]
      rfl
    rw [this, map_sum, Finset.sum_apply]
    simp only [map_smul, Pi.smul_apply]
  have e : Ds1 (a * (2 * h + 1 : ℕ)) V' (Qstep h m k j V v) y - QpStep h m k j V (Ds1 a V v) y -
      Ds1 (a * (2 * h + 1 : ℕ)) V' (Qstep h m k j V v - faceAverage h m k j V v) y =
      ∑ κ, (a * (2 * h + 1 : ℕ))⁻¹ • (Dbw 1 V' κ (faceAverage h m k j V v κ) y -
        ((2 * h + 1 : ℕ) : ℂ) • QpStep h m k j V (Dbw 1 V κ (v κ)) y) := by
    rw [hQ, hDs, hDs, ← sum_sub_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun κ _ ↦ ?_
    have h₁ : a⁻¹ • QpStep h m k j V (Dbw 1 V κ (v κ)) y = (a * (2 * h + 1 : ℕ))⁻¹ •
        ((2 * h + 1 : ℕ) : ℂ) • QpStep h m k j V (Dbw 1 V κ (v κ)) y := by
      rw [smul_smul, mul_inv, mul_assoc, inv_mul_cancel₀ hL, mul_one]
    rw [h₁, ← smul_sub, ← smul_sub]
    congr 1
    simp only [Dbw, _root_.inv_one, one_smul, Pi.sub_apply, Ad_sub]
    abel
  rw [e]
  have hκ (κ : Fin 4) : ‖(a * (2 * h + 1 : ℕ))⁻¹ • (Dbw 1 V' κ (faceAverage h m k j V v κ) y -
      ((2 * h + 1 : ℕ) : ℂ) • QpStep h m k j V (Dbw 1 V κ (v κ)) y)‖ ≤ ‖a‖⁻¹ * (C * ω * M) := by
    have := H hj hn hV hω hωc hM (hP κ) (hV' κ) (hv κ)
    rw [sub_add_cancel] at this
    rw [norm_smul, norm_inv, norm_mul, Complex.norm_natCast, mul_inv]
    refine mul_le_mul (mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ hL₁)) this
      (norm_nonneg _) (by positivity)
  refine (norm_sum_le_of_le _ fun κ _ ↦ hκ κ).trans_eq ?_
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-! ### The form of the correction -/

/-- **The form of `𝔢(v)`** (Supplement, `lem:divergence-relations`). There are numbers `c > 0` and
`C`, which depend on `N` and `L = 2h + 1` only, with the following property. Let `V` be a gauge
field of `T^{(j)}`, of the spacing `a ≠ 0`, whose plaquettes in the box of the bond `(y, κ)` of
`T^{(j+1)}` are at most `ω ≤ c`, and `‖v‖ ≤ M` on the bonds of this box. Then
`‖𝔢(v)(y, κ) - Σ_s k(y, s) (∇_{V,κ} v_κ)(s)‖ ≤ C ω M`, with `𝔢(v) = Q(V)v - 𝖥(V)v` and
`k(y, s) = a w(y, s) Ad_{V(τ_s)}`, `w = lineCoeff κ` (`sum_norm_lineCoeff_le`,
`mem_readers_of_lineCoeff_ne_zero`) and `τ_s` the axial path from the centre of the block. -/
theorem exists_norm_Qstep_sub_faceAverage_sub_le (N h : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ {m k j : ℕ}, j < k → 4 * h + 4 ≤ nn h m k j →
      ∀ {V : Config N (nn h m k j)}, V.IsGaugeField → ∀ {v : Form1 N (nn h m k j)} {κ : Fin 4}
        {y : Site (nn h m k (j + 1))} {a : ℂ} {ω M : ℝ}, a ≠ 0 → 0 ≤ ω → ω ≤ c → 0 ≤ M →
      PlaqBoundHS V (boxR (up h m k j y) (loD h) (hiD h κ κ)) ω →
      (∀ ρ z, z ∈ boxR (up h m k j y) (loD h) (hiD h κ κ) →
        z + unit _ ρ ∈ boxR (up h m k j y) (loD h) (hiD h κ κ) → ‖v ρ z‖ ≤ M) →
      ‖(Qstep h m k j V v - faceAverage h m k j V v) κ y -
          ∑ s, (a * lineCoeff κ y s) • Ad (uG V (up h m k j y) h s) (Dfw a V κ (v κ) s)‖ ≤
        C * ω * M := by
  obtain ⟨c₁, C₁, hc₁, hC₁, hQ⟩ := exists_norm_Qstep_sub_Qstep_one_le N h
  obtain ⟨c₂, C₂, hc₂, hC₂, hF⟩ := exists_norm_faceAverage_sub_le N h
  obtain ⟨c', hc', hω'⟩ :=
    exists_axialGauge_threshold N h (lt_min (lt_min hc₁ hc₂) one_half_pos)
  set K : ℝ := (8 * h + 2 : ℕ) * Real.sqrt N with hK
  have hK₀ : 0 ≤ K := by positivity
  refine ⟨c', (C₁ + C₂ + (2 * h + 1 : ℕ) * 4) * K, hc', by positivity, ?_⟩
  intro m k j hj hn V hV v κ y a ω M ha hω hωc hM hP hv
  obtain ⟨hω₀, hω₄⟩ := hω' ω hω hωc
  set R := boxR (up h m k j y) (loD h) (hiD h κ κ)
  obtain ⟨W, B, hW, hW₁, hB', hB₁⟩ := exists_axialGauge_form hn hV hω hP hM
    (fun ρ ↦ {z | z ∈ R ∧ z + unit _ ρ ∈ R}) fun ρ z hz ↦ hv ρ z hz.1 hz.2
  set u := uG V (up h m k j y) h
  rw [← mul_assoc, ← hK] at hW₁ hω₀
  have hω₁ : K * ω ≤ c₁ := (hω₀.trans (min_le_left _ _)).trans (min_le_left _ _)
  have hω₂ : K * ω ≤ c₂ := (hω₀.trans (min_le_left _ _)).trans (min_le_right _ _)
  have hω₃ : K * ω ≤ 1 / 2 := hω₀.trans (min_le_right _ _)
  have hu (z) : (u z : Matrix (Fin N) (Fin N) ℂ) ∈ Matrix.unitaryGroup (Fin N) ℂ :=
    hol_unitary' V hV _
  have hu₀ : u (up h m k j y) = 1 := uG_base V hn _
  have hB {ρ z} (hz : z ∈ R) (hz' : z + unit _ ρ ∈ R) : B ρ z = Ad (u z) (v ρ z) :=
    hB' ρ z ⟨hz, hz'⟩
  have h₀ : RegB (up h m k j y) h ⊆ R := regB_subset_boxR _ κ
  -- the three terms in the axial gauge
  have e₁ : Qstep h m k j V v κ y = Qstep h m k j W B κ y := by
    rw [Qstep_apply, Qstep_apply, Qlin_eq_of_gauge (by omega) hV hu hω₄ hP hW h₀
      (regB_cPlus_subset_boxR _ κ) fun _ _ ↦ hB, hu₀, Ad_one]
  have e₂ : faceAverage h m k j V v κ y = faceAverage h m k j W B κ y := by
    rw [faceAverage_eq_of_gauge hn hV hu hω₄ hP hW h₀ fun z hz ↦ hB (h₀ hz) ?_, hu₀, Ad_one]
    obtain ⟨w, hw, rfl⟩ := hz
    simpa using ofs_mem_boxR (y := up h m k j y) (κ := κ) hw (i := 1) (by omega)
  have e₃ : ∑ s, (a * lineCoeff κ y s) • Ad (u s) (Dfw a V κ (v κ) s) =
      ∑ s, lineCoeff κ y s • Dfw 1 W κ (B κ) s := by
    refine sum_congr rfl fun s _ ↦ ?_
    by_cases hs : lineCoeff κ y s = 0
    · rw [hs, mul_zero, zero_smul, zero_smul]
    obtain ⟨x, i, hi, rfl⟩ := exists_of_lineCoeff_ne_zero hs
    have hz (l : ℕ) (hl : l ≤ 2 * h + 1) := ofs_mem_boxR (y := up h m k j y) (κ := κ)
      (offP_inM h x) hl
    have h₁ := hz i (by omega)
    have h₂ := hz (i + 1) (by omega)
    have h₃ := hz (i + 1 + 1) (by omega)
    rw [succ_nsmul, ← add_assoc] at h₂ h₃
    rw [succ_nsmul, ← add_assoc] at h₃
    rw [mul_comm, mul_smul]
    congr 1
    simp only [Dfw, _root_.inv_one, one_smul, hB h₁ h₂, hB h₂ h₃, ← hW κ _ h₁ h₂, Config.gauge,
      Ad_gauge, Ad_smul, Ad_sub, smul_smul, mul_inv_cancel₀ ha]
  -- the comparison with the trivial configuration
  have hD (s) : ‖Dfw 1 W κ (B κ) s - Dfw 1 1 κ (B κ) s‖ ≤ 4 * (K * ω) * M := by
    have e : Dfw 1 W κ (B κ) s - Dfw 1 1 κ (B κ) s =
        Ad (W κ s) (B κ (s + unit _ κ)) - B κ (s + unit _ κ) := by simp [Dfw]
    rw [e]
    exact (norm_Ad_sub_le_of_norm_sub_one_le _ _ (hW₁ _ _) hω₃).trans
      (mul_le_mul_of_nonneg_left (hB₁ _ _) (by positivity))
  have h₃ : ‖∑ s, lineCoeff κ y s • (Dfw 1 W κ (B κ) s - Dfw 1 1 κ (B κ) s)‖ ≤
      (2 * h + 1 : ℕ) * (4 * (K * ω) * M) := by
    refine (norm_sum_le_of_le _ fun s _ ↦ (norm_smul_le _ _).trans
      (mul_le_mul_of_nonneg_left (hD s) (norm_nonneg _))).trans ?_
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (sum_norm_lineCoeff_le κ y) (by positivity)
  have e : (Qstep h m k j V v - faceAverage h m k j V v) κ y -
      ∑ s, (a * lineCoeff κ y s) • Ad (u s) (Dfw a V κ (v κ) s) =
      (Qstep h m k j W B κ y - Qstep h m k j 1 B κ y) -
        (faceAverage h m k j W B κ y - faceAverage h m k j 1 B κ y) -
        ∑ s, lineCoeff κ y s • (Dfw 1 W κ (B κ) s - Dfw 1 1 κ (B κ) s) := by
    simp only [Pi.sub_apply, smul_sub, sum_sub_distrib]
    rw [← Qstep_one_sub_faceAverage_one, e₁, e₂, e₃]
    abel
  rw [e]
  refine (norm_sub_le_of_le (norm_sub_le_of_le (hQ hn hω₁ hM hW₁ hB₁ κ y)
    (hF hn hω₂ hM hW₁ (hB₁ κ) y).1) h₃).trans_eq ?_
  ring

end MultiscaleAverages

end CoreLean
