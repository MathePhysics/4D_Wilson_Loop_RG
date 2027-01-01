module

public import CoreLean.WilsonLoop.Core.BoxFrameField
public import CoreLean.WilsonLoop.Core.CollarFlow
public import CoreLean.WilsonLoop.Core.ChainFieldDecay
public import CoreLean.WilsonLoop.Core.LogMoveField
public import CoreLean.WilsonLoop.Core.ProductForm
public import CoreLean.WilsonLoop.Core.ReferenceFieldLemmas

/-!
# The field of the move of a link of a chain

In `lem:chain-link` the data of a link are written as the averages of one move of the base: the field `𝒜` of this move
satisfies `e^{ia₀𝒜} = e^{ia₀χ𝐇}e^{ia₀𝒜°}e^{ia₀𝔄}` on every bond.  It is the form of the product of `χ𝐇` with the form of the
product of `𝒜°` and `𝔄`.  This file has its size on a bond and the first bound of `eq:link-bounds`,
`n_𝒜(x) ≤ 2(n_𝔄(x) + n_{𝒜°}(x)) + C n^∂_𝐇(x)`.

At a site of `S_∂` the number `N(χ𝐇; x)` is at most `2N(𝐇; x)`, because `a_n‖∂χ‖_∞ ≤ 1`.  At the other sites of `Y'^+` the
function `χ` vanishes, also at the neighbours, so that `N(χ𝐇; x) = 0`.

## Main statements

* `CoreLean.WilsonLoop.linkMove`: the field `𝒜`.
* `CoreLean.WilsonLoop.LocalisedSetting.weightedUnitNorm_linkMove_le`: the first bound of `eq:link-bounds`.

## References

* Core `lem:chain-link`, `eq:link-bounds`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks SmallFieldBlocks SequenceIndex LatticeKappa Transports

variable {N : ℕ} {S : Scales}

/-- **The field `𝒜` of a link** (Core, `lem:chain-link`): `e^{ia₀𝒜} = e^{ia₀χ𝐇}e^{ia₀𝒜°}e^{ia₀𝔄}`. -/
def linkMove (χ : Site S.size → ℝ) (J : LinkArgument N S) : Form1 N S.size :=
  movedForm (S.spacing 0) (fun μ x ↦ (χ x : ℂ) • J.outer μ x) (movedForm (S.spacing 0) J.inner J.fluctuation)

variable {χ : Site S.size → ℝ} {J : LinkArgument N S}

/-- The cut-off does not increase the field. -/
theorem norm_cutoff_smul_le {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (X : Matrix (Fin N) (Fin N) ℂ) :
    ‖(t : ℂ) • X‖ ≤ ‖X‖ := by
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ht.1]
  exact mul_le_of_le_one_left (norm_nonneg _) ht.2

section Bond

variable {μ : Fin 4} {x : Site S.size}

/-- The form of a product has its values in `𝔤^c` where the two fields have and are small. -/
theorem movedForm_mem_lieC {G : GaugeGroup N} (hG : G.LieInput) {A A' : Form1 N S.size} (hA : A μ x ∈ G.lieC)
    (hA' : A' μ x ∈ G.lieC) (hn : S.spacing 0 * ‖A μ x‖ ≤ 1 / 64) (hn' : S.spacing 0 * ‖A' μ x‖ ≤ 1 / 64) :
    movedForm (S.spacing 0) A A' μ x ∈ G.lieC := by
  have hs (B : Matrix (Fin N) (Fin N) ℂ) : ‖(S.spacing 0 : ℂ) • B‖ = S.spacing 0 * ‖B‖ := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (S.spacing_pos 0).le]
  rw [movedForm_apply]
  exact (G.lieCSubmodule hG).smul_mem _ (psi_mem_lieC hG ((G.lieCSubmodule hG).smul_mem _ hA)
    ((G.lieCSubmodule hG).smul_mem _ hA') (by rw [hs]; linarith only [hn]) (by rw [hs]; linarith only [hn']))

/-- The size of `𝒜` at a bond, by the three fields. -/
theorem mul_norm_linkMove_le
    (h : S.spacing 0 * (‖(χ x : ℂ) • J.outer μ x‖ + ‖J.inner μ x‖ + ‖J.fluctuation μ x‖) ≤ 1 / 1024) :
    S.spacing 0 * ‖linkMove χ J μ x‖ ≤
      4 * (S.spacing 0 * (‖(χ x : ℂ) • J.outer μ x‖ + ‖J.inner μ x‖ + ‖J.fluctuation μ x‖)) := by
  have h₀ := (S.spacing_pos 0).le
  have k₁ := mul_nonneg h₀ (norm_nonneg ((χ x : ℂ) • J.outer μ x))
  have k₂ := mul_nonneg h₀ (norm_nonneg (J.inner μ x))
  have k₃ := mul_nonneg h₀ (norm_nonneg (J.fluctuation μ x))
  rw [mul_add, mul_add] at h ⊢
  have h₁ := mul_norm_movedForm_le (S := S) (x := x) (μ := μ) (A := J.inner) (A' := J.fluctuation) le_rfl le_rfl le_rfl
    (by linarith only [h, k₁, k₃]) (by linarith only [h, k₁, k₂])
  have h₂ := mul_norm_movedForm_le (S := S) (x := x) (μ := μ) (A := fun μ x ↦ (χ x : ℂ) • J.outer μ x)
    (A' := movedForm (S.spacing 0) J.inner J.fluctuation) le_rfl le_rfl h₁
    (by linarith only [h, k₂, k₃]) (by linarith only [h, k₁])
  refine h₂.trans ?_
  linarith only [k₁]

/-- `e^{ia₀𝒜} = e^{ia₀χ𝐇}e^{ia₀𝒜°}e^{ia₀𝔄}` at a bond where the fields are small. -/
theorem expU_linkMove
    (h : S.spacing 0 * (‖(χ x : ℂ) • J.outer μ x‖ + ‖J.inner μ x‖ + ‖J.fluctuation μ x‖) ≤ 1 / 1024) :
    expU ((Complex.I * (S.spacing 0 : ℂ)) • linkMove χ J μ x) =
      expU ((Complex.I * (S.spacing 0 : ℂ)) • (χ x : ℂ) • J.outer μ x) *
        expU ((Complex.I * (S.spacing 0 : ℂ)) • J.inner μ x) *
          expU ((Complex.I * (S.spacing 0 : ℂ)) • J.fluctuation μ x) := by
  have h₀ := (S.spacing_pos 0).le
  have k₁ := mul_nonneg h₀ (norm_nonneg ((χ x : ℂ) • J.outer μ x))
  have k₂ := mul_nonneg h₀ (norm_nonneg (J.inner μ x))
  have k₃ := mul_nonneg h₀ (norm_nonneg (J.fluctuation μ x))
  rw [mul_add, mul_add] at h
  have h₁ := mul_norm_movedForm_le (S := S) (x := x) (μ := μ) (A := J.inner) (A' := J.fluctuation) le_rfl le_rfl le_rfl
    (by linarith only [h, k₁, k₃]) (by linarith only [h, k₁, k₂])
  rw [linkMove, expU_movedForm (by linarith only [h, k₂, k₃]) (by linarith only [h₁, h, k₁]),
    expU_movedForm (by linarith only [h, k₁, k₃]) (by linarith only [h, k₁, k₂]), mul_assoc]

/-- The values of `𝒜` are in `𝔤^c`. -/
theorem linkMove_mem_lieC {G : GaugeGroup N} (hG : G.LieInput) (h₁ : J.outer μ x ∈ G.lieC) (h₂ : J.inner μ x ∈ G.lieC)
    (h₃ : J.fluctuation μ x ∈ G.lieC)
    (h : S.spacing 0 * (‖(χ x : ℂ) • J.outer μ x‖ + ‖J.inner μ x‖ + ‖J.fluctuation μ x‖) ≤ 1 / 1024) :
    linkMove χ J μ x ∈ G.lieC := by
  have h₀ := (S.spacing_pos 0).le
  have k₁ := mul_nonneg h₀ (norm_nonneg ((χ x : ℂ) • J.outer μ x))
  have k₂ := mul_nonneg h₀ (norm_nonneg (J.inner μ x))
  have k₃ := mul_nonneg h₀ (norm_nonneg (J.fluctuation μ x))
  rw [mul_add, mul_add] at h
  have hs := mul_norm_movedForm_le (S := S) (x := x) (μ := μ) (A := J.inner) (A' := J.fluctuation) le_rfl le_rfl le_rfl
    (by linarith only [h, k₁, k₃]) (by linarith only [h, k₁, k₂])
  exact movedForm_mem_lieC hG ((G.lieCSubmodule hG).smul_mem _ h₁)
    (movedForm_mem_lieC hG h₂ h₃ (by linarith only [h, k₁, k₃]) (by linarith only [h, k₁, k₂]))
    (by linarith only [h, k₂, k₃]) (by linarith only [hs, h, k₁])

/-- The values of `𝒜` are in `𝔤`, if those of the three fields are. -/
theorem linkMove_mem_lie {G : GaugeGroup N} (hG : G.LieInput) (h₁ : J.outer μ x ∈ G.lie) (h₂ : J.inner μ x ∈ G.lie)
    (h₃ : J.fluctuation μ x ∈ G.lie)
    (h : S.spacing 0 * (‖(χ x : ℂ) • J.outer μ x‖ + ‖J.inner μ x‖ + ‖J.fluctuation μ x‖) ≤ 1 / 1024) :
    linkMove χ J μ x ∈ G.lie := by
  have h₀ := (S.spacing_pos 0).le
  have k₁ := mul_nonneg h₀ (norm_nonneg ((χ x : ℂ) • J.outer μ x))
  have k₂ := mul_nonneg h₀ (norm_nonneg (J.inner μ x))
  have k₃ := mul_nonneg h₀ (norm_nonneg (J.fluctuation μ x))
  rw [mul_add, mul_add] at h
  have hs := mul_norm_movedForm_le (S := S) (x := x) (μ := μ) (A := J.inner) (A' := J.fluctuation) le_rfl le_rfl le_rfl
    (by linarith only [h, k₁, k₃]) (by linarith only [h, k₁, k₂])
  exact movedForm_mem_lie hG (S.spacing_pos 0) (G.smul_mem_lie h₁ (χ x))
    (movedForm_mem_lie hG (S.spacing_pos 0) h₂ h₃ (by linarith only [h, k₁])) (by linarith only [hs, h, k₁, k₂, k₃])

/-- The field `𝒜` is holomorphic in the three fields. -/
theorem analyticAt_linkMove {𝓔 : Type*} [NormedAddCommGroup 𝓔] [NormedSpace ℂ 𝓔] {J : 𝓔 → LinkArgument N S} {p : 𝓔}
    (h₁ : AnalyticAt ℂ (fun q ↦ (J q).outer μ x) p) (h₂ : AnalyticAt ℂ (fun q ↦ (J q).inner μ x) p)
    (h₃ : AnalyticAt ℂ (fun q ↦ (J q).fluctuation μ x) p)
    (h : S.spacing 0 * (‖(χ x : ℂ) • (J p).outer μ x‖ + ‖(J p).inner μ x‖ + ‖(J p).fluctuation μ x‖) ≤ 1 / 1024) :
    AnalyticAt ℂ (fun q ↦ linkMove χ (J q) μ x) p := by
  have h₀ := (S.spacing_pos 0).le
  have k₁ := mul_nonneg h₀ (norm_nonneg ((χ x : ℂ) • (J p).outer μ x))
  have k₂ := mul_nonneg h₀ (norm_nonneg ((J p).inner μ x))
  have k₃ := mul_nonneg h₀ (norm_nonneg ((J p).fluctuation μ x))
  rw [mul_add, mul_add] at h
  have hs := mul_norm_movedForm_le (S := S) (x := x) (μ := μ) (A := (J p).inner) (A' := (J p).fluctuation) le_rfl le_rfl
    le_rfl (by linarith only [h, k₁, k₃]) (by linarith only [h, k₁, k₂])
  have hl := Real.log_two_gt_d9
  exact analyticAt_movedForm (S.spacing_pos 0) (A := fun q μ x ↦ (χ x : ℂ) • (J q).outer μ x)
    (𝔄 := fun q ↦ movedForm (S.spacing 0) (J q).inner (J q).fluctuation) h₁.fun_const_smul
    (analyticAt_movedForm (S.spacing_pos 0) h₂ h₃ (by linarith only [h, k₁, hl]))
    (by linarith only [hs, h, k₁, k₂, k₃, hl])

end Bond

/-! ### The norm of `χ𝐇` at a site -/

/-- **`N(χ𝐇; x) ≤ 2N(𝐇; x)`**, if `χ` has its values in `[0, 1]` and its differences at `x` are at most `a₀/a`. -/
theorem unitNorm_cutoff_smul_le {U : Config N S.size} {H : Form1 N S.size} {a : ℝ} (ha : 0 < a) {x : Site S.size}
    (h₀ : χ x ∈ Set.Icc (0 : ℝ) 1) (h₁ : ∀ ν, χ (x + unit S.size ν) ∈ Set.Icc (0 : ℝ) 1)
    (hd : ∀ ν, a * |χ (x + unit S.size ν) - χ x| ≤ S.spacing 0) :
    unitNorm U (fun μ x ↦ (χ x : ℂ) • H μ x) a x ≤ 2 * unitNorm U H a x := by
  have hs := S.spacing_pos 0
  have hval : ‖fun μ ↦ (χ x : ℂ) • H μ x‖ ≤ ‖fun μ ↦ H μ x‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun μ ↦
      (norm_cutoff_smul_le h₀ _).trans (norm_le_pi_norm (fun μ ↦ H μ x) μ)
  have hgrad : a * ‖fun i ↦ gradU (S.spacing 0 : ℂ) U (fun μ x ↦ (χ x : ℂ) • H μ x) i x‖ ≤
      a * ‖fun i ↦ gradU (S.spacing 0 : ℂ) U H i x‖ + ‖fun μ ↦ H μ x‖ := by
    rw [← le_div_iff₀' ha]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ (le_div_iff₀' ha).2 ?_
    have e : gradU (S.spacing 0 : ℂ) U (fun μ x ↦ (χ x : ℂ) • H μ x) i x =
        (χ (x + unit S.size i.1) : ℂ) • gradU (S.spacing 0 : ℂ) U H i x +
          ((S.spacing 0 : ℂ)⁻¹ * ((χ (x + unit S.size i.1) - χ x : ℝ) : ℂ)) • H i.2 x := by
      simp only [gradU, Dfw, Ad_smul, Complex.ofReal_sub]
      module
    have n₁ : ‖((S.spacing 0 : ℂ)⁻¹ * ((χ (x + unit S.size i.1) - χ x : ℝ) : ℂ)) • H i.2 x‖ =
        (S.spacing 0)⁻¹ * |χ (x + unit S.size i.1) - χ x| * ‖H i.2 x‖ := by
      rw [norm_smul, norm_mul, norm_inv, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hs.le,
        Real.norm_eq_abs]
    have n₂ : a * ((S.spacing 0)⁻¹ * |χ (x + unit S.size i.1) - χ x| * ‖H i.2 x‖) ≤ ‖H i.2 x‖ := by
      have h₂ : (S.spacing 0)⁻¹ * (a * |χ (x + unit S.size i.1) - χ x|) ≤ 1 := by
        rw [inv_mul_le_iff₀ hs, mul_one]; exact hd i.1
      calc _ = (S.spacing 0)⁻¹ * (a * |χ (x + unit S.size i.1) - χ x|) * ‖H i.2 x‖ := by ring
        _ ≤ _ := mul_le_of_le_one_left (norm_nonneg _) h₂
    rw [e]
    refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) ha.le).trans ?_
    rw [mul_add, n₁]
    exact add_le_add (mul_le_mul_of_nonneg_left ((norm_cutoff_smul_le (h₁ i.1) _).trans
      (norm_le_pi_norm (fun i ↦ gradU (S.spacing 0 : ℂ) U H i x) i)) ha.le)
      (n₂.trans (norm_le_pi_norm (fun μ ↦ H μ x) i.2))
  unfold unitNorm
  have h₂ := mul_le_mul_of_nonneg_left hval ha.le
  have h₃ := mul_le_mul_of_nonneg_left hgrad ha.le
  have h₄ : 0 ≤ a ^ 2 * ‖fun i ↦ gradU (S.spacing 0 : ℂ) U H i x‖ := by positivity
  linarith only [h₂, h₃, h₄]

/-- `N(χ𝐇; x) = 0`, if `χ` vanishes at `x` and its neighbours. -/
theorem unitNorm_cutoff_smul_eq_zero {U : Config N S.size} {H : Form1 N S.size} {a : ℝ} {x : Site S.size}
    (h₀ : χ x = 0) (h₁ : ∀ ν, χ (x + unit S.size ν) = 0) :
    unitNorm U (fun μ x ↦ (χ x : ℂ) • H μ x) a x = 0 := by
  have e₁ : (fun μ ↦ (χ x : ℂ) • H μ x) = 0 := funext fun μ ↦ by rw [h₀, Complex.ofReal_zero, zero_smul]; rfl
  have e₂ : (fun i ↦ gradU (S.spacing 0 : ℂ) U (fun μ x ↦ (χ x : ℂ) • H μ x) i x) = 0 := funext fun i ↦ by
    simp only [gradU, Dfw, h₀, h₁, Complex.ofReal_zero, zero_smul, BlockAverageTransports.Ad_zero, sub_zero, smul_zero,
      Pi.zero_apply]
  rw [unitNorm, e₁, e₂, norm_zero, norm_zero, mul_zero, mul_zero, add_zero]

/-! ### The first bound of `eq:link-bounds` -/

namespace LocalisedSetting

variable {G : GaugeGroup N} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ}

/-- At the sites of `Y'^+` the norm of `χ𝐇` is at most twice that of `𝐇` at a site of `S_∂`, and zero at the others. -/
theorem IsBoundaryCutoff.unitNorm_le {𝔖 : LocalisedSetting he R he' R'} {M₁ n : ℕ} {Y₀ : Finset (Site S.size)}
    (hχ : 𝔖.IsBoundaryCutoff M₁ n Y₀ χ) (hΩ : 𝔖.D.Ω (n + 1) = ∅) (hX : ∀ x ∈ 𝔖.Y, ∀ z, dinf z x ≤ 3 → z ∈ 𝔖.X)
    (U : Config N S.size) (H : Form1 N S.size) {y : Site S.size} (hy : y ∈ 𝔖.plusSites) :
    y ∈ 𝔖.boundarySites n Y₀ ∧
        unitNorm U (fun μ x ↦ (χ x : ℂ) • H μ x) (𝔖.D.spacingAt y) y ≤ 2 * unitNorm U H (𝔖.D.spacingAt y) y ∨
      unitNorm U (fun μ x ↦ (χ x : ℂ) • H μ x) (𝔖.D.spacingAt y) y = 0 := by
  have hyX : y ∈ 𝔖.X := (Finset.mem_inter.1 hy).1
  obtain ⟨x, hx, hyx⟩ := mem_siteNbhd.1 (Finset.mem_inter.1 hy).2
  have hn (ν : Fin 4) : dinf (y + unit S.size ν) y ≤ 1 := dinf_add_unit y ν
  have hyν (ν : Fin 4) : y + unit S.size ν ∈ 𝔖.X := hX x hx _ (by
    have h₁ := dinf_triangle (y + unit S.size ν) y x
    have h₂ := hn ν
    omega)
  by_cases hyS : y ∈ siteNbhd Y₀ᶜ (6 * S.L ^ e' * S.L ^ n)
  · refine Or.inl ⟨Finset.mem_inter.2 ⟨hy, hyS⟩, unitNorm_cutoff_smul_le (𝔖.D.spacingAt_pos y) (hχ.mem_Icc y hyX)
      (fun ν ↦ hχ.mem_Icc _ (hyν ν)) fun ν ↦ ?_⟩
    have h₁ := hχ.le_one (ν, y) (mem_bondsIn.2 ⟨hyX, hyν ν⟩)
    have h₂ : 𝔖.D.toDomSeq.sc y ≤ n := 𝔖.D.sc_le_of_notMem (by rw [hΩ]; exact Finset.notMem_empty y)
    have h₃ : 𝔖.D.spacingAt y = (S.L : ℝ) ^ 𝔖.D.toDomSeq.sc y * S.spacing 0 := S.spacing_eq_pow_mul _
    have h₄ : (S.L : ℝ) ^ 𝔖.D.toDomSeq.sc y ≤ (S.L : ℝ) ^ n :=
      pow_le_pow_right₀ (by exact_mod_cast S.L_pos) h₂
    have h₅ := (mul_le_mul_of_nonneg_right h₄ (abs_nonneg (χ (y + unit S.size ν) - χ y))).trans h₁
    have h₆ := mul_le_mul_of_nonneg_right h₅ (S.spacing_pos 0).le
    rw [h₃]
    linarith only [h₆]
  · refine Or.inr (unitNorm_cutoff_smul_eq_zero (hχ.eq_zero y hyX fun h ↦ hyS
      (siteNbhd_mono subset_rfl (Nat.sub_le _ 1) h)) fun ν ↦ hχ.eq_zero _ (hyν ν) fun h ↦ hyS ?_)
    obtain ⟨z, hz, hyz⟩ := mem_siteNbhd.1 h
    refine mem_siteNbhd.2 ⟨z, hz, ?_⟩
    have h₁ := dinf_triangle y (y + unit S.size ν) z
    have h₂ : dinf y (y + unit S.size ν) ≤ 1 := (dinf_comm _ _).trans_le (dinf_add_unit y ν)
    have h₃ : 0 < 6 * S.L ^ e' * S.L ^ n :=
      Nat.mul_pos (Nat.mul_pos (by norm_num) (Nat.pow_pos S.L_pos)) (Nat.pow_pos S.L_pos)
    omega

/-- **The first bound of `eq:link-bounds`** (Core, `lem:chain-link`): `n_𝒜(x) ≤ 2(n_𝔄(x) + n_{𝒜°}(x)) + 4n^∂_𝐇(x)`, if the
three suprema are at most `s`, with `s e^{4Lδ} ≤ 1/1024`. -/
theorem weightedUnitNorm_linkMove_le [NeZero R'] {𝔖 : LocalisedSetting he R he' R'} {M₁ n : ℕ}
    {Y₀ : Finset (Site S.size)} (hχ : 𝔖.IsBoundaryCutoff M₁ n Y₀ χ) (hΩ : 𝔖.D.Ω (n + 1) = ∅)
    (hX : ∀ x ∈ 𝔖.Y, ∀ z, dinf z x ≤ 3 → z ∈ 𝔖.X) (hRM' : 2 * S.L ≤ R' * S.L ^ e') {U : Config N S.size}
    (hU : IsGField G U) {δ s : ℝ} (hδ : 0 ≤ δ) (hs : Real.exp (4 * S.L * δ) * s ≤ 1 / 1024)
    (h₁ : ∀ x ∈ 𝔖.Y, 𝔖.weightedUnitNorm δ U J.fluctuation x + 𝔖.weightedUnitNorm δ U J.inner x +
      𝔖.unitNormOn (𝔖.boundarySites n Y₀) δ U J.outer x ≤ s) (x : Site S.size) :
    𝔖.weightedUnitNorm δ U (linkMove χ J) x ≤
      2 * (𝔖.weightedUnitNorm δ U J.fluctuation x + 𝔖.weightedUnitNorm δ U J.inner x) +
        4 * 𝔖.unitNormOn (𝔖.boundarySites n Y₀) δ U J.outer x := by
  have n₁ (x : Site S.size) : 0 ≤ 𝔖.weightedUnitNorm δ U J.fluctuation x := weightedUnitNorm_nonneg
  have n₂ (x : Site S.size) : 0 ≤ 𝔖.weightedUnitNorm δ U J.inner x := weightedUnitNorm_nonneg
  have n₃ (x : Site S.size) : 0 ≤ 𝔖.unitNormOn (𝔖.boundarySites n Y₀) δ U J.outer x := unitNormOn_nonneg
  refine (weightedUnitNorm_le_iff (by linarith only [n₁ x, n₂ x, n₃ x])).2 fun y hy ↦ ?_
  have ha := 𝔖.D.spacingAt_pos y
  have ha₀ : S.spacing 0 ≤ 𝔖.D.spacingAt y := S.spacing_monotone (Nat.zero_le _)
  obtain ⟨p, hp, hyp⟩ := mem_siteNbhd.1 (Finset.mem_inter.1 hy).2
  have hdist : 𝔖.D'.siteDist p y ≤ 4 * (1 : ℕ) * S.L := by
    refine 𝔖.D'.siteDist_le_of_dinf_le (c := 1) hRM' ?_
    rw [dinf_comm, one_mul]
    exact hyp.trans (Nat.one_le_pow _ _ S.L_pos)
  have hE : 1 ≤ Real.exp (4 * S.L * δ) * Real.exp (-δ * 𝔖.D'.siteDist p y) := by
    rw [← Real.exp_add, Real.one_le_exp_iff]
    have h₂ := mul_le_mul_of_nonneg_left hdist hδ
    rw [Nat.cast_one, mul_one] at h₂
    linarith only [h₂]
  -- a term of a supremum at `p` bounds the norm at `y`
  have hterm {t v : ℝ} (ht : 0 ≤ t) (h : Real.exp (-δ * 𝔖.D'.siteDist p y) * t ≤ v) :
      t ≤ Real.exp (4 * S.L * δ) * v := by
    have h₂ := mul_le_mul_of_nonneg_left h (Real.exp_pos (4 * S.L * δ)).le
    have h₃ := mul_le_mul_of_nonneg_right hE ht
    rw [one_mul, mul_assoc] at h₃
    exact h₃.trans h₂
  have hsp {v : ℝ} (hv : v ≤ s) : Real.exp (4 * S.L * δ) * v ≤ 1 / 1024 :=
    (mul_le_mul_of_nonneg_left hv (Real.exp_pos _).le).trans hs
  have hsum := h₁ p hp
  have m₁ : unitNorm U J.fluctuation (𝔖.D.spacingAt y) y ≤ 1 / 1024 :=
    (hterm (unitNorm_nonneg ha.le) (le_weightedUnitNorm hy)).trans (hsp (by linarith only [hsum, n₂ p, n₃ p]))
  have m₂ : unitNorm U J.inner (𝔖.D.spacingAt y) y ≤ 1 / 1024 :=
    (hterm (unitNorm_nonneg ha.le) (le_weightedUnitNorm hy)).trans (hsp (by linarith only [hsum, n₁ p, n₃ p]))
  have i₁ : 0 ≤ unitNorm U J.fluctuation (𝔖.D.spacingAt y) y := unitNorm_nonneg ha.le
  have i₂ : 0 ≤ unitNorm U J.inner (𝔖.D.spacingAt y) y := unitNorm_nonneg ha.le
  have m₄ := unitNorm_movedForm_le_one_add_mul (A := J.inner) (A' := J.fluctuation) hU ha₀ (s := 1 / 1024) (by norm_num)
    m₂ m₁
  have t₁ : Real.exp (-δ * 𝔖.D'.siteDist x y) * unitNorm U J.fluctuation (𝔖.D.spacingAt y) y ≤
      𝔖.weightedUnitNorm δ U J.fluctuation x := le_weightedUnitNorm hy
  have t₂ : Real.exp (-δ * 𝔖.D'.siteDist x y) * unitNorm U J.inner (𝔖.D.spacingAt y) y ≤
      𝔖.weightedUnitNorm δ U J.inner x := le_weightedUnitNorm hy
  have hexp := Real.exp_pos (-δ * 𝔖.D'.siteDist x y)
  -- the bound by the norm of `χ𝐇`
  have key {h : ℝ} (hh : unitNorm U (fun μ x ↦ (χ x : ℂ) • J.outer μ x) (𝔖.D.spacingAt y) y ≤ h) (hh₀ : 0 ≤ h)
      (hh₁ : h ≤ 1 / 256) (ht : Real.exp (-δ * 𝔖.D'.siteDist x y) * h ≤
        2 * 𝔖.unitNormOn (𝔖.boundarySites n Y₀) δ U J.outer x) :
      Real.exp (-δ * 𝔖.D'.siteDist x y) * unitNorm U (linkMove χ J) (𝔖.D.spacingAt y) y ≤
        2 * (𝔖.weightedUnitNorm δ U J.fluctuation x + 𝔖.weightedUnitNorm δ U J.inner x) +
          4 * 𝔖.unitNormOn (𝔖.boundarySites n Y₀) δ U J.outer x := by
    have h₂ := unitNorm_movedForm_le_one_add_mul (A := fun μ x ↦ (χ x : ℂ) • J.outer μ x)
      (A' := movedForm (S.spacing 0) J.inner J.fluctuation) hU ha₀ (s := 1 / 256) (by norm_num) (hh.trans hh₁)
      (m₄.trans (by linarith only [m₁, m₂]))
    have h₃ : unitNorm U (linkMove χ J) (𝔖.D.spacingAt y) y ≤
        2 * h + 2 * (unitNorm U J.fluctuation (𝔖.D.spacingAt y) y + unitNorm U J.inner (𝔖.D.spacingAt y) y) := by
      refine h₂.trans ?_
      linarith only [m₄, hh, hh₀, i₁, i₂]
    have h₄ := mul_le_mul_of_nonneg_left h₃ hexp.le
    linarith only [h₄, ht, t₁, t₂]
  rcases hχ.unitNorm_le hΩ hX U J.outer hy with ⟨hyS, h₂⟩ | h₂
  · have hle (x : Site S.size) : Real.exp (-δ * 𝔖.D'.siteDist x y) * unitNorm U J.outer (𝔖.D.spacingAt y) y ≤
        𝔖.unitNormOn (𝔖.boundarySites n Y₀) δ U J.outer x := (unitNormOn_le_iff (n₃ x)).1 le_rfl y hyS
    have i₃ : 0 ≤ unitNorm U J.outer (𝔖.D.spacingAt y) y := unitNorm_nonneg ha.le
    have m₃ : unitNorm U J.outer (𝔖.D.spacingAt y) y ≤ 1 / 1024 :=
      (hterm i₃ (hle p)).trans (hsp (by linarith only [hsum, n₁ p, n₂ p]))
    exact key h₂ (by linarith only [i₃]) (by linarith only [m₃]) (by linarith only [hle x])
  · exact key h₂.le le_rfl (by norm_num) (by rw [mul_zero]; linarith only [n₃ x])

end LocalisedSetting

end CoreLean.WilsonLoop

end

end
