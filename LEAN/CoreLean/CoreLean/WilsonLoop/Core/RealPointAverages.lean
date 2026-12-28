module

public import CoreLean.Psi
public import CoreLean.WilsonLoop.Core.ExplicitRestrict
public import CoreLean.WilsonLoop.Core.PairLayerAverages
public import CoreLean.WilsonLoop.Core.RealPointMembership

@[expose] public section

/-!
# The averages of a pair and of its real point

The last statement of `lem:real-point` (Core, `BALABAN_CORE.tex`): two pairs of the sets at scale `n` with one gauge field `U`, of which the
second is real, have on a bond of `T^{(n)}` whose two blocks lie in the layer `n` of `X` averages with `M^n(𝐔) = e^{i𝔠}M^n(𝐔₀)` and
`‖𝔠‖ ≤ 3C'₃ρ_{1,n}`. Both averages are compared with that of `U` (`levels_moved_deviation`, which is `prop:relative-average-order`(vi)); the
averages depend only on the bonds of the two blocks, on which alone the pairs are given.
-/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceOperators RetainedGauge RetainedVariational PairConcrete LatticePaths
  SpaceStability MovedPlaquette RetainedSmallField MultiscaleAverages RelativeAverage RegularAverages LevelsBridge BoxGeometry
  AxialStraightLattice

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)

/-- The site of the two blocks of the bond `(y, y + e_μ)` of `T^{(n)}` with the coordinates `x`. -/
def bondBlockSite (S : SeqDom) (n : ℕ) (y : Site (nn (hS S) S.mT S.k n)) (x : Fin 4 → ℤ) : Site (SequenceAverages.N0 S) :=
  img (hS S) (baseOf (hS S) S.mT S.k (fun σ => (y σ).val) n 0) 0 x

/-- **The average of a pair against that of its gauge field** at a bond whose blocks lie in the layer `n` of the domain. -/
theorem exists_averaged_deviation (G : GaugeGroup N) (hGc : IsClosed G.mats) (h : ℕ) (hh : 1 ≤ h) :
    ∃ c K : ℝ, 0 < c ∧ 1 ≤ K ∧ ∀ S : SeqDom, hS S = h → 2 ≤ S.mT → ∀ {βd : ℝ} {Ω : ℕ → Set (Tor (ellT S.L S.mT))} {n : ℕ}, n ≤ S.k →
      ∀ {X : Set (Tor (ellT S.L S.mT))} {d ρ₀ ρ₁ : ℕ → ℝ} {CJ : ℝ} {Ub : Config N (SequenceAverages.N0 S)}
        {J : Form1 N (SequenceAverages.N0 S)} {U : Config N (SequenceAverages.N0 S)} {A' : Form1 N (SequenceAverages.N0 S)}
        {K₂ : Form2 N (SequenceAverages.N0 S)} {ψ : Form0 N (SequenceAverages.N0 S)} {p : Form1 N (SequenceAverages.N0 S)},
      ExplicitConditions S G βd Ω n X d ρ₀ ρ₁ CJ Ub J U A' K₂ ψ p → 0 ≤ d n → d n ≤ 1 → 0 ≤ ρ₀ n → 0 ≤ ρ₁ n → ρ₀ n ≤ c → ρ₁ n ≤ c →
      ∀ (μ : Fin 4) (y : Site (nn (hS S) S.mT S.k n)),
        (∀ x, Rg (hS S) n μ 0 x → S.ef (bondBlockSite S n y x) ∈ X ∩ Ω n) →
        ‖((averaged S Ub n μ y : Matrix (Fin N) (Fin N) ℂ) * ((averaged S U n μ y)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ)) - 1‖ ≤ K * ρ₁ n := by
  obtain ⟨c, Ko, hc, hKo, hDev⟩ := RetainedRegionalRegularAverages.levels_moved_deviation G hGc h hh
  refine ⟨min c (1 / (Ko + 1)), 2 * (Ko + 1), lt_min hc (by positivity), by linarith only [hKo], ?_⟩
  intro S hSh hmT βd Ω n hn X d ρ₀ ρ₁ CJ Ub J U A' K₂ ψ p hq hd0 hd1 hρ₀ hρ₁ h₀ h₁ μ y hreg
  subst hSh
  have hSize := RetainedSmallField.level_size_all S hmT
  have hLr : ((2 * hS S + 1 : ℕ) : ℝ) = S.L := by rw [← L_eq]
  have hL0 : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have ha0 := a0_pos S
  have esp : sp S.L S.k n = a0 S * (S.L : ℝ) ^ n := by simp only [sp, a0]; ring
  have hTop : baseOf (hS S) S.mT S.k (fun σ => (y σ).val) n n = y := by funext σ; simp [baseOf]
  have hstep : ∀ (x : Fin 4 → ℤ) (σ : Fin 4), bondBlockSite S n y (x + Pi.single σ 1) = bondBlockSite S n y x + unit _ σ := fun x σ => by
    have h := (img_unit (h := hS S) (baseOf (hS S) S.mT S.k (fun σ => (y σ).val) n 0) (AxialRegular.lat_zero' x) σ).symm
    rw [pow_zero, one_smul] at h
    exact h
  have hlay : ∀ x, Rg (hS S) n μ 0 x → InLayer S Ω n n (bondBlockSite S n y x) := fun x hx =>
    ⟨le_rfl, (hreg x hx).2, fun h => absurd h (lt_irrefl n)⟩
  have hbond : ∀ ρ x, Rg (hS S) n μ 0 x → Rg (hS S) n μ 0 (x + Lz (hS S) ^ 0 • Pi.single ρ 1) →
      bondBlockSite S n y x ∈ bondsOf (fineSet S X) ρ := fun ρ x r₀ r₁ => by
    rw [pow_zero, one_smul] at r₁
    exact ⟨(hreg x r₀).1, by have := (hreg _ r₁).1; rwa [hstep] at this⟩
  -- the average of the pair is that of the moved gauge field
  have hav : averaged S Ub n μ y = averaged S (AverageHolo.moveC U (aC S • A')) n μ y := by
    have hcone := RetainedRegionalRegularAverages.coneB_of_region (hS S) S.mT S.k n μ hn hSize (fun σ => (y σ).val)
      (fun ρ z => Ub ρ z = AverageHolo.moveC U (aC S • A') ρ z) fun ρ x _ r₀ r₁ => by
        refine (hq.rep ρ _ (hbond ρ x r₀ r₁)).trans ?_
        rw [mul_smul]; rfl
    rw [hTop] at hcone
    exact SFLocality.Mpow_local hSize Ub _ n μ y hcone
  obtain ⟨A, hA, hAn⟩ := hDev S.mT S.k n μ hn (fun l _ => hSize l) (fun σ => (y σ).val) U (aC S • A') (ρ₀ n) (ρ₁ n)
    (fun ρ x => hq.real_mem ρ x) hρ₀ hρ₁ (h₀.trans (min_le_left _ _)) (h₁.trans (min_le_left _ _))
    (fun ν κ x _ r₀ r₁ r₂ r₃ => by
      rw [hLr]
      by_cases hνκ : ν = κ
      · subst κ
        rw [plaq_self, Units.val_one, sub_self, SupportCont.hs_zero]
        positivity
      · have h1 := hq.plaq_real n _ (hlay x r₀) ν κ hνκ ⟨(hreg x r₀).1, by have := (hreg _ r₁).1; rwa [hstep] at this,
          by have := (hreg _ r₂).1; rwa [hstep] at this, by have := (hreg _ r₃).1; rwa [hstep, hstep] at this⟩
        refine h1.trans ?_
        have e : (a0 S / sp S.L S.k n) ^ 2 = (((S.L : ℝ) ^ 2)⁻¹) ^ n := by
          rw [esp, div_mul_cancel_left₀ ha0.ne', inv_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm]
        rw [e]
        exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hρ₀ hd1) (by positivity))
    fun ρ x _ r₀ r₁ => by
      rw [hLr]
      have h1 := hq.form_sup n _ (hlay x r₀) ρ (hbond ρ x r₀ r₁)
      have h2 : ‖(aC S • A') ρ (bondBlockSite S n y x)‖ = a0 S * ‖A' ρ (bondBlockSite S n y x)‖ := by
        rw [Pi.smul_apply, Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg ha0.le]
      refine h2.le.trans ?_
      rw [le_mul_inv_iff₀ (by positivity)]
      rw [esp] at h1
      calc _ = a0 S * (S.L : ℝ) ^ n * ‖A' ρ (bondBlockSite S n y x)‖ := by ring
        _ ≤ d n * ρ₁ n := h1
        _ ≤ ρ₁ n := mul_le_of_le_one_left hρ₁ hd1
  rw [hTop] at hA
  have hA' : averaged S Ub n μ y = expU (Complex.I • A) * averaged S U n μ y := hav.trans hA
  rw [hA', Units.val_mul, mul_assoc, Units.mul_inv, mul_one]
  have hA1 : ‖A‖ ≤ 1 := hAn.trans ((mul_le_mul_of_nonneg_left (h₁.trans (min_le_right _ _)) hKo).trans (by
    rw [mul_one_div, div_le_one (by positivity)]; linarith only))
  have hI : ‖Complex.I • A‖ = ‖A‖ := by rw [norm_smul, Complex.norm_I, one_mul]
  have h3 : ‖((expU (Complex.I • A) : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat) - 1‖ ≤ 2 * ‖Complex.I • A‖ :=
    norm_exp_sub_one_le_two (by rw [hI]; exact hA1)
  rw [hI] at h3
  refine h3.trans ?_
  linarith only [hAn, hρ₁, h3]

/-- **`lem:real-point`, the averages**: two pairs which satisfy the explicit conditions at scale `n` on `X` with one gauge field have on every
bond whose blocks lie in the layer `n` of `X` averages with `M^n(𝐔) = e^{i𝔠}M^n(𝐔₀)`, `‖𝔠‖ ≤ 3C'₃ρ_{1,n}`, if `C'₃ρ_{1,n} ≤ ⅛`. -/
theorem exists_averaged_realPoint (G : GaugeGroup N) (hGc : IsClosed G.mats) (h : ℕ) (hh : 1 ≤ h) :
    ∃ c K : ℝ, 0 < c ∧ 1 ≤ K ∧ ∀ S : SeqDom, hS S = h → 2 ≤ S.mT → ∀ {hG : G.LieInput} (Q : PairSetting hG S) {ρ : StepRadii},
      ρ.IsValid N S.L → ∀ {s s₀ : PairSize} {P P₀ : PairData S N}, P.IsExplicit Q ρ s → P₀.IsExplicit Q ρ s₀ → P.j ≤ S.k → P₀.j = P.j →
      P₀.Ω = P.Ω → P₀.X = P.X → P₀.U = P.U → ρ.ρ₀ P.j ≤ c → K * ρ.ρ₁ P.j ≤ 1 / 8 →
      ∀ (μ : Fin 4) (y : Site (nn (hS S) S.mT S.k P.j)),
        (∀ x, Rg (hS S) P.j μ 0 x → S.ef (bondBlockSite S P.j y x) ∈ P.X ∩ P.Ω P.j) →
        ∃ 𝔠 : Matrix (Fin N) (Fin N) ℂ, averaged S P.Ub P.j μ y = expU (Complex.I • 𝔠) * averaged S P₀.Ub P.j μ y ∧
          ‖𝔠‖ ≤ 3 * K * ρ.ρ₁ P.j := by
  obtain ⟨c, K, hc, hK, hdev⟩ := exists_averaged_deviation G hGc h hh
  have hK' : 1 ≤ max (2 * K) (1 / c) := (by linarith only [hK] : (1 : ℝ) ≤ 2 * K).trans (le_max_left _ _)
  refine ⟨c, max (2 * K) (1 / c), hc, hK', ?_⟩
  intro S hSh hmT hG Q ρ hρ s s₀ P P₀ hP hP₀ hn ej eΩ eX eU h₀ h₁ μ y hreg
  obtain ⟨j, Ω, X, Ub₀, J₀, U⟩ := P₀
  dsimp only at ej eΩ eX eU
  subst ej eΩ eX eU
  have hr₁ := hρ.ρ₁_nonneg P.j
  have hρ₁c : ρ.ρ₁ P.j ≤ c := by
    have h2 := (mul_le_mul_of_nonneg_right (le_max_right (2 * K) (1 / c)) hr₁).trans h₁
    rw [one_div_mul_eq_div, div_le_iff₀ hc] at h2
    linarith only [h2, hc]
  have h2K : 2 * (K * ρ.ρ₁ P.j) ≤ max (2 * K) (1 / c) * ρ.ρ₁ P.j :=
    (mul_assoc _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right (le_max_left _ _) hr₁)
  obtain ⟨-, A', K₂, ψ, p, hq⟩ := hP
  obtain ⟨-, A₀, K₀, ψ₀, p₀, hq₀⟩ := hP₀
  have hf := fun s => hρ.factor_mem s (le_refl P.j)
  have e := hdev S hSh hmT hn hq ((by norm_num : (0 : ℝ) ≤ 1 / 16).trans (hf s).1) (hf s).2 (hρ.ρ₀_nonneg _) hr₁ h₀ hρ₁c μ y hreg
  have e₀ := hdev S hSh hmT hn hq₀ ((by norm_num : (0 : ℝ) ≤ 1 / 16).trans (hf s₀).1) (hf s₀).2 (hρ.ρ₀_nonneg _) hr₁ h₀ hρ₁c μ y hreg
  generalize averaged S P.Ub P.j μ y = M at e ⊢
  generalize averaged S Ub₀ P.j μ y = M₀ at e₀ ⊢
  generalize averaged S P.U P.j μ y = V at e e₀
  set t := K * ρ.ρ₁ P.j with ht
  have ht0 : 0 ≤ t := mul_nonneg (by linarith only [hK]) hr₁
  have ht1 : t ≤ 1 / 16 := by linarith only [h2K, h₁]
  -- the inverse of the average of the second pair, relative to that of the gauge field
  have hinv : ‖((V * M₀⁻¹ : Matˣ) : Mat)‖ ≤ 16 / 15 := by
    have e1 : ((V * M₀⁻¹ : Matˣ) : Mat) = 1 - (((M₀ : Mat) * (V⁻¹ : Matˣ)) - 1) * ((V * M₀⁻¹ : Matˣ) : Mat) := by
      rw [sub_mul, one_mul, ← Units.val_mul, ← Units.val_mul, show M₀ * V⁻¹ * (V * M₀⁻¹) = 1 by group, Units.val_one]
      abel
    have h1 : ‖((V * M₀⁻¹ : Matˣ) : Mat)‖ ≤ 1 + t * ‖((V * M₀⁻¹ : Matˣ) : Mat)‖ := by
      conv_lhs => rw [e1]
      exact (norm_sub_le _ _).trans (add_le_add norm_one.le ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right e₀ (norm_nonneg _))))
    have h2 := mul_le_mul_of_nonneg_right ht1 (norm_nonneg ((V * M₀⁻¹ : Matˣ) : Mat))
    linarith only [h1, h2]
  have hW : ‖((M * M₀⁻¹ : Matˣ) : Mat) - 1‖ ≤ 3 * t := by
    have e1 : ((M * M₀⁻¹ : Matˣ) : Mat) - 1 =
        ((((M : Mat) * (V⁻¹ : Matˣ)) - 1) - (((M₀ : Mat) * (V⁻¹ : Matˣ)) - 1)) * ((V * M₀⁻¹ : Matˣ) : Mat) := by
      rw [sub_sub_sub_cancel_right, sub_mul, ← Units.val_mul, ← Units.val_mul, ← Units.val_mul, ← Units.val_mul,
        show M * V⁻¹ * (V * M₀⁻¹) = M * M₀⁻¹ by group, show M₀ * V⁻¹ * (V * M₀⁻¹) = 1 by group, Units.val_one]
    rw [e1]
    have h1 := (norm_mul_le _ _).trans (mul_le_mul ((norm_sub_le _ _).trans (add_le_add e e₀)) hinv (norm_nonneg _)
      (add_nonneg ht0 ht0))
    linarith only [h1, ht0]
  refine ⟨(-Complex.I) • LogM ((M * M₀⁻¹ : Matˣ) : Mat), ?_, ?_⟩
  · have h1 : expU (Complex.I • ((-Complex.I) • LogM ((M * M₀⁻¹ : Matˣ) : Mat))) = M * M₀⁻¹ := by
      rw [smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
      exact Units.ext (exp_LogM (by linarith only [hW, ht1]))
    rw [h1, inv_mul_cancel_right]
  · rw [norm_smul, norm_neg, Complex.norm_I, one_mul]
    refine (norm_LogM_le (by linarith only [hW, ht1])).trans ?_
    linarith only [hW, h2K, ht0]

end CoreLean.WilsonLoop

end
