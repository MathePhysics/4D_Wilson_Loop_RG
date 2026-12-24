module

public import CoreLean.StepSumCont
public import CoreLean.StepCov
public import CoreLean.StepGridCov
public import CoreLean.StepPath

@[expose] public section

/-! # The covariance of the sum of the new regular terms

BALABAN_CORE.tex, proof of `thm:small-field-step`(i), "The covariance": the property (iv) of `def:regular-terms` for the
family `𝐄^{(n+1)}` of a step on the torus.
* `newE_withD`: the terms of the family at the pairs of the spaces do not depend on the data of the step. This is
  `thm:small-field-step`(ii) for the identity of the torus.
* `eq_of_exp_path`: two continuous functions on a line with equal exponentials which agree at `0` agree at `1`.
* `new_sum_covariant`: `Σ_z 𝐄^{(n+1)}(rU, z) = Σ_z 𝐄^{(n+1)}(U, z)` for the minimal configurations `U` of small `𝔤`-valued data
  `e^{iB}` and the isometries `r` which map `T^{(n+1)}` onto itself. By the identity on the torus the exponentials of the two sums
  agree at the background `U_s` for `e^{isB}` (`step_exp_iso`); the sums are continuous in `s`, and they agree for the trivial data,
  where `rU_0 = U_0`; so they agree at `s = 1`, and `U` is a transform of `U_1` by a gauge transformation. -/

open Set MeasureTheory Filter
open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal MultiscaleAverages RetainedGauge RetainedUnit RetainedVariational
  RetainedSmallField AverageHolo ActStep GridMaps

variable {N : ℕ} [NeZero N]

/-! ### The family does not depend on the data -/

/-- **The terms of the family do not depend on the data of the step** (see the module documentation). -/
theorem newE_withD {G : GaugeGroup N} (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hN : 1 ≤ N) (R₀ : SeqDom) (hR₀ : 28 ≤ R₀.L)
    (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) (hh : 1 ≤ hS R₀) (hPG : GridGood G hG hGc hconn (hS R₀) hh P₀) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ {ν : SettingNumbers} {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ} {ρ : RefNumbers}
      {α₀ α₁ E₀ : ℝ} {𝔫 : FluctNums} {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM}
      {𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀} (X : FluctStep 𝔫 𝒢 𝒞) (𝒱 : LAPots 𝔫 hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ E₀)
      {D' : StepData hG 𝒢.S aV0 aV1 B₃ εBF} {h' : B₃ * D'.ε₁ ≤ cloc} (X' : FluctStep 𝔫 (𝒢.withD D' h') (𝒞.withD D' h')),
      𝔫.F.cGam ≤ c₀ → 𝔫.γ ≤ γ₀ → P₀.ϱ ≤ ν.layer.ϱb → 2 * (27 + R₀.L) * R₀.L ^ ν.mc ≤ R₀.L ^ mM →
      ∀ {χ₀ : ℝ → ℝ}, (∀ b, X.cut.χ b = χ₀) → (∀ b, X'.cut.χ b = χ₀) →
      ∀ {Br : ℝ} (hBr : 1 ≤ Br), Br ≤ 𝒢.Q.Br → ∀ {a₀ a₁ : ℝ}, X.SpaceRadii Br a₀ a₁ →
      ∀ Z, IsLocDomain 𝒢.S (n + 1) Z → Z.Nonempty → Z ⊆ 𝒢.Λ → ∀ q ∈ pairSpace₂ (𝒢.Q.withBr Br hBr) (n + 1) Z a₀ a₁,
      ∀ z, X'.newE 𝒱 Br hBr Z q z = X.newE 𝒱 Br hBr Z q z := by
  obtain ⟨c₀, hc₀, γ₀, hγ₀, H⟩ := new_terms_region hG hGc hconn hN R₀ hR₀ P₀ hP₀ hh hPG
  refine ⟨c₀, hc₀, γ₀, hγ₀, ?_⟩
  intro ν κ mm aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ E₀ 𝔫 𝒢 𝒞 X 𝒱 D' h' X' hc hγ hϱ hM χ₀ hχ hχ' Br hBr hQ a₀ a₁ hR Z hZ hZn hZΛ q hq z
  have hj : n + 1 ≤ 𝒢.S.k := 𝒢.step.lt_k
  -- the domain as a polymer
  obtain ⟨W, hW, hWc, rfl⟩ : ∃ W : Finset (scaleGrid 𝒢.S (n + 1)).Idx, W ⊆ X.ΛF ∧ (scaleGrid 𝒢.S (n + 1)).Conn W ∧ Z = X.gs W := by
    have e : gset 𝒢.S (n + 1) (scaleCubesIn 𝒢.S hj Z) = Z := gset_cubesIn hj hZ.isCubeUnion
    refine ⟨_, (gset_subset_iff hj).1 ?_, conn_cubesIn hj hZ hZn, e.symm⟩
    rw [e, X.gset_ΛF]
    exact hZΛ
  -- the identity as a grid map
  let τ : GridMap 𝒢.S (𝒢.withD D' h').S n (gfine 𝒢.S (n + 1) W) :=
    { σ := 1
      map := fun x => x
      isId := true
      id_spec := fun _ => ⟨rfl, fun _ _ _ => rfl⟩
      lift := fun _ _ => 0
      v := fun _ => 0
      corner := fun _ => 0
      side := 0
      lift_spec := fun h => Bool.noConfusion h
      lift_box := fun h => Bool.noConfusion h
      side_lt := fun h => Bool.noConfusion h
      v_dvd := fun h => Bool.noConfusion h
      map_spec := fun h => Bool.noConfusion h }
  have hsame : ∀ {j : ℕ}, j ≤ n + 1 → ∀ {Y Y' : Set 𝒢.Tr}, IsCubeUnion 𝒢.S (gridSide 𝒢.S (𝒢.S.L ^ 𝒢.S.mM) j) Y →
      IsCubeUnion 𝒢.S (gridSide 𝒢.S (𝒢.S.L ^ 𝒢.S.mM) j) Y' → (fun x => x) '' RetainedSmallField.fineSet 𝒢.S Y =
        RetainedSmallField.fineSet 𝒢.S Y' → Y' = Y := fun {j} hjn Y Y' hY hY' h => by
    have hmn : 𝒢.S.mM + j ≤ 𝒢.S.mT + 𝒢.S.k := by have := 𝒢.S.mM_le; omega
    rw [Set.image_id'] at h
    exact (cubeUnion_sub hmn hY' hY h.ge).antisymm (cubeUnion_sub hmn hY hY' h.subset)
  have hpair : ∀ {Y : Set 𝒢.Tr} (q₁ q₂ : PairOn (N := N) 𝒢.S Y), PairCorr 𝒢 (𝒢.withD D' h') τ q₁ q₂ → q₂ = q₁ := fun q₁ q₂ h =>
    Prod.ext (funext fun b => (h b.val.1 b.val.2 b.2 b.2).1) (funext fun b => (h b.val.1 b.val.2 b.2 b.2).2)
  have hT : TermsCorr 𝒢 (𝒢.withD D' h') 𝒞 (𝒞.withD D' h') τ (X.gs W) := by
    intro j h1 h2 Y _ hY Y' hY' hon x _ _ q₁ _ q₂ hqq _
    obtain rfl : Y' = Y := hsame (by omega) hY.isCubeUnion hY'.isCubeUnion hon
    obtain rfl := hpair q₁ q₂ hqq
    rfl
  let m : StepMap X X' 𝒱 W :=
    { sub := hW
      τ := τ
      sub' := fun x hx => X.gset_ΛF.subset (gset_mono hW hx)
      Br_eq := rfl
      g_eq := rfl
      cut := fun μ y y' _ _ _ _ => (hχ' _).trans (hχ _).symm
      pots := potsCorr_of_terms X 𝒱 hW τ rfl (fun _ _ _ => rfl) rfl hT }
  have himg : X'.gs (m.im W) = X.gs W :=
    hsame le_rfl hZ.isCubeUnion (isCubeUnion_gset (S := 𝒢.S) hj (m.im W)) m.D.image_gfine
  have hfin : ∀ Z' : Set 𝒢.Tr, Z' = X.gs W → Z' = X'.gs (m.im W) → ∀ q' : PairOn (N := N) 𝒢.S Z', HEq q' q →
      X'.newE 𝒱 Br hBr Z' q' z = X.newE 𝒱 Br hBr (X.gs W) q z := by
    intro Z' e1 e2 q' he
    have hpc : PairCorr 𝒢 (𝒢.withD D' h') m.τ q q' := by
      subst e1
      obtain rfl := eq_of_heq he
      exact fun μ x _ _ => ⟨rfl, rfl⟩
    subst e2
    exact (H X X' 𝒱 hc hγ hϱ hM m hWc hBr hQ hR q hq q' hpc (Or.inl rfl) (Or.inl rfl)).2.2 z z
  exact hfin _ rfl himg.symm q HEq.rfl

/-! ### The comparison along a path -/

/-- **Two continuous functions on a line with equal exponentials which agree at `0` agree at `1`**: the difference has its
values in `2πiℤ`. -/
theorem eq_of_exp_path {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) (h : ∀ s, Complex.exp (g s) = Complex.exp (f s))
    (h0 : g 0 = f 0) : g 1 = f 1 := by
  have h1 : ∀ s, ∃ k : ℤ, g s = f s + k * (2 * Real.pi * Complex.I) := fun s => Complex.exp_eq_exp_iff_exists_int.1 (h s)
  choose k hk using h1
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
  have him : ∀ s, ((k s : ℤ) : ℝ) = (g s - f s).im / (2 * Real.pi) := fun s => by
    have e : g s - f s = ((k s * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
      rw [hk s]; push_cast; ring
    rw [e, Complex.im_ofReal_mul, Complex.I_im, mul_one, mul_div_cancel_right₀ _ hpi]
  have hc : Continuous fun s => ((k s : ℤ) : ℝ) := by
    simp only [him]
    exact (Complex.continuous_im.comp (hg.sub hf)).div_const _
  have hk' : Continuous k := Int.isClosedEmbedding_coe_real.isEmbedding.continuous_iff.2 hc
  have e0 : k 0 = 0 := by
    have h2 := him 0
    rw [h0, sub_self, Complex.zero_im, zero_div] at h2
    exact_mod_cast h2
  have e1 : k 1 = 0 := (hk'.isConst_of_preconnectedSpace 1 0).trans e0
  rw [hk 1, e1, Int.cast_zero, zero_mul, add_zero]

/-- **A continuous function on a line whose exponential is real has a constant imaginary part**: its values are in `πℤ`. -/
theorem im_eq_of_exp_real {f : ℝ → ℂ} (hf : Continuous f) (h : ∀ s, (Complex.exp (f s)).im = 0) : (f 1).im = (f 0).im := by
  have h1 : ∀ s, ∃ k : ℤ, (k : ℝ) * Real.pi = (f s).im := fun s => by
    have h2 := h s
    rw [Complex.exp_im] at h2
    exact Real.sin_eq_zero_iff.1 ((mul_eq_zero.1 h2).resolve_left (Real.exp_pos _).ne')
  choose k hk using h1
  have him : ∀ s, ((k s : ℤ) : ℝ) = (f s).im / Real.pi := fun s => by
    rw [← hk s, mul_div_cancel_right₀ _ Real.pi_pos.ne']
  have hc : Continuous fun s => ((k s : ℤ) : ℝ) := by
    simp only [him]
    exact (Complex.continuous_im.comp hf).div_const _
  have hk' : Continuous k := Int.isClosedEmbedding_coe_real.isEmbedding.continuous_iff.2 hc
  rw [← hk 1, ← hk 0, hk'.isConst_of_preconnectedSpace 1 0]

/-! ### The property (iv) -/

/-- **`thm:small-field-step`(i), the property (iv), and (iv), the reality.** The sum of the terms of the family `𝐄^{(n+1)}` of a
step on the torus takes the same values at a minimal configuration `U` for small `𝔤`-valued data `e^{iB}` and at `rU`, for every
isometry `r` of the torus which maps `T^{(n+1)}` onto itself (see the module documentation). If the sums of the old families are
real up to their value at the trivial data, then so are the sums of `𝐄^{(n+1)}`: along the path the exponential of the sum is
real, so the imaginary part of the sum is constant. -/
theorem new_sum_covariant (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hN : 1 ≤ N) (R₀ : SeqDom) (hR₀ : 28 ≤ R₀.L)
    (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) (hh : 1 ≤ hS R₀) (hPG : GridGood G hG hGc hconn (hS R₀) hh P₀) :
    ∃ cΓ γ₀ : ℝ, 0 < cΓ ∧ 0 < γ₀ ∧ ∀ {aV0 aV1 B₃ εBF : ℝ} (_ : 1 ≤ B₃) (_ : StepDataExist hG R₀.L aV0 aV1 B₃ εBF) {rM : ℝ}
      (_ : 0 < rM) (_ : ∃ r, G.IsLogRadius r ∧ rM ≤ r / (16 * Lr (hS R₀))),
    ∃ (m R : ℕ) (a₆ c₀ a : ℝ), 0 < a₆ ∧ 0 < c₀ ∧ 0 < a ∧ ∀ r : ℝ, 0 < r → ∃ εc : ℝ, 0 < εc ∧
    ∀ {ν : SettingNumbers} {κ mm cloc : ℝ} {k n mM : ℕ} {ρ : RefNumbers} {α₀ α₁ E₀ : ℝ} {𝔫 : FluctNums}
      {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM} {𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀} (X : FluctStep 𝔫 𝒢 𝒞)
      (𝒱 : LAPots 𝔫 hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ E₀),
      𝔫.rM = rM → 𝔫.F.cGam ≤ cΓ → 𝔫.γ ≤ γ₀ → 𝔫.εf ≤ εc → 0 < cloc → 𝒢.IsTorus →
      CovNumbers P₀ ν B₃ mM m R a₆ c₀ a α₀ α₁ r 𝒢.D.ε₁ →
      (∀ (D : StepData hG 𝒢.S aV0 aV1 B₃ εBF) (h : B₃ * D.ε₁ ≤ cloc),
        ∃ X' : FluctStep 𝔫 (𝒢.withD D h) (𝒞.withD D h), X'.cut = X.cut) →
      ∀ {χ₀ : ℝ → ℝ}, (∀ b, X.cut.χ b = χ₀) →
      ∀ {Br : ℝ} (hBr : 1 ≤ Br), Br ≤ 𝒢.Q.Br → ∀ {a₀ a₁ : ℝ}, X.SpaceRadii Br a₀ a₁ → mm / 2 ≤ a₀ → a₀ ≤ a₆ → a₁ ≤ a₆ →
      ∀ hj : n + 1 ≤ 𝒢.S.k, (∃ ε : ℝ, 0 < ε ∧ ∀ (r : TorusIsometry 𝒢.S (n + 1))
        (B : LBond (fullSeq 𝒢.S (n + 1) hj) → Matrix (Fin N) (Fin N) ℂ), (∀ c, B c ∈ G.lie) → (∀ c, ‖B c‖ ≤ ε) →
        ∀ U : Config N (SequenceAverages.N0 𝒢.S),
          MinimalField (fullSeq 𝒢.S (n + 1) hj) hG 𝒢.Q.P.aV0 (fun c => expU (Complex.I • B c)) U →
          ∑ᶠ (z : 𝒢.Tr) (_ : z ∈ 𝒢.S.TL (n + 1)), regularSumAt hG (n + 1) (X.newE 𝒱 Br hBr) (isometryConfig 𝒢.S r U) z =
            ∑ᶠ (z : 𝒢.Tr) (_ : z ∈ 𝒢.S.TL (n + 1)), regularSumAt hG (n + 1) (X.newE 𝒱 Br hBr) U z) ∧
      ((∀ j, 1 ≤ j → ∀ hjn : j ≤ n, RealSums hG 𝒢.S 𝒢.Q.P.aV0 j (hjn.trans 𝒢.step.lt_k.le) (𝒞.T j).E) →
        RealSums hG 𝒢.S 𝒢.Q.P.aV0 (n + 1) hj (X.newE 𝒱 Br hBr)) := by
  obtain ⟨cΓ, γ₁, hcΓ, hγ₁, H⟩ := step_exp_iso G hG hGc hconn hN R₀ hR₀ P₀ hP₀
  obtain ⟨c₂, hc₂, γ₂, hγ₂, HI⟩ := newE_withD hG hGc hconn hN R₀ hR₀ P₀ hP₀ hh hPG
  obtain ⟨c₃, hc₃, γ₃, hγ₃, HT⟩ := new_terms hG hGc hconn hN R₀ hR₀ P₀ hP₀
  refine ⟨min cΓ (min c₂ c₃), min γ₁ (min γ₂ γ₃), lt_min hcΓ (lt_min hc₂ hc₃), lt_min hγ₁ (lt_min hγ₂ hγ₃), ?_⟩
  intro aV0 aV1 B₃ εBF hB₃1 hData rM hrM hrMG
  obtain ⟨m₁, R₁, a₆, c₀, a, ha₆, hc₀, ha, H⟩ := H hB₃1 hData hrM hrMG
  obtain ⟨m₂, R₂, a₇, ha₇, HP⟩ := data_path G hG hGc hconn R₀ P₀ hP₀ hB₃1 hData
  refine ⟨max m₁ m₂, max R₁ R₂, min a₆ a₇, c₀, a, lt_min ha₆ ha₇, hc₀, ha, fun r hr => ?_⟩
  obtain ⟨εc, hεc, H⟩ := H r hr
  refine ⟨εc, hεc, ?_⟩
  intro ν κ mm cloc k n mM ρ α₀ α₁ E₀ 𝔫 𝒢 𝒞 X 𝒱 hrM' hcg hγ hεf hcl hT hNum hEx χ₀ hχ Br hBr hBrQ a₀ a₁ hrad hmm ha₀6 ha₁6 hj
  have hB₃ : 0 < B₃ := zero_lt_one.trans_le hB₃1
  have hSL := 𝒢.L_eq
  obtain ⟨hcg₁, hcg'⟩ := le_min_iff.1 hcg
  obtain ⟨hcg₂, hcg₃⟩ := le_min_iff.1 hcg'
  obtain ⟨hγ₁', hγ'⟩ := le_min_iff.1 hγ
  obtain ⟨hγ₂', hγ₃'⟩ := le_min_iff.1 hγ'
  have hL1 : 1 ≤ R₀.L := R₀.Lpos
  have hm₁ : m₁ ≤ mM := (le_max_left _ _).trans hNum.hm
  have hm₂ : m₂ ≤ mM := (le_max_right _ _).trans hNum.hm
  have hR₁ : R₁ ≤ R₀.L ^ (mM - m₁) := ((le_max_left _ _).trans hNum.hR).trans (Nat.pow_le_pow_right hL1 (by omega))
  have hR₂ : R₂ ≤ R₀.L ^ (mM - m₂) := ((le_max_right _ _).trans hNum.hR).trans (Nat.pow_le_pow_right hL1 (by omega))
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hϱ, hβb⟩ := id 𝒢.numbers.P_eq
  have q1 : 𝒢.Q.P.ϱ ≤ 𝒢.Q.layer.ϱb := by rw [hϱ, 𝒢.numbers.layer_eq]; exact hNum.layer
  have q2 : 2 * (27 + 𝒢.S.L) * 𝒢.S.L ^ 𝒢.Q.mc ≤ 𝒢.S.L ^ 𝒢.S.mM := by rw [hSL, 𝒢.numbers.mc_eq, 𝒢.mM_eq]; exact hNum.mesh
  have q3 : 𝒢.Q.βd ≤ 𝒢.Q.P.βb := by rw [hβb, 𝒢.numbers.βd_eq]; exact hNum.βd
  -- the size of the data
  obtain ⟨e, he, he1, he2, he3⟩ : ∃ e : ℝ, 0 < e ∧ e ≤ r ∧ B₃ * e ≤ a ∧ B₃ * e ≤ cloc :=
    ⟨min r (min (a / B₃) (cloc / B₃)), by positivity, min_le_left _ _,
      (le_div_iff₀' hB₃).1 ((min_le_right _ _).trans (min_le_left _ _)),
      (le_div_iff₀' hB₃).1 ((min_le_right _ _).trans (min_le_right _ _))⟩
  obtain ⟨ε, hε, HP⟩ := HP 𝒢.S (𝒢.Q.withBr Br hBr) hSL 𝒢.numbers.P_eq q1 q2 q3 (by rw [𝒢.mM_eq]; exact hm₂)
    (by rw [hSL, 𝒢.mM_eq]; exact hR₂) 𝒢.step.sep 𝒢.wide hj hT.Ω 𝒢.step.empty hrad.pos₀ hrad.pos₁
    (ha₀6.trans (min_le_right _ _)) (ha₁6.trans (min_le_right _ _)) e he
  have hΛ : ∀ Z : Set 𝒢.Tr, Z ⊆ 𝒢.Λ := fun Z => by rw [hT.Λ]; exact subset_univ _
  -- the terms, their invariance, and their holomorphy
  have hterm := fun (Z : Set 𝒢.Tr) (hZ : IsLocDomain 𝒢.S (n + 1) Z) => HT X 𝒱 hcg₃ hγ₃' hNum.layer hNum.mesh hBr hBrQ hrad Z hZ (hΛ Z)
  have hgauge : ∀ W : Config N (SequenceAverages.N0 𝒢.S),
      (∀ Z, currentPair 𝒢.S hG Z W ∈ pairSpace₂ (𝒢.Q.withBr Br hBr) (n + 1) Z a₀ a₁) →
      ∀ w : Site (SequenceAverages.N0 𝒢.S) → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, w x ∈ G.carrier) →
      ∑ᶠ (z : 𝒢.Tr) (_ : z ∈ 𝒢.S.TL (n + 1)), regularSumAt hG (n + 1) (X.newE 𝒱 Br hBr) (W.gauge w) z =
        ∑ᶠ (z : 𝒢.Tr) (_ : z ∈ 𝒢.S.TL (n + 1)), regularSumAt hG (n + 1) (X.newE 𝒱 Br hBr) W z := fun W hW w hw => by
    refine finsum_congr fun z => finsum_congr fun hz => finsum_congr fun Z => finsum_congr fun hZ => ?_
    rw [← currentPair_gauge 𝒢.S hG Z W w fun x => X.lieC (hw x)]
    exact (hterm Z hZ.1 z ⟨hz, hZ.2⟩).2.1 _ (hW Z) w hw
  have hdata : ∀ {D₁ : StepData hG 𝒢.S aV0 aV1 B₃ εBF} {h₁ : B₃ * D₁.ε₁ ≤ cloc} (X₁ : FluctStep 𝔫 (𝒢.withD D₁ h₁) (𝒞.withD D₁ h₁)),
      (∀ b, X₁.cut.χ b = χ₀) → ∀ W : Config N (SequenceAverages.N0 𝒢.S),
      (∀ Z, currentPair 𝒢.S hG Z W ∈ pairSpace₂ (𝒢.Q.withBr Br hBr) (n + 1) Z a₀ a₁) →
      ∑ᶠ (z : 𝒢.Tr) (_ : z ∈ 𝒢.S.TL (n + 1)), regularSumAt hG (n + 1) (X₁.newE 𝒱 Br hBr) W z =
        ∑ᶠ (z : 𝒢.Tr) (_ : z ∈ 𝒢.S.TL (n + 1)), regularSumAt hG (n + 1) (X.newE 𝒱 Br hBr) W z := fun X₁ hχ₁ W hW => by
    refine finsum_congr fun z => finsum_congr fun hz => finsum_congr fun Z => finsum_congr fun hZ => ?_
    exact HI X 𝒱 X₁ hcg₂ hγ₂' hNum.layer hNum.mesh hχ hχ₁ hBr hBrQ hrad Z hZ.1 ⟨z, hZ.2⟩ (hΛ Z) _ (hW Z) z
  -- the exponentials along a path
  have hexp : ∀ (D : ℝ → StepData hG 𝒢.S aV0 aV1 B₃ εBF), (∀ s, (D s).ε₁ ≤ e) →
      (∀ s, ∃ β : Form1 N (nn (hS 𝒢.S) 𝒢.S.mT 𝒢.S.k (n + 1)), (∀ μ x, β μ x ∈ G.lie) ∧ ‖β‖ ≤ e ∧
        ∀ μ x, averaged 𝒢.S (D s).U (n + 1) μ x = expU (Complex.I • β μ x)) →
      (∀ s Z, currentPair 𝒢.S hG Z (D s).U ∈ pairSpace₂ (𝒢.Q.withBr Br hBr) (n + 1) Z a₀ a₁) →
      ∀ (P : SignedPerm) (t : Site (SequenceAverages.N0 𝒢.S)), 𝒢.S.ef t ∈ 𝒢.S.TL (n + 1) →
      (∀ s, (∀ Z, currentPair 𝒢.S hG Z (P.config t (D s).U) ∈ pairSpace₂ (𝒢.Q.withBr Br hBr) (n + 1) Z a₀ a₁) ∧
        ∃ D' : StepData hG 𝒢.S aV0 aV1 B₃ εBF, D'.ε₁ ≤ e ∧ D'.U = P.config t (D s).U) → ∀ s, Complex.exp (∑ᶠ (z : 𝒢.Tr) (_ : z ∈ 𝒢.S.TL (n + 1)),
      regularSumAt hG (n + 1) (X.newE 𝒱 Br hBr) (P.config t (D s).U) z) = Complex.exp (∑ᶠ (z : 𝒢.Tr) (_ : z ∈ 𝒢.S.TL (n + 1)),
        regularSumAt hG (n + 1) (X.newE 𝒱 Br hBr) (D s).U z) ∧
      ((∀ j, 1 ≤ j → ∀ hjn : j ≤ n, RealSums hG 𝒢.S 𝒢.Q.P.aV0 j (hjn.trans 𝒢.step.lt_k.le) (𝒞.T j).E) →
        (Complex.exp (∑ᶠ (z : 𝒢.Tr) (_ : z ∈ 𝒢.S.TL (n + 1)),
          regularSumAt hG (n + 1) (X.newE 𝒱 Br hBr) (D s).U z)).im = 0) := fun D hDε hDβ hpU P t ht hIso s => by
    obtain ⟨hpR, D', hD'ε, hD'U⟩ := hIso s
    have h₁ : B₃ * (D s).ε₁ ≤ cloc := (mul_le_mul_of_nonneg_left (hDε s) hB₃.le).trans he3
    have h₂ : B₃ * D'.ε₁ ≤ cloc := (mul_le_mul_of_nonneg_left hD'ε hB₃.le).trans he3
    obtain ⟨X₁, hX₁⟩ := hEx (D s) h₁
    obtain ⟨X₂, hX₂⟩ := hEx D' h₂
    have hχ₁ : ∀ b, X₁.cut.χ b = χ₀ := fun b => by rw [hX₁]; exact hχ b
    have hχ₂ : ∀ b, X₂.cut.χ b = χ₀ := fun b => by rw [hX₂]; exact hχ b
    obtain ⟨β, hβl, hβn, hβ⟩ := hDβ s
    have hN₁ : CovNumbers P₀ ν B₃ mM m₁ R₁ a₆ c₀ a α₀ α₁ r (D s).ε₁ :=
      { hNum with
        hm := hm₁
        hR := hR₁
        α₀_le := hNum.α₀_le.trans (min_le_left _ _)
        α₁_le := hNum.α₁_le.trans (min_le_left _ _)
        ε₁_le := (mul_le_mul_of_nonneg_left (hDε s) hB₃.le).trans he2 }
    obtain ⟨h, hre⟩ := H (𝒢 := 𝒢.withD (D s) h₁) (𝒞 := 𝒞.withD (D s) h₁) X₁ 𝒱 (D' := D') (h' := h₂) X₂ hrM' hcg₁ hγ₁' hεf
      ⟨hT.Ω, hT.Λ, hT.bs, hT.OD⟩ hN₁ hBr hBrQ ⟨hrad.pos₀, hrad.pos₁, hrad.sum, hrad.seven, hrad.three, hrad.five⟩
      ⟨hrad.pos₀, hrad.pos₁, hrad.sum, hrad.seven, hrad.three, hrad.five⟩ hmm β hβl (hβn.trans he1) hβ hχ₁ hχ₂ P t ht hD'U
    have e₁ := hdata X₁ hχ₁ (D s).U (hpU s)
    have e₂ := hdata X₂ hχ₂ D'.U fun Z => by rw [hD'U]; exact hpR Z
    refine ⟨?_, fun hR => by rw [← e₁]; exact hre hR⟩
    rw [← hD'U]
    exact (congrArg Complex.exp e₂).symm.trans (h.trans (congrArg Complex.exp e₁))
  -- the continuity along the path
  have hcs : ∀ W : ℝ → Config N (SequenceAverages.N0 𝒢.S), Continuous W →
      (∀ s Z, currentPair 𝒢.S hG Z (W s) ∈ pairSpace₂ (𝒢.Q.withBr Br hBr) (n + 1) Z a₀ a₁) →
      Continuous fun s => ∑ᶠ (z : 𝒢.Tr) (_ : z ∈ 𝒢.S.TL (n + 1)), regularSumAt hG (n + 1) (X.newE 𝒱 Br hBr) (W s) z := fun W hW hm =>
    continuous_sum_path hG hj (fun Z => space_sub_manifold X.lieC) (fun Z hZ z hz => (hterm Z hZ z hz).1) hW hm
  refine ⟨⟨ε, hε, fun rr B hB hBn U hU => ?_⟩, fun hR => ⟨ε, hε, fun B hB hBn U U₁ hU hU₁ => ?_⟩⟩
  rotate_left
  · -- the reality: the isometry is the identity
    obtain ⟨D, hcont, hDε, hDβ, hpU, hOrb, hOrb0, hIso⟩ := HP B hB hBn
    have ht : 𝒢.S.ef (0 : Site (SequenceAverages.N0 𝒢.S)) ∈ 𝒢.S.TL (n + 1) := 𝒢.S.ef_mem_TL_of fun ν => ⟨0, by rw [mul_zero, Int.cast_zero]; rfl⟩
    have h1 := im_eq_of_exp_real (hcs _ hcont hpU) fun s =>
      (hexp D hDε hDβ hpU SignedPerm.idPerm 0 ht (hIso SignedPerm.idPerm 0 ht).2 s).2 hR
    obtain ⟨w, hw, rfl⟩ := hOrb U hU
    obtain ⟨w₁, hw₁, rfl⟩ := hOrb0 U₁ hU₁
    rw [hgauge _ (hpU 1) w hw, hgauge _ (hpU 0) w₁ hw₁, Complex.sub_im]
    exact sub_eq_zero.2 h1
  obtain ⟨P, t, ht⟩ := rr
  obtain ⟨D, hcont, hDε, hDβ, hpU, hOrb, -, hIso⟩ := HP B hB hBn
  obtain ⟨hr0, hIso⟩ := hIso P t ht
  have hrc : Continuous fun s => P.config t (D s).U := (P.continuous_config t).comp hcont
  have h1 := eq_of_exp_path (hcs _ hcont hpU) (hcs _ hrc fun s Z => (hIso s).1 Z) (fun s => (hexp D hDε hDβ hpU P t ht hIso s).1)
    (congrArg (fun W => ∑ᶠ (z : 𝒢.Tr) (_ : z ∈ 𝒢.S.TL (n + 1)), regularSumAt hG (n + 1) (X.newE 𝒱 Br hBr) W z) hr0)
  -- the gauge transformation
  obtain ⟨w, hw, rfl⟩ := hOrb U hU
  have e3 : isometryConfig 𝒢.S ⟨P, t, ht⟩ ((D 1).U.gauge w) = (P.config t (D 1).U).gauge fun y => w (P.inv (y - t)) :=
    P.config_gauge t _ w
  rw [e3, hgauge _ (hIso 1).1 _ fun y => hw _, hgauge _ (hpU 1) w hw]
  exact h1

end WalkFamilies
end CoreLean

end

end
