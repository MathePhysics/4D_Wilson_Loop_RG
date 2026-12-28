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
      {D' : StepData hG 𝒢.S aV0 aV1 B₃ εBF 𝒢.W} {h' : B₃ * D'.ε₁ ≤ cloc} (X' : FluctStep 𝔫 (𝒢.withD D' h') (𝒞.withD D' h')),
      𝔫.F.cGam ≤ c₀ → 𝔫.γ ≤ γ₀ → P₀.ϱ ≤ ν.layer.ϱb → 2 * (27 + R₀.L) * R₀.L ^ ν.mc ≤ R₀.L ^ mM →
      ∀ {χ₀ : ℝ → ℝ}, (∀ b, X.cut.χ b = χ₀) → (∀ b, X'.cut.χ b = χ₀) →
      ∀ {Br : ℝ} (hBr : 1 ≤ Br), Br ≤ 𝒢.Q.Br → ∀ {a₀ a₁ : ℝ}, X.SpaceRadii Br a₀ a₁ →
      ∀ Z, IsLocDomain 𝒢.S (n + 1) Z → Z.Nonempty → Z ⊆ 𝒢.Λ →
      ∀ q U A', PairSpaceRep (𝒢.Q.withBr Br hBr) (n + 1) Z a₀ a₁ a₀ q U A' → PairArgs 𝒢.OD 𝒞.T Z q U → ∀ z, X'.newE 𝒱 Br hBr Z q z = X.newE 𝒱 Br hBr Z q z := by
  obtain ⟨c₀, hc₀, γ₀, hγ₀, H⟩ := new_terms_region hG hGc hconn hN R₀ hR₀ P₀ hP₀ hh hPG
  refine ⟨c₀, hc₀, γ₀, hγ₀, ?_⟩
  intro ν κ mm aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ E₀ 𝔫 𝒢 𝒞 X 𝒱 D' h' X' hc hγ hϱ hM χ₀ hχ hχ' Br hBr hQ a₀ a₁ hR Z hZ hZn hZΛ q U A' hrep ha z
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
    have hca : ArgsCarried (𝒞.withD D' h') m.τ Z' q U := by
      subst e1
      intro q₂ U₂ hq₂ hU₂
      obtain rfl := hpair q q₂ hq₂
      obtain rfl : U₂ = U := funext fun b => hU₂ b.val.1 b.val.2 b.2 b.2
      exact ha
    subst e2
    exact (H X X' 𝒱 hc hγ hϱ hM m hWc hBr hQ hR q U A' hrep ha q' hpc hca (Or.inl rfl) (Or.inl rfl)).2.2 z z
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

/-- **The exponentials of the sums along a path** (the step on the covariance of the proof of `thm:small-field-step`(i)). For every small `𝔤`-valued `B` there is
a path of minimal configurations from the trivial data to the data `e^{iB}`, which is carried by the isometries of the torus to such a path, and along which the
exponential of the sum of the family `𝐄^{(n+1)}` of a step on the torus takes the same values as along the transformed path. The path does not depend on the old
terms. The pairs of the configurations are representatives of the space over themselves. If the sums of the old families are real up to their value at the
trivial data, then the exponential is real. The old terms are read at the minimal
configurations for small real data, which are supposed to be arguments of their classes. -/
theorem sum_exp_path (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hN : 1 ≤ N) (R₀ : SeqDom) (hR₀ : 28 ≤ R₀.L)
    (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) (hh : 1 ≤ hS R₀) (hPG : GridGood G hG hGc hconn (hS R₀) hh P₀) :
    ∃ cΓ γ₀ : ℝ, 0 < cΓ ∧ 0 < γ₀ ∧ ∀ {aV0 aV1 B₃ εBF : ℝ} (_ : 1 ≤ B₃) (_ : StepDataExist hG R₀.L aV0 aV1 B₃ εBF) {rM : ℝ}
      (_ : 0 < rM) (_ : ∃ r, G.IsLogRadius r ∧ rM ≤ r / (16 * Lr (hS R₀))),
    ∃ (m R : ℕ) (a₆ c₀ a : ℝ), 0 < a₆ ∧ 0 < c₀ ∧ 0 < a ∧ ∀ r : ℝ, 0 < r → ∃ εc : ℝ, 0 < εc ∧
    ∀ {ν : SettingNumbers} {κ mm cloc : ℝ} {k n mM : ℕ} {ρ : RefNumbers} {α₀ α₁ E₀ : ℝ} {𝔫 : FluctNums}
      {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM},
      𝔫.rM = rM → 𝔫.F.cGam ≤ cΓ → 𝔫.γ ≤ γ₀ → 𝔫.εf ≤ εc → 0 < cloc → 𝒢.IsTorus →
      CovNumbers P₀ ν B₃ mM m R a₆ c₀ a α₀ α₁ r 𝒢.D.ε₁ →
      ∀ {Br : ℝ} (hBr : 1 ≤ Br), Br ≤ 𝒢.Q.Br → ∀ {a₀ a₁ : ℝ}, 0 < a₀ → 0 < a₁ → mm / 2 ≤ a₀ → a₀ ≤ a₆ → a₁ ≤ a₆ →
      ∀ (hj : n + 1 ≤ 𝒢.S.k) {ε₁ : ℝ}, 0 < ε₁ → ∃ ε : ℝ, 0 < ε ∧
      ∀ B : LBond (fullSeq 𝒢.S (n + 1) hj) → Matrix (Fin N) (Fin N) ℂ, (∀ c, B c ∈ G.lie) → (∀ c, ‖B c‖ ≤ ε) →
      ∃ Wp : ℝ → Config N (SequenceAverages.N0 𝒢.S), Continuous Wp ∧ (∀ s, SmallMin hG 𝒢.S 𝒢.Q.P.aV0 (n + 1) hj ε₁ (Wp s)) ∧
        (∀ U : Config N (SequenceAverages.N0 𝒢.S), MinimalField (fullSeq 𝒢.S (n + 1) hj) hG 𝒢.Q.P.aV0 (fun c => expU (Complex.I • B c)) U →
          ∃ w : Site (SequenceAverages.N0 𝒢.S) → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, w x ∈ G.carrier) ∧ U = (Wp 1).gauge w) ∧
        (∀ U : Config N (SequenceAverages.N0 𝒢.S), MinimalField (fullSeq 𝒢.S (n + 1) hj) hG 𝒢.Q.P.aV0 (fun _ => 1) U →
          ∃ w : Site (SequenceAverages.N0 𝒢.S) → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, w x ∈ G.carrier) ∧ U = (Wp 0).gauge w) ∧
        ∀ (P : SignedPerm) (t : Site (SequenceAverages.N0 𝒢.S)), 𝒢.S.ef t ∈ 𝒢.S.TL (n + 1) →
          P.config t (Wp 0) = Wp 0 ∧ (∀ s, SmallMin hG 𝒢.S 𝒢.Q.P.aV0 (n + 1) hj ε₁ (P.config t (Wp s))) ∧
          ∀ {𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀} (X : FluctStep 𝔫 𝒢 𝒞) (𝒱 : LAPots 𝔫 hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ E₀),
          (∀ (D : StepData hG 𝒢.S aV0 aV1 B₃ εBF 𝒢.W) (h : B₃ * D.ε₁ ≤ cloc),
            BgArgs 𝒢.OD 𝒞.T D.U → ∃ X' : FluctStep 𝔫 (𝒢.withD D h) (𝒞.withD D h), X'.cut = X.cut) →
          ∀ {χ₀ : ℝ → ℝ}, (∀ b, X.cut.χ b = χ₀) → X.SpaceRadii Br a₀ a₁ →
          (∀ W, SmallMin hG 𝒢.S 𝒢.Q.P.aV0 (n + 1) hj ε₁ W → BgArgs 𝒢.OD 𝒞.T W) → ∀ s,
            (∀ Z, IsLocDomain 𝒢.S (n + 1) Z →
              PairSpaceRep (𝒢.Q.withBr Br hBr) (n + 1) Z a₀ a₁ a₀ (currentPair 𝒢.S hG Z (Wp s)) (restrictSupport 𝒢.S (RetainedSmallField.fineSet 𝒢.S Z) (Wp s)) 0 ∧
              PairSpaceRep (𝒢.Q.withBr Br hBr) (n + 1) Z a₀ a₁ a₀ (currentPair 𝒢.S hG Z (P.config t (Wp s))) (restrictSupport 𝒢.S (RetainedSmallField.fineSet 𝒢.S Z) (P.config t (Wp s))) 0) ∧
            Complex.exp (∑ᶠ (z : 𝒢.Tr) (_ : z ∈ 𝒢.S.TL (n + 1)), regularSumAt hG (n + 1) (X.newE 𝒱 Br hBr) (P.config t (Wp s)) z) = Complex.exp (∑ᶠ (z : 𝒢.Tr) (_ : z ∈ 𝒢.S.TL (n + 1)), regularSumAt hG (n + 1) (X.newE 𝒱 Br hBr) (Wp s) z) ∧
            ((∀ j, 1 ≤ j → ∀ hjn : j ≤ n, RealSums hG 𝒢.S 𝒢.Q.P.aV0 j (hjn.trans 𝒢.step.lt_k.le) (𝒞.T j).E) →
              (Complex.exp (∑ᶠ (z : 𝒢.Tr) (_ : z ∈ 𝒢.S.TL (n + 1)), regularSumAt hG (n + 1) (X.newE 𝒱 Br hBr) (Wp s) z)).im = 0) := by
  obtain ⟨cΓ, γ₁, hcΓ, hγ₁, H⟩ := step_exp_iso G hG hGc hconn hN R₀ hR₀ P₀ hP₀
  obtain ⟨c₂, hc₂, γ₂, hγ₂, HI⟩ := newE_withD hG hGc hconn hN R₀ hR₀ P₀ hP₀ hh hPG
  refine ⟨min cΓ c₂, min γ₁ γ₂, lt_min hcΓ hc₂, lt_min hγ₁ hγ₂, ?_⟩
  intro aV0 aV1 B₃ εBF hB₃1 hData rM hrM hrMG
  obtain ⟨m₁, R₁, a₆, c₀, a, ha₆, hc₀, ha, H⟩ := H hB₃1 hData hrM hrMG
  obtain ⟨m₂, R₂, a₇, ha₇, HP⟩ := data_path G hG hGc hconn R₀ P₀ hP₀ hB₃1 hData
  refine ⟨max m₁ m₂, max R₁ R₂, min a₆ a₇, c₀, a, lt_min ha₆ ha₇, hc₀, ha, fun r hr => ?_⟩
  obtain ⟨εc, hεc, H⟩ := H r hr
  refine ⟨εc, hεc, ?_⟩
  intro ν κ mm cloc k n mM ρ α₀ α₁ E₀ 𝔫 𝒢 hrM' hcg hγ hεf hcl hT hNum Br hBr hBrQ a₀ a₁ hpos₀ hpos₁ hmm ha₀6 ha₁6 hj ε₁ hε₁
  have hB₃ : 0 < B₃ := zero_lt_one.trans_le hB₃1
  have hSL := 𝒢.L_eq
  obtain ⟨hcg₁, hcg₂⟩ := le_min_iff.1 hcg
  obtain ⟨hγ₁', hγ₂'⟩ := le_min_iff.1 hγ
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
  obtain ⟨e, he, he1, he2, he3, he4⟩ : ∃ e : ℝ, 0 < e ∧ e ≤ r ∧ B₃ * e ≤ a ∧ B₃ * e ≤ cloc ∧ e ≤ ε₁ :=
    ⟨min (min r ε₁) (min (a / B₃) (cloc / B₃)), by positivity, (min_le_left _ _).trans (min_le_left _ _),
      (le_div_iff₀' hB₃).1 ((min_le_right _ _).trans (min_le_left _ _)),
      (le_div_iff₀' hB₃).1 ((min_le_right _ _).trans (min_le_right _ _)), (min_le_left _ _).trans (min_le_right _ _)⟩
  obtain ⟨ε, hε, HP⟩ := HP 𝒢.S (𝒢.Q.withBr Br hBr) hSL 𝒢.numbers.P_eq q1 q2 q3 (by rw [𝒢.mM_eq]; exact hm₂)
    (by rw [hSL, 𝒢.mM_eq]; exact hR₂) 𝒢.step.sep 𝒢.wide hj hT.Ω 𝒢.step.empty hpos₀ hpos₁
    (ha₀6.trans (min_le_right _ _)) (ha₁6.trans (min_le_right _ _)) e he
  have hΛ : ∀ Z : Set 𝒢.Tr, Z ⊆ 𝒢.Λ := fun Z => by rw [hT.Λ]; exact subset_univ _
  refine ⟨ε, hε, fun B hB hBn => ?_⟩
  obtain ⟨D, hcont, hDε, hDβ, hpU, hOrb, hOrb0, hIso⟩ := HP B hB hBn
  refine ⟨fun s => (D s).U, hcont, fun s => (hpU s).2.mono he4, hOrb, hOrb0, fun P t ht =>
    ⟨(hIso P t ht).1, fun s => ((hIso P t ht).2 s).1.2.mono he4, ?_⟩⟩
  intro 𝒞 X 𝒱 hEx χ₀ hχ hrad hbg
  -- the family of a step with other data, at the background of this step
  have hdata : ∀ {D₁ : StepData hG 𝒢.S aV0 aV1 B₃ εBF 𝒢.W} {h₁ : B₃ * D₁.ε₁ ≤ cloc} (X₁ : FluctStep 𝔫 (𝒢.withD D₁ h₁) (𝒞.withD D₁ h₁)),
      (∀ b, X₁.cut.χ b = χ₀) →
      ∑ᶠ (z : 𝒢.Tr) (_ : z ∈ 𝒢.S.TL (n + 1)), regularSumAt hG (n + 1) (X₁.newE 𝒱 Br hBr) D₁.U z =
        ∑ᶠ (z : 𝒢.Tr) (_ : z ∈ 𝒢.S.TL (n + 1)), regularSumAt hG (n + 1) (X.newE 𝒱 Br hBr) D₁.U z := fun {D₁ h₁} X₁ hχ₁ => by
    refine finsum_congr fun z => finsum_congr fun hz => finsum_congr fun Z => finsum_congr fun hZ => ?_
    have hrep := (𝒱.clauses (𝒢.withD D₁ h₁)).2.2.2.2.2.1 (n + 1) (by omega) le_rfl Z hZ.1 ((hΛ Z).trans X.inner.sub) Br hBr a₀ a₁ hmm
      hrad.pos₁
    exact HI X 𝒱 X₁ hcg₂ hγ₂' hNum.layer hNum.mesh hχ hχ₁ hBr hBrQ hrad Z hZ.1 ⟨z, hZ.2⟩ (hΛ Z) _ _ _ hrep
      (X₁.bgArgs.pair subset_rfl) z
  -- the exponentials at two configurations of the path
  have hexp : ∀ (D : ℝ → StepData hG 𝒢.S aV0 aV1 B₃ εBF 𝒢.W), (∀ s, (D s).ε₁ ≤ e) →
      (∀ s, ∃ β : Form1 N (nn (hS 𝒢.S) 𝒢.S.mT 𝒢.S.k (n + 1)), (∀ μ x, β μ x ∈ G.lie) ∧ ‖β‖ ≤ e ∧
        ∀ μ x, averaged 𝒢.S (D s).U (n + 1) μ x = expU (Complex.I • β μ x)) →
      (∀ s, SmallMin hG 𝒢.S 𝒢.Q.P.aV0 (n + 1) hj e (D s).U) →
      ∀ (P : SignedPerm) (t : Site (SequenceAverages.N0 𝒢.S)), 𝒢.S.ef t ∈ 𝒢.S.TL (n + 1) →
      (∀ s, SmallMin hG 𝒢.S 𝒢.Q.P.aV0 (n + 1) hj e (P.config t (D s).U) ∧
        ∃ D' : StepData hG 𝒢.S aV0 aV1 B₃ εBF 𝒢.W, D'.ε₁ ≤ e ∧ D'.U = P.config t (D s).U) → ∀ s, (∀ Z, IsLocDomain 𝒢.S (n + 1) Z →
        PairSpaceRep (𝒢.Q.withBr Br hBr) (n + 1) Z a₀ a₁ a₀ (currentPair 𝒢.S hG Z ((D s).U)) (restrictSupport 𝒢.S (RetainedSmallField.fineSet 𝒢.S Z) ((D s).U)) 0 ∧
        PairSpaceRep (𝒢.Q.withBr Br hBr) (n + 1) Z a₀ a₁ a₀ (currentPair 𝒢.S hG Z (P.config t (D s).U)) (restrictSupport 𝒢.S (RetainedSmallField.fineSet 𝒢.S Z) (P.config t (D s).U)) 0) ∧ Complex.exp (∑ᶠ (z : 𝒢.Tr) (_ : z ∈ 𝒢.S.TL (n + 1)),
      regularSumAt hG (n + 1) (X.newE 𝒱 Br hBr) (P.config t (D s).U) z) = Complex.exp (∑ᶠ (z : 𝒢.Tr) (_ : z ∈ 𝒢.S.TL (n + 1)),
        regularSumAt hG (n + 1) (X.newE 𝒱 Br hBr) (D s).U z) ∧
      ((∀ j, 1 ≤ j → ∀ hjn : j ≤ n, RealSums hG 𝒢.S 𝒢.Q.P.aV0 j (hjn.trans 𝒢.step.lt_k.le) (𝒞.T j).E) →
        (Complex.exp (∑ᶠ (z : 𝒢.Tr) (_ : z ∈ 𝒢.S.TL (n + 1)),
          regularSumAt hG (n + 1) (X.newE 𝒱 Br hBr) (D s).U z)).im = 0) := fun D hDε hDβ hpU P t ht hIso s => by
    obtain ⟨hpR, D', hD'ε, hD'U⟩ := hIso s
    have h₁ : B₃ * (D s).ε₁ ≤ cloc := (mul_le_mul_of_nonneg_left (hDε s) hB₃.le).trans he3
    have h₂ : B₃ * D'.ε₁ ≤ cloc := (mul_le_mul_of_nonneg_left hD'ε hB₃.le).trans he3
    obtain ⟨X₁, hX₁⟩ := hEx (D s) h₁ (hbg _ ((hpU s).mono he4))
    obtain ⟨X₂, hX₂⟩ := hEx D' h₂ (hD'U ▸ hbg _ (hpR.mono he4))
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
    have e₁ := hdata X₁ hχ₁
    have e₂ := hdata X₂ hχ₂
    refine ⟨fun Z hZ => ⟨(𝒱.clauses (𝒢.withD (D s) h₁)).2.2.2.2.2.1 (n + 1) (by omega) le_rfl Z hZ ((hΛ Z).trans X.inner.sub) Br hBr a₀ a₁ hmm hpos₁, ?_⟩,
      ?_, fun hR => by rw [← e₁]; exact hre hR⟩
    · rw [← hD'U]
      exact (𝒱.clauses (𝒢.withD D' h₂)).2.2.2.2.2.1 (n + 1) (by omega) le_rfl Z hZ ((hΛ Z).trans X.inner.sub) Br hBr a₀ a₁ hmm hpos₁
    rw [← hD'U]
    exact (congrArg Complex.exp e₂).symm.trans (h.trans (congrArg Complex.exp e₁))
  exact hexp (fun s => (D s).ofUniv hT.W_eq) hDε hDβ (fun s => (hpU s).2) P t ht fun s => ⟨((hIso P t ht).2 s).1.2, by
    obtain ⟨D', h1, h2⟩ := ((hIso P t ht).2 s).2
    exact ⟨D'.ofUniv hT.W_eq, h1, h2⟩⟩

/-- **`thm:small-field-step`(i), the property (iv), and (iv), the reality.** The sum of the terms of the family `𝐄^{(n+1)}` of a
step on the torus takes the same values at a minimal configuration `U` for small `𝔤`-valued data `e^{iB}` and at `rU`, for every
isometry `r` of the torus which maps `T^{(n+1)}` onto itself (see the module documentation). If the sums of the old families are
real up to their value at the trivial data, then so are the sums of `𝐄^{(n+1)}`: along the path the exponential of the sum is
real, so the imaginary part of the sum is constant. The hypotheses on the classes of the old terms are: these can be read at the minimal
configurations for small real data, and the sums of `𝐄^{(n+1)}` at these are invariant under the gauge transformations with values in `G` and
continuous along paths. For families on the whole spaces see `sums_of_isFull`. -/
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
      (∀ (D : StepData hG 𝒢.S aV0 aV1 B₃ εBF 𝒢.W) (h : B₃ * D.ε₁ ≤ cloc),
        BgArgs 𝒢.OD 𝒞.T D.U → ∃ X' : FluctStep 𝔫 (𝒢.withD D h) (𝒞.withD D h), X'.cut = X.cut) →
      ∀ {χ₀ : ℝ → ℝ}, (∀ b, X.cut.χ b = χ₀) →
      ∀ {Br : ℝ} (hBr : 1 ≤ Br), Br ≤ 𝒢.Q.Br → ∀ {a₀ a₁ : ℝ}, X.SpaceRadii Br a₀ a₁ → mm / 2 ≤ a₀ → a₀ ≤ a₆ → a₁ ≤ a₆ →
      ∀ (hj : n + 1 ≤ 𝒢.S.k) {ε₁ : ℝ}, 0 < ε₁ →
      (∀ W, SmallMin hG 𝒢.S 𝒢.Q.P.aV0 (n + 1) hj ε₁ W → BgArgs 𝒢.OD 𝒞.T W) →
      (∀ W, SmallMin hG 𝒢.S 𝒢.Q.P.aV0 (n + 1) hj ε₁ W →
        ∀ w : Site (SequenceAverages.N0 𝒢.S) → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, w x ∈ G.carrier) →
        ∑ᶠ (z : 𝒢.Tr) (_ : z ∈ 𝒢.S.TL (n + 1)), regularSumAt hG (n + 1) (X.newE 𝒱 Br hBr) (W.gauge w) z =
          ∑ᶠ (z : 𝒢.Tr) (_ : z ∈ 𝒢.S.TL (n + 1)), regularSumAt hG (n + 1) (X.newE 𝒱 Br hBr) W z) →
      (∀ W : ℝ → Config N (SequenceAverages.N0 𝒢.S), Continuous W → (∀ s, SmallMin hG 𝒢.S 𝒢.Q.P.aV0 (n + 1) hj ε₁ (W s)) →
        Continuous fun s => ∑ᶠ (z : 𝒢.Tr) (_ : z ∈ 𝒢.S.TL (n + 1)), regularSumAt hG (n + 1) (X.newE 𝒱 Br hBr) (W s) z) →
      (∃ ε : ℝ, 0 < ε ∧ ∀ (r : TorusIsometry 𝒢.S (n + 1))
        (B : LBond (fullSeq 𝒢.S (n + 1) hj) → Matrix (Fin N) (Fin N) ℂ), (∀ c, B c ∈ G.lie) → (∀ c, ‖B c‖ ≤ ε) →
        ∀ U : Config N (SequenceAverages.N0 𝒢.S),
          MinimalField (fullSeq 𝒢.S (n + 1) hj) hG 𝒢.Q.P.aV0 (fun c => expU (Complex.I • B c)) U →
          ∑ᶠ (z : 𝒢.Tr) (_ : z ∈ 𝒢.S.TL (n + 1)), regularSumAt hG (n + 1) (X.newE 𝒱 Br hBr) (isometryConfig 𝒢.S r U) z =
            ∑ᶠ (z : 𝒢.Tr) (_ : z ∈ 𝒢.S.TL (n + 1)), regularSumAt hG (n + 1) (X.newE 𝒱 Br hBr) U z) ∧
      ((∀ j, 1 ≤ j → ∀ hjn : j ≤ n, RealSums hG 𝒢.S 𝒢.Q.P.aV0 j (hjn.trans 𝒢.step.lt_k.le) (𝒞.T j).E) →
        RealSums hG 𝒢.S 𝒢.Q.P.aV0 (n + 1) hj (X.newE 𝒱 Br hBr)) := by
  obtain ⟨cΓ, γ₀, hcΓ, hγ₀, H⟩ := sum_exp_path G hG hGc hconn hN R₀ hR₀ P₀ hP₀ hh hPG
  refine ⟨cΓ, γ₀, hcΓ, hγ₀, ?_⟩
  intro aV0 aV1 B₃ εBF hB₃1 hData rM hrM hrMG
  obtain ⟨m, R, a₆, c₀, a, ha₆, hc₀, ha, H⟩ := H hB₃1 hData hrM hrMG
  refine ⟨m, R, a₆, c₀, a, ha₆, hc₀, ha, fun r hr => ?_⟩
  obtain ⟨εc, hεc, H⟩ := H r hr
  refine ⟨εc, hεc, ?_⟩
  intro ν κ mm cloc k n mM ρ α₀ α₁ E₀ 𝔫 𝒢 𝒞 X 𝒱 hrM' hcg hγ hεf hcl hT hNum hEx χ₀ hχ Br hBr hBrQ a₀ a₁ hrad hmm ha₀6 ha₁6 hj ε₁ hε₁ hbg hgauge hcs
  obtain ⟨ε, hε, H⟩ := H (ρ := ρ) (E₀ := E₀) hrM' hcg hγ hεf hcl hT hNum hBr hBrQ hrad.pos₀ hrad.pos₁ hmm ha₀6 ha₁6 hj hε₁
  refine ⟨⟨ε, hε, fun rr B hB hBn U hU => ?_⟩, fun hR => ⟨ε, hε, fun B hB hBn U U₁ hU hU₁ => ?_⟩⟩
  rotate_left
  · -- the reality: the isometry is the identity
    obtain ⟨Wp, hcont, hWp, hOrb, hOrb0, hIso⟩ := H B hB hBn
    have ht : 𝒢.S.ef (0 : Site (SequenceAverages.N0 𝒢.S)) ∈ 𝒢.S.TL (n + 1) := 𝒢.S.ef_mem_TL_of fun ν => ⟨0, by rw [mul_zero, Int.cast_zero]; rfl⟩
    have h1 := im_eq_of_exp_real (hcs _ hcont hWp) fun s => ((hIso SignedPerm.idPerm 0 ht).2.2 X 𝒱 hEx hχ hrad hbg s).2.2 hR
    obtain ⟨w, hw, rfl⟩ := hOrb U hU
    obtain ⟨w₁, hw₁, rfl⟩ := hOrb0 U₁ hU₁
    rw [hgauge _ (hWp 1) w hw, hgauge _ (hWp 0) w₁ hw₁, Complex.sub_im]
    exact sub_eq_zero.2 h1
  obtain ⟨P, t, ht⟩ := rr
  obtain ⟨Wp, hcont, hWp, hOrb, -, hIso⟩ := H B hB hBn
  obtain ⟨hr0, hrW, hIso⟩ := hIso P t ht
  have h1 := eq_of_exp_path (hcs _ hcont hWp) (hcs _ ((P.continuous_config t).comp hcont) hrW) (fun s => (hIso X 𝒱 hEx hχ hrad hbg s).2.1)
    (congrArg (fun W => ∑ᶠ (z : 𝒢.Tr) (_ : z ∈ 𝒢.S.TL (n + 1)), regularSumAt hG (n + 1) (X.newE 𝒱 Br hBr) W z) hr0)
  -- the gauge transformation
  obtain ⟨w, hw, rfl⟩ := hOrb U hU
  have e3 : isometryConfig 𝒢.S ⟨P, t, ht⟩ ((Wp 1).gauge w) = (P.config t (Wp 1)).gauge fun y => w (P.inv (y - t)) :=
    P.config_gauge t _ w
  rw [e3, hgauge _ (hrW 1) _ fun y => hw _, hgauge _ (hWp 1) w hw]
  exact h1

/-- **The hypotheses of `new_sum_covariant` on the sums for old terms on the whole spaces**: the sums of `𝐄^{(n+1)}` at the minimal
configurations for small real data are invariant under the gauge transformations with values in `G` and continuous along paths. -/
theorem sums_of_isFull (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hN : 1 ≤ N) (R₀ : SeqDom) (hR₀ : 28 ≤ R₀.L)
    (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ a₆ : ℝ, 0 < a₆ ∧ ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ γ₀ : ℝ, 0 < γ₀ ∧
    ∀ {ν : SettingNumbers} {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ} {ρ : RefNumbers} {α₀ α₁ E₀ : ℝ} {𝔫 : FluctNums}
      {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM} {𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀} (X : FluctStep 𝔫 𝒢 𝒞)
      (𝒱 : LAPots 𝔫 hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ E₀),
      (∀ j, (𝒞.T j).IsFull) → 𝔫.F.cGam ≤ c₀ → 𝔫.γ ≤ γ₀ → P₀.ϱ ≤ ν.layer.ϱb → 2 * (27 + R₀.L) * R₀.L ^ ν.mc ≤ R₀.L ^ mM →
      ν.βd ≤ P₀.βb → 𝒢.Λ = univ →
      ∀ {Br : ℝ} (hBr : 1 ≤ Br), Br ≤ 𝒢.Q.Br → ∀ {a₀ a₁ : ℝ}, X.SpaceRadii Br a₀ a₁ → a₀ ≤ a₆ → a₁ ≤ a₆ →
      ∀ hj : n + 1 ≤ 𝒢.S.k, ∃ ε₁ : ℝ, 0 < ε₁ ∧
      (∀ W, SmallMin hG 𝒢.S 𝒢.Q.P.aV0 (n + 1) hj ε₁ W →
        ∀ w : Site (SequenceAverages.N0 𝒢.S) → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, w x ∈ G.carrier) →
        ∑ᶠ (z : 𝒢.Tr) (_ : z ∈ 𝒢.S.TL (n + 1)), regularSumAt hG (n + 1) (X.newE 𝒱 Br hBr) (W.gauge w) z =
          ∑ᶠ (z : 𝒢.Tr) (_ : z ∈ 𝒢.S.TL (n + 1)), regularSumAt hG (n + 1) (X.newE 𝒱 Br hBr) W z) ∧
      ∀ W : ℝ → Config N (SequenceAverages.N0 𝒢.S), Continuous W → (∀ s, SmallMin hG 𝒢.S 𝒢.Q.P.aV0 (n + 1) hj ε₁ (W s)) →
        Continuous fun s => ∑ᶠ (z : 𝒢.Tr) (_ : z ∈ 𝒢.S.TL (n + 1)), regularSumAt hG (n + 1) (X.newE 𝒱 Br hBr) (W s) z := by
  obtain ⟨a₆, ha₆, HM⟩ := smallMin_classes G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨c₀, hc₀, γ₀, hγ₀, HT⟩ := new_terms hG hGc hconn hN R₀ hR₀ P₀ hP₀
  refine ⟨a₆, ha₆, c₀, hc₀, γ₀, hγ₀, ?_⟩
  intro ν κ mm aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ E₀ 𝔫 𝒢 𝒞 X 𝒱 hful hc hγ hϱ hM hβd hΛ Br hBr hBrQ a₀ a₁ hrad ha₀ ha₁ hj
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hϱ', hβb⟩ := id 𝒢.numbers.P_eq
  obtain ⟨ε₁, hε₁, hm⟩ := HM 𝒢.S (𝒢.Q.withBr Br hBr) 𝒢.L_eq 𝒢.numbers.P_eq
    (by show 𝒢.Q.P.ϱ ≤ 𝒢.Q.layer.ϱb; rw [hϱ', 𝒢.numbers.layer_eq]; exact hϱ)
    (by show 2 * (27 + 𝒢.S.L) * 𝒢.S.L ^ 𝒢.Q.mc ≤ 𝒢.S.L ^ 𝒢.S.mM; rw [𝒢.L_eq, 𝒢.numbers.mc_eq, 𝒢.mM_eq]; exact hM)
    (by show 𝒢.Q.βd ≤ 𝒢.Q.P.βb; rw [hβb, 𝒢.numbers.βd_eq]; exact hβd) (Nat.succ_pos n) hj hrad.pos₀ hrad.pos₁ ha₀ ha₁
  have hterm := fun (Z : Set 𝒢.Tr) (hZ : IsLocDomain 𝒢.S (n + 1) Z) =>
    HT X 𝒱 hful hc hγ hϱ hM hBr hBrQ hrad Z hZ (hΛ ▸ subset_univ _)
  refine ⟨ε₁, hε₁, fun W hW w hw => ?_, fun W hWc hW => ?_⟩
  · refine finsum_congr fun z => finsum_congr fun hz => finsum_congr fun Z => finsum_congr fun hZ => ?_
    rw [← currentPair_gauge 𝒢.S hG Z W w fun x => X.lieC (hw x)]
    exact (hterm Z hZ.1 z ⟨hz, hZ.2⟩).2.1 _ (hm W hW Z).1 w hw
  · exact continuous_sum_path hG hj (fun Z => space_sub_manifold X.lieC) (fun Z hZ z hz => (hterm Z hZ z hz).1) hWc
      fun s Z => (hm (W s) (hW s) Z).1

end WalkFamilies
end CoreLean

end

end
