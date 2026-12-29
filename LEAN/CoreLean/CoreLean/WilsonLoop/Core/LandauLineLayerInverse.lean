module

public import CoreLean.SFAnalyticTorus
public import CoreLean.WilsonLoop.Core.FullSeqInverseForms
public import CoreLean.WilsonLoop.Core.LandauLineOperators
public import CoreLean.WilsonLoop.Lattice.CurrentAnalytic

/-!
# The form of the block average along the complex lines of the background

Supplement `S-lem:top-taylor`(ii): along a complex line `A(τ)` of the background the operator
`(Q G_π Q^*)⁻¹` (`landauLayerInverse`) of the pair `(U(τ), J(τ))`, `U(τ) = e^{ia₀A(τ)}`, is
holomorphic in `τ` and its kernel is bounded, on a disc and with constants which do not depend on
the level, the torus, the field nor the sequence of domains.  This is Core
`thm:landau-operators`(i), (iii) at the pairs of the line (`Core/LandauLineOperators.lean`), with
the holomorphy of the averages (`thm:small-field`(ii), upstream's `SFBounds.Qseq_analyticAt_torus`).

## Main statements

* `WilsonLoop.exists_analyticAt_Qseq_moveC_oneC`: the averages are holomorphic at the regular forms
  about `1`.
* `WilsonLoop.analyticAt_landauLayerInverse`: `(Q G_π Q^*)⁻¹` is holomorphic along every
  holomorphic family of pairs `(e^{iX}, J(e^{iX}))` at which `thm:landau-operators` holds.
* `ZeroCouplingSetting.exists_landauLayerInverse_isLandauLine`: along the complex lines of the
  background it is holomorphic and its kernel is bounded, uniformly.

## References

* Supplement `S-lem:top-taylor`(ii).
* Core `def:landau-operators`(iii), (iv), `thm:landau-operators`(i), (iii), `thm:small-field`(ii).
-/

@[expose] public section

open Filter Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices PairConcrete RelativeAverage RetainedVariational SequenceAverages SequenceIndex
  WalkFamilies WalkLocal _root_.CoreLean.GaugeGroup

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

omit [NeZero N] in
/-- **A form bounded in the units of the top level is regular at all the scales**: if `A` and its
differences are at most `ε` in the units of the largest spacing `a₀ L^k`, then `a₀A` is regular on
the torus with the constant `ε` (upstream's `RegField`). -/
theorem regField_of_top_mul_le (S : SeqDom) (A : Form1 N (SequenceAverages.N0 S)) {ε : ℝ}
    (h₁ : ∀ μ x, a0 S * (S.L : ℝ) ^ S.k * ‖A μ x‖ ≤ ε)
    (h₂ : ∀ ν μ x, (a0 S * (S.L : ℝ) ^ S.k) ^ 2 * ‖Dfw (aC S) oneC ν (A μ) x‖ ≤ ε) :
    SFBox.SeqDomBox.RegField S (aC S • A) ε := by
  have ha : 0 < a0 S := a0_pos S
  have han : ‖aC S‖ = a0 S := by
    rw [aC, Complex.norm_real, Real.norm_of_nonneg ha.le]
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hk {i : ℕ} {x : Site (SequenceAverages.N0 S)} (hx : S.ef x ∈ S.Ω i) : i ≤ S.k := by
    by_contra hi
    simp [S.Ω_top i (not_le.1 hi)] at hx
  refine ⟨fun i x μ hx _ ↦ ?_, fun i x μ ν hx _ ↦ ?_⟩
  · rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), Pi.smul_apply, Pi.smul_apply, norm_smul,
      han]
    refine le_trans ?_ (h₁ μ x)
    calc a0 S * ‖A μ x‖ * (S.L : ℝ) ^ i = a0 S * (S.L : ℝ) ^ i * ‖A μ x‖ := by ring
      _ ≤ a0 S * (S.L : ℝ) ^ S.k * ‖A μ x‖ := by gcongr; exact hk hx
  · have hd : (aC S • A) μ (x + unit _ ν) - (aC S • A) μ x =
        aC S ^ 2 • Dfw (aC S) oneC ν (A μ) x := by
      rw [Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, ← smul_sub, Dfw, smul_smul, pow_two,
        mul_assoc, mul_inv_cancel₀ (aC_ne S), mul_one]
      simp [oneC, Ad]
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), hd, norm_smul, norm_pow, han]
    refine le_trans ?_ (h₂ ν μ x)
    calc a0 S ^ 2 * ‖Dfw (aC S) oneC ν (A μ) x‖ * (S.L : ℝ) ^ (2 * i)
        = (a0 S * (S.L : ℝ) ^ i) ^ 2 * ‖Dfw (aC S) oneC ν (A μ) x‖ := by
          rw [mul_comm 2 i, pow_mul]; ring
      _ ≤ (a0 S * (S.L : ℝ) ^ S.k) ^ 2 * ‖Dfw (aC S) oneC ν (A μ) x‖ := by
          gcongr; exact hk hx

/-- **The averages of the `1`-forms are holomorphic at the regular forms about `1`** (Core
`thm:small-field`(ii)): for the scale factor `L` there is `c > 0`, depending on `L` and `G` only,
such that `X ↦ Q(e^{iX})F` is holomorphic at every form `X` which is regular on the torus with the
constant `α ≤ c`: upstream's `SFBounds.Qseq_analyticAt_torus`, read as a move of the configuration
`1`. -/
theorem exists_analyticAt_Qseq_moveC_oneC (hGc : IsClosed G.mats) (L : ℕ) :
    ∃ c > (0 : ℝ), ∀ S : SeqDom, S.L = L → 2 ≤ S.mM →
      ∀ {X : Form1 N (SequenceAverages.N0 S)} {α : ℝ}, 0 ≤ α → α ≤ c →
        SFBox.SeqDomBox.RegField S X α → ∀ F : Form1 N (SequenceAverages.N0 S),
          AnalyticAt ℂ (fun Y : Form1 N (SequenceAverages.N0 S) ↦
            Qseq S (fun _ ↦ True) (fun W : Matˣ ↦ LogM (W : Mat)) (AverageHolo.moveC oneC Y) F)
            X := by
  rcases lt_or_ge L 3 with hL | hL
  · exact ⟨1, one_pos, fun S hS ↦ absurd S.three_le_L (by omega)⟩
  obtain ⟨c, hc, H⟩ := SFBounds.Qseq_analyticAt_torus ((L - 1) / 2) (by omega) G hGc
    (NeZero.pos N)
  have hLp : 0 < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  refine ⟨c / L, by positivity, ?_⟩
  rintro S rfl hm X α hα hαc hX F
  have hcfg (Y : Form1 N (SequenceAverages.N0 S)) :
      SFBox.cfgX Y = AverageHolo.moveC oneC Y := by
    funext μ x
    simp [SFBox.cfgX, AverageHolo.moveC, oneC]
  have hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    have h₁ : S.L * S.L ≤ S.L ^ S.mM := by
      simpa only [pow_two] using Nat.pow_le_pow_right S.Lpos hm
    have h₂ : S.L ^ S.mM ≤ S.R * S.L ^ S.mM := Nat.le_mul_of_pos_left _ S.one_le_R
    exact_mod_cast ((Nat.mul_le_mul_right S.L (show 2 ≤ S.L by omega)).trans h₁).trans h₂
  refine analyticAt_pi_iff.2 fun b ↦ ?_
  simpa only [hcfg] using
    H S rfl hRM (SFBounds.hn_of_mM S hm) hX hα ((le_div_iff₀ hLp).1 hαc) F b

/-- **`(Q G_π Q^*)⁻¹` is holomorphic along the holomorphic families of regular pairs** (Core
`thm:landau-operators`(i)): where `thm:landau-operators` holds at the pair `(e^{iX(p₀)}, J)` of the
torus about `1`, `J` the current, and the averages are holomorphic at `X(p₀)`. -/
theorem analyticAt_landauLayerInverse {S : SeqDom} {hG : G.LieInput} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {X : E → Form1 N (SequenceAverages.N0 S)} {p₀ : E}
    {γ δ B : ℝ} {Bβ : ℝ → ℝ} {Bmix : ℝ → ℝ → ℝ} (hX : AnalyticAt ℂ X p₀)
    (hP : RetainedLandauOperatorsAt hG Set.univ oneC (X p₀)
      (current (PairConcrete.aC S) hG (AverageHolo.moveC oneC (X p₀))) γ δ B Bβ Bmix)
    (hQ : ∀ F : Form1 N (SequenceAverages.N0 S),
      AnalyticAt ℂ (fun Y : Form1 N (SequenceAverages.N0 S) ↦
        Qseq S (fun _ ↦ True) (fun W : Matˣ ↦ LogM (W : Mat)) (AverageHolo.moveC oneC Y) F) (X p₀))
    (ν : LBond S → Mat) :
    AnalyticAt ℂ (fun p ↦ landauLayerInverse S hG (AverageHolo.moveC oneC (X p)) ν) p₀ := by
  obtain ⟨⟨-, -, -, hunit, -, hF, -⟩, -⟩ := hP
  simp only [truncD_univ] at hunit hF
  have hJ : AnalyticAt ℂ (fun p ↦ current (PairConcrete.aC S) hG
      (AverageHolo.moveC oneC (X p))) p₀ :=
    analyticAt_current _ hG fun μ x ↦
      AverageHolo.analyticAt_moveC_apply (fun _ _ ↦ analyticAt_const) hX μ x
  exact retainedLayerInverseL_background_analyticAt hG Set.univ
    (U := fun p ↦ AverageHolo.moveC oneC (X p)) (fun F ↦ (hQ F).comp hX)
    (fun A ↦ (hF A).1.comp_of_eq (hX.prod hJ) rfl) hunit ν

/-- **The kernel of `(Q G_π Q^*)⁻¹` is bounded where `thm:landau-operators` holds** on the torus
(Core `thm:landau-operators`(iii)), at the pair `(e^{iX}U, J)`. -/
theorem retainedLandauLayerKernelBounds_of_operatorsAt {S : SeqDom} {hG : G.LieInput}
    {U : Config N (SequenceAverages.N0 S)} {X J : Form1 N (SequenceAverages.N0 S)}
    {γ δ B : ℝ} {Bβ : ℝ → ℝ} {Bmix : ℝ → ℝ → ℝ}
    (hP : RetainedLandauOperatorsAt hG Set.univ U X J γ δ B Bβ Bmix) :
    RetainedLandauLayerKernelBounds hG Set.univ (AverageHolo.moveC U X)
      (dirichletGpi S hG (retainedFunctionalData Set.univ (AverageHolo.moveC U X) J)) δ B := by
  obtain ⟨-, -, ⟨-, hK, -⟩, -⟩ := hP
  simpa only [truncD_univ] using hK

namespace ZeroCouplingSetting

variable [CompactSpace G.carrier] {L : ℕ}

local notation "h𝔤" => G.lieInput_of_compactSpace

/-- **The form of a complex line is regular in the units of the lattices of the levels** (Supplement
`S-lem:top-taylor`(ii)), with the constant `B₆|τ|‖B‖_∞`, on every sequence of domains of the torus:
upstream's `RegField`, the hypothesis of `thm:small-field`(ii). -/
theorem IsLandauLine.regField {P : ZeroCouplingSetting G L} {n m : ℕ}
    {B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) →
      LieSpace G.lieInput_of_compactSpace}
    {ρ B₆ : ℝ} {A : ℂ → Form1 N (SequenceAverages.N0 (P.levelSeqDom n m n le_rfl))}
    (D : DomainSeq (P.chainScales n m) P.e Scales.le_mT_torusChain P.R)
    (h : P.IsLandauLine n m B ρ B₆ A) {τ : ℂ} (hτ : τ ∈ ball (0 : ℂ) ρ) :
    SFBox.SeqDomBox.RegField D.toSeqDom (PairConcrete.aC D.toSeqDom • A τ)
      (B₆ * ‖τ‖ * ‖B‖) :=
  regField_of_top_mul_le D.toSeqDom (A τ) (h.top_mul_norm_le hτ) (h.top_sq_mul_norm_Dfw_le hτ)

/-- **`(Q G_π Q^*)⁻¹` along the complex lines of the background** (Supplement
`S-lem:top-taylor`(ii); Core `thm:landau-operators`(i), (iii)): there are constants `δ > 0`,
`B' ≥ 0`, depending on `L` and `G` only, and for a constant `B₆` a radius `ρ > 0`, such that in the
regime, for every complex line `A(τ)` through any field `B` on every torus of the chain, every
sequence of domains `D` of the torus and every `τ` in the disc of the line with `|τ|‖B‖_∞ < ρ`, the
operator `(Q G_π Q^*)⁻¹` at the pair `(U(τ), J(τ))`, `U(τ) = e^{ia₀A(τ)}`, is holomorphic at `τ`,
and its kernel has the bound of `thm:landau-operators`(iii) with the constants `δ`, `B'`. -/
theorem exists_landauLayerInverse_isLandauLine [ConnectedSpace G.carrier] :
    ∃ δ > (0 : ℝ), ∃ B' ≥ (0 : ℝ), ∀ {B₆ : ℝ}, 0 ≤ B₆ →
      ∃ ρ > (0 : ℝ), ∀ᶠ P in regime G L, ∀ (n m : ℕ)
        {B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) →
          LieSpace G.lieInput_of_compactSpace}
        {A : ℂ → Form1 N (SequenceAverages.N0 (P.levelSeqDom n m n le_rfl))} {r : ℝ},
        P.IsLandauLine n m B r B₆ A →
        ∀ (D : DomainSeq (P.chainScales n m) P.e Scales.le_mT_torusChain P.R),
        ∀ τ ∈ ball (0 : ℂ) r, ‖τ‖ * ‖B‖ < ρ →
          (∀ ν, AnalyticAt ℂ (fun z ↦ landauLayerInverse D.toSeqDom h𝔤
            (AverageHolo.moveC oneC (PairConcrete.aC D.toSeqDom • A z)) ν) τ) ∧
          RetainedLandauLayerKernelBounds (S := D.toSeqDom) h𝔤 Set.univ
            (AverageHolo.moveC oneC (PairConcrete.aC D.toSeqDom • A τ))
            (dirichletGpi D.toSeqDom h𝔤 (retainedFunctionalData Set.univ
              (AverageHolo.moveC oneC (PairConcrete.aC D.toSeqDom • A τ))
              (current (PairConcrete.aC D.toSeqDom) h𝔤
                (AverageHolo.moveC oneC (PairConcrete.aC D.toSeqDom • A τ))))) δ B' := by
  obtain ⟨c, hc, hQ⟩ := exists_analyticAt_Qseq_moveC_oneC (G := G) G.isClosed_mats L
  obtain ⟨K, a, -, H⟩ :=
    exists_retainedLandauOperatorsAt_isLandauLine_current (G := G) (L := L)
  refine ⟨K.δ, K.δ_pos, K.B, K.B_nonneg, fun {B₆} hB₆ ↦ ?_⟩
  obtain ⟨ρ, hρ, H⟩ := H hB₆
  refine ⟨min ρ (c / (B₆ + 1)), lt_min hρ (by positivity), ?_⟩
  filter_upwards [H] with P H n m B A r hA D τ hτ hτB
  have hP := H n m hA D τ hτ (hτB.trans_le (min_le_left _ _))
  have hm : 2 ≤ P.e := P.K.two_le_eM₁.trans P.eM₁_le
  have hε : B₆ * ‖τ‖ * ‖B‖ ≤ c := by
    have h := (lt_div_iff₀ (by positivity)).1 (hτB.trans_le (min_le_right _ _))
    nlinarith [mul_nonneg (norm_nonneg τ) (norm_nonneg B)]
  exact ⟨analyticAt_landauLayerInverse (S := D.toSeqDom)
      (X := fun z ↦ PairConcrete.aC D.toSeqDom • A z) ((hA.analyticOnNhd τ hτ).fun_const_smul) hP
      (hQ D.toSeqDom rfl hm (by positivity) hε (hA.regField D hτ)),
    retainedLandauLayerKernelBounds_of_operatorsAt hP⟩

end ZeroCouplingSetting

end CoreLean.WilsonLoop
