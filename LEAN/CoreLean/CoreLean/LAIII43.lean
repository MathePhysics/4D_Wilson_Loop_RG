module

public import CoreLean.CubeField1
public import CoreLean.LAIII29
public import CoreLean.LAIIFC28

@[expose] public section

/-! # The constituents of the second kind at a pair: `eq:constituent-action`

BALABAN_CORE.tex, proof of `prop:localised-action`(iii), "the constituents of the first two kinds", the action terms,
at the restrictions of (ii): for an action term `(j, z)` whose cube `X'` lies in `Z`, a representative `(U, A')` of the
space `𝔘^c_{n+1}(Z; α'₀, α'₁)`, and a field `𝓗` with `a_j‖𝓗(y)‖, a_j²‖∇_𝐔𝓗(y)‖ ⩽ L²h₁w` at the sites `y` of `X'`,
`0 ⩽ w ⩽ 1`, the function of the constituent `((j, z), □)` at the configuration `𝐔 = e^{ia₀A'}U` of the pair is at most
`B_β·28800√N(2 + c_ζ)(α'₀ + (2 + c_ζ)L²h₁)L²·h₁w`, for `|β_j| ⩽ B_β`.

`pair_bound_ad`: `KAction_bound_loc` with `α = α'₀/L²` at a configuration whose transports along the bonds of `X'` are
at most `2` and whose plaquettes on `X'` are at most `α'₀(a₀/a_j)²`; the factor `α'₀ + (2 + c_ζ)h` is bounded at `w = 1`,
as in `pair_bound_bg`. It is used at the pairs of (ii) and at the pairs in the layers of (vi).

`pair_bound_pair`: the hypotheses of `pair_bound_ad` at a representative of the space of `Z`: the plaquettes of `𝐔` on `X' ⊂ Z` are at most
`α'₀(a₀/a_{n+1})² ⩽ α'₀(a₀/a_j)²` (Definition `def:pair-space`(iii), `j ⩽ n`); the transports of `𝐔` along the bonds of
`X'` are at most `2`, since `𝐔 = e^{ia₀A'}U` (`pairConfig_eq_expMul`) with a gauge field `U` and `a_{n+1}‖A'‖ ⩽ α'₁ ⩽ 1/88`
on `Z` (`pairRep_form_bounds`, `moved_hol_le_two` for the path of one bond).
* `pair_bound_ad`, `pair_bound_pair`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete MultiscaleAverages
  RetainedVariational RetainedGauge WalkLocal StepCubes BlockFormDirichlet Transports RetainedAxialRepresentative

variable {N : ℕ} [NeZero N]

/-- **`eq:constituent-action` at a configuration with bounded transports and plaquettes on the cube of the term** (see the
module documentation). -/
theorem pair_bound_ad {G : GaugeGroup N} (hG : G.LieInput) : ∃ cζ : ℝ, 0 < cζ ∧
    ∀ (S : SeqDom) (n : ℕ), n + 1 ≤ S.k → 27 ≤ S.R → S.Ω (n + 2) = ∅ → S.L ^ 3 ≤ S.L ^ S.mM →
    ∀ (Q : PairSetting hG S) (OD : OldTermData S n) (E : ℕ → TermFamily (N := N) S) (β : ℕ → ℝ)
      (cZ : ∀ (τ : OldTerm S) (hj : τ.scale ≤ S.k), ZoneChart S Q (box S n τ) τ.scale hj)
      (hc : ∀ (m : Fin (n + 1)) (_ : {k : Fin 4 → Fin (stepQ S m) // IsGood S m k}), Form1 N (SequenceAverages.N0 S))
      (Θc : ∀ (m : Fin (n + 1)) (_ : {k : Fin 4 → Fin (stepQ S m) // IsGood S m k}),
        Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ)
      (qX : ∀ X : Set (Tor (ellT S.L S.mT)), PairOn (N := N) S X) (Uc : Config N (SequenceAverages.N0 S)),
    -- the action term, and the transports and the plaquettes of the configuration on its cube
    ∀ (j : ℕ) (z : Site (SequenceAverages.N0 S)), (OldTerm.pair j z).Mem OD → ∀ {α₀' : ℝ}, 0 ≤ α₀' →
      (∀ μ y, y ∈ DirectAction.cubeX S.L j z → y + unit _ μ ∈ DirectAction.cubeX S.L j z →
        ∀ Z : Matrix (Fin N) (Fin N) ℂ, ‖Ad (Uc μ y) Z‖ ≤ 2 * ‖Z‖) →
      (∀ μ ν y, μ ≠ ν → PlaqIn (DirectAction.cubeX S.L j z) μ ν y →
        hs (((plaq Uc μ ν y : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1) ≤
          α₀' * (a0 S / ((S.L : ℝ) ^ j * a0 S)) ^ 2) →
    ∀ (Bβ : ℝ), |β j| ≤ Bβ → Real.sqrt N * α₀' ≤ 1 / 512 →
    ∀ h₁ w : ℝ, 0 ≤ h₁ → 0 ≤ w → w ≤ 1 → (2 + cζ) * ((S.L : ℝ) ^ 2 * h₁) ≤ 1 / 512 →
    ∀ (i : GIdx S n) (H : Form1 N (SequenceAverages.N0 S)),
      (∀ y ∈ DirectAction.cubeX S.L j z, sp S.L S.k j * ‖fun μ => H μ y‖ ≤ (S.L : ℝ) ^ 2 * (h₁ * w) ∧
        sp S.L S.k j ^ 2 * ‖fun ι : Fin 4 × Fin 4 => Dfw (aC S) Uc ι.1 (H ι.2) y‖ ≤
          (S.L : ℝ) ^ 2 * (h₁ * w)) →
      ‖consKfP hG Q OD E β cZ qX Uc hc Θc (Sum.inl (OldTerm.pair j z, i)) H‖ ≤
        Bβ * (28800 * Real.sqrt N * (2 + cζ) * (α₀' + (2 + cζ) * ((S.L : ℝ) ^ 2 * h₁)) * (S.L : ℝ) ^ 2) * h₁ * w := by
  obtain ⟨cζ, hcζ, hloc⟩ := KAction_bound_loc (N := N)
  refine ⟨cζ, hcζ, ?_⟩
  intro S n hn hR hΩ hML Q OD E β cZ hc Θc qX Uc j z hmem α₀' hα₀' hAdX hPX Bβ hBβ hsα h₁ w hh₁ hw0 hw1 hsh i H hH
  have hL0 : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have hL2 : (0 : ℝ) < (S.L : ℝ) ^ 2 := by positivity
  -- `α = α'₀/L²`
  set α := α₀' / (S.L : ℝ) ^ 2 with hαd
  have hLα : (S.L : ℝ) ^ 2 * α = α₀' := by rw [hαd]; field_simp
  have hα : 0 ≤ α := by rw [hαd]; positivity
  have hPX' : ∀ μ ν y, μ ≠ ν → PlaqIn (DirectAction.cubeX S.L j z) μ ν y →
      hs (((plaq Uc μ ν y : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1) ≤
        (S.L : ℝ) ^ 2 * α * (a0 S / ((S.L : ℝ) ^ j * a0 S)) ^ 2 := fun μ ν y hμν hP => by
    rw [hLα]; exact hPX μ ν y hμν hP
  have hsm : Real.sqrt N * ((S.L : ℝ) ^ 2 * α) ≤ 1 / 512 := by rw [hLα]; exact hsα
  -- the size `h = L²h₁w ⩽ L²h₁`
  set h := (S.L : ℝ) ^ 2 * (h₁ * w) with hhd
  have hh0 : 0 ≤ h := mul_nonneg hL2.le (mul_nonneg hh₁ hw0)
  have hhL : h ≤ (S.L : ℝ) ^ 2 * h₁ :=
    mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hh₁ hw1) hL2.le
  have hc2 : 0 ≤ 2 + cζ := by linarith only [hcζ]
  have hsh' : (2 + cζ) * h ≤ 1 / 512 := (mul_le_mul_of_nonneg_left hhL hc2).trans hsh
  have hb := hloc S n hn hR hΩ hML OD j z hmem (β j) i Uc α hAdX hPX' hα H h hh0 hsm hsh' hH
  rw [hLα] at hb
  have ha : 0 ≤ 28800 * Real.sqrt N * (2 + cζ) := mul_nonneg (by positivity) hc2
  have hP : α₀' + (2 + cζ) * h ≤ α₀' + (2 + cζ) * ((S.L : ℝ) ^ 2 * h₁) := by
    linarith only [mul_le_mul_of_nonneg_left hhL hc2]
  have hP0 : 0 ≤ α₀' + (2 + cζ) * h := add_nonneg hα₀' (mul_nonneg hc2 hh0)
  have hX0 : 0 ≤ 28800 * Real.sqrt N * (2 + cζ) * (α₀' + (2 + cζ) * h) * h :=
    mul_nonneg (mul_nonneg ha hP0) hh0
  calc ‖consKfP hG Q OD E β cZ qX Uc hc Θc (Sum.inl (OldTerm.pair j z, i)) H‖
      = ‖KAction (β j) (OD.φ j) j z i Uc H‖ := rfl
    _ ≤ |β j| * (28800 * Real.sqrt N * (2 + cζ) * (α₀' + (2 + cζ) * h) * h) := hb
    _ ≤ Bβ * (28800 * Real.sqrt N * (2 + cζ) * (α₀' + (2 + cζ) * ((S.L : ℝ) ^ 2 * h₁)) * h) := by
        refine mul_le_mul hBβ ?_ hX0 ((abs_nonneg _).trans hBβ)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP ha) hh0
    _ = Bβ * (28800 * Real.sqrt N * (2 + cζ) * (α₀' + (2 + cζ) * ((S.L : ℝ) ^ 2 * h₁)) * (S.L : ℝ) ^ 2) * h₁ * w := by
        rw [hhd]; ring


/-- **`eq:constituent-action` at a pair** (see the module documentation). -/
theorem pair_bound_pair {G : GaugeGroup N} (hG : G.LieInput) : ∃ cζ : ℝ, 0 < cζ ∧
    ∀ (S : SeqDom) (n : ℕ), n + 1 ≤ S.k → 27 ≤ S.R → S.Ω (n + 2) = ∅ → S.L ^ 3 ≤ S.L ^ S.mM →
    ∀ (Q : PairSetting hG S) (OD : OldTermData S n) (E : ℕ → TermFamily (N := N) S) (β : ℕ → ℝ)
      (cZ : ∀ (τ : OldTerm S) (hj : τ.scale ≤ S.k), ZoneChart S Q (box S n τ) τ.scale hj)
      (hc : ∀ (m : Fin (n + 1)) (_ : {k : Fin 4 → Fin (stepQ S m) // IsGood S m k}), Form1 N (SequenceAverages.N0 S))
      (Θc : ∀ (m : Fin (n + 1)) (_ : {k : Fin 4 → Fin (stepQ S m) // IsGood S m k}),
        Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    -- the representative of the space of `Z`
      {Zq : Set (Tor (ellT S.L S.mT))} (q : PairOn (N := N) S Zq) (Ux : SupportedConfig S (fineSet S Zq) N)
      (A' : XBonds S Zq → Matrix (Fin N) (Fin N) ℂ) {α₀' α₁' : ℝ},
      PairSpaceRep Q (n + 1) Zq α₀' α₁' α₀' q Ux A' → 0 ≤ α₀' → 0 ≤ α₁' → α₁' ≤ 1 / 88 →
    -- the action term
    ∀ (j : ℕ) (z : Site (SequenceAverages.N0 S)), (OldTerm.pair j z).Mem OD →
      (∀ y ∈ DirectAction.cubeX S.L j z, y ∈ fineSet S Zq) →
    ∀ (Bβ : ℝ), |β j| ≤ Bβ → Real.sqrt N * α₀' ≤ 1 / 512 →
    ∀ h₁ w : ℝ, 0 ≤ h₁ → 0 ≤ w → w ≤ 1 → (2 + cζ) * ((S.L : ℝ) ^ 2 * h₁) ≤ 1 / 512 →
    ∀ (i : GIdx S n) (H : Form1 N (SequenceAverages.N0 S)),
      (∀ y ∈ DirectAction.cubeX S.L j z, sp S.L S.k j * ‖fun μ => H μ y‖ ≤ (S.L : ℝ) ^ 2 * (h₁ * w) ∧
        sp S.L S.k j ^ 2 * ‖fun ι : Fin 4 × Fin 4 => Dfw (aC S) (pairConfig S q) ι.1 (H ι.2) y‖ ≤
          (S.L : ℝ) ^ 2 * (h₁ * w)) →
      ‖consKfP hG Q OD E β cZ (fun X => restrictPairTo S Zq X q) (pairConfig S q) hc Θc
          (Sum.inl (OldTerm.pair j z, i)) H‖ ≤
        Bβ * (28800 * Real.sqrt N * (2 + cζ) * (α₀' + (2 + cζ) * ((S.L : ℝ) ^ 2 * h₁)) * (S.L : ℝ) ^ 2) * h₁ * w := by
  obtain ⟨cζ, hcζ, hAD⟩ := pair_bound_ad (N := N) hG
  refine ⟨cζ, hcζ, ?_⟩
  intro S n hn hR hΩ hML Q OD E β cZ hc Θc Zq q Ux A' α₀' α₁' hq hα₀' hα₁' h88 j z hmem hXZ Bβ hBβ hsα h₁ w hh₁ hw0
    hw1 hsh i H hH
  have ha0 := a0_pos S
  have hjn : j ≤ n := hmem.2.1
  -- the real part is a gauge field
  have hU : (supportedConfigValue S (fineSet S Zq) Ux).IsGaugeField := fun μ x => by
    unfold supportedConfigValue
    split_ifs with h
    · exact G.unitary _ (hq.real_mem _)
    · simp
  have hA1 := (RetainedUnit.pairRep_form_bounds S hq (U := supportedConfigValue S (fineSet S Zq) Ux)
    (A := formValue S Zq A') (fun _ _ _ => rfl) (fun _ _ _ => rfl)).1
  have hcfg := RetainedUnit.pairConfig_eq_expMul S q Ux A' hq.rep
  -- the transports of `𝐔` along the bonds of `X'`
  have hAdX : ∀ μ y, y ∈ DirectAction.cubeX S.L j z → y + unit _ μ ∈ DirectAction.cubeX S.L j z →
      ∀ Z : Matrix (Fin N) (Fin N) ℂ, ‖Ad (pairConfig S q μ y) Z‖ ≤ 2 * ‖Z‖ := fun μ y hy hy' Z => by
    have h2 := moved_hol_le_two (S := S) (X := Zq) (i := n + 1) hU hα₁' h88 hA1 [⟨y, μ, true⟩]
      (fun b hb => by
        rw [List.mem_singleton] at hb
        subst hb
        exact ⟨hXZ y hy, by simpa [Bond.plus] using hXZ _ hy'⟩)
      (by simpa using Nat.one_le_pow _ _ S.Lpos) Z
    rw [hol_singleton] at h2
    have e : pairConfig S q μ y =
        AverageHolo.moveC (supportedConfigValue S (fineSet S Zq) Ux) (((a0 S : ℝ) : ℂ) • formValue S Zq A') μ y := by
      rw [hcfg]
      simp only [CoreLean.expMul, AverageHolo.moveC, Pi.smul_apply, mul_smul]
    rw [e]
    exact h2
  -- the plaquettes of `𝐔` on `X'`: `α'₀(a₀/a_{n+1})² ⩽ α'₀(a₀/a_j)²`
  have hPX : ∀ μ ν y, μ ≠ ν → PlaqIn (DirectAction.cubeX S.L j z) μ ν y →
      hs (((plaq (pairConfig S q) μ ν y : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1) ≤
        α₀' * (a0 S / ((S.L : ℝ) ^ j * a0 S)) ^ 2 := fun μ ν y hμν hP => by
    have hP' : PlaqIn (fineSet S Zq) μ ν y := ⟨hXZ _ hP.1, hXZ _ hP.2.1, hXZ _ hP.2.2.1, hXZ _ hP.2.2.2⟩
    refine (hq.plaq_bound μ ν y hμν hP').trans ?_
    rw [WalkFamilies.sp_eq_a0 (n + 1)]
    refine mul_le_mul_of_nonneg_left ?_ hα₀'
    have hLj : (S.L : ℝ) ^ j * a0 S ≤ (S.L : ℝ) ^ (n + 1) * a0 S :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by exact_mod_cast S.Lpos) (by omega)) ha0.le
    have hpos : 0 < (S.L : ℝ) ^ j * a0 S := mul_pos (pow_pos (by exact_mod_cast S.Lpos) j) ha0
    exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_left ha0.le hpos hLj) 2
  exact hAD S n hn hR hΩ hML Q OD E β cZ hc Θc _ (pairConfig S q) j z hmem hα₀' hAdX hPX Bβ hBβ hsα h₁ w hh₁ hw0 hw1
    hsh i H hH

end RetainedSmallField
end CoreLean

end
