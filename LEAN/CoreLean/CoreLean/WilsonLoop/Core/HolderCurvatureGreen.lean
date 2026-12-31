module

public import CoreLean.LocalUnitsFinal
public import CoreLean.PropagatorsCorTheorem
public import CoreLean.RetainedDivergenceSources
public import CoreLean.RetainedUnitLatticeLandau
public import CoreLean.WilsonLoop.Core.HolderCurvature

/-!
# The Green operator on divergence sources at a regular field — `C-lem:divergence-sources`

The proof of `S-lem:holder-landau` recovers the field of the Landau gauge from the identity
`Δ_𝖺 A = D^*_{U₀}K + p` with the operator `G = Δ_𝖺⁻¹` of the background `U₀`.  For the source
`D^*_{U₀}K` it uses Core `C-lem:divergence-sources`(ii).  This file states that bound with its
hypotheses replaced by those of the lemma, wide regularity and small plaquettes of `U₀`, and with
constants chosen before the sequence of domains.

## Main statements

* `exists_landauFieldNorm_green_divergence_le`: `‖G D^*_{U₀} K‖_ϖ ≤ B ‖K‖_{β,(-2),ϖ}` for every
  `2`-form `K`, where the threshold `m_W` of `m_M`, the rate `r` and the bound `c` of `L^{m_M} α₀`
  do not depend on the exponent `β`, and `B` depends on `L`, `G` and `β` only.

## Implementation notes

The statement holds for every sequence `S` with `S.L = L`, hence for the truncated sequences
`S.truncate m` of the induction of `C-thm:landau-gauge`, which have the same `L`, `M`, `R` and
torus, with the same constants.

## References

* Core, `C-lem:divergence-sources`(ii), `C-thm:propagators`, `C-lem:global-bounds`,
  `C-lem:global-holder`.
* Supplement, the proof of `S-lem:holder-landau`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages PairConcrete WalkLocal SFBounds SmallFieldBlocks Transports
  WalkBridge

variable {N : ℕ} [NeZero N]

/-- **The `GD*K` estimate of `C-lem:divergence-sources`(ii) at a field with values in `G`** (the
perturbation `A' = 0`), from the bounds of the propagators. -/
theorem landauFieldNorm_green_divergence_le_of_bounds {S : SeqDom} {G : GaugeGroup N}
    (hG : G.LieInput) {ΩD : Set (Tor (ellT S.L S.mT))} (hWide : WideDom S (S.ef ⁻¹' ΩD))
    (hR : 21 * S.L ≤ S.R) (hmM : 2 ≤ S.mM) (hGC : G.carrier ≤ G.complexified)
    {U₀ : Config N (SequenceAverages.N0 S)} (hU₀ : LatticeKappa.IsGField G U₀)
    (hPlaq : ∀ j ≤ S.k, LatticePaths.PlaqBound U₀ (S.toDomSeq.Ω j)
      ((1 / 4 : ℝ) * (a0 S / sp S.L S.k j) ^ 2))
    {r β B₀ Bβ B'₀ B'β : ℝ} (hr : 0 < r) (hβ : 0 < β) (hβ₁ : β < 1) (hB₀ : 0 ≤ B₀)
    (hBβ : 0 ≤ Bβ) (hB'₀ : 0 ≤ B'₀)
    (hProp : PhysicalPropagatorBounds hG ΩD U₀ U₀ r β β B₀ Bβ B'₀ B'β)
    (hLog : 32 * Real.log S.L / r ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hSum : S.toContSeq.r1 (1 / 2) (r / 2) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    {w : Bp S → ℝ} (hw : landauWeightOfRate (r / 8) w) (K : Form2 N (SequenceAverages.N0 S)) :
    landauFieldNorm U₀ w (GsD S hG (fun _ => True)
        (fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U₀ 1
        (S.ef ⁻¹' ΩD) (aC_ne S) (Ds2 (aC S) U₀ K)) ≤
      3 * (retainedGlobalBoundConstant S r B₀ + retainedGlobalMixedHolderConstant S r B₀ B'₀) *
        landauLocalHolderNorm U₀ w β (-2) (fun i : Fin 4 × Fin 4 => K i.1 i.2) := by
  have hmove : expMul 1 (0 : Form1 N (SequenceAverages.N0 S)) U₀ = U₀ := by
    funext μ x
    simp [expMul]
  have hreg : RegA S.toDomSeq (0 : Form1 N (SequenceAverages.N0 S)) 0 := fun _ _ _ _ _ _ ↦ by simp
  have hRM : (S.L : ℝ) ^ 2 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    have := S.Lpos
    exact_mod_cast (Nat.pow_le_pow_right S.Lpos hmM).trans (Nat.le_mul_of_pos_left _ (by omega))
  have h := retained_divergence_sources (S := S) hG U₀ 0 hWide hR hmM
    (fun μ x ↦ G.unitary _ (hU₀ μ x)) (by simp) hreg (by rw [hmove]; exact fun μ x ↦ hGC (hU₀ μ x))
    (by rw [hmove]; exact fun j _ hj ↦ hPlaq j hj) (by rw [hmove]; exact hProp)
    hr hβ hβ₁ hB₀ hBβ hB'₀ hLog hSum hRM w hw
  rw [hmove] at h
  exact (h.vector K 0).1

/-- **Sources in divergence form at a regular field, with uniform constants**
(`C-lem:divergence-sources`(ii), as it is used in `S-lem:holder-landau`).  There are `m_W`, `r > 0`
and `c > 0`, and for each exponent `0 < β < 1` a constant `B`, such that for every sequence of
domains `S` with the given `L`, `m_M ≥ m_W` and `R M` large, every wide Dirichlet domain, every
field `U₀` with plaquettes at most `α₀ (a₀ / a_j)²` which is regular on the wide class with the
constant `α₀`, `L^{m_M} α₀ ≤ c`, every weight `ϖ` of the rate `r / 8` and every `2`-form `K`,
`‖G D^*_{U₀} K‖_ϖ ≤ B ‖K‖_{β,(-2),ϖ}`.  The form `K` need not vanish outside the Dirichlet domain.
-/
theorem exists_landauFieldNorm_green_divergence_le (R : SeqDom) (G : GaugeGroup N)
    (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) :
    ∃ mW : ℕ, ∃ r c : ℝ, 0 < r ∧ 0 < c ∧ ∀ β : ℝ, 0 < β → β < 1 → ∃ B : ℝ, 0 ≤ B ∧
    ∀ S : SeqDom, S.L = R.L → mW ≤ S.mM → 21 * S.L ≤ S.R →
      10 * S.L ^ S.mM < S.L ^ S.mT →
      S.toContSeq.r1 (1 / 2) (r / 2) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
      32 * Real.log S.L / r ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
    ∀ ΩD : Set (Tor (ellT S.L S.mT)), WideDom S (S.ef ⁻¹' ΩD) →
      (∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R), GridDirichlet S hM hR ΩD) →
    ∀ (U₀ : Config N (SequenceAverages.N0 S)) (α₀ : ℝ), 0 ≤ α₀ →
      PlaquetteRegular S G U₀ α₀ →
      S.toDomSeq.RegWide G S.mM U₀ α₀ (dirichletRegularSites S ΩD) →
      (S.L : ℝ) ^ S.mM * α₀ ≤ c →
    ∀ w : Bp S → ℝ, landauWeightOfRate (r / 8) w → ∀ K : Form2 N (SequenceAverages.N0 S),
      landauFieldNorm U₀ w (GsD S hG (fun _ => True)
          (fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U₀ 1
          (S.ef ⁻¹' ΩD) (aC_ne S) (Ds2 (aC S) U₀ K)) ≤
        B * landauLocalHolderNorm U₀ w β (-2) (fun i : Fin 4 × Fin 4 => K i.1 i.2) := by
  obtain ⟨mW, aW, r, B₀, haW, -, hr, -, hB₀, -, hProp⟩ :=
    retained_propagators_of_wide_regular R G hGc hG hconn
      (Cn := 1) (a_sf := 1) (δ_base := 1) (B_base := 0) le_rfl zero_lt_one zero_lt_one
  have hN : 0 < √(N : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 (NeZero.pos N))
  refine ⟨max mW 2, r, min aW (1 / (4 * √N)), hr, lt_min haW (by positivity), fun β hβ hβ₁ ↦ ?_⟩
  obtain ⟨Bβ, hBβ, hProp⟩ := hProp β hβ.le hβ₁
  obtain ⟨B'₀, B'β, hB'₀, -, hProp⟩ := hProp β hβ hβ₁.le
  refine ⟨3 * (retainedGlobalBoundConstant R r B₀ + retainedGlobalMixedHolderConstant R r B₀ B'₀),
    ?_, ?_⟩
  · have hc : 0 ≤ R.toContSeq.c1 (1 / 2) (r / 2) := by unfold Summation.ContSeq.c1; positivity
    unfold retainedGlobalMixedHolderConstant retainedGlobalBoundConstant
    positivity
  intro S hSL hmM hR hTor hSum hLog ΩD hWide hGrid U₀ α₀ hα₀ hU₀ hReg hSmall w hw K
  have hzero := RetainedUnit.moveC_truncD_zero S ΩD U₀
  have hBounds := (hProp S hSL ((le_max_left _ _).trans hmM) hR hTor ΩD hGrid hWide U₀ α₀ hα₀
    hU₀.1 hReg 0 (fun _ _ _ ↦ (GaugeGroup.lieCSubmodule hG).zero_mem) 0 le_rfl
    (regCovFieldOn_zero _ _) (by simpa using hSmall.trans (min_le_left _ _))).bounds
  rw [hzero] at hBounds
  have hα₀' : √N * α₀ ≤ 1 / 4 := by
    have h₁ : α₀ ≤ (S.L : ℝ) ^ S.mM * α₀ :=
      le_mul_of_one_le_left hα₀ (one_le_pow₀ (by exact_mod_cast S.Lpos))
    have h₂ := (le_div_iff₀ (by positivity)).1 ((h₁.trans hSmall).trans (min_le_right _ _))
    linarith only [h₂]
  have hPlaq (j : ℕ) (hj : j ≤ S.k) : LatticePaths.PlaqBound U₀ (S.toDomSeq.Ω j)
      ((1 / 4 : ℝ) * (a0 S / sp S.L S.k j) ^ 2) := fun μ ν x hμν hx ↦
    (hU₀.plaqBound hj μ ν x hμν hx).trans (mul_le_mul_of_nonneg_right hα₀' (sq_nonneg _))
  have h := landauFieldNorm_green_divergence_le_of_bounds hG hWide hR ((le_max_right _ _).trans hmM)
    (AverageHolo.carrier_le_complexified G hGc hconn) hU₀.1 hPlaq hr hβ hβ₁ hB₀ hBβ hB'₀ hBounds
    hLog hSum hw K
  -- This is `RetainedUnit.c1_eq` in `LABgNumbers`, outside the imports of this file.
  have hc : S.toContSeq.c1 (1 / 2) (r / 2) = R.toContSeq.c1 (1 / 2) (r / 2) := by
    change 2 ^ 21 * (S.L : ℝ) ^ 8 * _ * _ = 2 ^ 21 * (R.L : ℝ) ^ 8 * _ * _
    rw [hSL]
  simpa only [retainedGlobalMixedHolderConstant, retainedGlobalBoundConstant, hc, hSL] using h

end CoreLean.WilsonLoop
