module

public import CoreLean.WilsonLoop.Core.LocalRegularTerms
public import CoreLean.WilsonLoop.Core.OrderZeroGrid

/-!
# Local regularity of the order-zero family

The family of order zero of a step, which keeps the determinant and the Jacobian in Core
`eq:step-family` (`FluctStep.zeroE`), has the local clauses of Core `def:regular-terms`.

## Main statements

* `zero_terms`: the six local clauses of `def:regular-terms`, those other than the covariance of the
  sum, and the agreement in a region, below thresholds which are chosen before the setting.
* `pairCorr_translatePair`, `pairCorr_permutePair`: the translate of a pair and its transport under
  a permutation of the coordinates correspond to the pair under the grid map.

## Implementation notes

The estimate is `FluctStep.three_le` with zero fluctuation term. The grid maps of translations
and unsigned permutations are both covered by `zero_region`. The old terms need no covariance
hypotheses for this argument.

## References

* [WL] `lem:zero-coupling-family`, Supplement `S-lem:zero-order-family`.
* Core `def:regular-terms`, `lem:pair-terms`, `eq:step-family`.
-/

@[expose] public section

open Set MeasureTheory Filter
open scoped Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity
  MultiscaleAverages RetainedGauge RetainedUnit SequenceOperators CompressedInverse
  ConcretePairing RetainedSmallField LatticePaths ActStep Contracted Contracted.Grid
  RetainedVariational GridMaps BlockFormDirichlet.LayerBump

variable {N : ℕ} [NeZero N]
variable {G : GaugeGroup N} {hG : G.LieInput} {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L}
  {ν : SettingNumbers}
  {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ} {ρ : RefNumbers} {α₀ α₁ E₀ : ℝ} {𝔫 : FluctNums}
  {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM}

/-- **The translate of a pair corresponds to the pair** under the translation as a grid map (Core
`def:regular-terms`(v)). -/
theorem pairCorr_translatePair {Z : Set 𝒢.Tr} {X₀ : Set (Site (SequenceAverages.N0 𝒢.S))}
    (t : Site (SequenceAverages.N0 𝒢.S)) (τ : GridMap 𝒢.S 𝒢.S n X₀)
    (hσ : τ.σ = 1) (hτ : ∀ x, τ.map x = x + t) (q : PairOn (N := N) 𝒢.S Z) :
    PairCorr 𝒢 𝒢 τ q (translatePair 𝒢.S t q) := by
  intro μ x h
  rw [hσ, hτ]
  exact fun h' ↦ translatePair_apply t q h h'

/-- **The transport `P_*q` of a pair corresponds to the pair** under the permutation `P` of the
coordinates as a grid map (Core `def:regular-terms`(vi)). -/
theorem pairCorr_permutePair {Z : Set 𝒢.Tr} {X₀ : Set (Site (SequenceAverages.N0 𝒢.S))}
    (P : SignedPerm) (hP : ∀ μ, P.neg μ = false) (τ : GridMap 𝒢.S 𝒢.S n X₀)
    (hσ : τ.σ = P.σ) (hτ : ∀ x, τ.map x = P.apply x) (q : PairOn (N := N) 𝒢.S Z) :
    PairCorr 𝒢 𝒢 τ q (permutePair 𝒢.S P q) := by
  intro μ x h
  rw [hσ, hτ]
  exact fun h' ↦ permutePair_apply 𝒢.S P hP q h h'

/-- The six local clauses of Core `def:regular-terms` at the original radii and with the
same bound as in `thm:small-field-step`, together with `eq:step-family-region` at order zero. -/
theorem zero_terms {G : GaugeGroup N} (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ))
    (hsimple : SimpleLie hG) (hN : 1 ≤ N) (R₀ : SeqDom) (hR₀ : 28 ≤ R₀.L)
    (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) (hh : 1 ≤ hS R₀)
    (hPG : GridGood G hG hGc hconn (hS R₀) hh P₀) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ {ν : SettingNumbers}
      {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ} {ρ : RefNumbers}
      {α₀ α₁ E₀ : ℝ} {𝔫 : FluctNums} {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM}
      {𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀} (X : FluctStep 𝔫 𝒢 𝒞)
      (_𝒱 : LAPots 𝔫 hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ E₀),
      0 ≤ ρ.Ct → 0 ≤ ρ.Cs → 𝔫.F.cGam ≤ c₀ → 𝔫.γ ≤ γ₀ → P₀.ϱ ≤ ν.layer.ϱb →
      2 * (27 + R₀.L) * R₀.L ^ ν.mc ≤ R₀.L ^ mM →
      𝒢.Λ = univ → X.SpaceRadii 𝒢.Q.Br α₀ α₁ →
      X.ZeroRegion ∧ ∃ T : WilsonLoop.LocalRegularTerms 𝒢.Q (n + 1) α₀ α₁
        (X.E₀new 𝒢.Q.Br 𝒢.Q.one_le_Br) κ, T.E = X.zeroE 𝒢.Q.Br 𝒢.Q.one_le_Br := by
  obtain ⟨c, hc, r, hr, H⟩ := det_terms hG hGc hconn hN R₀ hR₀
  obtain ⟨c', hc', γ, hγ, H'⟩ := zero_region hG hGc hconn hsimple hN R₀ hR₀ P₀ hP₀ hh hPG
  have hl : 0 < Real.log (1 + r) / 3 :=
    div_pos (Real.log_pos (by linarith only [hr.pos])) (by norm_num)
  refine ⟨_, lt_min hc hc', _, lt_min hl hγ, ?_⟩
  intro ν κ mm aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ E₀ 𝔫 𝒢 𝒞 X 𝒱 hCt hCs hC hΓ hϱ hM hΛ hR
  have hreg : X.ZeroRegion :=
    H' X 𝒱 hCt hCs (le_min_iff.mp hC).2 (le_min_iff.mp hΓ).2 hϱ hM hΛ hR
  have hsub : ∀ Z, Z ⊆ 𝒢.Λ := fun Z ↦ hΛ ▸ subset_univ _
  have hBr := 𝒢.Q.one_le_Br
  have hdet := H X (le_min_iff.mp hC).1 (le_min_iff.mp hΓ).1 hBr hR
  let E := X.zeroE 𝒢.Q.Br hBr
  have holo : ∀ Z, IsLocDomain 𝒢.S (n + 1) Z → ∀ z ∈ 𝒢.S.TL (n + 1) ∩ Z,
      HolomorphicOnPairs 𝒢.S G (fun q ↦ E Z q z) (pairSpace₂ 𝒢.Q (n + 1) Z α₀ α₁) := by
    intro Z hZ z hz
    obtain ⟨⟨dh, zh⟩, -⟩ := hdet Z (hsub Z) hZ ⟨z, hz.2⟩
    exact (dh.add zh).const_mul _
  have bound : ∀ Z, IsLocDomain 𝒢.S (n + 1) Z → ∀ z ∈ 𝒢.S.TL (n + 1) ∩ Z,
      ∀ q ∈ pairSpace₂ 𝒢.Q (n + 1) Z α₀ α₁,
        ‖E Z q z‖ ≤ X.E₀new 𝒢.Q.Br hBr * Real.exp (-κ * linearSize 𝒢.S (n + 1) Z) := by
    intro Z hZ z hz q hq
    obtain ⟨-, -, -, dbd, dzero⟩ := hdet Z (hsub Z) hZ ⟨z, hz.2⟩
    have hN1 : (1 : ℝ) ≤ ((𝒢.S.TL (n + 1) ∩ Z).ncard : ℝ) := by
      exact_mod_cast (ncard_pos ((𝒢.S.finite_TL 𝒢.step.lt_k).inter_of_left _)).2 ⟨z, hz⟩
    have hC7 : 0 ≤ PolymerGrid.C7 := div_nonneg (Real.exp_pos _).le PolymerGrid.c7_pos.le
    have h := X.three_le (e := 0) (linearSize_nonneg' 𝒢.S (n + 1) Z)
      (by rw [norm_zero]; exact mul_nonneg (mul_nonneg hC7 X.eps_nonneg) (Real.exp_pos _).le)
      (dbd q hq).1 (dbd q hq).2 (dzero q)
    rw [zero_add] at h
    refine le_trans ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) ?_)) h
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans hN1)]
    exact inv_le_one_of_one_le₀ hN1
  refine ⟨hreg, ⟨E, holo, ?_, bound, ?_, ?_, ?_⟩, rfl⟩
  · intro Z hZ z hz q hq w hw
    obtain ⟨-, inv, -⟩ := hdet Z (hsub Z) hZ ⟨z, hz.2⟩
    unfold E FluctStep.zeroE
    rw [(inv q hq w hw).1, (inv q hq w hw).2]
  · intro t ht Z hZ hsm z hz q hq _
    obtain ⟨τ, hσ, hτ⟩ := exists_transMap 𝒢.S 𝒢.step.lt_k hZ.isCubeUnion hsm ht
    have hcu := cubeUnion_trans hZ.isCubeUnion
      (mem_lat_of_inLat 𝒢.S (m := 𝒢.S.mM) (n := n + 1) ht)
    have hon : MapsOnto 𝒢 𝒢 τ Z ((fun z ↦ z + 𝒢.S.ef t) '' Z) := by
      unfold MapsOnto
      rw [fineSet_trans, funext hτ]
    exact (hreg X rfl Z hZ ⟨z, hz.2⟩ τ _ hcu (hsub _) hon q hq (Or.inl hσ) _
      (pairCorr_translatePair t τ hσ hτ q)).2.2 _ _
  · intro P hP Z hZ z hz q hq hu ha _
    obtain ⟨τ, hσ, hτ⟩ := exists_permMap 𝒢.S P n hP (RetainedSmallField.fineSet 𝒢.S Z)
    have hon : MapsOnto 𝒢 𝒢 τ Z (P.applyT '' Z) := by
      unfold MapsOnto
      rw [fineSet_perm 𝒢.S P, funext hτ]
    exact (hreg X rfl Z hZ ⟨z, hz.2⟩ τ _ (cubeUnion_perm P hP hZ.isCubeUnion) (hsub _) hon q hq
      (Or.inr ⟨hu, ha⟩) _ (pairCorr_permutePair P hP τ hσ hτ q)).2.2 _ _
  · intro Z hZ z hz q hq q' hq' hu ha
    exact interior_local_of_holo (holo Z hZ z hz) (space_sub_manifold X.lieC)
      (bound Z hZ z hz) hq hq' hu ha

end CoreLean.WalkFamilies
