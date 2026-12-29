module

public import CoreLean.WilsonLoop.Core.DataActionSupport
public import CoreLean.WilsonLoop.Core.FreeHessian
public import CoreLean.WilsonLoop.Core.SupportNumbers

/-!
# Numbers of the support which serve the free Hessian

The least action of `prop:free-data` and `prop:box-denominator` is expanded with the numbers of
`thm:support` and `lem:data-action` (`SupportNumbers`), and its second derivative is bounded below
by `lem:free-hessian` on the inner domain given by the block size `L^{m₁}` and the setback `R₁`.
Both must refer to the same `m₁` and `R₁`.

## Main statements

* `MinimiserConstants.IsMinimalOrbit.exists_free_hessian_base_of_holds`,
  `exists_isHessianComparisonNumbers_of_holds`, `exists_free_hessian_of_holds`: the three steps of
  `lem:free-hessian` for such numbers.
* `SupportNumbers.exists_forall_isHessianComparisonNumbers`: there are such numbers, and they serve
  all numbers of `thm:minimiser` beyond their thresholds.

## References

Core, `lem:free-hessian`, `prop:free-data`, `prop:box-denominator` (the exponent).
-/

@[expose] public section

open Filter

noncomputable section

namespace CoreLean.WilsonLoop

open BlockFormDirichlet Lattices PairConcrete RelativeAverage RetainedVariational SequenceIndex
  WalkLocal

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}

namespace MinimiserConstants.IsMinimalOrbit

variable [ConnectedSpace G.carrier] {hr : G.IsLogRadius r} {hG : G.LieInput} {L : ℕ}
  {s : SupportNumbers hG L} {K : MinimiserConstants G r L}

/-- **The base of Core `lem:free-hessian`** (`exists_free_hessian_base`) for numbers `s` of
`thm:support` and numbers `K` of `thm:minimiser` beyond their thresholds. -/
theorem exists_free_hessian_base_of_holds (hL : 28 ≤ L) (hk : K.IsMinimalOrbit hr hG)
    (hs : s.thresholds.Holds K) :
    ∃ Cd εs B₆ ϱ : ℝ, 1 ≤ Cd ∧ 0 < εs ∧ εs ≤ K.a₁v ∧ 0 ≤ B₆ ∧
    ∀ eMc : ℕ, L * K.R₂ * K.M₁ ≤ L ^ eMc → ϱ ≤ ((27 * L ^ eMc : ℕ) : ℝ) →
    ∀ C : CubeSystem, C.L = L → ∀ heMc : eMc ≤ C.mT, eMc ≤ C.eM₂ →
    ∀ (𝔱 : TransportRule G C.toScales) (n : ℕ) (hn : n ≤ C.k)
      (Z Λ : Finset (Site C.size)), C.IsFreeDataRegion n hn Z Λ →
    ∀ (V : GField G (C.cellNum n)) (ε : ℝ), C.PlaqSmallOn n hn Z ε V →
    (∀ b ∈ axialTree ((C.cells n hn).pointsIn Z), V b.1 b.2 = 1) →
    500 * Real.sqrt N * C.M * C.R n * ε ≤ min (Cd * εs) r → ε ≤ εs →
    let D := (K.cubeTestParams hr hG C eMc heMc).freeSeq n hn Z
    ∃ w A₀, IsFreeHessianBase G D.toSeqDom (Site.cast D.size_eq_N0 '' (Z : Set (Site C.size)))
      ((K.cubeTestParams hr hG C eMc heMc).freeSupported 𝔱 n hn Z V)
      (500 * Real.sqrt N * B₆ * C.M * C.R n * ε) w (AdF1 w A₀) :=
  hk.exists_free_hessian_base hL s.variationalProblem hs.e₀_le hs.R₀_le hs.a₀v_le s.B₃_pos

variable {M₀ R₀ : ℕ} {ϱb ā₀ cPair c₄ cRS cDiv : ℝ}

/-- **The base and the comparison of Core `lem:free-hessian`**
(`exists_isHessianComparisonNumbers`) for numbers `s` of `thm:support` and numbers `K` of
`thm:minimiser` beyond their thresholds. -/
theorem exists_isHessianComparisonNumbers_of_holds (hL : 28 ≤ L) (hR₀ : 21 * L ≤ R₀)
    (hT : RetainedLandauOperatorsLargeTorusTheorem hG L M₀ R₀ ϱb ā₀ cPair c₄ cRS cDiv)
    (hM : M₀ ≤ L ^ s.m₁) (hk : K.IsMinimalOrbit hr hG) (hs : s.thresholds.Holds K) :
    ∃ c : FreeHessianNumbers, ∀ᶠ eMc in atTop,
      K.IsHessianComparisonNumbers hr hG eMc s.m₁ s.R₁ c :=
  hk.exists_isHessianComparisonNumbers hL hR₀ hT s.variationalProblem s.B₃_pos s.two_le_m₁ hM
    (s.twentySeven_add_le hL) hs.e₀_le hs.R₀_le hs.a₀v_le

/-- **Core `lem:free-hessian`** (`exists_free_hessian`) for numbers `s` of `thm:support` and numbers
`K` of `thm:minimiser` beyond their thresholds. -/
theorem exists_free_hessian_of_holds (hL : 28 ≤ L) (hR₀ : 21 * L ≤ R₀)
    (hT : RetainedLandauOperatorsLargeTorusTheorem hG L M₀ R₀ ϱb ā₀ cPair c₄ cRS cDiv)
    (hM : M₀ ≤ L ^ s.m₁) (hk : K.IsMinimalOrbit hr hG) (hs : s.thresholds.Holds K) :
    ∃ c : FreeHessianNumbers, ∀ᶠ eMc in atTop,
      K.IsHessianComparisonNumbers hr hG eMc s.m₁ s.R₁ c ∧
        K.IsFreeHessianNumbers hr hG eMc s.m₁ s.R₁ c :=
  hk.exists_free_hessian hL hR₀ hT s.variationalProblem s.B₃_pos s.two_le_m₁ hM
    (s.twentySeven_add_le hL) hs.e₀_le hs.R₀_le hs.a₀v_le

end MinimiserConstants.IsMinimalOrbit

/-- **The numbers of `thm:support` and `lem:data-action` which also serve `lem:free-hessian`**
(Core, `prop:free-data`, `prop:box-denominator`): there are numbers `s`, with a block size
`L^{m₁}` beyond any given `M₀`, such that for all numbers `K` of `thm:minimiser` beyond their
thresholds and every large block size `M_c` the comparison with a pure gauge and the lower bound of
`lem:free-hessian` hold on the inner domain given by `s`. -/
theorem SupportNumbers.exists_forall_isHessianComparisonNumbers [ConnectedSpace G.carrier] {L : ℕ}
    (hL : 28 ≤ L) (hr : G.IsLogRadius r) (hG : G.LieInput) (M₀ : ℕ) :
    ∃ s : SupportNumbers hG L, M₀ ≤ L ^ s.m₁ ∧
      ∀ K : MinimiserConstants G r L, K.IsMinimalOrbit hr hG → s.thresholds.Holds K →
        ∃ c : FreeHessianNumbers, ∀ᶠ eMc in atTop,
          K.IsHessianComparisonNumbers hr hG eMc s.m₁ s.R₁ c ∧
            K.IsFreeHessianNumbers hr hG eMc s.m₁ s.R₁ c := by
  by_cases hodd : Odd L
  swap
  · obtain ⟨s, hs⟩ := exists_supportNumbers hG (by omega : 3 ≤ L) M₀
    refine ⟨s, hs.trans (Nat.lt_pow_self (by omega)).le, fun K _ _ ↦ ⟨default, .of_forall
      fun eMc ↦ ⟨⟨fun C hC ↦ ?_⟩, ⟨fun C hC ↦ ?_⟩⟩⟩⟩ <;> exact absurd (hC ▸ C.odd_L) hodd
  obtain ⟨M₀', R₀, -, hR₀, ϱb, hT⟩ := retained_landau_operators (SeqDom.torus L hodd (by omega)) G
    G.isClosed_mats hG G.isConnected_carrier one_pos one_pos one_pos one_pos one_pos
  obtain ⟨s, hs⟩ := exists_supportNumbers hG (by omega : 3 ≤ L) (max M₀ M₀')
  have hM : max M₀ M₀' ≤ L ^ s.m₁ := hs.trans (Nat.lt_pow_self (by omega)).le
  exact ⟨s, (le_max_left _ _).trans hM, fun K hk hK ↦
    hk.exists_free_hessian_of_holds hL hR₀ hT ((le_max_right _ _).trans hM) hK⟩

end CoreLean.WilsonLoop
