module

public import CoreLean.RetainedUnitLatticeLandauKernels
public import CoreLean.WilsonLoop.Core.FreeHessian

/-!
# The upper bound of the second derivative on the fields of the box

The proof of Core `prop:box-denominator` ("The exponent") bounds the second derivative from above
"by `eq:block-form-inverse` and the test of Schur", with `C_H = C_K + 2`. This file proves the bound
of the bracket `𝖰` of `eq:data-expansion`, for the base of `lem:free-hessian`.

## Main statements

* `exists_norm_dataActionForm_pure_gauge_le`: the bracket at a pure gauge is at most
  `(C_K + 1) ∑ |b(c)|²`, `C_K = 8 √N B₁ c₁(1/2, δ₁)`, also for complex rows `b`.
* `MinimiserConstants.exists_norm_freeBracket_pure_gauge_le`: the same for the variations of a field
  on `T^{(n)}`, on the inner domain of `Z`.
* `MinimiserConstants.exists_norm_freeHessian_le`: `|𝖰(δ)| ≤ C ‖δ‖₂²` at every field with small
  plaquettes, for the inner domains on which the comparison of `lem:free-hessian` holds.

## Implementation notes

The test of Schur is applied at the pure gauge, and `𝖰` is compared with the bracket there
(`MinimiserConstants.IsHessianComparisonNumbers`), which costs `1/8`. So the constant is
`C = C_K + 1 + 1/8`, where the summand `1` is the term with `𝖺 = 1` of the bracket. The Core's
`C_K + 2` for the whole second derivative leaves room for the boundary term. In this way the
constant is one of `thm:landau-operators`, chosen before the numbers of `thm:support` and
`thm:minimiser`: it depends on `L` and `G` only.

## References

Core, `prop:box-denominator` (the exponent), `lem:free-hessian`, `eq:block-form-inverse`,
`eq:data-expansion`, `thm:landau-operators`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SequenceIndex WalkLocal RetainedVariational RelativeAverage GaugeGroup RetainedUnit

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

/-- **The bracket at a pure gauge is bounded** (Core `prop:box-denominator`: `eq:block-form-inverse`
and the test of Schur), by a constant `C = C_K + 1` chosen before the sequence of domains. Here `m`
is the exponent of a smaller block size, at which `thm:landau-operators` is used, and the constraint
is `a⁻¹ b` for rows `b` of one spacing `a` with values in `𝔤ᶜ`. -/
theorem exists_norm_dataActionForm_pure_gauge_le {hG : G.LieInput} {L M₀ R₀ : ℕ}
    {ϱb ā₀ cPair c₄ cRS cDiv : ℝ}
    (hT : RetainedLandauOperatorsLargeTorusTheorem hG L M₀ R₀ ϱb ā₀ cPair c₄ cRS cDiv) :
    ∃ C ϱ : ℝ, 1 ≤ C ∧ ∀ (S : SeqDom) (m : ℕ) (hm : m ≤ S.mM), S.L = L → M₀ ≤ S.L ^ m →
      R₀ * S.L ^ m ≤ S.R * S.L ^ S.mM → S.L ≤ S.R * S.L ^ S.mM →
      ϱ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) → 10 * S.L ^ m < S.L ^ S.mT →
      ∀ ΩD : Set (Tor (ellT S.L S.mT)), S.IsWide ΩD →
      (∀ (hM : 12 ≤ S.L ^ m)
        (hR : 12 * S.L ≤ (retainedBaseReblock S m hm (retained_base_cells hm)).R),
        WalkBridge.GridDirichlet (retainedBaseReblock S m hm (retained_base_cells hm)) hM hR ΩD) →
      ∀ u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, u x ∈ G.carrier) →
      ∀ a : ℝ, 0 < a → ∀ b : LBond S → Matrix (Fin N) (Fin N) ℂ, (∀ c, b c ∈ G.lieC) →
      (∀ c, b c ≠ 0 → c.ac = a) →
      ‖dataActionForm hG ΩD (oneC.gauge u) 0 (a⁻¹ • b)‖ ≤ C * ∑ c, hs (b c) ^ 2 := by
  obtain ⟨a₂, δ₁, B, ha₂, hδ₁, hB, _, H⟩ := landau_kernels_reblock_at hG hT
  have hc₁ := summationC1_nonneg L (1 / 2) δ₁
  refine ⟨8 * Real.sqrt N * B * summationC1 L (1 / 2) δ₁ + 1, max ϱb (summationR1 L (1 / 2) δ₁),
    le_add_of_nonneg_left (by positivity), ?_⟩
  intro S m hm hSL hM hR hL hϱ h10 ΩD hw hgrid u hu a ha b hb hscale
  subst L
  obtain ⟨hϱb, hsum⟩ := max_le_iff.1 hϱ
  have hcov : RegCovFieldOn S Set.univ (oneC.gauge u) (0 : Form1 N (SequenceAverages.N0 S)) 0 :=
    ⟨fun _ _ _ _ _ _ ↦ by simp, fun _ _ _ _ _ _ _ _ _ _ ↦ by simp [Ad]⟩
  have hzero (i : Fin 4) (x : Site (SequenceAverages.N0 S)) :
      (0 : Form1 N (SequenceAverages.N0 S)) i x ∈ G.lieC := G.lie_subset_lieC G.zero_mem_lie
  have hK := (H S m hm rfl hM hR hϱb h10 ΩD hw hgrid (oneC.gauge u) 0 le_rfl
    (fun _ x ↦ G.carrier.mul_mem (G.carrier.mul_mem (hu x) G.carrier.one_mem)
      (G.carrier.inv_mem (hu _)))
    (regWide_gauge_of_mem (RetainedSmallField.regWide_oneC _ m Set.univ) u hu) 0 0 0 0 le_rfl le_rfl
    hcov hzero hzero (fun _ _ ↦ by simp) (by simpa using ha₂.le)).1
  rw [moveC_truncD_zero] at hK
  refine (norm_dataActionForm_le hG ΩD _ _ ha hscale).trans ?_
  rw [add_one_mul]
  exact add_le_add (norm_pairLB_retainedLayerInverseL_le hK hB hL hδ₁ hsum ha b hb hscale) le_rfl

namespace MinimiserConstants

variable [CompactSpace G.carrier] [ConnectedSpace G.carrier] {L : ℕ} {r : ℝ}

/-- **The bracket at a pure gauge on the inner domain of `Z` is bounded** (Core
`prop:box-denominator`, the exponent), with a constant which depends on `L` and `G` only. The
threshold `M₀` of `thm:landau-operators` and the constant `C` come first, then a block size `L^m`
and a setback `R₁` of the inner domain, the numbers `K` of `thm:minimiser`, and `M_c` large. -/
theorem exists_norm_freeBracket_pure_gauge_le (hL : 28 ≤ L) (hr : G.IsLogRadius r)
    (hG : G.LieInput) :
    ∃ (M₀ : ℕ) (C : ℝ), 1 ≤ C ∧ ∀ m R₁ : ℕ, 1 ≤ m → M₀ ≤ L ^ m →
      ∀ K : MinimiserConstants G r L, ∀ᶠ eMc in Filter.atTop,
      ∀ S : CubeSystem, S.L = L → ∀ heMc : eMc ≤ S.mT, eMc ≤ S.eM₂ →
      ∀ (n : ℕ) (hn : n ≤ S.k) (Z Λ : Finset (Site S.size)), S.IsFreeDataRegion n hn Z Λ →
      ∀ u, (∀ x, u x ∈ G.carrier) → ∀ δ : Fin 4 × Site (S.cellNum n) → LieSpace hG,
        ‖(K.cubeTestParams hr hG S eMc heMc).freeBracket n hn Z m R₁ (oneC.gauge u) 0 δ‖ ≤
          C * ∑ b, ‖δ b‖ ^ 2 := by
  by_cases hodd : Odd L
  swap
  · exact ⟨0, 1, le_rfl, fun _ _ _ _ _ ↦ .of_forall fun _ S hS ↦ absurd (hS ▸ S.odd_L) hodd⟩
  obtain ⟨M₀, R₀, -, -, ϱb, hT⟩ := retained_landau_operators
    (SeqDom.torus L hodd (by omega)) G G.isClosed_mats hG G.isConnected_carrier one_pos one_pos
    one_pos one_pos one_pos
  obtain ⟨C, ϱ, hC, H⟩ := exists_norm_dataActionForm_pure_gauge_le hT
  refine ⟨M₀, C, hC, fun m R₁ hm hM K ↦ ?_⟩
  filter_upwards [K.eventually_le_blockSize L,
    K.eventually_le_blockSize ((27 + 5 * R₁ + 1) * L ^ m), K.eventually_le_blockSize (R₀ * L ^ m),
    K.eventually_le_blockSize ⌈ϱ⌉₊]
  rintro eMc hLM hcol hR₀ hϱ S rfl heMc hM₂ n hn Z Λ h u hu δ
  have h27 (a : ℕ) : a ≤ 27 * a := Nat.le_mul_of_pos_left _ (by norm_num)
  have hpos : 0 < S.L ^ m := pow_pos S.L_pos m
  let P := K.cubeTestParams hr hG S eMc heMc
  let D := P.freeSeq n hn Z
  have hme : m ≤ eMc := le_of_mul_pow_le_pow (by omega) (Nat.succ_pos _) hcol
  refine (H D.toSeqDom m hme rfl hM (hR₀.trans (h27 _)) (hLM.trans (h27 _))
    ((Nat.le_ceil _).trans (by exact_mod_cast hϱ.trans (h27 _)))
    ((Nat.mul_lt_mul_of_pos_right (by omega) hpos).trans_le
      (hcol.trans (Nat.pow_le_pow_right S.L_pos heMc))) _
    (P.isWide_retainedSupportInner_freeSeq hm (Nat.le_mul_of_pos_right _ S.L_pos) K.M₁_pos hcol hM₂
      (h.isUnion.of_dvd (S.pi_side_dvd_r hn)))
    (gridDirichlet_inner D.toSeqDom m R₁ hme _) u hu _ (S.spacing_pos n) _
    (D.layerRows_mem_lieC δ) fun _ ↦ D.ac_eq_spacing_of_layerRows_ne_zero).trans ?_
  exact mul_le_mul_of_nonneg_left (D.sum_sq_hs_layerRows_le hn δ) (one_pos.le.trans hC)

/-- **The second derivative on the fields of the box is bounded** (Core `prop:box-denominator`, the
exponent: "by `eq:block-form-inverse` and the test of Schur"): `|𝖰(δ)| ≤ C ‖δ‖₂²` for every real
variation `δ` on the bonds of `T^{(n)}`, at every field `V` with plaquettes in `Z` at most `ε`,
under the smallness conditions of the comparison. The constant depends on `L` and `G` only. The
inner domain is given: it has a block size `L^m` beyond a threshold and a setback `R₁` at which the
comparison of `lem:free-hessian` holds with numbers `c`. -/
theorem exists_norm_freeHessian_le (hL : 28 ≤ L) (hr : G.IsLogRadius r) (hG : G.LieInput) :
    ∃ (M₀ : ℕ) (C : ℝ), 1 ≤ C ∧ ∀ m R₁ : ℕ, 1 ≤ m → M₀ ≤ L ^ m →
      ∀ (K : MinimiserConstants G r L) (c : FreeHessianNumbers),
      (∀ᶠ eMc in Filter.atTop, K.IsHessianComparisonNumbers hr hG eMc m R₁ c) →
      ∀ᶠ eMc in Filter.atTop,
      ∀ S : CubeSystem, S.L = L → ∀ heMc : eMc ≤ S.mT, eMc ≤ S.eM₂ →
      ∀ (𝔱 : TransportRule G S.toScales) (n : ℕ) (hn : n ≤ S.k) (Z Λ : Finset (Site S.size)),
      S.IsFreeDataRegion n hn Z Λ →
      ∀ (V : GField G (S.cellNum n)) (ε : ℝ), S.PlaqSmallOn n hn Z ε V →
      500 * Real.sqrt N * S.M * S.R n * ε ≤ min (c.Cd * c.εs) r → ε ≤ c.εs →
      ∀ s : ℝ, 1 ≤ s →
      16 * (8 * Real.sqrt N * c.B₁ * summationC1 L (1 / 2) c.δ₁) *
        (500 * Real.sqrt N * c.B₆ * S.M * S.R n + K.B₃) * s * ε ≤ c.a₂ →
      ∀ δ : Fin 4 × Site (S.cellNum n) → LieSpace hG,
        ‖(K.cubeTestParams hr hG S eMc heMc).freeHessian 𝔱 n hn Z m R₁ V δ‖ ≤
          C * ∑ b, ‖δ b‖ ^ 2 := by
  obtain ⟨M₀, C, hC, H⟩ := exists_norm_freeBracket_pure_gauge_le hL hr hG
  refine ⟨M₀, C + 1 / 8, by linarith, fun m R₁ hm hM K c hc ↦ ?_⟩
  filter_upwards [hc, H m R₁ hm hM K] with eMc hc H
  intro S hSL heMc hM₂ 𝔱 n hn Z Λ h V ε hV hs₁ hε s hs hs₂ δ
  obtain ⟨w, hw, hdiff⟩ := hc.exists_norm_sub_le S hSL heMc hM₂ 𝔱 n hn Z Λ h V ε hV hs₁ hε
  have hs' : (8 * s)⁻¹ ≤ 1 / 8 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) (by linarith)
  rw [add_mul]
  exact (norm_le_norm_add_norm_sub' _ _).trans (add_le_add (H S hSL heMc hM₂ n hn Z Λ h w hw δ)
    ((hdiff s hs hs₂ δ).trans (by gcongr)))

end MinimiserConstants

end CoreLean.WilsonLoop
