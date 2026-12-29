module

public import CoreLean.StepActPairForm

/-!
# The lower bound of the form of the unit lattice at a background

`gammaS_background` states that the operator `Γ_S` at a background is positive.  Here the bound is
`⟨μ, Γ_S μ⟩ ≥ γ₀ ∑_b |μ(b)|²`, with a number `γ₀ > 0` which depends on `L`, `G`, and `r_M` only
(Core, `thm:unit-lattice`(i)).

## Main definitions

* `CoreLean.WalkFamilies.gammaGap`: the number `γ₀`.

## Main statements

* `CoreLean.WalkFamilies.exists_gammaS_lower`: the lower bound.

## References

* Core, `thm:unit-lattice`(i), `lem:component-weight`(i).
-/

@[expose] public section

open Set Filter

open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean

namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity
  MultiscaleAverages RetainedGauge RetainedUnit SequenceOperators CompressedInverse ConcretePairing
  RetainedSmallField

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)

/-- **The number `γ₀` bounds the form of the unit lattice below** at the backgrounds with the constants
`Mc`, `M₁`, `a₉`, in the setting of `gammaS_background`. -/
def IsGammaGap (R₀ : SeqDom) (rM γ₀ : ℝ) (Mc : ℕ) (M₁ a₉ : ℝ) : Prop :=
  ∀ (S : SeqDom) (n : ℕ), S.L = R₀.L → n < S.k → M₁ ≤ (S.L : ℝ) ^ S.mM → 27 ≤ S.R →
    S.Ω (n + 2) = ∅ → ∀ ΩD : Set (Tor (ellT S.L S.mT)), S.IsWide ΩD → ∀ mc ≤ S.mM, Mc ≤ S.L ^ mc →
    (ΩD = Set.univ ∨ ∃ C : Set (Tor (ellT S.L S.mT)),
      C ⊆ Lattices.Lat (ellT S.L S.mT) (((S.L ^ mc : ℕ) : ℝ) * sp S.L S.k 0) ∧
      ΩD = ⋃ c ∈ C, Lattices.cell (((S.L ^ mc : ℕ) : ℝ) * sp S.L S.k 0) c) →
  ∀ {RW : ℕ} {W : Set (Site (SequenceAverages.N0 S))}, IsWalkSupport S n mc RW ΩD W →
  ∀ (U : Config N (SequenceAverages.N0 S)) (α : ℝ), 0 < α → RegularOn S hG W U α →
    (∀ i x, ¬(x ∈ W ∧ x + unit _ i ∈ W) → U i x = 1) → (S.L : ℝ) ^ S.mM * α ≤ a₉ →
  ∀ {r : ℝ}, 0 < r →
    (∀ W : (Matrix (Fin N) (Fin N) ℂ)ˣ, W ∈ G.carrier → ‖(W : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ r →
      (1 / Complex.I : ℂ) • LogM (W : Matrix (Fin N) (Fin N) ℂ) ∈ G.lie) → rM ≤ r / (16 * Lr (hS S)) →
  ∀ (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n), σ.Vref = averaged S U n →
    (∀ c, c ∈ σ.cset ↔ c ∈ cO S n) → (∀ b, b ∈ σ.bset ↔ b ∈ bOext S n) →
  ∀ {Sb : Set (Bd S n)}, Sb ⊆ bStarO S n → ∀ μ ∈ realOn hG (sBondSet S n Sb),
    γ₀ * ∑ c, hs2 (μ c) ≤
      formB (GammaS hG S n ΩD U (current (PairConcrete.aC (oldSeq S n)) hG U) σ Sb μ) μ

/-- **`⟨μ, Γ_S μ⟩ ≥ γ₀ ∑_b |μ(b)|²` at the background** (Core, `thm:unit-lattice`(i)): the quantitative
form of the positivity in `gammaS_background`. -/
theorem exists_gammaS_lower (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (R₀ : SeqDom) {rM : ℝ} (hrM : 0 < rM) :
    ∃ γ₀ > 0, ∃ (Mc : ℕ) (M₁ a₉ : ℝ), 0 < a₉ ∧ IsGammaGap hG R₀ rM γ₀ Mc M₁ a₉ := by
  obtain ⟨M₂, m₂, R₂, ϱ₂, γ₀, a₂, hγ₀, ha₂, H2⟩ :=
    unit_lattice_i_final_support hG hGc hconn (Nat.one_le_iff_ne_zero.2 (NeZero.ne N)) R₀ hrM
  obtain ⟨M₃, M₄, a₃, ha₃, H3⟩ := gammaS_background hG hGc hconn R₀ hrM
  refine ⟨γ₀, hγ₀, M₂ + M₃ + (24 + 5 * R₂) * R₀.L ^ m₂, |M₄| + ((M₂ + 5 * R₀.L : ℕ) : ℝ) + |ϱ₂|,
    min a₂ a₃, lt_min ha₂ ha₃, ?_⟩
  intro S n hSL hn hM hR hΩ ΩD hWd mc hmcM hMc hcells RW W hWs U α hα hU hUW hMα r hr hLog hrMG σ hσ hcs hbs Sb hSb μ hμ
  have hh : 1 ≤ hS S := by have := SequenceAverages.L_eq S; have := S.three_le_L; omega
  have hW : (oldSeq S n).IsWide ΩD := isWide_oldSeq n hWd
  have h0 : (0 : ℝ) ≤ ((M₂ + 5 * R₀.L : ℕ) : ℝ) := Nat.cast_nonneg _
  have hMn : M₂ + 5 * S.L ≤ S.L ^ S.mM := by
    have h1 : ((M₂ + 5 * S.L : ℕ) : ℝ) ≤ ((S.L ^ S.mM : ℕ) : ℝ) := by
      rw [Nat.cast_pow]
      rw [← hSL] at hM
      linarith only [hM, abs_nonneg M₄, abs_nonneg ϱ₂]
    exact_mod_cast h1
  have hRM : S.L ^ S.mM ≤ S.R * S.L ^ S.mM := Nat.le_mul_of_pos_left _ (by omega)
  have hϱ : ϱ₂ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    have h1 : ((S.L ^ S.mM : ℕ) : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by exact_mod_cast hRM
    rw [Nat.cast_pow] at h1
    linarith only [h1, h0, hM, abs_nonneg M₄, le_abs_self ϱ₂]
  obtain ⟨hreal, hΓ, -, -⟩ := H3 S n hSL hn (by linarith only [hM, le_abs_self M₄, h0, abs_nonneg ϱ₂]) hR hΩ ΩD hWd mc hmcM
    (by omega) hcells hWs U α hα hU hUW (hMα.trans (min_le_right _ _)) hr hLog hrMG σ hσ hcs hbs hSb
  have hN₂ : RetainedBaseNeighbourhood (oldSeq S n) m₂ R₂ ΩD W := hWs.neighbourhood (by rw [hSL] at hMc ⊢; omega)
  have hnear := near_of_isWide hn ((by omega : 4 * S.L ≤ S.L ^ S.mM).trans hRM) hWd
  have hmT : 1 ≤ S.mT := S.one_le_mT
  have hVG : ∀ b ∈ bOext S n, averaged S U n b.1 b.2 ∈ G.carrier := fun b hb => by
    rw [← hσ]; exact hreal b (Or.inl ((hbs b).2 hb))
  obtain ⟨hc, hbS⟩ := setting_hyps hcs hbs
  have hSbO : Sb ⊆ bO S n := fun b hb => Set.sdiff_subset (hSb hb)
  have hoff : ∀ μ' z, (μ', z) ∉ bStarO S n → formOfDataL S n Sb μ μ' z = 0 := fun μ' z h =>
    formOfDataL_of_not μ (b := (μ', z)) fun h' => h (hSb h')
  have hform : ∀ μ' z, formOfDataL S n Sb μ μ' z ∈ G.lie := formOfDataL_mem_lie S n Sb hμ.2
  -- the form of the pair
  have hpair : formB μ (GammaS hG S n ΩD U (current (PairConcrete.aC (oldSeq S n)) hG U) σ Sb μ) =
      (unitBil hG S n ΩD U (current (PairConcrete.aC (oldSeq S n)) hG U) σ
        (σ.Cmap (formOfDataL S n Sb μ)) (σ.Cmap (formOfDataL S n Sb μ))).re := by
    rw [← gammaS_pair hG hn ΩD U _ σ hSbO hμ.2 μ, Complex.re_sum]
    exact Finset.sum_congr rfl fun c _ => by rw [herm_of_lie (hμ.2 c)]
  have hcomm : formB (GammaS hG S n ΩD U (current (PairConcrete.aC (oldSeq S n)) hG U) σ Sb μ) μ =
      formB μ (GammaS hG S n ΩD U (current (PairConcrete.aC (oldSeq S n)) hG U) σ Sb μ) :=
    Finset.sum_congr rfl fun c _ => by rw [herm_of_lie (hμ.2 c), herm_of_lie (hΓ μ hμ c), ntr_mul_comm]
  rw [hcomm, hpair]
  let σ₀ := bgSetting (rM := rM) S n hn (averaged S U n) σ.u σ.A
    (fun c hc' => by rw [← hσ]; exact coordBondHyp σ hh hmT hn ((hcs c).2 hc')) hVG
  have hcs₀ : ∀ c, c ∈ σ₀.cset ↔ c ∈ cO S n := fun c => bgSetting_cset c
  have hbs₀ : ∀ b, b ∈ σ₀.bset ↔ b ∈ bO S n := fun b => bgSetting_bset b
  have hre₀ : σ₀.IsReal := bgSetting_isReal
  have hprod : (reblockOf S mc hmcM).R * (reblockOf S mc hmcM).L ^ (reblockOf S mc hmcM).mM = S.R * S.L ^ S.mM :=
    RetainedVariational.retained_plaquette_reblock_product S hmcM (retained_base_cells hmcM)
  have hle : ((S.L ^ mc : ℕ) : ℝ) * α ≤ (S.L : ℝ) ^ S.mM * α := by
    rw [← Nat.cast_pow]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.pow_le_pow_right S.Lpos hmcM) hα.le
  have h1 := H2 (reblockOf S mc hmcM) n hSL hn (show M₂ ≤ S.L ^ mc by omega) (by rw [hprod]; exact hϱ) hΩ ΩD hW hcells
    hnear W hN₂ U α hα hU.1 hUW hU.2 (hle.trans (hMα.trans (min_le_left _ _))) hr hLog hrMG σ₀ rfl
    hcs₀ hbs₀ hre₀ (formOfDataL S n Sb μ) hform
  have h1 := h1.trans_eq (congrArg Complex.re (unitForm_reblock hG S n mc hmcM U
    (current (PairConcrete.aC (oldSeq S n)) hG U) ΩD σ₀ (σ₀.Cmap (formOfDataL S n Sb μ))))
  have eC : σ₀.Cmap (formOfDataL S n Sb μ) = σ.Cmap (formOfDataL S n Sb μ) := by
    rw [Cmap_eq_CmapV_of σ hc hbS _ hoff, Cmap_eq_CmapV_of σ₀ bgSetting_cset_eq
      (fun b hb => (bgSetting_bStar_iff b).2 hb) _ hoff, hσ]
    rfl
  have eF : unitForm hG S n ΩD U (current (PairConcrete.aC (oldSeq S n)) hG U) σ₀ (σ₀.Cmap (formOfDataL S n Sb μ)) =
      unitBil hG S n ΩD U (current (PairConcrete.aC (oldSeq S n)) hG U) σ (σ.Cmap (formOfDataL S n Sb μ))
        (σ.Cmap (formOfDataL S n Sb μ)) := by
    rw [eC]
    refine (unitBil_eq_unitBilV hG σ₀ bgSetting_cset_eq ΩD _ _ _ _).trans ?_
    refine Eq.trans ?_ (unitBil_eq_unitBilV hG σ hc ΩD _ _ _ _).symm
    rw [hσ]
    rfl
  have hsum : ∑ b ∈ Finset.univ.filter (· ∈ σ₀.bStar), hs2 (formOfDataL S n Sb μ b.1 b.2) = ∑ c, hs2 (μ c) := by
    refine (Finset.sum_congr (Finset.filter_congr fun b _ => bgSetting_bStar_iff b) fun _ _ => rfl).trans
      ((sum_hs2_formOfData S n hn Sb hSb μ).trans (Finset.sum_subset (Finset.filter_subset _ _) fun c _ h => ?_))
    have h2 : c ∉ sBondSet S n Sb := fun h' => h (Finset.mem_filter.2 ⟨Finset.mem_univ _, h'⟩)
    rw [← congrFun hμ.1 c, restr_apply, ite_eq_right h2]
    simp [hs2, ntr]
  rw [eF] at h1
  exact (congrArg (γ₀ * ·) hsum.symm).trans_le h1

/-- **The number `γ₀` of `thm:unit-lattice`(i)** for the group, the scale factor of `R₀`, and the radius
`r_M`, as a function of these data; it is `1` where the hypotheses fail. -/
def gammaGap (R₀ : SeqDom) (rM : ℝ) : ℝ :=
  if h : (IsClosed G.mats ∧ IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) ∧ 0 < rM then
    (exists_gammaS_lower hG h.1.1 h.1.2 R₀ h.2).choose else 1

theorem gammaGap_pos (R₀ : SeqDom) (rM : ℝ) : 0 < gammaGap hG R₀ rM := by
  unfold gammaGap
  split_ifs with h
  exacts [(exists_gammaS_lower hG h.1.1 h.1.2 R₀ h.2).choose_spec.1, one_pos]

/-- The number `γ₀` bounds the form of the unit lattice below. -/
theorem exists_isGammaGap (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (R₀ : SeqDom) {rM : ℝ} (hrM : 0 < rM) :
    ∃ (Mc : ℕ) (M₁ a₉ : ℝ), 0 < a₉ ∧ IsGammaGap hG R₀ rM (gammaGap hG R₀ rM) Mc M₁ a₉ := by
  rw [gammaGap, dite_eq_left ⟨⟨hGc, hconn⟩, hrM⟩]
  exact (exists_gammaS_lower hG hGc hconn R₀ hrM).choose_spec.2

end WalkFamilies

end CoreLean

end

end
