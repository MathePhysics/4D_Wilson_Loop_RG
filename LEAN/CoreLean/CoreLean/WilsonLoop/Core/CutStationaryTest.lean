module

public import CoreLean.WilsonLoop.Core.CutSource
public import CoreLean.WilsonLoop.Core.StationaryTest

/-!
# The first variation of a part of the action of a stationary field

Let `U` be a stationary field and `K` a form whose linearised averages vanish at the bonds of the
layers with an end in a region `I`.  The first variation in the direction `K` of the action of the
plaquettes near `I` is then bounded by the plaquettes of `U` *away* from `I`: cut `K` off by a
function `θ` with `θ = 1` near `I`, in the unit of the layer around `I`; the first variation of the
whole action in the direction `θK` is that of `Core/StationaryTest.lean`, and the plaquettes which
do not belong to the part are those away from `I`.

This is the first order of Step A of `prop:wilson-local-complex`, where `I` is the neighbourhood of
the old region in which no plaquette is tested.

## Main statements

* `WilsonLoop.IsPlaquetteFormBound.cut`: the bounds of a form which is cut off.
* `RetainedVariational.exists_norm_fderiv_plaquetteActionOn_le_of_critical_of_cut`: the bound of the
  first variation of a part of the action.

## References

* Core, `prop:wilson-local-complex` (Step A).
-/

@[expose] public section

noncomputable section

open Finset

namespace CoreLean

open Lattices SeqDom Blocks SmallFieldBlocks SFBounds SFComponents SequenceIndex SequenceAverages
  BlockFormDirichlet BlockFormDirichlet.LayerBump LatticePaths BlockHolonomies SequenceOperators
  ConcretePairing WilsonLoop PairConcrete
open WalkLocal (hmul)
open scoped Matrix.Norms.L2Operator

section Cut

variable {N n : ℕ}

/-- The covariant difference of a form which is cut off (Core, `eq:unit-leibniz`). -/
theorem Dfw_hmul_apply {η : ℂ} (U : Config N n) (ν : Fin 4) (θ : Site n → ℝ)
    (w : Site n → Matrix (Fin N) (Fin N) ℂ) (x : Site n) :
    Dfw η U ν (hmul θ w) x = ((θ (x + unit n ν) : ℝ) : ℂ) • Dfw η U ν w x +
      (η⁻¹ * ((θ (x + unit n ν) - θ x : ℝ) : ℂ)) • w x := by
  simp only [Dfw, hmul, Ad_smul]
  push_cast
  module

/-- **The bounds of a form which is cut off** at the first ends of the bonds, by a function `θ` with
values in `[0, 1]` and differences of at most `η/a`: twice those of the form. -/
theorem WilsonLoop.IsPlaquetteFormBound.cut {U : Config N n} {A : Form1 N n} {η a ρ : ℝ}
    {μ ν : Fin 4} {x : Site n} (h : IsPlaquetteFormBound U A η a ρ μ ν x) (hη : 0 < η) (ha : 0 < a)
    {θ : Site n → ℝ} (hθ : ∀ y, θ y ∈ Set.Icc (0 : ℝ) 1)
    (hd : ∀ y i, |θ (y + unit n i) - θ y| ≤ η / a) :
    IsPlaquetteFormBound U (fun i ↦ hmul θ (A i)) η a (2 * ρ) μ ν x := by
  have hρ : 0 ≤ ρ := (by positivity : 0 ≤ a * ‖A μ x‖).trans h.fst
  have h1 : ∀ i y, a * ‖A i y‖ ≤ ρ → a * ‖hmul θ (A i) y‖ ≤ 2 * ρ := fun i y hy ↦ by
    rw [hmul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (hθ y).1, mul_left_comm]
    nlinarith [(hθ y).1, (hθ y).2, (by positivity : 0 ≤ a * ‖A i y‖)]
  have h2 : ∀ i k, a * ‖A i x‖ ≤ ρ → a ^ 2 * ‖Dfw (η : ℂ) U k (A i) x‖ ≤ ρ →
      a ^ 2 * ‖Dfw (η : ℂ) U k (hmul θ (A i)) x‖ ≤ 2 * ρ := fun i k h3 h4 ↦ by
    have h5 : ‖Dfw (η : ℂ) U k (hmul θ (A i)) x‖ ≤
        1 * ‖Dfw (η : ℂ) U k (A i) x‖ + a⁻¹ * ‖A i x‖ := by
      rw [Dfw_hmul_apply]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hθ _).1]
        exact mul_le_mul_of_nonneg_right (hθ _).2 (norm_nonneg _)
      · rw [norm_smul, norm_mul, norm_inv, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg hη.le, Real.norm_eq_abs]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        rw [inv_mul_le_iff₀ hη]
        exact (hd x k).trans_eq (div_eq_mul_inv _ _)
    calc _ ≤ a ^ 2 * (1 * ‖Dfw (η : ℂ) U k (A i) x‖ + a⁻¹ * ‖A i x‖) := by gcongr
      _ = a ^ 2 * ‖Dfw (η : ℂ) U k (A i) x‖ + a * ‖A i x‖ := by field_simp
      _ ≤ _ := by linarith
  exact ⟨h1 _ _ h.fst, h1 _ _ h.snd, h1 _ _ h.trd, h1 _ _ h.fth, h2 _ _ h.fth h.dfst,
    h2 _ _ h.fst h.dsnd⟩

end Cut

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "logM" => fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ ↦ LogM (W : Matrix (Fin N) (Fin N) ℂ)

namespace RetainedVariational

/-- **The first variation of a part of the action of a stationary field** (Core,
`prop:wilson-local-complex`, Step A).  Let `U` be a stationary field on the support `W`, `K` a form
with values in `𝔤`, `j ≥ 1` a layer with the spacing `a_j`, and `θ` a function with values in
`[0, 1]` and differences of at most `a₀/a_j` which vanishes off `W`.  Let `s` be a finite set of
bonds of the layer `j`, such that for every other bond `c` of the layers in `W`

* `θ = 0` at the fine bonds in and between the blocks of `c`, or
* `θ = 1` there and `(Q(U)K)(c) = 0`.

Let `ζ` be a weight of the plaquettes with values in `[0, 1]` which vanishes where `θ ≠ 1`, and `T`
a finite set of sites which contains the base points of the plaquettes with `ζ ≠ 1` and `θ ≠ 0`.  If
the plaquettes of `U` in the blocks of the bonds of `s` and those based in `T` with `ζ ≠ 1` are at
most `ε (a₀/a_j)²`, and `a_j‖K‖`, `a_j²‖∇_U K‖` are at most `κ` there, then

`|D A_{W,ζ}(U)[K]| ≤ C ε κ (|s| + (a₀/a_j)⁴ |T|)`.

Neither the plaquettes with `ζ = 1` nor `K` there enter.  The numbers `δ > 0` and `C` depend on `L`
and `G` only.

In Step A the bound `ε` comes from the test function `f_{h,1/2}`, which reads the plaquettes of
`W_h^{∼2}` with no corner in `W_h^{∼1}`.  So the user has to choose `s` and `T` such that the blocks
of the bonds of `s`, and the plaquettes based in `T` with `ζ ≠ 1` where `θ ≠ 0`, have no corner in
`W_h^{∼1}`.  This holds in `exists_norm_fderiv_plaquetteActionOn_meetWeight_le`, which asks for `ε`
only at the plaquettes within `10 a_j` of the region `I` with no corner in `I`, at `I = W_h^{∼1}`.
-/
theorem exists_norm_fderiv_plaquetteActionOn_le_of_critical_of_cut [CompactSpace G.carrier]
    [ConnectedSpace G.carrier] (hG : G.LieInput) {L : ℕ} (hL : 3 ≤ L) :
    ∃ δ > 0, ∃ C ≥ 0, ∀ S : SeqDom, S.L = L →
      ∀ W : Finset (Site (SequenceAverages.N0 S)), SupportCollar S (W : Set _) →
      ∀ U : SupportedConfig S W N, SupportedCriticalField S hG W U → (∀ b, U b ∈ G.carrier) →
      ∀ K : Form1 N (SequenceAverages.N0 S), (∀ i x, K i x ∈ G.lie) →
      ∀ j ≥ 1, ∀ θ : Site (SequenceAverages.N0 S) → ℝ, (∀ y, θ y ∈ Set.Icc (0 : ℝ) 1) →
      (∀ y i, |θ (y + unit _ i) - θ y| ≤ a0 S / sp S.L S.k j) →
      (∀ y, θ y ≠ 0 → ∀ i, y ∈ bondsOf (W : Set _) i) →
      ∀ s : Finset (LBond S), (∀ c ∈ retainedLayerBonds S (S.ef '' W), c ∉ s →
        (∀ i x, (S.ef x, i) ∈ S.Bc c.1.1 c.1.2.1 c.1.2.2 → θ x = 0) ∨
        (∀ i x, (S.ef x, i) ∈ S.Bc c.1.1 c.1.2.1 c.1.2.2 → θ x = 1) ∧
          Qseq S (fun _ ↦ True) logM (supportedConfigValue S W U) K c = 0) →
      (∀ c ∈ s, c ∈ retainedLayerBonds S (S.ef '' W) ∧ c.1.1 = j ∧
        S.ef ⁻¹' S.blocks c.1.1 c.1.2.1 c.1.2.2 ⊆ W ∧
        ∀ c' ∈ retainedLayerBonds S (S.ef '' W), c.1.1 < c'.1.1 → ¬InBlocks S c c') →
      (∀ c ∈ s, PlaqBoundHS (supportedConfigValue S W U) (rowBox S c)
        (δ * (a0 S / sp S.L S.k (c.1.1 - 1)) ^ 2)) →
      ∀ ε : ℝ, 0 ≤ ε → (∀ c ∈ s, PlaqBoundHS (supportedConfigValue S W U)
        (S.ef ⁻¹' S.blocks c.1.1 c.1.2.1 c.1.2.2) (ε * (a0 S / c.ac) ^ 2)) →
      ∀ κ : ℝ, 0 ≤ κ → (∀ c ∈ s, ∀ i x, (S.ef x, i) ∈ S.Bc c.1.1 c.1.2.1 c.1.2.2 →
        c.ac * ‖K i x‖ ≤ κ) →
      ∀ ζ : Site (SequenceAverages.N0 S) × Fin 4 × Fin 4 → ℝ,
      (∀ p ∈ plaquettesIn W, ζ p ∈ Set.Icc (0 : ℝ) 1 ∧
        (ζ p ≠ 0 → θ p.1 = 1 ∧ θ (p.1 + unit _ p.2.1) = 1 ∧ θ (p.1 + unit _ p.2.2) = 1)) →
      ∀ T : Finset (Site (SequenceAverages.N0 S)), (∀ p ∈ plaquettesIn W, ζ p ≠ 1 →
        (θ p.1 ≠ 0 ∨ θ (p.1 + unit _ p.2.1) ≠ 0 ∨ θ (p.1 + unit _ p.2.2) ≠ 0) → p.1 ∈ T ∧
          IsPlaquetteFormBound (supportedConfigValue S W U) K (a0 S) (sp S.L S.k j) κ
            p.2.1 p.2.2 p.1 ∧
          hs (((plaq (supportedConfigValue S W U) p.2.1 p.2.2 p.1 :
            (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1) ≤
            ε * (a0 S / sp S.L S.k j) ^ 2) →
      ‖fderiv ℂ (fun X ↦ plaquetteActionOn W ζ (expMul (aC S) X (supportedConfigValue S W U))) 0
        K‖ ≤ C * ε * κ * (#s + #T * (a0 S / sp S.L S.k j) ^ 4) := by
  classical
  obtain ⟨δ₁, hδ₁, havg⟩ :=
    SequenceOperators.exists_Qseq_mem_lie_and_norm_le_of_rowBox (G := G) G.isClosed_mats hG hL
  obtain ⟨δ₂, hδ₂, C, hC, htest⟩ := exists_norm_fderiv_plaquetteActionOn_le_of_critical hG hL
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, max (24 * C) 64, by positivity, ?_⟩
  intro S hSL W hW U hcrit hU K hK j hj θ hθ hθd hθW s hs hsW hP ε hε hPε κ hκ hKκ ζ hζ T hT
  have hUG := supportedConfigValue_isGField S G W U hU
  set U₀ := supportedConfigValue S W U with hU₀
  have ha := a0_pos S
  have haj : 0 < sp S.L S.k j := Lattices.sp_pos S.Lpos _
  have hmono : ∀ {δ' : ℝ}, min δ₁ δ₂ ≤ δ' → ∀ c ∈ s, PlaqBoundHS U₀ (rowBox S c)
      (δ' * (a0 S / sp S.L S.k (c.1.1 - 1)) ^ 2) := fun h c hc i k x hx ↦
    (hP c hc i k x hx).trans (mul_le_mul_of_nonneg_right h (sq_nonneg _))
  -- the form which is cut off
  set K' : Form1 N (SequenceAverages.N0 S) := fun i ↦ hmul θ (K i) with hK'
  have hK'x : ∀ i x, K' i x = ((θ x : ℝ) : ℂ) • K i x := fun _ _ ↦ rfl
  have hK'W : IsSupportedRealForm S G W K' :=
    ⟨fun i x ↦ by rw [hK'x, Complex.coe_smul]; exact G.smul_mem_lie (hK i x) _,
      fun i x hx ↦ by
        rw [hK'x, not_not.1 fun h ↦ hx (hθW x h i), Complex.ofReal_zero, zero_smul]⟩
  -- its averages
  have h1 : ‖fderiv ℂ (fun X ↦ plaquetteActionOn W 1 (expMul (aC S) X U₀)) 0 K'‖ ≤
      24 * C * ε * κ * #s := by
    refine (htest S hSL W hW U hcrit hU K' hK'W s (fun c hc hcs ↦ ?_)
      (fun c hc ↦ ⟨(hsW c hc).1, (hsW c hc).2.1 ▸ hj, (hsW c hc).2.2⟩)
      (hmono (min_le_right _ _)) ε hε hPε).trans ?_
    · obtain h | ⟨h, h'⟩ := hs c hc hcs
      · rw [Qseq_congr_Bc (B := 0) c fun i x hx ↦ by
          rw [hK'x, h i x hx, Complex.ofReal_zero, zero_smul]; rfl, map_zero, Pi.zero_apply]
      · rw [Qseq_congr_Bc (B := K) c fun i x hx ↦ by
          rw [hK'x, h i x hx, Complex.ofReal_one, one_smul], h']
    · have h3 : ∀ c ∈ s, c.ac * ‖Qseq S (fun _ ↦ True) logM U₀ K' c‖ ≤ 24 * κ := fun c hc ↦ by
        have hac := c.ac_pos
        have hn : (0 : ℝ) < ((S.L : ℝ) ^ c.1.1) ^ 4 :=
          pow_pos (pow_pos (Nat.cast_pos.2 S.Lpos) _) _
        have h4 : ∑ e ∈ Bq S c.1.1 (initialFine S c) c.1.2.2, ‖K' e.2 e.1‖ ≤
            8 * ((S.L : ℝ) ^ c.1.1) ^ 4 * (κ / c.ac) := by
          refine (sum_le_card_nsmul _ _ (κ / c.ac) fun e he ↦ ?_).trans ?_
          · rw [le_div_iff₀' hac, hK'x, norm_smul, Complex.norm_real,
              Real.norm_of_nonneg (hθ _).1]
            have h5 := hKκ c hc e.2 e.1 (mem_Bc_of_mem_Bq c he)
            nlinarith [(hθ e.1).1, (hθ e.1).2, (by positivity : 0 ≤ c.ac * ‖K e.2 e.1‖)]
          · rw [nsmul_eq_mul]
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact_mod_cast card_Bq S c.2.1 (initialFine_inLat S c) c.1.2.2
        have h5 := (havg S hSL U₀ hUG c ((hsW c hc).2.1 ▸ hj)
          (hmono (min_le_left _ _) c hc) K').2
        calc _ ≤ c.ac * (3 * (((S.L : ℝ) ^ c.1.1) ^ 4)⁻¹ *
              (8 * ((S.L : ℝ) ^ c.1.1) ^ 4 * (κ / c.ac))) := by
              refine mul_le_mul_of_nonneg_left (h5.trans ?_) hac.le
              exact mul_le_mul_of_nonneg_left h4 (by positivity)
          _ = 24 * κ := by
              generalize ((S.L : ℝ) ^ c.1.1) ^ 4 = q at hn
              generalize c.ac = α at hac
              field_simp
              ring
      calc _ ≤ C * ε * (#s • (24 * κ)) :=
            mul_le_mul_of_nonneg_left (sum_le_card_nsmul _ _ _ h3) (by positivity)
        _ = _ := by rw [nsmul_eq_mul]; ring
  have hD : ∀ (A : Form1 N (SequenceAverages.N0 S)) i k x, fderiv ℂ (fun X ↦
      actionTerm (expMul (aC S) X U₀) i k x) 0 A =
        (a0 S : ℂ) ^ 2 * ntr (imW (plaq U₀ i k x) * D1 (a0 S : ℂ) U₀ A i k x) :=
    fun A i k x ↦ fderiv_actionTerm_expMul_zero ha.ne' U₀ A i k x
  -- the plaquettes which do not belong to the part
  have h2 : ∀ p ∈ plaquettesIn W, ‖((1 - ζ p : ℝ) : ℂ) • fderiv ℂ (fun X ↦
      actionTerm (expMul (aC S) X U₀) p.2.1 p.2.2 p.1) 0 K'‖ ≤
        if p.1 ∈ T then 4 * ε * κ * (a0 S / sp S.L S.k j) ^ 4 else 0 := by
    intro p hp
    have h0 : (0 : ℝ) ≤ if p.1 ∈ T then 4 * ε * κ * (a0 S / sp S.L S.k j) ^ 4 else 0 := by
      split_ifs <;> positivity
    by_cases h3 : ζ p = 1
    · simpa [h3] using h0
    by_cases h4 : θ p.1 ≠ 0 ∨ θ (p.1 + unit _ p.2.1) ≠ 0 ∨ θ (p.1 + unit _ p.2.2) ≠ 0
    · obtain ⟨h5, h6, h7⟩ := hT p hp h3 h4
      rw [ite_eq_left h5, norm_smul, Complex.norm_real, Real.norm_eq_abs]
      have h8 := norm_fderiv_actionTerm_expMul_zero_le hUG ha haj h7 (h6.cut ha haj hθ hθd)
      have h9 : |1 - ζ p| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith [(hζ p hp).1.1, (hζ p hp).1.2]
      calc _ ≤ 1 * (2 * (2 * κ) * ε * (a0 S / sp S.L S.k j) ^ 4) :=
            mul_le_mul h9 h8 (norm_nonneg _) zero_le_one
        _ = _ := by ring
    · push Not at h4
      rw [hD]
      simpa [D1, Dfw, hK'x, h4.1, h4.2.1, h4.2.2, ntr, Ad] using h0
  have h3 : fderiv ℂ (fun X ↦ plaquetteActionOn W ζ (expMul (aC S) X U₀)) 0 K =
      fderiv ℂ (fun X ↦ plaquetteActionOn W 1 (expMul (aC S) X U₀)) 0 K' -
        ∑ p ∈ plaquettesIn W, ((1 - ζ p : ℝ) : ℂ) • fderiv ℂ (fun X ↦
          actionTerm (expMul (aC S) X U₀) p.2.1 p.2.2 p.1) 0 K' := by
    rw [fderiv_plaquetteActionOn_expMul, fderiv_plaquetteActionOn_expMul, ← sum_sub_distrib]
    refine sum_congr rfl fun p hp ↦ ?_
    have h4 : (ζ p : ℂ) • fderiv ℂ (fun X ↦
        actionTerm (expMul (aC S) X U₀) p.2.1 p.2.2 p.1) 0 K = (ζ p : ℂ) • fderiv ℂ (fun X ↦
          actionTerm (expMul (aC S) X U₀) p.2.1 p.2.2 p.1) 0 K' := by
      by_cases h5 : ζ p = 0
      · simp [h5]
      · obtain ⟨h6, h7, h8⟩ := (hζ p hp).2 h5
        rw [hD, hD]
        simp only [D1, Dfw, hK'x, h6, h7, h8, Complex.ofReal_one, one_smul]
    rw [h4, Pi.one_apply]
    push_cast
    module
  have h4 : ∀ B : ℝ, ∑ p : Site (SequenceAverages.N0 S) × Fin 4 × Fin 4,
      (if p.1 ∈ T then B else 0) = 16 * (#T * B) := fun B ↦ by
    rw [Fintype.sum_prod_type_right]
    simp
  rw [h3]
  refine (norm_sub_le _ _).trans ((add_le_add h1 ((norm_sum_le _ _).trans
    ((sum_le_sum h2).trans (sum_le_univ_sum_of_nonneg fun p ↦ ?_)))).trans ?_)
  · split_ifs <;> positivity
  · rw [h4]
    have h5 : 24 * C ≤ max (24 * C) 64 := le_max_left _ _
    have h6 : (64 : ℝ) ≤ max (24 * C) 64 := le_max_right _ _
    calc _ = 24 * C * (ε * κ * #s) + 64 * (ε * κ * (#T * (a0 S / sp S.L S.k j) ^ 4)) := by
          ring
      _ ≤ max (24 * C) 64 * (ε * κ * #s) +
          max (24 * C) 64 * (ε * κ * (#T * (a0 S / sp S.L S.k j) ^ 4)) := by gcongr
      _ = _ := by ring

end RetainedVariational

end CoreLean
