module

public import CoreLean.ProductExp
public import CoreLean.WilsonLoop.Core.FlowInterpolation
public import CoreLean.WilsonLoop.Core.LayerBondEnds
public import CoreLean.WilsonLoop.Core.LayerChainGrowth
public import CoreLean.WilsonLoop.Core.RotatedDatumBond

/-!
# The quotient of the gauge and its interpolation, and the rotated remainder

Let `θ` be the transformation of a step of the flow at the points of the blocks, and `λ̃` the interpolation of its
logarithm at the block of a site `x`.  The quotient `ϖ = θe^{-iλ̃}` is `1` at the point of the block of `x`.  Its
distance from `1` changes along the bonds of the layers by the distance of the forms `A` and `A₂`, by `E`, and by the
covariant differences of `λ̃`, each with a factor `b/a`.  It follows that `ϖ - 1` is small with `b/a` at `x`, up to
an exponential factor in the distance from `x`, and that the remainder of the datum for the rotated form
`Ad_{e^{iλ̃}}𝒜` has the bound which the estimate of the lift needs.

## Main statements

* `CoreLean.WilsonLoop.LocalisedSetting.exists_norm_rotated_remainder_le`

## References

* Core `lem:collar-flow`, `eq:gauge-oscillation`, `eq:flow-remainder`, "(ii), the closeness".
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Transports WalkLocal SFBounds SequenceOperators Lattices SequenceIndex SequenceAverages
  MultiscaleAverages PairConcrete BlockFormDirichlet BlockFormDirichlet.LayerBump RetainedGauge
  RetainedVariational RetainedUnit RetainedSmallField SmallFieldBlocks

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

omit [NeZero N] in
/-- The inverse exponential is Lipschitz on small matrices. -/
theorem norm_expU_inv_sub_expU_inv_le [NeZero N] {X Y : Matrix (Fin N) (Fin N) ℂ} (hX : ‖X‖ ≤ 1 / 2) (hY : ‖Y‖ ≤ 1 / 2) :
    ‖(((expU (Complex.I • X))⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) -
      (((expU (Complex.I • Y))⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ)‖ ≤ 2 * ‖X - Y‖ := by
  have hn (Z : Matrix (Fin N) (Fin N) ℂ) : ‖-(Complex.I • Z)‖ = ‖Z‖ := by
    rw [norm_neg, norm_smul, Complex.norm_I, one_mul]
  have h₁ := CoreLean.norm_exp_sub_exp_le (𝔸 := Matrix (Fin N) (Fin N) ℂ) norm_one.le
    (a := -(Complex.I • X)) (b := -(Complex.I • Y)) (ρ := 1 / 2) (by rw [hn]; exact hX) (by rw [hn]; exact hY)
  have h₂ : Real.exp (1 / 2) ≤ 2 := by
    have h₃ := Real.exp_bound_div_one_sub_of_interval (x := 1 / 2) (by norm_num) (by norm_num)
    norm_num at h₃ ⊢
    exact h₃
  rw [CoreLean.expU_inv, CoreLean.expU_inv, expU_val, expU_val]
  refine h₁.trans ?_
  have h₄ : -(Complex.I • X) - -(Complex.I • Y) = -(Complex.I • (X - Y)) := by rw [smul_sub]; abel
  rw [h₄, hn]
  exact mul_le_mul_of_nonneg_right h₂ (norm_nonneg _)

variable {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ}

/-- **The remainder of the datum for the rotated form** (Core, `lem:collar-flow`, `eq:gauge-oscillation`,
`eq:flow-remainder`).  Let `a‖A‖`, `a‖A - A₂‖`, `a‖H‖`, `‖E‖`, and `(a/b)‖θ - 1‖` be at most `ϑ`, with `θ = 1` off `Ω'₁`
and `E = 0` where `a > Lb`, and let the averages at `A` be `θe^{isE}M(A₂)θ⁻¹` on the bonds of the layers in `Y'`.  At a
site `x ∈ Y'` let `θ = e^{il₀}` at the point of its block, with `‖l₀‖ ≤ ϑ(b/a)(x)`, and let `l` be the interpolation
of `l₀`.  If `a‖A - A₂‖ ≤ u e^{δd'(x,·)}`, `‖E‖ ≤ m e^{δd'(x,·)}`, and `a‖H‖ ≤ n e^{½δd'(x,·)}`, then `E + R` for the form
`Ad_{e^{il}}H` is at most `K(u + (b/a)(x)(n + m))(b/a)² e^{2δd'(x,·)}`. -/
theorem LocalisedSetting.exists_norm_rotated_remainder_le (G : GaugeGroup N) (hG : G.LieInput)
    (hGc : IsClosed G.mats) (L : ℕ) (hL : 3 ≤ L) {δ : ℝ} (hδ : 0 < δ) :
    ∃ n₁ : ℕ, ∃ ϑ K : ℝ, 0 < ϑ ∧ 0 ≤ K ∧ ∀ {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ}
      [NeZero R] [NeZero R'] (𝔖 : LocalisedSetting he R he' R'), S.L = L → 2 ≤ S.mT → 3 ≤ R * S.L ^ e →
      n₁ ≤ R' * S.L ^ e' → 4 * S.L ≤ R' * S.L ^ e' → 3 * S.L ^ 2 ≤ R' * S.L ^ e' →
      8 * Real.log S.L ≤ δ / 4 * (R * (S.L : ℝ) ^ e) → 8 * Real.log S.L ≤ δ / 4 * (R' * (S.L : ℝ) ^ e') →
      𝔖.D'.HasCollar 𝔖.Y →
      ∀ {e₁ : ℕ} {he₁ : e₁ ≤ e'} {S₁ : SeqDom}, S₁ = (𝔖.D'.reblock e₁ he₁).toSeqDom →
      ∀ (hn : S.size = SequenceAverages.N0 S₁) {Ω : Set (Tor (ellT S₁.L S₁.mT))}, S₁.IsWide Ω →
      (∀ z : Site S.size, S₁.ef (z.cast hn) ∈ Ω ↔ z ∈ 𝔖.Y) →
      ∀ {t : ℝ}, 0 ≤ t → t ≤ ϑ → ∀ {U : Config N S.size}, LatticeKappa.IsGField G U →
      ∀ {Z : Set (Site (SequenceAverages.N0 S₁))}, S₁.ef ⁻¹' Ω ⊆ Z →
      RetainedBaseFieldBounds (S := S₁) hG Z (U.cast hn) t →
      ∀ {A A₂ H : Form1 N S.size} {l : Form0 N S.size} {θ : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
        {E : LBond S₁ → Matrix (Fin N) (Fin N) ℂ} {s : ℂ}, ‖s‖ ≤ 1 →
      (∀ z ∈ 𝔖.Y, ∀ μ, 𝔖.D.spacingAt z * ‖A μ z‖ ≤ ϑ) →
      (∀ z ∈ 𝔖.Y, ∀ μ, 𝔖.D.spacingAt z * ‖A μ z - A₂ μ z‖ ≤ ϑ) →
      (∀ z ∈ 𝔖.Y, ∀ μ, 𝔖.D.spacingAt z * ‖H μ z‖ ≤ ϑ) →
      (∀ z ∈ 𝔖.Y, bc 𝔖.D'.toDomSeq z = z →
        ‖(θ z : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ ϑ * (𝔖.D'.spacingAt z / 𝔖.D.spacingAt z) ∧
        (𝔖.D'.toDomSeq.sc z = 0 → θ z = 1)) →
      (∀ c ∈ retainedLayerBonds S₁ Ω, ∀ z : Site S.size, z.cast hn = initialFine S₁ c →
        ‖E c‖ ≤ ϑ ∧ (E c ≠ 0 → 𝔖.D.spacingAt z ≤ S.L * 𝔖.D'.spacingAt z)) →
      (∀ c ∈ retainedLayerBonds S₁ Ω, layerData S₁ ((𝔖.cutConfig U A).cast hn) c =
        θ ((bondStart c).cast hn.symm) * (expU (s • Complex.I • E c) *
          layerData S₁ ((𝔖.cutConfig U A₂).cast hn) c) * (θ ((bondEnd c).cast hn.symm))⁻¹) →
      ∀ {x : Site S.size}, x ∈ 𝔖.Y → ∀ {l₀ : Matrix (Fin N) (Fin N) ℂ},
      𝔖.IsInterpolationAt G U (bc 𝔖.D'.toDomSeq x) l₀ l →
      θ (bc 𝔖.D'.toDomSeq x) = expU (Complex.I • l₀) →
      ‖l₀‖ ≤ ϑ * (𝔖.D'.spacingAt x / 𝔖.D.spacingAt x) →
      ∀ {u m n : ℝ}, 0 ≤ u → 0 ≤ m → 0 ≤ n →
      (∀ z ∈ 𝔖.Y, ∀ μ, 𝔖.D.spacingAt z * ‖A μ z - A₂ μ z‖ ≤ u * Real.exp (δ * 𝔖.D'.siteDist x z)) →
      (∀ c ∈ retainedLayerBonds S₁ Ω, ∀ z : Site S.size, z.cast hn = initialFine S₁ c →
        ‖E c‖ ≤ m * Real.exp (δ * 𝔖.D'.siteDist x z)) →
      (∀ z ∈ 𝔖.Y, ∀ μ, 𝔖.D.spacingAt z * ‖H μ z‖ ≤ n * Real.exp (δ / 2 * 𝔖.D'.siteDist x z)) →
      ∀ c ∈ retainedLayerBonds S₁ Ω, ∀ z : Site S.size, z.cast hn = initialFine S₁ c →
        ‖E c + flowRemainder S₁ ((𝔖.cutConfig U A₂).cast hn) ((𝔖.cutConfig U A).cast hn)
            (fun w ↦ θ (w.cast hn.symm)) (H.cast hn)
            (AdF1 (fun w ↦ expU (Complex.I • l (w.cast hn.symm))) (H.cast hn)) E s c‖ ≤
          K * (u + 𝔖.D'.spacingAt x / 𝔖.D.spacingAt x * (n + m)) *
            (𝔖.D'.spacingAt z / 𝔖.D.spacingAt z) ^ 2 * Real.exp (2 * δ * 𝔖.D'.siteDist x z) ∧
        ∀ X, ‖Ad (layerData S₁ ((𝔖.cutConfig U A).cast hn) c) X‖ ≤ 2 * ‖X‖ := by
  obtain ⟨c₀, C₁, hc₀, hC₁, hrot⟩ := exists_rotated_datum_at_bond_le (N := N) G hG hGc ((L - 1) / 2) (by omega)
  obtain ⟨n₁, hgrow⟩ := DomainSeq.exists_le_mul_exp_siteDist L
  have hL₁ : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hL₀ : (0 : ℝ) < L := zero_lt_one.trans_le hL₁
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = 5 / 4 * δ := ⟨_, rfl⟩
  have hκ₀ : 0 < κ := by rw [hκ]; positivity
  obtain ⟨K₀, hK₀⟩ : ∃ K₀ : ℝ, K₀ = (L : ℝ) ^ 3 * Real.exp (2 * δ * (L : ℝ) ^ 2) := ⟨_, rfl⟩
  have hK₀₁ : 1 ≤ K₀ := by
    rw [hK₀]; exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hL₁) (Real.one_le_exp (by positivity))
  have hK₀₀ : 0 < K₀ := zero_lt_one.trans_le hK₀₁
  obtain ⟨Y₈, hY₈⟩ : ∃ Y₈ : ℝ, Y₈ = Real.exp (8 * δ * (L : ℝ) ^ 2) := ⟨_, rfl⟩
  have hY₈₀ : 0 < Y₈ := by rw [hY₈]; exact Real.exp_pos _
  obtain ⟨Y₄, hY₄⟩ : ∃ Y₄ : ℝ, Y₄ = Real.exp (4 * δ * (L : ℝ) ^ 2) := ⟨_, rfl⟩
  have hY₄₀ : 0 < Y₄ := by rw [hY₄]; exact Real.exp_pos _
  obtain ⟨D₁, hD₁⟩ : ∃ D₁ : ℝ, D₁ = 60 * (L : ℝ) ^ 2 * K₀ := ⟨_, rfl⟩
  have hD₁₀ : 0 < D₁ := by rw [hD₁]; positivity
  obtain ⟨ϑ, hϑ⟩ : ∃ ϑ : ℝ, ϑ = min (1 / D₁) (min (c₀ / D₁) (κ / (2 * (n₁ + 1) * C₁ * K₀))) := ⟨_, rfl⟩
  have hϑ₀ : 0 < ϑ := by rw [hϑ]; positivity
  have hϑ₁ : D₁ * ϑ ≤ 1 := by
    have h₁ : ϑ ≤ 1 / D₁ := hϑ ▸ min_le_left _ _
    rwa [le_div_iff₀' hD₁₀] at h₁
  have hϑ₂ : D₁ * ϑ ≤ c₀ := by
    have h₁ : ϑ ≤ c₀ / D₁ := hϑ ▸ (min_le_right _ _).trans (min_le_left _ _)
    rwa [le_div_iff₀' hD₁₀] at h₁
  have hϑ₃ : 2 * (n₁ + 1) * C₁ * K₀ * ϑ ≤ κ := by
    have h₁ : ϑ ≤ κ / (2 * (n₁ + 1) * C₁ * K₀) := hϑ ▸ (min_le_right _ _).trans (min_le_right _ _)
    rwa [le_div_iff₀' (by positivity)] at h₁
  -- the numbers below `D₁`
  have hL₂ : (1 : ℝ) ≤ (L : ℝ) ^ 2 := one_le_pow₀ hL₁
  have hLL₂ : (L : ℝ) ≤ (L : ℝ) ^ 2 := le_self_pow₀ hL₁ two_ne_zero
  have d₁ : 60 * (L : ℝ) ^ 2 ≤ D₁ := by rw [hD₁]; exact le_mul_of_one_le_right (by positivity) hK₀₁
  have d₂ : 60 * K₀ ≤ D₁ := by
    rw [hD₁]
    have h₁ := mul_le_mul_of_nonneg_right hL₂ hK₀₀.le
    linarith only [h₁]
  have d₃ : 60 * L * K₀ ≤ D₁ := by
    rw [hD₁]
    have h₁ := mul_le_mul_of_nonneg_right hLL₂ hK₀₀.le
    linarith only [h₁]
  have d₄ : 60 ≤ D₁ := by linarith only [d₂, hK₀₁]
  have t₁ : (L : ℝ) ^ 2 * ϑ ≤ c₀ := by
    have h₁ := mul_le_mul_of_nonneg_right d₁ hϑ₀.le
    have h₂ : 0 ≤ (L : ℝ) ^ 2 * ϑ := by positivity
    linarith only [h₁, h₂, hϑ₂]
  have t₂ : 2 * K₀ * ϑ ≤ c₀ := by
    have h₁ := mul_le_mul_of_nonneg_right d₂ hϑ₀.le
    have h₂ : 0 ≤ K₀ * ϑ := by positivity
    linarith only [h₁, h₂, hϑ₂]
  have t₃ : 60 * L * K₀ * ϑ ≤ c₀ := (mul_le_mul_of_nonneg_right d₃ hϑ₀.le).trans hϑ₂
  have t₄ : 60 * ϑ ≤ c₀ := (mul_le_mul_of_nonneg_right d₄ hϑ₀.le).trans hϑ₂
  have t₅ : 60 * ϑ ≤ 1 := (mul_le_mul_of_nonneg_right d₄ hϑ₀.le).trans hϑ₁
  have t₆ : K₀ * ϑ ≤ 1 := by
    have h₁ := mul_le_mul_of_nonneg_right d₂ hϑ₀.le
    have h₂ : 0 ≤ K₀ * ϑ := by positivity
    linarith only [h₁, h₂, hϑ₁]
  -- the constants of the conclusion
  obtain ⟨K₂, hK₂⟩ : ∃ K₂ : ℝ, K₂ = (L : ℝ) ^ 6 + K₀ * Y₈ * (L : ℝ) ^ 2 + 60 * (L : ℝ) ^ 3 * K₀ +
    20 * K₀ * (L : ℝ) ^ 2 := ⟨_, rfl⟩
  have hK₂₀ : 0 ≤ K₂ := by rw [hK₂]; positivity
  obtain ⟨Cg, hCg⟩ : ∃ Cg : ℝ, Cg = (n₁ + 1) * Real.exp (κ * (n₁ + 1)) / (1 - Real.exp (-(3 * κ))) := ⟨_, rfl⟩
  have hCg₀ : 0 ≤ Cg := by
    have h₁ : Real.exp (-(3 * κ)) < 1 := Real.exp_lt_one_iff.2 (by linarith only [hκ₀])
    have h₂ : 0 < 1 - Real.exp (-(3 * κ)) := by linarith only [h₁]
    rw [hCg]; positivity
  obtain ⟨K₄, hK₄⟩ : ∃ K₄ : ℝ, K₄ = Cg * ((C₁ + 2) * K₂) + K₂ := ⟨_, rfl⟩
  have hK₄₀ : 0 ≤ K₄ := by rw [hK₄]; positivity
  refine ⟨n₁, ϑ, (1 + 2 * C₁) * (L : ℝ) ^ 5 + C₁ * K₄ * K₀ * (L : ℝ) ^ 2 + C₁ * K₄ * K₀ * Y₄ * (L : ℝ) ^ 2, hϑ₀,
    by positivity, ?_⟩
  intro S e e' he he' R R' _ _ 𝔖 hSL hmT hRM₃ hn₁ hRM hRM₂ hlog hlog' hcol e₁ he₁ S₁ hS₁ hn Ω hwide hΩ t ht htϑ U hU Z
    hΩZ hUb A A₂ H l θ E s hs hA hA₂ hH hθ hE hdata x hxY l₀ hl hθx hl₀ u m n hu₀ hm₀ hn₀ hu hm hnH
  subst hSL
  have hL₁' : S₁.L = S.L := by rw [hS₁]; rfl
  have hRMeq : S₁.R * S₁.L ^ S₁.mM = R' * S.L ^ e' := by
    rw [hS₁]; exact DomainSeq.reblock_mul_pow S he₁ R'
  have hRM' : 4 * S₁.L ≤ S₁.R * S₁.L ^ S₁.mM := by rw [hRMeq, hL₁']; exact hRM
  have hRM₂' : 3 * S₁.L ^ 2 ≤ S₁.R * S₁.L ^ S₁.mM := by rw [hRMeq, hL₁']; exact hRM₂
  have hspac : ∀ v : Site S.size, vectorBlockSpacing S₁ (v.cast hn) = 𝔖.D'.spacingAt v := by
    subst hS₁
    exact fun v ↦ ((𝔖.D'.reblock e₁ he₁).spacingAt_eq_vectorBlockSpacing v).symm
  have hdF : ∀ v w : Site S.size, S₁.dF (v.cast hn) (w.cast hn) = 𝔖.D'.siteDist v w := by
    subst hS₁
    exact fun v w ↦ DomainSeq.dF_reblock_cast he₁ 𝔖.D' v w
  have ha₀ : a0 S₁ = S.spacing 0 := by
    subst hS₁
    exact (𝔖.D'.reblock e₁ he₁).a0_toSeqDom
  have hmT₁ : 2 ≤ S₁.mT := by rw [hS₁]; exact hmT
  have hback : ∀ w : Site (SequenceAverages.N0 S₁), ∃ v : Site S.size, v.cast hn = w := fun w ↦
    ⟨Site.cast hn.symm w, Site.cast_cast_symm _ _⟩
  have hcc (v : Site S.size) : Site.cast hn.symm (v.cast hn) = v := by rw [Site.cast_cast, Site.cast_rfl]
  have hSh : hS S₁ = (S.L - 1) / 2 := by
    have h₁ := SequenceAverages.L_eq S₁
    omega
  have hnear {b : LBond S₁} {v w : Site S.size} (hv : v.cast hn = initialFine S₁ b)
      (hw : dist (S₁.ef (w.cast hn)) b.val.2.1 ≤ 2 * sp S₁.L S₁.k b.scale) :
      𝔖.D'.siteDist v w ≤ 8 * (S.L : ℝ) ^ 2 := by
    have h₁ := LBond.dF_initialFine_le (c := b) (z := w.cast hn) hRM' hRM₂' hw
    rwa [← hv, hdF, hL₁'] at h₁
  have hratio (v : Site S.size) : 0 < 𝔖.D'.spacingAt v / 𝔖.D.spacingAt v ∧
      𝔖.D'.spacingAt v / 𝔖.D.spacingAt v ≤ 1 :=
    ⟨div_pos (𝔖.D'.spacingAt_pos v) (𝔖.D.spacingAt_pos v),
      (div_le_one (𝔖.D.spacingAt_pos v)).2 (𝔖.spacingAt_le v)⟩
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = 𝔖.D'.spacingAt x / 𝔖.D.spacingAt x := ⟨_, rfl⟩
  have hp₀ : 0 < p := hp ▸ (hratio x).1
  have hp₁ : p ≤ 1 := hp ▸ (hratio x).2
  rw [← hp] at hl₀ ⊢
  have hl₀n := norm_nonneg l₀
  have hl₀ϑ : ‖l₀‖ ≤ ϑ := hl₀.trans (mul_le_of_le_one_right hϑ₀.le hp₁)
  have hl₀p : ‖l₀‖ ≤ p := hl₀.trans (mul_le_of_le_one_left hp₀.le (by linarith only [t₅, hϑ₀]))
  have hlD := fun z ↦ (hl.spacing_mul_norm_le hRM₃ z).1
  -- the ratios at `x` and at another site
  have hd₀ (v : Site S.size) : 0 ≤ 𝔖.D'.siteDist x v := 𝔖.D'.siteDist_nonneg x v
  have hqp (v : Site S.size) : 𝔖.D'.spacingAt v / 𝔖.D.spacingAt v ≤
      (S.L : ℝ) ^ 2 * Real.exp (δ / 16 * 𝔖.D'.siteDist x v) * p := by
    have h₁ := 𝔖.spacing_ratio_le (δ := δ / 4) (by positivity) hlog hlog' x v
    rw [← hp] at h₁
    refine h₁.trans_eq ?_
    rw [show δ / 4 / 4 = δ / 16 by ring]
  have hpq (v : Site S.size) : p ≤ (S.L : ℝ) ^ 2 * Real.exp (δ / 16 * 𝔖.D'.siteDist x v) *
      (𝔖.D'.spacingAt v / 𝔖.D.spacingAt v) := by
    have h₁ := 𝔖.spacing_ratio_le (δ := δ / 4) (by positivity) hlog hlog' v x
    rw [← hp, 𝔖.D'.siteDist_comm v x] at h₁
    refine h₁.trans_eq ?_
    rw [show δ / 4 / 4 = δ / 16 by ring]
  have hexp {c c' : ℝ} (h : c ≤ c') (v : Site S.size) :
      Real.exp (c * 𝔖.D'.siteDist x v) ≤ Real.exp (c' * 𝔖.D'.siteDist x v) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right h (hd₀ v))
  have hexpm (c c' : ℝ) (v : Site S.size) : Real.exp (c * 𝔖.D'.siteDist x v) * Real.exp (c' * 𝔖.D'.siteDist x v) =
      Real.exp ((c + c') * 𝔖.D'.siteDist x v) := by rw [← Real.exp_add, add_mul]
  -- the cut-off of the forms
  obtain ⟨P, hP⟩ : ∃ P : Form1 N S.size → Form1 N S.size, P = fun F μ z ↦
    if z ∈ 𝔖.Y ∧ z + unit S.size μ ∈ 𝔖.Y then F μ z else 0 := ⟨_, rfl⟩
  have hcfg (F : Form1 N S.size) : (𝔖.cutConfig U F).cast hn =
      AverageHolo.moveC (U.cast hn) (aC S₁ • (P F).cast hn) := by
    rw [hP]; exact 𝔖.cutConfig_cast_eq hS₁ hn U F
  -- the three numbers at a bond
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = u + p * m + ‖l₀‖ := ⟨_, rfl⟩
  have hM₀ : 0 ≤ M := by rw [hM]; positivity
  -- the relation at the ends of a retained bond, and the remainder
  have hB : ∀ c ∈ retainedLayerBonds S₁ Ω, ∀ v v' : Site S.size, v.cast hn = bondStart c → v'.cast hn = bondEnd c →
      v ∈ 𝔖.Y → v' ∈ 𝔖.Y → bc 𝔖.D'.toDomSeq v = v → bc 𝔖.D'.toDomSeq v' = v' →
      ∃ j r : ℝ, 0 ≤ j ∧ ‖E c‖ + j ≤ K₂ * (p * M) * Real.exp (κ * 𝔖.D'.siteDist x v) ∧ 0 ≤ r ∧ r ≤ 1 ∧
        r ≤ K₀ * (𝔖.D'.spacingAt v / 𝔖.D.spacingAt v) ∧
        r ≤ K₀ * Y₄ * (𝔖.D'.spacingAt v / 𝔖.D.spacingAt v) * (n * Real.exp (δ / 2 * 𝔖.D'.siteDist x v)) ∧
        ‖((θ v' * (expU (Complex.I • l v'))⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤
          (1 + C₁ * (2 * K₀ * ϑ)) *
            ‖((θ v * (expU (Complex.I • l v))⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ +
          C₁ * (‖E c‖ + j) ∧
        ‖((θ v * (expU (Complex.I • l v))⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤
          (1 + C₁ * (2 * K₀ * ϑ)) *
            ‖((θ v' * (expU (Complex.I • l v'))⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ +
          C₁ * (‖E c‖ + j) ∧
        ‖flowRemainder S₁ ((𝔖.cutConfig U A₂).cast hn) ((𝔖.cutConfig U A).cast hn)
            (fun w ↦ θ (w.cast hn.symm)) (H.cast hn)
            (AdF1 (fun w ↦ expU (Complex.I • l (w.cast hn.symm))) (H.cast hn)) E s c‖ ≤
          C₁ * (ϑ * ‖E c‖ + (‖E c‖ +
            ‖((θ v * (expU (Complex.I • l v))⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ + j) *
              r) ∧
        ∀ X, ‖Ad (layerData S₁ ((𝔖.cutConfig U A).cast hn) c) X‖ ≤ 2 * ‖X‖ := by
    intro c hc v v' hv hv' hvY hv'Y hvb hv'b
    obtain ⟨q, hq⟩ : ∃ q : ℝ, q = 𝔖.D'.spacingAt v / 𝔖.D.spacingAt v := ⟨_, rfl⟩
    have hq₀ : 0 < q := hq ▸ (hratio v).1
    have hq₁ : q ≤ 1 := hq ▸ (hratio v).2
    obtain ⟨X, hX⟩ : ∃ X : ℝ, X = Real.exp (δ * 𝔖.D'.siteDist x v) := ⟨_, rfl⟩
    have hX₀ : 0 < X := by rw [hX]; exact Real.exp_pos _
    obtain ⟨X', hX'⟩ : ∃ X' : ℝ, X' = Real.exp (δ / 2 * 𝔖.D'.siteDist x v) := ⟨_, rfl⟩
    have hX'₀ : 0 < X' := by rw [hX']; exact Real.exp_pos _
    obtain ⟨T', hT'⟩ : ∃ T' : ℝ, T' = Real.exp (κ * 𝔖.D'.siteDist x v) := ⟨_, rfl⟩
    have hT'₀ : 0 < T' := by rw [hT']; exact Real.exp_pos _
    obtain ⟨g, hg⟩ : ∃ g : ℝ, g = Real.exp (δ / 16 * 𝔖.D'.siteDist x v) := ⟨_, rfl⟩
    have hg₀ : 0 < g := by rw [hg]; exact Real.exp_pos _
    have hqg : q ≤ (S.L : ℝ) ^ 2 * g * p := by rw [hq, hg]; exact hqp v
    have hgT : g ≤ T' := by rw [hg, hT', hκ]; exact hexp (by linarith only [hδ]) v
    have hgX : g * X ≤ T' := by rw [hg, hX, hT', hexpm, hκ]; exact hexp (by linarith only [hδ]) v
    have hggX : g * (g * X) ≤ T' := by rw [hg, hX, hT', hexpm, hexpm, hκ]; exact hexp (by linarith only [hδ]) v
    have hvi : v.cast hn = initialFine S₁ c := hv
    -- the forms near the bond
    have hform : ∀ w : Site S.size, dist (S₁.ef (w.cast hn)) c.val.2.1 ≤ 2 * sp S₁.L S₁.k c.scale →
        ∀ (Y : Matrix (Fin N) (Fin N) ℂ) (r : ℝ), 0 ≤ r → 𝔖.D.spacingAt w * ‖Y‖ ≤ r →
          S.L * (𝔖.D'.spacingAt w * ‖Y‖) ≤ K₀ * q * r := by
      intro w hw Y r hr hY
      have h₁ := 𝔖.spacing_ratio_le (δ := δ / 4) (by positivity) hlog hlog' v w
      rw [← hq] at h₁
      have h₂ : Real.exp (δ / 4 / 4 * 𝔖.D'.siteDist v w) ≤ Real.exp (2 * δ * (S.L : ℝ) ^ 2) := by
        refine Real.exp_le_exp.2 ?_
        have h₃ := mul_le_mul_of_nonneg_left (hnear hvi hw) (by positivity : 0 ≤ δ / 4 / 4)
        have h₄ : 0 ≤ δ * (S.L : ℝ) ^ 2 := by positivity
        linarith only [h₃, h₄]
      have haw := 𝔖.D.spacingAt_pos w
      calc S.L * (𝔖.D'.spacingAt w * ‖Y‖)
          = S.L * (𝔖.D'.spacingAt w / 𝔖.D.spacingAt w * (𝔖.D.spacingAt w * ‖Y‖)) := by field_simp
        _ ≤ S.L * ((S.L : ℝ) ^ 2 * Real.exp (2 * δ * (S.L : ℝ) ^ 2) * q * r) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul (h₁.trans ?_) hY (by positivity) (by positivity)) hL₀.le
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₂ (by positivity)) hq₀.le
        _ = K₀ * q * r := by rw [hK₀]; ring
    have hdist {w : Site S.size} (hw : dist (S₁.ef (w.cast hn)) c.val.2.1 ≤ 2 * sp S₁.L S₁.k c.scale) :
        𝔖.D'.siteDist x w ≤ 𝔖.D'.siteDist x v + 8 * (S.L : ℝ) ^ 2 :=
      (𝔖.D'.siteDist_triangle x v w).trans (add_le_add le_rfl (hnear hvi hw))
    obtain ⟨uU, huU⟩ : ∃ uU : ℝ, uU = min ϑ (u * (X * Y₈)) := ⟨_, rfl⟩
    have huU₀ : 0 ≤ uU := by rw [huU]; positivity
    have huU₁ : uU ≤ ϑ := huU ▸ min_le_left _ _
    have huU₂ : uU ≤ u * (X * Y₈) := huU ▸ min_le_right _ _
    obtain ⟨nn', hnn'⟩ : ∃ nn' : ℝ, nn' = min ϑ (n * (X' * Y₄)) := ⟨_, rfl⟩
    have hnn₀ : 0 ≤ nn' := by rw [hnn']; positivity
    have hnn₁ : nn' ≤ ϑ := hnn' ▸ min_le_left _ _
    have hnn₂ : nn' ≤ n * (X' * Y₄) := hnn' ▸ min_le_right _ _
    have hKqϑ (r : ℝ) (hr : 0 ≤ r) : K₀ * q * r ≤ K₀ * r :=
      mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hK₀₀.le hq₁) hr
    have hεc := hE c hc v hvi
    obtain ⟨m₁, m₂, m₃, m₄⟩ := hrot S₁ hSh hmT₁ hRM' Ω hwide Z hΩZ (U.cast hn) ((LatticeKappa.isGField_cast hn).2 hU) t
      ht (by rw [hL₁']; exact (mul_le_mul_of_nonneg_left htϑ (by positivity)).trans t₁) hUb c hc
      (A₁ := (P A).cast hn) (A₂ := (P A₂).cast hn) (A := H.cast hn) (f := fun w ↦ l (w.cast hn.symm))
      (τ := K₀ * q * (2 * ϑ)) (u := K₀ * q * uU) (w := K₀ * q * (60 * S.L * ‖l₀‖)) (φ := 10 * ‖l₀‖) (r := K₀ * q * nn')
      (by positivity) ((hKqϑ _ (by positivity)).trans (by linarith only [t₂])) (by positivity)
      ((hKqϑ _ huU₀).trans ((mul_le_mul_of_nonneg_left huU₁ hK₀₀.le).trans (by
        have h₁ : 0 ≤ K₀ * ϑ := by positivity
        linarith only [t₂, h₁]))) (by positivity)
      ((hKqϑ _ (by positivity)).trans (by
        have h₁ := mul_le_mul_of_nonneg_left hl₀ϑ (by positivity : 0 ≤ 60 * (S.L : ℝ) * K₀)
        linarith only [h₁, t₃])) (by linarith only [hl₀ϑ, t₄, hϑ₀]) (by positivity)
      (by
        intro w hwΩ hw ρ hwρ
        obtain ⟨w, rfl⟩ := hback w
        have hwY : w ∈ 𝔖.Y := (hΩ w).1 hwΩ
        have hwρ' : (w + unit S.size ρ).cast hn = w.cast hn + unit _ ρ := Site.cast_add_unit _ _ _
        have hwY' : w + unit S.size ρ ∈ 𝔖.Y := by
          refine (hΩ _).1 ?_
          rw [hwρ']; exact hwρ
        have hpF (F : Form1 N S.size) : P F ρ w = F ρ w := by rw [hP]; exact ite_eq_left ⟨hwY, hwY'⟩
        rw [Form1.cast_apply_cast, Form1.cast_apply_cast, Form1.cast_apply_cast, hpF, hpF, hspac, hL₁', ← hwρ', hcc,
          hcc, Config.cast_apply_cast]
        refine ⟨hform w hw _ _ (by positivity) ((hA w hwY ρ).trans (by linarith only [hϑ₀])),
          hform w hw _ _ (by positivity) ?_, hform w hw _ _ huU₀ ?_, hform w hw _ _ hnn₀ ?_, ?_⟩
        · have h₁ : ‖A₂ ρ w‖ ≤ ‖A ρ w‖ + ‖A ρ w - A₂ ρ w‖ := by
            have h₂ := norm_sub_le (A ρ w) (A ρ w - A₂ ρ w)
            rwa [sub_sub_cancel] at h₂
          have h₂ := mul_le_mul_of_nonneg_left h₁ (𝔖.D.spacingAt_pos w).le
          linarith only [h₂, hA w hwY ρ, hA₂ w hwY ρ]
        · rw [huU]
          refine le_min (hA₂ w hwY ρ) ((hu w hwY ρ).trans (mul_le_mul_of_nonneg_left ?_ hu₀))
          rw [hX, hY₈, ← Real.exp_add]
          refine Real.exp_le_exp.2 ?_
          have h₁ := mul_le_mul_of_nonneg_left (hdist hw) hδ.le
          linarith only [h₁]
        · rw [hnn']
          refine le_min (hH w hwY ρ) ((hnH w hwY ρ).trans (mul_le_mul_of_nonneg_left ?_ hn₀))
          rw [hX', hY₄, ← Real.exp_add]
          refine Real.exp_le_exp.2 ?_
          have h₁ := mul_le_mul_of_nonneg_left (hdist hw) (by positivity : 0 ≤ δ / 2)
          linarith only [h₁]
        · have h₁ := hform w hw (Dfw (S.spacing 0 : ℂ) U ρ l w) _ (by positivity) (hlD w ρ)
          have h₂ : Ad (U ρ w) (l (w + unit S.size ρ)) - l w =
              (S.spacing 0 : ℂ) • Dfw (S.spacing 0 : ℂ) U ρ l w := by
            rw [Dfw, smul_inv_smul₀ (by exact_mod_cast (S.spacing_pos 0).ne')]
          rw [h₂, norm_smul, Complex.norm_real, Real.norm_of_nonneg (S.spacing_pos 0).le, ha₀]
          have h₃ := mul_le_mul_of_nonneg_left h₁ (S.spacing_pos 0).le
          linarith only [h₃])
      (fun w ↦ hl.norm_le _) (θ := fun w ↦ θ (w.cast hn.symm)) (E := E) (s := s) (ℓ := ϑ) (ε := ‖E c‖)
      (by linarith only [t₅, hϑ₀]) (norm_nonneg _) (hεc.1.trans (by linarith only [t₄, hϑ₀])) hs
      (by
        rw [← hv, hcc]
        exact ((hθ v hvY hvb).1).trans (mul_le_of_le_one_right hϑ₀.le (hratio v).2))
      (by
        rw [← hv', hcc]
        exact ((hθ v' hv'Y hv'b).1).trans (mul_le_of_le_one_right hϑ₀.le (hratio v').2)) le_rfl
      (by rw [← hcfg, ← hcfg]; exact hdata c hc)
      (ϖ := fun w ↦ θ (w.cast hn.symm) * (expU (Complex.I • l (w.cast hn.symm)))⁻¹) (fun _ ↦ rfl)
    rw [← hcfg] at m₃ m₄
    rw [← hcfg] at m₃
    rw [← hv, ← hv', hcc, hcc] at m₁ m₂
    rw [← hv, hcc] at m₃
    have hτ : K₀ * q * (2 * ϑ) ≤ 2 * K₀ * ϑ := (hKqϑ _ (by positivity)).trans_eq (by ring)
    have hτC : 1 + C₁ * (K₀ * q * (2 * ϑ)) ≤ 1 + C₁ * (2 * K₀ * ϑ) := by
      have h₁ := mul_le_mul_of_nonneg_left hτ hC₁.le
      linarith only [h₁]
    refine ⟨K₀ * q * uU + K₀ * q * (60 * S.L * ‖l₀‖) + K₀ * q * (2 * ϑ) * (10 * ‖l₀‖), K₀ * q * nn', by positivity, ?_,
      by positivity, ?_, ?_, ?_, m₁.trans (add_le_add (mul_le_mul_of_nonneg_right hτC (norm_nonneg _)) le_rfl),
      m₂.trans (add_le_add (mul_le_mul_of_nonneg_right hτC (norm_nonneg _)) le_rfl), m₃, m₄⟩
    · clear m₁ m₂ m₃ m₄ hform hdist hdata hu hnH hA hA₂ hH hθ hlD hqp hpq hexp hexpm hratio hnear hΩ hspac hdF
        t₁ t₂ t₃ t₄ t₆ d₁ d₂ d₃ d₄ hϑ₁ hϑ₂ hϑ₃
      -- the size of the increments
      have f₁ : ‖E c‖ ≤ (S.L : ℝ) ^ 6 * (p * (p * m)) * T' := by
        by_cases hE0 : E c = 0
        · rw [hE0, norm_zero]; positivity
        · have h₁ : 1 ≤ S.L * q := by
            have h₂ := hεc.2 hE0
            rw [hq, ← mul_div_assoc, le_div_iff₀ (𝔖.D.spacingAt_pos v), one_mul]; exact h₂
          have h₂ : S.L * q ≤ (S.L : ℝ) ^ 3 * g * p := by
            have h₃ := mul_le_mul_of_nonneg_left hqg hL₀.le
            linarith only [h₃]
          have h₃ : 1 ≤ ((S.L : ℝ) ^ 3 * g * p) ^ 2 := one_le_pow₀ (h₁.trans h₂)
          have h₄ : ‖E c‖ ≤ m * X := by rw [hX]; exact hm c hc v hvi
          have h₅ : m * X ≤ ((S.L : ℝ) ^ 3 * g * p) ^ 2 * (m * X) := le_mul_of_one_le_left (by positivity) h₃
          have h₆ := mul_le_mul_of_nonneg_left hggX (by positivity : 0 ≤ (S.L : ℝ) ^ 6 * (p * (p * m)))
          linarith only [h₄, h₅, h₆]
      have f₂ : K₀ * q * uU ≤ K₀ * Y₈ * (S.L : ℝ) ^ 2 * (p * u) * T' := by
        have h₁ := mul_le_mul (mul_le_mul_of_nonneg_left hqg hK₀₀.le) huU₂ huU₀ (by positivity)
        have h₂ := mul_le_mul_of_nonneg_left hgX (by positivity : 0 ≤ K₀ * Y₈ * (S.L : ℝ) ^ 2 * (p * u))
        linarith only [h₁, h₂]
      have f₃ : K₀ * q * (60 * S.L * ‖l₀‖) ≤ 60 * (S.L : ℝ) ^ 3 * K₀ * (p * ‖l₀‖) * T' := by
        have h₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hqg hK₀₀.le)
          (by positivity : 0 ≤ 60 * (S.L : ℝ) * ‖l₀‖)
        have h₂ := mul_le_mul_of_nonneg_left hgT (by positivity : 0 ≤ 60 * (S.L : ℝ) ^ 3 * K₀ * (p * ‖l₀‖))
        linarith only [h₁, h₂]
      have f₄ : K₀ * q * (2 * ϑ) * (10 * ‖l₀‖) ≤ 20 * K₀ * (S.L : ℝ) ^ 2 * (p * ‖l₀‖) * T' := by
        have h₀ : ϑ ≤ 1 := by linarith only [t₅, hϑ₀]
        have h₁ := mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hqg hK₀₀.le)
          (mul_le_mul_of_nonneg_left h₀ (by norm_num : (0 : ℝ) ≤ 2)) (by positivity) (by positivity))
          (by positivity : 0 ≤ 10 * ‖l₀‖)
        have h₂ := mul_le_mul_of_nonneg_left hgT (by positivity : 0 ≤ 20 * K₀ * (S.L : ℝ) ^ 2 * (p * ‖l₀‖))
        linarith only [h₁, h₂]
      have g₁ : 0 ≤ (S.L : ℝ) ^ 6 * (p * (u + ‖l₀‖)) * T' := by positivity
      have g₂ : 0 ≤ K₀ * Y₈ * (S.L : ℝ) ^ 2 * (p * (p * m + ‖l₀‖)) * T' := by positivity
      have g₃ : 0 ≤ (60 * (S.L : ℝ) ^ 3 * K₀ + 20 * K₀ * (S.L : ℝ) ^ 2) * (p * (u + p * m)) * T' := by positivity
      rw [← hT', hK₂, hM]
      linarith only [f₁, f₂, f₃, f₄, g₁, g₂, g₃]
    · exact (hKqϑ _ hnn₀).trans ((mul_le_mul_of_nonneg_left hnn₁ hK₀₀.le).trans t₆)
    · rw [← hq]
      exact mul_le_of_le_one_right (by positivity) (hnn₁.trans (by linarith only [t₅, hϑ₀]))
    · rw [← hq, ← hX']
      refine (mul_le_mul_of_nonneg_left hnn₂ (by positivity)).trans_eq (by ring)
  -- the bond of a layer with its ends
  have hbc {i : ℕ} {hi : i ≤ S.k} {b : Fin 4 × Site (S.cellNum i)} (hb : b ∈ 𝔖.D'.layerBonds i hi) :
      bc 𝔖.D'.toDomSeq ((S.cells i hi).centre b.2) = (S.cells i hi).centre b.2 ∧
        bc 𝔖.D'.toDomSeq ((S.cells i hi).centre (b.2 + unit _ b.1)) = (S.cells i hi).centre (b.2 + unit _ b.1) :=
    ⟨DomainSeq.cellGauge_centre_of_notMem (D := 𝔖.D') (fun y ↦ y) hi ((DomainSeq.mem_layerBonds 𝔖.D').1 hb).2.1,
      DomainSeq.cellGauge_centre_of_notMem (D := 𝔖.D') (fun y ↦ y) hi ((DomainSeq.mem_layerBonds 𝔖.D').1 hb).2.2⟩
  have hRM₀ : 2 * S.L ≤ R' * S.L ^ e' := by omega
  -- the growth of the quotient
  obtain ⟨F, hF⟩ : ∃ F : Site S.size → ℝ, F = fun y ↦
    ‖(((if y ∈ 𝔖.Y then θ y else 1) * (expU (Complex.I • l y))⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
      Matrix (Fin N) (Fin N) ℂ) - 1‖ := ⟨_, rfl⟩
  have hFY {y : Site S.size} (hy : y ∈ 𝔖.Y) : F y =
      ‖((θ y * (expU (Complex.I • l y))⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ := by
    rw [hF]
    change ‖(((if y ∈ 𝔖.Y then θ y else 1) * _ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ = _
    rw [ite_eq_left hy]
  have hF₁ {y : Site S.size} (hy : 𝔖.D'.toDomSeq.sc y = 0) (hyb : bc 𝔖.D'.toDomSeq y = y) : F y =
      ‖(((expU (Complex.I • l y))⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ := by
    rw [hF]
    change ‖(((if y ∈ 𝔖.Y then θ y else 1) * _ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ = _
    by_cases hyY : y ∈ 𝔖.Y
    · rw [ite_eq_left hyY, (hθ y hyY hyb).2 hy, one_mul]
    · rw [ite_eq_right hyY, one_mul]
  have hq₁ : 1 ≤ 1 + C₁ * (2 * K₀ * ϑ) := by
    have h₁ : 0 ≤ C₁ * (2 * K₀ * ϑ) := by positivity
    linarith only [h₁]
  have hqn : (1 + C₁ * (2 * K₀ * ϑ)) ^ n₁ ≤ Real.exp κ := by
    have h₁ := Real.add_one_le_exp (C₁ * (2 * K₀ * ϑ))
    have h₂ := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + C₁ * (2 * K₀ * ϑ)) ((add_comm _ _).trans_le h₁) n₁
    refine h₂.trans ?_
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 ?_
    have h₃ : 0 ≤ C₁ * K₀ * ϑ := by positivity
    linarith only [hϑ₃, h₃]
  obtain ⟨mg, hmg⟩ : ∃ mg : ℝ, mg = (C₁ + 2) * (K₂ * (p * M)) := ⟨_, rfl⟩
  have hmg₀ : 0 ≤ mg := by rw [hmg]; positivity
  have hgrowth := hgrow 𝔖.D' rfl hn₁ (κ := κ) (q := 1 + C₁ * (2 * K₀ * ϑ)) (m := mg) hκ₀ hq₁ hqn hmg₀ (F := F)
    (fun y ↦ by rw [hF]; exact norm_nonneg _) (x := x)
    (by
      have h₁ : bc 𝔖.D'.toDomSeq x ∈ 𝔖.Y := hcol.bc_mem hxY
      rw [hFY h₁, hθx, hl.eq_self, mul_inv_cancel, Units.val_one, sub_self, norm_zero]
      exact hmg₀)
    (by
      intro i hi b hb
      obtain ⟨b₁, b₂⟩ := hbc hb
      obtain ⟨v, hv⟩ : ∃ v : Site S.size, v = (S.cells i hi).centre b.2 := ⟨_, rfl⟩
      obtain ⟨v', hv'⟩ : ∃ v' : Site S.size, v' = (S.cells i hi).centre (b.2 + unit _ b.1) := ⟨_, rfl⟩
      rw [← hv] at b₁
      rw [← hv'] at b₂
      have hT'₀ : 0 < Real.exp (κ * 𝔖.D'.siteDist x v) := Real.exp_pos _
      by_cases hbY : b ∈ S.bondsWithin i hi 𝔖.Y
      · obtain ⟨hvY, hv'Y⟩ := Scales.mem_bondsWithin.1 hbY
        rw [← hv] at hvY
        rw [← hv'] at hv'Y
        obtain ⟨c, hc₁, hc₂⟩ := DomainSeq.exists_lbond_eq (D := 𝔖.D'.reblock e₁ he₁) hS₁ hn hi (b := b) hb
        rw [← hv] at hc₁
        rw [← hv'] at hc₂
        have hcR : c ∈ retainedLayerBonds S₁ Ω := by
          refine (DomainSeq.mem_retainedLayerBonds_iff_ends hS₁ c).2 ?_
          rw [hc₁, hc₂]
          exact ⟨(hΩ v).2 hvY, (hΩ v').2 hv'Y⟩
        obtain ⟨j, r, hj, hj₁, -, -, -, -, h₁, h₂, -, -⟩ := hB c hcR v v' hc₁.symm hc₂.symm hvY hv'Y b₁ b₂
        have h₃ : C₁ * (‖E c‖ + j) ≤ mg * Real.exp (κ * 𝔖.D'.siteDist x v) := by
          have h₄ := mul_le_mul_of_nonneg_left hj₁ hC₁.le
          have h₅ : 0 ≤ K₂ * (p * M) * Real.exp (κ * 𝔖.D'.siteDist x v) := by positivity
          rw [hmg]
          linarith only [h₄, h₅]
        rw [← hv, ← hv', hFY hvY, hFY hv'Y]
        exact ⟨h₁.trans (add_le_add le_rfl h₃), h₂.trans (add_le_add le_rfl h₃)⟩
      · -- a bond which is not in `Y'` is a bond of the fine lattice off `Ω'₁`
        have hsc : 𝔖.D'.toDomSeq.sc v = 0 ∧ 𝔖.D'.toDomSeq.sc v' = 0 := by
          by_contra hne
          refine hbY (hcol.mem_bondsWithin_of_sc_ne_zero hRM₀ hi hb ?_)
          rw [← hv, ← hv']
          exact not_and_or.1 hne
        have hi₀ : i = 0 := by
          by_contra h₀
          have hmem := ((DomainSeq.mem_layerBonds 𝔖.D').1 hb).1
          have key (y : Site S.size) (hy : y ∈ 𝔖.D'.Ω i) : 𝔖.D'.toDomSeq.sc y ≠ 0 := by
            have h₁ := (𝔖.D'.toDomSeq.mem_iff y i).1 (𝔖.D'.mem_toDomSeq_Ω.2 hy)
            omega
          rw [← hv, ← hv'] at hmem
          exact hmem.elim (fun h ↦ key v h hsc.1) fun h ↦ key v' h hsc.2
        subst hi₀
        have hvv : v' = v + unit S.size b.1 := by
          obtain ⟨μ, y⟩ := b
          obtain ⟨w, rfl⟩ : ∃ w : Site S.size, w.cast S.cellNum_zero.symm = y := ⟨y.cast S.cellNum_zero, by
            rw [Site.cast_cast, Site.cast_rfl]⟩
          rw [hv, hv']
          exact (S.centre_cells_zero_cast_add_unit w μ).trans
            (congrArg (· + unit S.size μ) (S.centre_cells_zero_cast w).symm)
        have hV := hU b.1 v
        have hAdn (X : Matrix (Fin N) (Fin N) ℂ) : ‖Ad (U b.1 v) X‖ = ‖X‖ := G.opNorm_Ad hV X
        have hln (y : Site S.size) : ‖l y‖ ≤ 1 / 2 := (hl.norm_le y).trans (by linarith only [hl₀ϑ, t₅])
        -- the value at the second end, transported
        have h₁ : F v' = ‖(((expU (Complex.I • Ad (U b.1 v) (l v')))⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
            Matrix (Fin N) (Fin N) ℂ) - 1‖ := by
          rw [hF₁ hsc.2 b₂, ← hAdn, ← Ad_smul, RelativeAverage.expU_Ad, Ad_sub]
          congr 1
          rw [Ad, Ad, mul_one, Units.mul_inv, mul_inv_rev, mul_inv_rev, inv_inv, Units.val_mul, Units.val_mul,
            mul_assoc]
        have h₂ : F v = ‖(((expU (Complex.I • l v))⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
            Matrix (Fin N) (Fin N) ℂ) - 1‖ := hF₁ hsc.1 b₁
        have h₃ := norm_expU_inv_sub_expU_inv_le (X := Ad (U b.1 v) (l v')) (Y := l v) (by rw [hAdn]; exact hln v')
          (hln v)
        have h₄ : ‖Ad (U b.1 v) (l v') - l v‖ ≤ 60 * (S.L : ℝ) ^ 3 * (p * ‖l₀‖) *
            Real.exp (κ * 𝔖.D'.siteDist x v) := by
          have j₁ : Ad (U b.1 v) (l v') - l v = (S.spacing 0 : ℂ) • Dfw (S.spacing 0 : ℂ) U b.1 l v := by
            rw [Dfw, smul_inv_smul₀ (by exact_mod_cast (S.spacing_pos 0).ne'), hvv]
          have j₂ : 𝔖.D'.spacingAt v = S.spacing 0 := congrArg S.spacing hsc.1
          have hav := 𝔖.D.spacingAt_pos v
          have j₃ : S.spacing 0 * ‖Dfw (S.spacing 0 : ℂ) U b.1 l v‖ =
              𝔖.D'.spacingAt v / 𝔖.D.spacingAt v * (𝔖.D.spacingAt v * ‖Dfw (S.spacing 0 : ℂ) U b.1 l v‖) := by
            rw [j₂]; field_simp
          rw [j₁, norm_smul, Complex.norm_real, Real.norm_of_nonneg (S.spacing_pos 0).le, j₃]
          have j₄ := mul_le_mul (hqp v) (hlD v b.1) (by positivity) (by positivity)
          have j₅ := mul_le_mul_of_nonneg_left (hexp (by rw [hκ]; linarith only [hδ] : δ / 16 ≤ κ) v)
            (by positivity : 0 ≤ 60 * (S.L : ℝ) ^ 3 * (p * ‖l₀‖))
          linarith only [j₄, j₅]
        have h₅ : 2 * ‖Ad (U b.1 v) (l v') - l v‖ ≤ mg * Real.exp (κ * 𝔖.D'.siteDist x v) := by
          have j₁ : 60 * (S.L : ℝ) ^ 3 ≤ K₂ := by
            have j₂ := mul_le_mul_of_nonneg_left hK₀₁ (by positivity : 0 ≤ 60 * (S.L : ℝ) ^ 3)
            have j₃ : 0 ≤ (S.L : ℝ) ^ 6 + K₀ * Y₈ * (S.L : ℝ) ^ 2 + 20 * K₀ * (S.L : ℝ) ^ 2 := by positivity
            rw [hK₂]; linarith only [j₂, j₃]
          have j₂ : p * ‖l₀‖ ≤ p * M := by
            refine mul_le_mul_of_nonneg_left ?_ hp₀.le
            have : 0 ≤ u + p * m := by positivity
            rw [hM]; linarith only [this]
          have j₃ := mul_le_mul_of_nonneg_right (mul_le_mul j₁ j₂ (by positivity) hK₂₀) hT'₀.le
          have j₄ : 0 ≤ C₁ * (K₂ * (p * M)) * Real.exp (κ * 𝔖.D'.siteDist x v) := by positivity
          rw [hmg]
          linarith only [h₄, j₃, j₄]
        have h₆ : F v' ≤ F v + 2 * ‖Ad (U b.1 v) (l v') - l v‖ := by
          rw [h₁, h₂]
          refine (norm_sub_le_norm_sub_add_norm_sub _ (((expU (Complex.I • l v))⁻¹ :
            (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) 1).trans ?_
          linarith only [h₃]
        have h₇ : F v ≤ F v' + 2 * ‖Ad (U b.1 v) (l v') - l v‖ := by
          rw [h₁, h₂]
          refine (norm_sub_le_norm_sub_add_norm_sub _ (((expU (Complex.I • Ad (U b.1 v) (l v')))⁻¹ :
            (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) 1).trans ?_
          rw [norm_sub_rev]
          linarith only [h₃]
        have hF₀ (y : Site S.size) : F y ≤ (1 + C₁ * (2 * K₀ * ϑ)) * F y := by
          refine le_mul_of_one_le_left ?_ hq₁
          rw [hF]; exact norm_nonneg _
        rw [← hv, ← hv']
        exact ⟨h₆.trans (add_le_add (hF₀ v) h₅), h₇.trans (add_le_add (hF₀ v') h₅)⟩)
  -- the remainder at a retained bond
  intro c hc z hz
  obtain ⟨i, hi, b, hb, hc₁, hc₂⟩ := DomainSeq.exists_layerBonds_eq (D := 𝔖.D'.reblock e₁ he₁) hS₁ hn c
  obtain ⟨b₁, b₂⟩ := hbc hb
  obtain ⟨v', hv'⟩ : ∃ v' : Site S.size, v' = (S.cells i hi).centre (b.2 + unit _ b.1) := ⟨_, rfl⟩
  have hzv : z = (S.cells i hi).centre b.2 := Site.cast_injective hn (hz.trans hc₁)
  rw [← hzv] at b₁ hc₁
  rw [← hv'] at b₂ hc₂
  obtain ⟨hzΩ, hv'Ω⟩ := (DomainSeq.mem_retainedLayerBonds_iff_ends hS₁ c).1 hc
  rw [hc₁] at hzΩ
  rw [hc₂] at hv'Ω
  have hzY := (hΩ z).1 hzΩ
  obtain ⟨j, r, hj, hj₁, hr₀, hr₁, hr₂, hr₃, -, -, hrem, hAd⟩ := hB c hc z v' hc₁.symm hc₂.symm hzY ((hΩ v').1 hv'Ω) b₁ b₂
  refine ⟨?_, hAd⟩
  have hFz := hgrowth z
  rw [b₁, hFY hzY, ← hCg] at hFz
  obtain ⟨φ, hφ⟩ : ∃ φ : ℝ, φ = ‖((θ z * (expU (Complex.I • l z))⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
    Matrix (Fin N) (Fin N) ℂ) - 1‖ := ⟨_, rfl⟩
  have hφ₀ : 0 ≤ φ := by rw [hφ]; exact norm_nonneg _
  rw [← hφ] at hFz hrem
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = 𝔖.D'.spacingAt z / 𝔖.D.spacingAt z := ⟨_, rfl⟩
  have hq₀ : 0 < q := hq ▸ (hratio z).1
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = Real.exp (δ * 𝔖.D'.siteDist x z) := ⟨_, rfl⟩
  have hX₀ : 0 < X := by rw [hX]; exact Real.exp_pos _
  obtain ⟨X', hX'⟩ : ∃ X' : ℝ, X' = Real.exp (δ / 2 * 𝔖.D'.siteDist x z) := ⟨_, rfl⟩
  have hX'₀ : 0 < X' := by rw [hX']; exact Real.exp_pos _
  obtain ⟨T', hT'⟩ : ∃ T' : ℝ, T' = Real.exp (κ * 𝔖.D'.siteDist x z) := ⟨_, rfl⟩
  have hT'₀ : 0 < T' := by rw [hT']; exact Real.exp_pos _
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = Real.exp (2 * δ * 𝔖.D'.siteDist x z) := ⟨_, rfl⟩
  have hT₀ : 0 < T := by rw [hT]; exact Real.exp_pos _
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = Real.exp (δ / 16 * 𝔖.D'.siteDist x z) := ⟨_, rfl⟩
  have hg₀ : 0 < g := by rw [hg]; exact Real.exp_pos _
  have hqg : q ≤ (S.L : ℝ) ^ 2 * g * p := by rw [hq, hg]; exact hqp z
  have hpg : p ≤ (S.L : ℝ) ^ 2 * g * q := by rw [hq, hg]; exact hpq z
  have e₁' : g * X ≤ T := by rw [hg, hX, hT, hexpm]; exact hexp (by linarith only [hδ]) z
  have e₂ : g * T' ≤ T := by rw [hg, hT', hT, hexpm, hκ]; exact hexp (by linarith only [hδ]) z
  have e₃ : g * T' * X' ≤ T := by rw [hg, hT', hX', hT, hexpm, hexpm, hκ]; exact hexp (by linarith only [hδ]) z
  rw [← hq] at hr₂ hr₃ ⊢
  rw [← hX'] at hr₃
  rw [← hT'] at hFz hj₁
  rw [← hT]
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = ‖E c‖ := ⟨_, rfl⟩
  have hε₀ : 0 ≤ ε := by rw [hε]; exact norm_nonneg _
  rw [← hε] at hj₁ hrem
  -- the size of `E`
  have f₁ : ε ≤ (S.L : ℝ) ^ 5 * (p * m) * q ^ 2 * T := by
    by_cases hE0 : E c = 0
    · rw [hε, hE0, norm_zero]; positivity
    · have h₁ : 1 ≤ S.L * q := by
        have h₂ := (hE c hc z hz).2 hE0
        rw [hq, ← mul_div_assoc, le_div_iff₀ (𝔖.D.spacingAt_pos z), one_mul]; exact h₂
      have h₂ : 1 ≤ (S.L * q) ^ 3 := one_le_pow₀ h₁
      have h₃ : ε ≤ m * X := by rw [hε, hX]; exact hm c hc z hz
      have h₄ : m * X ≤ (S.L * q) ^ 3 * (m * X) := le_mul_of_one_le_left (by positivity) h₂
      have h₅ := mul_le_mul_of_nonneg_right hqg (by positivity : 0 ≤ (S.L : ℝ) ^ 3 * q ^ 2 * (m * X))
      have h₆ := mul_le_mul_of_nonneg_left e₁' (by positivity : 0 ≤ (S.L : ℝ) ^ 5 * (p * m) * q ^ 2)
      linarith only [h₃, h₄, h₅, h₆]
  clear hB hgrowth hdata hE hm hu hnH hA hA₂ hH hθ hlD hqp hpq hexp hexpm hratio hF₁ hFY hbc hnear hΩ hspac hdF
    t₁ t₂ t₃ t₄ t₆ d₁ d₂ d₃ d₄ hϑ₁ hϑ₂ hϑ₃ hqn hq₁ hX hX' hT hT' hg hz hq
  -- the quotient and the forms times the size of `H`
  have f₂ : φ + j ≤ K₄ * (p * M) * T' := by
    rw [hmg] at hFz
    rw [hK₄]
    linarith only [hFz, hj₁, hε₀]
  have f₃ : (φ + j) * r ≤ K₄ * K₀ * (S.L : ℝ) ^ 2 * (u + p * m) * q ^ 2 * T +
      K₄ * K₀ * Y₄ * (S.L : ℝ) ^ 2 * (p * n) * q ^ 2 * T := by
    have h₁ := mul_le_mul_of_nonneg_right f₂ hr₀
    have h₂ : K₄ * (p * M) * T' * r = K₄ * (p * (u + p * m)) * T' * r + K₄ * (p * ‖l₀‖) * T' * r := by
      rw [hM]; ring
    have h₃ : K₄ * (p * (u + p * m)) * T' * r ≤ K₄ * K₀ * (S.L : ℝ) ^ 2 * (u + p * m) * q ^ 2 * T := by
      have j₁ := mul_le_mul_of_nonneg_left hr₂ (by positivity : 0 ≤ K₄ * (p * (u + p * m)) * T')
      have j₂ := mul_le_mul_of_nonneg_right hpg (by positivity : 0 ≤ K₄ * (u + p * m) * T' * (K₀ * q))
      have j₃ := mul_le_mul_of_nonneg_left e₂ (by positivity : 0 ≤ K₄ * K₀ * (S.L : ℝ) ^ 2 * (u + p * m) * q ^ 2)
      linarith only [j₁, j₂, j₃]
    have h₄ : K₄ * (p * ‖l₀‖) * T' * r ≤ K₄ * K₀ * Y₄ * (S.L : ℝ) ^ 2 * (p * n) * q ^ 2 * T := by
      have j₀ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hl₀p hp₀.le) hK₄₀)
        (by positivity : 0 ≤ T' * r)
      have j₁ := mul_le_mul_of_nonneg_left hr₃ (by positivity : 0 ≤ K₄ * (p * p) * T')
      have j₂ := mul_le_mul_of_nonneg_right hpg (by positivity : 0 ≤ K₄ * p * T' * (K₀ * Y₄ * q * (n * X')))
      have j₃ := mul_le_mul_of_nonneg_left e₃ (by positivity : 0 ≤ K₄ * K₀ * Y₄ * (S.L : ℝ) ^ 2 * (p * n) * q ^ 2)
      linarith only [j₀, j₁, j₂, j₃]
    linarith only [h₁, h₂, h₃, h₄]
  have f₄ : ϑ * ε + (ε + φ + j) * r ≤ 2 * ε + (φ + j) * r := by
    have h₁ : ϑ * ε ≤ ε := mul_le_of_le_one_left hε₀ (by linarith only [t₅, hϑ₀])
    have h₂ : ε * r ≤ ε := mul_le_of_le_one_right hε₀ hr₁
    linarith only [h₁, h₂]
  have f₅ := hrem.trans (mul_le_mul_of_nonneg_left f₄ hC₁.le)
  refine (norm_add_le _ _).trans ?_
  rw [← hε]
  have f₆ := mul_le_mul_of_nonneg_left f₃ hC₁.le
  have f₇ := mul_le_mul_of_nonneg_left f₁ (by positivity : 0 ≤ 1 + 2 * C₁)
  have g₁ : 0 ≤ (1 + 2 * C₁) * (S.L : ℝ) ^ 5 * (u + p * n) * q ^ 2 * T := by positivity
  have g₂ : 0 ≤ C₁ * K₄ * K₀ * (S.L : ℝ) ^ 2 * (p * n) * q ^ 2 * T := by positivity
  have g₃ : 0 ≤ C₁ * K₄ * K₀ * Y₄ * (S.L : ℝ) ^ 2 * (u + p * m) * q ^ 2 * T := by positivity
  linarith only [f₅, f₆, f₇, g₁, g₂, g₃]

end CoreLean.WilsonLoop

end

end
