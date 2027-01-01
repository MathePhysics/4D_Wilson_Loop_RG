module

public import CoreLean.WilsonLoop.Core.FlowDatum
public import CoreLean.WilsonLoop.Core.GaugeFieldCones
public import CoreLean.WilsonLoop.Core.LayerBondRegion
public import CoreLean.WilsonLoop.Core.ResponseModulus

/-!
# The form of one step of the collar flow

In the proof of `lem:collar-flow` the configuration at the parameter `s` moves by the form
`δ_s = 𝓡𝒜 + H₁𝔏(E + R_s)`, with the response `𝓡`, the lift `H₁` and the derivative `𝔏` of the constraint field at
the configuration, and with the remainder `R_s` of the datum.  Its value at a site is at most a constant times
`n_𝒜 + e_E`, with a constant which does not depend on the parameter, as long as the transformation and the form
of the configuration are small in the unit.

## Main definitions

* `CoreLean.WilsonLoop.LocalisedSetting.flowForm`: the form `δ_s`.

## Main statements

* `CoreLean.WilsonLoop.LocalisedSetting.exists_flowForm_bounds`: the first and the third condition of `eq:base`
  for `δ_s`.

## References

* Core `lem:collar-flow`, `eq:flow-remainder`, `eq:flow-equation`, the continuity argument.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Transports WalkLocal SFBounds SequenceOperators Lattices SequenceIndex SequenceAverages
  MultiscaleAverages PairConcrete BlockFormDirichlet BlockFormDirichlet.LayerBump RetainedGauge
  RetainedVariational RetainedUnit RetainedSmallField

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

/-- **The remainder of the datum at a bond of a layer** (Core, `eq:flow-remainder`), from the bounds of the forms
near the bond in the spacing of the sequence. -/
theorem exists_norm_flowRemainder_at_bond_le (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (h : ℕ) (hh : 1 ≤ h) :
    ∃ c₀ C : ℝ, 0 < c₀ ∧ 0 < C ∧ ∀ T : SeqDom, hS T = h → 4 * T.L ≤ T.R * T.L ^ T.mM →
      ∀ Ω : Set (Tor (ellT T.L T.mT)), T.IsWide Ω →
      ∀ Z : Set (Site (SequenceAverages.N0 T)), T.ef ⁻¹' Ω ⊆ Z →
      ∀ U : Config N (SequenceAverages.N0 T), LatticeKappa.IsGField G U →
      ∀ t : ℝ, 0 ≤ t → (T.L : ℝ) ^ 2 * t ≤ c₀ → RetainedBaseFieldBounds (S := T) hG Z U t →
      ∀ c ∈ retainedLayerBonds T Ω, ∀ A₁ A₂ A : Form1 N (SequenceAverages.N0 T),
      ∀ (θ : Site (SequenceAverages.N0 T) → (Matrix (Fin N) (Fin N) ℂ)ˣ)
        (E : LBond T → Matrix (Fin N) (Fin N) ℂ) (s : ℂ) (ℓ ε v u : ℝ),
      (∀ w, T.ef w ∈ Ω → dist (T.ef w) c.val.2.1 ≤ 2 * sp T.L T.k c.scale →
        ∀ ρ, T.ef (w + unit _ ρ) ∈ Ω →
          T.L * (vectorBlockSpacing T w * ‖A₁ ρ w‖) ≤ c₀ ∧ T.L * (vectorBlockSpacing T w * ‖A₂ ρ w‖) ≤ c₀ ∧
          T.L * (vectorBlockSpacing T w * ‖A ρ w‖) ≤ v ∧
          T.L * (vectorBlockSpacing T w * ‖A₁ ρ w - A₂ ρ w‖) ≤ u) →
      0 ≤ ℓ → ℓ ≤ 1 / 2 → 0 ≤ ε → ε ≤ 1 / 4 → 0 ≤ v → 0 ≤ u → ‖s‖ ≤ 1 →
      ‖(θ (bondStart c) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ ℓ → ‖E c‖ ≤ ε →
      ‖flowRemainder T (AverageHolo.moveC U (aC T • A₂)) (AverageHolo.moveC U (aC T • A₁)) θ A A E s c‖ ≤
        C * (ℓ * ε + (ℓ + ε + u) * v) := by
  obtain ⟨c₀, C, hc₀, hC, hbd⟩ := exists_norm_flowRemainder_le (N := N) G hGc h hh
  refine ⟨c₀, C, hc₀, hC, ?_⟩
  intro T hTh hRM Ω hΩ Z hΩZ U hU t ht htc hUb c hc A₁ A₂ A θ E s ℓ ε v u hA hℓ hℓ' hε hε' hv hu hs hθ hE
  have hL₃ := T.three_le_L
  have hL : (1 : ℝ) < T.L := by exact_mod_cast (by omega : 1 < T.L)
  have hck : c.scale ≤ T.k := c.property.1
  have hmul {w : Site (SequenceAverages.N0 T)} (hw : dist (T.ef w) c.val.2.1 ≤ 2 * sp T.L T.k c.scale)
      (X : Matrix (Fin N) (Fin N) ℂ) :
      sp T.L T.k c.scale * ‖X‖ ≤ T.L * (vectorBlockSpacing T w * ‖X‖) := by
    have h₁ := mul_le_mul_of_nonneg_right (LBond.ac_le_mul_spacing (c := c) (z := w) hRM hw) (norm_nonneg X)
    exact h₁.trans_eq (by ring)
  obtain ⟨Q, hQ⟩ : ∃ Q : Set (Site (SequenceAverages.N0 T)),
      Q = {w | T.ef w ∈ Ω ∧ dist (T.ef w) c.val.2.1 ≤ 2 * sp T.L T.k c.scale} := ⟨_, rfl⟩
  have hQm {w : Site (SequenceAverages.N0 T)} (hw : w ∈ Q) :
      T.ef w ∈ Ω ∧ dist (T.ef w) c.val.2.1 ≤ 2 * sp T.L T.k c.scale := by rw [hQ] at hw; exact hw
  refine hbd T hTh Q U hU c ?_ ?_ ?_ A₁ A₂ ?_ ?_ θ A E s ℓ ε v u hℓ hℓ' hε hε' hv hu hs hθ hE ?_ ?_
  · -- the plaquettes
    intro μ ν x h₁ h₂ h₃ h₄
    obtain ⟨i, hi⟩ : ∃ i, i = c.scale - 1 := ⟨_, rfl⟩
    have hmem {w : Site (SequenceAverages.N0 T)} (hw : w ∈ Q) : w ∈ T.ef ⁻¹' T.Ω i ∩ T.ef ⁻¹' Ω := by
      refine ⟨T.mem_toDomSeq_Ω.1 ((T.toDomSeq.mem_iff w i).2 ?_), (hQm hw).1⟩
      have j₁ := LBond.ac_le_mul_spacing (c := c) (z := w) hRM (hQm hw).2
      have j₂ : (T.L : ℝ) ^ c.scale ≤ (T.L : ℝ) ^ (T.toDomSeq.sc w + 1) := by
        refine le_of_mul_le_mul_right ?_ (a0_pos T)
        have j₃ : c.ac = (T.L : ℝ) ^ c.scale * a0 T := rfl
        rw [← j₃]
        exact j₁.trans_eq (by unfold vectorBlockSpacing; ring)
      have j₄ := (pow_le_pow_iff_right₀ hL).1 j₂
      omega
    have h₅ := hs_plaq_sub_one_le_of_baseFieldBounds (W := T.ef ⁻¹' Ω) hΩZ hUb (i := i) (by omega)
      (μ := μ) (ν := ν) (x := x) ⟨hmem h₁, hmem h₂, hmem h₃, hmem h₄⟩
    refine h₅.trans ?_
    have h₆ : (a0 T / sp T.L T.k i) ^ 2 = (((T.L : ℝ) ^ 2)⁻¹) ^ i := by
      have j₁ : sp T.L T.k i = (T.L : ℝ) ^ i * a0 T := rfl
      have j₂ := (a0_pos T).ne'
      have j₃ : a0 T / ((T.L : ℝ) ^ i * a0 T) = ((T.L : ℝ) ^ i)⁻¹ := by field_simp
      rw [j₁, j₃, inv_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm i 2]
    have h₇ : (((T.L : ℝ) ^ 2)⁻¹) ^ i ≤ (T.L : ℝ) ^ 2 * (((T.L : ℝ) ^ 2)⁻¹) ^ c.scale := by
      have j₁ : (((T.L : ℝ) ^ 2)⁻¹) ^ (i + 1) ≤ (((T.L : ℝ) ^ 2)⁻¹) ^ c.scale :=
        pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ hL.le)) (by omega)
      have j₂ := mul_le_mul_of_nonneg_left j₁ (by positivity : 0 ≤ (T.L : ℝ) ^ 2)
      refine le_trans (le_of_eq ?_) j₂
      have j₃ : (T.L : ℝ) ^ 2 * ((T.L : ℝ) ^ 2)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
      rw [pow_succ (((T.L : ℝ) ^ 2)⁻¹) i, mul_left_comm, j₃, mul_one]
    rw [h₆]
    have h₈ := mul_le_mul_of_nonneg_left h₇ ht
    have h₉ : 0 ≤ (((T.L : ℝ) ^ 2)⁻¹) ^ c.scale := by positivity
    have h₁₀ := mul_le_mul_of_nonneg_right htc h₉
    linarith only [h₈, h₁₀]
  · intro w hw
    rw [hQ]; exact LBond.mem_of_mem_blockN hΩ hRM hc (Or.inl hw)
  · intro w hw
    rw [hQ]; exact LBond.mem_of_mem_blockN hΩ hRM hc (Or.inr hw)
  · exact fun ρ w hw hw' ↦ (hmul (hQm hw).2 _).trans (hA w (hQm hw).1 (hQm hw).2 ρ (hQm hw').1).1
  · exact fun ρ w hw hw' ↦ (hmul (hQm hw).2 _).trans (hA w (hQm hw).1 (hQm hw).2 ρ (hQm hw').1).2.1
  · exact fun ρ w hw hw' ↦ (hmul (hQm hw).2 _).trans (hA w (hQm hw).1 (hQm hw).2 ρ (hQm hw').1).2.2.1
  · exact fun ρ w hw hw' ↦ (hmul (hQm hw).2 _).trans (hA w (hQm hw).1 (hQm hw).2 ρ (hQm hw').1).2.2.2

variable {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ}

omit [NeZero N] in
/-- The cut-off configuration of a base, on the lattice of the operators, as a move of the reference field by the
form in units of the lattice spacing. -/
theorem LocalisedSetting.cutConfig_cast_eq [NeZero R'] (𝔖 : LocalisedSetting he R he' R') {e₁ : ℕ}
    {he₁ : e₁ ≤ e'} {S₁ : SeqDom} (hS₁ : S₁ = (𝔖.D'.reblock e₁ he₁).toSeqDom)
    (hn : S.size = SequenceAverages.N0 S₁) (U : Config N S.size) (A : Form1 N S.size) :
    (𝔖.cutConfig U A).cast hn = AverageHolo.moveC (U.cast hn) (aC S₁ •
      Form1.cast hn (fun (μ : Fin 4) (z : Site S.size) ↦
        if z ∈ 𝔖.Y ∧ z + unit S.size μ ∈ 𝔖.Y then A μ z else 0)) := by
  have haC : aC S₁ = (S.spacing 0 : ℂ) := LocalisedSetting.aC_eq (𝔖 := 𝔖) hS₁
  funext μ z
  obtain ⟨z, rfl⟩ : ∃ z₀ : Site S.size, z₀.cast hn = z :=
    ⟨Site.cast hn.symm z, Site.cast_cast_symm _ _⟩
  change ((𝔖.cutConfig U A).cast hn) μ (z.cast hn) = expU (Complex.I • (aC S₁ • Form1.cast hn _ μ (z.cast hn))) *
    (U.cast hn) μ (z.cast hn)
  rw [Config.cast_apply_cast, Config.cast_apply_cast, Form1.cast_apply_cast, haC]
  unfold LocalisedSetting.cutConfig LocalisedSetting.cutForm
  split_ifs
  · rfl
  · simp only [smul_zero]

/-- **The data of `E` and of the remainder** (Core, `eq:flow-remainder`): for a base and a configuration near it, both
given by small forms, and a transformation near `1`, the derivative `𝔏(E + R)` of the constraint field at the base is
at most `K(n + m)(b/a)²e^{δd'(x, c₋)}/b(c)` at the retained bonds, if `a‖𝒜‖ ≤ n e^{δd'}` and `‖E‖ ≤ m e^{δd'}`. -/
theorem LocalisedSetting.exists_flowData_bounds (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (L : ℕ) (hL : 3 ≤ L) {CD δ : ℝ} (hCD : 0 ≤ CD) (hδ : 0 ≤ δ) :
    ∃ ϑ K : ℝ, 0 < ϑ ∧ 0 ≤ K ∧ ∀ {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ}
      [NeZero R] [NeZero R'] (𝔖 : LocalisedSetting he R he' R'), S.L = L → 4 * S.L ≤ R' * S.L ^ e' →
      3 * S.L ^ 2 ≤ R' * S.L ^ e' → 8 * Real.log S.L ≤ δ * (R * (S.L : ℝ) ^ e) →
      8 * Real.log S.L ≤ δ * (R' * (S.L : ℝ) ^ e') →
      ∀ {e₁ : ℕ} {he₁ : e₁ ≤ e'} {S₁ : SeqDom}, S₁ = (𝔖.D'.reblock e₁ he₁).toSeqDom →
      ∀ (hn : S.size = SequenceAverages.N0 S₁) {Ω : Set (Tor (ellT S₁.L S₁.mT))}, S₁.IsWide Ω →
      (∀ z : Site S.size, S₁.ef (z.cast hn) ∈ Ω ↔ z ∈ 𝔖.Y) →
      ∀ {t : ℝ}, 0 ≤ t → t ≤ ϑ → ∀ {U : Config N S.size}, LatticeKappa.IsGField G U →
      ∀ {Z : Set (Site (SequenceAverages.N0 S₁))}, S₁.ef ⁻¹' Ω ⊆ Z →
      RetainedBaseFieldBounds (S := S₁) hG Z (U.cast hn) t →
      ∀ {A A₂ H : Form1 N S.size} {θ : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
        {V : LBond S₁ → (Matrix (Fin N) (Fin N) ℂ)ˣ} {E : LBond S₁ → Matrix (Fin N) (Fin N) ℂ} {s : ℂ}, ‖s‖ ≤ 1 →
      (∀ z ∈ 𝔖.Y, ∀ μ, 𝔖.D.spacingAt z * ‖A μ z‖ ≤ ϑ) →
      (∀ z ∈ 𝔖.Y, ∀ μ, 𝔖.D.spacingAt z * ‖A μ z - A₂ μ z‖ ≤ ϑ) →
      (∀ c ∈ retainedLayerBonds S₁ Ω, ∀ z : Site S.size, z.cast hn = initialFine S₁ c →
        ‖(θ z : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ ϑ * (𝔖.D'.spacingAt z / 𝔖.D.spacingAt z) ∧
        ‖E c‖ ≤ ϑ ∧ (E c ≠ 0 → 𝔖.D.spacingAt z ≤ S.L * 𝔖.D'.spacingAt z)) →
      (∀ c ∈ retainedLayerBonds S₁ Ω, ∀ (d : LBond S₁ → Matrix (Fin N) (Fin N) ℂ) (m : ℝ), 0 ≤ m →
        (∀ b, criticalRegularConstraintUses S₁ c b → ‖d b‖ ≤ m) →
        ‖dataDeriv V d 0 c‖ ≤ CD * (c.ac⁻¹ * m)) →
      ∀ (x : Site S.size) (n m : ℝ), 0 ≤ n → 0 ≤ m →
      (∀ z ∈ 𝔖.Y, ∀ μ, 𝔖.D.spacingAt z * ‖H μ z‖ ≤ n * Real.exp (δ * 𝔖.D'.siteDist x z)) →
      (∀ c ∈ retainedLayerBonds S₁ Ω, ∀ z : Site S.size, z.cast hn = initialFine S₁ c →
        ‖E c‖ ≤ m * Real.exp (δ * 𝔖.D'.siteDist x z)) →
      ∀ c ∈ retainedLayerBonds S₁ Ω, ∀ z : Site S.size, z.cast hn = initialFine S₁ c →
        c.ac * ‖dataDeriv V (fun b ↦ E b + flowRemainder S₁ ((𝔖.cutConfig U A₂).cast hn) ((𝔖.cutConfig U A).cast hn)
            (fun z ↦ θ (z.cast hn.symm)) (H.cast hn) (H.cast hn) E s b) 0 c‖ ≤
          K * (n + m) * (𝔖.D'.spacingAt z / 𝔖.D.spacingAt z) ^ 2 * Real.exp (δ * 𝔖.D'.siteDist x z) := by
  obtain ⟨c₀, C, hc₀, hC, hrem⟩ := exists_norm_flowRemainder_at_bond_le (N := N) G hG hGc ((L - 1) / 2) (by omega)
  have hL₁ : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hL₀ : (0 : ℝ) < L := zero_lt_one.trans_le hL₁
  obtain ⟨K₁, hK₁⟩ : ∃ K₁ : ℝ, K₁ = (L : ℝ) ^ 3 * Real.exp (10 * δ * (L : ℝ) ^ 2) := ⟨_, rfl⟩
  have hK₁₀ : 0 ≤ K₁ := by rw [hK₁]; positivity
  obtain ⟨K₂, hK₂⟩ : ∃ K₂ : ℝ, K₂ = (L : ℝ) ^ 2 + C * ((L : ℝ) ^ 2 + (1 + L + K₁) * K₁) := ⟨_, rfl⟩
  have hK₂₀ : 0 ≤ K₂ := by rw [hK₂]; positivity
  obtain ⟨ϑ, hϑ⟩ : ∃ ϑ : ℝ, ϑ = min (1 / 4) (c₀ / (2 * (L : ℝ) ^ 2)) := ⟨_, rfl⟩
  have hϑ₀ : 0 < ϑ := by rw [hϑ]; positivity
  have hϑ₁ : ϑ ≤ 1 / 4 := hϑ ▸ min_le_left _ _
  have hϑ₂ : (L : ℝ) ^ 2 * (2 * ϑ) ≤ c₀ := by
    have h₁ : ϑ ≤ c₀ / (2 * (L : ℝ) ^ 2) := hϑ ▸ min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h₁
    linarith only [h₁]
  have hϑ₃ : (L : ℝ) * (2 * ϑ) ≤ c₀ :=
    (mul_le_mul_of_nonneg_right (le_self_pow₀ hL₁ two_ne_zero) (by positivity)).trans hϑ₂
  refine ⟨ϑ, CD * (K₂ * ((L : ℝ) ^ 4 * Real.exp (12 * δ * (L : ℝ) ^ 2))), hϑ₀, by positivity, ?_⟩
  intro S e e' he he' R R' _ _ 𝔖 hSL hRM hRM₂ hlog hlog' e₁ he₁ S₁ hS₁ hn Ω hwide hΩ t ht htϑ U hU Z hΩZ hUb
    A A₂ H θ V E s hs hA hA₂ hθE hdL x n m hn₀ hm₀ hH hEm c hc z hz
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
  have hback : ∀ w : Site (SequenceAverages.N0 S₁), ∃ v : Site S.size, v.cast hn = w := fun w ↦
    ⟨Site.cast hn.symm w, Site.cast_cast_symm _ _⟩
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
  -- the value of `E + R` at a retained bond
  have hval : ∀ b ∈ retainedLayerBonds S₁ Ω, ∀ v : Site S.size, v.cast hn = initialFine S₁ b →
      ‖E b + flowRemainder S₁ ((𝔖.cutConfig U A₂).cast hn) ((𝔖.cutConfig U A).cast hn)
        (fun z ↦ θ (z.cast hn.symm)) (H.cast hn) (H.cast hn) E s b‖ ≤
      K₂ * (n + m) * ((𝔖.D'.spacingAt v / 𝔖.D.spacingAt v) ^ 2 * Real.exp (δ * 𝔖.D'.siteDist x v)) := by
    intro b hb v hv
    obtain ⟨hθb, hEb, hE0⟩ := hθE b hb v hv
    have hEb' := hEm b hb v hv
    obtain ⟨q, hq⟩ : ∃ q : ℝ, q = 𝔖.D'.spacingAt v / 𝔖.D.spacingAt v := ⟨_, rfl⟩
    obtain ⟨X, hX⟩ : ∃ X : ℝ, X = Real.exp (δ * 𝔖.D'.siteDist x v) := ⟨_, rfl⟩
    have hX₀ : 0 < X := by rw [hX]; exact Real.exp_pos _
    have hq₀ : 0 < q := hq ▸ (hratio v).1
    have hq₁ : q ≤ 1 := hq ▸ (hratio v).2
    rw [← hq] at hθb
    rw [← hX] at hEb'
    -- the forms near the bond
    have hform : ∀ w : Site S.size, dist (S₁.ef (w.cast hn)) b.val.2.1 ≤ 2 * sp S₁.L S₁.k b.scale →
        ∀ (Y : Matrix (Fin N) (Fin N) ℂ) (r : ℝ), 0 ≤ r → 𝔖.D.spacingAt w * ‖Y‖ ≤ r →
          S.L * (𝔖.D'.spacingAt w * ‖Y‖) ≤
            (S.L : ℝ) ^ 3 * Real.exp (2 * δ * (S.L : ℝ) ^ 2) * q * r := by
      intro w hw Y r hr hY
      have h₁ := 𝔖.spacing_ratio_le hδ hlog hlog' v w
      rw [← hq] at h₁
      have h₂ : Real.exp (δ / 4 * 𝔖.D'.siteDist v w) ≤ Real.exp (2 * δ * (S.L : ℝ) ^ 2) := by
        refine Real.exp_le_exp.2 ?_
        have h₃ := mul_le_mul_of_nonneg_left (hnear hv hw) (by positivity : 0 ≤ δ / 4)
        linarith only [h₃]
      have haw := 𝔖.D.spacingAt_pos w
      calc S.L * (𝔖.D'.spacingAt w * ‖Y‖)
          = S.L * (𝔖.D'.spacingAt w / 𝔖.D.spacingAt w * (𝔖.D.spacingAt w * ‖Y‖)) := by field_simp
        _ ≤ S.L * ((S.L : ℝ) ^ 2 * Real.exp (2 * δ * (S.L : ℝ) ^ 2) * q * r) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul (h₁.trans ?_) hY (by positivity) (by positivity)) hL₀.le
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₂ (by positivity)) hq₀.le
        _ = _ := by ring
    have hform₀ : ∀ w : Site S.size, ∀ (Y : Matrix (Fin N) (Fin N) ℂ) (r : ℝ), 𝔖.D.spacingAt w * ‖Y‖ ≤ r →
        S.L * (𝔖.D'.spacingAt w * ‖Y‖) ≤ S.L * r := fun w Y r hY ↦
      mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_right (𝔖.spacingAt_le w) (norm_nonneg Y)).trans hY) hL₀.le
    have hK₁' : (S.L : ℝ) ^ 3 * Real.exp (2 * δ * (S.L : ℝ) ^ 2) ≤ K₁ := by
      rw [hK₁]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
      linarith only [(by positivity : 0 ≤ δ * (S.L : ℝ) ^ 2)]
    obtain ⟨p, hp⟩ : ∃ p : Form1 N S.size → Form1 N S.size, p = fun F μ z ↦
      if z ∈ 𝔖.Y ∧ z + unit S.size μ ∈ 𝔖.Y then F μ z else 0 := ⟨_, rfl⟩
    have hcfg (F : Form1 N S.size) : (𝔖.cutConfig U F).cast hn =
        AverageHolo.moveC (U.cast hn) (aC S₁ • (p F).cast hn) := by
      rw [hp]; exact 𝔖.cutConfig_cast_eq hS₁ hn U F
    have hR : ‖flowRemainder S₁ ((𝔖.cutConfig U A₂).cast hn) ((𝔖.cutConfig U A).cast hn)
        (fun z ↦ θ (z.cast hn.symm)) (H.cast hn) (H.cast hn) E s b‖ ≤
        C * (ϑ * q * ‖E b‖ + (ϑ * q + ‖E b‖ + K₁ * q * ϑ) * (K₁ * q * (n * X))) := by
      rw [hcfg A₂, hcfg A]
      refine hrem S₁ hSh hRM' Ω hwide Z hΩZ (U.cast hn) ((LatticeKappa.isGField_cast hn).2 hU) t ht ?_ hUb b hb
        ((p A).cast hn) ((p A₂).cast hn) (H.cast hn) (fun z ↦ θ (z.cast hn.symm)) E s (ϑ * q) ‖E b‖
        (K₁ * q * (n * X)) (K₁ * q * ϑ) ?_ (by positivity) ?_ (norm_nonneg _) (hEb.trans hϑ₁) (by positivity)
        (by positivity) hs ?_ le_rfl
      · rw [hL₁']
        have h₁ := mul_le_mul_of_nonneg_left htϑ (by positivity : 0 ≤ (S.L : ℝ) ^ 2)
        linarith only [h₁, hϑ₂, (by positivity : 0 ≤ (S.L : ℝ) ^ 2 * ϑ)]
      · intro w hwΩ hw ρ hwρ
        obtain ⟨w, rfl⟩ := hback w
        have hwY : w ∈ 𝔖.Y := (hΩ w).1 hwΩ
        have hwY' : w + unit S.size ρ ∈ 𝔖.Y := by
          refine (hΩ _).1 ?_
          rw [Site.cast_add_unit]; exact hwρ
        have hpF (F : Form1 N S.size) : p F ρ w = F ρ w := by rw [hp]; exact ite_eq_left ⟨hwY, hwY'⟩
        rw [Form1.cast_apply_cast, Form1.cast_apply_cast, Form1.cast_apply_cast, hpF, hpF, hspac, hL₁']
        refine ⟨(hform₀ w _ _ (hA w hwY ρ)).trans ?_, (hform₀ w _ (2 * ϑ) ?_).trans hϑ₃, ?_, ?_⟩
        · linarith only [hϑ₃, (by positivity : 0 ≤ (S.L : ℝ) * ϑ)]
        · have h₁ : ‖A₂ ρ w‖ ≤ ‖A ρ w‖ + ‖A ρ w - A₂ ρ w‖ := by
            have h₂ := norm_sub_le (A ρ w) (A ρ w - A₂ ρ w)
            rwa [sub_sub_cancel] at h₂
          have h₂ := mul_le_mul_of_nonneg_left h₁ (𝔖.D.spacingAt_pos w).le
          linarith only [h₂, hA w hwY ρ, hA₂ w hwY ρ]
        · have h₁ : 𝔖.D.spacingAt w * ‖H ρ w‖ ≤ n * (X * Real.exp (8 * δ * (S.L : ℝ) ^ 2)) := by
            refine (hH w hwY ρ).trans (mul_le_mul_of_nonneg_left ?_ hn₀)
            rw [hX, ← Real.exp_add]
            refine Real.exp_le_exp.2 ?_
            have h₂ := S₁.dF_triangle (x.cast hn) (v.cast hn) (w.cast hn)
            rw [hdF, hdF, hdF] at h₂
            have h₃ := mul_le_mul_of_nonneg_left (h₂.trans (add_le_add le_rfl (hnear hv hw))) hδ
            linarith only [h₃]
          refine (hform w hw _ _ (by positivity) h₁).trans_eq ?_
          have h₂ : Real.exp (10 * δ * (S.L : ℝ) ^ 2) =
              Real.exp (2 * δ * (S.L : ℝ) ^ 2) * Real.exp (8 * δ * (S.L : ℝ) ^ 2) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [hK₁, h₂]; ring
        · refine (hform w hw _ _ hϑ₀.le (hA₂ w hwY ρ)).trans ?_
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK₁' hq₀.le) hϑ₀.le
      · have h₁ : ϑ * q ≤ ϑ := mul_le_of_le_one_right hϑ₀.le hq₁
        linarith only [h₁, hϑ₁]
      · have h₁ : Site.cast hn.symm (bondStart b) = v := by
          change Site.cast hn.symm (initialFine S₁ b) = v
          rw [← hv, Site.cast_cast, Site.cast_rfl]
        rw [h₁]; exact hθb
    -- the size of `E`
    obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = ‖E b‖ := ⟨_, rfl⟩
    have hε₀ : 0 ≤ ε := by rw [hε]; exact norm_nonneg _
    rw [← hε] at hEb hEb' hR
    have hEcase : ε ≤ (S.L : ℝ) ^ 2 * q ^ 2 * (m * X) ∧ ε ≤ S.L * q := by
      by_cases hE : E b = 0
      · have h₁ : ε = 0 := by rw [hε, hE, norm_zero]
        rw [h₁]; exact ⟨by positivity, by positivity⟩
      · have h₁ : 1 ≤ S.L * q := by
          have h₂ := hE0 hE
          rw [hq, ← mul_div_assoc, le_div_iff₀ (𝔖.D.spacingAt_pos v), one_mul]; exact h₂
        have h₂ : 1 ≤ (S.L : ℝ) ^ 2 * q ^ 2 := by rw [← mul_pow]; exact one_le_pow₀ h₁
        exact ⟨hEb'.trans (le_mul_of_one_le_left (by positivity) h₂),
          by linarith only [hEb, hϑ₁, h₁]⟩
    have hϑq : ϑ * q ≤ q := mul_le_of_le_one_left hq₀.le (by linarith only [hϑ₁])
    have h₁ : ϑ * q * ε ≤ (S.L : ℝ) ^ 2 * q ^ 2 * (m * X) :=
      (mul_le_of_le_one_left hε₀ (hϑq.trans hq₁)).trans hEcase.1
    have h₂ : ϑ * q + ε + K₁ * q * ϑ ≤ (1 + S.L + K₁) * q := by
      have h₃ : K₁ * q * ϑ ≤ K₁ * q := mul_le_of_le_one_right (by positivity) (by linarith only [hϑ₁])
      linarith only [hϑq, hEcase.2, h₃]
    have h₃ : (ϑ * q + ε + K₁ * q * ϑ) * (K₁ * q * (n * X)) ≤
        (1 + S.L + K₁) * q * (K₁ * q * (n * X)) := mul_le_mul_of_nonneg_right h₂ (by positivity)
    have h₄ := hR.trans (mul_le_mul_of_nonneg_left (add_le_add h₁ h₃) hC.le)
    refine (norm_add_le _ _).trans ?_
    rw [← hε, ← hq, ← hX]
    refine (add_le_add hEcase.1 h₄).trans ?_
    have h₅ : 0 ≤ (S.L : ℝ) ^ 2 * (n * (q ^ 2 * X)) := by positivity
    have h₆ : 0 ≤ C * (S.L : ℝ) ^ 2 * (n * (q ^ 2 * X)) := by positivity
    have h₇ : 0 ≤ C * ((1 + S.L + K₁) * K₁) * (m * (q ^ 2 * X)) := by positivity
    rw [hK₂]
    linarith only [h₅, h₆, h₇]
  -- the derivative of the constraint field
  have hac := c.ac_pos
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = 𝔖.D'.spacingAt z / 𝔖.D.spacingAt z := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = Real.exp (δ * 𝔖.D'.siteDist x z) := ⟨_, rfl⟩
  have hX₀ : 0 < X := by rw [hX]; exact Real.exp_pos _
  have h₁ := hdL c hc (fun b ↦ E b + flowRemainder S₁ ((𝔖.cutConfig U A₂).cast hn) ((𝔖.cutConfig U A).cast hn)
      (fun z ↦ θ (z.cast hn.symm)) (H.cast hn) (H.cast hn) E s b)
    (K₂ * (n + m) * ((S.L : ℝ) ^ 4 * Real.exp (12 * δ * (S.L : ℝ) ^ 2) * (q ^ 2 * X))) (by positivity) fun b hb ↦ by
      have hb' : b ∈ retainedLayerBonds S₁ Ω :=
        retained_support_constraint_reads_inside (S := S₁) Ω hwide (by omega) c b hc hb
      obtain ⟨v, hv⟩ := hback (initialFine S₁ b)
      refine (hval b hb' v hv).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      have j₁ : 𝔖.D'.siteDist z v ≤ 8 * (S.L : ℝ) ^ 2 := hnear hz (by
        rw [hv, ef_initialFine]; exact (critical_regular_constraint_use_distance S₁ c b hb).1)
      have j₂ := 𝔖.sq_spacing_ratio_le hδ hlog hlog' z v
      rw [← hq] at j₂
      have j₃ : Real.exp (δ / 2 * 𝔖.D'.siteDist z v) ≤ Real.exp (4 * δ * (S.L : ℝ) ^ 2) := by
        refine Real.exp_le_exp.2 ?_
        have j₄ := mul_le_mul_of_nonneg_left j₁ (by positivity : 0 ≤ δ / 2)
        linarith only [j₄]
      have j₅ : Real.exp (δ * 𝔖.D'.siteDist x v) ≤ X * Real.exp (8 * δ * (S.L : ℝ) ^ 2) := by
        rw [hX, ← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have j₆ := S₁.dF_triangle (x.cast hn) (z.cast hn) (v.cast hn)
        rw [hdF, hdF, hdF] at j₆
        have j₇ := mul_le_mul_of_nonneg_left (j₆.trans (add_le_add le_rfl j₁)) hδ
        linarith only [j₇]
      have j₈ : Real.exp (12 * δ * (S.L : ℝ) ^ 2) =
          Real.exp (4 * δ * (S.L : ℝ) ^ 2) * Real.exp (8 * δ * (S.L : ℝ) ^ 2) := by
        rw [← Real.exp_add]; congr 1; ring
      refine (mul_le_mul (j₂.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left j₃ (by positivity))
        (sq_nonneg q))) j₅ (Real.exp_pos _).le (by positivity)).trans_eq ?_
      rw [j₈]; ring
  have h₂ := mul_le_mul_of_nonneg_left h₁ hac.le
  refine h₂.trans_eq ?_
  rw [← hq, ← hX]
  have h₃ : c.ac * (CD * (c.ac⁻¹ * (K₂ * (n + m) *
      ((S.L : ℝ) ^ 4 * Real.exp (12 * δ * (S.L : ℝ) ^ 2) * (q ^ 2 * X))))) =
      (c.ac * c.ac⁻¹) * (CD * (K₂ * (n + m) *
        ((S.L : ℝ) ^ 4 * Real.exp (12 * δ * (S.L : ℝ) ^ 2) * (q ^ 2 * X)))) := by ring
  rw [h₃, mul_inv_cancel₀ hac.ne']
  ring

/-- **The form `δ = 𝓡𝒜 + H₁𝔏(E + R)` of a step of the flow** (Core, `eq:flow-equation`), at the base with the form
`A` and the configuration `W`, with the remainder `R` of the datum for the configuration with the form `A₂`, the
transformation `θ` and the parameter `s`.  The derivative `𝔏` is taken at data `V`, which are the averages of `W` on
the bonds in `Y'` and regular data of the group elsewhere. -/
def LocalisedSetting.flowForm [NeZero R'] (𝔖 : LocalisedSetting he R he' R') (hG : G.LieInput) {e₁ : ℕ}
    (he₁ : e₁ ≤ e') (U : Config N S.size) (A A₂ : Form1 N S.size) (W : Config N S.size) (H : Form1 N S.size)
    (V : LBond (𝔖.D'.reblock e₁ he₁).toSeqDom → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (θ : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (E : LBond (𝔖.D'.reblock e₁ he₁).toSeqDom → Matrix (Fin N) (Fin N) ℂ) (s : ℂ) : Form1 N S.size :=
  𝔖.response hG he₁ U A W H + 𝔖.lift hG he₁ U A W fun c ↦
    dataDeriv V (fun b ↦ E b + flowRemainder (𝔖.D'.reblock e₁ he₁).toSeqDom
        ((𝔖.cutConfig U A₂).cast (𝔖.D'.reblock e₁ he₁).size_eq_N0)
        ((𝔖.cutConfig U A).cast (𝔖.D'.reblock e₁ he₁).size_eq_N0)
        (fun z ↦ θ (z.cast (𝔖.D'.reblock e₁ he₁).size_eq_N0.symm))
        (H.cast (𝔖.D'.reblock e₁ he₁).size_eq_N0) (H.cast (𝔖.D'.reblock e₁ he₁).size_eq_N0) E s b) 0 c

/-- **The bounds of the form of a step** (Core, `lem:collar-flow`, the continuity argument:
`N(δ_s; x) ≤ C₀n̄(x)` and the display for the first differences of `δ_s`).  For the constants `C` of the operators
there is a rate `δ₀ > 0`, and for every rate `δ ≤ δ₀` and every bound `CD` of the derivative `𝔏` there are numbers `ϱ`,
`ϑ > 0` and `C₀` with the following property.  Let the block size be at least `ϱ`, let `U` be a reference field and
`W` a base with the form `A`, with constants at most `ϑ`, let the forms `A` and `A₂` differ by at most `ϑ` in the
unit, and let `θ` be within `ϑb/a` of `1` and `‖E‖ ≤ ϑ` at the bonds of the layers, with `E = 0` where `a > Lb`.
Then the form `δ` satisfies the first and the third condition of `eq:base` at every site `x` of `Y'` with the constant
`C₀(n_𝒜(x) + m)`, for every bound `‖E(c)‖ ≤ m e^{δd'(x, c₋)}`. -/
theorem LocalisedSetting.exists_flowForm_bounds [CompactSpace G.carrier] [ConnectedSpace G.carrier]
    (hG : G.LieInput) {L : ℕ} (hL : 3 ≤ L) (C : BaseConstants N L) {βd : ℝ} (hβ : 0 < βd) (hβ₁ : βd < 1) :
    ∃ δ₀ > 0, ∀ δ, 0 < δ → δ ≤ δ₀ → ∀ {CD : ℝ}, 0 ≤ CD → ∃ ϱ ϑ C₀ : ℝ, 0 < ϑ ∧ 0 ≤ C₀ ∧
      ∀ {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ} [NeZero R] [NeZero R']
        (𝔖 : LocalisedSetting he R he' R'), S.L = L → e' ≤ e → 27 ≤ R → 27 ≤ R' → ϱ ≤ (S.L : ℝ) ^ e' →
        ∀ (he₁ : C.P.size.m₁ ≤ e') {M₁ n₀ : ℕ} {g : CubeGrid S.size} {Y₀ : Finset (Site S.size)}, n₀ ≤ S.k →
        𝔖.IsRefinement M₁ n₀ g Y₀ → 𝔖.D'.HasCollar 𝔖.Y →
        (𝔖.D'.reblock C.P.size.m₁ he₁).toSeqDom.IsWide (S.toTorus 𝔖.Y) →
        ∀ {t τ : ℝ}, 0 ≤ t → t ≤ ϑ → 0 ≤ τ → τ ≤ ϑ →
        ∀ {U : SupportField G 𝔖.X}, IsReferenceField 𝔖 hG t U →
        ∀ {A : Form1 N S.size} {W : Config N S.size}, IsBaseRep 𝔖 hG βd τ (U.extend 1).toConfig A W →
        HasBaseOperators hG C (𝔖.D'.reblock C.P.size.m₁ he₁).toSeqDom (S.toTorus 𝔖.Y)
          ((U.extend 1).toConfig.cast (𝔖.D'.reblock C.P.size.m₁ he₁).size_eq_N0)
          ((𝔖.cutForm A).cast (𝔖.D'.reblock C.P.size.m₁ he₁).size_eq_N0)
          ((𝔖.cutCurrent hG W).cast (𝔖.D'.reblock C.P.size.m₁ he₁).size_eq_N0) (3 * τ) ((1 + βd) / 2) τ →
        ∀ {A₂ H : Form1 N S.size} {θ : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
          {V : LBond (𝔖.D'.reblock C.P.size.m₁ he₁).toSeqDom → (Matrix (Fin N) (Fin N) ℂ)ˣ}
          {E : LBond (𝔖.D'.reblock C.P.size.m₁ he₁).toSeqDom → Matrix (Fin N) (Fin N) ℂ} {s : ℂ}, ‖s‖ ≤ 1 →
        (∀ b ∈ bondsIn 𝔖.X, H b.1 b.2 ∈ G.lieC) →
        (∀ z ∈ 𝔖.Y, ∀ μ, 𝔖.D.spacingAt z * ‖A μ z - A₂ μ z‖ ≤ ϑ) →
        (∀ c ∈ retainedLayerBonds (𝔖.D'.reblock C.P.size.m₁ he₁).toSeqDom (S.toTorus 𝔖.Y), ∀ z : Site S.size,
          z.cast (𝔖.D'.reblock C.P.size.m₁ he₁).size_eq_N0 =
              initialFine (𝔖.D'.reblock C.P.size.m₁ he₁).toSeqDom c →
            ‖(θ z : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ ϑ * (𝔖.D'.spacingAt z / 𝔖.D.spacingAt z) ∧
            ‖E c‖ ≤ ϑ ∧ (E c ≠ 0 → 𝔖.D.spacingAt z ≤ S.L * 𝔖.D'.spacingAt z)) →
        (∀ c ∈ retainedLayerBonds (𝔖.D'.reblock C.P.size.m₁ he₁).toSeqDom (S.toTorus 𝔖.Y),
          ∀ (d : LBond (𝔖.D'.reblock C.P.size.m₁ he₁).toSeqDom → Matrix (Fin N) (Fin N) ℂ) (m : ℝ), 0 ≤ m →
          (∀ b, criticalRegularConstraintUses (𝔖.D'.reblock C.P.size.m₁ he₁).toSeqDom c b → ‖d b‖ ≤ m) →
          ‖dataDeriv V d 0 c‖ ≤ CD * (c.ac⁻¹ * m)) →
        ∀ x ∈ 𝔖.Y, ∀ m : ℝ, 0 ≤ m →
        (∀ c ∈ retainedLayerBonds (𝔖.D'.reblock C.P.size.m₁ he₁).toSeqDom (S.toTorus 𝔖.Y), ∀ z : Site S.size,
          z.cast (𝔖.D'.reblock C.P.size.m₁ he₁).size_eq_N0 =
              initialFine (𝔖.D'.reblock C.P.size.m₁ he₁).toSeqDom c →
            ‖E c‖ ≤ m * Real.exp (δ * 𝔖.D'.siteDist x z)) →
        𝔖.IsFormBoundAt βd (U.extend 1).toConfig
          (𝔖.flowForm hG he₁ (U.extend 1).toConfig A A₂ W H V θ E s) x x
          (C₀ * (𝔖.weightedUnitNorm δ (U.extend 1).toConfig H x + m)) := by
  obtain ⟨δ₁, hδ₁, hresp⟩ := LocalisedSetting.exists_response_bounds (N := N) hG C hβ hβ₁
  have hθ := C.θ_pos
  refine ⟨min δ₁ (C.θ / 4), by positivity, fun δ hδ hδ' CD hCD ↦ ?_⟩
  have hδθ : δ ≤ C.θ / 4 := hδ'.trans (min_le_right _ _)
  obtain ⟨ϱ₁, ϑ₁, CR, hϑ₁, hCR, hresp⟩ := hresp δ hδ (hδ'.trans (min_le_left _ _))
  obtain ⟨ϱ₂, ϑ₂, CH, hϑ₂, hCH, hlift⟩ := LocalisedSetting.exists_lift_bounds (N := N) C hG hβ hβ₁ δ hδ hδθ
  obtain ⟨ϑ₃, K, hϑ₃, hK, hdata⟩ :=
    LocalisedSetting.exists_flowData_bounds (N := N) G hG G.isClosed_mats L hL (CD := CD) hCD hδ.le
  have hL₁ : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hL₀ : (0 : ℝ) < L := zero_lt_one.trans_le hL₁
  have hBd : 0 ≤ C.Bd := zero_le_one.trans C.one_le_Bd
  obtain ⟨Km, hKm⟩ : ∃ Km : ℝ, Km = responseModulusConstant C δ := ⟨_, rfl⟩
  have hKm₀ : 0 ≤ Km := by rw [hKm]; unfold responseModulusConstant; positivity
  refine ⟨max (max ϱ₁ ϱ₂) (L ^ 2 + 8 * |Real.log L| / δ),
    min (min ϑ₁ ϑ₂) (min ϑ₃ (1 / (32 * (1 + (L : ℝ)) ^ 2))), CR + Km + CH * K, by positivity, by positivity, ?_⟩
  intro S e e' he he' R R' _ _ 𝔖 hSL hee' hR hR' hϱ he₁ M₁ n₀ g Y₀ hn₀ hr hcol hwide t τ ht htϑ hτ hτϑ U hU A W hW hop
    A₂ H θ V E s hs hHm hA₂ hθE hdL x hx m hm hEm
  subst hSL
  have hϱ₁ := ((le_max_left _ _).trans (le_max_left _ _)).trans hϱ
  have hϱ₂ := ((le_max_right _ _).trans (le_max_left _ _)).trans hϱ
  have hϱ₃ := (le_max_right _ _).trans hϱ
  have hle₁ := (min_le_left (min ϑ₁ ϑ₂) (min ϑ₃ (1 / (32 * (1 + (S.L : ℝ)) ^ 2)))).trans (min_le_left _ _)
  have hle₂ := (min_le_left (min ϑ₁ ϑ₂) (min ϑ₃ (1 / (32 * (1 + (S.L : ℝ)) ^ 2)))).trans (min_le_right _ _)
  have hle₃ := (min_le_right (min ϑ₁ ϑ₂) (min ϑ₃ (1 / (32 * (1 + (S.L : ℝ)) ^ 2)))).trans (min_le_left _ _)
  have hle₄ := (min_le_right (min ϑ₁ ϑ₂) (min ϑ₃ (1 / (32 * (1 + (S.L : ℝ)) ^ 2)))).trans (min_le_right _ _)
  -- the block sizes
  have hlogn : 0 ≤ 8 * |Real.log S.L| / δ := by positivity
  have hLe₂ : S.L ^ 2 ≤ S.L ^ e' := by
    have h₁ : (S.L : ℝ) ^ 2 ≤ (S.L : ℝ) ^ e' := by linarith only [hϱ₃, hlogn]
    exact_mod_cast h₁
  have hLe' : S.L ≤ S.L ^ e' := (Nat.le_self_pow two_ne_zero S.L).trans hLe₂
  have hRM' : 10 * S.L ≤ R' * S.L ^ e' := Nat.mul_le_mul (by omega) hLe'
  have hlogδ : 8 * Real.log S.L ≤ δ * (S.L : ℝ) ^ e' := by
    have h₁ : 8 * |Real.log S.L| / δ ≤ (S.L : ℝ) ^ e' := by
      linarith only [hϱ₃, (by positivity : 0 ≤ (S.L : ℝ) ^ 2)]
    rw [div_le_iff₀ hδ] at h₁
    linarith only [h₁, le_abs_self (Real.log S.L)]
  have hlog' : 8 * Real.log S.L ≤ δ * (R' * (S.L : ℝ) ^ e') := by
    refine hlogδ.trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) ?_) hδ.le)
    exact_mod_cast (by omega : 1 ≤ R')
  have hlog : 8 * Real.log S.L ≤ δ * (R * (S.L : ℝ) ^ e) := by
    refine hlogδ.trans (mul_le_mul_of_nonneg_left ?_ hδ.le)
    exact (pow_le_pow_right₀ hL₁ hee').trans
      (le_mul_of_one_le_left (by positivity) (by exact_mod_cast (by omega : 1 ≤ R)))
  have hτL : (S.L : ℝ) ^ 2 * τ ≤ 1 / 32 := by
    have h₁ : (S.L : ℝ) ^ 2 ≤ (1 + (S.L : ℝ)) ^ 2 := by gcongr; linarith only
    have h₂ := hτϑ.trans hle₄
    calc (S.L : ℝ) ^ 2 * τ ≤ (1 + (S.L : ℝ)) ^ 2 * (1 / (32 * (1 + (S.L : ℝ)) ^ 2)) := by gcongr
      _ = 1 / 32 := by field_simp
  have hGF := (U.extend 1).isGField_toConfig
  have hΩ (z : Site S.size) : (𝔖.D'.reblock C.P.size.m₁ he₁).toSeqDom.ef
      (z.cast (𝔖.D'.reblock C.P.size.m₁ he₁).size_eq_N0) ∈ S.toTorus 𝔖.Y ↔ z ∈ 𝔖.Y :=
    DomainSeq.ef_cast_mem_toTorus_iff _
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = 𝔖.weightedUnitNorm δ (U.extend 1).toConfig H x := ⟨_, rfl⟩
  have hn₁ : 0 ≤ n := by rw [hn]; exact LocalisedSetting.weightedUnitNorm_nonneg
  have hHn : ∀ z ∈ 𝔖.Y, ∀ μ, 𝔖.D.spacingAt z * ‖H μ z‖ ≤ n * Real.exp (δ * 𝔖.D'.siteDist x z) := fun z hz μ ↦ by
    have k₁ := (LocalisedSetting.weightedUnitNorm_le_iff hn₁).1 hn.symm.le z (𝔖.Y_subset_plusSites hz)
    have k₂ := mul_le_mul_of_nonneg_left k₁ (Real.exp_pos (δ * 𝔖.D'.siteDist x z)).le
    rw [← mul_assoc, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, one_mul] at k₂
    exact (mul_norm_le_unitNorm (𝔖.D.spacingAt_pos z).le μ).trans (k₂.trans_eq (mul_comm _ _))
  -- the response
  have r₁ := (hresp 𝔖 rfl hee' hR hR' hϱ₁ he₁ hn₀ hr hcol ht (htϑ.trans hle₁) hτ (hτϑ.trans hle₁) hU hW hop H hHm
    x hx).1
  have r₂ := LocalisedSetting.response_modulus_le (C := C) (c := H)
    (res := 𝔖.response hG he₁ (U.extend 1).toConfig A W H) rfl rfl
    (𝔖.D'.reblock C.P.size.m₁ he₁).size_eq_N0 hop (by linarith only [hβ]) (by linarith only [hβ₁]) hΩ
    (𝔖.moveC_truncD_eq he₁ (U.extend 1).toConfig A) rfl (by
      unfold LocalisedSetting.response
      rw [𝔖.moveC_cast_cutForm]) hRM' hcol hδ.le hδθ hlog hlog' hτ hτL hGF hW hx
  -- the lift
  have l₀ := hdata 𝔖 rfl (by omega) ((Nat.mul_le_mul (by omega) hLe₂ : 3 * S.L ^ 2 ≤ R' * S.L ^ e')) hlog hlog'
    (he₁ := he₁) rfl (𝔖.D'.reblock C.P.size.m₁ he₁).size_eq_N0 hwide hΩ ht (htϑ.trans hle₃) hGF
    (Z := Site.cast (𝔖.D'.reblock C.P.size.m₁ he₁).size_eq_N0 '' (𝔖.X : Set (Site S.size)))
    (fun w hw ↦ by
      obtain ⟨z, rfl⟩ : ∃ z : Site S.size, z.cast (𝔖.D'.reblock C.P.size.m₁ he₁).size_eq_N0 = w :=
        ⟨Site.cast (𝔖.D'.reblock C.P.size.m₁ he₁).size_eq_N0.symm w, Site.cast_cast_symm _ _⟩
      exact ⟨z, 𝔖.Y_subset_X ((hΩ z).1 hw), rfl⟩)
    (hU.retainedBaseFieldBounds ht he₁) (A := A) (A₂ := A₂) (H := H) (θ := θ) (V := V) (E := E) (s := s) hs
    (fun z hz μ ↦ ((mul_norm_le_unitNorm (𝔖.D.spacingAt_pos z).le μ).trans (hW.unitNorm_le z hz)).trans
      (hτϑ.trans hle₃))
    (fun z hz μ ↦ (hA₂ z hz μ).trans hle₃)
    (fun c hc z hz ↦ ⟨(hθE c hc z hz).1.trans (mul_le_mul_of_nonneg_right hle₃
      (div_nonneg (𝔖.D'.spacingAt_pos z).le (𝔖.D.spacingAt_pos z).le)),
      (hθE c hc z hz).2.1.trans hle₃, (hθE c hc z hz).2.2⟩)
    hdL x n m hn₁ hm hHn hEm
  obtain ⟨l₁, l₂⟩ := hlift 𝔖 rfl hee' hR' hϱ₂ he₁ hcol hτ (hτϑ.trans hle₂) hGF hW hop _ x hx (K * (n + m))
    (by positivity) l₀
  rw [← hn] at r₁ r₂ ⊢
  rw [← hKm] at r₂
  have ha := 𝔖.D.spacingAt_pos x
  have hb := 𝔖.D'.spacingAt_pos x
  have hba := 𝔖.spacingAt_le x
  have hKn : 0 ≤ Km * n := by positivity
  have hKm' : 0 ≤ Km * m := by positivity
  have hCRm : 0 ≤ CR * m := by positivity
  have hCRn : 0 ≤ CR * n := by positivity
  -- the sum of the two
  have hsum (Q F : Form1 N S.size)
      (q₁ : unitNorm (U.extend 1).toConfig Q (𝔖.D.spacingAt x) x ≤ CR * n)
      (q₂ : ∀ z ∈ 𝔖.X, ∀ γ, IsShortest x z γ → d1 x z ≤ S.L ^ 𝔖.D'.toDomSeq.sc x →
        𝔖.D.spacingAt x * 𝔖.D'.spacingAt x * gradIncrement (U.extend 1).toConfig Q x z γ ≤
          Km * n * ((d1 x z : ℝ) / S.L ^ 𝔖.D'.toDomSeq.sc x) ^ ((1 + βd) / 2))
      (f₁ : unitNorm (U.extend 1).toConfig F (𝔖.D.spacingAt x) x ≤ CH * (K * (n + m)))
      (f₂ : ∀ z γ, IsShortest x z γ → d1 x z ≤ S.L ^ 𝔖.D'.toDomSeq.sc x →
        𝔖.D.spacingAt x ^ 2 * gradIncrement (U.extend 1).toConfig F x z γ ≤
          CH * (K * (n + m)) * ((d1 x z : ℝ) / S.L ^ 𝔖.D'.toDomSeq.sc x) ^ ((1 + βd) / 2)) :
      𝔖.IsFormBoundAt βd (U.extend 1).toConfig (Q + F) x x ((CR + Km + CH * K) * (n + m)) := by
    rw [← sub_neg_eq_add]
    refine ⟨(unitNorm_sub_le ha.le).trans ?_, fun z hz γ hγ hd ↦ ?_⟩
    · rw [unitNorm_neg]
      linarith only [q₁, f₁, hKn, hKm', hCRm]
    · have k₁ := mul_le_mul_of_nonneg_left (gradIncrement_sub_le (U := (U.extend 1).toConfig)
        (c := Q) (c' := -F) (x := x) (z := z) (γ := γ)) (mul_pos ha hb).le
      refine k₁.trans ?_
      rw [gradIncrement_neg, mul_add]
      have k₂ := q₂ z hz γ hγ hd
      have k₃ := f₂ z γ hγ hd
      have k₄ : 0 ≤ ((d1 x z : ℝ) / S.L ^ 𝔖.D'.toDomSeq.sc x) ^ ((1 + βd) / 2) := by positivity
      have k₅ : 𝔖.D.spacingAt x * 𝔖.D'.spacingAt x ≤ 𝔖.D.spacingAt x ^ 2 := by
        rw [sq]; exact mul_le_mul_of_nonneg_left hba ha.le
      have k₆ := (mul_le_mul_of_nonneg_right k₅ (gradIncrement_nonneg
        (U := (U.extend 1).toConfig) (c := F) (x := x) (z := z) (γ := γ))).trans k₃
      refine (add_le_add k₂ k₆).trans ?_
      rw [← add_mul]
      refine mul_le_mul_of_nonneg_right ?_ k₄
      linarith only [hKm', hCRm, hCRn]
  exact hsum _ _ r₁ r₂ l₁ l₂

end CoreLean.WilsonLoop
