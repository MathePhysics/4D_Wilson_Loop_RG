module

public import CoreLean.WilsonLoop.Core.CollarResponse
public import CoreLean.WilsonLoop.Core.MinimiserDerivative

/-!
# The lift of data at a site

In the proof of `lem:collar-flow` the lift `H₁` at a base is applied to data on the bonds of the layers
which are small where the spacing `b` of the localised sequence is small against the unit `a`: they are at
most a multiple of `(b/a)²/b`.  The square of the ratio compensates the change from the spacing to the unit
in the first differences, and the values of the lift satisfy the bounds of `eq:flow`.

## Main statements

* `CoreLean.WilsonLoop.LocalisedSetting.exists_lift_bounds`: the bounds of the lift and of its first
  differences in the unit of the site.

## References

* Core `lem:collar-kernels`(iii), `lem:collar-flow`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Transports WalkLocal SFBounds SequenceOperators Lattices SequenceIndex SequenceAverages
  PairConcrete BlockFormDirichlet BlockFormDirichlet.LayerBump

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : Scales} {e e' : ℕ} {he : e ≤ S.mT}
  {he' : e' ≤ S.mT} {R R' : ℕ} [NeZero R'] {𝔖 : LocalisedSetting he R he' R'} {hG : G.LieInput}
  {e₁ : ℕ} {he₁ : e₁ ≤ e'} {S₁ : SeqDom} {V' : Config N (SequenceAverages.N0 S₁)}
  {J' : Form1 N (SequenceAverages.N0 S₁)} {βd τ δ m : ℝ} {U W : Config N S.size}
  {A : Form1 N S.size} {x : Site S.size}

/-- **The exchange of the base for the reference field** at every site: a form `F` whose norm at the base, in
the weight which decays from `x`, is at most `M` satisfies `N(F; x) ≤ 11K₀M` in the unit `b(x)`, and its first
differences satisfy the Hölder condition with `11K₀M`, where `K₀ = L²e^{11κL}`. -/
theorem IsBaseRep.site_bounds_of_responseNorm_le {y : Bp S₁} {κ β M : ℝ} {F : Form1 N S.size}
    (hW : IsBaseRep 𝔖 hG βd τ U A W) (hU : LatticeKappa.IsGField G U)
    (hS₁ : S₁ = (𝔖.D'.reblock e₁ he₁).toSeqDom) (hn : S.size = SequenceAverages.N0 S₁)
    (hV' : V' = (𝔖.cutConfig U A).cast hn) (hy : y.1 = SmallFieldBlocks.bc S₁.toDomSeq (x.cast hn))
    (hAd : ∀ {x x' : Site (SequenceAverages.N0 S₁)} {π : List (Bond (SequenceAverages.N0 S₁))},
      IsShortest x x' π → Blocks.d1 x x' ≤ S₁.L ^ S₁.toDomSeq.sc x →
        ∀ Z : Matrix (Fin N) (Fin N) ℂ, ‖Ad (V'.hol π) Z‖ ≤ 2 * ‖Z‖)
    (hcol : 𝔖.D'.HasCollar 𝔖.Y) (hRM' : 10 * S.L ≤ R' * S.L ^ e') (hκ : 0 ≤ κ) (hβ : 0 ≤ β)
    (hβ₁ : β ≤ 1) (hτ : 0 ≤ τ) (hτL : (S.L : ℝ) ^ 2 * τ ≤ 1 / 32) (hx : x ∈ 𝔖.Y) (hM : 0 ≤ M)
    (hF : retainedDivergenceOperatorResponseNorm V' (WalkFamilies.pfWeight S₁ κ y) β (F.cast hn) ≤ M) :
    unitNorm U F (𝔖.D'.spacingAt x) x ≤
      11 * ((S.L : ℝ) ^ 2 * Real.exp (κ * (11 * S.L)) * M) ∧
    ∀ x' γ, IsShortest x x' γ → d1 x x' ≤ S.L ^ 𝔖.D'.toDomSeq.sc x →
      𝔖.D'.spacingAt x ^ 2 * gradIncrement U F x x' γ ≤
        11 * ((S.L : ℝ) ^ 2 * Real.exp (κ * (11 * S.L)) * M) *
          ((d1 x x' : ℝ) / S.L ^ 𝔖.D'.toDomSeq.sc x) ^ β := by
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = (S.L : ℝ) ^ 2 * Real.exp (κ * (11 * S.L)) * M := ⟨_, rfl⟩
  have hK₀ : 0 ≤ K := by rw [hK]; positivity
  rcases Nat.eq_zero_or_pos (𝔖.D'.toDomSeq.sc x) with hsc | hsc
  · -- the spacing `a₀`
    have hL₁ : S₁.L = S.L := by rw [hS₁]; rfl
    have hRM₁ : 10 * (S₁.L : ℝ) ≤ ((S₁.R * S₁.L ^ S₁.mM : ℕ) : ℝ) := by
      have k₁ : S₁.R * S₁.L ^ S₁.mM = R' * S.L ^ e' := by
        rw [hS₁]; exact DomainSeq.reblock_mul_pow S he₁ R'
      rw [k₁, hL₁]; exact_mod_cast hRM'
    have hspac : vectorBlockSpacing S₁ (x.cast hn) = 𝔖.D'.spacingAt x := by
      subst hS₁
      exact ((𝔖.D'.reblock e₁ he₁).spacingAt_eq_vectorBlockSpacing x).symm
    have hscS : S₁.toDomSeq.sc (x.cast hn) = 𝔖.D'.toDomSeq.sc x := by
      subst hS₁
      exact (𝔖.D'.reblock e₁ he₁).sc_toSeqDom_cast x
    have hba : 𝔖.D'.spacingAt x = S.spacing 0 := by
      have k₁ : 𝔖.D'.spacingAt x = (S.L : ℝ) ^ 𝔖.D'.toDomSeq.sc x * S.spacing 0 :=
        S.spacing_eq_pow_mul _
      rw [k₁, hsc, pow_zero, one_mul]
    have hyx : y = ⟨SmallFieldBlocks.bc S₁.toDomSeq (x.cast hn),
        SFBounds.bc_mem_detB S₁ (x.cast hn)⟩ := Subtype.ext hy
    rw [hyx] at hF
    have hvals : ∀ μ z, d1 x z ≤ 2 → S.spacing 0 * ‖F μ z‖ ≤ K := fun μ z hz ↦ by
      have hnear : Blocks.d1 (Site.cast hn x) (Site.cast hn z) ≤
          3 * S₁.L ^ S₁.toDomSeq.sc (Site.cast hn x) := by
        rw [CoreLean.Blocks.d1_cast hn x z, hscS, hsc, pow_zero]; omega
      have k₁ := (bounds_near_of_responseNorm_le (S := S₁) hRM₁ hκ V' (F.cast hn) hnear hF).1 μ
      rwa [Form1.cast_apply_cast, hspac, hba, hL₁, ← hK] at k₁
    obtain ⟨n₁, n₂⟩ := reference_bounds_of_values (S := S) hU hvals (β := β)
    rw [hba, hsc, ← hK]
    refine ⟨by linarith only [n₁, hK₀], fun x' γ hγ hd ↦ ?_⟩
    rw [pow_zero] at hd ⊢
    rw [div_one]
    refine (n₂ x' γ hγ hd).trans (mul_le_mul_of_nonneg_right (by linarith only [hK₀])
      (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  · obtain ⟨n₁, n₂⟩ := hW.reference_bounds_of_responseNorm_le hU hS₁ hn hV' hy hAd hcol hRM' hκ hβ hβ₁ hτ
      hτL hx hsc hF
    rw [← hK] at n₁ n₂ ⊢
    exact ⟨by linarith only [n₁, hK₀], n₂⟩

/-- **The lift at a site, in the unit** (Core, `lem:collar-flow`, the equation): if the data `d` satisfy
`b(c)‖d(c)‖ ≤ m(b/a)²e^{δd'(x, c₋)}` at the retained bonds, then `N(H₁d; x)` in the unit `a(x)` is at most a
constant times `m`, and the first differences of `H₁d` satisfy the Hölder condition. -/
theorem LocalisedSetting.lift_at_site_le [NeZero R] {L : ℕ} {C : BaseConstants N L} {α₁ β γ : ℝ}
    {ΩD : Set (Tor (ellT S₁.L S₁.mT))} {U' : Config N (SequenceAverages.N0 S₁)}
    {X' : Form1 N (SequenceAverages.N0 S₁)} {F : Form1 N S.size}
    {d : LBond S₁ → Matrix (Fin N) (Fin N) ℂ}
    (hS₁ : S₁ = (𝔖.D'.reblock e₁ he₁).toSeqDom) (hn : S.size = SequenceAverages.N0 S₁)
    (h : HasBaseOperators hG C S₁ ΩD U' X' J' α₁ β γ) (hβ : 0 ≤ β) (hβ₁ : β ≤ 1)
    (hV : AverageHolo.moveC U' (truncD S₁ (S₁.ef ⁻¹' ΩD) X') = V')
    (hV' : V' = (𝔖.cutConfig U A).cast hn) (hFd : F.cast hn = dirichletH1 hG ΩD V' J' d)
    (hRM' : 10 * S.L ≤ R' * S.L ^ e') (hcol : 𝔖.D'.HasCollar 𝔖.Y) (hδ : 0 ≤ δ) (hδθ : δ ≤ C.θ / 4)
    (hlog : 8 * Real.log S.L ≤ δ * (R * (S.L : ℝ) ^ e))
    (hlog' : 8 * Real.log S.L ≤ δ * (R' * (S.L : ℝ) ^ e')) (hτ : 0 ≤ τ)
    (hτL : (S.L : ℝ) ^ 2 * τ ≤ 1 / 32) (hU : LatticeKappa.IsGField G U)
    (hW : IsBaseRep 𝔖 hG βd τ U A W) (hx : x ∈ 𝔖.Y) (hm : 0 ≤ m)
    (hd : ∀ c ∈ retainedLayerBonds S₁ ΩD, ∀ z : Site S.size, z.cast hn = initialFine S₁ c →
      c.ac * ‖d c‖ ≤ m * (𝔖.D'.spacingAt z / 𝔖.D.spacingAt z) ^ 2 *
        Real.exp (δ * 𝔖.D'.siteDist x z)) :
    unitNorm U F (𝔖.D.spacingAt x) x ≤
      11 * ((S.L : ℝ) ^ 6 * Real.exp (3 * δ / 2 * (19 * S.L)) * C.Bd) * m ∧
    ∀ x' γ', IsShortest x x' γ' → d1 x x' ≤ S.L ^ 𝔖.D'.toDomSeq.sc x →
      𝔖.D.spacingAt x ^ 2 * gradIncrement U F x x' γ' ≤
        11 * ((S.L : ℝ) ^ 6 * Real.exp (3 * δ / 2 * (19 * S.L)) * C.Bd) * m *
          ((d1 x x' : ℝ) / S.L ^ 𝔖.D'.toDomSeq.sc x) ^ β := by
  have hL₁ : S₁.L = S.L := by rw [hS₁]; rfl
  have hRM₁ : (S₁.L : ℝ) ≤ ((S₁.R * S₁.L ^ S₁.mM : ℕ) : ℝ) := by
    have k₁ : S₁.R * S₁.L ^ S₁.mM = R' * S.L ^ e' := by
      rw [hS₁]; exact DomainSeq.reblock_mul_pow S he₁ R'
    rw [k₁, hL₁]; exact_mod_cast (Nat.le_mul_of_pos_left S.L (by norm_num : 0 < 10)).trans hRM'
  have hdF : ∀ v w : Site S.size, S₁.dF (v.cast hn) (w.cast hn) = 𝔖.D'.siteDist v w := by
    subst hS₁
    exact fun v w ↦ DomainSeq.dF_reblock_cast he₁ 𝔖.D' v w
  -- the unit and the spacing
  obtain ⟨a, ha'⟩ : ∃ a : ℝ, a = 𝔖.D.spacingAt x := ⟨_, rfl⟩
  obtain ⟨b, hb'⟩ : ∃ b : ℝ, b = 𝔖.D'.spacingAt x := ⟨_, rfl⟩
  have ha : 0 < a := by rw [ha']; exact 𝔖.D.spacingAt_pos x
  have hb : 0 < b := by rw [hb']; exact 𝔖.D'.spacingAt_pos x
  have hba : b ≤ a := by rw [ha', hb']; exact 𝔖.spacingAt_le x
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = b / a := ⟨_, rfl⟩
  have hq₀ : 0 < q := by rw [hq]; positivity
  have hq₁ : q ≤ 1 := by rw [hq, div_le_one ha]; exact hba
  have hbq : b = q * a := by rw [hq]; field_simp
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = 3 * δ / 2 := ⟨_, rfl⟩
  have hκ₀ : 0 ≤ κ := by rw [hκ]; positivity
  have hBd : 0 ≤ C.Bd := zero_le_one.trans C.one_le_Bd
  have hLp : (0 : ℝ) < S.L := by exact_mod_cast S.L_pos
  obtain ⟨y, hy⟩ : ∃ y : Bp S₁, y = ⟨SmallFieldBlocks.bc S₁.toDomSeq (x.cast hn),
    SFBounds.bc_mem_detB S₁ (x.cast hn)⟩ := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = m * ((S.L : ℝ) ^ 4 * q ^ 2) * Real.exp (κ * (8 * S.L)) := ⟨_, rfl⟩
  have hM₀ : 0 ≤ M := by rw [hM]; positivity
  -- the data in the weighted norm
  have hdata : ∀ c : retainedLayerBonds S₁ ΩD,
      retainedAverageLayerWeight S₁ (WalkFamilies.pfWeight S₁ κ y) (-1) c.val * ‖d c.val‖ ≤ M := by
    intro c
    obtain ⟨z, hz⟩ : ∃ z : Site S.size, z.cast hn = initialFine S₁ c.val :=
      ⟨Site.cast hn.symm (initialFine S₁ c.val), Site.cast_cast_symm _ _⟩
    have k₁ := hd c.val c.property z hz
    have k₂ := 𝔖.sq_spacing_ratio_le hδ hlog hlog' x z
    rw [← ha', ← hb', ← hq] at k₂
    have k₃ : 𝔖.D'.siteDist x z ≤
        S₁.dF (layerInitialCenter c.val).1 y.1 + 8 * S.L := by
      have j₁ := dF_bc_le (S := S₁) hRM₁ (x.cast hn)
      have j₂ := dF_bc_le (S := S₁) hRM₁ (z.cast hn)
      have j₃ := S₁.dF_triangle (x.cast hn) y.1 (z.cast hn)
      have j₄ := S₁.dF_triangle y.1 (layerInitialCenter c.val).1 (z.cast hn)
      have j₅ : (layerInitialCenter c.val).1 = SmallFieldBlocks.bc S₁.toDomSeq (z.cast hn) := by
        rw [hz]; rfl
      have j₆ : y.1 = SmallFieldBlocks.bc S₁.toDomSeq (x.cast hn) := by rw [hy]
      rw [S₁.dF_comm y.1 (layerInitialCenter c.val).1, j₅, j₆,
        S₁.dF_comm (SmallFieldBlocks.bc S₁.toDomSeq (z.cast hn)) (z.cast hn)] at j₄
      rw [j₆] at j₃
      rw [← hdF, j₅, j₆]
      rw [hL₁] at j₁ j₂
      linarith only [j₁, j₂, j₃, j₄]
    unfold retainedAverageLayerWeight WalkFamilies.pfWeight WalkLocal.dB
    rw [neg_neg, Real.rpow_one, mul_assoc]
    obtain ⟨D, hD⟩ : ∃ D : ℝ, D = S₁.dF (layerInitialCenter c.val).1 y.1 := ⟨_, rfl⟩
    rw [← hD] at k₃ ⊢
    obtain ⟨s, hs⟩ : ∃ s : ℝ, s = 𝔖.D'.siteDist x z := ⟨_, rfl⟩
    rw [← hs] at k₁ k₂ k₃
    have k₄ : c.val.ac * ‖d c.val‖ ≤ m * ((S.L : ℝ) ^ 4 * q ^ 2) * Real.exp (κ * s) := by
      refine k₁.trans ?_
      have j₁ : Real.exp (κ * s) = Real.exp (δ / 2 * s) * Real.exp (δ * s) := by
        rw [← Real.exp_add, hκ]; congr 1; ring
      rw [j₁]
      have j₂ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left k₂ hm) (Real.exp_pos (δ * s)).le
      exact j₂.trans_eq (by ring)
    calc Real.exp (-(κ * D)) * (c.val.ac * ‖d c.val‖)
        ≤ Real.exp (-(κ * D)) * (m * ((S.L : ℝ) ^ 4 * q ^ 2) * Real.exp (κ * s)) :=
          mul_le_mul_of_nonneg_left k₄ (Real.exp_pos _).le
      _ = m * ((S.L : ℝ) ^ 4 * q ^ 2) * Real.exp (-(κ * D) + κ * s) := by rw [Real.exp_add]; ring
      _ ≤ M := by
          rw [hM]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
          have := mul_le_mul_of_nonneg_left k₃ hκ₀
          linarith only [this]
  -- the lift in the norm of the operators
  have hresp : retainedDivergenceOperatorResponseNorm V' (WalkFamilies.pfWeight S₁ κ y) β (F.cast hn) ≤
      C.Bd * M := by
    obtain ⟨K, ψ, p, hJ, hdiv⟩ := h.exists_divergence
    have hH := hdiv.2.2.1
    rw [hV] at hJ
    dsimp only at hH
    rw [hV, ← hJ] at hH
    have k₁ : F.cast hn = dirichletH1 hG ΩD V' J'
        (extendLayerData S₁ (retainedLayerRestrictL ΩD d)) := by
      rw [hFd, ← retainedLayerExtendL_eq, dirichletH1_extend_restrict]
    rw [k₁]
    exact hH (dirichletH1 hG ΩD V' J') (by simp) (WalkFamilies.pfWeight S₁ κ y) κ hκ₀
      (by rw [hκ]; linarith only [hδθ, hδ, C.θ_pos]) (WalkFamilies.pfWeight_rate hκ₀ y)
      (retainedLayerRestrictL ΩD d) M hM₀ hdata
  obtain ⟨n₁, n₂⟩ := hW.site_bounds_of_responseNorm_le hU hS₁ hn hV' (by rw [hy])
    (fun hπ hd Z ↦ by rw [← hV]; exact h.norm_Ad_hol_le hπ hd Z) hcol hRM' hκ₀ hβ hβ₁ hτ hτL hx
    (mul_nonneg hBd hM₀) hresp
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 11 * ((S.L : ℝ) ^ 6 * Real.exp (3 * δ / 2 * (19 * S.L)) * C.Bd) * m :=
    ⟨_, rfl⟩
  have hKM : 11 * ((S.L : ℝ) ^ 2 * Real.exp (κ * (11 * S.L)) * (C.Bd * M)) = q ^ 2 * K := by
    have k₁ : Real.exp (3 * δ / 2 * (19 * S.L)) =
        Real.exp (κ * (11 * S.L)) * Real.exp (κ * (8 * S.L)) := by
      rw [← Real.exp_add, hκ]; congr 1; ring
    rw [hK, hM, k₁]; ring
  rw [hKM, ← hb'] at n₁
  rw [← ha', ← hK]
  refine ⟨?_, fun x' γ' hγ' hd' ↦ ?_⟩
  · have h₁ : q ^ 2 * unitNorm U F a x ≤ unitNorm U F b x := by
      unfold unitNorm
      rw [hbq]
      have h₂ : q ^ 2 * (a * ‖fun μ ↦ F μ x‖) ≤ q * (a * ‖fun μ ↦ F μ x‖) :=
        mul_le_mul_of_nonneg_right (pow_le_of_le_one hq₀.le hq₁ two_ne_zero) (by positivity)
      linarith only [h₂]
    exact le_of_mul_le_mul_left (h₁.trans n₁) (by positivity)
  · have h₁ := n₂ x' γ' hγ' hd'
    rw [hKM, ← hb', hbq] at h₁
    refine le_of_mul_le_mul_left ?_ (by positivity : 0 < q ^ 2)
    linarith only [h₁]

/-- **The bounds of the lift in the unit** (Core, `lem:collar-flow`, the equation).  For the constants `C` of the
operators and every rate `δ ≤ θ/4` there are a number `ϱ`, a threshold `ϑ > 0` and a constant `CH` with the
following property.  In a setting whose block size is at least `ϱ`, at a base with the form `A` and a constant
`τ ≤ ϑ` at which the operators exist, let the data `d` satisfy
`b(c)‖d(c)‖ ≤ m(b/a)²e^{δd'(x, c₋)}` at the bonds of the layers with both ends in `Y'`.  Then `N(H₁d; x) ≤ CH m`, and
the first differences of `H₁d` satisfy the Hölder condition at `x` with the constant `CH m` and the exponent
`½(1 + β_d)`. -/
theorem LocalisedSetting.exists_lift_bounds {L : ℕ} (C : BaseConstants N L) (hG : G.LieInput) {βd : ℝ}
    (hβ : 0 < βd) (hβ₁ : βd < 1) :
    ∀ δ, 0 < δ → δ ≤ C.θ / 4 → ∃ ϱ ϑ CH : ℝ, 0 < ϑ ∧ 0 ≤ CH ∧
      ∀ {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ} [NeZero R] [NeZero R']
        (𝔖 : LocalisedSetting he R he' R'), S.L = L → e' ≤ e → 27 ≤ R' → ϱ ≤ (S.L : ℝ) ^ e' →
        ∀ (he₁ : C.P.size.m₁ ≤ e'), 𝔖.D'.HasCollar 𝔖.Y →
        ∀ {τ : ℝ}, 0 ≤ τ → τ ≤ ϑ → ∀ {U : Config N S.size}, LatticeKappa.IsGField G U →
        ∀ {A : Form1 N S.size} {W : Config N S.size}, IsBaseRep 𝔖 hG βd τ U A W →
        HasBaseOperators hG C (𝔖.D'.reblock C.P.size.m₁ he₁).toSeqDom (S.toTorus 𝔖.Y)
          (U.cast (𝔖.D'.reblock C.P.size.m₁ he₁).size_eq_N0)
          ((𝔖.cutForm A).cast (𝔖.D'.reblock C.P.size.m₁ he₁).size_eq_N0)
          ((𝔖.cutCurrent hG W).cast (𝔖.D'.reblock C.P.size.m₁ he₁).size_eq_N0) (3 * τ) ((1 + βd) / 2) τ →
        ∀ (d : LBond (𝔖.D'.reblock C.P.size.m₁ he₁).toSeqDom → Matrix (Fin N) (Fin N) ℂ), ∀ x ∈ 𝔖.Y,
        ∀ m : ℝ, 0 ≤ m →
        (∀ c ∈ retainedLayerBonds (𝔖.D'.reblock C.P.size.m₁ he₁).toSeqDom (S.toTorus 𝔖.Y), ∀ z : Site S.size,
          z.cast (𝔖.D'.reblock C.P.size.m₁ he₁).size_eq_N0 =
              initialFine (𝔖.D'.reblock C.P.size.m₁ he₁).toSeqDom c →
            c.ac * ‖d c‖ ≤ m * (𝔖.D'.spacingAt z / 𝔖.D.spacingAt z) ^ 2 *
              Real.exp (δ * 𝔖.D'.siteDist x z)) →
        unitNorm U (𝔖.lift hG he₁ U A W d) (𝔖.D.spacingAt x) x ≤ CH * m ∧
        ∀ x' γ', IsShortest x x' γ' → d1 x x' ≤ S.L ^ 𝔖.D'.toDomSeq.sc x →
          𝔖.D.spacingAt x ^ 2 * gradIncrement U (𝔖.lift hG he₁ U A W d) x x' γ' ≤
            CH * m * ((d1 x x' : ℝ) / S.L ^ 𝔖.D'.toDomSeq.sc x) ^ ((1 + βd) / 2) := by
  intro δ hδ hδθ
  have hBd : 0 ≤ C.Bd := zero_le_one.trans C.one_le_Bd
  refine ⟨L + 8 * |Real.log L| / δ, 1 / (32 * (1 + (L : ℝ)) ^ 2),
    11 * ((L : ℝ) ^ 6 * Real.exp (3 * δ / 2 * (19 * L)) * C.Bd), by positivity, by positivity, ?_⟩
  intro S e e' he he' R R' _ _ 𝔖 hSL hee' hR' hϱ he₁ hcol τ hτ hτϑ U hU A W hW h d x hx m hm hd
  subst hSL
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.L_pos
  have hL₀ : (0 : ℝ) < S.L := zero_lt_one.trans_le hL
  have hlogn : 0 ≤ 8 * |Real.log S.L| / δ := by positivity
  have hLe' : S.L ≤ S.L ^ e' := by
    have h₁ : (S.L : ℝ) ≤ (S.L : ℝ) ^ e' := by linarith only [hϱ, hlogn]
    exact_mod_cast h₁
  have hRM' : 10 * S.L ≤ R' * S.L ^ e' := Nat.mul_le_mul (by omega) hLe'
  have hlogδ : 8 * Real.log S.L ≤ δ * (S.L : ℝ) ^ e' := by
    have h₁ : 8 * |Real.log S.L| / δ ≤ (S.L : ℝ) ^ e' := by linarith only [hϱ, hL₀]
    rw [div_le_iff₀ hδ] at h₁
    linarith only [h₁, le_abs_self (Real.log S.L)]
  have hlog' : 8 * Real.log S.L ≤ δ * (R' * (S.L : ℝ) ^ e') := by
    refine hlogδ.trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) ?_) hδ.le)
    exact_mod_cast (by omega : 1 ≤ R')
  have hlog : 8 * Real.log S.L ≤ δ * (R * (S.L : ℝ) ^ e) := by
    refine hlogδ.trans (mul_le_mul_of_nonneg_left ?_ hδ.le)
    exact (pow_le_pow_right₀ hL hee').trans
      (le_mul_of_one_le_left (by positivity) (by exact_mod_cast NeZero.one_le (n := R)))
  have hτL : (S.L : ℝ) ^ 2 * τ ≤ 1 / 32 := by
    have h₁ : (S.L : ℝ) ^ 2 ≤ (1 + (S.L : ℝ)) ^ 2 := by gcongr; linarith only
    calc (S.L : ℝ) ^ 2 * τ ≤ (1 + (S.L : ℝ)) ^ 2 * (1 / (32 * (1 + (S.L : ℝ)) ^ 2)) := by gcongr
      _ = 1 / 32 := by field_simp
  exact 𝔖.lift_at_site_le (F := 𝔖.lift hG he₁ U A W d) rfl
    (𝔖.D'.reblock C.P.size.m₁ he₁).size_eq_N0 h (by linarith only [hβ]) (by linarith only [hβ₁])
    (𝔖.moveC_truncD_eq he₁ U A) rfl (by
      unfold LocalisedSetting.lift
      rw [← 𝔖.moveC_truncD_eq he₁ U A, 𝔖.truncD_cutForm he₁ A]
      funext μ z
      rw [Form1.cast_apply_eq, Form1.cast_apply_eq, Site.cast_cast_symm]) hRM' hcol hδ.le hδθ hlog hlog' hτ hτL hU hW hx hm hd

end CoreLean.WilsonLoop
