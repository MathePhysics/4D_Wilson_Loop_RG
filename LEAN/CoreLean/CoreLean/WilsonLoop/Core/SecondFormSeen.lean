module

public import CoreLean.WilsonLoop.Core.FirstFormSeen
public import CoreLean.WilsonLoop.Core.SecondFormBound

/-!
# The second form at the affine form, seen from the site

The fifth term of the response to the affine form `g` of a field at a site `x` is `𝒞Δ^{(2)}_π g` (Core,
`eq:affine-terms`, "The form `Δ^{(2)}_π`"). With `q = b(x)/a(x)`, the values of the current `D^*K + p` of the base
have the factor `q²`, seen from `x`, and the field norm of `g` has the factor `q`, so that the term has the factor
`q³`, as the other four.

## Main statements

* `CoreLean.WilsonLoop.IsBaseRep.exists_current_seen`: the current of the base in the norms of the operators.
* `CoreLean.WilsonLoop.LocalisedSetting.IsAffineFormAt.remainder_secondForm_le`: the fifth term.

## References

* Core, `lem:collar-response`, `eq:affine-terms`, `eq:second-form-unit`; `eq:base-current`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Transports WalkLocal SFBounds SequenceOperators Lattices SequenceIndex SequenceAverages PairConcrete

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT}
  {R R' : ℕ} [NeZero R] [NeZero R'] {𝔖 : LocalisedSetting he R he' R'} {hG : G.LieInput} {e₁ : ℕ} {he₁ : e₁ ≤ e'}
  {S₁ : SeqDom} {V' : Config N (SequenceAverages.N0 S₁)} {J' : Form1 N (SequenceAverages.N0 S₁)} {y : Bp S₁}
  {βd t τ T δ : ℝ} {U : SupportField G 𝔖.X} {W : Config N S.size} {A c g : Form1 N S.size} {x : Site S.size}

/-- **The current of the base in the norms of the operators**, seen from the site `x`: `J = D^*K + p` on the bonds
with an end in `Ω'_1`, where the values of `K` and `p` have the factor `(b/a)²`. -/
theorem IsBaseRep.exists_current_seen (hW : IsBaseRep 𝔖 hG βd τ (U.extend 1).toConfig A W)
    (hS₁ : S₁ = (𝔖.D'.reblock e₁ he₁).toSeqDom) (hn : S.size = SequenceAverages.N0 S₁)
    (hV' : V' = (𝔖.cutConfig (U.extend 1).toConfig A).cast hn) (hJ' : J' = (𝔖.cutCurrent hG W).cast hn)
    (hGc : G.carrier ≤ G.complexified) (hy : y.1 = SmallFieldBlocks.bc S₁.toDomSeq (x.cast hn))
    (hRM : S.L ≤ R * S.L ^ e) (hRM' : S.L ≤ R' * S.L ^ e') (hcol : 𝔖.D'.HasCollar 𝔖.Y) (hδ : 0 ≤ δ)
    (hlog : 8 * Real.log S.L ≤ δ * (R * (S.L : ℝ) ^ e)) (hlog' : 8 * Real.log S.L ≤ δ * (R' * (S.L : ℝ) ^ e'))
    (ht : 0 ≤ t) (htN : √N * ((S.L : ℝ) ^ 2 * t) ≤ 1 / 512) (hτ : 0 ≤ τ)
    (hτN : (S.L : ℝ) ^ 2 * τ ≤ 1 / (48 * √N)) (hU : IsReferenceField 𝔖 hG t U) :
    ∃ (K : Form2 N (SequenceAverages.N0 S₁)) (p : Form1 N (SequenceAverages.N0 S₁)),
      (∀ μ ν z, K ν μ z = -K μ ν z) ∧
      (∀ μ z, (μ, z) ∈ RetainedVariational.supportInteriorBonds S₁ →
        J' μ z = landauDivergenceCurrent V' K 0 p μ z) ∧
      landauValueNorm (WalkFamilies.pfWeight S₁ (δ / 2) y) (-2) (fun i : Fin 4 × Fin 4 ↦ K i.1 i.2) ≤
        Real.exp (δ / 2 * (8 * S.L)) * ((51 * (S.L : ℝ) ^ 3 + 512 * N * (S.L : ℝ) ^ 2) * (S.L : ℝ) ^ 4 *
          (t + τ) * (𝔖.D'.spacingAt x / 𝔖.D.spacingAt x) ^ 2) ∧
      landauValueNorm (WalkFamilies.pfWeight S₁ (δ / 2) y) (-3) p ≤
        Real.exp (δ / 2 * (8 * S.L)) * ((51 * (S.L : ℝ) ^ 3 + 512 * N * (S.L : ℝ) ^ 2) * (S.L : ℝ) ^ 4 *
          (t + τ) * (𝔖.D'.spacingAt x / 𝔖.D.spacingAt x) ^ 2) := by
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.L_pos
  have ha := 𝔖.D.spacingAt_pos x
  have hb := 𝔖.D'.spacingAt_pos x
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = 𝔖.D'.spacingAt x / 𝔖.D.spacingAt x := ⟨_, rfl⟩
  have hq₀ : 0 ≤ q := by rw [hq]; positivity
  have hback : ∀ z : Site (SequenceAverages.N0 S₁), ∃ z₀ : Site S.size, z₀.cast hn = z := fun z ↦
    ⟨Site.cast hn.symm z, Site.cast_cast_symm _ _⟩
  have hKv : ∀ μ ν (z : Site S.size), Form2.cast hn (𝔖.curlForm (U.extend 1).toConfig A) μ ν (z.cast hn) =
      𝔖.curlForm (U.extend 1).toConfig A μ ν z := fun μ ν z ↦ by rw [Form2.cast_apply_cast]
  refine ⟨Form2.cast hn (𝔖.curlForm (U.extend 1).toConfig A),
    (𝔖.currentRest hG (U.extend 1).toConfig A W).cast hn, fun μ ν z ↦ ?_, ?_, ?_, ?_⟩
  · obtain ⟨z, rfl⟩ := hback z
    rw [hKv, hKv]; exact 𝔖.curlForm_antisymm _ A μ ν z
  · subst hS₁
    intro μ z hz
    rw [hJ', hV']
    exact LocalisedSetting.cutCurrent_eq_landauDivergenceCurrent he₁ 𝔖 hG (U.extend 1).toConfig A W μ z hz
  · have h₁ := LocalisedSetting.landauValueNorm_le_of_seen 𝔖 hS₁ hn hRM' hy (r := δ / 2) (κ := δ / 2)
      (m := 2 * (S.L : ℝ) ^ 4 * τ * q ^ 2) (by positivity) le_rfl (by positivity) 2
      (f := fun i : Fin 4 × Fin 4 ↦ Form2.cast hn (𝔖.curlForm (U.extend 1).toConfig A) i.1 i.2) fun i z ↦ by
        rw [hKv, hq]
        exact hW.sq_mul_norm_curlForm_seen_le hδ hlog hlog' hτ i.1 i.2 x z
    rw [Nat.cast_ofNat] at h₁
    rw [← hq]
    refine h₁.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
    have h₂ : 2 ≤ 51 * (S.L : ℝ) ^ 3 + 512 * N * (S.L : ℝ) ^ 2 := by
      have h₃ : (1 : ℝ) ≤ (S.L : ℝ) ^ 3 := one_le_pow₀ hL
      have h₄ : (0 : ℝ) ≤ 512 * N * (S.L : ℝ) ^ 2 := by positivity
      linarith only [h₃, h₄]
    have h₃ : τ ≤ t + τ := le_add_of_nonneg_left ht
    gcongr
  · have h₁ := LocalisedSetting.landauValueNorm_le_of_seen 𝔖 hS₁ hn hRM' hy (r := δ / 2) (κ := δ / 2)
      (m := (49 * (S.L : ℝ) ^ 3 + 512 * N * (S.L : ℝ) ^ 2) * (S.L : ℝ) ^ 4 * (t + τ) * q ^ 2) (by positivity)
      le_rfl (by positivity) 3 (f := (𝔖.currentRest hG (U.extend 1).toConfig A W).cast hn) fun μ z ↦ by
        rw [Form1.cast_apply_cast, hq]
        exact hW.pow_three_mul_norm_currentRest_seen_le hGc hRM hcol hδ hlog hlog' ht htN hτ hτN hU μ x z
    rw [Nat.cast_ofNat] at h₁
    rw [← hq]
    refine h₁.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
    gcongr
    norm_num

/-- **The fifth term**, seen from `x`: it has the factor `(b/a)³`, two powers from the values of the current and one
from the field norm of `g`. -/
theorem LocalisedSetting.IsAffineFormAt.remainder_secondForm_le {L : ℕ} {C : BaseConstants N L} {α₁ β γ : ℝ}
    {ΩD : Set (Tor (ellT S₁.L S₁.mT))} {U' : Config N (SequenceAverages.N0 S₁)}
    {X' g' : Form1 N (SequenceAverages.N0 S₁)} (hg : 𝔖.IsAffineFormAt G (U.extend 1).toConfig c x T g)
    (hS₁ : S₁ = (𝔖.D'.reblock e₁ he₁).toSeqDom) (hn : S.size = SequenceAverages.N0 S₁)
    (h : HasBaseOperators hG C S₁ ΩD U' X' J' α₁ β γ) (hU' : LatticeKappa.IsGField G U') (hβ : 0 < β)
    (hβ₁ : β < 1) (hΩ : ∀ z : Site S.size, z.cast hn ∈ S₁.ef ⁻¹' ΩD ↔ z ∈ 𝔖.Y)
    (hV : AverageHolo.moveC U' (truncD S₁ (S₁.ef ⁻¹' ΩD) X') = V')
    (hV' : V' = (𝔖.cutConfig (U.extend 1).toConfig A).cast hn) (hg' : g' = g.cast hn)
    (hJ' : J' = (𝔖.cutCurrent hG W).cast hn) (hGc : G.carrier ≤ G.complexified)
    (hy : y.1 = SmallFieldBlocks.bc S₁.toDomSeq (x.cast hn)) (hRM : S.L ≤ R * S.L ^ e)
    (hRM' : 4 * S.L ≤ R' * S.L ^ e') (hcol : 𝔖.D'.HasCollar 𝔖.Y) (hδ : 0 ≤ δ) (hδθ : 5 * δ / 4 ≤ C.θ / 2)
    (hlog : 8 * Real.log S.L ≤ δ * (R * (S.L : ℝ) ^ e)) (hlog' : 8 * Real.log S.L ≤ δ * (R' * (S.L : ℝ) ^ e'))
    (h6 : 6 ≤ S.L ^ 𝔖.D.toDomSeq.sc x) (hT : 0 ≤ T) (ht : 0 ≤ t)
    (htN : √N * ((S.L : ℝ) ^ 2 * t) ≤ 1 / 512) (hτ : 0 ≤ τ) (hτL : (S.L : ℝ) ^ 2 * τ ≤ 1 / 32)
    (hτN : (S.L : ℝ) ^ 2 * τ ≤ 1 / (48 * √N)) (hU : IsReferenceField 𝔖 hG t U)
    (hW : IsBaseRep 𝔖 hG βd τ (U.extend 1).toConfig A W) :
    retainedDivergenceOperatorResponseNorm V' (WalkFamilies.pfWeight S₁ (5 * δ / 4) y) β
        (responseRemainder hG ΩD V' J' (dirichletDelta2pi hG ΩD V' J' (piF1 hG (S₁.ef ⁻¹' ΩD) g'))) ≤
      2 * C.Bd * (1 + C.Bd * retainedAverageWeightLoss S₁ C.P.rate) *
        ((1 + 4 * (1 + 4 * retainedHolderNeighbourConstant S₁ C.P.rate *
            retainedGlobalBoundConstant S₁ C.P.rate (C.P.coefficient N)) *
          retainedGlobalSourceHolderConstant S₁ C.P.rate (C.P.coefficient N) (C.P.B_G_holder β)) *
        (3 * √N * (32 * N * C.CQ * (retainedAverageWeightLoss S₁ C.P.rate ^ 2 *
          (N * (36 * S₁.toContSeq.c1 (1 / 2) (C.θ / 2) * C.Bd * (Real.exp (δ / 2 * (8 * S.L)) *
            ((51 * (S.L : ℝ) ^ 3 + 512 * N * (S.L : ℝ) ^ 2) * (S.L : ℝ) ^ 4 * (t + τ))))) *
          (|C.CP| * (Real.exp (δ / 4 * (8 * S.L)) * (100 * (S.L : ℝ) ^ 2))))))) *
        ((𝔖.D'.spacingAt x / 𝔖.D.spacingAt x) ^ 3 * T) := by
  have hL₀ := S.L_pos
  have hRM₁ : S.L ≤ R' * S.L ^ e' := by omega
  have ha := 𝔖.D.spacingAt_pos x
  have hb := 𝔖.D'.spacingAt_pos x
  obtain ⟨K, p, hanti, hJ, hK, hp⟩ := hW.exists_current_seen hS₁ hn hV' hJ' hGc hy hRM hRM₁ hcol hδ hlog hlog' ht
    htN hτ hτN hU
  have hfield := hg.landauFieldNorm_piF1_le (hG := hG) hS₁ hn hΩ hV' hg' hy hRM hRM₁ hcol hδ hlog' h6 hT hτ hτL hW
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = 𝔖.D'.spacingAt x / 𝔖.D.spacingAt x := ⟨_, rfl⟩
  have hq₀ : 0 ≤ q := by rw [hq]; positivity
  rw [← hq] at hK hp hfield ⊢
  have hRM₂ : 4 * (S₁.L : ℝ) ≤ ((S₁.R * S₁.L ^ S₁.mM : ℕ) : ℝ) := by
    have h₁ : S₁.R * S₁.L ^ S₁.mM = R' * S.L ^ e' := by rw [hS₁]; exact DomainSeq.reblock_mul_pow S he₁ R'
    have h₂ : S₁.L = S.L := by rw [hS₁]; rfl
    rw [h₁, h₂]; exact_mod_cast hRM'
  have key := h.remainder_secondForm_le hU' hβ hβ₁ hV.symm hRM₂ (κ₁ := δ / 2) (κ₂ := 3 * δ / 4) (by positivity)
    (by positivity) (by linarith only [hδθ]) (by linarith only [hδθ, hδ])
    (WalkFamilies.pfWeight_rate (by positivity) y) (WalkFamilies.pfWeight_rate (by positivity) y) hanti hJ
    (m := Real.exp (δ / 2 * (8 * S.L)) * ((51 * (S.L : ℝ) ^ 3 + 512 * N * (S.L : ℝ) ^ 2) * (S.L : ℝ) ^ 4 *
      (t + τ) * q ^ 2)) (by positivity) hK hp (A := piF1 hG (S₁.ef ⁻¹' ΩD) g') (piF1_idem hG _ _)
  have hwt : (fun v ↦ WalkFamilies.pfWeight S₁ (δ / 2) y v * WalkFamilies.pfWeight S₁ (3 * δ / 4) y v) =
      WalkFamilies.pfWeight S₁ (5 * δ / 4) y := by
    funext v
    unfold WalkFamilies.pfWeight
    rw [← Real.exp_add]; congr 1; ring
  rw [hwt] at key
  have hBd : 0 ≤ C.Bd := zero_le_one.trans C.one_le_Bd
  have hCQ : 0 ≤ C.CQ := by linarith only [C.three_le_CQ]
  have hB₀ := C.coefficient_nonneg
  have hrate := C.rate_pos
  have hθ := C.θ_pos
  have hθ' := C.θ_le
  obtain ⟨hBβ, -, -⟩ := h.sources hU' hβ hβ₁ (WalkFamilies.weight_rate_mono
    (by linarith only [hδθ, hδ, hθ', hrate] : 5 * δ / 4 ≤ C.P.rate / 8)
      (WalkFamilies.pfWeight_rate (by positivity) y))
  have hfield₀ : 0 ≤ landauFieldNorm V' (WalkFamilies.pfWeight S₁ (3 * δ / 4) y) (piF1 hG (S₁.ef ⁻¹' ΩD) g') :=
    landauFieldNorm_nonneg V' (WalkFamilies.pfWeight S₁ (3 * δ / 4) y) (fun v ↦ (Real.exp_pos _).le)
      (piF1 hG (S₁.ef ⁻¹' ΩD) g')
  obtain ⟨Z₁, hZ₁⟩ : ∃ Z₁ : ℝ, Z₁ = 1 + 4 * (1 + 4 * retainedHolderNeighbourConstant S₁ C.P.rate *
      retainedGlobalBoundConstant S₁ C.P.rate (C.P.coefficient N)) *
    retainedGlobalSourceHolderConstant S₁ C.P.rate (C.P.coefficient N) (C.P.B_G_holder β) := ⟨_, rfl⟩
  have hZ₁₀ : 0 ≤ Z₁ := by
    rw [hZ₁]
    unfold retainedGlobalSourceHolderConstant retainedGlobalBoundConstant retainedHolderNeighbourConstant
      Summation.ContSeq.c1
    positivity
  obtain ⟨c₁, hc₁⟩ : ∃ c₁ : ℝ, c₁ = S₁.toContSeq.c1 (1 / 2) (C.θ / 2) := ⟨_, rfl⟩
  have hc₁₀ : 0 ≤ c₁ := by rw [hc₁]; unfold Summation.ContSeq.c1; positivity
  rw [← hZ₁, ← hc₁] at key ⊢
  rw [mul_assoc (2 * C.Bd * (1 + C.Bd * retainedAverageWeightLoss S₁ C.P.rate))]
  refine key.trans (mul_le_mul_of_nonneg_left ?_ h.remainder_constant_nonneg)
  have h₁ := (mul_le_mul_of_nonneg_right (le_abs_self C.CP) hfield₀).trans
    (mul_le_mul_of_nonneg_left hfield (abs_nonneg C.CP))
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h₁ (by positivity)) (by positivity)) (by positivity)) hZ₁₀).trans_eq ?_
  ring

end CoreLean.WilsonLoop
