module

public import CoreLean.WilsonLoop.Core.AffineRemainder
public import CoreLean.WilsonLoop.Core.AffineResponse
public import CoreLean.WilsonLoop.Core.ResponseBounds
public import CoreLean.WilsonLoop.Core.TwoMovesCurl

/-!
# The affine form of a field at a site, with the bounds of the rest

In Core, `lem:collar-response` a field `c` is split at a site `x` into an affine form `g` and the rest `c - g`. This
file chooses `g` and collects the bounds with the factor `ω(b/a)²`, where `a` is the unit and `b` the spacing of `x`
and `ω ≥ b/a`. If the unit has at least six sites, `g` is the affine form with the values and the first differences of
`c` at `x`. If it has fewer, then `b/a ≥ 1/6`, and `g = 0`.

## Main statements

* `CoreLean.WilsonLoop.LocalisedSetting.exists_affine_split`.

## References

* Core, `lem:collar-response`, `eq:response-split`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Transports WalkLocal SFBounds SequenceOperators Lattices SequenceIndex SequenceAverages PairConcrete

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT}
  {R R' : ℕ} [NeZero R] [NeZero R'] {𝔖 : LocalisedSetting he R he' R'} {hG : G.LieInput} {e₁ : ℕ} {he₁ : e₁ ≤ e'}
  {S₁ : SeqDom} {V' : Config N (SequenceAverages.N0 S₁)} {J' : Form1 N (SequenceAverages.N0 S₁)} {y : Bp S₁}
  {βd t τ T δ ω : ℝ} {U : SupportField G 𝔖.X} {W : Config N S.size} {A c : Form1 N S.size} {x : Site S.size}

/-- **The split of a field at a site** (Core, `eq:response-split`), with the bounds of the affine form and of the
rest: there is a form `g` with values in `𝔤^c`, such that `𝓡g - g` in the norm of the operators, the values of `c - g`
and its first differences at `x` have the factor `ω(b/a)²`. The increments of the first differences of `c - g` are at
most those of `c` and a multiple of the distance. -/
theorem LocalisedSetting.exists_affine_split [CompactSpace G.carrier] [ConnectedSpace G.carrier] {L : ℕ}
    {C : BaseConstants N L} {α₁ β γ : ℝ} {ΩD : Set (Tor (ellT S₁.L S₁.mT))} {U' : Config N (SequenceAverages.N0 S₁)}
    {X' : Form1 N (SequenceAverages.N0 S₁)} {M₁ n : ℕ} {gr : CubeGrid S.size} {Y₀ : Finset (Site S.size)}
    (hr : 𝔖.IsRefinement M₁ n gr Y₀) (hS₁ : S₁ = (𝔖.D'.reblock e₁ he₁).toSeqDom)
    (hn : S.size = SequenceAverages.N0 S₁) (hβd : β = (1 + βd) / 2) (h : HasBaseOperators hG C S₁ ΩD U' X' J' α₁ β γ)
    (hU' : LatticeKappa.IsGField G U') (hβ : 0 < β) (hβ₁ : β < 1)
    (hΩ : ∀ z : Site S.size, S₁.ef (z.cast hn) ∈ ΩD ↔ z ∈ 𝔖.Y)
    (hV : AverageHolo.moveC U' (truncD S₁ (S₁.ef ⁻¹' ΩD) X') = V')
    (hV' : V' = (𝔖.cutConfig (U.extend 1).toConfig A).cast hn) (hJ' : J' = (𝔖.cutCurrent hG W).cast hn)
    (hy : y.1 = SmallFieldBlocks.bc S₁.toDomSeq (x.cast hn)) (hRM : S.L ≤ R * S.L ^ e)
    (hRM' : 10 * S.L ≤ R' * S.L ^ e') (hcol : 𝔖.D'.HasCollar 𝔖.Y) (hδ : 0 < δ) (hδθ : 5 * δ / 4 ≤ C.θ / 2)
    (hδθ' : 2 * δ ≤ C.θ / 2) (hlog : 8 * Real.log S.L ≤ δ * (R * (S.L : ℝ) ^ e))
    (hlog' : 8 * Real.log S.L ≤ δ * (R' * (S.L : ℝ) ^ e')) (hsize : 4 * S.L ^ S.k ≤ S.size) (hT : 0 ≤ T) (ht : 0 ≤ t)
    (ht₁ : t ≤ 1 / 4) (htN : √N * ((S.L : ℝ) ^ 2 * t) ≤ 1 / 512) (hτ : 0 ≤ τ) (hτ₁ : τ ≤ 1)
    (hτL : (S.L : ℝ) ^ 2 * τ ≤ 1 / 32) (hτN : (S.L : ℝ) ^ 2 * τ ≤ 1 / (48 * √N))
    (hsm : √N * ((S.L : ℝ) ^ 2 * ((S.L : ℝ) ^ 2 * t + 10 * τ)) ≤ 1 / 512) (hU : IsReferenceField 𝔖 hG t U)
    (hW : IsBaseRep 𝔖 hG βd τ (U.extend 1).toConfig A W) (hcm : ∀ b ∈ bondsIn 𝔖.X, c b.1 b.2 ∈ G.lieC) (hx : x ∈ 𝔖.Y)
    (hc : 𝔖.weightedUnitNorm δ (U.extend 1).toConfig c x ≤ T) (hω : 𝔖.D'.spacingAt x / 𝔖.D.spacingAt x ≤ ω)
    (hD : ∀ g, 𝔖.IsAffineFormAt G (U.extend 1).toConfig c x T g → ∀ w ∈ 𝔖.plusSites,
      d1 x w ≤ S.L ^ 𝔖.D.toDomSeq.sc x → ∀ κ ν, 𝔖.D.spacingAt x ^ 2 *
        ‖Dfw (S.spacing 0 : ℂ) (U.extend 1).toConfig ν (fun y ↦ c κ y - g κ y) w‖ ≤
          ω * (1 + S.spacing 0 * d1 x w / 𝔖.D'.spacingAt x) * Real.exp (5 * δ / 4 * 𝔖.D'.siteDist x w) *
            (((S.L : ℝ) ^ 2 + 620) * T)) :
    ∃ g : Form1 N S.size, (∀ μ z, g μ z ∈ G.lieC) ∧
      retainedDivergenceOperatorResponseNorm V' (WalkFamilies.pfWeight S₁ (2 * δ) y) β
        (responseOperator hG ΩD V' J' (piF1 hG (S₁.ef ⁻¹' ΩD) (g.cast hn)) - piF1 hG (S₁.ef ⁻¹' ΩD) (g.cast hn)) ≤
          (|affineResponseConstant C β δ S₁| + affineRestConstant S.L δ * ((S.L : ℝ) ^ 2 + 620) + 216) *
            (ω * (𝔖.D'.spacingAt x / 𝔖.D.spacingAt x) ^ 2 * T) ∧
      (∀ z ∈ 𝔖.Y, ∀ κ, 𝔖.D'.spacingAt z * ‖c κ z - g κ z‖ ≤
        (|affineResponseConstant C β δ S₁| + affineRestConstant S.L δ * ((S.L : ℝ) ^ 2 + 620) + 216) *
          (ω * (𝔖.D'.spacingAt x / 𝔖.D.spacingAt x) ^ 2 * T) * Real.exp (2 * δ * 𝔖.D'.siteDist x z)) ∧
      (∀ i, 𝔖.D'.spacingAt x ^ 2 * ‖gradU (S.spacing 0 : ℂ) (U.extend 1).toConfig (c - g) i x‖ ≤
        (|affineResponseConstant C β δ S₁| + affineRestConstant S.L δ * ((S.L : ℝ) ^ 2 + 620) + 216) *
          (ω * (𝔖.D'.spacingAt x / 𝔖.D.spacingAt x) ^ 2 * T)) ∧
      ∀ x' γ', IsShortest x x' γ' → 𝔖.D.spacingAt x ^ 2 * gradIncrement (U.extend 1).toConfig (c - g) x x' γ' ≤
        𝔖.D.spacingAt x ^ 2 * gradIncrement (U.extend 1).toConfig c x x' γ' +
          620 * (S.spacing 0 * d1 x x' / 𝔖.D.spacingAt x) * T := by
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.L_pos
  have ha₀ := S.spacing_pos 0
  have ha := 𝔖.D.spacingAt_pos x
  have hb := 𝔖.D'.spacingAt_pos x
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = 𝔖.D'.spacingAt x / 𝔖.D.spacingAt x := ⟨_, rfl⟩
  have hq₀ : 0 < q := by rw [hq]; positivity
  have hω₀ : 0 < ω := hq₀.trans_le (hq ▸ hω)
  obtain ⟨Kr, hKr⟩ : ∃ Kr : ℝ, Kr = affineRestConstant S.L δ * ((S.L : ℝ) ^ 2 + 620) := ⟨_, rfl⟩
  have hKr₀ : 0 ≤ Kr := by
    have h₁ : 0 ≤ polyExpSup 2 (3 * δ / 8) := zero_le_one.trans (one_le_polyExpSup 2 (by positivity))
    rw [hKr]; unfold affineRestConstant; positivity
  have hKa := abs_nonneg (affineResponseConstant C β δ S₁)
  have hF : 0 ≤ ω * q ^ 2 * T := by positivity
  rw [← hq, ← hKr]
  rw [← hq] at hω
  by_cases h6 : 6 ≤ S.L ^ 𝔖.D.toDomSeq.sc x
  · -- the affine form
    have hN : unitNorm (U.extend 1).toConfig c (𝔖.D.spacingAt x) x ≤ T := by
      have h₁ := (LocalisedSetting.le_weightedUnitNorm (δ := δ) (U := (U.extend 1).toConfig) (c := c) (x := x)
        (𝔖.Y_subset_plusSites hx)).trans hc
      rwa [𝔖.D'.siteDist_self, mul_zero, Real.exp_zero, one_mul] at h₁
    obtain ⟨g, hg⟩ := hU.exists_isAffineFormAt ht₁ hsize hcm hx h6 hN
    have hsize₁ : 1 < S.size := by
      have h₁ : 1 ≤ S.L ^ S.k := Nat.one_le_pow _ _ S.L_pos
      omega
    refine ⟨g, hg.mem_lieC, ?_, fun z hz κ ↦ ?_, fun i ↦ ?_, fun x' γ' hγ' ↦ ?_⟩
    · have h₁ := hg.response_sub_le hS₁ hn hβd h hU' hβ hβ₁ hΩ hV hV' rfl hJ' hy hRM hRM' hcol hδ.le hδθ hlog hlog' h6
        hsize₁ hT ht (by linarith only [ht₁]) htN hτ hτ₁ hτL hτN hsm hU hW
      rw [← hq] at h₁
      refine h₁.trans ?_
      have h₂ : q ^ 3 * T ≤ ω * q ^ 2 * T := by
        have h₃ : q ^ 3 * T = q * q ^ 2 * T := by ring
        rw [h₃]; gcongr
      have h₃ : affineResponseConstant C β δ S₁ * (q ^ 3 * T) ≤ |affineResponseConstant C β δ S₁| * (ω * q ^ 2 * T) :=
        mul_le_mul (le_abs_self _) h₂ (by positivity) hKa
      have h₄ : 0 ≤ Kr * (ω * q ^ 2 * T) := mul_nonneg hKr₀ hF
      linarith only [h₃, h₄, hF]
    · have h₁ := hg.spacing_mul_norm_rest_le hr hcol hx hT hδ hlog hlog' hc (ω := ω) (M := ((S.L : ℝ) ^ 2 + 620) * T)
        (le_mul_of_one_le_left hT (by linarith only [sq_nonneg (S.L : ℝ)])) (by rw [← hq]; exact hω) (hD g hg) hz κ
      rw [← hq] at h₁
      refine h₁.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
      have h₂ : affineRestConstant S.L δ * (ω * q ^ 2 * (((S.L : ℝ) ^ 2 + 620) * T)) = Kr * (ω * q ^ 2 * T) := by
        rw [hKr]; ring
      rw [h₂]
      have h₃ : 0 ≤ |affineResponseConstant C β δ S₁| * (ω * q ^ 2 * T) := mul_nonneg hKa hF
      linarith only [h₃, hF]
    · have h₁ : gradU (S.spacing 0 : ℂ) (U.extend 1).toConfig (c - g) i x = 0 := by
        have h₂ : gradU (S.spacing 0 : ℂ) (U.extend 1).toConfig (c - g) i x =
            Dfw (S.spacing 0 : ℂ) (U.extend 1).toConfig i.1 (c i.2) x -
              Dfw (S.spacing 0 : ℂ) (U.extend 1).toConfig i.1 (g i.2) x :=
          Dfw_fun_sub_apply _ _ i.1 (c i.2) (g i.2) x
        rw [h₂, hg.Dfw_eq i.2 i.1, sub_self]
      rw [h₁, norm_zero, mul_zero]
      positivity
    · have h₁ : gradIncrement (U.extend 1).toConfig g x x' γ' ≤
          620 * (S.spacing 0 * d1 x x' / 𝔖.D.spacingAt x) * T / 𝔖.D.spacingAt x ^ 2 := by
        unfold gradIncrement
        refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_
        rw [le_div_iff₀' (by positivity)]
        exact hg.increment_le hγ' i.2 i.1
      rw [le_div_iff₀' (by positivity)] at h₁
      have h₂ := mul_le_mul_of_nonneg_left (gradIncrement_sub_le (U := (U.extend 1).toConfig) (c := c) (c' := g)
        (x := x) (z := x') (γ := γ')) (sq_nonneg (𝔖.D.spacingAt x))
      linarith only [h₁, h₂]
  · -- a small unit
    have hq6 : 1 ≤ 6 * q := by
      have h₁ : 𝔖.D.spacingAt x = (S.L : ℝ) ^ 𝔖.D.toDomSeq.sc x * S.spacing 0 := S.spacing_eq_pow_mul _
      have h₂ : (S.L : ℝ) ^ 𝔖.D.toDomSeq.sc x ≤ 6 := by exact_mod_cast (not_le.1 h6).le
      have h₃ : S.spacing 0 ≤ 𝔖.D'.spacingAt x := S.spacing_monotone (Nat.zero_le _)
      rw [hq, ← mul_div_assoc, le_div_iff₀ ha, one_mul, h₁]
      exact mul_le_mul h₂ h₃ ha₀.le (by norm_num)
    have hω6 : 1 ≤ 6 * ω := hq6.trans (mul_le_mul_of_nonneg_left hω (by norm_num))
    have h216 : T ≤ 216 * (ω * q ^ 2 * T) := by
      have h₁ : 1 ≤ (6 * ω) * (6 * q) ^ 2 := one_le_mul_of_one_le_of_one_le hω6 (one_le_pow₀ hq6)
      have h₂ := mul_le_mul_of_nonneg_right h₁ hT
      linarith only [h₂]
    have hsum : T ≤ (|affineResponseConstant C β δ S₁| + Kr + 216) * (ω * q ^ 2 * T) := by
      have h₁ : 0 ≤ |affineResponseConstant C β δ S₁| * (ω * q ^ 2 * T) := mul_nonneg hKa hF
      have h₂ : 0 ≤ Kr * (ω * q ^ 2 * T) := mul_nonneg hKr₀ hF
      linarith only [h₁, h₂, h216]
    have hterm : ∀ z ∈ 𝔖.plusSites, unitNorm (U.extend 1).toConfig c (𝔖.D.spacingAt z) z ≤
        Real.exp (δ * 𝔖.D'.siteDist x z) * T := fun z hz ↦ by
      have h₁ := (LocalisedSetting.le_weightedUnitNorm (δ := δ) (U := (U.extend 1).toConfig) (c := c) (x := x)
        hz).trans hc
      rwa [neg_mul, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)] at h₁
    refine ⟨0, fun _ _ ↦ (G.lieCSubmodule hG).zero_mem, ?_, fun z hz κ ↦ ?_, fun i ↦ ?_, fun x' γ' _ ↦ ?_⟩
    · have hRM₁ : 10 * (S₁.L : ℝ) ≤ ((S₁.R * S₁.L ^ S₁.mM : ℕ) : ℝ) := by
        have h₁ : S₁.R * S₁.L ^ S₁.mM = R' * S.L ^ e' := by
          rw [hS₁]; exact DomainSeq.reblock_mul_pow S he₁ R'
        have h₂ : S₁.L = S.L := by rw [hS₁]; rfl
        rw [h₁, h₂]; exact_mod_cast hRM'
      have h₁ := h.response_seen_le hRM₁ hβ.le hβ₁.le (κ := 2 * δ) (m := 0) (by positivity) hδθ' le_rfl (x.cast hn)
        (f := 0) fun i z ↦ by simp
      have hyx : y = ⟨SmallFieldBlocks.bc S₁.toDomSeq (x.cast hn), SFBounds.bc_mem_detB S₁ (x.cast hn)⟩ :=
        Subtype.ext hy
      rw [hV, ← hyx, mul_zero] at h₁
      have h₂ : (0 : Form1 N S.size).cast hn = 0 := by
        funext κ z
        obtain ⟨z, rfl⟩ : ∃ z₀ : Site S.size, z₀.cast hn = z := ⟨Site.cast hn.symm z, Site.cast_cast_symm _ _⟩
        rw [Form1.cast_apply_cast]; rfl
      rw [h₂, map_zero, sub_zero]
      exact h₁.trans (hT.trans hsum)
    · have h₁ := hterm z (𝔖.Y_subset_plusSites hz)
      have h₂ : 𝔖.D.spacingAt z * ‖c κ z‖ ≤ unitNorm (U.extend 1).toConfig c (𝔖.D.spacingAt z) z := by
        have hz' := 𝔖.D.spacingAt_pos z
        unfold unitNorm
        have h₃ := mul_le_mul_of_nonneg_left (norm_le_pi_norm (fun μ ↦ c μ z) κ) hz'.le
        have h₄ : 0 ≤ 𝔖.D.spacingAt z ^ 2 * ‖fun i ↦ gradU (S.spacing 0 : ℂ) (U.extend 1).toConfig c i z‖ := by
          positivity
        linarith only [h₃, h₄]
      have h₃ : c κ z - (0 : Form1 N S.size) κ z = c κ z := sub_zero _
      rw [h₃]
      refine (mul_le_mul_of_nonneg_right (𝔖.spacingAt_le z) (norm_nonneg _)).trans ((h₂.trans h₁).trans ?_)
      rw [mul_comm]
      have h₄ : Real.exp (δ * 𝔖.D'.siteDist x z) ≤ Real.exp (2 * δ * 𝔖.D'.siteDist x z) :=
        Real.exp_le_exp.2 (by have h₅ := mul_nonneg hδ.le (𝔖.D'.siteDist_nonneg x z); linarith only [h₅])
      exact mul_le_mul hsum h₄ (Real.exp_pos _).le (hT.trans hsum)
    · rw [sub_zero]
      have h₁ := hterm x (𝔖.Y_subset_plusSites hx)
      rw [𝔖.D'.siteDist_self, mul_zero, Real.exp_zero, one_mul] at h₁
      refine le_trans ?_ (h₁.trans hsum)
      unfold unitNorm
      have h₂ := norm_le_pi_norm (fun i : Fin 4 × Fin 4 ↦ gradU (S.spacing 0 : ℂ) (U.extend 1).toConfig c i x) i
      have h₃ : 0 ≤ 𝔖.D.spacingAt x * ‖fun μ ↦ c μ x‖ := by positivity
      have h₄ : 𝔖.D'.spacingAt x ^ 2 * ‖gradU (S.spacing 0 : ℂ) (U.extend 1).toConfig c i x‖ ≤
          𝔖.D.spacingAt x ^ 2 * ‖fun i ↦ gradU (S.spacing 0 : ℂ) (U.extend 1).toConfig c i x‖ := by
        have h₅ := 𝔖.spacingAt_le x
        gcongr
      linarith only [h₃, h₄]
    · rw [sub_zero]
      have h₁ : 0 ≤ 620 * (S.spacing 0 * d1 x x' / 𝔖.D.spacingAt x) * T := by positivity
      linarith only [h₁]

end CoreLean.WilsonLoop
