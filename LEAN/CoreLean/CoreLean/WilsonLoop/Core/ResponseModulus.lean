module

public import CoreLean.WilsonLoop.Core.LiftAtSite

/-!
# The modulus of the first differences of the response

The response `𝓡c` to a form `c` at a base satisfies `N(𝓡c; x) ≤ C n_c(x)` by `lem:collar-response`(i).  Here
the first differences of `𝓡c` satisfy the Hölder condition of `eq:base` at `x`, with the factor `a(x)b(x)` and the
exponent `½(1 + β_d)`, without a condition on the first differences of `c`.

## Main statements

* `CoreLean.WilsonLoop.LocalisedSetting.response_modulus_le`.

## References

* Core `eq:base-minimiser`, the third condition of `eq:base`, `lem:collar-flow`, the continuity argument.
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
  {J' : Form1 N (SequenceAverages.N0 S₁)} {βd τ δ : ℝ} {U W : Config N S.size}
  {A c res : Form1 N S.size} {x : Site S.size}

/-- The constant of the modulus of the response, for the block size `L`. -/
def responseModulusConstant {L : ℕ} (C : BaseConstants N L) (δ : ℝ) : ℝ :=
  11 * ((L : ℝ) ^ 2 * Real.exp (5 * δ / 4 * (11 * L)) *
    (2 * C.Bd * ((L : ℝ) ^ 3 * Real.exp (C.P.rate * L)) * Real.exp (5 * δ / 4 * (8 * L)) * (L : ℝ) ^ 2)) +
  (5 * ((L : ℝ) ^ 2 * Real.exp (5 * δ / 4 * (3 * L))) + 1)

/-- **The modulus of the response at a site** (Core, `eq:base-minimiser`), for the operators on a lattice `S₁`. -/
theorem LocalisedSetting.response_modulus_le [NeZero R] {L : ℕ} {C : BaseConstants N L} {α₁ β γ : ℝ}
    {ΩD : Set (Tor (ellT S₁.L S₁.mT))} {U' : Config N (SequenceAverages.N0 S₁)}
    {X' : Form1 N (SequenceAverages.N0 S₁)} (hSL : S.L = L)
    (hS₁ : S₁ = (𝔖.D'.reblock e₁ he₁).toSeqDom) (hn : S.size = SequenceAverages.N0 S₁)
    (h : HasBaseOperators hG C S₁ ΩD U' X' J' α₁ β γ) (hβ : 0 ≤ β) (hβ₁ : β ≤ 1)
    (hΩ : ∀ z : Site S.size, S₁.ef (z.cast hn) ∈ ΩD ↔ z ∈ 𝔖.Y)
    (hV : AverageHolo.moveC U' (truncD S₁ (S₁.ef ⁻¹' ΩD) X') = V')
    (hV' : V' = (𝔖.cutConfig U A).cast hn)
    (hres : res = (continuedResponseOperator hG ΩD V' J' (c.cast hn)).cast hn.symm)
    (hRM' : 10 * S.L ≤ R' * S.L ^ e') (hcol : 𝔖.D'.HasCollar 𝔖.Y) (hδ : 0 ≤ δ) (hδθ : δ ≤ C.θ / 4)
    (hlog : 8 * Real.log S.L ≤ δ * (R * (S.L : ℝ) ^ e))
    (hlog' : 8 * Real.log S.L ≤ δ * (R' * (S.L : ℝ) ^ e')) (hτ : 0 ≤ τ)
    (hτL : (S.L : ℝ) ^ 2 * τ ≤ 1 / 32) (hU : LatticeKappa.IsGField G U)
    (hW : IsBaseRep 𝔖 hG βd τ U A W) (hx : x ∈ 𝔖.Y) :
    ∀ x' ∈ 𝔖.X, ∀ γ', IsShortest x x' γ' → d1 x x' ≤ S.L ^ 𝔖.D'.toDomSeq.sc x →
      𝔖.D.spacingAt x * 𝔖.D'.spacingAt x * gradIncrement U res x x' γ' ≤
        responseModulusConstant C δ * 𝔖.weightedUnitNorm δ U c x *
          ((d1 x x' : ℝ) / S.L ^ 𝔖.D'.toDomSeq.sc x) ^ β := by
  classical
  subst hSL
  have hspac : ∀ v : Site S.size, vectorBlockSpacing S₁ (v.cast hn) = 𝔖.D'.spacingAt v := by
    subst hS₁
    exact fun v ↦ ((𝔖.D'.reblock e₁ he₁).spacingAt_eq_vectorBlockSpacing v).symm
  have hscS : ∀ v : Site S.size, S₁.toDomSeq.sc (v.cast hn) = 𝔖.D'.toDomSeq.sc v := by
    subst hS₁
    exact fun v ↦ (𝔖.D'.reblock e₁ he₁).sc_toSeqDom_cast v
  have hdF : ∀ v w : Site S.size, S₁.dF (v.cast hn) (w.cast hn) = 𝔖.D'.siteDist v w := by
    subst hS₁
    exact fun v w ↦ DomainSeq.dF_reblock_cast he₁ 𝔖.D' v w
  have hback : ∀ z : Site (SequenceAverages.N0 S₁), ∃ z₀ : Site S.size, z₀.cast hn = z := fun z ↦
    ⟨Site.cast hn.symm z, Site.cast_cast_symm _ _⟩
  have hL₁ : S₁.L = S.L := by rw [hS₁]; rfl
  have hRM₁ : 10 * (S₁.L : ℝ) ≤ ((S₁.R * S₁.L ^ S₁.mM : ℕ) : ℝ) := by
    have k₁ : S₁.R * S₁.L ^ S₁.mM = R' * S.L ^ e' := by
      rw [hS₁]; exact DomainSeq.reblock_mul_pow S he₁ R'
    rw [k₁, hL₁]; exact_mod_cast hRM'
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.L_pos
  have hθ := C.θ_pos
  have hBd : 0 ≤ C.Bd := zero_le_one.trans C.one_le_Bd
  obtain ⟨n, hn'⟩ : ∃ n : ℝ, n = 𝔖.weightedUnitNorm δ U c x := ⟨_, rfl⟩
  have hn₀ : 0 ≤ n := by rw [hn']; exact LocalisedSetting.weightedUnitNorm_nonneg
  -- the unit and the spacing
  obtain ⟨a, ha'⟩ : ∃ a : ℝ, a = 𝔖.D.spacingAt x := ⟨_, rfl⟩
  obtain ⟨b, hb'⟩ : ∃ b : ℝ, b = 𝔖.D'.spacingAt x := ⟨_, rfl⟩
  have ha : 0 < a := by rw [ha']; exact 𝔖.D.spacingAt_pos x
  have hb : 0 < b := by rw [hb']; exact 𝔖.D'.spacingAt_pos x
  have hba : b ≤ a := by rw [ha', hb']; exact 𝔖.spacingAt_le x
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = b / a := ⟨_, rfl⟩
  have hq₀ : 0 < q := by rw [hq]; positivity
  have hbq : b = q * a := by rw [hq]; field_simp
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = 5 * δ / 4 := ⟨_, rfl⟩
  have hκ₀ : 0 ≤ κ := by rw [hκ]; positivity
  -- the values of `c`
  have hN : ∀ z ∈ 𝔖.plusSites, unitNorm U c (𝔖.D.spacingAt z) z ≤
      Real.exp (δ * 𝔖.D'.siteDist x z) * n := fun z hz ↦ by
    have k₁ := (LocalisedSetting.weightedUnitNorm_le_iff hn₀).1 hn'.symm.le z hz
    have k₂ := mul_le_mul_of_nonneg_left k₁ (Real.exp_pos (δ * 𝔖.D'.siteDist x z)).le
    rwa [← mul_assoc, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, one_mul] at k₂
  have hval : ∀ z ∈ 𝔖.plusSites, ∀ μ, 𝔖.D'.spacingAt z * ‖c μ z‖ ≤
      (S.L : ℝ) ^ 2 * q * n * Real.exp (κ * 𝔖.D'.siteDist x z) := fun z hz μ ↦ by
    have haz := 𝔖.D.spacingAt_pos z
    have hbz := 𝔖.D'.spacingAt_pos z
    have k₁ : 𝔖.D.spacingAt z * ‖c μ z‖ ≤ Real.exp (δ * 𝔖.D'.siteDist x z) * n := by
      refine le_trans ?_ (hN z hz)
      unfold unitNorm
      have j₁ := mul_le_mul_of_nonneg_left (norm_le_pi_norm (fun μ ↦ c μ z) μ) haz.le
      have j₂ : 0 ≤ 𝔖.D.spacingAt z ^ 2 * ‖fun i ↦ gradU (S.spacing 0 : ℂ) U c i z‖ := by positivity
      linarith only [j₁, j₂]
    have k₂ := 𝔖.spacing_ratio_le hδ hlog hlog' x z
    rw [← ha', ← hb', ← hq] at k₂
    have k₃ : Real.exp (κ * 𝔖.D'.siteDist x z) =
        Real.exp (δ / 4 * 𝔖.D'.siteDist x z) * Real.exp (δ * 𝔖.D'.siteDist x z) := by
      rw [← Real.exp_add, hκ]; congr 1; ring
    calc 𝔖.D'.spacingAt z * ‖c μ z‖
        = 𝔖.D'.spacingAt z / 𝔖.D.spacingAt z * (𝔖.D.spacingAt z * ‖c μ z‖) := by field_simp
      _ ≤ (S.L : ℝ) ^ 2 * Real.exp (δ / 4 * 𝔖.D'.siteDist x z) * q *
          (Real.exp (δ * 𝔖.D'.siteDist x z) * n) := mul_le_mul k₂ k₁ (by positivity) (by positivity)
      _ = _ := by rw [k₃]; ring
  -- the restriction to the bonds of `Y`
  obtain ⟨p, hp⟩ : ∃ p : Form1 N S.size, p = fun μ z ↦
      if z ∈ 𝔖.Y ∧ z + unit S.size μ ∈ 𝔖.Y then c μ z else 0 := ⟨_, rfl⟩
  have hpin : ∀ μ z, z ∈ 𝔖.Y → z + unit S.size μ ∈ 𝔖.Y → p μ z = c μ z := fun μ z hz hz' ↦ by
    rw [hp]; exact ite_eq_left ⟨hz, hz'⟩
  have hpval : ∀ μ z, 𝔖.D'.spacingAt z * ‖p μ z‖ ≤
      (S.L : ℝ) ^ 2 * q * n * Real.exp (κ * 𝔖.D'.siteDist x z) := fun μ z ↦ by
    by_cases hz : z ∈ 𝔖.Y ∧ z + unit S.size μ ∈ 𝔖.Y
    · rw [hpin μ z hz.1 hz.2]; exact hval z (𝔖.Y_subset_plusSites hz.1) μ
    · have k₁ : p μ z = 0 := by rw [hp]; exact ite_eq_right hz
      rw [k₁, norm_zero, mul_zero]; positivity
  have hpcast : Form1.restrictOn (fun z ↦ S₁.ef z ∈ ΩD) (c.cast hn) = p.cast hn := by
    funext μ z
    obtain ⟨z, rfl⟩ := hback z
    rw [Form1.cast_apply_cast]
    by_cases hz : z ∈ 𝔖.Y ∧ z + unit S.size μ ∈ 𝔖.Y
    · rw [Form1.restrictOn_apply_of_mem _ ⟨(hΩ z).2 hz.1, by
        rw [← Site.cast_add_unit]; exact (hΩ _).2 hz.2⟩, Form1.cast_apply_cast, hpin μ z hz.1 hz.2]
    · rw [Form1.restrictOn_apply_of_notMem _ fun k₁ ↦ hz ⟨(hΩ z).1 k₁.1, (hΩ _).1 (by
        rw [Site.cast_add_unit]; exact k₁.2)⟩, hp]
      exact (ite_eq_right hz).symm
  -- the response to the restriction
  obtain ⟨F, hF⟩ : ∃ F : Form1 N S.size,
      F = (responseOperator hG ΩD V' J' (p.cast hn)).cast hn.symm := ⟨_, rfl⟩
  have hFcast : F.cast hn = responseOperator hG ΩD V' J' (p.cast hn) := by
    funext μ z
    rw [hF, Form1.cast_apply_eq, Form1.cast_apply_eq, Site.cast_cast_symm]
  have hsplit : res = F - (p - c) := by
    funext μ z
    have k₁ : continuedResponseOperator hG ΩD V' J' (c.cast hn) =
        responseOperator hG ΩD V' J' (p.cast hn) - p.cast hn + c.cast hn := by
      rw [← hpcast]; rfl
    have k₂ : res μ z = (continuedResponseOperator hG ΩD V' J' (c.cast hn)) μ (z.cast hn) := by
      rw [hres]; exact Form1.cast_apply_eq hn.symm _ μ z
    have k₃ : F μ z = (responseOperator hG ΩD V' J' (p.cast hn)) μ (z.cast hn) := by
      rw [hF]; exact Form1.cast_apply_eq hn.symm _ μ z
    rw [k₂, k₁]
    simp only [Pi.add_apply, Pi.sub_apply, Form1.cast_apply_cast]
    rw [k₃]; abel
  obtain ⟨y, hy⟩ : ∃ y : Bp S₁, y = ⟨SmallFieldBlocks.bc S₁.toDomSeq (x.cast hn),
    SFBounds.bc_mem_detB S₁ (x.cast hn)⟩ := ⟨_, rfl⟩
  have hm₀ : 0 ≤ (S.L : ℝ) ^ 2 * q * n := by positivity
  obtain ⟨R₀, hR₀⟩ : ∃ R₀ : ℝ, R₀ = 2 * C.Bd * ((S.L : ℝ) ^ 3 * Real.exp (C.P.rate * S.L)) *
    Real.exp (κ * (8 * S.L)) := ⟨_, rfl⟩
  have hR₀₀ : 0 ≤ R₀ := by rw [hR₀]; positivity
  have hresp : retainedDivergenceOperatorResponseNorm V' (WalkFamilies.pfWeight S₁ κ y) β (F.cast hn) ≤
      R₀ * ((S.L : ℝ) ^ 2 * q * n) := by
    have k₁ := h.response_seen_le hRM₁ hβ hβ₁ (κ := κ) (m := (S.L : ℝ) ^ 2 * q * n) hκ₀
      (by rw [hκ]; linarith only [hδθ, hδ, hθ]) hm₀ (x.cast hn) (f := p.cast hn) fun i z ↦ by
        obtain ⟨z, rfl⟩ := hback z
        rw [hspac, hdF, Form1.cast_apply_cast]
        exact hpval i z
    unfold retainedAverageWeightLoss at k₁
    rw [hV, ← hy, hL₁, ← hR₀] at k₁
    rw [hFcast]; exact k₁
  obtain ⟨-, n₂⟩ := hW.site_bounds_of_responseNorm_le hU hS₁ hn hV' (by rw [hy])
    (fun hπ hd Z ↦ by rw [← hV]; exact h.norm_Ad_hol_le hπ hd Z) hcol hRM' hκ₀ hβ hβ₁ hτ hτL hx
    (mul_nonneg hR₀₀ hm₀) hresp
  obtain ⟨K₁, hK₁⟩ : ∃ K₁ : ℝ, K₁ = 11 * ((S.L : ℝ) ^ 2 * Real.exp (κ * (11 * S.L)) *
    (R₀ * (S.L : ℝ) ^ 2)) := ⟨_, rfl⟩
  have hK₁₀ : 0 ≤ K₁ := by rw [hK₁]; positivity
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = (S.L : ℝ) ^ 2 * Real.exp (κ * (3 * S.L)) := ⟨_, rfl⟩
  have hE₀ : 0 ≤ E := by rw [hE]; positivity
  have hconst : responseModulusConstant C δ = K₁ + (5 * E + 1) := by
    unfold responseModulusConstant
    rw [hK₁, hE, hR₀, hκ]
  intro x' hx' γ' hγ' hd
  rw [hconst, ← hn', ← ha', ← hb']
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = ((d1 x x' : ℝ) / S.L ^ 𝔖.D'.toDomSeq.sc x) ^ β := ⟨_, rfl⟩
  have hs₀ : 0 ≤ s := by rw [hs]; positivity
  have hFinc : a * b * gradIncrement U F x x' γ' ≤ K₁ * n * s := by
    have k₁ := n₂ x' γ' hγ' hd
    rw [← hb', ← hs] at k₁
    have k₂ : b ^ 2 * gradIncrement U F x x' γ' = q * (a * b * gradIncrement U F x x' γ') := by
      rw [sq]; nth_rw 1 [hbq]; ring
    rw [k₂] at k₁
    refine le_of_mul_le_mul_left (k₁.trans_eq ?_) hq₀
    rw [hK₁]; ring
  rw [← hs]
  rcases Nat.eq_zero_or_pos (𝔖.D'.toDomSeq.sc x) with hsc | hsc
  · -- the spacing `a₀`
    rcases Nat.eq_zero_or_pos (d1 x x') with h0 | h0
    · rw [gradIncrement_of_d1_eq_zero hγ' h0, mul_zero]; positivity
    have hd₁ : d1 x x' ≤ 1 := by rwa [hsc, pow_zero] at hd
    have hs₁ : s = 1 := by
      have k₁ : d1 x x' = 1 := by omega
      rw [hs, hsc, pow_zero, k₁, Nat.cast_one, div_one, Real.one_rpow]
    have hb₀ : b = S.spacing 0 := by
      have k₁ : 𝔖.D'.spacingAt x = (S.L : ℝ) ^ 𝔖.D'.toDomSeq.sc x * S.spacing 0 :=
        S.spacing_eq_pow_mul _
      rw [hb', k₁, hsc, pow_zero, one_mul]
    have hdist : ∀ z : Site S.size, d1 x z ≤ 3 → 𝔖.D'.siteDist x z ≤ 3 * S.L := fun z hz ↦ by
      have k₁ := dF_le_of_d1_le (S := S₁) hRM₁ (x := Site.cast hn x) (z := Site.cast hn z) (by
        rw [CoreLean.Blocks.d1_cast hn x z, hscS, hsc, pow_zero, mul_one]; exact hz)
      rwa [hdF, hL₁] at k₁
    have hexp : ∀ z, d1 x z ≤ 3 → Real.exp (κ * 𝔖.D'.siteDist x z) ≤ Real.exp (κ * (3 * S.L)) :=
      fun z hz ↦ Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hdist z hz) hκ₀)
    -- the restriction
    have hpinc : a * b * gradIncrement U p x x' γ' ≤ 4 * E * n := by
      have k₁ := (reference_bounds_of_values (S := S) hU (E := p) (x := x) (M := q * (E * n)) (β := β)
        (fun μ z hz ↦ by
          have j₁ : S.spacing 0 ≤ 𝔖.D'.spacingAt z := S.spacing_monotone (Nat.zero_le _)
          refine (mul_le_mul_of_nonneg_right j₁ (norm_nonneg _)).trans ((hpval μ z).trans ?_)
          refine (mul_le_mul_of_nonneg_left (hexp z (by omega)) hm₀).trans_eq ?_
          rw [hE]; ring)).2 x' γ' hγ' hd₁
      have k₂ : (d1 x x' : ℝ) ^ β = 1 := by
        rw [(by omega : d1 x x' = 1), Nat.cast_one, Real.one_rpow]
      rw [k₂, mul_one, ← hb₀] at k₁
      refine le_of_mul_le_mul_left ?_ hq₀
      have k₃ : q * (a * b * gradIncrement U p x x' γ') = b ^ 2 * gradIncrement U p x x' γ' := by
        rw [sq]; nth_rw 2 [hbq]; ring
      rw [k₃]; linarith only [k₁]
    -- the form itself
    have hcinc : a * b * gradIncrement U c x x' γ' ≤ (E + 1) * n := by
      have hxp : x ∈ 𝔖.plusSites := 𝔖.Y_subset_plusSites hx
      have hxp' : x' ∈ 𝔖.plusSites := by
        refine LocalisedSetting.mem_plusSites.2 ⟨hx', ?_⟩
        refine (Blocks.infDinf_le (S := 𝔖.Y) (x := x') hx).trans ?_
        have k₁ : dinf x' x ≤ 1 := by rw [dinf_comm]; exact (dinf_le_d1 x x').trans hd₁
        exact_mod_cast k₁
      have ha₁ := 𝔖.D.spacingAt_pos x'
      have k₁ : a ^ 2 * ‖fun i ↦ gradU (S.spacing 0 : ℂ) U c i x‖ ≤ n := by
        have j₁ := hN x hxp
        rw [𝔖.D'.siteDist_self, mul_zero, Real.exp_zero, one_mul, ← ha'] at j₁
        refine le_trans ?_ j₁
        unfold unitNorm
        linarith only [(by positivity : 0 ≤ a * ‖fun μ ↦ c μ x‖)]
      have k₂ : a ^ 2 * ‖fun i ↦ gradU (S.spacing 0 : ℂ) U c i x'‖ ≤ E * n := by
        obtain ⟨g, hg⟩ : ∃ g : ℝ, g = ‖fun i ↦ gradU (S.spacing 0 : ℂ) U c i x'‖ := ⟨_, rfl⟩
        have hg₀ : 0 ≤ g := by rw [hg]; exact norm_nonneg _
        have j₁ : 𝔖.D.spacingAt x' ^ 2 * g ≤ Real.exp (δ * 𝔖.D'.siteDist x x') * n := by
          refine le_trans ?_ (hN x' hxp')
          unfold unitNorm
          rw [← hg]
          linarith only [(by positivity : 0 ≤ 𝔖.D.spacingAt x' * ‖fun μ ↦ c μ x'‖)]
        have j₂ := LocalisedSetting.unitAt_le_mul_exp (𝔖 := 𝔖) (δ := δ) hδ hlog x' x
        rw [𝔖.D'.siteDist_comm x' x, ← ha'] at j₂
        have j₃ := pow_le_pow_left₀ ha.le j₂ 2
        have j₄ : Real.exp (κ * 𝔖.D'.siteDist x x') =
            Real.exp (δ / 8 * 𝔖.D'.siteDist x x') ^ 2 * Real.exp (δ * 𝔖.D'.siteDist x x') := by
          rw [sq, ← Real.exp_add, ← Real.exp_add, hκ]; congr 1; ring
        rw [← hg]
        calc a ^ 2 * g ≤ (S.L * Real.exp (δ / 8 * 𝔖.D'.siteDist x x') * 𝔖.D.spacingAt x') ^ 2 * g :=
              mul_le_mul_of_nonneg_right j₃ hg₀
          _ = (S.L * Real.exp (δ / 8 * 𝔖.D'.siteDist x x')) ^ 2 * (𝔖.D.spacingAt x' ^ 2 * g) := by ring
          _ ≤ (S.L * Real.exp (δ / 8 * 𝔖.D'.siteDist x x')) ^ 2 *
              (Real.exp (δ * 𝔖.D'.siteDist x x') * n) := mul_le_mul_of_nonneg_left j₁ (sq_nonneg _)
          _ = (S.L : ℝ) ^ 2 * Real.exp (κ * 𝔖.D'.siteDist x x') * n := by rw [j₄]; ring
          _ ≤ (S.L : ℝ) ^ 2 * Real.exp (κ * (3 * S.L)) * n := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hexp x' (by omega)) (by positivity)) hn₀
          _ = E * n := by rw [hE]
      have k₃ : gradIncrement U c x x' γ' ≤ ‖fun i ↦ gradU (S.spacing 0 : ℂ) U c i x'‖ +
          ‖fun i ↦ gradU (S.spacing 0 : ℂ) U c i x‖ := by
        unfold gradIncrement
        refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ (norm_sub_le _ _).trans ?_
        rw [SmallPlaquettes.norm_Ad_unitary G (hU.hol_mem γ') _]
        exact add_le_add (norm_le_pi_norm (fun i ↦ gradU (S.spacing 0 : ℂ) U c i x') i)
          (norm_le_pi_norm (fun i ↦ gradU (S.spacing 0 : ℂ) U c i x) i)
      have k₄ : a * b * gradIncrement U c x x' γ' ≤ a ^ 2 * gradIncrement U c x x' γ' := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        rw [sq]; exact mul_le_mul_of_nonneg_left hba ha.le
      have k₅ := mul_le_mul_of_nonneg_left k₃ (sq_nonneg a)
      linarith only [k₁, k₂, k₄, k₅]
    have k₁ : gradIncrement U res x x' γ' ≤ gradIncrement U F x x' γ' +
        (gradIncrement U p x x' γ' + gradIncrement U c x x' γ') := by
      rw [hsplit]
      exact gradIncrement_sub_le.trans (add_le_add le_rfl gradIncrement_sub_le)
    have k₂ := mul_le_mul_of_nonneg_left k₁ (mul_pos ha hb).le
    rw [hs₁, mul_one] at hFinc ⊢
    linarith only [k₂, hFinc, hpinc, hcinc]
  · -- the bonds near `x` lie in `Y`
    have hYn : ∀ z, d1 x z ≤ S.L ^ 𝔖.D'.toDomSeq.sc x + 2 → z ∈ 𝔖.Y := fun z hz ↦
      LocalisedSetting.mem_Y_of_d1_le hcol hRM' hsc hz
    have hstep : ∀ (z : Site S.size) (ν : Fin 4), d1 z (z + unit S.size ν) ≤ 1 := fun z ν ↦
      d1_pend_le (s := z) (γ := [(⟨z, ν, true⟩ : Bond S.size)]) ⟨rfl, trivial⟩
    have hgrad : ∀ i z, d1 x z ≤ S.L ^ 𝔖.D'.toDomSeq.sc x →
        gradU (S.spacing 0 : ℂ) U res i z = gradU (S.spacing 0 : ℂ) U F i z := fun i z hz ↦ by
      have k₁ := (Transports.d1_triangle x z (z + unit S.size i.1)).trans (Nat.add_le_add hz (hstep z i.1))
      have k₂ := (Transports.d1_triangle x z (z + unit S.size i.2)).trans (Nat.add_le_add hz (hstep z i.2))
      have k₃ := (Transports.d1_triangle x (z + unit S.size i.1) (z + unit S.size i.1 + unit S.size i.2)).trans
        (Nat.add_le_add k₁ (hstep _ i.2))
      have k₄ : ∀ w, w ∈ 𝔖.Y → w + unit S.size i.2 ∈ 𝔖.Y → res i.2 w = F i.2 w := fun w hw hw' ↦ by
        rw [hsplit]
        simp only [Pi.sub_apply]
        rw [hpin i.2 w hw hw', sub_self, sub_zero]
      change (S.spacing 0 : ℂ)⁻¹ • (Ad (U i.1 z) (res i.2 (z + unit S.size i.1)) - res i.2 z) =
        (S.spacing 0 : ℂ)⁻¹ • (Ad (U i.1 z) (F i.2 (z + unit S.size i.1)) - F i.2 z)
      rw [k₄ z (hYn z (by omega)) (hYn _ (by omega)), k₄ _ (hYn _ (by omega)) (hYn _ k₃)]
    have hxx : d1 x x ≤ S.L ^ 𝔖.D'.toDomSeq.sc x := by rw [Transports.d1_self]; exact Nat.zero_le _
    have k₁ : gradIncrement U res x x' γ' = gradIncrement U F x x' γ' := by
      unfold gradIncrement
      simp only [hgrad _ x hxx, hgrad _ x' hd]
    rw [k₁]
    have k₂ : 0 ≤ (5 * E + 1) * n * s := by positivity
    linarith only [hFinc, k₂]

end CoreLean.WilsonLoop
