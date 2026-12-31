module

public import CoreLean.WilsonLoop.Core.AffineResponse
public import CoreLean.WilsonLoop.Core.ResponseBounds
public import CoreLean.WilsonLoop.Core.ResponseExchange
public import CoreLean.WilsonLoop.Core.TwoMovesCurl
public import CoreLean.GridVecGreen

/-!
# The response at a site

Let a field `c` be the sum of a form `g` and a rest. In Core, `lem:collar-response` the difference `𝓡c - c` of the
response is `(𝓡g - g) + 𝓡(c - g) - (c - g)`. This file bounds it at a site `x` of `Y` in the norms of the reference
field, from a bound of the first difference in the norm of the operators and from the values of the rest.

## Main statements

* `CoreLean.WilsonLoop.LocalisedSetting.response_sub_at_site_le`.

## References

* Core, `lem:collar-response`, `eq:response-split`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Transports WalkLocal SFBounds SequenceOperators Lattices SequenceIndex SequenceAverages PairConcrete

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

/-- The constant of the response at a site, which reads the block size of the sequence only
(`siteResponseConstant_congr`). -/
def siteResponseConstant {L : ℕ} (C : BaseConstants N L) (δ : ℝ) (S : SeqDom) : ℝ :=
  11 * ((S.L : ℝ) ^ 2 * Real.exp (2 * δ * (11 * S.L)) *
    (2 + 2 * C.Bd * retainedAverageWeightLoss S C.P.rate * Real.exp (2 * δ * (8 * S.L))))

omit [NeZero N] in
theorem siteResponseConstant_congr {L : ℕ} (C : BaseConstants N L) (δ : ℝ) {S S' : SeqDom} (h : S.L = S'.L) :
    siteResponseConstant C δ S = siteResponseConstant C δ S' := by
  unfold siteResponseConstant retainedAverageWeightLoss
  simp only [h]

section Cast

variable {n n' : ℕ} (h : n = n')

omit [NeZero N] in
private theorem form_cast_cast (F : Form1 N n') : (F.cast h.symm).cast h = F := by subst h; rfl

omit [NeZero N] in
private theorem form_cast_apply (F : Form1 N n') (κ : Fin 4) (z : Site n) :
    (F.cast h.symm) κ z = F κ (z.cast h) := by subst h; rfl

end Cast

variable {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ} [NeZero R] [NeZero R']
  {𝔖 : LocalisedSetting he R he' R'} {hG : G.LieInput} {e₁ : ℕ} {he₁ : e₁ ≤ e'}
  {S₁ : SeqDom} {V' : Config N (SequenceAverages.N0 S₁)} {J' : Form1 N (SequenceAverages.N0 S₁)} {y : Bp S₁}
  {βd τ δ M : ℝ} {U W : Config N S.size} {A c g res : Form1 N S.size} {x : Site S.size}

/-- **The response at a site** (Core, `eq:response-split`): if `𝓡g - g` is at most `M` in the norm of the operators
with the weight `e^{-2δd(·, x)}`, and the rest `c - g` is at most `Me^{2δd'(x, z)}/b(z)` at the sites of `Y`, then
`𝓡c - c` at `x` is at most a constant times `M`, in the unit `b(x)`, with its first differences, and its first
differences satisfy the Hölder condition if those of the rest do. -/
theorem LocalisedSetting.response_sub_at_site_le {L : ℕ} {C : BaseConstants N L} {α₁ β γ : ℝ}
    {ΩD : Set (Tor (ellT S₁.L S₁.mT))} {U' : Config N (SequenceAverages.N0 S₁)}
    {X' : Form1 N (SequenceAverages.N0 S₁)} (hS₁ : S₁ = (𝔖.D'.reblock e₁ he₁).toSeqDom)
    (hn : S.size = SequenceAverages.N0 S₁) (h : HasBaseOperators hG C S₁ ΩD U' X' J' α₁ β γ) (hβ : 0 ≤ β)
    (hβ₁ : β ≤ 1) (hΩ : ∀ z : Site S.size, S₁.ef (z.cast hn) ∈ ΩD ↔ z ∈ 𝔖.Y)
    (hV : AverageHolo.moveC U' (truncD S₁ (S₁.ef ⁻¹' ΩD) X') = V') (hV' : V' = (𝔖.cutConfig U A).cast hn)
    (hres : res = (continuedResponseOperator hG ΩD V' J' (c.cast hn)).cast hn.symm)
    (hy : y.1 = SmallFieldBlocks.bc S₁.toDomSeq (x.cast hn)) (hRM' : 10 * S.L ≤ R' * S.L ^ e')
    (hcol : 𝔖.D'.HasCollar 𝔖.Y) (hδ : 0 ≤ δ) (hδθ : 2 * δ ≤ C.θ / 2) (hτ : 0 ≤ τ)
    (hτL : (S.L : ℝ) ^ 2 * τ ≤ 1 / 32) (hU : LatticeKappa.IsGField G U) (hW : IsBaseRep 𝔖 hG βd τ U A W)
    (hgm : ∀ μ z, g μ z ∈ G.lieC) (hx : x ∈ 𝔖.Y) (hM : 0 ≤ M)
    (h₁ : retainedDivergenceOperatorResponseNorm V' (WalkFamilies.pfWeight S₁ (2 * δ) y) β
      (responseOperator hG ΩD V' J' (piF1 hG (S₁.ef ⁻¹' ΩD) (g.cast hn)) -
        piF1 hG (S₁.ef ⁻¹' ΩD) (g.cast hn)) ≤ M)
    (h₂ : ∀ z ∈ 𝔖.Y, ∀ κ, 𝔖.D'.spacingAt z * ‖c κ z - g κ z‖ ≤ M * Real.exp (2 * δ * 𝔖.D'.siteDist x z))
    (h₃ : ∀ i, 𝔖.D'.spacingAt x ^ 2 * ‖gradU (S.spacing 0 : ℂ) U (c - g) i x‖ ≤ M) :
    unitNorm U (res - c) (𝔖.D'.spacingAt x) x ≤ siteResponseConstant C δ S₁ * M ∧
    ∀ β' m x' γ', 0 ≤ β' → β' ≤ β → 0 ≤ m → IsShortest x x' γ' → d1 x x' ≤ S.L ^ 𝔖.D'.toDomSeq.sc x →
      𝔖.D'.spacingAt x ^ 2 * gradIncrement U (c - g) x x' γ' ≤
        m * ((d1 x x' : ℝ) / S.L ^ 𝔖.D'.toDomSeq.sc x) ^ β' →
      𝔖.D'.spacingAt x ^ 2 * gradIncrement U (res - c) x x' γ' ≤
        (siteResponseConstant C δ S₁ * M + m) * ((d1 x x' : ℝ) / S.L ^ 𝔖.D'.toDomSeq.sc x) ^ β' := by
  classical
  have hspac : ∀ v : Site S.size, vectorBlockSpacing S₁ (v.cast hn) = 𝔖.D'.spacingAt v := by
    subst hS₁
    exact fun v ↦ ((𝔖.D'.reblock e₁ he₁).spacingAt_eq_vectorBlockSpacing v).symm
  have hscS : ∀ v : Site S.size, S₁.toDomSeq.sc (v.cast hn) = 𝔖.D'.toDomSeq.sc v := by
    subst hS₁
    exact fun v ↦ (𝔖.D'.reblock e₁ he₁).sc_toSeqDom_cast v
  have hdF : ∀ v w : Site S.size, S₁.dF (v.cast hn) (w.cast hn) = 𝔖.D'.siteDist v w := by
    subst hS₁
    exact fun v w ↦ DomainSeq.dF_reblock_cast he₁ 𝔖.D' v w
  have hd1 : ∀ v w : Site S.size, Blocks.d1 (v.cast hn) (w.cast hn) = d1 v w := fun v w ↦
    CoreLean.Blocks.d1_cast hn v w
  have hback : ∀ z : Site (SequenceAverages.N0 S₁), ∃ z₀ : Site S.size, z₀.cast hn = z := fun z ↦
    ⟨Site.cast hn.symm z, Site.cast_cast_symm _ _⟩
  have hL₁ : S₁.L = S.L := by rw [hS₁]; rfl
  have hRM₁ : 10 * (S₁.L : ℝ) ≤ ((S₁.R * S₁.L ^ S₁.mM : ℕ) : ℝ) := by
    have k₁ : S₁.R * S₁.L ^ S₁.mM = R' * S.L ^ e' := by
      rw [hS₁]; exact DomainSeq.reblock_mul_pow S he₁ R'
    rw [k₁, hL₁]; exact_mod_cast hRM'
  have hyx : y = ⟨SmallFieldBlocks.bc S₁.toDomSeq (x.cast hn), SFBounds.bc_mem_detB S₁ (x.cast hn)⟩ :=
    Subtype.ext hy
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.L_pos
  -- the restriction to the bonds of `Y`
  obtain ⟨p, hp⟩ : ∃ p : Form1 N (SequenceAverages.N0 S₁) →L[ℂ] Form1 N (SequenceAverages.N0 S₁),
      p = Form1.restrictOn (fun z ↦ S₁.ef z ∈ ΩD) := ⟨_, rfl⟩
  have hpin : ∀ (F : Form1 N S.size) (κ : Fin 4) (z : Site S.size), z ∈ 𝔖.Y → z + unit S.size κ ∈ 𝔖.Y →
      p (F.cast hn) κ (z.cast hn) = F κ z := fun F κ z hz hz' ↦ by
    rw [hp, Form1.restrictOn_apply_of_mem _ ⟨(hΩ z).2 hz, by
      rw [← Site.cast_add_unit]; exact (hΩ _).2 hz'⟩, Form1.cast_apply_cast]
  have hpout : ∀ (F : Form1 N S.size) (κ : Fin 4) (z : Site S.size), ¬(z ∈ 𝔖.Y ∧ z + unit S.size κ ∈ 𝔖.Y) →
      p (F.cast hn) κ (z.cast hn) = 0 := fun F κ z hz ↦ by
    rw [hp]
    refine Form1.restrictOn_apply_of_notMem _ fun k₁ ↦ hz ⟨(hΩ z).1 k₁.1, (hΩ _).1 ?_⟩
    rw [Site.cast_add_unit]; exact k₁.2
  have hpg : piF1 hG (S₁.ef ⁻¹' ΩD) (g.cast hn) = p (g.cast hn) := by
    funext κ z
    obtain ⟨z, rfl⟩ := hback z
    rw [GridMaps.piF1_apply hG (S₁.ef ⁻¹' ΩD) (g.cast hn) κ (z.cast hn), ← Site.cast_add_unit]
    by_cases hz : z ∈ 𝔖.Y ∧ z + unit S.size κ ∈ 𝔖.Y
    · rw [ite_eq_left ⟨(hΩ z).2 hz.1, (hΩ _).2 hz.2⟩, hpin g κ z hz.1 hz.2, Form1.cast_apply_cast]
      exact RelativeAverage.piProj_self hG (hgm κ z)
    · rw [ite_eq_right fun k₁ ↦ hz ⟨(hΩ z).1 k₁.1, (hΩ _).1 k₁.2⟩, hpout g κ z hz]
  -- the two parts of the response
  obtain ⟨r, hr⟩ : ∃ r : Form1 N S.size, r = c - g := ⟨_, rfl⟩
  obtain ⟨rY, hrY⟩ : ∃ rY : Form1 N S.size, rY = (p (r.cast hn)).cast hn.symm := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : Form1 N S.size, E = (responseOperator hG ΩD V' J' (p (g.cast hn)) - p (g.cast hn) -
    responseOperator hG ΩD V' J' (-p (r.cast hn))).cast hn.symm := ⟨_, rfl⟩
  have hrYin : ∀ κ z, z ∈ 𝔖.Y → z + unit S.size κ ∈ 𝔖.Y → rY κ z = r κ z := fun κ z hz hz' ↦ by
    rw [hrY, form_cast_apply hn, hpin r κ z hz hz']
  have hrYle : ∀ κ z, 𝔖.D'.spacingAt z * ‖rY κ z‖ ≤ M * Real.exp (2 * δ * 𝔖.D'.siteDist x z) := fun κ z ↦ by
    by_cases hz : z ∈ 𝔖.Y ∧ z + unit S.size κ ∈ 𝔖.Y
    · rw [hrYin κ z hz.1 hz.2, hr]; exact h₂ z hz.1 κ
    · rw [hrY, form_cast_apply hn, hpout r κ z hz, norm_zero, mul_zero]; positivity
  have hsplit : res - c = E - rY := by
    have k₁ : c.cast hn = g.cast hn + r.cast hn := by
      funext κ z
      obtain ⟨z, rfl⟩ := hback z
      rw [Pi.add_apply, Pi.add_apply, Form1.cast_apply_cast, Form1.cast_apply_cast, Form1.cast_apply_cast, hr]
      simp only [Pi.sub_apply, add_sub_cancel]
    have k₂ : continuedResponseOperator hG ΩD V' J' (c.cast hn) = responseOperator hG ΩD V' J' (p (c.cast hn)) -
        p (c.cast hn) + c.cast hn := by rw [hp]; rfl
    funext κ z
    rw [hres, hE, hrY]
    simp only [Pi.sub_apply, form_cast_apply hn]
    rw [k₂, k₁, map_add, map_add, map_neg]
    simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply]
    have k₃ : c κ z = (g.cast hn) κ (z.cast hn) + (r.cast hn) κ (z.cast hn) := by
      rw [Form1.cast_apply_cast, Form1.cast_apply_cast, hr]; simp only [Pi.sub_apply, add_sub_cancel]
    rw [k₃]; abel
  -- the norm of the first part
  obtain ⟨R₀, hR₀⟩ : ∃ R₀ : ℝ, R₀ = 2 * C.Bd * retainedAverageWeightLoss S₁ C.P.rate *
    Real.exp (2 * δ * (8 * S₁.L)) := ⟨_, rfl⟩
  have hBd : 0 ≤ C.Bd := zero_le_one.trans C.one_le_Bd
  have hR₀₀ : 0 ≤ R₀ := by rw [hR₀]; unfold retainedAverageWeightLoss; positivity
  have hEn : retainedDivergenceOperatorResponseNorm V' (WalkFamilies.pfWeight S₁ (2 * δ) y) β (E.cast hn) ≤
      (1 + R₀) * M := by
    rw [hE, form_cast_cast hn]
    have k₁ := h.response_seen_le hRM₁ hβ hβ₁ (κ := 2 * δ) (m := M) (by positivity) hδθ hM (x.cast hn)
      (f := -p (r.cast hn)) fun i z ↦ by
        obtain ⟨z, rfl⟩ := hback z
        rw [hspac, hdF, Pi.neg_apply, Pi.neg_apply, norm_neg]
        have k₂ := hrYle i z
        rwa [hrY, form_cast_apply hn] at k₂
    rw [hV, ← hyx, ← hR₀] at k₁
    rw [hpg] at h₁
    refine (retained_divergence_response_norm_sub_le V' (WalkFamilies.pfWeight S₁ (2 * δ) y)
      (fun _ ↦ Real.exp_pos _) β _ _).trans ?_
    linarith only [h₁, k₁]
  obtain ⟨K₀, hK₀⟩ : ∃ K₀ : ℝ, K₀ = (S.L : ℝ) ^ 2 * Real.exp (2 * δ * (11 * S.L)) := ⟨_, rfl⟩
  have hK₀₁ : 1 ≤ K₀ := by
    rw [hK₀]
    calc (1 : ℝ) = 1 * 1 := (one_mul 1).symm
      _ ≤ _ := mul_le_mul (one_le_pow₀ hL) (Real.one_le_exp (by positivity)) zero_le_one (by positivity)
  have hconst : siteResponseConstant C δ S₁ = 11 * (K₀ * (2 + R₀)) := by
    unfold siteResponseConstant
    rw [hR₀, hK₀, hL₁]
  rw [hconst, hsplit]
  rw [← hr] at h₃ ⊢
  have hb := 𝔖.D'.spacingAt_pos x
  have hKM : 0 ≤ K₀ * M := by positivity
  have hKRM : 0 ≤ K₀ * R₀ * M := by positivity
  have hMK : M ≤ K₀ * M := le_mul_of_one_le_left hM hK₀₁
  rcases Nat.eq_zero_or_pos (𝔖.D'.toDomSeq.sc x) with hsc | hsc
  · -- the spacing `a₀`
    have hba : 𝔖.D'.spacingAt x = S.spacing 0 := by
      have k₁ : 𝔖.D'.spacingAt x = (S.L : ℝ) ^ 𝔖.D'.toDomSeq.sc x * S.spacing 0 := S.spacing_eq_pow_mul _
      rw [k₁, hsc, pow_zero, one_mul]
    have hvals : ∀ μ z, d1 x z ≤ 2 → S.spacing 0 * ‖(E - rY) μ z‖ ≤ K₀ * (2 + R₀) * M := fun μ z hz ↦ by
      have hnear : Blocks.d1 (Site.cast hn x) (Site.cast hn z) ≤ 3 * S₁.L ^ S₁.toDomSeq.sc (Site.cast hn x) := by
        rw [hd1, hscS, hsc, pow_zero]; omega
      rw [hyx] at hEn
      have k₁ := (bounds_near_of_responseNorm_le (S := S₁) hRM₁ (by positivity : 0 ≤ 2 * δ) V' (E.cast hn) hnear
        hEn).1 μ
      rw [Form1.cast_apply_cast, hspac, hba, hL₁, ← hK₀] at k₁
      have k₂ := dF_le_of_d1_le hRM₁ hnear
      rw [hdF, hL₁] at k₂
      have k₃ : S.spacing 0 * ‖rY μ z‖ ≤ K₀ * M := by
        have k₄ : S.spacing 0 ≤ 𝔖.D'.spacingAt z := S.spacing_monotone (Nat.zero_le _)
        refine (mul_le_mul_of_nonneg_right k₄ (norm_nonneg _)).trans ((hrYle μ z).trans ?_)
        rw [mul_comm M]
        refine mul_le_mul_of_nonneg_right ?_ hM
        rw [hK₀]
        calc Real.exp (2 * δ * 𝔖.D'.siteDist x z) = 1 * Real.exp (2 * δ * 𝔖.D'.siteDist x z) := (one_mul _).symm
          _ ≤ (S.L : ℝ) ^ 2 * Real.exp (2 * δ * (11 * S.L)) := by
            gcongr
            · exact one_le_pow₀ hL
            · linarith only [k₂, hL]
      have k₄ : ‖(E - rY) μ z‖ ≤ ‖E μ z‖ + ‖rY μ z‖ := norm_sub_le _ _
      have k₅ := mul_le_mul_of_nonneg_left k₄ (S.spacing_pos 0).le
      linarith only [k₁, k₃, k₅]
    obtain ⟨n₁, n₂⟩ := reference_bounds_of_values hU hvals (β := β)
    have hK' : 0 ≤ K₀ * (2 + R₀) * M := by positivity
    rw [hba]
    refine ⟨by linarith only [n₁, hK'], fun β' m x' γ' hβ' hββ' hm hγ' hd hinc ↦ ?_⟩
    rw [hsc, pow_zero] at hd
    have n₃ := (reference_bounds_of_values hU hvals (β := β')).2 x' γ' hγ' hd
    rw [hsc, pow_zero, div_one]
    refine n₃.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    linarith only [hK', hm]
  · -- the sites within the spacing lie in `Y`
    have hYn : ∀ q, d1 x q ≤ S.L ^ 𝔖.D'.toDomSeq.sc x + 2 → q ∈ 𝔖.Y := fun q hq ↦
      LocalisedSetting.mem_Y_of_d1_le hcol hRM' hsc hq
    have hstep : ∀ (q : Site S.size) (ν : Fin 4), d1 q (q + unit S.size ν) ≤ 1 := fun q ν ↦
      d1_pend_le (s := q) (γ := [(⟨q, ν, true⟩ : Bond S.size)]) ⟨rfl, trivial⟩
    -- near `x` the rest is not cut off
    have hrYx : ∀ i q, d1 x q ≤ S.L ^ 𝔖.D'.toDomSeq.sc x →
        gradU (S.spacing 0 : ℂ) U rY i q = gradU (S.spacing 0 : ℂ) U r i q := fun i q hq ↦ by
      have k₁ := (Transports.d1_triangle x q (q + unit S.size i.1)).trans (Nat.add_le_add hq (hstep q i.1))
      have k₂ := (Transports.d1_triangle x q (q + unit S.size i.2)).trans (Nat.add_le_add hq (hstep q i.2))
      have k₃ := (Transports.d1_triangle x (q + unit S.size i.1) (q + unit S.size i.1 + unit S.size i.2)).trans
        (Nat.add_le_add k₁ (hstep _ i.2))
      change (S.spacing 0 : ℂ)⁻¹ • (Ad (U i.1 q) (rY i.2 (q + unit S.size i.1)) - rY i.2 q) =
        (S.spacing 0 : ℂ)⁻¹ • (Ad (U i.1 q) (r i.2 (q + unit S.size i.1)) - r i.2 q)
      rw [hrYin i.2 q (hYn q (by omega)) (hYn _ (by omega)), hrYin i.2 _ (hYn _ (by omega)) (hYn _ k₃)]
    have hxx : d1 x x ≤ S.L ^ 𝔖.D'.toDomSeq.sc x := by rw [Transports.d1_self]; exact Nat.zero_le _
    have hrYn : unitNorm U rY (𝔖.D'.spacingAt x) x ≤ 2 * M := by
      unfold unitNorm
      have k₁ : ‖fun μ ↦ rY μ x‖ ≤ M / 𝔖.D'.spacingAt x := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun μ ↦ by
        rw [le_div_iff₀' hb]
        have k₂ := hrYle μ x
        rwa [𝔖.D'.siteDist_self, mul_zero, Real.exp_zero, mul_one] at k₂
      have k₂ : ‖fun i ↦ gradU (S.spacing 0 : ℂ) U rY i x‖ ≤ M / 𝔖.D'.spacingAt x ^ 2 :=
        (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ by
          rw [hrYx i x hxx, le_div_iff₀' (by positivity)]; exact h₃ i
      rw [le_div_iff₀' hb] at k₁
      rw [le_div_iff₀' (by positivity)] at k₂
      linarith only [k₁, k₂]
    obtain ⟨n₁, n₂⟩ := hW.reference_bounds_of_responseNorm_le hU hS₁ hn hV' hy
      (fun hπ hd Z ↦ by rw [← hV]; exact h.norm_Ad_hol_le hπ hd Z) hcol hRM' (by positivity : 0 ≤ 2 * δ) hβ hβ₁ hτ hτL
      hx hsc hEn
    rw [← hK₀] at n₁ n₂
    refine ⟨?_, fun β' m x' γ' hβ' hββ' hm hγ' hd hinc ↦ ?_⟩
    · refine (unitNorm_sub_le hb.le).trans ?_
      linarith only [n₁, hrYn, hKM, hKRM, hMK]
    · have k₁ := n₂ x' γ' hγ' hd
      have k₂ : gradIncrement U rY x x' γ' = gradIncrement U r x x' γ' := by
        unfold gradIncrement
        simp only [hrYx _ x hxx, hrYx _ x' hd]
      have k₃ := mul_le_mul_of_nonneg_left (gradIncrement_sub_le (U := U) (c := E) (c' := rY) (x := x) (z := x')
        (γ := γ')) (sq_nonneg (𝔖.D'.spacingAt x))
      rw [k₂] at k₃
      rcases Nat.eq_zero_or_pos (d1 x x') with h0 | h0
      · rw [gradIncrement_of_d1_eq_zero hγ' h0, mul_zero]; positivity
      obtain ⟨s, hs⟩ : ∃ s : ℝ, s = (d1 x x' : ℝ) / S.L ^ 𝔖.D'.toDomSeq.sc x := ⟨_, rfl⟩
      have hpow : (0 : ℝ) < (S.L : ℝ) ^ 𝔖.D'.toDomSeq.sc x := by positivity
      have hs₀ : 0 < s := by rw [hs]; positivity
      have hs₁ : s ≤ 1 := by rw [hs, div_le_one hpow]; exact_mod_cast hd
      have hsβ : s ^ β ≤ s ^ β' := Real.rpow_le_rpow_of_exponent_ge hs₀ hs₁ hββ'
      rw [← hs] at k₁ hinc ⊢
      have k₄ : 11 * (K₀ * ((1 + R₀) * M)) * s ^ β ≤ 11 * (K₀ * (2 + R₀)) * M * s ^ β' := by
        have k₅ : 11 * (K₀ * ((1 + R₀) * M)) ≤ 11 * (K₀ * (2 + R₀)) * M := by linarith only [hKM]
        exact mul_le_mul k₅ hsβ (Real.rpow_nonneg hs₀.le _) (by positivity)
      linarith only [k₁, k₃, k₄, hinc]

end CoreLean.WilsonLoop
