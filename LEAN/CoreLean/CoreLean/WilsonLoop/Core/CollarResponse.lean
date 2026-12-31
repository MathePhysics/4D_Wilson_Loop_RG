module

public import CoreLean.WilsonLoop.Core.CollarFlow
public import CoreLean.WilsonLoop.Core.LocalisedOperators
public import CoreLean.WilsonLoop.Core.BoxFrameField
public import CoreLean.WilsonLoop.Core.ResponseAtSite
public import CoreLean.WilsonLoop.Core.ResponseSplit

/-!
# The response to a field

At a base the operator `𝓡 = H₁Q` replaces a form by the form with the same averages which is minimal for the
quadratic form. Core, `lem:collar-response`, bounds the response in the unit of the point, and shows that a
form changes little which is regular below the spacing.

## Main definitions

* `CoreLean.WilsonLoop.LocalisedSetting.response`: `𝓡c` in a localised setting, continued by `c` to the
  bonds which are not bonds of `Y` (`eq:response-operator`).

## Main statements

* `CoreLean.WilsonLoop.LocalisedSetting.exists_response_bounds`: Core, `lem:collar-response`.

## Implementation notes

The Core has a constant `C_𝓡(β)` for every `0 < β ≤ β_d`. The operators are used with the single Hölder
exponent `β_b = ½(1 + β_d)`; the bounds with this exponent imply those with the exponents `β ≤ β_d`, so that
one constant is sufficient. The operators exist by `LocalisedSetting.exists_operators`, whose conclusion
`HasBaseOperators` is the hypothesis here.

## References

* Core, `lem:collar-response`, `eq:response-operator`, `eq:response-modulus`, `eq:response`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Transports WalkLocal SFBounds

variable {N : ℕ} {G : GaugeGroup N} {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT}
  {R R' : ℕ}

/-- **The response `𝓡c` at a pair** (Core, `eq:response-operator`), in a localised setting whose sequence
has been given the smaller block size `L^{e₁}`: `H₁Qc` on the bonds of `Y`, and `c` on the others. The pair
is that of the gauge field `U`, the form `A` of the base and the current of the configuration `W`. -/
def LocalisedSetting.response [NeZero N] [NeZero R'] (𝔖 : LocalisedSetting he R he' R') (hG : G.LieInput)
    {e₁ : ℕ} (he₁ : e₁ ≤ e') (U : Config N S.size) (A : Form1 N S.size) (W : Config N S.size)
    (c : Form1 N S.size) : Form1 N S.size :=
  (continuedResponseOperator (S := (𝔖.D'.reblock e₁ he₁).toSeqDom) hG (S.toTorus 𝔖.Y)
    (AverageHolo.moveC (U.cast (𝔖.D'.reblock e₁ he₁).size_eq_N0)
      ((𝔖.cutForm A).cast (𝔖.D'.reblock e₁ he₁).size_eq_N0))
    ((𝔖.cutCurrent hG W).cast (𝔖.D'.reblock e₁ he₁).size_eq_N0)
    (c.cast (𝔖.D'.reblock e₁ he₁).size_eq_N0)).cast (𝔖.D'.reblock e₁ he₁).size_eq_N0.symm

section Site

open Lattices SequenceIndex SequenceAverages SequenceOperators PairConcrete

variable [NeZero N] [CompactSpace G.carrier] [ConnectedSpace G.carrier] [NeZero R] [NeZero R']
  {𝔖 : LocalisedSetting he R he' R'} {hG : G.LieInput} {e₁ : ℕ} {he₁ : e₁ ≤ e'} {S₁ : SeqDom}
  {V' : Config N (SequenceAverages.N0 S₁)} {J' : Form1 N (SequenceAverages.N0 S₁)} {βd t τ δ : ℝ}
  {U : SupportField G 𝔖.X} {W : Config N S.size} {A c res : Form1 N S.size} {x : Site S.size}

/-- **The response at a site, for a number `ω ≥ b/a`** (Core, the proof of `lem:collar-response`): if the first
differences of the rest `c - g` have the factor `ω` near `x`, for the affine form `g` of `c` at `x`, then
`N(𝓡c - c; x)` has this factor, and the first differences of `𝓡c - c` satisfy the Hölder condition of those of `c`. -/
private theorem site_bound
    {L : ℕ} {C : BaseConstants N L} {α₁ γ : ℝ}
    {ΩD : Set (Tor (ellT S₁.L S₁.mT))} {U' : Config N (SequenceAverages.N0 S₁)}
    {X' : Form1 N (SequenceAverages.N0 S₁)} {M₁ n : ℕ} {gr : CubeGrid S.size} {Y₀ : Finset (Site S.size)}
    (hr : 𝔖.IsRefinement M₁ n gr Y₀) (hS₁ : S₁ = (𝔖.D'.reblock e₁ he₁).toSeqDom)
    (hn : S.size = SequenceAverages.N0 S₁) (hop : HasBaseOperators hG C S₁ ΩD U' X' J' α₁ ((1 + βd) / 2) γ)
    (hU' : LatticeKappa.IsGField G U') (hβ : 0 < βd) (hβ₁ : βd < 1)
    (hΩ : ∀ z : Site S.size, S₁.ef (z.cast hn) ∈ ΩD ↔ z ∈ 𝔖.Y)
    (hV : AverageHolo.moveC U' (truncD S₁ (S₁.ef ⁻¹' ΩD) X') = V')
    (hV' : V' = (𝔖.cutConfig (U.extend 1).toConfig A).cast hn) (hJ' : J' = (𝔖.cutCurrent hG W).cast hn)
    (hres : res = (continuedResponseOperator hG ΩD V' J' (c.cast hn)).cast hn.symm)
    (hRM : S.L ≤ R * S.L ^ e) (hRM' : 10 * S.L ≤ R' * S.L ^ e') (hcol : 𝔖.D'.HasCollar 𝔖.Y) (hδ : 0 < δ)
    (hδθ : δ ≤ C.θ / 4) (hlog : 8 * Real.log S.L ≤ δ * (R * (S.L : ℝ) ^ e))
    (hlog' : 8 * Real.log S.L ≤ δ * (R' * (S.L : ℝ) ^ e')) (hsize : 4 * S.L ^ S.k ≤ S.size) (ht : 0 ≤ t)
    (ht₁ : t ≤ 1 / 4) (htN : √N * ((S.L : ℝ) ^ 2 * t) ≤ 1 / 512) (hτ : 0 ≤ τ) (hτ₁ : τ ≤ 1)
    (hτL : (S.L : ℝ) ^ 2 * τ ≤ 1 / 32) (hτN : (S.L : ℝ) ^ 2 * τ ≤ 1 / (48 * √N))
    (hsm : √N * ((S.L : ℝ) ^ 2 * ((S.L : ℝ) ^ 2 * t + 10 * τ)) ≤ 1 / 512) (hU : IsReferenceField 𝔖 hG t U)
    (hW : IsBaseRep 𝔖 hG βd τ (U.extend 1).toConfig A W) (hcm : ∀ b ∈ bondsIn 𝔖.X, c b.1 b.2 ∈ G.lieC) (hx : x ∈ 𝔖.Y)
    {Ka Kr Ks : ℝ} (hKr₀ : 0 ≤ Kr) (hKs₀ : 0 ≤ Ks) (hKa : |affineResponseConstant C ((1 + βd) / 2) δ S₁| ≤ Ka)
    (hKr : Kr = affineRestConstant S.L δ * ((S.L : ℝ) ^ 2 + 620)) (hKs : siteResponseConstant C δ S₁ ≤ Ks)
    {T ω : ℝ} (hcT : 𝔖.weightedUnitNorm δ (U.extend 1).toConfig c x ≤ T)
    (hω : 𝔖.D'.spacingAt x / 𝔖.D.spacingAt x ≤ ω)
    (hD : ∀ g, 𝔖.IsAffineFormAt G (U.extend 1).toConfig c x T g → ∀ w ∈ 𝔖.plusSites,
      d1 x w ≤ S.L ^ 𝔖.D.toDomSeq.sc x → ∀ κ ν, 𝔖.D.spacingAt x ^ 2 *
        ‖Dfw (S.spacing 0 : ℂ) (U.extend 1).toConfig ν (fun y ↦ c κ y - g κ y) w‖ ≤
          ω * (1 + S.spacing 0 * d1 x w / 𝔖.D'.spacingAt x) * Real.exp (5 * δ / 4 * 𝔖.D'.siteDist x w) *
            (((S.L : ℝ) ^ 2 + 620) * T)) :
    unitNorm (U.extend 1).toConfig (res - c) (𝔖.D.spacingAt x) x ≤ Ks * (Ka + Kr + 216) * (ω * T) ∧
    ∀ β' θ' x' γ', 0 ≤ β' → β' ≤ βd → 0 ≤ θ' → IsShortest x x' γ' → d1 x x' ≤ S.L ^ 𝔖.D'.toDomSeq.sc x →
      𝔖.D.spacingAt x ^ 2 * gradIncrement (U.extend 1).toConfig c x x' γ' ≤
        θ' * T * ((d1 x x' : ℝ) / S.L ^ 𝔖.D'.toDomSeq.sc x) ^ β' →
      𝔖.D.spacingAt x ^ 2 * gradIncrement (U.extend 1).toConfig (res - c) x x' γ' ≤
        (Ks * (Ka + Kr + 216) * (ω * T) + (θ' + 620 * (𝔖.D'.spacingAt x / 𝔖.D.spacingAt x)) * T) *
          ((d1 x x' : ℝ) / S.L ^ 𝔖.D'.toDomSeq.sc x) ^ β' := by
  have hθ := C.θ_pos
  have hKa₀ : 0 ≤ Ka := (abs_nonneg _).trans hKa
  have hL₁ : S₁.L = S.L := by rw [hS₁]; rfl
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
  have hq' : 𝔖.D'.spacingAt x / 𝔖.D.spacingAt x = q := by rw [hq, ha', hb']
  rw [hq'] at hω ⊢
  rw [← ha']
  obtain ⟨y, hy⟩ : ∃ y : Bp S₁, y.1 = SmallFieldBlocks.bc S₁.toDomSeq (x.cast hn) :=
    ⟨⟨_, SFBounds.bc_mem_detB S₁ (x.cast hn)⟩, rfl⟩
  have hT : 0 ≤ T := LocalisedSetting.weightedUnitNorm_nonneg.trans hcT
  have hω₀ : 0 < ω := hq₀.trans_le hω
  obtain ⟨g, hgm, k₁, k₂, k₃, k₄⟩ := LocalisedSetting.exists_affine_split hr hS₁ hn rfl hop hU' (by linarith only [hβ])
    (by linarith only [hβ₁]) hΩ hV hV' hJ' hy hRM hRM' hcol hδ (by linarith only [hδθ, hθ])
    (by linarith only [hδθ]) hlog hlog' hsize hT ht ht₁ htN hτ hτ₁ hτL hτN hsm hU hW hcm hx hcT
    (hq'.trans_le hω) hD
  have hF : 0 ≤ ω * q ^ 2 * T := by positivity
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = (Ka + Kr + 216) * (ω * q ^ 2 * T) := ⟨_, rfl⟩
  have hM₀ : 0 ≤ M := by rw [hM]; positivity
  have hle' : (|affineResponseConstant C ((1 + βd) / 2) δ S₁| +
      affineRestConstant S.L δ * ((S.L : ℝ) ^ 2 + 620) + 216) * (ω * q ^ 2 * T) ≤ M := by
    rw [hM, ← hKr]
    exact mul_le_mul_of_nonneg_right (add_le_add (add_le_add hKa le_rfl) le_rfl) hF
  rw [hq'] at k₁ k₂ k₃
  obtain ⟨n₁, n₂⟩ := LocalisedSetting.response_sub_at_site_le hS₁ hn hop (by linarith only [hβ])
    (by linarith only [hβ₁]) hΩ hV hV' hres hy hRM' hcol hδ.le (by linarith only [hδθ]) hτ hτL
    (U.extend 1).isGField_toConfig hW hgm hx hM₀ (k₁.trans hle')
    (fun z hz κ ↦ (k₂ z hz κ).trans (mul_le_mul_of_nonneg_right hle' (Real.exp_pos _).le))
    (fun i ↦ (k₃ i).trans hle')
  rw [← hb'] at n₁ n₂
  have hKs' := mul_le_mul_of_nonneg_right hKs hM₀
  have hKsM : Ks * M = q ^ 2 * (Ks * (Ka + Kr + 216) * (ω * T)) := by rw [hM]; ring
  refine ⟨?_, fun β' θ' x' γ' hβ' hββ' hθ' hγ' hd hinc ↦ ?_⟩
  · have h₁ : q ^ 2 * unitNorm (U.extend 1).toConfig (res - c) a x ≤
        unitNorm (U.extend 1).toConfig (res - c) b x := by
      unfold unitNorm
      rw [hbq]
      have h₂ : q ^ 2 * (a * ‖fun μ ↦ (res - c) μ x‖) ≤
          q * (a * ‖fun μ ↦ (res - c) μ x‖) :=
        mul_le_mul_of_nonneg_right (pow_le_of_le_one hq₀.le hq₁ two_ne_zero) (by positivity)
      linarith only [h₂]
    refine le_of_mul_le_mul_left (h₁.trans (n₁.trans (hKs'.trans_eq hKsM))) (by positivity)
  · obtain ⟨s, hs⟩ : ∃ s : ℝ, s = (d1 x x' : ℝ) / S.L ^ 𝔖.D'.toDomSeq.sc x := ⟨_, rfl⟩
    have hpow : (0 : ℝ) < (S.L : ℝ) ^ 𝔖.D'.toDomSeq.sc x := pow_pos (by exact_mod_cast S.L_pos) _
    have hs₀ : 0 ≤ s := by rw [hs]; positivity
    have hs₁ : s ≤ 1 := by rw [hs, div_le_one hpow]; exact_mod_cast hd
    have hsβ : s ≤ s ^ β' := by
      rcases hs₀.eq_or_lt with h₁ | h₁
      · rw [← h₁]; exact Real.rpow_nonneg le_rfl _
      · calc s = s ^ (1 : ℝ) := (Real.rpow_one s).symm
          _ ≤ s ^ β' := Real.rpow_le_rpow_of_exponent_ge h₁ hs₁ (by linarith only [hββ', hβ₁])
    have hsq : S.spacing 0 * d1 x x' / 𝔖.D.spacingAt x = q * s := by
      have h₁ : b = (S.L : ℝ) ^ 𝔖.D'.toDomSeq.sc x * S.spacing 0 := by rw [hb']; exact S.spacing_eq_pow_mul _
      have h₂ : S.spacing 0 * d1 x x' = b * s := by rw [h₁, hs]; field_simp
      rw [h₂, ← ha', hq]; ring
    have h₁ := k₄ x' γ' hγ'
    rw [hsq, ← ha'] at h₁
    have h₂ := n₂ β' (q ^ 2 * ((θ' + 620 * q) * T)) x' γ' hβ' (by linarith only [hββ', hβ₁]) (by positivity) hγ' hd
    rw [← hs] at h₂ hinc ⊢
    have h₃ : b ^ 2 * gradIncrement (U.extend 1).toConfig (c - g) x x' γ' ≤
        q ^ 2 * ((θ' + 620 * q) * T) * s ^ β' := by
      have h₄ : 620 * (q * s) * T ≤ 620 * (q * s ^ β') * T := by gcongr
      have h₅ : a ^ 2 * gradIncrement (U.extend 1).toConfig (c - g) x x' γ' ≤ (θ' + 620 * q) * T * s ^ β' := by
        linarith only [h₁, hinc, h₄]
      rw [hbq]
      have h₆ := mul_le_mul_of_nonneg_left h₅ (sq_nonneg q)
      linarith only [h₆]
    have h₄ := h₂ h₃
    have hsβ₀ : 0 ≤ s ^ β' := Real.rpow_nonneg hs₀ _
    have h₅ := mul_le_mul_of_nonneg_right hKs' hsβ₀
    rw [hKsM] at h₅
    refine le_of_mul_le_mul_left ?_ (by positivity : 0 < q ^ 2)
    rw [hbq] at h₄
    linarith only [h₄, h₅]

/-- **The two bounds of the response at a site** (Core, `lem:collar-response`), for the operators on a lattice `S₁`
and with the bounds `Ka`, `Ks` of the constants. -/
private theorem site_bounds
    {L : ℕ} {C : BaseConstants N L} {α₁ γ : ℝ}
    {ΩD : Set (Tor (ellT S₁.L S₁.mT))} {U' : Config N (SequenceAverages.N0 S₁)}
    {X' : Form1 N (SequenceAverages.N0 S₁)} {M₁ n : ℕ} {gr : CubeGrid S.size} {Y₀ : Finset (Site S.size)}
    (hr : 𝔖.IsRefinement M₁ n gr Y₀) (hS₁ : S₁ = (𝔖.D'.reblock e₁ he₁).toSeqDom)
    (hn : S.size = SequenceAverages.N0 S₁) (hop : HasBaseOperators hG C S₁ ΩD U' X' J' α₁ ((1 + βd) / 2) γ)
    (hU' : LatticeKappa.IsGField G U') (hβ : 0 < βd) (hβ₁ : βd < 1)
    (hΩ : ∀ z : Site S.size, S₁.ef (z.cast hn) ∈ ΩD ↔ z ∈ 𝔖.Y)
    (hV : AverageHolo.moveC U' (truncD S₁ (S₁.ef ⁻¹' ΩD) X') = V')
    (hV' : V' = (𝔖.cutConfig (U.extend 1).toConfig A).cast hn) (hJ' : J' = (𝔖.cutCurrent hG W).cast hn)
    (hres : res = (continuedResponseOperator hG ΩD V' J' (c.cast hn)).cast hn.symm)
    (hRM : S.L ≤ R * S.L ^ e) (hRM' : 10 * S.L ≤ R' * S.L ^ e') (hcol : 𝔖.D'.HasCollar 𝔖.Y) (hδ : 0 < δ)
    (hδθ : δ ≤ C.θ / 4) (hlog : 8 * Real.log S.L ≤ δ * (R * (S.L : ℝ) ^ e))
    (hlog' : 8 * Real.log S.L ≤ δ * (R' * (S.L : ℝ) ^ e')) (hsize : 4 * S.L ^ S.k ≤ S.size) (ht : 0 ≤ t)
    (ht₁ : t ≤ 1 / 4) (htN : √N * ((S.L : ℝ) ^ 2 * t) ≤ 1 / 512) (hτ : 0 ≤ τ) (hτ₁ : τ ≤ 1)
    (hτL : (S.L : ℝ) ^ 2 * τ ≤ 1 / 32) (hτN : (S.L : ℝ) ^ 2 * τ ≤ 1 / (48 * √N))
    (hsm : √N * ((S.L : ℝ) ^ 2 * ((S.L : ℝ) ^ 2 * t + 10 * τ)) ≤ 1 / 512) (hU : IsReferenceField 𝔖 hG t U)
    (hW : IsBaseRep 𝔖 hG βd τ (U.extend 1).toConfig A W) (hcm : ∀ b ∈ bondsIn 𝔖.X, c b.1 b.2 ∈ G.lieC) (hx : x ∈ 𝔖.Y)
    {Ka Kr Ks : ℝ} (hKr₀ : 0 ≤ Kr) (hKs₀ : 0 ≤ Ks) (hKa : |affineResponseConstant C ((1 + βd) / 2) δ S₁| ≤ Ka)
    (hKr : Kr = affineRestConstant S.L δ * ((S.L : ℝ) ^ 2 + 620)) (hKs : siteResponseConstant C δ S₁ ≤ Ks)
    {E : ℝ} (hE : E = Real.exp (δ * (3 * S.L))) :
    unitNorm (U.extend 1).toConfig res (𝔖.D.spacingAt x) x ≤
      (Ks * (Ka + Kr + 216) + (E + 620)) * 𝔖.weightedUnitNorm δ (U.extend 1).toConfig c x ∧
    ∀ β θ T : ℝ, 0 < β → β ≤ βd → 0 < θ → θ ≤ 2 → 𝔖.weightedUnitNorm δ (U.extend 1).toConfig c x ≤ T →
      (∀ z ∈ 𝔖.X, ∀ γ, IsShortest x z γ → d1 x z ≤ S.L ^ 𝔖.D.toDomSeq.sc x →
        𝔖.D.spacingAt x ^ 2 * gradIncrement (U.extend 1).toConfig c x z γ ≤
          θ * ((d1 x z : ℝ) / S.L ^ 𝔖.D'.toDomSeq.sc x) ^ β * Real.exp (δ * 𝔖.D'.siteDist x z) * T) →
      unitNorm (U.extend 1).toConfig (res - c) (𝔖.D.spacingAt x) x ≤
        (Ks * (Ka + Kr + 216) + (E + 620)) * (θ + 𝔖.D'.spacingAt x / 𝔖.D.spacingAt x) * T ∧
      ∀ x' γ, IsShortest x x' γ → d1 x x' ≤ S.L ^ 𝔖.D'.toDomSeq.sc x →
        𝔖.D.spacingAt x ^ 2 * gradIncrement (U.extend 1).toConfig (res - c) x x' γ ≤
          (Ks * (Ka + Kr + 216) + (E + 620)) * (θ + 𝔖.D'.spacingAt x / 𝔖.D.spacingAt x) *
            ((d1 x x' : ℝ) / S.L ^ 𝔖.D'.toDomSeq.sc x) ^ β * T := by
  have hθ := C.θ_pos
  have hKa₀ : 0 ≤ Ka := (abs_nonneg _).trans hKa
  have hL₁ : S₁.L = S.L := by rw [hS₁]; rfl
  have hE₀ : 0 < E := by rw [hE]; exact Real.exp_pos _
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
  have hq' : 𝔖.D'.spacingAt x / 𝔖.D.spacingAt x = q := by rw [hq, ha', hb']
  have main := fun (T ω : ℝ) ↦ site_bound hr hS₁ hn hop hU' hβ hβ₁ hΩ hV hV' hJ' hres hRM hRM' hcol hδ hδθ hlog hlog'
    hsize ht ht₁ htN hτ hτ₁ hτL hτN hsm hU hW hcm hx hKr₀ hKs₀ hKa hKr hKs (T := T) (ω := ω)
  rw [hq', ← ha'] at main
  have hCRm : 0 ≤ Ks * (Ka + Kr + 216) := by positivity
  refine ⟨?_, fun β θ T hβ' hββ hθ₀ _ hcT hmod ↦ ?_⟩
  · -- the first bound
    obtain ⟨T, hT'⟩ : ∃ T : ℝ, T = 𝔖.weightedUnitNorm δ (U.extend 1).toConfig c x := ⟨_, rfl⟩
    have hT : 0 ≤ T := by rw [hT']; exact LocalisedSetting.weightedUnitNorm_nonneg
    have h₁ := (main T 1 hT'.ge hq₁ fun g hg w hw _ κ ν ↦ by
      have k₀ := hg.norm_Dfw_rest_le hT hδ.le hlog hw hT'.ge κ ν
      rw [← ha'] at k₀
      refine k₀.trans ?_
      have h₂ : 0 ≤ S.spacing 0 * d1 x w / 𝔖.D'.spacingAt x := by
        have h₃ := S.spacing_pos 0
        have h₄ := 𝔖.D'.spacingAt_pos x
        positivity
      have h₃ : 0 ≤ Real.exp (5 * δ / 4 * 𝔖.D'.siteDist x w) * T := by positivity
      calc ((S.L : ℝ) ^ 2 + 60) * (Real.exp (5 * δ / 4 * 𝔖.D'.siteDist x w) * T)
          ≤ ((S.L : ℝ) ^ 2 + 620) * (Real.exp (5 * δ / 4 * 𝔖.D'.siteDist x w) * T) :=
            mul_le_mul_of_nonneg_right (by linarith only) h₃
        _ = 1 * 1 * Real.exp (5 * δ / 4 * 𝔖.D'.siteDist x w) * (((S.L : ℝ) ^ 2 + 620) * T) := by ring
        _ ≤ _ := by gcongr; linarith only [h₂]).1
    have h₂ : unitNorm (U.extend 1).toConfig c a x ≤ T := by
      have h₃ := LocalisedSetting.le_weightedUnitNorm (δ := δ) (U := (U.extend 1).toConfig) (c := c) (x := x)
        (𝔖.Y_subset_plusSites hx)
      rwa [𝔖.D'.siteDist_self, mul_zero, Real.exp_zero, one_mul, ← ha', ← hT'] at h₃
    have h₃ : unitNorm (U.extend 1).toConfig (res) a x ≤
        unitNorm (U.extend 1).toConfig (res - c) a x +
          unitNorm (U.extend 1).toConfig c a x := by
      have h₄ := unitNorm_sub_le (U := (U.extend 1).toConfig) (x := x)
        (c := res - c) (c' := -c) ha.le
      rwa [unitNorm_neg, sub_neg_eq_add, sub_add_cancel] at h₄
    rw [← ha', ← hT']
    have h₄ : 0 ≤ E * T := by positivity
    linarith only [h₁, h₂, h₃, h₄, hT]
  · -- the second bound
    have hT : 0 ≤ T := LocalisedSetting.weightedUnitNorm_nonneg.trans hcT
    obtain ⟨ω, hω⟩ : ∃ ω : ℝ, ω = θ + q := ⟨_, rfl⟩
    have hθω : θ ≤ ω := by rw [hω]; linarith only [hq₀]
    have hqω : q ≤ ω := by rw [hω]; linarith only [hθ₀]
    have hω₀ : 0 < ω := hq₀.trans_le hqω
    obtain ⟨h₁, h₂⟩ := main T ω hcT hqω fun g hg w hw hd κ ν ↦ by
      have k₁ := hg.norm_Dfw_rest_le_of_modulus hT hδ.le hβ'.le (by linarith only [hββ, hβ₁]) hθ₀.le (w := w)
        (fun γ hγ ↦ hmod w (𝔖.plusSites_subset_X hw) γ hγ hd) κ ν
      rw [hq', ← hω, ← ha'] at k₁
      refine k₁.trans ?_
      have h₂ : 0 ≤ S.spacing 0 * d1 x w / 𝔖.D'.spacingAt x := by
        have h₃ := S.spacing_pos 0
        have h₄ := 𝔖.D'.spacingAt_pos x
        positivity
      have h₃ : Real.exp (δ * 𝔖.D'.siteDist x w) ≤ Real.exp (5 * δ / 4 * 𝔖.D'.siteDist x w) :=
        Real.exp_le_exp.2 (by have h₄ := mul_nonneg hδ.le (𝔖.D'.siteDist_nonneg x w); linarith only [h₄])
      calc 620 * (ω * (1 + S.spacing 0 * d1 x w / 𝔖.D'.spacingAt x) * Real.exp (δ * 𝔖.D'.siteDist x w) * T)
          ≤ 620 * (ω * (1 + S.spacing 0 * d1 x w / 𝔖.D'.spacingAt x) *
              Real.exp (5 * δ / 4 * 𝔖.D'.siteDist x w) * T) := by gcongr
        _ ≤ ((S.L : ℝ) ^ 2 + 620) * (ω * (1 + S.spacing 0 * d1 x w / 𝔖.D'.spacingAt x) *
              Real.exp (5 * δ / 4 * 𝔖.D'.siteDist x w) * T) := by
            gcongr; linarith only [sq_nonneg (S.L : ℝ)]
        _ = _ := by ring
    rw [hq', ← hω, ← ha']
    have hωT : 0 ≤ ω * T := by positivity
    refine ⟨?_, fun x' γ' hγ' hd ↦ ?_⟩
    · refine h₁.trans ?_
      have h₃ : 0 ≤ E * (ω * T) := by positivity
      linarith only [h₃, hωT]
    · have hd' : 𝔖.D'.siteDist x x' ≤ 3 * S.L := by
        have k₁ : S₁.dF (x.cast hn) (x'.cast hn) = 𝔖.D'.siteDist x x' := by
          subst hS₁; exact DomainSeq.dF_reblock_cast he₁ 𝔖.D' x x'
        have k₂ : S₁.toDomSeq.sc (x.cast hn) = 𝔖.D'.toDomSeq.sc x := by
          subst hS₁; exact (𝔖.D'.reblock e₁ he₁).sc_toSeqDom_cast x
        have k₃ : 10 * (S₁.L : ℝ) ≤ ((S₁.R * S₁.L ^ S₁.mM : ℕ) : ℝ) := by
          have k₄ : S₁.R * S₁.L ^ S₁.mM = R' * S.L ^ e' := by
            rw [hS₁]; exact DomainSeq.reblock_mul_pow S he₁ R'
          rw [k₄, hL₁]; exact_mod_cast hRM'
        have k₅ := dF_le_of_d1_le k₃ (x := x.cast hn) (z := x'.cast hn)
          (by rw [CoreLean.Blocks.d1_cast hn x x', k₂, hL₁]; omega)
        rwa [k₁, hL₁] at k₅
      have hscle : S.L ^ 𝔖.D'.toDomSeq.sc x ≤ S.L ^ 𝔖.D.toDomSeq.sc x := Nat.pow_le_pow_right S.L_pos (𝔖.sc_le x)
      have hx'X : x' ∈ 𝔖.X := 𝔖.unitCube_subset x hx ((DomainSeq.mem_unitCube 𝔖.D).2 (by
        have k₁ : dinf x' x ≤ d1 x x' := by rw [dinf_comm]; exact dinf_le_d1 x x'
        omega))
      have k₁ := hmod x' hx'X γ' hγ' (hd.trans hscle)
      rw [← ha'] at k₁
      have k₂ : Real.exp (δ * 𝔖.D'.siteDist x x') ≤ E := by
        rw [hE]; exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hd' hδ.le)
      have hsβ₀ : 0 ≤ ((d1 x x' : ℝ) / S.L ^ 𝔖.D'.toDomSeq.sc x) ^ β := by positivity
      have k₃ := h₂ β (θ * E) x' γ' hβ'.le hββ (by positivity) hγ' hd (k₁.trans (by
        calc θ * ((d1 x x' : ℝ) / S.L ^ 𝔖.D'.toDomSeq.sc x) ^ β * Real.exp (δ * 𝔖.D'.siteDist x x') * T
            ≤ θ * ((d1 x x' : ℝ) / S.L ^ 𝔖.D'.toDomSeq.sc x) ^ β * E * T := by gcongr
          _ = _ := by ring))
      refine k₃.trans ?_
      have k₄ : (θ * E + 620 * q) * T ≤ (E + 620) * (ω * T) := by
        have k₅ : θ * E * T ≤ ω * E * T := by gcongr
        have k₆ : 620 * q * T ≤ 620 * ω * T := by gcongr
        linarith only [k₅, k₆]
      have k₅ := mul_le_mul_of_nonneg_right k₄ hsβ₀
      linarith only [k₅]

/-- **The lattice of the operators**: the operators of a setting are those of a lattice `S₁` with the size of the
setting, and the response is the continued response operator on it. -/
private theorem exists_operator_lattice {L : ℕ} {C : BaseConstants N L} {α₁ β γ : ℝ}
    (h : HasBaseOperators hG C (𝔖.D'.reblock e₁ he₁).toSeqDom (S.toTorus 𝔖.Y)
      ((U.extend 1).toConfig.cast (𝔖.D'.reblock e₁ he₁).size_eq_N0)
      ((𝔖.cutForm A).cast (𝔖.D'.reblock e₁ he₁).size_eq_N0)
      ((𝔖.cutCurrent hG W).cast (𝔖.D'.reblock e₁ he₁).size_eq_N0) α₁ β γ) :
    ∃ (S₁ : SeqDom)
      (_ : S₁ = (𝔖.D'.reblock e₁ he₁).toSeqDom) (hn : S.size = SequenceAverages.N0 S₁)
      (ΩD : Set (Tor (ellT S₁.L S₁.mT))) (U' : Config N (SequenceAverages.N0 S₁))
      (X' J' : Form1 N (SequenceAverages.N0 S₁)) (V' : Config N (SequenceAverages.N0 S₁)),
      HasBaseOperators hG C S₁ ΩD U' X' J' α₁ β γ ∧ LatticeKappa.IsGField G U' ∧
      (∀ z : Site S.size, S₁.ef (z.cast hn) ∈ ΩD ↔ z ∈ 𝔖.Y) ∧
      AverageHolo.moveC U' (truncD S₁ (S₁.ef ⁻¹' ΩD) X') = V' ∧
      V' = (𝔖.cutConfig (U.extend 1).toConfig A).cast hn ∧ J' = (𝔖.cutCurrent hG W).cast hn ∧
      𝔖.response hG he₁ (U.extend 1).toConfig A W c =
        (continuedResponseOperator hG ΩD V' J' (c.cast hn)).cast hn.symm := by
  refine ⟨_, rfl, (𝔖.D'.reblock e₁ he₁).size_eq_N0, S.toTorus 𝔖.Y, _, _, _, _, h,
    (LatticeKappa.isGField_cast _).2 (U.extend 1).isGField_toConfig, fun z ↦ DomainSeq.ef_cast_mem_toTorus_iff _,
    𝔖.moveC_truncD_eq he₁ (U.extend 1).toConfig A, rfl, rfl, ?_⟩
  have h₁ : AverageHolo.moveC ((U.extend 1).toConfig.cast (𝔖.D'.reblock e₁ he₁).size_eq_N0)
      ((𝔖.cutForm A).cast (𝔖.D'.reblock e₁ he₁).size_eq_N0) =
      (𝔖.cutConfig (U.extend 1).toConfig A).cast (𝔖.D'.reblock e₁ he₁).size_eq_N0 :=
    (congrArg (AverageHolo.moveC ((U.extend 1).toConfig.cast (𝔖.D'.reblock e₁ he₁).size_eq_N0))
      (𝔖.truncD_cutForm he₁ A).symm).trans (𝔖.moveC_truncD_eq he₁ (U.extend 1).toConfig A)
  unfold LocalisedSetting.response
  rw [h₁]

end Site

/-- **The response to a field** (Core, `lem:collar-response`). For the constants `C` of the operators there
is a rate `δ₀ > 0`, and for every rate `δ ≤ δ₀` of the weighted norms there are a number `ϱ`, a threshold
`ϑ > 0` and a constant `CR`, such that for a refinement whose block size is at least `ϱ`, a reference field `U`
with a constant `t ≤ ϑ`, a base with the form `A` and a constant `τ ≤ ϑ` at which the operators exist, and a
form `c` with values in `𝔤^c`, at every site `x` of `Y`, with the unit `a = a(x)` and the spacing `b = b(x)`:

1. `N(𝓡c; x) ≤ CR n_c(x)`;
2. if `T ≥ n_c(x)` and the first differences of `c` satisfy
  `a²‖Ad_{U(γ)}(∇_Uc)(z) - (∇_Uc)(x)‖ ≤ θ(|z - x|₁/b)^β e^{δd'(x, z)}T` for the sites `z` of `X` with
  `|z - x|₁ ≤ a`, with `θ ∈ (0, 2]` and `0 < β ≤ β_d`, then `N(𝓡c - c; x)` is at most `CR(θ + b/a)T`, and the
  first differences of `𝓡c - c` satisfy the same Hölder condition at `x` with `CR(θ + b/a)` in the place of
  `θ`, for the sites with `|x' - x|₁ ≤ b`. -/
theorem LocalisedSetting.exists_response_bounds [NeZero N] [CompactSpace G.carrier]
    [ConnectedSpace G.carrier] (hG : G.LieInput) {L : ℕ} (C : BaseConstants N L) {βd : ℝ} (hβ : 0 < βd)
    (hβ₁ : βd < 1) :
    ∃ δ₀ > 0, ∀ δ, 0 < δ → δ ≤ δ₀ → ∃ ϱ ϑ CR : ℝ, 0 < ϑ ∧ 0 ≤ CR ∧
      ∀ {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ} [NeZero R] [NeZero R']
        (𝔖 : LocalisedSetting he R he' R'), S.L = L → e' ≤ e → 27 ≤ R → 27 ≤ R' → ϱ ≤ (S.L : ℝ) ^ e' →
        ∀ (he₁ : C.P.size.m₁ ≤ e') {M₁ n : ℕ} {g : CubeGrid S.size} {Y₀ : Finset (Site S.size)}, n ≤ S.k →
        𝔖.IsRefinement M₁ n g Y₀ → 𝔖.D'.HasCollar 𝔖.Y →
        ∀ {t τ : ℝ}, 0 ≤ t → t ≤ ϑ → 0 ≤ τ → τ ≤ ϑ →
        ∀ {U : SupportField G 𝔖.X}, IsReferenceField 𝔖 hG t U →
        ∀ {A : Form1 N S.size} {W : Config N S.size}, IsBaseRep 𝔖 hG βd τ (U.extend 1).toConfig A W →
        HasBaseOperators hG C (𝔖.D'.reblock C.P.size.m₁ he₁).toSeqDom (S.toTorus 𝔖.Y)
          ((U.extend 1).toConfig.cast (𝔖.D'.reblock C.P.size.m₁ he₁).size_eq_N0)
          ((𝔖.cutForm A).cast (𝔖.D'.reblock C.P.size.m₁ he₁).size_eq_N0)
          ((𝔖.cutCurrent hG W).cast (𝔖.D'.reblock C.P.size.m₁ he₁).size_eq_N0) (3 * τ) ((1 + βd) / 2) τ →
        ∀ c : Form1 N S.size, (∀ b ∈ bondsIn 𝔖.X, c b.1 b.2 ∈ G.lieC) → ∀ x ∈ 𝔖.Y,
          unitNorm (U.extend 1).toConfig (𝔖.response hG he₁ (U.extend 1).toConfig A W c)
              (𝔖.D.spacingAt x) x ≤
            CR * 𝔖.weightedUnitNorm δ (U.extend 1).toConfig c x ∧
          ∀ β θ T : ℝ, 0 < β → β ≤ βd → 0 < θ → θ ≤ 2 →
            𝔖.weightedUnitNorm δ (U.extend 1).toConfig c x ≤ T →
            (∀ z ∈ 𝔖.X, ∀ γ, IsShortest x z γ → d1 x z ≤ S.L ^ 𝔖.D.toDomSeq.sc x →
              𝔖.D.spacingAt x ^ 2 * gradIncrement (U.extend 1).toConfig c x z γ ≤
                θ * ((d1 x z : ℝ) / S.L ^ 𝔖.D'.toDomSeq.sc x) ^ β *
                  Real.exp (δ * 𝔖.D'.siteDist x z) * T) →
            unitNorm (U.extend 1).toConfig (𝔖.response hG he₁ (U.extend 1).toConfig A W c - c)
                (𝔖.D.spacingAt x) x ≤
              CR * (θ + 𝔖.D'.spacingAt x / 𝔖.D.spacingAt x) * T ∧
            ∀ x' γ, IsShortest x x' γ → d1 x x' ≤ S.L ^ 𝔖.D'.toDomSeq.sc x →
              𝔖.D.spacingAt x ^ 2 * gradIncrement (U.extend 1).toConfig
                  (𝔖.response hG he₁ (U.extend 1).toConfig A W c - c) x x' γ ≤
                CR * (θ + 𝔖.D'.spacingAt x / 𝔖.D.spacingAt x) *
                  ((d1 x x' : ℝ) / S.L ^ 𝔖.D'.toDomSeq.sc x) ^ β * T := by
  have hθ := C.θ_pos
  refine ⟨C.θ / 4, by positivity, fun δ hδ hδθ ↦ ?_⟩
  -- the constants
  obtain ⟨Ka, hKa₀, hKa⟩ := exists_uniform_of_congr (fun S₁ ↦ |affineResponseConstant C ((1 + βd) / 2) δ S₁|)
    (fun _ _ h ↦ congrArg abs (affineResponseConstant_congr C ((1 + βd) / 2) δ h)) L
  obtain ⟨Ks, hKs₀, hKs⟩ := exists_uniform_of_congr (fun S₁ ↦ siteResponseConstant C δ S₁)
    (fun _ _ h ↦ siteResponseConstant_congr C δ h) L
  obtain ⟨Kr, hKr⟩ : ∃ Kr : ℝ, Kr = affineRestConstant L δ * ((L : ℝ) ^ 2 + 620) := ⟨_, rfl⟩
  have hKr₀ : 0 ≤ Kr := by
    have h₁ : 0 ≤ polyExpSup 2 (3 * δ / 8) := zero_le_one.trans (one_le_polyExpSup 2 (by positivity))
    rw [hKr]; unfold affineRestConstant; positivity
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = Real.exp (δ * (3 * L)) := ⟨_, rfl⟩
  have hE₀ : 0 < E := by rw [hE]; exact Real.exp_pos _
  obtain ⟨CR, hCR⟩ : ∃ CR : ℝ, CR = Ks * (Ka + Kr + 216) + (E + 620) := ⟨_, rfl⟩
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast NeZero.one_le
  refine ⟨L + 8 * |Real.log L| / δ, 1 / (5632 * N * (1 + L) ^ 4), CR, by positivity, by rw [hCR]; positivity, ?_⟩
  intro S e e' he he' R R' _ _ 𝔖 hSL hee' hR hR' hϱ he₁ M₁ n gr Y₀ _ hr hcol t τ ht htϑ hτ hτϑ U hU A W hW h c hcm x hx
  subst hSL
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.L_pos
  have hL₀ : (0 : ℝ) < S.L := zero_lt_one.trans_le hL
  -- the block sizes
  have hlogn : 0 ≤ 8 * |Real.log S.L| / δ := by positivity
  have hLe' : S.L ≤ S.L ^ e' := by
    have h₁ : (S.L : ℝ) ≤ (S.L : ℝ) ^ e' := by linarith only [hϱ, hlogn]
    exact_mod_cast h₁
  have hLe : S.L ^ e' ≤ S.L ^ e := Nat.pow_le_pow_right S.L_pos hee'
  have hRM : S.L ≤ R * S.L ^ e := (hLe'.trans hLe).trans (Nat.le_mul_of_pos_left _ (by omega))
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
      (le_mul_of_one_le_left (by positivity) (by exact_mod_cast (by omega : 1 ≤ R)))
  -- the smallness of the constants of the reference field and of the base
  obtain ⟨ϑ, hϑ⟩ : ∃ ϑ : ℝ, ϑ = 1 / (5632 * N * (1 + (S.L : ℝ)) ^ 4) := ⟨_, rfl⟩
  rw [← hϑ] at htϑ hτϑ
  have hsqrt : √(N : ℝ) ≤ N := by
    rw [Real.sqrt_le_left (by positivity)]; exact le_self_pow₀ hN two_ne_zero
  have hsqrt₁ : 1 ≤ √(N : ℝ) := Real.one_le_sqrt.2 hN
  have hkey : 5632 * (√(N : ℝ) * ((S.L : ℝ) ^ 4 * ϑ)) ≤ 1 := by
    have h₁ : 0 < 5632 * (N : ℝ) * (1 + (S.L : ℝ)) ^ 4 := by positivity
    have h₂ : (S.L : ℝ) ^ 4 ≤ (1 + (S.L : ℝ)) ^ 4 := by gcongr; linarith only
    calc 5632 * (√(N : ℝ) * ((S.L : ℝ) ^ 4 * ϑ)) ≤ 5632 * ((N : ℝ) * ((1 + (S.L : ℝ)) ^ 4 * ϑ)) := by
          have h₃ : 0 ≤ ϑ := by rw [hϑ]; positivity
          gcongr
      _ = (5632 * N * (1 + (S.L : ℝ)) ^ 4) * ϑ := by ring
      _ = 1 := by rw [hϑ]; exact mul_one_div_cancel h₁.ne'
  have hsmall : ∀ s : ℝ, 0 ≤ s → s ≤ ϑ → 5632 * (√(N : ℝ) * ((S.L : ℝ) ^ 4 * s)) ≤ 1 := fun s hs hsϑ ↦
    (by gcongr : 5632 * (√(N : ℝ) * ((S.L : ℝ) ^ 4 * s)) ≤ 5632 * (√(N : ℝ) * ((S.L : ℝ) ^ 4 * ϑ))).trans hkey
  have hL2 : (S.L : ℝ) ^ 2 ≤ (S.L : ℝ) ^ 4 := pow_le_pow_right₀ hL (by norm_num)
  have hL4 : (1 : ℝ) ≤ (S.L : ℝ) ^ 4 := one_le_pow₀ hL
  have hsm₂ : ∀ s : ℝ, 0 ≤ s → s ≤ ϑ → 5632 * (√(N : ℝ) * ((S.L : ℝ) ^ 2 * s)) ≤ 1 := fun s hs hsϑ ↦
    (by gcongr : 5632 * (√(N : ℝ) * ((S.L : ℝ) ^ 2 * s)) ≤ 5632 * (√(N : ℝ) * ((S.L : ℝ) ^ 4 * s))).trans
      (hsmall s hs hsϑ)
  have hle : ∀ s : ℝ, 0 ≤ s → s ≤ √(N : ℝ) * s := fun s hs ↦ le_mul_of_one_le_left hs hsqrt₁
  have ht₁ : t ≤ 1 / 4 := by
    have h₁ := hsmall t ht htϑ
    have h₂ := hle ((S.L : ℝ) ^ 4 * t) (by positivity)
    have h₃ : t ≤ (S.L : ℝ) ^ 4 * t := le_mul_of_one_le_left ht hL4
    linarith only [h₁, h₂, h₃]
  have hτ₁ : τ ≤ 1 := by
    have h₁ := hsmall τ hτ hτϑ
    have h₂ := hle ((S.L : ℝ) ^ 4 * τ) (by positivity)
    have h₃ : τ ≤ (S.L : ℝ) ^ 4 * τ := le_mul_of_one_le_left hτ hL4
    linarith only [h₁, h₂, h₃]
  have htN : √(N : ℝ) * ((S.L : ℝ) ^ 2 * t) ≤ 1 / 512 := by linarith only [hsm₂ t ht htϑ]
  have hτL : (S.L : ℝ) ^ 2 * τ ≤ 1 / 32 := by
    linarith only [hsm₂ τ hτ hτϑ, hle ((S.L : ℝ) ^ 2 * τ) (by positivity)]
  have hτN : (S.L : ℝ) ^ 2 * τ ≤ 1 / (48 * √(N : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    have h₁ : 0 ≤ √(N : ℝ) * ((S.L : ℝ) ^ 2 * τ) := by positivity
    linarith only [hsm₂ τ hτ hτϑ, h₁]
  have hsm : √(N : ℝ) * ((S.L : ℝ) ^ 2 * ((S.L : ℝ) ^ 2 * t + 10 * τ)) ≤ 1 / 512 := by
    have h₁ : √(N : ℝ) * ((S.L : ℝ) ^ 2 * ((S.L : ℝ) ^ 2 * t + 10 * τ)) =
        √(N : ℝ) * ((S.L : ℝ) ^ 4 * t) + 10 * (√(N : ℝ) * ((S.L : ℝ) ^ 2 * τ)) := by ring
    rw [h₁]; linarith only [hsmall t ht htϑ, hsm₂ τ hτ hτϑ]
  -- the lattice of the operators
  obtain ⟨S₁, hS₁, hn, ΩD, U', X', J', V', hop, hU', hΩ, hV, hV', hJ', hres⟩ :=
    exists_operator_lattice (c := c) h
  clear h
  have hL₁ : S₁.L = S.L := by rw [hS₁]; rfl
  have hsize : 4 * S.L ^ S.k ≤ S.size := by
    have h₁ : 2 ≤ S.L ^ S.mT := by
      have h₂ := S.three_le_L
      have h₃ : S.L ^ e' ≤ S.L ^ S.mT := Nat.pow_le_pow_right S.L_pos he'
      omega
    calc 4 * S.L ^ S.k = 2 * (2 * S.L ^ S.k) := by ring
      _ ≤ 2 * (S.L ^ S.mT * S.L ^ S.k) := by gcongr
      _ = S.size := by rw [← pow_add]; rfl
  rw [hCR]
  exact site_bounds hr hS₁ hn hop hU' hβ hβ₁ hΩ hV hV' hJ' hres hRM hRM' hcol hδ hδθ hlog hlog' hsize ht ht₁ htN hτ
    hτ₁ hτL hτN hsm hU hW hcm hx hKr₀ hKs₀ (hKa S₁ hL₁) hKr (hKs S₁ hL₁) hE

end CoreLean.WilsonLoop
