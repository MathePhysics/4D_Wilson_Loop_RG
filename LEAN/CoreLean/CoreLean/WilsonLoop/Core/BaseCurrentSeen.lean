module

public import CoreLean.WilsonLoop.Core.BaseCurrentHolder
public import CoreLean.WilsonLoop.Core.SpacingsWeightedDistance
public import CoreLean.WilsonLoop.Core.FirstFormBound
public import CoreLean.WilsonLoop.Core.TwoFormAverageMap

/-!
# The current of a base, seen from a site

The two-form `K = D_U𝐒` and the one-form `p` of the current of a base are bounded in the unit `a`. The operators of
the localised sequence measure in its spacing `b ≤ a`. This file gives their bounds in the spacing, seen from a site
`x`: with `q = b(x)/a(x)` and the weighted distance `d'`, the Hölder norm of `K` has the factor `q`, and the values
of `K` and `p` have the factor `q²`, up to `e^{½δd'(x, z)}` (Core, the proof of `lem:collar-response`).

## Main statements

* `CoreLean.WilsonLoop.LocalisedSetting.spacing_ratio_le`: the ratio `b/a` at two sites.
* `CoreLean.WilsonLoop.IsBaseRep.isHolderSeen_curlForm`: the local Hölder bound of `K`.
* `CoreLean.WilsonLoop.IsBaseRep.sq_mul_norm_curlForm_seen_le`,
  `CoreLean.WilsonLoop.IsBaseRep.pow_three_mul_norm_currentRest_seen_le`: the values of `K` and `p`.
* `CoreLean.WilsonLoop.LocalisedSetting.cutCurrent_eq_landauDivergenceCurrent`: the current in the divergence form
  of the operators.

## References

* Core, `lem:collar-response`, `eq:base-current`, `eq:base-curl-holder`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Transports WalkLocal SFBounds

variable {N : ℕ} {G : GaugeGroup N} {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT}
  {R R' : ℕ} {𝔖 : LocalisedSetting he R he' R'}

/-- **The ratio of the spacing and the unit at two sites**: `b(z)/a(z) ≤ L² e^{¼δd'(x, z)} b(x)/a(x)`. -/
theorem LocalisedSetting.spacing_ratio_le [NeZero R] [NeZero R'] (𝔖 : LocalisedSetting he R he' R') {δ : ℝ}
    (hδ : 0 ≤ δ) (hlog : 8 * Real.log S.L ≤ δ * (R * (S.L : ℝ) ^ e))
    (hlog' : 8 * Real.log S.L ≤ δ * (R' * (S.L : ℝ) ^ e')) (x z : Site S.size) :
    𝔖.D'.spacingAt z / 𝔖.D.spacingAt z ≤
      (S.L : ℝ) ^ 2 * Real.exp (δ / 4 * 𝔖.D'.siteDist x z) * (𝔖.D'.spacingAt x / 𝔖.D.spacingAt x) := by
  have h₁ := LocalisedSetting.spacingAt_le_mul_exp (𝔖 := 𝔖) (δ := δ) hlog' x z
  have h₂ := LocalisedSetting.unitAt_le_mul_exp (𝔖 := 𝔖) (δ := δ) hδ hlog z x
  rw [𝔖.D'.siteDist_comm z x] at h₂
  have hax := 𝔖.D.spacingAt_pos x
  have haz := 𝔖.D.spacingAt_pos z
  have hbx := 𝔖.D'.spacingAt_pos x
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = Real.exp (δ / 8 * 𝔖.D'.siteDist x z) := ⟨_, rfl⟩
  have hE₀ : 0 < E := by rw [hE]; exact Real.exp_pos _
  have hE₂ : Real.exp (δ / 4 * 𝔖.D'.siteDist x z) = E ^ 2 := by
    rw [hE, sq, ← Real.exp_add]; congr 1; ring
  rw [← hE] at h₁ h₂
  rw [hE₂, ← mul_div_assoc, div_le_div_iff₀ haz hax]
  calc 𝔖.D'.spacingAt z * 𝔖.D.spacingAt x
      ≤ (S.L * E * 𝔖.D'.spacingAt x) * (S.L * E * 𝔖.D.spacingAt z) :=
        mul_le_mul h₁ h₂ hax.le (by positivity)
    _ = _ := by ring

/-- The same for the square of the ratio, with the rate `½δ`. -/
theorem LocalisedSetting.sq_spacing_ratio_le [NeZero R] [NeZero R'] (𝔖 : LocalisedSetting he R he' R') {δ : ℝ}
    (hδ : 0 ≤ δ) (hlog : 8 * Real.log S.L ≤ δ * (R * (S.L : ℝ) ^ e))
    (hlog' : 8 * Real.log S.L ≤ δ * (R' * (S.L : ℝ) ^ e')) (x z : Site S.size) :
    (𝔖.D'.spacingAt z / 𝔖.D.spacingAt z) ^ 2 ≤
      (S.L : ℝ) ^ 4 * Real.exp (δ / 2 * 𝔖.D'.siteDist x z) * (𝔖.D'.spacingAt x / 𝔖.D.spacingAt x) ^ 2 := by
  have h := pow_le_pow_left₀ (div_nonneg (𝔖.D'.spacingAt_pos z).le (𝔖.D.spacingAt_pos z).le)
    (𝔖.spacing_ratio_le hδ hlog hlog' x z) 2
  refine h.trans_eq ?_
  have hE : Real.exp (δ / 2 * 𝔖.D'.siteDist x z) = Real.exp (δ / 4 * 𝔖.D'.siteDist x z) ^ 2 := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  rw [hE]
  ring

/-- **The values of `K` in the spacing**, seen from `x`. -/
theorem IsBaseRep.sq_mul_norm_curlForm_seen_le [NeZero R] [NeZero R'] {hG : G.LieInput} {βd τ δ : ℝ}
    (hδ : 0 ≤ δ) (hlog : 8 * Real.log S.L ≤ δ * (R * (S.L : ℝ) ^ e))
    (hlog' : 8 * Real.log S.L ≤ δ * (R' * (S.L : ℝ) ^ e')) (hτ : 0 ≤ τ) {U W : Config N S.size}
    {A : Form1 N S.size} (hW : IsBaseRep 𝔖 hG βd τ U A W) (μ ν : Fin 4) (x z : Site S.size) :
    𝔖.D'.spacingAt z ^ 2 * ‖𝔖.curlForm U A μ ν z‖ ≤
      2 * (S.L : ℝ) ^ 4 * τ * (𝔖.D'.spacingAt x / 𝔖.D.spacingAt x) ^ 2 *
        Real.exp (δ / 2 * 𝔖.D'.siteDist x z) := by
  have haz := 𝔖.D.spacingAt_pos z
  have h₁ := hW.sq_mul_norm_curlForm_le hτ μ ν z
  have h₂ := 𝔖.sq_spacing_ratio_le hδ hlog hlog' x z
  calc 𝔖.D'.spacingAt z ^ 2 * ‖𝔖.curlForm U A μ ν z‖
      = (𝔖.D'.spacingAt z / 𝔖.D.spacingAt z) ^ 2 * (𝔖.D.spacingAt z ^ 2 * ‖𝔖.curlForm U A μ ν z‖) := by
        field_simp
    _ ≤ ((S.L : ℝ) ^ 4 * Real.exp (δ / 2 * 𝔖.D'.siteDist x z) *
          (𝔖.D'.spacingAt x / 𝔖.D.spacingAt x) ^ 2) * (2 * τ) := by gcongr
    _ = _ := by ring

/-- **The values of `p` in the spacing**, seen from `x`. -/
theorem IsBaseRep.pow_three_mul_norm_currentRest_seen_le [NeZero N] [NeZero R] [NeZero R'] {hG : G.LieInput}
    (hGc : G.carrier ≤ G.complexified) (hRM : S.L ≤ R * S.L ^ e) (hcol : 𝔖.D'.HasCollar 𝔖.Y) {βd t τ δ : ℝ}
    (hδ : 0 ≤ δ) (hlog : 8 * Real.log S.L ≤ δ * (R * (S.L : ℝ) ^ e))
    (hlog' : 8 * Real.log S.L ≤ δ * (R' * (S.L : ℝ) ^ e'))
    (ht : 0 ≤ t) (htN : Real.sqrt N * ((S.L : ℝ) ^ 2 * t) ≤ 1 / 512) (hτ : 0 ≤ τ)
    (hτN : (S.L : ℝ) ^ 2 * τ ≤ 1 / (48 * Real.sqrt N)) {U : SupportField G 𝔖.X} (hU : IsReferenceField 𝔖 hG t U)
    {A : Form1 N S.size} {W : Config N S.size} (hW : IsBaseRep 𝔖 hG βd τ (U.extend 1).toConfig A W)
    (μ : Fin 4) (x z : Site S.size) :
    𝔖.D'.spacingAt z ^ 3 * ‖𝔖.currentRest hG (U.extend 1).toConfig A W μ z‖ ≤
      (49 * (S.L : ℝ) ^ 3 + 512 * N * (S.L : ℝ) ^ 2) * (S.L : ℝ) ^ 4 * (t + τ) *
        (𝔖.D'.spacingAt x / 𝔖.D.spacingAt x) ^ 2 * Real.exp (δ / 2 * 𝔖.D'.siteDist x z) := by
  have haz := 𝔖.D.spacingAt_pos z
  have hbz := 𝔖.D'.spacingAt_pos z
  have h₁ := hW.pow_three_mul_norm_currentRest_le hGc hRM hcol ht htN hτ hτN hU μ z
  have h₂ := 𝔖.sq_spacing_ratio_le hδ hlog hlog' x z
  have hq : 𝔖.D'.spacingAt z / 𝔖.D.spacingAt z ≤ 1 := (div_le_one haz).2 (𝔖.spacingAt_le z)
  have hq₀ : 0 ≤ 𝔖.D'.spacingAt z / 𝔖.D.spacingAt z := by positivity
  have h₃ : (𝔖.D'.spacingAt z / 𝔖.D.spacingAt z) ^ 3 ≤ (𝔖.D'.spacingAt z / 𝔖.D.spacingAt z) ^ 2 :=
    pow_le_pow_of_le_one hq₀ hq (by norm_num)
  calc 𝔖.D'.spacingAt z ^ 3 * ‖𝔖.currentRest hG (U.extend 1).toConfig A W μ z‖
      = (𝔖.D'.spacingAt z / 𝔖.D.spacingAt z) ^ 3 *
          (𝔖.D.spacingAt z ^ 3 * ‖𝔖.currentRest hG (U.extend 1).toConfig A W μ z‖) := by field_simp
    _ ≤ ((S.L : ℝ) ^ 4 * Real.exp (δ / 2 * 𝔖.D'.siteDist x z) *
          (𝔖.D'.spacingAt x / 𝔖.D.spacingAt x) ^ 2) *
          ((49 * (S.L : ℝ) ^ 3 + 512 * N * (S.L : ℝ) ^ 2) * (t + τ)) :=
        mul_le_mul (h₃.trans h₂) h₁ (by positivity) (by positivity)
    _ = _ := by ring

/-! ### The operators' sequence -/

section Operators

variable [NeZero R'] {e₁ : ℕ} (he₁ : e₁ ≤ e')

/-- The weighted distance does not depend on the block size. -/
theorem DomainSeq.dF_reblock_cast (D' : DomainSeq S e' he' R') (x z : Site S.size) :
    (D'.reblock e₁ he₁).toSeqDom.dF (x.cast (D'.reblock e₁ he₁).size_eq_N0)
      (z.cast (D'.reblock e₁ he₁).size_eq_N0) = D'.siteDist x z := by
  change (D'.reblock e₁ he₁).siteDist x z = D'.siteDist x z
  exact le_antisymm (DomainSeq.siteDist_le_of_Ω_subset (fun _ ↦ subset_rfl) x z)
    (DomainSeq.siteDist_le_of_Ω_subset (fun _ ↦ subset_rfl) x z)

/-- The configuration of the operators is the cut-off configuration. -/
theorem LocalisedSetting.moveC_cast_cutForm (𝔖 : LocalisedSetting he R he' R') {n : ℕ} (h : S.size = n)
    (U : Config N S.size) (A : Form1 N S.size) :
    AverageHolo.moveC (U.cast h) ((𝔖.cutForm A).cast h) = (𝔖.cutConfig U A).cast h := by
  subst h
  rfl

/-- A shortest path of a lattice of the same size, transported back. -/
private theorem exists_isShortest_castBack {n n' : ℕ} (h : n = n') (V : Config N n) {z z' : Site n}
    {γ : List (Bond n')} (hγ : IsShortest (z.cast h) (z'.cast h) γ) :
    ∃ γ₀ : List (Bond n), IsShortest z z' γ₀ ∧
      ∀ Z : Matrix (Fin N) (Fin N) ℂ, Ad ((V.cast h).hol γ) Z = Ad (V.hol γ₀) Z := by
  subst h
  exact ⟨γ, hγ, fun _ ↦ rfl⟩

/-- **The local Hölder bound of `K`**, seen from the site `x`: it has one power of `b(x)/a(x)`. -/
theorem IsBaseRep.isHolderSeen_curlForm [NeZero N] [NeZero R] {hG : G.LieInput} (hRM : S.L ≤ R * S.L ^ e)
    (hRM' : 2 * S.L ≤ R' * S.L ^ e') (hcol : 𝔖.D'.HasCollar 𝔖.Y) {βd τ δ : ℝ} (hδ : 0 ≤ δ)
    (hlog : 8 * Real.log S.L ≤ δ * (R * (S.L : ℝ) ^ e))
    (hlog' : 8 * Real.log S.L ≤ δ * (R' * (S.L : ℝ) ^ e')) (hβ : 0 ≤ (1 + βd) / 2)
    (hβ₁ : (1 + βd) / 2 ≤ 1) (hτ : 0 ≤ τ) (hτL : S.L * τ ≤ 1 / 32) {U W : Config N S.size}
    (hU : LatticeKappa.IsGField G U) {A : Form1 N S.size} (hW : IsBaseRep 𝔖 hG βd τ U A W) (x : Site S.size) :
    IsHolderSeen (S := (𝔖.D'.reblock e₁ he₁).toSeqDom)
      ((𝔖.cutConfig U A).cast (𝔖.D'.reblock e₁ he₁).size_eq_N0)
      (x.cast (𝔖.D'.reblock e₁ he₁).size_eq_N0) ((1 + βd) / 2) (δ / 2)
      (8 * (S.L : ℝ) ^ 5 * τ * (𝔖.D'.spacingAt x / 𝔖.D.spacingAt x))
      (fun i : Fin 4 × Fin 4 ↦ Form2.cast (𝔖.D'.reblock e₁ he₁).size_eq_N0 (𝔖.curlForm U A) i.1 i.2) := by
  intro y
  obtain ⟨y₀, hy₀⟩ : ∃ y₀ : Site S.size, y₀.cast (𝔖.D'.reblock e₁ he₁).size_eq_N0 = y.1 :=
    ⟨y.1.cast (𝔖.D'.reblock e₁ he₁).size_eq_N0.symm, Site.cast_cast_symm _ _⟩
  have hsc : (𝔖.D'.reblock e₁ he₁).toSeqDom.toDomSeq.sc y.1 = 𝔖.D'.toDomSeq.sc y₀ := by
    rw [← hy₀]; exact (𝔖.D'.reblock e₁ he₁).sc_toSeqDom_cast y₀
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.L_pos
  have haB : aB (𝔖.D'.reblock e₁ he₁).toSeqDom y = (S.L : ℝ) ^ 𝔖.D'.toDomSeq.sc y₀ := by
    unfold aB; rw [hsc]; rfl
  have hsp : SequenceAverages.a0 (𝔖.D'.reblock e₁ he₁).toSeqDom * aB (𝔖.D'.reblock e₁ he₁).toSeqDom y =
      𝔖.D'.spacingAt y₀ := by
    have h₁ := (𝔖.D'.reblock e₁ he₁).spacingAt_eq_vectorBlockSpacing y₀
    rw [hy₀] at h₁
    exact h₁.symm
  have ha := 𝔖.D.spacingAt_pos y₀
  have hb := 𝔖.D'.spacingAt_pos y₀
  have hax := 𝔖.D.spacingAt_pos x
  have hbx := 𝔖.D'.spacingAt_pos x
  refine ⟨2 * (S.L : ℝ) ^ 2 * τ / 𝔖.D.spacingAt y₀ ^ 2,
    6 * (S.L : ℝ) ^ 3 * τ / (𝔖.D.spacingAt y₀ * 𝔖.D'.spacingAt y₀), by positivity, by positivity, ?_, ?_, ?_⟩
  · intro i z hz
    obtain ⟨z, rfl⟩ : ∃ z₀ : Site S.size, z₀.cast (𝔖.D'.reblock e₁ he₁).size_eq_N0 = z :=
      ⟨Site.cast (𝔖.D'.reblock e₁ he₁).size_eq_N0.symm z, Site.cast_cast_symm _ _⟩
    rw [hsc, ← hy₀, dinf_cast] at hz
    dsimp only
    rw [Form2.cast_apply_cast]
    exact hW.norm_curlForm_le_of_near hRM hτ i.1 i.2 hz.le
  · intro i z z' γ hz hz' hne hd hγ
    obtain ⟨z, rfl⟩ : ∃ z₀ : Site S.size, z₀.cast (𝔖.D'.reblock e₁ he₁).size_eq_N0 = z :=
      ⟨Site.cast (𝔖.D'.reblock e₁ he₁).size_eq_N0.symm z, Site.cast_cast_symm _ _⟩
    obtain ⟨z', rfl⟩ : ∃ z₀ : Site S.size, z₀.cast (𝔖.D'.reblock e₁ he₁).size_eq_N0 = z' :=
      ⟨Site.cast (𝔖.D'.reblock e₁ he₁).size_eq_N0.symm z', Site.cast_cast_symm _ _⟩
    rw [hsc, ← hy₀, dinf_cast] at hz hz'
    rw [hsc, CoreLean.Blocks.d1_cast] at hd
    obtain ⟨γ₀, hγ₀, hAd⟩ := exists_isShortest_castBack (𝔖.D'.reblock e₁ he₁).size_eq_N0 (𝔖.cutConfig U A) hγ
    dsimp only
    rw [Form2.cast_apply_cast, Form2.cast_apply_cast, hAd, haB, CoreLean.Blocks.d1_cast]
    exact hW.norm_curlForm_increment_le hRM hRM' hcol hβ hβ₁ hτ hτL hU i.1 i.2 hz hz'
      (fun h ↦ hne (congrArg _ h)) hd hγ₀
  · rw [hsp, ← hy₀, DomainSeq.dF_reblock_cast]
    obtain ⟨q, hq⟩ : ∃ q : ℝ, q = 𝔖.D'.spacingAt y₀ / 𝔖.D.spacingAt y₀ := ⟨_, rfl⟩
    have hq₀ : 0 ≤ q := by rw [hq]; positivity
    have hq₁ : q ≤ 1 := by rw [hq]; exact (div_le_one ha).2 (𝔖.spacingAt_le y₀)
    have hd := 𝔖.D'.siteDist_nonneg x y₀
    have h₁ : q ≤ (S.L : ℝ) ^ 2 * Real.exp (δ / 2 * 𝔖.D'.siteDist x y₀) *
        (𝔖.D'.spacingAt x / 𝔖.D.spacingAt x) := by
      rw [hq]
      refine (𝔖.spacing_ratio_le hδ hlog hlog' x y₀).trans ?_
      have h₂ : Real.exp (δ / 4 * 𝔖.D'.siteDist x y₀) ≤ Real.exp (δ / 2 * 𝔖.D'.siteDist x y₀) :=
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith only [hδ]) hd)
      gcongr
    have h₃ : 𝔖.D'.spacingAt y₀ ^ 2 * (2 * (S.L : ℝ) ^ 2 * τ / 𝔖.D.spacingAt y₀ ^ 2 +
        6 * (S.L : ℝ) ^ 3 * τ / (𝔖.D.spacingAt y₀ * 𝔖.D'.spacingAt y₀)) =
        2 * ((S.L : ℝ) ^ 2 * τ) * q ^ 2 + 6 * ((S.L : ℝ) ^ 3 * τ) * q := by
      rw [hq]; field_simp
    have h₄ : (S.L : ℝ) ^ 2 * τ * q ^ 2 ≤ (S.L : ℝ) ^ 3 * τ * q :=
      mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL (by norm_num)) hτ)
        (by rw [sq]; exact mul_le_of_le_one_left hq₀ hq₁) (sq_nonneg _) (by positivity)
    rw [h₃]
    calc _ ≤ 8 * ((S.L : ℝ) ^ 3 * τ) * q := by linarith only [h₄]
      _ ≤ 8 * ((S.L : ℝ) ^ 3 * τ) * ((S.L : ℝ) ^ 2 * Real.exp (δ / 2 * 𝔖.D'.siteDist x y₀) *
            (𝔖.D'.spacingAt x / 𝔖.D.spacingAt x)) := mul_le_mul_of_nonneg_left h₁ (by positivity)
      _ = _ := by ring

/-- The divergence of a two-form on a lattice of the same size. -/
private theorem Ds2_cast_apply {n n' : ℕ} (h : n = n') (a : ℂ) (V : Config N n) (K : Form2 N n) (μ : Fin 4)
    (x : Site n) : Ds2 a (V.cast h) (Form2.cast h K) μ (x.cast h) = Ds2 a V K μ x := by
  subst h
  rfl

/-- **The current in the divergence form of the operators**: `J = D^*K + p` on the bonds with an end in `Ω'₁`,
on the lattice of the operators. -/
theorem LocalisedSetting.cutCurrent_eq_landauDivergenceCurrent (𝔖 : LocalisedSetting he R he' R')
    (hG : G.LieInput) (U : Config N S.size) (A : Form1 N S.size) (W : Config N S.size) (μ : Fin 4)
    (x : Site (SequenceAverages.N0 (𝔖.D'.reblock e₁ he₁).toSeqDom))
    (hx : (μ, x) ∈ RetainedVariational.supportInteriorBonds (𝔖.D'.reblock e₁ he₁).toSeqDom) :
    (𝔖.cutCurrent hG W).cast (𝔖.D'.reblock e₁ he₁).size_eq_N0 μ x =
      landauDivergenceCurrent (S := (𝔖.D'.reblock e₁ he₁).toSeqDom)
        ((𝔖.cutConfig U A).cast (𝔖.D'.reblock e₁ he₁).size_eq_N0)
        (Form2.cast (𝔖.D'.reblock e₁ he₁).size_eq_N0 (𝔖.curlForm U A)) 0
        ((𝔖.currentRest hG U A W).cast (𝔖.D'.reblock e₁ he₁).size_eq_N0) μ x := by
  obtain ⟨x, rfl⟩ : ∃ z₀ : Site S.size, z₀.cast (𝔖.D'.reblock e₁ he₁).size_eq_N0 = x :=
    ⟨x.cast (𝔖.D'.reblock e₁ he₁).size_eq_N0.symm, Site.cast_cast_symm _ _⟩
  have hmem : ∀ z : Site S.size, z.cast (𝔖.D'.reblock e₁ he₁).size_eq_N0 ∈
      (𝔖.D'.reblock e₁ he₁).toSeqDom.toDomSeq.Ω 1 → z ∈ 𝔖.D'.Ω 1 := fun z hz ↦ by
    have h₁ := ((𝔖.D'.reblock e₁ he₁).toSeqDom.toDomSeq.mem_iff _ 1).1 hz
    rw [(𝔖.D'.reblock e₁ he₁).sc_toSeqDom_cast z] at h₁
    exact (𝔖.D'.toDomSeq.mem_iff z 1).2 h₁
  have hx' : x ∈ 𝔖.D'.Ω 1 ∨ x + unit S.size μ ∈ 𝔖.D'.Ω 1 := by
    rcases hx with h | h
    · exact Or.inl (hmem x h)
    · refine Or.inr (hmem _ ?_)
      rw [Site.cast_add_unit]; exact h
  have ha : PairConcrete.aC (𝔖.D'.reblock e₁ he₁).toSeqDom = (S.spacing 0 : ℂ) :=
    congrArg Complex.ofReal (𝔖.D'.reblock e₁ he₁).a0_toSeqDom
  have h₀ : D0 (S.spacing 0 : ℂ) ((𝔖.cutConfig U A).cast (𝔖.D'.reblock e₁ he₁).size_eq_N0)
      (0 : Form0 N _) μ (x.cast (𝔖.D'.reblock e₁ he₁).size_eq_N0) = 0 := by
    simp [D0, Dfw, Ad]
  unfold landauDivergenceCurrent
  rw [ha]
  simp only [Pi.add_apply]
  rw [h₀, add_zero, Form1.cast_apply_cast, Form1.cast_apply_cast, Ds2_cast_apply]
  exact 𝔖.cutCurrent_eq hG U A W hx'

end Operators

/-! ### The values in the Lie algebra -/

/-- `K` has its values in `𝔤^c`. -/
theorem IsBaseRep.curlForm_mem [NeZero N] {hG : G.LieInput} {βd τ : ℝ} {U W : Config N S.size}
    (hU : ∀ μ x, U μ x ∈ G.complexified) {A : Form1 N S.size} (hW : IsBaseRep 𝔖 hG βd τ U A W) (μ ν : Fin 4)
    (x : Site S.size) : 𝔖.curlForm U A μ ν x ∈ G.lieC := by
  unfold LocalisedSetting.curlForm
  split_ifs with hx
  swap
  · exact (G.lieCSubmodule hG).zero_mem
  by_cases hμν : ν = μ
  · subst hμν
    have h₁ : D1 (S.spacing 0 : ℂ) U A ν ν x = 0 := by unfold D1; rw [sub_self]
    rw [h₁]
    exact (G.lieCSubmodule hG).zero_mem
  classical
  obtain ⟨A', hA'⟩ : ∃ A' : Form1 N S.size, ∀ κ z, A' κ z = if (κ, z) ∈ bondsIn 𝔖.X then A κ z else 0 :=
    ⟨fun κ z ↦ if (κ, z) ∈ bondsIn 𝔖.X then A κ z else 0, fun _ _ ↦ rfl⟩
  have hmem : ∀ κ z, A' κ z ∈ G.lieC := fun κ z ↦ by
    rw [hA']
    split_ifs with h
    · exact hW.form_mem (κ, z) h
    · exact (G.lieCSubmodule hG).zero_mem
  obtain ⟨h₁, h₂, h₃, h₄⟩ := plaqCorners_subset_iff.1
    (mem_innerBondsIn.1 (𝔖.mem_innerBondsIn_X hx μ) ν hμν).1
  have h₄' : x + unit S.size μ + unit S.size ν ∈ 𝔖.X := by rw [add_right_comm]; exact h₄
  have b₁ : (ν, x) ∈ bondsIn 𝔖.X := mem_bondsIn.2 ⟨h₁, h₂⟩
  have b₂ : (μ, x) ∈ bondsIn 𝔖.X := mem_bondsIn.2 ⟨h₁, h₃⟩
  have b₃ : (ν, x + unit S.size μ) ∈ bondsIn 𝔖.X := mem_bondsIn.2 ⟨h₃, h₄'⟩
  have b₄ : (μ, x + unit S.size ν) ∈ bondsIn 𝔖.X := mem_bondsIn.2 ⟨h₂, h₄⟩
  have e₁ : D1 (S.spacing 0 : ℂ) U A μ ν x = D1 (S.spacing 0 : ℂ) U A' μ ν x := by
    unfold D1 Dfw
    rw [hA' ν x, hA' μ x, hA' ν (x + unit S.size μ), hA' μ (x + unit S.size ν),
      ite_eq_left b₁, ite_eq_left b₂, ite_eq_left b₃, ite_eq_left b₄]
  rw [e₁]
  exact D1_mem _ hG hU hmem μ ν x

/-- The cut-off configuration has its values in the complexified group. -/
theorem IsBaseRep.cutConfig_mem {hG : G.LieInput} {βd τ : ℝ} {U W : Config N S.size}
    (hU : ∀ μ x, U μ x ∈ G.complexified) {A : Form1 N S.size} (hW : IsBaseRep 𝔖 hG βd τ U A W) (μ : Fin 4)
    (x : Site S.size) : 𝔖.cutConfig U A μ x ∈ G.complexified := by
  unfold LocalisedSetting.cutConfig LocalisedSetting.cutForm
  split_ifs with h
  · rw [smul_smul]
    exact G.complexified.mul_mem (expU_I_mul_smul_mem_complexified hG _
      (hW.form_mem (μ, x) (mem_bondsIn.2 ⟨𝔖.Y_subset_X h.1, 𝔖.Y_subset_X h.2⟩))) (hU μ x)
  · rw [smul_zero, expU_zero, one_mul]
    exact hU μ x

/-- `p` has its values in `𝔤^c`. -/
theorem IsBaseRep.currentRest_mem [NeZero N] {hG : G.LieInput} {βd τ : ℝ} {U : SupportField G 𝔖.X}
    (hle : G.carrier ≤ G.complexified) {A : Form1 N S.size} {W : Config N S.size}
    (hW : IsBaseRep 𝔖 hG βd τ (U.extend 1).toConfig A W) (μ : Fin 4) (x : Site S.size) :
    𝔖.currentRest hG (U.extend 1).toConfig A W μ x ∈ G.lieC := by
  have hU : ∀ μ x, (U.extend 1).toConfig μ x ∈ G.complexified := fun μ x ↦ hle (U.extend 1 μ x).2
  unfold LocalisedSetting.currentRest
  split_ifs
  · exact (G.lieCSubmodule hG).sub_mem (hW.cutCurrent_mem hle μ x)
      (Ds2_mem _ hG (hW.cutConfig_mem hU) (hW.curlForm_mem hU) μ x)
  · exact (G.lieCSubmodule hG).zero_mem

end CoreLean.WilsonLoop
