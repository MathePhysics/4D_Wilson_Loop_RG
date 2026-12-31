module

public import CoreLean.WilsonLoop.Core.BaseAffineSources
public import CoreLean.WilsonLoop.Core.CollarFlow
public import CoreLean.WilsonLoop.Core.SpacingsWeightedDistance
public import CoreLean.WilsonLoop.Core.WeightedDistancePaths
public import CoreLean.WilsonLoop.Lattice.PathIncrement

/-!
# The rest of a field without its affine form

In the proof of Core, `lem:collar-response` a field `c` is split at a site `x` into the affine form `g` with the same
values and first differences at `x`, and the rest `c - g`. The rest vanishes at `x`, so that its value at `z` is at
most the sum of its covariant first differences along a path from `x` to `z`. The paths of `lem:collar-geometry`(iii)
have the length `r(d'(x, z))`. If this is small in the unit, the differences of the rest are small on the path; if it
is not, the ratio `b/a` of the spacing and the unit is bounded below by the weight.

## Main statements

* `CoreLean.WilsonLoop.norm_le_of_bondPathIn`: a function which vanishes at `x`, along a path from `x`.
* `CoreLean.WilsonLoop.LocalisedSetting.IsAffineFormAt.norm_Dfw_rest_le_of_modulus`,
  `CoreLean.WilsonLoop.LocalisedSetting.IsAffineFormAt.norm_Dfw_rest_le`: the first differences of the rest, for a
  field with the modulus of continuity `eq:response-modulus`, and for every field.
* `CoreLean.WilsonLoop.LocalisedSetting.IsAffineFormAt.spacing_mul_norm_rest_le`: the values of the rest.

## Implementation notes

The Core uses the gauge of the cube of `x` and that the form is affine near `x`. Here the differences are covariant
and the bound of the second differences of `g`, which holds at all sites, is used instead.

## References

* Core, `lem:collar-response`, `eq:remainder-near`, `eq:response-modulus`; `lem:collar-geometry`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Transports LatticePaths

variable {N : ℕ} {G : GaugeGroup N}

/-- **A function along a path**: a function which vanishes at `x` and whose covariant first differences, without the
factor `a⁻¹`, are at most `D` at the sites with the property `P` at a distance at most `m` from `x`, is at most `m D`
at the end of a path of at most `m` bonds. -/
theorem norm_le_of_bondPathIn {n : ℕ} [NeZero n] {V : Config N n} (hV : LatticeKappa.IsGField G V) {f : Form0 N n}
    {P : Site n → Prop} {m : ℕ} {x z : Site n} {D : ℝ}
    (hf : ∀ w, P w → d1 x w ≤ m → ∀ ν, ‖Ad (V ν w) (f (w + unit n ν)) - f w‖ ≤ D) (h : BondPathIn P m x z)
    (hx : f x = 0) : ‖f z‖ ≤ m * D := by
  have hbond : ∀ b : Bond n, P b.site → P b.plus → d1 x b.site ≤ m → d1 x b.plus ≤ m →
      ‖f b.plus‖ ≤ ‖f b.site‖ + D := by
    rintro ⟨w, ν, s⟩ h₁ h₂ h₃ h₄
    cases s
    · have h₅ := hf (w - unit n ν) h₂ h₄ ν
      rw [sub_add_cancel] at h₅
      have h₆ : ‖f (w - unit n ν)‖ ≤ ‖Ad (V ν (w - unit n ν)) (f w)‖ +
          ‖Ad (V ν (w - unit n ν)) (f w) - f (w - unit n ν)‖ := norm_le_norm_add_norm_sub _ _
      rw [G.opNorm_Ad (hV ν (w - unit n ν)) (f w)] at h₆
      exact h₆.trans (add_le_add le_rfl h₅)
    · have h₅ := hf w h₁ h₃ ν
      have h₆ : ‖Ad (V ν w) (f (w + unit n ν))‖ ≤ ‖f w‖ + ‖Ad (V ν w) (f (w + unit n ν)) - f w‖ :=
        norm_le_norm_add_norm_sub' _ _
      rw [G.opNorm_Ad (hV ν w) (f (w + unit n ν))] at h₆
      exact h₆.trans (add_le_add le_rfl h₅)
  obtain ⟨γ, h₁, h₂, h₃, h₄⟩ := h.exists_forall_mem
  have hD : m = 0 ∨ 0 ≤ D := by
    rcases Nat.eq_zero_or_pos m with h₅ | -
    · exact Or.inl h₅
    · exact Or.inr ((norm_nonneg _).trans (hf x h.1 (by rw [Transports.d1_self]; exact Nat.zero_le m) 0))
  have key : ∀ (γ : List (Bond n)) (y : Site n) (k : ℕ), IsPath y γ → (∀ b ∈ γ, P b.site ∧ P b.plus) →
      d1 x y ≤ k → k + γ.length ≤ m → ‖f (pend y γ)‖ ≤ ‖f y‖ + γ.length * D := by
    intro γ
    induction γ with
    | nil => intro y k _ _ _ _; simp [pend]
    | cons b γ ih =>
      intro y k hp hb hk hm
      obtain ⟨rfl, hp⟩ := hp
      obtain ⟨hb₁, hb₂⟩ := List.forall_mem_cons.1 hb
      rw [List.length_cons] at hm
      have h₅ : d1 b.site b.plus ≤ 1 := by
        have h₆ := d1_pend_le (s := b.site) (γ := [b]) ⟨rfl, trivial⟩
        exact h₆
      have h₆ : d1 x b.plus ≤ k + 1 := (Transports.d1_triangle x b.site b.plus).trans (by omega)
      have h₇ := ih b.plus (k + 1) hp hb₂ h₆ (by omega)
      have h₈ := hbond b hb₁.1 hb₁.2 (by omega) (by omega)
      change ‖f (pend b.plus γ)‖ ≤ _
      rw [List.length_cons]; push_cast
      linarith only [h₇, h₈]
  have h₅ := key γ x 0 h₁ h₄ (by rw [Transports.d1_self]) (by omega)
  rw [h₂, hx, norm_zero, zero_add] at h₅
  rcases hD with h₆ | h₆
  · have h₇ : γ.length = 0 := by omega
    rw [h₇] at h₅
    rw [h₆]; exact h₅
  · exact h₅.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h₃) h₆)

variable [NeZero N] {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ} [NeZero R] [NeZero R']
  {𝔖 : LocalisedSetting he R he' R'} {U : SupportField G 𝔖.X} {c g : Form1 N S.size} {x : Site S.size} {T δ : ℝ}

omit [NeZero N] [NeZero R] [NeZero R'] in
/-- The rest vanishes at the site, together with its first differences. -/
theorem LocalisedSetting.IsAffineFormAt.Dfw_eq (hg : 𝔖.IsAffineFormAt G (U.extend 1).toConfig c x T g)
    (κ ν : Fin 4) : Dfw (S.spacing 0 : ℂ) (U.extend 1).toConfig ν (g κ) x =
      Dfw (S.spacing 0 : ℂ) (U.extend 1).toConfig ν (c κ) x := by
  unfold Dfw
  rw [hg.eq_self κ, hg.eq_add κ ν]

omit [NeZero N] [NeZero R] [NeZero R'] in
/-- **The increments of the first differences of the affine form**, from its second differences. -/
theorem LocalisedSetting.IsAffineFormAt.increment_le (hg : 𝔖.IsAffineFormAt G (U.extend 1).toConfig c x T g)
    {w : Site S.size} {γ : List (Bond S.size)} (hγ : IsShortest x w γ) (κ ν : Fin 4) :
    𝔖.D.spacingAt x ^ 2 * ‖Ad ((U.extend 1).toConfig.hol γ) (Dfw (S.spacing 0 : ℂ) (U.extend 1).toConfig ν (g κ) w) -
        Dfw (S.spacing 0 : ℂ) (U.extend 1).toConfig ν (g κ) x‖ ≤
      620 * (S.spacing 0 * d1 x w / 𝔖.D.spacingAt x) * T := by
  have ha := 𝔖.D.spacingAt_pos x
  have ha₀ := S.spacing_pos 0
  have hU : LatticeKappa.IsGField G (U.extend 1).toConfig := (U.extend 1).isGField_toConfig
  have h₁ := norm_transport_sub_le_of_forall_bond (G := G) (V := (U.extend 1).toConfig) hγ (fun b _ ↦ hU _ _)
    (f := Dfw (S.spacing 0 : ℂ) (U.extend 1).toConfig ν (g κ))
    (δ := S.spacing 0 * (620 * T / 𝔖.D.spacingAt x ^ 3)) fun b _ ↦ by
      have h₂ := hg.norm_Dfw_Dfw_le κ b.dir ν b.posCoord.2
      have h₃ : ‖Dfw (S.spacing 0 : ℂ) (U.extend 1).toConfig b.dir
          (Dfw (S.spacing 0 : ℂ) (U.extend 1).toConfig ν (g κ)) b.posCoord.2‖ =
          (S.spacing 0)⁻¹ * ‖Ad ((U.extend 1).toConfig b.dir b.posCoord.2)
            (Dfw (S.spacing 0 : ℂ) (U.extend 1).toConfig ν (g κ) (b.posCoord.2 + unit S.size b.dir)) -
              Dfw (S.spacing 0 : ℂ) (U.extend 1).toConfig ν (g κ) b.posCoord.2‖ := by
        change ‖(S.spacing 0 : ℂ)⁻¹ • _‖ = _
        rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg ha₀.le]
      rw [h₃] at h₂
      have h₄ := (le_div_iff₀' (pow_pos ha 3)).2 h₂
      exact (inv_mul_le_iff₀ ha₀).1 h₄
  refine (mul_le_mul_of_nonneg_left h₁ (sq_nonneg _)).trans_eq ?_
  field_simp

omit [NeZero N] [NeZero R] in
/-- **The first differences of the rest, for a field with a modulus of continuity** (Core, `eq:response-modulus`):
with `s = |w - x|₁/b` they are at most `620(θ + b/a)(1 + s)e^{δd'(x, w)}T/a²`. -/
theorem LocalisedSetting.IsAffineFormAt.norm_Dfw_rest_le_of_modulus
    (hg : 𝔖.IsAffineFormAt G (U.extend 1).toConfig c x T g) (hT : 0 ≤ T) (hδ : 0 ≤ δ) {β θ : ℝ} (hβ : 0 ≤ β)
    (hβ₁ : β ≤ 1) (hθ : 0 ≤ θ) {w : Site S.size}
    (hc : ∀ γ, IsShortest x w γ → 𝔖.D.spacingAt x ^ 2 * gradIncrement (U.extend 1).toConfig c x w γ ≤
      θ * ((d1 x w : ℝ) / S.L ^ 𝔖.D'.toDomSeq.sc x) ^ β * Real.exp (δ * 𝔖.D'.siteDist x w) * T) (κ ν : Fin 4) :
    𝔖.D.spacingAt x ^ 2 *
        ‖Dfw (S.spacing 0 : ℂ) (U.extend 1).toConfig ν (fun y ↦ c κ y - g κ y) w‖ ≤
      620 * ((θ + 𝔖.D'.spacingAt x / 𝔖.D.spacingAt x) * (1 + S.spacing 0 * d1 x w / 𝔖.D'.spacingAt x) *
        Real.exp (δ * 𝔖.D'.siteDist x w) * T) := by
  have ha := 𝔖.D.spacingAt_pos x
  have hb := 𝔖.D'.spacingAt_pos x
  have ha₀ := S.spacing_pos 0
  have hL : (0 : ℝ) < S.L := by exact_mod_cast S.L_pos
  have hU : LatticeKappa.IsGField G (U.extend 1).toConfig := (U.extend 1).isGField_toConfig
  obtain ⟨γ, hγ⟩ := exists_shortest x w
  have hV : (U.extend 1).toConfig.hol γ ∈ G.carrier := hol_mem_of_forall_bond fun b _ ↦ hU _ _
  have h₁ := hg.increment_le hγ κ ν
  have h₂ : ‖Ad ((U.extend 1).toConfig.hol γ) (Dfw (S.spacing 0 : ℂ) (U.extend 1).toConfig ν (c κ) w) -
      Dfw (S.spacing 0 : ℂ) (U.extend 1).toConfig ν (c κ) x‖ ≤ gradIncrement (U.extend 1).toConfig c x w γ :=
    norm_le_pi_norm (fun i : Fin 4 × Fin 4 ↦ Ad ((U.extend 1).toConfig.hol γ)
      (gradU (S.spacing 0 : ℂ) (U.extend 1).toConfig c i w) -
        gradU (S.spacing 0 : ℂ) (U.extend 1).toConfig c i x) (ν, κ)
  have h₃ := (mul_le_mul_of_nonneg_left h₂ (sq_nonneg (𝔖.D.spacingAt x))).trans (hc γ hγ)
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = S.spacing 0 * d1 x w / 𝔖.D'.spacingAt x := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = Real.exp (δ * 𝔖.D'.siteDist x w) := ⟨_, rfl⟩
  have hE₁ : 1 ≤ E := by
    rw [hE]; exact Real.one_le_exp (mul_nonneg hδ (𝔖.D'.siteDist_nonneg x w))
  have hs₀ : 0 ≤ s := by rw [hs]; positivity
  have hs₁ : (d1 x w : ℝ) / S.L ^ 𝔖.D'.toDomSeq.sc x = s := by
    have h₄ : 𝔖.D'.spacingAt x = (S.L : ℝ) ^ 𝔖.D'.toDomSeq.sc x * S.spacing 0 := S.spacing_eq_pow_mul _
    rw [hs, h₄]; field_simp
  have hs₂ : S.spacing 0 * d1 x w / 𝔖.D.spacingAt x = 𝔖.D'.spacingAt x / 𝔖.D.spacingAt x * s := by
    rw [hs]; field_simp
  have hs₃ : s ^ β ≤ 1 + s := by
    refine (Real.rpow_le_rpow hs₀ (by linarith only : s ≤ 1 + s) hβ).trans ?_
    exact (Real.rpow_le_rpow_of_exponent_le (by linarith only [hs₀]) hβ₁).trans_eq (Real.rpow_one _)
  rw [hs₁, ← hE] at h₃
  rw [hs₂] at h₁
  rw [← hs, ← hE]
  have h₄ : ‖Dfw (S.spacing 0 : ℂ) (U.extend 1).toConfig ν (fun y ↦ c κ y - g κ y) w‖ ≤
      ‖Ad ((U.extend 1).toConfig.hol γ) (Dfw (S.spacing 0 : ℂ) (U.extend 1).toConfig ν (c κ) w) -
        Dfw (S.spacing 0 : ℂ) (U.extend 1).toConfig ν (c κ) x‖ +
      ‖Ad ((U.extend 1).toConfig.hol γ) (Dfw (S.spacing 0 : ℂ) (U.extend 1).toConfig ν (g κ) w) -
        Dfw (S.spacing 0 : ℂ) (U.extend 1).toConfig ν (g κ) x‖ := by
    rw [Dfw_fun_sub_apply, ← G.opNorm_Ad hV, Ad_sub, hg.Dfw_eq κ ν]
    refine le_trans (le_of_eq ?_) (norm_sub_le _ _)
    congr 1; abel
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = 𝔖.D'.spacingAt x / 𝔖.D.spacingAt x := ⟨_, rfl⟩
  have hq₀ : 0 ≤ q := by rw [hq]; positivity
  rw [← hq] at h₁ ⊢
  have h₅ : θ * s ^ β * E * T ≤ 620 * (θ * (1 + s) * E * T) := by
    have h₆ : θ * s ^ β * E * T ≤ θ * (1 + s) * E * T := by gcongr
    have h₇ : 0 ≤ θ * (1 + s) * E * T := by positivity
    linarith only [h₆, h₇]
  have h₆ : 620 * (q * s) * T ≤ 620 * (q * (1 + s) * E * T) := by
    have h₇ : q * s * 1 * T ≤ q * (1 + s) * E * T := by gcongr; linarith only
    linarith only [h₇]
  have h₇ := mul_le_mul_of_nonneg_left h₄ (sq_nonneg (𝔖.D.spacingAt x))
  linarith only [h₁, h₃, h₅, h₆, h₇]

omit [NeZero N] in
/-- The unit of `x` in terms of the unit of `w`. -/
private theorem unitAt_le (hδ : 0 ≤ δ) (hlog : 8 * Real.log S.L ≤ δ * (R * (S.L : ℝ) ^ e)) (x w : Site S.size) :
    𝔖.D.spacingAt x ≤ S.L * Real.exp (δ / 8 * 𝔖.D'.siteDist x w) * 𝔖.D.spacingAt w := by
  rw [𝔖.D'.siteDist_comm x w]
  exact LocalisedSetting.unitAt_le_mul_exp hδ hlog w x

omit [NeZero N] in
/-- **The first differences of the rest, for every field**: `(L² + 60)e^{5δ/4 d'(x, w)}T/a²`. -/
theorem LocalisedSetting.IsAffineFormAt.norm_Dfw_rest_le
    (hg : 𝔖.IsAffineFormAt G (U.extend 1).toConfig c x T g) (hT : 0 ≤ T) (hδ : 0 ≤ δ)
    (hlog : 8 * Real.log S.L ≤ δ * (R * (S.L : ℝ) ^ e)) {w : Site S.size} (hw : w ∈ 𝔖.plusSites)
    (hc : 𝔖.weightedUnitNorm δ (U.extend 1).toConfig c x ≤ T) (κ ν : Fin 4) :
    𝔖.D.spacingAt x ^ 2 *
        ‖Dfw (S.spacing 0 : ℂ) (U.extend 1).toConfig ν (fun y ↦ c κ y - g κ y) w‖ ≤
      ((S.L : ℝ) ^ 2 + 60) * (Real.exp (5 * δ / 4 * 𝔖.D'.siteDist x w) * T) := by
  have ha := 𝔖.D.spacingAt_pos x
  have haw := 𝔖.D.spacingAt_pos w
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = 𝔖.D'.siteDist x w := ⟨_, rfl⟩
  have hd₀ : 0 ≤ d := by rw [hd]; exact 𝔖.D'.siteDist_nonneg x w
  have h₁ := (LocalisedSetting.le_weightedUnitNorm (δ := δ) (U := (U.extend 1).toConfig) (c := c) (x := x) hw).trans hc
  have h₂ := unitAt_le (𝔖 := 𝔖) hδ hlog x w
  rw [← hd] at h₁ h₂ ⊢
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = ‖Dfw (S.spacing 0 : ℂ) (U.extend 1).toConfig ν (c κ) w‖ := ⟨_, rfl⟩
  have hp₀ : 0 ≤ p := by rw [hp]; exact norm_nonneg _
  have h₃ : 𝔖.D.spacingAt w ^ 2 * p ≤ Real.exp (δ * d) * T := by
    have h₄ : p ≤ ‖fun i ↦ gradU (S.spacing 0 : ℂ) (U.extend 1).toConfig c i w‖ := by
      rw [hp]
      exact norm_le_pi_norm (fun i : Fin 4 × Fin 4 ↦ gradU (S.spacing 0 : ℂ) (U.extend 1).toConfig c i w) (ν, κ)
    have h₅ : 𝔖.D.spacingAt w ^ 2 * p ≤ unitNorm (U.extend 1).toConfig c (𝔖.D.spacingAt w) w := by
      unfold unitNorm
      have h₆ := mul_le_mul_of_nonneg_left h₄ (sq_nonneg (𝔖.D.spacingAt w))
      have h₇ : 0 ≤ 𝔖.D.spacingAt w * ‖fun μ ↦ c μ w‖ := by positivity
      linarith only [h₆, h₇]
    rw [neg_mul, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)] at h₁
    exact h₅.trans h₁
  have h₄ : 𝔖.D.spacingAt x ^ 2 * p ≤ (S.L : ℝ) ^ 2 * (Real.exp (5 * δ / 4 * d) * T) := by
    have h₅ : Real.exp (δ / 8 * d) ^ 2 * Real.exp (δ * d) = Real.exp (5 * δ / 4 * d) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
    calc 𝔖.D.spacingAt x ^ 2 * p ≤ (S.L * Real.exp (δ / 8 * d) * 𝔖.D.spacingAt w) ^ 2 * p := by gcongr
      _ = (S.L : ℝ) ^ 2 * Real.exp (δ / 8 * d) ^ 2 * (𝔖.D.spacingAt w ^ 2 * p) := by ring
      _ ≤ (S.L : ℝ) ^ 2 * Real.exp (δ / 8 * d) ^ 2 * (Real.exp (δ * d) * T) := by gcongr
      _ = _ := by rw [← h₅]; ring
  have h₅ := hg.norm_Dfw_le κ ν w
  have h₆ : T ≤ Real.exp (5 * δ / 4 * d) * T :=
    le_mul_of_one_le_left hT (Real.one_le_exp (by positivity))
  have h₇ : ‖Dfw (S.spacing 0 : ℂ) (U.extend 1).toConfig ν (fun y ↦ c κ y - g κ y) w‖ ≤
      p + ‖Dfw (S.spacing 0 : ℂ) (U.extend 1).toConfig ν (g κ) w‖ := by
    rw [Dfw_fun_sub_apply, hp]; exact norm_sub_le _ _
  have h₈ := mul_le_mul_of_nonneg_left h₇ (sq_nonneg (𝔖.D.spacingAt x))
  linarith only [h₄, h₅, h₆, h₈]

/-- The constant of the values of the rest. -/
def affineRestConstant (L : ℕ) (δ : ℝ) : ℝ :=
  2818 * (L : ℝ) ^ 2 * collarConst L δ ^ 2 * Real.exp (8 * δ) * polyExpSup 2 (3 * δ / 8)

omit [NeZero N] in
/-- **The values of the rest, seen from `x`** (Core, `eq:remainder-near`): if the first differences of the rest have
the factor `ω ≥ b/a` on `Y'^+` within the unit of `x`, its values in the spacing have the factor `ω(b/a)²`. -/
theorem LocalisedSetting.IsAffineFormAt.spacing_mul_norm_rest_le {M₁ n : ℕ} {gr : CubeGrid S.size}
    {Y₀ : Finset (Site S.size)} (hr : 𝔖.IsRefinement M₁ n gr Y₀) (hcol : 𝔖.D'.HasCollar 𝔖.Y)
    (hg : 𝔖.IsAffineFormAt G (U.extend 1).toConfig c x T g) (hx : x ∈ 𝔖.Y) (hT : 0 ≤ T) (hδ : 0 < δ)
    (hlog : 8 * Real.log S.L ≤ δ * (R * (S.L : ℝ) ^ e)) (hlog' : 8 * Real.log S.L ≤ δ * (R' * (S.L : ℝ) ^ e'))
    (hc : 𝔖.weightedUnitNorm δ (U.extend 1).toConfig c x ≤ T) {ω M : ℝ} (hTM : T ≤ M)
    (hω : 𝔖.D'.spacingAt x / 𝔖.D.spacingAt x ≤ ω)
    (hD : ∀ w ∈ 𝔖.plusSites, d1 x w ≤ S.L ^ 𝔖.D.toDomSeq.sc x → ∀ κ ν, 𝔖.D.spacingAt x ^ 2 *
      ‖Dfw (S.spacing 0 : ℂ) (U.extend 1).toConfig ν (fun y ↦ c κ y - g κ y) w‖ ≤
        ω * (1 + S.spacing 0 * d1 x w / 𝔖.D'.spacingAt x) * Real.exp (5 * δ / 4 * 𝔖.D'.siteDist x w) * M)
    {z : Site S.size} (hz : z ∈ 𝔖.Y) (κ : Fin 4) :
    𝔖.D'.spacingAt z * ‖c κ z - g κ z‖ ≤
      affineRestConstant S.L δ * (ω * (𝔖.D'.spacingAt x / 𝔖.D.spacingAt x) ^ 2 * M) *
        Real.exp (2 * δ * 𝔖.D'.siteDist x z) := by
  have hL₁ : (1 : ℝ) ≤ S.L := by exact_mod_cast S.L_pos
  have ha₀ := S.spacing_pos 0
  obtain ⟨a, ha'⟩ : ∃ a : ℝ, a = 𝔖.D.spacingAt x := ⟨_, rfl⟩
  obtain ⟨b, hb'⟩ : ∃ b : ℝ, b = 𝔖.D'.spacingAt x := ⟨_, rfl⟩
  have ha : 0 < a := by rw [ha']; exact 𝔖.D.spacingAt_pos x
  have hb : 0 < b := by rw [hb']; exact 𝔖.D'.spacingAt_pos x
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = 𝔖.D'.siteDist x z := ⟨_, rfl⟩
  have hd₀ : 0 ≤ d := by rw [hd]; exact 𝔖.D'.siteDist_nonneg x z
  obtain ⟨Cγ, hCγ⟩ : ∃ Cγ : ℝ, Cγ = collarConst S.L δ := ⟨_, rfl⟩
  have hCγL : (S.L : ℝ) ≤ Cγ := by rw [hCγ]; exact le_collarConst S.L hδ.le
  have hCγ₁ : 1 ≤ Cγ := hL₁.trans hCγL
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = Real.exp (δ / 8 * d) := ⟨_, rfl⟩
  have hE₁ : 1 ≤ E := by rw [hE]; exact Real.one_le_exp (by positivity)
  obtain ⟨r, hr'⟩ : ∃ r : ℝ, r = 𝔖.pathBound δ x d := ⟨_, rfl⟩
  have hr₁ : r = Cγ * b * (1 + d) * E := by rw [hr', hCγ, hb', hE]; rfl
  have hr₂ : S.L * b ≤ r := by
    rw [hr₁]
    calc S.L * b = S.L * b * 1 * 1 := by ring
      _ ≤ Cγ * b * (1 + d) * E := by gcongr; linarith only [hd₀]
  have hM : 0 ≤ M := hT.trans hTM
  have hbz : 𝔖.D'.spacingAt z ≤ S.L * E * b := by
    rw [hE, hd, hb']; exact LocalisedSetting.spacingAt_le_mul_exp hlog' x z
  have hq : 0 < b / a := by positivity
  rw [← ha', ← hb'] at hω
  have hω₀ : 0 ≤ ω := hq.le.trans hω
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = polyExpSup 2 (3 * δ / 8) := ⟨_, rfl⟩
  have hP₁ : 1 ≤ P := by rw [hP]; exact one_le_polyExpSup 2 (by positivity)
  have hE8 : 1 ≤ Real.exp (8 * δ) := Real.one_le_exp (by positivity)
  -- the polynomial in the weight
  have hpoly : (1 + d) ^ 2 * Real.exp (13 / 8 * δ * d) ≤ P * Real.exp (2 * δ * d) := by
    have h₁ := one_add_pow_mul_exp_le_polyExpSup 2 (ε := 3 * δ / 8) (by positivity) hd₀
    rw [← hP] at h₁
    have h₂ : Real.exp (13 / 8 * δ * d) = Real.exp (-(3 * δ / 8 * d)) * Real.exp (2 * δ * d) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [h₂, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h₁ (Real.exp_pos _).le
  have hconst : affineRestConstant S.L δ = 2818 * (S.L : ℝ) ^ 2 * Cγ ^ 2 * Real.exp (8 * δ) * P := by
    rw [hCγ, hP]; rfl
  rw [← ha', ← hb', ← hd, hconst]
  have hfinal : ∀ {K : ℝ}, 0 ≤ K → K ≤ 2818 * (S.L : ℝ) ^ 2 * Cγ ^ 2 * Real.exp (8 * δ) →
      K * ((1 + d) ^ 2 * Real.exp (13 / 8 * δ * d)) * (ω * (b / a) ^ 2 * M) ≤
        2818 * (S.L : ℝ) ^ 2 * Cγ ^ 2 * Real.exp (8 * δ) * P * (ω * (b / a) ^ 2 * M) * Real.exp (2 * δ * d) := by
    intro K hK₀ hK
    calc K * ((1 + d) ^ 2 * Real.exp (13 / 8 * δ * d)) * (ω * (b / a) ^ 2 * M)
        ≤ (2818 * (S.L : ℝ) ^ 2 * Cγ ^ 2 * Real.exp (8 * δ)) * (P * Real.exp (2 * δ * d)) *
            (ω * (b / a) ^ 2 * M) := by gcongr
      _ = _ := by ring
  rcases le_or_gt (16 * r) a with hnear | hfar
  · -- the path stays within the unit
    have haL : a = S.spacing 0 * ((S.L ^ 𝔖.D.toDomSeq.sc x : ℕ) : ℝ) := by
      rw [ha']; push_cast; rw [mul_comm]; exact S.spacing_eq_pow_mul _
    have hba : b < a / S.L := by
      rw [lt_div_iff₀ (by linarith only [hL₁])]
      have h₁ : 0 < S.L * b := by positivity
      linarith only [hr₂, hnear, h₁]
    obtain ⟨gσ, hside, Tσ, hTσ, hTY⟩ := hr.exists_grid x hx (by rw [← ha', ← hb']; exact hba)
    have hb₀ : S.spacing 0 ≤ b := by rw [hb']; exact S.spacing_monotone (Nat.zero_le _)
    have hℓ : 16 ≤ S.L ^ 𝔖.D.toDomSeq.sc x := by
      have h₁ : S.spacing 0 * 16 ≤ S.spacing 0 * ((S.L ^ 𝔖.D.toDomSeq.sc x : ℕ) : ℝ) := by
        rw [← haL]
        have h₂ : b ≤ S.L * b := le_mul_of_one_le_left hb.le hL₁
        linarith only [h₂, hr₂, hnear, hb₀]
      exact_mod_cast le_of_mul_le_mul_left h₁ ha₀
    have hsideR : ((S.L ^ 𝔖.D.toDomSeq.sc x : ℕ) : ℝ) ≤ 2 * gσ.side := by exact_mod_cast hside
    have h₁ : 8 * r ≤ S.spacing 0 * gσ.side := by
      have h₂ := mul_le_mul_of_nonneg_left hsideR ha₀.le
      rw [← haL] at h₂
      linarith only [h₂, hnear]
    have hr₀ : 0 ≤ r := by rw [hr₁]; positivity
    have hρ : ((gσ.side : ℕ) : ℝ) ≤ 8 * ((gσ.side / 4 : ℕ) : ℝ) := by
      have h₂ : gσ.side ≤ 8 * (gσ.side / 4) := by omega
      exact_mod_cast h₂
    obtain ⟨m, hm, hpath⟩ := LocalisedSetting.exists_bondPathIn_plusSites_of_isUnion_near (𝔖 := 𝔖) (x := x) (z := z)
      (d := d) hδ.le hlog' hd.symm.le hTσ (ρ := gσ.side / 4)
      (fun w hw ↦ (hTY w (by rw [Blocks.dinf_comm w x]; omega)).symm)
      (fun y hy ↦ hcol y y hy (by rw [Blocks.dinf_self]; exact Nat.zero_le _)) hx hz
      (by rw [← hr']; linarith only [h₁, hr₀])
      (by rw [← hr']; have h₂ := mul_le_mul_of_nonneg_left hρ ha₀.le; linarith only [h₁, h₂])
    rw [← hr'] at hm
    have hmℓ : m ≤ S.L ^ 𝔖.D.toDomSeq.sc x := by
      have h₂ : S.spacing 0 * (m : ℝ) ≤ S.spacing 0 * ((S.L ^ 𝔖.D.toDomSeq.sc x : ℕ) : ℝ) := by
        rw [← haL]; linarith only [hm, hnear, hr₀]
      exact_mod_cast le_of_mul_le_mul_left h₂ ha₀
    obtain ⟨D₀, hD₀⟩ : ∃ D₀ : ℝ, D₀ = ω * (1 + r / b) * Real.exp (5 * δ / 4 * (d + 6)) * M / a ^ 2 := ⟨_, rfl⟩
    have h₂ : ‖c κ z - g κ z‖ ≤ m * (S.spacing 0 * D₀) := by
      refine norm_le_of_bondPathIn (G := G) (V := (U.extend 1).toConfig) (U.extend 1).isGField_toConfig
        (f := fun y ↦ c κ y - g κ y) (P := fun w ↦ 𝔖.D'.siteDist x w ≤ d + 6 ∧ w ∈ 𝔖.plusSites)
        (fun w hw hwm ν ↦ ?_) hpath (by rw [hg.eq_self κ, sub_self])
      have h₃ := hD w hw.2 (hwm.trans hmℓ) κ ν
      rw [← ha', ← hb'] at h₃
      have h₄ : S.spacing 0 * (d1 x w : ℝ) ≤ r :=
        (mul_le_mul_of_nonneg_left (by exact_mod_cast hwm) ha₀.le).trans hm
      have h₅ : ω * (1 + S.spacing 0 * d1 x w / b) * Real.exp (5 * δ / 4 * 𝔖.D'.siteDist x w) * M ≤
          ω * (1 + r / b) * Real.exp (5 * δ / 4 * (d + 6)) * M := by
        have h₆ := hw.1
        gcongr
      have h₆ := (le_div_iff₀' (pow_pos ha 2)).2 (h₃.trans h₅)
      rw [← hD₀] at h₆
      have h₇ : ‖Dfw (S.spacing 0 : ℂ) (U.extend 1).toConfig ν (fun y ↦ c κ y - g κ y) w‖ = (S.spacing 0)⁻¹ *
          ‖Ad ((U.extend 1).toConfig ν w) (c κ (w + unit S.size ν) - g κ (w + unit S.size ν)) -
            (c κ w - g κ w)‖ := by
        change ‖(S.spacing 0 : ℂ)⁻¹ • _‖ = _
        rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg ha₀.le]
      rw [h₇] at h₆
      exact (inv_mul_le_iff₀ ha₀).1 h₆
    have hD₀₀ : 0 ≤ D₀ := by rw [hD₀]; positivity
    have h₃ : ‖c κ z - g κ z‖ ≤ r * D₀ := by
      refine h₂.trans ?_
      rw [← mul_assoc, mul_comm (m : ℝ)]
      exact mul_le_mul_of_nonneg_right hm hD₀₀
    have h₄ : 1 + r / b ≤ 2 * (Cγ * (1 + d) * E) := by
      have h₅ : r / b = Cγ * (1 + d) * E := by rw [hr₁]; field_simp
      have h₆ : 1 * 1 * 1 ≤ Cγ * (1 + d) * E := by gcongr; linarith only [hd₀]
      rw [h₅]; linarith only [h₆]
    have h₅ : E * E * E * Real.exp (5 * δ / 4 * (d + 6)) ≤ Real.exp (8 * δ) * Real.exp (13 / 8 * δ * d) := by
      rw [hE, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith only [hδ])
    calc 𝔖.D'.spacingAt z * ‖c κ z - g κ z‖ ≤ (S.L * E * b) * (r * D₀) := by gcongr
      _ ≤ (S.L * E * b) * (Cγ * b * (1 + d) * E * (ω * (2 * (Cγ * (1 + d) * E)) *
            Real.exp (5 * δ / 4 * (d + 6)) * M / a ^ 2)) := by rw [hD₀, ← hr₁]; gcongr
      _ = 2 * S.L * Cγ ^ 2 * (1 + d) ^ 2 * (E * E * E * Real.exp (5 * δ / 4 * (d + 6))) *
            (ω * (b / a) ^ 2 * M) := by field_simp
      _ ≤ 2 * S.L * Cγ ^ 2 * (1 + d) ^ 2 * (Real.exp (8 * δ) * Real.exp (13 / 8 * δ * d)) *
            (ω * (b / a) ^ 2 * M) := by gcongr
      _ = (2 * S.L * Cγ ^ 2 * Real.exp (8 * δ)) * ((1 + d) ^ 2 * Real.exp (13 / 8 * δ * d)) *
            (ω * (b / a) ^ 2 * M) := by ring
      _ ≤ _ := hfinal (by positivity) (by
          have h₆ : (S.L : ℝ) ≤ (S.L : ℝ) ^ 2 := le_self_pow₀ hL₁ two_ne_zero
          gcongr
          linarith only [h₆, hL₁])
  · -- the ratio of the spacing and the unit is bounded below
    have hzp := 𝔖.Y_subset_plusSites hz
    have h₁ : ‖c κ z‖ ≤ S.L * E * Real.exp (δ * d) * T / a := by
      have haz := 𝔖.D.spacingAt_pos z
      have h₂ := (LocalisedSetting.le_weightedUnitNorm (δ := δ) (U := (U.extend 1).toConfig) (c := c) (x := x)
        hzp).trans hc
      have h₃ := unitAt_le (𝔖 := 𝔖) hδ.le hlog x z
      rw [← hd, ← hE, ← ha'] at h₃
      rw [← hd, neg_mul, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)] at h₂
      have h₄ : 𝔖.D.spacingAt z * ‖c κ z‖ ≤ Real.exp (δ * d) * T := by
        refine le_trans ?_ h₂
        unfold unitNorm
        have h₅ := mul_le_mul_of_nonneg_left (norm_le_pi_norm (fun μ ↦ c μ z) κ) haz.le
        have h₆ : 0 ≤ 𝔖.D.spacingAt z ^ 2 *
          ‖fun i ↦ gradU (S.spacing 0 : ℂ) (U.extend 1).toConfig c i z‖ := by positivity
        linarith only [h₅, h₆]
      rw [le_div_iff₀' ha]
      calc a * ‖c κ z‖ ≤ (S.L * E * 𝔖.D.spacingAt z) * ‖c κ z‖ := by gcongr
        _ = S.L * E * (𝔖.D.spacingAt z * ‖c κ z‖) := by ring
        _ ≤ S.L * E * (Real.exp (δ * d) * T) := by gcongr
        _ = _ := by ring
    have h₂ : ‖g κ z‖ ≤ 10 * T / a := by
      rw [le_div_iff₀' ha, ha']; exact hg.norm_le κ z
    have hEδ : 1 ≤ Real.exp (δ * d) := Real.one_le_exp (by positivity)
    have h₃ : ‖c κ z - g κ z‖ ≤ 11 * (S.L * E * Real.exp (δ * d)) * M / a := by
      have h₄ : 1 * 1 * 1 * T ≤ S.L * E * Real.exp (δ * d) * M := by gcongr
      have h₅ : S.L * E * Real.exp (δ * d) * T ≤ S.L * E * Real.exp (δ * d) * M := by gcongr
      refine (norm_sub_le _ _).trans ((add_le_add h₁ h₂).trans ?_)
      rw [← add_div]
      gcongr
      linarith only [h₄, h₅]
    have h₄ : 1 ≤ 16 * (Cγ * (1 + d) * E) * (b / a) := by
      have h₅ : 16 * (Cγ * (1 + d) * E) * (b / a) = 16 * r / a := by rw [hr₁]; ring
      rw [h₅, le_div_iff₀ ha, one_mul]; exact hfar.le
    have h₅ : 1 ≤ (16 * (Cγ * (1 + d) * E)) ^ 2 * (b / a * ω) := by
      calc (1 : ℝ) ≤ (16 * (Cγ * (1 + d) * E) * (b / a)) ^ 2 := one_le_pow₀ h₄
        _ = (16 * (Cγ * (1 + d) * E)) ^ 2 * (b / a * (b / a)) := by ring
        _ ≤ _ := by gcongr
    have h₆ : E * E * Real.exp (δ * d) * E ^ 2 ≤ Real.exp (13 / 8 * δ * d) := by
      rw [hE, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_exp.2 (by push_cast; linarith only [mul_nonneg hδ.le hd₀])
    calc 𝔖.D'.spacingAt z * ‖c κ z - g κ z‖
        ≤ (S.L * E * b) * (11 * (S.L * E * Real.exp (δ * d)) * M / a) := by gcongr
      _ = 11 * (S.L : ℝ) ^ 2 * (E * E * Real.exp (δ * d)) * (b / a) * M * 1 := by field_simp
      _ ≤ 11 * (S.L : ℝ) ^ 2 * (E * E * Real.exp (δ * d)) * (b / a) * M *
            ((16 * (Cγ * (1 + d) * E)) ^ 2 * (b / a * ω)) := by gcongr
      _ = 2816 * (S.L : ℝ) ^ 2 * Cγ ^ 2 * (1 + d) ^ 2 * (E * E * Real.exp (δ * d) * E ^ 2) *
            (ω * (b / a) ^ 2 * M) := by ring
      _ ≤ 2816 * (S.L : ℝ) ^ 2 * Cγ ^ 2 * (1 + d) ^ 2 * Real.exp (13 / 8 * δ * d) *
            (ω * (b / a) ^ 2 * M) := by gcongr
      _ = (2816 * (S.L : ℝ) ^ 2 * Cγ ^ 2) * ((1 + d) ^ 2 * Real.exp (13 / 8 * δ * d)) *
            (ω * (b / a) ^ 2 * M) := by ring
      _ ≤ _ := hfinal (by positivity) (by
          calc 2816 * (S.L : ℝ) ^ 2 * Cγ ^ 2 = 2816 * (S.L : ℝ) ^ 2 * Cγ ^ 2 * 1 := by ring
            _ ≤ 2818 * (S.L : ℝ) ^ 2 * Cγ ^ 2 * Real.exp (8 * δ) := by gcongr; norm_num)

end CoreLean.WilsonLoop
