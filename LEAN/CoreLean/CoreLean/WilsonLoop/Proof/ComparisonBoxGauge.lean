module

public import CoreLean.WilsonLoop.Proof.CurvatureGauge
public import CoreLean.WilsonLoop.Proof.InsertionGaugeBox

/-!
# The gauge of the background near a new group — [WL] `prop:new-deviation`, `lem:background-gauge`

The proof of [WL] `prop:new-deviation` puts the background, near a group which embeds in the torus,
in a gauge in which it is the exponential of a field bounded by the local curvature.  This file
applies [WL] `lem:background-gauge` (`exists_gauge_background_norm_le`) to the cube `𝒬` about the
group (`InsertionGroup.exists_aligned_comparison_box`), with the number `E` equal to the largest
deviation of a plaquette meeting the enlarged cube `𝒬⁺`, in the units of the top scale.

## Main statements

* `plaqDev_le_maxPlaqDev_of_subset`: the deviation of a plaquette of a set, of either
  orientation, is at most the maximum over the plaquettes which meet the set.
* `plaqDev_le_sq_mul_maxPlaqDev_mul_spacing`: the same in the units of the top scale, the
  hypothesis on `E` of [WL] `lem:background-gauge`.
* `InsertionGroup.exists_gauge_data_of_comparisonRegion`: the set `𝒬⁺`, the side `b` of `𝒬` and,
  if `b E` is small, the gauge on the dependence set of the group.
* `InsertionGroup.exists_gauge_data_of_mul_lt`: the same under the smallness `H b E < r₀` of the
  Schwarz estimate, with the bound `H b E` ([WL] `eq:local-field-size`).

## Implementation notes

* The set `𝒬⁺` and the side `b` are chosen before the smallness of `b E` is assumed.  The two cases
  of the proof of [WL] `prop:new-deviation` (`x ≥ c_an ᾱ` and `x < c_an ᾱ`) thus refer to the same
  `x = c_h b B₃ E`, as `InsertionGroup.norm_le_mul_insertionDeviation` asks.
* The maximum is taken over the plaquettes meeting `𝒬⁺`, not over those of the smaller cube: the
  gauge lemma tests the curvature on all of `𝒬⁺`.
* The cube is aligned with the grid of the fine width `L^m L^k`, which is what
  `exists_gauge_background_norm_le` asks for.  [WL] takes the smallest union of cubes of
  `π_{k+1}`; neither this alignment nor the minimality is asserted here.
* The order `k` of the scales is the order of the background, [WL]'s `k + 1`.

## References

* [WL] `eq:insertion-deviation`, `lem:background-gauge`, `eq:background-gauge-conditions`,
  `eq:background-gauge`, `prop:new-deviation`, `eq:local-field-size`.
-/

@[expose] public section

open Finset CoreLean.RetainedGauge CoreLean.RetainedVariational CoreLean.Transports
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} {G : GaugeGroup N}

/-! ### The curvature on the enlarged cube -/

/-- The positive plaquettes with all corners in a set meet the set. -/
theorem plaquettesIn_subset_plaquettesMeeting {n : ℕ} [NeZero n] (Q : Finset (Site n)) :
    plaquettesIn Q ⊆ plaquettesMeeting Q := fun p hp ↦ by
  obtain ⟨hlt, hsub⟩ := mem_plaquettesIn.1 hp
  have hx := mem_plaqCorners_self p.1 p.2.1 p.2.2
  exact mem_plaquettesMeeting.2 ⟨hlt, not_disjoint_iff.2 ⟨p.1, hx, hsub hx⟩⟩

/-- **A plaquette of a set deviates at most by the maximum over the plaquettes which meet the
set**, in either orientation; a degenerate plaquette has the holonomy `1`. -/
theorem plaqDev_le_maxPlaqDev_of_subset {n : ℕ} [NeZero n] (U : GField G n) {Q : Finset (Site n)}
    {x : Site n} {μ ν : Fin 4} (hx : plaqCorners x μ ν ⊆ Q) :
    (plaqDev U (x, μ, ν) : ℝ) ≤ maxPlaqDev U (plaquettesMeeting Q) :=
  plaqDev_le_of_forall_mem_plaquettesIn (maxPlaqDev_nonneg _ _)
    (fun _ hp ↦ NNReal.coe_le_coe.2 (le_sup (plaquettesIn_subset_plaquettesMeeting Q hp))) hx

/-- **The curvature hypothesis of [WL] `lem:background-gauge`**: `|U(∂p) - 1| ≤ E ξ²` for the
plaquettes `p` of `Q`, with the spacing `ξ = L^{-k}` of the fine lattice and
`E = L^{2k} max_p |U(∂p) - 1|`, the maximum over the plaquettes which meet `Q`. -/
theorem plaqDev_le_sq_mul_maxPlaqDev_mul_spacing {S : Scales} (U : GField G S.size)
    {Q : Finset (Site S.size)} {x : Site S.size} {μ ν : Fin 4} (hx : plaqCorners x μ ν ⊆ Q) :
    (plaqDev U (x, μ, ν) : ℝ) ≤
      ((S.L ^ S.k : ℕ) : ℝ) ^ 2 * maxPlaqDev U (plaquettesMeeting Q) * S.spacing 0 ^ 2 := by
  have hk : S.spacing S.k = 1 := by simp [Scales.spacing]
  have h := (S.le_mul_spacing_zero_div_sq_iff' (β := ((S.L : ℝ) ^ S.k) ^ 2 *
    maxPlaqDev U (plaquettesMeeting Q)) S.k).2
      (mul_le_mul_of_nonneg_left (plaqDev_le_maxPlaqDev_of_subset U hx) (by positivity))
  rwa [hk, div_one, ← Nat.cast_pow] at h

/-! ### The gauge near a group -/

namespace InsertionGroup

variable [NeZero N] [CompactSpace G.carrier] [ConnectedSpace G.carrier] {S : Scales}
  {e R m R₂ M s l : ℕ} [NeZero R] [NeZero l] {he : e ≤ S.mT}

/-- **The gauge of the background near a new group** ([WL] `prop:new-deviation`, "the region" and
"the gauge"; `lem:background-gauge`).  Let `U` be critical on a collared support `W` of a sequence
of domains, and let `A` be a group which embeds in the torus, on the grid of the side `M s`,
`M = L^e`, `s = L^k`, whose comparison region at a traversal `p` lies in the top domain.  There are
a set `Q` of sites of the comparison region (the enlarged cube `𝒬⁺`) and a number
`b ≤ 2 R_t + 1 + 2M` (the side of `𝒬` in the units of the top scale) such that, for
`E = s² max_p |U(∂p) - 1|` over the plaquettes meeting `Q`, if `b E ≤ a₁ R₂ L^m`, there are a gauge
transformation `u` and a `𝔤`-valued form `F` with `U^u = e^{iξF}` on the bonds of the dependence
set of `A` (the `ρ`-neighbourhood of its domain), and with `F`, its differences and the current
of `U` bounded there by `b B₃ E`.

For the current [WL] `eq:background-gauge` has `2 B₃ E`, which is at most `b B₃ E` as `b ≥ 2`; the
latter is what the proof of `prop:new-deviation` uses. -/
theorem exists_gauge_data_of_comparisonRegion
    (D : DomainSeq S e he R) (W : Finset (Site S.size)) (V : Data G S) (U : GField G S.size)
    {r a₀ a₁ B₃ : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput) {g : CubeGrid S.size}
    {κ : Type*} [DecidableEq κ] [Finite κ] {γ : κ → List (Bond S.size)} {h : s * l = S.size}
    {ℓ : κ → Loop l} {Λ : ℝ} {a : ℕ} (A : InsertionGroup g γ) (p : κ × ℕ) (ρ : ℕ)
    (hK : RetainedSupportOrbitAtCutoffs hG S.L m R₂ a₀ a₁ B₃)
    (hc : a₀ ≤ regAvgSmallConst G r S.L) (ha₁ : a₁ ≤ a₀) (hB : 0 ≤ B₃)
    (hL : 11 ≤ S.L) (hk : 1 ≤ S.k) (hm : 2 ≤ m) (hR₂ : 1 ≤ R₂) (hRM : S.L * R₂ * S.L ^ m ≤ M)
    (hW : D.HasCollar W) (hcrit : IsCritical hr D W hG a₀ V (SupportField.restrict W U))
    (hM : M = S.L ^ e) (hs : s = S.L ^ S.k) (hside : g.side = M * s)
    (hρ : 2 * (s + ρ) ≤ M * s) (hγ : IsStepLoops γ s l h ℓ Λ a)
    (hA : A.Embeds M (boxConstant * M) l) (hp : p ∈ A.traversals M)
    (hΩ : A.comparisonRegion M (boxConstant * M) p ⊆ D.Ω S.k) :
    ∃ (Q : Finset (Site S.size)) (b : ℕ),
      Q ⊆ A.comparisonRegion M (boxConstant * M) p ∧
      b ≤ 2 * (boxConstant * M * (A.reachIndex M (boxConstant * M) p + 1)) + 1 + 2 * M ∧
      ∀ E : ℝ, E = (s : ℝ) ^ 2 * maxPlaqDev U (plaquettesMeeting Q) →
        (b : ℝ) * E ≤ a₁ * R₂ * (S.L ^ m : ℕ) →
        ∃ (u : GaugeTransform G.carrier S.size) (F : Form1 N S.size),
          (∀ μ x, F μ x ∈ G.lie) ∧
          (∀ j ∈ bondsIn (A.dependenceSet ρ),
            (u • U).toConfig j.1 j.2 = expU (Complex.I • ((S.spacing 0 : ℂ) • F j.1 j.2)) ∧
            ‖F j.1 j.2‖ ≤ b * B₃ * E ∧
            ‖current (S.spacing 0 : ℂ) hG U.toConfig j.1 j.2‖ ≤ b * B₃ * E) ∧
          ∀ y ∈ A.dependenceSet ρ, ∀ i, ‖gradU (S.spacing 0 : ℂ) 1 F i y‖ ≤ b * B₃ * E := by
  subst hM hs
  have hLpos := S.L_pos
  -- `R₂ L^m ≤ M`, so that the width `L^m` divides `M` and `2 R₂ L^m ≤ 2 M` is at most the side
  have hRm : R₂ * S.L ^ m ≤ S.L ^ e :=
    (Nat.le_mul_of_pos_left _ hLpos).trans ((mul_assoc _ _ _).symm.trans_le hRM)
  have hme : m ≤ e := (Nat.pow_le_pow_iff_right (by omega : 1 < S.L)).1 <|
    (Nat.le_mul_of_pos_left _ hR₂).trans hRm
  obtain ⟨B, x₀, b, hcorner, hcells, hb, hbn, hMb, hbR, hdep, hQ⟩ :=
    A.exists_aligned_comparison_box p ρ hside hρ (pow_dvd_pow S.L hme) hγ hA hp
  refine ⟨_, b, hQ, hbR, fun E hE hmax ↦ ?_⟩
  have hE₀ : 0 ≤ E := hE ▸ mul_nonneg (by positivity) (maxPlaqDev_nonneg _ _)
  have hmin : 2 * (R₂ : ℝ) * (S.L ^ m : ℕ) ≤ b := by
    exact_mod_cast (by rw [mul_assoc]; omega : 2 * R₂ * S.L ^ m ≤ b)
  obtain ⟨u, F, hF, hbonds, hgrad⟩ := exists_gauge_background_norm_le hK hc ha₁ hB hL hk hm hR₂
    hRM hW hcrit hbn hcorner hcells (by rw [hb, mul_assoc]) (by rw [hb, Nat.cast_mul]) hmin
    (hQ.trans hΩ) hE₀ hmax fun _ _ _ hx ↦ hE ▸ plaqDev_le_sq_mul_maxPlaqDev_mul_spacing U hx
  have hb₂ : (2 : ℝ) ≤ b := by
    exact_mod_cast (by have := Nat.pow_pos (n := e) hLpos; omega : 2 ≤ b)
  refine ⟨u, F, hF, fun j hj ↦ ?_, fun y hy ↦ hgrad y (hdep hy)⟩
  obtain ⟨hexp, hnorm, hcur⟩ := hbonds j (bondsIn_mono hdep hj)
  exact ⟨hexp, hnorm, hcur.trans (by gcongr)⟩

/-- **The gauge near a new group in the small case** ([WL] `prop:new-deviation`, the case
`x < c_an ᾱ` of the proof): in the setting of `exists_gauge_data_of_comparisonRegion`, let
`H ≥ B₃` be positive ([WL]'s `c_h B₃`), let `x = H b E` be the local size of the field
(`eq:local-field-size`), and let `r₀ ≤ H a₁ R₂ L^m` ([WL]'s `c_an ᾱ`, for small `γ`).  If
`x < r₀`, the gauge exists and the field, its differences and the current are bounded by `x`.
The set `Q` and the side `b` do not depend on `H` and `r₀`. -/
theorem exists_gauge_data_of_mul_lt
    (D : DomainSeq S e he R) (W : Finset (Site S.size)) (V : Data G S) (U : GField G S.size)
    {r a₀ a₁ B₃ : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput) {g : CubeGrid S.size}
    {κ : Type*} [DecidableEq κ] [Finite κ] {γ : κ → List (Bond S.size)} {h : s * l = S.size}
    {ℓ : κ → Loop l} {Λ : ℝ} {a : ℕ} (A : InsertionGroup g γ) (p : κ × ℕ) (ρ : ℕ)
    (hK : RetainedSupportOrbitAtCutoffs hG S.L m R₂ a₀ a₁ B₃)
    (hc : a₀ ≤ regAvgSmallConst G r S.L) (ha₁ : a₁ ≤ a₀) (hB : 0 ≤ B₃)
    (hL : 11 ≤ S.L) (hk : 1 ≤ S.k) (hm : 2 ≤ m) (hR₂ : 1 ≤ R₂) (hRM : S.L * R₂ * S.L ^ m ≤ M)
    (hW : D.HasCollar W) (hcrit : IsCritical hr D W hG a₀ V (SupportField.restrict W U))
    (hM : M = S.L ^ e) (hs : s = S.L ^ S.k) (hside : g.side = M * s)
    (hρ : 2 * (s + ρ) ≤ M * s) (hγ : IsStepLoops γ s l h ℓ Λ a)
    (hA : A.Embeds M (boxConstant * M) l) (hp : p ∈ A.traversals M)
    (hΩ : A.comparisonRegion M (boxConstant * M) p ⊆ D.Ω S.k) :
    ∃ (Q : Finset (Site S.size)) (b : ℕ),
      Q ⊆ A.comparisonRegion M (boxConstant * M) p ∧
      b ≤ 2 * (boxConstant * M * (A.reachIndex M (boxConstant * M) p + 1)) + 1 + 2 * M ∧
      ∀ H r₀ x : ℝ, B₃ ≤ H → 0 < H → r₀ ≤ H * (a₁ * R₂ * (S.L ^ m : ℕ)) →
        x = H * b * ((s : ℝ) ^ 2 * maxPlaqDev U (plaquettesMeeting Q)) → x < r₀ →
        ∃ (u : GaugeTransform G.carrier S.size) (F : Form1 N S.size),
          (∀ μ y, F μ y ∈ G.lie) ∧
          (∀ j ∈ bondsIn (A.dependenceSet ρ),
            (u • U).toConfig j.1 j.2 = expU (Complex.I • ((S.spacing 0 : ℂ) • F j.1 j.2)) ∧
            ‖F j.1 j.2‖ ≤ x ∧ ‖current (S.spacing 0 : ℂ) hG U.toConfig j.1 j.2‖ ≤ x) ∧
          ∀ y ∈ A.dependenceSet ρ, ∀ i, ‖gradU (S.spacing 0 : ℂ) 1 F i y‖ ≤ x := by
  obtain ⟨Q, b, hQ, hb, hgauge⟩ := A.exists_gauge_data_of_comparisonRegion D W V U hr hG p ρ hK hc
    ha₁ hB hL hk hm hR₂ hRM hW hcrit hM hs hside hρ hγ hA hp hΩ
  refine ⟨Q, b, hQ, hb, fun H r₀ x hBH hH hr₀ hx hlt ↦ ?_⟩
  have hE₀ : 0 ≤ (s : ℝ) ^ 2 * maxPlaqDev U (plaquettesMeeting Q) :=
    mul_nonneg (by positivity) (maxPlaqDev_nonneg _ _)
  obtain ⟨u, F, hF, hbonds, hgrad⟩ := hgauge _ rfl <| le_of_mul_le_mul_left
    ((mul_assoc _ _ _).symm.trans_le (hx ▸ hlt.le.trans hr₀)) hH
  have hle : b * B₃ * ((s : ℝ) ^ 2 * maxPlaqDev U (plaquettesMeeting Q)) ≤ x := by
    rw [hx, mul_comm (b : ℝ)]
    gcongr
  exact ⟨u, F, hF, fun j hj ↦ (hbonds j hj).imp_right (.imp (·.trans hle) (·.trans hle)),
    fun y hy i ↦ (hgrad y hy i).trans hle⟩

end InsertionGroup

end CoreLean.WilsonLoop
