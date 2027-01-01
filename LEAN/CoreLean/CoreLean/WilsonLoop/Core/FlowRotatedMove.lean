module

public import CoreLean.WilsonLoop.Core.ChainFieldDecay
public import CoreLean.WilsonLoop.Core.FlowInterpolation
public import CoreLean.WilsonLoop.Core.LinkSource
public import CoreLean.WilsonLoop.Core.MoveGaugeUnit
public import CoreLean.WilsonLoop.Core.TwoMovesCurl

/-!
# The rotated form of a move in the norms of the flow

Let `ρ = Ad_{e^{iλ̃}}𝒜 - 𝒜` for the interpolation `λ̃` of `l₀` at the point of the block of `x ∈ Y'`, and let
`n = n^β_𝒜(x)`.  Then `N(ρ; z) ≤ C‖l₀‖n e^{½δd'(x, z)}`, the first differences of `ρ` have the modulus `(r/a)^β` at `x`
with the constant `C‖l₀‖n`, and `‖(Λ_Wρ)(z)‖ ≤ C(b/a)²(z)‖l₀‖n e^{½δd'(x, z)}` at the points of the blocks.

## Main statements

* `CoreLean.WilsonLoop.LocalisedSetting.IsInterpolationAt.unitNorm_rotatedSub_le`
* `CoreLean.WilsonLoop.LocalisedSetting.IsInterpolationAt.sq_mul_gradIncrement_rotatedSub_le`
* `CoreLean.WilsonLoop.LocalisedSetting.exists_norm_moveGaugeDeriv_rotated_le`

## References

* Core `lem:collar-flow`, `eq:flow-rho`, "Three linear maps".
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.LocalisedSetting

open Blocks Transports SmallFieldBlocks LatticeKappa RetainedVariational

variable {N : ℕ} {G : GaugeGroup N} {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ}

/-- The norm and the Hölder seminorm of a field at a site of `Y'^+` are at most `n^β_𝒜(x)e^{½δd'(x, y)}`. -/
theorem add_unitHolder_le_holderUnitNorm [NeZero R'] {𝔖 : LocalisedSetting he R he' R'} {δ β : ℝ}
    {U : Config N S.size} {A : Form1 N S.size} {x y : Site S.size} (hy : y ∈ 𝔖.plusSites) :
    unitNorm U A (𝔖.D.spacingAt y) y + 𝔖.unitHolder β U A y ≤
      𝔖.holderUnitNorm δ β U A x * Real.exp (δ / 2 * 𝔖.D'.siteDist x y) := by
  have h₁ : Real.exp (-(δ / 2) * 𝔖.D'.siteDist x y) *
      (unitNorm U A (𝔖.D.spacingAt y) y + 𝔖.unitHolder β U A y) ≤ 𝔖.holderUnitNorm δ β U A x :=
    le_csSup ((𝔖.plusSites.finite_toSet.image _).bddAbove) (Set.mem_image_of_mem _ (show y ∈ {y | y ∈ 𝔖.plusSites} from hy))
  have h₂ := mul_le_mul_of_nonneg_right h₁ (Real.exp_pos (δ / 2 * 𝔖.D'.siteDist x y)).le
  have h₃ : Real.exp (-(δ / 2) * 𝔖.D'.siteDist x y) * Real.exp (δ / 2 * 𝔖.D'.siteDist x y) = 1 := by
    rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
  rwa [mul_right_comm, h₃, one_mul] at h₂

variable [NeZero N] [NeZero R'] {𝔖 : LocalisedSetting he R he' R'} {δ β : ℝ} {U : Config N S.size}
  {H : Form1 N S.size} {x y₀ : Site S.size} {l₀ : Matrix (Fin N) (Fin N) ℂ} {l : Form0 N S.size}

/-- **The norm of `ρ`** (Core, `eq:flow-rho`) at the sites of `Y'^+`. -/
theorem IsInterpolationAt.unitNorm_rotatedSub_le (h : 𝔖.IsInterpolationAt G U y₀ l₀ l) (hRM : 3 ≤ R * S.L ^ e)
    (hl₀ : 620 * (S.L : ℝ) ^ 2 * ‖l₀‖ ≤ 1 / 128) {z : Site S.size} (hz : z ∈ 𝔖.plusSites) :
    unitNorm U (rotatedSub l H) (𝔖.D.spacingAt z) z ≤
      3840 * S.L * ‖l₀‖ * (𝔖.holderUnitNorm δ β U H x * Real.exp (δ / 2 * 𝔖.D'.siteDist x z)) := by
  have hL₁ : (1 : ℝ) ≤ S.L := by exact_mod_cast S.L_pos
  have hl₀n := norm_nonneg l₀
  have hLL : (S.L : ℝ) * ‖l₀‖ ≤ (S.L : ℝ) ^ 2 * ‖l₀‖ :=
    mul_le_mul_of_nonneg_right (le_self_pow₀ hL₁ two_ne_zero) hl₀n
  have hL₀ : ‖l₀‖ ≤ S.L * ‖l₀‖ := le_mul_of_one_le_left hl₀n hL₁
  have ha : S.spacing 0 ≤ 𝔖.D.spacingAt z := S.spacing_monotone (Nat.zero_le _)
  have h₁ := unitNorm_rotated_sub_le (U := U) (l := l) (c := H) (Λ := 60 * S.L * ‖l₀‖) ha
    (by linarith only [hLL, hl₀, mul_nonneg (sq_nonneg (S.L : ℝ)) hl₀n]) (x := z)
    ((h.norm_le z).trans (by linarith only [hL₀, hl₀n])) (h.spacing_mul_norm_le hRM z).1
  have h₂ : unitNorm U H (𝔖.D.spacingAt z) z ≤
      𝔖.holderUnitNorm δ β U H x * Real.exp (δ / 2 * 𝔖.D'.siteDist x z) :=
    (le_add_of_nonneg_right unitHolder_nonneg).trans (add_unitHolder_le_holderUnitNorm (β := β) hz)
  have h₃ := mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ 64 * (60 * S.L * ‖l₀‖))
  linarith only [h₁, h₃]

/-- **The modulus of the first differences of `ρ`** (Core, `eq:flow-rho`) at the site `x`. -/
theorem IsInterpolationAt.sq_mul_gradIncrement_rotatedSub_le (hU : IsGField G U)
    (h : 𝔖.IsInterpolationAt G U (bc 𝔖.D'.toDomSeq x) l₀ l) (hRM : S.L ≤ R * S.L ^ e)
    (hl₀ : 620 * (S.L : ℝ) ^ 2 * ‖l₀‖ ≤ 1 / 128) (hβ : 0 < β) (hβ₁ : β ≤ 1) (hx : x ∈ 𝔖.Y) {z : Site S.size}
    {γ : List (Bond S.size)} (hγ : IsShortest x z γ) (hz : d1 x z ≤ S.L ^ 𝔖.D.toDomSeq.sc x) :
    𝔖.D.spacingAt x ^ 2 * gradIncrement U (rotatedSub l H) x z γ ≤
      535680 * (S.L : ℝ) ^ 2 * ‖l₀‖ * 𝔖.holderUnitNorm δ β U H x *
        ((d1 x z : ℝ) / S.L ^ 𝔖.D.toDomSeq.sc x) ^ β := by
  have hL₀ : (0 : ℝ) < S.L := by exact_mod_cast S.L_pos
  have hL₁ : (1 : ℝ) ≤ S.L := by exact_mod_cast S.L_pos
  have hl₀n := norm_nonneg l₀
  have ha := 𝔖.D.spacingAt_pos x
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = 𝔖.holderUnitNorm δ β U H x := ⟨_, rfl⟩
  have hnx : unitNorm U H (𝔖.D.spacingAt x) x + 𝔖.unitHolder β U H x ≤ n := by
    have h₁ := add_unitHolder_le_holderUnitNorm (𝔖 := 𝔖) (δ := δ) (β := β) (U := U) (A := H) (x := x)
      (𝔖.Y_subset_plusSites hx)
    rwa [𝔖.D'.siteDist_self, mul_zero, Real.exp_zero, mul_one, ← hn] at h₁
  have hN := unitNorm_nonneg (U := U) (c := H) (x := x) ha.le
  have hh : 0 ≤ 𝔖.unitHolder β U H x := unitHolder_nonneg
  have hn₀ : 0 ≤ n := by linarith only [hN, hh, hnx]
  -- the unit at `x` against that of the point of its block
  have hax : 𝔖.D.spacingAt x ≤ S.L * 𝔖.D.spacingAt (bc 𝔖.D'.toDomSeq x) := by
    refine 𝔖.D.spacingAt_le_mul_spacingAt hRM ?_
    have h₁ : bc 𝔖.D'.toDomSeq x = (S.cells _ (𝔖.D'.toDomSeq.sc_le x)).centre
        ((S.cells _ (𝔖.D'.toDomSeq.sc_le x)).cubeOf x) := 𝔖.D'.bc_toDomSeq_eq_centre_cubeOf x
    have h₂ := DomainSeq.two_mul_dinf_centre_cubeOf_lt (𝔖.D'.toDomSeq.sc_le x) x
    rw [← h₁, dinf_comm] at h₂
    have h₃ : S.L ^ 𝔖.D'.toDomSeq.sc x ≤ S.L ^ 𝔖.D.toDomSeq.sc x := Nat.pow_le_pow_right S.L_pos (𝔖.sc_le x)
    omega
  have hLL : (S.L : ℝ) * ‖l₀‖ ≤ (S.L : ℝ) ^ 2 * ‖l₀‖ :=
    mul_le_mul_of_nonneg_right (le_self_pow₀ hL₁ two_ne_zero) hl₀n
  have hLl : ‖l₀‖ ≤ S.L * ‖l₀‖ := le_mul_of_one_le_left hl₀n hL₁
  have h₁ := sq_mul_gradIncrement_rotated_sub_le (G := G) (U := U) (l := l) (c := H) (a := 𝔖.D.spacingAt x)
    (Λ := 620 * (S.L : ℝ) ^ 2 * ‖l₀‖) hU (S.spacing_monotone (Nat.zero_le _)) hl₀ hγ
    (fun y ↦ (h.norm_le y).trans (by linarith only [hLL, hLl, hl₀n]))
    (fun ν y ↦ by
      have j₁ := mul_le_mul_of_nonneg_right hax (norm_nonneg (Dfw (S.spacing 0 : ℂ) U ν l y))
      have j₂ := mul_le_mul_of_nonneg_left (h.norm_Dfw_le ν y) hL₀.le
      linarith only [j₁, j₂, hLL, mul_nonneg hL₀.le hl₀n])
    (fun ν κ y ↦ by
      have j₁ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha.le hax 2)
        (norm_nonneg (Dfw (S.spacing 0 : ℂ) U ν (Dfw (S.spacing 0 : ℂ) U κ l) y))
      have j₂ := mul_le_mul_of_nonneg_left (h.norm_Dfw_Dfw_le ν κ y) (sq_nonneg (S.L : ℝ))
      rw [mul_pow] at j₁
      linarith only [j₁, j₂])
    (M := 5 * n) (fun p hp ↦ unitNorm_le_of_unitHolder_le (G := G) 𝔖 (ν := n) hU hβ.le hx
      (by linarith only [hnx, hh]) (by linarith only [hnx, hN]) (hp.trans hz))
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = (d1 x z : ℝ) / S.L ^ 𝔖.D.toDomSeq.sc x := ⟨_, rfl⟩
  have hr₀ : 0 ≤ r := by rw [hr]; positivity
  have hr₁ : r ≤ 1 := by
    rw [hr, div_le_one (by positivity)]
    exact_mod_cast hz
  have hrβ : r ≤ r ^ β := by
    have j₁ := Real.rpow_le_rpow_of_exponent_ge' hr₀ hr₁ hβ.le hβ₁
    rwa [Real.rpow_one] at j₁
  have hrβ₀ : 0 ≤ r ^ β := Real.rpow_nonneg hr₀ β
  have h₂ : S.spacing 0 * d1 x z / 𝔖.D.spacingAt x = r := by
    have j₁ : 𝔖.D.spacingAt x = (S.L : ℝ) ^ 𝔖.D.toDomSeq.sc x * S.spacing 0 := S.spacing_eq_pow_mul _
    have j₂ := (S.spacing_pos 0).ne'
    rw [j₁, hr]; field_simp
  have h₃ : 𝔖.D.spacingAt x ^ 2 * gradIncrement U H x z γ ≤ n * r ^ β := by
    rcases Nat.eq_zero_or_pos (d1 x z) with h0 | h0
    · rw [gradIncrement_of_d1_eq_zero hγ h0, mul_zero]; positivity
    · have j₁ := gradIncrement_le_unitHolder (𝔖 := 𝔖) (β := β) (U := U) (c := H) (𝔖.mem_X_of_d1_le hx hz)
        (fun hxz ↦ by rw [← hxz, d1_self] at h0; exact absurd h0 (lt_irrefl 0)) hz hγ
      rw [← hr] at j₁
      exact j₁.trans (mul_le_mul_of_nonneg_right (by linarith only [hnx, hN]) hrβ₀)
  rw [h₂] at h₁
  rw [← hr, ← hn]
  have h₄ := mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ 64 * (620 * (S.L : ℝ) ^ 2 * ‖l₀‖))
  have h₅ := mul_le_mul_of_nonneg_left hrβ (by positivity : 0 ≤ 160 * (620 * (S.L : ℝ) ^ 2 * ‖l₀‖) * (5 * n))
  linarith only [h₁, h₄, h₅]

/-- **The gauge of the move by `ρ`** (Core, `lem:collar-flow`, "Three linear maps"): it is of the second order in
`b/a`, and has the factor `‖l₀‖`. -/
theorem exists_norm_moveGaugeDeriv_rotated_le (G : GaugeGroup N) [CompactSpace G.carrier] {L : ℕ} (hL : 3 ≤ L) :
    ∃ c₀ C : ℝ, 0 < c₀ ∧ 0 < C ∧ ∀ {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT}
      {R R' : ℕ} [NeZero R'] (𝔖 : LocalisedSetting he R he' R'), S.L = L → 3 ≤ R * S.L ^ e → S.L ≤ R * S.L ^ e →
      2 * S.L ≤ R' * S.L ^ e' → 𝔖.D'.HasCollar 𝔖.Y → ∀ {e₁ : ℕ} (he₁ : e₁ ≤ e') {t : ℝ}, 0 ≤ t →
      t ≤ c₀ → ∀ {hG : G.LieInput} {U : SupportField G 𝔖.X}, IsReferenceField 𝔖 hG t U →
      ∀ {A H : Form1 N S.size}, (∀ z ∈ 𝔖.Y, ∀ μ, 𝔖.D.spacingAt z * ‖A μ z‖ ≤ c₀) →
      ∀ {y₀ : Site S.size} {l₀ : Matrix (Fin N) (Fin N) ℂ} {l : Form0 N S.size},
      𝔖.IsInterpolationAt G (U.extend 1).toConfig y₀ l₀ l → 620 * (S.L : ℝ) ^ 2 * ‖l₀‖ ≤ 1 / 128 →
      ∀ {δ β : ℝ}, 0 ≤ δ → δ ≤ 1 → ∀ x, ∀ z ∈ 𝔖.Y, bc 𝔖.D'.toDomSeq z = z →
      ‖moveGaugeDeriv (𝔖.D'.reblock e₁ he₁).toSeqDom
          ((𝔖.cutConfig (U.extend 1).toConfig A).cast (𝔖.D'.reblock e₁ he₁).size_eq_N0)
          ((rotatedSub l H).cast (𝔖.D'.reblock e₁ he₁).size_eq_N0) (z.cast (𝔖.D'.reblock e₁ he₁).size_eq_N0)‖ ≤
        C * (𝔖.D'.spacingAt z / 𝔖.D.spacingAt z) ^ 2 *
          (‖l₀‖ * (𝔖.holderUnitNorm δ β (U.extend 1).toConfig H x * Real.exp (δ / 2 * 𝔖.D'.siteDist x z))) := by
  obtain ⟨c₀, C, hc₀, hC, hsq⟩ := exists_norm_moveGaugeDeriv_le_sq (N := N) G hL
  have hL₀ : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hL₁ : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  refine ⟨c₀ / L, C * (3840 * (L : ℝ) ^ 3 * Real.exp (2 * L)), by positivity, by positivity, ?_⟩
  intro S e e' he he' R R' _ 𝔖 hSL hRM₃ hRM hRM' hcol e₁ he₁ t ht htc hG U hU A H hA y₀ l₀ l h hl₀ δ β hδ hδ₁ x z hz hzb
  subst hSL
  have hcc : c₀ / S.L ≤ c₀ := div_le_self hc₀.le hL₁
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = 𝔖.holderUnitNorm δ β (U.extend 1).toConfig H x := ⟨_, rfl⟩
  have hn₀ : 0 ≤ n := hn ▸ holderUnitNorm_nonneg
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = Real.exp (δ / 2 * 𝔖.D'.siteDist x z) := ⟨_, rfl⟩
  have hT₀ : 0 < T := by rw [hT]; exact Real.exp_pos _
  refine (hsq 𝔖 rfl hRM' hcol he₁ ht (htc.trans hcc) hU (A := A) (K := rotatedSub l H) z hz hzb
    (m := 3840 * (S.L : ℝ) ^ 3 * Real.exp (2 * S.L) * (‖l₀‖ * (n * T))) (by positivity) fun w hw ↦ ?_).trans_eq
    (by rw [← hn, ← hT]; ring)
  -- the sites of the block of `z`
  have hwz : dinf z w ≤ S.L ^ 𝔖.D'.toDomSeq.sc z := by rw [dinf_comm]; omega
  have hwY : w ∈ 𝔖.Y := by
    rcases Nat.eq_zero_or_pos (𝔖.D'.toDomSeq.sc z) with h0 | h1
    · rw [h0, pow_zero] at hw
      have h₁ : w = z := dinf_eq_zero.1 (by omega)
      rw [h₁]; exact hz
    · obtain ⟨j, hj⟩ : ∃ j, j = 𝔖.D'.toDomSeq.sc z := ⟨_, rfl⟩
      have hjk : j ≤ S.k := hj ▸ 𝔖.D'.toDomSeq.sc_le z
      have hcentre : (S.cells j hjk).centre ((S.cells j hjk).cubeOf z) = z := by
        subst hj
        exact (𝔖.D'.bc_toDomSeq_eq_centre_cubeOf z).symm.trans hzb
      have hcube : (S.cells j hjk).cubeOf w = (S.cells j hjk).cubeOf z := by
        refine Cubes.near_zero.1 (CubeGrid.near_cubeOf_iff_dinf_centre_le.2 ?_)
        rw [hcentre, mul_zero, add_zero, Scales.cells_side, hj]
        omega
      have hzΩ : z ∈ 𝔖.D'.Ω j := 𝔖.D'.mem_toDomSeq_Ω.1 ((𝔖.D'.toDomSeq.mem_iff z _).2 hj.le)
      exact hcol.Ω_one_subset (𝔖.D'.Ω_anti (by omega : 1 ≤ j)
        (𝔖.D'.isUnion_cells hjk z hzΩ (CubeGrid.mem_sites.2 hcube)))
  have haz : 𝔖.D.spacingAt z ≤ S.L * 𝔖.D.spacingAt w := by
    refine 𝔖.D.spacingAt_le_mul_spacingAt hRM ?_
    have h₃ : S.L ^ 𝔖.D'.toDomSeq.sc z ≤ S.L ^ 𝔖.D.toDomSeq.sc z := Nat.pow_le_pow_right S.L_pos (𝔖.sc_le z)
    omega
  refine ⟨fun μ ↦ ?_, ?_⟩
  · have h₁ := mul_le_mul_of_nonneg_right haz (norm_nonneg (A μ w))
    have h₂ := mul_le_mul_of_nonneg_left (hA w hwY μ) hL₀.le
    rw [mul_div_cancel₀ _ hL₀.ne'] at h₂
    linarith only [h₁, h₂]
  · have h₁ := unitNorm_le_sq_mul (U := (U.extend 1).toConfig) (c := rotatedSub l H) (x := w) (𝔖.D.spacingAt_pos z).le
      (𝔖.D.spacingAt_pos w).le hL₁ haz
    have h₂ := h.unitNorm_rotatedSub_le (δ := δ) (β := β) (H := H) (x := x) hRM₃ hl₀ (𝔖.Y_subset_plusSites hwY)
    have h₃ : 𝔖.D'.siteDist z w ≤ 4 * (1 : ℕ) * S.L :=
      𝔖.D'.siteDist_le_of_dinf_le (c := 1) (by omega) (by rw [one_mul]; exact hwz)
    have h₄ : Real.exp (δ / 2 * 𝔖.D'.siteDist x w) ≤ T * Real.exp (2 * S.L) := by
      rw [hT, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have j₁ := mul_le_mul_of_nonneg_left (𝔖.D'.siteDist_triangle x z w) (by positivity : 0 ≤ δ / 2)
      have j₂ := mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ δ / 2)
      have j₃ := mul_le_mul_of_nonneg_right hδ₁ hL₀.le
      push_cast at j₂
      linarith only [j₁, j₂, j₃]
    rw [← hn] at h₂
    have h₅ := mul_le_mul_of_nonneg_left h₄ (by positivity : 0 ≤ 3840 * S.L * ‖l₀‖ * n)
    have h₆ := mul_le_mul_of_nonneg_left (h₂.trans (by linarith only [h₅] :
      _ ≤ 3840 * S.L * ‖l₀‖ * n * (T * Real.exp (2 * S.L)))) (by positivity : 0 ≤ (S.L : ℝ) ^ 2)
    linarith only [h₁, h₆]

end CoreLean.WilsonLoop.LocalisedSetting

end

end
