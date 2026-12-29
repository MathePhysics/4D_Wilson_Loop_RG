module

public import CoreLean.WilsonLoop.Core.PlaquetteHolder
public import CoreLean.WilsonLoop.Core.LocalisedPlaquettes
public import CoreLean.WilsonLoop.Core.SupportedTheorems

/-!
# A large plaquette of a minimiser is large on a ball

The plaquettes of a field of `𝔘_W(ε)` at two points at a distance `d ≤ a_i` near the layer `i`
differ by at most `Bε((d/a_i)^{1/2} + ε)(a₀/a_i)²`.  So a plaquette which is large compared with `ε²`
is large on a ball about its first corner (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`,
`lem:plaquette-ball`).

## Main statements

* `CoreLean.WilsonLoop.exists_plaquetteBall`: `lem:plaquette-ball`.

## Implementation notes

* The Core states the lemma for the minimal configuration `U` of data which are regular with the
  constant `ε₁`.  The proof uses the regularity `U ∈ 𝔘_W(B₃ε₁)` of `thm:minimiser`(i) only, so the
  statement is for every field of `𝔘_W(ε)`; the Core's case is `ε = B₃ε₁`.
* The point `x` is a point of `Ω_i`; it need not lie outside `Ω_{i+1}`.
* The Core takes a cube in the layer `i` or `i + 1` and asks for the distance `2s_⋆a_{i+1}` from
  the complement of `W`.  One cube in the unit of the layer `i` is enough
  (`Core/PlaquetteHolder.lean`), and the distance is `s a_i`.  The condition on the block size
  `M = L^e` and the separation `R` is `s L ≤ RM`, which holds for `R = 27` if `e` is large.

## References

* Core, `lem:plaquette-ball`, `thm:minimiser`(iv), `thm:support`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages RetainedGauge WalkLocal RetainedVariational Blocks

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- Reduction modulo a period and the identification of two equal periods. -/
private theorem cast_reduceCover {n n' : ℕ} (e : n = n') (z : CoverSite) :
    (reduceCover n z).cast e = reduceCover n' z := by
  subst e
  rfl

/-- The distance of a reduced point from `x` is at most that in the covering lattice. -/
private theorem dinf_reduceCover_le {n : ℕ} [NeZero n] {x : Site n} {z : CoverSite} {m : ℕ}
    (h : ∀ μ, |z μ - (x μ).valMinAbs| ≤ (m : ℕ)) : dinf (reduceCover n z) x ≤ m := by
  refine Finset.sup_le fun μ _ ↦ ?_
  have e : reduceCover n z μ - x μ = ((z μ - (x μ).valMinAbs : ℤ) : ZMod n) := by
    rw [Int.cast_sub, ZMod.coe_valMinAbs]
    rfl
  rw [e]
  refine (cd_intCast_le _).trans ?_
  have h1 := h μ
  rw [Int.abs_eq_natAbs] at h1
  exact_mod_cast h1

/-- The points near a point of `Ω_j` lie in `Ω_{j-1}`. -/
private theorem mem_Ω_pred {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} (D : DomainSeq S e he R)
    {s : ℕ} (hs : s * S.L ≤ R * S.L ^ e) {j : ℕ} (hj : j ≤ S.k) {x y : Site S.size}
    (hx : x ∈ D.Ω j) (hxy : dinf y x ≤ s * S.L ^ j) : y ∈ D.Ω (j - 1) := by
  rcases j with _ | _ | i
  · exact D.Ω_zero ▸ Finset.mem_univ y
  · exact D.Ω_zero ▸ Finset.mem_univ y
  by_contra hy
  have h1 := D.sep (i + 1) (Nat.succ_pos i) (by omega) y (Finset.mem_compl.2 hy) x hx
  have h2 : s * S.L ^ (i + 1 + 1) ≤ R * S.L ^ e * S.L ^ (i + 1) := by
    rw [pow_succ' S.L (i + 1), ← mul_assoc]
    exact Nat.mul_le_mul_right _ hs
  omega

/-- **A large plaquette of a minimiser is large on a ball** (Core, `lem:plaquette-ball`): there are
numbers `s`, `c > 0`, and `B > 0`, which depend on `L` and `G` only, with the following property.
Let `U ∈ 𝔘_W(ε)` with `ε ≤ c` for a sequence of domains with `s L ≤ RM`, and let `x ∈ Ω_i` be a
point such that the points within the distance `s a_i` of `x` lie in `W`.  Then

* for a point `x'` with `|x' - x|₁ ≤ a_i` the plaquettes of one orientation at `x` and `x'` differ
  by at most `Bε((|x' - x|₁/a_i)^{1/2} + ε)(a₀/a_i)²`;
* with `τ = (a_i/a₀)²|U(∂p) - 1|` for the plaquette `p` at `x`, if `Bε² ≤ τ/4`, then
  `(a_i/a₀)²|U(∂p') - 1| ≥ τ/2` for the plaquettes `p'` of the directions of `p` at the points `x'`
  with `|x' - x|₁ ≤ (τ/(4Bε))² a_i`. -/
theorem exists_plaquetteBall [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
    [ConnectedSpace G.carrier] (hG : G.LieInput) {L : ℕ} (hL : 3 ≤ L) :
    ∃ (s : ℕ) (c B : ℝ), 0 < s ∧ 0 < c ∧ 0 < B ∧
      ∀ {S : Scales}, S.L = L → ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R]
      (D : DomainSeq S e he R), s * S.L ≤ R * S.L ^ e → ∀ {W : Finset (Site S.size)} {U : SupportField G W} {ε : ℝ},
      0 ≤ ε → ε ≤ c → U ∈ regularFields D W hG ε → ∀ {i : ℕ}, i ≤ S.k → ∀ {x : Site S.size},
      x ∈ D.Ω i → (∀ y, dinf y x ≤ s * S.L ^ i → y ∈ W) → ∀ μ ν : Fin 4,
      (∀ x', d1 x' x ≤ S.L ^ i →
        |(plaqDev (U.extend 1) (x', μ, ν) : ℝ) - plaqDev (U.extend 1) (x, μ, ν)| ≤
          B * ε * (((d1 x' x : ℝ) / (S.L : ℝ) ^ i) ^ (1 / 2 : ℝ) + ε) *
            (S.spacing 0 / S.spacing i) ^ 2) ∧
      ∀ τ : ℝ, τ = (S.spacing i / S.spacing 0) ^ 2 * plaqDev (U.extend 1) (x, μ, ν) →
        B * ε ^ 2 ≤ τ / 4 → ∀ x', (d1 x' x : ℝ) ≤ (τ / (4 * B * ε)) ^ 2 * (S.L : ℝ) ^ i →
          τ / 2 ≤ (S.spacing i / S.spacing 0) ^ 2 * plaqDev (U.extend 1) (x', μ, ν) := by
  by_cases hodd : Odd L
  swap
  · exact ⟨1, 1, 1, one_pos, one_pos, one_pos, fun {S} hSL ↦ absurd (hSL ▸ S.odd_L) hodd⟩
  obtain ⟨m₀, hBox⟩ := retained_landau_box_at_least (SeqDom.torus L hodd hL) G hG G.isClosed_mats
    (isConnected_iff_connectedSpace.2 inferInstance)
  have hLL : (SeqDom.torus L hodd hL).L = L := rfl
  rw [hLL] at hBox
  set m₁ := max m₀ 2
  have h9 : 8 ≤ L ^ m₁ := by
    have h1 : 3 ^ 2 ≤ L ^ 2 := Nat.pow_le_pow_left hL 2
    have h2 : L ^ 2 ≤ L ^ m₁ := Nat.pow_le_pow_right (by omega) (le_max_right _ _)
    omega
  have hSize : 2 ≤ 21 * L * L ^ m₁ := by
    calc 2 ≤ 21 * L := by omega
      _ ≤ 21 * L * L ^ m₁ := Nat.le_mul_of_pos_right _ (by omega)
  obtain ⟨c, C, hc, hC, H⟩ := exists_abs_hs_plaq_sub_le hG hL hodd hSize h9
    (hBox m₁ (21 * L) (le_max_left _ _) le_rfl)
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  refine ⟨(21 * L + 4) * L ^ m₁, c, C + (L : ℝ) ^ 2, by positivity, hc, by positivity, ?_⟩
  intro S hSL e he R _ D hRM W U ε hε hεc hU i hi x hx hW μ ν
  subst hSL
  have ha0 : 0 < S.spacing 0 := S.spacing_pos 0
  have hai : 0 < S.spacing i := S.spacing_pos i
  -- the comparison of the plaquettes
  have hcomp : ∀ x', d1 x' x ≤ S.L ^ i →
      |(plaqDev (U.extend 1) (x', μ, ν) : ℝ) - plaqDev (U.extend 1) (x, μ, ν)| ≤
        C * ε * (((d1 x' x : ℝ) / (S.L : ℝ) ^ i) ^ (1 / 2 : ℝ) + ε) *
          (S.spacing 0 / S.spacing i) ^ 2 := by
    intro x' hx'
    set x₀ : CoverSite := fun κ ↦ (x κ).valMinAbs with hx₀
    set z : CoverSite := fun κ ↦ x₀ κ + (x' κ - x κ).valMinAbs with hz
    have hrx : reduceCover S.size x₀ = x := funext fun κ ↦ ZMod.coe_valMinAbs _
    have hrz : reduceCover S.size z = x' := funext fun κ ↦ by
      change ((x₀ κ + (x' κ - x κ).valMinAbs : ℤ) : ZMod S.size) = x' κ
      rw [Int.cast_add, ZMod.coe_valMinAbs, ZMod.coe_valMinAbs, add_sub_cancel]
    have hd : ∑ κ, (z κ - x₀ κ).natAbs = d1 x' x := Finset.sum_congr rfl fun κ _ ↦ by
      rw [hz]
      simp only [add_sub_cancel_left]
      rfl
    have hreg := ((supportedRegularField_toSupported_iff (D := D) hG ε U hε).2 hU).2
    rw [SupportField.supportedConfigValue_toSupported] at hreg
    have hgroup : ∀ κ w, ((U.extend 1).toConfig.cast D.size_eq_N0) κ w ∈ G.carrier :=
      fun κ w ↦ by
        rw [← GField.toConfig_cast]
        exact GField.isGField_toConfig _ κ w
    have h := H D.toSeqDom rfl _ _ ε hε hεc hgroup hreg i hi x₀ (fun y hy ↦ by
      have hyx : dinf (reduceCover S.size y) x ≤ (21 * S.L + 4) * S.L ^ m₁ * S.L ^ i :=
        dinf_reduceCover_le fun κ ↦ (hy κ).trans (by rw [pow_add, mul_assoc])
      rw [← cast_reduceCover D.size_eq_N0]
      refine ⟨Site.cast_mem_image_cast.2 (hW _ hyx), ?_⟩
      change D.toSeqDom.ef ((reduceCover S.size y).cast D.size_eq_N0) ∈ D.toSeqDom.Ω (i - 1)
      rw [D.ef_eq_emb, Site.cast_symm_cast]
      exact D.emb_mem_toSeqDom_Ω.2 (mem_Ω_pred D hRM hi hx hyx)) μ ν z (hd.trans_le hx')
    rw [← cast_reduceCover D.size_eq_N0, ← cast_reduceCover D.size_eq_N0 x₀, hs_plaq_cast,
      hs_plaq_cast, hrx, hrz, hd] at h
    have e3 : a0 D.toSeqDom / sp D.toSeqDom.L D.toSeqDom.k i = S.spacing 0 / S.spacing i := by
      change eta S.L S.k / sp S.L S.k i = _
      rw [S.eta_eq_spacing_zero, S.sp_eq_spacing]
    rw [e3] at h
    exact h
  have hq : 0 ≤ (S.spacing 0 / S.spacing i) ^ 2 := sq_nonneg _
  have hB : ∀ x', d1 x' x ≤ S.L ^ i →
      |(plaqDev (U.extend 1) (x', μ, ν) : ℝ) - plaqDev (U.extend 1) (x, μ, ν)| ≤
        (C + (S.L : ℝ) ^ 2) * ε * (((d1 x' x : ℝ) / (S.L : ℝ) ^ i) ^ (1 / 2 : ℝ) + ε) *
          (S.spacing 0 / S.spacing i) ^ 2 := fun x' hx' ↦ by
    refine (hcomp x' hx').trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg _)) hε) ?_) hq)
    positivity
  refine ⟨hB, fun τ hτ hετ x' hx' ↦ ?_⟩
  -- `τ ≤ L² ε`
  have hpow : 1 ≤ S.L ^ i := Nat.one_le_pow _ _ S.L_pos
  have hcorner : plaqCorners x μ ν ⊆ W ∩ D.Ω (i - 1) := by
    have key : ∀ y, dinf y x ≤ 2 → y ∈ W ∩ D.Ω (i - 1) := fun y hy ↦ by
      have h1 : dinf y x ≤ (21 * S.L + 4) * S.L ^ m₁ * S.L ^ i := by
        calc dinf y x ≤ 21 * S.L + 4 := by omega
          _ ≤ (21 * S.L + 4) * S.L ^ m₁ := Nat.le_mul_of_pos_right _ (by omega)
          _ ≤ _ := Nat.le_mul_of_pos_right _ hpow
      exact Finset.mem_inter.2 ⟨hW y h1, mem_Ω_pred D hRM hi hx h1⟩
    have h1 := CoreLean.dinf_add_unit x μ
    have h2 := CoreLean.dinf_add_unit x ν
    have h3 := CoreLean.dinf_add_unit (x + unit S.size μ) ν
    have h4 := dinf_triangle (x + unit S.size μ + unit S.size ν) (x + unit S.size μ) x
    exact plaqCorners_subset_iff.2 ⟨key _ (by rw [dinf_self]; omega), key _ (by omega),
      key _ (by omega), key _ (by omega)⟩
  have hratio : (S.spacing i / S.spacing 0) ^ 2 * (S.spacing 0 / S.spacing i) ^ 2 = 1 := by
    rw [← mul_pow, div_mul_div_cancel₀ ha0.ne', div_self hai.ne', one_pow]
  have hratio0 : 0 ≤ (S.spacing i / S.spacing 0) ^ 2 := sq_nonneg _
  have hτle : τ ≤ (S.L : ℝ) ^ 2 * ε := by
    have h1 := plaqDev_extend_le_of_mem_regularFields D hG hε hU 1 (by omega) hcorner
    have h2 : S.spacing 0 / S.spacing (i - 1 : ℕ) ≤ S.L * (S.spacing 0 / S.spacing i) := by
      have h3 : S.spacing i ≤ S.L * S.spacing (i - 1 : ℕ) := by
        rcases i with _ | i
        · exact le_mul_of_one_le_left ha0.le (by exact_mod_cast S.L_pos)
        · exact (S.spacing_succ i).le
      rw [← mul_div_assoc, div_le_div_iff₀ (S.spacing_pos _) hai]
      calc S.spacing 0 * S.spacing i ≤ S.spacing 0 * (S.L * S.spacing (i - 1 : ℕ)) :=
            mul_le_mul_of_nonneg_left h3 ha0.le
        _ = _ := by ring
    have h4 : (S.spacing 0 / S.spacing (i - 1 : ℕ)) ^ 2 ≤
        (S.L : ℝ) ^ 2 * (S.spacing 0 / S.spacing i) ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (div_nonneg ha0.le (S.spacing_pos _).le) h2 2
    calc τ ≤ (S.spacing i / S.spacing 0) ^ 2 *
          (ε * ((S.L : ℝ) ^ 2 * (S.spacing 0 / S.spacing i) ^ 2)) := by
          rw [hτ]
          exact mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h4 hε)) hratio0
      _ = (S.L : ℝ) ^ 2 * ε * ((S.spacing i / S.spacing 0) ^ 2 *
          (S.spacing 0 / S.spacing i) ^ 2) := by ring
      _ = (S.L : ℝ) ^ 2 * ε := by rw [hratio, mul_one]
  set B := C + (S.L : ℝ) ^ 2 with hBdef
  have hBL : (S.L : ℝ) ^ 2 ≤ B := le_add_of_nonneg_left hC.le
  have hB0 : 0 < B := by positivity
  have hτ0 : 0 ≤ τ := by rw [hτ]; exact mul_nonneg hratio0 (NNReal.coe_nonneg _)
  set ρ := τ / (4 * B * ε) with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  have hBρ : B * ε * ρ ≤ τ / 4 := by
    rcases hε.eq_or_lt with h0 | h0
    · rw [← h0, mul_zero, zero_mul]; linarith only [hτ0]
    · rw [hρ]; exact le_of_eq (by field_simp)
  have hρ1 : ρ ≤ 1 := by
    rcases hε.eq_or_lt with h0 | h0
    · rw [hρ, ← h0, mul_zero, div_zero]; exact zero_le_one
    · rw [hρ, div_le_one (by positivity)]
      calc τ ≤ (S.L : ℝ) ^ 2 * ε := hτle
        _ ≤ B * ε := mul_le_mul_of_nonneg_right hBL hε
        _ ≤ 4 * B * ε := by nlinarith only [mul_pos hB0 h0]
  have hLi : (0 : ℝ) < (S.L : ℝ) ^ i := pow_pos hL0 i
  have hd1 : d1 x' x ≤ S.L ^ i := by
    have h1 : (d1 x' x : ℝ) ≤ (S.L : ℝ) ^ i :=
      hx'.trans (mul_le_of_le_one_left hLi.le (pow_le_one₀ hρ0 hρ1))
    exact_mod_cast h1
  have hroot : ((d1 x' x : ℝ) / (S.L : ℝ) ^ i) ^ (1 / 2 : ℝ) ≤ ρ := by
    rw [← Real.sqrt_eq_rpow]
    exact (Real.sqrt_le_sqrt ((div_le_iff₀ hLi).2 hx')).trans_eq (Real.sqrt_sq hρ0)
  have h1 := (abs_le.1 (hB x' hd1)).1
  have h2 : B * ε * (((d1 x' x : ℝ) / (S.L : ℝ) ^ i) ^ (1 / 2 : ℝ) + ε) ≤ τ / 2 := by
    have h3 := mul_le_mul_of_nonneg_left hroot (mul_nonneg hB0.le hε)
    calc _ = B * ε * ((d1 x' x : ℝ) / (S.L : ℝ) ^ i) ^ (1 / 2 : ℝ) + B * ε ^ 2 := by ring
      _ ≤ τ / 2 := by linarith only [h3, hBρ, hετ]
  have h3 := mul_le_mul_of_nonneg_right h2 hq
  have h4 : (plaqDev (U.extend 1) (x, μ, ν) : ℝ) - τ / 2 * (S.spacing 0 / S.spacing i) ^ 2 ≤
      plaqDev (U.extend 1) (x', μ, ν) := by linarith only [h1, h3]
  calc τ / 2 = (S.spacing i / S.spacing 0) ^ 2 * plaqDev (U.extend 1) (x, μ, ν) -
        τ / 2 * ((S.spacing i / S.spacing 0) ^ 2 * (S.spacing 0 / S.spacing i) ^ 2) := by
        rw [hratio, ← hτ]; ring
    _ = (S.spacing i / S.spacing 0) ^ 2 * ((plaqDev (U.extend 1) (x, μ, ν) : ℝ) -
        τ / 2 * (S.spacing 0 / S.spacing i) ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h4 hratio0

end CoreLean.WilsonLoop

end

end
