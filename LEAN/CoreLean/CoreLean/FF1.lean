module

public import CoreLean.WalkFieldNorm

@[expose] public section

/-! # The field norm `N_y` of a `1`-form from cut-up Hölder norms

BALABAN_CORE.tex, l. 9822–9826 (`lem:scalar-walk-expansion`), for `1`-forms as in `lem:vector-commutator`(iii): the
argument of `fieldNorm_le` with the four components; the values, the differences `D_1u_i`, and the Hölder norms of the
pieces `ζ_pD_1u_i` bounded for each component `i`.
* `fieldNorm4_le`. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SFBounds Transports SmallFieldBlocks
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} {S : SeqDom}

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The field norm of a `1`-form** from the bounds of its components. -/
theorem fieldNorm4_le (hRM : 8 * (S.L : ℝ) ^ 2 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) (U : Config N (SequenceAverages.N0 S))
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (y : Bp S) (u : Form1 N (SequenceAverages.N0 S)) {A₀ A₁ A₂ Γ : ℝ} (hA₀ : 0 ≤ A₀)
    (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂) (hΓ : 0 ≤ Γ)
    (hval : ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y.1) y.1, ‖fun i => u i x‖ ≤ A₀)
    (hD : ∀ i μ x, Blocks.dinf x y.1 < S.L ^ S.toDomSeq.sc y.1 → ‖Dfw 1 U μ (u i) x‖ ≤ A₁)
    (hH : ∀ (i : Fin 4) (p : Bp S), (∃ z, Blocks.dinf z y.1 < S.L ^ S.toDomSeq.sc y.1 ∧
        Blocks.dinf z p.1 < S.L ^ S.toDomSeq.sc p.1) → holderNorm S.L (S.toDomSeq.sc p.1) U β
      (fun μ x => ((determiningCutoff p x : ℝ) : ℂ) • Dfw 1 U μ (u i) x) ≤ A₂)
    (hT : ∀ x x' γ, Blocks.dinf x y.1 < S.L ^ S.toDomSeq.sc y.1 → Blocks.dinf x' y.1 < S.L ^ S.toDomSeq.sc y.1 →
      IsShortest x x' γ → ∀ Z : Mat, ‖Ad (U.hol γ) Z‖ ≤ Γ * ‖Z‖) :
    retainedBlockNorm U β (.field 4) u y ≤
      (SequenceAverages.a0 S)⁻¹ * ((aB S y)⁻¹ * A₀ + A₁ + 96 * (S.L : ℝ) ^ 2 * (A₂ + (Γ + 1) * A₁)) := by
  set a := SequenceAverages.a0 S with ha_def
  have ha : 0 < a := SequenceAverages.a0_pos S
  set j := S.toDomSeq.sc y.1 with hj
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have haB : 0 < aB S y := aB_pos S y
  have hscale : ∀ i μ, Dfw (a : ℂ) U μ (u i) = ((a : ℂ))⁻¹ • Dfw 1 U μ (u i) := fun i μ => Dfw_scale _ U μ (u i)
  have hnorm : ∀ Z : Mat, ‖((a : ℂ))⁻¹ • Z‖ = a⁻¹ * ‖Z‖ := fun Z => by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
  -- the first part
  have h1 : sSup {t | ∃ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y.1) y.1,
      t = (a * aB S y)⁻¹ * ‖fun i => u i x‖ +
        ‖fun j : Fin 4 × Fin 4 => Dfw (a : ℂ) U j.2 (u j.1) x‖} ≤
      a⁻¹ * ((aB S y)⁻¹ * A₀ + A₁) := by
    refine Real.sSup_le ?_ (by positivity)
    rintro t ⟨x, hx, rfl⟩
    have hxy : Blocks.dinf x y.1 < S.L ^ j := by
      have := SFBounds.dinf_lt_of_blk S hx
      exact_mod_cast this
    have e2 : ‖fun j : Fin 4 × Fin 4 => Dfw (a : ℂ) U j.2 (u j.1) x‖ ≤ a⁻¹ * A₁ := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => ?_
      show ‖Dfw (a : ℂ) U k.2 (u k.1) x‖ ≤ _
      rw [hscale, Pi.smul_apply, hnorm]
      exact mul_le_mul_of_nonneg_left (hD k.1 k.2 x hxy) (by positivity)
    rw [mul_inv]
    have := hval x hx
    calc a⁻¹ * (aB S y)⁻¹ * ‖fun i => u i x‖ + _ ≤ a⁻¹ * (aB S y)⁻¹ * A₀ + a⁻¹ * A₁ :=
          add_le_add (mul_le_mul_of_nonneg_left this (by positivity)) e2
      _ = _ := by ring
  -- the modulus
  let ζ : Bp S → Fine → ℂ := fun p z => ((determiningCutoff p z : ℝ) : ℂ)
  have hζ1 : ∀ p z, ‖ζ p z‖ ≤ 1 := fun p z => by
    have := (determiningCutoff_holder hRM p hβ0 hβ1).norm_le z
    simpa [ζ, Complex.norm_real, Real.norm_eq_abs] using this
  have hζ0 : ∀ p z, S.L ^ S.toDomSeq.sc p.1 ≤ Blocks.dinf z p.1 → ζ p z = 0 := fun p z h => by
    have := (determiningCutoff_holder hRM p hβ0 hβ1).supported z h
    simp [ζ, this]
  have hsum1 : ∀ z, ∑ p : Bp S, ζ p z = 1 := fun z => by
    have := determiningCutoff_sum (S := S) z
    simp only [ζ]
    rw [← Complex.ofReal_sum, this, Complex.ofReal_one]
  have hRM' : (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by nlinarith
  have h2 : sSup {t | ∃ (k : Fin 4 × Fin 4) (x x' : Fine) (γ : List (Bond (SequenceAverages.N0 S))),
      Blocks.dinf x y.1 < S.L ^ j ∧ Blocks.dinf x' y.1 < S.L ^ j ∧ x ≠ x' ∧ IsShortest x x' γ ∧
      t = ((Blocks.d1 x x' : ℝ) / aB S y) ^ (-β) *
        ‖Ad (U.hol γ) (Dfw (a : ℂ) U k.2 (u k.1) x') - Dfw (a : ℂ) U k.2 (u k.1) x‖} ≤
      a⁻¹ * (96 * (S.L : ℝ) ^ 2 * (A₂ + (Γ + 1) * A₁)) := by
    refine Real.sSup_le ?_ (by positivity)
    rintro t ⟨k, x, x', γ, hx, hx', hne, hγ, rfl⟩
    set μ := k.2
    set i := k.1
    let D : Fin 4 → Fine → Mat := fun μ => Dfw 1 U μ (u i)
    have hpos : 0 < (Blocks.d1 x x' : ℝ) := by exact_mod_cast Transports.d1_pos hne
    have e0 : Ad (U.hol γ) (Dfw (a : ℂ) U μ (u i) x') - Dfw (a : ℂ) U μ (u i) x =
        ((a : ℂ))⁻¹ • (Ad (U.hol γ) (D μ x') - D μ x) := by
      rw [hscale, Pi.smul_apply, Pi.smul_apply, Ad_smul, ← smul_sub]
    rw [e0, hnorm]
    -- the decomposition by the cut-offs
    let T : Bp S → Mat := fun p => Ad (U.hol γ) (ζ p x' • D μ x') - ζ p x • D μ x
    have hdec : Ad (U.hol γ) (D μ x') - D μ x = ∑ p : Bp S, T p := by
      have e1 : D μ x' = ∑ p : Bp S, ζ p x' • D μ x' := by rw [← Finset.sum_smul, hsum1, one_smul]
      have e2 : D μ x = ∑ p : Bp S, ζ p x • D μ x := by rw [← Finset.sum_smul, hsum1, one_smul]
      have hAd : ∀ (W : (Matrix (Fin N) (Fin N) ℂ)ˣ) (f : Bp S → Mat), Ad W (∑ p, f p) = ∑ p, Ad W (f p) := by
        intro W f
        simp only [Ad, Finset.mul_sum, Finset.sum_mul]
      conv_lhs => rw [e1, hAd, e2]
      rw [← Finset.sum_sub_distrib]
    let P : Finset (Bp S) := determiningCubesAt x ∪ determiningCubesAt x'
    have hTP : ∀ p, p ∉ P → T p = 0 := by
      intro p hp
      simp only [P, Finset.mem_union, determiningCubesAt, Finset.mem_filter, Finset.mem_univ, true_and,
        not_or, not_lt] at hp
      simp only [T, hζ0 p x hp.1, hζ0 p x' hp.2, zero_smul, Ad, mul_zero, zero_mul, sub_zero]
    have hcard : P.card ≤ 96 :=
      (Finset.card_union_le _ _).trans (by linarith [determiningCubesAt_card hRM' x, determiningCubesAt_card hRM' x'])
    -- one piece
    have hpiece : ∀ p ∈ P, ((Blocks.d1 x x' : ℝ) / aB S y) ^ (-β) * ‖T p‖ ≤
        (S.L : ℝ) ^ 2 * (A₂ + (Γ + 1) * A₁) := by
      intro p hp
      have hz : ∃ z, (Blocks.dinf z y.1 < S.L ^ j) ∧ Blocks.dinf z p.1 < S.L ^ S.toDomSeq.sc p.1 := by
        simp only [P, Finset.mem_union, determiningCubesAt, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        rcases hp with h | h
        · exact ⟨x, hx, h⟩
        · exact ⟨x', hx', h⟩
      have hjp : j ≤ S.toDomSeq.sc p.1 + 2 := by
        obtain ⟨z, hzy, hzp⟩ := hz
        have a1 := (SFBounds.near_scale_two S hRM (y' := y.1) (z := z) (by
          have : (Blocks.dinf z y.1 : ℝ) < (S.L : ℝ) ^ j := by exact_mod_cast hzy
          have h0 : (0 : ℝ) ≤ (S.L : ℝ) ^ j := by positivity
          linarith)).1
        have a2 := (SFBounds.near_scale_two S hRM (y' := p.1) (z := z) (by
          have : (Blocks.dinf z p.1 : ℝ) < (S.L : ℝ) ^ S.toDomSeq.sc p.1 := by exact_mod_cast hzp
          have h0 : (0 : ℝ) ≤ (S.L : ℝ) ^ S.toDomSeq.sc p.1 := by positivity
          linarith)).2
        omega
      have hap : 0 < (S.L : ℝ) ^ S.toDomSeq.sc p.1 := by positivity
      have hratio : aB S y / (S.L : ℝ) ^ S.toDomSeq.sc p.1 ≤ (S.L : ℝ) ^ 2 := by
        rw [div_le_iff₀ hap, aB, ← pow_add]
        exact pow_le_pow_right₀ hL1 (by omega)
      have hq := rpow_le_sq (β := β) hL1 (div_pos haB hap) hβ0 hβ1 hratio
      by_cases hd : Blocks.d1 x x' ≤ S.L ^ S.toDomSeq.sc p.1
      · have hh := pair_le_holderNorm (S := S) S.Lpos (U := U) (β := β)
          (f := fun μ z => ((determiningCutoff p z : ℝ) : ℂ) • Dfw 1 U μ (u i) z) μ hne hd hγ
        have hT' : ‖T p‖ ≤ ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ S.toDomSeq.sc p.1) ^ β * A₂ :=
          hh.trans (mul_le_mul_of_nonneg_left (hH i p hz) (by positivity))
        calc ((Blocks.d1 x x' : ℝ) / aB S y) ^ (-β) * ‖T p‖ ≤
              ((Blocks.d1 x x' : ℝ) / aB S y) ^ (-β) *
                (((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ S.toDomSeq.sc p.1) ^ β * A₂) :=
              mul_le_mul_of_nonneg_left hT' (by positivity)
          _ = (aB S y / (S.L : ℝ) ^ S.toDomSeq.sc p.1) ^ β * A₂ := by
              rw [← mul_assoc, ratio_rpow_eq hap haB hpos]
          _ ≤ (S.L : ℝ) ^ 2 * A₂ := mul_le_mul_of_nonneg_right hq hA₂
          _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
      · rw [not_le] at hd
        have hT' : ‖T p‖ ≤ (Γ + 1) * A₁ := by
          refine (norm_sub_le _ _).trans ?_
          have b1 : ‖Ad (U.hol γ) (ζ p x' • D μ x')‖ ≤ Γ * A₁ := by
            refine (hT x x' γ hx hx' hγ _).trans (mul_le_mul_of_nonneg_left ?_ hΓ)
            rw [norm_smul]
            exact (mul_le_of_le_one_left (norm_nonneg _) (hζ1 p x')).trans (hD i μ x' hx')
          have b2 : ‖ζ p x • D μ x‖ ≤ A₁ := by
            rw [norm_smul]
            exact (mul_le_of_le_one_left (norm_nonneg _) (hζ1 p x)).trans (hD i μ x hx)
          linarith
        have hdr : (S.L : ℝ) ^ S.toDomSeq.sc p.1 / aB S y ≤ (Blocks.d1 x x' : ℝ) / aB S y :=
          div_le_div_of_nonneg_right (by exact_mod_cast hd.le) haB.le
        have hneg : ((Blocks.d1 x x' : ℝ) / aB S y) ^ (-β) ≤ (aB S y / (S.L : ℝ) ^ S.toDomSeq.sc p.1) ^ β := by
          have h := Real.rpow_le_rpow_of_nonpos (div_pos hap haB) hdr (neg_nonpos.2 hβ0)
          refine h.trans_eq ?_
          rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]
        calc ((Blocks.d1 x x' : ℝ) / aB S y) ^ (-β) * ‖T p‖ ≤
              (aB S y / (S.L : ℝ) ^ S.toDomSeq.sc p.1) ^ β * ((Γ + 1) * A₁) :=
              mul_le_mul hneg hT' (norm_nonneg _) (by positivity)
          _ ≤ (S.L : ℝ) ^ 2 * ((Γ + 1) * A₁) := mul_le_mul_of_nonneg_right hq (by positivity)
          _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    rw [hdec, ← Finset.sum_subset (Finset.subset_univ P) (fun p _ hp => hTP p hp)]
    have hsumb : ((Blocks.d1 x x' : ℝ) / aB S y) ^ (-β) * ‖∑ p ∈ P, T p‖ ≤
        ∑ p ∈ P, ((Blocks.d1 x x' : ℝ) / aB S y) ^ (-β) * ‖T p‖ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    have hK : 0 ≤ (S.L : ℝ) ^ 2 * (A₂ + (Γ + 1) * A₁) := by positivity
    calc ((Blocks.d1 x x' : ℝ) / aB S y) ^ (-β) * (a⁻¹ * ‖∑ p ∈ P, T p‖)
        = a⁻¹ * (((Blocks.d1 x x' : ℝ) / aB S y) ^ (-β) * ‖∑ p ∈ P, T p‖) := by ring
      _ ≤ a⁻¹ * (∑ p ∈ P, (S.L : ℝ) ^ 2 * (A₂ + (Γ + 1) * A₁)) :=
          mul_le_mul_of_nonneg_left (hsumb.trans (Finset.sum_le_sum hpiece)) (by positivity)
      _ = a⁻¹ * (P.card * ((S.L : ℝ) ^ 2 * (A₂ + (Γ + 1) * A₁))) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ a⁻¹ * (96 * ((S.L : ℝ) ^ 2 * (A₂ + (Γ + 1) * A₁))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ hK) (by positivity)
          exact_mod_cast hcard
      _ = _ := by ring
  unfold retainedBlockNorm
  refine (add_le_add h1 h2).trans (le_of_eq ?_)
  ring

end CoreLean.WalkLocal
