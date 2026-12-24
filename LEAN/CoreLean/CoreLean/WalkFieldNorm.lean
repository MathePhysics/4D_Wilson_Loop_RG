module

public import CoreLean.RetainedBlockComposition
public import CoreLean.DeterminingBlockCutoff

@[expose] public section

/-! # The field norm `N_y` from cut-up Hölder norms

BALABAN_CORE.tex, l. 9822–9826 (`lem:scalar-walk-expansion`): the gradient of a field on `Δ̃(y)` is cut by the
functions `ζ_{y''}` of `lem:block-partition`; the modulus of `N_y` over the pairs of `Δ̃(y)` is bounded by the Hölder
norms of the pieces at their own scales and by the supremum of the gradient.

* `le_holderNorm`, `pair_le_holderNorm`: a term of `‖f‖^{(j)}_β` and the bound of a pair at a distance `d ≤ L^j`;
* `Dfw_scale`: `D_a = a^{-1}D_1`; `rpow_le_sq`, `ratio_rpow_eq`: the powers of the ratios of the scales;
* `fieldNorm_le`: `N_y(u) ≤ a₀^{-1}(a_y^{-1}A₀ + A₁ + 96L²(A₂ + (Γ + 1)A₁))` from the bound `A₀` of `u` on `Δ(y)`,
  the bound `A₁` of `D_1u` on `Δ̃(y)`, the bound `A₂` of the Hölder norms of the pieces `ζ_pD_1u`, and the bound `Γ`
  of the transports along the shortest paths in `Δ̃(y)`. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SFBounds Transports SmallFieldBlocks
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} {S : SeqDom}

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- A term of the Hölder norm is at most the Hölder norm. -/
lemma le_holderNorm {ι : Type*} [Finite ι] {L j : ℕ} {U : Config N (SequenceAverages.N0 S)} {β : ℝ}
    {f : ι → Fine → Mat} {i : ι} {x x' : Fine} {γ : List (Bond (SequenceAverages.N0 S))} (hne : x ≠ x')
    (hd : Blocks.d1 x x' ≤ L ^ j) (hγ : IsShortest x x' γ) :
    ((Blocks.d1 x x' : ℝ) / (L : ℝ) ^ j) ^ (-β) * ‖Ad (U.hol γ) (f i x') - f i x‖ ≤ holderNorm L j U β f :=
  le_csSup holderTerms_finite.bddAbove ⟨i, x, x', γ, hne, hd, hγ, rfl⟩

/-- `‖Z‖ ≤ (d/L^j)^β · ‖f‖^{(j)}_β` for a pair at the distance `d ≤ L^j`. -/
lemma pair_le_holderNorm {ι : Type*} [Finite ι] {L j : ℕ} (hL : 0 < L) {U : Config N (SequenceAverages.N0 S)}
    {β : ℝ} {f : ι → Fine → Mat} (i : ι) {x x' : Fine} {γ : List (Bond (SequenceAverages.N0 S))} (hne : x ≠ x')
    (hd : Blocks.d1 x x' ≤ L ^ j) (hγ : IsShortest x x' γ) :
    ‖Ad (U.hol γ) (f i x') - f i x‖ ≤ ((Blocks.d1 x x' : ℝ) / (L : ℝ) ^ j) ^ β * holderNorm L j U β f := by
  have hpos : 0 < (Blocks.d1 x x' : ℝ) / (L : ℝ) ^ j := by
    have h1 : 0 < Blocks.d1 x x' := Transports.d1_pos hne
    positivity
  have h := le_holderNorm (f := f) (i := i) (U := U) (β := β) hne hd hγ
  rw [Real.rpow_neg hpos.le] at h
  rw [← div_le_iff₀' (Real.rpow_pos_of_pos hpos β)]
  calc ‖Ad (U.hol γ) (f i x') - f i x‖ / ((Blocks.d1 x x' : ℝ) / (L : ℝ) ^ j) ^ β
      = (((Blocks.d1 x x' : ℝ) / (L : ℝ) ^ j) ^ β)⁻¹ * ‖Ad (U.hol γ) (f i x') - f i x‖ := by ring
    _ ≤ _ := h

/-- `D_a` is `a⁻¹D_1`. -/
lemma Dfw_scale (a : ℂ) (U : Config N (SequenceAverages.N0 S)) (μ : Fin 4) (u : Fine → Mat) :
    Dfw a U μ u = a⁻¹ • Dfw 1 U μ u := by
  funext x
  simp only [Dfw, inv_one, one_smul, Pi.smul_apply]

/-- `q^β ≤ L²` for `0 < q ≤ L²`, `1 ≤ L`, `β ∈ [0, 1]`. -/
lemma rpow_le_sq {L q β : ℝ} (hL : 1 ≤ L) (hq : 0 < q) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hqL : q ≤ L ^ 2) :
    q ^ β ≤ L ^ 2 := by
  have hL2 : 1 ≤ L ^ 2 := one_le_pow₀ hL
  rcases le_or_gt 1 q with h1 | h1
  · calc q ^ β ≤ q ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1 hβ1
      _ = q := Real.rpow_one q
      _ ≤ _ := hqL
  · exact (Real.rpow_le_one hq.le h1.le hβ0).trans hL2

/-- `(t/s)^{-β}(t/r)^β = (s/r)^β`. -/
lemma ratio_rpow_eq {r s t β : ℝ} (hr : 0 < r) (hs : 0 < s) (ht : 0 < t) :
    (t / s) ^ (-β) * (t / r) ^ β = (s / r) ^ β := by
  rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), ← Real.mul_rpow (by positivity) (by positivity),
    inv_div]
  congr 1
  field_simp

open Classical in
/-- **The field norm `N_y` from the cut-up Hölder norms** (core l. 9822–9826): with the block partition `ζ_p`
(`Σ_pζ_p = 1`, `ζ_p = 0` off `Δ̃(p)`, at most `48` cubes `Δ̃(p)` at a site), if `‖u‖ ≤ A₀` on `Δ(y)`, `‖D_1u‖ ≤ A₁` on
`Δ̃(y)`, `‖ζ_pD_1u‖^{(j(p))}_β ≤ A₂` for every `p`, and the transports along the shortest paths in `Δ̃(y)` move no
matrix by more than the factor `Γ`, then `N_y(u) ≤ a₀^{-1}(a_y^{-1}A₀ + A₁ + 96L²(A₂ + (Γ + 1)A₁))`: a pair of
`Δ̃(y)` meets at most `96` pieces, and a piece at the scale `j(p) ≥ j(y) - 2` enters with `(d/a_y)^{-β}` times
`(d/a_p)^β‖·‖^{(j(p))}_β` if `d ≤ a_p` and `(Γ + 1)A₁` otherwise, both at most `L²` times. -/
theorem fieldNorm_le (hRM : 8 * (S.L : ℝ) ^ 2 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) (U : Config N (SequenceAverages.N0 S))
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (y : Bp S) (u : Fine → Mat) {A₀ A₁ A₂ Γ : ℝ} (hA₀ : 0 ≤ A₀)
    (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂) (hΓ : 0 ≤ Γ)
    (hval : ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y.1) y.1, ‖u x‖ ≤ A₀)
    (hD : ∀ μ x, Blocks.dinf x y.1 < S.L ^ S.toDomSeq.sc y.1 → ‖Dfw 1 U μ u x‖ ≤ A₁)
    (hH : ∀ p : Bp S, (∃ z, Blocks.dinf z y.1 < S.L ^ S.toDomSeq.sc y.1 ∧
        Blocks.dinf z p.1 < S.L ^ S.toDomSeq.sc p.1) → holderNorm S.L (S.toDomSeq.sc p.1) U β
      (fun μ x => ((determiningCutoff p x : ℝ) : ℂ) • Dfw 1 U μ u x) ≤ A₂)
    (hT : ∀ x x' γ, Blocks.dinf x y.1 < S.L ^ S.toDomSeq.sc y.1 → Blocks.dinf x' y.1 < S.L ^ S.toDomSeq.sc y.1 →
      IsShortest x x' γ → ∀ Z : Mat, ‖Ad (U.hol γ) Z‖ ≤ Γ * ‖Z‖) :
    retainedBlockNorm U β (.field 1) (fun _ => u) y ≤
      (SequenceAverages.a0 S)⁻¹ * ((aB S y)⁻¹ * A₀ + A₁ + 96 * (S.L : ℝ) ^ 2 * (A₂ + (Γ + 1) * A₁)) := by
  set a := SequenceAverages.a0 S with ha_def
  have ha : 0 < a := SequenceAverages.a0_pos S
  set j := S.toDomSeq.sc y.1 with hj
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have haB : 0 < aB S y := aB_pos S y
  set D : Fin 4 → Fine → Mat := fun μ => Dfw 1 U μ u with hDdef
  have hscale : ∀ μ, Dfw (a : ℂ) U μ u = ((a : ℂ))⁻¹ • D μ := fun μ => Dfw_scale _ U μ u
  have hnorm : ∀ Z : Mat, ‖((a : ℂ))⁻¹ • Z‖ = a⁻¹ * ‖Z‖ := fun Z => by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
  -- the first part
  have h1 : sSup {t | ∃ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y.1) y.1,
      t = (a * aB S y)⁻¹ * ‖fun (_ : Fin 1) => u x‖ +
        ‖fun j : Fin 1 × Fin 4 => Dfw (a : ℂ) U j.2 ((fun _ => u) j.1) x‖} ≤
      a⁻¹ * ((aB S y)⁻¹ * A₀ + A₁) := by
    refine Real.sSup_le ?_ (by positivity)
    rintro t ⟨x, hx, rfl⟩
    have hxy : Blocks.dinf x y.1 < S.L ^ j := by
      have := SFBounds.dinf_lt_of_blk S hx
      exact_mod_cast this
    have e1 : ‖fun (_ : Fin 1) => u x‖ = ‖u x‖ := by simp
    have e2 : ‖fun j : Fin 1 × Fin 4 => Dfw (a : ℂ) U j.2 ((fun _ => u) j.1) x‖ ≤ a⁻¹ * A₁ := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => ?_
      show ‖Dfw (a : ℂ) U k.2 u x‖ ≤ _
      rw [hscale, Pi.smul_apply, hnorm]
      exact mul_le_mul_of_nonneg_left (hD k.2 x hxy) (by positivity)
    rw [e1, mul_inv]
    have := hval x hx
    calc a⁻¹ * (aB S y)⁻¹ * ‖u x‖ + _ ≤ a⁻¹ * (aB S y)⁻¹ * A₀ + a⁻¹ * A₁ :=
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
  have h2 : sSup {t | ∃ (k : Fin 1 × Fin 4) (x x' : Fine) (γ : List (Bond (SequenceAverages.N0 S))),
      Blocks.dinf x y.1 < S.L ^ j ∧ Blocks.dinf x' y.1 < S.L ^ j ∧ x ≠ x' ∧ IsShortest x x' γ ∧
      t = ((Blocks.d1 x x' : ℝ) / aB S y) ^ (-β) *
        ‖Ad (U.hol γ) (Dfw (a : ℂ) U k.2 ((fun _ => u) k.1) x') - Dfw (a : ℂ) U k.2 ((fun _ => u) k.1) x‖} ≤
      a⁻¹ * (96 * (S.L : ℝ) ^ 2 * (A₂ + (Γ + 1) * A₁)) := by
    refine Real.sSup_le ?_ (by positivity)
    rintro t ⟨k, x, x', γ, hx, hx', hne, hγ, rfl⟩
    set μ := k.2
    have hpos : 0 < (Blocks.d1 x x' : ℝ) := by exact_mod_cast Transports.d1_pos hne
    have e0 : Ad (U.hol γ) (Dfw (a : ℂ) U μ ((fun _ => u) k.1) x') - Dfw (a : ℂ) U μ ((fun _ => u) k.1) x =
        ((a : ℂ))⁻¹ • (Ad (U.hol γ) (D μ x') - D μ x) := by
      show Ad (U.hol γ) (Dfw (a : ℂ) U μ u x') - Dfw (a : ℂ) U μ u x = _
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
          (f := fun μ z => ((determiningCutoff p z : ℝ) : ℂ) • Dfw 1 U μ u z) μ hne hd hγ
        have hT' : ‖T p‖ ≤ ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ S.toDomSeq.sc p.1) ^ β * A₂ :=
          hh.trans (mul_le_mul_of_nonneg_left (hH p hz) (by positivity))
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
            exact (mul_le_of_le_one_left (norm_nonneg _) (hζ1 p x')).trans (hD μ x' hx')
          have b2 : ‖ζ p x • D μ x‖ ≤ A₁ := by
            rw [norm_smul]
            exact (mul_le_of_le_one_left (norm_nonneg _) (hζ1 p x)).trans (hD μ x hx)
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
