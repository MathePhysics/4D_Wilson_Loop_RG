module

public import CoreLean.WalkFieldNorm
public import CoreLean.WalkLemmaStatements

@[expose] public section

/-! # The block norm of a source in divergence form from cut-up Hölder norms

BALABAN_CORE.tex, l. 9826 (second statement of `lem:scalar-walk-expansion`): for a source in divergence form whose
only component is the `0`-form `ψ`, the block norm is `(a₀a_j)^{-1}(‖ψ‖_{∞,Δ̃(y)} + [ψ]_{β;y})`. As for `N_y`
(`fieldNorm_le`), `ψ` is cut by the functions `ζ_p` of `lem:block-partition`: a pair of `Δ̃(y)` meets at most `96`
pieces, and a piece at the scale `j(p) ≥ j(y) − 2` enters with at most `L²` times its Hölder norm at its own scale,
or with `(Γ + 1)` times the supremum if the pair is farther apart than `a_{j(p)}`.

* `localHolder_le`: `[F]_{β;y} ≤ 96L²(A₂ + (Γ + 1)A₁)`;
* `divKind_zero_psi_zero_le`: the block norm of `(0, ψ, 0)` is at most `(a₀a_j)^{-1}(A₁ + 96L²(A₂ + (Γ + 1)A₁))`. -/

namespace CoreLean.WalkFamilies

open Lattices SeqDom SequenceAverages SFBounds Transports SmallFieldBlocks WalkLocal
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} {S : SeqDom}

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

open Classical in
/-- **The modulus `[F]_{β;y}` from the cut-up Hölder norms.** -/
theorem localHolder_le (hRM : 8 * (S.L : ℝ) ^ 2 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (U : Config N (SequenceAverages.N0 S)) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (y : Bp S)
    {ι : Type} [Fintype ι] (F : ι → Fine → Mat) {A₁ A₂ Γ : ℝ} (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂) (hΓ : 0 ≤ Γ)
    (hD : ∀ i x, Blocks.dinf x y.1 < S.L ^ S.toDomSeq.sc y.1 → ‖F i x‖ ≤ A₁)
    (hH : ∀ p : Bp S, (∃ z, Blocks.dinf z y.1 < S.L ^ S.toDomSeq.sc y.1 ∧
        Blocks.dinf z p.1 < S.L ^ S.toDomSeq.sc p.1) → holderNorm S.L (S.toDomSeq.sc p.1) U β
      (fun i x => ((determiningCutoff p x : ℝ) : ℂ) • F i x) ≤ A₂)
    (hT : ∀ x x' γ, Blocks.dinf x y.1 < S.L ^ S.toDomSeq.sc y.1 → Blocks.dinf x' y.1 < S.L ^ S.toDomSeq.sc y.1 →
      IsShortest x x' γ → ∀ Z : Mat, ‖Ad (U.hol γ) Z‖ ≤ Γ * ‖Z‖) :
    localHolder U β F y ≤ 96 * (S.L : ℝ) ^ 2 * (A₂ + (Γ + 1) * A₁) := by
  set j := S.toDomSeq.sc y.1 with hj
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have haB : 0 < aB S y := aB_pos S y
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
  refine Real.sSup_le ?_ (by positivity)
  rintro t ⟨k, x, x', γ, hx, hx', hne, hγ, rfl⟩
  change Blocks.dinf x y.1 < S.L ^ j at hx
  change Blocks.dinf x' y.1 < S.L ^ j at hx'
  have hpos : 0 < (Blocks.d1 x x' : ℝ) := by exact_mod_cast Transports.d1_pos hne
  let T : Bp S → Mat := fun p => Ad (U.hol γ) (ζ p x' • F k x') - ζ p x • F k x
  have hdec : Ad (U.hol γ) (F k x') - F k x = ∑ p : Bp S, T p := by
    have e1 : F k x' = ∑ p : Bp S, ζ p x' • F k x' := by rw [← Finset.sum_smul, hsum1, one_smul]
    have e2 : F k x = ∑ p : Bp S, ζ p x • F k x := by rw [← Finset.sum_smul, hsum1, one_smul]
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
        (f := fun i z => ((determiningCutoff p z : ℝ) : ℂ) • F i z) k hne hd hγ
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
        have b1 : ‖Ad (U.hol γ) (ζ p x' • F k x')‖ ≤ Γ * A₁ := by
          refine (hT x x' γ hx hx' hγ _).trans (mul_le_mul_of_nonneg_left ?_ hΓ)
          rw [norm_smul]
          exact (mul_le_of_le_one_left (norm_nonneg _) (hζ1 p x')).trans (hD k x' hx')
        have b2 : ‖ζ p x • F k x‖ ≤ A₁ := by
          rw [norm_smul]
          exact (mul_le_of_le_one_left (norm_nonneg _) (hζ1 p x)).trans (hD k x hx)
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
  calc ((Blocks.d1 x x' : ℝ) / aB S y) ^ (-β) * ‖∑ p ∈ P, T p‖
      ≤ ∑ p ∈ P, (S.L : ℝ) ^ 2 * (A₂ + (Γ + 1) * A₁) := hsumb.trans (Finset.sum_le_sum hpiece)
    _ = P.card * ((S.L : ℝ) ^ 2 * (A₂ + (Γ + 1) * A₁)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 96 * ((S.L : ℝ) ^ 2 * (A₂ + (Γ + 1) * A₁)) := by
        refine mul_le_mul_of_nonneg_right ?_ hK
        exact_mod_cast hcard
    _ = _ := by ring

/-- `‖F‖_{∞,X} ≤ A` when every value on `X` is at most `A`. -/
lemma supSet_le {ι : Type*} [Fintype ι] (F : ι → Fine → Mat) (X : Set Fine) {A : ℝ} (hA : 0 ≤ A)
    (h : ∀ x ∈ X, ‖fun i => F i x‖ ≤ A) : supSet F X ≤ A :=
  Real.sSup_le (by rintro t ⟨x, hx, rfl⟩; exact h x hx) hA

/-- The supremum and the modulus of the zero family vanish. -/
lemma supSet_zero {ι : Type*} [Fintype ι] (X : Set Fine) : supSet (fun (_ : ι) (_ : Fine) => (0 : Mat)) X ≤ 0 :=
  supSet_le _ X le_rfl fun x _ => by
    rw [show (fun (_ : ι) => (0 : Mat)) = 0 from rfl, norm_zero]

lemma localHolder_zero (U : Config N (SequenceAverages.N0 S)) (β : ℝ) {ι : Type*} (y : Bp S) :
    localHolder U β (fun (_ : ι) (_ : Fine) => (0 : Mat)) y ≤ 0 :=
  Real.sSup_nonpos (by rintro t ⟨k, x, x', γ, -, -, -, -, rfl⟩; simp [Ad])

open Classical in
/-- **The block norm of the source in divergence form `(0, ψ, 0)`** from the bound `A₁` of `ψ` on `Δ̃(y)`, the bound
`A₂` of the Hölder norms of the pieces `ζ_pψ`, and the bound `Γ` of the transports. -/
theorem divKind_zero_psi_zero_le (hRM : 8 * (S.L : ℝ) ^ 2 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (U : Config N (SequenceAverages.N0 S)) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (y : Bp S)
    (ψ : Fine → Mat) {A₁ A₂ Γ : ℝ} (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂) (hΓ : 0 ≤ Γ)
    (hD : ∀ x, Blocks.dinf x y.1 < S.L ^ S.toDomSeq.sc y.1 → ‖ψ x‖ ≤ A₁)
    (hH : ∀ p : Bp S, (∃ z, Blocks.dinf z y.1 < S.L ^ S.toDomSeq.sc y.1 ∧
        Blocks.dinf z p.1 < S.L ^ S.toDomSeq.sc p.1) → holderNorm S.L (S.toDomSeq.sc p.1) U β
      (fun (_ : Unit) x => ((determiningCutoff p x : ℝ) : ℂ) • ψ x) ≤ A₂)
    (hT : ∀ x x' γ, Blocks.dinf x y.1 < S.L ^ S.toDomSeq.sc y.1 → Blocks.dinf x' y.1 < S.L ^ S.toDomSeq.sc y.1 →
      IsShortest x x' γ → ∀ Z : Mat, ‖Ad (U.hol γ) Z‖ ≤ Γ * ‖Z‖) :
    (divKind (N := N) (S := S) β).blk U ((0 : Form2 N (SequenceAverages.N0 S)), ψ, (0 : Form1 N (SequenceAverages.N0 S)))
      y ≤ (SequenceAverages.a0 S * aB S y)⁻¹ * (A₁ + 96 * (S.L : ℝ) ^ 2 * (A₂ + (Γ + 1) * A₁)) := by
  have ha : 0 ≤ (SequenceAverages.a0 S * aB S y)⁻¹ :=
    inv_nonneg.2 (mul_pos (SequenceAverages.a0_pos S) (aB_pos S y)).le
  have h1 : supSet (0 : Form1 N (SequenceAverages.N0 S)) (blockOf y : Set Fine) ≤ 0 :=
    supSet_zero (ι := Fin 4) _
  have h2 : supSet (fun i : Fin 4 × Fin 4 => (0 : Form2 N (SequenceAverages.N0 S)) i.1 i.2) (blockTilde y) ≤ 0 :=
    supSet_zero (ι := Fin 4 × Fin 4) _
  have h3 : localHolder U β (fun i : Fin 4 × Fin 4 => (0 : Form2 N (SequenceAverages.N0 S)) i.1 i.2) y ≤ 0 :=
    localHolder_zero U β (ι := Fin 4 × Fin 4) y
  have h4 : supSet (fun _ : Unit => ψ) (blockTilde y) ≤ A₁ :=
    supSet_le _ _ hA₁ fun x hx => by
      refine (pi_norm_le_iff_of_nonneg hA₁).2 fun _ => hD x hx
  have h5 : localHolder U β (fun _ : Unit => ψ) y ≤ 96 * (S.L : ℝ) ^ 2 * (A₂ + (Γ + 1) * A₁) :=
    localHolder_le hRM U hβ0 hβ1 y (fun _ : Unit => ψ) hA₁ hA₂ hΓ (fun _ x hx => hD x hx) hH hT
  change supSet (0 : Form1 N (SequenceAverages.N0 S)) (blockOf y : Set Fine) +
    (SequenceAverages.a0 S * aB S y)⁻¹ *
      (supSet (fun i : Fin 4 × Fin 4 => (0 : Form2 N (SequenceAverages.N0 S)) i.1 i.2) (blockTilde y) +
        localHolder U β (fun i : Fin 4 × Fin 4 => (0 : Form2 N (SequenceAverages.N0 S)) i.1 i.2) y +
        supSet (fun _ : Unit => ψ) (blockTilde y) + localHolder U β (fun _ : Unit => ψ) y) ≤ _
  have hin : supSet (fun i : Fin 4 × Fin 4 => (0 : Form2 N (SequenceAverages.N0 S)) i.1 i.2) (blockTilde y) +
      localHolder U β (fun i : Fin 4 × Fin 4 => (0 : Form2 N (SequenceAverages.N0 S)) i.1 i.2) y +
      supSet (fun _ : Unit => ψ) (blockTilde y) + localHolder U β (fun _ : Unit => ψ) y ≤
      A₁ + 96 * (S.L : ℝ) ^ 2 * (A₂ + (Γ + 1) * A₁) := by linarith
  have := mul_le_mul_of_nonneg_left hin ha
  linarith

end CoreLean.WalkFamilies
