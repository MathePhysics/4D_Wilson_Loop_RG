module

public import CoreLean.DomainSum
public import CoreLean.ScalePartitionIV
public import CoreLean.OldTerms

@[expose] public section

/-! # `lem:term-geometry`(v), (vi)

BALABAN_CORE.tex (`959793639893`), `lem:term-geometry`(v), (vi) with their proofs.

* `l1T_ef`: `|x' − x|₁ = a₀d₁(x', x)` for sites;
* `level_ge_of_sub`: a set in `Ω_{i+1}` has `λ ⩾ i` (the argument of (iii): the points of `Z^{(i)}_X` are farther than
  `10Ma_{i−1}` from `Ω_i^c` by `eq:separation`);
* `term_geometry_v`: if `ζ_{□'}` does not vanish at a site of `Λ_j`, then `a_j ⩽ (L²/M)s_{□'}`, and `ζ_{□'}` satisfies
  the last three bounds of `eq:direct-field` at the scale `j` (`ZetaBounds`) with the number `c_ζ` of
  `scale_partition_iv` (FINDINGS, `def:step-cubes`: `c_ζ` in the place of `2^{14}`);
* `term_geometry_vi`: a term `(j, X, z)` has `λ(X) ⩾ j − 1`, and if it is treated directly, `λ(X) ⩽ j + N_t` or
  `d_j(X) ⩾ ½L^{λ(X)−1−j} − 2` (from `|z − z'|_∞ ⩽ Ma_j(d_j(X) + 2)`, `dist_le_linearSize`, which is stronger than
  `eq:cube-count`). -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex StepCubes RetainedVariational

variable {S : SeqDom}

/-- **`|x' − x|₁ = a₀d₁(x', x)`.** -/
lemma l1T_ef (x x' : Site (SequenceAverages.N0 S)) :
    l1T (S.ef x' - S.ef x) = Blocks.d1 x' x * a0 S := by
  unfold l1T Blocks.d1
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun ν _ => ?_
  show ‖(emb S.L S.k S.mT x' - emb S.L S.k S.mT x) ν‖ = _
  rw [emb_sub_apply, norm_emb_coord S.Lpos (SequenceAverages.N0_eq S)]

lemma d1_comm' {N : ℕ} [NeZero N] (x y : Blocks.Pt N) : Blocks.d1 x y = Blocks.d1 y x := by
  unfold Blocks.d1; exact Finset.sum_congr rfl fun ν _ => Blocks.cd_sub_comm _ _

/-- **A set in `Ω_{i+1}` has the level at least `i`.** -/
theorem level_ge_of_sub {n i : ℕ} (hR : 27 ≤ S.R) (hi1 : 1 ≤ i) (hin : i ≤ n + 1) (hik : i < S.k)
    {X : Set (Tor (ellT S.L S.mT))} (hX : X ⊆ S.Ω (i + 1)) : i ≤ level S n X := by
  obtain ⟨i₀, rfl⟩ : ∃ i₀, i = i₀ + 1 := ⟨i - 1, by omega⟩
  refine le_level hi1 hin fun y hy => ?_
  rw [show i₀ + 1 - 1 = i₀ by omega]
  refine scale_partition_ii_zero (by omega) fun w hw => ?_
  obtain ⟨x, hx, hyx⟩ := Zl_near hy
  rw [show i₀ + 1 - 1 = i₀ by omega] at hyx
  have hsep := sep_point (S := S) (j := i₀ + 1) (by omega) hik (hX hx) hw
  have e1 : ((S.R * S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k (i₀ + 1) = S.R * (S.L * stepSide S i₀) := by
    have := stepSide_add (S := S) i₀ 1
    have e : ((S.R * S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k (i₀ + 1) = S.R * stepSide S (i₀ + 1) := by
      unfold stepSide; push_cast; ring
    rw [e, this]; ring
  rw [e1] at hsep
  have htri : ‖x - w‖ ≤ ‖y - w‖ + ‖y - x‖ := by
    have e : x - w = (y - w) - (y - x) := by abel
    rw [e]; exact norm_sub_le _ _
  have hL : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
  have hR27 : (27 : ℝ) ≤ S.R := by exact_mod_cast hR
  have hs := stepSide_pos S i₀
  nlinarith [mul_le_mul_of_nonneg_right hR27 (show (0 : ℝ) ≤ S.L * stepSide S i₀ by positivity)]

/-- The scale of a term is between `1` and `n`. -/
lemma OldTerm.scale_mem {n : ℕ} {D : OldTermData S n} {τ : OldTerm S} (hτ : τ.Mem D) :
    1 ≤ τ.scale ∧ τ.scale ≤ n := by
  rcases τ with ⟨j, X, z⟩ | ⟨j, z⟩
  · exact ⟨hτ.1, hτ.2.1⟩
  · exact ⟨hτ.1, hτ.2.1⟩

/-- **`lem:term-geometry`(v)** (see the module documentation). -/
theorem term_geometry_v : ∃ cζ : ℝ, 0 < cζ ∧ ∀ (S : SeqDom) (n : ℕ), n + 1 ≤ S.k → 27 ≤ S.R →
    S.Ω (n + 2) = ∅ → S.L ^ 2 ≤ S.L ^ S.mM → ∀ (D : OldTermData S n) (τ : OldTerm S), τ.Mem D →
    ∀ i : GIdx S n, (∃ x, S.ef x ∈ D.Λ τ.scale ∧ seqZeta S n i (S.ef x) ≠ 0) →
      sp S.L S.k τ.scale ≤ (S.L : ℝ) ^ 2 / (S.L : ℝ) ^ S.mM * seqSide S n i ∧
      ∀ X, ZetaBounds S X τ.scale cζ (fun x => seqZeta S n i (S.ef x)) := by
  obtain ⟨cζ, hcζ, hIV⟩ := scale_partition_iv
  refine ⟨cζ, hcζ, fun S n hn hR hΩ hML D τ hτ i ⟨x, hxΛ, hx⟩ => ?_⟩
  obtain ⟨hj1, hjn⟩ := OldTerm.scale_mem hτ
  set j := τ.scale with hj
  have hL3 : 3 ≤ S.L := S.three_le_L
  have hM6 : 6 ≤ S.L ^ S.mM := le_trans (by nlinarith) hML
  have hMr : (S.L : ℝ) ^ 2 ≤ (S.L : ℝ) ^ S.mM := by exact_mod_cast hML
  have hL0 : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have ha0 := a0_pos S
  have hxΩ : S.ef x ∈ S.Ω j := (D.Λ_sub j hj1 hjn).2 hxΛ
  have hanti : ∀ a b : ℕ, a ≤ b → S.Ω b ⊆ S.Ω a := fun a b hab => by
    induction b, hab using Nat.le_induction with
    | base => exact subset_rfl
    | succ b _ ih => exact (S.Ω_succ b).trans ih
  -- the scale bound
  have hscale : sp S.L S.k j ≤ (S.L : ℝ) ^ 2 / (S.L : ℝ) ^ S.mM * seqSide S n i := by
    have hspj : sp S.L S.k j = (S.L : ℝ) ^ j * a0 S := WalkFamilies.sp_eq_a0 j
    rcases i with _ | ⟨m, k⟩
    · obtain ⟨-, hnot⟩ := scale_partition_iii_empty hn hR hΩ hx
      have hj1' : j = 1 := by
        by_contra hne
        exact hnot (hanti 2 j (by omega) hxΩ)
      show sp S.L S.k j ≤ (S.L : ℝ) ^ 2 / (S.L : ℝ) ^ S.mM * stepSide S 0
      unfold stepSide
      have eR : (S.L : ℝ) ^ 2 / (S.L : ℝ) ^ S.mM * ((S.L : ℝ) ^ S.mM * sp S.L S.k 0) =
          (S.L : ℝ) ^ 2 * a0 S := by rw [WalkFamilies.sp_eq_a0 0]; field_simp
      rw [eR, hspj, hj1', pow_one]
      have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
      have h := mul_le_mul_of_nonneg_left hL1 (mul_nonneg hL0.le ha0.le)
      nlinarith [h]
    · obtain ⟨-, -, -, hnot⟩ := scale_partition_iii hn hR hΩ m k hx
      have hjm : j ≤ (m : ℕ) + 2 := by
        by_contra hlt; push Not at hlt
        exact hnot (hanti _ j (by omega) hxΩ)
      show sp S.L S.k j ≤ (S.L : ℝ) ^ 2 / (S.L : ℝ) ^ S.mM * stepSide S m
      unfold stepSide
      have eR : (S.L : ℝ) ^ 2 / (S.L : ℝ) ^ S.mM * ((S.L : ℝ) ^ S.mM * sp S.L S.k (m : ℕ)) =
          (S.L : ℝ) ^ ((m : ℕ) + 2) * a0 S := by rw [WalkFamilies.sp_eq_a0 (m : ℕ)]; field_simp; ring
      rw [eR, hspj]
      have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
      have : (S.L : ℝ) ^ j ≤ (S.L : ℝ) ^ ((m : ℕ) + 2) := pow_le_pow_right₀ hL1 hjm
      exact mul_le_mul_of_nonneg_right this ha0.le
  refine ⟨hscale, fun X => ?_⟩
  -- `a_j ⩽ s_{□'}`
  have hs := (show 0 < seqSide S n i by rcases i with _ | ⟨m, k⟩ <;> exact stepSide_pos S _)
  have hsj : sp S.L S.k j ≤ seqSide S n i := by
    refine hscale.trans ?_
    have : (S.L : ℝ) ^ 2 / (S.L : ℝ) ^ S.mM ≤ 1 := by
      rw [div_le_one (by positivity)]; exact hMr
    nlinarith
  have hspj : sp S.L S.k j = (S.L : ℝ) ^ j * a0 S := WalkFamilies.sp_eq_a0 j
  have hspj0 := Lattices.sp_pos (k := S.k) S.Lpos j
  obtain ⟨b1, b2, b3⟩ := hIV S n (by omega) hM6 i
  have h01 := (scale_partition_i (S := S) (by omega) (S.ef x)).2.1 i
  refine ⟨fun y _ => (scale_partition_i (S := S) (by omega) (S.ef y)).2.1 i, fun y _ y' _ => ?_,
    fun μ y y' _ _ _ _ => ?_, fun μ y _ _ => ?_⟩
  · -- `|ζ(y') − ζ(y)| ⩽ c_ζa₀d₁/s ⩽ c_ζd₁/L^j`
    refine (b1 (S.ef y) (S.ef y')).trans ?_
    rw [l1T_ef, d1_comm']
    have hd : (0 : ℝ) ≤ Blocks.d1 y y' := Nat.cast_nonneg _
    rw [div_le_iff₀ hs]
    calc cζ * (Blocks.d1 y y' * a0 S) = cζ * ((Blocks.d1 y y' : ℝ) / (S.L : ℝ) ^ j) * sp S.L S.k j := by
          rw [hspj]; field_simp
      _ ≤ cζ * ((Blocks.d1 y y' : ℝ) / (S.L : ℝ) ^ j) * seqSide S n i := by gcongr
  · -- the second differences
    unfold dZeta
    have h := b3 y y' μ
    rw [l1T_ef, d1_comm'] at h
    rw [div_eq_inv_mul, div_eq_inv_mul]
    refine h.trans ?_
    have hd : (0 : ℝ) ≤ Blocks.d1 y y' := Nat.cast_nonneg _
    rw [div_le_iff₀ (by positivity)]
    have hs2 : sp S.L S.k j ^ 2 ≤ seqSide S n i ^ 2 := pow_le_pow_left₀ hspj0.le hsj 2
    calc cζ * (Blocks.d1 y y' * a0 S) =
          cζ * ((Blocks.d1 y y' : ℝ) / (S.L : ℝ) ^ j) / sp S.L S.k j * sp S.L S.k j ^ 2 := by
          rw [hspj]; field_simp
      _ ≤ cζ * ((Blocks.d1 y y' : ℝ) / (S.L : ℝ) ^ j) / sp S.L S.k j * seqSide S n i ^ 2 := by
          gcongr
  · -- the first differences
    unfold dZeta
    rw [div_eq_inv_mul]
    refine (b2 y μ).trans ?_
    exact div_le_div_of_nonneg_left hcζ.le hspj0 hsj

/-- **`lem:term-geometry`(vi)** (see the module documentation). -/
theorem term_geometry_vi {n : ℕ} (hn : n + 1 ≤ S.k) (hR : 27 ≤ S.R) (D : OldTermData S n) {j : ℕ}
    {X : Set (Tor (ellT S.L S.mT))} {z : Tor (ellT S.L S.mT)} (hτ : (OldTerm.triple j X z).Mem D) :
    j - 1 ≤ level S n X ∧
      (¬ TreatedByBox S D (OldTerm.triple j X z) →
        level S n X ≤ j + D.Nt ∨ 1 / 2 * (S.L : ℝ) ^ (level S n X - 1 - j) - 2 ≤ linearSize S j X) := by
  obtain ⟨hj1, hjn, -, hXD, -, hXΛ⟩ := hτ
  refine ⟨?_, fun hnot => ?_⟩
  · rcases Nat.lt_or_ge j 2 with hj | hj
    · omega
    · have hXΩ : X ⊆ S.Ω (j - 1 + 1) := by
        rw [show j - 1 + 1 = j by omega]; exact fun w hw => (D.Λ_sub j hj1 hjn).2 (hXΛ hw)
      exact level_ge_of_sub hR (by omega) (by omega) (by omega) hXΩ
  · by_cases hlev : level S n X ≤ j + D.Nt
    · exact Or.inl hlev
    · right
      push Not at hlev
      have hdiam : ¬ ∀ x ∈ X, ∀ y ∈ X, ‖x - y‖ ≤ stepSide S (level S n X - 1) := fun h =>
        hnot ⟨by show j + 1 + D.Nt ≤ level S n X; omega, h⟩
      push Not at hdiam
      obtain ⟨x, hx, y, hy, hxy⟩ := hdiam
      have hd := dist_le_linearSize S (by omega : j ≤ S.k) hXD hx hy
      rw [dist_eq_norm, gridSide_eq_stepSide] at hd
      -- `Ma_{λ−1} = L^{λ−1−j}Ma_j`
      have e : stepSide S (level S n X - 1) = (S.L : ℝ) ^ (level S n X - 1 - j) * stepSide S j := by
        rw [← stepSide_add]; congr 1; omega
      rw [e] at hxy
      have hsj := stepSide_pos S j
      have h1 : (S.L : ℝ) ^ (level S n X - 1 - j) < linearSize S j X + 2 := by
        by_contra hge; push Not at hge
        nlinarith
      have hpos : (0 : ℝ) ≤ (S.L : ℝ) ^ (level S n X - 1 - j) := by positivity
      linarith

end RetainedSmallField
end CoreLean

end
