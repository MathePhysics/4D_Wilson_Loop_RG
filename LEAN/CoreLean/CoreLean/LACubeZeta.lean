module

public import CoreLean.CubeField6
public import CoreLean.LAConstituents

@[expose] public section

/-! # The function `ζ_□` of a cube of `𝒢_l` in the gauge of the cube

BALABAN_CORE.tex, proof of `prop:localised-action`, "The constituents of the third kind": Lemma `lem:cube-terms` is
applied to a cube `□ ∈ 𝒢_l` "for the cubes at scale `l − 1`", with the function `ζ_□` of the partition of the
sequence (`eq:sequence-partition`). Of this function the lemma uses the bounds `eq:direct-field` at the scale of the
cube (the last three, `ZetaBounds`) and that the ball of the radius `2a_{l−1}` about a site at which it does not
vanish lies in `□^{∼4}`.

* `seqZeta_zetaBounds`: the bounds `ZetaBounds` of `ζ_□` at every scale `j` with `a_j ≤ s_□`, with one number `c_ζ`
  (the tail of the proof of `lem:term-geometry`(v), from `scale_partition_iv`);
* `seqZeta_ne_zero_step`: where `ζ_□ ≠ 0`, the function of the cube of the step at its scale does not vanish (the
  factors `b_{m'}` multiply it), so that `seqZeta_deep` follows from `stepZeta_deep`;
* `seqZeta_cubeZetaHyp`: hence `ζ_□` has the properties `CubeZetaHyp` of `lem:cube-terms` at the scale of the cube. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex StepCubes RetainedVariational

variable {N : ℕ} [NeZero N]

/-- **The bounds of `ζ_□` at every scale `j` with `a_j ≤ s_□`.** -/
theorem seqZeta_zetaBounds : ∃ cζ : ℝ, 0 < cζ ∧ ∀ (S : SeqDom) (n : ℕ), n ≤ S.k → 6 ≤ S.L ^ S.mM →
    ∀ (i : GIdx S n) (j : ℕ), sp S.L S.k j ≤ seqSide S n i →
      ∀ X, ZetaBounds S X j cζ (zetaSite (S := S) (n := n) i) := by
  obtain ⟨cζ, hcζ, hIV⟩ := scale_partition_iv
  refine ⟨cζ, hcζ, fun S n hn hM6 i j hsj X => ?_⟩
  have hs := (show 0 < seqSide S n i by rcases i with _ | ⟨m, k⟩ <;> exact stepSide_pos S _)
  have hspj : sp S.L S.k j = (S.L : ℝ) ^ j * a0 S := WalkFamilies.sp_eq_a0 j
  have hspj0 := Lattices.sp_pos (k := S.k) S.Lpos j
  have hL0 : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have ha0 := a0_pos S
  obtain ⟨b1, b2, b3⟩ := hIV S n hn hM6 i
  refine ⟨fun y _ => (scale_partition_i (S := S) hn (S.ef y)).2.1 i, fun y _ y' _ => ?_,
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
    unfold dZeta zetaSite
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
    unfold dZeta zetaSite
    rw [div_eq_inv_mul]
    refine (b2 y μ).trans ?_
    exact div_le_div_of_nonneg_left hcζ.le hspj0 hsj

/-- **Where `ζ_□` of a cube of `𝒢_{m+1}` does not vanish, neither does the function of the cube at its scale.** -/
theorem seqZeta_ne_zero_step {S : SeqDom} {n : ℕ} (m : Fin (n + 1))
    (k : {k : Fin 4 → Fin (stepQ S m) // IsGood S m k}) {x : Site (SequenceAverages.N0 S)}
    (hx : zetaSite (S := S) (n := n) (some ⟨m, k⟩) x ≠ 0) : stepZeta S m k.1 x ≠ 0 := by
  intro h0
  apply hx
  show scaleZeta S m k.1 (S.ef x) * ∏ m' ∈ Finset.Ioc (m : ℕ) n, badFn S m' (S.ef x) = 0
  have e : scaleZeta S m k.1 (S.ef x) = stepZeta S m k.1 x := rfl
  rw [e, h0, zero_mul]

/-- **The ball of the radius `2a_m` about a site where `ζ_□ ≠ 0` lies in `□^{∼4}`**, for a cube of `𝒢_{m+1}`. -/
theorem seqZeta_deep {S : SeqDom} {n : ℕ} (m : Fin (n + 1)) (hm : (m : ℕ) ≤ S.k)
    (k : {k : Fin 4 → Fin (stepQ S m) // IsGood S m k}) {x : Site (SequenceAverages.N0 S)}
    (hx : zetaSite (S := S) (n := n) (some ⟨m, k⟩) x ≠ 0) (p : Tor (ellT S.L S.mT))
    (hp : dist p (S.ef x) ≤ 2 * sp S.L S.k m) : p ∈ cube4 S m k.1 :=
  stepZeta_deep (S := S) hm k.1 (seqZeta_ne_zero_step m k hx) p hp

/-- The scale of a cube of `𝒢_{m+1}` satisfies `a_m ≤ s_□ = Ma_m`. -/
theorem sp_le_seqSide {S : SeqDom} {n : ℕ} (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (stepQ S m) // IsGood S m k}) :
    sp S.L S.k m ≤ seqSide S n (some ⟨m, k⟩) := by
  show sp S.L S.k m ≤ stepSide S m
  unfold stepSide
  have h1 : (1 : ℝ) ≤ (S.L : ℝ) ^ S.mM := one_le_pow₀ (by exact_mod_cast S.Lpos)
  have h0 := Lattices.sp_pos (k := S.k) S.Lpos m
  nlinarith

/-- **`ζ_□` of a cube of `𝒢_{m+1}` has the properties which `lem:cube-terms` uses** (`CubeZetaHyp` at the scale `m`),
with one number `c_ζ`. -/
theorem seqZeta_cubeZetaHyp : ∃ cζ : ℝ, 0 < cζ ∧ ∀ (S : SeqDom) (n : ℕ), n ≤ S.k → 6 ≤ S.L ^ S.mM →
    ∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (stepQ S m) // IsGood S m k}),
      CubeZetaHyp S m k.1 cζ (zetaSite (S := S) (n := n) (some ⟨m, k⟩)) := by
  obtain ⟨cζ, hcζ, hB⟩ := seqZeta_zetaBounds
  refine ⟨cζ, hcζ, fun S n hn hM m k => ⟨fun x => (scale_partition_i (S := S) hn (S.ef x)).2.1 _,
    fun x hx p hp => seqZeta_deep m (by have := m.2; omega) k hx p hp, fun x hx => seqZeta_ne_zero_step m k hx,
    hB S n hn hM _ m (sp_le_seqSide m k) _⟩⟩

end RetainedSmallField
end CoreLean
