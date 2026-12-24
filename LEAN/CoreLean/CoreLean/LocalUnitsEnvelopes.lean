module

public import CoreLean.LocalUnitsCubeGeom
public import CoreLean.HolderNorm

@[expose] public section

/-! # `lem:local-units`(iii): the envelopes of a source in divergence form

The block norm of a source in divergence form `𝔰 = (K, ψ, p)` (`divKind`, `def:divergence-kinds`(iv)) at a point `y`
of `𝐁` bounds `‖p‖` on `Δ(y)` by `[𝔰]_y`, and `‖K‖`, `‖ψ‖` and their local Hölder moduli on `Δ̃(y)` by `a₀a_y[𝔰]_y`
(`divKind_parts`): the four summands are nonnegative, and each value or quotient lies below the supremum of a finite
set (`localHolder_set_finite`). -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SFBounds WalkBridge SequenceOperators WalkLocal Transports

variable {N : ℕ} [NeZero N] {S : SeqDom}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)

/-- The terms of `localHolder` form a finite set (the shortest paths have the length `|x − x'|₁`). -/
lemma localHolder_set_finite {ι : Type*} [Finite ι] (U : Config N (SequenceAverages.N0 S)) (β : ℝ)
    (F : ι → Fine → Mat) (y : WalkLocal.Bp S) :
    {t | ∃ j x x' γ, x ∈ blockTilde y ∧ x' ∈ blockTilde y ∧ x ≠ x' ∧ IsShortest x x' γ ∧
      t = ((Blocks.d1 x x' : ℝ) / WalkLocal.aB S y) ^ (-β) * ‖Ad (U.hol γ) (F j x') - F j x‖}.Finite := by
  classical
  let B : ℕ := (Finset.univ : Finset (Fine × Fine)).sup fun p => Blocks.d1 p.1 p.2
  refine ((Set.finite_univ (α := ι)).prod ((Set.finite_univ (α := Fine)).prod
    ((Set.finite_univ (α := Fine)).prod (List.finite_length_le (Bond (SequenceAverages.N0 S)) B)))).image
    (fun q => ((Blocks.d1 q.2.1 q.2.2.1 : ℝ) / WalkLocal.aB S y) ^ (-β) *
      ‖Ad (U.hol q.2.2.2) (F q.1 q.2.2.1) - F q.1 q.2.1‖) |>.subset ?_
  rintro t ⟨j, x, x', γ, -, -, -, hγ, rfl⟩
  refine ⟨(j, x, x', γ), ?_, rfl⟩
  simp only [Set.mem_prod, Set.mem_univ, true_and, Set.mem_setOf_eq]
  rw [hγ.2.2]
  exact Finset.le_sup (f := fun p : Fine × Fine => Blocks.d1 p.1 p.2) (Finset.mem_univ (x, x'))

/-- A value below `supSet`. -/
lemma le_supSet {ι : Type*} [Fintype ι] (F : ι → Fine → Mat) (X : Set Fine) (i : ι) {x : Fine} (hx : x ∈ X) :
    ‖F i x‖ ≤ supSet F X := by
  have hbdd : BddAbove {t | ∃ x ∈ X, t = ‖fun i => F i x‖} := by
    refine ((Set.finite_range fun x : Fine => ‖fun i => F i x‖).subset fun t ht => ?_).bddAbove
    obtain ⟨x, _, ht'⟩ := ht
    exact ⟨x, ht'.symm⟩
  exact (norm_le_pi_norm (fun i => F i x) i).trans (le_csSup hbdd ⟨x, hx, rfl⟩)

lemma supSet_nonneg' {ι : Type*} [Fintype ι] (F : ι → Fine → Mat) (X : Set Fine) : 0 ≤ supSet F X :=
  Real.sSup_nonneg fun t ⟨_, _, ht⟩ => ht ▸ norm_nonneg _

lemma localHolder_nonneg {ι : Type*} (U : Config N (SequenceAverages.N0 S)) (β : ℝ) (F : ι → Fine → Mat)
    (y : WalkLocal.Bp S) : 0 ≤ localHolder U β F y :=
  Real.sSup_nonneg fun t ⟨_, x, x', _, _, _, _, _, ht⟩ => ht ▸ mul_nonneg
    (Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg _) (WalkLocal.aB_pos S y).le) _) (norm_nonneg _)

/-- A Hölder quotient below `localHolder`: `‖Ad_{U(γ)}F(x') − F(x)‖ ≤ (|x − x'|₁/a_y)^β [F]_{β;y}`. -/
lemma le_localHolder {ι : Type*} [Finite ι] (U : Config N (SequenceAverages.N0 S)) (β : ℝ) (F : ι → Fine → Mat)
    (y : WalkLocal.Bp S) (j : ι) {x x' : Fine} {γ : List (Bond (SequenceAverages.N0 S))} (hx : x ∈ blockTilde y)
    (hx' : x' ∈ blockTilde y) (hne : x ≠ x') (hγ : IsShortest x x' γ) :
    ‖Ad (U.hol γ) (F j x') - F j x‖ ≤
      ((Blocks.d1 x x' : ℝ) / WalkLocal.aB S y) ^ β * localHolder U β F y := by
  have hpos : 0 < (Blocks.d1 x x' : ℝ) / WalkLocal.aB S y :=
    div_pos (by exact_mod_cast d1_pos hne) (WalkLocal.aB_pos S y)
  have hle : ((Blocks.d1 x x' : ℝ) / WalkLocal.aB S y) ^ (-β) * ‖Ad (U.hol γ) (F j x') - F j x‖ ≤
      localHolder U β F y :=
    le_csSup (localHolder_set_finite U β F y).bddAbove ⟨j, x, x', γ, hx, hx', hne, hγ, rfl⟩
  rw [Real.rpow_neg hpos.le, inv_mul_le_iff₀ (Real.rpow_pos_of_pos hpos _)] at hle
  exact hle

/-- **The envelopes of a source in divergence form** at a point `y` of `𝐁` with `[𝔰]_y ≤ M`: `‖p‖ ≤ M` on `Δ(y)`;
`‖K‖, ‖ψ‖ ≤ a₀a_yM` on `Δ̃(y)`; the Hölder moduli of `K` and `ψ` with the transports of `U` at most
`(|x − x'|₁/a_y)^β a₀a_yM`. -/
lemma divKind_parts (β : ℝ) (U : Config N (SequenceAverages.N0 S))
    (s : Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S))
    (y : WalkLocal.Bp S) {M : ℝ} (hM : (divKind β).blk U s y ≤ M) :
    (∀ μ x, x ∈ blockOf y → ‖s.2.2 μ x‖ ≤ M) ∧
    (∀ μ ν x, x ∈ blockTilde y → ‖s.1 μ ν x‖ ≤ SequenceAverages.a0 S * WalkLocal.aB S y * M) ∧
    (∀ x, x ∈ blockTilde y → ‖s.2.1 x‖ ≤ SequenceAverages.a0 S * WalkLocal.aB S y * M) ∧
    (∀ μ ν x x' (γ : List (Bond (SequenceAverages.N0 S))), x ∈ blockTilde y → x' ∈ blockTilde y → x ≠ x' →
      IsShortest x x' γ → ‖Ad (U.hol γ) (s.1 μ ν x') - s.1 μ ν x‖ ≤
        ((Blocks.d1 x x' : ℝ) / WalkLocal.aB S y) ^ β * (SequenceAverages.a0 S * WalkLocal.aB S y * M)) ∧
    (∀ x x' (γ : List (Bond (SequenceAverages.N0 S))), x ∈ blockTilde y → x' ∈ blockTilde y → x ≠ x' →
      IsShortest x x' γ → ‖Ad (U.hol γ) (s.2.1 x') - s.2.1 x‖ ≤
        ((Blocks.d1 x x' : ℝ) / WalkLocal.aB S y) ^ β * (SequenceAverages.a0 S * WalkLocal.aB S y * M)) := by
  set a := SequenceAverages.a0 S * WalkLocal.aB S y with ha
  have hapos : 0 < a := mul_pos (SequenceAverages.a0_pos S) (WalkLocal.aB_pos S y)
  set Kf : Fin 4 × Fin 4 → Fine → Mat := fun i => s.1 i.1 i.2
  set ψf : Unit → Fine → Mat := fun _ => s.2.1
  have hP := supSet_nonneg' s.2.2 (blockOf y : Set Fine)
  have hK1 := supSet_nonneg' Kf (blockTilde y)
  have hK2 := localHolder_nonneg U β Kf y
  have hψ1 := supSet_nonneg' ψf (blockTilde y)
  have hψ2 := localHolder_nonneg U β ψf y
  have hblk : supSet s.2.2 (blockOf y : Set Fine) + a⁻¹ * (supSet Kf (blockTilde y) + localHolder U β Kf y +
      supSet ψf (blockTilde y) + localHolder U β ψf y) ≤ M := hM
  have hsum : supSet Kf (blockTilde y) + localHolder U β Kf y + supSet ψf (blockTilde y) +
      localHolder U β ψf y ≤ a * M := by
    have h1 : a⁻¹ * (supSet Kf (blockTilde y) + localHolder U β Kf y + supSet ψf (blockTilde y) +
        localHolder U β ψf y) ≤ M := by linarith
    rwa [inv_mul_le_iff₀ hapos] at h1
  have hX : 0 ≤ a⁻¹ * (supSet Kf (blockTilde y) + localHolder U β Kf y + supSet ψf (blockTilde y) +
      localHolder U β ψf y) := mul_nonneg (inv_nonneg.2 hapos.le) (by positivity)
  have hratio (x x' : Fine) : 0 ≤ ((Blocks.d1 x x' : ℝ) / WalkLocal.aB S y) ^ β :=
    Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg _) (WalkLocal.aB_pos S y).le) _
  have hPM : supSet s.2.2 (blockOf y : Set Fine) ≤ M := by linarith
  refine ⟨fun μ x hx => (le_supSet s.2.2 (blockOf y : Set Fine) μ hx).trans hPM, fun μ ν x hx => ?_,
    fun x hx => ?_, fun μ ν x x' γ hx hx' hne hγ => ?_, fun x x' γ hx hx' hne hγ => ?_⟩
  · exact (le_supSet Kf _ (μ, ν) hx).trans (by linarith)
  · exact (le_supSet ψf _ () hx).trans (by linarith)
  · exact (le_localHolder U β Kf y (μ, ν) hx hx' hne hγ).trans
      (mul_le_mul_of_nonneg_left (by linarith) (hratio x x'))
  · exact (le_localHolder U β ψf y () hx hx' hne hγ).trans
      (mul_le_mul_of_nonneg_left (by linarith) (hratio x x'))

end WalkFamilies
end CoreLean

end
