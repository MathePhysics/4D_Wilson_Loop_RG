module

public import CoreLean.WalkFieldNorm
public import CoreLean.LocalUnitsField

@[expose] public section

/-! # The field norm `N_y` is local

`N_y(u)` (`retainedBlockNorm`, `.field 1`) is formed from `u` and the configuration on the bonds of the closed ball of
radius `L^{j(y)}` about `y`: the differences at the sites of `Δ̃(y)` use the bonds to their neighbours, and the
shortest paths between two sites of `Δ̃(y)` stay in the ball (`path_in_cube`).

* `hol_congr_ball`: the transports along such paths agree for two configurations agreeing on the ball;
* `fieldNorm_congr`: `N_y(u)` is the same for two configurations agreeing on the ball;
* `fieldNorm_of_vanish`: `N_y(u) ≤ 0` for `u` vanishing on the ball. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SFBounds Transports SmallFieldBlocks
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} {S : SeqDom}

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The transports along a shortest path between two sites of the ball `{|· − y|_∞ < L^{j(y)}}` agree for two
configurations which agree on the bonds of the closed ball of radius `L^{j(y)}`. -/
lemma hol_congr_ball (hLT : 10 < S.L ^ S.mT) {U V : Config N (SequenceAverages.N0 S)} (y : Bp S)
    (hUV : ∀ μ x, Blocks.dinf x y.1 ≤ S.L ^ S.toDomSeq.sc y.1 →
      Blocks.dinf (x + unit _ μ) y.1 ≤ S.L ^ S.toDomSeq.sc y.1 → U μ x = V μ x)
    {x x' : Fine} {γ : List (Bond (SequenceAverages.N0 S))} (hγ : IsShortest x x' γ)
    (hx : Blocks.dinf x y.1 < S.L ^ S.toDomSeq.sc y.1) (hx' : Blocks.dinf x' y.1 < S.L ^ S.toDomSeq.sc y.1) :
    U.hol γ = V.hol γ := by
  have hb := WalkFamilies.path_in_cube (Blocks.DomSeq.sc_le _ _) hLT hγ hx hx'
  unfold Config.hol
  congr 1
  refine List.map_congr_left fun b hbγ => ?_
  obtain ⟨h1, h2⟩ := hb b hbγ
  rcases b with ⟨z, μ, s⟩
  simp only [Bond.plus] at h1 h2
  cases s
  · simp only [Bool.false_eq_true, ite_false] at h2
    show (U μ (z - unit _ μ))⁻¹ = (V μ (z - unit _ μ))⁻¹
    rw [hUV μ (z - unit _ μ) (by omega) (by rw [sub_add_cancel]; omega)]
  · simp only [ite_true] at h2
    show U μ z = V μ z
    exact hUV μ z (by omega) (by omega)

/-- **`N_y` depends on the configuration near `Δ̃(y)` only**: two configurations which agree on the bonds of the
closed ball of radius `L^{j(y)}` about `y` give the same field norm at `y`. -/
theorem fieldNorm_congr (hLT : 10 < S.L ^ S.mT) {U V : Config N (SequenceAverages.N0 S)} (β : ℝ) (y : Bp S)
    (u : Fine → Mat)
    (hUV : ∀ μ x, Blocks.dinf x y.1 ≤ S.L ^ S.toDomSeq.sc y.1 →
      Blocks.dinf (x + unit _ μ) y.1 ≤ S.L ^ S.toDomSeq.sc y.1 → U μ x = V μ x) :
    retainedBlockNorm U β (.field 1) (fun _ => u) y = retainedBlockNorm V β (.field 1) (fun _ => u) y := by
  have hD : ∀ μ x, Blocks.dinf x y.1 < S.L ^ S.toDomSeq.sc y.1 →
      Dfw ((SequenceAverages.a0 S : ℝ) : ℂ) U μ u x = Dfw ((SequenceAverages.a0 S : ℝ) : ℂ) V μ u x := by
    intro μ x hx
    have h := hUV μ x hx.le (by have := Blocks.dinf_triangle (x + unit _ μ) x y.1; have := dinf_add_unit x μ; omega)
    simp only [Dfw, h]
  have hblk : ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y.1) y.1, Blocks.dinf x y.1 < S.L ^ S.toDomSeq.sc y.1 :=
    fun x hx => by exact_mod_cast SFBounds.dinf_lt_of_blk S hx
  unfold retainedBlockNorm
  refine congrArg₂ (· + ·) ?_ ?_
  · refine congrArg sSup (Set.ext fun t => ?_)
    simp only [Set.mem_setOf_eq]
    refine exists_congr fun x => and_congr_right fun hx => ?_
    have e : (fun j : Fin 1 × Fin 4 => Dfw ((SequenceAverages.a0 S : ℝ) : ℂ) U j.2 ((fun _ => u) j.1) x) =
        (fun j => Dfw ((SequenceAverages.a0 S : ℝ) : ℂ) V j.2 ((fun _ => u) j.1) x) :=
      funext fun j => hD j.2 x (hblk x hx)
    rw [e]
  · refine congrArg sSup (Set.ext fun t => ?_)
    simp only [Set.mem_setOf_eq]
    refine exists_congr fun k => exists_congr fun x => exists_congr fun x' => exists_congr fun γ => ?_
    refine and_congr_right fun hx => and_congr_right fun hx' => and_congr_right fun _ => and_congr_right fun hγ => ?_
    rw [hol_congr_ball hLT y hUV hγ hx hx', hD k.2 x hx, hD k.2 x' hx']

/-- **`N_y` of a field vanishing on the closed ball of radius `L^{j(y)}` about `y` is at most `0`.** -/
theorem fieldNorm_of_vanish {U : Config N (SequenceAverages.N0 S)} (β : ℝ) (y : Bp S) (u : Fine → Mat)
    (hu : ∀ x, Blocks.dinf x y.1 ≤ S.L ^ S.toDomSeq.sc y.1 → u x = 0) :
    retainedBlockNorm U β (.field 1) (fun _ => u) y ≤ 0 := by
  have hD : ∀ μ x, Blocks.dinf x y.1 < S.L ^ S.toDomSeq.sc y.1 →
      Dfw ((SequenceAverages.a0 S : ℝ) : ℂ) U μ u x = 0 := by
    intro μ x hx
    have h1 := hu x hx.le
    have h2 := hu (x + unit _ μ) (by have := Blocks.dinf_triangle (x + unit _ μ) x y.1; have := dinf_add_unit x μ; omega)
    simp only [Dfw, h1, h2, sub_zero]
    simp [Ad]
  unfold retainedBlockNorm
  refine add_nonpos (Real.sSup_nonpos ?_) (Real.sSup_nonpos ?_)
  · rintro t ⟨x, hx, rfl⟩
    have hxy : Blocks.dinf x y.1 < S.L ^ S.toDomSeq.sc y.1 := by exact_mod_cast SFBounds.dinf_lt_of_blk S hx
    have e : (fun j : Fin 1 × Fin 4 => Dfw ((SequenceAverages.a0 S : ℝ) : ℂ) U j.2 ((fun _ => u) j.1) x) = 0 :=
      funext fun j => hD j.2 x hxy
    have e2 : (fun i : Fin 1 => (fun _ => u) i x) = 0 := funext fun _ => hu x hxy.le
    rw [e, e2]
    simp
  · rintro t ⟨k, x, x', γ, hx, hx', -, -, rfl⟩
    show _ * ‖Ad (U.hol γ) (Dfw ((SequenceAverages.a0 S : ℝ) : ℂ) U k.2 u x') -
      Dfw ((SequenceAverages.a0 S : ℝ) : ℂ) U k.2 u x‖ ≤ 0
    rw [hD k.2 x hx, hD k.2 x' hx']
    simp [Ad]

end CoreLean.WalkLocal
