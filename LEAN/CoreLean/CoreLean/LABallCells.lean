module

public import CoreLean.RemBallCells
public import CoreLean.LAStepCells

@[expose] public section

/-! # The cells of `π_n` near a point under a grid map

BALABAN_CORE.tex, proof of `lem:remainder-local` and `prop:localised-action`(ii): the gauge-fixing term at a site `y` of
`T^{(n+1)}` belongs to the union `Y_y` of the at most `2⁴` cells of `π_n`, of the side `a = Ma_n`, with the corners
`(⌊rep(x_ν)/a⌋ + j_ν)a`, `j ∈ {0, 1}⁴`, about the point `x` of `y` (`ballCells`). For a fine site `y₀` of `X̂` the
coordinates of `τ(y₀)` and `y₀` agree modulo `L^{m_M+n}` when the vector of `τ` is a multiple of `L^{m_M+n}`
(`GridMap.val_modEq'`), and the periods of both tori are multiples of `a`; so the representatives of the coordinates of
`τ(y₀)` and `y₀` differ by integer multiples of `a`, the offsets of the cells from the point are the same in both
tori, and these offsets are `wa₀` for small integers `w`. So the cells about `τ(y₀)` are the images of the cells about
`y₀` (`ballCells_map`), when the fine sites within `2L^{m_M+n}` of `y₀` lie in `X̂`.
* `rep_ef_eq`, `ballCells_cell_ofs`, `ballCells_map`. -/

open Set
open scoped Classical

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies SequenceAverages RetainedSmallField SequenceIndex LatticePaths StepCubes RetainedUnit

/-- The representative of the coordinate of a fine site is `val · a₀` minus a multiple of the period. -/
lemma rep_ef_eq (S : SeqDom) (y : Site (SequenceAverages.N0 S)) (ν : Fin 4) :
    ∃ k : ℤ, rep (ellT S.L S.mT) (S.ef y ν) = ((y ν).val : ℝ) * SequenceAverages.a0 S - k * ellT S.L S.mT := by
  rw [WalkFamilies.ef_val]
  obtain ⟨k, hk⟩ := rep_coe (ellT S.L S.mT) ((((y ν).val : ℤ) : ℝ) * eta S.L S.k)
  exact ⟨k, by rw [hk]; push_cast; rfl⟩

namespace WGrid

variable {G : WGrid}

/-- **Each cell about a fine site of `X̂` and the corresponding cell about its image are the points of the fine sites
at one small offset** (see the module documentation). -/
theorem ballCells_cell_ofs {n : ℕ} (hn : G.S.mM + n ≤ G.T.mT + G.T.k) (hn' : G.S.mM + n ≤ G.T'.mT + G.T'.k)
    (hvd : G.τ.isId = false → ∀ μ, ((G.S.L ^ (G.S.mM + n) : ℕ) : ℤ) ∣ G.τ.v μ)
    {y₀ : Site (SequenceAverages.N0 G.T)} (hy₀ : y₀ ∈ G.X)
    (hsm : 2 * (2 * G.S.L ^ (G.S.mM + n)) < SequenceAverages.N0 G.T)
    (hsm' : 2 * (2 * G.S.L ^ (G.S.mM + n)) < SequenceAverages.N0 G.T') {a : ℝ}
    (ha : a = ((G.S.L ^ G.S.mM : ℕ) : ℝ) * sp G.S.L G.S.k n) :
    ∀ j : Fin 4 → Fin 2, ∃ w : Fin 4 → ℤ, (∀ i, |w i| ≤ 2 * ((G.S.L ^ (G.S.mM + n) : ℕ) : ℤ)) ∧
      (fun ν => ((((⌊rep (ellT G.T.L G.T.mT) (G.T.ef y₀ ν) / a⌋ + ((j ν : ℕ) : ℤ) : ℤ) : ℝ) * a : ℝ) :
        AddCircle (ellT G.T.L G.T.mT))) = G.T.ef (ofs y₀ w) ∧
      (fun ν => ((((⌊rep (ellT G.T'.L G.T'.mT) (G.T'.ef (G.τ.map y₀) ν) / a⌋ + ((j (G.τ.σ.symm ν) : ℕ) : ℤ) : ℤ) : ℝ) * a :
        ℝ) : AddCircle (ellT G.T'.L G.T'.mT))) = G.T'.ef (ofs (G.τ.map y₀) (w ∘ G.τ.σ.symm)) := by
  set d : ℕ := G.S.L ^ (G.S.mM + n) with hd
  have ha0 : SequenceAverages.a0 G.T' = SequenceAverages.a0 G.T := a0_eq_real
  have hapos : 0 < SequenceAverages.a0 G.T := CoreLean.SequenceAverages.a0_pos G.T
  have had : a = (d : ℝ) * SequenceAverages.a0 G.T := by
    rw [ha, hd]; unfold sp; push_cast; rw [pow_add, mul_assoc]; rfl
  have hapos' : 0 < a := by rw [had]; have : 0 < d := pow_pos G.S.Lpos _; positivity
  -- the periods are multiples of `a`
  have hdN : d ∣ SequenceAverages.N0 G.T := by
    rw [hd, SequenceAverages.N0_eq]; exact Dvd.dvd.mul_left (pow_dvd_pow _ hn) _
  have hdN' : d ∣ SequenceAverages.N0 G.T' := by
    rw [hd, SequenceAverages.N0_eq, show G.T'.L = G.S.L from G.hL]; exact Dvd.dvd.mul_left (pow_dvd_pow _ hn') _
  have hl : ellT G.T.L G.T.mT = (SequenceAverages.N0 G.T : ℝ) * SequenceAverages.a0 G.T :=
    ellT_eq_N G.T.Lpos (SequenceAverages.N0_eq G.T)
  have hl' : ellT G.T'.L G.T'.mT = (SequenceAverages.N0 G.T' : ℝ) * SequenceAverages.a0 G.T := by
    rw [← ha0]; exact ellT_eq_N G.T'.Lpos (SequenceAverages.N0_eq G.T')
  obtain ⟨q₁, hq₁⟩ := hdN
  obtain ⟨q₂, hq₂⟩ := hdN'
  -- the shift of the representatives
  have hshift : ∀ ν, ∃ e : ℤ, rep (ellT G.T'.L G.T'.mT) (G.T'.ef (G.τ.map y₀) (G.τ.σ ν)) =
      rep (ellT G.T.L G.T.mT) (G.T.ef y₀ ν) + e * a := fun ν => by
    obtain ⟨k₁, hk₁⟩ := rep_ef_eq G.T y₀ ν
    obtain ⟨k₂, hk₂⟩ := rep_ef_eq G.T' (G.τ.map y₀) (G.τ.σ ν)
    obtain ⟨m₀, hm₀⟩ := (G.τ.val_modEq' (d := d) hvd ⟨q₁, hq₁⟩ ⟨q₂, hq₂⟩ hy₀ ν).symm.dvd
    refine ⟨m₀ - k₂ * q₂ + k₁ * q₁, ?_⟩
    have hN1 : (SequenceAverages.N0 G.T : ℝ) = (d : ℝ) * (q₁ : ℝ) := by exact_mod_cast hq₁
    have hN2 : (SequenceAverages.N0 G.T' : ℝ) = (d : ℝ) * (q₂ : ℝ) := by exact_mod_cast hq₂
    rw [hk₁, hk₂, ha0, hl, hl', had, hN1, hN2]
    have e1 : (((G.τ.map y₀ (G.τ.σ ν)).val : ℕ) : ℝ) = (((y₀ ν).val : ℕ) : ℝ) + (d : ℝ) * (m₀ : ℝ) := by
      have : (((G.τ.map y₀ (G.τ.σ ν)).val : ℕ) : ℤ) = (((y₀ ν).val : ℕ) : ℤ) + (d : ℤ) * m₀ := by linarith only [hm₀]
      exact_mod_cast this
    rw [e1]
    push_cast
    ring
  -- each cell about `y₀` is the point of a fine site at a small offset
  have hcell : ∀ j : Fin 4 → Fin 2, ∃ w : Fin 4 → ℤ, (∀ i, |w i| ≤ 2 * (d : ℤ)) ∧
      (fun ν => ((((⌊rep (ellT G.T.L G.T.mT) (G.T.ef y₀ ν) / a⌋ + ((j ν : ℕ) : ℤ) : ℤ) : ℝ) * a : ℝ) :
        AddCircle (ellT G.T.L G.T.mT))) = G.T.ef (ofs y₀ w) ∧
      (fun ν => ((((⌊rep (ellT G.T'.L G.T'.mT) (G.T'.ef (G.τ.map y₀) ν) / a⌋ + ((j (G.τ.σ.symm ν) : ℕ) : ℤ) : ℤ) : ℝ) * a :
        ℝ) : AddCircle (ellT G.T'.L G.T'.mT))) = G.T'.ef (ofs (G.τ.map y₀) (w ∘ G.τ.σ.symm)) := fun j => by
    have hk := fun ν => rep_ef_eq G.T y₀ ν
    choose k hk using hk
    choose e he using hshift
    set t : Fin 4 → ℝ := fun ν => rep (ellT G.T.L G.T.mT) (G.T.ef y₀ ν) with ht
    set w : Fin 4 → ℤ := fun ν => (⌊t ν / a⌋ + ((j ν : ℕ) : ℤ)) * (d : ℤ) -
      (((y₀ ν).val : ℤ) - k ν * (SequenceAverages.N0 G.T : ℤ)) with hw
    -- the offset in the unit `a₀`
    have hwr : ∀ ν, ((w ν : ℤ) : ℝ) * SequenceAverages.a0 G.T = ((⌊t ν / a⌋ + ((j ν : ℕ) : ℤ) : ℤ) : ℝ) * a - t ν :=
      fun ν => by
        simp only [hw, ht]
        rw [hk ν, had, hl]
        push_cast
        ring
    have hwb : ∀ i, |w i| ≤ 2 * (d : ℤ) := fun i => by
      have f1 := Int.floor_le (t i / a)
      have f2 := Int.lt_floor_add_one (t i / a)
      have hj := (j i).2
      have hj0 : (0 : ℝ) ≤ ((j i : ℕ) : ℝ) := Nat.cast_nonneg _
      have hj1 : ((j i : ℕ) : ℝ) ≤ 1 := by exact_mod_cast (by omega : (j i : ℕ) ≤ 1)
      have g1 := mul_le_mul_of_nonneg_right f1 hapos'.le
      have g2 := mul_lt_mul_of_pos_right f2 hapos'
      have ht' : t i / a * a = t i := by field_simp
      have hr : |((⌊t i / a⌋ + ((j i : ℕ) : ℤ) : ℤ) : ℝ) * a - t i| ≤ a := by
        have hja0 : 0 ≤ ((j i : ℕ) : ℝ) * a := mul_nonneg hj0 hapos'.le
        have hja1 : ((j i : ℕ) : ℝ) * a ≤ a := mul_le_of_le_one_left hapos'.le hj1
        rw [abs_le]; push_cast
        constructor <;> linarith only [g1, g2, ht', hja0, hja1]
      have h1 : |((w i : ℤ) : ℝ)| * SequenceAverages.a0 G.T ≤ (d : ℝ) * SequenceAverages.a0 G.T := by
        rw [← abs_of_pos hapos, ← abs_mul, abs_of_pos hapos, hwr i, ← had]; exact hr
      have h2 : |((w i : ℤ) : ℝ)| ≤ (d : ℝ) := le_of_mul_le_mul_right h1 hapos
      have h3 : |w i| ≤ (d : ℤ) := by exact_mod_cast h2
      have h4 : (0 : ℤ) ≤ (d : ℤ) := Int.natCast_nonneg _
      linarith only [h3, h4]
    have hsmall : ∀ i, 2 * |w i| < (SequenceAverages.N0 G.T : ℤ) ∧ 2 * |w i| < (SequenceAverages.N0 G.T' : ℤ) :=
      fun i => by
        have h3 : 2 * (2 * (d : ℤ)) < (SequenceAverages.N0 G.T : ℤ) := by exact_mod_cast hsm
        have h4 : 2 * (2 * (d : ℤ)) < (SequenceAverages.N0 G.T' : ℤ) := by exact_mod_cast hsm'
        have := hwb i
        constructor <;> linarith only [this, h3, h4]
    refine ⟨w, hwb, ?_, ?_⟩
    · funext ν
      rw [ef_ofs G.T y₀ w (fun i => (hsmall i).1) ν, hwr ν]
      conv_rhs => rw [← coe_rep (ellT G.T.L G.T.mT) (G.T.ef y₀ ν)]
      rw [← AddCircle.coe_add]
      congr 1
      simp only [ht]
      ring
    · funext ν'
      obtain ⟨ν, rfl⟩ := G.τ.σ.surjective ν'
      have hws : (w ∘ G.τ.σ.symm) (G.τ.σ ν) = w ν := congrArg w (G.τ.σ.symm_apply_apply ν)
      have hfl : ⌊rep (ellT G.T'.L G.T'.mT) (G.T'.ef (G.τ.map y₀) (G.τ.σ ν)) / a⌋ = ⌊t ν / a⌋ + e ν := by
        rw [he ν, add_div, mul_div_assoc, div_self hapos'.ne', mul_one, Int.floor_add_intCast]
      rw [Equiv.symm_apply_apply, hfl, ef_ofs G.T' (G.τ.map y₀) (w ∘ G.τ.σ.symm) (fun i => (hsmall _).2) (G.τ.σ ν), hws,
        ha0, hwr ν]
      conv_rhs => rw [← coe_rep (ellT G.T'.L G.T'.mT) (G.T'.ef (G.τ.map y₀) (G.τ.σ ν))]
      rw [he ν, ← AddCircle.coe_add]
      congr 1
      push_cast
      ring
  exact hcell

/-- **The cells about the image of a fine site of `X̂` are the images of the cells about the site** (see the module
documentation). -/
theorem ballCells_map {n : ℕ} (hn : G.S.mM + n ≤ G.T.mT + G.T.k) (hn' : G.S.mM + n ≤ G.T'.mT + G.T'.k)
    (hmM : G.S'.mM = G.S.mM)
    (hvd : G.τ.isId = false → ∀ μ, ((G.S.L ^ (G.S.mM + n) : ℕ) : ℤ) ∣ G.τ.v μ)
    {y₀ : Site (SequenceAverages.N0 G.T)} (hy₀ : y₀ ∈ G.X)
    (hX : ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ 2 * ((G.S.L ^ (G.S.mM + n) : ℕ) : ℤ)) → ofs y₀ w ∈ G.X)
    (hsm : 2 * (2 * G.S.L ^ (G.S.mM + n)) < SequenceAverages.N0 G.T)
    (hsm' : 2 * (2 * G.S.L ^ (G.S.mM + n)) < SequenceAverages.N0 G.T') :
    StepCubes.ballCells (((G.S'.L ^ G.S'.mM : ℕ) : ℝ) * sp G.S'.L G.S'.k n) (G.T'.ef (G.τ.map y₀)) =
      (StepCubes.ballCells (((G.S.L ^ G.S.mM : ℕ) : ℝ) * sp G.S.L G.S.k n) (G.T.ef y₀)).image G.cellMap := by
  set d : ℕ := G.S.L ^ (G.S.mM + n) with hd
  set a : ℝ := ((G.S.L ^ G.S.mM : ℕ) : ℝ) * sp G.S.L G.S.k n with ha
  have ha' : ((G.S'.L ^ G.S'.mM : ℕ) : ℝ) * sp G.S'.L G.S'.k n = a := by rw [G.hL, G.hk, hmM]
  have hcell := ballCells_cell_ofs hn hn' hvd hy₀ hsm hsm' ha
  unfold StepCubes.ballCells
  rw [ha']
  show Finset.image (fun j : Fin 4 → Fin 2 => fun ν =>
      ((((⌊rep (ellT G.T'.L G.T'.mT) (G.T'.ef (G.τ.map y₀) ν) / a⌋ + ((j ν : ℕ) : ℤ) : ℤ) : ℝ) * a : ℝ) :
        AddCircle (ellT G.T'.L G.T'.mT))) Finset.univ =
    Finset.image G.cellMap (Finset.image (fun j : Fin 4 → Fin 2 => fun ν =>
      ((((⌊rep (ellT G.T.L G.T.mT) (G.T.ef y₀ ν) / a⌋ + ((j ν : ℕ) : ℤ) : ℤ) : ℝ) * a : ℝ) :
        AddCircle (ellT G.T.L G.T.mT))) Finset.univ)
  rw [Finset.image_image, image_comp_perm G.τ.σ]
  refine Finset.image_congr fun j _ => ?_
  obtain ⟨w, hwb, h1, h2⟩ := hcell j
  rw [Function.comp_apply]
  beta_reduce
  rw [h1]
  refine Eq.trans h2 ?_
  rw [cellMap_ofs hy₀ (hX w hwb) (fun i => ?_) (fun i => ?_)]
  · have h3 : 2 * (2 * (d : ℤ)) < (SequenceAverages.N0 G.T : ℤ) := by exact_mod_cast hsm
    linarith only [hwb i, h3]
  · have h4 : 2 * (2 * (d : ℤ)) < (SequenceAverages.N0 G.T' : ℤ) := by exact_mod_cast hsm'
    linarith only [hwb i, h4]

end WGrid

end GridMaps
end CoreLean
