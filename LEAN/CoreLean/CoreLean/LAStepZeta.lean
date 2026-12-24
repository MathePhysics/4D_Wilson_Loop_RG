module

public import CoreLean.StepCubeZeta
public import CoreLean.RemJacQuad
public import CoreLean.GridReal
public import CoreLean.GridDG31
public import CoreLean.LANormTransport

@[expose] public section

/-! # The functions `ζ_□` of the cubes of the step under a grid map

BALABAN_CORE.tex, proof of `prop:localised-action`(ii), the grid maps: "The map `τ` carries ... the cubes of the step
whose centres lie in `Z` with their base sites, their functions `ζ^{(n)}_□`". The function of a cube of the step with
the corner index `k` is `ζ_□(x) = Π_ν ζ₀(rep(x_ν − s(k_ν + ½))/s)`, `s = Ma_n`, `ζ₀` vanishing for `|t| ≥ 2/3`
(`stepZeta`, `cubeZeta`, `zeta0_eq_zero`). For a site `x` of `X̂` and the cell centre `c₀ = sk` of the cube with its
fine site in `X̂`, `x_ν − c₀_ν` is `a a₀` with `a` the minimal representative of the difference of the coordinates
(`ef_sub_vma`), which the grid map keeps (`GridMap.valMinAbs_sub`); so both arguments are the images of the real number
`t = a a₀ − s/2`, `|t| ≤ ℓ/2 + s/2`, in the two tori, and `ζ₀(rep(t)/s) = ζ₀(t/s)` in both for tori of the side at least
`3s` (`zeta0_rep`). Hence `ζ'_{□'}(τx) = ζ_□(x)` for the cube `□'` whose cell centre is the image of `c₀`
(`stepZeta_map`).
* `zeta0_rep`, `ef_sub_vma`, `stepZeta_map`. -/

open Set
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies SequenceAverages RetainedSmallField SequenceIndex LatticePaths StepCubes RetainedUnit

/-- **`ζ₀(rep(t)/s) = ζ₀(t/s)`** for `|t| ≤ p/2 + s/2` on a circle of the length `p ≥ 3s`. -/
lemma zeta0_rep {p s t : ℝ} [Fact (0 < p)] (hs : 0 < s) (hp : 3 * s ≤ p) (ht : |t| ≤ p / 2 + s / 2) :
    zeta0 (rep p (t : AddCircle p) / s) = zeta0 (t / s) := by
  obtain ⟨m, hm⟩ := rep_coe p t
  obtain ⟨r1, r2⟩ := rep_mem p (t : AddCircle p)
  rcases eq_or_ne m 0 with h0 | h0
  · rw [hm, h0]; simp
  · have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by
      have : (1 : ℤ) ≤ |m| := Int.one_le_abs h0
      exact_mod_cast this
    have hp0 : 0 < p := by linarith only [hs, hp]
    have hmp : p ≤ |(m : ℝ) * p| := by
      rw [abs_mul, abs_of_pos hp0]; exact le_mul_of_one_le_left hp0.le hm1
    rw [hm] at r1 r2
    have habs : |t - m * p| ≤ p / 2 := abs_le.2 ⟨r1, r2.le⟩
    have h1 : p / 2 ≤ |t| := by
      have := abs_sub_abs_le_abs_sub ((m : ℝ) * p) t
      rw [abs_sub_comm] at this
      linarith only [this, habs, hmp]
    have h2 : s ≤ |t - m * p| := by
      have := abs_sub_abs_le_abs_sub ((m : ℝ) * p) t
      have h3 : |(m : ℝ) * p - t| = |t - m * p| := abs_sub_comm _ _
      linarith only [this, h3, hmp, ht, hp]
    rw [hm, zeta0_eq_zero, zeta0_eq_zero]
    · rw [abs_div, abs_of_pos hs, le_div_iff₀ hs]; linarith only [h1, hp, hs]
    · rw [abs_div, abs_of_pos hs, le_div_iff₀ hs]; linarith only [h2, hs]

/-- **`x_μ − z_μ = a a₀`** in the torus, `a` the minimal representative of the difference of the coordinates. -/
lemma ef_sub_vma (S : SeqDom) (w z : Site (SequenceAverages.N0 S)) (μ : Fin 4) :
    S.ef w μ - S.ef z μ =
      (((((w μ - z μ).valMinAbs : ℤ) : ℝ) * SequenceAverages.a0 S : ℝ) : AddCircle (ellT S.L S.mT)) := by
  have key : ∀ Y Y' : Fin 4 → ℤ, S.ef (projZ S Y) μ - S.ef (projZ S Y') μ =
      ((((Y μ - Y' μ : ℤ) : ℝ) * eta S.L S.k : ℝ) : AddCircle (ellT S.L S.mT)) := fun Y Y' => by
    rw [ef_proj, ef_proj, ← AddCircle.coe_sub]
    congr 1
    push_cast
    ring
  have ew : projZ S (fun ν => ((z ν).val : ℤ) + (w ν - z ν).valMinAbs) = w := by
    funext ν
    simp only [projZ, Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val, ZMod.coe_valMinAbs]
    ring
  have ez : projZ S (fun ν => ((z ν).val : ℤ)) = z := by
    funext ν
    simp only [projZ, Int.cast_natCast, ZMod.natCast_zmod_val]
  have h := key (fun ν => ((z ν).val : ℤ) + (w ν - z ν).valMinAbs) (fun ν => ((z ν).val : ℤ))
  rw [ew, ez] at h
  rw [h]
  congr 1
  show _ = _ * eta S.L S.k
  push_cast
  ring

namespace WGrid

variable {G : WGrid}

/-- **The function `ζ_□` of a cube of the step at the image of a site of `X̂`** (see the module documentation). -/
theorem stepZeta_map (hmM : G.S'.mM = G.S.mM) {m : ℕ} (k : Fin 4 → Fin (stepQ (oldSeq G.S G.n) m))
    (k' : Fin 4 → Fin (stepQ (oldSeq G.S' G.n) m)) {c₀ : Tor (ellT G.T.L G.T.mT)}
    (hc₀ : c₀ ∈ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) G.S.mM m))
    (hk : ∀ ν, c₀ ν = ((stepSide (oldSeq G.S G.n) m * ((k ν : ℕ) : ℝ) : ℝ) : AddCircle (ellT G.T.L G.T.mT)))
    (hk' : ∀ ν, G.cellMap c₀ ν =
      ((stepSide (oldSeq G.S' G.n) m * ((k' ν : ℕ) : ℝ) : ℝ) : AddCircle (ellT G.T'.L G.T'.mT)))
    (hc₀X : crd G.T 0 c₀ ∈ G.X) (h3 : 3 * stepSide (oldSeq G.S G.n) m ≤ ellT G.T.L G.T.mT)
    (h3' : 3 * stepSide (oldSeq G.S G.n) m ≤ ellT G.T'.L G.T'.mT) {x : Site (SequenceAverages.N0 G.T)}
    (hx : x ∈ G.X) :
    stepZeta (oldSeq G.S' G.n) m k' (G.τ.map x) = stepZeta (oldSeq G.S G.n) m k x := by
  have hs : stepSide (oldSeq G.S' G.n) m = stepSide (oldSeq G.S G.n) m := by
    unfold stepSide
    show (G.S'.L : ℝ) ^ G.S'.mM * sp G.S'.L G.S'.k m = (G.S.L : ℝ) ^ G.S.mM * sp G.S.L G.S.k m
    rw [G.hL, G.hk, hmM]
  have hs0 : 0 < stepSide (oldSeq G.S G.n) m := stepSide_pos _ m
  have ha0 : SequenceAverages.a0 G.T' = SequenceAverages.a0 G.T := a0_eq_real
  have hcrd : G.T.ef (crd G.T 0 c₀) = c₀ := ef_crd_of_lat G.T (k := G.S.L ^ (G.S.mM + m))
    (by have := hc₀; rw [piSide_eq_a0] at this; exact this)
  -- the difference of the coordinates and its bound
  have hN := SequenceAverages.N0_eq G.T
  have hN' := SequenceAverages.N0_eq G.T'
  have hl : ellT G.T.L G.T.mT = (SequenceAverages.N0 G.T : ℝ) * SequenceAverages.a0 G.T :=
    ellT_eq_N G.T.Lpos hN
  have hl' : ellT G.T'.L G.T'.mT = (SequenceAverages.N0 G.T' : ℝ) * SequenceAverages.a0 G.T' :=
    ellT_eq_N G.T'.Lpos hN'
  have hapos : 0 < SequenceAverages.a0 G.T := CoreLean.SequenceAverages.a0_pos G.T
  unfold stepZeta cubeZeta
  refine (Equiv.prod_comp G.τ.σ _).symm.trans (Finset.prod_congr rfl fun ν _ => ?_)
  set a : ℤ := (x ν - crd G.T 0 c₀ ν).valMinAbs with ha
  set t : ℝ := (a : ℝ) * SequenceAverages.a0 G.T - stepSide (oldSeq G.S G.n) m / 2 with ht
  -- the argument in the first torus
  have e1 : G.T.ef x ν - ((stepSide (oldSeq G.S G.n) m * (((k ν : ℕ) : ℝ) + 1 / 2) : ℝ) :
      AddCircle (ellT G.T.L G.T.mT)) = (t : AddCircle (ellT G.T.L G.T.mT)) := by
    have := ef_sub_vma G.T x (crd G.T 0 c₀) ν
    rw [hcrd, hk ν] at this
    have hh : stepSide (oldSeq G.S G.n) m * (((k ν : ℕ) : ℝ) + 1 / 2) =
        stepSide (oldSeq G.S G.n) m * ((k ν : ℕ) : ℝ) + stepSide (oldSeq G.S G.n) m / 2 := by ring
    rw [hh, AddCircle.coe_add, ht, AddCircle.coe_sub, ← this]
    abel
  -- the argument in the second torus
  have e2 : G.T'.ef (G.τ.map x) (G.τ.σ ν) - ((stepSide (oldSeq G.S' G.n) m * (((k' (G.τ.σ ν) : ℕ) : ℝ) + 1 / 2) : ℝ) :
      AddCircle (ellT G.T'.L G.T'.mT)) = (t : AddCircle (ellT G.T'.L G.T'.mT)) := by
    have := ef_sub_vma G.T' (G.τ.map x) (G.τ.map (crd G.T 0 c₀)) (G.τ.σ ν)
    rw [G.τ.valMinAbs_sub hx hc₀X ν, ha0] at this
    have hcm : G.T'.ef (G.τ.map (crd G.T 0 c₀)) (G.τ.σ ν) = G.cellMap c₀ (G.τ.σ ν) := rfl
    rw [hcm, hk' (G.τ.σ ν), hs] at this
    have hh : stepSide (oldSeq G.S' G.n) m * (((k' (G.τ.σ ν) : ℕ) : ℝ) + 1 / 2) =
        stepSide (oldSeq G.S G.n) m * ((k' (G.τ.σ ν) : ℕ) : ℝ) + stepSide (oldSeq G.S G.n) m / 2 := by rw [hs]; ring
    rw [hh, AddCircle.coe_add, ht, AddCircle.coe_sub, ← this]
    abel
  -- the bound of `t`
  have hab : |(a : ℝ)| * 2 ≤ (SequenceAverages.N0 G.T : ℝ) := by
    have := ZMod.natAbs_valMinAbs_le (x ν - crd G.T 0 c₀ ν)
    rw [← ha] at this
    have h' : ((a.natAbs : ℕ) : ℝ) * 2 ≤ (SequenceAverages.N0 G.T : ℝ) := by
      exact_mod_cast (Nat.mul_le_mul_right 2 this).trans (Nat.div_mul_le_self _ 2)
    rwa [Nat.cast_natAbs, Int.cast_abs] at h'
  have hab' : |(a : ℝ)| * 2 ≤ (SequenceAverages.N0 G.T' : ℝ) := by
    have := ZMod.natAbs_valMinAbs_le (G.τ.map x (G.τ.σ ν) - G.τ.map (crd G.T 0 c₀) (G.τ.σ ν))
    rw [G.τ.valMinAbs_sub hx hc₀X ν, ← ha] at this
    have h' : ((a.natAbs : ℕ) : ℝ) * 2 ≤ (SequenceAverages.N0 G.T' : ℝ) := by
      exact_mod_cast (Nat.mul_le_mul_right 2 this).trans (Nat.div_mul_le_self _ 2)
    rwa [Nat.cast_natAbs, Int.cast_abs] at h'
  have htb : ∀ p : ℝ, p = (SequenceAverages.N0 G.T : ℝ) * SequenceAverages.a0 G.T ∨
      p = (SequenceAverages.N0 G.T' : ℝ) * SequenceAverages.a0 G.T → |(a : ℝ)| * 2 ≤ p / SequenceAverages.a0 G.T →
      |t| ≤ p / 2 + stepSide (oldSeq G.S G.n) m / 2 := fun p _ hp => by
    have h1 : |(a : ℝ) * SequenceAverages.a0 G.T| ≤ p / 2 := by
      rw [abs_mul, abs_of_pos hapos]
      rw [le_div_iff₀ hapos] at hp
      linarith only [hp]
    rw [ht]
    have := abs_sub ((a : ℝ) * SequenceAverages.a0 G.T) (stepSide (oldSeq G.S G.n) m / 2)
    rw [abs_of_pos (by linarith only [hs0] : 0 < stepSide (oldSeq G.S G.n) m / 2)] at this
    linarith only [this, h1]
  have hb1 : |(a : ℝ)| * 2 ≤ ellT G.T.L G.T.mT / SequenceAverages.a0 G.T := by
    rw [hl, mul_div_assoc, div_self hapos.ne', mul_one]; exact hab
  have hb2 : |(a : ℝ)| * 2 ≤ ellT G.T'.L G.T'.mT / SequenceAverages.a0 G.T := by
    rw [hl', ha0, mul_div_assoc, div_self hapos.ne', mul_one]; exact hab'
  have ht1 := htb _ (Or.inl hl) hb1
  have ht2 := htb _ (Or.inr (by rw [hl', ha0])) hb2
  show zeta0 (rep (ellT G.T'.L G.T'.mT) (G.T'.ef (G.τ.map x) (G.τ.σ ν) -
      ((stepSide (oldSeq G.S' G.n) m * (((k' (G.τ.σ ν) : ℕ) : ℝ) + 1 / 2) : ℝ) : AddCircle (ellT G.T'.L G.T'.mT))) /
      stepSide (oldSeq G.S' G.n) m) =
    zeta0 (rep (ellT G.T.L G.T.mT) (G.T.ef x ν -
      ((stepSide (oldSeq G.S G.n) m * (((k ν : ℕ) : ℝ) + 1 / 2) : ℝ) : AddCircle (ellT G.T.L G.T.mT))) /
      stepSide (oldSeq G.S G.n) m)
  rw [e1, e2, hs, zeta0_rep hs0 h3 ht1, zeta0_rep hs0 h3' ht2]

end WGrid

end GridMaps
end CoreLean
