module

public import CoreLean.WilsonLoop.Core.UnitGaugeFormSymm
public import CoreLean.GridU3

@[expose] public section

/-! # The geometry of the unit terms of one cube

A bond in the support of `h̄_□` of a cube with `CubeOK` has its first end in `□̃⁰`, within `P = L^{m_w+n}` of the
centre (`enl0_near`). Its boxes at the level `n` of the radius `r ≤ 8L`, which reach `Lⁿr ≤ 2P` on the fine lattice,
lie in `X` (`lv_box`, from `box_gen` and `3P ≤ ρ_B`); the configurations agree on its fine box of the radius
`radL_n R ≤ Lⁿ(R + 7h + 2)` (`lv_agree`); and these offsets are small compared with the tori (`lv_small`). With
`L ≥ 5` the levels `n` hold the boxes of the radius `8h + 2` of the averages (`nn_room`).
* `WGrid.P_eq`, `WGrid.lv_box`, `WGrid.lv_small`, `WGrid.lv_agree`, `WGrid.nn_room`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkLocal WalkFamilies WalkBridge PartitionUnity RetainedUnit LatticePaths SmallFieldDecay
  CompressedInverse SmallFieldBlocks Blocks SequenceIndex BlockFormDirichlet.LayerBump MultiscaleAverages
  SequenceAverages

variable {N : ℕ}

namespace WGrid

variable (G : WGrid)

/-- `P = Lⁿ · L^{m_w}`, `L = 2h + 1`. -/
lemma P_eq : ((G.S.L ^ (G.mw + G.n) : ℕ) : ℤ) =
    (((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * (((2 * hS G.T + 1) ^ G.mw : ℕ) : ℤ) := by
  have hL : G.S.L = 2 * hS G.T + 1 := SequenceAverages.L_eq G.T
  rw [hL]
  push_cast
  ring

/-- `8L ≤ 2L^{m_w}`. -/
lemma eightL_le : (8 * (2 * hS G.T + 1) : ℤ) ≤ 2 * (((2 * hS G.T + 1) ^ G.mw : ℕ) : ℤ) := by
  have h := G.four_L_le
  have hL : G.S.L = 2 * hS G.T + 1 := SequenceAverages.L_eq G.T
  rw [hL] at h
  have : ((4 * (2 * hS G.T + 1) : ℕ) : ℤ) ≤ (((2 * hS G.T + 1) ^ G.mw : ℕ) : ℤ) := by exact_mod_cast h
  push_cast at this ⊢
  linarith

/-- **`8L · Lⁿ ≤ 2L^{m_w+j}` for a level `j ≥ n − 1`** (`m_w ≥ 4`). -/
lemma lv_rad_le {j : ℕ} (hj : G.n ≤ j + 1) :
    (((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * (8 * (2 * hS G.T + 1)) ≤ 2 * ((G.S.L ^ (G.mw + j) : ℕ) : ℤ) := by
  have hL : G.S.L = 2 * hS G.T + 1 := SequenceAverages.L_eq G.T
  have hm4 := G.hmw4
  have hL3 := G.S.three_le_L
  have hpos : 0 < G.S.L := G.S.Lpos
  have h1 : G.S.L ^ G.n * G.S.L ≤ G.S.L ^ (j + 2) := by
    rw [← pow_succ]; exact Nat.pow_le_pow_right hpos (by omega)
  have h2 : 4 * G.S.L ^ (j + 2) ≤ G.S.L ^ (G.mw + j) := by
    have e : G.S.L ^ (G.mw + j) = G.S.L ^ (G.mw - 2) * G.S.L ^ (j + 2) := by
      rw [← pow_add]; congr 1; omega
    rw [e]
    have : 4 ≤ G.S.L ^ (G.mw - 2) :=
      calc 4 ≤ 3 ^ 2 := by norm_num
        _ ≤ G.S.L ^ 2 := Nat.pow_le_pow_left hL3 2
        _ ≤ G.S.L ^ (G.mw - 2) := Nat.pow_le_pow_right hpos (by omega)
    exact Nat.mul_le_mul_right _ this
  have h3 : G.S.L ^ G.n * (8 * G.S.L) ≤ 2 * G.S.L ^ (G.mw + j) := by nlinarith
  have h4 : ((G.S.L ^ G.n * (8 * G.S.L) : ℕ) : ℤ) ≤ ((2 * G.S.L ^ (G.mw + j) : ℕ) : ℤ) := by exact_mod_cast h3
  rw [hL] at h4 ⊢
  push_cast at h4 ⊢
  linarith

/-- **The boxes at the level `n` of the radius `r ≤ 8L` around a site within `P_j` of the centre of a cube of the
level `j ≥ n − 1` with `CubeOK` have their fine sites in `X`.** -/
lemma lv_box {U : Config N (SequenceAverages.N0 G.T)} {U' : Config N (SequenceAverages.N0 G.T')}
    {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q) (hqn1 : G.n ≤ (q.1 : ℕ) + 1) {x : Site (SequenceAverages.N0 G.T)}
    (hx : ∀ i, |(x i - ciSite q i).valMinAbs| ≤ ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ)) (r : ℕ)
    (hr : (r : ℤ) ≤ 8 * (2 * hS G.T + 1)) {z : Site (nn (hS G.T) G.T.mT G.T.k G.n)}
    (hz : upN (hS G.T) G.T.mT G.T.k G.n z = x) :
    ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ (r : ℤ)) → upN (hS G.T) G.T.mT G.T.k G.n (ofs z v) ∈ G.X := by
  intro v hv
  have h3 := G.hρB3 _ hq.2.2.1
  have hk := G.lv_rad_le hqn1
  have hLn : (0 : ℤ) ≤ (((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) := by positivity
  have hb := G.box_gen hq hx (r := (((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * r) (by
    have : (((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * r ≤ (((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * (8 * (2 * hS G.T + 1)) :=
      mul_le_mul_of_nonneg_left hr hLn
    linarith)
  rw [upN_ofs _ _ _ _ G.n_le_kT, hz]
  refine (hb _ fun i => ?_).1
  rw [abs_mul, abs_of_nonneg hLn]
  exact mul_le_mul_of_nonneg_left (hv i) hLn

/-- **The offsets at the level `n` of the size `r ≤ 8L` are small compared with the tori.** -/
lemma lv_small (r : ℕ) (hr : (r : ℤ) ≤ 8 * (2 * hS G.T + 1)) :
    ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ (r : ℤ)) →
      (∀ i, 2 * |(((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * v i| < (SequenceAverages.N0 G.T : ℤ)) ∧
      (∀ i, 2 * |(((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * v i| < (SequenceAverages.N0 G.T' : ℤ)) := by
  intro v hv
  have hP := G.P_eq
  have h8 := G.eightL_le
  have hLn : (0 : ℤ) ≤ (((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) := by positivity
  have hNz : (40 : ℤ) * ((G.S.L ^ (G.mw + G.n) : ℕ) : ℤ) < (SequenceAverages.N0 G.T : ℤ) := by
    exact_mod_cast G.hsm40
  have hNz' : (40 : ℤ) * ((G.S.L ^ (G.mw + G.n) : ℕ) : ℤ) < (SequenceAverages.N0 G.T' : ℤ) := by
    exact_mod_cast G.hsm40'
  have hb : ∀ i, |(((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * v i| ≤ 2 * ((G.S.L ^ (G.mw + G.n) : ℕ) : ℤ) := fun i => by
    rw [abs_mul, abs_of_nonneg hLn, hP]
    have : (((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * |v i| ≤
        (((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * (2 * (((2 * hS G.T + 1) ^ G.mw : ℕ) : ℤ)) :=
      mul_le_mul_of_nonneg_left ((hv i).trans (hr.trans h8)) hLn
    linarith
  have hP0 : (0 : ℤ) ≤ ((G.S.L ^ (G.mw + G.n) : ℕ) : ℤ) := by positivity
  exact ⟨fun i => by have := hb i; omega, fun i => by have := hb i; omega⟩

/-- **The configurations agree on the fine box of the radius `radL_n R`, `R ≤ L/2 + …`, around a site within `P` of
the centre of a cube with `CubeOK`**, for `R + 7h + 2 ≤ 8L`. -/
lemma lv_agree {U : Config N (SequenceAverages.N0 G.T)} {U' : Config N (SequenceAverages.N0 G.T')}
    {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q) (hqn1 : G.n ≤ (q.1 : ℕ) + 1) {x : Site (SequenceAverages.N0 G.T)}
    (hx : ∀ i, |(x i - ciSite q i).valMinAbs| ≤ ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ)) (R : ℕ)
    (hR : ((R + 7 * hS G.T + 2 : ℕ) : ℤ) ≤ 8 * (2 * hS G.T + 1)) :
    AgreeP G.τ.σ U U' x (G.τ.map x) (radL (hS G.T) G.n R) := by
  have hqn := hq.2.2.1
  have h3 := G.hρB3 _ hqn
  have hk := G.lv_rad_le hqn1
  have hLn : (0 : ℤ) ≤ (((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) := by positivity
  have hrad := radL_le (hS G.T) G.hS_pos G.n R
  have hradz : ((radL (hS G.T) G.n R : ℕ) : ℤ) ≤ 2 * ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) := by
    have h1 : ((radL (hS G.T) G.n R : ℕ) : ℤ) ≤ (((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * ((R + 7 * hS G.T + 2 : ℕ) : ℤ) := by
      exact_mod_cast hrad
    have h2 : (((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * ((R + 7 * hS G.T + 2 : ℕ) : ℤ) ≤
        (((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * (8 * (2 * hS G.T + 1)) :=
      mul_le_mul_of_nonneg_left hR hLn
    linarith
  have hPn : G.S.L ^ (G.mw + (q.1 : ℕ)) ≤ G.S.L ^ (G.mw + G.n) := Nat.pow_le_pow_right G.S.Lpos (by omega)
  have hNz : (40 : ℤ) * ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) < (SequenceAverages.N0 G.T : ℤ) := by
    have := G.hsm40
    have h : 40 * G.S.L ^ (G.mw + (q.1 : ℕ)) < SequenceAverages.N0 G.T := by
      show 40 * G.S.L ^ (G.mw + (q.1 : ℕ)) < SequenceAverages.N0 (walkSeq G.S G.n G.mw G.hmw G.hC); omega
    exact_mod_cast h
  have hNz' : (40 : ℤ) * ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) < (SequenceAverages.N0 G.T' : ℤ) := by
    have := G.hsm40'
    have h : 40 * G.S.L ^ (G.mw + (q.1 : ℕ)) < SequenceAverages.N0 G.T' := by
      show 40 * G.S.L ^ (G.mw + (q.1 : ℕ)) < SequenceAverages.N0 (walkSeq G.S' G.n G.mw G.hmw' G.hC'); omega
    exact_mod_cast h
  have hb := G.box_gen hq hx (r := ((radL (hS G.T) G.n R : ℕ) : ℤ)) (by omega)
  have hxX : x ∈ G.X := by
    have := (hb 0 fun i => by simp).1
    rwa [ofs_zero] at this
  have hP0 : (0 : ℤ) ≤ ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) := by positivity
  have e1 : 2 * ((radL (hS G.T) G.n R : ℕ) : ℤ) < (SequenceAverages.N0 G.T : ℤ) := by linarith
  have e2 : 2 * ((radL (hS G.T) G.n R : ℕ) : ℤ) < (SequenceAverages.N0 G.T' : ℤ) := by linarith
  exact G.τ.agreeP_of_box hxX hb e1 e2

/-- **With `L ≥ 5`, the level `n` holds the boxes of the radius `8h + 2`** in both settings. -/
lemma nn_room (hL5 : 2 ≤ hS G.T) (R : ℕ) (hR : R ≤ 8 * hS G.T + 2) :
    2 * (R : ℤ) < (nn (hS G.T) G.T.mT G.T.k G.n : ℤ) ∧ 2 * (R : ℤ) < (nn (hS G.T') G.T'.mT G.T'.k G.n : ℤ) := by
  have hhh : hS G.T' = hS G.T := G.hS_eq
  have hk1 : G.n + 1 ≤ G.T.k := G.hjk
  have hk1' : G.n + 1 ≤ G.T'.k := by have := G.hjk; show G.n + 1 ≤ G.S'.k; rw [G.hk]; exact this
  have hm := G.T.one_le_mT
  have hm' := G.T'.one_le_mT
  have hsq : 2 * (2 * hS G.T + 1) ^ 2 ≤ nn (hS G.T) G.T.mT G.T.k G.n := by
    unfold nn
    exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by omega) (by omega))
  have hsq' : 2 * (2 * hS G.T + 1) ^ 2 ≤ nn (hS G.T') G.T'.mT G.T'.k G.n := by
    unfold nn
    rw [hhh]
    exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by omega) (by omega))
  have hq : 2 * R < 2 * (2 * hS G.T + 1) ^ 2 := by
    have : (2 * hS G.T + 1) ^ 2 = (2 * hS G.T + 1) * (2 * hS G.T + 1) := sq _
    rw [this]
    nlinarith
  constructor
  · exact_mod_cast hq.trans_le hsq
  · exact_mod_cast hq.trans_le hsq'

end WGrid

end GridMaps
end CoreLean
