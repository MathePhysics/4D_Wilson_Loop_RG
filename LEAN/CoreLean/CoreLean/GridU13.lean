import CoreLean.GridU12

/-! # The geometry of the unit terms near a cube: sites away from the centre

`lv_box` and `lv_agree` for sites within an arbitrary distance `a` of the centre of a cube with `CubeOK` with
`a + Lⁿr ≤ ρ_B`, resp. `a + radL_n R ≤ ρ_B` (`lv_box_gen`, `lv_agree_gen`), and the room `L² ≤ L^{m_w}` (`m_w ≥ 2`,
`Lsq_le`) which places the boxes of the radius `8h + 2` around the bonds within `4h + 1` (at the level `n`) of a bond
of `□̃⁰` inside the boxes where the configurations agree (`room_near`).
* `WGrid.Lsq_le`, `WGrid.lv_box_gen`, `WGrid.lv_agree_gen`, `WGrid.room_near`. -/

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

/-- **`L² ≤ L^{m_w}`**: `m_w ≥ e + 1 ≥ 2`. -/
lemma Lsq_le : (((2 * hS G.T + 1) ^ 2 : ℕ) : ℤ) ≤ (((2 * hS G.T + 1) ^ G.mw : ℕ) : ℤ) := by
  have hme := G.hme
  have heM : G.e + 1 ≤ G.mw := G.heM
  exact_mod_cast Nat.pow_le_pow_right (by omega) (by omega)

/-- **The boxes at the level `n` of the radius `r` around a site within `a` of the centre of a cube with `CubeOK`,
`a + Lⁿr ≤ ρ_B`, have their fine sites in `X`.** -/
lemma lv_box_gen {U : Config N (SequenceAverages.N0 G.T)} {U' : Config N (SequenceAverages.N0 G.T')}
    {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q) {x : Site (SequenceAverages.N0 G.T)} {a : ℤ}
    (hx : ∀ i, |(x i - ciSite q i).valMinAbs| ≤ a) (r : ℕ)
    (har : a + (((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * r ≤ (G.ρB q.1 : ℤ)) {z : Site (nn (hS G.T) G.T.mT G.T.k G.n)}
    (hz : upN (hS G.T) G.T.mT G.T.k G.n z = x) :
    ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ (r : ℤ)) → upN (hS G.T) G.T.mT G.T.k G.n (ofs z v) ∈ G.X := by
  intro v hv
  have hLn : (0 : ℤ) ≤ (((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) := by positivity
  have hb := G.box_gen hq hx (r := (((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * r) har
  rw [upN_ofs _ _ _ _ G.n_le_kT, hz]
  refine (hb _ fun i => ?_).1
  rw [abs_mul, abs_of_nonneg hLn]
  exact mul_le_mul_of_nonneg_left (hv i) hLn

/-- **The configurations agree on the fine box of the radius `radL_n R` around a site within `a` of the centre of a
cube with `CubeOK`**, for `a + radL_n R ≤ ρ_B` and `radL_n R` small compared with the tori. -/
lemma lv_agree_gen {U : Config N (SequenceAverages.N0 G.T)} {U' : Config N (SequenceAverages.N0 G.T')}
    {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q) {x : Site (SequenceAverages.N0 G.T)} {a : ℤ}
    (hx : ∀ i, |(x i - ciSite q i).valMinAbs| ≤ a) (R : ℕ)
    (har : a + ((radL (hS G.T) G.n R : ℕ) : ℤ) ≤ (G.ρB q.1 : ℤ))
    (hN : 2 * ((radL (hS G.T) G.n R : ℕ) : ℤ) < (SequenceAverages.N0 G.T : ℤ))
    (hN' : 2 * ((radL (hS G.T) G.n R : ℕ) : ℤ) < (SequenceAverages.N0 G.T' : ℤ)) :
    AgreeOn U U' x (G.τ.map x) (radL (hS G.T) G.n R) := by
  have hb := G.box_gen hq hx (r := ((radL (hS G.T) G.n R : ℕ) : ℤ)) har
  have hxX : x ∈ G.X := by
    have := (hb 0 fun i => by simp).1
    rwa [ofs_zero] at this
  exact G.τ.agreeOn_of_box hxX hb hN hN'

/-- **The room near a bond of `□̃⁰` of a cube of the level `j ≥ n − 1`**: with `h ≥ 2`, for the fine sites within
`P_j + Lⁿ(4h+1)` of the centre, the fine box of the radius `radL_n(8h+2)` and the boxes at the level `n` of the radius
`9h + 2` stay within `ρ_B(j)`, and the boxes of the radius `13h + 4` around a site within `P_j` do; the first box is
small compared with the tori. -/
lemma room_near (hL5 : 2 ≤ hS G.T) {j : ℕ} (hj : j ≤ G.n) (hj1 : G.n ≤ j + 1) :
    ((G.S.L ^ (G.mw + j) : ℕ) : ℤ) + (((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * ((4 * hS G.T + 1 : ℕ) : ℤ) +
        ((radL (hS G.T) G.n (8 * hS G.T + 2) : ℕ) : ℤ) ≤ (G.ρB j : ℤ) ∧
    ((G.S.L ^ (G.mw + j) : ℕ) : ℤ) + (((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * ((13 * hS G.T + 4 : ℕ) : ℤ) ≤
        (G.ρB j : ℤ) ∧
    2 * ((radL (hS G.T) G.n (8 * hS G.T + 2) : ℕ) : ℤ) < (SequenceAverages.N0 G.T : ℤ) ∧
    2 * ((radL (hS G.T) G.n (8 * hS G.T + 2) : ℕ) : ℤ) < (SequenceAverages.N0 G.T' : ℤ) := by
  have h3 := G.hρB3 _ hj
  have hL : G.S.L = 2 * hS G.T + 1 := SequenceAverages.L_eq G.T
  have hm4 := G.hmw4
  have hLn : (0 : ℤ) ≤ (((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) := by positivity
  -- `Lⁿ · L² ≤ L^{m_w+j} ≤ L^{m_w+n}`
  have hpj : (((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * (((2 * hS G.T + 1) ^ 2 : ℕ) : ℤ) ≤
      ((G.S.L ^ (G.mw + j) : ℕ) : ℤ) := by
    have h : (2 * hS G.T + 1) ^ G.n * (2 * hS G.T + 1) ^ 2 ≤ G.S.L ^ (G.mw + j) := by
      rw [hL, ← pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega)
    exact_mod_cast h
  have hpn : ((G.S.L ^ (G.mw + j) : ℕ) : ℤ) ≤ ((G.S.L ^ (G.mw + G.n) : ℕ) : ℤ) := by
    exact_mod_cast Nat.pow_le_pow_right G.S.Lpos (by omega)
  have hrad := radL_le (hS G.T) G.hS_pos G.n (8 * hS G.T + 2)
  have hradz : ((radL (hS G.T) G.n (8 * hS G.T + 2) : ℕ) : ℤ) ≤
      (((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * ((15 * hS G.T + 4 : ℕ) : ℤ) := by
    have : 8 * hS G.T + 2 + 7 * hS G.T + 2 = 15 * hS G.T + 4 := by ring
    rw [this] at hrad
    exact_mod_cast hrad
  have hNz : (40 : ℤ) * ((G.S.L ^ (G.mw + G.n) : ℕ) : ℤ) < (SequenceAverages.N0 G.T : ℤ) := by
    exact_mod_cast G.hsm40
  have hNz' : (40 : ℤ) * ((G.S.L ^ (G.mw + G.n) : ℕ) : ℤ) < (SequenceAverages.N0 G.T' : ℤ) := by
    exact_mod_cast G.hsm40'
  -- `Lⁿ(19h + 5) ≤ 2LⁿL² ≤ 2P_j`
  have hq1 : ((19 * hS G.T + 5 : ℕ) : ℤ) ≤ 2 * (((2 * hS G.T + 1) ^ 2 : ℕ) : ℤ) := by
    push_cast
    nlinarith
  have hA : (((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * ((19 * hS G.T + 5 : ℕ) : ℤ) ≤
      2 * ((G.S.L ^ (G.mw + j) : ℕ) : ℤ) :=
    calc (((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * ((19 * hS G.T + 5 : ℕ) : ℤ)
        ≤ (((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * (2 * (((2 * hS G.T + 1) ^ 2 : ℕ) : ℤ)) :=
          mul_le_mul_of_nonneg_left hq1 hLn
      _ = 2 * ((((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * (((2 * hS G.T + 1) ^ 2 : ℕ) : ℤ)) := by ring
      _ ≤ 2 * ((G.S.L ^ (G.mw + j) : ℕ) : ℤ) := by linarith
  have m15 : (((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * ((15 * hS G.T + 4 : ℕ) : ℤ) ≤
      (((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * ((19 * hS G.T + 5 : ℕ) : ℤ) :=
    mul_le_mul_of_nonneg_left (by push_cast; linarith) hLn
  have m13 : (((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * ((13 * hS G.T + 4 : ℕ) : ℤ) ≤
      (((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * ((19 * hS G.T + 5 : ℕ) : ℤ) :=
    mul_le_mul_of_nonneg_left (by push_cast; linarith) hLn
  have e19 : (((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * ((4 * hS G.T + 1 : ℕ) : ℤ) +
      (((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * ((15 * hS G.T + 4 : ℕ) : ℤ) =
      (((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * ((19 * hS G.T + 5 : ℕ) : ℤ) := by push_cast; ring
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

end WGrid

end GridMaps
end CoreLean
