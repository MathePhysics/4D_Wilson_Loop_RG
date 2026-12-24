module

public import CoreLean.BlockHolonomiesII

@[expose] public section

/-! The Hilbert–Schmidt strip comparison for neighbouring staircase paths
that end at the same site. Only the coordinates traversed before the step
direction sweep out plaquettes. -/

namespace CoreLean
namespace BlockFormDirichlet
namespace LayerBump

open LatticePaths BlockHolonomies RegularAverages

variable {N n : ℕ} [NeZero n]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ
/-- Move an initial link across the common prefix of the two staircase paths.
The paths finish the step direction at the same site, so their tails agree. -/
theorem forward_strip (U : Config N n) (hU : U.IsGaugeField) (x : Site n)
    (m : Fin 4 → ℤ) (P T : List (Fin 4)) (κ : Fin 4) (hκP : κ ∉ P) (hκT : κ ∉ T)
    {R : Set (Site n)} {α : ℝ} (hP : PlaqBoundHS U R α)
    (hL : LadderIn R (unit n κ) (stair x m P 0)) :
    let A := U κ x * U.hol (stair (x + unit n κ) (m - Pi.single κ 1) (P ++ κ :: T) 0)
    let B := U.hol (stair x m (P ++ κ :: T) 0)
    hs (((A * B⁻¹ : GLN) : Mat) - 1) ≤ ((stair x m P 0).length : ℝ) * α := by
  let m' : Fin 4 → ℤ := m - Pi.single κ 1
  let z := ofs x (offs m P)
  let γ := stair x m P 0
  let γ' := γ.map (Bond.shift · (unit n κ))
  let τ := stair x m T (offs m P + Pi.single κ (m κ))
  have hother (i : Fin 4) (hi : i ≠ κ) : m' i = m i := by
    simp [m', Pi.single_eq_of_ne hi]
  have hκ : m' κ = m κ - 1 := by simp [m']
  have hoff : offs m' P = offs m P :=
    offs_congr P (fun i hi => hother i (fun h => hκP (h ▸ hi)))
  have hprefix : stair (x + unit n κ) m' P 0 = γ' := by
    rw [stair_congr _ P _ (fun i hi => hother i (fun h => hκP (h ▸ hi)))]
    exact stair_add_base x (unit n κ) m P 0
  have hstart : ofs x (Pi.single κ 1) = x + unit n κ := by
    rw [show (Pi.single κ 1 : Fin 4 → ℤ) = 0 + Pi.single κ 1 by simp,
      ofs_add_single, ofs_zero, one_smul]
  have hsegbase : ofs (x + unit n κ) (offs m' P) = z + unit n κ := by
    rw [hoff]
    unfold z ofs
    abel
  have htail : stair (x + unit n κ) m' T (offs m' P + Pi.single κ (m' κ)) = τ := by
    rw [← hstart, stair_base, hoff, hκ]
    have he : Pi.single κ (1 : ℤ) + (offs m P + Pi.single κ (m κ - 1)) =
        offs m P + Pi.single κ (m κ) := by
      funext i
      by_cases hi : i = κ <;> simp [hi] <;> omega
    rw [he]
    exact stair_congr x T _ (fun i hi => hother i (fun h => hκT (h ▸ hi)))
  have hB : U.hol (stair x m (P ++ κ :: T) 0) =
      U.hol γ * (U.hol (segZ κ z (m κ)) * U.hol τ) := by
    rw [stair_append, hol_append, zero_add, stair_cons, hol_append]
  have hA : U.hol (stair (x + unit n κ) m' (P ++ κ :: T) 0) =
      U.hol γ' * (U.hol (segZ κ (z + unit n κ) (m κ - 1)) * U.hol τ) := by
    rw [stair_append, hol_append, zero_add, stair_cons, hol_append,
      hprefix, htail, hsegbase, hκ]
  have hfirst : U.hol (segZ κ z (m κ)) =
      U κ z * U.hol (segZ κ (z + unit n κ) (m κ - 1)) := by
    have h := hol_segZ_add (U := U) κ z 1 (m κ - 1)
    rw [show (1 : ℤ) + (m κ - 1) = m κ by omega, one_smul] at h
    have h1 : segZ κ z 1 = [⟨z, κ, true⟩] := by simp [segZ, seg]
    rw [h1, hol_cons, hol_nil, mul_one] at h
    exact h
  have hpath : Chain x γ := by
    simpa only [γ, ofs_zero] using (chain_endpt_stair x m P 0).1
  have hpend : endpt x γ = z := by
    simpa only [γ, z, ofs_zero, zero_add] using (chain_endpt_stair x m P 0).2
  let A := [⟨x, κ, true⟩] ++ γ'
  let B := γ ++ [⟨z, κ, true⟩]
  have hmove : RedTo U α γ.length A B := by
    have hdir : dvec (n := n) κ true = unit n κ := by simp [dvec]
    have hh : LadderIn R (dvec κ true) γ := hdir ▸ hL
    have hm := ladder_moves hP κ true γ x hpath hh
    simpa only [hdir, hpend, A, B, γ'] using hm
  have hred : Reduces U α γ.length (A ++ rv B) := by
    have hc := redTo_context hmove [] (rv B)
    simp only [List.nil_append] at hc
    have hh := redTo_trans hc (redTo_cancel_rv B)
    simpa using reduces_of_redTo hh Reduces.nil
  have hbound := (block_holonomies_i hU hred).1
  have hloop : U.hol (A ++ rv B) =
      U κ x * U.hol (stair (x + unit n κ) m' (P ++ κ :: T) 0) *
        (U.hol (stair x m (P ++ κ :: T) 0))⁻¹ := by
    rw [hA, hB, hfirst]
    simp only [A, B, hol_append, rv, Transports.hol_rev, hol_cons, hol_nil, mul_one]
    change U κ x * U.hol γ' * (U.hol γ * U κ z)⁻¹ = _
    group
  rw [hloop] at hbound
  exact hbound

end LayerBump
end BlockFormDirichlet
end CoreLean

