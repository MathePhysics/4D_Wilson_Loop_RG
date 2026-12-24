module

public import CoreLean.RAF5
public import CoreLean.RetainedStraddlingRegularity

@[expose] public section

/-! # `prop:action-fluctuation`, RAF6: the moved data of the old sequence are regular

Proof of `prop:action-fluctuation`, *the data*: `V_o` differs from `V^{(n)}_o` on the bonds of `𝖻(𝒪)` only, by the factors
`e^{iB'(b)}`; a data plaquette of the old sequence at scale `n` with a bond of `𝖻(𝒪)` has a corner in `Ω_{n+1}`, so that
its corners lie in `Ω_n` (`lem:layer-bonds`(i)), its bonds are those of `M^n(U)` (`data_edge_eq_averaged`) and in `G`
(`retained_average_mem_G_on_domain_bond`), and it changes by at most `8‖B'‖_∞` (`hs_plaq_moved_le`); the data plaquettes
of the scales `j < n` do not change (`dataAtLevel_congr`), and there are none of the scales `j > n`.
* `regularData_moved`. -/

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational
open MultiscaleAverages LatticePaths RetainedInteriorStraddling
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ}
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The moved data of the old sequence are regular** with `ε + 8b`. -/
theorem regularData_moved {G : GaugeGroup N} [NeZero N] (hG : G.LieInput) (S : SeqDom) {n : ℕ} (hn : n < S.k)
    (hRM : 4 * S.L ≤ S.R * S.L ^ S.mM) (U : Config N (SequenceAverages.N0 S)) {εr α₀ : ℝ}
    (hRegional : RetainedRegionalRegularAverages.RegionalAveragesAt G (hS S) εr)
    (hU : RegularField S hG U α₀) (hα₀ : 0 ≤ α₀) (hαε : (S.L : ℝ) ^ 2 * α₀ ≤ εr)
    {ε : ℝ} (hD : RegularData (oldSeq S n) (layerData (oldSeq S n) U) ε)
    (B' : Form1 N (nn (hS S) S.mT S.k n)) (hBl : ∀ μ x, B' μ x ∈ G.lie) {b : ℝ}
    (hb : ∀ μ x, ‖B' μ x‖ ≤ b) (hb1 : b ≤ 1)
    (hBO : ∀ μ x, B' μ x ≠ 0 →
      levelPoint S n x ∈ S.Ω (n + 1) ∨ levelPoint S n (x + unit _ μ) ∈ S.Ω (n + 1)) :
    RegularData (oldSeq S n) (oldData S n (layerData S U) (AverageHolo.moveC (averaged S U n) B'))
      (ε + 8 * b) := by
  classical
  have hnk : n ≤ S.k := hn.le
  have hk1 : n + 1 ≤ S.k := hn
  have hRM2 : 2 * S.L ≤ S.R * S.L ^ S.mM := by have := S.Lpos; omega
  have hb0 : 0 ≤ b := (norm_nonneg _).trans (hb 0 0)
  have hR5 : oldData S n (layerData S U) (averaged S U n) = layerData (oldSeq S n) U :=
    (layerData_oldSeq S n U).symm
  have e0 : expU (0 : Mat) = 1 := Units.ext (by simp [expU_val, NormedSpace.exp_zero])
  -- `B'` vanishes off the layer bonds of scale `n` of the old sequence
  have hB0 : ∀ μ x, ¬ IsLayerBond (oldSeq S n) (n, levelPoint S n x, μ) → B' μ x = 0 := by
    intro μ x h
    by_contra hne
    apply h
    refine ⟨hnk, levelPoint_mem_lattice S hnk x, ?_, ?_, ?_⟩
    · change levelPoint S n x ∈ (oldSeq S n).Ω n ∨ levelPoint S n x + step S n μ ∈ (oldSeq S n).Ω n
      rw [oldSeq_Ω_le S le_rfl, ← levelPoint_step S hnk x μ]
      rcases hBO μ x hne with h1 | h1
      · exact Or.inl (S.Ω_succ n h1)
      · exact Or.inr (S.Ω_succ n h1)
    · change _ ∉ (oldSeq S n).Ω (n + 1); rw [oldSeq_Ω_gt S (by omega)]; exact Set.notMem_empty _
    · change _ ∉ (oldSeq S n).Ω (n + 1); rw [oldSeq_Ω_gt S (by omega)]; exact Set.notMem_empty _
  intro j μ ν x hp
  rcases lt_trichotomy j n with hj | hjn | hj
  · -- the scales `j < n`
    have e : dataAtLevel (oldSeq S n) (oldData S n (layerData S U) (AverageHolo.moveC (averaged S U n) B')) j =
        dataAtLevel (oldSeq S n) (layerData (oldSeq S n) U) j := by
      rw [← hR5]
      refine dataAtLevel_congr (oldSeq S n) j fun c hc => ?_
      have hlt : c.scale < n := lt_of_le_of_lt hc hj
      unfold oldData
      rw [dif_pos hlt, dif_pos hlt]
    rw [e]
    linarith [hD j μ ν x hp]
  · -- the scale `n` (here `j = n`)
    subst hjn
    rw [dataAtLevel_oldData_moved S hnk _ _ B' hB0, hR5]
    set D := dataAtLevel (oldSeq S j) (layerData (oldSeq S j) U) j with hDdef
    have h0 := hD j μ ν x hp
    have hsplit : hs (((plaq (AverageHolo.moveC D B') μ ν x : GLN) : Mat) - 1) ≤
        hs (((plaq D μ ν x : GLN) : Mat) - 1) +
          hs (((plaq (AverageHolo.moveC D B') μ ν x : GLN) : Mat) - ((plaq D μ ν x : GLN) : Mat)) := by
      have h := hs_add_le (((plaq D μ ν x : GLN) : Mat) - 1)
        (((plaq (AverageHolo.moveC D B') μ ν x : GLN) : Mat) - ((plaq D μ ν x : GLN) : Mat))
      rwa [show ((plaq D μ ν x : GLN) : Mat) - 1 +
          (((plaq (AverageHolo.moveC D B') μ ν x : GLN) : Mat) - ((plaq D μ ν x : GLN) : Mat)) =
          ((plaq (AverageHolo.moveC D B') μ ν x : GLN) : Mat) - 1 by abel] at h
    by_cases hz : B' μ x = 0 ∧ B' ν (x + unit _ μ) = 0 ∧ B' μ (x + unit _ ν) = 0 ∧ B' ν x = 0
    · have hmv : ∀ ρ z, B' ρ z = 0 → AverageHolo.moveC D B' ρ z = D ρ z := fun ρ z h => by
        simp only [AverageHolo.moveC, h, smul_zero, e0, one_mul]
      have heq : plaq (AverageHolo.moveC D B') μ ν x = plaq D μ ν x :=
        SmallPlaquettes.plaq_congr _ _ μ ν x (hmv _ _ hz.1) (hmv _ _ hz.2.1) (hmv _ _ hz.2.2.1) (hmv _ _ hz.2.2.2)
      rw [heq]
      linarith
    · -- a bond of the plaquette in `𝖻(𝒪)`: a corner in `Ω_{n+1}`
      have hE : ∃ a₀ b₀, levelPoint S j (dataCorner (oldSeq S j) j μ ν x a₀ b₀) ∈ S.Ω (j + 1) := by
        by_cases h1 : B' μ x = 0
        · by_cases h2 : B' ν (x + unit _ μ) = 0
          · by_cases h3 : B' μ (x + unit _ ν) = 0
            · have h4 : B' ν x ≠ 0 := fun h4 => hz ⟨h1, h2, h3, h4⟩
              rcases hBO ν x h4 with h | h
              · exact ⟨false, false, by simp only [dataCorner, Bool.false_eq_true, ite_false, add_zero]; exact h⟩
              · exact ⟨false, true, by simp only [dataCorner, Bool.false_eq_true, ite_true, ite_false, add_zero]; exact h⟩
            · rcases hBO μ _ h3 with h | h
              · exact ⟨false, true, by simp only [dataCorner, Bool.false_eq_true, ite_true, ite_false, add_zero]; exact h⟩
              · exact ⟨true, true, by simp only [dataCorner, ite_true]; rw [add_right_comm]; exact h⟩
          · rcases hBO ν _ h2 with h | h
            · exact ⟨true, false, by simp only [dataCorner, Bool.false_eq_true, ite_true, ite_false, add_zero]; exact h⟩
            · exact ⟨true, true, by simp only [dataCorner, ite_true]; exact h⟩
        · rcases hBO μ x h1 with h | h
          · exact ⟨false, false, by simp only [dataCorner, Bool.false_eq_true, ite_false, add_zero]; exact h⟩
          · exact ⟨true, false, by simp only [dataCorner, Bool.false_eq_true, ite_true, ite_false, add_zero]; exact h⟩
      obtain ⟨a₀, b₀, he⟩ := hE
      have hμν : μ ≠ ν := hp.2.1
      have hsp : sp S.L S.k j ≤ 3 / 2 * sp S.L S.k (j + 1) := by
        rw [Lattices.SeqDom.sp_succ]
        have hL : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
        have := Lattices.sp_pos (k := S.k) S.Lpos j
        nlinarith
      have hcorn : ∀ a b, levelPoint S j (dataCorner (oldSeq S j) j μ ν x a b) ∈ S.Ω j := by
        intro a b
        have hd : dist (levelPoint S j (dataCorner (oldSeq S j) j μ ν x a b))
            (levelPoint S j (dataCorner (oldSeq S j) j μ ν x a₀ b₀)) ≤ sp S.L S.k j :=
          dist_dataCorners_le (oldSeq S j) hnk hμν x a b a₀ b₀
        have h' := S.layer_bonds_i_two hRM2 hk1 he (hd.trans hsp)
        rw [Nat.add_sub_cancel] at h'
        exact h'
      have c00 : levelPoint S j x ∈ S.Ω j := by
        have h := hcorn false false
        simp only [dataCorner, Bool.false_eq_true, ite_false, add_zero] at h
        exact h
      have c10 : levelPoint S j (x + unit _ μ) ∈ S.Ω j := by
        have h := hcorn true false
        simp only [dataCorner, Bool.false_eq_true, ite_true, ite_false, add_zero] at h
        exact h
      have c01 : levelPoint S j (x + unit _ ν) ∈ S.Ω j := by
        have h := hcorn false true
        simp only [dataCorner, Bool.false_eq_true, ite_true, ite_false, add_zero] at h
        exact h
      -- the bonds of `D` at sites of `Ω_n` are in `G`
      have hbond : ∀ ρ z, levelPoint S j z ∈ S.Ω j → D ρ z ∈ G.carrier := by
        intro ρ z hz'
        have hy : levelPoint S j z ∈ (oldSeq S j).Ω j := by rw [oldSeq_Ω_le S le_rfl]; exact hz'
        have hO : ∀ w, levelPoint S j w ∉ (oldSeq S j).Ω (j + 1) := fun w => by
          rw [oldSeq_Ω_gt S (by omega)]; exact Set.notMem_empty _
        have hs0 := Lattices.sp_pos (k := S.k) S.Lpos j
        have hn0 : dist (levelPoint S j z) (levelPoint S j z) ≤ sp S.L S.k j := by
          rw [dist_self]; exact hs0.le
        have hn1 : dist (levelPoint S j (z + unit _ ρ)) (levelPoint S j z) ≤ sp S.L S.k j := by
          rw [dist_comm]; exact dist_levelPoint_succ S hnk z ρ
        have e := CoreLean.RetainedVariational.criticalRegular_near_data_edge (oldSeq S j) U hRM2 hnk ρ z (hO z) (hO _) hy hn0 hn1
        have hm := RetainedStraddlingRegularity.retained_average_mem_G_on_domain_bond S hG U hRegional hU hα₀ hαε
          hRM hnk z ρ (Or.inl hz')
        have hDz : D ρ z = averaged S U j ρ z := e
        rw [hDz]
        exact hm
      have hDG : ∀ W ∈ [D μ x, D ν (x + unit _ μ), D μ (x + unit _ ν), D ν x], W ∈ G.carrier := by
        intro W hW
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hW
        rcases hW with rfl | rfl | rfl | rfl
        · exact hbond μ x c00
        · exact hbond ν _ c10
        · exact hbond μ _ c01
        · exact hbond ν x c00
      have h8 := hs_plaq_moved_le D B' μ ν x hDG hBl hb hb1
      linarith
  · -- no data plaquettes beyond the scale `n`
    exfalso
    obtain ⟨-, -, ⟨a, b, hIn⟩, -⟩ := hp
    change _ ∈ (oldSeq S n).Ω j at hIn
    rw [oldSeq_Ω_gt S hj] at hIn
    exact hIn

end

end RetainedUnit
end CoreLean
