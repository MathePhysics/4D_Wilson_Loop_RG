module

public import CoreLean.WalkLemmaStatements
public import CoreLean.UnitLocalFieldProof
public import CoreLean.RetainedUnitLatticeInverse
public import CoreLean.WalkDirichletRemainder

@[expose] public section

/-! # `lem:unit-objects`

BALABAN_CORE.tex, l. 10665–10671. For a pair small on `□̃⁹` with `α + α₁ < c_Γ ≤ c_av`, `lem:unit-local-field` gives
`V^{(n)} = e^{iX}V` on the bonds whose blocks lie in `□̃⁹`, with `‖X‖ ≤ C_avα₁` and plaquettes of `V` at most `20α`;
`20α + C_avα₁ ≤ (20 + C_av)c_Γ ≤ c_um` by the choice of `c_Γ`; and a box `Δ'_{c'}` meeting the support of `h_□` lies in
`□̃⁸` (`box_sub_enl8`). This is `UnitObjectsStatement` (`unitObjects`). -/

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity MultiscaleAverages RetainedGauge
  RetainedUnit

variable {N : ℕ}

/-- **The boxes meeting the support of `h_□` lie in `□̃⁸`**: a site of the support is within `⅔M_wa_n` of the centre of
`□` (`dist_lt_of_hW_ne`), the box `Δ'_{c'}` has diameter at most `(6h + 3)a_n = 3La_n` (`dist_levelPoint`), and
`3L ≤ 3M_w` since `M_w = L^{m_M} ≥ 12` forces `m_M ≥ 1`; so the box lies within `(3 + ⅔)M_wa_n ≤ 9M_wa_n` of the
centre. -/
lemma box_sub_enl8 (S : SeqDom) {n : ℕ} (hn : n ≤ S.k) (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
    {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) (q : Cube S hM hR) (hqn : (q.1 : ℕ) = n)
    (y : Site (nn (hS S) S.mT S.k n))
    (hx : ∃ x ∈ ⋃ z ∈ DeltaP y (hS S), blockN S n z, hWDir S hM hR hD q x ≠ 0) :
    (⋃ z ∈ DeltaP y (hS S), blockN S n z) ⊆ enl q 8 := by
  obtain ⟨x, hx, hxq⟩ := hx
  simp only [Set.mem_iUnion] at hx
  obtain ⟨z₁, hz₁, hx1⟩ := hx
  intro w hw
  simp only [Set.mem_iUnion] at hw
  obtain ⟨z₂, hz₂, hw2⟩ := hw
  have hd := dist_lt_of_hW_ne hM hR (q := q) (dir_cutoff_ne_zero hM hR hD hxq)
  rw [hqn] at hd
  have hspn := Lattices.sp_pos (k := S.k) S.Lpos n
  have hz12 : Blocks.dinf z₂ z₁ ≤ 6 * hS S + 2 := by
    have h1 : Blocks.dinf z₂ y ≤ 3 * hS S + 1 := hz₂
    have h2 : Blocks.dinf z₁ y ≤ 3 * hS S + 1 := hz₁
    have := Blocks.dinf_triangle z₂ y z₁
    rw [Blocks.dinf_comm y z₁] at this
    omega
  have hlp : dist (levelPoint S n z₂) (levelPoint S n z₁) ≤ ((6 * hS S + 2 : ℕ) : ℝ) * sp S.L S.k n := by
    rw [dist_levelPoint S hn]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hz12) hspn.le
  push_cast at hlp
  have hw' : dist (S.ef w) (levelPoint S n z₂) ≤ sp S.L S.k n / 2 := hw2
  have hx' : dist (S.ef x) (levelPoint S n z₁) ≤ sp S.L S.k n / 2 := hx1
  have hmM : S.mM ≠ 0 := by
    intro h0
    rw [h0, pow_zero] at hM
    omega
  have hML : (S.L : ℝ) ≤ ((S.L ^ S.mM : ℕ) : ℝ) := by exact_mod_cast Nat.le_self_pow hmM S.L
  have hLh : (S.L : ℝ) = 2 * hS S + 1 := by exact_mod_cast L_eq S
  have e : (6 * (hS S : ℝ) + 3) * sp S.L S.k n = 3 * ((S.L : ℝ) * sp S.L S.k n) := by rw [hLh]; ring
  have hLM := mul_le_mul_of_nonneg_right hML hspn.le
  have hM0 : 0 ≤ ((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k n := mul_nonneg (Nat.cast_nonneg _) hspn.le
  have h9 : ((8 : ℕ) : ℝ) + 1 = 9 := by norm_num
  show dist (S.ef w) (cubeC hM hR (q := q)) ≤ (((8 : ℕ) : ℝ) + 1) * sM S q.1
  rw [hqn, h9]
  unfold sM at hd ⊢
  have a1 := dist_triangle (S.ef w) (levelPoint S n z₂) (cubeC hM hR (q := q))
  have a2 := dist_triangle (levelPoint S n z₂) (levelPoint S n z₁) (cubeC hM hR (q := q))
  have a3 := dist_triangle (levelPoint S n z₁) (S.ef x) (cubeC hM hR (q := q))
  rw [dist_comm (levelPoint S n z₁) (S.ef x)] at a3
  linarith

/-- **`lem:unit-objects`**: `c_Γ = min(c_av, c_um/(20 + C_av))` with the numbers of `lem:unit-local-field`
(`unitLocalField` at the centre of `□`, `□̃⁹ = tcube_n(c, 9)`), and the geometry of `box_sub_enl8`. -/
theorem unitObjects [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hN : 1 ≤ N) : UnitObjectsStatement G := by
  intro L₀ hL₀ cum hcum
  obtain ⟨cav, Cav, hcav, hCav, hULF⟩ := RetainedUnit.unitLocalField G hGc hN L₀ hL₀
  have h20 : 0 < 20 + Cav := by linarith
  have hcG : (20 + Cav) * min cav (cum / (20 + Cav)) ≤ cum := by
    calc (20 + Cav) * min cav (cum / (20 + Cav)) ≤ (20 + Cav) * (cum / (20 + Cav)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) h20.le
      _ = cum := by field_simp
  refine ⟨cav, Cav, min cav (cum / (20 + Cav)), lt_min hcav (by positivity), min_le_left _ _, hCav, hcG, ?_⟩
  intro S n hSL hn hM hR ΩD hD q _ hqn U0 A'' α α₁ hU0 hα hα₁ hsm hSW
  refine ⟨?_, fun y hx => box_sub_enl8 S hn hM hR hD q hqn y hx⟩
  obtain ⟨X, hX⟩ := hULF S n hSL hn (cubeC hM hR (q := q)) U0 hU0
  have hT : enl q 9 = tcube S n (cubeC hM hR (q := q)) 9 := by unfold enl; rw [hqn]
  rw [hT] at hSW
  obtain ⟨h1, h2⟩ := hX A'' α α₁ hα hα₁ (hsm.trans_le (min_le_left _ _)) hSW
  refine ⟨X A'', fun μ y hy hy' => ?_, fun μ ν y a b c d => ?_, ?_⟩
  · rw [hT] at hy hy'
    obtain ⟨e, hl, hb, -⟩ := h1 μ y hy hy'
    exact ⟨e, hl, hb⟩
  · rw [hT] at a b c d
    exact h2 μ ν y a b c d
  · have h3 := mul_le_mul_of_nonneg_left hsm.le h20.le
    nlinarith [mul_nonneg hCav hα]

end WalkFamilies
end CoreLean

end
