module

public import CoreLean.GridDG17

@[expose] public section

/-! # `lem:derived-grid-maps`, DG11a: the reblocked sequence of a wide support, and the recast constants

* `reblock_facts`: for a sequence `Q` with the support `Y` in the range of the uniform theorem (`L R₂ M₁ ≤ M_c`,
  `27 ≤ R`, `10 M_c < L^{m_𝕋}`, the wide collar of `Y`, `2 ≤ R₂`, `5 ≤ R₂`), the reblocked sequence `T` has the collar
  of `Y`, `2L ≤ R_T L^{m_T}`, `R₂ ≤ R_T`, `10 L^{m₁} < L^{m_𝕋}`, and `Y` is wide for it (the computations of
  `derived_real_part_at`).
* `DerivedConstants.recast_good`: the recast constants have the orbit clause `DerivedConstants.Good`.
-/

open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace RetainedSmallField

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

open Lattices SequenceAverages

/-- **The recast constants have the orbit clause.** -/
theorem DerivedConstants.recast_good {hG : G.LieInput} {L L' : ℕ} (P : DerivedConstants hG L) (h : L' = L)
    (hP : P.Good) : (P.recast h).Good := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hP
  refine ⟨h1, h ▸ h2, h ▸ h3, h4, h5, h6, fun S hS hmM hR hT W hW V ε hε hεa hV hreg => ?_⟩
  exact h7 S (hS.trans h) hmM hR hT W hW V ε hε hεa hV hreg

end RetainedSmallField

namespace GridMaps

open Lattices WalkFamilies SequenceAverages RetainedSmallField SequenceIndex RetainedVariational WalkLocal

/-- **The reblocked sequence of a wide support** (see the module documentation). -/
theorem reblock_facts (Q : SeqDom) {m₁ R₂ : ℕ} (hm : m₁ ≤ Q.mM) {Y : Set (Tor (ellT Q.L Q.mT))}
    (hMesh : Q.L * R₂ * Q.L ^ m₁ ≤ Q.L ^ Q.mM) (h27 : 27 ≤ Q.R) (hTor : 10 * Q.L ^ Q.mM < Q.L ^ Q.mT)
    (hWide : RetainedSupportWideCollar Q m₁ R₂ Y) (hR₂5 : 5 ≤ R₂) :
    let T := retainedBaseReblock Q m₁ hm (retained_base_cells hm)
    SupportCollar T (SeqDom.ef T ⁻¹' Y) ∧ 2 * T.L ≤ T.R * T.L ^ T.mM ∧ R₂ ≤ T.R ∧ 10 * T.L ^ T.mM < T.L ^ T.mT ∧
      T.IsWide Y := by
  intro T
  have hLpos : 0 < Q.L := Q.Lpos
  have hcol : SupportCollar T (SeqDom.ef T ⁻¹' Y) :=
    WalkFamilies.supportCollar_of_wide Q hm _ hWide (by omega)
  have hTRM : T.R * T.L ^ T.mM = Q.R * Q.L ^ Q.mM := by
    show Q.R * Q.L ^ (Q.mM - m₁) * Q.L ^ m₁ = Q.R * Q.L ^ Q.mM
    rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hm]
  have hLM : Q.L ≤ Q.L ^ Q.mM := by
    have h1 : Q.L ≤ Q.L * R₂ * Q.L ^ m₁ := by
      have : 1 ≤ R₂ * Q.L ^ m₁ := Nat.one_le_iff_ne_zero.2 (by have := pow_pos hLpos m₁; positivity)
      calc Q.L = Q.L * 1 := (mul_one _).symm
        _ ≤ Q.L * (R₂ * Q.L ^ m₁) := Nat.mul_le_mul_left _ this
        _ = Q.L * R₂ * Q.L ^ m₁ := by ring
    omega
  have hRM : 2 * T.L ≤ T.R * T.L ^ T.mM := by
    rw [hTRM]; show 2 * Q.L ≤ _
    have := Nat.mul_le_mul h27 hLM
    omega
  have hRT : R₂ ≤ T.R := by
    show R₂ ≤ Q.R * Q.L ^ (Q.mM - m₁)
    have e : Q.L ^ Q.mM = Q.L ^ (Q.mM - m₁) * Q.L ^ m₁ := by rw [← pow_add, Nat.sub_add_cancel hm]
    have h1 : Q.L * R₂ * Q.L ^ m₁ ≤ Q.L ^ (Q.mM - m₁) * Q.L ^ m₁ := e ▸ hMesh
    have h2 : Q.L * R₂ ≤ Q.L ^ (Q.mM - m₁) := Nat.le_of_mul_le_mul_right h1 (pow_pos hLpos _)
    have h3 : R₂ ≤ Q.L * R₂ := Nat.le_mul_of_pos_left _ hLpos
    have h4 : Q.L ^ (Q.mM - m₁) ≤ Q.R * Q.L ^ (Q.mM - m₁) := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hTor' : 10 * T.L ^ T.mM < T.L ^ T.mT := by
    show 10 * Q.L ^ m₁ < Q.L ^ Q.mT
    exact lt_of_le_of_lt (Nat.mul_le_mul_left 10 (Nat.pow_le_pow_right hLpos hm)) hTor
  exact ⟨hcol, hRM, hRT, hTor', isWide_of_wideCollar Q hWide hR₂5⟩

end GridMaps
end CoreLean
