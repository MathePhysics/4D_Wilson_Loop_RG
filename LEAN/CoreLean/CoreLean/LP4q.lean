module

public import CoreLean.LP5k
public import CoreLean.LP4c
public import CoreLean.LP4p

@[expose] public section

/-! # `lem:layer-pair`(iv), LP4q: the facts of the minimal sequence of `□₀`

The analogue of `setting_facts` for the minimal sequence `𝖲_□` of `□₀ = □^{∼5}` of order `l` and its reblocking `T_□`:
the collar and `2L ≤ RM₁` (`cube_seq_facts`), `h(T_□) = h(R₀)`, the wide collar (`minimal_support_collar`), the
conditions of `supportChart_exists_eps` on `𝖲_□` (`pairSetting_geometry`), and the orbit clause of `P₀` on `T_□`.
* `cube_setting_facts`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge MultiscaleAverages Logarithm BlockFormDirichlet BlockPaths WalkLocal

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

theorem cube_setting_facts (G : GaugeGroup N) (hG : G.LieInput) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L)
    (hP₀ : P₀.Good) (S : SeqDom) (Q : PairSetting hG S) (hSL : S.L = R₀.L) (hSame : Q.P.SameNumbers P₀)
    (hϱ : Q.P.ϱ ≤ Q.layer.ϱb) (hM : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM) {l : ℕ} (hl1 : 1 ≤ l)
    (hl : l ≤ S.k) {Qc : Set (Tor (ellT S.L S.mT))} (hQc : IsScaleCube S (l - 1) Qc) :
    let Q0 := tildeIter S (gridSide S (S.L ^ S.mM) (l - 1)) 5 Qc
    let DQ := derivedSeq S hG Q.P Q.mc l hl Q.mc_le Q0
    let TQ := derivedReblock S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Q0
    let Xf := SeqDom.ef TQ ⁻¹' Q0
    SupportCollar TQ Xf ∧ 2 * TQ.L ≤ TQ.R * TQ.L ^ TQ.mM ∧ hS TQ = hS R₀ ∧ hS DQ = hS R₀ ∧ TQ.IsWide Q0 ∧
      2 ≤ TQ.mT ∧ DQ.L * Q.P.R₂ * DQ.L ^ Q.P.m₁ ≤ DQ.L ^ DQ.mM ∧ 27 ≤ DQ.R ∧
      Q.P.ϱ ≤ ((DQ.R * DQ.L ^ DQ.mM : ℕ) : ℝ) ∧ 10 * DQ.L ^ DQ.mM < DQ.L ^ DQ.mT ∧
      RetainedSupportWideCollar DQ Q.P.m₁ Q.P.R₂ Q0 ∧ (∀ i, l < i → DQ.Ω i = ∅) ∧
      ∀ (V : LBond TQ → Matˣ) (ε : ℝ), 0 ≤ ε → ε ≤ Q.P.aV1 → (∀ c, V c ∈ G.carrier) →
        SupportedRegularData TQ Xf V ε → RetainedSupportedMinimalOrbitAt hG TQ Xf V Q.P.aV0 (Q.P.B₃ * ε) := by
  intro Q0 DQ TQ Xf
  obtain ⟨-, -, hR₂, -, -, -, hOrb⟩ := hP₀
  obtain ⟨e_m₁, e_R₁, e_R₂, e_aV0, e_aV1, e_B₃, -⟩ := hSame
  have hR₂2 : 2 ≤ Q.P.R₂ := by rw [e_R₂]; have := R₀.three_le_L; nlinarith
  have hR₂5 : 5 ≤ Q.P.R₂ := by rw [e_R₂]; have := R₀.three_le_L; nlinarith
  obtain ⟨hMesh, hϱ27, hmc1, hmcM, hTor, hR₂TQ'⟩ := pairSetting_geometry Q hR₂2 hM hϱ
  obtain ⟨hcol, hRM, hempty⟩ := cube_seq_facts S Q hR₂2 hM hϱ hl1 hl hQc
  have hX := cube_isCubeUnion S (by omega : Q.mc ≤ S.mM) hQc 5
  have hWide : RetainedSupportWideCollar DQ Q.P.m₁ Q.P.R₂ Q0 :=
    minimal_support_collar S (m₁ := Q.P.m₁) (by omega : 1 ≤ S.mM - Q.mc + (l - 1)) (by have := S.mM_le; omega)
      hl Q.mc_le hX hMesh
  have hTh : hS TQ = hS R₀ := by change (S.L - 1) / 2 = (R₀.L - 1) / 2; rw [hSL]
  have hThD : hS DQ = hS R₀ := hTh
  have hWideT : TQ.IsWide Q0 := isWide_of_wideCollar DQ hWide hR₂5
  have hmT : 2 ≤ TQ.mT := by change 2 ≤ S.mT; have := S.mM_le; omega
  have hTorQ : 10 * TQ.L ^ TQ.mM < TQ.L ^ TQ.mT := by
    change 10 * S.L ^ Q.P.m₁ < S.L ^ S.mT
    exact lt_of_le_of_lt (Nat.mul_le_mul_left 10 (Nat.pow_le_pow_right S.Lpos Q.m₁_le)) hTor
  have hWideTQ : RetainedSupportWideCollar TQ P₀.m₁ P₀.R₂ Q0 := by rw [← e_m₁, ← e_R₂]; exact hWide
  refine ⟨hcol, hRM, hTh, hThD, hWideT, hmT, hMesh, le_rfl, hϱ27, hTor, hWide, hempty,
    fun V ε hε hεa hVmem hVreg => ?_⟩
  have h := hOrb TQ hSL (by rw [← e_m₁]; rfl) (by rw [← e_R₂]; exact hR₂TQ') hTorQ Q0 hWideTQ V ε hε
    (by rw [← e_aV1]; exact hεa) hVmem hVreg
  rw [← e_aV0, ← e_B₃] at h
  exact h

end RetainedSmallField
end CoreLean

end
