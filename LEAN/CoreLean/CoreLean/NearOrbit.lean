module

public import CoreLean.NearConj
public import CoreLean.NearSum
public import CoreLean.LP4q
public import CoreLean.LP5k

@[expose] public section

/-! # `prop:near-pairs`, NP17: `thm:minimiser`(ii) on `□₀` for the minimal sequence of the order `j`

Proof of `prop:near-pairs`, "The plaquettes and the current at `τ = 1`": "By Theorem `thm:minimiser`(ii) on `□₀`,
`W_j(B(0)) = (𝐔₀^{w_cg})^{g_j}` with the axial normalisation `g_j`". The uniqueness part of the theorem on the support
`□₀` for the minimal sequence of the order `j`, reblocked to `M₁` (`T_j`), is the orbit clause of `DerivedConstants.Good`
(`RetainedSupportedMinimalOrbitAt`) for data in `G` which are regular with a constant `ε ⩽ a^v₁`: `near_orbit`, as
`cube_setting_facts` for the order `n + 1`; the wide collar of `□₀` does not depend on the order
(`minimal_support_collar`).
The other setting facts of `T_j` (those of `cube_setting_facts`): `near_setting_facts`.
* `near_orbit`, `near_setting_facts`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete RetainedVariational
  StepCubes WalkLocal

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **`thm:minimiser`(ii) on `□₀` for `T_j`**: the orbit clause of `DerivedConstants.Good`. -/
theorem near_orbit {hG : G.LieInput} (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good)
    (S : SeqDom) (Q : PairSetting hG S) (hSL : S.L = R₀.L) (hSame : Q.P.SameNumbers P₀)
    (hϱ : Q.P.ϱ ≤ Q.layer.ϱb) (hM : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM) {n : ℕ} (hn : n + 1 ≤ S.k)
    (k : Fin 4 → Fin (stepQ S n)) {j : ℕ} (hj : j ≤ S.k) :
    ∀ (V : LBond (nearT S Q n k j hj) → Matˣ) (ε : ℝ), 0 ≤ ε → ε ≤ Q.P.aV1 → (∀ c, V c ∈ G.carrier) →
      SupportedRegularData (nearT S Q n k j hj) (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k) V ε →
      RetainedSupportedMinimalOrbitAt hG (nearT S Q n k j hj) (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k) V
        Q.P.aV0 (Q.P.B₃ * ε) := by
  intro V ε hε hεa hVmem hVreg
  obtain ⟨-, -, hR₂, -, -, -, hOrb⟩ := hP₀
  obtain ⟨e_m₁, e_R₁, e_R₂, e_aV0, e_aV1, e_B₃, -⟩ := hSame
  have hR₂2 : 2 ≤ Q.P.R₂ := by rw [e_R₂]; have := R₀.three_le_L; nlinarith
  obtain ⟨hMesh, -, hmc1, hmcM, hTor, hR₂TQ'⟩ := pairSetting_geometry Q hR₂2 hM hϱ
  have hmcM' : Q.mc ≤ S.mM := by omega
  have hX := cube_isCubeUnion S hmcM' (l := n + 1) (isScaleCube_stepCube S n k) 5
  have hj1 : 1 ≤ S.mM - Q.mc + (n + 1 - 1) := by omega
  have hjk : Q.mc + (S.mM - Q.mc + (n + 1 - 1)) ≤ S.mT + S.k := by have := S.mM_le; omega
  have hWide := minimal_support_collar S (m₁ := Q.P.m₁) hj1 hjk hj Q.mc_le hX hMesh
  have hWideTQ : RetainedSupportWideCollar (nearT S Q n k j hj) P₀.m₁ P₀.R₂ (cube0 S n k) := by
    rw [← e_m₁, ← e_R₂]; exact hWide
  have hTorQ : 10 * (nearT S Q n k j hj).L ^ (nearT S Q n k j hj).mM <
      (nearT S Q n k j hj).L ^ (nearT S Q n k j hj).mT := by
    change 10 * S.L ^ Q.P.m₁ < S.L ^ S.mT
    exact lt_of_le_of_lt (Nat.mul_le_mul_left 10 (Nat.pow_le_pow_right S.Lpos Q.m₁_le)) hTor
  have h := hOrb (nearT S Q n k j hj) hSL (by rw [← e_m₁]; rfl) (by rw [← e_R₂]; exact hR₂TQ') hTorQ
    (cube0 S n k) hWideTQ V ε hε (by rw [← e_aV1]; exact hεa) hVmem hVreg
  rw [← e_aV0, ← e_B₃] at h
  exact h

/-- **The setting facts of `T_j`** (those of `cube_setting_facts`, for the minimal sequence of `□₀` of the order `j`). -/
theorem near_setting_facts {hG : G.LieInput} (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good)
    (S : SeqDom) (Q : PairSetting hG S) (hSL : S.L = R₀.L) (hSame : Q.P.SameNumbers P₀)
    (hϱ : Q.P.ϱ ≤ Q.layer.ϱb) (hM : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM) {n : ℕ} (hn : n + 1 ≤ S.k)
    (k : Fin 4 → Fin (stepQ S n)) {j : ℕ} (hj : j ≤ S.k) :
    SupportCollar (nearT S Q n k j hj) (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k) ∧
      2 * (nearT S Q n k j hj).L ≤ (nearT S Q n k j hj).R * (nearT S Q n k j hj).L ^ (nearT S Q n k j hj).mM ∧
      hS (nearT S Q n k j hj) = hS R₀ ∧
      hS (derivedSeq S hG Q.P Q.mc j hj Q.mc_le (cube0 S n k)) = hS R₀ ∧
      (nearT S Q n k j hj).IsWide (cube0 S n k) ∧ 2 ≤ (nearT S Q n k j hj).mT ∧
      (derivedSeq S hG Q.P Q.mc j hj Q.mc_le (cube0 S n k)).L * Q.P.R₂ *
          (derivedSeq S hG Q.P Q.mc j hj Q.mc_le (cube0 S n k)).L ^ Q.P.m₁ ≤
        (derivedSeq S hG Q.P Q.mc j hj Q.mc_le (cube0 S n k)).L ^
          (derivedSeq S hG Q.P Q.mc j hj Q.mc_le (cube0 S n k)).mM ∧
      27 ≤ (derivedSeq S hG Q.P Q.mc j hj Q.mc_le (cube0 S n k)).R ∧
      Q.P.ϱ ≤ (((derivedSeq S hG Q.P Q.mc j hj Q.mc_le (cube0 S n k)).R *
          (derivedSeq S hG Q.P Q.mc j hj Q.mc_le (cube0 S n k)).L ^
            (derivedSeq S hG Q.P Q.mc j hj Q.mc_le (cube0 S n k)).mM : ℕ) : ℝ) ∧
      10 * (derivedSeq S hG Q.P Q.mc j hj Q.mc_le (cube0 S n k)).L ^
          (derivedSeq S hG Q.P Q.mc j hj Q.mc_le (cube0 S n k)).mM <
        (derivedSeq S hG Q.P Q.mc j hj Q.mc_le (cube0 S n k)).L ^
          (derivedSeq S hG Q.P Q.mc j hj Q.mc_le (cube0 S n k)).mT ∧
      RetainedSupportWideCollar (derivedSeq S hG Q.P Q.mc j hj Q.mc_le (cube0 S n k)) Q.P.m₁ Q.P.R₂ (cube0 S n k) ∧
      (∀ i, j < i → (derivedSeq S hG Q.P Q.mc j hj Q.mc_le (cube0 S n k)).Ω i = ∅) := by
  obtain ⟨-, -, hR₂, -, -, -, -⟩ := hP₀
  obtain ⟨-, -, e_R₂, -⟩ := hSame
  have hR₂2 : 2 ≤ Q.P.R₂ := by rw [e_R₂]; have := R₀.three_le_L; nlinarith
  have hR₂5 : 5 ≤ Q.P.R₂ := by rw [e_R₂]; have := R₀.three_le_L; nlinarith
  obtain ⟨hMesh, hϱ27, hmc1, hmcM, hTor, -⟩ := pairSetting_geometry Q hR₂2 hM hϱ
  obtain ⟨hcol, hRM, hempty⟩ := near_seq_facts S Q hR₂2 hM hϱ hn k hj
  have hmcM' : Q.mc ≤ S.mM := by omega
  have hX := cube_isCubeUnion S hmcM' (l := n + 1) (isScaleCube_stepCube S n k) 5
  have hj1 : 1 ≤ S.mM - Q.mc + (n + 1 - 1) := by omega
  have hjk : Q.mc + (S.mM - Q.mc + (n + 1 - 1)) ≤ S.mT + S.k := by have := S.mM_le; omega
  have hWide := minimal_support_collar S (m₁ := Q.P.m₁) hj1 hjk hj Q.mc_le hX hMesh
  have hTh : hS (nearT S Q n k j hj) = hS R₀ := by change (S.L - 1) / 2 = (R₀.L - 1) / 2; rw [hSL]
  exact ⟨hcol, hRM, hTh, hTh, isWide_of_wideCollar _ hWide hR₂5, by change 2 ≤ S.mT; have := S.mM_le; omega,
    hMesh, le_rfl, hϱ27, hTor, hWide, hempty⟩

end RetainedSmallField
end CoreLean

end
