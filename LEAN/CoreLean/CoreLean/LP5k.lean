module

public import CoreLean.P3B13b
public import Mathlib.Tactic.Monotonicity.Lemmas
public import CoreLean.LocalUnitsUnits
public import Mathlib.Topology.Algebra.Star.Unitary

@[expose] public section

/-! # `lem:layer-pair`(v), LP5k: the facts of the setting

In the setting of `LayerPairItoVStatementT` (the sequence `𝖲_Y` reblocked to `M₁`, `T_Y`, and the support `Y`):
* `isWide_of_wideCollar`: the wide collar of `Y` makes `Y` wide (`S.IsWide`), since `R₂M₁a₁ ≥ 5a₁`;
* `setting_facts`: the collar, `2L ≤ RM₁`, `hS T_Y`, `T_Y.IsWide Y`, and the orbit clause of `P₀`
  (`DerivedConstants.Good`) on `T_Y` for every datum, in the numbers of the setting. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge MultiscaleAverages Logarithm BlockFormDirichlet BlockPaths WalkLocal
  LatticeKappa WalkFamilies

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Torus[" T "]" => Tor (ellT (SeqDom.L T) (SeqDom.mT T))

/-- The wide collar makes the support wide. -/
theorem isWide_of_wideCollar (S : SeqDom) {m R₂ : ℕ} {W : Set (Torus[S])} (h : RetainedSupportWideCollar S m R₂ W)
    (hR : 5 ≤ R₂) : S.IsWide W := by
  refine Or.inr fun z ⟨y, hy, hd⟩ => ?_
  by_contra hz
  have h1 := h z hz y hy
  have hsp := Lattices.sp_pos (k := S.k) S.Lpos 1
  have hLm : (1 : ℝ) ≤ (S.L : ℝ) ^ m := one_le_pow₀ (by exact_mod_cast S.Lpos)
  have hR5 : (5 : ℝ) ≤ R₂ := by exact_mod_cast hR
  have : 5 * sp S.L S.k 1 ≤ (R₂ : ℝ) * (S.L : ℝ) ^ m * sp S.L S.k 1 := by
    have : (5 : ℝ) ≤ (R₂ : ℝ) * (S.L : ℝ) ^ m := by nlinarith
    exact mul_le_mul_of_nonneg_right this hsp.le
  linarith

/-- **The facts of the setting** (see the module documentation). -/
theorem setting_facts (G : GaugeGroup N) (hG : G.LieInput) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L)
    (hP₀ : P₀.Good) (S : SeqDom) (n : ℕ) (Q : PairSetting hG S) (hSL : S.L = R₀.L) (hSame : Q.P.SameNumbers P₀)
    (hϱ : Q.P.ϱ ≤ Q.layer.ϱb) (hn : n < S.k) (h27 : 27 ≤ S.R) (hmc : Q.mc ≤ S.mM)
    (hM : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM) (Y Ys : Set (Tor (ellT S.L S.mT)))
    (hY : IsCubeUnion S (gridSide S (S.L ^ S.mM) n) Y) (hYs : LayerSupport S Y Ys) :
    let SY := localisedSeq S Q.P.m₁ Q.mc (n + 1) Y hn hmc h27
    let TY := retainedBaseReblock SY Q.P.m₁ Q.m₁_le (retained_base_cells (S := SY) Q.m₁_le)
    let Yf := SeqDom.ef TY ⁻¹' Ys
    SupportCollar TY Yf ∧ 2 * TY.L ≤ TY.R * TY.L ^ TY.mM ∧ hS TY = hS R₀ ∧ TY.IsWide Ys ∧ 2 ≤ S.mM ∧
      SY.L * Q.P.R₂ * SY.L ^ Q.P.m₁ ≤ SY.L ^ SY.mM ∧ 27 ≤ SY.R ∧ Q.P.ϱ ≤ ((SY.R * SY.L ^ SY.mM : ℕ) : ℝ) ∧
      10 * SY.L ^ SY.mM < SY.L ^ SY.mT ∧ RetainedSupportWideCollar SY Q.P.m₁ Q.P.R₂ Ys ∧
      ∀ (V : LBond TY → Matˣ) (ε : ℝ), 0 ≤ ε → ε ≤ Q.P.aV1 → (∀ c, V c ∈ G.carrier) →
        SupportedRegularData TY Yf V ε → RetainedSupportedMinimalOrbitAt hG TY Yf V Q.P.aV0 (Q.P.B₃ * ε) := by
  intro SY TY Yf
  obtain ⟨-, -, hR₂, -, -, -, hOrb⟩ := hP₀
  obtain ⟨e_m₁, e_R₁, e_R₂, e_aV0, e_aV1, e_B₃, -⟩ := hSame
  have hR₂2 : 2 ≤ Q.P.R₂ := by rw [e_R₂]; have := R₀.three_le_L; nlinarith
  have hR₂5 : 5 ≤ Q.P.R₂ := by rw [e_R₂]; have := R₀.three_le_L; nlinarith
  obtain ⟨hMesh, hϱ27', hmc1, hmcM, hTor, hR₂TY'⟩ := pairSetting_geometry Q hR₂2 hM hϱ
  have hmM2 : 2 ≤ S.mM := by omega
  have hWide : RetainedSupportWideCollar SY Q.P.m₁ Q.P.R₂ Ys :=
    LayerSupport.wideCollar hn hmc h27 hmcM hY hYs hMesh
  have hcol : SupportCollar TY Yf := supportCollar_of_wide SY Q.m₁_le _ hWide hR₂2
  have hRM : 2 * TY.L ≤ TY.R * TY.L ^ TY.mM :=
    reblock_two_L_le SY Q.m₁_le _ (by change 2 ≤ 27; norm_num) hmc1
  have hTh : hS TY = hS R₀ := by
    change (S.L - 1) / 2 = (R₀.L - 1) / 2
    rw [hSL]
  have hWideSY : SY.IsWide Ys := isWide_of_wideCollar SY hWide hR₂5
  have hWideT : TY.IsWide Ys := hWideSY
  have hR₂TY : P₀.R₂ ≤ TY.R := by rw [← e_R₂]; exact hR₂TY'
  have hTorTY : 10 * TY.L ^ TY.mM < TY.L ^ TY.mT := by
    change 10 * S.L ^ Q.P.m₁ < S.L ^ S.mT
    exact lt_of_le_of_lt (Nat.mul_le_mul_left 10 (Nat.pow_le_pow_right S.Lpos Q.m₁_le)) hTor
  have hWideTY : RetainedSupportWideCollar TY P₀.m₁ P₀.R₂ Ys := by
    rw [← e_m₁, ← e_R₂]; exact hWide
  refine ⟨hcol, hRM, hTh, hWideT, hmM2, hMesh, le_rfl, hϱ27', by change 10 * S.L ^ Q.mc < S.L ^ S.mT; exact hTor,
    hWide, fun V ε hε hεa hVmem hVreg => ?_⟩
  have h := hOrb TY hSL (by rw [← e_m₁]; rfl) hR₂TY hTorTY Ys hWideTY V ε hε (by rw [← e_aV1]; exact hεa) hVmem hVreg
  rw [← e_aV0, ← e_B₃] at h
  exact h

end CoreLean.RetainedSmallField

end
