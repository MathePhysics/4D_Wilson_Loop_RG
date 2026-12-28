module

public import CoreLean.LayerSupport
public import CoreLean.P3B5

@[expose] public section

/-! # `lem:layer-pair`(i), P3B6: the localised sequence carries the charts

The sequence `𝖲_Y` localised to a union `Y` of cubes of `π_n` (order `n + 1`, block size `M_c`, separation `27`): `Y` is a
union of cubes of `π^{M_c}_{n+1}` (`M ≥ LM_c`, the cubes of `π_n` subdivided, `isCubeUnion_refine`), so it has the wide
collar (`localised_support_collar`, `LR₂M₁ ≤ M_c`); the reblocked sequence has the collar `SupportCollar` (`R₂M₁ ≥ 2`)
and `2L ≤ RM` (`RM = 27M_c`); and `10M_c < L^{m_𝕋}` follows from `10M < L^{m_𝕋}`.
* `cubeUnion_localised`, `localised_wideCollar`, `supportCollar_of_wide`, `reblock_two_L_le`. -/

open Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages RetainedGauge RetainedVariational WalkLocal
  RetainedSmallField Set

variable {N : ℕ} [NeZero N]

/-- A union of cubes of `π_n` is a union of cubes of `π^{M_c}_{n+1}` for `L^{m_c + 1} ≤ L^{m_M}`. -/
theorem cubeUnion_localised (S : SeqDom) {n mc : ℕ} (hnk : n < S.k) (hmc : mc + 1 ≤ S.mM)
    {Y : Set (Tor (ellT S.L S.mT))} (hY : IsCubeUnion S (gridSide S (S.L ^ S.mM) n) Y) :
    IsCubeUnion S (gridSide S (S.L ^ mc) (n + 1)) Y := by
  have hL := S.Lpos
  obtain ⟨H, hH⟩ := Odd.pow (n := S.mM - (mc + 1)) S.L_odd
  have hs : 0 < gridSide S (S.L ^ mc) (n + 1) := by
    simp only [gridSide, sp]; have := eta_pos (k := S.k) S.Lpos; positivity
  have hM : 0 < 2 * S.L ^ (S.mT + S.k - (mc + (n + 1))) := by positivity
  refine isCubeUnion_refine S hs hM ?_ (H := H) ?_ hY
  · have hle : mc + (n + 1) ≤ S.mT + S.k := by have := S.mM_le; omega
    rw [ellT_eq_N (k := S.k) (m := S.mT) S.Lpos (SequenceAverages.N0_eq S), SequenceAverages.N0_eq S]
    simp only [gridSide, sp]
    have e : S.mT + S.k = (S.mT + S.k - (mc + (n + 1))) + mc + (n + 1) := by omega
    push_cast
    conv_lhs => rw [e]
    rw [pow_add, pow_add]
    ring
  · simp only [gridSide, sp]
    have e : S.mM + n = (S.mM - (mc + 1)) + mc + (n + 1) := by omega
    have hH' : ((S.L ^ (S.mM - (mc + 1)) : ℕ) : ℝ) = ((2 * H + 1 : ℕ) : ℝ) := by exact_mod_cast hH
    rw [← hH']
    push_cast
    rw [show (S.L : ℝ) ^ S.mM = (S.L : ℝ) ^ (S.mM - (mc + 1)) * (S.L : ℝ) ^ mc * S.L by
      rw [← pow_add, ← pow_succ]; congr 1; omega]
    ring

/-- **The wide collar of the localised sequence.** -/
theorem localised_wideCollar (S : SeqDom) {n m₁ mc R₂ : ℕ} (hnk : n < S.k) (hmc : mc ≤ S.mM) (h27 : 27 ≤ S.R)
    (hmc1 : mc + 1 ≤ S.mM) {Y : Set (Tor (ellT S.L S.mT))} (hY : IsCubeUnion S (gridSide S (S.L ^ S.mM) n) Y)
    (hMc : S.L * R₂ * S.L ^ m₁ ≤ S.L ^ mc) :
    RetainedSupportWideCollar (localisedSeq S m₁ mc (n + 1) Y hnk hmc h27) m₁ R₂ Y :=
  localised_support_collar S (by omega) (by have := S.mM_le; omega) hnk hmc h27
    (cubeUnion_localised S hnk hmc1 hY) hMc

/-- **The wide collar of a support of the localised sequence.** -/
theorem LayerSupport.wideCollar {S : SeqDom} {n m₁ mc R₂ : ℕ} (hnk : n < S.k) (hmc : mc ≤ S.mM) (h27 : 27 ≤ S.R)
    (hmc1 : mc + 1 ≤ S.mM) {Y Ys : Set (Tor (ellT S.L S.mT))}
    (hY : IsCubeUnion S (gridSide S (S.L ^ S.mM) n) Y) (hYs : LayerSupport S Y Ys)
    (hMc : S.L * R₂ * S.L ^ m₁ ≤ S.L ^ mc) :
    RetainedSupportWideCollar (localisedSeq S m₁ mc (n + 1) Y hnk hmc h27) m₁ R₂ Ys := by
  intro x hx y hy
  by_cases hxY : x ∈ Y
  · by_contra hle
    have hy1 : y ∈ S.Ω 1 := by
      change y ∈ localisedDomain S m₁ mc (n + 1) Y 1 at hy
      unfold localisedDomain at hy
      rw [if_neg one_ne_zero, if_pos (by omega)] at hy
      obtain ⟨c, hc, hyc⟩ := mem_iUnion₂.1 hy
      exact hc.1.2 hyc
    refine hx (hYs.2 x hxY y hy1 ((not_lt.1 hle).trans ?_))
    refine mul_le_mul_of_nonneg_right ?_ (Lattices.sp_pos (k := S.k) S.Lpos 1).le
    have h1 : R₂ * S.L ^ m₁ ≤ S.L ^ S.mM :=
      calc R₂ * S.L ^ m₁ ≤ S.L * (R₂ * S.L ^ m₁) := Nat.le_mul_of_pos_left _ S.Lpos
        _ = S.L * R₂ * S.L ^ m₁ := (mul_assoc _ _ _).symm
        _ ≤ S.L ^ mc := hMc
        _ ≤ S.L ^ S.mM := Nat.pow_le_pow_right S.Lpos hmc
    exact_mod_cast h1
  · exact localised_wideCollar S hnk hmc h27 hmc1 hY hMc x hxY y hy

/-- **The collar of the reblocked sequence** from the wide collar. -/
theorem supportCollar_of_wide (Q : SeqDom) {m R₂ : ℕ} (hm : m ≤ Q.mM) (hC : RetainedBaseCells Q m)
    {Y : Set (Tor (ellT Q.L Q.mT))} (hW : RetainedSupportWideCollar Q m R₂ Y) (hR₂ : 2 ≤ R₂) :
    SupportCollar (retainedBaseReblock Q m hm hC) (SeqDom.ef (retainedBaseReblock Q m hm hC) ⁻¹' Y) := by
  intro x y hy hd
  by_contra hx
  have h1 := hW _ hx y hy
  have hL1 : (1 : ℝ) ≤ (Q.L : ℝ) ^ m := one_le_pow₀ (by exact_mod_cast Q.Lpos)
  have hsp : 0 < sp Q.L Q.k 1 := Lattices.sp_pos Q.Lpos _
  have hR : (2 : ℝ) ≤ R₂ := by exact_mod_cast hR₂
  have : (2 : ℝ) * sp Q.L Q.k 1 ≤ (R₂ : ℝ) * (Q.L : ℝ) ^ m * sp Q.L Q.k 1 := by
    have : (2 : ℝ) ≤ (R₂ : ℝ) * (Q.L : ℝ) ^ m := by nlinarith
    nlinarith
  have hd' : dist (SeqDom.ef (retainedBaseReblock Q m hm hC) x) y ≤ 2 * sp Q.L Q.k 1 := hd
  exact lt_irrefl _ ((h1.trans_le hd').trans_le this)

/-- `2L ≤ RM` for the reblocked sequence (`RM` is that of the sequence), for `m_M ≥ 1` and `R ≥ 2`. -/
theorem reblock_two_L_le (Q : SeqDom) {m : ℕ} (hm : m ≤ Q.mM) (hC : RetainedBaseCells Q m) (hR : 2 ≤ Q.R)
    (hmM : 1 ≤ Q.mM) :
    2 * (retainedBaseReblock Q m hm hC).L ≤
      (retainedBaseReblock Q m hm hC).R * (retainedBaseReblock Q m hm hC).L ^ (retainedBaseReblock Q m hm hC).mM := by
  rw [retainedBaseReblock_R_mul_pow_mM]
  have h1 : Q.L ≤ Q.L ^ Q.mM := by
    calc Q.L = Q.L ^ 1 := (pow_one _).symm
      _ ≤ Q.L ^ Q.mM := Nat.pow_le_pow_right Q.Lpos hmM
  show 2 * Q.L ≤ Q.R * Q.L ^ Q.mM
  nlinarith

end CoreLean.WalkFamilies

end
