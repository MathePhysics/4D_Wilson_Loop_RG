module

public import CoreLean.P3B12
public import CoreLean.P3S1
public import CoreLean.LAConsMapK3
public import CoreLean.LACubeH
public import CoreLean.LAGeom3

@[expose] public section

/-! # The forms `𝔥` of corresponding cubes of the step, with the hypotheses discharged

BALABAN_CORE.tex, proof of `prop:localised-action`(ii), the fourth term: for a good cube `□` of the step `𝒢_n` with
`□̂₀ ⊂ Y` (`deep_of_F3`) and its image cube `□'` (`imgIdx`), cube charts with the pair settings `Q` and its transport,
and pairs `q`, `q'` whose configurations correspond at the sites of `X̂`, the forms `𝔥` of the charts correspond:
`𝔥'(q')(τx) = 𝔥(q)(x)` (`cubeStep_h`). The geometric hypotheses of `cubeH_mapN` are those of `LAGeom1`–`3`; the
sizes are discharged here from the torus condition `10M < L^{m_𝕋}`, `80L^{m_w+1} ≤ M` and the conditions on `M_c`:
* `one_le_mM`, `one_le_mc` (`L R₂ M₁ ≤ M_c`, `R₂ ≥ 1` from the good constants, `one_le_R₂`);
* `cube_hsm`, `cube_hrad`, `cube_hRs`, `cube_hNbig`, `cube_hRM`, `cube_hLL`, `cube_hK` (the sizes of `cubeH_map`);
* the divisibility of the vector of `τ` at the order of the charts from that at `M a_n` (`cube_hvd`). -/

open Set
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies SequenceAverages RetainedSmallField SequenceIndex LatticePaths StepCubes RetainedUnit
  MultiscaleAverages

namespace WGrid

variable {G : WGrid} {N : ℕ} [NeZero N] {Gg : GaugeGroup N} {hG : Gg.LieInput}

/-- `m_M ≥ 1`, from `80L^{m_w+1} ≤ L^{m_M}`. -/
lemma one_le_mM : 1 ≤ G.S.mM := by
  by_contra h
  have h0 : G.S.mM = 0 := by omega
  have hMw := G.hMw
  rw [h0, pow_zero] at hMw
  have := Nat.one_le_pow (G.mw + 1) G.S.L G.S.Lpos
  omega

/-- `L^{n+1} ≤ P = L^{m_M+n}`. -/
lemma pow_succ_le_P : G.S.L ^ (G.n + 1) ≤ G.S.L ^ (G.S.mM + G.n) :=
  Nat.pow_le_pow_right (by have := G.S.three_le_L; omega) (by have := one_le_mM (G := G); omega)

/-- **`R₂ ≥ 1`** for constants with the numbers of good constants (`L(20 + 5R₁) + 6 ≤ R₂`, `DerivedConstants.Good`). -/
lemma one_le_R₂ {L₀ : ℕ} (Q : PairSetting hG G.S) (P₀ : DerivedConstants hG L₀) (hP₀ : P₀.Good)
    (hSame : Q.P.SameNumbers P₀) : 1 ≤ Q.P.R₂ := by
  rw [hSame.2.2.1]
  have := hP₀.2.2.1
  omega

/-- `m_c ≥ 1`, from `L R₂ M₁ ≤ M_c` (`eq:layer-condition`) and `R₂ ≥ 1`. -/
lemma one_le_mc (Q : PairSetting hG G.S) (hR₂ : 1 ≤ Q.P.R₂) : 1 ≤ Q.mc := by
  have hcond := Q.isMc.1.1
  rw [Q.layer_R₂, Q.layer_M₁] at hcond
  have hL1 : (1 : ℝ) ≤ G.S.L := by exact_mod_cast G.S.Lpos
  have hR : (1 : ℝ) ≤ Q.P.R₂ := by exact_mod_cast hR₂
  have hm : (1 : ℝ) ≤ (G.S.L : ℝ) ^ Q.P.m₁ := one_le_pow₀ hL1
  have h1 : (G.S.L : ℝ) * 1 * 1 ≤ (G.S.L : ℝ) * Q.P.R₂ * (G.S.L : ℝ) ^ Q.P.m₁ :=
    mul_le_mul (mul_le_mul_of_nonneg_left hR (by positivity)) hm zero_le_one (by positivity)
  have h2 : ((G.S.L ^ 1 : ℕ) : ℝ) ≤ ((G.S.L ^ Q.mc : ℕ) : ℝ) := by
    push_cast; linarith only [h1, hcond]
  have h3 : G.S.L ^ 1 ≤ G.S.L ^ Q.mc := by exact_mod_cast h2
  exact (Nat.pow_le_pow_iff_right (by have := G.S.three_le_L; omega)).1 h3

section Sizes

variable (h10 : 10 * G.S.L ^ G.S.mM < G.S.L ^ G.S.mT) (h10' : 10 * G.S'.L ^ G.S'.mM < G.S'.L ^ G.S'.mT)
  (hmM : G.S'.mM = G.S.mM)

include h10 in
/-- **`2L^{n+1} < N₀`.** -/
lemma cube_hsm : 2 * G.S.L ^ (G.n + 1) < SequenceAverages.N0 G.T := by
  have := sixtyP_lt h10; have := pow_succ_le_P (G := G); omega

include h10' hmM in
/-- The same in the second setting. -/
lemma cube_hsm' : 2 * G.S.L ^ (G.n + 1) < SequenceAverages.N0 G.T' := by
  have := sixtyP_lt' hmM h10'; have := pow_succ_le_P (G := G); omega

include h10 h10' hmM in
/-- **The radii of the levels fit**: `2(radL_j(0) + 1) < N₀` in both settings, `j ≤ n + 1`. -/
lemma cube_hrad (h' : ℕ) (hh' : h' = SequenceAverages.hS G.T) :
    ∀ j ≤ G.n + 1, 2 * (radL h' j 0 + 1) < SequenceAverages.N0 G.T ∧
      2 * (radL h' j 0 + 1) < SequenceAverages.N0 G.T' := by
  intro j hj
  subst hh'
  have h1 : radL (SequenceAverages.hS G.T) j 0 ≤ cubeR (SequenceAverages.hS G.T) G.n := by
    exact_mod_cast cubeR_rad (G := G) j hj
  have h2 := cubeR_le_P (G := G)
  have h3 := sixtyP_lt h10
  have h4 := sixtyP_lt' hmM h10'
  have hP1 : 1 ≤ G.S.L ^ (G.S.mM + G.n) := Nat.one_le_pow _ _ G.S.Lpos
  constructor <;> omega

/-- `L^{j−1}(4h' + 2) ≤ 2L^{n+1}` for `j ≤ n + 1`, `2h' + 1 = L`. -/
lemma bond_len_le {h' j : ℕ} (hh' : 2 * h' + 1 = G.S.L) (hj : j ≤ G.n + 1) :
    G.S.L ^ (j - 1) * (4 * h' + 1 + 1) ≤ 2 * G.S.L ^ (G.n + 1) := by
  have hL3 : 3 ≤ G.S.L := G.S.three_le_L
  have hj1 : G.S.L ^ (j - 1 + 1) ≤ G.S.L ^ (G.n + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have e : G.S.L ^ (j - 1) * (4 * h' + 1 + 1) = 2 * G.S.L ^ (j - 1 + 1) := by
    rw [pow_succ]
    have : 4 * h' + 1 + 1 = 2 * G.S.L := by omega
    rw [this]; ring
  omega

include h10 h10' hmM in
/-- **The bonds of the levels fit in the tori** (`hRs`, `hRs'`). -/
lemma cube_hRs {h' j : ℕ} (hh' : 2 * h' + 1 = G.S.L) (hj : j ≤ G.n + 1) :
    2 * (G.S.L ^ (j - 1) * (4 * h' + 1 + 1)) < SequenceAverages.N0 G.T ∧
      2 * (G.S.L ^ (j - 1) * (4 * h' + 1 + 1)) < SequenceAverages.N0 G.T' := by
  have h1 := bond_len_le (G := G) hh' hj
  have h2 := pow_succ_le_P (G := G)
  have h3 := sixtyP_lt h10
  have h4 := sixtyP_lt' hmM h10'
  constructor <;> omega

include h10 in
/-- **The tori of the levels are large** (`hNbig`): `2(7h' + 2) < 2L^{m_𝕋 + (k − j)}`, `2h' + 1 = L`. -/
lemma cube_hNbig {h' : ℕ} (hh' : 2 * h' + 1 = G.S.L) (k j : ℕ) :
    2 * ((7 * h' + 2 : ℕ) : ℤ) < (nn h' G.S.mT k j : ℤ) := by
  have hL3 : 3 ≤ G.S.L := G.S.three_le_L
  have hmM1 := one_le_mM (G := G)
  have h1 : G.S.L ≤ G.S.L ^ G.S.mM := by
    have := Nat.pow_le_pow_right (show 1 ≤ G.S.L by omega) hmM1; rwa [pow_one] at this
  have h2 : G.S.L ^ G.S.mT ≤ G.S.L ^ (G.S.mT + (k - j)) := Nat.pow_le_pow_right (by omega) (by omega)
  have hnn : nn h' G.S.mT k j = 2 * G.S.L ^ (G.S.mT + (k - j)) := by unfold nn; rw [hh']
  have key : 2 * (7 * h' + 2) < nn h' G.S.mT k j := by rw [hnn]; omega
  exact_mod_cast key

include h10' hmM in
/-- The same in the second setting. -/
lemma cube_hNbig' {h' h'' : ℕ} (hh' : 2 * h' + 1 = G.S.L) (hh'' : 2 * h'' + 1 = G.S.L) (k j : ℕ) :
    2 * ((7 * h' + 2 : ℕ) : ℤ) < (nn h'' G.S'.mT k j : ℤ) := by
  have hL3 : 3 ≤ G.S.L := G.S.three_le_L
  have hmM1 := one_le_mM (G := G)
  have h10'' : 10 * G.S.L ^ G.S.mM < G.S.L ^ G.S'.mT := by
    rw [show G.S'.L = G.S.L from G.hL, hmM] at h10'; exact h10'
  have h1 : G.S.L ≤ G.S.L ^ G.S.mM := by
    have := Nat.pow_le_pow_right (show 1 ≤ G.S.L by omega) hmM1; rwa [pow_one] at this
  have h2 : G.S.L ^ G.S'.mT ≤ G.S.L ^ (G.S'.mT + (k - j)) := Nat.pow_le_pow_right (by omega) (by omega)
  have hnn : nn h'' G.S'.mT k j = 2 * G.S.L ^ (G.S'.mT + (k - j)) := by unfold nn; rw [hh'']
  have key : 2 * (7 * h' + 2) < nn h'' G.S'.mT k j := by rw [hnn]; omega
  exact_mod_cast key

include hmM in
/-- `L'^{m_M'+n} = L^{m_M+n}`. -/
lemma cube_hLL : G.S'.L ^ (G.S'.mM + G.n) = G.S.L ^ (G.S.mM + G.n) := by rw [G.hL, hmM]

include h10 in
/-- **`2K < N₀`** for `K = 12P`. -/
lemma cube_hK : 2 * ((12 * G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) < (SequenceAverages.N0 G.T : ℤ) := by
  have := sixtyP_lt h10
  have h : 2 * (12 * G.S.L ^ (G.S.mM + G.n)) < SequenceAverages.N0 G.T := by omega
  exact_mod_cast h

include h10' hmM in
/-- The same in the second setting. -/
lemma cube_hK' : 2 * ((12 * G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) < (SequenceAverages.N0 G.T' : ℤ) := by
  have := sixtyP_lt' hmM h10'
  have h : 2 * (12 * G.S.L ^ (G.S.mM + G.n)) < SequenceAverages.N0 G.T' := by omega
  exact_mod_cast h

end Sizes

/-- **`2L ≤ R L^{m_M}` for the reblocked minimal sequence of `□₀`**: `R L^{m_M} = 27L^{m_c}` and `m_c ≥ 1`. -/
lemma cube_hRM (Q : PairSetting hG G.S) (hR₂ : 1 ≤ Q.P.R₂) (k : Fin 4 → Fin (stepQ G.S G.n)) :
    2 * (cubeT G.S Q G.n G.hjk k).L ≤ (cubeT G.S Q G.n G.hjk k).R * (cubeT G.S Q G.n G.hjk k).L ^
      (cubeT G.S Q G.n G.hjk k).mM := by
  have hmc1 := one_le_mc Q hR₂
  have hm₁ := Q.m₁_le
  have hL3 : 3 ≤ G.S.L := G.S.three_le_L
  show 2 * G.S.L ≤ 27 * G.S.L ^ (Q.mc - Q.P.m₁) * G.S.L ^ Q.P.m₁
  have e : 27 * G.S.L ^ (Q.mc - Q.P.m₁) * G.S.L ^ Q.P.m₁ = 27 * G.S.L ^ Q.mc := by
    rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hm₁]
  rw [e]
  have := Nat.pow_le_pow_right (show 1 ≤ G.S.L by omega) hmc1
  rw [pow_one] at this
  omega

/-- **The divisibility of the vector of `τ` at the order of the charts**: `L^{m₁ + n' + 1} ∣ v` for
`n' = m_M + n − m₁ − 1`, from `L^{m_M + n} ∣ v`. -/
lemma cube_hvd (Q : PairSetting hG G.S)
    (hvd : G.τ.isId = false → ∀ μ, ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) ∣ G.τ.v μ) :
    G.τ.isId = false → ∀ μ, ((G.T.L ^ (Q.P.m₁ + (G.S.mM + G.n - Q.P.m₁ - 1) + 1) : ℕ) : ℤ) ∣ G.τ.v μ := by
  intro h μ
  have h2 := mc_add_two_le Q
  have h1 := Q.m₁_le
  rw [show Q.P.m₁ + (G.S.mM + G.n - Q.P.m₁ - 1) + 1 = G.S.mM + G.n by omega]
  exact hvd h μ

variable (hmM : G.S'.mM = G.S.mM)
  (hvd : G.τ.isId = false → ∀ μ, ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) ∣ G.τ.v μ)
  (hdN : G.S.L ^ (G.S.mM + G.n) ∣ SequenceAverages.N0 G.T)
  (hdN' : G.S.L ^ (G.S.mM + G.n) ∣ SequenceAverages.N0 G.T')
  (h10 : 10 * G.S.L ^ G.S.mM < G.S.L ^ G.S.mT) (h10' : 10 * G.S'.L ^ G.S'.mM < G.S'.L ^ G.S'.mT)

/-- `n + 1 ≤ k'`. -/
lemma hjk' : G.n + 1 ≤ G.S'.k := by have := G.hjk; rw [G.hk]; exact this

variable [G.DirFixed]

include hmM hvd hdN hdN' h10 h10' in
/-- **The forms `𝔥` of the charts of corresponding cubes of the step correspond** (see the module documentation). -/
theorem cubeStep_h (hGc : IsClosed Gg.mats) (hab : G.S.mM + G.n ≤ G.T.mT + G.T.k)
    {Y : Finset (Tor (ellT G.T.L G.T.mT))} (hR : YRegion G Y) (k : Fin 4 → Fin (stepQ G.S G.n))
    (hsub : hatCells G.S G.n G.mw G.hmw G.hC hab (cube0 G.S G.n k) ⊆ Y)
    (hkX : crd G.T 0 (kPt G.S G.n k) ∈ G.X)
    (Q : PairSetting hG G.S) (hmcS : Q.mc ≤ G.S'.mT) {L₀ : ℕ} (P₀ : DerivedConstants hG L₀) (hP₀ : P₀.Good)
    (hSame : Q.P.SameNumbers P₀)
    (c : CubeChart Q G.n G.hjk k)
    (c' : CubeChart (Q.transport G.S' G.hL hmM hmcS) G.n hjk' (imgIdx hmM hvd hdN hdN' k hkX))
    (q : PairOn (N := N) G.S (cube0 G.S G.n k))
    (q' : PairOn (N := N) G.S' (cube0 G.S' G.n (imgIdx hmM hvd hdN hdN' k hkX)))
    (hU : ∀ y ∈ G.X, ∀ ν, pairConfig G.S' q' ν (G.τ.map y) = pairConfig G.S q ν y)
    (hB : ‖CubeChart.B Q G.n G.hjk k q‖ < Q.P.C_d * cubeEps G.S Q)
    (hBl : ∀ d, CubeChart.B Q G.n G.hjk k q d ∈ Gg.lieC)
    {x : Site (SequenceAverages.N0 G.T)} (hx : x ∈ G.X) (μ : Fin 4) :
    c'.h q' μ (G.τ.map x) = c.h q μ x := by
  have hd := deep_of_F3 hab hR k hsub
  obtain ⟨hcX, hcorner⟩ := cubeCorner_map hmM hvd hdN hdN' h10 h10' k hd hkX
  obtain ⟨hW, hWW⟩ := cube0_map hmM hvd hdN hdN' h10 h10' k hd hkX
  obtain ⟨hΩ, hΩX⟩ := cube0_minimal hmM hvd hdN hdN' h10 h10' Q hmcS k hd hkX
  obtain ⟨hΩDX, hΩDD⟩ := cubeΩ_map hmM hvd hdN hdN' h10 h10' Q hmcS G.hjk hjk' k hd hkX
  have hmc2 := mc_add_two_le Q
  have hm₁ := Q.m₁_le
  have hM1 := one_le_mM (G := G)
  have hh : 2 * SequenceAverages.hS (minimalSeq G.T Q.P.m₁ Q.mc (cube0 G.S G.n k) (G.n + 1) G.hjk Q.mc_le) + 1 =
      G.S.L := (SequenceAverages.L_eq _).symm
  have hh'' : 2 * SequenceAverages.hS (minimalSeq G.T' Q.P.m₁ Q.mc (cube0 G.S' G.n (imgIdx hmM hvd hdN hdN' k hkX))
      (G.n + 1) hjk' hmcS) + 1 = G.S.L := by
    exact (SequenceAverages.L_eq _).symm.trans G.hL
  refine G.cubeH_mapN hGc Q G.hjk hjk' hmM hmcS c c' q q' hW hWW hΩ hΩX (by omega) _ (cube_hvd Q hvd)
    (by omega) (cube_hsm h10) (cube_hsm' h10' hmM) (cube_hrad h10 h10' hmM _ rfl) (cube_hRM Q (one_le_R₂ Q P₀ hP₀ hSame) k) hΩDX hΩDD
    (cubeΩ_sub Q G.hjk k) (cubeR (SequenceAverages.hS G.T) G.n) ?_ (fun y hy => cube0_box k hd y (cubeΩ_sub Q G.hjk k hy))
    (cubeR_N h10) (cubeR_N' hmM h10') cubeR_RR cubeR_rad (cubeR_b hh)
    (fun d => (cube_hRs h10 h10' hmM hh ((G.minSeq_scale_le G.hjk Q.mc_le (cube0 G.S G.n k) d).trans le_rfl)).1)
    (fun d => (cube_hRs h10 h10' hmM hh ((G.minSeq_scale_le G.hjk Q.mc_le (cube0 G.S G.n k) d).trans le_rfl)).2)
    (fun d j _ => cube_hNbig h10 hh _ j) (fun d j _ => cube_hNbig' h10' hmM hh hh'' _ j) hcX hcorner (cube_hLL hmM)
    (cube0_boxK h10 k hd) (cube_hK h10) (cube_hK' h10' hmM) (by omega) hU (cube0_hcube h10 k) hB hBl hx μ
  unfold cubeR
  have := Nat.one_le_pow (G.n + 2) (2 * SequenceAverages.hS G.T + 1) (by omega)
  omega

end WGrid
end GridMaps
end CoreLean
