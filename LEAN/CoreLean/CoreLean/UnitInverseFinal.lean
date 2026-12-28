module

public import CoreLean.UnitInverseFinB
public import CoreLean.UnitInverseWalksT
public import CoreLean.UnitInverseForm
public import CoreLean.RetainedUnitFormTrivialReblock
public import CoreLean.BlockInverseWalksFinal
public import CoreLean.RelativeAverageG

@[expose] public section

/-! # `lem:unit-inverse-walks` on the torus

BALABAN_CORE.tex, l. 10740–10770, with `Ω_D = 𝕋`: `UnitInverseWalksStatementT` (`unit_inverse_walks_T`).

The numbers are chosen before the operators, as the proof of the core chooses them (l. 9735): `γ_f = (120·2¹⁷L¹⁶)⁻¹`
(`uiwGf`), `γ_r` (`uiwGr`), `θ_U` (`uiwTh`), `t₀ = 64c₁(½, δ_U)√N N_𝒟C_U/γ_f + 2` (`uiwT0`),
`c'_Γ = min(1/256, min(c_cube, c_E, c_Γ)/(36t₀))` (`uiwCG`), and `M_st = max(r₁(¼, θ_U/8), r₁(½, θ_U/8))` (`uiwMst`);
their facts which do not involve the sequence are `uiw_numbers`. At a sequence of the statement, (i) at the pairs is
`uip_facts` (through `UIPairFacts`), (i) and (ii) are `uip_i_ii`, and (iv) is `uip_iv`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SFBounds BlockFormDirichlet WalkBridge PartitionUnity
  SequenceOperators CompressedInverse RetainedUnit ConcretePairing MultiscaleAverages RetainedGauge

variable {N : ℕ} [NeZero N]

/-- `δ ≤ c₁(½, δ/2)`: with `t = δ/4`, `4t⁵ ≤ 480 e^t ≤ L⁸e^{2t}`. -/
lemma delta_le_c1 (S : SeqDom) {δ : ℝ} (hδ : 0 < δ) : δ ≤ (S.toContSeq).c1 (1 / 2) (δ / 2) := by
  unfold Summation.ContSeq.c1
  set t : ℝ := 1 / 2 * (δ / 2) with ht
  have ht0 : 0 < t := by positivity
  have e : δ = 4 * t := by rw [ht]; ring
  have hL : (1 : ℝ) ≤ ((S.toContSeq).L : ℝ) ^ 8 := one_le_pow₀ (by exact_mod_cast (S.toContSeq).L_pos)
  have h5 := Real.pow_div_factorial_le_exp t ht0.le 5
  norm_num [Nat.factorial] at h5
  have he : Real.exp t ≤ Real.exp (2 * t) := Real.exp_le_exp.mpr (by linarith)
  have hX : Real.exp (2 * t) ≤ ((S.toContSeq).L : ℝ) ^ 8 * Real.exp (2 * t) := by
    have := mul_le_mul_of_nonneg_right hL (Real.exp_pos (2 * t)).le
    linarith
  rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity), e]
  have h6 : 4 * t * t ^ 4 = 4 * t ^ 5 := by ring
  rw [h6]
  have h7 : t ^ 5 ≤ 120 * Real.exp t := by linarith
  have h0 : 0 ≤ ((S.toContSeq).L : ℝ) ^ 8 * Real.exp (2 * t) := by positivity
  linarith

/-- The smallness product of `unit_inverse_par_walks` is at most that of the statement. -/
lemma aux_small {a a' b b' N2 N2' C C' A A' h h' l l' D X : ℝ} (ea : a = a') (eb : b = b') (eN : N2 = N2')
    (eC : C = C') (eh : h = h') (el : l = l') (hX : X = 1) (hA : A ≤ A') (ha : 0 ≤ a) (hb : 0 ≤ b) (hN : 0 ≤ N2)
    (hC : 0 ≤ C) (hh : 0 ≤ h) (hl : 0 ≤ l) (hD : 0 ≤ D)
    (H : a' * N2' * (8 * b' * N2' * C' * A' * h' * l' * D) ≤ 1 / 2) :
    a * N2 * (8 * b * X * N2 * C * A * h * l * D) ≤ 1 / 2 := by
  subst ea eb eN eC eh el hX
  calc a * N2 * (8 * b * 1 * N2 * C * A * h * l * D) = (a * N2 * (8 * b * N2 * C * h * l * D)) * A := by ring
    _ ≤ (a * N2 * (8 * b * N2 * C * h * l * D)) * A' := mul_le_mul_of_nonneg_left hA (by positivity)
    _ = a * N2 * (8 * b * N2 * C * A' * h * l * D) := by ring
    _ ≤ 1 / 2 := H

/-- `t·36c ≤ m` for `c ≤ m/(36t)`. -/
lemma aux_thr (t m c : ℝ) (ht : 0 < t) (hc : c ≤ m / (36 * t)) : t * (36 * c) ≤ m := by
  have h := mul_le_mul_of_nonneg_left hc (by positivity : (0 : ℝ) ≤ 36 * t)
  rw [mul_div_cancel₀ _ (by positivity)] at h
  linarith

/-- `8P/t ≤ γ/8` for `64P/γ + 2 ≤ t`. -/
lemma aux_t0 (P γ t : ℝ) (hP : 0 ≤ P) (hγ : 0 < γ) (ht : 64 * P / γ + 2 ≤ t) : 8 * P / t ≤ γ / 8 := by
  have ht0 : 0 < t := by
    have : 0 ≤ 64 * P / γ := by positivity
    linarith
  rw [div_le_iff₀ ht0]
  have h1 : 64 * P ≤ γ * (64 * P / γ) := by rw [mul_div_cancel₀ _ hγ.ne']
  have h2 : γ * (64 * P / γ + 2) ≤ γ * t := mul_le_mul_of_nonneg_left ht hγ.le
  nlinarith

/-- `γδ/(24κc) ≤ γδ/(6D·4c)` for `0 < D ≤ κ`. -/
lemma aux_theta (γ δ κ c D : ℝ) (hγ : 0 < γ) (hδ : 0 < δ) (hc : 0 < c) (hD : 0 < D) (hDκ : D ≤ κ) :
    γ * δ / (24 * κ * c) ≤ γ * δ / (6 * D * (4 * c)) := by
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  nlinarith

/-- `γ_f = (120·2¹⁷L¹⁶)⁻¹`. -/
def uiwGf (L : ℕ) : ℝ := ((120 : ℝ) * 2 ^ 17 * (L : ℝ) ^ 16)⁻¹

/-- `γ_r`. -/
def uiwGr (N : ℕ) (R₀ : SeqDom) (CU δU : ℝ) : ℝ :=
  max (4 * Real.sqrt N * countND (200 * R₀.L) * CU * (R₀.toContSeq).c1 (1 / 2) (2 * δU) + 1)
    (2 * (R₀.toContSeq).c1 (1 / 2) (δU / 2) * countN2 R₀.L (200 * R₀.L) * CU)

/-- `θ_U`. -/
def uiwTh (N : ℕ) (R₀ : SeqDom) (CU δU : ℝ) : ℝ :=
  min (δU / 4) (uiwGf R₀.L * δU / (24 * (Real.sqrt N * countND (200 * R₀.L) * CU + 2 * uiwGr N R₀ CU δU + 1) *
    (R₀.toContSeq).c1 (1 / 2) (δU / 2)))

/-- `t₀`. -/
def uiwT0 (N : ℕ) (R₀ : SeqDom) (CU δU : ℝ) : ℝ :=
  64 * (R₀.toContSeq).c1 (1 / 2) δU * Real.sqrt N * countND (200 * R₀.L) * CU / uiwGf R₀.L + 2

/-- `c'_Γ`. -/
def uiwCG (N : ℕ) (R₀ : SeqDom) (ccube cE cGam CU δU : ℝ) : ℝ :=
  min (1 / 256) (min ccube (min cE cGam) / (36 * uiwT0 N R₀ CU δU))

/-- `M_st`. -/
def uiwMst (N : ℕ) (R₀ : SeqDom) (CU δU : ℝ) : ℝ :=
  max ((R₀.toContSeq).r1 (1 / 4) (uiwTh N R₀ CU δU / 8)) ((R₀.toContSeq).r1 (1 / 2) (uiwTh N R₀ CU δU / 8))

/-- The facts about the numbers of `lem:unit-inverse-walks` which do not involve the sequence `S`. -/
lemma uiw_numbers (R₀ : SeqDom) {ccube cE cGam CU δU : ℝ} (hccube : 0 < ccube) (hcE : 0 < cE) (hcGam : 0 < cGam)
    (hCU : 0 ≤ CU) (hδU : 0 < δU) :
    0 < uiwGf R₀.L ∧ uiwGf R₀.L ≤ 1 ∧ 1 ≤ 2 * Real.sqrt N / uiwGf R₀.L ∧
    0 < uiwCG N R₀ ccube cE cGam CU δU ∧ uiwCG N R₀ ccube cE cGam CU δU ≤ 1 / 256 ∧
    uiwCG N R₀ ccube cE cGam CU δU ≤ 1 / 32 ∧ 1 < uiwT0 N R₀ CU δU ∧
    uiwT0 N R₀ CU δU * (36 * uiwCG N R₀ ccube cE cGam CU δU) ≤ min ccube (min cE cGam) ∧
    0 < uiwTh N R₀ CU δU ∧ uiwTh N R₀ CU δU ≤ δU / 4 ∧ uiwTh N R₀ CU δU ≤ 1 ∧
    uiwTh N R₀ CU δU / 8 ≤ δU / 2 ∧ uiwTh N R₀ CU δU / 8 ≤ δU ∧ uiwTh N R₀ CU δU / 8 ≤ 2 * δU ∧
    (∀ k : ℕ, k ≤ 3 → uiwTh N R₀ CU δU / 8 ≤ uiwTh N R₀ CU δU / 2 ^ k) ∧
    1 * Real.sqrt N * CU + (1 + Real.sqrt N) ≤ N * CU + (1 + Real.sqrt N) ∧
    (∀ x : ℝ, 0 ≤ x → x ≤ uiwGr N R₀ CU δU → uiwTh N R₀ CU δU ≤ min (δU / 4) (min (δU / 2)
      (uiwGf R₀.L * δU / (6 * ((x + Real.sqrt N * (countND (200 * R₀.L) * CU)) + (x + 1)) *
        (4 * (R₀.toContSeq).c1 (1 / 2) (δU / 2)))))) ∧
    4 * (R₀.toContSeq).c1 (1 / 2) δU * (Real.sqrt N * (2 * (countND (200 * R₀.L) * CU) / uiwT0 N R₀ CU δU)) ≤
      uiwGf R₀.L / 8 := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have hsqN : (1 : ℝ) ≤ Real.sqrt N := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt hN1
  have hγf0 : 0 < uiwGf R₀.L := by
    have : (0 : ℝ) < R₀.L := by exact_mod_cast R₀.Lpos
    unfold uiwGf
    positivity
  have hγf1 : uiwGf R₀.L ≤ 1 := by
    have : (1 : ℝ) ≤ (R₀.L : ℝ) ^ 16 := one_le_pow₀ (by exact_mod_cast R₀.Lpos)
    unfold uiwGf
    exact inv_le_one_of_one_le₀ (by nlinarith)
  have hND0 : (0 : ℝ) ≤ countND (200 * R₀.L) := by unfold countND; positivity
  have hc1h0 : 0 < (R₀.toContSeq).c1 (1 / 2) δU := c1_pos R₀ (by norm_num) hδU
  have hP0 : 0 ≤ (R₀.toContSeq).c1 (1 / 2) δU * Real.sqrt N * countND (200 * R₀.L) * CU := by positivity
  have ht₀1 : 2 ≤ uiwT0 N R₀ CU δU := by
    have : 0 ≤ 64 * (R₀.toContSeq).c1 (1 / 2) δU * Real.sqrt N * countND (200 * R₀.L) * CU / uiwGf R₀.L := by
      positivity
    unfold uiwT0
    linarith
  have hm30 : 0 < min ccube (min cE cGam) := lt_min hccube (lt_min hcE hcGam)
  have hcG'0 : 0 < uiwCG N R₀ ccube cE cGam CU δU := lt_min (by norm_num) (div_pos hm30 (by linarith))
  have hc256 : uiwCG N R₀ ccube cE cGam CU δU ≤ 1 / 256 := min_le_left _ _
  have hthr : uiwT0 N R₀ CU δU * (36 * uiwCG N R₀ ccube cE cGam CU δU) ≤ min ccube (min cE cGam) :=
    aux_thr _ _ _ (by linarith) (min_le_right _ _)
  have hc1q := c1_pos R₀ (α := 1 / 2) (δ := δU / 2) (by norm_num) (by positivity)
  have hc2 := c1_pos R₀ (α := 1 / 2) (δ := 2 * δU) (by norm_num) (by positivity)
  have hγr0 : 0 ≤ uiwGr N R₀ CU δU := le_max_of_le_left (by positivity)
  have hκ0 : 0 ≤ Real.sqrt N * countND (200 * R₀.L) * CU := by positivity
  have hκU0 : 0 < Real.sqrt N * countND (200 * R₀.L) * CU + 2 * uiwGr N R₀ CU δU + 1 := by linarith
  have hθU0 : 0 < uiwTh N R₀ CU δU :=
    lt_min (by positivity) (div_pos (by positivity) (mul_pos (mul_pos (by norm_num) hκU0) hc1q))
  have hθU4 : uiwTh N R₀ CU δU ≤ δU / 4 := min_le_left _ _
  have hθ2 : uiwTh N R₀ CU δU ≤ uiwGf R₀.L * δU / (24 * (Real.sqrt N * countND (200 * R₀.L) * CU +
      2 * uiwGr N R₀ CU δU + 1) * (R₀.toContSeq).c1 (1 / 2) (δU / 2)) := min_le_right _ _
  have hθ1 : uiwTh N R₀ CU δU ≤ 1 := by
    refine hθ2.trans ((div_le_one (mul_pos (mul_pos (by norm_num) hκU0) hc1q)).mpr ?_)
    have hd := delta_le_c1 R₀ hδU
    have h3 : uiwGf R₀.L * δU ≤ δU := by nlinarith
    have h4 : (R₀.toContSeq).c1 (1 / 2) (δU / 2) ≤ 24 * (Real.sqrt N * countND (200 * R₀.L) * CU +
        2 * uiwGr N R₀ CU δU + 1) * (R₀.toContSeq).c1 (1 / 2) (δU / 2) := by nlinarith
    linarith
  have hθx : ∀ x : ℝ, 0 ≤ x → x ≤ uiwGr N R₀ CU δU → uiwTh N R₀ CU δU ≤ min (δU / 4) (min (δU / 2)
      (uiwGf R₀.L * δU / (6 * ((x + Real.sqrt N * (countND (200 * R₀.L) * CU)) + (x + 1)) *
        (4 * (R₀.toContSeq).c1 (1 / 2) (δU / 2))))) := by
    intro x hx0 hxr
    refine le_min hθU4 (le_min (by linarith) ?_)
    have e : Real.sqrt N * (countND (200 * R₀.L) * CU) = Real.sqrt N * countND (200 * R₀.L) * CU := by ring
    have hDκ : (x + Real.sqrt N * (countND (200 * R₀.L) * CU)) + (x + 1) ≤
        Real.sqrt N * countND (200 * R₀.L) * CU + 2 * uiwGr N R₀ CU δU + 1 := by linarith
    exact hθ2.trans (aux_theta _ _ _ _ _ hγf0 hδU hc1q (by linarith) hDκ)
  have hCent1 : 1 ≤ 2 * Real.sqrt N / uiwGf R₀.L := by
    rw [le_div_iff₀ hγf0]
    linarith
  have hpow : ∀ k : ℕ, k ≤ 3 → uiwTh N R₀ CU δU / 8 ≤ uiwTh N R₀ CU δU / 2 ^ k := fun k hk => by
    have h8 : (2 : ℝ) ^ k ≤ 8 := by
      have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk
      norm_num at this
      exact this
    exact div_le_div_of_nonneg_left hθU0.le (by positivity) h8
  have hsN : Real.sqrt N ≤ N := by
    have h := Real.mul_self_sqrt (show (0 : ℝ) ≤ N by positivity)
    nlinarith
  have hA : 1 * Real.sqrt N * CU + (1 + Real.sqrt N) ≤ N * CU + (1 + Real.sqrt N) := by nlinarith
  have hsmT : 4 * (R₀.toContSeq).c1 (1 / 2) δU * (Real.sqrt N * (2 * (countND (200 * R₀.L) * CU) /
      uiwT0 N R₀ CU δU)) ≤ uiwGf R₀.L / 8 := by
    have e2 : 4 * (R₀.toContSeq).c1 (1 / 2) δU * (Real.sqrt N * (2 * (countND (200 * R₀.L) * CU) /
        uiwT0 N R₀ CU δU)) = 8 * ((R₀.toContSeq).c1 (1 / 2) δU * Real.sqrt N * countND (200 * R₀.L) * CU) /
          uiwT0 N R₀ CU δU := by ring
    rw [e2]
    exact aux_t0 _ _ _ hP0 hγf0 (le_of_eq (by unfold uiwT0; ring))
  exact ⟨hγf0, hγf1, hCent1, hcG'0, hc256, hc256.trans (by norm_num), by linarith, hthr, hθU0, hθU4, hθ1,
    by linarith, by linarith, by linarith, hpow, hA, hθx, hsmT⟩

open Classical in
/-- **`lem:unit-inverse-walks`** (BALABAN_CORE.tex, l. 10740–10770) on the torus. -/
theorem unit_inverse_walks_T {G : GaugeGroup N} (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) : UnitInverseWalksStatementT G hG := by
  intro R₀ hL28 β hβ hβ1 ccube hccube cE cGam CU δU aw hcE hcGam hCU hδU haw
  obtain ⟨r, hr0, hr4, hlogG⟩ := RelativeAverage.log_mem_lie G hGc
  obtain ⟨M₁a, R₁a, ϱa, hTriv⟩ := trivLandau_final hG hGc hconn R₀
  obtain ⟨M₁b, R₁b, ϱbb, hLow⟩ := gammaS_trivial_lower hG hGc hconn R₀
  obtain ⟨hγf0, hγf1, hCent1, hcG'0, hc256, hc32, ht₀', hthr, hθU0, hθU4, hθ1, hθ8a, hθ8b, hθ8c, hpow, hA, hθx,
    hsmT0⟩ := uiw_numbers (N := N) R₀ hccube hcE hcGam hCU hδU
  have hLr := Lr_pos (hS R₀)
  refine ⟨0, 0, max M₁a M₁b, max M₁a M₁b, max R₁a R₁b, uiwMst N R₀ CU δU, max ϱa ϱbb, r / (16 * Lr (hS R₀)),
    Cpu R₀.L * (R₀.L : ℝ) ^ 2, uiwCG N R₀ ccube cE cGam CU δU, div_pos hr0 (mul_pos (by norm_num) hLr), ?_, hcG'0,
    ?_⟩
  · have h3 := three_le_Cpu R₀.L
    have hL1 : (1 : ℝ) ≤ (R₀.L : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast R₀.Lpos)
    exact one_le_mul_of_one_le_of_one_le (by linarith only [h3]) hL1
  intro RX RW γf c1 ND γr κU θU CΓU CinvU AU rM hrM hrMmax S n hSL hn hR12 hM1 hR1 hϱ h10 hΩ2 hWide mw' hmw
    hC T hM hR e m' hme heM hWS hsep ΩD hD hWD Mw θΘU hsmE Sb hSb 𝔔 𝔔' E R goodσ KΓ Sq hbar I ω b K h𝔔 hK hind hrad
    hRK hπK hexpU hentK hlongK Iq F
  have hγf0' : 0 < γf := hγf0
  have hγf1' : γf ≤ 1 := hγf1
  have hCent1' : 1 ≤ 2 * Real.sqrt N / γf := hCent1
  have hθU0' : 0 < θU := hθU0
  have hθU4' : θU ≤ δU / 4 := hθU4
  have hθ1' : θU ≤ 1 := hθ1
  -- the basic facts
  obtain ⟨hTL, h10T, -, -, -, hmwM, -, hlevT, hRM21, hMstT⟩ := hWS
  have hTLr : (T.L : ℝ) = R₀.L := by exact_mod_cast hTL
  have hRM1 : T.L ≤ T.R * T.L ^ T.mM := L_le_RM hR
  have hL1 : (1 : ℝ) ≤ T.L := by exact_mod_cast T.Lpos
  have hMw1 : (1 : ℝ) ≤ (T.L : ℝ) ^ T.mM := one_le_pow₀ hL1
  have hRMe : ((T.R * T.L ^ T.mM : ℕ) : ℝ) = (T.R : ℝ) * (T.L : ℝ) ^ T.mM := by push_cast; ring
  have hMwRM : (T.L : ℝ) ^ T.mM ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) := by
    rw [hRMe]
    have hR1' : (1 : ℝ) ≤ T.R := by exact_mod_cast T.one_le_R
    have := mul_le_mul_of_nonneg_right hR1' (by positivity : (0 : ℝ) ≤ (T.L : ℝ) ^ T.mM)
    linarith only [this]
  have hL3 := S.three_le_L
  have hR4 : 4 ≤ S.R := by omega
  have hRW0 : RW ≠ 0 := by show 200 * R₀.L ≠ 0; omega
  have hRWX : RW ≠ RX := by show 200 * R₀.L ≠ 50 * R₀.L; omega
  have hKW : KΓ ≤ RW := Nat.sub_le _ _
  have hKW9 : KΓ ≤ RW + 9 := hKW.trans (Nat.le_add_right _ _)
  have h32 : 32 * T.L ≤ KΓ := by show 32 * T.L ≤ 200 * R₀.L - 20 * T.L; rw [hTL]; omega
  have hhS : hS S = hS R₀ := by show (S.L - 1) / 2 = (R₀.L - 1) / 2; rw [hSL]
  have hh : 1 ≤ hS S := by show 1 ≤ (S.L - 1) / 2; omega
  have hmT : 1 ≤ S.mT := by
    by_contra h0
    have e0 : S.mT = 0 := by omega
    rw [e0, pow_zero] at h10
    have := Nat.one_le_pow S.mM S.L (by omega)
    omega
  have hRM4 : 4 * S.L ≤ S.R * S.L ^ S.mM := by
    refine Nat.mul_le_mul hR4 (Nat.le_self_pow (fun h0 => ?_) _)
    have h1 : mw' ≤ S.mM := hmw
    have h2 : 12 ≤ S.L ^ mw' := hM
    rw [show mw' = 0 by omega, pow_zero] at h2
    omega
  have hLog : ∀ W : (Matrix (Fin N) (Fin N) ℂ)ˣ, W ∈ G.carrier → ‖(W : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ r →
      (1 / Complex.I : ℂ) • LogM (W : Matrix (Fin N) (Fin N) ℂ) ∈ G.lie := fun W hW hWr =>
    (hlogG W hW r hWr le_rfl).1
  have hrMG : rM ≤ r / (16 * Lr (hS S)) := by rw [hhS]; exact hrMmax
  have hmax6 : 6 * S.L * R₁a * M₁a ≤ S.R * S.L ^ S.mM ∧ 6 * S.L * R₁b * M₁b ≤ S.R * S.L ^ S.mM :=
    ⟨le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ (le_max_left _ _)) (le_max_left _ _)) hR1,
      le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ (le_max_right _ _)) (le_max_right _ _)) hR1⟩
  -- `M₁ ≤ L^{m_w}`, and the domain is the torus or a union of cubes of the walk grid
  have hM1w : max M₁a M₁b ≤ S.L ^ mw' :=
    (Nat.lt_pow_self (by omega : 1 < S.L)).le.trans (Nat.pow_le_pow_right S.Lpos hmwM)
  have hcells := cells_of_gridDirichlet T hM hR hD
  have hTriv' := hTriv S n hSL mw' hmw ((le_max_left _ _).trans hM1w) hmax6.1 ((le_max_left _ _).trans hϱ) h10 ΩD
    (isWide_oldSeq n hWD.out) hcells
  have hcomp := AverageHolo.carrier_le_complexified G hGc hconn
  -- the lower bound `γ_f` at the trivial pair
  have hlow : ∀ σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n, σ.Vref = RelativeAverage.oneC →
      σ.cset = Finset.univ.filter (· ∈ cO S n) → (∀ b ∈ bStarO S n, b ∈ σ.bStar) →
      ∀ μ : LBond (oldSeq S n) → Matrix (Fin N) (Fin N) ℂ, (∀ c, μ c ∈ G.lie) →
        γf * ∑ b ∈ Finset.univ.filter (· ∈ bStarO S n), hs2 (formOfDataL S n Sb μ b.1 b.2) ≤
          (wpair (fun _ : LBond (oldSeq S n) => (1 : ℂ)) μ
            (GammaS hG S n ΩD RelativeAverage.oneC 0 σ Sb μ)).re := by
    intro σ hV hc hbs μ hμ
    have h := hLow S n hn hSL mw' hmw ((le_max_right _ _).trans hM1w) hmax6.2 ((le_max_right _ _).trans hϱ) h10 hRM4 hΩ2
      ΩD hWD.out hcells σ hV hc hbs hh hmT (le_trans (by omega : 4 * hS S + 2 ≤ 4 * hS S + 4) (hlevT n)) hLog hrM hrMG hSb μ hμ
    have e : ((2 * hS S + 1 : ℕ) : ℝ) = R₀.L := by rw [← L_eq S, hSL]
    rw [e] at h
    exact h
  have hsmT : 4 * ((walkSeq S n mw' hmw hC).toContSeq).c1 (1 / 2) δU *
      (Real.sqrt N * (2 * (countND RW * CU) / uiwT0 N R₀ CU δU)) ≤ γf / 8 := by
    rw [CoreLean.SFBounds.c1_congr hTL]
    exact hsmT0
  have hsmE' : 4 * ((walkSeq S n mw' hmw hC).toContSeq).c1 (1 / 2) (δU / 2) * (Real.sqrt N * (countND RW * CU *
      Real.exp (-(11 * δU * ((walkSeq S n mw' hmw hC).L : ℝ) ^ (walkSeq S n mw' hmw hC).mM)))) ≤ γf / 8 := by
    rw [CoreLean.SFBounds.c1_congr hTL]
    have h := hsmE
    convert h using 1
    ring
  -- the conditions on `M`
  have hr1 : ((walkSeq S n mw' hmw hC).toContSeq).r1 (1 / 2) (δU / 2) ≤
      (((walkSeq S n mw' hmw hC).R * (walkSeq S n mw' hmw hC).L ^ (walkSeq S n mw' hmw hC).mM : ℕ) : ℝ) := by
    rw [CoreLean.SFBounds.r1_congr hTL]
    exact (r1_anti R₀ (by norm_num) (div_pos hθU0 (by norm_num)) hθ8a).trans
      ((le_max_right _ _).trans (hMstT.trans hMwRM))
  have hr2 : ((walkSeq S n mw' hmw hC).toContSeq).r1 (1 / 2) δU ≤
      (((walkSeq S n mw' hmw hC).R * (walkSeq S n mw' hmw hC).L ^ (walkSeq S n mw' hmw hC).mM : ℕ) : ℝ) := by
    rw [CoreLean.SFBounds.r1_congr hTL]
    exact (r1_anti R₀ (by norm_num) (div_pos hθU0 (by norm_num)) hθ8b).trans
      ((le_max_right _ _).trans (hMstT.trans hMwRM))
  have hr3 : ((walkSeq S n mw' hmw hC).toContSeq).r1 (1 / 2) (2 * δU) ≤
      (((walkSeq S n mw' hmw hC).R * (walkSeq S n mw' hmw hC).L ^ (walkSeq S n mw' hmw hC).mM : ℕ) : ℝ) := by
    rw [CoreLean.SFBounds.r1_congr hTL]
    exact (r1_anti R₀ (by norm_num) (div_pos hθU0 (by norm_num)) hθ8c).trans
      ((le_max_right _ _).trans (hMstT.trans hMwRM))
  -- the facts of (i) at the pairs of the statement
  have hPF : ∀ q x Φ, (toDomainsDirichlet T hM hR hD).InD q →
      {c : LBond (walkSeq S n mw' hmw hC) | c ∈ sBondSet S n Sb ∧ cm c ∈ enl q 0}.Nonempty → 0 ≤ x → x ≤ γr →
      Admissible hD RW 𝔔' (enl q (RW + 9)) Φ →
      UIPairFacts hG (fun q => {c : LBond (walkSeq S n mw' hmw hC) | c ∈ sBondSet S n Sb ∧ cm c ∈ enl q 0})
        (fun q Φ => ∑' ι : {ι | (ω ι).X ⊆ enl q KΓ}, K ι.1 Φ) x γf θU q Φ := by
    intro q x Φ hq hne hx0 hxr hΦ
    have hqn := sbond_index S hn mw' hmw hC hD hR4 hSb q hq hne.choose hne.choose_spec.1 hne.choose_spec.2
    exact uip_facts hG hGc hcomp S n hn hmw hC hD hRW0 hRWX hKW hsep hcG'0 hc32 hCU hδU haw h𝔔 hK hind hπK Sb hSb
      hexpU q (fun ι h Φ' hΦ' c hc c' hc' Z => hlongK q hq hqn hne ι h Φ' hΦ' c hc c' hc' Z) hTriv' hh hmT hLog
      hrM hrMG hγf0' hγf1' hlow ht₀' hthr hsmT hsmE' hr1 hr2 hq hqn hx0 Φ hΦ
      (by rw [CoreLean.SFBounds.c1_congr hTL]; exact hθx x hx0 hxr)
  have h𝔔' : IsLocalDomains G 𝔔' := qGam'_localDomains (n := n) hG hc256 RX RW h𝔔
  have hMc : ∀ k : ℕ, k ≤ 3 → (T.toContSeq).r1 (1 / 4) (θU / 2 ^ k) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) ∧
      (T.toContSeq).r1 (1 / 2) (θU / 2 ^ k) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) ∧
      4 * |((0 : ℤ) : ℝ)| * Real.log T.L ≤ θU / 2 ^ k * ((T.R * T.L ^ T.mM : ℕ) : ℝ) := fun k hk => by
    refine ⟨?_, ?_, ?_⟩
    · rw [CoreLean.SFBounds.r1_congr hTL]
      exact (r1_anti R₀ (by norm_num) (div_pos hθU0 (by norm_num)) (hpow k hk)).trans
        ((le_max_left _ _).trans (hMstT.trans hMwRM))
    · rw [CoreLean.SFBounds.r1_congr hTL]
      exact (r1_anti R₀ (by norm_num) (div_pos hθU0 (by norm_num)) (hpow k hk)).trans
        ((le_max_right _ _).trans (hMstT.trans hMwRM))
    · simp only [Int.cast_zero, abs_zero, mul_zero, zero_mul]
      positivity
  have hγr' : 4 * Real.sqrt N * countND RW * CU * ((walkSeq S n mw' hmw hC).toContSeq).c1 (1 / 2) (2 * δU) + 1 ≤
      γr := by
    rw [CoreLean.SFBounds.c1_congr hTL]
    exact le_max_left _ _
  have hCinv : CinvU = 8 * (2 * Real.sqrt N / γf) *
      (1 + ((walkSeq S n mw' hmw hC).toContSeq).c1 (1 / 4) (θU / 4)) := by
    rw [CoreLean.SFBounds.c1_congr hTL]
    show 16 * Real.sqrt N / γf * (1 + (R₀.toContSeq).c1 (1 / 4) (θU / 4)) = _
    ring
  -- (i) and (ii)
  obtain ⟨ΓU, hi, hii⟩ := uip_i_ii hG hD hRM1 h𝔔 h𝔔' (fun Y Φ h => adm_QGam_of_QGam' hRW0 hRWX h) hδU.le hK hKW9
    n Sq (fun q c hc => hc.2) hγf0' hθU0'.le (CΓU := CΓU)
    (by show 16 * Real.sqrt N / γf = 8 * (2 * Real.sqrt N / γf); ring) hPF F (fun _ _ _ => rfl) hbar (fun _ => rfl)
  refine ⟨⟨ΓU, fun q x Φ hq hqn hne hx hΦ => ?_, hii⟩, fun hsmall => ?_⟩
  · obtain ⟨a1, a2, a3, a4, a5⟩ := hi q x Φ hq hqn hne hx hΦ
    refine ⟨a1, a2, a3, fun μ hμ h0 => ?_, a5⟩
    convert a4 μ hμ h0 using 4
  -- (iv)
  have hsm : (T.toContSeq).c1 (1 / 2) (θU / 4) * countN2 T.L RW *
      (8 * (T.toContSeq).c1 (1 / 4) θU * (T.L : ℝ) ^ (0 : ℤ).natAbs * countN2 T.L RW * (8 * (2 * Real.sqrt N / γf)) *
        (1 * Real.sqrt N * CU + (1 + Real.sqrt N)) * (Cpu T.L * (T.L : ℝ) ^ 2) * T.L *
        ((δU * (T.L : ℝ) ^ T.mM)⁻¹ + Real.exp (-(11 * δU * (T.L : ℝ) ^ T.mM)))) ≤ 1 / 2 := by
    have hN2 : 0 ≤ countN2 T.L RW := by unfold countN2; positivity
    have hc1a := c1_pos T (α := 1 / 2) (δ := θU / 4) (by norm_num) (div_pos hθU0' (by norm_num))
    have hc1b := c1_pos T (α := 1 / 4) (δ := θU) (by norm_num) hθU0'
    have hCpu := three_le_Cpu T.L
    exact aux_small (by rw [CoreLean.SFBounds.c1_congr hTL]) (by rw [CoreLean.SFBounds.c1_congr hTL]) (by rw [hTL]) (by ring) (by rw [hTL]) hTLr
      (by simp) hA hc1a.le hc1b.le hN2 (by positivity) (by positivity) (by positivity) (by positivity) hsmall
  obtain ⟨b', hiv⟩ := uip_iv hG S n hn hmw hC hD hRW0 hRWX hsep h32 hKW9 hR4 hc256 hCU hδU h𝔔 hK hπK Sb hSb hRK goodσ
    hexpU hlongK hγf0' hθU0' hθU4' hθ1' hCent1' hPF hMc hsm hr3 hγr' hCinv
  exact ⟨_, _, b', _, hiv⟩

end WalkFamilies
end CoreLean

end
