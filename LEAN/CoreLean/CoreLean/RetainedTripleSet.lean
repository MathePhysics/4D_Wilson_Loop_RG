module

public import CoreLean.RetainedTripleSetEstimates
public import CoreLean.RetainedTripleRadius

@[expose] public section

/-! The uniform physical triple proposition for a pair given on a set. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceIndex SequenceAverages SequenceOperators PairConcrete
  SFBounds BlockFormDirichlet MultiscaleAverages Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

private theorem tripleSet_row_shrink {S : SeqDom} {V : Config N (SequenceAverages.N0 S)} {b : LBond S}
    {ε r C₂ C₃ C_Q C_K : ℝ} (he : ε ≤ r)
    (h : RetainedTripleSetRemainderRowBounds V b r C₂ C₃ C_Q C_K) :
    RetainedTripleSetRemainderRowBounds V b ε C₂ C₃ C_Q C_K :=
  ⟨h.local_value,h.analytic_zero,fun A t ht htε => h.analytic A t ht (htε.trans he),
    fun A t ht htε => h.value A t ht (htε.trans he),
    fun A B t m ht htε => h.derivative A B t m ht (htε.trans he),
    fun A t ht htε => h.derivative_single A t ht (htε.trans he),h.quadratic_single⟩

private theorem tripleSet_bound_mono {S : SeqDom} (hG : G.LieInput) (Z : Set (Tor (ellT S.L S.mT)))
    (V : Config N (SequenceAverages.N0 S)) (op : RetainedTripleSetOperators hG Z)
    {β B B' θ : ℝ} (hB : 0 < B) (hBB' : B ≤ B')
    (h : RetainedTripleSetOperatorBounds hG Z V op β B θ) :
    RetainedTripleSetOperatorBounds hG Z V op β B' θ := by
  constructor
  · intro w hw ν hν
    have hn := retainedTripleSetLayerNorm_nonneg Z w (fun y => (hw.1 y).le) ν
    have hm := mul_le_mul_of_nonneg_right hBB' hn
    exact ⟨(h.lift w hw ν hν).1.trans hm,(h.lift w hw ν hν).2.trans hm⟩
  · intro w hw s hs
    have he := h.response w hw s hs
    let A := (op.green (retainedTripleCompress hG Z (retainedTripleSource V s))).val
    have hA : 0 ≤ landauFieldNorm V w A := landauFieldNorm_nonneg V w (fun y => (hw.1 y).le) A
    have hR : 0 ≤ retainedTripleResponseNorm V w β A := (hA.trans
      (retainedTripleResponseNorm_field_le V w hw.1 β A))
    have hn := nonneg_of_mul_nonneg_right (hR.trans he) hB
    exact he.trans (mul_le_mul_of_nonneg_right hBB' hn)

private theorem tripleSet_numeric_caps (L : ℕ)
    {sN κ C₃ e bT K₁ η B' a ρ γ Q₀ W₀ G₀ : ℝ}
    (hN : 1 ≤ sN) (hLr : 0 < (L : ℝ)) (hκ : 0 ≤ κ) (hC₃ : 0 ≤ C₃) (he : 0 ≤ e)
    (hbT : 0 ≤ bT) (hK₁ : 0 ≤ K₁) (ha : 0 < a) (hB₁ : 1 ≤ B') (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (hQ₀ : 0 ≤ Q₀) (hW₀ : 0 ≤ W₀) (hG₀ : 0 ≤ G₀)
    (haρ' : a ≤ ρ) (hρA : ρ ≤ 1/(48*sN)/(2*L)/48) (hρT : ρ ≤ η/(96*L)) :
    let M := 1+2*G₀+8*Q₀+W₀+4*sN*κ+12*sN*C₃*e*(L : ℝ)+4*bT*K₁
    let CTr := 16*M
    let C₇ := CTr*B'^7
    let C := M*B'^3
    let CQ := Q₀*B'^2
    let CL := W₀*B'^2
    let K := G₀*B'^2
    let KD := 12*C₃*e*(L : ℝ)*a
    (∀ j : ℕ, j ≤ 3 → 16*M*B'^j*a ≤ 1) →
    (∀ j : ℕ, j ≤ 7 → M*B'^j ≤ C₇) →
    (∀ j : ℕ, j ≤ 7 → M*B'^j*γ ≤ 1/16) →
    16*(B'*CQ)*a ≤ 1 ∧ 4*(B'*CL)*a ≤ 1 ∧ K*γ ≤ 1/4 ∧
    2*K ≤ C ∧ 8*(B'*CQ) ≤ C ∧ 2*K*γ+1 ≤ C ∧ CL ≤ C₇ ∧ C ≤ C₇ ∧ 0 ≤ C ∧
    2*B'*(1+C*γ+C*a) ≤ C₇ ∧ 2*(1+C*a/4) ≤ C₇ ∧
    B'*sN*κ*(4*a) ≤ 1 ∧ (B'*sN)*((C₃*e*(3*L))*(4*a)) ≤ 1/2 ∧ (bT*B')*(K₁*(4*a)) ≤ 1/2 ∧
    (1+B'*KD)*((C+1)*B') ≤ C₇ ∧ (1+B'*KD)*2 ≤ C₇ ∧
    4*(3*(4*a)) ≤ 1/(48*sN)/(2*L) ∧ (L : ℝ)*(3*(4*a)) ≤ η/8 ∧ 4*a ≤ 1 := by
  intro M CTr C₇ C CQ CL K KD hScale hCaps hGcap
  have hBp : 0 < B' := zero_lt_one.trans_le hB₁
  have hsN : 0 < sN := zero_lt_one.trans_le hN
  have hM₀ : 0 ≤ 4*sN*κ := by positivity
  have hM₂ : 0 ≤ 12*sN*C₃*e*(L : ℝ) := by positivity
  have hM₃ : 0 ≤ 4*bT*K₁ := by positivity
  have hM : 1 ≤ M := by dsimp only [M]; linarith only [hQ₀,hW₀,hG₀,hM₀,hM₂,hM₃]
  have hMle (r : ℝ) (hr : r ≤ M) (j : ℕ) (hj : j ≤ 3) : r*B'^j*a ≤ 1/16 := by
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hr (pow_nonneg hBp.le j)) ha.le
    have hh := hScale j hj
    linarith only [h,hh]
  have hCQ' : 8*Q₀ ≤ M := by dsimp only [M]; linarith only [hQ₀,hW₀,hG₀,hM₀,hM₂,hM₃]
  have hCL' : W₀ ≤ M := by dsimp only [M]; linarith only [hQ₀,hW₀,hG₀,hM₀,hM₂,hM₃]
  have hK' : 1+2*G₀ ≤ M := by dsimp only [M]; linarith only [hQ₀,hW₀,hG₀,hM₀,hM₂,hM₃]
  have hK₁' : G₀ ≤ M := by linarith only [hK',hG₀]
  have hPow (i j : ℕ) (hij : i ≤ j) : B'^i ≤ B'^j := pow_le_pow_right₀ hB₁ hij
  have hC7 : C ≤ C₇ := hCaps 3 (by decide)
  have hCap : 16*(B'*CQ)*a ≤ 1 := by
    have h := hMle (8*Q₀) hCQ' 3 (by decide)
    dsimp only [CQ]
    nlinarith only [h]
  have hCapL : 4*(B'*CL)*a ≤ 1 := by
    have h := hMle W₀ hCL' 3 (by decide)
    dsimp only [CL]
    nlinarith only [h]
  have hCL₇ : CL ≤ C₇ := (mul_le_mul_of_nonneg_right hCL' (sq_nonneg B')).trans (hCaps 2 (by decide))
  have hKγ : K*γ ≤ 1/16 := (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hK₁' (sq_nonneg B')) hγ).trans (hGcap 2 (by decide))
  have hCK : 2*K ≤ C := by
    have hM' := mul_le_mul_of_nonneg_right (show 2*G₀ ≤ M by linarith only [hK']) (sq_nonneg B')
    dsimp only [C,K]
    exact (show 2*(G₀*B'^2) ≤ M*B'^2 by nlinarith only [hM']).trans
      (mul_le_mul_of_nonneg_left (hPow 2 3 (by decide)) (zero_le_one.trans hM))
  have hCQ₈ : 8*(B'*CQ) ≤ C := by
    dsimp only [CQ,C]
    exact (show 8*(B'*(Q₀*B'^2)) = (8*Q₀)*B'^3 by ring).trans_le
      (mul_le_mul_of_nonneg_right hCQ' (pow_nonneg hBp.le 3))
  have hCG : 2*K*γ+1 ≤ C := by
    have hK₀ : 0 ≤ K := by dsimp only [K]; positivity
    have hK2 := mul_le_mul_of_nonneg_right hK' (pow_nonneg hBp.le 3)
    have hB2 := hPow 2 3 (by decide)
    have hB3 : 1 ≤ B'^3 := one_le_pow₀ hB₁
    have hK3 := mul_le_mul_of_nonneg_left hB2 (show 0 ≤ 2*G₀ by positivity)
    have hh := mul_le_mul_of_nonneg_left hγ₁ (show 0 ≤ 2*K by positivity)
    dsimp only [K,C] at hh ⊢
    nlinarith only [hK2,hK3,hB3,hh]
  have hCa : C*a ≤ 1/16 := hMle M le_rfl 3 (by decide)
  have hCγ : C*γ ≤ 1/16 := hGcap 3 (by decide)
  have hC₀ : 0 ≤ C := by dsimp only [C]; positivity
  have hC₁ : 1 ≤ C := one_le_mul_of_one_le_of_one_le hM (one_le_pow₀ hB₁)
  have hCᵥ : 2*B'*(1+C*γ+C*a) ≤ C₇ := by
    have h := mul_le_mul_of_nonneg_left (show 1+C*γ+C*a ≤ 2 by linarith only [hCa,hCγ])
      (show 0 ≤ 2*B' by positivity)
    have h' : 4*B' ≤ C₇ := (mul_le_mul_of_nonneg_right (show 4 ≤ 16*M by linarith only [hM]) hBp.le).trans
      (mul_le_mul_of_nonneg_left ((by simpa only [pow_one] using hPow 1 7 (by decide) : B' ≤ B'^7)) (by positivity : 0 ≤ 16*M))
    exact h.trans ((by ring : 2*B'*2 = 4*B').trans_le h')
  have hC𝒻 : 2*(1+C*a/4) ≤ C₇ := by
    have h := hCaps 0 (by decide)
    have h' : 4 ≤ C₇ := by
      dsimp only [C₇,CTr]
      exact (show 4 ≤ 16*M by linarith only [hM]).trans
        ((mul_one _).symm.trans_le (mul_le_mul_of_nonneg_left (one_le_pow₀ hB₁) (by positivity)))
    exact (show 2*(1+C*a/4) ≤ 4 by linarith only [hCa]).trans h'
  have hBκ : B'*sN*κ*(4*a) ≤ 1 := by
    have h₀ : 4*sN*κ ≤ M := by dsimp only [M]; linarith only [hQ₀,hW₀,hG₀,hM₂,hM₃]
    have h := hMle _ h₀ 1 (by decide)
    nlinarith only [h]
  have hDInv : (B'*sN)*((C₃*e*(3*L))*(4*a)) ≤ 1/2 := by
    have h₀ : 12*sN*C₃*e*(L : ℝ) ≤ M := by dsimp only [M]; linarith only [hQ₀,hW₀,hG₀,hM₀,hM₃]
    have h := hMle _ h₀ 1 (by decide)
    nlinarith only [h]
  have hTInv : (bT*B')*(K₁*(4*a)) ≤ 1/2 := by
    have h₀ : 4*bT*K₁ ≤ M := by dsimp only [M]; linarith only [hQ₀,hW₀,hG₀,hM₀,hM₂]
    have h := hMle _ h₀ 1 (by decide)
    nlinarith only [h]
  have hKD : 0 ≤ KD := by dsimp only [KD]; positivity
  have hBKD : B'*KD ≤ 1 := by
    have h := le_mul_of_one_le_right (show 0 ≤ B'*KD by positivity) hN
    have he : (B'*KD)*sN = (B'*sN)*((C₃*e*(3*L))*(4*a)) := by dsimp only [KD]; ring
    exact (h.trans (he.trans_le hDInv)).trans (by norm_num)
  have hCd : (1+B'*KD)*((C+1)*B') ≤ C₇ := by
    have h := mul_le_mul (show 1+B'*KD ≤ 2 by linarith only [hBKD])
      (mul_le_mul_of_nonneg_right (show C+1 ≤ 2*C by linarith only [hC₁]) hBp.le)
      (mul_nonneg (add_nonneg hC₀ zero_le_one) hBp.le) (by norm_num)
    have h' : 4*M*B'^4 ≤ C₇ := by
      dsimp only [C₇,CTr]
      exact (mul_le_mul_of_nonneg_left (hPow 4 7 (by decide)) (mul_nonneg (by norm_num) (zero_le_one.trans hM))).trans
        (mul_le_mul_of_nonneg_right (show 4*M ≤ 16*M by linarith only [hM]) (pow_nonneg hBp.le 7))
    exact (h.trans_eq (by dsimp only [C]; ring)).trans h'
  have hCf : (1+B'*KD)*2 ≤ C₇ := by
    have h' : 4 ≤ C₇ := (show 4 ≤ 16*M by linarith only [hM]).trans
      ((mul_one _).symm.trans_le (mul_le_mul_of_nonneg_left (one_le_pow₀ hB₁)
        (mul_nonneg (by norm_num) (zero_le_one.trans hM))))
    exact (show (1+B'*KD)*2 ≤ 4 by linarith only [hBKD]).trans h'
  have hASmall : 4*(3*(4*a)) ≤ 1/(48*sN)/(2*L) := by
    have h := haρ'.trans hρA
    have h' := (le_div_iff₀ (by norm_num : (0 : ℝ) < 48)).1 h
    linarith only [h']
  have hTSmall : (L : ℝ)*(3*(4*a)) ≤ η/8 := by
    have h := haρ'.trans hρT
    have h' := (le_div_iff₀ (by positivity : 0 < 96*(L : ℝ))).1 h
    linarith only [h']
  have h4a₁ : 4*a ≤ 1 := by
    have h := hMle 1 hM 0 (by decide)
    simp only [pow_zero,mul_one,one_mul] at h
    linarith only [h]
  exact ⟨hCap,hCapL,hKγ.trans (by norm_num),hCK,hCQ₈,hCG,hCL₇,hC7,hC₀,hCᵥ,hC𝒻,hBκ,hDInv,hTInv,
    hCd,hCf,hASmall,hTSmall,h4a₁⟩
/-- Proposition `prop:triple-set` with the actual regional pair,
source, selected correction, contraction and reconstruction. -/
theorem retained_triple_set (hG : G.LieInput)
    (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set Matˣ))
    (L : ℕ) (hL₃ : 3 ≤ L) (β θ : ℝ) (hθ : 0 < θ) :
    RetainedTripleSetTheorem hG L β θ := by
  have hCarrier := AverageHolo.carrier_le_complexified G hGc hconn
  obtain ⟨cR,rR,C₂,C₃,C_Q,C_K,hcR,hrR,hC₂,hC₃,hCQ,hCK,hRows⟩ :=
    retainedTripleSet_remainder_row_bounds G hGc hconn L hL₃
  obtain ⟨cL,rL,hcL,hrL,hLie⟩ := retainedTripleSet_remainder_lie G hGc hG hconn L hL₃
  obtain ⟨cJ,rJ,hcJ,hrJ,hJoint⟩ := retainedTripleSet_row_joint G hGc hconn L hL₃
  let cAvg := min cR (min cL cJ)
  let ε := min rR (min rL rJ)
  let η := ε
  let δ := 8*θ
  let c₆ := min (1/512) (48*Real.sqrt N)⁻¹
  let Csum := 2^21*(L : ℝ)^8*Real.exp θ*(θ/2)⁻¹^4
  let κ := (C₂+1)*(L : ℝ)^2
  let κ' := (C₃+1)*(L : ℝ)^2
  let sN := Real.sqrt N
  let c₄ := ε/(2*sN)
  let k := 2*sN^2*κ
  let k' := 2*sN^2*κ'
  let aR := min (c₄/(4*L)) (min (1/(4*k)) (1/(8*k')))
  let M₁ := retainedTripleSetSourceConstants N L θ δ κ η C₃ C_Q C_K c₆ Csum 1 1 1
  let e := (L : ℝ)^3*Real.exp (δ*L)
  let bT := 4*(N : ℝ)*sN*Csum
  let K₁ := 16*(N : ℝ)*(e*(C_K*(3*L)))
  let M := 1+2*M₁.2.2+8*M₁.1+M₁.2.1+4*sN*κ+12*sN*C₃*e*(L : ℝ)+4*bT*K₁
  let ρ := min 1 (min (aR/4) (min (η/(96*L)) (1/(48*sN)/(2*L)/48)))
  let cTr := min ρ (1/(16*M))
  let CTr := 16*M
  have hL : 0 < L := by omega
  have hLr : 0 < (L : ℝ) := Nat.cast_pos.mpr hL
  have hN : 1 ≤ sN := by
    dsimp only [sN]
    rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)]
    exact_mod_cast (show 1 ≤ N from Nat.succ_le_of_lt (NeZero.pos N))
  have hsN : 0 < sN := zero_lt_one.trans_le hN
  have hε : 0 < ε := lt_min hrR (lt_min hrL hrJ)
  have hη : 0 < η := hε
  have hc₆ : 0 < c₆ := lt_min (by norm_num) (by positivity)
  have hκ : 0 < κ := by dsimp only [κ]; positivity
  have hκ' : 0 < κ' := by dsimp only [κ']; positivity
  have hc₄ : 0 < c₄ := by dsimp only [c₄]; positivity
  have hk : 0 < k := by dsimp only [k]; positivity
  have hk' : 0 < k' := by dsimp only [k']; positivity
  have hρ : 0 < ρ := by dsimp only [ρ,aR]; positivity
  have hCsum : 0 ≤ Csum := by dsimp only [Csum]; positivity
  obtain ⟨hM₁q,hM₁w,hM₁g⟩ := retainedTripleSet_source_constants_nonneg N L (θ := θ) (δ := δ)
    hκ.le hη hC₃ hCQ hCK hc₆.le hCsum (zero_le_one : (0 : ℝ) ≤ 1) zero_le_one zero_le_one
  change 0 ≤ M₁.1 at hM₁q
  change 0 ≤ M₁.2.1 at hM₁w
  change 0 ≤ M₁.2.2 at hM₁g
  have hM₀ : 0 ≤ 4*sN*κ := by positivity
  have hM₂ : 0 ≤ 12*sN*C₃*e*(L : ℝ) := by dsimp only [e]; positivity
  have hM₃ : 0 ≤ 4*bT*K₁ := by dsimp only [bT,K₁,e]; positivity
  have hM : 1 ≤ M := by dsimp only [M]; linarith only [hM₁q,hM₁w,hM₁g,hM₀,hM₂,hM₃]
  refine ⟨1/32,cAvg,c₆,cTr,CTr,by norm_num,lt_min hcR (lt_min hcL hcJ),hc₆,?_,?_,?_⟩
  · dsimp only [cTr]
    exact lt_min hρ (by positivity)
  · dsimp only [CTr]
    positivity
  intro B δ₀ hB hθδ₀ B'
  have hδ₀ : 0 ≤ δ₀ := by linarith only [hθ,hθδ₀]
  have hB' : B ≤ B' := by
    have hE : 1 ≤ Real.exp δ₀ := by simpa only [Real.exp_zero] using Real.exp_le_exp.2 hδ₀
    have hC : 0 ≤ 252*(N : ℝ)*sN*L*c₆*((L : ℝ)^3*Real.exp (δ₀*L)) := by positivity
    have h := mul_le_mul_of_nonneg_right (show 1 ≤ 4*Real.exp δ₀+252*(N : ℝ)*sN*L*c₆*
      ((L : ℝ)^3*Real.exp (δ₀*L)) by linarith only [hE,hC]) (zero_le_one.trans hB)
    exact (one_mul B).symm.trans_le h
  have hB₁ : 1 ≤ B' := hB.trans hB'
  have hBp : 0 < B' := zero_lt_one.trans_le hB₁
  let a := cTr/B'^3
  let C := M*B'^3
  let C₇ := CTr*B'^7
  let CQ := M₁.1*B'^2
  let CL := M₁.2.1*B'^2
  let K := M₁.2.2*B'^2
  let a₃ := retainedLinearisingRadius L c₄ k k' B'
  let R := retainedLinearisingRadius L ε κ κ' (B'*sN)
  obtain ⟨ha,hC₇,haρ,hScale,hCaps,hGcap⟩ := retainedTriple_scale_budget hρ hM hB₁
  have haρ' : a ≤ ρ := haρ.trans (div_le_self hρ.le (one_le_pow₀ hB₁))
  have ha₁ : a ≤ 1 := haρ'.trans (min_le_left _ _)
  have ha₃ : 4*a ≤ a₃ := by
    have hρr : ρ ≤ aR/4 := (min_le_right _ _).trans (min_le_left _ _)
    have h := retainedLinearisingRadius_lower L hL hc₄ hk hk' hB₁
    exact ((mul_le_mul_of_nonneg_left
      (haρ.trans (div_le_div_of_nonneg_right hρr (sq_nonneg B'))) (by norm_num)).trans_eq
      (by ring)).trans h
  have hRad₀ : a₃ ≤ R/2 := retainedTriple_public_radius_lt L hL hε hκ hκ' hB₁ hN
  have hRad : a₃ < R := by
    have h : 0 < R := by dsimp only [R,retainedLinearisingRadius]; positivity
    exact hRad₀.trans_lt (by linarith only [h])
  have hSmall : 2*κ*a₃ ≤ 1 := by
    have hRκ : R ≤ 1/(κ*(1+B'*sN)^2) := (min_le_right _ _).trans (min_le_left _ _)
    have hBB : 1 ≤ 1+B'*sN := le_add_of_nonneg_right (mul_nonneg hBp.le hsN.le)
    have hD : κ ≤ κ*(1+B'*sN)^2 := le_mul_of_one_le_right hκ.le (one_le_pow₀ hBB)
    have hRκ' := hRκ.trans (div_le_div_of_nonneg_left zero_le_one hκ hD)
    have h := mul_le_mul_of_nonneg_left (hRad₀.trans (div_le_div_of_nonneg_right hRκ' (by norm_num)))
      (show 0 ≤ 2*κ by positivity)
    exact h.trans_eq (by field_simp [hκ.ne'])
  refine ⟨c₄,k,k',a,C₇,hc₄,hk,hk',ha,hC₇,le_rfl,le_rfl,ha₃,?_⟩
  intro S hSL ΩD Z Y P θb ϱ εp α₁ γ hGeo _ hY hεp _ hα₀ hα hεc hαc hPsmall hγ hγcap
  intro F _ _ _ q₀ V s op hV hs hH hGreen hData
  have hγ₁ := hγcap.trans (min_le_left _ _)
  have hγ₇ := hγcap.trans (min_le_right _ _)
  obtain ⟨hCap,hCapL,hKγ,hKsize,hCQ₈,hCG,hCL₇,hC7,hC₀,hCᵥ,hC𝒻,hBκ,hDInv,hTInv,hCd,hCf,hASmall,hTSmall,h4a₁⟩ :=
    tripleSet_numeric_caps L hN hLr hκ.le hC₃ (by dsimp only [e]; positivity)
      (by dsimp only [bT]; positivity) (by dsimp only [K₁,e]; positivity)
      ha hB₁ hγ hγ₁ hM₁q hM₁w hM₁g haρ'
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
      hScale hCaps (hGcap γ hγ hγ₇)
  let KD := 12*C₃*e*(L : ℝ)*a
  have hBall : (L : ℝ)*(3*(4*a)) ≤ ε := hTSmall.trans (by linarith only [hε])
  obtain ⟨hm,hR₈⟩ := retainedTripleSet_geometry_size ΩD P hGeo
  have hR₄ : 4*S.L ≤ S.R*S.L^S.mM := by
    have hh := S.Lpos
    have h' : S.L ≤ S.L^2 := by simpa only [pow_two] using
      (Nat.le_mul_of_pos_right S.L hh)
    omega
  have hR₂ := (Nat.mul_le_mul_right S.L (by decide : 2 ≤ 4)).trans hR₄
  have hR₁ : S.L ≤ S.R*S.L^S.mM := by
    simpa only [one_mul] using (Nat.mul_le_mul_right S.L (by decide : 1 ≤ 2)).trans hR₂
  have hR₁' : 1 ≤ S.R*S.L^S.mM := (Nat.succ_le_of_lt S.Lpos).trans hR₁
  have hR₈' : 8*(S.L : ℝ)^2 ≤ ((S.R*S.L^S.mM : ℕ) : ℝ) := by exact_mod_cast hR₈
  have hnn := CoreLean.SFBounds.hn_of_mM S hm
  have hW : ∀ c : Bp S, (∑ y : Bp S, Real.exp (-((θ/2)*dB S y c))) ≤ Csum := by
    simpa only [Csum,hSL] using retainedTriple_regional_block_sum hθ hGeo.2.2.2.1
  have hBg := hData.mono (fun _ h => h.1)
  have hOps := hData.mono fun q h => tripleSet_bound_mono hG Z (V q) (op q) (zero_lt_one.trans_le hB) hB' h.2.2
  have hRows₀ (q : F) (hq : RetainedTripleSetBackground (G := G) Z (V q) εp α₁ (¬ P.size.m₁ ≤ S.mM)) (b : retainedTripleSetRows Z) :=
    tripleSet_row_shrink (min_le_left rR (min rL rJ))
      (hRows S hSL hm hR₄ Z (V q) εp α₁ _ hεp (hεc.trans (min_le_left _ _))
        hα₀ (hαc.trans (min_le_left _ _)) hq b)
  have hChart : ∀ᶠ q in 𝓝 q₀,
      (∀ b : retainedTripleSetRows Z, RetainedTripleSetRemainderRowBounds (V q) b.val ε C₂ C₃ C_Q C_K) ∧
      RetainedTripleSetOperatorBounds hG Z (V q) (op q) β B' θ ∧
      ∀ A : Form1 N (SequenceAverages.N0 S), A ∈ lieForms hG →
        (S.L : ℝ)*landauValueNorm (S := S) (fun _ => 1) (-1) A ≤ ε →
        ∀ b : retainedTripleSetRows Z, retainedTripleSetRemainder Z (V q) A b ∈ G.lieC :=
    (hBg.and hOps).mono fun q hq =>
      ⟨hRows₀ q hq.1,hq.2,fun A hA hSmall => hLie S hSL hm hR₄ Z (V q) εp α₁ _ hεp
        (hεc.trans ((min_le_right _ _).trans (min_le_left _ _))) hα₀
        (hαc.trans ((min_le_right _ _).trans (min_le_left _ _))) hq.1 A hA
        (hSmall.trans ((min_le_right _ _).trans (min_le_left _ _)))⟩
  have hJoint₀ := hJoint S hSL hm hR₄ Z Y εp α₁ (¬ P.size.m₁ ≤ S.mM) hY hεp
    (hεc.trans ((min_le_right _ _).trans (min_le_right _ _))) hα₀
    (hαc.trans ((min_le_right _ _).trans (min_le_right _ _))) V q₀ hV hBg.self_of_nhds
  have hJQ (A B : Form1 N (SequenceAverages.N0 S)) := analyticAt_pi_iff.2 fun b => (hJoint₀ b).1 A B
  have hJR (A : Form1 N (SequenceAverages.N0 S))
      (hA : (S.L : ℝ)*landauValueNorm (S := S) (fun _ => 1) (-1) A ≤ ε) :=
    analyticAt_pi_iff.2 fun b => (hJoint₀ b).2 A _ (constraintSize_nonneg A)
      (hA.trans ((min_le_right _ _).trans (min_le_right _ _)))
      (constraintSize_le_on_support (by exact_mod_cast hR₂) A b.val)
  have hT2 := retainedTripleSet_hessian_bound hG hCarrier Z (V q₀) (op q₀) hR₁' hεp hα₀ hc₆.le
    (min_le_left _ _) hPsmall hθ.le hθδ₀ hBg.self_of_nhds hData.self_of_nhds.2.2
  have hT2' : RetainedTripleSetHessian hG Z (V q₀) (op q₀) β B' θ := by
    simpa only [retainedTripleSetConstant,hSL,retainedAverageWeightLoss] using hT2
  refine ⟨hT2',?_⟩
  let Coeff := retainedTripleSetSourceConstants N L θ δ κ η C₃ C_Q C_K c₆ Csum B' (4*a) γ
  have hCoeff := retainedTripleSet_source_constants_le N L (θ := θ) (δ := δ)
    hκ.le hη hC₃ hCQ hCK hc₆.le hCsum hB₁ h4a₁ hγ hγ₁
  have hCoefq : Coeff.1 ≤ CQ := hCoeff.1
  have hCoefw : Coeff.2.1 ≤ CL := hCoeff.2.1
  have hCoefK : Coeff.2.2 = K := hCoeff.2.2
  have hδ : 0 ≤ δ := by dsimp only [δ]; positivity
  have hθδ : θ ≤ δ/8 := by dsimp only [δ]; ring_nf; exact le_rfl
  have hEst := retainedTripleSet_canonical_estimates hG hCarrier Z (V q₀) (s q₀) (op q₀) hnn
    hBp.le hθ.le hδ hθδ (by positivity : 0 ≤ 4*a) hη (le_refl ε) hC₃ hCQ hCK
    (show 0 ≤ (C₂+1)*(S.L : ℝ)^2 by simpa only [hSL] using hκ.le)
    hεp hα₀ hα hc₆.le le_rfl hPsmall hR₈' hR₁ hR₂ hCsum hγ hW
    hBg.self_of_nhds hData.self_of_nhds.2.1 hOps.self_of_nhds (hRows₀ q₀ hBg.self_of_nhds)
    (by simpa only [hSL,κ,sN] using hBκ) (by simpa only [hSL,sN] using hASmall)
    (by simpa only [hSL] using hTSmall) (by simpa only [hSL,sN,e,retainedAverageWeightLoss,mul_assoc] using hDInv)
    (by
      rw [retainedAverageWeightLoss,hSL]
      change (4*(N : ℝ)*B'*sN*Csum)*(K₁*(4*a)) ≤ _
      have he : 4*(N : ℝ)*B'*sN*Csum = bT*B' := by dsimp only [bT]; ring
      rwa [he])
  refine retainedTripleSet_fixed_points_at_of_chart hG hCarrier Z Y q₀ V s op ha hB₁ hθ.le hγ
    (show 0 ≤ CQ by dsimp only [CQ]; positivity) (show 0 ≤ CL by dsimp only [CL]; positivity)
    (show 0 ≤ K by dsimp only [K]; positivity) hC₀ hε hδ (by linarith only [hθ,hθδ]) hC₂ hC₃ hα
    hCap hKγ hCapL hKsize hCQ₈ hCG hCL₇ hC7 hCᵥ hC𝒻 hR₄ hnn
    hY hV hs (fun ν => (hH ν).1) (fun ν => (hH ν).2) hGreen hJQ hJR hBg hChart
    (by simpa only [hSL,a₃] using ha₃) (by simpa only [hSL,a₃,R,κ,κ',sN] using hRad)
    (by simpa only [hSL,a₃,κ] using hSmall) (by simpa only [hSL,κ,sN] using hBκ)
    (by simpa only [hSL] using hBall)
    (by
      rw [retainedAverageWeightLoss,hSL]
      change B'*sN*(C₃*e*((L : ℝ)*(3*(4*a)))) ≤ _
      have he : B'*sN*(C₃*e*((L : ℝ)*(3*(4*a)))) = (B'*sN)*((C₃*e*(3*L))*(4*a)) := by ring
      rwa [he])
    (by simpa only [hSL,e,KD,retainedAverageWeightLoss] using hCd)
    (by simpa only [hSL,e,KD,retainedAverageWeightLoss] using hCf) ?_ ?_
  · intro D A hA hD hEq hLie hQuad
    have h := hEst.1 D A hA hD hEq hLie hQuad
    let CoeffS := retainedTripleSetSourceConstants N S.L θ δ ((C₂+1)*(S.L : ℝ)^2)
      η C₃ C_Q C_K c₆ Csum B' (4*a) γ
    have hEqCoeff : CoeffS = Coeff := by dsimp only [CoeffS,Coeff,κ]; rw [hSL]
    have hCoefq' : CoeffS.1 ≤ CQ := by rw [hEqCoeff]; exact hCoefq
    have hCoefw' : CoeffS.2.1 ≤ CL := by rw [hEqCoeff]; exact hCoefw
    refine ⟨h.1.trans (mul_le_mul_of_nonneg_right hCoefq' (sq_nonneg _)),fun w hw X =>
      (h.2 w hw X).trans ?_⟩
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCoefw'
      (landauFieldNorm_nonneg (V q₀) _ (fun _ => zero_le_one) A.val))
      (landauFieldNorm_nonneg (V q₀) w (fun y => (hw.1 y).le) X.val)
  · intro w hw A
    have h := hEst.2 w hw A
    change _ ≤ (retainedTripleSetSourceConstants N S.L θ δ ((C₂+1)*(S.L : ℝ)^2) η
      C₃ C_Q C_K c₆ Csum B' (4*a) γ).2.2*γ*landauFieldNorm (V q₀) w A.val at h
    exact h.trans_eq (by rw [hSL,← hCoefK])

end

end CoreLean.WalkLocal

