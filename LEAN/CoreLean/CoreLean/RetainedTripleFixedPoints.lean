module

public import CoreLean.RetainedTripleOnChart

@[expose] public section

/-! Proposition prop:triple-fixed-points. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceIndex SequenceAverages SequenceOperators PairConcrete
  SmallFieldBlocks SFBounds BlockFormDirichlet Filter Topology
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

private theorem triple_coefficient_majorant (A B C D E F G : ℝ) :
    let M := 1+|A|+|B|+|C|+|D|+|E|+|F|+|G|
    1 ≤ M ∧ A ≤ M ∧ B ≤ M ∧ C ≤ M ∧ D ≤ M ∧ E ≤ M ∧ F ≤ M ∧ G ≤ M := by
  dsimp only
  have ha := abs_nonneg A
  have hb := abs_nonneg B
  have hc := abs_nonneg C
  have hd := abs_nonneg D
  have he := abs_nonneg E
  have hf := abs_nonneg F
  have hg := abs_nonneg G
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · linarith
  · linarith only [le_abs_self A,hb,hc,hd,he,hf,hg]
  · linarith only [le_abs_self B,ha,hc,hd,he,hf,hg]
  · linarith only [le_abs_self C,ha,hb,hd,he,hf,hg]
  · linarith only [le_abs_self D,ha,hb,hc,he,hf,hg]
  · linarith only [le_abs_self E,ha,hb,hc,hd,hf,hg]
  · linarith only [le_abs_self F,ha,hb,hc,hd,he,hg]
  · linarith only [le_abs_self G,ha,hb,hc,hd,he,hf]

private theorem triple_apply_chart {S : SeqDom} {G : GaugeGroup N} (hG : G.LieInput)
    (L : ℕ) (hSL : S.L = L) (ΩD : Set (Tor (ellT S.L S.mT)))
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (U : Config N (SequenceAverages.N0 S)) (X : E → Form1 N (SequenceAverages.N0 S))
    (s : E → Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S))
    (op : E → RetainedTripleOperators hG ΩD) (q₀ : E) (hParam : RetainedTripleParametersAnalytic hG ΩD q₀ X s op)
    {β B θ δ ε r η C₂ C₃ C_Q C_K e Csum γ c₄ k k' a P C C₇ : ℝ}
    (hB : 1 ≤ B) (hθ : 0 < θ) (hδ : 0 < δ) (hθδ : θ ≤ δ/8)
    (hr : 0 < r) (hη : 0 < η) (hηε : η ≤ ε)
    (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃) (hCQ : 0 ≤ C_Q) (hCK : 0 ≤ C_K)
    (he : 0 ≤ e) (heh : e ≤ 1/2) (ha : 0 < a) (hγ : 0 ≤ γ) (hCsum : 0 ≤ Csum)
    (hP : 0 ≤ P) (hC₀ : 0 ≤ C) (hC₇ : C ≤ C₇)
    (hCap : 16*(B*P)*a ≤ 1) (hCapγ : P*γ ≤ 1/4) (hCapL : 4*(B*P)*a ≤ 1)
    (hCc₁ : 2*P ≤ C) (hCc₂ : 8*(B*P) ≤ C) (hCc₃ : 2*P*γ+1 ≤ C) (hCl₇ : P ≤ C₇)
    (hCᵥ : 2*B*(1+C*γ+C*a) ≤ C₇) (hC𝒻 : 2*(1+C*a/4) ≤ C₇)
    (hASmall : 4*(3*(4*a)) ≤ (48*Real.sqrt N)⁻¹/(2*L))
    (hRSmall : (L : ℝ)*(3*(4*a)) < r) (hTSmall : (L : ℝ)*(3*(4*a)) ≤ η/8)
    (hSum : ∀ c : Bp S, (∑ y : Bp S, Real.exp (-((θ/2)*dB S y c))) ≤ Csum) :
    let V (q : E) := AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) (X q))
    let J (q : E) := retainedTripleSource (V q) (s q)
    let EL := (L : ℝ)^3*Real.exp (δ*L)
    let κ := (C₂+1)*(L : ℝ)^2
    let κ' := (C₃+1)*(L : ℝ)*EL
    let R := retainedLinearisingRadius L r κ κ' (B*Real.sqrt N)
    let R₀ := retainedLinearisingRadius L c₄ k k' B
    let BT := 4*(N : ℝ)*B*Real.sqrt N*Csum
    let K₁ := 16*(N : ℝ)*(EL*(C_K*(3*L)))
    let Ku₁ := 16*(N : ℝ)*C_K*L
    let Csrc := retainedTripleSourceConstants N L θ δ κ κ' η C_Q C_K e Csum B (4*a) γ
    4*a ≤ R₀ → R₀ < R → 2*κ*R₀ ≤ 1 →
    κ*(B*Real.sqrt N)*(4*a) ≤ 1 → BT*(Ku₁*(3*(4*a))) ≤ 1/2 → BT*(K₁*(4*a)) ≤ 1/2 →
    Csrc.1 ≤ P → Csrc.2.1 ≤ P → Csrc.2.2 ≤ P →
    (1+B*(12*κ'*a))*((C+1)*B) ≤ C₇ → (1+B*(12*κ'*a))*2 ≤ C₇ →
    (∀ᶠ q in 𝓝 q₀, RetainedTripleRegionalChart hG ΩD U (X q) δ ε r η C₂ C₃ C_Q C_K e ∧
      RetainedTripleOperatorBounds hG ΩD (V q) (op q) β B θ ∧
      RetainedPairDivergenceWitness G (V q) (J q) β γ (s q).1 (s q).2.1 (s q).2.2) →
    RetainedTripleFixedPointsAt hG ΩD U q₀ X s op β B θ γ c₄ k k' a C₇ := by
  subst L
  exact retained_triple_fixed_points_at_of_budget (β := β) (B := B) (θ := θ) (δ := δ)
    (ε := ε) (r := r) (η := η) (C₂ := C₂) (C₃ := C₃) (C_Q := C_Q) (C_K := C_K)
    (e := e) (Csum := Csum) (γ := γ) (c₄ := c₄) (k := k) (k' := k') (a := a)
    (Cq := P) (Cl := P) (K := P) (C := C) (C₇ := C₇) hG ΩD U X s op q₀ hParam
    hB hθ hδ hθδ hr hη hηε hC₂ hC₃ hCQ hCK he heh ha hγ hCsum hP hP hP hC₀ hC₇
    hCap hCapγ hCapL hCc₁ hCc₂ hCc₃ hCl₇ hCᵥ hC𝒻 hASmall hRSmall hTSmall hSum

private theorem triple_fixed_budget {M B γ a k' C₇ : ℝ} (hM : 1 ≤ M) (hB : 1 ≤ B)
    (ha : 0 < a) (hMκ' : k' ≤ M) (hC₇' : 64*(M*B^7) = C₇)
    (hScale : ∀ j : ℕ, j ≤ 3 → 16*M*B^j*a ≤ 1)
    (hGcap : ∀ j : ℕ, j ≤ 7 → M*B^j*γ ≤ 1/16) :
    let P := M*B^2
    let C := 8*M*B^3
    16*(B*P)*a ≤ 1 ∧ P*γ ≤ 1/4 ∧ 4*(B*P)*a ≤ 1 ∧
    2*P ≤ C ∧ 8*(B*P) ≤ C ∧ 2*P*γ+1 ≤ C ∧ P ≤ C₇ ∧
    2*B*(1+C*γ+C*a) ≤ C₇ ∧ 2*(1+C*a/4) ≤ C₇ ∧
    (1+B*(12*k'*a))*((C+1)*B) ≤ C₇ ∧ (1+B*(12*k'*a))*2 ≤ C₇ := by
  intro P C
  have hM₀ : 0 < M := zero_lt_one.trans_le hM
  have hB₀ : 0 < B := zero_lt_one.trans_le hB
  have hB₃ : 1 ≤ B^3 := one_le_pow₀ hB
  have hCa : C*a ≤ 1/2 := by
    have h := hScale 3 le_rfl
    dsimp only [C]
    linarith only [h]
  have hPγ : P*γ ≤ 1/16 := hGcap 2 (by norm_num)
  have hCγ : C*γ ≤ 1/2 := by
    have h : M*B^3*γ ≤ 1/16 := hGcap 3 (by norm_num)
    dsimp only [C]
    linarith only [show 8*M*B^3*γ = 8*(M*B^3*γ) by ring,h]
  have hP : 0 ≤ P := by dsimp only [P]; positivity
  have hPcap : 16*(B*P)*a ≤ 1 :=
    (show 16*(B*P)*a = 16*M*B^3*a by dsimp only [P]; ring).trans_le (hScale 3 le_rfl)
  have hPcapL : 4*(B*P)*a ≤ 1 := by
    have hpos : 0 ≤ (B*P)*a := by positivity
    linarith only [hPcap,hpos]
  have hPc₁ : 2*P ≤ C := by
    have h := (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB (by norm_num : 2 ≤ 3)) hM₀.le)
    exact (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 2)).trans
      (by dsimp only [C]; nlinarith only [show 0 ≤ M*B^3 by positivity])
  have hPc₂ : 8*(B*P) ≤ C := le_of_eq (by dsimp only [P,C]; ring)
  have hM₃ : 1 ≤ M*B^3 := one_le_mul_of_one_le_of_one_le hM hB₃
  have hCc₃ : 2*P*γ+1 ≤ C := by
    dsimp only [C]
    nlinarith only [hPγ,hM₃]
  have hP₇ : P ≤ C₇ := by
    rw [← hC₇']
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB (by norm_num : 2 ≤ 7)) hM₀.le).trans
      (le_mul_of_one_le_left (by positivity) (by norm_num))
  have hCᵥ : 2*B*(1+C*γ+C*a) ≤ C₇ := by
    have h := mul_le_mul_of_nonneg_left (show 1+C*γ+C*a ≤ 2 by linarith only [hCγ,hCa])
      (show 0 ≤ 2*B by positivity)
    have hB₇' : B ≤ M*B^7 := (show B ≤ B^7 from by
      simpa only [pow_one] using (pow_le_pow_right₀ hB (by norm_num : 1 ≤ 7))).trans
      (le_mul_of_one_le_left (by positivity) hM)
    exact h.trans ((show (2*B)*2 = 4*B by ring).trans_le
      ((mul_le_mul_of_nonneg_left hB₇' (by norm_num : (0 : ℝ) ≤ 4)).trans
        ((mul_le_mul_of_nonneg_right (by norm_num : (4 : ℝ) ≤ 64) (by positivity)).trans_eq hC₇')))
  have hM₇ : 1 ≤ M*B^7 := one_le_mul_of_one_le_of_one_le hM (one_le_pow₀ hB)
  have hC𝒻 : 2*(1+C*a/4) ≤ C₇ := by rw [← hC₇']; linarith only [hCa,hM₇]
  have hDerivative : 1+B*(12*k'*a) ≤ 2 := by
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hMκ' hB₀.le)
      (show 0 ≤ 12*a by positivity)
    have hs : 16*M*B*a ≤ 1 := by simpa only [pow_one] using hScale 1 (by norm_num)
    nlinarith only [h,hs]
  have hCd : (1+B*(12*k'*a))*((C+1)*B) ≤ C₇ := by
    have hCB : (C+1)*B ≤ 9*M*B^4 := by
      have h := mul_le_mul_of_nonneg_right (show C+1 ≤ 9*(M*B^3) by dsimp only [C]; linarith only [hM₃]) hB₀.le
      exact h.trans_eq (by ring)
    have hB₄ : B^4 ≤ B^7 := pow_le_pow_right₀ hB (by norm_num)
    have hb : 2*(9*M*B^4) ≤ C₇ :=
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hB₄ (by positivity : 0 ≤ 9*M)) (by norm_num : (0 : ℝ) ≤ 2)).trans
        (by rw [← hC₇']; nlinarith only [show 0 ≤ M*B^7 by positivity])
    exact (mul_le_mul hDerivative hCB (by positivity) (by norm_num)).trans hb
  have hCf : (1+B*(12*k'*a))*2 ≤ C₇ := (mul_le_mul_of_nonneg_right hDerivative (by norm_num)).trans
    (by rw [← hC₇']; linarith only [hM₇])
  exact ⟨hPcap,hPγ.trans (by norm_num),hPcapL,hPc₁,hPc₂,hCc₃,hP₇,hCᵥ,hC𝒻,hCd,hCf⟩

/-- The regional thresholds can be shared by all Hölder exponents. -/
def RetainedTripleFixedPointsUniformExponentsTheorem {G : GaugeGroup N} (hG : G.LieInput) (L : ℕ) (θ : ℝ) : Prop :=
  ∃ cPair cAvg c₆ cTr CTr : ℝ,
    0 < cPair ∧ 0 < cAvg ∧ 0 < c₆ ∧ 0 < cTr ∧ 0 < CTr ∧
    ∀ (β B : ℝ), 1 ≤ B →
      ∃ c₄ κ κ' a₅ C₇ : ℝ,
        0 < c₄ ∧ 0 < κ ∧ 0 < κ' ∧ 0 < a₅ ∧ 1 ≤ C₇ ∧
        cTr / B^3 ≤ a₅ ∧ C₇ ≤ CTr * B^7 ∧ 4 * a₅ ≤ retainedLinearisingRadius L c₄ κ κ' B ∧
        ∀ (S : SeqDom), S.L = L →
        ∀ (ΩD : Set (Tor (ellT S.L S.mT))) (U : Config N (SequenceAverages.N0 S))
          (P : RetainedPropagatorCorollaryParameters S.L) (θb ϱ α₀ α₁ εp γ : ℝ),
          θ ≤ P.rate / 8 → S.toContSeq.r1 (1 / 2) θ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
          0 ≤ γ → γ ≤ 1 / C₇ →
          ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] (q₀ : E),
          ∀ (X : E → Form1 N (SequenceAverages.N0 S))
            (s : E → Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) ×
              Form1 N (SequenceAverages.N0 S)) (op : E → RetainedTripleOperators (S := S) hG ΩD),
            let V (q : E) := AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) (X q))
            RetainedTripleParametersAnalytic (S := S) hG ΩD q₀ X s op →
            (∀ᶠ q in 𝓝 q₀,
              RetainedTriplePairBackground (G := G) ΩD U (X q) P cPair cAvg c₆ θb ϱ α₀ α₁ εp ∧
              RetainedPairDivergenceWitness (S := S) G (V q) (retainedTripleSource (V q) (s q))
                β γ (s q).1 (s q).2.1 (s q).2.2 ∧ RetainedTripleOperatorBounds hG ΩD (V q) (op q) β B θ) →
            RetainedTripleFixedPointsAt hG ΩD U q₀ X s op β B θ γ c₄ κ κ' a₅ C₇

/-- The functions of a physical triple, with the common radius and
the quantitative bounds uniform in the supported domain and background. -/
theorem retained_triple_fixed_points_uniform_exponents (G : GaugeGroup N) (hG : G.LieInput)
    (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set Matˣ))
    (L : ℕ) (hL : 3 ≤ L) {θ : ℝ} (hθ : 0 < θ) : RetainedTripleFixedPointsUniformExponentsTheorem hG L θ := by
  obtain ⟨cPair,cAvg,c₆,ε,r,η,C₂,C₃,C_Q,C_K,hPair,hAvg,hc₆,hε,hr,hη,hηε,hC₂,hC₃,hCQ,hCK,hc₆s,hRegion⟩ :=
    retained_triple_regional_uniform G hGc hG hconn L hL hθ
  let δ := 8*θ
  let e := c₆/(L : ℝ)^2
  let EL := (L : ℝ)^3*Real.exp (δ*L)
  let Csum : ℝ := 2^21*(L : ℝ)^8*Real.exp θ*(θ/2)⁻¹^4
  let κ := (C₂+1)*(L : ℝ)^2
  let κ' := (C₃+1)*(L : ℝ)*EL
  let t := Real.sqrt N
  let c₄ := r/(2*t)
  let k := 2*t^2*κ
  let k' := 2*t^2*κ'
  let Csrc := retainedTripleSourceConstants N L θ δ κ κ' η C_Q C_K e Csum 1 1 1
  let bT := 4*(N : ℝ)*t*Csum
  let b₁ := 16*(N : ℝ)*C_K*L
  let b₂ := 16*(N : ℝ)*(EL*(C_K*(3*L)))
  let K₁ := bT*(b₁*12)
  let K₂ := bT*(b₂*4)
  let M := 1+|κ*t|+|κ'|+|K₁|+|K₂|+|Csrc.1|+|Csrc.2.1|+|Csrc.2.2|
  let ρ₀ := min (c₄/(4*L)) (min (1/(4*k)) (1/(8*k')))
  let cube := (48*t)⁻¹/(2*L)
  let ρ := min (1/4) (min (r/(24*L)) (min (η/(96*L)) (min (cube/48) (ρ₀/4))))
  let cTr := min ρ (1/(16*M))
  let CTr := 64*M
  have hL₀ : 0 < L := by omega
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr hL₀
  have hL₁ : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have ht : 1 ≤ t := by
    dsimp only [t]
    rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)]
    exact_mod_cast (show 1 ≤ N from NeZero.pos N)
  have ht₀ : 0 < t := zero_lt_one.trans_le ht
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hκ : 0 < κ := by dsimp only [κ]; positivity
  have hκ' : 0 < κ' := by dsimp only [κ',EL]; positivity
  have h₄ : 0 < c₄ := by dsimp only [c₄]; positivity
  have hk : 0 < k := by dsimp only [k]; positivity
  have hk' : 0 < k' := by dsimp only [k']; positivity
  obtain ⟨hM,hMκ,hMκ',hMK₁,hMK₂,hMC₁,hMC₂,hMC₃⟩ :=
    triple_coefficient_majorant (κ*t) κ' K₁ K₂ Csrc.1 Csrc.2.1 Csrc.2.2
  have hM₀ : 0 < M := zero_lt_one.trans_le hM
  have hρ₀ : 0 < ρ₀ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hρ : 0 < ρ := lt_min (by norm_num) (lt_min (by positivity) (lt_min (by positivity)
    (lt_min (by dsimp only [cube]; positivity) (by positivity))))
  refine ⟨cPair,cAvg,c₆,cTr,CTr,hPair,hAvg,hc₆,lt_min hρ (by positivity),mul_pos (by norm_num) hM₀,?_⟩
  intro β B hB
  let a := cTr/B^3
  let C₇ := CTr*B^7
  let C := 8*M*B^3
  let P := M*B^2
  let R₀ := retainedLinearisingRadius L c₄ k k' B
  have hB₀ : 0 < B := zero_lt_one.trans_le hB
  have hB₂ : 1 ≤ B^2 := one_le_pow₀ hB
  have hB₃ : 1 ≤ B^3 := one_le_pow₀ hB
  have hB₇ : B^3 ≤ B^7 := pow_le_pow_right₀ hB (by norm_num)
  obtain ⟨ha,hC16,haρ,hScale,hCaps,hGcap⟩ := retainedTriple_scale_budget hρ hM hB
  have ha' : 0 < a := ha
  have h₇ : 16*M*B^7 ≤ C₇ := by
    dsimp only [C₇,CTr]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) hM₀.le) (by positivity)
  have hC₇ : 1 ≤ C₇ := hC16.trans h₇
  have hC₇' : 64*(M*B^7) = C₇ := by dsimp only [C₇,CTr]; ring
  have hC : C ≤ C₇ := by
    have h : C ≤ 8*(M*B^7) := by
      dsimp only [C]
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hB₇ hM₀.le) (by norm_num)
    exact (h.trans (mul_le_mul_of_nonneg_right (by norm_num : (8 : ℝ) ≤ 64) (by positivity))).trans_eq hC₇'
  have haρ' : a ≤ ρ := haρ.trans (div_le_self hρ.le hB₂)
  have hρr : ρ ≤ r/(24*L) := (min_le_right _ _).trans (min_le_left _ _)
  have hρη : ρ ≤ η/(96*L) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hρcube : ρ ≤ cube/48 := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))
  have hρR : ρ ≤ ρ₀/4 := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _)))
  have h4a : 4*a ≤ R₀ := by
    have h := mul_le_mul_of_nonneg_left (haρ.trans (div_le_div_of_nonneg_right hρR (sq_nonneg _)))
      (by norm_num : (0 : ℝ) ≤ 4)
    exact (h.trans_eq (show 4*(ρ₀/4/B^2) = ρ₀/B^2 by ring)).trans
      (retainedLinearisingRadius_lower L hL₀ h₄ hk hk' hB)
  have hR₀ : 0 ≤ R₀ := (show 0 ≤ 4*a by positivity).trans h4a
  have hrp : R₀ < retainedLinearisingRadius L r κ κ' (B*t) := by
    have h := retainedTriple_public_radius_lt L hL₀ hr hκ hκ' hB ht
    have hpos : 0 < retainedLinearisingRadius L r κ κ' (B*t) := by
      unfold retainedLinearisingRadius
      positivity
    exact h.trans_lt (by linarith only [hpos])
  have hkR : 2*κ*R₀ ≤ 1 := by
    have hR : R₀ ≤ 1/(k*(1+B)^2) := (min_le_right _ _).trans (min_le_left _ _)
    have hDen : 1 ≤ (1+B)^2 := one_le_pow₀ (by linarith only [hB])
    have hk₂ : 2*κ ≤ k := by
      dsimp only [k]
      have h := mul_le_mul_of_nonneg_left (show 1 ≤ t^2 from one_le_pow₀ ht) (show 0 ≤ 2*κ by positivity)
      linarith only [h]
    calc
      _ ≤ k*R₀ := mul_le_mul_of_nonneg_right hk₂ hR₀
      _ ≤ k*(1/(k*(1+B)^2)) := mul_le_mul_of_nonneg_left hR hk.le
      _ = 1/(1+B)^2 := by field_simp [hk.ne']
      _ ≤ _ := div_le_self zero_le_one hDen
  have hLinSmall : κ*(B*t)*(4*a) ≤ 1 := by
    have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hMκ hB₀.le) (show 0 ≤ 4*a by positivity)
    have hs : 16*M*B*a ≤ 1 := by simpa only [pow_one] using hScale 1 (by norm_num)
    nlinarith only [hh,hs]
  have hK₁a : K₁*B*a ≤ 1/2 := by
    have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hMK₁ hB₀.le) ha'.le
    have hs : 16*M*B*a ≤ 1 := by simpa only [pow_one] using hScale 1 (by norm_num)
    linarith only [hh,hs]
  have hK₂a : K₂*B*a ≤ 1/2 := by
    have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hMK₂ hB₀.le) ha'.le
    have hs : 16*M*B*a ≤ 1 := by simpa only [pow_one] using hScale 1 (by norm_num)
    linarith only [hh,hs]
  refine ⟨c₄,k,k',a,C₇,h₄,hk,hk',ha',hC₇,le_rfl,le_rfl,h4a,?_⟩
  intro S hSL ΩD U P₀ θb ϱ α₀ α₁ εp γ hθP hSep hγ hγ₇ E _ _ _ q₀ X s op V hParam hBg
  have hGeo : ∀ᶠ q in 𝓝 q₀,
      RetainedTripleRegionalChart hG ΩD U (X q) δ ε r η C₂ C₃ C_Q C_K (c₆/(S.L : ℝ)^2) ∧
      RetainedTripleOperatorBounds hG ΩD (V q) (op q) β B θ ∧
      RetainedPairDivergenceWitness G (V q) (retainedTripleSource (V q) (s q)) β γ (s q).1 (s q).2.1 (s q).2.2 :=
    hBg.mono fun q hq =>
    ⟨hRegion S hSL ΩD U (X q) P₀ θb ϱ α₀ α₁ εp hq.1,hq.2.2,hq.2.1⟩
  have hγ₁₆ : γ ≤ 1/(16*M*B^7) :=
    hγ₇.trans (div_le_div_of_nonneg_left zero_le_one (by positivity) h₇)
  have hγ₁ : γ ≤ 1 := hγ₇.trans (div_le_self zero_le_one hC₇)
  obtain ⟨hPcap,hPγ,hPcapL,hPc₁,hPc₂,hCc₃,hP₇,hCᵥ,hC𝒻,hCd,hCf⟩ :=
    triple_fixed_budget hM hB ha' hMκ' hC₇' hScale (hGcap γ hγ hγ₁₆)
  have hP : 0 ≤ P := by dsimp only [P]; positivity
  have hAS : 4*(3*(4*a)) ≤ (48*Real.sqrt N)⁻¹/(2*L) := by
    change 4*(3*(4*a)) ≤ cube
    have h := mul_le_mul_of_nonneg_left (haρ'.trans hρcube) (by norm_num : (0 : ℝ) ≤ 48)
    linarith only [h]
  have hRS : (L : ℝ)*(3*(4*a)) < r := by
    have h := mul_le_mul_of_nonneg_left (haρ'.trans hρr) (show 0 ≤ 24*(L : ℝ) by positivity)
    have heq : 24*(L : ℝ)*(r/(24*L)) = r := mul_div_cancel₀ _ (by positivity)
    nlinarith only [h.trans_eq heq,hr]
  have hTS : (L : ℝ)*(3*(4*a)) ≤ η/8 := by
    have h := mul_le_mul_of_nonneg_left (haρ'.trans hρη) (show 0 ≤ 96*(L : ℝ) by positivity)
    have heq : 96*(L : ℝ)*(η/(96*L)) = η := mul_div_cancel₀ _ (by positivity)
    nlinarith only [h.trans_eq heq]
  have hSum (c : Bp S) := retainedTriple_regional_block_sum hθ hSep c
  have hSum' (c : Bp S) : (∑ y : Bp S, Real.exp (-((θ/2)*dB S y c))) ≤ Csum := by
    simpa only [hSL,Csum] using hSum c
  have he : 0 ≤ e := by dsimp only [e]; positivity
  have heh : e ≤ 1/2 := (div_le_self hc₆.le (one_le_pow₀ hL₁)).trans
    (hc₆s.trans (by norm_num))
  have hA1 : 4*a ≤ 1 := by linarith only [haρ'.trans (show ρ ≤ 1/4 from min_le_left _ _)]
  have hCsum : 0 ≤ Csum := by dsimp only [Csum]; positivity
  have hSC := retainedTriple_source_constants_le N L (θ := θ) (δ := δ)
    hκ.le hκ'.le hη hCQ hCK he hCsum hB hA1 hγ hγ₁
  let Cs := retainedTripleSourceConstants N L θ δ κ κ' η C_Q C_K e Csum B (4*a) γ
  have hSC₁ : Cs.1 ≤ P := hSC.1.trans (mul_le_mul_of_nonneg_right hMC₁ (sq_nonneg _))
  have hSC₂ : Cs.2.1 ≤ P := hSC.2.1.trans (mul_le_mul_of_nonneg_right hMC₂ (sq_nonneg _))
  have hSC₃ : Cs.2.2 ≤ P := hSC.2.2.trans (mul_le_mul_of_nonneg_right hMC₃ (sq_nonneg _))
  have hInv₀ : (4*(N : ℝ)*B*t*Csum)*(16*(N : ℝ)*C_K*L*(3*(4*a))) ≤ 1/2 :=
    (show _ = K₁*B*a by dsimp only [K₁,bT,b₁]; ring).trans_le hK₁a
  have hInv : (4*(N : ℝ)*B*t*Csum)*(16*(N : ℝ)*(EL*(C_K*(3*L)))*(4*a)) ≤ 1/2 :=
    (show _ = K₂*B*a by dsimp only [K₂,bT,b₂]; ring).trans_le hK₂a
  have hGeo' : ∀ᶠ q in 𝓝 q₀,
      RetainedTripleRegionalChart hG ΩD U (X q) δ ε r η C₂ C₃ C_Q C_K e ∧
      RetainedTripleOperatorBounds hG ΩD (V q) (op q) β B θ ∧
      RetainedPairDivergenceWitness G (V q) (retainedTripleSource (V q) (s q)) β γ (s q).1 (s q).2.1 (s q).2.2 := by
    simpa only [e,hSL] using hGeo
  exact triple_apply_chart (β := β) (B := B) (θ := θ) (δ := δ) (ε := ε) (r := r)
    (η := η) (C₂ := C₂) (C₃ := C₃) (C_Q := C_Q) (C_K := C_K) (e := e) (Csum := Csum)
    (γ := γ) (c₄ := c₄) (k := k) (k' := k') (a := a) (P := P) (C := C) (C₇ := C₇)
    hG L hSL ΩD U X s op q₀ hParam
    hB hθ hδ (by dsimp only [δ]; linarith) hr hη hηε hC₂ hC₃ hCQ hCK
    he heh ha' hγ hCsum hP (by dsimp only [C]; positivity) hC
    hPcap hPγ hPcapL hPc₁ hPc₂ hCc₃ hP₇ hCᵥ hC𝒻 hAS hRS hTS hSum'
    h4a hrp hkR hLinSmall hInv₀ hInv hSC₁ hSC₂ hSC₃ hCd hCf hGeo'
/-- The functions of a physical triple, with the common radius and
the quantitative bounds uniform in the supported domain and background. -/
theorem retained_triple_fixed_points (G : GaugeGroup N) (hG : G.LieInput)
    (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set Matˣ))
    (L : ℕ) (hL : 3 ≤ L) {β θ : ℝ} (hθ : 0 < θ) : RetainedTripleFixedPointsTheorem hG L β θ := by
  obtain ⟨cPair,cAvg,c₆,cTr,CTr,hPair,hAvg,h₆,hTr,hCtr,h⟩ :=
    retained_triple_fixed_points_uniform_exponents G hG hGc hconn L hL hθ
  exact ⟨cPair,cAvg,c₆,cTr,CTr,hPair,hAvg,h₆,hTr,hCtr,h β⟩


end

end CoreLean.WalkLocal
