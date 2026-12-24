module

public import CoreLean.RetainedTripleRadius

@[expose] public section

/-! Scalar bounds for the regional source and forcing coefficients. -/

namespace CoreLean.WalkLocal

noncomputable section

/-- The coefficients in the regional quadratic and weighted derivative
bounds and in the quadratic forcing estimate. -/
def retainedTripleSetSourceConstants (N L : ℕ) (θ δ κ η C₃ C_Q C_K c₆ Csum B a γ : ℝ) :
    ℝ × ℝ × ℝ :=
  let E := (L : ℝ)^3*Real.exp (δ*L)
  let BT := 4*(N : ℝ)*B*Real.sqrt N*Csum
  let B' := B*Real.sqrt N
  let CF := (4*Real.exp δ+252*(N : ℝ)*Real.sqrt N*L*c₆*E)*B
  let CΔ := (N : ℝ)*B'*Csum*(64+4*(252*(N : ℝ)*Real.sqrt N*L*c₆*E))
  let CJ₀ := (N : ℝ)*B'*Csum*(36+8*(L : ℝ)^2*Real.exp (6*θ))
  let CJ := CJ₀*γ
  let C₀ := 4*(56*Real.sqrt N*(L : ℝ)^3+72*(L : ℝ)^3+6*(1024*N)*(L : ℝ)^4)
  let EL := Real.exp ((θ/2)*(4+3*(L : ℝ)))
  let CN := 24*Real.sqrt N*C₀*EL
  let K₁ := 16*(N : ℝ)*(E*(C_K*(3*L)))
  let K₂ := 16*(N : ℝ)*(4*C_K*E^2)
  let Kq := 16*(N : ℝ)*(2*C_Q*E^2)
  let KD := C₃*E*(3*L)
  let K₃u := 16*(N : ℝ)*(E*(2*C_K*(3*L)^2/η))
  let K₃ := 16*(N : ℝ)*((8/η)*C_K*E^2*(3*L)*2)+Kq*(2*B'*KD)
  let CM := 3*CΔ+BT*(9*C₀*a)
  let CM' := 2*CΔ+BT*(CN*a)
  let CCu := Kq*(2*B'*κ)+K₃u+(2*K₁)*BT*K₁
  let CC := 2*(K₃+Kq*BT*K₁+(2*K₁)*BT*K₂)
  (2*κ*CF+9*C₀+Real.sqrt N*((2*K₁)*CM+CCu*CJ),
   CF*Real.sqrt N*(2*KD)+CN+Real.sqrt N*(4*K₂*CM+2*K₁*CM'+CC*CJ),
   B'*Kq*CJ₀)

theorem retainedTripleSet_source_constants_nonneg (N L : ℕ)
    {θ δ κ η C₃ C_Q C_K c₆ Csum B a γ : ℝ}
    (hκ : 0 ≤ κ) (hη : 0 < η) (hC₃ : 0 ≤ C₃) (hCQ : 0 ≤ C_Q) (hCK : 0 ≤ C_K)
    (hc₆ : 0 ≤ c₆) (hSum : 0 ≤ Csum) (hB : 0 ≤ B) (ha : 0 ≤ a) (hγ : 0 ≤ γ) :
    let C := retainedTripleSetSourceConstants N L θ δ κ η C₃ C_Q C_K c₆ Csum B a γ
    0 ≤ C.1 ∧ 0 ≤ C.2.1 ∧ 0 ≤ C.2.2 := by
  dsimp only [retainedTripleSetSourceConstants]
  exact ⟨by positivity,by positivity,by positivity⟩

/-- The local source budget has a quadratic bound in the lift constant,
uniform for normalized radii and current sizes. -/
theorem retainedTripleSet_source_constants_le (N L : ℕ)
    {θ δ κ η C₃ C_Q C_K c₆ Csum B a γ : ℝ}
    (hκ : 0 ≤ κ) (hη : 0 < η) (hC₃ : 0 ≤ C₃) (hCQ : 0 ≤ C_Q) (hCK : 0 ≤ C_K)
    (hc₆ : 0 ≤ c₆) (hSum : 0 ≤ Csum) (hB : 1 ≤ B) (ha : a ≤ 1) (hγ₀ : 0 ≤ γ) (hγ : γ ≤ 1) :
    let C := retainedTripleSetSourceConstants N L θ δ κ η C₃ C_Q C_K c₆ Csum B a γ
    let C₁ := retainedTripleSetSourceConstants N L θ δ κ η C₃ C_Q C_K c₆ Csum 1 1 1
    C.1 ≤ C₁.1*B^2 ∧ C.2.1 ≤ C₁.2.1*B^2 ∧ C.2.2 = C₁.2.2*B^2 := by
  intro C C₁
  let s := Real.sqrt N
  let E := (L : ℝ)^3*Real.exp (δ*L)
  let bT := 4*(N : ℝ)*s*Csum
  let bF := 4*Real.exp δ+252*(N : ℝ)*s*L*c₆*E
  let bΔ := (N : ℝ)*s*Csum*(64+4*(252*(N : ℝ)*s*L*c₆*E))
  let bJ := (N : ℝ)*s*Csum*(36+8*(L : ℝ)^2*Real.exp (6*θ))
  let C₀ := 4*(56*s*(L : ℝ)^3+72*(L : ℝ)^3+6*(1024*N)*(L : ℝ)^4)
  let EL := Real.exp ((θ/2)*(4+3*(L : ℝ)))
  let CN := 24*s*C₀*EL
  let K₁ := 16*(N : ℝ)*(E*(C_K*(3*L)))
  let K₂ := 16*(N : ℝ)*(4*C_K*E^2)
  let Kq := 16*(N : ℝ)*(2*C_Q*E^2)
  let KD := C₃*E*(3*L)
  let K₀u := 16*(N : ℝ)*(E*(2*C_K*(3*L)^2/η))
  let K₀ := 16*(N : ℝ)*((8/η)*C_K*E^2*(3*L)*2)
  let bM := 3*bΔ+bT*(9*C₀)
  let bM' := 2*bΔ+bT*CN
  let bu := Kq*(2*s*κ)+(2*K₁)*bT*K₁
  let bw := Kq*(2*s*KD)+Kq*bT*K₁+(2*K₁)*bT*K₂
  have hB₀ : 0 ≤ B := zero_le_one.trans hB
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hT : 0 ≤ bT := by dsimp only [bT]; positivity
  have hF : 0 ≤ bF := by dsimp only [bF,E]; positivity
  have hJ : 0 ≤ bJ := by dsimp only [bJ]; positivity
  have hΔ : 0 ≤ bΔ := by dsimp only [bΔ,E]; positivity
  have hC₀ : 0 ≤ C₀ := by dsimp only [C₀]; positivity
  have hCN : 0 ≤ CN := by dsimp only [CN,EL]; positivity
  have hK₁ : 0 ≤ K₁ := by dsimp only [K₁,E]; positivity
  have hK₂ : 0 ≤ K₂ := by dsimp only [K₂]; positivity
  have hKq : 0 ≤ Kq := by dsimp only [Kq]; positivity
  have hKD : 0 ≤ KD := by dsimp only [KD,E]; positivity
  have hK₀u : 0 ≤ K₀u := by dsimp only [K₀u,E]; positivity
  have hK₀ : 0 ≤ K₀ := by dsimp only [K₀]; positivity
  have hbu : 0 ≤ bu := by dsimp only [bu]; positivity
  have hbw : 0 ≤ bw := by dsimp only [bw]; positivity
  have hB₂ : B ≤ B^2 := (le_mul_of_one_le_right hB₀ hB).trans_eq (by ring)
  have hB₂₁ := hB.trans hB₂
  have hJγ : bJ*B*γ ≤ bJ*B := (mul_le_mul_of_nonneg_left hγ (mul_nonneg hJ hB₀)).trans_eq (mul_one _)
  have hM (p k : ℝ) (hp : 0 ≤ p) : k*B+p*B*a ≤ (k+p)*B := by
    have h := mul_le_mul_of_nonneg_left ha (mul_nonneg hp hB₀)
    linarith only [h]
  have hMu : 3*bΔ*B+bT*(9*C₀)*B*a ≤ bM*B := hM _ _ (by positivity)
  have hMw : 2*bΔ*B+bT*CN*B*a ≤ bM'*B := hM _ _ (by positivity)
  have hu : bu*B+K₀u ≤ (bu+K₀u)*B := by
    have h := mul_le_mul_of_nonneg_left hB hK₀u
    linarith only [h]
  have hw : K₀+bw*B ≤ (K₀+bw)*B := by
    have h := mul_le_mul_of_nonneg_left hB hK₀
    linarith only [h]
  have huJ : (bu*B+K₀u)*(bJ*B*γ) ≤ (bu+K₀u)*bJ*B^2 :=
    (mul_le_mul hu hJγ (by positivity) (by positivity)).trans_eq (by ring)
  have hwJ : 2*(K₀+bw*B)*(bJ*B*γ) ≤ 2*(K₀+bw)*bJ*B^2 :=
    (mul_le_mul (mul_le_mul_of_nonneg_left hw (by norm_num)) hJγ (by positivity) (by positivity)).trans_eq (by ring)
  have hScale (p q r : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) :
      p*B+q+r*B^2 ≤ (p+q+r)*B^2 := by
    have hq' := (mul_le_mul_of_nonneg_left hB₂₁ hq)
    exact (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hB₂ hp)
      ((mul_one q).symm.trans_le hq')) le_rfl).trans_eq (by ring)
  refine ⟨?_,?_,?_⟩
  · have h : C.1 ≤ (2*κ*bF+s*(2*K₁)*bM)*B+9*C₀+s*(bu+K₀u)*bJ*B^2 := by
      have he : C.1 = 2*κ*(bF*B)+9*C₀+s*((2*K₁)*(3*bΔ*B+bT*(9*C₀)*B*a)+(bu*B+K₀u)*(bJ*B*γ)) := by
        dsimp only [C,retainedTripleSetSourceConstants,bF,bΔ,bT,bu,bJ,C₀,s,K₁,Kq,K₀u,E]
        ring
      rw [he]
      exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left hMu (by positivity)) huJ) hs)).trans_eq (by ring)
    refine h.trans ((hScale _ _ _ (by dsimp only [bM]; positivity) (by positivity)).trans_eq ?_)
    dsimp only [C₁,retainedTripleSetSourceConstants,bF,bΔ,bT,bu,bJ,C₀,s,K₁,Kq,K₀u,E,bM]
    ring
  · have h : C.2.1 ≤ (bF*s*(2*KD)+s*(4*K₂*bM+2*K₁*bM'))*B+CN+s*2*(K₀+bw)*bJ*B^2 := by
      have he : C.2.1 = (bF*B)*s*(2*KD)+CN+s*(4*K₂*(3*bΔ*B+bT*(9*C₀)*B*a)+
          2*K₁*(2*bΔ*B+bT*CN*B*a)+2*(K₀+bw*B)*(bJ*B*γ)) := by
        dsimp only [C,retainedTripleSetSourceConstants,bF,bΔ,bT,bw,bJ,C₀,s,K₁,K₂,Kq,K₀,KD,E,EL,CN]
        ring
      rw [he]
      exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add
        (add_le_add (mul_le_mul_of_nonneg_left hMu (by positivity))
          (mul_le_mul_of_nonneg_left hMw (by positivity))) hwJ) hs)).trans_eq (by ring)
    refine h.trans ((hScale _ _ _ (by dsimp only [bM,bM']; positivity) hCN).trans_eq ?_)
    dsimp only [C₁,retainedTripleSetSourceConstants,bF,bΔ,bT,bw,bJ,C₀,s,K₁,K₂,Kq,K₀,KD,E,EL,CN,bM,bM']
    ring
  · dsimp only [C,C₁,retainedTripleSetSourceConstants]
    ring

end

end CoreLean.WalkLocal

