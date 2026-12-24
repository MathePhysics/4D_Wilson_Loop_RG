module

public import CoreLean.RetainedTripleRadius

@[expose] public section

/-! Growth of the quantitative source constants in the operator budget. -/

namespace CoreLean.WalkLocal

noncomputable section

/-- Numerical constants from the actual canonical source estimates. -/
def retainedTripleSourceConstants (N L : ℕ) (θ δ κ κ' η C_Q C_K e Csum B a γ : ℝ) : ℝ × ℝ × ℝ :=
  let BT := 4*(N : ℝ)*B*Real.sqrt N*Csum
  let E := (L : ℝ)^3 * Real.exp (δ*L)
  let EL := Real.exp ((θ/2)*(4+3*(L : ℝ)))
  let EG := Real.exp (θ*(4+3*(L : ℝ)))
  let D₀ := 252*(N : ℝ)*Real.sqrt N*Real.sqrt N*(L : ℝ)^3*e
  let CΔ (f : ℝ) := (N : ℝ)*(B*Real.sqrt N)*Csum*(64+4*(D₀*f))
  let CF₀ := (2+D₀*EG)*(B*Real.sqrt N)
  let CJ₀ := (N : ℝ)*(B*Real.sqrt N)*Csum*(36+8*(L : ℝ)^2*Real.exp (6*θ))
  let CJ := CJ₀*γ
  let C₀ := 4*(56*Real.sqrt N*(L : ℝ)^3+72*(L : ℝ)^3+6*(1024*N)*(L : ℝ)^4)
  let CN := 48*Real.sqrt N*C₀*EL
  let CM := BT*(9*C₀)*a+3*CΔ 1
  let CM' := BT*CN*a+4*CΔ EL
  let K₁ := 16*(N : ℝ)*(E*(C_K*(3*L)))
  let K₂ := 16*(N : ℝ)*(2*C_K*E^2*4)
  let Kq := 16*(N : ℝ)*(2*C_Q*E^2)
  let CZ := 6*κ'*(B*Real.sqrt N)
  let K₃ := 16*(N : ℝ)*((8/η)*C_K*E^2*(3*L)*4)+Kq*CZ
  let Ku₁ := 16*(N : ℝ)*C_K*L
  let Kuq := 32*(N : ℝ)*C_Q*L
  let Ku₃ := (2*(L : ℝ)/η)*Ku₁
  let Cd := 6*Ku₁
  let Cc := Kuq*(2*κ*(B*Real.sqrt N))+9*Ku₃+18*BT*Ku₁^2
  let Cq := (1+Real.sqrt N)*(2*κ*CF₀)+9*C₀+Real.sqrt N*(Cd*CM+Cc*CJ)
  let Cl := (1+Real.sqrt N)*(CF₀*(6*κ'))+CN+Real.sqrt N*
    (4*K₂*CM+2*K₁*CM'+(2*(K₃+Kq*BT*K₁+(2*K₁)*BT*K₂))*CJ)
  let CG := (B*Real.sqrt N)*Kq*CJ₀
  (Cq,Cl,CG)

private theorem triple_coefficient_linear_le_square {B p q r : ℝ} (hB : 1 ≤ B)
    (hp : 0 ≤ p) (hq : 0 ≤ q) :
    p*B+q+r*B^2 ≤ (p+q+r)*B^2 := by
  have hB₀ : 0 ≤ B := zero_le_one.trans hB
  have hb : B ≤ B^2 := by rw [pow_two]; exact le_mul_of_one_le_right hB₀ hB
  have hb' : 1 ≤ B^2 := hB.trans hb
  have hQ : q ≤ q*B^2 := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hb' hq
  exact (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hb hp) hQ) (le_refl _)).trans_eq (by ring)

/-- All three source constants grow at most quadratically in the
operator bound, with the coefficient obtained at unit bound and radius. -/
theorem retainedTriple_source_constants_le (N L : ℕ) {θ δ κ κ' η C_Q C_K e Csum B a γ : ℝ}
    (hκ : 0 ≤ κ) (hκ' : 0 ≤ κ') (hη : 0 < η) (hCQ : 0 ≤ C_Q) (hCK : 0 ≤ C_K)
    (he : 0 ≤ e) (hSum : 0 ≤ Csum) (hB : 1 ≤ B) (ha : a ≤ 1) (hγ₀ : 0 ≤ γ) (hγ : γ ≤ 1) :
    let C := retainedTripleSourceConstants N L θ δ κ κ' η C_Q C_K e Csum B a γ
    let C₁ := retainedTripleSourceConstants N L θ δ κ κ' η C_Q C_K e Csum 1 1 1
    C.1 ≤ C₁.1*B^2 ∧ C.2.1 ≤ C₁.2.1*B^2 ∧ C.2.2 ≤ C₁.2.2*B^2 := by
  intro C C₁
  let b₀ := 4*(N : ℝ)*Real.sqrt N*Csum
  let E := (L : ℝ)^3*Real.exp (δ*L)
  let EL := Real.exp ((θ/2)*(4+3*(L : ℝ)))
  let EG := Real.exp (θ*(4+3*(L : ℝ)))
  let D₀ := 252*(N : ℝ)*Real.sqrt N*Real.sqrt N*(L : ℝ)^3*e
  let bΔ (f : ℝ) := (N : ℝ)*Real.sqrt N*Csum*(64+4*(D₀*f))
  let bF := (2+D₀*EG)*Real.sqrt N
  let bJ := (N : ℝ)*Real.sqrt N*Csum*(36+8*(L : ℝ)^2*Real.exp (6*θ))
  let C₀ := 4*(56*Real.sqrt N*(L : ℝ)^3+72*(L : ℝ)^3+6*(1024*N)*(L : ℝ)^4)
  let CN := 48*Real.sqrt N*C₀*EL
  let K₁ := 16*(N : ℝ)*(E*(C_K*(3*L)))
  let K₂ := 16*(N : ℝ)*(2*C_K*E^2*4)
  let Kq := 16*(N : ℝ)*(2*C_Q*E^2)
  let K₃₀ := 16*(N : ℝ)*((8/η)*C_K*E^2*(3*L)*4)
  let b₃ := Kq*(6*κ'*Real.sqrt N)
  let Ku₁ := 16*(N : ℝ)*C_K*L
  let Kuq := 32*(N : ℝ)*C_Q*L
  let Ku₃ := (2*(L : ℝ)/η)*Ku₁
  let Cd := 6*Ku₁
  let bC := Kuq*(2*κ*Real.sqrt N)+18*b₀*Ku₁^2
  let s := Real.sqrt N
  let Pq := (1+s)*(2*κ*bF)+s*Cd*(b₀*(9*C₀)+3*bΔ 1)
  let Rq := s*(bC+9*Ku₃)*bJ
  let Pl := (1+s)*(bF*(6*κ'))+s*(4*K₂*(b₀*(9*C₀)+3*bΔ 1)+2*K₁*(b₀*CN+4*bΔ EL))
  let Rl := s*2*(K₃₀+b₃+Kq*b₀*K₁+(2*K₁)*b₀*K₂)*bJ
  have hb₀ : 0 ≤ b₀ := by dsimp only [b₀]; positivity
  have hD₀ : 0 ≤ D₀ := by dsimp only [D₀]; positivity
  have hbΔ (t : ℝ) (ht : 0 ≤ t) : 0 ≤ bΔ t := by dsimp only [bΔ]; positivity
  have hbF : 0 ≤ bF := by dsimp only [bF,EG]; positivity
  have hbJ : 0 ≤ bJ := by dsimp only [bJ]; positivity
  have hC₀ : 0 ≤ C₀ := by dsimp only [C₀]; positivity
  have hCN : 0 ≤ CN := by dsimp only [CN,EL]; positivity
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  have hK₁ : 0 ≤ K₁ := by dsimp only [K₁]; positivity
  have hK₂ : 0 ≤ K₂ := by dsimp only [K₂]; positivity
  have hKq : 0 ≤ Kq := by dsimp only [Kq]; positivity
  have hK₃₀ : 0 ≤ K₃₀ := by dsimp only [K₃₀]; positivity
  have hb₃ : 0 ≤ b₃ := by dsimp only [b₃]; positivity
  have hKu₁ : 0 ≤ Ku₁ := by dsimp only [Ku₁]; positivity
  have hKuq : 0 ≤ Kuq := by dsimp only [Kuq]; positivity
  have hKu₃ : 0 ≤ Ku₃ := by dsimp only [Ku₃]; positivity
  have hCd : 0 ≤ Cd := by dsimp only [Cd]; positivity
  have hbC : 0 ≤ bC := by dsimp only [bC]; positivity
  have hS : 0 ≤ s := Real.sqrt_nonneg _
  have hB₀ : 0 ≤ B := zero_le_one.trans hB
  have hJ : bJ*B*γ ≤ bJ*B :=
    (mul_le_mul_of_nonneg_left hγ (mul_nonneg hbJ hB₀)).trans_eq (mul_one _)
  have hM (p k : ℝ) (hp : 0 ≤ p) : p*B*a+k*B ≤ (p+k)*B := by
    have h := mul_le_mul_of_nonneg_left ha (mul_nonneg hp hB₀)
    linarith only [h]
  have hqc : bC*B+9*Ku₃ ≤ (bC+9*Ku₃)*B := by
    have h := mul_le_mul_of_nonneg_left hB (show 0 ≤ 9*Ku₃ by positivity)
    linarith only [h]
  have hkl : K₃₀+b₃*B+Kq*(b₀*B)*K₁+(2*K₁)*(b₀*B)*K₂ ≤
      (K₃₀+b₃+Kq*b₀*K₁+(2*K₁)*b₀*K₂)*B := by
    have h := mul_le_mul_of_nonneg_left hB hK₃₀
    linarith only [h]
  have eqQ : C.1 = (1+s)*(2*κ*(bF*B))+9*C₀+s*
      (Cd*((b₀*(9*C₀))*B*a+(3*bΔ 1)*B)+(bC*B+9*Ku₃)*(bJ*B*γ)) := by
    dsimp only [C,retainedTripleSourceConstants,E,EL,EG,D₀,b₀,bΔ,bF,bJ,C₀,Ku₁,Kuq,Ku₃,Cd,bC,s]; ring
  have eqL : C.2.1 = (1+s)*(bF*B*(6*κ'))+CN+s*
      (4*K₂*((b₀*(9*C₀))*B*a+(3*bΔ 1)*B)+2*K₁*((b₀*CN)*B*a+(4*bΔ EL)*B)+
        2*(K₃₀+b₃*B+Kq*(b₀*B)*K₁+(2*K₁)*(b₀*B)*K₂)*(bJ*B*γ)) := by
    dsimp only [C,retainedTripleSourceConstants,E,EL,EG,D₀,b₀,bΔ,bF,bJ,C₀,CN,K₁,K₂,Kq,K₃₀,b₃,s]; ring
  have eqQ₁ : C₁.1 = Pq+9*C₀+Rq := by
    dsimp only [C₁,retainedTripleSourceConstants,E,EL,EG,D₀,b₀,bΔ,bF,bJ,C₀,Ku₁,Kuq,Ku₃,Cd,bC,s,Pq,Rq]; ring
  have eqL₁ : C₁.2.1 = Pl+CN+Rl := by
    dsimp only [C₁,retainedTripleSourceConstants,E,EL,EG,D₀,b₀,bΔ,bF,bJ,C₀,CN,K₁,K₂,Kq,K₃₀,b₃,s,Pl,Rl]; ring
  have hPq : 0 ≤ Pq := by dsimp only [Pq]; positivity [hbΔ 1 zero_le_one]
  have hPl : 0 ≤ Pl := by dsimp only [Pl]; positivity [hbΔ 1 zero_le_one,hbΔ EL (Real.exp_nonneg _)]
  refine ⟨?_,?_,?_⟩
  · rw [eqQ,eqQ₁]
    have hT := mul_le_mul_of_nonneg_left (hM (b₀*(9*C₀)) (3*bΔ 1) (by positivity)) hCd
    have hQ := mul_le_mul hqc hJ (by positivity) (by positivity)
    have h := mul_le_mul_of_nonneg_left (add_le_add hT hQ) hS
    exact (((add_le_add (le_refl ((1+s)*(2*κ*(bF*B))+9*C₀)) h).trans_eq
      (show _ = Pq*B+9*C₀+Rq*B^2 by dsimp only [Pq,Rq]; ring)).trans
      (triple_coefficient_linear_le_square hB hPq (by positivity)))
  · rw [eqL,eqL₁]
    have hT := mul_le_mul_of_nonneg_left (hM (b₀*(9*C₀)) (3*bΔ 1) (by positivity))
      (show 0 ≤ 4*K₂ by positivity)
    have hT' := mul_le_mul_of_nonneg_left (hM (b₀*CN) (4*bΔ EL) (by positivity))
      (show 0 ≤ 2*K₁ by positivity)
    have hL := mul_le_mul (mul_le_mul_of_nonneg_left hkl (by norm_num : (0 : ℝ) ≤ 2))
      hJ (by positivity) (by positivity)
    have h := mul_le_mul_of_nonneg_left (add_le_add (add_le_add hT hT') hL) hS
    exact (((add_le_add (le_refl ((1+s)*(bF*B*(6*κ'))+CN)) h).trans_eq
      (show _ = Pl*B+CN+Rl*B^2 by dsimp only [Pl,Rl]; ring)).trans
      (triple_coefficient_linear_le_square hB hPl hCN))
  · exact le_of_eq (by dsimp only [C,C₁,retainedTripleSourceConstants]; ring)

end

end CoreLean.WalkLocal
