module

public import CoreLean.GD26b

@[expose] public section

/-! # `lem:g-walks`: the constants of the families of the factors

Each constant of the families of the factors of `R_G` is `a₀^k` times a number which does not depend on `a₀`, and
the constants of `𝒵^P_□`, `ρ₁`, `𝒵^u_□`, `𝒯⁵_□` are moreover at most such a number divided by `M_w = L^{m_M}`:
`K_C a₀⁴ = 2/ξ` (`KcC_a0`) cancels the powers of `a₀`, and `e^{-r(M_w/L³ - 2)} ≤ e^{2r}L³/(rM_w)`.
* `exp_shift_gen`, `gwAConst_eq`, `gwBConst_eq`, `zPConst_le`, `aK_eq`, `rho1Const_le`, `zUConst_le'`,
  `t5Const_le`, `gwA_eq`, `gwB_eq`, `gwGbE_le`, `gwCbLn`, `gwCb_eq`, `ffKn`, `ffK_eq`, `ffB0_eq`. -/

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SFBounds WalkBridge SequenceOperators WalkLocal PartitionUnity SmallFieldBlocks
  SmallFieldDecay CompressedInverse WalkIdentities

variable (S : SeqDom) (N : ℕ)

local notation "X" => ((S.L : ℝ) ^ S.mM)
local notation "a" => SequenceAverages.a0 S

lemma exp_shift_gen {r Y L : ℝ} (hr : 0 < r) (hY : 0 < Y) (hL : 0 < L) :
    Real.exp (-(r * (Y / L ^ 3 - 2))) ≤ Real.exp (2 * r) * (L ^ 3 / r) / Y := by
  have hy : 0 < r * (Y / L ^ 3) := by positivity
  have e1 : -(r * (Y / L ^ 3 - 2)) = 2 * r + -(r * (Y / L ^ 3)) := by ring
  rw [e1, Real.exp_add, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ((exp_neg_le_inv hy).trans (le_of_eq ?_)) (Real.exp_pos _).le
  field_simp

lemma gwAConst_eq (Kg δ : ℝ) :
    gwAConst (N := N) S Kg δ = a * (2 * Real.sqrt N * Kg * (S.L : ℝ) ^ 2 * Real.exp (4 * (7 / 8 * δ))) := by
  unfold gwAConst
  ring

lemma aK_eq : a ^ 4 * KcC S N = 2 / xiC N := by
  rw [mul_comm]
  exact KcC_a0 S N

lemma gwBConst_eq (c nA : ℝ) :
    gwBConst (N := N) S c (a * nA) (KcC S N) =
      a * (c * (S.L : ℝ) ^ 4 * (nA * (Real.sqrt N * (2 / xiC N) * 2))) := by
  unfold gwBConst
  rw [← aK_eq S N]
  ring

lemma zPConst_le {Bs δ : ℝ} (hBs : 0 ≤ Bs) (hδ : 0 < δ) :
    zPConst S Bs δ ≤ 32 * (Bs * Real.exp (6 * (7 / 8 * δ)) * 2) *
      (Real.exp (2 * (7 / 8 * δ / 2)) * ((S.L : ℝ) ^ 3 / (7 / 8 * δ / 2))) / X := by
  have hL : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have hX : (0 : ℝ) < X := by positivity
  have h := exp_shift_gen (r := 7 / 8 * δ / 2) (by positivity) hX hL
  unfold zPConst
  calc 32 * (Bs * Real.exp (6 * (7 / 8 * δ)) * 2) *
        Real.exp (-(7 / 8 * δ / 2 * ((S.L : ℝ) ^ S.mM / (S.L : ℝ) ^ 3 - 2)))
      ≤ 32 * (Bs * Real.exp (6 * (7 / 8 * δ)) * 2) *
        (Real.exp (2 * (7 / 8 * δ / 2)) * ((S.L : ℝ) ^ 3 / (7 / 8 * δ / 2)) / X) := by gcongr
    _ = _ := by ring

lemma rho1Const_le :
    rho1Const S N ≤ (S.toContSeq).c1 1 (dirichletBlockRate S N) * (S.L : ℝ) ^ 4 *
      (4 * Real.sqrt N ^ 2 * (S.toContSeq).c1 1 (dirichletBlockRate S N) * (S.L : ℝ) ^ 2 *
        (Real.sqrt N * max 0 (scalarValueCoeff S N (dsf0 S))) ^ 2 * (Real.sqrt N * (2 / xiC N)) *
        (2 * (S.L : ℝ) ^ 3 / thetaC S N)) / X := by
  have hL : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have hX : (0 : ℝ) < X := by positivity
  have hθ := thetaC_pos S N
  have hc := c1_nonneg (S := S) 1 (dirichletBlockRate S N)
  have hxi : 0 < xiC N := by unfold xiC; positivity
  have he : Real.exp (-(thetaC S N / 2 * ((S.L : ℝ) ^ S.mM / (S.L : ℝ) ^ 3))) ≤
      2 * (S.L : ℝ) ^ 3 / thetaC S N / X := by
    have hy : 0 < thetaC S N / 2 * ((S.L : ℝ) ^ S.mM / (S.L : ℝ) ^ 3) := by positivity
    refine (exp_neg_le_inv hy).trans (le_of_eq ?_)
    field_simp
  have heq : rho1Const S N = (S.toContSeq).c1 1 (dirichletBlockRate S N) * (S.L : ℝ) ^ 4 *
      (4 * Real.sqrt N ^ 2 * (S.toContSeq).c1 1 (dirichletBlockRate S N) * (S.L : ℝ) ^ 2 *
        (Real.sqrt N * max 0 (scalarValueCoeff S N (dsf0 S))) ^ 2 * (Real.sqrt N * (2 / xiC N)) *
        Real.exp (-(thetaC S N / 2 * ((S.L : ℝ) ^ S.mM / (S.L : ℝ) ^ 3)))) := by
    unfold rho1Const xlConst
    rw [← aK_eq S N]
    ring
  rw [heq]
  calc _ ≤ (S.toContSeq).c1 1 (dirichletBlockRate S N) * (S.L : ℝ) ^ 4 *
      (4 * Real.sqrt N ^ 2 * (S.toContSeq).c1 1 (dirichletBlockRate S N) * (S.L : ℝ) ^ 2 *
        (Real.sqrt N * max 0 (scalarValueCoeff S N (dsf0 S))) ^ 2 * (Real.sqrt N * (2 / xiC N)) *
        (2 * (S.L : ℝ) ^ 3 / thetaC S N / X)) := by gcongr
    _ = _ := by ring

lemma zUConst_le' {Cl bG nG c θ : ℝ} (hCl : 0 ≤ Cl) (hbG : 0 ≤ bG) (hG : bG ≤ nG) (hc : 0 ≤ c) (hθ : 0 < θ) :
    zUConst S Cl bG c θ ≤ 32 * (Cl * nG * (S.L : ℝ) ^ 2 * Real.exp θ * c * Real.exp (6 * (θ / 2))) *
      (S.L : ℝ) ^ 2 * (Real.exp (θ / 2) * (4 * (S.L : ℝ) ^ 3 / θ)) / X := by
  have hL : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have hX : (0 : ℝ) < X := by positivity
  have h := exp_shift_le hθ hX hL
  have hnG : 0 ≤ nG := hbG.trans hG
  unfold zUConst
  calc 32 * (Cl * bG * (S.L : ℝ) ^ 2 * Real.exp θ * c * Real.exp (6 * (θ / 2))) *
        Real.exp (-(θ / 2 / 2 * ((S.L : ℝ) ^ S.mM / (S.L : ℝ) ^ 3 - 2))) * (S.L : ℝ) ^ 2
      ≤ 32 * (Cl * nG * (S.L : ℝ) ^ 2 * Real.exp θ * c * Real.exp (6 * (θ / 2))) *
        (Real.exp (θ / 2) * (4 * (S.L : ℝ) ^ 3 / θ) / X) * (S.L : ℝ) ^ 2 := by gcongr
    _ = _ := by ring

/-- **The constant of `𝒯⁵_□` is `a₀` times a number depending on `L` divided by `M_w`.** -/
lemma t5Const_le {LT d g cT ρ bG cS : ℝ} (hLT : 0 ≤ LT) (hd : 0 ≤ d) (hg : 0 ≤ g) (hcT : 0 ≤ cT) (hρ : 0 < ρ)
    (hbG : 0 ≤ bG) (hcS : 0 ≤ cS) :
    t5Const S N LT (a ^ 2 * g) (a ^ 2 * d) (KcC S N) cT ρ bG cS ≤ a *
      ((cT * LT ^ 2 * (d * 2 * (cT * LT ^ 2 * (Real.sqrt N * (2 / xiC N) * (2 * g)) *
          (32 * (S.L : ℝ) ^ 3 / ρ))) +
        cT * LT ^ 2 * (d * 2 * (cT * LT ^ 2 * (Real.sqrt N * (2 / xiC N) * (2 * g *
          (16 * (S.L : ℝ) ^ 3 / ρ)))))) * LT * Real.exp (2 * (ρ / 2 / 2 / 2)) * (bG * cS) / X) := by
  have hL : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have hX : (0 : ℝ) < X := by positivity
  have ha := SequenceAverages.a0_pos S
  have hxi : 0 < xiC N := by unfold xiC; positivity
  have e1 : Real.exp (-(ρ / 2 / 2 * (1 / 8 * (S.L : ℝ) ^ S.mM / (S.L : ℝ) ^ 3))) ≤
      32 * (S.L : ℝ) ^ 3 / ρ / X := by
    have hy : 0 < ρ / 2 / 2 * (1 / 8 * (S.L : ℝ) ^ S.mM / (S.L : ℝ) ^ 3) := by positivity
    refine (exp_neg_le_inv hy).trans (le_of_eq ?_)
    field_simp
    ring
  have e2 : Real.exp (-(ρ / 2 * (1 / 8 * (S.L : ℝ) ^ S.mM / (S.L : ℝ) ^ 3))) ≤
      16 * (S.L : ℝ) ^ 3 / ρ / X := by
    have hy : 0 < ρ / 2 * (1 / 8 * (S.L : ℝ) ^ S.mM / (S.L : ℝ) ^ 3) := by positivity
    refine (exp_neg_le_inv hy).trans (le_of_eq ?_)
    field_simp
    ring
  have heq : t5Const S N LT (a ^ 2 * g) (a ^ 2 * d) (KcC S N) cT ρ bG cS = a *
      ((cT * LT ^ 2 * (d * 2 * (cT * LT ^ 2 * (Real.sqrt N * (2 / xiC N) * (2 * g)) *
          Real.exp (-(ρ / 2 / 2 * (1 / 8 * (S.L : ℝ) ^ S.mM / (S.L : ℝ) ^ 3))))) +
        cT * LT ^ 2 * (d * 2 * (cT * LT ^ 2 * (Real.sqrt N * (2 / xiC N) * (2 * g *
          Real.exp (-(ρ / 2 * (1 / 8 * (S.L : ℝ) ^ S.mM / (S.L : ℝ) ^ 3)))))))) * LT *
        Real.exp (2 * (ρ / 2 / 2 / 2)) * (bG * cS)) := by
    unfold t5Const
    rw [← aK_eq S N]
    ring
  rw [heq]
  refine mul_le_mul_of_nonneg_left ?_ ha.le
  calc _ ≤ (cT * LT ^ 2 * (d * 2 * (cT * LT ^ 2 * (Real.sqrt N * (2 / xiC N) * (2 * g)) *
          (32 * (S.L : ℝ) ^ 3 / ρ / X))) +
        cT * LT ^ 2 * (d * 2 * (cT * LT ^ 2 * (Real.sqrt N * (2 / xiC N) * (2 * g *
          (16 * (S.L : ℝ) ^ 3 / ρ / X)))))) * LT * Real.exp (2 * (ρ / 2 / 2 / 2)) * (bG * cS) := by gcongr
    _ = _ := by ring

lemma gwA_eq (KoW CW' Koₜ Cₜ ε : ℝ) :
    WalkLocal.gwA S N KoW CW' Koₜ Cₜ ε = a ^ 2 * gwKv S N KoW CW' Koₜ Cₜ ε := by
  unfold WalkLocal.gwA gwKv
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ a ^ 2)]

lemma gwB_eq (KoW CW' Koₜ Cₜ ε : ℝ) :
    WalkLocal.gwB S N KoW CW' Koₜ Cₜ ε = a * gwKg S N KoW CW' Koₜ Cₜ ε := by
  unfold WalkLocal.gwB gwKg
  rw [abs_mul, abs_of_nonneg (SequenceAverages.a0_pos S).le]

/-- **The constant of `𝒢_□`** is at most a number depending on `L` only. -/
lemma gwGbE_le (e m' : ℕ) {Kh κ : ℝ} (hKh : 0 ≤ Kh) (KoW CW' Koₜ Cₜ KoW₂ CW'₂ Koₜ₂ Cₜ₂ ε : ℝ) :
    gwGbE S N e m' Kh (WalkLocal.gwA S N KoW CW' Koₜ Cₜ ε) (WalkLocal.gwB S N KoW₂ CW'₂ Koₜ₂ Cₜ₂ ε) κ ≤
      4 * (4 * (4 * (2 * (Real.sqrt N * gwKg S N KoW₂ CW'₂ Koₜ₂ Cₜ₂ ε * Real.exp (2 * κ) * 2) * S.L *
        ((S.L : ℝ) * Real.exp κ) + Kh * (Real.sqrt N * gwKv S N KoW CW' Koₜ Cₜ ε * Real.exp (2 * κ) * 2)) *
          Real.exp (2 * κ))) := by
  have ha := SequenceAverages.a0_pos S
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hlog : 0 ≤ Real.log S.L := Real.log_nonneg hL1
  have hn : (1 : ℝ) ≤ (((S.L ^ (e - m') * S.L ^ m' : ℕ)) : ℝ) := by
    have : 1 ≤ S.L ^ (e - m') * S.L ^ m' := Nat.mul_pos (pow_pos S.Lpos _) (pow_pos S.Lpos _)
    exact_mod_cast this
  have hexp : Real.exp (Real.log S.L / (((S.L ^ (e - m') * S.L ^ m' : ℕ)) : ℝ) + κ) ≤ (S.L : ℝ) * Real.exp κ := by
    rw [Real.exp_add]
    gcongr
    calc Real.exp (Real.log S.L / (((S.L ^ (e - m') * S.L ^ m' : ℕ)) : ℝ)) ≤ Real.exp (Real.log S.L) := by
          gcongr
          exact div_le_self hlog hn
      _ = S.L := Real.exp_log (by positivity)
  have hKv : 0 ≤ gwKv S N KoW CW' Koₜ Cₜ ε := abs_nonneg _
  have hKg : 0 ≤ gwKg S N KoW₂ CW'₂ Koₜ₂ Cₜ₂ ε := abs_nonneg _
  have heq : gwGbE S N e m' Kh (WalkLocal.gwA S N KoW CW' Koₜ Cₜ ε) (WalkLocal.gwB S N KoW₂ CW'₂ Koₜ₂ Cₜ₂ ε) κ =
      4 * (4 * (4 * (2 * (Real.sqrt N * gwKg S N KoW₂ CW'₂ Koₜ₂ Cₜ₂ ε * Real.exp (2 * κ) * 2) * S.L *
        Real.exp (Real.log S.L / (((S.L ^ (e - m') * S.L ^ m' : ℕ)) : ℝ) + κ) +
          Kh * (Real.sqrt N * gwKv S N KoW CW' Koₜ Cₜ ε * Real.exp (2 * κ) * 2)) * Real.exp (2 * κ))) := by
    unfold gwGbE
    rw [gwA_eq, gwB_eq]
    field_simp
  rw [heq]
  gcongr

/-- **The mixed-derivative number of the local projection with `a₀⁴K_C = 2/ξ`.** -/
def gwCbLn (T : SeqDom) (N : ℕ) [NeZero N] (c A : ℝ) : ℝ :=
  projectionMixedCoefficient T c (Real.sqrt N * max 0 (scalarGradientCoeff T N A (dsf0 T)))
    (Real.sqrt N * (2 / xiC N)) (Real.sqrt N * max 0 (scalarValueCoeff T N (dsf0 T)))

/-- **`M_w` times the constant of `P_{□,1}(h_□)G_□h_□`.** -/
def gwCbN (S : SeqDom) (N : ℕ) [NeZero N] (Bv C1 A : ℝ) : ℝ :=
  16 * (S.toContSeq).c1 1 (gwCrate S N / 64) * (S.L : ℝ) ^ 4 * Real.sqrt N *
    (4 * gwCbLn S N ((S.toContSeq).c1 1 (gwCrate S N / 64)) A) * Bv * (776 * max C1 3 * S.L + 3) *
    Real.exp (5 * (gwCrate S N / 4 + gwCrate S N / 8)) / (gwCrate S N / 8)

lemma gwCb_eq [NeZero N] (Bv C1 A : ℝ) : gwCb S S N Bv C1 A = gwCbN S N Bv C1 A / X := by
  unfold gwCb gwCbN gwCbL gwCbLn
  rw [show SequenceAverages.a0 S ^ 4 * (Real.sqrt N * KcC S N) = Real.sqrt N * (2 / xiC N) by
    rw [← aK_eq S N]; ring]

/-- **`ffK` without the factor `a₀²`.** -/
def ffKn (T : SeqDom) (N : ℕ) (Bv Bg Bh C1 C2 : ℝ) : ℝ :=
  let e := Real.exp (2 * (7 / 8 * dsf1 T N))
  let gn := (Real.sqrt N * Bg * e * 2 + (776 * max C1 3 * T.L + 3) * T.L * Real.exp 1 * (Real.sqrt N * Bv * e * 2)) * e
  let hn := vectorGradientHolderFactorConstant T.L N C1 C2 (7 / 8 * dsf1 T N) Bv Bg Bh 2 1 (2 ^ 15 * (T.L : ℝ) ^ 2) +
    3 * (gn * (T.L : ℝ) ^ 2 * Real.exp (7 / 8 * dsf1 T N * (8 * (T.L : ℝ) ^ 3)))
  2 * Real.sqrt N * Bv * e * e + gn * (T.L : ℝ) ^ 2 * Real.exp (4 * (7 / 8 * dsf1 T N) * (T.L : ℝ) ^ 3) +
    96 * (T.L : ℝ) ^ 2 * (4 * hn * (T.L : ℝ) ^ 2 * Real.exp (8 * (7 / 8 * dsf1 T N / 2) * (T.L : ℝ) ^ 3) +
      257 * (gn * (T.L : ℝ) ^ 2 * Real.exp (4 * (7 / 8 * dsf1 T N) * (T.L : ℝ) ^ 3)))

lemma ffK_eq (Bv Bg Bh C1 C2 : ℝ) : ffK S S N Bv Bg Bh C1 C2 = a ^ 2 * ffKn S N Bv Bg Bh C1 C2 := by
  unfold ffK ffh ffv ffg ffKn
  dsimp only
  ring

/-- **The constant of the family of `h_□G_□h_□`** does not depend on `a₀`. -/
lemma ffB0_eq (Bv Bg Bh C1 C2 : ℝ) :
    4 * ((SequenceAverages.a0 S)⁻¹ * ffK S S N Bv Bg Bh C1 C2) / SequenceAverages.a0 S =
      4 * ffKn S N Bv Bg Bh C1 C2 := by
  have ha := (SequenceAverages.a0_pos S).ne'
  rw [ffK_eq]
  field_simp

end WalkFamilies
end CoreLean

end
