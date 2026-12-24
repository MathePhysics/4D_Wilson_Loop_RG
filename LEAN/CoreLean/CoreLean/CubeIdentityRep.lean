module

public import CoreLean.CubeSmallness
public import CoreLean.CubeIdentityAssembly

@[expose] public section

/-! # `prop:cube-gauge`, CG10b: part (i) at the representatives

Proof of `prop:cube-gauge`, "The transformation", at a representative `(𝐔, 𝐉)` of `𝔘^c_{n+1}(□₀; α'₀, α'₁)`: the pair is
`(e^{ia₀A'}U, 𝐉)` (the clause `rep`), `U` is a gauge field with `|U(∂p) − id| ≤ α'₀(a₀/a_{n+1})²` on `□₀`, `A'` has values
in `𝔤^c`, `a_{n+1}‖A'‖_∞ ≤ α'₁` and `a_{n+1}²‖∇_UA'‖_∞ ≤ α'₁`, so that `A'` lies in the ball `𝒜` of the radius
`ρ = 2α'₁ + c₁₁/M > α'₁` (`mem_cubeBall`). With `ℓ = 12Ma_n/a₀` and `r = a₀/a_{n+1} = L^{−(n+1)}`, `ℓr = 12M/L`
(`side_ratio`), and `cube_smallness` gives the conditions of `cube_identity`, whose conclusion is `(𝐔₀^u)^ĝ = W` on the
bonds of `□₀` (`cube_identity_rep`), for every `c₁₁` below a threshold `c₀`.
* `side_ratio`, `cube_identity_rep`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge WalkLocal StepCubes BlockFormDirichlet Transports RetainedAxialRepresentative

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ

/-- `ℓ·a₀/a_{n+1} = 12M/L` for the side `ℓ = 2·6L^{m_M+n}` of `□₀` in the units of `a₀`. -/
theorem side_ratio (S : SeqDom) (n : ℕ) :
    (((2 * (6 * S.L ^ (S.mM + n)) : ℕ) : ℝ)) * (a0 S / sp S.L S.k (n + 1)) =
      12 * (S.L : ℝ) ^ S.mM / S.L := by
  have hL : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have he := eta_pos (k := S.k) S.Lpos
  unfold sp a0
  push_cast
  rw [pow_add, pow_succ]
  field_simp
  ring

open Classical in
/-- **Part (i) at the representatives**: `(𝐔₀^u)^ĝ = W` on the bonds of `□₀` for `M(α'₀ + α'₁) ≤ c₁₁`. -/
theorem cube_identity_rep (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (hN : 1 ≤ N) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L)
    (hP₀ : P₀.Good) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c₁₁ : ℝ, 0 < c₁₁ → c₁₁ ≤ c₀ →
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ →
      Q.P.ϱ ≤ Q.layer.ϱb → 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → 10 * S.L ^ S.mM < S.L ^ S.mT →
    ∀ (n : ℕ) (hn : n + 1 ≤ S.k) (k : Fin 4 → Fin (stepQ S n)) (c : CubeChart Q n hn k) {α₀ α₁ : ℝ},
      0 ≤ α₀ → 0 ≤ α₁ → (S.L : ℝ) ^ S.mM * (α₀ + α₁) ≤ c₁₁ →
    ∀ q U A', CubePairRep Q (n + 1) hn (cube0 S n k) α₀ α₁ q U A' →
    ∀ μ x, x ∈ bondsOf (fineSet S (cube0 S n k)) μ →
      (((cubeDerived Q n hn k q U).gauge (cubeU S n k q)).gauge (CubeChart.ghat Q n hn k q U)) μ x =
        c.W q μ x := by
  obtain ⟨cD, K, cC, rG, hcD, hK, hcC, hrG0, -, hID⟩ := cube_identity G hG hGc hconn hN R₀ P₀ hP₀
  have hε : 0 < P₀.C_d * (P₀.aV1' / P₀.C_d') :=
    mul_pos (lt_of_lt_of_le one_pos P₀.one_le_C_d) (div_pos P₀.aV1'_pos P₀.C_d'_pos)
  have hL1 : (1 : ℝ) ≤ R₀.L := by exact_mod_cast R₀.Lpos
  obtain ⟨c₀, hc₀, hSm₀⟩ := cube_smallness N hL1 (lt_min hcD hcC) hrG0 hε hK
  refine ⟨c₀, hc₀, ?_⟩
  intro c₁₁ hc₁₁ hc₁₁₀ S Q hSL hSame hϱ hM h10 n hn k c α₀ α₁ hα₀ hα₁ hsm q U A' hq μ x hx
  have hLL : (S.L : ℝ) = R₀.L := by exact_mod_cast hSL
  have hεQ : Q.P.C_d * cubeEps S Q = P₀.C_d * (P₀.aV1' / P₀.C_d') := by
    unfold cubeEps
    rw [hSame.2.2.2.2.2.2.1, hSame.2.2.2.2.2.2.2.1, hSame.2.2.2.2.2.2.2.2.2.1]
  -- the pair is `(e^{ia₀A'}U, 𝐉)`
  have hqe : q = cubeMkPair n k A' U q.2 := Prod.ext (funext hq.rep) rfl
  -- the numbers of `cube_smallness`
  have hsp := Lattices.sp_pos (k := S.k) S.Lpos (n + 1)
  have ha := a0_pos S
  have hM1 : (1 : ℝ) ≤ (S.L : ℝ) ^ S.mM := one_le_pow₀ (by exact_mod_cast S.Lpos)
  have hr0 : 0 < a0 S / sp S.L S.k (n + 1) := div_pos ha hsp
  have hr1 : a0 S / sp S.L S.k (n + 1) ≤ 1 := by
    rw [div_le_one hsp]
    unfold sp a0
    have h1 : (1 : ℝ) ≤ (S.L : ℝ) ^ (n + 1) := one_le_pow₀ (by exact_mod_cast S.Lpos)
    have h2 := eta_pos (k := S.k) S.Lpos
    nlinarith only [h1, h2]
  have hℓr := (side_ratio S n).trans (congrArg (fun t : ℝ => 12 * (S.L : ℝ) ^ S.mM / t) hLL)
  obtain ⟨hρα, hρ0, -, -, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10'⟩ :=
    hSm₀ c₁₁ hc₁₁ hc₁₁₀ (ℓ := 2 * (6 * S.L ^ (S.mM + n))) hM1 hr0 hr1 hℓr hα₀ hα₁ hsm
  rw [← hLL] at h1 h2 h3 h10'
  rw [← hεQ] at h10'
  have e1 : a0 S * (2 * α₁ + c₁₁ / (S.L : ℝ) ^ S.mM) / sp S.L S.k (n + 1) =
      a0 S / sp S.L S.k (n + 1) * (2 * α₁ + c₁₁ / (S.L : ℝ) ^ S.mM) := by ring
  have hplU : ∀ μ ν y, μ ≠ ν → PlaqIn (fineSet S (cube0 S n k)) μ ν y →
      hs ((plaq (supportedConfigValue S (fineSet S (cube0 S n k)) U) μ ν y : Mat) - 1) ≤
        α₀ * (a0 S / sp S.L S.k (n + 1)) ^ 2 := hq.real_plaq
  have hball : A' ∈ cubeBall S n k U (2 * α₁ + c₁₁ / (S.L : ℝ) ^ S.mM) :=
    mem_cubeBall hρα hq.form_sup hq.form_grad
  have h := hID S Q hSL hSame hϱ hM h10 n hn k c U q.2 α₀ (2 * α₁ + c₁₁ / (S.L : ℝ) ^ S.mM) hq.real_mem hα₀ hρ0
    hplU h1 h2 h3 h4 h5 (by rw [e1]; exact h6) h7 (by rw [e1]; exact h8) (by rw [e1]; exact h9) h10'
    A' hball hq.form_mem μ x hx
  rw [hqe]
  exact h

end RetainedSmallField
end CoreLean

end
