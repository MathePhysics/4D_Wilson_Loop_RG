module

public import CoreLean.CubeContourHolo
public import CoreLean.LP4r

@[expose] public section

/-! # `prop:cube-gauge`, CG3: the data of `e^{ia₀X}`

Proof of `prop:cube-gauge`, "The data and the form": "By Proposition `prop:relative-average-order`(i) and (vi) at the
trivial field, with scales `0` and `i` and `‖a_iX‖_∞ ≤ C₀'Mα'₀ < c'₄`, the data of `e^{ia₀X}` is `D(e^{ia₀X}) = e^{iB''}`
with `B''(c) ≔ (1/i)log M^i(e^{ia₀X})(c)` and `‖B''‖_∞ ≤ 2C'₃C₀'Mα'₀ ≕ ε`, holomorphic in `A'`." On the minimal sequence
`𝖲` of `□₀` of the order `n + 1` and its reblocking `T_□`, the trivial configuration (`cubeOne`) has the data `id`, and
the form `X` on the bonds of `T_□` (`cubeXT`) moves it to `e^{ia₀X} = 𝐔^u` (`supportMove_cubeXT`). The deviation of
`e^{ia₀X}` from the trivial data is `B''`; it is defined, `‖B''‖_∞ ≤ K·Lc₁` for `a_{n+1}‖X‖ ≤ c₁`, has values in `𝔤^c`,
and in `𝔤` when `X` has (`cube_data`, which is `cube_dev_facts` at `l = n + 1`, the cube `□` of `π_n`, the trivial
field, and `c₀ = 0`).
* `cubeT`, `cubeOne`, `cubeXT`, `supportMove_cubeXT`, `plaq_one`, `cube_data`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceOperators LatticePaths PairConcrete RetainedVariational StepCubes

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ

variable (S : SeqDom) {hG : G.LieInput}

/-- The minimal sequence of `□₀` of the order `n + 1`, reblocked to the block size `M₁` (`T_□`). -/
abbrev cubeT (Q : PairSetting hG S) (n : ℕ) (hn : n + 1 ≤ S.k) (k : Fin 4 → Fin (stepQ S n)) : SeqDom :=
  derivedReblock S hG Q.P Q.mc (n + 1) hn Q.mc_le Q.m₁_le (cube0 S n k)

/-- The trivial configuration on the bonds of `□₀`, in the units of `T_□`. -/
def cubeOne (Q : PairSetting hG S) (n : ℕ) (hn : n + 1 ≤ S.k) (k : Fin 4 → Fin (stepQ S n)) :
    SupportedConfig (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k) N :=
  restrictSupport (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k) (fun _ _ => 1)

/-- The form `X` on the bonds of `□₀`, in the units of `T_□`. -/
def cubeXT (Q : PairSetting hG S) (n : ℕ) (hn : n + 1 ≤ S.k) (k : Fin 4 → Fin (stepQ S n))
    (U : SupportedConfig S (fineSet S (cube0 S n k)) N) (J A' : XBonds S (cube0 S n k) → Mat) :
    supportBondSet (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k) → Mat :=
  fun b => cubeX S n k U J A' b.val.1 b.val.2

variable {S}

/-- **`e^{ia₀X} = 𝐔^u`** on the bonds of `□₀`, where `‖𝐔^u − id‖ < 1`. -/
theorem supportMove_cubeXT (Q : PairSetting hG S) (n : ℕ) (hn : n + 1 ≤ S.k) (k : Fin 4 → Fin (stepQ S n))
    (U : SupportedConfig S (fineSet S (cube0 S n k)) N) (J A' : XBonds S (cube0 S n k) → Mat)
    (hW : ∀ b : supportBondSet (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k),
      ‖cubeW S n k U J A' b.val.1 b.val.2 - 1‖ < 1) :
    supportMove (cubeOne S Q n hn k) (cubeXT S Q n hn k U J A') =
      restrictSupport (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
        ((pairConfig S (cubeMkPair n k A' U J)).gauge (baseGauge n k (pairConfig S (cubeMkPair n k A' U J)))) := by
  have ha := a0_pos S
  have hIa : Complex.I * aC S ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.2 ha.ne')
  funext b
  refine Units.ext ?_
  change NormedSpace.exp ((Complex.I * aC S) • ((Complex.I * aC S)⁻¹ • LogM (cubeW S n k U J A' b.val.1 b.val.2))) *
      ((1 : GLN) : Mat) = cubeW S n k U J A' b.val.1 b.val.2
  rw [Units.val_one, mul_one, smul_smul, mul_inv_cancel₀ hIa, one_smul]
  exact exp_LogM (hW b)

omit [NeZero N] in
theorem plaq_one {m : ℕ} [NeZero m] (μ ν : Fin 4) (x : Site m) :
    plaq (fun _ _ => (1 : GLN) : Config N m) μ ν x = 1 := by
  rw [plaq_eq]; simp

/-- **The data `B''` of `e^{ia₀X}`** (see the module documentation). -/
theorem cube_data (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats) (R₀ : SeqDom)
    (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ c K : ℝ, 0 < c ∧ 0 ≤ K ∧ ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ →
      Q.P.ϱ ≤ Q.layer.ϱb → 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM →
    ∀ (n : ℕ) (hn : n + 1 ≤ S.k) (k : Fin 4 → Fin (stepQ S n)) (U : SupportedConfig S (fineSet S (cube0 S n k)) N)
      (J A' : XBonds S (cube0 S n k) → Mat) (c₁ : ℝ), 0 < c₁ → (S.L : ℝ) * c₁ ≤ c →
      (∀ b, cubeXT S Q n hn k U J A' b ∈ G.lieC) →
      (∀ b, sp S.L S.k (n + 1) * ‖cubeXT S Q n hn k U J A' b‖ ≤ c₁) →
      SupportDeviationDefined hG (derivedSeq S hG Q.P Q.mc (n + 1) hn Q.mc_le (cube0 S n k)) Q.P Q.m₁_le
          (cube0 S n k) (cubeOne S Q n hn k) (supportMove (cubeOne S Q n hn k) (cubeXT S Q n hn k U J A')) ∧
      ‖supportDeviation hG (derivedSeq S hG Q.P Q.mc (n + 1) hn Q.mc_le (cube0 S n k)) Q.P Q.m₁_le
          (cube0 S n k) (cubeOne S Q n hn k) (supportMove (cubeOne S Q n hn k) (cubeXT S Q n hn k U J A'))‖ ≤
        K * ((S.L : ℝ) * c₁) ∧
      (∀ cb, supportDeviation hG (derivedSeq S hG Q.P Q.mc (n + 1) hn Q.mc_le (cube0 S n k)) Q.P Q.m₁_le
          (cube0 S n k) (cubeOne S Q n hn k) (supportMove (cubeOne S Q n hn k) (cubeXT S Q n hn k U J A')) cb ∈
        G.lieC) ∧
      ((∀ b, cubeXT S Q n hn k U J A' b ∈ G.lie) →
        ∀ cb, supportDeviation hG (derivedSeq S hG Q.P Q.mc (n + 1) hn Q.mc_le (cube0 S n k)) Q.P Q.m₁_le
          (cube0 S n k) (cubeOne S Q n hn k) (supportMove (cubeOne S Q n hn k) (cubeXT S Q n hn k U J A')) cb ∈
        G.lie) := by
  obtain ⟨c, K, hc, hK, hD⟩ := cube_dev_facts G hG hGc R₀ P₀ hP₀
  refine ⟨c, K, hc, hK, ?_⟩
  intro S Q hSL hSame hϱ hM n hn k U J A' c₁ hc₁ hLc hXmem hXb
  have h := hD S Q hSL hSame hϱ hM (n + 1) (by omega) hn (stepCube S n k) (isScaleCube_stepCube S n k)
    (fun _ _ => 1) (fun _ _ => G.carrier.one_mem) 0 c₁ le_rfl hc₁ (by rw [mul_zero]; exact hc.le) hLc
    (fun μ ν x _ _ => by rw [plaq_one, Units.val_one, sub_self, zero_mul]; simp [hs, hs2, ntr])
    (cubeXT S Q n hn k U J A') hXmem hXb
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.2⟩

end RetainedSmallField
end CoreLean

end
