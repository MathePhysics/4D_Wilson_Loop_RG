module

public import CoreLean.StepNewTerms

@[expose] public section

/-! # The higher rate of the new terms

BALABAN_CORE.tex, `thm:small-field-step`(vi). With the sharp cut-offs `1[‖A(b)‖ < 𝗍]`, `(5/3)𝗍 = ε^f/g`, the activities of the step are
those of `prop:mean-integral` with the mean zero, and its part (v) gives them the rate `5κ/4`.
* `actCond_of_small`: the conditions `eq:activity-conditions` with `ε'_V` follow from the smallness of `ε^m_H`.
* `ActStep.actH_sharp`: the bound of the activities of data with sharp cut-offs.
* `new_terms_rate`: `|𝐄^{(n+1)}(X, q, z)| ≤ e^{9κ/4}E₀e^{-(23/20)κd_{n+1}(X)}` (`eq:step-family-rate`). -/

open Set MeasureTheory Filter
open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages RetainedGauge
  RetainedUnit SequenceOperators CompressedInverse ConcretePairing RetainedSmallField ComplexGauss ConjAlgebra ActStep
  Contracted Contracted.Grid

variable {N : ℕ} [NeZero N]

lemma c7_le_one : PolymerGrid.c7 ≤ 1 := by
  have hD : 1 ≤ PolymerGrid.D7 := by rw [PolymerGrid.D7]; exact le_add_of_nonneg_left (by positivity)
  refine inv_le_one_of_one_le₀ (one_le_mul_of_one_le_of_one_le ?_ hD)
  have h := Real.one_le_exp (by positivity : (0 : ℝ) ≤ 2 ^ 9)
  linarith only [h]

/-- The conditions `eq:activity-conditions` for the shifted data. -/
theorem actCond_of_small {F : ActNums} {S : SeqDom} {cA CA κ E₀ εV εV' t t' : ℝ} (hcond : ActCond F S cA CA κ εV t') (hcA : 0 < cA)
    (hE : 0 ≤ E₀) (hεV' : 0 < εV') (ht : 0 < t) (h : 2 ^ 11 * epsHm cA E₀ εV' κ S.L ((S.L : ℝ) ^ S.mM) t 0 ≤ 1) :
    ActCond F S cA CA κ εV' (4 / 3 * t) := by
  refine ⟨hcond.L49, hcond.κ10, hcond.κM, hcond.exp, hεV', by positivity, ?_⟩
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hM1 : 1 ≤ (S.L : ℝ) ^ S.mM := one_le_pow₀ hL1
  have hκ0 : 0 ≤ κ := le_trans (by have := Real.log_nonneg (one_le_two : (1 : ℝ) ≤ 2); positivity) hcond.κ10
  obtain ⟨M, hM⟩ : ∃ M, M = (S.L : ℝ) ^ S.mM := ⟨_, rfl⟩
  rw [← hM] at h hM1 ⊢
  have hM0 : 0 < M := zero_lt_one.trans_le hM1
  have hD : 1 ≤ PolymerGrid.D7 := by rw [PolymerGrid.D7]; exact le_add_of_nonneg_left (by positivity)
  have hα : 0 ≤ alp4 cA E₀ M := by unfold alp4; positivity
  have h1 : 1 ≤ (S.L : ℝ) ^ (4 : ℕ) := one_le_pow₀ hL1
  have h2 : 1 ≤ 1 + 2 ^ 12 * M ^ (4 : ℕ) := le_add_of_nonneg_right (by positivity)
  have h3 : 1 ≤ Real.exp (19 * κ + 2 ^ 9 + alp4 cA E₀ M) := Real.one_le_exp (by positivity)
  have h4 := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 hD) h2) h3
  have hx : 0 ≤ M ^ (8 : ℕ) * εV' / cA := by positivity
  have h5 : 4 * (M ^ (8 : ℕ) * εV' / cA) ≤ epsHm cA E₀ εV' κ S.L M t 0 := by
    have h6 : 0 ≤ 8 * ((S.L : ℝ) * M) ^ (4 : ℕ) * Real.exp (377 * κ + 32) * (Real.exp (32 * 0) * wM cA M t) := by
      unfold wM; positivity
    have h7 := mul_le_mul_of_nonneg_right h4 hx
    unfold epsHm epsH
    rw [mul_zero, Real.exp_zero, one_mul]
    rw [one_mul] at h7
    have e : 4 * (S.L : ℝ) ^ (4 : ℕ) * PolymerGrid.D7 * (1 + 2 ^ 12 * M ^ (4 : ℕ)) * Real.exp (19 * κ + 2 ^ 9 + alp4 cA E₀ M) *
        (M ^ (8 : ℕ) * εV' / cA) = 4 * ((S.L : ℝ) ^ (4 : ℕ) * PolymerGrid.D7 * (1 + 2 ^ 12 * M ^ (4 : ℕ)) *
          Real.exp (19 * κ + 2 ^ 9 + alp4 cA E₀ M) * (M ^ (8 : ℕ) * εV' / cA)) := by ring
    rw [e]
    exact (mul_le_mul_of_nonneg_left h7 (by norm_num)).trans (le_add_of_nonneg_right h6)
  have h8 : M ^ (8 : ℕ) * εV' / cA ≤ 1 / 2 := by linarith only [h, h5, hx]
  rw [div_le_iff₀ hcA] at h8
  linarith only [h8]

section Act

set_option hygiene false in
local notation "TT" => walkSeq S n mw hmw hC

variable {G : GaugeGroup N} {hG : G.LieInput} {rM : ℝ} {F : ActNums} {S : SeqDom} {n : ℕ} {hj : n + 1 ≤ S.k}
  {mw : ℕ} {hmw : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw} {γ CD : ℝ}
  {ΩD : Set (Tor (ellT S.L S.mT))} [Fact (S.IsWide ΩD)] (A : ActStep hG rM F hj hmw hC ΩD γ CD) {Λ : Finset (scaleGrid S (n + 1)).Idx} {Sb : Set (Bd S n)}
  {Pr : Type*} [NormedAddCommGroup Pr] [NormedSpace ℂ Pr] [FiniteDimensional ℂ Pr] {𝓛 : Set Pr} {Gm : Type*} {κ E₀ εV t t' : ℝ}

/-- **The activities with the mean zero** are those of `def:fluctuation-activities`. -/
lemma ActStep.actHm_zero (d : FluctData G S n Λ Sb 𝓛 ℂ Gm κ E₀ εV t) (𝔊' : Finset Gm) (Z : Finset (scaleGrid S (n + 1)).Idx)
    (q : Quad (TT) N) (l : Pr) : A.actHm d 𝔊' Z (fun _ => 0) q l = A.actH d 𝔊' Z q l := by
  unfold ActStep.actHm ActStep.actH
  refine congrArg (fun r => A.actHc d 𝔊' Z (d.cutF 𝔊') r q l) (funext fun Z₀ => funext fun s => funext fun l' => ?_)
  unfold ActStep.mSrc
  rw [map_zero, Matrix.mulVec_zero]

/-- **The rate `5κ/4` of the activities of data with sharp cut-offs** (`prop:mean-integral`(v) for the mean zero). -/
theorem ActStep.actH_sharp {cA CA Cr : ℝ} (hc : ActConst F N (Module.finrank ℝ (HS hG)) cA CA Cr)
    {U : Config N (SequenceAverages.N0 (TT))} (hU : ∀ μ x, U μ x ∈ G.carrier) (hSb : Sb ⊆ bStarO S n) (h𝓛 : IsOpen 𝓛)
    {w : Pr → QuadCoord hG (S := TT)} (hw : AnalyticOnNhd ℂ w 𝓛) (d : FluctData G S n Λ Sb 𝓛 ℂ Gm κ E₀ εV t') (ht' : t' = 5 / 3 * t)
    (hχ : ∀ b, ∀ X ∈ G.lie, d.χ b X = if ‖X‖ < t then 1 else 0) (hcond : ActCond F S cA CA κ εV t') (hE₀ : 1 ≤ E₀)
    (hε : 2 ^ 11 * epsHm cA E₀ ((1 + 2 ^ 11 * ((S.L : ℝ) ^ S.mM) ^ (8 : ℕ) * t ^ (2 : ℕ)) * εV) κ S.L ((S.L : ℝ) ^ S.mM) t 0 ≤ 1)
    {Z : Finset (scaleGrid S (n + 1)).Idx} (hZ : (scaleGrid S (n + 1)).Conn Z) (hadm : ∀ l ∈ 𝓛, A.AdmT Z CA U (w l)) {l : Pr}
    (hl : l ∈ 𝓛) : ‖A.actH d ∅ Z (pt hG U (w l)) l‖ ≤
      2 ^ 11 * epsHm cA E₀ ((1 + 2 ^ 11 * ((S.L : ℝ) ^ S.mM) ^ (8 : ℕ) * t ^ (2 : ℕ)) * εV) κ S.L ((S.L : ℝ) ^ S.mM) t 0 *
        Real.exp (-(5 / 4 * κ * (scaleGrid S (n + 1)).d Z ∅)) := by
  subst ht'
  have ht : 0 < t := by linarith only [hcond.t0]
  have hεV := hcond.εV0
  have hκ : 1 ≤ κ := le_trans (by have := Real.log_nonneg (one_le_two : (1 : ℝ) ≤ 2); linarith only [this]) hcond.κ10
  obtain ⟨εV', hεe⟩ : ∃ e, e = (1 + 2 ^ 11 * ((S.L : ℝ) ^ S.mM) ^ (8 : ℕ) * t ^ (2 : ℕ)) * εV := ⟨_, rfl⟩
  have hsh : ∀ μ : Fd N S n, (∀ κ y, μ κ y ∈ G.lie) → (∀ κ y, ‖μ κ y‖ ≤ 1 / 3 * t) → d.ShiftBd μ εV' := fun μ h1 h2 => by
    rw [hεe]
    exact d.shift_bd (Nat.le_of_succ_le hj) A.side_ge hκ hE₀ hεV.le hG ht h1 h2
  have hεV' : 0 < εV' := by rw [hεe]; positivity
  rw [← hεe] at hε ⊢
  have hcond' := actCond_of_small hcond hc.1 (zero_le_one.trans hE₀) hεV' ht hε
  have hm : IsMean (S := S) (n := n) G 𝓛 t 0 (fun _ => 0) (fun _ => 0) (fun _ => 0) :=
    { eq := fun _ _ => funext fun _ => funext fun _ => by
        show (0 : Matrix (Fin N) (Fin N) ℂ) = 0 + Complex.I • 0
        rw [smul_zero, add_zero]
      m_lie := fun _ _ _ _ => G.zero_mem_lie
      ν_lie := fun _ _ _ _ => G.zero_mem_lie
      m_le := fun _ _ _ _ => (norm_zero (E := Matrix (Fin N) (Fin N) ℂ)).le.trans (by positivity)
      ν_le := fun _ _ _ _ => (norm_zero (E := Matrix (Fin N) (Fin N) ℂ)).le
      holo := fun _ _ => analyticOnNhd_const }
  have hθ : thM F N Cr ((S.L : ℝ) ^ S.mM) 0 = 0 := by
    unfold thM; rw [zero_pow two_ne_zero, mul_zero, mul_zero, mul_zero]
  have h0 : 0 ≤ epsHm cA E₀ εV' κ S.L ((S.L : ℝ) ^ S.mM) t 0 := epsHm_nonneg (E₀ := E₀) hc hcond' 0
  have h := actHm_le A hc hU hSb h𝓛 hw hadm d hχ hcond' hsh hm hZ hc.2.2.2.1 (by rw [hθ]; exact zero_le_one)
    (by rw [hθ]; linarith only [hε, h0]) hl
  rw [hθ, A.actHm_zero] at h
  exact h

end Act

variable {G : GaugeGroup N} {hG : G.LieInput} {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L} {ν : SettingNumbers}
  {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ} {ρ : RefNumbers} {α₀ α₁ E₀ : ℝ}

namespace FluctStep

variable {𝔫 : FluctNums} {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM} {𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀}
  (X : FluctStep 𝔫 𝒢 𝒞) (𝒱 : LAPots 𝔫 hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ E₀)

/-- The threshold `𝗍` of the sharp cut-offs, `(5/3)𝗍 = ε^f/g`. -/
def tS (_ : FluctStep 𝔫 𝒢 𝒞) : ℝ := 3 / 5 * (𝔫.εf / 𝒞.g)

/-- **The number `ε^{m♯}_H`** of the step with sharp cut-offs, with the number `ε'_V` of `lem:data-mean`(i). -/
def epsS : ℝ := epsHm 𝔫.cA E₀ ((1 + 2 ^ 11 * ((𝒢.S.L : ℝ) ^ 𝒢.S.mM) ^ (8 : ℕ) * X.tS ^ (2 : ℕ)) *
  (𝔫.C₁₀ * 𝔫.εf * ((𝒢.S.L : ℝ) ^ 𝒢.S.mM) ^ 𝔫.q)) κ 𝒢.S.L ((𝒢.S.L : ℝ) ^ 𝒢.S.mM) X.tS 0

/-- **The sharp cut-offs** `1[‖A(b)‖ < 𝗍]`. -/
def Sharp : Prop := ∀ b s, X.cut.χ b s = if s < 3 / 5 * 𝔫.εf then 1 else 0

variable (hS : X.Sharp) (hE₀ : 1 ≤ E₀) (hε : 2 ^ 11 * X.epsS ≤ PolymerGrid.c7 * Real.exp (-(15 / 4 * κ)))

include X in
lemma κ_nonneg : 0 ≤ κ := (by unfold kappaL; norm_num : (0 : ℝ) ≤ kappaL).trans X.hκ

include hE₀ in
lemma epsS_nonneg : 0 ≤ X.epsS := by
  have h1 := X.act.1
  have h2 := X.cond.1.εV0
  have h3 := PolymerGrid.D7_pos
  have h4 : 0 ≤ E₀ := zero_le_one.trans hE₀
  unfold epsS epsHm epsH wM
  positivity

include hS hE₀ hε in
/-- The activity along a family of representatives. -/
theorem RepFam.val_rate {Z : Finset (scaleGrid 𝒢.S (n + 1)).Idx} {m : ℕ} {O : Set (Fin m → ℂ)} (f : X.RepFam Z m O) (hZ : Z ⊆ X.ΛF)
    (hZc : (scaleGrid 𝒢.S (n + 1)).Conn Z) {z : Fin m → ℂ} (hz : z ∈ O) :
    ‖f.val 𝒱 hZ hZc z‖ ≤ 2 ^ 11 * X.epsS * Real.exp (-(5 / 4 * κ * (scaleGrid 𝒢.S (n + 1)).d Z ∅)) := by
  obtain ⟨w, hw⟩ : ∃ w : (Fin m → ℂ) → QuadCoord hG (S := walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC),
    w = fun z => X.repW (f.q z) f.U (f.A' z) (f.K z) (f.ψ z) (f.p z) := ⟨_, rfl⟩
  have hwa : AnalyticOnNhd ℂ w O := fun z hz => by
    rw [hw]
    exact ((projQC hG).analyticAt _).comp (repQuad_family_analyticAt 𝒢.S n 𝔫.mw X.hmw X.hC f.q f.U f.A'
      ((f.isOpen.eventually_mem hz).mono fun t ht => (f.rep t ht).rep.rep) _ _ f.p (f.hA z hz)
      (restrK_analyticAt _ (f.hK z hz)) (restrψ_analyticAt _ (f.hψ z hz)) (f.hp z hz))
  have hg := 𝒞.g_pos
  have h1 : 2 ^ 11 * X.epsS ≤ 1 := hε.trans (mul_le_one₀ c7_le_one (Real.exp_pos _).le
    (Real.exp_le_one_iff.2 (by linarith only [X.κ_nonneg])))
  have h := X.A.actH_sharp X.act (U := X.Ur f.U) (X.Ur_mem (f.rep z hz).rep.real_mem) X.bs_sub f.isOpen hwa (f.data 𝒱 hZ hZc)
    (t := X.tS) (by unfold tS; ring) (fun b Y _ => ?_) X.cond.1 hE₀ h1 hZc
    (fun z hz => by rw [hw]; exact X.adm_repW hZ f.radii (f.rep z hz)) hz
  · have e : pt (T := walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC) hG (X.Ur f.U) (w z) = f.quad z := by rw [hw]; exact X.pt_repW (f.rep z hz)
    rw [e] at h
    exact h
  · refine (hS b (𝒞.g * ‖Y‖)).trans ?_
    have e : 𝒞.g * ‖Y‖ < 3 / 5 * 𝔫.εf ↔ ‖Y‖ < X.tS := by
      unfold tS
      rw [← mul_div_assoc, lt_div_iff₀ hg, mul_comm]
    simp only [e]

include hS hE₀ hε in
/-- **The bound of `𝖤(W; ·)` with the rate `23κ/20`**, and the number `⅓`. -/
theorem Ep_rate {W : Finset (scaleGrid 𝒢.S (n + 1)).Idx} (hW : W ⊆ X.ΛF) (q : PairOn (N := N) 𝒢.S (X.gs W)) :
    ‖X.Ep 𝒱 hW q‖ ≤ 1 / 3 * Real.exp (-(23 / 20 * κ * (scaleGrid 𝒢.S (n + 1)).d W ∅)) := by
  have hκ0 := X.κ_nonneg
  have hκ1 : 1 ≤ κ := (by unfold kappaL; norm_num : (1 : ℝ) ≤ kappaL).trans X.hκ
  have hk := (kappa_le X.hκ).2
  have hk0 := PolymerGrid.kappa2_nonneg
  have h0 : 0 ≤ 2 ^ 11 * X.epsS := mul_nonneg (by norm_num) (X.epsS_nonneg hE₀)
  have hH : ∀ Z, (scaleGrid 𝒢.S (n + 1)).Conn Z → ‖X.HW 𝒱 hW q Z‖ ≤
      2 ^ 11 * X.epsS * Real.exp (-(5 / 4 * κ * (scaleGrid 𝒢.S (n + 1)).d Z ∅)) := fun Z _ => by
    unfold HW Hp
    split_ifs with h h'
    · exact RepFam.val_rate X 𝒱 hS hE₀ hε h'.some.f _ _ (mem_univ _)
    · rw [norm_zero]; exact mul_nonneg h0 (Real.exp_pos _).le
    · rw [norm_zero]; exact mul_nonneg h0 (Real.exp_pos _).le
  have hC7 : 0 ≤ PolymerGrid.C7 := div_nonneg (Real.exp_pos _).le PolymerGrid.c7_pos.le
  refine (polyE_le (κr := 5 / 4 * κ) (by linarith only [hk, hk0]) h0 (hε.trans (le_of_eq (by
    rw [show -(15 / 4 * κ) = -3 * (5 / 4 * κ) by ring]))) hH W).trans ?_
  refine mul_le_mul ?_ (Real.exp_le_exp.2 (neg_le_neg ?_)) (Real.exp_pos _).le (by norm_num)
  · refine (mul_le_mul_of_nonneg_left hε hC7).trans ?_
    have e : PolymerGrid.C7 * (PolymerGrid.c7 * Real.exp (-(15 / 4 * κ))) = Real.exp (3 * PolymerGrid.kappa2 + -(15 / 4 * κ)) := by
      rw [Real.exp_add, ← mul_assoc]
      exact congrArg (· * _) (div_mul_cancel₀ _ PolymerGrid.c7_pos.ne')
    have h2 : (3 : ℝ) ≤ Real.exp 2 := by have := Real.add_one_le_exp (2 : ℝ); linarith only [this]
    rw [e]
    refine (Real.exp_le_exp.2 (by linarith only [hk, hκ1] : _ ≤ -(2 : ℝ))).trans ?_
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) h2
  · exact mul_le_mul_of_nonneg_right (by linarith only [hk]) (Contracted.Grid.d_nonneg _ _)

/-- **The size of the three terms** with the higher rate. -/
lemma three_rate {Br : ℝ} {hBr : 1 ≤ Br} {d : ℝ} {e e' z : ℂ} (h₁ : ‖e‖ ≤ 1 / 3 * Real.exp (-(23 / 20 * κ * d)))
    (h₂ : ‖e'‖ ≤ (X.det Br hBr).Cdet hG * Real.exp (-(23 / 20 * κ * d)))
    (h₃ : ‖z‖ ≤ 22 * (Module.finrank ℝ (JacReal.VR hG) : ℝ) * ((𝒢.S.L ^ 𝒢.S.mM : ℕ) + 1 : ℝ) ^ 4) (h₄ : 15 < d → z = 0) :
    ‖e + e' + z‖ ≤ Real.exp (9 / 4 * κ) * X.E₀new Br hBr * Real.exp (-(23 / 20 * κ * d)) := by
  have hκ0 := X.κ_nonneg
  have hx := Real.exp_pos (-(23 / 20 * κ * d))
  obtain ⟨m₁, m₂⟩ := max_le_iff.1 (le_refl (X.E₀new Br hBr))
  obtain ⟨m₂, m₃⟩ := max_le_iff.1 m₂
  obtain ⟨E, hE⟩ : ∃ E, E = X.E₀new Br hBr := ⟨_, rfl⟩
  rw [← hE] at m₁ m₂ m₃ ⊢
  have hE0 : 0 ≤ E := zero_le_one.trans m₁
  have h1 : E ≤ Real.exp (9 / 4 * κ) * E := le_mul_of_one_le_left hE0 (Real.one_le_exp (by positivity))
  obtain ⟨T, hT⟩ : ∃ T, T = Real.exp (9 / 4 * κ) * E := ⟨_, rfl⟩
  rw [← hT] at h1 ⊢
  have b₁ : ‖e‖ ≤ T / 3 * Real.exp (-(23 / 20 * κ * d)) :=
    h₁.trans (mul_le_mul_of_nonneg_right (by linarith only [m₁, h1]) hx.le)
  have b₂ : ‖e'‖ ≤ T / 3 * Real.exp (-(23 / 20 * κ * d)) :=
    h₂.trans (mul_le_mul_of_nonneg_right (by linarith only [m₂, h1]) hx.le)
  have b₃ : ‖z‖ ≤ T / 3 * Real.exp (-(23 / 20 * κ * d)) := by
    by_cases h15 : 15 < d
    · rw [h₄ h15, norm_zero]
      exact mul_nonneg (div_nonneg (hE0.trans h1) (by norm_num)) hx.le
    · have h0 : (0 : ℝ) ≤ 22 * (Module.finrank ℝ (JacReal.VR hG) : ℝ) * ((𝒢.S.L ^ 𝒢.S.mM : ℕ) + 1 : ℝ) ^ 4 := by positivity
      have h2 : 1 ≤ Real.exp (15 * κ) * (Real.exp (9 / 4 * κ) * Real.exp (-(23 / 20 * κ * d))) := by
        rw [← Real.exp_add, ← Real.exp_add]
        refine Real.one_le_exp ?_
        have := mul_le_mul_of_nonneg_left (not_lt.1 h15) hκ0
        linarith only [this]
      refine h₃.trans ((le_mul_of_one_le_right h0 h2).trans ?_)
      rw [← mul_assoc]
      refine (mul_le_mul_of_nonneg_right (by linarith only [m₃] : _ ≤ E / 3) (by positivity)).trans (le_of_eq ?_)
      rw [hT]; ring
  refine (norm_add_le _ _).trans ((add_le_add_left (norm_add_le _ _) _).trans ?_)
  linarith only [b₁, b₂, b₃]

end FluctStep

/-- **`thm:small-field-step`(vi)** (`eq:step-family-rate`): with the sharp cut-offs and `2¹¹ε^{m♯}_H ≤ c₇e^{-15κ/4}` the terms of
the family `𝐄^{(n+1)}` are bounded by `e^{9κ/4}E₀e^{-(23/20)κd_{n+1}(Z)}` on the space of `Z`. -/
theorem new_terms_rate {G : GaugeGroup N} (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hN : 1 ≤ N) (R₀ : SeqDom) (hR₀ : 28 ≤ R₀.L)
    (P₀ : DerivedConstants hG R₀.L) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ {ν : SettingNumbers} {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ} {ρ : RefNumbers}
      {α₀ α₁ E₀ : ℝ} {𝔫 : FluctNums} {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM}
      {𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀} (X : FluctStep 𝔫 𝒢 𝒞)
      (𝒱 : LAPots 𝔫 hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ E₀), 𝔫.F.cGam ≤ c₀ → 𝔫.γ ≤ γ₀ →
      X.Sharp → 1 ≤ E₀ → 2 ^ 11 * X.epsS ≤ PolymerGrid.c7 * Real.exp (-(15 / 4 * κ)) →
      ∀ {Br : ℝ} (hBr : 1 ≤ Br) {a₀ a₁ : ℝ}, X.SpaceRadii Br a₀ a₁ →
      ∀ Z : Set 𝒢.Tr, IsLocDomain 𝒢.S (n + 1) Z → Z ⊆ 𝒢.Λ → ∀ z ∈ 𝒢.S.TL (n + 1) ∩ Z,
      ∀ q ∈ pairSpace₂ (𝒢.Q.withBr Br hBr) (n + 1) Z a₀ a₁, ‖X.newE 𝒱 Br hBr Z q z‖ ≤
        Real.exp (9 / 4 * κ) * X.E₀new Br hBr * Real.exp (-(23 / 20 * κ * linearSize 𝒢.S (n + 1) Z)) := by
  obtain ⟨c₀, hc₀, r, hr, H⟩ := det_terms hG hGc hconn hN R₀ hR₀
  refine ⟨c₀, hc₀, Real.log (1 + r) / 3, div_pos (Real.log_pos (by linarith only [hr.pos])) (by norm_num), ?_⟩
  intro ν κ mm aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ E₀ 𝔫 𝒢 𝒞 X 𝒱 hc hγ hS hE₀ hε Br hBr a₀ a₁ hR Z hZ hZΛ z hz q hq
  have hj : n + 1 ≤ 𝒢.S.k := 𝒢.step.lt_k
  obtain ⟨W, hW, rfl⟩ : ∃ W : Finset (scaleGrid 𝒢.S (n + 1)).Idx, W ⊆ X.ΛF ∧ Z = X.gs W := by
    have e : gset 𝒢.S (n + 1) (scaleCubesIn 𝒢.S hj Z) = Z := gset_cubesIn hj hZ.isCubeUnion
    refine ⟨_, (gset_subset_iff hj).1 ?_, e.symm⟩
    rw [e, X.gset_ΛF]
    exact hZΛ
  obtain ⟨-, -, -, dbd, dzero⟩ := H X hc hγ hBr hR _ hZΛ hZ ⟨z, hz.2⟩
  have hN1 : (1 : ℝ) ≤ ((𝒢.S.TL (n + 1) ∩ X.gs W).ncard : ℝ) := by
    exact_mod_cast (ncard_pos ((𝒢.S.finite_TL hj).inter_of_left _)).2 ⟨z, hz⟩
  have e : linearSize 𝒢.S (n + 1) (X.gs W) = (scaleGrid 𝒢.S (n + 1)).d W ∅ := linearSize_gset hj W
  have h1 : ‖X.Et 𝒱 (X.gs W) q‖ ≤ 1 / 3 * Real.exp (-(23 / 20 * κ * linearSize 𝒢.S (n + 1) (X.gs W))) := by
    rw [e, X.Et_gs 𝒱 hW]
    exact X.Ep_rate 𝒱 hS hE₀ hε hW q
  refine le_trans ?_ (X.three_rate h1 (dbd q hq).1 (dbd q hq).2 (dzero q))
  refine (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) ?_)
  rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans hN1)]
  exact inv_le_one_of_one_le₀ hN1

end WalkFamilies

end CoreLean

end

end
