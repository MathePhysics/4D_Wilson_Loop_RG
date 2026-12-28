module

public import CoreLean.RemLocalWrap
public import CoreLean.BGA5
public import CoreLean.NearGraph
public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Algebra.Lie.Semisimple.Basic
public import Mathlib.Algebra.Lie.TraceForm
public import Mathlib.Analysis.CStarAlgebra.Unitary.Connected
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.GroupTheory.GroupAction.Blocks
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.MeasureTheory.Measure.Complex
public import Mathlib.MeasureTheory.Measure.Haar.MulEquivHaarChar
public import Mathlib.MeasureTheory.VectorMeasure.WithDensity
public import Mathlib.Topology.UniformSpace.Ascoli

@[expose] public section

/-! # The numbers of the background clauses

* `AlphaCond`, `exists_alphaCond` : the conditions on the constant `α_b` of the background which the parts (i) and (iii) of
  `prop:localised-action` share; they hold for `Mα_b ≤ c𝗆`.
* `crl₀`, `crlRL_eq` : the number `c_rl` of `lem:remainder-local` depends on the sequence through `L` only. -/

open Set Filter Topology
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge MultiscaleAverages RetainedSmallField
  AverageHolo RemainderLocal WalkFamilies WalkBridge WalkLocal

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

/-- **The conditions on `α_b`** (see the module documentation). -/
structure AlphaCond {hG : G.LieInput} {S : SeqDom} (Q : PairSetting hG S) (c₀ c₅ B₂ cbt C₁₇ αb α₀ : ℝ) : Prop where
  sm : (S.L : ℝ) ^ S.mM * (αb + αb) ≤ c₀
  h16 : 16 * (C₁₇ * ((S.L : ℝ) ^ S.mM * (αb + αb))) ≤ 1
  h20 : 20 * (S.L : ℝ) ^ 4 * (S.L : ℝ) ^ S.mM * αb ≤ c₅
  c : max 1 ((S.L : ℝ) ^ 3 * B₂) * αb ≤ cbt
  Lc : (S.L : ℝ) ^ 2 * (max 1 ((S.L : ℝ) ^ 3 * B₂) * αb) ≤ cbt
  Bc : (S.L : ℝ) ^ 2 * (Q.P.B₃ * (2 * (max 1 ((S.L : ℝ) ^ 3 * B₂) * αb))) ≤ cbt
  adm : Q.P.C_d' * (2 * (max 1 ((S.L : ℝ) ^ 3 * B₂) * αb)) ≤ Q.P.aV1'
  aV1 : 2 * (max 1 ((S.L : ℝ) ^ 3 * B₂) * αb) ≤ Q.P.aV1
  α : max 1 ((S.L : ℝ) ^ 3 * B₂) * αb ≤ α₀ / 2

theorem exists_alphaCond {hG : G.LieInput} {L₀ : ℕ} (P₀ : DerivedConstants hG L₀) (hP₀ : P₀.Good) {c₀ c₅ B₂ cbt C₁₇ : ℝ}
    (hc₀ : 0 < c₀) (hc₅ : 0 < c₅) (hcbt : 0 < cbt) (hC₁₇ : 0 ≤ C₁₇) :
    ∃ c : ℝ, 0 < c ∧ ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = L₀ → Q.P.SameNumbers P₀ → ∀ αb mm α₀ : ℝ, 0 < αb →
      0 < mm → mm ≤ 1 → mm ≤ α₀ → (S.L : ℝ) ^ S.mM * αb ≤ c * mm → AlphaCond Q c₀ c₅ B₂ cbt C₁₇ αb α₀ := by
  obtain ⟨-, -, -, -, haV1, hB₃, -⟩ := id hP₀
  have hB₃0 : 0 < P₀.B₃ := by linarith only [hB₃]
  have hCd0 : 0 < P₀.C_d' := P₀.C_d'_pos
  have haV1' : 0 < P₀.aV1' := P₀.aV1'_pos
  have ev : ∀ X t : ℝ, 0 < t → ∀ᶠ c in 𝓝[>] (0 : ℝ), X * c ≤ t := fun X t ht =>
    ((show Continuous fun c : ℝ => X * c by fun_prop).continuousAt.eventually_lt (x₀ := 0) continuousAt_const
      (by simpa using ht)).filter_mono nhdsWithin_le_nhds |>.mono fun _ h => h.le
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = max 1 ((L₀ : ℝ) ^ 3 * B₂) := ⟨_, rfl⟩
  have hX1 : 1 ≤ X := hX ▸ le_max_left _ _
  have hX0 : 0 ≤ X := zero_le_one.trans hX1
  obtain ⟨c, a1, a2, a3, a4, a5, a6, a7, a8, a9, hc⟩ :=
    ((ev 2 c₀ hc₀).and ((ev (32 * C₁₇) 1 one_pos).and ((ev (20 * (L₀ : ℝ) ^ 4) c₅ hc₅).and ((ev X cbt hcbt).and
      ((ev ((L₀ : ℝ) ^ 2 * X) cbt hcbt).and ((ev ((L₀ : ℝ) ^ 2 * (P₀.B₃ * (2 * X))) cbt hcbt).and
      ((ev (P₀.C_d' * (2 * X)) P₀.aV1' haV1').and ((ev (2 * X) P₀.aV1 haV1).and
      ((ev X (1 / 2) one_half_pos).and self_mem_nhdsWithin))))))))).exists
  have hc0 : 0 < c := hc
  refine ⟨c, hc0, fun S Q hSL hSame αb mm α₀ hαb hmm hmm1 hmα hu => ?_⟩
  obtain ⟨-, -, -, -, e_aV1, e_B₃, -, e_Cd', -, e_aV1', -⟩ := id hSame
  have hM1 : (1 : ℝ) ≤ (S.L : ℝ) ^ S.mM := one_le_pow₀ (by exact_mod_cast S.Lpos)
  have hu1 : (S.L : ℝ) ^ S.mM * αb ≤ c := hu.trans (mul_le_of_le_one_right hc0.le hmm1)
  have hαu : αb ≤ (S.L : ℝ) ^ S.mM * αb := le_mul_of_one_le_left hαb.le hM1
  have key : ∀ {Y t : ℝ}, 0 ≤ Y → Y * c ≤ t → Y * αb ≤ t := fun hY h =>
    (mul_le_mul_of_nonneg_left (hαu.trans hu1) hY).trans h
  have keyM : ∀ {Y t : ℝ}, 0 ≤ Y → Y * c ≤ t → Y * ((S.L : ℝ) ^ S.mM * αb) ≤ t := fun hY h =>
    (mul_le_mul_of_nonneg_left hu1 hY).trans h
  have hLr : (S.L : ℝ) = (L₀ : ℝ) := by rw [hSL]
  have h1 := keyM zero_le_two a1
  have h2 := keyM (by positivity) a2
  have h3 := keyM (by positivity) a3
  have h5 := key (by positivity) a5
  have h6 := key (by positivity) a6
  have h7 := key (by positivity) a7
  have h8 := key (by positivity) a8
  have h9 : X * αb ≤ 1 / 2 * mm :=
    calc X * αb ≤ X * (c * mm) := mul_le_mul_of_nonneg_left (hαu.trans hu) hX0
      _ = X * c * mm := (mul_assoc _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right a9 hmm.le
  constructor
  · linarith only [h1]
  · linarith only [h2]
  · rw [hLr] at h3 ⊢; linarith only [h3]
  · rw [hLr, ← hX]; exact key hX0 a4
  · rw [hLr, ← hX]; linarith only [h5]
  · rw [e_B₃, hLr, ← hX]; linarith only [h6]
  · rw [e_Cd', e_aV1', hLr, ← hX]; linarith only [h7]
  · rw [e_aV1, hLr, ← hX]; linarith only [h8]
  · rw [hLr, ← hX]; linarith only [h9, hmα]

/-- **The number `c_rl` at `L`, `h`** of a sequence `R₀`. -/
def crl₀ (K cm : ℝ) (hG : G.LieInput) (rM : ℝ) (R₀ : SeqDom) (c₁₂ C₁₉ θ β a₄ B_H : ℝ) : ℝ :=
  crlOf K (2 * Lr (hS R₀) ^ 3) (Cul (hS R₀) rM) (a7 (hS R₀) rM)
    ‖(G.lieCSubmodule hG).subtypeL.comp (lieCProj hG)‖ c₁₂ cm (detK hG) C₁₉
    (R₀.toContSeq.c1 (1 / 4) θ) (30 * (R₀.L : ℝ) ^ 4 * (R₀.L : ℝ) ^ (2 * β)) a₄ B_H

theorem c1_eq {T R₀ : SeqDom} (h : T.L = R₀.L) (α δ : ℝ) : T.toContSeq.c1 α δ = R₀.toContSeq.c1 α δ := by
  change 2 ^ 21 * (T.L : ℝ) ^ 8 * Real.exp (2 * (α * δ)) * (α * δ)⁻¹ ^ 4 =
    2 ^ 21 * (R₀.L : ℝ) ^ 8 * Real.exp (2 * (α * δ)) * (α * δ)⁻¹ ^ 4
  rw [h]

theorem crl₀_pos {K cm : ℝ} (hK : 0 ≤ K) (hcm : 0 < cm) (hG : G.LieInput) {rM : ℝ} (hrM : 0 < rM) (R₀ : SeqDom)
    {c₁₂ C₁₉ θ β a₄ B_H : ℝ} (hc₁₂ : 0 < c₁₂) (hC₁₉ : 0 ≤ C₁₉) (hθ : 0 < θ) (ha₄ : 0 < a₄) (hBH : 0 ≤ B_H) :
    0 < crl₀ K cm hG rM R₀ c₁₂ C₁₉ θ β a₄ B_H := by
  have hCul : 0 ≤ Cul (hS R₀) rM := by unfold Cul; positivity
  have hLr : 0 ≤ Lr (hS R₀) := (Lr_pos (hS R₀)).le
  exact crlOf_pos hK (by positivity) hCul (a7_pos hrM) (norm_nonneg _) hc₁₂ hcm (detK_pos hG).le hC₁₉
    (CoreLean.WalkFamilies.c1_pos R₀ (by norm_num) hθ).le (by positivity) ha₄ hBH

theorem crlRL_eq (K cm : ℝ) (hG : G.LieInput) (rM : ℝ) {S R₀ : SeqDom} (hSL : S.L = R₀.L) (n mw : ℕ)
    (hmw : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw) (c₁₂ C₁₉ θ β a₄ B_H : ℝ) :
    crlRL K cm hG rM S n mw hmw hC c₁₂ C₁₉ θ β a₄ B_H = crl₀ K cm hG rM R₀ c₁₂ C₁₉ θ β a₄ B_H := by
  have hSh : hS S = hS R₀ := by change (S.L - 1) / 2 = (R₀.L - 1) / 2; rw [hSL]
  unfold crlRL crl₀
  rw [c1_eq (T := walkSeq S n mw hmw hC) hSL, hSh, hSL]

end RetainedUnit
end CoreLean

end
