module

public import CoreLean.ActionCoefficientI
public import CoreLean.ActionDecay

@[expose] public section

/-! # `lem:action-coefficient`(ii): the kernel is real

BALABAN_CORE.tex (`4ce7812bd99d`), proof of `lem:action-coefficient`(ii): "so `Π^a(b, b') = q(b, b')` is real and
symmetric".

By (i), `Π^a(B, B)` is real for fields `B` with values in `𝔤` (`action_coefficient_i`). For a Hermitian `T₀ ≠ 0` of
`𝔤^c`, which lies in `𝔤` (`herm_lieC_mem_lie`), the fields `T₀𝟏_b ± T₀𝟏_{b'}` take values in `𝔤`, so
`4Π^a(T₀𝟏_b, T₀𝟏_{b'}) = Π^a(T₀𝟏_b + T₀𝟏_{b'}, ·) − Π^a(T₀𝟏_b − T₀𝟏_{b'}, ·)` is real (`polar_of_expansion`); it
is `Π^a(b, b')tr T₀²` (`actForm_single`), and `tr T₀² = |T₀|²_{HS} > 0` (`action_kernel_real`). The argument holds
for every symmetric form with a trace expansion which is real on the diagonal at the `𝔤`-valued fields
(`kernel_real_of_diag`).
* `herm_lieC_mem_lie`, `trace_sq_herm`, `kernel_real_of_diag`, `action_kernel_real`. -/

open Set Filter Topology Metric Asymptotics
open scoped Matrix.Norms.L2Operator Matrix

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages RelativeAverage RetainedGauge PairConcrete
  SequenceOperators LatticePaths RetainedVariational WalkLocal ActionAxial

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

omit [NeZero N] in
/-- **A Hermitian element of `𝔤^c` lies in `𝔤`.** -/
lemma herm_lieC_mem_lie {X : Mat} (hX : X ∈ G.lieC) (hH : Xᴴ = X) : X ∈ G.lie := by
  obtain ⟨A, hA, B, hB, rfl⟩ := hX
  have h1 : (A + Complex.I • B)ᴴ = A - Complex.I • B := by
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hA.1, hB.1, Complex.star_def, Complex.conj_I,
      neg_smul, sub_eq_add_neg]
  rw [h1] at hH
  have h2 : (2 * Complex.I) • B = 0 := by
    have e : (A + Complex.I • B) - (A - Complex.I • B) = (2 * Complex.I) • B := by
      rw [mul_smul, two_smul]; abel
    rw [← hH, sub_self] at e
    exact e.symm
  have hB0 : B = 0 := (smul_eq_zero.1 h2).resolve_left (mul_ne_zero two_ne_zero Complex.I_ne_zero)
  rw [hB0, smul_zero, add_zero]
  exact hA

omit [NeZero N] in
/-- `tr T² = |T|²` is real and positive for a Hermitian `T ≠ 0`. -/
lemma trace_sq_herm {T : Mat} (hH : Tᴴ = T) (h0 : T ≠ 0) :
    (Matrix.trace (T * T)).im = 0 ∧ 0 < (Matrix.trace (T * T)).re := by
  have e : Matrix.trace (T * T) = ((∑ i, ∑ j, Complex.normSq (T j i) : ℝ) : ℂ) := by
    have hTT : T * T = Tᴴ * T := by rw [hH]
    rw [hTT, trace_conjTranspose_mul_self]
    push_cast; rfl
  rw [e, Complex.ofReal_im, Complex.ofReal_re]
  refine ⟨rfl, ?_⟩
  obtain ⟨i, j, hij⟩ : ∃ i j, T j i ≠ 0 := by
    by_contra h
    apply h0
    ext a b'
    by_contra hab
    exact h ⟨b', a, hab⟩
  have hpos : 0 < Complex.normSq (T j i) := Complex.normSq_pos.2 hij
  calc (0 : ℝ) < Complex.normSq (T j i) := hpos
    _ ≤ ∑ j', Complex.normSq (T j' i) :=
        Finset.single_le_sum (f := fun j' => Complex.normSq (T j' i)) (fun _ _ => Complex.normSq_nonneg _)
          (Finset.mem_univ j)
    _ ≤ ∑ i', ∑ j', Complex.normSq (T j' i') :=
        Finset.single_le_sum (f := fun i' => ∑ j', Complex.normSq (T j' i'))
          (fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _) (Finset.mem_univ i)

variable (S : SeqDom) {hG : G.LieInput} (Q : PairSetting hG S) {j : ℕ} (hj : j ≤ S.k)

/-- **The coefficients of a symmetric bilinear form with a trace expansion are real** when the form is real on the
diagonal at the fields with values in `𝔤` (the argument of `action_kernel_real` for a general form). -/
theorem kernel_real_of_diag {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Pol : (ι → G.lieCSubmodule hG) → (ι → G.lieCSubmodule hG) → ℂ) (P : ι → ι → ℂ)
    (hexp : ∀ B₁ B₂ : ι → G.lieCSubmodule hG, Pol B₁ B₂ = ∑ b, ∑ b', P b b' * Matrix.trace ((B₁ b : Mat) * (B₂ b' : Mat)))
    (hsym : ∀ b b', P b b' = P b' b)
    (him : ∀ u : ι → G.lieCSubmodule hG, (∀ cb, (u cb : Mat) ∈ G.lie) → (Pol u u).im = 0)
    (T₀ : G.lieCSubmodule hG) (hH : (T₀ : Mat)ᴴ = T₀) (h0 : (T₀ : Mat) ≠ 0) (b b' : ι) : (P b b').im = 0 := by
  classical
  have hTl : (T₀ : Mat) ∈ G.lie := herm_lieC_mem_lie ((GaugeGroup.mem_lieCSubmodule _).mp T₀.2) hH
  have hsingle : ∀ b₀ cb, (((Pi.single b₀ T₀ : ι → G.lieCSubmodule hG) cb : G.lieCSubmodule hG) : Mat) ∈ G.lie :=
    fun b₀ cb => by
      by_cases h : cb = b₀
      · subst h; rw [Pi.single_eq_same]; exact hTl
      · rw [Pi.single_eq_of_ne h]; exact G.zero_mem_lie
  obtain ⟨u, hu⟩ : ∃ u : ι → G.lieCSubmodule hG, u = Pi.single b T₀ := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : ι → G.lieCSubmodule hG, v = Pi.single b' T₀ := ⟨_, rfl⟩
  have hp : ∀ cb, ((u + v) cb : Mat) ∈ G.lie := fun cb => by
    rw [hu, hv]; exact hG.add_mem _ (hsingle b cb) _ (hsingle b' cb)
  have hm : ∀ cb, ((u - v) cb : Mat) ∈ G.lie := fun cb => by
    show ((u cb : G.lieCSubmodule hG) : Mat) - ((v cb : G.lieCSubmodule hG) : Mat) ∈ G.lie
    rw [sub_eq_add_neg, hu, hv]
    exact hG.add_mem _ (hsingle b cb) _ (G.neg_mem_lie (hsingle b' cb))
  have hpol := polar_of_expansion Pol P hexp hsym u v
  have h4 : (4 * Pol u v).im = 0 := by
    rw [← hpol, Complex.sub_im, him _ hp, him _ hm, sub_zero]
  have huv : (Pol u v).im = 0 := by
    rw [Complex.mul_im] at h4
    norm_num at h4
    exact h4
  rw [hu, hv, actForm_single Pol P hexp T₀ b b', Complex.mul_im] at huv
  obtain ⟨hti, htr⟩ := trace_sq_herm hH h0
  rw [hti, mul_zero, zero_add] at huv
  exact (mul_eq_zero.1 huv).resolve_right htr.ne'

/-- **The coefficients of `Π^a` are real.** -/
theorem action_kernel_real (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set Matˣ))
    (haV : 0 < Q.P.aV0) (hr : 0 < Q.P.C_d * cubeEps S Q) (hj1 : 1 ≤ j) (c : ZoneChart S Q univ j hj)
    (P : LBond (zoneT S Q univ j hj) → LBond (zoneT S Q univ j hj) → ℂ)
    (hexp : ∀ B₁ B₂ : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG,
      actForm S Q hj c B₁ B₂ = ∑ b, ∑ b', P b b' * Matrix.trace ((B₁ b : Mat) * (B₂ b' : Mat)))
    (hsym : ∀ b b', P b b' = P b' b) (T₀ : G.lieCSubmodule hG) (hH : (T₀ : Mat)ᴴ = T₀) (h0 : (T₀ : Mat) ≠ 0)
    (b b' : LBond (zoneT S Q univ j hj)) : (P b b').im = 0 := by
  classical
  exact kernel_real_of_diag (actForm S Q hj c) P hexp hsym
    (fun u hu => (action_coefficient_i S Q hj hGc hconn haV hr hj1 c u hu).2) T₀ hH h0 b b'

end RetainedSmallField
end CoreLean

end
