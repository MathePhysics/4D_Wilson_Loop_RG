/-
The expansion of the integrand of a fluctuation integral (the first step of the proof of `lem:fluctuation-identity` of
BALABAN_CORE.tex, at the step).

* `FluctData.full`: the integrand `∏_bχ_b·e^{Σ_Y𝐕(Y)}∏_G𝒳_G`;
* `full_eq`: it is the sum over the pairs `(𝐃, P)` of `(-1)^{|P|}` times the integrands of the pairs;
* `actTerm_cut`: the integrand of a pair is a function of the field on `S₀(Z_0(𝐃, P))`; `actTerm_bdd`: it is bounded.
-/
module

public import CoreLean.FluctuationIdentityAlg
public import CoreLean.StepActMean
public import CoreLean.StepActProd

@[expose] public section

open Set MeasureTheory Filter
open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages
  RetainedGauge RetainedUnit SequenceOperators CompressedInverse ConcretePairing RetainedSmallField ComplexGauss
  ConjAlgebra ActStep Contracted Contracted.Grid

variable {N : ℕ} [NeZero N]

variable {G : GaugeGroup N} {S : SeqDom} {n : ℕ} {Λ : Finset (scaleGrid S (n + 1)).Idx} {Sb : Set (Bd S n)}
  {Pr : Type*} [NormedAddCommGroup Pr] [NormedSpace ℂ Pr] {𝓛 : Set Pr} {𝔸 : Type*} [NormedCommRing 𝔸] [NormedAlgebra ℂ 𝔸]
  {Gm : Type*} {κ E₀ εV t : ℝ} (d : FluctData G S n Λ Sb 𝓛 𝔸 Gm κ E₀ εV t)

/-- **The integrand of a fluctuation integral** with the marked factors of `𝔊'`. -/
def FluctData.full (𝔊' : Finset Gm) (l : Pr) (A : Fd N S n) : 𝔸 :=
  ((∏ b ∈ Finset.univ.filter (· ∈ Sb), d.χ b (A b.1 b.2) : ℝ) : ℂ) •
    (Complex.exp (∑ Y ∈ Finset.univ.filter (Meets Λ), d.V Y l (cut (S₀ S n Sb Y) A)) •
      ∏ g ∈ 𝔊', d.X g l (cut (S₀ S n Sb (d.D g)) A))

/-- All the pairs `(𝐃, P)` for the marked factors of `𝔊'`. -/
def FluctData.allp (𝔊' : Finset Gm) : Finset (Finset (Finset (scaleGrid S n).Idx) × Finset (Bd S n)) :=
  Finset.univ.filter fun p => (∀ Y ∈ p.1, Meets Λ Y) ∧ ∀ b ∈ p.2, b ∈ Sb ∧ b ∉ S₀ S n Sb (d.Y0 𝔊' p.1)

omit [NeZero N] in
/-- **The expansion of the integrand** over the pairs. -/
theorem FluctData.full_eq (𝔊' : Finset Gm) (l : Pr) (A : Fd N S n) :
    d.full 𝔊' l A = ∑ p ∈ d.allp 𝔊', (-1 : ℂ) ^ p.2.card • d.actTerm 𝔊' l p.1 (d.cutF 𝔊' p.1 p.2) A := by
  have h1 : Complex.exp (∑ Y ∈ Finset.univ.filter (Meets Λ), d.V Y l (cut (S₀ S n Sb Y) A)) =
      ∑ D ∈ (Finset.univ.filter (Meets Λ)).powerset, d.mayer l D A := by
    rw [Complex.exp_sum]
    exact FluctuationIdentityAlg.chi_expansion _ fun Y => Complex.exp (d.V Y l (cut (S₀ S n Sb Y) A))
  have h2 : ∀ D : Finset (Finset (scaleGrid S n).Idx),
      ((∏ b ∈ Finset.univ.filter (· ∈ Sb), d.χ b (A b.1 b.2) : ℝ) : ℂ) =
        ∑ P ∈ (Finset.univ.filter (· ∈ Sb) \ Finset.univ.filter (· ∈ S₀ S n Sb (d.Y0 𝔊' D))).powerset,
          (-1 : ℂ) ^ P.card * d.cutF 𝔊' D P A := fun D => by
    have hS : Finset.univ.filter (· ∈ S₀ S n Sb (d.Y0 𝔊' D)) ⊆ Finset.univ.filter (· ∈ Sb) := fun b hb =>
      Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hb).2.1⟩
    rw [FluctuationIdentityAlg.chi_split _ _ hS fun b => d.χ b (A b.1 b.2), Finset.mul_sum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun P _ => ?_
    have h3 : ∏ b ∈ P, (d.χ b (A b.1 b.2) - 1) = (-1 : ℝ) ^ P.card * ∏ b ∈ P, (1 - d.χ b (A b.1 b.2)) := by
      rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun b _ => by ring
    unfold FluctData.cutF
    rw [h3, mul_left_comm, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one]
  unfold FluctData.full
  rw [h1, Finset.sum_smul, Finset.smul_sum, Finset.sum_finset_product' (d.allp 𝔊') (Finset.univ.filter (Meets Λ)).powerset
    (fun D => (Finset.univ.filter (· ∈ Sb) \ Finset.univ.filter (· ∈ S₀ S n Sb (d.Y0 𝔊' D))).powerset) (fun p => ?_)
    (f := fun D P => (-1 : ℂ) ^ P.card • d.actTerm 𝔊' l D (d.cutF 𝔊' D P) A)]
  · refine Finset.sum_congr rfl fun D _ => ?_
    rw [h2 D, Finset.sum_smul]
    exact Finset.sum_congr rfl fun P _ => mul_smul _ _ _
  · unfold FluctData.allp
    rw [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powerset]
    constructor
    · rintro ⟨-, h3, h4⟩
      exact ⟨fun Y hY => Finset.mem_filter.2 ⟨Finset.mem_univ _, h3 Y hY⟩, fun b hb => Finset.mem_sdiff.2
        ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, (h4 b hb).1⟩, fun h5 => (h4 b hb).2 (Finset.mem_filter.1 h5).2⟩⟩
    · rintro ⟨h3, h4⟩
      exact ⟨Finset.mem_univ _, fun Y hY => (Finset.mem_filter.1 (h3 hY)).2, fun b hb =>
        ⟨(Finset.mem_filter.1 (Finset.mem_sdiff.1 (h4 hb)).1).2, fun h5 => (Finset.mem_sdiff.1 (h4 hb)).2
          (Finset.mem_filter.2 ⟨Finset.mem_univ _, h5⟩)⟩⟩

omit [NeZero N] in
/-- **The integrand of a pair** is a function of the field on the bonds of `S₀(Z_0(𝐃, P))`. -/
theorem FluctData.actTerm_cut (hn : n ≤ S.k) (𝔊' : Finset Gm) (l : Pr) (D : Finset (Finset (scaleGrid S n).Idx))
    {P : Finset (Bd S n)} (hP : ∀ b ∈ P, b ∈ Sb) (A : Fd N S n) :
    d.actTerm 𝔊' l D (d.cutF 𝔊' D P) (cut (S₀ S n Sb (d.Z0 𝔊' D P)) A) = d.actTerm 𝔊' l D (d.cutF 𝔊' D P) A := by
  have hs := d.Y0_sub 𝔊' D P
  have hv : ∀ b ∈ S₀ S n Sb (d.Z0 𝔊' D P), cut (S₀ S n Sb (d.Z0 𝔊' D P)) A b.1 b.2 = A b.1 b.2 := fun b hb => ite_eq_left hb
  have h1 : d.mayer l D (cut (S₀ S n Sb (d.Z0 𝔊' D P)) A) = d.mayer l D A := Finset.prod_congr rfl fun Y hY => by
    have h4 : Y ⊆ d.Y0 𝔊' D := fun c hc => Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨Y, hY, hc⟩)
    rw [cut_cut (S₀_mono (h4.trans hs))]
  have h2 : ∏ g ∈ 𝔊', d.X g l (cut (S₀ S n Sb (d.D g)) (cut (S₀ S n Sb (d.Z0 𝔊' D P)) A)) =
      ∏ g ∈ 𝔊', d.X g l (cut (S₀ S n Sb (d.D g)) A) := Finset.prod_congr rfl fun g hg => by
    have h4 : d.D g ⊆ d.Y0 𝔊' D := fun c hc => Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨g, hg, hc⟩)
    rw [cut_cut (S₀_mono (h4.trans hs))]
  have h3 : d.cutF 𝔊' D P (cut (S₀ S n Sb (d.Z0 𝔊' D P)) A) = d.cutF 𝔊' D P A := by
    unfold FluctData.cutF
    congr 1
    refine congrArg₂ _ (Finset.prod_congr rfl fun b hb => ?_) (Finset.prod_congr rfl fun b hb => ?_)
    · rw [hv b (S₀_mono hs (Finset.mem_filter.1 hb).2)]
    · rw [hv b (d.P_sub hn 𝔊' D hb (hP b hb))]
  unfold FluctData.actTerm
  rw [h1, h2, h3]

/-- **The integrand of a pair is bounded** on the real fields. -/
theorem FluctData.actTerm_bdd [NormOneClass 𝔸] (ht : 0 < t) (𝔊' : Finset Gm) {l : Pr} (hl : l ∈ 𝓛)
    {D : Finset (Finset (scaleGrid S n).Idx)} (hD : ∀ Y ∈ D, Meets Λ Y) (P : Finset (Bd S n)) :
    ∃ K : ℝ, ∀ B : Fd N S n, (∀ μ y, B μ y ∈ G.lie) → ‖d.actTerm 𝔊' l D (d.cutF 𝔊' D P) B‖ ≤ K := by
  obtain ⟨v, hv⟩ : ∃ v : Finset (scaleGrid S n).Idx → ℝ, ∀ Y, v Y = 1 / 2 * ∑ _b : Bd S n, ∑ _b' : Bd S n,
      εV * Real.exp (-2 * κ * (dn Y + Y.card)) * t * t + E₀ * εV * Real.exp (-(4 / 5) * κ * dn Y) := ⟨_, fun _ => rfl⟩
  have hVb : ∀ Y, Meets Λ Y → ∀ B ∈ SmallFd G (S₀ S n Sb Y) t, ‖d.V Y l B‖ ≤ v Y := fun Y hY B hB => by
    obtain ⟨Qf, V'', e, h1, h2⟩ := d.V_bd Y hY l hl B hB
    rw [e, hv]
    refine (norm_add_le _ _).trans (add_le_add ?_ h2)
    rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ =>
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun b' _ => ?_))) (by norm_num)
    have h3 := (hB.2.2 b.1 b.2).le
    have h4 := (hB.2.2 b'.1 b'.2).le
    have h5 := (norm_nonneg (Qf b b')).trans (h1 b b')
    refine ((Qf b b' _).le_opNorm _).trans (mul_le_mul ?_ h4 (norm_nonneg _) (mul_nonneg h5 ht.le))
    exact ((Qf b b').le_opNorm _).trans (mul_le_mul (h1 b b') h3 (norm_nonneg _) h5)
  have hXs : ∀ g, 0 ≤ d.Xs g := fun g => by
    have h3 : (0 : Fd N S n) ∈ SmallFd G (S₀ S n Sb (d.D g)) t :=
      ⟨fun _ _ => G.zero_mem_lie, fun _ _ _ => rfl, fun _ _ => by
        show ‖(0 : Matrix (Fin N) (Fin N) ℂ)‖ < t
        rw [norm_zero]; exact ht⟩
    exact (norm_nonneg _).trans (d.X_bd g l hl 0 h3)
  have hK : 0 ≤ (∏ Y ∈ D, (Real.exp (v Y) + 1)) * ∏ g ∈ 𝔊', d.Xs g :=
    mul_nonneg (Finset.prod_nonneg fun Y _ => by positivity) (Finset.prod_nonneg fun g _ => hXs g)
  refine ⟨(∏ Y ∈ D, (Real.exp (v Y) + 1)) * ∏ g ∈ 𝔊', d.Xs g, fun B hB => ?_⟩
  unfold FluctData.actTerm
  by_cases hs : ∃ b ∈ S₀ S n Sb (d.Y0 𝔊' D), t ≤ ‖B b.1 b.2‖
  · rw [(d.cutF_factor ht (le_refl (0 : ℝ)) 𝔊' D P).zero B hB hs, zero_smul, norm_zero]
    exact hK
  · push Not at hs
    obtain ⟨h1, h2⟩ := d.small_parts ht 𝔊' D hB hs
    have h7 : 0 ≤ ∏ b ∈ P, (1 - d.χ b (B b.1 b.2)) := Finset.prod_nonneg fun b _ => sub_nonneg.2 (d.χ_le b _)
    have h7' : ∏ b ∈ P, (1 - d.χ b (B b.1 b.2)) ≤ 1 :=
      Finset.prod_le_one₀ (fun b _ => sub_nonneg.2 (d.χ_le b _)) fun b _ => sub_le_self _ (d.χ_nonneg b _)
    have h8 : ∏ b ∈ Finset.univ.filter (· ∈ S₀ S n Sb (d.Y0 𝔊' D)), d.χ b (B b.1 b.2) ≤ 1 :=
      Finset.prod_le_one₀ (fun b _ => d.χ_nonneg b _) fun b _ => d.χ_le b _
    have h9 : 0 ≤ ∏ b ∈ Finset.univ.filter (· ∈ S₀ S n Sb (d.Y0 𝔊' D)), d.χ b (B b.1 b.2) :=
      Finset.prod_nonneg fun b _ => d.χ_nonneg b _
    have c1 : ‖d.cutF 𝔊' D P B‖ ≤ 1 := by
      unfold FluctData.cutF
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h9 h7)]
      exact mul_le_one₀ h8 h7 h7'
    have c2 : ‖d.mayer l D B‖ ≤ ∏ Y ∈ D, (Real.exp (v Y) + 1) := by
      unfold FluctData.mayer
      rw [norm_prod]
      refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun Y hY => ?_
      refine (norm_sub_le _ _).trans (add_le_add ?_ (le_of_eq norm_one))
      rw [Complex.norm_exp]
      exact Real.exp_le_exp.2 ((Complex.re_le_norm _).trans (hVb Y (hD Y hY) _ (h1 Y hY)))
    have c3 : ‖∏ g ∈ 𝔊', d.X g l (cut (S₀ S n Sb (d.D g)) B)‖ ≤ ∏ g ∈ 𝔊', d.Xs g :=
      (Finset.norm_prod_le _ _).trans (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun g hg => d.X_bd g l hl _ (h2 g hg))
    rw [norm_smul, norm_smul]
    have c4 := mul_le_mul c2 c3 (norm_nonneg _) ((norm_nonneg _).trans c2)
    have c5 := mul_le_mul c1 c4 (by positivity) zero_le_one
    rwa [one_mul] at c5

end WalkFamilies
end CoreLean

end
