module

public import CoreLean.WilsonLoop.Core.InterpolatedGaugeFamily
public import CoreLean.WilsonLoop.Core.JoinedReal

/-!
# A holomorphic family of forms for the current of a base

Core, `lem:base-current`, `def:evaluation-pairs`(E4): the forms `K`, `ψ`, `p` with `J = D^*_UK + D_Uψ + p` need only exist pointwise. Along a family over one gauge field `U`, which is holomorphic on the segment from `-i` to `i` and real at real parameters, they can then
be chosen as holomorphic functions which are real at real parameters. The conditions on `K` and `ψ` are convex, so a mean of the forms at finitely many points of the segment with the weights of Bernstein satisfies them with the same bounds, and only the bound of `p` is
larger, by an arbitrarily small factor.

## Main statements

* `segmentMean`: the mean, with its values and bounds.
* `exists_analytic_secondForms`: the holomorphic family of forms.
-/

@[expose] public section

open Set Filter

open scoped Matrix Matrix.Norms.L2Operator unitInterval Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceOperators PairConcrete MovedPlaquette RetainedSmallField LatticePaths

variable {N : ℕ} {G : GaugeGroup N}

/-! ### The mean -/

/-- **The mean along the segment** of values `c k` at the points `(2k/n - 1)i`: a polynomial in `z`, which is real at real `z`. -/
def segmentMean (n : ℕ) (c : Fin (n + 1) → Matrix (Fin N) (Fin N) ℂ) (z : ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  (1 / 2 : ℂ) • (bernsteinSum n c ((1 - Complex.I * z) / 2) + bernsteinSum n (fun k ↦ (c k)ᴴ) ((1 + Complex.I * z) / 2))

theorem differentiable_segmentMean (n : ℕ) (c : Fin (n + 1) → Matrix (Fin N) (Fin N) ℂ) : Differentiable ℂ (segmentMean n c) := by
  have h₁ : Differentiable ℂ fun z : ℂ ↦ (1 - Complex.I * z) / 2 := by fun_prop
  have h₂ : Differentiable ℂ fun z : ℂ ↦ (1 + Complex.I * z) / 2 := by fun_prop
  exact (((differentiable_bernsteinSum n c).comp h₁).add ((differentiable_bernsteinSum n fun k ↦ (c k)ᴴ).comp h₂)).const_smul (1 / 2 : ℂ)

theorem segmentMean_mem_lieC (hG : G.LieInput) {n : ℕ} {c : Fin (n + 1) → Matrix (Fin N) (Fin N) ℂ} (hc : ∀ k, c k ∈ G.lieC) (z : ℂ) : segmentMean n c z ∈ G.lieC :=
  (GaugeGroup.lieCSubmodule hG).smul_mem _ ((GaugeGroup.lieCSubmodule hG).add_mem (bernsteinSum_mem_lieC hG hc _) (bernsteinSum_mem_lieC hG (fun k ↦ GaugeGroup.conjTranspose_mem_lieC (hc k)) _))

theorem segmentMean_mem_lie (hG : G.LieInput) {n : ℕ} {c : Fin (n + 1) → Matrix (Fin N) (Fin N) ℂ} (hc : ∀ k, c k ∈ G.lieC) (r : ℝ) : segmentMean n c r ∈ G.lie := by
  have h₁ : bernsteinSum n (fun k ↦ (c k)ᴴ) ((1 + Complex.I * r) / 2) = (bernsteinSum n c ((1 - Complex.I * r) / 2))ᴴ := by
    rw [conjTranspose_bernsteinSum]
    congr 1
    simp only [map_div₀, map_sub, map_mul, map_one, Complex.conj_I, Complex.conj_ofReal, map_ofNat]
    ring
  rw [segmentMean, h₁]
  exact (GaugeGroup.lieC_parts hG (bernsteinSum_mem_lieC hG hc _)).1

/-! ### Linearity over the real numbers -/

theorem segmentMean_add (n : ℕ) (c d : Fin (n + 1) → Matrix (Fin N) (Fin N) ℂ) (z : ℂ) : segmentMean n (fun k ↦ c k + d k) z = segmentMean n c z + segmentMean n d z := by
  simp only [segmentMean, bernsteinSum, Matrix.conjTranspose_add, smul_add, Finset.sum_add_distrib]
  abel

theorem segmentMean_smul (n : ℕ) (a : ℝ) (c : Fin (n + 1) → Matrix (Fin N) (Fin N) ℂ) (z : ℂ) : segmentMean n (fun k ↦ (a : ℂ) • c k) z = (a : ℂ) • segmentMean n c z := by
  have h (k : Fin (n + 1)) : ((a : ℂ) • c k)ᴴ = (a : ℂ) • (c k)ᴴ := by rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal]
  simp only [segmentMean, bernsteinSum, h, smul_add, Finset.smul_sum, smul_smul]
  congr 1 <;> exact Finset.sum_congr rfl fun k _ ↦ by congr 1; ring

theorem segmentMean_neg (n : ℕ) (c : Fin (n + 1) → Matrix (Fin N) (Fin N) ℂ) (z : ℂ) : segmentMean n (fun k ↦ -c k) z = -segmentMean n c z := by
  have h := segmentMean_smul n (-1) c z
  simpa only [Complex.ofReal_neg, Complex.ofReal_one, neg_smul, one_smul] using h

theorem segmentMean_sub (n : ℕ) (c d : Fin (n + 1) → Matrix (Fin N) (Fin N) ℂ) (z : ℂ) : segmentMean n (fun k ↦ c k - d k) z = segmentMean n c z - segmentMean n d z := by
  simp only [sub_eq_add_neg]
  rw [segmentMean_add n c (fun k ↦ -d k) z, segmentMean_neg]

theorem segmentMean_zero (n : ℕ) (z : ℂ) : segmentMean n (fun _ ↦ (0 : Matrix (Fin N) (Fin N) ℂ)) z = 0 := by
  simp only [segmentMean, bernsteinSum, Matrix.conjTranspose_zero, smul_zero, Finset.sum_const_zero, add_zero]

theorem segmentMean_sum {ι : Type*} (s : Finset ι) (n : ℕ) (c : ι → Fin (n + 1) → Matrix (Fin N) (Fin N) ℂ) (z : ℂ) : segmentMean n (fun k ↦ ∑ i ∈ s, c i k) z = ∑ i ∈ s, segmentMean n (c i) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact segmentMean_zero n z
  | insert i s hi h => simp only [Finset.sum_insert hi]; rw [segmentMean_add n (c i) (fun k ↦ ∑ i ∈ s, c i k) z, h]

/-- The mean commutes with the adjoint action of a unitary matrix. -/
theorem Ad_segmentMean {V : (Matrix (Fin N) (Fin N) ℂ)ˣ} (hV : V ∈ G.carrier) (n : ℕ) (c : Fin (n + 1) → Matrix (Fin N) (Fin N) ℂ) (z : ℂ) : Ad V (segmentMean n c z) = segmentMean n (fun k ↦ Ad V (c k)) z := by
  have h (k : Fin (n + 1)) : (Ad V (c k))ᴴ = Ad V (c k)ᴴ := SmallFieldDecay.Ad_conjTranspose (G.unitary _ hV) (c k)
  simp only [segmentMean, bernsteinSum, h, Ad_smul, Ad_add, CoreLean.Ad_sum]

section Operators

variable {n : ℕ} [NeZero n]

/-- The mean commutes with `D^*_U` for a real gauge field. -/
theorem Ds2_segmentMean (a : ℝ) {U : Config N n} (hU : LatticeKappa.IsGField G U) (m : ℕ) (K : Fin (m + 1) → Form2 N n) (z : ℂ) (μ : Fin 4) (x : Site n) :
    Ds2 (a : ℂ) U (fun μ ν x ↦ segmentMean m (fun k ↦ K k μ ν x) z) μ x = segmentMean m (fun k ↦ Ds2 (a : ℂ) U (K k) μ x) z := by
  simp only [Ds2, Dbw]
  rw [segmentMean_sum Finset.univ m (fun ν k ↦ if ν ≠ μ then (a : ℂ)⁻¹ • (Ad (U.val ⟨x, ν, false⟩) (K k ν μ (x - unit n ν)) - K k ν μ x) else 0) z]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  split_ifs with h
  · rw [Ad_segmentMean (hU.val_mem ⟨x, ν, false⟩), ← segmentMean_sub, ← Complex.ofReal_inv, ← segmentMean_smul]
  · exact (segmentMean_zero m z).symm

/-- The mean commutes with `D_U` for a real gauge field. -/
theorem D0_segmentMean (a : ℝ) {U : Config N n} (hU : LatticeKappa.IsGField G U) (m : ℕ) (ψ : Fin (m + 1) → Form0 N n) (z : ℂ) (μ : Fin 4) (x : Site n) :
    D0 (a : ℂ) U (fun x ↦ segmentMean m (fun k ↦ ψ k x) z) μ x = segmentMean m (fun k ↦ D0 (a : ℂ) U (ψ k) μ x) z := by
  simp only [D0, Dfw]
  rw [Ad_segmentMean (hU μ x), ← segmentMean_sub, ← Complex.ofReal_inv, ← segmentMean_smul]

end Operators

/-! ### Bounds on the segment -/

private theorem segment_points {y : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1) : (1 + y) / 2 ∈ I ∧ (1 - y) / 2 ∈ I ∧ (1 - Complex.I * (y * Complex.I)) / 2 = (((1 + y) / 2 : ℝ) : ℂ) ∧ (1 + Complex.I * (y * Complex.I)) / 2 = (((1 - y) / 2 : ℝ) : ℂ) := by
  refine ⟨⟨by linarith only [hy.1], by linarith only [hy.2]⟩, ⟨by linarith only [hy.2], by linarith only [hy.1]⟩, ?_, ?_⟩
  · push_cast
    linear_combination (-(y : ℂ) / 2) * Complex.I_mul_I
  · push_cast
    linear_combination ((y : ℂ) / 2) * Complex.I_mul_I

private theorem bernsteinSum_eq (n : ℕ) (c : Fin (n + 1) → Matrix (Fin N) (Fin N) ℂ) (x : I) : bernsteinSum n c ((x : ℝ) : ℂ) = ∑ k : Fin (n + 1), bernstein n k x • c k := by
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [bernstein_apply, ← Complex.coe_smul]
  push_cast
  rfl

/-- **A bound of the values bounds the mean** on the segment, because the weights are nonnegative with the sum one. -/
theorem norm_segmentMean_le {n : ℕ} {c : Fin (n + 1) → Matrix (Fin N) (Fin N) ℂ} {r : ℝ} (hc : ∀ k, ‖c k‖ ≤ r) {y : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1) : ‖segmentMean n c (y * Complex.I)‖ ≤ r := by
  have hb {d : Fin (n + 1) → Matrix (Fin N) (Fin N) ℂ} (hd : ∀ k, ‖d k‖ ≤ r) (x : I) : ‖bernsteinSum n d ((x : ℝ) : ℂ)‖ ≤ r := by
    rw [bernsteinSum_eq]
    calc ‖∑ k : Fin (n + 1), bernstein n k x • d k‖ ≤ ∑ k : Fin (n + 1), bernstein n k x * r := by
          refine norm_sum_le_of_le _ fun k _ ↦ ?_
          rw [norm_smul, Real.norm_of_nonneg bernstein_nonneg]
          exact mul_le_mul_of_nonneg_left (hd k) bernstein_nonneg
      _ = r := by rw [← Finset.sum_mul, bernstein.probability, one_mul]
  obtain ⟨x₁, x₂, e₁, e₂⟩ := segment_points hy
  have h₁ := hb hc ⟨_, x₁⟩
  have h₂ := hb (d := fun k ↦ (c k)ᴴ) (fun k ↦ (Matrix.l2_opNorm_conjTranspose (c k)).trans_le (hc k)) ⟨_, x₂⟩
  rw [segmentMean, e₁, e₂, norm_smul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
  linarith only [h₁, h₂, norm_add_le (bernsteinSum n c (((1 + y) / 2 : ℝ) : ℂ)) (bernsteinSum n (fun k ↦ (c k)ᴴ) (((1 - y) / 2 : ℝ) : ℂ))]

theorem mul_norm_segmentMean_le {n : ℕ} {c : Fin (n + 1) → Matrix (Fin N) (Fin N) ℂ} {s r : ℝ} (hs : 0 ≤ s) (hc : ∀ k, s * ‖c k‖ ≤ r) {y : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1) : s * ‖segmentMean n c (y * Complex.I)‖ ≤ r := by
  have e (X : Matrix (Fin N) (Fin N) ℂ) : s * ‖X‖ = ‖(s : ℂ) • X‖ := by rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hs]
  rw [e, ← segmentMean_smul]
  exact norm_segmentMean_le (fun k ↦ (e (c k)).symm.trans_le (hc k)) hy

/-- **The means of a continuous symmetric family approximate it** uniformly on the segment. -/
theorem exists_norm_sub_segmentMean_le {ι : Type*} [Fintype ι] {f : ℂ → ι → Matrix (Fin N) (Fin N) ℂ} (hf : ∀ i, ContinuousOn (fun y : ℝ ↦ f (y * Complex.I) i) (Icc (-1) 1))
    (hs : ∀ y ∈ Icc (-1 : ℝ) 1, ∀ i, f ((-y : ℝ) * Complex.I) i = (f (y * Complex.I) i)ᴴ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ n : ℕ, ∀ y ∈ Icc (-1 : ℝ) 1, ∀ i, ‖f (y * Complex.I) i - segmentMean n (fun k ↦ f ((2 * (bernstein.z k : ℝ) - 1 : ℝ) * Complex.I) i) (y * Complex.I)‖ ≤ δ := by
  have hI (x : I) : 2 * (x : ℝ) - 1 ∈ Icc (-1 : ℝ) 1 := ⟨by linarith only [x.2.1], by linarith only [x.2.2]⟩
  obtain ⟨F, hF⟩ : ∃ F : C(I, ι → Matrix (Fin N) (Fin N) ℂ), ∀ x i, F x i = f ((2 * (x : ℝ) - 1 : ℝ) * Complex.I) i :=
    ⟨⟨fun x i ↦ f ((2 * (x : ℝ) - 1 : ℝ) * Complex.I) i, continuous_pi fun i ↦ (hf i).comp_continuous (f := fun x : I ↦ 2 * (x : ℝ) - 1) (by fun_prop) hI⟩, fun _ _ ↦ rfl⟩
  obtain ⟨n, hn⟩ := ((Metric.tendsto_atTop.1 (bernsteinApproximation_uniform F)) δ hδ).imp fun n h ↦ h n le_rfl
  refine ⟨n, fun y hy i ↦ ?_⟩
  obtain ⟨c, hc⟩ : ∃ c : Fin (n + 1) → Matrix (Fin N) (Fin N) ℂ, c = fun k ↦ f ((2 * (bernstein.z k : ℝ) - 1 : ℝ) * Complex.I) i := ⟨_, rfl⟩
  have hP (x : I) : ‖bernsteinSum n c ((x : ℝ) : ℂ) - f ((2 * (x : ℝ) - 1 : ℝ) * Complex.I) i‖ ≤ δ := by
    have h₁ := (dist_le_pi_dist _ _ i).trans ((ContinuousMap.dist_apply_le_dist (f := bernsteinApproximation n F) (g := F) x).trans hn.le)
    rw [dist_eq_norm, hF] at h₁
    convert h₁ using 3
    rw [bernsteinSum_eq, bernsteinApproximation.apply, Finset.sum_apply]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [Pi.smul_apply, hF, hc]
  obtain ⟨x₁, x₂, e₁, e₂⟩ := segment_points hy
  have h₁ := hP ⟨_, x₁⟩
  have h₂ := hP ⟨_, x₂⟩
  rw [show 2 * ((1 + y) / 2) - 1 = y by ring] at h₁
  rw [show 2 * ((1 - y) / 2) - 1 = -y by ring, hs y hy i, ← Matrix.l2_opNorm_conjTranspose, Matrix.conjTranspose_sub, conjTranspose_bernsteinSum, Complex.conj_ofReal, Matrix.conjTranspose_conjTranspose] at h₂
  rw [← hc, segmentMean, e₁, e₂]
  have e₃ (X Y Z : Matrix (Fin N) (Fin N) ℂ) : Z - (1 / 2 : ℂ) • (X + Y) = -((1 / 2 : ℂ) • ((X - Z) + (Y - Z))) := by module
  rw [e₃, norm_neg, norm_smul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
  linarith only [norm_add_le (bernsteinSum n c (((1 + y) / 2 : ℝ) : ℂ) - f (y * Complex.I) i) (bernsteinSum n (fun k ↦ (c k)ᴴ) (((1 - y) / 2 : ℝ) : ℂ) - f (y * Complex.I) i), h₁, h₂]

/-! ### The family of forms -/

variable [NeZero N] {S : SeqDom}

/-- **The holomorphic family of forms** (Core, `lem:base-current`, `def:evaluation-pairs`(E4)). Let `J(z)` be a family of second entries over one gauge field `U`, holomorphic on the segment from `-i` to `i` and real at real parameters. If at every point of the segment the
second entry has some forms with the bounds of (E4) with the factors `d_i`, then it has forms with the factors `(1 + ε)d_i` which are holomorphic in `z` and real at real `z`. -/
theorem exists_analytic_secondForms (hG : G.LieInput) {βd CJ ε : ℝ} {Ω : ℕ → Set (Tor (ellT S.L S.mT))} {j : ℕ} {X : Set (Tor (ellT S.L S.mT))} {d ρ₀ ρ₁ : ℕ → ℝ} {U : Config N (SequenceAverages.N0 S)} {J : ℂ → Form1 N (SequenceAverages.N0 S)}
    (hU : ∀ μ x, U μ x ∈ G.carrier) (hd : ∀ i ≤ j, 0 < d i * (ρ₀ i / CJ)) (hd₀ : ∀ i ≤ j, 0 ≤ d i * ρ₀ i) (hd₁ : ∀ i ≤ j, 0 ≤ d i * ρ₁ i) (hε : 0 < ε)
    (hJ : ∀ y ∈ Icc (-1 : ℝ) 1, ∀ μ x, IsInteriorBond S (fineSet S X) μ x → AnalyticAt ℂ (fun z ↦ J z μ x) (y * Complex.I) ∧ J (y * Complex.I) μ x ∈ G.lieC)
    (hJr : ∀ᶠ r : ℝ in 𝓝 0, ∀ μ x, IsInteriorBond S (fineSet S X) μ x → J r μ x ∈ G.lie)
    (H : ∀ y ∈ Icc (-1 : ℝ) 1, ∃ K ψ p, ExplicitConditions S G βd Ω j X d ρ₀ ρ₁ CJ U (J (y * Complex.I)) U 0 K ψ p) :
    ∃ (K : ℂ → Form2 N (SequenceAverages.N0 S)) (ψ : ℂ → Form0 N (SequenceAverages.N0 S)) (p : ℂ → Form1 N (SequenceAverages.N0 S)),
      (∀ y ∈ Icc (-1 : ℝ) 1, (∀ μ ν x, AnalyticAt ℂ (fun z ↦ K z μ ν x) (y * Complex.I)) ∧ (∀ x, AnalyticAt ℂ (fun z ↦ ψ z x) (y * Complex.I)) ∧ ∀ μ x, IsInteriorBond S (fineSet S X) μ x → AnalyticAt ℂ (fun z ↦ p z μ x) (y * Complex.I)) ∧
      (∀ᶠ r : ℝ in 𝓝 0, (∀ μ ν x, μ ≠ ν → PlaqIn (fineSet S X) μ ν x → K r μ ν x ∈ G.lie) ∧ (∀ x ∈ fineSet S X, ψ r x ∈ G.lie) ∧ ∀ μ x, IsInteriorBond S (fineSet S X) μ x → p r μ x ∈ G.lie) ∧
      ∀ y ∈ Icc (-1 : ℝ) 1, ExplicitConditions S G βd Ω j X (fun i ↦ (1 + ε) * d i) ρ₀ ρ₁ CJ U (J (y * Complex.I)) U 0 (K (y * Complex.I)) (ψ (y * Complex.I)) (p (y * Complex.I)) := by
  classical
  have hUG : LatticeKappa.IsGField G U := hU
  have hsp (i : ℕ) : 0 < sp S.L S.k i := Lattices.sp_pos (k := S.k) S.Lpos i
  have hneg {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) : -t ∈ Icc (-1 : ℝ) 1 := ⟨by linarith only [ht.2], by linarith only [ht.1]⟩
  have hstar (t : ℝ) : star ((t : ℂ) * Complex.I) = ((-t : ℝ) : ℂ) * Complex.I := by simp
  choose! K₀ ψ₀ p₀ h₀ using H
  -- the error of the mean which the bound of `p` allows
  obtain ⟨δ, hδ₀, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ i ≤ j, sp S.L S.k i ^ 3 * δ ≤ ε * (d i * (ρ₀ i / CJ)) := by
    obtain ⟨i₀, hi₀, hm⟩ := Finset.exists_min_image (Finset.range (j + 1)) (fun i ↦ ε * (d i * (ρ₀ i / CJ)) / sp S.L S.k i ^ 3) ⟨0, Finset.mem_range.2 (Nat.succ_pos j)⟩
    refine ⟨ε * (d i₀ * (ρ₀ i₀ / CJ)) / sp S.L S.k i₀ ^ 3, div_pos (mul_pos hε (hd i₀ (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi₀)))) (pow_pos (hsp i₀) 3), fun i hi ↦ ?_⟩
    have h := (le_div_iff₀ (pow_pos (hsp i) 3)).1 (hm i (Finset.mem_range.2 (Nat.lt_succ_iff.2 hi)))
    exact (mul_comm _ _).trans_le h
  -- the approximation of the second entry
  have hsym (μ : Fin 4) (x : Site (SequenceAverages.N0 S)) (hx : IsInteriorBond S (fineSet S X) μ x) (y : ℝ) (hy : y ∈ Icc (-1 : ℝ) 1) : J ((-y : ℝ) * Complex.I) μ x = (J (y * Complex.I) μ x)ᴴ := by
    have h := eq_on_segment (f := fun z ↦ J z μ x) (g := fun z ↦ star (J (star z) μ x)) (fun t ht ↦ (hJ t ht μ x hx).1)
      (fun t ht ↦ by
        have h₁ := analyticAt_star_star (hJ _ (hneg ht) μ x hx).1
        rwa [hstar, neg_neg] at h₁)
      (hJr.mono fun r h ↦ by
        have e : star (r : ℂ) = r := Complex.conj_ofReal r
        rw [e]
        exact (GaugeGroup.mem_lie_iff.1 (h μ x hx)).2.symm) (hneg hy)
    refine h.trans ?_
    change star (J (star (((-y : ℝ) : ℂ) * Complex.I)) μ x) = _
    rw [hstar, neg_neg]
    rfl
  obtain ⟨f, hf⟩ : ∃ f : ℂ → Fin 4 × Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ, ∀ z b, f z b = if IsInteriorBond S (fineSet S X) b.1 b.2 then J z b.1 b.2 else 0 := ⟨_, fun _ _ ↦ rfl⟩
  have hf₁ (z : ℂ) {μ : Fin 4} {x : Site (SequenceAverages.N0 S)} (hx : IsInteriorBond S (fineSet S X) μ x) : f z (μ, x) = J z μ x := (hf z (μ, x)).trans (ite_eq_left hx)
  obtain ⟨n, hn⟩ := exists_norm_sub_segmentMean_le (f := f) (δ := δ)
    (fun b ↦ by
      by_cases hb : IsInteriorBond S (fineSet S X) b.1 b.2
      · simp only [hf, ite_eq_left hb]
        exact fun y hy ↦ (ContinuousAt.comp (f := fun y : ℝ ↦ (y : ℂ) * Complex.I) (hJ y hy b.1 b.2 hb).1.continuousAt (by fun_prop)).continuousWithinAt
      · simp only [hf, ite_eq_right hb]
        exact continuousOn_const)
    (fun y hy b ↦ by
      by_cases hb : IsInteriorBond S (fineSet S X) b.1 b.2
      · simp only [hf, ite_eq_left hb]
        exact hsym b.1 b.2 hb y hy
      · simp only [hf, ite_eq_right hb, Matrix.conjTranspose_zero]) hδ₀
  obtain ⟨t, ht, ht'⟩ : ∃ t : Fin (n + 1) → ℝ, (∀ k, t k = 2 * (bernstein.z k : ℝ) - 1) ∧ ∀ k, t k ∈ Icc (-1 : ℝ) 1 :=
    ⟨fun k ↦ 2 * (bernstein.z k : ℝ) - 1, fun _ ↦ rfl, fun k ↦ ⟨by linarith only [(bernstein.z k).2.1], by linarith only [(bernstein.z k).2.2]⟩⟩
  simp only [← ht] at hn
  have hE (k : Fin (n + 1)) := h₀ (t k) (ht' k)
  -- the values of the first two parts of the second entry
  obtain ⟨q, hq⟩ : ∃ q : Fin (n + 1) → Form1 N (SequenceAverages.N0 S), ∀ k μ x, q k μ x = Ds2 (aC S) U (K₀ (t k)) μ x + D0 (aC S) U (ψ₀ (t k)) μ x := ⟨_, fun _ _ _ ↦ rfl⟩
  have hq₁ (k : Fin (n + 1)) {μ : Fin 4} {x : Site (SequenceAverages.N0 S)} (hx : IsInteriorBond S (fineSet S X) μ x) : q k μ x = J (t k * Complex.I) μ x - p₀ (t k) μ x := by
    rw [hq, (hE k).second μ x hx, add_sub_cancel_right]
  have hq₂ (k : Fin (n + 1)) {μ : Fin 4} {x : Site (SequenceAverages.N0 S)} (hx : IsInteriorBond S (fineSet S X) μ x) : q k μ x ∈ G.lieC := by
    rw [hq₁ k hx]
    exact (GaugeGroup.lieCSubmodule hG).sub_mem (hJ _ (ht' k) μ x hx).2 ((hE k).p_mem μ x hx)
  have han (c : Fin (n + 1) → Matrix (Fin N) (Fin N) ℂ) (z : ℂ) : AnalyticAt ℂ (segmentMean n c) z := (differentiable_segmentMean n c).analyticAt z
  have hgrow (i : ℕ) (hi : i ≤ j) {r : ℝ} (hr : 0 ≤ d i * r) : d i * r ≤ (1 + ε) * d i * r := by
    rw [mul_assoc]
    exact le_mul_of_one_le_left hr (by linarith only [hε])
  refine ⟨fun z μ ν x ↦ segmentMean n (fun k ↦ K₀ (t k) μ ν x) z, fun z x ↦ segmentMean n (fun k ↦ ψ₀ (t k) x) z, fun z μ x ↦ J z μ x - segmentMean n (fun k ↦ q k μ x) z,
    fun y hy ↦ ⟨fun μ ν x ↦ han _ _, fun x ↦ han _ _, fun μ x hx ↦ (hJ y hy μ x hx).1.sub (han _ _)⟩, hJr.mono fun r hr ↦ ⟨fun μ ν x hμ hx ↦ ?_, fun x hx ↦ ?_, fun μ x hx ↦ ?_⟩, fun y hy ↦ ?_⟩
  · exact segmentMean_mem_lie hG (fun k ↦ (hE k).K_mem μ ν x hμ hx) r
  · exact segmentMean_mem_lie hG (fun k ↦ (hE k).ψ_mem x hx) r
  · exact (G.lieSubmodule hG).sub_mem (hr μ x hx) (segmentMean_mem_lie hG (fun k ↦ hq₂ k hx) r)
  · have hE₀ := h₀ y hy
    have hzero (r : ℝ) (hr : 0 ≤ r) : r * ‖(0 : Matrix (Fin N) (Fin N) ℂ)‖ = 0 := by rw [norm_zero, mul_zero]
    refine
      { rep := hE₀.rep
        real_mem := hU
        pair_mem := hE₀.pair_mem
        form_mem := hE₀.form_mem
        plaq_real := fun i x hi μ ν hμ hx ↦ (hE₀.plaq_real i x hi μ ν hμ hx).trans (mul_le_mul_of_nonneg_right (hgrow i hi.le (hd₀ i hi.le)) (sq_nonneg _))
        plaq_pair := fun i x hi μ ν hμ hx ↦ (hE₀.plaq_pair i x hi μ ν hμ hx).trans (mul_le_mul_of_nonneg_right (hgrow i hi.le (hd₀ i hi.le)) (sq_nonneg _))
        form_sup := fun i x hi μ hx ↦ (hE₀.form_sup i x hi μ hx).trans (hgrow i hi.le (hd₁ i hi.le))
        form_grad := fun i x hi μ ν hx ↦ (hE₀.form_grad i x hi μ ν hx).trans (hgrow i hi.le (hd₁ i hi.le))
        K_mem := fun μ ν x hμ hx ↦ segmentMean_mem_lieC hG (fun k ↦ (hE k).K_mem μ ν x hμ hx) _
        ψ_mem := fun x hx ↦ segmentMean_mem_lieC hG (fun k ↦ (hE k).ψ_mem x hx) _
        p_mem := fun μ x hx ↦ (GaugeGroup.lieCSubmodule hG).sub_mem (hJ y hy μ x hx).2 (segmentMean_mem_lieC hG (fun k ↦ hq₂ k hx) _)
        K_skew := fun μ ν x hμ hx ↦ ?_
        second := fun μ x hx ↦ ?_
        K_sup := fun i x hi μ ν hμ hx ↦ (mul_norm_segmentMean_le (sq_nonneg _) (fun k ↦ (hE k).K_sup i x hi μ ν hμ hx) hy).trans (hgrow i hi.le (hd i hi.le).le)
        K_holder := fun i x hi μ ν x' γ hμ hb hne hd' hγ ↦ ?_
        ψ_sup := fun i x hi hx ↦ (mul_norm_segmentMean_le (sq_nonneg _) (fun k ↦ (hE k).ψ_sup i x hi hx) hy).trans (hgrow i hi.le (hd i hi.le).le)
        ψ_holder := fun i x hi x' γ hb hne hd' hγ ↦ ?_
        p_sup := fun i x hi μ hx ↦ ?_ }
    · change segmentMean n (fun k ↦ K₀ (t k) ν μ x) _ = -segmentMean n (fun k ↦ K₀ (t k) μ ν x) _
      rw [← segmentMean_neg]
      exact congrArg (fun c ↦ segmentMean n c ((y : ℂ) * Complex.I)) (funext fun k ↦ (hE k).K_skew μ ν x hμ hx)
    · have e₁ : Ds2 (aC S) U (fun μ ν x ↦ segmentMean n (fun k ↦ K₀ (t k) μ ν x) (y * Complex.I)) μ x = segmentMean n (fun k ↦ Ds2 (aC S) U (K₀ (t k)) μ x) (y * Complex.I) :=
        Ds2_segmentMean (a0 S) hUG n (fun k ↦ K₀ (t k)) (y * Complex.I) μ x
      have e₂ : D0 (aC S) U (fun x ↦ segmentMean n (fun k ↦ ψ₀ (t k) x) (y * Complex.I)) μ x = segmentMean n (fun k ↦ D0 (aC S) U (ψ₀ (t k)) μ x) (y * Complex.I) :=
        D0_segmentMean (a0 S) hUG n (fun k ↦ ψ₀ (t k)) (y * Complex.I) μ x
      rw [e₁, e₂, ← segmentMean_add]
      simp only [hq]
      abel
    · have hw : 0 ≤ ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ i) ^ (-βd) := Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _)) _
      rw [Ad_segmentMean (hUG.hol_mem γ), ← segmentMean_sub, ← mul_assoc]
      refine (mul_norm_segmentMean_le (mul_nonneg (sq_nonneg _) hw) (fun k ↦ ?_) hy).trans (hgrow i hi.le (hd i hi.le).le)
      rw [mul_assoc]
      exact (hE k).K_holder i x hi μ ν x' γ hμ hb hne hd' hγ
    · have hw : 0 ≤ ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ i) ^ (-βd) := Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _)) _
      rw [Ad_segmentMean (hUG.hol_mem γ), ← segmentMean_sub, ← mul_assoc]
      refine (mul_norm_segmentMean_le (mul_nonneg (sq_nonneg _) hw) (fun k ↦ ?_) hy).trans (hgrow i hi.le (hd i hi.le).le)
      rw [mul_assoc]
      exact (hE k).ψ_holder i x hi x' γ hb hne hd' hγ
    · have h₁ : ‖J (y * Complex.I) μ x - segmentMean n (fun k ↦ J (t k * Complex.I) μ x) (y * Complex.I)‖ ≤ δ := by
        have h := hn y hy (μ, x)
        simpa only [hf₁ _ hx] using h
      have h₂ : sp S.L S.k i ^ 3 * ‖segmentMean n (fun k ↦ p₀ (t k) μ x) (y * Complex.I)‖ ≤ d i * (ρ₀ i / CJ) := mul_norm_segmentMean_le (pow_nonneg (hsp i).le 3) (fun k ↦ (hE k).p_sup i x hi μ hx) hy
      have e : J (y * Complex.I) μ x - segmentMean n (fun k ↦ q k μ x) (y * Complex.I) = (J (y * Complex.I) μ x - segmentMean n (fun k ↦ J (t k * Complex.I) μ x) (y * Complex.I)) + segmentMean n (fun k ↦ p₀ (t k) μ x) (y * Complex.I) := by
        simp only [hq₁ _ hx]
        rw [segmentMean_sub]
        abel
      change sp S.L S.k i ^ 3 * ‖J (y * Complex.I) μ x - segmentMean n (fun k ↦ q k μ x) (y * Complex.I)‖ ≤ _
      rw [e]
      have h₃ := mul_le_mul_of_nonneg_left (norm_add_le (J (y * Complex.I) μ x - segmentMean n (fun k ↦ J (t k * Complex.I) μ x) (y * Complex.I)) (segmentMean n (fun k ↦ p₀ (t k) μ x) (y * Complex.I))) (pow_nonneg (hsp i).le 3)
      have h₄ := mul_le_mul_of_nonneg_left h₁ (pow_nonneg (hsp i).le 3)
      have h₅ := hδ i hi.le
      rw [mul_add] at h₃
      have h₆ : (1 + ε) * d i * (ρ₀ i / CJ) = d i * (ρ₀ i / CJ) + ε * (d i * (ρ₀ i / CJ)) := by ring
      rw [h₆]
      linarith only [h₂, h₃, h₄, h₅]

end CoreLean.WilsonLoop

end
