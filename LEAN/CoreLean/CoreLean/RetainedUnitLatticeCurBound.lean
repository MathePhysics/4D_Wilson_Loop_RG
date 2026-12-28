module

public import CoreLean.RetainedUnitLatticeFirstKernel

@[expose] public section

/-! # `thm:unit-lattice`(ii), (E3): the bound of the current term of the matrix

The symmetric part of the current term is the polarisation of the quadratic current term (`curBil_polar`), which is
bounded by `hcur_step` (step L10 of (i)): `|re(−2⟨H₁embB(hC̃^{(2)}(B)), J⟩)| ≤ K_cε Σ_{𝖻(𝒪)}|B(b)|²`. On the fields
`Cδ_be` of the coordinates, `Σ_b|Cδ_be(b)|² ≤ ((1 + 16L³/r₀)‖e‖)² ≤ (1 + 16L³/r₀)²N`, and the term vanishes when the
bonds are farther apart than `6(3h + 1)` (`curBil_fld_far`). -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceIndex SequenceAverages ConcretePairing MultiscaleAverages RetainedGauge PairConcrete

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

lemma abs_sub_sub_le (a b c : ℝ) : |a - b - c| ≤ |a| + |b| + |c| := by
  have h1 := abs_sub (a - b) c
  have h2 := abs_sub a b
  linarith

open Classical in
/-- **The polarised current bound**: for `B`, `B'` with values in `𝔤` vanishing off `𝖻(𝒪)`,
`|re(T₂(B, B') + T₂(B', B))| ≤ K_cε(Σ|B + B'|² + Σ|B|² + Σ|B'|²)`, `K_c = 64NB₀c(16L³/r₀²)`. -/
theorem curBil_symm_re_le (S : SeqDom) (n : ℕ) (hn : n < S.k) (ΩD : Set (Tor (ellT S.L S.mT)))
    (U : Config N (SequenceAverages.N0 (oldSeq S n))) {rM r : ℝ}
    (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n) (hh : 1 ≤ hS S) (hm : 1 ≤ S.mT)
    (hGc : IsClosed G.mats) (hr : 0 < r)
    (hLog : ∀ W : (Matrix (Fin N) (Fin N) ℂ)ˣ, W ∈ G.carrier → ‖(W : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ r →
      (1 / Complex.I : ℂ) • LogM (W : Matrix (Fin N) (Fin N) ℂ) ∈ G.lie)
    (hrM : 0 < rM) {δ B₀ ε c : ℝ} {Bβ : ℝ → ℝ} (hB₀ : 0 ≤ B₀) (hε : 0 ≤ ε) (hc : 0 ≤ c)
    (hK : WalkLocal.RetainedLandauMinimiserKernelBounds (S := oldSeq S n) (G := G) ΩD U U
      (WalkLocal.dirichletH1 (S := oldSeq S n) hG ΩD U (current (aC (oldSeq S n)) hG U)) δ B₀ Bβ)
    (hJ : ∀ i x, WalkLocal.vectorBlockSpacing (oldSeq S n) x ^ 3 * ‖current (aC (oldSeq S n)) hG U i x‖ ≤ ε)
    (hsum : ∀ q : WalkLocal.Bp (oldSeq S n), ∑ y : WalkLocal.Bp (oldSeq S n),
      Real.exp (-(δ / 2 * WalkLocal.dB (oldSeq S n) y q)) * WalkLocal.aB (oldSeq S n) y ≤
        c * WalkLocal.aB (oldSeq S n) q)
    (B B' : Form1 N (nn (hS S) S.mT S.k n)) (hB : ∀ μ x, B μ x ∈ G.lie) (hB' : ∀ μ x, B' μ x ∈ G.lie)
    (hB0 : ∀ σ z, (σ, z) ∉ bO S n → B σ z = 0) (hB0' : ∀ σ z, (σ, z) ∉ bO S n → B' σ z = 0) :
    |(curBil hG S n ΩD U (current (aC (oldSeq S n)) hG U) σ B B' +
        curBil hG S n ΩD U (current (aC (oldSeq S n)) hG U) σ B' B).re| ≤
      (64 * N * B₀ * c * (16 * Lr (hS S) ^ 3 / r0 (hS S) rM ^ 2)) * ε *
        (∑ b ∈ Finset.univ.filter (· ∈ bO S n), hs2 ((B + B') b.1 b.2) +
          ∑ b ∈ Finset.univ.filter (· ∈ bO S n), hs2 (B b.1 b.2) +
          ∑ b ∈ Finset.univ.filter (· ∈ bO S n), hs2 (B' b.1 b.2)) := by
  have hq : ∀ X : Form1 N (nn (hS S) S.mT S.k n), (∀ μ x, X μ x ∈ G.lie) →
      (∀ σ z, (σ, z) ∉ bO S n → X σ z = 0) →
      |(curBil hG S n ΩD U (current (aC (oldSeq S n)) hG U) σ X X).re| ≤
        (64 * N * B₀ * c * (16 * Lr (hS S) ^ 3 / r0 (hS S) rM ^ 2)) * ε *
          ∑ b ∈ Finset.univ.filter (· ∈ bO S n), hs2 (X b.1 b.2) := fun X hX hX0 =>
    hcur_step hG S n hn ΩD U σ hh hm hGc hr hLog hrM X hX hX0 hB₀ hε hc
      (fun p _ hZ y x hx i => minimiser_column_le hG (oldSeq S n) ΩD _ _ _ hK p hZ y x hx i) (fun i x _ => hJ i x) hsum
  have hsB : ∀ μ x, (B + B') μ x ∈ G.lie := fun μ x => G.add_mem_lie hGc (hB μ x) (hB' μ x)
  have hsB0 : ∀ σ z, (σ, z) ∉ bO S n → (B + B') σ z = 0 := fun σ z h' => by
    simp only [Pi.add_apply, hB0 σ z h', hB0' σ z h', add_zero]
  rw [curBil_polar, Complex.sub_re, Complex.sub_re]
  refine (abs_sub_sub_le _ _ _).trans ?_
  have h1 := hq _ hsB hsB0
  have h2 := hq _ hB hB0
  have h3 := hq _ hB' hB0'
  rw [mul_add, mul_add]
  linarith

/-- `Σ_{b ∈ 𝖻(𝒪)}|Cδ_be(b)|² ≤ (1 + 16L³/r₀)²N‖e‖²`-type bound used below: `Σ_{𝖻(𝒪)}|B(b)|² ≤ Σ_b‖B(b)‖²`. -/
lemma sum_hs2_filter_le {n : ℕ} [NeZero n] (P : Fin 4 × Site n → Prop) [DecidablePred P] (B : Form1 N n) :
    ∑ b ∈ Finset.univ.filter P, hs2 (B b.1 b.2) ≤ ∑ b : Fin 4 × Site n, ‖B b.1 b.2‖ ^ 2 :=
  (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun b _ _ => hs2_nonneg _).trans
    (Finset.sum_le_sum fun b _ => hs2_le_sq (NeZero.pos N) _)

/-- `‖e_a‖² ≤ N` for the orthonormal basis of `𝔤` (`‖X‖ ≤ √N|X|`, `|e_a| = 1`). -/
lemma norm_sq_hsBasis_le (a : Fin (Module.finrank ℝ (HS hG))) :
    ‖((hsBasis hG a : ↥(lieSub hG)) : Mat)‖ ^ 2 ≤ N := by
  have h1 := opNorm_le_sqrt_mul_hs ((hsBasis hG a : ↥(lieSub hG)) : Mat)
  have h2 : hs ((hsBasis hG a : ↥(lieSub hG)) : Mat) = 1 := by
    unfold hs
    rw [hs2_eq_hsInner, hsBasis_orthonormal hG a a, if_pos rfl, Real.sqrt_one]
  rw [h2, mul_one] at h1
  have h0 := norm_nonneg ((hsBasis hG a : ↥(lieSub hG)) : Mat)
  calc ‖((hsBasis hG a : ↥(lieSub hG)) : Mat)‖ ^ 2 ≤ Real.sqrt N ^ 2 := pow_le_pow_left₀ h0 h1 2
    _ = N := Real.sq_sqrt (Nat.cast_nonneg _)

omit [NeZero N] in
lemma deltaB_mem_lie_any {n : ℕ} [NeZero n] (b : Fin 4 × Site n) {X : Mat} (hX : X ∈ G.lie) : ∀ μ z, deltaB b X μ z ∈ G.lie := by
  intro μ z
  rw [deltaB_apply]
  split_ifs
  · exact hX
  · exact G.zero_mem_lie

/-- **(E3), the current term of the matrix**: with `K₁ = 1 + 16L³/r₀` and any `θ ≥ 0`,
`|re(T₂(Cδ_{b_i}e_{a_i}, Cδ_{b_j}e_{a_j}) + T₂(Cδ_{b_j}e_{a_j}, Cδ_{b_i}e_{a_i}))|
  ≤ K_cε·6NK₁²·e^{6(3h+1)θ}e^{−θ|b_i − b_j|_∞}`. -/
theorem curBil_fld_bound (S : SeqDom) (n : ℕ) (hn : n < S.k) (ΩD : Set (Tor (ellT S.L S.mT)))
    (U : Config N (SequenceAverages.N0 (oldSeq S n))) {rM r : ℝ}
    (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n) (hh : 1 ≤ hS S) (hm : 1 ≤ S.mT)
    (hGc : IsClosed G.mats) (hr : 0 < r)
    (hLog : ∀ W : (Matrix (Fin N) (Fin N) ℂ)ˣ, W ∈ G.carrier → ‖(W : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ r →
      (1 / Complex.I : ℂ) • LogM (W : Matrix (Fin N) (Fin N) ℂ) ∈ G.lie)
    (hrM : 0 < rM) (hrMG : rM ≤ r / (16 * Lr (hS S))) (hreal : σ.IsReal)
    (hbs : ∀ b, b ∈ σ.bset ↔ b ∈ bO S n)
    {δ B₀ ε c : ℝ} {Bβ : ℝ → ℝ} (hB₀ : 0 ≤ B₀) (hε : 0 ≤ ε) (hc : 0 ≤ c)
    (hK : WalkLocal.RetainedLandauMinimiserKernelBounds (S := oldSeq S n) (G := G) ΩD U U
      (WalkLocal.dirichletH1 (S := oldSeq S n) hG ΩD U (current (aC (oldSeq S n)) hG U)) δ B₀ Bβ)
    (hJ : ∀ i x, WalkLocal.vectorBlockSpacing (oldSeq S n) x ^ 3 * ‖current (aC (oldSeq S n)) hG U i x‖ ≤ ε)
    (hsum : ∀ q : WalkLocal.Bp (oldSeq S n), ∑ y : WalkLocal.Bp (oldSeq S n),
      Real.exp (-(δ / 2 * WalkLocal.dB (oldSeq S n) y q)) * WalkLocal.aB (oldSeq S n) y ≤
        c * WalkLocal.aB (oldSeq S n) q)
    (Λ : Set (Tor (ellT S.L S.mT))) (i i' : Idx hG S n σ Λ) {θ : ℝ} (hθ : 0 ≤ θ) :
    |(curBil hG S n ΩD U (current (aC (oldSeq S n)) hG U) σ (σ.Cmap (fld hG S n σ Λ i))
          (σ.Cmap (fld hG S n σ Λ i')) +
        curBil hG S n ΩD U (current (aC (oldSeq S n)) hG U) σ (σ.Cmap (fld hG S n σ Λ i'))
          (σ.Cmap (fld hG S n σ Λ i))).re| ≤
      (64 * N * B₀ * c * (16 * Lr (hS S) ^ 3 / r0 (hS S) rM ^ 2)) * ε *
        (6 * N * (1 + 16 * Lr (hS S) ^ 3 / r0 (hS S) rM) ^ 2) *
          Real.exp (θ * (6 * (3 * hS S + 1) : ℕ)) * Real.exp (-(θ * Blocks.dinf i.1.1.2 i'.1.1.2)) := by
  classical
  have hr0 := r0_pos (h := hS S) hrM
  set K₁ : ℝ := 1 + 16 * Lr (hS S) ^ 3 / r0 (hS S) rM with hK₁
  set Kc : ℝ := 64 * N * B₀ * c * (16 * Lr (hS S) ^ 3 / r0 (hS S) rM ^ 2) with hKc
  have hKc0 : 0 ≤ Kc := by rw [hKc]; unfold Lr; positivity
  have hK₁0 : 0 ≤ K₁ := by rw [hK₁]; unfold Lr; positivity
  set f := σ.Cmap (fld hG S n σ Λ i) with hf
  set f' := σ.Cmap (fld hG S n σ Λ i') with hf'
  have hRHS0 : 0 ≤ Kc * ε * (6 * N * K₁ ^ 2) * Real.exp (θ * (6 * (3 * hS S + 1) : ℕ)) *
      Real.exp (-(θ * Blocks.dinf i.1.1.2 i'.1.1.2)) := by positivity
  by_cases hfar : 6 * (3 * hS S + 1) < Blocks.dinf i.1.1.2 i'.1.1.2
  · rw [curBil_fld_far hG S n hn hh hm ΩD U _ hrM σ Λ i i' hfar, Complex.zero_re, abs_zero]
    exact hRHS0
  · -- the fields
    have hlie : ∀ i₀ : Idx hG S n σ Λ, ∀ μ z, σ.Cmap (fld hG S n σ Λ i₀) μ z ∈ G.lie := fun i₀ =>
      Cmap_mem_lie σ hh hm hn hG hGc hreal hLog hrM hrMG
        (deltaB_mem_lie_any i₀.1.1 (hsBasis hG i₀.2).2)
    have hsupp : ∀ i₀ : Idx hG S n σ Λ, ∀ ν z, (ν, z) ∉ bO S n → σ.Cmap (fld hG S n σ Λ i₀) ν z = 0 :=
      fun i₀ ν z h' => Cmap_zero_off σ _ fun hb => h' ((hbs _).1 hb)
    have hsq : ∀ i₀ : Idx hG S n σ Λ,
        ∑ b : Fin 4 × Site (nn (hS S) S.mT S.k n), ‖σ.Cmap (fld hG S n σ Λ i₀) b.1 b.2‖ ^ 2 ≤ K₁ ^ 2 * N := by
      intro i₀
      have h1 := sum_norm_sq_Cmap_deltaB_le σ hh hm hn hrM i₀.1.1 ((hsBasis hG i₀.2 : ↥(lieSub hG)) : Mat)
      have h2 := norm_sq_hsBasis_le hG i₀.2
      calc _ ≤ (K₁ * ‖((hsBasis hG i₀.2 : ↥(lieSub hG)) : Mat)‖) ^ 2 := h1
        _ = K₁ ^ 2 * ‖((hsBasis hG i₀.2 : ↥(lieSub hG)) : Mat)‖ ^ 2 := by ring
        _ ≤ K₁ ^ 2 * N := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    have hP := curBil_symm_re_le hG S n hn ΩD U σ hh hm hGc hr hLog hrM hB₀ hε hc hK hJ hsum f f'
      (hlie i) (hlie i') (hsupp i) (hsupp i')
    have s1 := (sum_hs2_filter_le (· ∈ bO S n) f).trans (hsq i)
    have s2 := (sum_hs2_filter_le (· ∈ bO S n) f').trans (hsq i')
    have s3 : ∑ b ∈ Finset.univ.filter (· ∈ bO S n), hs2 ((f + f') b.1 b.2) ≤ 4 * (K₁ ^ 2 * N) := by
      refine (sum_hs2_filter_le (· ∈ bO S n) (f + f')).trans ?_
      calc ∑ b : Fin 4 × Site (nn (hS S) S.mT S.k n), ‖(f + f') b.1 b.2‖ ^ 2
          ≤ ∑ b : Fin 4 × Site (nn (hS S) S.mT S.k n), (2 * ‖f b.1 b.2‖ ^ 2 + 2 * ‖f' b.1 b.2‖ ^ 2) :=
            Finset.sum_le_sum fun b _ => by
              have := norm_add_le (f b.1 b.2) (f' b.1 b.2)
              have h0 := norm_nonneg (f b.1 b.2 + f' b.1 b.2)
              simp only [Pi.add_apply]
              nlinarith [sq_nonneg (‖f b.1 b.2‖ - ‖f' b.1 b.2‖), norm_nonneg (f b.1 b.2),
                norm_nonneg (f' b.1 b.2)]
        _ = 2 * ∑ b : Fin 4 × Site (nn (hS S) S.mT S.k n), ‖f b.1 b.2‖ ^ 2 +
              2 * ∑ b : Fin 4 × Site (nn (hS S) S.mT S.k n), ‖f' b.1 b.2‖ ^ 2 := by
            rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
        _ ≤ 2 * (K₁ ^ 2 * N) + 2 * (K₁ ^ 2 * N) := by linarith [hsq i, hsq i']
        _ = 4 * (K₁ ^ 2 * N) := by ring
    have hexp : 1 ≤ Real.exp (θ * (6 * (3 * hS S + 1) : ℕ)) * Real.exp (-(θ * Blocks.dinf i.1.1.2 i'.1.1.2)) := by
      rw [← Real.exp_add]
      refine Real.one_le_exp ?_
      have : (Blocks.dinf i.1.1.2 i'.1.1.2 : ℝ) ≤ ((6 * (3 * hS S + 1) : ℕ) : ℝ) := by
        exact_mod_cast not_lt.1 hfar
      nlinarith
    have hmain : Kc * ε * (∑ b ∈ Finset.univ.filter (· ∈ bO S n), hs2 ((f + f') b.1 b.2) +
        ∑ b ∈ Finset.univ.filter (· ∈ bO S n), hs2 (f b.1 b.2) +
        ∑ b ∈ Finset.univ.filter (· ∈ bO S n), hs2 (f' b.1 b.2)) ≤ Kc * ε * (6 * N * K₁ ^ 2) := by
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hKc0 hε)
      linarith
    calc _ ≤ _ := hP
      _ ≤ Kc * ε * (6 * N * K₁ ^ 2) := hmain
      _ = Kc * ε * (6 * N * K₁ ^ 2) * 1 := (mul_one _).symm
      _ ≤ Kc * ε * (6 * N * K₁ ^ 2) * (Real.exp (θ * (6 * (3 * hS S + 1) : ℕ)) *
            Real.exp (-(θ * Blocks.dinf i.1.1.2 i'.1.1.2))) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = _ := by ring

end RetainedUnit
end CoreLean

end
