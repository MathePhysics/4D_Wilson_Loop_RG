module

public import CoreLean.RetainedUnitLatticeLandauKernels

@[expose] public section

/-! # `thm:unit-lattice`(ii) for the complex matrix of the form and for `C^{(n)}(Λ) = Γ_C⁻¹`

The kernel of `C^*Δ^{(n)}C` is the complex symmetric matrix `Γ_C` (`GamC`), and `C^{(n)}(Λ) = Γ_C⁻¹` (`covU`). The
current term is bounded in norm by `unit_current_le` (not only its real part), so that the three terms give
`‖Γ_C(i, j)‖ ≤ κe^{−θ|b_i − b_j|_∞}`. Since `Γ_C` is symmetric, `re⟨z, Γ_Cz⟩ = x·Γ_Rx + y·Γ_Ry` for `z = x + iy`
(the imaginary part `Γ_I` of `Γ_C` is real symmetric, so `⟨z, iΓ_Iz⟩` is imaginary), and the coercivity of `Γ_R`
gives that of `Γ_C`; `kernel_inverse` with values in `ℂ` then gives the decay of `Γ_C⁻¹`. -/

open scoped Matrix.Norms.L2Operator Matrix

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceIndex SequenceAverages ConcretePairing MultiscaleAverages RetainedGauge PairConcrete

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The current term in norm, at any pair**: for a configuration `V`, a current `J` with `a³‖J‖ ≤ ε`, the minimiser
kernel bound of `H₁` at `(V, J)`, and `B` with `embB(hC̃^{(2)}(B)) ∈ 𝔤^c`,
`‖T₂(B, B)‖ ≤ 2·4B₀εc(16L³/r₀²)·8Σ_b‖B(b)‖²` (`unit_current_le`). -/
lemma curBil_self_norm_le_gen (S : SeqDom) (n : ℕ) (hn : n < S.k) (ΩD : Set (Tor (ellT S.L S.mT)))
    (U' V : Config N (SequenceAverages.N0 (oldSeq S n))) (J : Form1 N (SequenceAverages.N0 (oldSeq S n))) {rM : ℝ}
    (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n) (hh : 1 ≤ hS S) (hm : 1 ≤ S.mT)
    (hrM : 0 < rM) {δ B₀ ε c : ℝ} {Bβ : ℝ → ℝ} (hB₀ : 0 ≤ B₀) (hε : 0 ≤ ε)
    (hK : WalkLocal.RetainedLandauMinimiserKernelBounds (S := oldSeq S n) (G := G) ΩD U' V
      (WalkLocal.dirichletH1 (S := oldSeq S n) hG ΩD V J) δ B₀ Bβ)
    (hJ : ∀ i x, WalkLocal.vectorBlockSpacing (oldSeq S n) x ^ 3 * ‖J i x‖ ≤ ε)
    (hsum : ∀ q : WalkLocal.Bp (oldSeq S n), ∑ y : WalkLocal.Bp (oldSeq S n),
      Real.exp (-(δ / 2 * WalkLocal.dB (oldSeq S n) y q)) * WalkLocal.aB (oldSeq S n) y ≤
        c * WalkLocal.aB (oldSeq S n) q)
    (B : Form1 N (nn (hS S) S.mT S.k n)) (hν : ∀ p, embB S n (σ.hmap fun c => σ.Ct2 B c) p ∈ G.lieC) :
    ‖curBil hG S n ΩD V J σ B B‖ ≤
      2 * (4 * B₀ * ε * c * (16 * Lr (hS S) ^ 3 / r0 (hS S) rM ^ 2 *
        (8 * ∑ b : Fin 4 × Site (nn (hS S) S.mT S.k n), ‖B b.1 b.2‖ ^ 2))) := by
  have h := unit_current_le hG S n hn ΩD U' V J σ hh hm hrM B hB₀ hε hK hν hJ hsum
  have e : curBil hG S n ΩD V J σ B B =
      -(2 * ConcretePairing.pairForm1 (PairConcrete.aC (oldSeq S n))
        (WalkLocal.dirichletH1 (S := oldSeq S n) hG ΩD V J (embB S n (σ.hmap fun c => σ.Ct2 B c))) J) := rfl
  rw [e, norm_neg, norm_mul, Complex.norm_ofNat]
  exact mul_le_mul_of_nonneg_left h (by norm_num)

/-- **The current term in norm**: `‖T₂(B, B)‖ ≤ 2·4B₀εc(16L³/r₀²)·8Σ_b‖B(b)‖²` (`unit_current_le`). -/
lemma curBil_self_norm_le (S : SeqDom) (n : ℕ) (hn : n < S.k) (ΩD : Set (Tor (ellT S.L S.mT)))
    (U : Config N (SequenceAverages.N0 (oldSeq S n))) {rM r : ℝ}
    (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n) (hh : 1 ≤ hS S) (hm : 1 ≤ S.mT)
    (hGc : IsClosed G.mats) (hr : 0 < r)
    (hLog : ∀ W : (Matrix (Fin N) (Fin N) ℂ)ˣ, W ∈ G.carrier → ‖(W : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ r →
      (1 / Complex.I : ℂ) • LogM (W : Matrix (Fin N) (Fin N) ℂ) ∈ G.lie)
    (hrM : 0 < rM) {δ B₀ ε c : ℝ} {Bβ : ℝ → ℝ} (hB₀ : 0 ≤ B₀) (hε : 0 ≤ ε)
    (hK : WalkLocal.RetainedLandauMinimiserKernelBounds (S := oldSeq S n) (G := G) ΩD U U
      (WalkLocal.dirichletH1 (S := oldSeq S n) hG ΩD U (current (aC (oldSeq S n)) hG U)) δ B₀ Bβ)
    (hJ : ∀ i x, WalkLocal.vectorBlockSpacing (oldSeq S n) x ^ 3 * ‖current (aC (oldSeq S n)) hG U i x‖ ≤ ε)
    (hsum : ∀ q : WalkLocal.Bp (oldSeq S n), ∑ y : WalkLocal.Bp (oldSeq S n),
      Real.exp (-(δ / 2 * WalkLocal.dB (oldSeq S n) y q)) * WalkLocal.aB (oldSeq S n) y ≤
        c * WalkLocal.aB (oldSeq S n) q)
    (B : Form1 N (nn (hS S) S.mT S.k n)) (hB : ∀ μ x, B μ x ∈ G.lie) :
    ‖curBil hG S n ΩD U (current (aC (oldSeq S n)) hG U) σ B B‖ ≤
      2 * (4 * B₀ * ε * c * (16 * Lr (hS S) ^ 3 / r0 (hS S) rM ^ 2 *
        (8 * ∑ b : Fin 4 × Site (nn (hS S) S.mT S.k n), ‖B b.1 b.2‖ ^ 2))) :=
  curBil_self_norm_le_gen hG S n hn ΩD U U _ σ hh hm hrM hB₀ hε hK hJ hsum B
    (hnu_step hG S n hn σ hh hm hGc hr hLog hrM B hB)

/-- **(E3) in norm, on the fields of the coordinates, at any pair**: for a configuration `V`, a current `J` with
`a³‖J‖ ≤ ε`, the minimiser kernel bound of `H₁` at `(V, J)`, and fields `Cδ_ie_i`, `Cδ_je_j` with values in `𝔤^c`,
with `K₁ = 1 + 16L³/r₀`, `K_n = 64B₀εc(16L³/r₀²)` and `θ ≥ 0`,
`‖T₂(Cδ_ie_i, Cδ_je_j) + T₂(Cδ_je_j, Cδ_ie_i)‖ ≤ K_n·6K₁²N·e^{6(3h+1)θ}e^{−θ|b_i − b_j|_∞}`; the coefficient
`embB(hC̃^{(2)}(B))` lies in `𝔤^c` for `B ∈ 𝔤^c` at every setting (`sigma_hmap_mem_lieC`, `sigma_Ct2_mem_lieC`). -/
theorem curBil_fld_norm_bound_gen (S : SeqDom) (n : ℕ) (hn : n < S.k) (ΩD : Set (Tor (ellT S.L S.mT)))
    (U' V : Config N (SequenceAverages.N0 (oldSeq S n))) (J : Form1 N (SequenceAverages.N0 (oldSeq S n))) {rM r : ℝ}
    (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n) (hh : 1 ≤ hS S) (hm : 1 ≤ S.mT)
    (hGc : IsClosed G.mats) (hr : 0 < r)
    (hLog : ∀ W : (Matrix (Fin N) (Fin N) ℂ)ˣ, W ∈ G.carrier → ‖(W : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ r →
      (1 / Complex.I : ℂ) • LogM (W : Matrix (Fin N) (Fin N) ℂ) ∈ G.lie)
    (hrM : 0 < rM) {δ B₀ ε c : ℝ} {Bβ : ℝ → ℝ} (hB₀ : 0 ≤ B₀) (hε : 0 ≤ ε) (hc : 0 ≤ c)
    (hK : WalkLocal.RetainedLandauMinimiserKernelBounds (S := oldSeq S n) (G := G) ΩD U' V
      (WalkLocal.dirichletH1 (S := oldSeq S n) hG ΩD V J) δ B₀ Bβ)
    (hJ : ∀ i x, WalkLocal.vectorBlockSpacing (oldSeq S n) x ^ 3 * ‖J i x‖ ≤ ε)
    (hsum : ∀ q : WalkLocal.Bp (oldSeq S n), ∑ y : WalkLocal.Bp (oldSeq S n),
      Real.exp (-(δ / 2 * WalkLocal.dB (oldSeq S n) y q)) * WalkLocal.aB (oldSeq S n) y ≤
        c * WalkLocal.aB (oldSeq S n) q)
    (Λ : Set (Tor (ellT S.L S.mT))) (i i' : Idx hG S n σ Λ)
    (hli : ∀ μ z, σ.Cmap (fld hG S n σ Λ i) μ z ∈ G.lieC)
    (hli' : ∀ μ z, σ.Cmap (fld hG S n σ Λ i') μ z ∈ G.lieC) {θ : ℝ} (hθ : 0 ≤ θ) :
    ‖curBil hG S n ΩD V J σ (σ.Cmap (fld hG S n σ Λ i)) (σ.Cmap (fld hG S n σ Λ i')) +
        curBil hG S n ΩD V J σ (σ.Cmap (fld hG S n σ Λ i')) (σ.Cmap (fld hG S n σ Λ i))‖ ≤
      (64 * B₀ * ε * c * (16 * Lr (hS S) ^ 3 / r0 (hS S) rM ^ 2)) *
        (6 * N * (1 + 16 * Lr (hS S) ^ 3 / r0 (hS S) rM) ^ 2) *
          Real.exp (θ * (6 * (3 * hS S + 1) : ℕ)) * Real.exp (-(θ * Blocks.dinf i.1.1.2 i'.1.1.2)) := by
  classical
  have hν : ∀ B : Form1 N (nn (hS S) S.mT S.k n), (∀ μ x, B μ x ∈ G.lieC) →
      ∀ p, embB S n (σ.hmap fun c => σ.Ct2 B c) p ∈ G.lieC := fun B hB =>
    embB_mem_lieC hG S n (sigma_hmap_mem_lieC σ hh hm hn hG hGc hr hLog hrM fun c hc =>
      sigma_Ct2_mem_lieC σ hh hm hn hG hGc hr hLog hrM hB hc)
  have hr0 := r0_pos (h := hS S) hrM
  set K₁ : ℝ := 1 + 16 * Lr (hS S) ^ 3 / r0 (hS S) rM with hK₁
  set Kn : ℝ := 64 * B₀ * ε * c * (16 * Lr (hS S) ^ 3 / r0 (hS S) rM ^ 2) with hKn
  have hKn0 : 0 ≤ Kn := by rw [hKn]; unfold Lr; positivity
  have hK₁0 : 0 ≤ K₁ := by rw [hK₁]; unfold Lr; positivity
  set f := σ.Cmap (fld hG S n σ Λ i) with hf
  set f' := σ.Cmap (fld hG S n σ Λ i') with hf'
  have hRHS0 : 0 ≤ Kn * (6 * N * K₁ ^ 2) * Real.exp (θ * (6 * (3 * hS S + 1) : ℕ)) *
      Real.exp (-(θ * Blocks.dinf i.1.1.2 i'.1.1.2)) := by positivity
  by_cases hfar : 6 * (3 * hS S + 1) < Blocks.dinf i.1.1.2 i'.1.1.2
  · rw [curBil_fld_far hG S n hn hh hm ΩD V _ hrM σ Λ i i' hfar, norm_zero]
    exact hRHS0
  · have hsq : ∀ i₀ : Idx hG S n σ Λ,
        ∑ b : Fin 4 × Site (nn (hS S) S.mT S.k n), ‖σ.Cmap (fld hG S n σ Λ i₀) b.1 b.2‖ ^ 2 ≤ K₁ ^ 2 * N := by
      intro i₀
      have h1 := sum_norm_sq_Cmap_deltaB_le σ hh hm hn hrM i₀.1.1 ((hsBasis hG i₀.2 : ↥(lieSub hG)) : Mat)
      have h2 := norm_sq_hsBasis_le hG i₀.2
      calc _ ≤ (K₁ * ‖((hsBasis hG i₀.2 : ↥(lieSub hG)) : Mat)‖) ^ 2 := h1
        _ = K₁ ^ 2 * ‖((hsBasis hG i₀.2 : ↥(lieSub hG)) : Mat)‖ ^ 2 := by ring
        _ ≤ K₁ ^ 2 * N := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    have hsq2 : ∑ b : Fin 4 × Site (nn (hS S) S.mT S.k n), ‖(f + f') b.1 b.2‖ ^ 2 ≤ 4 * (K₁ ^ 2 * N) := by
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
    have hsB : ∀ μ x, (f + f') μ x ∈ G.lieC := fun μ x =>
      (GaugeGroup.lieCSubmodule hG).add_mem (hli μ x) (hli' μ x)
    have q1 := curBil_self_norm_le_gen hG S n hn ΩD U' V J σ hh hm hrM hB₀ hε hK hJ hsum (f + f') (hν _ hsB)
    have q2 := curBil_self_norm_le_gen hG S n hn ΩD U' V J σ hh hm hrM hB₀ hε hK hJ hsum f (hν _ hli)
    have q3 := curBil_self_norm_le_gen hG S n hn ΩD U' V J σ hh hm hrM hB₀ hε hK hJ hsum f' (hν _ hli')
    have hexp : 1 ≤ Real.exp (θ * (6 * (3 * hS S + 1) : ℕ)) * Real.exp (-(θ * Blocks.dinf i.1.1.2 i'.1.1.2)) := by
      rw [← Real.exp_add]
      refine Real.one_le_exp ?_
      have : (Blocks.dinf i.1.1.2 i'.1.1.2 : ℝ) ≤ ((6 * (3 * hS S + 1) : ℕ) : ℝ) := by
        exact_mod_cast not_lt.1 hfar
      nlinarith
    have hA : 0 ≤ 4 * B₀ * ε * c * (16 * Lr (hS S) ^ 3 / r0 (hS S) rM ^ 2) := by unfold Lr; positivity
    have hmain : ‖curBil hG S n ΩD V J σ f f' + curBil hG S n ΩD V J σ f' f‖ ≤ Kn * (6 * N * K₁ ^ 2) := by
      rw [curBil_polar]
      refine (norm_sub_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans ?_)
      have hLr : 0 ≤ 16 * Lr (hS S) ^ 3 / r0 (hS S) rM ^ 2 := by unfold Lr; positivity
      have hB0c : 0 ≤ 4 * B₀ * ε * c := by positivity
      have lift : ∀ {s t : ℝ}, s ≤ t →
          2 * (4 * B₀ * ε * c * (16 * Lr (hS S) ^ 3 / r0 (hS S) rM ^ 2 * (8 * s))) ≤
            2 * (4 * B₀ * ε * c * (16 * Lr (hS S) ^ 3 / r0 (hS S) rM ^ 2 * (8 * t))) := fun hst =>
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hst (by norm_num)) hLr) hB0c) (by norm_num)
      have b1 := q1.trans (lift hsq2)
      have b2 := q2.trans (lift (hsq i))
      have b3 := q3.trans (lift (hsq i'))
      have e : Kn * (6 * N * K₁ ^ 2) =
          2 * (4 * B₀ * ε * c * (16 * Lr (hS S) ^ 3 / r0 (hS S) rM ^ 2 * (8 * (4 * (K₁ ^ 2 * N))))) +
          2 * (4 * B₀ * ε * c * (16 * Lr (hS S) ^ 3 / r0 (hS S) rM ^ 2 * (8 * (K₁ ^ 2 * N)))) +
          2 * (4 * B₀ * ε * c * (16 * Lr (hS S) ^ 3 / r0 (hS S) rM ^ 2 * (8 * (K₁ ^ 2 * N)))) := by
        rw [hKn]; ring
      rw [e]
      exact add_le_add (add_le_add b1 b2) b3
    calc _ ≤ Kn * (6 * N * K₁ ^ 2) := hmain
      _ = Kn * (6 * N * K₁ ^ 2) * 1 := (mul_one _).symm
      _ ≤ Kn * (6 * N * K₁ ^ 2) * (Real.exp (θ * (6 * (3 * hS S + 1) : ℕ)) *
            Real.exp (-(θ * Blocks.dinf i.1.1.2 i'.1.1.2))) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = _ := by ring

/-- **(E3) in norm, on the fields of the coordinates**: with `K₁ = 1 + 16L³/r₀`, `K_n = 64B₀εc(16L³/r₀²)` and `θ ≥ 0`,
`‖T₂(Cδ_ie_i, Cδ_je_j) + T₂(Cδ_je_j, Cδ_ie_i)‖ ≤ K_n·6K₁²N·e^{6(3h+1)θ}e^{−θ|b_i − b_j|_∞}`; in a real setting the fields
have values in `𝔤` (`Cmap_mem_lie`). -/
theorem curBil_fld_norm_bound (S : SeqDom) (n : ℕ) (hn : n < S.k) (ΩD : Set (Tor (ellT S.L S.mT)))
    (U : Config N (SequenceAverages.N0 (oldSeq S n))) {rM r : ℝ}
    (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n) (hh : 1 ≤ hS S) (hm : 1 ≤ S.mT)
    (hGc : IsClosed G.mats) (hr : 0 < r)
    (hLog : ∀ W : (Matrix (Fin N) (Fin N) ℂ)ˣ, W ∈ G.carrier → ‖(W : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ r →
      (1 / Complex.I : ℂ) • LogM (W : Matrix (Fin N) (Fin N) ℂ) ∈ G.lie)
    (hrM : 0 < rM) (hrMG : rM ≤ r / (16 * Lr (hS S))) (hreal : σ.IsReal)
    {δ B₀ ε c : ℝ} {Bβ : ℝ → ℝ} (hB₀ : 0 ≤ B₀) (hε : 0 ≤ ε) (hc : 0 ≤ c)
    (hK : WalkLocal.RetainedLandauMinimiserKernelBounds (S := oldSeq S n) (G := G) ΩD U U
      (WalkLocal.dirichletH1 (S := oldSeq S n) hG ΩD U (current (aC (oldSeq S n)) hG U)) δ B₀ Bβ)
    (hJ : ∀ i x, WalkLocal.vectorBlockSpacing (oldSeq S n) x ^ 3 * ‖current (aC (oldSeq S n)) hG U i x‖ ≤ ε)
    (hsum : ∀ q : WalkLocal.Bp (oldSeq S n), ∑ y : WalkLocal.Bp (oldSeq S n),
      Real.exp (-(δ / 2 * WalkLocal.dB (oldSeq S n) y q)) * WalkLocal.aB (oldSeq S n) y ≤
        c * WalkLocal.aB (oldSeq S n) q)
    (Λ : Set (Tor (ellT S.L S.mT))) (i i' : Idx hG S n σ Λ) {θ : ℝ} (hθ : 0 ≤ θ) :
    ‖curBil hG S n ΩD U (current (aC (oldSeq S n)) hG U) σ (σ.Cmap (fld hG S n σ Λ i))
          (σ.Cmap (fld hG S n σ Λ i')) +
        curBil hG S n ΩD U (current (aC (oldSeq S n)) hG U) σ (σ.Cmap (fld hG S n σ Λ i'))
          (σ.Cmap (fld hG S n σ Λ i))‖ ≤
      (64 * B₀ * ε * c * (16 * Lr (hS S) ^ 3 / r0 (hS S) rM ^ 2)) *
        (6 * N * (1 + 16 * Lr (hS S) ^ 3 / r0 (hS S) rM) ^ 2) *
          Real.exp (θ * (6 * (3 * hS S + 1) : ℕ)) * Real.exp (-(θ * Blocks.dinf i.1.1.2 i'.1.1.2)) :=
  curBil_fld_norm_bound_gen hG S n hn ΩD U U _ σ hh hm hGc hr hLog hrM hB₀ hε hc hK hJ hsum Λ i i'
    (fun μ z => GaugeGroup.lie_subset_lieC
      (Cmap_mem_lie σ hh hm hn hG hGc hreal hLog hrM hrMG (deltaB_mem_lie_any i.1.1 (hsBasis hG i.2).2) μ z))
    (fun μ z => GaugeGroup.lie_subset_lieC
      (Cmap_mem_lie σ hh hm hn hG hGc hreal hLog hrM hrMG (deltaB_mem_lie_any i'.1.1 (hsBasis hG i'.2).2) μ z)) hθ

/-- **The entries of the complex matrix of the form, in norm, at any pair**: at a pair `(U, J)` with the kernel bounds
of the Landau theorem (`hKL` for `G₁`, `hKM` for `H₁`), `a³‖J‖ ≤ ε`, the summation bound, the bound of `B̃` at
`V^{ref}` for the forms vanishing off `𝖻(𝒪)`, and for two coordinates whose fields `Cδ_be` take values in `𝔤^c` and
vanish off `𝖻(𝒪)`, `‖Γ_C(i, j)‖ ≤ κ_Ce^{−θ|b_i − b_j|_∞}`. -/
theorem GamC_entry_le_gen (S : SeqDom) (n : ℕ) (hn : n < S.k) (ΩD : Set (Tor (ellT S.L S.mT)))
    (U' U : Config N (SequenceAverages.N0 (oldSeq S n))) (J : Form1 N (SequenceAverages.N0 (oldSeq S n))) {rM r : ℝ}
    (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n) (hh : 1 ≤ hS S) (hm : 1 ≤ S.mT)
    (hGc : IsClosed G.mats) (hr : 0 < r)
    (hLog : ∀ W : (Matrix (Fin N) (Fin N) ℂ)ˣ, W ∈ G.carrier → ‖(W : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ r →
      (1 / Complex.I : ℂ) • LogM (W : Matrix (Fin N) (Fin N) ℂ) ∈ G.lie)
    (hrM : 0 < rM) {δL BL : ℝ} (hBL : 0 ≤ BL)
    (hKL : WalkLocal.RetainedLandauLayerKernelBounds (S := oldSeq S n) hG ΩD U
      (WalkLocal.dirichletG1 (S := oldSeq S n) hG ΩD U J) δL BL)
    {δ B₀ ε c : ℝ} {Bβ : ℝ → ℝ} (hB₀ : 0 ≤ B₀) (hε : 0 ≤ ε) (hc : 0 ≤ c)
    (hKM : WalkLocal.RetainedLandauMinimiserKernelBounds (S := oldSeq S n) (G := G) ΩD U' U
      (WalkLocal.dirichletH1 (S := oldSeq S n) hG ΩD U J) δ B₀ Bβ)
    (hJ : ∀ i x, WalkLocal.vectorBlockSpacing (oldSeq S n) x ^ 3 * ‖J i x‖ ≤ ε)
    (hsum : ∀ q : WalkLocal.Bp (oldSeq S n), ∑ y : WalkLocal.Bp (oldSeq S n),
      Real.exp (-(δ / 2 * WalkLocal.dB (oldSeq S n) y q)) * WalkLocal.aB (oldSeq S n) y ≤
        c * WalkLocal.aB (oldSeq S n) q)
    {C : ℝ} (hC : 0 ≤ C)
    (hBt : ∀ B : Form1 N (nn (hS S) S.mT S.k n), (∀ σ z, (σ, z) ∉ bO S n → B σ z = 0) →
      ∀ w x, ‖Btil σ.Vref (up (hS S) S.mT S.k n w) (hS S) x B‖ ≤
        C * ‖restP (AxialReference.Bm (up (hS S) S.mT S.k n w) (hS S)) B‖)
    (Λ : Set (Tor (ellT S.L S.mT))) {θ : ℝ} (hθ : 0 ≤ θ) (hθδ : θ ≤ δL) (i i' : Idx hG S n σ Λ)
    (hli : ∀ μ z, σ.Cmap (fld hG S n σ Λ i) μ z ∈ G.lieC)
    (hli' : ∀ μ z, σ.Cmap (fld hG S n σ Λ i') μ z ∈ G.lieC)
    (hs : ∀ ν z, (ν, z) ∉ bO S n → σ.Cmap (fld hG S n σ Λ i) ν z = 0)
    (hs' : ∀ ν z, (ν, z) ∉ bO S n → σ.Cmap (fld hG S n σ Λ i') ν z = 0) :
    ‖GamC hG S n ΩD U J σ Λ i i'‖ ≤
      ((BL * Real.exp (θ * (2 + 4 * (3 * hS S + 1) : ℕ)) + Real.exp (θ * (4 * (3 * hS S + 1) : ℕ))) +
        ((64 * B₀ * ε * c * (16 * Lr (hS S) ^ 3 / r0 (hS S) rM ^ 2)) * 6 / 2 +
          Fintype.card (BlockPaths.Pts (hS S)) * C ^ 2) * Real.exp (θ * (6 * (3 * hS S + 1) : ℕ))) *
        ((1 + 16 * Lr (hS S) ^ 3 / r0 (hS S) rM) ^ 2 * N) * Real.exp (-(θ * Blocks.dinf i.1.1.2 i'.1.1.2)) := by
  set f := σ.Cmap (fld hG S n σ Λ i) with hf
  set f' := σ.Cmap (fld hG S n σ Λ i') with hf'
  set K₁ : ℝ := 1 + 16 * Lr (hS S) ^ 3 / r0 (hS S) rM with hK₁
  set Kn : ℝ := 64 * B₀ * ε * c * (16 * Lr (hS S) ^ 3 / r0 (hS S) rM ^ 2) with hKn
  set E : ℝ := Real.exp (θ * (6 * (3 * hS S + 1) : ℕ)) with hE
  set dec : ℝ := Real.exp (-(θ * (Blocks.dinf i.1.1.2 i'.1.1.2 : ℝ))) with hdec
  have hKLθ : WalkLocal.RetainedLandauLayerKernelBounds (S := oldSeq S n) hG ΩD U
      (WalkLocal.dirichletG1 (S := oldSeq S n) hG ΩD U J) θ BL := by
    intro c' p Z hZ
    refine (hKL c' p Z hZ).trans ?_
    have hd0 : 0 ≤ WalkLocal.dB (oldSeq S n) (WalkLocal.layerInitialCenter c'.val)
        (WalkLocal.layerInitialCenter p.val) := ENNReal.toReal_nonneg
    have hexp : Real.exp (-(δL * WalkLocal.dB (oldSeq S n) (WalkLocal.layerInitialCenter c'.val)
        (WalkLocal.layerInitialCenter p.val))) ≤ Real.exp (-(θ * WalkLocal.dB (oldSeq S n)
          (WalkLocal.layerInitialCenter c'.val) (WalkLocal.layerInitialCenter p.val))) :=
      Real.exp_le_exp.2 (by nlinarith)
    have := c'.val.ac_pos
    have := p.val.ac_pos
    gcongr
  have hT1 := first_fld_bound_of_lieC hG S n hn hh hm hrM σ hBL hθ hKLθ Λ i i' hli'
  have hT1' := first_fld_bound_of_lieC hG S n hn hh hm hrM σ hBL hθ hKLθ Λ i' i hli
  rw [Blocks.dinf_comm i'.1.1.2 i.1.1.2] at hT1'
  have hT2 := curBil_fld_norm_bound_gen hG S n hn ΩD U' U J σ hh hm hGc hr hLog hrM hB₀ hε hc hKM hJ hsum Λ i i'
    hli hli' hθ
  have hT3 := G2bil_fld_bound_of_supp hG S n hn hh hm hrM σ hC hBt Λ i i' hs hs' hθ
  have hT3' := G2bil_fld_bound_of_supp hG S n hn hh hm hrM σ hC hBt Λ i' i hs' hs hθ
  rw [Blocks.dinf_comm i'.1.1.2 i.1.1.2] at hT3'
  have hentry : GamC hG S n ΩD U J σ Λ i i' =
      ((SequenceIndex.pairLB (oldSeq S n) N (embB S n f)
          (firstL (S := oldSeq S n) hG ΩD U (WalkLocal.dirichletG1 (S := oldSeq S n) hG ΩD U J) (embB S n f')) +
        SequenceIndex.pairLB (oldSeq S n) N (embB S n f')
          (firstL (S := oldSeq S n) hG ΩD U (WalkLocal.dirichletG1 (S := oldSeq S n) hG ΩD U J) (embB S n f))) +
        (curBil hG S n ΩD U J σ f f' + curBil hG S n ΩD U J σ f' f) +
          (G2bil S n σ.Vref f f' + G2bil S n σ.Vref f' f)) / 2 := by
    simp only [GamC, unitBil_eq_cur, ← hf, ← hf', firstOp_eq_firstL]
    ring
  rw [hentry, norm_div, Complex.norm_ofNat, div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  have a1 := norm_add_le
    (SequenceIndex.pairLB (oldSeq S n) N (embB S n f)
      (firstL (S := oldSeq S n) hG ΩD U (WalkLocal.dirichletG1 (S := oldSeq S n) hG ΩD U J) (embB S n f')))
    (SequenceIndex.pairLB (oldSeq S n) N (embB S n f')
      (firstL (S := oldSeq S n) hG ΩD U (WalkLocal.dirichletG1 (S := oldSeq S n) hG ΩD U J) (embB S n f)))
  have a3 := norm_add_le (G2bil S n σ.Vref f f') (G2bil S n σ.Vref f' f)
  calc _ ≤ ((BL * Real.exp (θ * (2 + 4 * (3 * hS S + 1) : ℕ)) + Real.exp (θ * (4 * (3 * hS S + 1) : ℕ))) *
            (K₁ ^ 2 * N) * dec +
          (BL * Real.exp (θ * (2 + 4 * (3 * hS S + 1) : ℕ)) + Real.exp (θ * (4 * (3 * hS S + 1) : ℕ))) *
            (K₁ ^ 2 * N) * dec) +
        Kn * (6 * N * K₁ ^ 2) * E * dec +
        (Fintype.card (BlockPaths.Pts (hS S)) * C ^ 2 * (K₁ ^ 2 * N) * E * dec +
          Fintype.card (BlockPaths.Pts (hS S)) * C ^ 2 * (K₁ ^ 2 * N) * E * dec) :=
        add_le_add (add_le_add (a1.trans (add_le_add hT1 hT1')) hT2) (a3.trans (add_le_add hT3 hT3'))
    _ = _ := by ring

/-- **The entries of the complex matrix of the form, in norm**: under the hypotheses of `GamR_entry_le`,
`‖Γ_C(i, j)‖ ≤ κ_Ce^{−θ|b_i − b_j|_∞}`; in a real setting with `b' = 𝖻(𝒪)` the fields have values in `𝔤`
(`Cmap_mem_lie`) and vanish off `𝖻(𝒪)` (`Cmap_zero_off`). -/
theorem GamC_entry_le (S : SeqDom) (n : ℕ) (hn : n < S.k) (ΩD : Set (Tor (ellT S.L S.mT)))
    (U : Config N (SequenceAverages.N0 (oldSeq S n))) {rM r : ℝ}
    (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n) (hh : 1 ≤ hS S) (hm : 1 ≤ S.mT)
    (hGc : IsClosed G.mats) (hr : 0 < r)
    (hLog : ∀ W : (Matrix (Fin N) (Fin N) ℂ)ˣ, W ∈ G.carrier → ‖(W : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ r →
      (1 / Complex.I : ℂ) • LogM (W : Matrix (Fin N) (Fin N) ℂ) ∈ G.lie)
    (hrM : 0 < rM) (hrMG : rM ≤ r / (16 * Lr (hS S))) (hreal : σ.IsReal)
    (hbs : ∀ b, b ∈ σ.bset ↔ b ∈ bO S n)
    {δL BL : ℝ} (hBL : 0 ≤ BL)
    (hKL : WalkLocal.RetainedLandauLayerKernelBounds (S := oldSeq S n) hG ΩD U
      (WalkLocal.dirichletG1 (S := oldSeq S n) hG ΩD U (current (aC (oldSeq S n)) hG U)) δL BL)
    {δ B₀ ε c : ℝ} {Bβ : ℝ → ℝ} (hB₀ : 0 ≤ B₀) (hε : 0 ≤ ε) (hc : 0 ≤ c)
    (hKM : WalkLocal.RetainedLandauMinimiserKernelBounds (S := oldSeq S n) (G := G) ΩD U U
      (WalkLocal.dirichletH1 (S := oldSeq S n) hG ΩD U (current (aC (oldSeq S n)) hG U)) δ B₀ Bβ)
    (hJ : ∀ i x, WalkLocal.vectorBlockSpacing (oldSeq S n) x ^ 3 * ‖current (aC (oldSeq S n)) hG U i x‖ ≤ ε)
    (hsum : ∀ q : WalkLocal.Bp (oldSeq S n), ∑ y : WalkLocal.Bp (oldSeq S n),
      Real.exp (-(δ / 2 * WalkLocal.dB (oldSeq S n) y q)) * WalkLocal.aB (oldSeq S n) y ≤
        c * WalkLocal.aB (oldSeq S n) q)
    {C : ℝ} (hC : 0 ≤ C)
    (hBt : ∀ B : Form1 N (nn (hS S) S.mT S.k n), (∀ σ z, (σ, z) ∉ bO S n → B σ z = 0) →
      ∀ w x, ‖Btil σ.Vref (up (hS S) S.mT S.k n w) (hS S) x B‖ ≤
        C * ‖restP (AxialReference.Bm (up (hS S) S.mT S.k n w) (hS S)) B‖)
    (Λ : Set (Tor (ellT S.L S.mT))) {θ : ℝ} (hθ : 0 ≤ θ) (hθδ : θ ≤ δL) (i i' : Idx hG S n σ Λ) :
    ‖GamC hG S n ΩD U (current (aC (oldSeq S n)) hG U) σ Λ i i'‖ ≤
      ((BL * Real.exp (θ * (2 + 4 * (3 * hS S + 1) : ℕ)) + Real.exp (θ * (4 * (3 * hS S + 1) : ℕ))) +
        ((64 * B₀ * ε * c * (16 * Lr (hS S) ^ 3 / r0 (hS S) rM ^ 2)) * 6 / 2 +
          Fintype.card (BlockPaths.Pts (hS S)) * C ^ 2) * Real.exp (θ * (6 * (3 * hS S + 1) : ℕ))) *
        ((1 + 16 * Lr (hS S) ^ 3 / r0 (hS S) rM) ^ 2 * N) * Real.exp (-(θ * Blocks.dinf i.1.1.2 i'.1.1.2)) :=
  GamC_entry_le_gen hG S n hn ΩD U U _ σ hh hm hGc hr hLog hrM hBL hKL hB₀ hε hc hKM hJ hsum hC hBt Λ hθ hθδ i i'
    (fun μ z => GaugeGroup.lie_subset_lieC
      (Cmap_mem_lie σ hh hm hn hG hGc hreal hLog hrM hrMG (deltaB_mem_lie_any i.1.1 (hsBasis hG i.2).2) μ z))
    (fun μ z => GaugeGroup.lie_subset_lieC
      (Cmap_mem_lie σ hh hm hn hG hGc hreal hLog hrM hrMG (deltaB_mem_lie_any i'.1.1 (hsBasis hG i'.2).2) μ z))
    (fun ν z h' => Cmap_zero_off σ _ fun hb => h' ((hbs _).1 hb))
    (fun ν z h' => Cmap_zero_off σ _ fun hb => h' ((hbs _).1 hb))

end RetainedUnit

section ComplexInverse

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The scalar kernel of a complex matrix (`scalKer` for real matrices). -/
noncomputable def scalKerC (Γ : Matrix ι ι ℂ) : ι → ι → (ℂ →L[ℂ] ℂ) :=
  fun i j => Γ i j • ContinuousLinearMap.id ℂ ℂ

lemma norm_scalKerC (Γ : Matrix ι ι ℂ) (i j : ι) : ‖scalKerC Γ i j‖ = ‖Γ i j‖ := by
  simp only [scalKerC, norm_smul, ContinuousLinearMap.norm_id, mul_one]

lemma kerApply_scalKerC (Γ : Matrix ι ι ℂ) (μ : L2 ι ℂ) (i : ι) :
    (kerApply (scalKerC Γ) μ).ofLp i = ∑ j, Γ i j * μ.ofLp j := by
  simp [scalKerC, kerApply_apply]

/-- **The coercivity of a complex symmetric matrix from that of its real part**: for `Γ = A + iB` with `Γ`
symmetric, `re⟨μ, Γμ⟩ = x·Ax + y·Ay` (`μ = x + iy`), the part of `iB` being imaginary. -/
lemma coercive_scalC (Γ : Matrix ι ι ℂ) (hsym : ∀ i j, Γ i j = Γ j i) {γ : ℝ}
    (hcoer : ∀ x : ι → ℝ, γ * ∑ i, x i ^ 2 ≤ x ⬝ᵥ ((Γ.map Complex.re).mulVec x)) (μ : L2 ι ℂ) :
    γ * ‖μ‖ ^ 2 ≤ RCLike.re (inner ℂ μ (kerApply (scalKerC Γ) μ)) := by
  set x : ι → ℝ := fun i => (μ.ofLp i).re with hx
  set y : ι → ℝ := fun i => (μ.ofLp i).im with hy
  set A : ι → ι → ℝ := fun i j => (Γ i j).re with hA
  set B : ι → ι → ℝ := fun i j => (Γ i j).im with hB
  have hterm : ∀ i j, RCLike.re (inner ℂ (μ.ofLp i) (Γ i j * μ.ofLp j)) =
      A i j * (x i * x j + y i * y j) + B i j * (y i * x j - x i * y j) := fun i j => by
    simp only [RCLike.inner_apply, RCLike.re_to_complex, Complex.mul_re, Complex.mul_im, Complex.conj_re,
      Complex.conj_im, hx, hy, hA, hB]
    ring
  have hanti : ∑ i, ∑ j, B i j * (y i * x j - x i * y j) = 0 := by
    have hs : ∑ i, ∑ j, B i j * (y i * x j - x i * y j) = ∑ i, ∑ j, B j i * (y j * x i - x j * y i) := by
      rw [Finset.sum_comm]
    have hB' : ∀ i j, B j i = B i j := fun i j => by simp only [hB, hsym j i]
    have : ∑ i, ∑ j, B i j * (y i * x j - x i * y j) = -∑ i, ∑ j, B i j * (y i * x j - x i * y j) := by
      conv_lhs => rw [hs]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hB']; ring
    linarith
  have hre : RCLike.re (inner ℂ μ (kerApply (scalKerC Γ) μ)) =
      x ⬝ᵥ ((Γ.map Complex.re).mulVec x) + y ⬝ᵥ ((Γ.map Complex.re).mulVec y) := by
    rw [PiLp.inner_apply]
    simp only [kerApply_scalKerC, map_sum, inner_sum]
    simp only [hterm, Finset.sum_add_distrib, hanti, add_zero]
    simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [hA]; ring
  have hnorm : ‖μ‖ ^ 2 = ∑ i, x i ^ 2 + ∑ i, y i ^ 2 := by
    rw [norm_sq_L2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [hx, hy]; ring
  rw [hre, hnorm, mul_add]
  exact add_le_add (hcoer x) (hcoer y)

/-- **The inverse of a coercive complex matrix with decaying entries decays** (`matrix_inverse_decay` with complex
entries; the same application of `kernel_inverse`). -/
theorem matrix_inverse_decay_C {Bsp : Type*} [PseudoMetricSpace Bsp] (fe : ι → Bsp)
    {δ κ γ K : ℝ} (hδ : 0 < δ) (hκ : 0 < κ) (hγ : 0 < γ) (hK0 : 0 < K)
    (hK : ∀ i, ∑ j, Real.exp (-(δ / 4) * dist (fe i) (fe j)) ≤ K)
    (Γ : Matrix ι ι ℂ) (hent : ∀ i j, ‖Γ i j‖ ≤ κ * Real.exp (-δ * dist (fe i) (fe j)))
    (hcoer : ∀ μ : L2 ι ℂ, γ * ‖μ‖ ^ 2 ≤ RCLike.re (inner ℂ μ (kerApply (scalKerC Γ) μ))) :
    IsUnit Γ ∧ ∀ i j, ‖Γ⁻¹ i j‖ ≤
      2 / γ * Real.exp (-(min (δ / 2) (min (δ / 2) (γ * δ / (6 * κ * K)))) * dist (fe i) (fe j)) := by
  -- invertibility: `Γv = 0` forces `v = 0`
  have hinj : Function.Injective Γ.mulVec := by
    intro v v' hvv'
    have h0 : Γ.mulVec (v - v') = 0 := by rw [Matrix.mulVec_sub, hvv', sub_self]
    set μ : L2 ι ℂ := WithLp.toLp 2 (v - v') with hμ
    have hk : kerApply (scalKerC Γ) μ = 0 := by
      ext i
      rw [kerApply_scalKerC]
      have := congrFun h0 i
      simpa [Matrix.mulVec, dotProduct, hμ] using this
    have hc := hcoer μ
    rw [hk, inner_zero_right, map_zero] at hc
    have hμ0 : ‖μ‖ = 0 := by
      have : ‖μ‖ ^ 2 ≤ 0 := by nlinarith
      have h2 := sq_nonneg ‖μ‖
      nlinarith [norm_nonneg μ]
    have : μ = 0 := norm_eq_zero.1 hμ0
    funext i
    have := congrArg (fun m : L2 ι ℂ => m.ofLp i) this
    simpa [hμ, sub_eq_zero] using this
  have hU : IsUnit Γ := Matrix.mulVec_injective_iff_isUnit.1 hinj
  refine ⟨hU, ?_⟩
  have hdet : IsUnit Γ.det := (Matrix.isUnit_iff_isUnit_det Γ).1 hU
  obtain ⟨-, hsol⟩ := kernel_inverse fe hδ hκ hγ (half_pos hδ) hK0 hK (scalKerC Γ) 0
    (fun i j => by rw [norm_scalKerC]; exact hent i j) hcoer
    (fun y θ _ _ μ => by
      have h0 : kerApply (conjKer θ (fun c => dist (fe c) y) (0 : ι → ι → (ℂ →L[ℂ] ℂ))) μ = 0 := by
        ext c; simp [conjKer, kerApply_apply]
      rw [h0, norm_zero]; positivity)
  intro i j
  set u : L2 ι ℂ := WithLp.toLp 2 fun k => Γ⁻¹ k j with hu
  have hku : kerApply (scalKerC Γ + 0) u = single j 1 := by
    rw [add_zero]
    ext i'
    rw [kerApply_scalKerC]
    have hm := congrFun (congrFun (Matrix.mul_nonsing_inv Γ hdet) i') j
    simp only [Matrix.mul_apply, Matrix.one_apply] at hm
    simp only [hu, WithLp.ofLp_toLp, single, Pi.single_apply]
    rw [hm]
  have h := hsol i j u 1 hku
  simp only [hu, WithLp.ofLp_toLp, norm_one, mul_one] at h
  exact h

end ComplexInverse

namespace RetainedUnit

open Lattices SeqDom SequenceIndex SequenceAverages MultiscaleAverages RetainedGauge

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)

/-- **The decay of `C^{(n)}(Λ) = Γ_C⁻¹`** from the coercivity of `Γ_R` and the entry bound of `Γ_C`
(`GamR_inv_decay` for the complex matrix; `Γ_C` is symmetric, `GamC_symm`, and `Γ_R` is its real part). -/
theorem covU_decay (S : SeqDom) (n : ℕ) (hn : n ≤ S.k) (ΩD : Set (Tor (ellT S.L S.mT)))
    (U : Config N (SequenceAverages.N0 (oldSeq S n))) (J : Form1 N (SequenceAverages.N0 (oldSeq S n))) {rM : ℝ}
    (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n) (Λ : Set (Tor (ellT S.L S.mT)))
    {γ κ θ : ℝ} (hγ : 0 < γ) (hκ : 0 < κ) (hθ : 0 < θ)
    (hcoer : ∀ x : Idx hG S n σ Λ → ℝ, γ * ∑ i, x i ^ 2 ≤ x ⬝ᵥ ((GamR hG S n ΩD U J σ Λ).mulVec x))
    (hent : ∀ i j, ‖GamC hG S n ΩD U J σ Λ i j‖ ≤ κ * Real.exp (-(θ * Blocks.dinf i.1.1.2 j.1.1.2))) :
    IsUnit (GamC hG S n ΩD U J σ Λ) ∧ ∀ i j, ‖covU hG S n ΩD U J σ Λ i j‖ ≤
      2 / γ * Real.exp (-(min (θ / 2) (γ * θ / (6 * κ *
        (4 * Module.finrank ℝ (HS hG) * (2 / (1 - Real.exp (-(θ / 16)))) ^ 4 + 1))) *
          Blocks.dinf i.1.1.2 j.1.1.2)) := by
  classical
  set a : ℝ := sp S.L S.k n with ha
  have ha0 : 0 < a := Lattices.sp_pos S.Lpos n
  set K : ℝ := 4 * Module.finrank ℝ (HS hG) * (2 / (1 - Real.exp (-(θ / 16)))) ^ 4 + 1 with hK
  have hθ16 : Real.exp (-(θ / 16)) < 1 := by
    have := Real.exp_lt_exp.2 (show -(θ / 16) < 0 by linarith); rwa [Real.exp_zero] at this
  have hK0 : 0 < K := by
    rw [hK]
    have : 0 < 1 - Real.exp (-(θ / 16)) := by linarith
    positivity
  set fe : Idx hG S n σ Λ → Tor (ellT S.L S.mT) := fun i => levelPoint S n i.1.1.2 with hfe
  have hdist : ∀ i j : Idx hG S n σ Λ, dist (fe i) (fe j) = Blocks.dinf i.1.1.2 j.1.1.2 * a := fun i j =>
    dist_levelPoint S hn _ _
  have hδ : 0 < θ / a := div_pos hθ ha0
  have hKsum : ∀ i, ∑ j, Real.exp (-(θ / a / 4) * dist (fe i) (fe j)) ≤ K := by
    intro i
    have e : ∀ j, Real.exp (-(θ / a / 4) * dist (fe i) (fe j)) =
        Real.exp (-((θ / 4) * Blocks.dinf i.1.1.2 j.1.1.2)) := fun j => by
      rw [hdist]; congr 1; field_simp
    simp only [e]
    have h := sum_exp_Idx_le hG S n σ Λ i.1.1.2 (t := θ / 4) (by positivity)
    have e2 : θ / 4 / 4 = θ / 16 := by ring
    rw [e2] at h
    rw [hK]; linarith
  have hent' : ∀ i j, ‖GamC hG S n ΩD U J σ Λ i j‖ ≤ κ * Real.exp (-(θ / a) * dist (fe i) (fe j)) := by
    intro i j
    have e : -(θ / a) * dist (fe i) (fe j) = -(θ * Blocks.dinf i.1.1.2 j.1.1.2) := by
      rw [hdist]; field_simp
    rw [e]; exact hent i j
  have hcoerC := coercive_scalC (GamC hG S n ΩD U J σ Λ) (GamC_symm hG S n ΩD U J σ Λ) hcoer
  obtain ⟨hU, hinv⟩ := matrix_inverse_decay_C fe hδ hκ hγ hK0 hKsum (GamC hG S n ΩD U J σ Λ) hent' hcoerC
  refine ⟨hU, fun i j => (hinv i j).trans (le_of_eq ?_)⟩
  congr 2
  rw [hdist]
  have e1 : θ / a / 2 = θ / 2 / a := by ring
  have e2 : γ * (θ / a) / (6 * κ * K) = γ * θ / (6 * κ * K) / a := by ring
  rw [e1, e2, ← min_assoc, min_self, min_div_div_right ha0.le]
  field_simp

end RetainedUnit

end CoreLean

end
