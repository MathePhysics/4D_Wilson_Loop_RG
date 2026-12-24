module

public import CoreLean.AA4g

@[expose] public section

/-! # `lem:argument-admissible`(ii), AA5a: the data of `q_z`

The step "The quadruples `q_z`" (core l. 20633): `mixMat z X = X_R + izX_I` is real-linear, commutes with the adjoint action
of unitary matrices, and `‖mixMat z X‖ ≤ (1 + |z|)‖X‖`. So the five numbers of `(K_R + izK_I, ψ_R + izψ_I, p_R + izp_I)`
are at most `(1 + |z|)` times those of `(K, ψ, p)`, the form `K_R + izK_I` is a `2`-form, and the bound
`a‖A'‖ + a²‖∇_UA'‖ ≤ n'` holds for `A'_R + izA'_I` with `(1 + |z|)n'`.
* `mixMat_neg`, `mixMat_real_smul`, `localSize_mix`, `formBound_mix`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SFBounds BlockFormDirichlet WalkBridge PartitionUnity
  SequenceOperators CompressedInverse RetainedUnit ConcretePairing MultiscaleAverages RetainedGauge PairConcrete
  RetainedSmallField LatticePaths RetainedVariational AverageHolo

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

lemma mixMat_neg (t : ℂ) (X : Mat) : mixMat t (-X) = -mixMat t X := by
  simp only [mixMat, Matrix.conjTranspose_neg]
  module

lemma mixMat_real_smul (t : ℂ) (r : ℝ) (X : Mat) : mixMat t ((r : ℂ) • X) = (r : ℂ) • mixMat t X := by
  simp only [mixMat, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal]
  module

/-- **The five numbers of the mixed forms.** -/
theorem localSize_mix (G : GaugeGroup N) {S : SeqDom} {X : Set (Tor (ellT S.L S.mT))}
    {U : Config N (SequenceAverages.N0 S)} (hU : ∀ μ x, U μ x ∈ G.carrier) {βd γ₀ : ℝ} (hγ₀ : 0 ≤ γ₀)
    {K : Form2 N (SequenceAverages.N0 S)} {ψ : Form0 N (SequenceAverages.N0 S)} {p : Form1 N (SequenceAverages.N0 S)}
    (h : LocalSizeAt X U βd γ₀ K ψ p) (z : ℂ) :
    LocalSizeAt X U βd ((1 + ‖z‖) * γ₀) (fun μ ν x => mixMat z (K μ ν x)) (fun x => mixMat z (ψ x))
      (fun μ x => mixMat z (p μ x)) := by
  have hz : (0 : ℝ) ≤ 1 + ‖z‖ := by positivity
  have hW : ∀ γ : List (Bond (SequenceAverages.N0 S)), ((U.hol γ : _) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ :=
    fun γ => G.unitary _ (hol_mem_G G fun t _ => val_mem_G G hU t)
  intro x hx
  obtain ⟨h1, h2, h3, h4, h5⟩ := h x hx
  set a := vectorBlockSpacing S x
  have ha := vectorBlockSpacing_pos S x
  refine ⟨fun μ ν hμν hP => ?_, ?_, ?_, ?_, fun μ hI => ?_⟩
  · calc a ^ 2 * ‖mixMat z (K μ ν x)‖ ≤ a ^ 2 * ((1 + ‖z‖) * ‖K μ ν x‖) :=
          mul_le_mul_of_nonneg_left (mixMat_norm_le z _) (by positivity)
      _ = (1 + ‖z‖) * (a ^ 2 * ‖K μ ν x‖) := by ring
      _ ≤ (1 + ‖z‖) * γ₀ := mul_le_mul_of_nonneg_left (h1 μ ν hμν hP) hz
  · have hle0 : holderNormOn S.L (S.toDomSeq.sc x) U βd (fun q : Fin 4 × Fin 4 => K q.1 q.2)
        (fun q y y' => y = x ∧ q.1 ≠ q.2 ∧
          pairBox S (squareOffsets q.1 q.2) (squareOffsets_nonempty _ _) y y' ⊆ X) ≤ γ₀ / a ^ 2 := by
      rw [le_div_iff₀ (by positivity), mul_comm]; exact h2
    rw [mul_comm, ← le_div_iff₀ (by positivity)]
    refine (holderNormOn_le_iff (by positivity)).2 fun i y y' γ hP hne hd hγ => ?_
    have ht := (holderNormOn_le_iff (by positivity)).1 hle0 i y y' γ hP hne hd hγ
    rw [Ad_mixMat (hW γ), mixMat_sub]
    calc _ ≤ ((Blocks.d1 y y' : ℝ) / (S.L : ℝ) ^ S.toDomSeq.sc x) ^ (-βd) *
          ((1 + ‖z‖) * ‖Ad (U.hol γ) (K i.1 i.2 y') - K i.1 i.2 y‖) :=
          mul_le_mul_of_nonneg_left (mixMat_norm_le z _) (by positivity)
      _ = (1 + ‖z‖) * (((Blocks.d1 y y' : ℝ) / (S.L : ℝ) ^ S.toDomSeq.sc x) ^ (-βd) *
          ‖Ad (U.hol γ) (K i.1 i.2 y') - K i.1 i.2 y‖) := by ring
      _ ≤ (1 + ‖z‖) * (γ₀ / a ^ 2) := mul_le_mul_of_nonneg_left ht hz
      _ = (1 + ‖z‖) * γ₀ / a ^ 2 := by ring
  · calc a ^ 2 * ‖mixMat z (ψ x)‖ ≤ a ^ 2 * ((1 + ‖z‖) * ‖ψ x‖) :=
          mul_le_mul_of_nonneg_left (mixMat_norm_le z _) (by positivity)
      _ = (1 + ‖z‖) * (a ^ 2 * ‖ψ x‖) := by ring
      _ ≤ (1 + ‖z‖) * γ₀ := mul_le_mul_of_nonneg_left h3 hz
  · have hle0 : holderNormOn S.L (S.toDomSeq.sc x) U βd (fun _ : Unit => ψ)
        (fun _ y y' => y = x ∧ pairBox S siteOffsets siteOffsets_nonempty y y' ⊆ X) ≤ γ₀ / a ^ 2 := by
      rw [le_div_iff₀ (by positivity), mul_comm]; exact h4
    rw [mul_comm, ← le_div_iff₀ (by positivity)]
    refine (holderNormOn_le_iff (by positivity)).2 fun i y y' γ hP hne hd hγ => ?_
    have ht := (holderNormOn_le_iff (by positivity)).1 hle0 i y y' γ hP hne hd hγ
    rw [Ad_mixMat (hW γ), mixMat_sub]
    calc _ ≤ ((Blocks.d1 y y' : ℝ) / (S.L : ℝ) ^ S.toDomSeq.sc x) ^ (-βd) *
          ((1 + ‖z‖) * ‖Ad (U.hol γ) (ψ y') - ψ y‖) :=
          mul_le_mul_of_nonneg_left (mixMat_norm_le z _) (by positivity)
      _ = (1 + ‖z‖) * (((Blocks.d1 y y' : ℝ) / (S.L : ℝ) ^ S.toDomSeq.sc x) ^ (-βd) *
          ‖Ad (U.hol γ) (ψ y') - ψ y‖) := by ring
      _ ≤ (1 + ‖z‖) * (γ₀ / a ^ 2) := mul_le_mul_of_nonneg_left ht hz
      _ = (1 + ‖z‖) * γ₀ / a ^ 2 := by ring
  · calc a ^ 3 * ‖mixMat z (p μ x)‖ ≤ a ^ 3 * ((1 + ‖z‖) * ‖p μ x‖) :=
          mul_le_mul_of_nonneg_left (mixMat_norm_le z _) (by positivity)
      _ = (1 + ‖z‖) * (a ^ 3 * ‖p μ x‖) := by ring
      _ ≤ (1 + ‖z‖) * γ₀ := mul_le_mul_of_nonneg_left (h5 μ hI) hz

/-- **The bound of the mixed form `A'_R + izA'_I`.** -/
theorem formBound_mix (G : GaugeGroup N) {S : SeqDom} {U : Config N (SequenceAverages.N0 S)}
    (hU : ∀ μ x, U μ x ∈ G.carrier) (A' : Form1 N (SequenceAverages.N0 S)) (z : ℂ) (x : Site (SequenceAverages.N0 S))
    {n' : ℝ}
    (hn' : vectorBlockSpacing S x * ‖fun μ => A' μ x‖ +
      vectorBlockSpacing S x ^ 2 * ‖fun q : Fin 4 × Fin 4 => Transports.gradU (PairConcrete.aC S) U A' q x‖ ≤ n') :
    vectorBlockSpacing S x * ‖fun μ => mixMat z (A' μ x)‖ + vectorBlockSpacing S x ^ 2 *
      ‖fun q : Fin 4 × Fin 4 => Transports.gradU (PairConcrete.aC S) U (fun μ y => mixMat z (A' μ y)) q x‖ ≤
      (1 + ‖z‖) * n' := by
  have hz : (0 : ℝ) ≤ 1 + ‖z‖ := by positivity
  have ha := vectorBlockSpacing_pos S x
  have h1 : ‖fun μ => mixMat z (A' μ x)‖ ≤ (1 + ‖z‖) * ‖fun μ => A' μ x‖ :=
    (pi_norm_le_iff_of_nonneg (by positivity)).2 fun μ =>
      (mixMat_norm_le z _).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm (fun μ => A' μ x) μ) hz)
  have hgrad : ∀ q : Fin 4 × Fin 4, Transports.gradU (PairConcrete.aC S) U (fun μ y => mixMat z (A' μ y)) q x =
      mixMat z (Transports.gradU (PairConcrete.aC S) U A' q x) := by
    intro q
    have hW : ((U q.1 x : _) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ := G.unitary _ (hU _ _)
    simp only [Transports.gradU, Dfw]
    rw [Ad_mixMat hW, mixMat_sub]
    have e : (PairConcrete.aC S)⁻¹ = (((SequenceAverages.a0 S)⁻¹ : ℝ) : ℂ) := by
      simp [PairConcrete.aC]
    rw [e, mixMat_real_smul]
  have h2 : ‖fun q : Fin 4 × Fin 4 => Transports.gradU (PairConcrete.aC S) U (fun μ y => mixMat z (A' μ y)) q x‖ ≤
      (1 + ‖z‖) * ‖fun q : Fin 4 × Fin 4 => Transports.gradU (PairConcrete.aC S) U A' q x‖ :=
    (pi_norm_le_iff_of_nonneg (by positivity)).2 fun q => by
      rw [hgrad]
      exact (mixMat_norm_le z _).trans (mul_le_mul_of_nonneg_left
        (norm_le_pi_norm (fun q : Fin 4 × Fin 4 => Transports.gradU (PairConcrete.aC S) U A' q x) q) hz)
  calc _ ≤ vectorBlockSpacing S x * ((1 + ‖z‖) * ‖fun μ => A' μ x‖) + vectorBlockSpacing S x ^ 2 *
        ((1 + ‖z‖) * ‖fun q : Fin 4 × Fin 4 => Transports.gradU (PairConcrete.aC S) U A' q x‖) :=
        add_le_add (mul_le_mul_of_nonneg_left h1 ha.le) (mul_le_mul_of_nonneg_left h2 (by positivity))
    _ = (1 + ‖z‖) * (vectorBlockSpacing S x * ‖fun μ => A' μ x‖ + vectorBlockSpacing S x ^ 2 *
        ‖fun q : Fin 4 × Fin 4 => Transports.gradU (PairConcrete.aC S) U A' q x‖) := by ring
    _ ≤ (1 + ‖z‖) * n' := mul_le_mul_of_nonneg_left hn' hz

end WalkFamilies
end CoreLean

end
