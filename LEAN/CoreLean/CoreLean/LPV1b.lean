module

public import CoreLean.LayerPairMainStatement
public import CoreLean.AA2d
public import CoreLean.AA6a
public import CoreLean.P3B22a

@[expose] public section

/-! # `lem:layer-pair`(vi), LPV1b: the units of a plaquette and of a bond, and the quadruple with `K = ψ = 0`

* The units of the corners of a plaquette and of the ends of a bond are at least `a(x)/L` (`vectorBlockSpacing_ge_of_near`,
  the corners within `a₀` of `x`), so `a(x) ≤ L·plaqUnit` and `a(x) ≤ L·bondUnit`.
* `D^*_UK = 0` and `D_Uψ = 0` for `K = ψ = 0`, and the five numbers of `(0, 0, p)` are those of `p`.
* `dist_ef_diag`, `plaqUnit_ge`, `bondUnit_ge`, `Ds2_zero`, `D0_zero`, `localSize_of_p`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SFBounds BlockFormDirichlet WalkBridge PartitionUnity
  SequenceOperators CompressedInverse RetainedUnit ConcretePairing MultiscaleAverages RetainedGauge PairConcrete
  RetainedSmallField LatticePaths RetainedVariational AverageHolo

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

theorem dist_ef_diag (S : SeqDom) (x : Site (SequenceAverages.N0 S)) {μ ν : Fin 4} (hμν : μ ≠ ν) :
    dist (S.ef (x + unit _ μ + unit _ ν)) (S.ef x) ≤ SequenceAverages.a0 S := by
  set X : Fin 4 → ℤ := fun ρ => ((x ρ).val : ℤ)
  have hx : projZ S X = x := by funext ρ; simp [projZ, X]
  have h1 : x + unit _ μ + unit _ ν = projZ S (X + Pi.single μ 1 + Pi.single ν 1) := by
    rw [projZ_add_single, projZ_add_single, hx]
  rw [h1, ← hx]
  refine (dist_projZ_le S _ _ (d := 1) fun ρ => ?_).trans (by simp [SequenceAverages.a0])
  simp only [Pi.add_apply]
  by_cases hρμ : ρ = μ
  · subst hρμ
    have : (ν = ρ) = False := propext ⟨fun h => hμν h.symm, False.elim⟩
    simp [Pi.single_apply, this]
  · by_cases hρν : ρ = ν
    · subst hρν
      simp [Pi.single_apply, hρμ]
    · simp [Pi.single_apply, hρμ, hρν]

theorem plaqUnit_ge (S : SeqDom) (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM) (x : Site (SequenceAverages.N0 S))
    {μ ν : Fin 4} (hμν : μ ≠ ν) : vectorBlockSpacing S x ≤ (S.L : ℝ) * plaqUnit S μ ν x := by
  have h0 : vectorBlockSpacing S x ≤ (S.L : ℝ) * vectorBlockSpacing S x := by
    have := vectorBlockSpacing_pos S x
    nlinarith [(by exact_mod_cast S.Lpos : (1 : ℝ) ≤ S.L)]
  have h1 := vectorBlockSpacing_ge_of_near S hRM x (x + unit _ μ) (dist_ef_add_unit x μ)
  have h2 := vectorBlockSpacing_ge_of_near S hRM x (x + unit _ ν) (dist_ef_add_unit x ν)
  have h3 := vectorBlockSpacing_ge_of_near S hRM x (x + unit _ μ + unit _ ν) (dist_ef_diag S x hμν)
  unfold plaqUnit
  have hL : (0 : ℝ) ≤ S.L := by positivity
  rw [mul_min_of_nonneg _ _ hL, mul_min_of_nonneg _ _ hL, mul_min_of_nonneg _ _ hL]
  exact le_min (le_min h0 h1) (le_min h2 h3)

theorem bondUnit_ge (S : SeqDom) (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM) (x : Site (SequenceAverages.N0 S))
    (μ : Fin 4) : vectorBlockSpacing S x ≤ (S.L : ℝ) * bondUnit S μ x := by
  have h0 : vectorBlockSpacing S x ≤ (S.L : ℝ) * vectorBlockSpacing S x := by
    have := vectorBlockSpacing_pos S x
    nlinarith [(by exact_mod_cast S.Lpos : (1 : ℝ) ≤ S.L)]
  have h1 := vectorBlockSpacing_ge_of_near S hRM x (x + unit _ μ) (dist_ef_add_unit x μ)
  unfold bondUnit
  rw [mul_min_of_nonneg _ _ (by positivity)]
  exact le_min h0 h1

theorem Ds2_zero {n : ℕ} [NeZero n] (a : ℂ) (U : Config N n) : Ds2 a U (0 : Form2 N n) = 0 := by
  funext μ x
  simp [Ds2, Dbw, Ad]

theorem D0_zero {n : ℕ} [NeZero n] (a : ℂ) (U : Config N n) : D0 a U (0 : Form0 N n) = 0 := by
  funext μ x
  simp [D0, Dfw, Ad]

theorem localSize_of_p {S : SeqDom} {X : Set (Tor (ellT S.L S.mT))} (U : Config N (SequenceAverages.N0 S))
    (βd : ℝ) {γ₀ : ℝ} (hγ₀ : 0 ≤ γ₀) (p : Form1 N (SequenceAverages.N0 S))
    (hp : ∀ x ∈ fineSet S X, ∀ μ, IsInteriorBond S (fineSet S X) μ x → vectorBlockSpacing S x ^ 3 * ‖p μ x‖ ≤ γ₀) :
    LocalSizeAt X U βd γ₀ 0 0 p := by
  intro x hx
  have hv := vectorBlockSpacing_pos S x
  have hK : holderNormOn S.L (S.toDomSeq.sc x) U βd (fun q : Fin 4 × Fin 4 => (0 : Form2 N _) q.1 q.2)
      (fun q y y' => y = x ∧ q.1 ≠ q.2 ∧
        pairBox S (squareOffsets q.1 q.2) (squareOffsets_nonempty _ _) y y' ⊆ X) ≤ 0 :=
    (holderNormOn_le_iff le_rfl).2 fun _ _ _ _ _ _ _ _ => by simp [Ad]
  have hψ : holderNormOn S.L (S.toDomSeq.sc x) U βd (fun _ : Unit => (0 : Form0 N _))
      (fun _ y y' => y = x ∧ pairBox S siteOffsets siteOffsets_nonempty y y' ⊆ X) ≤ 0 :=
    (holderNormOn_le_iff le_rfl).2 fun _ _ _ _ _ _ _ _ => by simp [Ad]
  refine ⟨fun μ ν _ _ => by simpa using hγ₀, ?_, by simpa using hγ₀, ?_, fun μ hI => hp x hx μ hI⟩
  · have : vectorBlockSpacing S x ^ 2 * holderNormOn S.L (S.toDomSeq.sc x) U βd
        (fun q : Fin 4 × Fin 4 => (0 : Form2 N _) q.1 q.2) (fun q y y' => y = x ∧ q.1 ≠ q.2 ∧
          pairBox S (squareOffsets q.1 q.2) (squareOffsets_nonempty _ _) y y' ⊆ X) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hK
    linarith
  · have : vectorBlockSpacing S x ^ 2 * holderNormOn S.L (S.toDomSeq.sc x) U βd (fun _ : Unit => (0 : Form0 N _))
        (fun _ y y' => y = x ∧ pairBox S siteOffsets siteOffsets_nonempty y y' ⊆ X) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hψ
    linarith

end WalkFamilies
end CoreLean

end
