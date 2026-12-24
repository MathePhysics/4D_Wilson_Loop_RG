module

public import CoreLean.SFDirichletSymm

@[expose] public section

/-! The variational lower bound of `cor:block-form-dirichlet` for the actual compressed
fine-lattice propagator and the weighted pairing of layer bonds. -/

namespace CoreLean
namespace BlockFormDirichlet

open Lattices SequenceIndex SequenceAverages SequenceOperators ConcretePairing SFBounds
  CompressedInverse PairConcrete SequenceSymmetry CriticalSequence

variable (S : SeqDom) {N : ℕ} [NeZero N] {G : GaugeGroup N}
variable (hG : G.LieInput) (d : Data S N)

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "P" => piF1 hG d.ΩD
local notation "B" => pairForm1 (aC S)
local notation "Δ" => DeltaAD S hG d.inN d.log d.U d.aa d.ΩD (aC_ne S)
local notation "Gd" => GsD S hG d.inN d.log d.U d.aa d.ΩD (aC_ne S)
local notation "Q" => Qseq S d.inN d.log d.U
local notation "Qstar" => QseqStar S d.inN d.log d.U

/-- The lower bound on the compressed lattice operators from the two variational estimates
for the Dirichlet test field. The input `μ` can be the zero extension of data on the
retained layer bonds, with the weights already built into `pairLB`. -/
theorem block_form_dirichlet_lattice
    (hK0 : UnitG' S hG d) (hKM : UnitMD S hG d) (hKG : IsUnit (ckern P Δ))
    (hpos : ∀ v, P v = v → (∀ i z, v i z ∈ G.lie) → 0 ≤ (B v (Δ v)).re)
    (μ : LBond S → Mat) (hgReal : ∀ i z, Gd (Qstar μ) i z ∈ G.lie)
    (f : Form1 N (SequenceAverages.N0 S)) (hf : P f = f) (hfReal : ∀ i z, f i z ∈ G.lie)
    {C : ℝ} (hC : 0 < C)
    (hpair : (∑ c : LBond S, c.ac ^ 6 * hs2 (μ c)) / 2 ≤ (pairLB S N μ (Q f)).re)
    (henergy : (B f (Δ f)).re ≤ C * ∑ c : LBond S, c.ac ^ 6 * hs2 (μ c)) :
    (∑ c : LBond S, c.ac ^ 6 * hs2 (μ c)) / (4 * C) ≤ (pairLB S N μ (Q (Gd (Qstar μ)))).re := by
  let x := Qstar μ
  let g := Gd x
  let m := ∑ c : LBond S, c.ac ^ 6 * hs2 (μ c)
  have hg : P g = g := P_cinv (T := Δ) (piF1_idem hG d.ΩD) x
  have hΔg : P (Δ g) = P x := P_T_cinv (piF1_idem hG d.ΩD) hKG x
  have hright (v : Form1 N (SequenceAverages.N0 S)) (hv : P v = v) : B v (Δ g) = B x v := by
    calc
      B v (Δ g) = B (P v) (Δ g) := by rw [hv]
      _ = B v (P (Δ g)) := piF1_symm hG d.ΩD _ _ _
      _ = B v (P x) := by rw [hΔg]
      _ = B (P v) x := (piF1_symm hG d.ΩD _ _ _).symm
      _ = B x v := by rw [hv, pairForm1_symm]
  have hleft : B g (Δ f) = B x f := by
    rw [pairForm1_symm _ g, DAD_symm S hG d hK0 hKM f g hf hg]
    exact hright f hf
  have htranspose (v : Form1 N (SequenceAverages.N0 S)) : B x v = pairLB S N μ (Q v) :=
    QseqStar_spec S d.inN d.log d.U μ v
  let t : ℝ := 1 / (2 * C)
  have ht : 0 < t := by positivity
  have hp := hpos ((t : ℂ) • f - g) (by rw [map_sub, map_smul, hf, hg]) fun i z => by
    change (t : ℂ) • f i z - g i z ∈ G.lie
    rw [sub_eq_add_neg]
    exact hG.add_mem _ (G.smul_mem_lie (hfReal i z) t) _ (G.neg_mem_lie (hgReal i z))
  have hquadratic :
      (B ((t : ℂ) • f - g) (Δ ((t : ℂ) • f - g))).re =
        t ^ 2 * (B f (Δ f)).re - 2 * t * (B x f).re + (B x g).re := by
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      hleft, hright f hf, hright g hg, Complex.sub_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [hquadratic, htranspose f, htranspose g] at hp
  change m / (4 * C) ≤ _
  have h₁ : t ^ 2 * (B f (Δ f)).re ≤ t ^ 2 * (C * m) :=
    mul_le_mul_of_nonneg_left henergy (sq_nonneg t)
  have h₂ : 2 * t * (m / 2) ≤ 2 * t * (pairLB S N μ (Q f)).re :=
    mul_le_mul_of_nonneg_left hpair (by positivity)
  have h₃ : t ^ 2 * (C * m) = m / (4 * C) := by dsimp [t]; field_simp; ring
  have h₄ : 2 * t * (m / 2) = 2 * (m / (4 * C)) := by dsimp [t]; field_simp; ring
  linarith

/-- The concrete scalar projection in the Dirichlet energy is idempotent. -/
theorem dirichlet_projection_idem (hKM : UnitMD S hG d)
    (v : Form0 N (SequenceAverages.N0 S)) :
    let R := RsD S hG d.inN d.log d.U d.aa d.ΩD
    R (R v) = R v := by
  exact Rop_idem (piF0_idem hG d.ΩD) (P_cinv (piF0_idem hG d.ΩD))
    (cinv_P (piF0_idem hG d.ΩD)) (piB_idem S hG d.ΩD) hKM v

omit [NeZero N] in
private theorem pair0_self_nonneg (v : Form0 N (SequenceAverages.N0 S))
    (hv : ∀ z, (v z).conjTranspose = v z) : 0 ≤ (pairForm0 (aC S) v v).re := by
  simp only [pairForm0, wpair_apply, Complex.re_sum]
  refine Finset.sum_nonneg fun z _ => ?_
  rw [← Complex.ofReal_pow, Complex.re_ofReal_mul]
  exact mul_nonneg (by positivity) (by simpa only [hs2, hv z] using hs2_nonneg (v z))

/-- On real scalar fields the compressed Dirichlet projection can only decrease the
divergence contribution to the energy. -/
theorem dirichlet_projection_bounds (hK0 : UnitG' S hG d) (hKM : UnitMD S hG d)
    (v : Form0 N (SequenceAverages.N0 S))
    (hv : ∀ z, (v z).conjTranspose = v z)
    (hRv : ∀ z, (RsD S hG d.inN d.log d.U d.aa d.ΩD v z).conjTranspose =
      RsD S hG d.inN d.log d.U d.aa d.ΩD v z) :
    let R := RsD S hG d.inN d.log d.U d.aa d.ΩD
    0 ≤ (pairForm0 (aC S) v (R v)).re ∧
      (pairForm0 (aC S) v (R v)).re ≤ (pairForm0 (aC S) v v).re := by
  let R := RsD S hG d.inN d.log d.U d.aa d.ΩD
  let B₀ := pairForm0 (N := N) (n := SequenceAverages.N0 S) (aC S)
  have hR : R (R v) = R v := dirichlet_projection_idem S hG d hKM v
  have hsame : B₀ (R v) (R v) = B₀ v (R v) := by
    have h := RsD_symm S hG d hK0 hKM v (R v)
    change B₀ (R v) (R v) = B₀ v (R (R v)) at h
    rwa [hR] at h
  have horth : B₀ (v - R v) (v - R v) = B₀ v v - B₀ v (R v) := by
    have hcross : B₀ (R v) v = B₀ v (R v) := pairForm0_symm (aC S) _ _
    simp only [map_sub, LinearMap.sub_apply, hsame, hcross]
    abel
  have hdiff : ∀ z, ((v - R v) z).conjTranspose = (v - R v) z := fun z => by
    have hrz : (R v z).conjTranspose = R v z := hRv z
    simp only [Pi.sub_apply, Matrix.conjTranspose_sub, hv z, hrz]
  have hdiffPos := pair0_self_nonneg S (v - R v) hdiff
  change 0 ≤ (B₀ (v - R v) (v - R v)).re at hdiffPos
  rw [horth, Complex.sub_re] at hdiffPos
  exact ⟨hsame ▸ pair0_self_nonneg S (R v) hRv, sub_nonneg.mp hdiffPos⟩

/-- The three terms of the compressed Dirichlet energy in the manuscript's pairings. -/
theorem lattice_energy_decomposition (f : Form1 N (SequenceAverages.N0 S)) :
    B f (Δ f) =
      B (hessLin (aC S) hG (aC_ne S) d.U f) f +
      pairForm0 (aC S)
        (RsD S hG d.inN d.log d.U d.aa d.ΩD (Ds1L (aC S) d.U f))
        (Ds1L (aC S) d.U f) +
      (d.aa : ℂ) * ∑ c : LBond S, ((c.ac : ℝ) : ℂ) ^ 2 * ntr (Q f c * Q f c) := by
  rw [pairForm1_symm (aC S) f]
  simp only [DeltaAD, LinearMap.add_apply, LinearMap.comp_apply, map_add]
  rw [D0L_transpose, constraintOp_form]

end BlockFormDirichlet
end CoreLean

