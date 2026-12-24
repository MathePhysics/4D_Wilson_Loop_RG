module

public import CoreLean.WalkScalarDirichletL2Walk
public import CoreLean.WalkScalarDirichletTranspose

@[expose] public section

/-! Source-only Hilbert–Schmidt estimates for the reversed scalar walk. -/

namespace CoreLean.WalkLocal

open Lattices WalkBridge PartitionUnity SmallFieldBlocks SmallFieldDecay SFBounds SFBox
  CompressedInverse
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {S : SeqDom}
variable (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Form" => Site (SequenceAverages.N0 S) → Mat
set_option quotPrecheck false in
local notation "Cube" => (WalkBridge.toScales S hM hR).Idx
-- The trace pairing tests one input block of the forward estimate.
/-- The first and pure second source L² estimates of the transposed scalar
walk. The second estimate retains the ratio of endpoint spacings. -/
theorem scalar_dirichlet_walk_transpose_derivatives_L2 (U : Config N (SequenceAverages.N0 S))
    (hM₃ : 3 ≤ S.mM) {α δ C₁ C₂ c b : ℝ} (hδ : 0 < δ) (hC₁ : 0 ≤ C₁)
    (hLip : ∀ a b, |prof a - prof b| ≤ C₁ * |a - b|) (hC₂ : 0 ≤ C₂)
    (hSecond : ∀ x a b, |prof (x + a + b) - prof (x + a) - prof (x + b) + prof x| ≤
      C₂ * (|a| * |b|))
    (hframe : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      let D := scalarCubeDir (S := S) hM hR hme heM hD q
      ∃ F : ClippedScalarFrame T D U α δ, ∀ μ z, z ∈ nearD T D →
        U μ z = (cfgX (truncD T D F.field)).gauge F.gauge μ z)
    (hU : ∀ i x W, hs (Ad (U i x) W) ≤ 2 * hs W)
    (hb : 0 ≤ b) (hbE : scalarWalkInteriorL2Coeff S N δ C₁ C₂ ≤ b)
    (hsum : ∀ x : Bp S, ∑ z : Bp S, Real.exp (-(7 / 8 * δ / 2 * S.dF x.1 z.1)) ≤ c)
    (s : Bool) (κ : Fin 4) (t : Bool) (ν : Fin 4) (q : Cube) (l : List Cube) (y z : Bp S)
    (f : Form) (hf : ∀ x, x ∉ Blk S.toDomSeq (S.toDomSeq.sc z.1) z.1 → f x = 0)
    (Dω : ℝ) (hDω : WalksG.IsLow (ptsB hM hR) (fun (x w : Bp S) => S.dF x.1 w.1) l z y Dω) :
    let a_y := (S.L : ℝ) ^ S.toDomSeq.sc y.1
    let a_z := (S.L : ℝ) ^ S.toDomSeq.sc z.1
    let W := scalarDirichletWalkT hM hR hme heM hD U q l
    nrm2 S (W (Dd s U κ f)) y ≤
      scalarWalkFirstL2Coeff S N δ C₁ * (b * c) ^ l.length * Real.exp (-(δ / 2 * Dω)) * a_y * nrm2 S f z ∧
    nrm2 S (W (Dd s U κ (Dd t U ν f))) y ≤
      (2 * max 0 (KDDF S S N δ C₁ C₂) * (S.L : ℝ) ^ 2 / a_z) *
        (b * c) ^ l.length * Real.exp (-(7 / 8 * δ / 2 * Dω)) * a_y * nrm2 S f z := by
  classical
  intro a_y a_z W
  let Cfirst := scalarWalkFirstL2Coeff S N δ C₁
  let Csecond := 2 * max 0 (KDDF S S N δ C₁ C₂) * (S.L : ℝ) ^ 2 / a_z
  let C₁' := Cfirst * (b * c) ^ l.length * Real.exp (-(δ / 2 * Dω)) * a_y
  let C₂' := Csecond * (b * c) ^ l.length * Real.exp (-(7 / 8 * δ / 2 * Dω)) * a_y
  have hc : 0 ≤ c := (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le).trans (hsum z)
  have hCs : 0 ≤ Csc S N := by unfold Csc; positivity
  have hCf : 0 ≤ Cfirst := by unfold Cfirst scalarWalkFirstL2Coeff; positivity
  have hCs' : 0 ≤ Csecond := by unfold Csecond; positivity
  have hC₁' : 0 ≤ C₁' := by unfold C₁'; positivity
  have hC₂' : 0 ≤ C₂' := by unfold C₂'; positivity
  have hsum' (x : Bp S) : ∑ w : Bp S, Real.exp (-(δ / 2 * S.dF x.1 w.1)) ≤ c := by
    refine (Finset.sum_le_sum fun w _ => Real.exp_le_exp.2 ?_).trans (hsum x)
    exact neg_le_neg (mul_le_mul_of_nonneg_right (by linarith only [hδ]) (S.dF_nonneg _ _))
  let D' (p : Bp S) := if p = y then Dω else 0
  have hD' (p : Bp S) (_ : p ∈ ptsB hM hR (WalksG.lastCube q l)) :
      WalksG.IsLow (ptsB hM hR) (fun (x w : Bp S) => S.dF x.1 w.1) l z p (D' p) := by
    by_cases he : p = y
    · subst p; simpa only [D', if_true] using hDω
    · simp only [D', if_neg he]
      exact WalksG.IsLow_nonpos _ _ (fun _ _ => S.dF_nonneg _ _) l z p le_rfl
  have hsumBlock (v : Form) (hv : ∀ x, x ∉ Blk S.toDomSeq (S.toDomSeq.sc y.1) y.1 → v x = 0)
      (r : ℝ) : ∑ p ∈ ptsB hM hR (WalksG.lastCube q l), Real.exp (-(r * D' p)) * scalarWalkBlockL2 S v p ≤
          Real.exp (-(r * Dω)) * (a_y * nrm2 S v y) := by
    have hv₀ (p : Bp S) (hp : p ≠ y) : scalarWalkBlockL2 S v p = 0 := by
      unfold scalarWalkBlockL2
      rw [nrm2_eq_zero S v p (fun x hx => hv x fun hxy => hp (Subtype.ext
        ((bc_of_mem_blk S.toDomSeq p.2 hx).symm.trans (bc_of_mem_blk S.toDomSeq y.2 hxy)))), mul_zero]
    by_cases hey : y ∈ ptsB hM hR (WalksG.lastCube q l)
    · rw [Finset.sum_eq_single_of_mem y hey (fun p _ hp => by rw [hv₀ p hp, mul_zero])]
      simp only [D', if_true, scalarWalkBlockL2, a_y, le_refl]
    · rw [Finset.sum_eq_zero fun p hp => by rw [hv₀ p (fun he => hey (he ▸ hp)), mul_zero]]
      exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (pow_nonneg (Nat.cast_nonneg S.L) _) (nrm2_nonneg S _ _))
  change nrm2 S (W (Dd s U κ f)) y ≤ C₁' * nrm2 S f z ∧
    nrm2 S (W (Dd s U κ (Dd t U ν f))) y ≤ C₂' * nrm2 S f z
  refine scalar_dirichlet_walk_transpose_signed_source_L2 hM hR hme heM hD U q l y z hC₁' hC₂'
    s κ t ν f hf ?_ ?_
  · intro v hv
    have h := scalar_dirichlet_walk_first_L2 hM hR hme heM hD U hM₃ hδ hC₁ hLip hC₂ hSecond hframe
      hb hbE hsum' (!s) κ q l z v D' hD'
    refine (h.trans (mul_le_mul_of_nonneg_left (hsumBlock v hv (δ / 2)) (by positivity))).trans_eq ?_
    dsimp only [C₁', Cfirst]
    ring
  · intro v hv
    have h := scalar_dirichlet_walk_second_L2 hM hR hme heM hD U hM₃ hδ hC₁ hLip hC₂ hSecond hframe hU
      hb hbE hsum (!t) ν (!s) κ q l z v D' hD'
    refine (h.trans (mul_le_mul_of_nonneg_left (hsumBlock v hv (7 / 8 * δ / 2)) (by positivity))).trans_eq ?_
    change (Csecond * (b * c) ^ l.length) * _ = C₂' * _
    dsimp only [C₂']
    ring

end CoreLean.WalkLocal
