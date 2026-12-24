module

public import CoreLean.SBW54

@[expose] public section

/-! # `lem:scalar-block-inverse-walks`: the family of `R_C` is an expansion of `R_CE`

BALABAN_CORE.tex, proof of `lem:scalar-block-inverse-walks`, "the identity" (l. 9939–9942) and "the family of `R_C`"
(l. 9944): `R_C = -Σ_□((1 - χ_□)Q'G'G'𝒬_□ - χ_□Q'G'G'𝒵_□ - χ_□Q'G'𝒵'_□ + ℰ_□)`. In the formalisation `R_C` is `RE`
(`first_remainder_block_dirichlet`: `R = -Σ_□ RCterm'(X, Y_□, X_□, χ_□, h_□, C_□)`), and `rc_term_eq` gives the summand of a
cube of `𝒟` at a configuration whose links and transports lie in `G^c`, with `Δ'_𝖺(𝐔)` and the local operator of the cube
invertible. `rcTerm_eq`: the term `rcTerm` of `rc_family`, formed with `𝒜 = Q'G_a`, `𝒢 = G_a` and the operators of the
cube, is minus that summand: the restrictions to the blocks of the points of `𝐁` outside and in the support of `χ_□` are
`1 - χ_□` and `χ_□` on the values of `Q'` (`optR_chi0`, `optR_chi1`, `Qd_vanish`), and `𝒬_□` does not see the restriction to
the points with `h_□ ≠ 0` (`Q1op_rest`). The cubes outside `𝒟` contribute `0` to `R` (`h_□ = 0`, `hWDir_eq_zero`), so
`RE = Σ_{□ ∈ 𝒟} rcTerm` (`RE_eq_sum`).
* `rcTerm_eq`, `RCterm_off`, `RE_eq_sum`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SequenceOperators SmallFieldBlocks
  SmallFieldDecay SFBounds CompressedInverse WalkIdentities
open scoped Classical

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable (hD : GridDirichlet S hM hR (Set.univ : Set (Tor (ellT S.L S.mT))))

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Op" => Module.End ℂ (Fine → Mat)
local notation "DD" => S.ef ⁻¹' (Set.univ : Set (Tor (ellT S.L S.mT)))

omit [NeZero N] in
lemma neg_sum_mul_apply {ι : Type*} [Fintype ι] (A : ι → Op) (E : Op) (f : Fine → Mat) :
    ((-∑ i, A i) * E) f = -∑ i, (A i * E) f := by
  simp [Finset.sum_mul, LinearMap.sum_apply]

/-- A sum over a finite type whose terms vanish off `p` is the sum over the subtype `p`. -/
lemma sum_subtype_off {ι V : Type*} [Fintype ι] [AddCommMonoid V] (p : ι → Prop) [DecidablePred p] (F : ι → V)
    (hF : ∀ i, ¬ p i → F i = 0) : ∑ i, F i = ∑ i : {i // p i}, F i.1 := by
  rw [← Finset.sum_filter_of_ne (s := Finset.univ) (p := p) fun i _ hne => by
    by_contra h
    exact hne (hF i h)]
  exact Finset.sum_subtype _ (fun i => by simp) _

/-- The summand of `R` of one cube (`first_remainder_block_dirichlet`). -/
def rcSummand (q : Cube S hM hR) (U : Config N (SequenceAverages.N0 S)) : Op :=
  RCterm' (blockSiteOp hG S DD U) (blockDirichletMixed hM hR hme heM hD hG U q)
    (blockDirichletLocalOp hM hR hme heM hD hG U q) (chiq hM hR q) (hCDir S hM hR hD q)
    (blockDirichletLocalInv hM hR hme heM hD hG U q)

include hme heM in
/-- The term of `rc_family` of a cube of `𝒟`, formed with `𝒜 = Q'G_a`, `𝒢 = G_a` and the operators of the cube. -/
def rcTermAt {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (U : Config N (SequenceAverages.N0 S)) :
    (Fine → Mat) →L[ℂ] (Fine → Mat) :=
  rcTerm hD q (LinearMap.toContinuousLinearMap (Qd S U * Gaop U))
    (LinearMap.toContinuousLinearMap (Gaop U))
    (LinearMap.toContinuousLinearMap (Q1op hG hM hR hme heM hD q U))
    (LinearMap.toContinuousLinearMap (Zop hM hR hme heM (inD_of_inDdir S hM hR hD hq) U *
      Gqaop hM hR hme heM (inD_of_inDdir S hM hR hD hq) U * Q1op hG hM hR hme heM hD q U))
    (LinearMap.toContinuousLinearMap (Zop hM hR hme heM (inD_of_inDdir S hM hR hD hq) U *
      Gqaop hM hR hme heM (inD_of_inDdir S hM hR hD hq) U * Gqaop hM hR hme heM (inD_of_inDdir S hM hR hD hq) U *
        Q1op hG hM hR hme heM hD q U))
    (LinearMap.toContinuousLinearMap (Ecomm hG hM hR hme heM hD q U))

include hme heM in
/-- **The term of `rc_family` of a cube of `𝒟` is minus the summand of `R_CE`.** -/
theorem rcTerm_eq {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (U : Config N (SequenceAverages.N0 S)) (hUc : ∀ μ x, U μ x ∈ G.complexified)
    (hWS : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y, Wf S U y x ∈ G.complexified)
    (hWT : let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      ∀ y ∈ detB T.toDomSeq, ∀ x ∈ Blk T.toDomSeq ((T.toDomSeq).sc y) y, Wf T U y x ∈ G.complexified)
    (hΔ : IsUnit (DeltaC S U))
    (hKT : IsUnit (CompressedInverse.ckern (piD (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM))
      (DeltaS (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq U
        (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) U)))) (f : Fine → Mat) :
    rcTermAt hG hme heM hD hq U f = -((rcSummand hG hme heM hD q U * blockSiteCorner hG S DD : Op) f) := by
  unfold rcTermAt rcSummand
  have hrc := rc_term_eq hG hM hR hme heM hD hq U hUc hWS hWT hΔ hKT
  simp only at hrc
  rw [hrc]
  have hv : ∀ g, ∀ x, x ∉ detB S.toDomSeq → (Qd S U * Gaop U : Op) g x = 0 := fun g x hx =>
    Qd_vanish U _ hx
  have h1 : optR S N (Yout q) ((Qd S U * Gaop U * Gaop U * Q1op hG hM hR hme heM hD q U : Op)
      (restCLM S N (⋃ y ∈ {y : Bp S | hWDir S hM hR hD q y.1 ≠ 0}, (blockOf y : Set Fine)) f)) =
      ((1 - chiq hM hR q) * (Qd S U * Gaop U) * Gaop U * Q1op hG hM hR hme heM hD q U : Op) f := by
    rw [show (Qd S U * Gaop U * Gaop U * Q1op hG hM hR hme heM hD q U : Op)
        (restCLM S N (⋃ y ∈ {y : Bp S | hWDir S hM hR hD q y.1 ≠ 0}, (blockOf y : Set Fine)) f) =
        (Qd S U * Gaop U : Op) (Gaop U (Q1op hG hM hR hme heM hD q U f)) by
      simp only [Module.End.mul_apply]
      rw [Q1op_rest hG hme heM hD q U f]]
    rw [optR_chi0 q (hv _)]
    simp only [Module.End.mul_apply, LinearMap.sub_apply, Module.End.one_apply]
  simp only [rcTerm, prod3op, prod2op, ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.neg_apply, ContinuousLinearMap.coe_comp', Function.comp_apply,
    LinearMap.coe_toContinuousLinearMap']
  have h1' : (optR S N (Yout q)) ((Qd S U * Gaop U : Op) ((Gaop U) ((Q1op hG hM hR hme heM hD q U)
      ((optR S N (Yh hD q)) f)))) =
      ((1 - chiq hM hR q) * (Qd S U * Gaop U) * Gaop U * Q1op hG hM hR hme heM hD q U : Op) f := h1
  have h2 : (optR S N (Yin q)) ((Qd S U * Gaop U : Op) ((Gaop U)
      ((Zop hM hR hme heM (inD_of_inDdir S hM hR hD hq) U * Gqaop hM hR hme heM (inD_of_inDdir S hM hR hD hq) U *
        Q1op hG hM hR hme heM hD q U : Op) ((optR S N none) f)))) =
      (chiq hM hR q * (Qd S U * Gaop U) * Gaop U *
        (Zop hM hR hme heM (inD_of_inDdir S hM hR hD hq) U * Gqaop hM hR hme heM (inD_of_inDdir S hM hR hD hq) U *
          Q1op hG hM hR hme heM hD q U) : Op) f := by
    rw [show (optR S N none) f = f from rfl, optR_chi1 q (hv _)]
    rfl
  have h3 : (optR S N (Yin q)) ((Qd S U * Gaop U : Op)
      ((Zop hM hR hme heM (inD_of_inDdir S hM hR hD hq) U * Gqaop hM hR hme heM (inD_of_inDdir S hM hR hD hq) U *
        Gqaop hM hR hme heM (inD_of_inDdir S hM hR hD hq) U * Q1op hG hM hR hme heM hD q U : Op)
        ((optR S N none) f))) =
      (chiq hM hR q * (Qd S U * Gaop U) *
        (Zop hM hR hme heM (inD_of_inDdir S hM hR hD hq) U * Gqaop hM hR hme heM (inD_of_inDdir S hM hR hD hq) U *
          Gqaop hM hR hme heM (inD_of_inDdir S hM hR hD hq) U * Q1op hG hM hR hme heM hD q U) : Op) f := by
    rw [show (optR S N none) f = f from rfl, optR_chi1 q (hv _)]
    rfl
  rw [h1', h2, h3]
  simp only [LinearMap.sub_apply, LinearMap.add_apply]
  abel

include hme heM in
/-- **The cubes outside `𝒟` contribute `0` to `R`**: there `h_□ = 0`. -/
lemma RCterm_off {q : Cube S hM hR} (hq : ¬ (toDomainsDirichlet S hM hR hD).InD q)
    (U : Config N (SequenceAverages.N0 S)) : rcSummand hG hme heM hD q U = 0 := by
  have hh : hCDir S hM hR hD q = (0 : Op) := LinearMap.ext fun g => funext fun x => by
    show ((hWDir S hM hR hD q x : ℝ) : ℂ) • g x = 0
    rw [hWDir_eq_zero hD hq x]
    simp
  unfold rcSummand RCterm'
  rw [hh, mul_zero]

include hme heM in
/-- **`R_CE` is the sum over the cubes of `𝒟` of the terms of `rc_family`**, at a configuration where `rc_term_eq` holds
for every cube of `𝒟`. -/
theorem RE_eq_sum (U : Config N (SequenceAverages.N0 S)) (hUc : ∀ μ x, U μ x ∈ G.complexified)
    (hWS : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y, Wf S U y x ∈ G.complexified)
    (hWT : ∀ (q : Cube S hM hR) (hq : (toDomainsDirichlet S hM hR hD).InD q),
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      ∀ y ∈ detB T.toDomSeq, ∀ x ∈ Blk T.toDomSeq ((T.toDomSeq).sc y) y, Wf T U y x ∈ G.complexified)
    (hΔ : IsUnit (DeltaC S U))
    (hKT : ∀ (q : Cube S hM hR) (hq : (toDomainsDirichlet S hM hR hD).InD q),
      IsUnit (CompressedInverse.ckern (piD (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM))
        (DeltaS (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq U
          (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) U)))) :
    LinearMap.toContinuousLinearMap ((-∑ q, rcSummand hG hme heM hD q U) * blockSiteCorner hG S DD) =
      ∑ q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q}, rcTermAt hG hme heM hD q.2 U := by
  ext1 f
  have hRt : ∀ q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q},
      rcTermAt hG hme heM hD q.2 U f = -((rcSummand hG hme heM hD q.1 U * blockSiteCorner hG S DD : Op) f) :=
    fun q => rcTerm_eq hG hme heM hD q.2 U hUc hWS (hWT q.1 q.2) hΔ (hKT q.1 q.2) f
  have hoff : ∀ q : Cube S hM hR, ¬ (toDomainsDirichlet S hM hR hD).InD q →
      (rcSummand hG hme heM hD q U * blockSiteCorner hG S DD : Op) f = 0 := fun q hq => by
    rw [RCterm_off hG hme heM hD hq U, zero_mul, LinearMap.zero_apply]
  calc LinearMap.toContinuousLinearMap ((-∑ q, rcSummand hG hme heM hD q U) * blockSiteCorner hG S DD) f
      = -∑ q, (rcSummand hG hme heM hD q U * blockSiteCorner hG S DD : Op) f := by
        rw [LinearMap.coe_toContinuousLinearMap', neg_sum_mul_apply]
    _ = -∑ q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q},
          (rcSummand hG hme heM hD q.1 U * blockSiteCorner hG S DD : Op) f := by
        rw [sum_subtype_off (fun q : Cube S hM hR => (toDomainsDirichlet S hM hR hD).InD q)
          (fun q => (rcSummand hG hme heM hD q U * blockSiteCorner hG S DD : Op) f) hoff]
    _ = ∑ q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q}, rcTermAt hG hme heM hD q.2 U f := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun q _ => (hRt q).symm
    _ = (∑ q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q}, rcTermAt hG hme heM hD q.2 U) f :=
        (ContinuousLinearMap.sum_apply _ _ _).symm

end WalkFamilies
end CoreLean

end
