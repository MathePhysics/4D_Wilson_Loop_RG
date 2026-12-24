module

public import CoreLean.PropagatorsCorPhysicalAssembly
public import CoreLean.RetainedWalkCubeLocal
public import CoreLean.WalkDirichletScalarComparison
public import CoreLean.WalkBBSingle

@[expose] public section

/-! The given and clipped scalar propagators at a walk cube. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom WalkBridge SmallFieldBlocks SFBounds BlockCalc
  SequenceOperators CompressedInverse
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Form" => Fine → Mat
local notation "Op" => Module.End ℂ Form
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
local notation "spacing[" p "]" => (SequenceAverages.a0 S * aB S p)
set_option quotPrecheck false in
local notation "blk[" p "]" => Blk S.toDomSeq (S.toDomSeq.sc (p : Bp S).1) p.1

/-- The coefficient (K_{mathrm d}) in the domain-difference lemma. -/
def retainedDomainDifferenceCoefficient (L δ cSum Bsf Cn : ℝ) : ℝ :=
  let B := 96 * Bsf
  let B' := 2304 * Cn * Bsf
  let Ka := 32 * Real.exp (5 * δ) * cSum * B * Bsf
  let Ka' := 32 * Real.exp (5 * δ) * cSum * B' * Bsf
  let Kc := 32 * L^3 * Real.exp (3 * δ) * cSum * B * Bsf
  Ka + Ka' + Kc + L^2 * cSum * B * (Ka + B + Real.exp (4 * δ) * Bsf) +
    32 * cSum^2 * L^6 * Real.exp (3 * δ) * B * Bsf^2

/-- The global block bounds on Lie-algebra-valued sources in clause (i). -/
def RetainedDomainDifferenceGlobalBounds (G : GaugeGroup N)
    (U : Config N (SequenceAverages.N0 S)) (F : Op) (δ Bsf Cn : ℝ) : Prop :=
  ∀ f : Form, (∀ x, f x ∈ G.lieC) → ∀ y : Bp S,
    let w := ∑ p : Bp S, Real.exp (-(δ / 2 * dB S y p)) * nrmB S f p
    nrmB S (F f) y ≤ (96 * Bsf) * spacing[y]^2 * w ∧
    ∀ b μ, nrmB S (physicalScalarDifference S U b μ (F f)) y ≤
      (2304 * Cn * Bsf) * spacing[y] * w ∧
      nrmB S (F (physicalScalarDifference S U b μ f)) y ≤ (2304 * Cn * Bsf) * spacing[y] * w

/-- The physical resolvent identity and the vanishing defect in clause (ii). -/
def RetainedDomainDifferenceIdentity {G : GaugeGroup N} (hG : G.LieInput)
    (C : Set Fine) (F Fl Z : Op) (j : ℕ) (c : Tor (ellT S.L S.mT)) : Prop :=
  (∀ f : Form, piF0 hG C f = f → F f - Fl f = -F (Z (Fl f))) ∧
  ∀ (w : Form) (x : Fine), x ∈ tcube S j c 2 → Z w x = 0

/-- The four local-to-global comparisons in clause (iii). -/
def RetainedDomainDifferenceEstimates (G : GaugeGroup N)
    (U : Config N (SequenceAverages.N0 S)) (F Fl : Op)
    (j : ℕ) (c : Tor (ellT S.L S.mT)) (δ Kd : ℝ) : Prop :=
  ∀ (y p : Bp S), y.1 ∈ tcube S j c 3 → p.1 ∈ tcube S j c 1 →
  ∀ x ∈ blk[y], ∀ g : Form, (∀ z, g z ∈ G.lieC) →
    (∀ z ∉ blk[p], g z = 0) →
    let w := Kd * Real.exp (-(δ / 4 * ((S.L : ℝ)^S.mM / (S.L : ℝ)^3))) *
      Real.exp (-(δ / 8 * dB S y p)) * ‖g‖
    ‖F g x - Fl g x‖ ≤ spacing[y]^2 * w ∧
    (∀ b μ, ‖physicalScalarDifference S U b μ (F g - Fl g) x‖ ≤ spacing[y] * w) ∧
    (∀ b μ, ‖F (physicalScalarDifference S U b μ g) x -
      Fl (physicalScalarDifference S U b μ g) x‖ ≤ spacing[y] * w) ∧
    ‖F (F g) x - Fl (Fl g) x‖ ≤ spacing[y]^4 * w

/-- The three clauses at one walk cube with the same original and
clipped operators in the resolvent and kernel estimates. -/
def RetainedDomainDifferenceClaims {G : GaugeGroup N} (hG : G.LieInput)
    (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
    {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
    {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
    (U : Config N (SequenceAverages.N0 S)) (δ Bsf Cn : ℝ) : Prop :=
  let D := S.ef ⁻¹' ΩD
  let F := Gp S hG (fun _ => True) logM U 1 D
  RetainedDomainDifferenceGlobalBounds G U F δ Bsf Cn ∧
  ∀ (q : (toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q),
    let hqt := inD_of_inDdir S hM hR hD hq
    let T := cubeT hM hR hqt hme heM
    let C := scalarCubeDir (S := S) hM hR hme heM hD q
    let Fq := Gp T hG (fun _ => True) logM U 1 C
    let Z := blockScalarDefect hM hR hme heM hD hG U q hq
    let c := cubeC hM hR (q := q)
    let Kd := retainedDomainDifferenceCoefficient S.L δ (projectionSummationConstant S δ) Bsf Cn
    RetainedDomainDifferenceIdentity hG C F Fq Z q.1 c ∧
    RetainedDomainDifferenceEstimates G U F Fq q.1 c δ Kd

/-- Summing single-block estimates gives the full block bound on
Lie-algebra-valued sources. -/
theorem retained_domain_difference_sum_kernel {G : GaugeGroup N} (F : Op)
    (δ : ℝ) (K : Bp S → ℝ) (hK : ∀ y, 0 ≤ K y)
    (hSingle : ∀ (y p : Bp S) (g : Form), (∀ z, g z ∈ G.lieC) →
      (∀ z ∉ blk[p], g z = 0) →
      ∀ m : ℝ, 0 ≤ m → (∀ z, ‖g z‖ ≤ m) → ∀ x ∈ blk[y],
        ‖F g x‖ ≤ K y * (Real.exp (-(δ / 2 * dB S y p)) * m))
    (f : Form) (hf : ∀ z, f z ∈ G.lieC) (y : Bp S) :
    nrmB S (F f) y ≤ K y * ∑ p : Bp S, Real.exp (-(δ / 2 * dB S y p)) * nrmB S f p := by
  classical
  let g (p : Bp S) := blkPart S.toDomSeq p.1 f
  have hval (p : Bp S) (z : Fine) : ‖g p z‖ ≤ nrmB S f p :=
    (norm_blkPart_le S p f z).trans (blkPart_nrmB_le S p f)
  have hlie (p : Bp S) (z : Fine) : g p z ∈ G.lieC := by
    unfold g blkPart
    split_ifs
    · exact hf z
    · exact GaugeGroup.lie_subset_lieC G.zero_mem_lie
  have hsum : ∑ p : Bp S, g p = f := sum_blkPart_Bp S f
  conv_lhs => rw [← hsum, map_sum]
  refine (nrmB_sum_le _ _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ => nrmB_le_of
    (mul_nonneg (hK y) (mul_nonneg (Real.exp_pos _).le (nrmB_nonneg f p))) ?_
  exact hSingle y p (g p) (hlie p) (blkPart_supp S.toDomSeq p.2 f)
    (nrmB S f p) (nrmB_nonneg f p) (hval p)

set_option maxHeartbeats 2500000 in
/-- The exact original-propagator bounds follow by summing the walks on
single source blocks and then decomposing a general source into blocks. -/
theorem retained_domain_difference_global_bounds {G : GaugeGroup N} (hG : G.LieInput)
    (U : Config N (SequenceAverages.N0 S))
    (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ}
    (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM) (hM₃ : 3 ≤ S.mM)
    {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
    {δ Bsf Cn Cw : ℝ} (hB : 0 ≤ Bsf) (hCn : 0 ≤ Cn) (hCw : 0 ≤ Cw)
    (hSeries : RetainedWalkSeriesClaims S.L S hG hM hR hme heM hD U δ Bsf Cw)
    (hPoint : ScalarWalkPlainPointwiseClaims hM hR hme heM hD U Cw Bsf (24 * Cn * Bsf) (δ / 2))
    (hU : ∀ μ x, U μ x ∈ G.complexified)
    (hW : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y,
      Wf S U y x ∈ G.complexified) :
    RetainedDomainDifferenceGlobalBounds G U
      (Gp S hG (fun _ => True) logM U 1 (S.ef ⁻¹' ΩD)) δ Bsf Cn := by
  let F := Gp S hG (fun _ => True) logM U 1 (S.ef ⁻¹' ΩD)
  let D := physicalScalarDifference S U
  let K (y : Bp S) := (96 * Bsf) * spacing[y]^2
  let K' (y : Bp S) := (2304 * Cn * Bsf) * spacing[y]
  have hSpacing (y : Bp S) : 0 ≤ spacing[y] :=
    mul_nonneg (SequenceAverages.a0_pos S).le (aB_pos S y).le
  have hK (y : Bp S) : 0 ≤ K y := by dsimp only [K]; positivity
  have hK' (y : Bp S) : 0 ≤ K' y := mul_nonneg (by positivity) (hSpacing y)
  have hP := retained_scalar_propagator_pointwise hG U hM hR hme heM hM₃ hD
    hCw hB (show 0 ≤ 24 * Cn * Bsf by positivity) hSeries hPoint hU hW
  intro f hf y
  refine ⟨retained_domain_difference_sum_kernel F δ K hK ?_ f hf y, ?_⟩
  · intro y p g hg hgs m hm hgm x hx
    exact (hP y p g hg hm hgs hgm hx).1
  · intro b μ
    refine ⟨retained_domain_difference_sum_kernel (D b μ * F) δ K' hK' ?_ f hf y,
      retained_domain_difference_sum_kernel (F * D b μ) δ K' hK' ?_ f hf y⟩
    · intro y p g hg hgs m hm hgm x hx
      have h := (hP y p g hg hm hgs hgm hx).2.1 b μ
      simpa only [mul_apply_eq_comp, F, D, K',
        show (96 : ℝ) * (24 * Cn * Bsf) = 2304 * Cn * Bsf by ring] using h
    · intro y p g hg hgs m hm hgm x hx
      have h := (hP y p g hg hm hgs hgm hx).2.2.1 b μ
      simpa only [mul_apply_eq_comp, F, D, K',
        show (96 : ℝ) * (24 * Cn * Bsf) = 2304 * Cn * Bsf by ring] using h

set_option maxHeartbeats 2000000 in
/-- The resolvent identity uses the same clipped inverse, and the defect
vanishes on the full second enlargement. -/
theorem retained_domain_difference_identity {G : GaugeGroup N} (hG : G.LieInput)
    (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
    {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
    {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
    (U : Config N (SequenceAverages.N0 S))
    (q : (toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q) :
    let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
    let D := S.ef ⁻¹' ΩD
    let C := scalarCubeDir (S := S) hM hR hme heM hD q
    let F : Op := Gp S hG (fun _ => True) logM U 1 D
    let Fq : Op := Gp T hG (fun _ => True) logM U 1 C
    let Z := blockScalarDefect hM hR hme heM hD hG U q hq
    IsUnit (ckern (piF0 hG D) (DeltaP S (fun _ => True) logM U 1)) →
    IsUnit (ckern (piF0 hG C) (DeltaP T (fun _ => True) logM U 1)) →
    RetainedDomainDifferenceIdentity hG C F Fq Z q.1 (cubeC hM hR (q := q)) := by
  intro T D C F Fq Z hGlobal hLocal
  constructor
  · intro f hf
    have h := LinearMap.congr_fun
      (block_green_clip_difference hM hR hme heM hD hG U q hq hGlobal hLocal) f
    change F (piF0 hG C f) - Fq f = -F (Z (Fq f)) at h
    simpa only [hf] using h
  · intro w x hx
    refine block_scalar_defect_vanish_near hM hR hme heM hD hG U q hq w x ?_
    change dist (S.ef x) (cubeC hM hR (q := q)) ≤ ((2 : ℝ) + 1) * sM S q.1 at hx
    convert hx using 1
    norm_num

end

end CoreLean.WalkLocal
