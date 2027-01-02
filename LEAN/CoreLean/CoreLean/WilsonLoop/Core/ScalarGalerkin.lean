module

public import CoreLean.WilsonLoop.Core.FormGalerkin
import CoreLean.SequenceSymmetry
import CoreLean.WilsonLoop.Core.ChangeOfBaseForms
import CoreLean.WilsonLoop.Core.NestedScalarProjection
import CoreLean.WilsonLoop.Core.PullBackPairs
import CoreLean.WilsonLoop.Core.StepOperators
import CoreLean.WilsonLoop.Core.TwoRunMovedRemainder

/-!
# The scalar Galerkin error of two local sequences

## Main definitions

* `scalarGalerkinError` compares the scalar propagators through the cut first average.
* `scalarSourceMap` recovers the source of the defect from the pair `(s₁, ℓ s₀)`.
* `HasScalarGalerkinBound` is the block estimate of this error for all determining blocks of run B.
  `HasRetainedScalarGalerkinBound` restricts it to the blocks inside the Dirichlet domain.
* `HasScalarPropagatorBounds` records the two one-run estimates assumed in the reduction.
* `HasScalarGalerkinEstimates` adds the compressed inverses and mapping properties.

## Main statements

* `piF0_restrictQp_of_trans_mem` and `piF0_firstLift_of_trans_mem` give the mapping
  properties from the one-step transports over the blocks of A's domain.
* `hasRetainedScalarGalerkinBound_iff` is the pointwise form of the estimate on retained blocks.
* `HasScalarGalerkinEstimates.exists_estimates` gives a constant for fixed data.
* `scalarGalerkinError_eq` tests the scalar defect against the transported lift.
* `scalarGalerkin_of_scalarDefect_fullRate` gives the rate `δ₀ / 3` on retained output blocks.
* `scalarGalerkin_of_scalarDefect` gives the version with the one-form rate and thresholds.

## Implementation notes and references

Supplement `def:two-local-sequences`, `lem:two-run-averages`, `prop:scalar-defect`,
`prop:data-operators`(i), [WL] `lem:galerkin`, `lem:shell-reduction`.
The product norm takes the maximum over the directions and the scaled scalar source.
For the full rate, count the two intermediate blocks as a pair. The directed distance
to a pair is the length of the path through its lift block to its source block.
It satisfies the triangle and crossing inequalities needed for the shell reduction.
-/

@[expose] public section

noncomputable section

open scoped Matrix.Norms.L2Operator

namespace CoreLean

open Lattices SequenceAverages SequenceOperators MultiscaleAverages ConcretePairing
  PairConcrete SFBounds SmallFieldBlocks SmallFieldDecay RetainedSmallField WalkLocal
  WilsonLoop CompressedInverse Real

namespace Lattices.SeqDom.IsLocalShift

variable {S : SeqDom} (s : S.IsLocalShift) {N : ℕ} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "logM" => fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ ↦ LogM (W : Mat)
local notation "B" => s.fine
local notation "I" => (detB s.fine.toDomSeq)
local notation "A₀" => Form0 N (SequenceAverages.N0 S)
local notation "B₀" => Form0 N (SequenceAverages.N0 B)
local notation "Src" => Site (SequenceAverages.N0 B) → (Fin 4 → Mat) × Mat

variable (hG : G.LieInput) (U : Config N (SequenceAverages.N0 s.fine))

/-- The cut first average in Supplement `prop:scalar-defect`, as a linear map. -/
def restrictQpLinear : B₀ →ₗ[ℂ] A₀ :=
  piD s.dir ∘ₗ firstQp U

@[simp] theorem restrictQpLinear_apply (v : B₀) :
    s.restrictQpLinear U v = s.restrictQp U v := rfl

/-- The scalar source of Supplement `eq:scalar-defect-sources` in the product norm.
The spacing uses B's index, including index zero on its extra shell. -/
def scalarSource (s₁ : Form1 N (SequenceAverages.N0 B)) (s₀ : B₀) : Src :=
  fun x ↦ (fun μ ↦ s₁ μ x, (sp S.L s.fine.k (s.fine.toDomSeq.sc x) : ℂ) • s₀ x)

/-- The sharp of the source pairing in Supplement `prop:scalar-defect`. Undo the
spacing on the second component and transpose the covariant difference on the first. -/
def scalarSourceMap : (Src) →ₗ[ℂ] B₀ where
  toFun f := Ds1L (aC B) U (fun μ x ↦ (f x).1 μ) +
    fun x ↦ (sp S.L s.fine.k (s.fine.toDomSeq.sc x) : ℂ)⁻¹ • (f x).2
  map_add' f g := by
    change Ds1L _ _ ((fun μ x ↦ (f x).1 μ) + (fun μ x ↦ (g x).1 μ)) + _ = _
    rw [map_add, add_add_add_comm]
    congr 1
    funext x
    exact smul_add _ _ _
  map_smul' c f := by
    change Ds1L _ _ (c • (fun μ x ↦ (f x).1 μ)) + _ = _
    rw [map_smul, RingHom.id_apply, smul_add]
    congr 1
    funext x
    exact smul_comm _ _ _

/-- The two source pairings in Supplement `prop:scalar-defect` as a single scalar pairing. -/
theorem pairForm0_scalarSourceMap (v : B₀) (s₁ : Form1 N (SequenceAverages.N0 B)) (s₀ : B₀) :
    pairForm0 (aC B) v (s.scalarSourceMap U (s.scalarSource s₁ s₀)) =
      pairForm1 (aC B) (D0L (aC B) U v) s₁ + pairForm0 (aC B) v s₀ := by
  have hundo : (fun x ↦ (sp S.L s.fine.k (s.fine.toDomSeq.sc x) : ℂ)⁻¹ •
      (s.scalarSource s₁ s₀ x).2) = s₀ := by
    funext x
    exact inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr (SeqDom.sp_pos S.Lpos _).ne') _
  rw [D0L_transpose, ← map_add]
  exact congrArg (pairForm0 (aC B) v) (congrArg (Ds1L (aC B) U s₁ + ·) hundo)

variable (D : Set (Site (SequenceAverages.N0 s.fine)))

local notation "V" => firstAverage (fun _ ↦ True) logM U
local notation "GA" => Gp S hG (fun _ ↦ True) logM V 1 s.dir
local notation "GB" => Gp B hG (fun _ ↦ True) logM U 1 D
local notation "OA" => DeltaP S (fun _ ↦ True) logM V 1
local notation "OB" => DeltaP B (fun _ ↦ True) logM U 1
local notation "PA" => piF0 hG s.dir
local notation "PB" => piF0 hG D
local notation "P" => s.restrictQp U

/-- The scalar commutator of Supplement `prop:data-operators`(i), at 𝖺 = 1. -/
def scalarGalerkinError : B₀ →ₗ[ℂ] A₀ :=
  s.restrictQpLinear U ∘ₗ GB - GA ∘ₗ s.restrictQpLinear U

@[simp] theorem scalarGalerkinError_apply (g : B₀) :
    s.scalarGalerkinError hG U D g = P (GB g) - GA (P g) := rfl

/-- Supplement `eq:scalar-galerkin-bound` in block-test form. All determining blocks
of B are allowed as inputs, including those of the extra shell. -/
def HasScalarGalerkinBound (β r C : ℝ) : Prop :=
  HasBlockKernelBound (fun y : BD S s.dir ↦ ↑(Blk S.toDomSeq (S.toDomSeq.sc y) y))
    s.fineSites (s.scalarGalerkinError hG U D)
    (fun y w ↦ C * (S.L : ℝ) ^ (-β * S.toDomSeq.sc y) * sp S.L S.k (S.toDomSeq.sc y) ^ 2 *
      exp (-(r / 3 * S.toContSeq.dd (S.ef y) (s.fine.ef w))))

/-- Supplement `eq:scalar-galerkin-bound` with the inputs restricted to run B's retained blocks,
those inside its Dirichlet domain. The comparison of the data operators in
`prop:data-operators`(ii), (iii) uses no other input. -/
def HasRetainedScalarGalerkinBound (β r C : ℝ) : Prop :=
  HasBlockKernelBound (fun y : BD S s.dir ↦ ↑(Blk S.toDomSeq (S.toDomSeq.sc y) y))
    (fun w : BD s.fine D ↦ ↑(Blk s.fine.toDomSeq (s.fine.toDomSeq.sc w) w))
    (s.scalarGalerkinError hG U D)
    (fun y w ↦ C * (S.L : ℝ) ^ (-β * S.toDomSeq.sc y) * sp S.L S.k (S.toDomSeq.sc y) ^ 2 *
      exp (-(r / 3 * S.toContSeq.dd (S.ef y) (s.fine.ef w))))

variable {s hG U D} in
/-- The estimate on all determining blocks of run B contains the one on the retained blocks
(Supplement `eq:scalar-galerkin-bound`). -/
theorem HasScalarGalerkinBound.retained {β r C : ℝ} (h : s.HasScalarGalerkinBound hG U D β r C) :
    s.HasRetainedScalarGalerkinBound hG U D β r C :=
  fun _ w _ hx _ hg _ hM hgM ↦ h (w := ⟨w, BD_sub s.fine D w.2⟩) hx hg hM hgM

/-- The two one-run estimates for Supplement `prop:data-operators`(i): the shell norm of
B's scalar propagator (expected from Core `thm:propagators`(iv), (v)) and the lifted row of A's.
The row uses the exponential majorant of [WL] `eq:lift-tails` with lift rate `δ₀`. -/
structure HasScalarPropagatorBounds (β δ₀ K : ℝ) : Prop where
  /-- Regularity of the fine solution at exponent `β` on B's blocks. -/
  local_bound (w : I) (g : B₀) : Function.support g ⊆ s.fineSites w → ∀ v : I,
    shellNorm B U β (GB g) (s.fine.toDomSeq.sc v) (shellSites B v) ≤
      K * ‖g‖ * s.formSpacing v * exp (-(δ₀ * s.fine.dF v w))
  /-- The lifted coarse row acting on the two components of the source. -/
  lift_bound : HasBlockKernelBound s.sharedSites s.fineSites
    (GA ∘ₗ s.restrictQpLinear U ∘ₗ s.scalarSourceMap U) (fun y w ↦
      K * ∑ v : I, exp (-(δ₀ * s.formDist v w)) *
        ((s.formSpacing y + s.formSpacing y ^ 2 / s.formSpacing w) *
          exp (-(δ₀ * s.formDist y v))))

/-- The one-run hypotheses for Supplement `prop:data-operators`(i). The two estimates of
`HasScalarPropagatorBounds` and invertibility are assumed here (expected from Core
`thm:propagators`(i), (iv), (v)), as are the compression conditions of the lift argument of
`prop:data-operators`(i). -/
structure HasScalarGalerkinEstimates (β δ₀ K : ℝ) : Prop
    extends s.HasScalarPropagatorBounds hG U D β δ₀ K where
  /-- Invertibility on A's compressed scalar fields. -/
  unitA : IsUnit (ckern PA OA)
  /-- Invertibility on B's compressed scalar fields. -/
  unitB : IsUnit (ckern PB OB)
  /-- The cut average preserves the support and Lie conditions. -/
  average (v) : PB v = v → PA (P v) = P v
  /-- The lifted test belongs to B's compressed space. -/
  lift (X) : PB (firstLift U (PA X)) = firstLift U (PA X)

section

variable {s hG U D} {β δ₀ δ K K' C : ℝ}

/-- The estimates persist at smaller decay rates and larger nonnegative constants
in Supplement `prop:data-operators`(i). -/
theorem HasScalarPropagatorBounds.mono (h : s.HasScalarPropagatorBounds hG U D β δ₀ K)
    (hδ : δ ≤ δ₀) (hK : 0 ≤ K) (hKK : K ≤ K') :
    s.HasScalarPropagatorBounds hG U D β δ K' := by
  have hℓ (v) : 0 < s.formSpacing v := SeqDom.sp_pos S.Lpos _
  have hK' := hK.trans hKK
  refine ⟨fun w g hg v ↦ (h.local_bound w g hg v).trans ?_,
    h.lift_bound.mono fun y w ↦ ?_⟩
  · have := hℓ v
    have hd : 0 ≤ s.fine.dF v w := ENNReal.toReal_nonneg
    gcongr
  · have := hℓ y
    have := hℓ w
    refine mul_le_mul hKK (Finset.sum_le_sum fun v _ ↦ ?_)
      (Finset.sum_nonneg fun _ _ ↦ by positivity) hK'
    have := s.isShellDist_form.nonneg v w
    have := s.isShellDist_form.nonneg y v
    gcongr

/-- The hypotheses persist at smaller decay rates and larger nonnegative constants
in Supplement `prop:data-operators`(i). -/
theorem HasScalarGalerkinEstimates.mono (h : s.HasScalarGalerkinEstimates hG U D β δ₀ K)
    (hδ : δ ≤ δ₀) (hK : 0 ≤ K) (hKK : K ≤ K') :
    s.HasScalarGalerkinEstimates hG U D β δ K' :=
  { h with toHasScalarPropagatorBounds := h.toHasScalarPropagatorBounds.mono hδ hK hKK }

/-- For the block tests in Supplement `eq:scalar-galerkin-bound`, a bound on the
support controls the supremum norm. -/
private theorem norm_le_of_supported {X F : Type*} [Fintype X] [SeminormedAddGroup F]
    {f : X → F} {E : Set X} {M : ℝ} (hf : Function.support f ⊆ E)
    (hM : 0 ≤ M) (hb : ∀ x ∈ E, ‖f x‖ ≤ M) : ‖f‖ ≤ M := by
  refine (pi_norm_le_iff_of_nonneg hM).mpr fun x ↦ ?_
  by_cases hx : x ∈ E
  · exact hb x hx
  · rw [Function.notMem_support.mp (mt (@hf x) hx), norm_zero]
    exact hM

/-- On a retained block of run A the cut on the first term of the scalar error can be omitted
(Supplement `prop:data-operators`(i)). -/
theorem scalarGalerkinError_apply_of_mem {y x : Site (SequenceAverages.N0 S)}
    (hy : y ∈ BD S s.dir) (hx : x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y) (g : B₀) :
    s.scalarGalerkinError hG U D g x = firstQp U (GB g) x - GA (P g) x := by
  rw [scalarGalerkinError_apply, Pi.sub_apply]
  exact congrArg (· - GA (P g) x) (Set.indicator_of_mem (((mem_BD S).mp hy).2 x hx) _)

/-- The estimate on retained blocks in terms of the supremum norm of the input
(Supplement `eq:scalar-galerkin-bound`). -/
theorem HasRetainedScalarGalerkinBound.pointwise
    (h : s.HasRetainedScalarGalerkinBound hG U D β δ C)
    (y) (hy : y ∈ BD S s.dir) (w) (hw : w ∈ BD s.fine D)
    (g : B₀) (hg : Function.support g ⊆ ↑(Blk s.fine.toDomSeq (s.fine.toDomSeq.sc w) w))
    (x) (hx : x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y) :
    ‖firstQp U (GB g) x - GA (P g) x‖ ≤
      C * (S.L : ℝ) ^ (-β * S.toDomSeq.sc y) * sp S.L S.k (S.toDomSeq.sc y) ^ 2 *
        exp (-(δ / 3 * S.toContSeq.dd (S.ef y) (s.fine.ef w))) * ‖g‖ := by
  rw [← scalarGalerkinError_apply_of_mem hy hx]
  exact h (y := ⟨y, hy⟩) (w := ⟨w, hw⟩) hx hg (norm_nonneg g) fun z _ ↦ norm_le_pi_norm g z

/-- The estimate on retained blocks is equivalent to its pointwise form
(Supplement `eq:scalar-galerkin-bound`). -/
theorem hasRetainedScalarGalerkinBound_iff [NeZero N] :
    s.HasRetainedScalarGalerkinBound hG U D β δ C ↔
      ∀ y ∈ BD S s.dir, ∀ w ∈ BD s.fine D, ∀ g : B₀,
        Function.support g ⊆ ↑(Blk s.fine.toDomSeq (s.fine.toDomSeq.sc w) w) →
        ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y,
          ‖firstQp U (GB g) x - GA (P g) x‖ ≤
            C * (S.L : ℝ) ^ (-β * S.toDomSeq.sc y) * sp S.L S.k (S.toDomSeq.sc y) ^ 2 *
              exp (-(δ / 3 * S.toContSeq.dd (S.ef y) (s.fine.ef w))) * ‖g‖ := by
  refine ⟨fun h ↦ h.pointwise, fun h y w x hx g hg M hM hgM ↦ ?_⟩
  -- The kernel is nonnegative: test it on the field which is `1` at the point `w`.
  have hw : w.1 ∈ Blk s.fine.toDomSeq (s.fine.toDomSeq.sc w) w := by
    simpa only [bc_of_detB s.fine (BD_sub s.fine D w.2)] using mem_blk_bc s.fine w.1
  have hk := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (h y y.2 w w.2 (Pi.single w.1 1)
    (Pi.support_single_subset.trans (Set.singleton_subset_iff.mpr hw)) x hx))
    (norm_pos_iff.mpr (Pi.single_ne_zero_iff.mpr one_ne_zero))
  rw [scalarGalerkinError_apply_of_mem y.2 hx]
  exact (h y y.2 w w.2 g hg x hx).trans
    (mul_le_mul_of_nonneg_left (norm_le_of_supported hg hM hgM) hk)

/-- Supplement `eq:scalar-galerkin-bound` on retained blocks of both sequences.
On the output block the cut on the first term can be omitted. -/
theorem HasScalarGalerkinBound.pointwise (h : s.HasScalarGalerkinBound hG U D β δ C)
    (y) (hy : y ∈ BD S s.dir) (w) (hw : w ∈ BD s.fine D)
    (g : B₀) (hg : Function.support g ⊆ ↑(Blk s.fine.toDomSeq (s.fine.toDomSeq.sc w) w))
    (x) (hx : x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y) :
    ‖firstQp U (GB g) x - GA (P g) x‖ ≤
      C * (S.L : ℝ) ^ (-β * S.toDomSeq.sc y) * sp S.L S.k (S.toDomSeq.sc y) ^ 2 *
        exp (-(δ / 3 * S.toContSeq.dd (S.ef y) (s.fine.ef w))) * ‖g‖ :=
  h.retained.pointwise y hy w hw g hg x hx

/-- For a fixed operator, bound [WL] `eq:shell-norm` on each fine shell by the
operator norms of the solution and its covariant difference. -/
private theorem exists_shellNorm_le (hU : U.IsGaugeField) (hβ : 0 ≤ β) (T : B₀ →ₗ[ℂ] B₀) :
    ∃ c : I → ℝ, ∀ (g : B₀) (v : I),
      shellNorm B U β (T g) (s.fine.toDomSeq.sc v) (shellSites B v) ≤ c v * ‖g‖ := by
  let dT := D0L (aC B) U ∘ₗ T
  let a := ‖T.toContinuousLinearMap‖
  let b := ‖dT.toContinuousLinearMap‖
  have ha : 0 ≤ a := norm_nonneg _
  have hb : 0 ≤ b := norm_nonneg _
  refine ⟨fun v ↦ (s.formSpacing v)⁻¹ * a + b +
    2 * ((S.L : ℝ) ^ s.fine.toDomSeq.sc v) ^ β * b, fun g v ↦ ?_⟩
  have hℓ : 0 < s.formSpacing v := SeqDom.sp_pos S.Lpos _
  have ht : ‖T g‖ ≤ a * ‖g‖ := T.toContinuousLinearMap.le_opNorm g
  have hd : ‖dT g‖ ≤ b * ‖g‖ := dT.toContinuousLinearMap.le_opNorm g
  rw [shellNorm, add_mul, add_mul, mul_assoc, mul_assoc]
  refine add_le_add ((supOn_le_iff (by positivity)).mpr fun p _ ↦ ?_)
    ((holderNormOn_le_iff (by positivity)).mpr fun μ x z γ _ hne hd₁ hγ ↦ ?_)
  · exact add_le_add (mul_le_mul_of_nonneg_left ((norm_le_pi_norm _ p.2).trans ht)
      (inv_nonneg.mpr hℓ.le)) ((norm_le_pi_norm _ p.2).trans ((norm_le_pi_norm _ p.1).trans hd))
  · have hh := Transports.holderNorm_le_two_mul hU S.Lpos (s.fine.toDomSeq.sc v) hβ (dT g)
    exact ((Transports.le_holderNorm μ hne hd₁ hγ).trans hh).trans
      (mul_le_mul_of_nonneg_left hd (by positivity))

/-- A field with values in `𝔤^c` on a domain and zero outside is fixed by the compression of
Core `def:landau-operators`. -/
private theorem piF0_eq_self {n : ℕ} {E : Set (Site n)} {f : Form0 N n}
    (hf : ∀ x ∈ E, f x ∈ G.lieC) (hs : Function.support f ⊆ E) : piF0 hG E f = f := by
  funext x
  change E.indicator (fun y ↦ piProj hG (f y)) x = f x
  by_cases hx : x ∈ E
  · rw [Set.indicator_of_mem hx, RelativeAverage.piProj_self hG (hf x hx)]
  · rw [Set.indicator_of_notMem hx, Function.notMem_support.mp (mt (@hs x) hx)]

/-- In Supplement `prop:data-operators`(i) the cut average maps B's compressed fields to A's, if
the one-step transports over the blocks of A's domain have values in `G`. -/
theorem piF0_restrictQp_of_trans_mem
    (ht : ∀ y : Site (nn (hS S) S.mT (S.k + 1) 1),
      y.cast (nn_succ_succ (hS S) S.mT S.k 0) ∈ s.dir →
      ∀ p, RelativeAverage.trans U (up (hS S) S.mT (S.k + 1) 0 y) (hS S) p ∈ G.carrier)
    {v : B₀} (hv : PB v = v) : PA (P v) = P v := by
  refine piF0_eq_self (fun x hx ↦ ?_) Set.support_indicator_subset
  rw [show P v x = firstQp U v x from Set.indicator_of_mem hx _]
  exact RelativeAverage.blockAvg_mem_lieC hG (ht x hx) (l := v) fun _ ↦
    hv ▸ QLieC.piF0_mem hG D v _

/-- The lift of a field compressed to A's domain is supported in the blocks of that domain
(Supplement `prop:data-operators`(i)). -/
theorem support_firstLift_subset
    (hgeo : ∀ y : Site (nn (hS S) S.mT (S.k + 1) 1),
      y.cast (nn_succ_succ (hS S) S.mT S.k 0) ∈ s.dir →
      BlockHolonomies.RegB (up (hS S) S.mT (S.k + 1) 0 y) (hS S) ⊆ D) (X : A₀) :
    Function.support (firstLift U (PA X)) ⊆ D := by
  intro x hx
  by_contra hxD
  refine hx ?_
  change (∑ p : Site (nn (hS S) S.mT (S.k + 1) 1) × BlockPaths.Pts (hS S), _) = (0 : Mat)
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  split_ifs with hp
  · have hy : p.1.cast (nn_succ_succ (hS S) S.mT S.k 0) ∉ s.dir := fun hy ↦
      hxD (hgeo _ hy ⟨_, BlockPaths.offP_inM (hS S) p.2, hp.symm⟩)
    have h0 : PA X (p.1.cast (nn_succ_succ (hS S) S.mT S.k 0)) = 0 :=
      Set.indicator_of_notMem hy fun y ↦ piProj hG (X y)
    change Ad _ (PA X (p.1.cast (nn_succ_succ (hS S) S.mT S.k 0))) = 0
    rw [h0, Ad, mul_zero, zero_mul]
  · rfl

/-- In Supplement `prop:data-operators`(i) the lift maps A's compressed fields to B's, if the
one-step transports over the blocks of A's domain have values in `G` and the lifted fields are
supported in B's domain. -/
theorem piF0_firstLift_of_trans_mem
    (ht : ∀ y : Site (nn (hS S) S.mT (S.k + 1) 1),
      y.cast (nn_succ_succ (hS S) S.mT S.k 0) ∈ s.dir →
      ∀ p, RelativeAverage.trans U (up (hS S) S.mT (S.k + 1) 0 y) (hS S) p ∈ G.carrier)
    {X : A₀} (hgeo : Function.support (firstLift U (PA X)) ⊆ D) :
    PB (firstLift U (PA X)) = firstLift U (PA X) := by
  refine piF0_eq_self (fun x _ ↦ ?_) hgeo
  change (∑ p : Site (nn (hS S) S.mT (S.k + 1) 1) × BlockPaths.Pts (hS S), _) ∈
    G.lieCSubmodule hG
  refine (G.lieCSubmodule hG).sum_mem fun p _ ↦ ?_
  split_ifs
  · by_cases hp : p.1.cast (nn_succ_succ (hS S) S.mT S.k 0) ∈ s.dir
    · exact RelativeAverage.Ad_mem_lieC_of_mem G (G.carrier.inv_mem (ht _ hp _))
        (QLieC.piF0_mem hG s.dir X _)
    · have h0 : PA X (p.1.cast (nn_succ_succ (hS S) S.mT S.k 0)) = 0 :=
        Set.indicator_of_notMem hp fun y ↦ piProj hG (X y)
      change Ad _ (PA X (p.1.cast (nn_succ_succ (hS S) S.mT S.k 0))) ∈ _
      rw [h0, Ad, mul_zero, zero_mul]
      exact (G.lieCSubmodule hG).zero_mem
  · exact (G.lieCSubmodule hG).zero_mem

open RelativeAverage in
/-- For fixed data of Supplement `prop:data-operators`(i) on proper domains, assume
unitary links and averaging transports, first-step transports in `G` and support of
the lifted tests in `D`. The constant may depend on the fields and the lattice. -/
theorem HasScalarGalerkinEstimates.exists_estimates [NeZero N] (hβ : 0 ≤ β)
    (hU : U.IsGaugeField) (hV : (V).IsGaugeField)
    (hWV : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y,
      (Wf S V y x : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hWU : ∀ y ∈ detB s.fine.toDomSeq, ∀ x ∈ Blk s.fine.toDomSeq (s.fine.toDomSeq.sc y) y,
      (Wf B U y x : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (ht : ∀ y x, trans U (up (hS S) S.mT (S.k + 1) 0 y) (hS S) x ∈ G.carrier)
    (hgeo : ∀ X : A₀, Function.support (firstLift U (PA X)) ⊆ D)
    (hdir : s.dir ≠ Set.univ) (hD : D ≠ Set.univ) :
    ∃ K, 0 < K ∧ s.HasScalarGalerkinEstimates hG U D β δ₀ K := by
  obtain ⟨c, hc⟩ := exists_shellNorm_le (s := s) hU hβ (GB)
  let T := GA ∘ₗ s.restrictQpLinear U ∘ₗ s.scalarSourceMap U
  let a := ‖T.toContinuousLinearMap‖
  let q (v w : I) := s.formSpacing v * exp (-(δ₀ * s.fine.dF v w))
  let m (y w : I) := ∑ v : I, exp (-(δ₀ * s.formDist v w)) *
    ((s.formSpacing y + s.formSpacing y ^ 2 / s.formSpacing w) * exp (-(δ₀ * s.formDist y v)))
  have hℓ (v) : 0 < s.formSpacing v := SeqDom.sp_pos S.Lpos _
  have hq (v w) : 0 < q v w := by
    have := hℓ v
    positivity
  have hm (y w) : 0 < m y w := by
    have := hℓ y
    have := hℓ w
    exact Finset.sum_pos (fun _ _ ↦ by positivity) ⟨y, Finset.mem_univ _⟩
  -- Both weights are positive, so one constant bounds both ratios on the finite set of pairs.
  obtain ⟨R, hR⟩ := Finite.bddAbove_range fun p : ↥I × ↥I ↦
    max (c p.1 / q p.1 p.2) (a / m p.1 p.2)
  have hK (v w : I) : max (c v / q v w) (a / m v w) ≤ max 1 R :=
    (hR ⟨(v, w), rfl⟩).trans (le_max_right _ _)
  refine ⟨max 1 R, lt_of_lt_of_le one_pos (le_max_left _ _),
    { toHasScalarPropagatorBounds := ⟨?_, ?_⟩
      unitA := BlockFormDirichlet.unitG'_of_ne_univ S hG hdir hV hWV
      unitB := BlockFormDirichlet.unitG'_of_ne_univ B hG hD hU hWU
      average := fun _ ↦ piF0_restrictQp_of_trans_mem fun y _ ↦ ht y
      lift := fun X ↦ piF0_firstLift_of_trans_mem (fun y _ ↦ ht y) (hgeo X) }⟩
  · intro w g _ v
    have h := (div_le_iff₀ (hq v w)).mp (max_le_iff.mp (hK v w)).1
    refine (hc g v).trans ((mul_le_mul_of_nonneg_right h (norm_nonneg g)).trans_eq ?_)
    unfold q
    ring
  · intro y w x _ f hf M hM hfM
    have h := (div_le_iff₀ (hm y w)).mp (max_le_iff.mp (hK y w)).2
    have ht : ‖T f‖ ≤ a * ‖f‖ := T.toContinuousLinearMap.le_opNorm f
    exact ((norm_le_pi_norm _ x).trans ht).trans (mul_le_mul h
      (norm_le_of_supported hf hM hfM) (norm_nonneg _) ((norm_nonneg _).trans h))

end

variable [NeZero N]

/-- The cut transpose of Supplement `lem:two-run-averages`(iii) on compressed tests. -/
theorem pairForm0_restrictQp (X : A₀) (g : B₀) :
    pairForm0 (aC S) (PA X) (P g) = pairForm0 (aC B) (firstLift U (PA X)) g := by
  have hcut (v : A₀) : PA (s.dir.indicator v) = PA v := by
    funext x
    by_cases hx : x ∈ s.dir <;> simp [piF0, hx]
  have he (v : A₀) : pairForm0 (aC S) (PA X) (s.dir.indicator v) =
      pairForm0 (aC S) (PA X) v := by
    rw [SequenceSymmetry.piF0_symm, hcut, ← SequenceSymmetry.piF0_symm]
  have ht := pairForm0_firstLift U (aC B) (PA X) g
  rw [mul_comm (aC B)] at ht
  rw [s.aC_eq_mul_aC_fine] at he ⊢
  exact (he _).trans ht.symm

/-- The coarse scalar identity of [WL] `eq:galerkin-coarse`, assuming the two
compressed inverse and mapping properties of Supplement `prop:data-operators`(i).
Only the pairing on supported tests is needed to identify the source `b`. -/
theorem scalarGalerkinError_eq {β δ₀ K : ℝ} (h : s.HasScalarGalerkinEstimates hG U D β δ₀ K)
    (g b : B₀) (hb : ∀ f : B₀, Function.support f ⊆ D →
      pairForm0 (aC S) (P f) (OA (P (GB g))) - pairForm0 (aC B) f (OB (GB g)) =
        pairForm0 (aC B) f b) :
    s.scalarGalerkinError hG U D g = GA (P b) := by
  have hGB : PB (OB (GB g)) = PB g := P_T_cinv (piF0_idem hG D) h.unitB g
  have hpair : PA (OA (P (GB g)) - P g) = PA (P b) := by
    apply sub_eq_zero.mp
    refine (pairForm0_nondegenerate (a0_pos S)).2 _ fun X ↦ ?_
    rw [map_sub, ← SequenceSymmetry.piF0_symm, ← SequenceSymmetry.piF0_symm,
      map_sub, s.pairForm0_restrictQp, s.pairForm0_restrictQp]
    have hs : Function.support (firstLift U (PA X)) ⊆ D := by
      rw [← h.lift X]
      exact Set.support_indicator_subset
    have hi : P (firstLift U (PA X)) = PA X := by
      exact (congrArg s.dir.indicator (firstQp_firstLift U (PA X))).trans
        (Set.indicator_eq_self.mpr Set.support_indicator_subset)
    have ht : pairForm0 (aC B) (firstLift U (PA X)) (OB (GB g)) =
        pairForm0 (aC B) (firstLift U (PA X)) g := by
      rw [← h.lift X, SequenceSymmetry.piF0_symm, hGB, ← SequenceSymmetry.piF0_symm]
    have he := hb _ hs
    rw [hi, ht] at he
    exact sub_eq_zero.mpr he
  have hGA : GA (OA (PA (P (GB g)))) = PA (P (GB g)) :=
    cinv_T_P (piF0_idem hG s.dir) h.unitA _
  have hg : PB (GB g) = GB g := P_cinv (piF0_idem hG D) g
  rw [h.average _ hg] at hGA
  have hm (v : A₀) : GA (PA v) = GA v := cinv_P (piF0_idem hG s.dir) v
  have he := congrArg GA hpair
  rw [hm, hm, map_sub, hGA] at he
  exact he

/-- The product source estimate of Supplement `eq:scalar-defect-sources` with B's
indices shifted down by one, including shells `-1` and `0`. -/
theorem exists_scalarGalerkin_source {β δ₀ K C : ℝ}
    (h : s.HasScalarGalerkinEstimates hG U D β δ₀ K)
    (hdef : s.HasScalarDefectSources U D 1 β C) (g : B₀) :
    ∃ f : Src, s.scalarGalerkinError hG U D g = GA (P (s.scalarSourceMap U f)) ∧
      ∀ w x, x ∈ s.fineSites w →
        ‖f x‖ ≤ C * shellWeight S.L β (s.formShell w) *
          shellNorm B U β (GB g) (s.fine.toDomSeq.sc w) (shellSites B w) := by
  have hg : PB (GB g) = GB g := P_cinv (piF0_idem hG D) g
  obtain ⟨s₁, s₀, he, hs⟩ := hdef (GB g) (by rw [← hg]; exact Set.support_indicator_subset)
  refine ⟨s.scalarSource s₁ s₀, s.scalarGalerkinError_eq hG U D h g _ ?_, ?_⟩
  · intro v hv
    rw [s.pairForm0_scalarSourceMap, he v hv]
  intro w x hx
  have hsc := (sc_mem_blk _ w.2 hx).1
  have hidx (j : ℕ) : max (((j : ℤ) - 1 : ℤ) : ℝ) 0 = ((j - 1 : ℕ) : ℝ) := by
    cases j <;> simp
  have hℓ := SeqDom.sp_pos (k := s.fine.k) S.Lpos (s.fine.toDomSeq.sc w)
  have hbound := hs w w.2 x hx
  rw [shellWeight, formShell, hidx, scalarSource, Prod.norm_def]
  refine max_le ?_ ?_
  · have hnonneg := (add_nonneg (norm_nonneg _) (mul_nonneg hℓ.le (norm_nonneg _))).trans
      (hbound 0)
    exact (pi_norm_le_iff_of_nonneg hnonneg).mpr fun μ ↦
      (le_add_of_nonneg_right (mul_nonneg hℓ.le (norm_nonneg _))).trans (hbound μ)
  · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, hsc, abs_of_pos hℓ]
    exact (le_add_of_nonneg_left (norm_nonneg _)).trans (hbound 0)

/-- The constant for the lifted row estimate of [WL] `lem:shell-reduction`.
The factor `|C| / K` replaces the defect coefficient by `|C|` while keeping
both propagator coefficients equal to `K`. -/
def scalarGalerkinConst (L : ℕ) (β r K C : ℝ) : ℝ :=
  formGalerkinConst L β r K * (|C| / K)

variable {s hG U D}

/-- Count both intermediate blocks in [WL] `eq:lift-tails` and `eq:leg-two` in a
single application of Supplement `lem:shell-composition`. The shell of the pair
`(w, v)` is that of the source block `w`, reached through the lifted row at `v`. -/
private theorem sum_scalarLift_le {β δ K M : ℝ} (y z : I)
    (hβ : β ∈ Set.Ioo (0 : ℝ) 1) (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) (hK : 0 < K) (hM : 0 ≤ M)
    (hW : summationR1 S.L (1 / 3) δ ≤ S.toContSeq.RM)
    (hlog : (2 + β) * log S.L ≤ 2 / 3 * δ * S.toContSeq.RM) :
    ∑ w : I, (K * ∑ v : I, exp (-(δ * s.formDist v w)) *
        ((s.formSpacing y + s.formSpacing y ^ 2 / s.formSpacing w) *
          exp (-(δ * s.formDist y v)))) *
      (K * shellWeight S.L β (s.formShell w) *
        (K * M * s.formSpacing w * exp (-(δ * s.formDist w z)))) ≤
      formGalerkinConst S.L β δ K * (S.L : ℝ) ^ (-β * s.formShell y) *
        s.formSpacing y ^ 2 * exp (-(δ / 3 * s.formDist y z)) * M := by
  let d (a b : ↥I × ↥I) := s.formDist a.1 b.2 + s.formDist b.2 b.1
  let m (a : ↥I × ↥I) := s.formShell a.1
  let ℓ (a : ↥I × ↥I) := s.formSpacing a.1
  have hd := s.isShellDist_form
  have hp : IsShellDist d m S.toContSeq.RM := by
    refine ⟨fun _ _ ↦ add_nonneg (hd.nonneg ..) (hd.nonneg ..), ?_, ?_⟩
    · intro a b c
      unfold d
      rw [← add_assoc]
      exact add_le_add_left ((hd.triangle a.1 b.1 c.2).trans
        (add_le_add_left (hd.triangle a.1 b.2 b.1) _)) _
    · intro a b
      exact (hd.crossing a.1 b.1).trans (hd.triangle a.1 b.2 b.1)
  let c := 2 * (S.L : ℝ) ^ 4 * summationC1 S.L (1 / 3) δ
  have hsum := s.sum_formDist_le hδ.1 hδ.2 hW
  have hcount : ∑ a, exp (-(1 / 3 * δ * d (y, y) a)) ≤ c * c := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp only [d, mul_add, neg_add, exp_add, ← Finset.mul_sum]
    refine (Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_left (hsum v)
      (exp_pos _).le).trans ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hsum y)
      ((Finset.sum_nonneg fun _ _ ↦ (exp_pos _).le).trans (hsum y))
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hw : max β (1 - β) * log S.L ≤ 1 / 3 * δ * S.toContSeq.RM := by
    have h₁ : max β (1 - β) ≤ 1 := max_le hβ.2.le (sub_le_self _ hβ.1.le)
    have h₀ := log_nonneg hL
    exact (mul_le_mul_of_nonneg_right h₁ h₀).trans (by
      linarith only [hlog, mul_nonneg hβ.1.le h₀])
  have hb := hp.sum_mul_defect_le .general hL hβ.1.le hβ.2.le
    (eta_pos S.Lpos) (ℓ := ℓ) (fun a ↦ s.formSpacing_eq a.1)
    hK.le (show 0 ≤ K * K * M by positivity) hδ.1 hw hcount (z, z)
  have hz : s.formDist z z = 0 := by
    rw [formDist, Summation.ContSeq.dd, wdist_self, ENNReal.toReal_zero]
  refine le_trans ?_ (hb.trans_eq ?_)
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun w _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun v _ ↦ le_of_eq ?_
    simp only [d, m, ℓ, hz, add_zero, mul_add δ, neg_add, exp_add]
    ring
  · simp only [d, m, ℓ, hz, add_zero, formGalerkinConst, c]
    rw [show 1 / 3 * δ = δ / 3 by ring]
    ring

/-- Supplement `eq:scalar-galerkin-bound` from the scalar defect and the assumed
one-run estimates, at the full output rate `δ₀ / 3`. The local norm in
`eq:scalar-defect-sources` allows both sums to be counted together. -/
theorem scalarGalerkin_of_scalarDefect_fullRate {β δ₀ K C : ℝ}
    (hβ : β ∈ Set.Ioo (0 : ℝ) 1) (hδ : δ₀ ∈ Set.Ioc (0 : ℝ) 1) (hK : 0 < K)
    (hW : summationR1 S.L (1 / 3) δ₀ ≤ S.toContSeq.RM)
    (hlog : (2 + β) * log S.L ≤ 2 / 3 * δ₀ * S.toContSeq.RM)
    (h : s.HasScalarGalerkinEstimates hG U D β δ₀ K)
    (hdef : s.HasScalarDefectSources U D 1 β C) :
    s.HasScalarGalerkinBound hG U D β δ₀ (scalarGalerkinConst S.L β δ₀ K C) := by
  intro y z x hx g hg M hM hgM
  obtain ⟨w, hw, hm, hℓ⟩ := s.exists_fine_center y
  have hx' : x ∈ s.sharedSites w := ⟨y, y.2, hw.symm, hx⟩
  have hnorm := norm_le_of_supported hg hM hgM
  obtain ⟨f, he, hf⟩ := s.exists_scalarGalerkin_source hG U D h hdef g
  -- Absorb the defect coefficient into the input size for the two shell sums.
  have hc : 0 ≤ |C| / K * M := by positivity
  have hpos (v) : 0 < s.formSpacing v := SeqDom.sp_pos S.Lpos _
  have hwgt (v) : 0 ≤ shellWeight S.L β (s.formShell v) := shellWeight_nonneg (by positivity)
  have hs (v i) (hi : i ∈ s.fineSites v) :
      ‖f i‖ ≤ K * shellWeight S.L β (s.formShell v) *
        (K * (|C| / K * M) * s.formSpacing v * exp (-(δ₀ * s.formDist v z))) := by
    have := hpos v
    have := hwgt v
    have := hδ.1
    refine (hf v i hi).trans ?_
    calc
      _ ≤ |C| * shellWeight S.L β (s.formShell v) *
          (K * M * s.formSpacing v * exp (-(δ₀ * s.formDist v z))) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self C) (hwgt v))
          ((h.local_bound z g hg v).trans ?_) (shellNorm_nonneg ..) (by positivity)
        gcongr
        exact s.formDist_le v z
      _ = _ := by field_simp
  rw [he]
  refine le_trans ?_ ((sum_scalarLift_le (s := s) w z hβ hδ hK hc hW hlog).trans_eq ?_)
  · exact h.lift_bound.norm_le_sum_of_cover
      (fun i ↦ ⟨⟨bc _ i, bc_mem_detB s.fine i⟩, mem_blk_bc s.fine i⟩)
      (fun v ↦ mul_nonneg (mul_nonneg hK.le (hwgt v)) (mul_nonneg
        (mul_nonneg (mul_nonneg hK.le hc) (hpos v).le) (exp_pos _).le)) hs hx'
  · rw [hm, hℓ, formDist, hw, Int.cast_natCast]
    unfold scalarGalerkinConst
    ring

/-- Supplement `eq:scalar-galerkin-bound` at the common rate of the scalar and
one-form estimates. Apply the full-rate result with weakened one-run estimates. -/
theorem scalarGalerkin_of_scalarDefect {β δ₀ K C : ℝ}
    (hβ : β ∈ Set.Ioo (0 : ℝ) 1) (hδ : δ₀ ∈ Set.Ioc (0 : ℝ) 1) (hK : 0 < K)
    (hW : summationR1 S.L (1 / 3) (formGalerkinRate δ₀) ≤ S.toContSeq.RM)
    (hlog : (2 + β) * log S.L ≤ 2 / 3 * formGalerkinRate δ₀ * S.toContSeq.RM)
    (h : s.HasScalarGalerkinEstimates hG U D β δ₀ K)
    (hdef : s.HasScalarDefectSources U D 1 β C) :
    s.HasScalarGalerkinBound hG U D β (formGalerkinRate δ₀)
      (scalarGalerkinConst S.L β (formGalerkinRate δ₀) K C) := by
  have h₀ := hδ.1
  have hr : formGalerkinRate δ₀ ≤ δ₀ :=
    (min_le_right _ _).trans (div_le_self h₀.le (by norm_num))
  exact scalarGalerkin_of_scalarDefect_fullRate hβ
    ⟨by unfold formGalerkinRate; positivity, hr.trans hδ.2⟩ hK hW hlog (h.mono hr hK.le le_rfl) hdef

end Lattices.SeqDom.IsLocalShift
end CoreLean
