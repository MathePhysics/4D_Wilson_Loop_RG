module

public import CoreLean.LocalUnitsCovChart2
public import CoreLean.MW2f3a
public import CoreLean.UnitLatticeIVSecond

/-!
# The covariance of the lift `H₁` in the charts

The operators of `def:landau-operators` with a Dirichlet domain, at a pair `(V, J)` and at its
transform `(V^u, Ad_uJ)` by a complex gauge transformation `u`, are conjugate by `Ad_u` (Core, the
text before `lem:complex-minimisers`: "if `u` is a complex gauge transformation and `(𝐔, 𝐉)` and
`(𝐔^u, Ad_u𝐉)` are two pairs at which these objects exist, then those at the second pair are the
conjugates by `Ad_u` of those at the first").

Upstream's `dirichletH1_gauge` assumes `‖Ad_{u(x)}‖ ≤ 2` and conditions at `V` with a margin, from
which the charts at `V^u` follow.  Here the charts at both configurations are hypotheses and no
bound of `Ad_u` is needed.  The algebra is upstream's.

## Main definitions

* `CoreLean.WalkLocal.LiftCovHyp`: the covariance of the averages and of `G'`, `R` and `Δ_A`.

## Main statements

* `CoreLean.WalkLocal.LiftCovHyp.of_charts`: they are covariant if both configurations are in the
  charts of the averages.
* `CoreLean.WalkLocal.LiftCovHyp.dirichletH1_gauge`: the covariance of `H₁`.

## References

* Core `lem:covariance`, `def:landau-operators`, `eq:background-covariance`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceOperators SequenceIndex PairConcrete SFBounds
  BlockFormDirichlet

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N} {hG : G.LieInput}
  {ΩD : Set (Tor (ellT S.L S.mT))} {V : Config N (SequenceAverages.N0 S)}
  {u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "logM" => (fun W : Matˣ ↦ LogM (W : Mat))
set_option quotPrecheck false in
set_option hygiene false in
local notation "data[" V "," J "," ΩD "]" =>
  (⟨fun _ ↦ True, logM, V, J, 1, S.ef ⁻¹' ΩD⟩ : Data S N)

/-- **The covariance under `u` of what enters the operators of a pair**: the averages `Q` with
their adjoint and their part of the second order, the scalar propagator `G'`, the projection `R` and
the operator `Δ_A`, for the Dirichlet domain `ΩD`. -/
structure LiftCovHyp (hG : G.LieInput) (V : Config N (SequenceAverages.N0 S))
    (u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (ΩD : Set (Tor (ellT S.L S.mT))) : Prop where
  mem : ∀ x, u x ∈ G.complexified
  mem_inv : ∀ x, (u x)⁻¹ ∈ G.complexified
  RsD : ∀ l : Form0 N (SequenceAverages.N0 S),
    SFBounds.RsD S hG (fun _ ↦ True) logM (V.gauge u) 1 (S.ef ⁻¹' ΩD) (fun z ↦ Ad (u z) (l z)) =
      fun x ↦ Ad (u x) (SFBounds.RsD S hG (fun _ ↦ True) logM V 1 (S.ef ⁻¹' ΩD) l x)
  Gp : ∀ l : Form0 N (SequenceAverages.N0 S),
    SequenceOperators.Gp S hG (fun _ ↦ True) logM (V.gauge u) 1 (S.ef ⁻¹' ΩD)
        (fun z ↦ Ad (u z) (l z)) =
      fun x ↦ Ad (u x) (SequenceOperators.Gp S hG (fun _ ↦ True) logM V 1 (S.ef ⁻¹' ΩD) l x)
  DeltaAD : SFBounds.DeltaAD S hG (fun _ ↦ True) logM (V.gauge u) 1 (S.ef ⁻¹' ΩD) (aC_ne S) *
      SFCov.AdL1 S u =
    SFCov.AdL1 S u * SFBounds.DeltaAD S hG (fun _ ↦ True) logM V 1 (S.ef ⁻¹' ΩD) (aC_ne S)
  QseqStar : ∀ μ : LBond S → Mat,
    SequenceAverages.QseqStar S (fun _ ↦ True) logM (V.gauge u) (fun c ↦ Ad (SFCov.uC S u c) (μ c)) =
      AdF1 u (SequenceAverages.QseqStar S (fun _ ↦ True) logM V μ)
  Qseq : ∀ (A : Forms) (c : LBond S),
    SequenceAverages.Qseq S (fun _ ↦ True) logM (V.gauge u) (AdF1 u A) c =
      Ad (SFCov.uC S u c) (SequenceAverages.Qseq S (fun _ ↦ True) logM V A c)
  C2 : ∀ (A₁ A₂ : Forms) (c : LBond S),
    PairConcrete.C2 S (fun _ ↦ True) logM (V.gauge u) (AdF1 u A₁) (AdF1 u A₂) c =
      Ad (SFCov.uC S u c) (PairConcrete.C2 S (fun _ ↦ True) logM V A₁ A₂ c)

/-- **They are covariant if both configurations lie in the charts of the averages.** -/
theorem LiftCovHyp.of_charts (hG : G.LieInput) (ΩD : Set (Tor (ellT S.L S.mT)))
    (hn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    (hu : ∀ x, u x ∈ G.complexified) (hu' : ∀ x, (u x)⁻¹ ∈ G.complexified)
    (hY : SFCov.ChartBoth S V u) (hg : SFBounds.GoodBoth S V u) : LiftCovHyp hG V u ΩD where
  mem := hu
  mem_inv := hu'
  RsD := SFBounds.RsD_gauge_chart S hG V u hu hY 1 (S.ef ⁻¹' ΩD)
  Gp := SFCov.Gp_gauge_chart S hG V u hu hY 1 (S.ef ⁻¹' ΩD)
  DeltaAD := SFBounds.DeltaAD_gauge_chart S hG V u hu hn hg hY 1 (S.ef ⁻¹' ΩD) (aC_ne S)
  QseqStar := fun μ ↦ WalkFamilies.QseqStar_gauge_of V u hn μ fun c _ ↦ hg c
  Qseq := fun A c ↦ SFCov.Qseq_gauge_chart S V u (fun l _ ↦ hn l) A c (hg c).1 (hg c).2
  C2 := fun A₁ A₂ c ↦ WalkFamilies.C2_gauge_chart V u hn c (hg c).1 (hg c).2 A₁ A₂

private theorem dirichletGaugeFunction_cov
    (h : LiftCovHyp hG V u ΩD) (J J' : Forms) (A : Forms) :
    dirichletGaugeFunction S hG data[V.gauge u, J', ΩD] (AdF1 u A) =
      AdF0 u (dirichletGaugeFunction S hG data[V, J, ΩD] A) := by
  simp only [dirichletGaugeFunction, gaugeFunctionFor, LinearMap.comp_apply]
  rw [Ds1L_gauge]
  have h1 := h.RsD (Ds1L (aC S) V A)
  have h2 := h.Gp
    (RsD S hG (fun _ ↦ True) logM V 1 (S.ef ⁻¹' ΩD) (Ds1L (aC S) V A))
  exact (congrArg (Gp S hG (fun _ ↦ True) logM (V.gauge u) 1 (S.ef ⁻¹' ΩD)) h1).trans h2

private theorem dirichletPcal_cov
    (h : LiftCovHyp hG V u ΩD) (J J' : Forms) (A : Forms) :
    dirichletPcal hG data[V.gauge u, J', ΩD] (AdF1 u A) = AdF1 u (dirichletPcal hG data[V, J, ΩD] A) := by
  simp only [dirichletPcal, LinearMap.sub_apply, one_apply_eq_self, LinearMap.comp_apply]
  rw [dirichletGaugeFunction_cov h J J' A]
  change AdF1 u A - D0L (aC S) (V.gauge u) (AdF0 u _) = _
  rw [D0L_gauge]
  funext μ x
  simp only [AdF1, Pi.sub_apply, Ad_sub]

private theorem dirichletPcalT_cov
    (h : LiftCovHyp hG V u ΩD) (J J' : Forms) (A : Forms) :
    dirichletPcalT hG data[V.gauge u, J', ΩD] (AdF1 u A) = AdF1 u (dirichletPcalT hG data[V, J, ΩD] A) := by
  simp only [dirichletPcalT, LinearMap.sub_apply, one_apply_eq_self, LinearMap.comp_apply]
  change AdF1 u A - D0L (aC S) (V.gauge u) (RsD S hG (fun _ ↦ True) logM (V.gauge u) 1
    (S.ef ⁻¹' ΩD) (Gp S hG (fun _ ↦ True) logM (V.gauge u) 1 (S.ef ⁻¹' ΩD)
      (Ds1L (aC S) (V.gauge u) (AdF1 u A)))) = _
  rw [Ds1L_gauge]
  have h2 := h.Gp (Ds1L (aC S) V A)
  rw [show (AdF0 u (Ds1L (aC S) V A)) = fun z ↦ Ad (u z) (Ds1L (aC S) V A z) from rfl, h2]
  have h1 := h.RsD
    (Gp S hG (fun _ ↦ True) logM V 1 (S.ef ⁻¹' ΩD) (Ds1L (aC S) V A))
  rw [h1, show (fun x ↦ Ad (u x) (RsD S hG (fun _ ↦ True) logM V 1 (S.ef ⁻¹' ΩD)
      (Gp S hG (fun _ ↦ True) logM V 1 (S.ef ⁻¹' ΩD) (Ds1L (aC S) V A)) x)) =
      AdF0 u (RsD S hG (fun _ ↦ True) logM V 1 (S.ef ⁻¹' ΩD)
        (Gp S hG (fun _ ↦ True) logM V 1 (S.ef ⁻¹' ΩD) (Ds1L (aC S) V A))) from rfl,
    D0L_gauge]
  funext μ x
  simp only [AdF1, Pi.sub_apply, Ad_sub]

private theorem kerLin_layer_cov
    (h : LiftCovHyp hG V u ΩD)
    (F F' : Module.End ℂ Forms) (hF : ∀ A, F' (AdF1 u A) = AdF1 u (F A)) :
    kerLin (ι := retainedLayerBonds S ΩD) (V := lieCE hG) (retainedLayerGreenKernel hG (ΩD := ΩD) (V.gauge u) F') *
        adLayerL2 hG u h.mem =
      adLayerL2 hG u h.mem *
        kerLin (ι := retainedLayerBonds S ΩD) (V := lieCE hG) (retainedLayerGreenKernel hG (ΩD := ΩD) V F) := by
  refine LinearMap.ext fun μ ↦ PiLp.ext fun c ↦ Subtype.ext ?_
  change ((kerApply (retainedLayerGreenKernel hG (ΩD := ΩD) (V.gauge u) F') (adLayerL2 hG u h.mem μ)).ofLp c : EuclideanSpace ℂ (Fin N × Fin N)) =
    ((adLayerL2 hG u h.mem (kerApply (retainedLayerGreenKernel hG (ΩD := ΩD) V F) μ)).ofLp c : EuclideanSpace ℂ (Fin N × Fin N))
  rw [retainedLayerGreenKernel_apply]
  change _ = flat (Ad (SFCov.uC S u c.val)
    (flat.symm ((kerApply (retainedLayerGreenKernel hG (ΩD := ΩD) V F) μ).ofLp c : EuclideanSpace ℂ (Fin N × Fin N))))
  rw [retainedLayerGreenKernel_apply, unscale_adLayerL2, extend_adLayer,
    h.QseqStar, hF, h.Qseq]
  change flat (piProj hG ((c.val.ac : ℂ) • Ad (SFCov.uC S u c.val)
      (Qseq S (fun _ ↦ True) logM V (F (QseqStar S (fun _ ↦ True) logM V
        (extendLayerData S (retainedLayerUnscale hG μ)))) c.val))) =
    flat (Ad (SFCov.uC S u c.val) (flat.symm (flat (piProj hG ((c.val.ac : ℂ) •
      Qseq S (fun _ ↦ True) logM V (F (QseqStar S (fun _ ↦ True) logM V
        (extendLayerData S (retainedLayerUnscale hG μ)))) c.val)))))
  rw [LinearEquiv.symm_apply_apply, ← Ad_smul, proj_Ad hG (U := SFCov.uC S u c.val) (h.mem _)]

private theorem layerGreenSolve_cov
    (h : LiftCovHyp hG V u ΩD)
    (F F' : Module.End ℂ Forms) (hF : ∀ A, F' (AdF1 u A) = AdF1 u (F A)) (ν : retainedLayerBonds S ΩD → Mat) :
    retainedLayerGreenSolve hG (ΩD := ΩD) (V.gauge u) F' (adLayer u ν) =
      adLayer u (retainedLayerGreenSolve hG (ΩD := ΩD) V F ν) := by
  set T := adLayerL2 (ΩD := ΩD) hG u h.mem
  set T' := adLayerL2 (ΩD := ΩD) hG (fun x ↦ (u x)⁻¹) h.mem_inv
  set KL := kerLin (ι := retainedLayerBonds S ΩD) (V := lieCE hG) (retainedLayerGreenKernel hG (ΩD := ΩD) V F)
  set K'L := kerLin (ι := retainedLayerBonds S ΩD) (V := lieCE hG)
    (retainedLayerGreenKernel hG (ΩD := ΩD) (V.gauge u) F')
  have h1 : T' * T = 1 := adLayerL2_inv_mul hG u h.mem h.mem_inv
  have h2 : T * T' = 1 := adLayerL2_mul_inv hG u h.mem h.mem_inv
  have hK : K'L * T = T * KL := kerLin_layer_cov h F F' hF
  have hK' : K'L = T * KL * T' := by rw [← hK, mul_assoc, h2, mul_one]
  have hinv : Ring.inverse K'L = T * Ring.inverse KL * T' := by rw [hK']; exact ring_inverse_conj T T' KL h1 h2
  show retainedLayerUnscale hG (Ring.inverse K'L (retainedLayerScale hG (adLayer u ν))) =
    adLayer u (retainedLayerUnscale hG (Ring.inverse KL (retainedLayerScale hG ν)))
  rw [hinv, scale_adLayer hG u h.mem]
  rw [show (T * Ring.inverse KL * T') (T (retainedLayerScale hG ν)) =
      T (Ring.inverse KL ((T' * T) (retainedLayerScale hG ν))) from rfl, h1]
  exact unscale_adLayerL2 hG u h.mem _

private theorem layerInverse_cov
    (h : LiftCovHyp hG V u ΩD)
    (F F' : Module.End ℂ Forms) (hF : ∀ A, F' (AdF1 u A) = AdF1 u (F A)) (ν : LBond S → Mat) :
    retainedLayerInverseL hG ΩD (V.gauge u) F' (fun c ↦ Ad (SFCov.uC S u c) (ν c)) =
      fun c ↦ Ad (SFCov.uC S u c) (retainedLayerInverseL hG ΩD V F ν c) := by
  funext c
  rw [retainedLayerInverseL_apply, retainedLayerInverseL_apply]
  have e : (fun p : retainedLayerBonds S ΩD ↦ Ad (SFCov.uC S u p.val) (ν p.val)) =
      adLayer u (fun p : retainedLayerBonds S ΩD ↦ ν p.val) := rfl
  rw [e, layerGreenSolve_cov h F F' hF, extend_adLayer]

private theorem layerResponse_cov
    (h : LiftCovHyp hG V u ΩD)
    (F F' : Module.End ℂ Forms) (hF : ∀ A, F' (AdF1 u A) = AdF1 u (F A)) (ν : LBond S → Mat) :
    F' (QseqStar S (fun _ ↦ True) logM (V.gauge u)
        (retainedLayerInverseL hG ΩD (V.gauge u) F' (fun c ↦ Ad (SFCov.uC S u c) (ν c)))) =
      AdF1 u (F (QseqStar S (fun _ ↦ True) logM V (retainedLayerInverseL hG ΩD V F ν))) := by
  rw [layerInverse_cov h F F' hF ν, h.QseqStar, hF]

private theorem dirichletDeltaPi_cov
    (h : LiftCovHyp hG V u ΩD) (J : Forms) (A : Forms) :
    dirichletDeltaPi S hG data[V.gauge u, AdF1 u J, ΩD] (AdF1 u A) =
      AdF1 u (dirichletDeltaPi S hG data[V, J, ΩD] A) := by
  rw [dirichletDeltaPi, dirichletDeltaPi, deltaPiFor_eq', deltaPiFor_eq']
  refine symOp_conj _ _ _ _ (SFCov.AdL1 S u) (SFCov.AdL1 S (fun x ↦ (u x)⁻¹)) (fun x ↦ ?_)
    (fun x y ↦ SFBounds.pairForm1_AdF1 _ u x y) (fun x y ↦ ?_) A
  · change AdF1 u (AdF1 (fun x ↦ (u x)⁻¹) x) = x
    funext μ z
    simp only [AdF1]
    rw [← Ad_mul, mul_inv_cancel, Ad_one]
  · change ConcretePairing.pairForm1 (aC S) (gaugeDefectFor' data[V.gauge u, AdF1 u J, ΩD]
      (dirichletGaugeFunction S hG data[V.gauge u, AdF1 u J, ΩD]) (AdF1 u x) (AdF1 u y)) (AdF1 u J) =
      ConcretePairing.pairForm1 (aC S) (gaugeDefectFor' data[V, J, ΩD] (dirichletGaugeFunction S hG data[V, J, ΩD])
        x y) J
    simp only [gaugeDefectFor', LinearMap.add_apply, LinearMap.compl₁₂_apply, LinearMap.id_apply]
    rw [dirichletGaugeFunction_cov h J (AdF1 u J) x, dirichletGaugeFunction_cov h J (AdF1 u J) y]
    change ConcretePairing.pairForm1 (aC S) (defect1 (V.gauge u) (AdF0 u _) (AdF1 u y) +
      defect3 (aC S) (V.gauge u) (AdF0 u _) (AdF0 u _)) (AdF1 u J) = _
    rw [defect1_gauge, defect3_gauge]
    rw [show AdF1 u (defect1 V (dirichletGaugeFunction S hG data[V, J, ΩD] x) y) +
        AdF1 u (defect3 (aC S) V (dirichletGaugeFunction S hG data[V, J, ΩD] x)
          (dirichletGaugeFunction S hG data[V, J, ΩD] y)) =
        AdF1 u (defect1 V (dirichletGaugeFunction S hG data[V, J, ΩD] x) y +
          defect3 (aC S) V (dirichletGaugeFunction S hG data[V, J, ΩD] x)
            (dirichletGaugeFunction S hG data[V, J, ΩD] y)) by
      funext μ z; simp only [AdF1, Pi.add_apply, Ad_add]]
    exact SFBounds.pairForm1_AdF1 _ u _ _

private theorem dirichletGpi_cov
    (h : LiftCovHyp hG V u ΩD) (J : Forms) (A : Forms) :
    dirichletGpi S hG data[V.gauge u, AdF1 u J, ΩD] (AdF1 u A) = AdF1 u (dirichletGpi S hG data[V, J, ΩD] A) := by
  have hT : (DeltaAD S hG (fun _ ↦ True) logM (V.gauge u) 1 (S.ef ⁻¹' ΩD) (aC_ne S) -
      dirichletDeltaPi S hG data[V.gauge u, AdF1 u J, ΩD]) * SFCov.AdL1 S u =
      SFCov.AdL1 S u * (DeltaAD S hG (fun _ ↦ True) logM V 1 (S.ef ⁻¹' ΩD) (aC_ne S) -
        dirichletDeltaPi S hG data[V, J, ΩD]) := by
    rw [sub_mul, mul_sub, h.DeltaAD]
    congr 1
    exact LinearMap.ext fun A ↦ dirichletDeltaPi_cov h J A
  exact SFCov.cinv_conj (piF1 hG (S.ef ⁻¹' ΩD)) _ _ (SFCov.AdL1 S u) (SFCov.AdL1 S (fun x ↦ (u x)⁻¹))
    (SFCov.AdL1_mul_inv S u) (SFCov.AdL1_inv_mul S u) (SFBounds.piF1_AdL1 S hG (S.ef ⁻¹' ΩD) u h.mem) hT A

private theorem dirichletHpi_cov
    (h : LiftCovHyp hG V u ΩD) (J : Forms) (ν : LBond S → Mat) :
    dirichletHpi hG ΩD (V.gauge u) (AdF1 u J) (fun c ↦ Ad (SFCov.uC S u c) (ν c)) =
      AdF1 u (dirichletHpi hG ΩD V J ν) := by
  show dirichletGpi S hG data[V.gauge u, AdF1 u J, ΩD] (QseqStar S (fun _ ↦ True) logM
      (V.gauge u) (retainedLayerInverseL hG ΩD (V.gauge u) (dirichletGpi S hG data[V.gauge u, AdF1 u J, ΩD])
        (fun c ↦ Ad (SFCov.uC S u c) (ν c)))) =
    AdF1 u (dirichletGpi S hG data[V, J, ΩD] (QseqStar S (fun _ ↦ True) logM V
      (retainedLayerInverseL hG ΩD V (dirichletGpi S hG data[V, J, ΩD]) ν)))
  exact layerResponse_cov h (dirichletGpi S hG data[V, J, ΩD])
    (dirichletGpi S hG data[V.gauge u, AdF1 u J, ΩD]) (fun A ↦ dirichletGpi_cov h J A) ν

private theorem dirichletHpiTransposeCurrent_cov
    (h : LiftCovHyp hG V u ΩD) (J : Forms) :
    dirichletHpiTransposeCurrent hG ΩD (V.gauge u) (AdF1 u J) =
      fun c ↦ Ad (SFCov.uC S u c) (dirichletHpiTransposeCurrent hG ΩD V J c) := by
  rw [← sub_eq_zero]
  refine (pairLB_nondegenerate S N).1 _ fun ν ↦ ?_
  -- write `ν = Ad_u ν'`
  set ν' : LBond S → Mat := fun c ↦ Ad (SFCov.uC S u c)⁻¹ (ν c) with hν'
  have hνν : ν = fun c ↦ Ad (SFCov.uC S u c) (ν' c) := by
    funext c; simp only [hν', ← Ad_mul, mul_inv_cancel, Ad_one]
  rw [hνν, LinearMap.map_sub₂]
  simp only [dirichletHpiTransposeCurrent]
  rw [ConcretePairing.transpose_spec, dirichletHpi_cov h J ν', pairLB_Ad,
    ConcretePairing.transpose_spec, SFBounds.pairForm1_AdF1, sub_self]

private theorem dirichletDelta2_cov
    (h : LiftCovHyp hG V u ΩD) (J A : Form1 N (SequenceAverages.N0 S)) :
    dirichletDelta2 hG ΩD (V.gauge u) (AdF1 u J) (AdF1 u A) = AdF1 u (dirichletDelta2 hG ΩD V J A) := by
  simp only [dirichletDelta2]
  refine symOp_conj _ _ _ _ (SFCov.AdL1 S u) (SFCov.AdL1 S (fun x ↦ (u x)⁻¹)) (fun x ↦ ?_)
    (fun x y ↦ SFBounds.pairForm1_AdF1 _ u x y) (fun x y ↦ ?_) A
  · change AdF1 u (AdF1 (fun x ↦ (u x)⁻¹) x) = x
    funext μ z
    simp only [AdF1]
    rw [← Ad_mul, mul_inv_cancel, Ad_one]
  · change ((2 : ℂ) • pairLB S N (dirichletHpiTransposeCurrent hG ΩD (V.gauge u) (AdF1 u J)))
        (C2 S (fun _ ↦ True) logM (V.gauge u) (AdF1 u x) (AdF1 u y)) =
      ((2 : ℂ) • pairLB S N (dirichletHpiTransposeCurrent hG ΩD V J)) (C2 S (fun _ ↦ True) logM V x y)
    rw [dirichletHpiTransposeCurrent_cov h J]
    have hC : C2 S (fun _ ↦ True) logM (V.gauge u) (AdF1 u x) (AdF1 u y) =
        fun c ↦ Ad (SFCov.uC S u c) (C2 S (fun _ ↦ True) logM V x y c) :=
      funext fun c ↦ h.C2 x y c
    rw [hC, LinearMap.smul_apply, LinearMap.smul_apply, pairLB_Ad]

private theorem dirichletDelta2pi_cov
    (h : LiftCovHyp hG V u ΩD) (J A : Form1 N (SequenceAverages.N0 S)) :
    dirichletDelta2pi hG ΩD (V.gauge u) (AdF1 u J) (AdF1 u A) = AdF1 u (dirichletDelta2pi hG ΩD V J A) := by
  simp only [dirichletDelta2pi, LinearMap.comp_apply]
  rw [dirichletPcal_cov h J (AdF1 u J) A, dirichletDelta2_cov h J,
    dirichletPcalT_cov h J (AdF1 u J)]

private theorem dirichletG1Operator_cov
    (h : LiftCovHyp hG V u ΩD) (J : Form1 N (SequenceAverages.N0 S)) :
    dirichletG1Operator hG ΩD (V.gauge u) (AdF1 u J) * SFCov.AdL1 S u =
      SFCov.AdL1 S u * dirichletG1Operator hG ΩD V J := by
  refine LinearMap.ext fun A ↦ ?_
  simp only [dirichletG1Operator, mul_apply_eq_comp, LinearMap.sub_apply, LinearMap.add_apply]
  have hD := congrArg (fun T ↦ T A)
    (h.DeltaAD)
  simp only [mul_apply_eq_comp] at hD
  replace hD : SFBounds.DeltaAD S hG (fun _ ↦ True) logM (V.gauge u) 1 (S.ef ⁻¹' ΩD) (aC_ne S) (AdF1 u A) =
      AdF1 u (SFBounds.DeltaAD S hG (fun _ ↦ True) logM V 1 (S.ef ⁻¹' ΩD) (aC_ne S) A) := hD
  change SFBounds.DeltaAD S hG (fun _ ↦ True) logM (V.gauge u) 1 (S.ef ⁻¹' ΩD) (aC_ne S) (AdF1 u A) -
      (dirichletDeltaPi S hG data[V.gauge u, AdF1 u J, ΩD] (AdF1 u A) +
        dirichletDelta2pi hG ΩD (V.gauge u) (AdF1 u J) (AdF1 u A)) = _
  rw [hD, dirichletDeltaPi_cov h J A, dirichletDelta2pi_cov h J A]
  change AdF1 u _ - (AdF1 u _ + AdF1 u _) = AdF1 u (_ - (_ + _))
  funext μ z
  simp only [AdF1, Pi.sub_apply, Pi.add_apply, Ad_sub, Ad_add]

private theorem dirichletG1_cov
    (h : LiftCovHyp hG V u ΩD) (J A : Form1 N (SequenceAverages.N0 S)) :
    dirichletG1 hG ΩD (V.gauge u) (AdF1 u J) (AdF1 u A) = AdF1 u (dirichletG1 hG ΩD V J A) :=
  SFCov.cinv_conj (piF1 hG (S.ef ⁻¹' ΩD)) _ _ (SFCov.AdL1 S u) (SFCov.AdL1 S (fun x ↦ (u x)⁻¹))
    (SFCov.AdL1_mul_inv S u) (SFCov.AdL1_inv_mul S u) (SFBounds.piF1_AdL1 S hG (S.ef ⁻¹' ΩD) u h.mem)
    (dirichletG1Operator_cov h J) A

/-- **The lift `H₁` is covariant** (Core, `eq:background-covariance` to the first order):
`H₁(V^u, Ad_uJ)(Ad_{u(c₋)}ν) = Ad_uH₁(V, J)ν`. -/
theorem LiftCovHyp.dirichletH1_gauge
    (h : LiftCovHyp hG V u ΩD) (J : Form1 N (SequenceAverages.N0 S))
    (ν : LBond S → Mat) :
    dirichletH1 hG ΩD (V.gauge u) (AdF1 u J) (fun c ↦ Ad (SFCov.uC S u c) (ν c)) =
      AdF1 u (dirichletH1 hG ΩD V J ν) := by
  show dirichletG1 hG ΩD (V.gauge u) (AdF1 u J) (SequenceAverages.QseqStar S (fun _ ↦ True) logM
      (V.gauge u) (retainedLayerInverseL hG ΩD (V.gauge u) (dirichletG1 hG ΩD (V.gauge u) (AdF1 u J))
        (fun c ↦ Ad (SFCov.uC S u c) (ν c)))) =
    AdF1 u (dirichletG1 hG ΩD V J (SequenceAverages.QseqStar S (fun _ ↦ True) logM V
      (retainedLayerInverseL hG ΩD V (dirichletG1 hG ΩD V J) ν)))
  exact layerResponse_cov h (dirichletG1 hG ΩD V J) (dirichletG1 hG ΩD (V.gauge u) (AdF1 u J))
    (fun A ↦ dirichletG1_cov h J A) ν

end CoreLean.WalkLocal
