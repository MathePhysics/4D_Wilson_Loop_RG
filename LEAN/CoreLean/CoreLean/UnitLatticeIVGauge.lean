module

public import CoreLean.UnitLatticeIIIFinal

@[expose] public section

/-! # The proof of `thm:unit-lattice`(iv)(a): the covariance of the Landau operators

BALABAN_CORE.tex, l. 7929: "By Theorem `thm:propagators`(iii) and the definitions, the operators `G'`, `R`, `G`, `Δ'_π`,
`Δ^{(2)}`, `G₁`, `H₁`, and `(QG₁Q^*)^{-1}` at the transformed pair are the conjugates of those at the pair by the
adjoint action of `u`". The covariance of the propagator pieces (`Gp`, `RsD`, `PsD`, `GsD`, `ΔAD`, …) under a
`G`-valued (or `G^c`-valued, with the bound `‖Ad_u‖ ≤ 2`) gauge transformation `u`, at a configuration whose averages
are defined (`QGood`), is in `SFCovarianceLoc`, `SFDirichletCov`; this module composes it into the covariance of the
operators of `def:landau-operators` built from them:
* G1: the gauge function `Λ = G R D^*` of the data, the gauge projection `𝒫 = 1 − DΛ` and its transpose. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom SequenceAverages SequenceOperators SequenceIndex PairConcrete SFBounds BlockFormDirichlet

variable {N : ℕ} [NeZero N] {S : SeqDom}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
set_option quotPrecheck false in
set_option hygiene false in
local notation "data[" V "," J "," ΩD "]" =>
  (⟨fun _ => True, logM, V, J, 1, S.ef ⁻¹' ΩD⟩ : Data S N)

/-- **The hypotheses of the covariance** of the propagator pieces at `V` under `u`: `u` with values in `G^c`, `Ad_u`
of norm at most `2`, and the averages of `V` defined at the points of the determining set (`QGood`). -/
structure GaugeCovHyp (G : GaugeGroup N) (V : Config N (SequenceAverages.N0 S))
    (u : Site (SequenceAverages.N0 S) → GLN) : Prop where
  mem : ∀ x, u x ∈ G.complexified
  norm : ∀ x (X : Mat), ‖Ad (u x) X‖ ≤ 2 * ‖X‖
  good : ∀ y : BPt S, SFCov.QGood (hS S) S.mT S.k V y.1.1 (crd S y.1.1 y.1.2)

variable {G : GaugeGroup N} (hG : G.LieInput)

/-! ### G1: the gauge function and the gauge projections -/

/-- `D^*_{V^u}(Ad_uA) = Ad_u D^*_VA`. -/
lemma Ds1L_gauge (V : Config N (SequenceAverages.N0 S)) (u : Site (SequenceAverages.N0 S) → GLN) (A : Forms) :
    Ds1L (aC S) (V.gauge u) (AdF1 u A) = AdF0 u (Ds1L (aC S) V A) :=
  Ds1_gauge (aC S) V u A

/-- `D_{V^u}(Ad_ul) = Ad_u D_Vl`. -/
lemma D0L_gauge (V : Config N (SequenceAverages.N0 S)) (u : Site (SequenceAverages.N0 S) → GLN)
    (l : Form0 N (SequenceAverages.N0 S)) :
    D0L (aC S) (V.gauge u) (AdF0 u l) = AdF1 u (D0L (aC S) V l) :=
  D0_gauge (aC S) V u l

/-- **The gauge function of the data is covariant**: `Λ_{V^u}(Ad_uA) = Ad_uΛ_V(A)`, `Λ = G R D^*` (`Gp_gauge_loc`,
`RsD_gauge_loc`). -/
lemma dirichletGaugeFunction_gauge {V : Config N (SequenceAverages.N0 S)} {u : Site (SequenceAverages.N0 S) → GLN}
    (hu : GaugeCovHyp G V u) (ΩD : Set (Tor (ellT S.L S.mT))) (J J' : Forms) (A : Forms) :
    dirichletGaugeFunction S hG data[V.gauge u, J', ΩD] (AdF1 u A) =
      AdF0 u (dirichletGaugeFunction S hG data[V, J, ΩD] A) := by
  simp only [dirichletGaugeFunction, gaugeFunctionFor, LinearMap.comp_apply]
  rw [Ds1L_gauge]
  have h1 := SFBounds.RsD_gauge_loc S hG V u hu.mem hu.norm hu.good 1 (S.ef ⁻¹' ΩD) (Ds1L (aC S) V A)
  have h2 := SFCov.Gp_gauge_loc S hG V u hu.mem hu.norm hu.good 1 (S.ef ⁻¹' ΩD)
    (RsD S hG (fun _ => True) (fun W => LogM (W : Mat)) V 1 (S.ef ⁻¹' ΩD) (Ds1L (aC S) V A))
  exact (congrArg (Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) (V.gauge u) 1 (S.ef ⁻¹' ΩD)) h1).trans h2

/-- **The gauge projection is covariant**: `𝒫_{V^u}(Ad_uA) = Ad_u𝒫_V(A)`. -/
lemma dirichletPcal_gauge {V : Config N (SequenceAverages.N0 S)} {u : Site (SequenceAverages.N0 S) → GLN}
    (hu : GaugeCovHyp G V u) (ΩD : Set (Tor (ellT S.L S.mT))) (J J' : Forms) (A : Forms) :
    dirichletPcal hG data[V.gauge u, J', ΩD] (AdF1 u A) = AdF1 u (dirichletPcal hG data[V, J, ΩD] A) := by
  simp only [dirichletPcal, LinearMap.sub_apply, Module.End.one_apply, LinearMap.comp_apply]
  rw [dirichletGaugeFunction_gauge hG hu ΩD J J' A]
  change AdF1 u A - D0L (aC S) (V.gauge u) (AdF0 u _) = _
  rw [D0L_gauge]
  funext μ x
  simp only [AdF1, Pi.sub_apply, Ad_sub]

/-- **The transpose of the gauge projection is covariant**. -/
lemma dirichletPcalT_gauge {V : Config N (SequenceAverages.N0 S)} {u : Site (SequenceAverages.N0 S) → GLN}
    (hu : GaugeCovHyp G V u) (ΩD : Set (Tor (ellT S.L S.mT))) (J J' : Forms) (A : Forms) :
    dirichletPcalT hG data[V.gauge u, J', ΩD] (AdF1 u A) = AdF1 u (dirichletPcalT hG data[V, J, ΩD] A) := by
  simp only [dirichletPcalT, LinearMap.sub_apply, Module.End.one_apply, LinearMap.comp_apply]
  change AdF1 u A - D0L (aC S) (V.gauge u) (RsD S hG (fun _ => True) (fun W => LogM (W : Mat)) (V.gauge u) 1
    (S.ef ⁻¹' ΩD) (Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) (V.gauge u) 1 (S.ef ⁻¹' ΩD)
      (Ds1L (aC S) (V.gauge u) (AdF1 u A)))) = _
  rw [Ds1L_gauge]
  have h2 := SFCov.Gp_gauge_loc S hG V u hu.mem hu.norm hu.good 1 (S.ef ⁻¹' ΩD) (Ds1L (aC S) V A)
  rw [show (AdF0 u (Ds1L (aC S) V A)) = fun z => Ad (u z) (Ds1L (aC S) V A z) from rfl, h2]
  have h1 := SFBounds.RsD_gauge_loc S hG V u hu.mem hu.norm hu.good 1 (S.ef ⁻¹' ΩD)
    (Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) V 1 (S.ef ⁻¹' ΩD) (Ds1L (aC S) V A))
  rw [h1, show (fun x => Ad (u x) (RsD S hG (fun _ => True) (fun W => LogM (W : Mat)) V 1 (S.ef ⁻¹' ΩD)
      (Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) V 1 (S.ef ⁻¹' ΩD) (Ds1L (aC S) V A)) x)) =
      AdF0 u (RsD S hG (fun _ => True) (fun W => LogM (W : Mat)) V 1 (S.ef ⁻¹' ΩD)
        (Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) V 1 (S.ef ⁻¹' ΩD) (Ds1L (aC S) V A))) from rfl,
    D0L_gauge]
  funext μ x
  simp only [AdF1, Pi.sub_apply, Ad_sub]

/-! ### G3a: the layer inverse -/

section Layer

variable {ΩD : Set (Tor (ellT S.L S.mT))}

local notation "EN" => EuclideanSpace ℂ (Fin N × Fin N)

/-- `Ad_g` on `𝔤^c ⊂ ℂ^{N×N}` for `g ∈ G^c`. -/
def adLie (g : GLN) (hg : g ∈ G.complexified) : lieCE hG →ₗ[ℂ] lieCE hG where
  toFun Z := ⟨flat (Ad g (flat.symm (Z : EN))), (mem_lieCE hG).mpr (GaugeGroup.Ad_mem_lieC hG hg
    ((mem_lieCE hG).mp (by rw [LinearEquiv.apply_symm_apply]; exact Z.2)))⟩
  map_add' Z Z' := by
    apply Subtype.ext
    simp only [Submodule.coe_add, map_add, Ad_add]
  map_smul' t Z := by
    apply Subtype.ext
    simp only [Submodule.coe_smul, map_smul, Ad_smul, RingHom.id_apply]

lemma adLie_val (g : GLN) (hg : g ∈ G.complexified) (Z : lieCE hG) :
    ((adLie hG g hg Z : lieCE hG) : EN) = flat (Ad g (flat.symm (Z : EN))) := rfl

lemma adLie_inv_comp (g : GLN) (hg : g ∈ G.complexified) (hg' : g⁻¹ ∈ G.complexified) (Z : lieCE hG) :
    adLie hG g⁻¹ hg' (adLie hG g hg Z) = Z := by
  apply Subtype.ext
  rw [adLie_val, adLie_val, LinearEquiv.symm_apply_apply, ← Ad_mul, inv_mul_cancel, Ad_one,
    LinearEquiv.apply_symm_apply]

/-- `Ad_{u(c₋)}` on the data on the retained layer bonds. -/
def adLayer (u : Site (SequenceAverages.N0 S) → GLN) (ν : retainedLayerBonds S ΩD → Mat) :
    retainedLayerBonds S ΩD → Mat :=
  fun c => Ad (SFCov.uC S u c.val) (ν c)

/-- `Ad_{u(c₋)}` on the scaled data in `L²(retained layer bonds; 𝔤^c)`. -/
def adLayerL2 (u : Site (SequenceAverages.N0 S) → GLN) (huG : ∀ x, u x ∈ G.complexified) :
    Module.End ℂ (L2 (retainedLayerBonds S ΩD) (lieCE hG)) :=
  (WithLp.linearEquiv 2 ℂ (retainedLayerBonds S ΩD → lieCE hG)).symm.toLinearMap ∘ₗ
    (LinearMap.pi fun c => adLie hG (SFCov.uC S u c.val) (huG _) ∘ₗ LinearMap.proj c) ∘ₗ
    (WithLp.linearEquiv 2 ℂ (retainedLayerBonds S ΩD → lieCE hG)).toLinearMap

lemma adLayerL2_apply (u : Site (SequenceAverages.N0 S) → GLN) (huG : ∀ x, u x ∈ G.complexified)
    (μ : L2 (retainedLayerBonds S ΩD) (lieCE hG)) (c : retainedLayerBonds S ΩD) :
    (adLayerL2 hG u huG μ).ofLp c = adLie hG (SFCov.uC S u c.val) (huG _) (μ.ofLp c) := rfl

/-- The action of `u⁻¹` undoes that of `u`. -/
lemma adLayerL2_inv_mul (u : Site (SequenceAverages.N0 S) → GLN) (huG : ∀ x, u x ∈ G.complexified)
    (huG' : ∀ x, (u x)⁻¹ ∈ G.complexified) :
    adLayerL2 (ΩD := ΩD) hG (fun x => (u x)⁻¹) huG' * adLayerL2 hG u huG = 1 := by
  refine LinearMap.ext fun μ => PiLp.ext fun c => ?_
  exact adLie_inv_comp hG _ (huG _) (huG' _) (μ.ofLp c)

/-- The action of `u` undoes that of `u⁻¹`. -/
lemma adLayerL2_mul_inv (u : Site (SequenceAverages.N0 S) → GLN) (huG : ∀ x, u x ∈ G.complexified)
    (huG' : ∀ x, (u x)⁻¹ ∈ G.complexified) :
    adLayerL2 (ΩD := ΩD) hG u huG * adLayerL2 hG (fun x => (u x)⁻¹) huG' = 1 := by
  refine LinearMap.ext fun μ => PiLp.ext fun c => ?_
  apply Subtype.ext
  change flat (Ad (SFCov.uC S u c.val) (flat.symm (flat (Ad (SFCov.uC S u c.val)⁻¹
    (flat.symm (μ.ofLp c : EN)))))) = (μ.ofLp c : EN)
  rw [LinearEquiv.symm_apply_apply, ← Ad_mul, mul_inv_cancel, Ad_one, LinearEquiv.apply_symm_apply]

/-- The scaling of the layer data is covariant. -/
lemma scale_adLayer (u : Site (SequenceAverages.N0 S) → GLN) (huG : ∀ x, u x ∈ G.complexified)
    (ν : retainedLayerBonds S ΩD → Mat) :
    retainedLayerScale hG (adLayer u ν) = adLayerL2 hG u huG (retainedLayerScale hG ν) := by
  refine PiLp.ext fun c => Subtype.ext ?_
  change flat (piProj hG ((c.val.ac : ℂ) • Ad (SFCov.uC S u c.val) (ν c))) =
    flat (Ad (SFCov.uC S u c.val) (flat.symm (flat (piProj hG ((c.val.ac : ℂ) • ν c)))))
  rw [LinearEquiv.symm_apply_apply, ← Ad_smul, proj_Ad hG (U := SFCov.uC S u c.val) (huG _)]

/-- The unscaling of the layer data is covariant. -/
lemma unscale_adLayerL2 (u : Site (SequenceAverages.N0 S) → GLN) (huG : ∀ x, u x ∈ G.complexified)
    (μ : L2 (retainedLayerBonds S ΩD) (lieCE hG)) :
    retainedLayerUnscale hG (adLayerL2 hG u huG μ) = adLayer u (retainedLayerUnscale hG μ) := by
  funext c
  show (((c.val.ac ^ 3)⁻¹ : ℝ) : ℂ) • flat.symm (flat (Ad (SFCov.uC S u c.val) (flat.symm (μ.ofLp c : EN)))) =
    Ad (SFCov.uC S u c.val) ((((c.val.ac ^ 3)⁻¹ : ℝ) : ℂ) • flat.symm (μ.ofLp c : EN))
  rw [LinearEquiv.symm_apply_apply, Ad_smul]

/-- The extension by zero of the layer data is covariant. -/
lemma extend_adLayer (u : Site (SequenceAverages.N0 S) → GLN) (ν : retainedLayerBonds S ΩD → Mat) :
    extendLayerData S (adLayer u ν) = fun c => Ad (SFCov.uC S u c) (extendLayerData S ν c) := by
  classical
  funext c
  simp only [extendLayerData, adLayer]
  split_ifs
  · rfl
  · simp [Ad]

/-- **The layer kernel is covariant**: if `F` is covariant, `K'(Ad_u·) = Ad_u K(·)` in `L²` (from
`retainedLayerGreenKernel_apply`, the covariance of `Q`, `Q^*` and `F`, and `piProj Ad_g = Ad_g piProj`). -/
theorem kerLin_layer_gauge {V : Config N (SequenceAverages.N0 S)} {u : Site (SequenceAverages.N0 S) → GLN}
    (hu : GaugeCovHyp G V u) (hn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    (hg : ∀ c : LBond S, SFCov.QGood1 (hS S) S.mT S.k V c.1.1 c.1.2.2 (crd S c.1.1 c.1.2.1))
    (F F' : Module.End ℂ Forms) (hF : ∀ A, F' (AdF1 u A) = AdF1 u (F A)) :
    kerLin (ι := retainedLayerBonds S ΩD) (V := lieCE hG) (retainedLayerGreenKernel hG (ΩD := ΩD) (V.gauge u) F') *
        adLayerL2 hG u hu.mem =
      adLayerL2 hG u hu.mem *
        kerLin (ι := retainedLayerBonds S ΩD) (V := lieCE hG) (retainedLayerGreenKernel hG (ΩD := ΩD) V F) := by
  refine LinearMap.ext fun μ => PiLp.ext fun c => Subtype.ext ?_
  change ((kerApply (retainedLayerGreenKernel hG (ΩD := ΩD) (V.gauge u) F') (adLayerL2 hG u hu.mem μ)).ofLp c : EN) =
    ((adLayerL2 hG u hu.mem (kerApply (retainedLayerGreenKernel hG (ΩD := ΩD) V F) μ)).ofLp c : EN)
  rw [retainedLayerGreenKernel_apply]
  change _ = flat (Ad (SFCov.uC S u c.val)
    (flat.symm ((kerApply (retainedLayerGreenKernel hG (ΩD := ΩD) V F) μ).ofLp c : EN)))
  rw [retainedLayerGreenKernel_apply, unscale_adLayerL2, extend_adLayer,
    SFCov.QseqStar_gauge_loc S V u hu.norm hn hg, hF, SFCov.Qseq_gauge_loc S V u hu.norm hn hg]
  change flat (piProj hG ((c.val.ac : ℂ) • Ad (SFCov.uC S u c.val)
      (Qseq S (fun _ => True) (fun W => LogM (W : Mat)) V (F (QseqStar S (fun _ => True) (fun W => LogM (W : Mat)) V
        (extendLayerData S (retainedLayerUnscale hG μ)))) c.val))) =
    flat (Ad (SFCov.uC S u c.val) (flat.symm (flat (piProj hG ((c.val.ac : ℂ) •
      Qseq S (fun _ => True) (fun W => LogM (W : Mat)) V (F (QseqStar S (fun _ => True) (fun W => LogM (W : Mat)) V
        (extendLayerData S (retainedLayerUnscale hG μ)))) c.val)))))
  rw [LinearEquiv.symm_apply_apply, ← Ad_smul, proj_Ad hG (U := SFCov.uC S u c.val) (hu.mem _)]

/-- `Ring.inverse` commutes with the conjugation by an invertible element. -/
lemma ring_inverse_conj {R : Type*} [MonoidWithZero R] (T T' K : R) (h1 : T' * T = 1) (h2 : T * T' = 1) :
    Ring.inverse (T * K * T') = T * Ring.inverse K * T' := by
  by_cases hK : IsUnit K
  · obtain ⟨k, rfl⟩ := hK
    let t : Rˣ := ⟨T, T', h2, h1⟩
    have e : T * (k : R) * T' = ((t * k * t⁻¹ : Rˣ) : R) := by simp [t]
    rw [e, Ring.inverse_unit, Ring.inverse_unit]
    simp [t, mul_assoc]
  · have hK' : ¬IsUnit (T * K * T') := fun h => hK (by
      have hT' : IsUnit T' := ⟨⟨T', T, h1, h2⟩, rfl⟩
      have hT : IsUnit T := ⟨⟨T, T', h2, h1⟩, rfl⟩
      have h3 : IsUnit (T' * (T * K * T') * T) := IsUnit.mul (IsUnit.mul hT' h) hT
      have e : T' * (T * K * T') * T = K := by
        simp only [← mul_assoc, h1, one_mul]; rw [mul_assoc, h1, mul_one]
      rwa [e] at h3)
    rw [Ring.inverse_non_unit _ hK', Ring.inverse_non_unit _ hK]
    simp

/-- **The layer solve is covariant**. -/
theorem layerGreenSolve_gauge {V : Config N (SequenceAverages.N0 S)} {u : Site (SequenceAverages.N0 S) → GLN}
    (hu : GaugeCovHyp G V u) (huG' : ∀ x, (u x)⁻¹ ∈ G.complexified)
    (hn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    (hg : ∀ c : LBond S, SFCov.QGood1 (hS S) S.mT S.k V c.1.1 c.1.2.2 (crd S c.1.1 c.1.2.1))
    (F F' : Module.End ℂ Forms) (hF : ∀ A, F' (AdF1 u A) = AdF1 u (F A)) (ν : retainedLayerBonds S ΩD → Mat) :
    retainedLayerGreenSolve hG (ΩD := ΩD) (V.gauge u) F' (adLayer u ν) =
      adLayer u (retainedLayerGreenSolve hG (ΩD := ΩD) V F ν) := by
  set T := adLayerL2 (ΩD := ΩD) hG u hu.mem
  set T' := adLayerL2 (ΩD := ΩD) hG (fun x => (u x)⁻¹) huG'
  set KL := kerLin (ι := retainedLayerBonds S ΩD) (V := lieCE hG) (retainedLayerGreenKernel hG (ΩD := ΩD) V F)
  set K'L := kerLin (ι := retainedLayerBonds S ΩD) (V := lieCE hG)
    (retainedLayerGreenKernel hG (ΩD := ΩD) (V.gauge u) F')
  have h1 : T' * T = 1 := adLayerL2_inv_mul hG u hu.mem huG'
  have h2 : T * T' = 1 := adLayerL2_mul_inv hG u hu.mem huG'
  have hK : K'L * T = T * KL := kerLin_layer_gauge hG (ΩD := ΩD) hu hn hg F F' hF
  have hK' : K'L = T * KL * T' := by rw [← hK, mul_assoc, h2, mul_one]
  have hinv : Ring.inverse K'L = T * Ring.inverse KL * T' := by rw [hK']; exact ring_inverse_conj T T' KL h1 h2
  show retainedLayerUnscale hG (Ring.inverse K'L (retainedLayerScale hG (adLayer u ν))) =
    adLayer u (retainedLayerUnscale hG (Ring.inverse KL (retainedLayerScale hG ν)))
  rw [hinv, scale_adLayer hG u hu.mem]
  rw [show (T * Ring.inverse KL * T') (T (retainedLayerScale hG ν)) =
      T (Ring.inverse KL ((T' * T) (retainedLayerScale hG ν))) from rfl, h1]
  exact unscale_adLayerL2 hG u hu.mem _

/-- **The layer inverse is covariant**: if `F` is covariant, then
`(Q_{V^u}F'Q^*_{V^u})^{-1}_{layer}(Ad_{u(c₋)}ν) = Ad_{u(c₋)}(QFQ^*)^{-1}_{layer}ν` (`retainedLayerInverseL_apply`,
`layerGreenSolve_gauge`, `extend_adLayer`). -/
theorem layerInverse_gauge {V : Config N (SequenceAverages.N0 S)} {u : Site (SequenceAverages.N0 S) → GLN}
    (hu : GaugeCovHyp G V u) (huG' : ∀ x, (u x)⁻¹ ∈ G.complexified)
    (hn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    (hg : ∀ c : LBond S, SFCov.QGood1 (hS S) S.mT S.k V c.1.1 c.1.2.2 (crd S c.1.1 c.1.2.1))
    (F F' : Module.End ℂ Forms) (hF : ∀ A, F' (AdF1 u A) = AdF1 u (F A)) (ν : LBond S → Mat) :
    retainedLayerInverseL hG ΩD (V.gauge u) F' (fun c => Ad (SFCov.uC S u c) (ν c)) =
      fun c => Ad (SFCov.uC S u c) (retainedLayerInverseL hG ΩD V F ν c) := by
  funext c
  rw [retainedLayerInverseL_apply, retainedLayerInverseL_apply]
  have e : (fun p : retainedLayerBonds S ΩD => Ad (SFCov.uC S u p.val) (ν p.val)) =
      adLayer u (fun p : retainedLayerBonds S ΩD => ν p.val) := rfl
  rw [e, layerGreenSolve_gauge hG hu huG' hn hg F F' hF, extend_adLayer]

/-- **The response `H(F) = F Q^*(QFQ^*)^{-1}_{layer}` is covariant**: `H(F')(Ad_{u(c₋)}ν) = Ad_u H(F)ν` (this is
`H_π` for `F = G_π` and `H₁` for `F = G₁`). -/
theorem layerResponse_gauge {V : Config N (SequenceAverages.N0 S)} {u : Site (SequenceAverages.N0 S) → GLN}
    (hu : GaugeCovHyp G V u) (huG' : ∀ x, (u x)⁻¹ ∈ G.complexified)
    (hn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    (hg : ∀ c : LBond S, SFCov.QGood1 (hS S) S.mT S.k V c.1.1 c.1.2.2 (crd S c.1.1 c.1.2.1))
    (F F' : Module.End ℂ Forms) (hF : ∀ A, F' (AdF1 u A) = AdF1 u (F A)) (ν : LBond S → Mat) :
    F' (QseqStar S (fun _ => True) (fun W => LogM (W : Mat)) (V.gauge u)
        (retainedLayerInverseL hG ΩD (V.gauge u) F' (fun c => Ad (SFCov.uC S u c) (ν c)))) =
      AdF1 u (F (QseqStar S (fun _ => True) (fun W => LogM (W : Mat)) V (retainedLayerInverseL hG ΩD V F ν))) := by
  rw [layerInverse_gauge hG hu huG' hn hg F F' hF ν, SFCov.QseqStar_gauge_loc S V u hu.norm hn hg, hF]

end Layer

/-! ### G2: the first-order correction `Δ_π` and `G_π`, `H_π` -/

/-- **`symOp` commutes with a change of variables preserving both forms**. -/
lemma symOp_conj {E : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    (BE : LinearMap.BilinForm ℂ E) (hE : BE.Nondegenerate)
    (β β' : LinearMap.BilinForm ℂ E) (T T' : E →ₗ[ℂ] E) (hTT : ∀ x, T (T' x) = x)
    (hBE : ∀ x y, BE (T x) (T y) = BE x y) (hβ : ∀ x y, β' (T x) (T y) = β x y) (A : E) :
    symOp BE hE β' (T A) = T (symOp BE hE β A) := by
  rw [← sub_eq_zero]
  refine hE.1 _ fun y => ?_
  rw [← hTT y, LinearMap.map_sub₂, symOp_spec, hBE, symOp_spec, hβ, hβ, sub_self]

/-- The defect `𝒟₁` is covariant. -/
lemma defect1_gauge (V : Config N (SequenceAverages.N0 S)) (u : Site (SequenceAverages.N0 S) → GLN)
    (l : Form0 N (SequenceAverages.N0 S)) (B : Forms) :
    defect1 (V.gauge u) (AdF0 u l) (AdF1 u B) = AdF1 u (defect1 V l B) := by
  funext μ x
  simp only [defect1, LinearMap.mk₂_apply, AdF0, AdF1, Config.gauge]
  rw [Ad_gauge, SFCov.brk_Ad, SFCov.brk_Ad, ← Ad_smul, ← Ad_smul, ← Ad_sub]

/-- The defect `𝒟₃` is covariant. -/
lemma defect3_gauge (V : Config N (SequenceAverages.N0 S)) (u : Site (SequenceAverages.N0 S) → GLN)
    (l l' : Form0 N (SequenceAverages.N0 S)) :
    defect3 (aC S) (V.gauge u) (AdF0 u l) (AdF0 u l') = AdF1 u (defect3 (aC S) V l l') := by
  funext μ x
  simp only [defect3, LinearMap.mk₂_apply, AdF0, AdF1]
  rw [show D0 (aC S) (V.gauge u) (AdF0 u l') μ x = Ad (u x) (D0 (aC S) V l' μ x) from
    congrFun (congrFun (D0_gauge (aC S) V u l') μ) x, SFCov.brk_Ad, ← Ad_smul, ← Ad_neg]

/-- The bilinear defect of the gauge function (the body of `deltaPiFor`). -/
def gaugeDefectFor' (d : Data S N) (Λ : Forms →ₗ[ℂ] Form0 N (SequenceAverages.N0 S)) :
    Forms →ₗ[ℂ] Forms →ₗ[ℂ] Forms :=
  (defect1 d.U).compl₁₂ Λ LinearMap.id + (defect3 (aC S) d.U).compl₁₂ Λ Λ

/-- The bilinear form of `deltaPiFor`. -/
def betaPiFor' (d : Data S N) (Λ : Forms →ₗ[ℂ] Form0 N (SequenceAverages.N0 S)) : LinearMap.BilinForm ℂ Forms :=
  (gaugeDefectFor' d Λ).compr₂ ((ConcretePairing.pairForm1 (aC S)).flip d.J)

lemma deltaPiFor_eq' (d : Data S N) (Λ : Forms →ₗ[ℂ] Form0 N (SequenceAverages.N0 S)) :
    deltaPiFor S d Λ = symOp (ConcretePairing.pairForm1 (aC S))
      (ConcretePairing.pairForm1_nondegenerate (a0_pos S)) (betaPiFor' d Λ) := rfl

/-- **`Δ_π` is covariant**: `Δ_π(V^u, Ad_uJ)(Ad_uA) = Ad_uΔ_π(V, J)A` (`deltaPiFor` is `symOp` of the pairing of the
defect of the gauge function with `J`; the defects, the gauge function and the pairing are covariant). -/
lemma dirichletDeltaPi_gauge {V : Config N (SequenceAverages.N0 S)} {u : Site (SequenceAverages.N0 S) → GLN}
    (hu : GaugeCovHyp G V u) (ΩD : Set (Tor (ellT S.L S.mT))) (J : Forms) (A : Forms) :
    dirichletDeltaPi S hG data[V.gauge u, AdF1 u J, ΩD] (AdF1 u A) =
      AdF1 u (dirichletDeltaPi S hG data[V, J, ΩD] A) := by
  rw [dirichletDeltaPi, dirichletDeltaPi, deltaPiFor_eq', deltaPiFor_eq']
  refine symOp_conj _ _ _ _ (SFCov.AdL1 S u) (SFCov.AdL1 S (fun x => (u x)⁻¹)) (fun x => ?_)
    (fun x y => SFBounds.pairForm1_AdF1 _ u x y) (fun x y => ?_) A
  · change AdF1 u (AdF1 (fun x => (u x)⁻¹) x) = x
    funext μ z
    simp only [AdF1]
    rw [← Ad_mul, mul_inv_cancel, Ad_one]
  · change ConcretePairing.pairForm1 (aC S) (gaugeDefectFor' data[V.gauge u, AdF1 u J, ΩD]
      (dirichletGaugeFunction S hG data[V.gauge u, AdF1 u J, ΩD]) (AdF1 u x) (AdF1 u y)) (AdF1 u J) =
      ConcretePairing.pairForm1 (aC S) (gaugeDefectFor' data[V, J, ΩD] (dirichletGaugeFunction S hG data[V, J, ΩD])
        x y) J
    simp only [gaugeDefectFor', LinearMap.add_apply, LinearMap.compl₁₂_apply, LinearMap.id_apply]
    rw [dirichletGaugeFunction_gauge hG hu ΩD J (AdF1 u J) x, dirichletGaugeFunction_gauge hG hu ΩD J (AdF1 u J) y]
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

/-- **`G_π` is covariant**: `G_π(V^u, Ad_uJ)(Ad_uA) = Ad_uG_π(V, J)A` (`cinv_conj` with `π` and `Δ_A − Δ_π`
covariant: `piF1_AdL1`, `DeltaAD_gauge_loc`, `dirichletDeltaPi_gauge`). -/
lemma dirichletGpi_gauge {V : Config N (SequenceAverages.N0 S)} {u : Site (SequenceAverages.N0 S) → GLN}
    (hu : GaugeCovHyp G V u) (hn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    (hg : ∀ c : LBond S, SFCov.QGood1 (hS S) S.mT S.k V c.1.1 c.1.2.2 (crd S c.1.1 c.1.2.1))
    (ΩD : Set (Tor (ellT S.L S.mT))) (J : Forms) (A : Forms) :
    dirichletGpi S hG data[V.gauge u, AdF1 u J, ΩD] (AdF1 u A) = AdF1 u (dirichletGpi S hG data[V, J, ΩD] A) := by
  have hT : (DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat)) (V.gauge u) 1 (S.ef ⁻¹' ΩD) (aC_ne S) -
      dirichletDeltaPi S hG data[V.gauge u, AdF1 u J, ΩD]) * SFCov.AdL1 S u =
      SFCov.AdL1 S u * (DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat)) V 1 (S.ef ⁻¹' ΩD) (aC_ne S) -
        dirichletDeltaPi S hG data[V, J, ΩD]) := by
    rw [sub_mul, mul_sub, SFBounds.DeltaAD_gauge_loc S hG V u hu.mem hu.norm hn hg hu.good 1 _ (aC_ne S)]
    congr 1
    exact LinearMap.ext fun A => dirichletDeltaPi_gauge hG hu ΩD J A
  exact SFCov.cinv_conj (piF1 hG (S.ef ⁻¹' ΩD)) _ _ (SFCov.AdL1 S u) (SFCov.AdL1 S (fun x => (u x)⁻¹))
    (SFCov.AdL1_mul_inv S u) (SFCov.AdL1_inv_mul S u) (SFBounds.piF1_AdL1 S hG (S.ef ⁻¹' ΩD) u hu.mem) hT A

/-- **`H_π` is covariant**: `H_π(V^u, Ad_uJ)(Ad_{u(c₋)}ν) = Ad_uH_π(V, J)ν`. -/
lemma dirichletHpi_gauge {V : Config N (SequenceAverages.N0 S)} {u : Site (SequenceAverages.N0 S) → GLN}
    (hu : GaugeCovHyp G V u) (huG' : ∀ x, (u x)⁻¹ ∈ G.complexified)
    (hn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    (hg : ∀ c : LBond S, SFCov.QGood1 (hS S) S.mT S.k V c.1.1 c.1.2.2 (crd S c.1.1 c.1.2.1))
    (ΩD : Set (Tor (ellT S.L S.mT))) (J : Forms) (ν : LBond S → Mat) :
    dirichletHpi hG ΩD (V.gauge u) (AdF1 u J) (fun c => Ad (SFCov.uC S u c) (ν c)) =
      AdF1 u (dirichletHpi hG ΩD V J ν) := by
  show dirichletGpi S hG data[V.gauge u, AdF1 u J, ΩD] (QseqStar S (fun _ => True) (fun W => LogM (W : Mat))
      (V.gauge u) (retainedLayerInverseL hG ΩD (V.gauge u) (dirichletGpi S hG data[V.gauge u, AdF1 u J, ΩD])
        (fun c => Ad (SFCov.uC S u c) (ν c)))) =
    AdF1 u (dirichletGpi S hG data[V, J, ΩD] (QseqStar S (fun _ => True) (fun W => LogM (W : Mat)) V
      (retainedLayerInverseL hG ΩD V (dirichletGpi S hG data[V, J, ΩD]) ν)))
  exact layerResponse_gauge hG hu huG' hn hg (dirichletGpi S hG data[V, J, ΩD])
    (dirichletGpi S hG data[V.gauge u, AdF1 u J, ΩD]) (fun A => dirichletGpi_gauge hG hu hn hg ΩD J A) ν

/-- `Ad_{u(c₋)}` preserves the pairing of the layer data. -/
lemma pairLB_Ad (u : Site (SequenceAverages.N0 S) → GLN) (μ ν : LBond S → Mat) :
    pairLB S N (fun c => Ad (SFCov.uC S u c) (μ c)) (fun c => Ad (SFCov.uC S u c) (ν c)) = pairLB S N μ ν :=
  CoreLean.SFCov.wpair_Ad _ _ μ ν

/-- **The transposed current is covariant**: `(H_π^T J)(V^u, Ad_uJ) = Ad_{u(c₋)}(H_π^TJ)(V, J)` (`transpose_spec`,
`dirichletHpi_gauge`, the invariance of both pairings). -/
lemma dirichletHpiTransposeCurrent_gauge {V : Config N (SequenceAverages.N0 S)}
    {u : Site (SequenceAverages.N0 S) → GLN}
    (hu : GaugeCovHyp G V u) (huG' : ∀ x, (u x)⁻¹ ∈ G.complexified)
    (hn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    (hg : ∀ c : LBond S, SFCov.QGood1 (hS S) S.mT S.k V c.1.1 c.1.2.2 (crd S c.1.1 c.1.2.1))
    (ΩD : Set (Tor (ellT S.L S.mT))) (J : Forms) :
    dirichletHpiTransposeCurrent hG ΩD (V.gauge u) (AdF1 u J) =
      fun c => Ad (SFCov.uC S u c) (dirichletHpiTransposeCurrent hG ΩD V J c) := by
  rw [← sub_eq_zero]
  refine (pairLB_nondegenerate S N).1 _ fun ν => ?_
  -- write `ν = Ad_u ν'`
  set ν' : LBond S → Mat := fun c => Ad (SFCov.uC S u c)⁻¹ (ν c) with hν'
  have hνν : ν = fun c => Ad (SFCov.uC S u c) (ν' c) := by
    funext c; simp only [hν', ← Ad_mul, mul_inv_cancel, Ad_one]
  rw [hνν, LinearMap.map_sub₂]
  simp only [dirichletHpiTransposeCurrent]
  rw [ConcretePairing.transpose_spec, dirichletHpi_gauge hG hu huG' hn hg ΩD J ν', pairLB_Ad,
    ConcretePairing.transpose_spec, SFBounds.pairForm1_AdF1, sub_self]

end WalkLocal
end CoreLean

end
