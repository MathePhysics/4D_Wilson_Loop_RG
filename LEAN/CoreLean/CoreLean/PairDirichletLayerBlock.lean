module

public import CoreLean.BlockFormWideDirichlet
public import CoreLean.ConcreteAverageWeighted
public import CoreLean.GaugeCoercive

@[expose] public section

/-! The scaled layer block on the retained bonds of the Dirichlet domain. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceIndex SequenceAverages ConcretePairing BlockFormDirichlet
open Matrix
open scoped Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "EN" => EuclideanSpace ℂ (Fin N × Fin N)
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
local notation "Q[" U "]" => Qseq S (fun _ => True) logM U
local notation "Qs[" U "]" => QseqStar S (fun _ => True) logM U

def projectFlatL {G : GaugeGroup N} (hG : G.LieInput) : Mat →ₗ[ℂ] lieCE hG where
  toFun X := ⟨flat (piProj hG X), (mem_lieCE hG).mpr (proj_mem hG X)⟩
  map_add' X Y := by apply Subtype.ext; simp only [proj_add, map_add, Submodule.coe_add]
  map_smul' a X := by apply Subtype.ext; simp only [proj_smul, map_smul, Submodule.coe_smul, RingHom.id_apply]

def layerLieMatrixL {G : GaugeGroup N} (hG : G.LieInput) : lieCE hG →ₗ[ℂ] Mat :=
  flat.symm.toLinearMap ∘ₗ (lieCE hG).subtype

/-- The matrix at a layer bond, after undoing the input scaling in the
physical pairings. -/
def retainedLayerUnscale {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT S.L S.mT))} (μ : L2 (retainedLayerBonds S ΩD) (lieCE hG))
    (c : retainedLayerBonds S ΩD) : Mat :=
  (((c.val.ac ^ 3)⁻¹ : ℝ) : ℂ) • flat.symm (μ.ofLp c : EN)

/-- Scale a physical right-hand side by its layer spacing and place it
in the complexified Lie algebra. -/
def retainedLayerScale {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT S.L S.mT))} (ν : retainedLayerBonds S ΩD → Mat) :
    L2 (retainedLayerBonds S ΩD) (lieCE hG) :=
  WithLp.toLp 2 fun c => projectFlatL hG ((c.val.ac : ℂ) • ν c)

theorem retainedLayerScale_norm_le {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT S.L S.mT))} (ν : retainedLayerBonds S ΩD → Mat)
    (c : retainedLayerBonds S ΩD) :
    ‖(retainedLayerScale hG ν).ofLp c‖ ≤ Real.sqrt N * (c.val.ac * ‖ν c‖) := by
  let X := (c.val.ac : ℂ) • ν c
  change ‖flat (piProj hG X)‖ ≤ _
  rw [norm_flat]
  calc
    _ ≤ Real.sqrt N * hs X := mul_le_mul_of_nonneg_left (hs_proj_le hG X) (Real.sqrt_nonneg _)
    _ ≤ Real.sqrt N * ‖X‖ :=
      mul_le_mul_of_nonneg_left (hs_le_opNorm (NeZero.pos N) X) (Real.sqrt_nonneg _)
    _ = _ := by simp [X, norm_smul, Complex.norm_real, abs_of_pos c.val.ac_pos]

theorem retainedLayerUnscale_norm_le {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT S.L S.mT))} (u : L2 (retainedLayerBonds S ΩD) (lieCE hG))
    (c : retainedLayerBonds S ΩD) :
    c.val.ac ^ 3 * ‖retainedLayerUnscale hG u c‖ ≤ ‖u.ofLp c‖ := by
  rw [retainedLayerUnscale, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg c.val.ac_pos.le _)), ← mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero _ c.val.ac_pos.ne'), one_mul]
  have h := opNorm_le_sqrt_mul_hs (flat.symm (u.ofLp c : EN))
  rw [← norm_flat, LinearEquiv.apply_symm_apply] at h
  exact h

/-- The supported layer kernel in the Hilbert space of the complexified
Lie algebra. The two physical spacings are the output spacing and the
inverse cube of the input spacing. -/
def retainedLayerGreenKernel {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT S.L S.mT))} (U : Config N (SequenceAverages.N0 S))
    (F : Module.End ℂ Forms) (c p : retainedLayerBonds S ΩD) : lieCE hG →L[ℂ] lieCE hG := by
  classical
  exact LinearMap.toContinuousLinearMap (projectFlatL hG ∘ₗ
    (((c.val.ac * (p.val.ac ^ 3)⁻¹ : ℝ) : ℂ) •
      ((LinearMap.proj c.val) ∘ₗ Q[U] ∘ₗ F ∘ₗ Qs[U] ∘ₗ
        LinearMap.single ℂ (fun _ : LBond S => Mat) p.val)) ∘ₗ layerLieMatrixL hG)

/-- The matrix underlying the Hilbert kernel entry is the supported
physical scaled entry, projected to the complexified Lie algebra. -/
theorem retainedLayerGreenKernel_matrix {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT S.L S.mT))} (U : Config N (SequenceAverages.N0 S))
    (F : Module.End ℂ Forms) (c p : retainedLayerBonds S ΩD) (Z : lieCE hG) :
    flat.symm (retainedLayerGreenKernel hG U F c p Z : EN) =
      piProj hG (scaledLayerAverageGreenEntry S U F c.val p.val (flat.symm (Z : EN))) := by
  classical
  change flat.symm (flat (piProj hG _)) = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

open scoped Classical in
private theorem extendLayerUnscale_eq_sum {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT S.L S.mT))} (μ : L2 (retainedLayerBonds S ΩD) (lieCE hG)) :
    extendLayerData S (retainedLayerUnscale hG μ) =
      ∑ p : retainedLayerBonds S ΩD, (((p.val.ac ^ 3)⁻¹ : ℝ) : ℂ) •
        (Pi.single p.val (flat.symm (μ.ofLp p : EN)) : LBond S → Mat) := by
  classical
  funext c
  simp only [Finset.sum_apply, Pi.smul_apply, extendLayerData]
  by_cases hc : c ∈ retainedLayerBonds S ΩD
  · let p : retainedLayerBonds S ΩD := ⟨c, hc⟩
    rw [dif_pos hc, Finset.sum_eq_single_of_mem p (Finset.mem_univ _)]
    · simp [p, retainedLayerUnscale]
    · intro j _ hj
      have hn : c ≠ j.val := fun he => hj (Subtype.ext he.symm)
      rw [Pi.single_eq_of_ne hn, smul_zero]
  · rw [dif_neg hc]
    symm
    refine Finset.sum_eq_zero fun j _ => ?_
    have hn : c ≠ j.val := fun he => hc (he.symm ▸ j.property)
    rw [Pi.single_eq_of_ne hn, smul_zero]

-- Sum the single entries before applying the fixed output projection.
/-- Kernel application agrees with restricting the actual physical
block operator after extending and scaling the layer data. -/
theorem retainedLayerGreenKernel_apply {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT S.L S.mT))} (U : Config N (SequenceAverages.N0 S))
    (F : Module.End ℂ Forms) (μ : L2 (retainedLayerBonds S ΩD) (lieCE hG))
    (c : retainedLayerBonds S ΩD) :
    (kerApply (retainedLayerGreenKernel hG U F) μ).ofLp c =
      projectFlatL hG ((c.val.ac : ℂ) •
        Q[U] (F (Qs[U] (extendLayerData S (retainedLayerUnscale hG μ)))) c.val) := by
  classical
  rw [kerApply_apply, extendLayerUnscale_eq_sum, map_sum, map_sum, map_sum, Finset.sum_apply, Finset.smul_sum, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  change projectFlatL hG (((c.val.ac * (p.val.ac ^ 3)⁻¹ : ℝ) : ℂ) •
    Q[U] (F (Qs[U] (Pi.single p.val (flat.symm (μ.ofLp p : EN))))) c.val) = _
  simp only [map_smul, Pi.smul_apply, smul_smul, Complex.ofReal_mul]

/-- On real retained data the physical lower bound is the Hilbert
coercivity bound of the scaled layer kernel. -/
theorem retainedLayerGreenKernel_coercive_of_real {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT S.L S.mT))} (U : Config N (SequenceAverages.N0 S))
    (F : Module.End ℂ Forms) {γ : ℝ}
    (hPos : ∀ ν : retainedLayerBonds S ΩD → Mat, (∀ c, ν c ∈ G.lie) →
      γ * (∑ c : retainedLayerBonds S ΩD, c.val.ac ^ 6 * hs2 (ν c)) ≤
        (pairLB S N (extendLayerData S ν) (Q[U] (F (Qs[U] (extendLayerData S ν))))).re)
    (μ : L2 (retainedLayerBonds S ΩD) (lieCE hG)) (hμ : ∀ c, μ.ofLp c ∈ lieW hG) :
    γ * ‖μ‖ ^ 2 ≤ RCLike.re (inner ℂ μ (kerApply (retainedLayerGreenKernel hG U F) μ)) := by
  classical
  let ν := retainedLayerUnscale hG μ
  let v := extendLayerData S ν
  let A := Q[U] (F (Qs[U] v))
  have hν (p : retainedLayerBonds S ΩD) : ν p ∈ G.lie :=
    G.smul_mem_lie (hμ p) _
  have hScale (p : retainedLayerBonds S ΩD) :
      flat.symm (μ.ofLp p : EN) = (((p.val.ac ^ 3 : ℝ) : ℂ)) • ν p := by
    have ha : p.val.ac ^ 3 ≠ 0 := pow_ne_zero _ p.val.ac_pos.ne'
    dsimp only [ν, retainedLayerUnscale]
    rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ ha, Complex.ofReal_one, one_smul]
  have hNorm : ‖μ‖ ^ 2 = (N : ℝ) * ∑ p : retainedLayerBonds S ΩD, p.val.ac ^ 6 * hs2 (ν p) := by
    rw [norm_sq_L2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    change ‖(μ.ofLp p : EN)‖ ^ 2 = _
    have he : (μ.ofLp p : EN) = flat (((p.val.ac ^ 3 : ℝ) : ℂ) • ν p) := by
      rw [← hScale, LinearEquiv.apply_symm_apply]
    rw [he, norm_flat, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), hs_sq, RegularAverages.hs2_smul,
      Complex.norm_real, Real.norm_of_nonneg (pow_nonneg p.val.ac_pos.le _)]
    ring
  have hInner :
      inner ℂ μ (kerApply (retainedLayerGreenKernel hG U F) μ) = (N : ℂ) * pairLB S N v A := by
    rw [PiLp.inner_apply]
    have hi (p : retainedLayerBonds S ΩD) :
        inner ℂ (μ.ofLp p) ((kerApply (retainedLayerGreenKernel hG U F) μ).ofLp p) =
          (N : ℂ) * ((p.val.ac ^ 4 : ℝ) : ℂ) * ntr (ν p * A p.val) := by
      rw [retainedLayerGreenKernel_apply, Submodule.coe_inner]
      change inner ℂ (μ.ofLp p : EN) (flat (piProj hG ((p.val.ac : ℂ) • A p.val))) = _
      let W := flat.symm (μ.ofLp p : EN)
      let X := (p.val.ac : ℂ) • A p.val
      have hW : W ∈ G.lieC := (mem_lieCE' hG).mp (μ.ofLp p).property
      have hOrth := proj_orth hG X hW
      rw [Matrix.mul_sub, ntr_sub] at hOrth
      have hTrace : ntr (Wᴴ * piProj hG X) = ntr (Wᴴ * X) :=
        (sub_eq_zero.mp hOrth).symm
      have he : (μ.ofLp p : EN) = flat W := (LinearEquiv.apply_symm_apply _ _).symm
      rw [he, inner_flat_ntr, hTrace]
      dsimp only [W, X]
      rw [hScale, Matrix.conjTranspose_smul,
        show star (((p.val.ac ^ 3 : ℝ)) : ℂ) = (((p.val.ac ^ 3 : ℝ)) : ℂ) by simp, (hν p).1,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, ntr_smul, ← Complex.ofReal_mul,
        ← pow_succ] <;> ring
    simp only [hi, mul_assoc]
    rw [← Finset.mul_sum]
    congr 1
    change ∑ p : retainedLayerBonds S ΩD, ((p.val.ac ^ 4 : ℝ) : ℂ) * ntr (ν p * A p.val) =
      ∑ c : LBond S, ((c.ac ^ 4 : ℝ) : ℂ) * ntr (v c * A c)
    have hsupport : (∑ c : LBond S, ((c.ac ^ 4 : ℝ) : ℂ) * ntr (v c * A c)) =
        ∑ c ∈ Finset.univ.filter (· ∈ retainedLayerBonds S ΩD),
          ((c.ac ^ 4 : ℝ) : ℂ) * ntr (v c * A c) := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro c _ hc
      have hn : c ∉ retainedLayerBonds S ΩD := by simpa using hc
      rw [show v c = 0 from extendLayerData_zero S ν hn]
      simp [ntr]
    rw [hsupport]
    symm
    calc
      _ = ∑ c : retainedLayerBonds S ΩD, ((c.val.ac ^ 4 : ℝ) : ℂ) * ntr (v c.val * A c.val) :=
        Finset.sum_subtype _ (fun c => by simp) _
      _ = _ := by
        apply Finset.sum_congr rfl
        intro c _
        simp [v, extendLayerData, c.property]
  rw [hNorm, hInner]
  change γ * ((N : ℝ) * _) ≤ Complex.re ((N : ℂ) * pairLB S N v A)
  rw [show (N : ℂ) = ((N : ℝ) : ℂ) by norm_cast, Complex.re_ofReal_mul, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hPos ν hν) (Nat.cast_nonneg N)

/-- Reality on the retained Lie algebra lifts the physical lower
bound to complex coercivity of the actual supported kernel. -/
theorem retainedLayerGreenKernel_coercive {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT S.L S.mT))} (U : Config N (SequenceAverages.N0 S))
    (F : Module.End ℂ Forms) {γ : ℝ}
    (hReal : ∀ ν : retainedLayerBonds S ΩD → Mat, (∀ c, ν c ∈ G.lie) →
      ∀ c : retainedLayerBonds S ΩD, Q[U] (F (Qs[U] (extendLayerData S ν))) c.val ∈ G.lie)
    (hPos : ∀ ν : retainedLayerBonds S ΩD → Mat, (∀ c, ν c ∈ G.lie) →
      γ * (∑ c : retainedLayerBonds S ΩD, c.val.ac ^ 6 * hs2 (ν c)) ≤
        (pairLB S N (extendLayerData S ν) (Q[U] (F (Qs[U] (extendLayerData S ν))))).re)
    (μ : L2 (retainedLayerBonds S ΩD) (lieCE hG)) :
    γ * ‖μ‖ ^ 2 ≤ RCLike.re (inner ℂ μ (kerApply (retainedLayerGreenKernel hG U F) μ)) := by
  classical
  refine coercive_lie hG (retainedLayerGreenKernel hG U F) ?_
    (fun v hv => retainedLayerGreenKernel_coercive_of_real hG U F hPos v hv) μ
  intro v hv c
  have hν (p : retainedLayerBonds S ΩD) : retainedLayerUnscale hG v p ∈ G.lie :=
    G.smul_mem_lie (hv p) _
  have hY := G.smul_mem_lie (hReal (retainedLayerUnscale hG v) hν c) c.val.ac
  rw [retainedLayerGreenKernel_apply]
  change flat.symm (flat (piProj hG _)) ∈ G.lie
  rw [LinearEquiv.symm_apply_apply, RelativeAverage.piProj_self hG (GaugeGroup.lie_subset_lieC hY)]
  exact hY

/-- Linear scaling of the right-hand side of the retained layer problem. -/
def retainedLayerScaleL {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT S.L S.mT))} :
    (retainedLayerBonds S ΩD → Mat) →ₗ[ℂ] L2 (retainedLayerBonds S ΩD) (lieCE hG) where
  toFun := retainedLayerScale hG
  map_add' ν η := by
    ext c
    simp only [retainedLayerScale, WithLp.ofLp_add, WithLp.ofLp_toLp, Pi.add_apply,
      smul_add, map_add]
  map_smul' t ν := by
    ext c
    simp only [retainedLayerScale, WithLp.ofLp_smul, WithLp.ofLp_toLp, Pi.smul_apply,
      smul_comm (↑(c.val.ac) : ℂ) t, map_smul, RingHom.id_apply]

/-- Linear conversion of a scaled solution back to the physical layer data. -/
def retainedLayerUnscaleL {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT S.L S.mT))} :
    L2 (retainedLayerBonds S ΩD) (lieCE hG) →ₗ[ℂ] (retainedLayerBonds S ΩD → Mat) where
  toFun := retainedLayerUnscale hG
  map_add' u v := by
    funext c
    simp only [retainedLayerUnscale, WithLp.ofLp_add, Pi.add_apply, Submodule.coe_add,
      map_add, smul_add]
  map_smul' t u := by
    funext c
    simp only [retainedLayerUnscale, WithLp.ofLp_smul, Pi.smul_apply, Submodule.coe_smul,
      map_smul, smul_comm (↑((c.val.ac ^ 3)⁻¹) : ℂ) t, RingHom.id_apply]

/-- The physical layer solution, with the right-hand side compressed to
the complexified Lie algebra. -/
def retainedLayerGreenSolve {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT S.L S.mT))} (U : Config N (SequenceAverages.N0 S))
    (F : Module.End ℂ Forms) :
    Module.End ℂ (retainedLayerBonds S ΩD → Mat) :=
  retainedLayerUnscaleL hG ∘ₗ Ring.inverse (kerLin (retainedLayerGreenKernel hG U F)) ∘ₗ
    retainedLayerScaleL hG

@[simp] theorem retainedLayerGreenSolve_apply {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT S.L S.mT))} (U : Config N (SequenceAverages.N0 S))
    (F : Module.End ℂ Forms) (ν : retainedLayerBonds S ΩD → Mat) :
    retainedLayerGreenSolve hG U F ν = retainedLayerUnscale hG
      (Ring.inverse (kerLin (retainedLayerGreenKernel hG U F)) (retainedLayerScale hG ν)) := rfl

theorem retainedLayerUnscale_mem {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT S.L S.mT))} (u : L2 (retainedLayerBonds S ΩD) (lieCE hG))
    (c : retainedLayerBonds S ΩD) : retainedLayerUnscale hG u c ∈ G.lieC := by
  have h := (u.ofLp c).property
  rw [← LinearEquiv.apply_symm_apply flat (u.ofLp c : EN), mem_lieCE] at h
  exact (GaugeGroup.lieCSubmodule hG).smul_mem _ h

theorem retainedLayerGreenSolve_projected {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT S.L S.mT))} (U : Config N (SequenceAverages.N0 S))
    (F : Module.End ℂ Forms) (ν : retainedLayerBonds S ΩD → Mat)
    (hU : IsUnit (kerLin (retainedLayerGreenKernel hG U F (ΩD := ΩD))))
    (c : retainedLayerBonds S ΩD) :
    piProj hG (Q[U] (F (Qs[U] (extendLayerData S (retainedLayerGreenSolve hG U F ν)))) c.val) =
      piProj hG (ν c) := by
  let K := retainedLayerGreenKernel hG U F (ΩD := ΩD)
  let u := Ring.inverse (kerLin K) (retainedLayerScale hG ν)
  have hu : kerApply K u = retainedLayerScale hG ν :=
    LinearMap.congr_fun (Ring.mul_inverse_cancel (kerLin K) hU) _
  have hc := congrArg (fun z : L2 (retainedLayerBonds S ΩD) (lieCE hG) => z.ofLp c) hu
  change (kerApply (retainedLayerGreenKernel hG U F) u).ofLp c = _ at hc
  rw [retainedLayerGreenKernel_apply] at hc
  have h := congrArg (fun X : lieCE hG => (X : EN)) hc
  change flat (piProj hG ((c.val.ac : ℂ) •
    Q[U] (F (Qs[U] (extendLayerData S (retainedLayerUnscale hG u)))) c.val)) =
    flat (piProj hG ((c.val.ac : ℂ) • ν c)) at h
  simp only [proj_smul] at h
  exact smul_right_injective Mat (Complex.ofReal_ne_zero.mpr c.val.ac_pos.ne') (flat.injective h)

/-- Recover the physical layer equation from its scaled Hilbert equation
when the layer operator preserves the complexified Lie algebra. -/
theorem retainedLayerGreenKernel_solve {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT S.L S.mT))} (U : Config N (SequenceAverages.N0 S))
    (F : Module.End ℂ Forms) (ν : retainedLayerBonds S ΩD → Mat)
    (hν : ∀ c, ν c ∈ G.lieC) (u : L2 (retainedLayerBonds S ΩD) (lieCE hG))
    (hu : kerApply (retainedLayerGreenKernel hG U F) u = retainedLayerScale hG ν)
    (hLie : ∀ c : retainedLayerBonds S ΩD,
      Q[U] (F (Qs[U] (extendLayerData S (retainedLayerUnscale hG u)))) c.val ∈ G.lieC)
    (c : retainedLayerBonds S ΩD) :
    Q[U] (F (Qs[U] (extendLayerData S (retainedLayerUnscale hG u)))) c.val = ν c := by
  let A := Q[U] (F (Qs[U] (extendLayerData S (retainedLayerUnscale hG u)))) c.val
  let a : ℂ := c.val.ac
  have hc := congrArg (fun z : L2 (retainedLayerBonds S ΩD) (lieCE hG) => z.ofLp c) hu
  change (kerApply (retainedLayerGreenKernel hG U F) u).ofLp c = projectFlatL hG (a • ν c) at hc
  rw [retainedLayerGreenKernel_apply] at hc
  change projectFlatL hG (a • A) = projectFlatL hG (a • ν c) at hc
  have hsmul (X : Mat) (hX : X ∈ G.lieC) : a • X ∈ G.lieC :=
    (GaugeGroup.mem_lieCSubmodule hG).mp
      ((GaugeGroup.lieCSubmodule hG).smul_mem _ ((GaugeGroup.mem_lieCSubmodule hG).mpr hX))
  have h := congrArg (fun X : lieCE hG => (X : EN)) hc
  change flat (piProj hG (a • A)) = flat (piProj hG (a • ν c)) at h
  rw [RelativeAverage.piProj_self hG (hsmul A (hLie c)),
    RelativeAverage.piProj_self hG (hsmul (ν c) (hν c))] at h
  exact smul_right_injective Mat (Complex.ofReal_ne_zero.mpr c.val.ac_pos.ne') (flat.injective h)

private theorem projectedLayerEntry_norm_le {G : GaugeGroup N} (hG : G.LieInput)
    (K : lieCE hG →L[ℂ] lieCE hG) (k : Mat → Mat) {B : ℝ} (hB : 0 ≤ B)
    (hMatrix : ∀ Z : lieCE hG, flat.symm (K Z : EN) = piProj hG (k (flat.symm (Z : EN))))
    (hEntry : ∀ Z : Mat, ‖k Z‖ ≤ B * ‖Z‖) :
    ‖K‖ ≤ Real.sqrt N * B := by
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (Real.sqrt_nonneg _) hB)
  intro Z
  let X := flat.symm (Z : EN)
  let Y := k X
  have hX : ‖X‖ ≤ ‖Z‖ := by
    have h := opNorm_le_sqrt_mul_hs X
    rw [← norm_flat, show flat X = (Z : EN) from LinearEquiv.apply_symm_apply _ _] at h
    exact h
  have hY : flat.symm (K Z : EN) = piProj hG Y := hMatrix Z
  have hK : (K Z : EN) = flat (piProj hG Y) := by
    rw [← hY, LinearEquiv.apply_symm_apply]
  change ‖(K Z : EN)‖ ≤ _
  rw [hK, norm_flat]
  calc
    _ ≤ Real.sqrt N * hs Y := mul_le_mul_of_nonneg_left (hs_proj_le hG _) (Real.sqrt_nonneg _)
    _ ≤ Real.sqrt N * ‖Y‖ := mul_le_mul_of_nonneg_left (hs_le_opNorm (NeZero.pos N) _) (Real.sqrt_nonneg _)
    _ ≤ Real.sqrt N * (B * ‖X‖) := mul_le_mul_of_nonneg_left (hEntry X) (Real.sqrt_nonneg _)
    _ ≤ _ := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hX hB) (Real.sqrt_nonneg _)).trans_eq (by ring)

/-- An operator-norm entry bound in the matrix model gives the
corresponding Hilbert entry bound. The output norm conversion costs
one factor of the square root of the matrix size. -/
theorem retainedLayerGreenKernel_norm_le {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT S.L S.mT))} (U : Config N (SequenceAverages.N0 S))
    (F : Module.End ℂ Forms) (c p : retainedLayerBonds S ΩD) {B : ℝ} (hB : 0 ≤ B)
    (hEntry : ∀ Z : Mat, ‖scaledLayerAverageGreenEntry S U F c.val p.val Z‖ ≤ B * ‖Z‖) :
    ‖retainedLayerGreenKernel hG U F c p‖ ≤ Real.sqrt N * B :=
  projectedLayerEntry_norm_le hG _ _ hB (retainedLayerGreenKernel_matrix hG U F c p) hEntry

/-- The same norm conversion for the difference of two retained
kernels, allowing the configuration and Green operator to vary. -/
theorem retainedLayerGreenKernel_sub_norm_le {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT S.L S.mT))} (U V : Config N (SequenceAverages.N0 S))
    (F H : Module.End ℂ Forms) (c p : retainedLayerBonds S ΩD) {B : ℝ} (hB : 0 ≤ B)
    (hEntry : ∀ Z : Mat, ‖scaledLayerAverageGreenEntry S V H c.val p.val Z -
      scaledLayerAverageGreenEntry S U F c.val p.val Z‖ ≤ B * ‖Z‖) :
    ‖retainedLayerGreenKernel hG V H c p - retainedLayerGreenKernel hG U F c p‖ ≤ Real.sqrt N * B := by
  refine projectedLayerEntry_norm_le hG _ _ hB ?_ hEntry
  intro Z
  rw [ContinuousLinearMap.sub_apply, Submodule.coe_sub, map_sub, retainedLayerGreenKernel_matrix,
    retainedLayerGreenKernel_matrix]
  have hproj (X Y : Mat) : piProj hG (X - Y) = piProj hG X - piProj hG Y := by
    have hn := proj_smul hG (-1 : ℂ) Y
    rw [neg_one_smul, neg_one_smul] at hn
    rw [sub_eq_add_neg, proj_add, hn, sub_eq_add_neg]
  rw [hproj]


end

end CoreLean.WalkLocal
