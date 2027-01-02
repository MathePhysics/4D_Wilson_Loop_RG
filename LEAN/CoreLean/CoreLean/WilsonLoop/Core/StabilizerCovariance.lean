module

public import CoreLean.SFDirichletCov
public import CoreLean.SFGaugeTransfer

/-!
# Gauge covariance of the Dirichlet operators under the stabiliser of `𝔤^c`

`thm:propagators`(iii) of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) for the operators
`G'`, `(Q'G'²Q'^*)^{-1}`, `P`, `R`, `Δ_𝖺` and `G` of a Dirichlet domain (`def:dirichlet-domain`) and
a gauge transformation `u` with values in the stabiliser `G.lieCStabilizer` of `𝔤^c`.

Upstream's `SFDirichletCov.lean` has these statements for `u` with values in `G.complexified`, which
contains a connected compact group `G`, but not in general a disconnected one. The operators see
the group only through the projection onto `𝔤^c`, and the stabiliser of `𝔤^c` contains both `G`
(`GaugeGroup.carrier_le_lieCStabilizer`) and `G.complexified`
(`GaugeGroup.complexified_le_lieCStabilizer`), so the covariance holds for every gauge
transformation with values in `G`, connected or not, where the averages are covariant.

## Main statements

* `SFBounds.blockInvD_gauge_of`, `PsD_gauge_of`, `RsD_gauge_of`, `DeltaAD_gauge_of`, `GsD_gauge_of`:
  the covariance of the operators of a Dirichlet domain from the covariance of the averages `Q'` and
  `Q`, for any domain and logarithm of the averages. They are the analogues for a Dirichlet domain
  of `SFCov.Ps_gauge_of`, `Rs_gauge_of`, `DeltaA_gauge_of`, `Gs_gauge_of`.
* `SFBounds.isUnit_ckern_DeltaP_gauge_iff`, `isUnit_ckern_Mop_gauge_iff`,
  `isUnit_ckern_DeltaAD_gauge_iff`: the operators inverted by `G'`, by the block inverse and by `G`
  are invertible on their compressions at `U^u` if and only if they are at `U`.
* `SFCov.Gp_gauge_loc_of_mem_lieCStabilizer` and `SFBounds.blockInvD_`, `PsD_`, `RsD_`, `DeltaAD_`,
  `GsD_gauge_loc_of_mem_lieCStabilizer`: the same with the smallness of the exponents of the
  averages (`SFCov.QGood`, `SFCov.QGood1`) and a bound on `Ad_u` in the place of the covariance
  of the averages, as in `SFBounds.GsD_gauge_loc`.
* `SFBounds.isUnit_ckern_DeltaP_gauge_loc_iff_of_mem_lieCStabilizer`,
  `isUnit_ckern_Mop_gauge_loc_iff_of_mem_lieCStabilizer`,
  `isUnit_ckern_DeltaAD_gauge_loc_iff_of_mem_lieCStabilizer`: the invertibility at `U^u` and at `U`
  under the same hypotheses.
* `SFCov.Gp_gauge_loc_of_mem_carrier`, `SFBounds.GsD_gauge_loc_of_mem_carrier`: the covariance of
  `G'` and `G` for `u` with values in `G`, where the bound on `Ad_u` is automatic.
* `support_AdF0_subset`, `norm_AdF0_le`: the support and the bound of a transformed source.

## Implementation notes

The smallness of the exponents in the `*_gauge_loc_*` statements is asked at every point of `𝐁` and
every bond of the layers of the whole torus, also for a proper Dirichlet domain; for a field which
is good only near the domain, truncate the field first and use the locality of the operators.

## References

* Core, `thm:propagators`(iii), `def:dirichlet-domain`, `def:operators`: (ii) for `G'`, (iii) for
  the block inverse, `P` and `R`, (iv) for `Δ_𝖺` and `G`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

open Lattices SequenceAverages SequenceIndex SequenceOperators CompressedInverse MultiscaleAverages

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "logM" => fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ ↦ LogM (W : Matrix (Fin N) (Fin N) ℂ)

/-! ### Sources under a gauge transformation -/

/-- A gauge transformation does not enlarge the support of a function. -/
theorem support_AdF0_subset {n : ℕ} (u : Site n → GLN) (f : Form0 N n) :
    Function.support (AdF0 u f) ⊆ Function.support f :=
  Function.support_subset_iff'.2 fun x hx ↦ by simp [AdF0, Function.notMem_support.1 hx, Ad]

/-- A gauge transformation with values in `G` preserves pointwise bounds
(Core `thm:propagators`(iii)). -/
theorem norm_AdF0_le {n : ℕ} {G : GaugeGroup N} {u : Site n → GLN}
    (hu : ∀ x, u x ∈ G.carrier) {f : Form0 N n} {M : ℝ} (hf : ∀ x, ‖f x‖ ≤ M) (x : Site n) :
    ‖AdF0 u f x‖ ≤ M :=
  (GaugeGroup.opNorm_Ad (hu x) (f x)).le.trans (hf x)

namespace SFBounds

/-- The compressed kernels of two conjugate operators are invertible together: if `A` is invertible
with inverse `B` and commutes with the compression `P`, and `T'A = AT`, then `ckern P T'` is a unit
if and only if `ckern P T` is (`ckern_conj_isUnit` in both directions). -/
theorem isUnit_ckern_conj_iff {V : Type*} [AddCommGroup V] [Module ℂ V]
    {P T T' A B : Module.End ℂ V} (hAB : A * B = 1) (hBA : B * A = 1) (hPA : P * A = A * P)
    (hT : T' * A = A * T) : IsUnit (ckern P T') ↔ IsUnit (ckern P T) := by
  have flip {X Y : Module.End ℂ V} (h : X * A = A * Y) : Y * B = B * X := by
    calc Y * B = B * (A * Y) * B := by rw [← mul_assoc, hBA, one_mul]
      _ = B * X := by rw [← h, mul_assoc, mul_assoc, hAB, mul_one]
  exact ⟨ckern_conj_isUnit hBA hAB (flip hPA) (flip hT), ckern_conj_isUnit hAB hBA hPA hT⟩

variable (S : SeqDom) [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)

/-- The compression onto the functions on `𝐁_D` commutes with `Ad_{u_𝐁}` for `u` with values in the
stabiliser of `𝔤^c`. -/
theorem piB_AdLB_of_mem_lieCStabilizer {u : Site (SequenceAverages.N0 S) → GLN}
    (huG : ∀ x, u x ∈ G.lieCStabilizer)
    (D : Set (Site (SequenceAverages.N0 S))) :
    piB S hG D * SFCov.AdLB S u = SFCov.AdLB S u * piB S hG D := by
  refine LinearMap.ext fun μ ↦ funext fun y ↦ ?_
  simp only [mul_apply_eq_comp, SFCov.AdLB_apply, piB_apply]
  split_ifs
  · exact proj_Ad_of_mem_lieCStabilizer hG (huG _) _
  · simp [Ad]

/-! ### From the covariance of the averages -/

section Averages

variable {inN : (Matrix (Fin N) (Fin N) ℂ)ˣ → Prop}
  {log : (Matrix (Fin N) (Fin N) ℂ)ˣ → Matrix (Fin N) (Fin N) ℂ}
  {U : Config N (SequenceAverages.N0 S)}
  {u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  (huG : ∀ x, u x ∈ G.lieCStabilizer)
  (hQp : ∀ lam y, Qpseq S inN log (U.gauge u) (fun z ↦ Ad (u z) (lam z)) y =
    Ad (SFCov.uB S u y) (Qpseq S inN log U lam y))
  (hQ : ∀ A c, Qseq S inN log (U.gauge u) (AdF1 u A) c =
    Ad (SFCov.uC S u c) (Qseq S inN log U A c))

include huG hQp

/-- **`thm:propagators`(iii), the block inverse on `𝐁_D`**, from the covariance of `Q'`: the kernel
of `(Q'G'²Q'^*)^{-1}` is conjugated by the values of `u` at the points of `𝐁`. -/
theorem blockInvD_gauge_of (aa : ℝ) (D : Set (Site (SequenceAverages.N0 S))) (μ : BPt S → Mat) :
    blockInvD S hG inN log (U.gauge u) aa D (fun y ↦ Ad (SFCov.uB S u y) (μ y)) =
      fun y ↦ Ad (SFCov.uB S u y) (blockInvD S hG inN log U aa D μ y) :=
  SFCov.cinv_conj (piB S hG D) _ _ (SFCov.AdLB S u) _ (SFCov.AdLB_mul_inv S u)
    (SFCov.AdLB_inv_mul S u) (piB_AdLB_of_mem_lieCStabilizer S hG huG D)
    (SFCov.Mop_gauge_of S hG huG hQp aa D) μ

/-- **`thm:propagators`(iii) for `P_D`**, from the covariance of `Q'`. -/
theorem PsD_gauge_of (aa : ℝ) (D : Set (Site (SequenceAverages.N0 S)))
    (lam : Form0 N (SequenceAverages.N0 S)) :
    PsD S hG inN log (U.gauge u) aa D (fun z ↦ Ad (u z) (lam z)) =
      fun x ↦ Ad (u x) (PsD S hG inN log U aa D lam x) := by
  have hB := blockInvD_gauge_of S hG huG hQp aa D
  simp only [blockInvD] at hB
  simp only [PsD, Xop_apply]
  rw [SFCov.Gp_gauge_of S hG huG hQp, funext (hQp _), hB, SFCov.QpseqStar_gauge_of S hQp,
    SFCov.Gp_gauge_of S hG huG hQp]

/-- **`thm:propagators`(iii) for `R_D`**, from the covariance of `Q'`. -/
theorem RsD_gauge_of (aa : ℝ) (D : Set (Site (SequenceAverages.N0 S)))
    (lam : Form0 N (SequenceAverages.N0 S)) :
    RsD S hG inN log (U.gauge u) aa D (fun z ↦ Ad (u z) (lam z)) =
      fun x ↦ Ad (u x) (RsD S hG inN log U aa D lam x) := by
  have hP := PsD_gauge_of S hG huG hQp aa D lam
  have hpi := LinearMap.congr_fun (SFCov.piF0_AdL0 S hG huG D) lam
  simp only [mul_apply_eq_comp, SFCov.AdL0_apply] at hpi
  simp only [PsD] at hP
  simp only [RsD, Rop, LinearMap.sub_apply, hP, hpi]
  funext x
  simp only [Pi.sub_apply, Ad_sub]

/-- The operator `Δ'_𝖺` is invertible on the functions on the domain at `U^u` if and only if it is
at `U`. -/
theorem isUnit_ckern_DeltaP_gauge_iff (aa : ℝ) (D : Set (Site (SequenceAverages.N0 S))) :
    IsUnit (ckern (piF0 hG D) (DeltaP S inN log (U.gauge u) aa)) ↔
      IsUnit (ckern (piF0 hG D) (DeltaP S inN log U aa)) :=
  isUnit_ckern_conj_iff (SFCov.AdL0_mul_inv S u) (SFCov.AdL0_inv_mul S u)
    (SFCov.piF0_AdL0 S hG huG D) (SFCov.DeltaP_gauge_of S hQp aa)

/-- The operator `Q'G'²Q'^*` is invertible on the functions on `𝐁_D` at `U^u` if and only if it is
at `U`. -/
theorem isUnit_ckern_Mop_gauge_iff (aa : ℝ) (D : Set (Site (SequenceAverages.N0 S))) :
    IsUnit (ckern (piB S hG D) (Mop (Gp S hG inN log (U.gauge u) aa D)
        (Qpseq S inN log (U.gauge u)) (QpseqStar S inN log (U.gauge u)))) ↔
      IsUnit (ckern (piB S hG D)
        (Mop (Gp S hG inN log U aa D) (Qpseq S inN log U) (QpseqStar S inN log U))) :=
  isUnit_ckern_conj_iff (SFCov.AdLB_mul_inv S u) (SFCov.AdLB_inv_mul S u)
    (piB_AdLB_of_mem_lieCStabilizer S hG huG D) (SFCov.Mop_gauge_of S hG huG hQp aa D)

include hQ

/-- **`thm:propagators`(iii) for `Δ_{𝖺,D} = Δ(U) + DR_DD^* + Q^*𝖺Q`**, from the covariance of `Q'`
and `Q`. -/
theorem DeltaAD_gauge_of (aa : ℝ) (D : Set (Site (SequenceAverages.N0 S)))
    (ha : ((a0 S : ℝ) : ℂ) ≠ 0) :
    DeltaAD S hG inN log (U.gauge u) aa D ha * SFCov.AdL1 S u =
      SFCov.AdL1 S u * DeltaAD S hG inN log U aa D ha := by
  refine LinearMap.ext fun A ↦ ?_
  have hH : hessLin ((a0 S : ℝ) : ℂ) hG ha (U.gauge u) (AdF1 u A) =
      AdF1 u (hessLin ((a0 S : ℝ) : ℂ) hG ha U A) :=
    SFCov.hessOp_gauge_of_mem_lieCStabilizer _ hG ha A U u huG
  have hR (l : Form0 N (SequenceAverages.N0 S)) : RsD S hG inN log (U.gauge u) aa D (AdF0 u l) =
      AdF0 u (RsD S hG inN log U aa D l) := RsD_gauge_of S hG huG hQp aa D l
  simp only [mul_apply_eq_comp, DeltaAD, LinearMap.add_apply, LinearMap.comp_apply,
    SFCov.AdL1_apply, Ds1L_apply, D0L_apply]
  rw [SFCov.constraintOp_gauge_of S hQ, hH, Ds1_gauge, hR, D0_gauge]
  funext μ x
  simp only [AdF1, Pi.add_apply, Ad_add]

/-- **`thm:propagators`(iii) for `G_D`**, from the covariance of `Q'` and `Q`:
`G_D(U^u)Ad_u = Ad_uG_D(U)`. -/
theorem GsD_gauge_of (aa : ℝ) (D : Set (Site (SequenceAverages.N0 S))) (ha : ((a0 S : ℝ) : ℂ) ≠ 0)
    (A : Form1 N (SequenceAverages.N0 S)) :
    GsD S hG inN log (U.gauge u) aa D ha (AdF1 u A) =
      AdF1 u (GsD S hG inN log U aa D ha A) :=
  SFCov.cinv_conj (piF1 hG D) _ _ (SFCov.AdL1 S u) _ (SFCov.AdL1_mul_inv S u)
    (SFCov.AdL1_inv_mul S u) (SFCov.piF1_AdL1 S hG huG D)
    (DeltaAD_gauge_of S hG huG hQp hQ aa D ha) A

/-- The operator `Δ_{𝖺,D}` is invertible on the `1`-forms on the domain at `U^u` if and only if it
is at `U`. -/
theorem isUnit_ckern_DeltaAD_gauge_iff (aa : ℝ) (D : Set (Site (SequenceAverages.N0 S)))
    (ha : ((a0 S : ℝ) : ℂ) ≠ 0) :
    IsUnit (ckern (piF1 hG D) (DeltaAD S hG inN log (U.gauge u) aa D ha)) ↔
      IsUnit (ckern (piF1 hG D) (DeltaAD S hG inN log U aa D ha)) :=
  isUnit_ckern_conj_iff (SFCov.AdL1_mul_inv S u) (SFCov.AdL1_inv_mul S u)
    (SFCov.piF1_AdL1 S hG huG D) (DeltaAD_gauge_of S hG huG hQp hQ aa D ha)

end Averages

end SFBounds

/-! ### From the smallness of the exponents of the averages -/

variable (S : SeqDom) [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
  (U : Config N (SequenceAverages.N0 S))
  (u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ)
  (huG : ∀ x, u x ∈ G.lieCStabilizer)
  (hu : ∀ x (X : Matrix (Fin N) (Fin N) ℂ), ‖Ad (u x) X‖ ≤ 2 * ‖X‖)
  (hg : ∀ c : LBond S, SFCov.QGood1 (hS S) S.mT S.k U c.1.1 c.1.2.2 (crd S c.1.1 c.1.2.1))
  (hY : ∀ y : BPt S, SFCov.QGood (hS S) S.mT S.k U y.1.1 (crd S y.1.1 y.1.2))

omit [NeZero N] in
include hu hg in
/-- **The covariance of `Q`** where the exponents of the averages at the bonds of the layers are
small (`SFCov.QGood1`) and `‖Ad_u X‖ ≤ 2‖X‖`: `SFCov.Qseq_gauge_loc` without the lower bound on the
sizes of the lattices. -/
theorem SFCov.Qseq_gauge_of_qGood1 (A : Form1 N (SequenceAverages.N0 S)) (c : LBond S) :
    Qseq S (fun _ ↦ True) logM (U.gauge u) (AdF1 u A) c =
      Ad (SFCov.uC S u c) (Qseq S (fun _ ↦ True) logM U A c) := by
  rw [Qseq_apply, Qseq_apply,
    SFCov.Qcomp_gauge_at1_of (hS S) S.mT S.k U u hu
      (fun j hj ↦ SFCov.Mpow_gauge _ _ _ U u j hj.le) (SFCov.QGood1 (hS S) S.mT S.k U)
      (fun _ _ _ h ↦ h) A c.1.1 c.2.1 _ _ (hg c)]
  rfl

include huG hu hY

/-- **`thm:propagators`(iii) for `G'`**: `G'(U^u)Ad_u = Ad_uG'(U)` for `u` with values in the
stabiliser of `𝔤^c` and `‖Ad_u X‖ ≤ 2‖X‖`, where the exponents of the averages at the points of `𝐁`
are small (`SFCov.QGood`). -/
theorem SFCov.Gp_gauge_loc_of_mem_lieCStabilizer (aa : ℝ) (D : Set (Site (SequenceAverages.N0 S)))
    (lam : Form0 N (SequenceAverages.N0 S)) :
    Gp S hG (fun _ ↦ True) logM (U.gauge u) aa D (fun z ↦ Ad (u z) (lam z)) =
      fun x ↦ Ad (u x) (Gp S hG (fun _ ↦ True) logM U aa D lam x) :=
  SFCov.Gp_gauge_of S hG huG (SFCov.Qpseq_gauge_loc S U u hu hY) aa D lam

namespace SFBounds

/-- **`thm:propagators`(iii), the block inverse on `𝐁_D`**, for `u` with values in the stabiliser of
`𝔤^c`, under the hypotheses of
`SFCov.Gp_gauge_loc_of_mem_lieCStabilizer` (`‖Ad_u X‖ ≤ 2‖X‖` and small exponents at the points
of `𝐁`). -/
theorem blockInvD_gauge_loc_of_mem_lieCStabilizer (aa : ℝ) (D : Set (Site (SequenceAverages.N0 S)))
    (μ : BPt S → Mat) :
    blockInvD S hG (fun _ ↦ True) logM (U.gauge u) aa D (fun y ↦ Ad (SFCov.uB S u y) (μ y)) =
      fun y ↦ Ad (SFCov.uB S u y) (blockInvD S hG (fun _ ↦ True) logM U aa D μ y) :=
  blockInvD_gauge_of S hG huG (SFCov.Qpseq_gauge_loc S U u hu hY) aa D μ

/-- **`thm:propagators`(iii) for `P_D`**, for `u` with values in the stabiliser of `𝔤^c`,
under the hypotheses of
`SFCov.Gp_gauge_loc_of_mem_lieCStabilizer` (`‖Ad_u X‖ ≤ 2‖X‖` and small exponents at the points
of `𝐁`). -/
theorem PsD_gauge_loc_of_mem_lieCStabilizer (aa : ℝ) (D : Set (Site (SequenceAverages.N0 S)))
    (lam : Form0 N (SequenceAverages.N0 S)) :
    PsD S hG (fun _ ↦ True) logM (U.gauge u) aa D (fun z ↦ Ad (u z) (lam z)) =
      fun x ↦ Ad (u x) (PsD S hG (fun _ ↦ True) logM U aa D lam x) :=
  PsD_gauge_of S hG huG (SFCov.Qpseq_gauge_loc S U u hu hY) aa D lam

/-- **`thm:propagators`(iii) for `R_D`**, for `u` with values in the stabiliser of `𝔤^c`,
under the hypotheses of
`SFCov.Gp_gauge_loc_of_mem_lieCStabilizer` (`‖Ad_u X‖ ≤ 2‖X‖` and small exponents at the points
of `𝐁`). -/
theorem RsD_gauge_loc_of_mem_lieCStabilizer (aa : ℝ) (D : Set (Site (SequenceAverages.N0 S)))
    (lam : Form0 N (SequenceAverages.N0 S)) :
    RsD S hG (fun _ ↦ True) logM (U.gauge u) aa D (fun z ↦ Ad (u z) (lam z)) =
      fun x ↦ Ad (u x) (RsD S hG (fun _ ↦ True) logM U aa D lam x) :=
  RsD_gauge_of S hG huG (SFCov.Qpseq_gauge_loc S U u hu hY) aa D lam

/-- The invertibility of `Δ'_𝖺` on the domain at `U^u` and at `U`, for `u` with values in the
stabiliser of `𝔤^c`, under the hypotheses of
`SFCov.Gp_gauge_loc_of_mem_lieCStabilizer` (`‖Ad_u X‖ ≤ 2‖X‖` and small exponents at the points
of `𝐁`). -/
theorem isUnit_ckern_DeltaP_gauge_loc_iff_of_mem_lieCStabilizer (aa : ℝ)
    (D : Set (Site (SequenceAverages.N0 S))) :
    IsUnit (ckern (piF0 hG D) (DeltaP S (fun _ ↦ True) logM (U.gauge u) aa)) ↔
      IsUnit (ckern (piF0 hG D) (DeltaP S (fun _ ↦ True) logM U aa)) :=
  isUnit_ckern_DeltaP_gauge_iff S hG huG (SFCov.Qpseq_gauge_loc S U u hu hY) aa D

/-- The invertibility of `Q'G'²Q'^*` on `𝐁_D` at `U^u` and at `U`, for `u` with values in the
stabiliser of `𝔤^c`, under the hypotheses of
`SFCov.Gp_gauge_loc_of_mem_lieCStabilizer` (`‖Ad_u X‖ ≤ 2‖X‖` and small exponents at the points
of `𝐁`). -/
theorem isUnit_ckern_Mop_gauge_loc_iff_of_mem_lieCStabilizer (aa : ℝ)
    (D : Set (Site (SequenceAverages.N0 S))) :
    IsUnit (ckern (piB S hG D) (Mop (Gp S hG (fun _ ↦ True) logM (U.gauge u) aa D)
        (Qpseq S (fun _ ↦ True) logM (U.gauge u))
        (QpseqStar S (fun _ ↦ True) logM (U.gauge u)))) ↔
      IsUnit (ckern (piB S hG D) (Mop (Gp S hG (fun _ ↦ True) logM U aa D)
        (Qpseq S (fun _ ↦ True) logM U) (QpseqStar S (fun _ ↦ True) logM U))) :=
  isUnit_ckern_Mop_gauge_iff S hG huG (SFCov.Qpseq_gauge_loc S U u hu hY) aa D

include hg

/-- **`thm:propagators`(iii) for `Δ_{𝖺,D}`**, for `u` with values in the stabiliser of `𝔤^c`,
under the hypotheses of
`GsD_gauge_loc_of_mem_lieCStabilizer` (`‖Ad_u X‖ ≤ 2‖X‖` and small exponents at the points of `𝐁`
and the bonds of the layers). -/
theorem DeltaAD_gauge_loc_of_mem_lieCStabilizer (aa : ℝ) (D : Set (Site (SequenceAverages.N0 S)))
    (ha : ((a0 S : ℝ) : ℂ) ≠ 0) :
    DeltaAD S hG (fun _ ↦ True) logM (U.gauge u) aa D ha * SFCov.AdL1 S u =
      SFCov.AdL1 S u * DeltaAD S hG (fun _ ↦ True) logM U aa D ha :=
  DeltaAD_gauge_of S hG huG (SFCov.Qpseq_gauge_loc S U u hu hY)
    (SFCov.Qseq_gauge_of_qGood1 S U u hu hg) aa D ha

/-- **`thm:propagators`(iii) for `G_D`**: `G_D(U^u)Ad_u = Ad_uG_D(U)` for `u` with values in the
stabiliser of `𝔤^c` and `‖Ad_u X‖ ≤ 2‖X‖`, where the exponents of the averages at the points of `𝐁`
(`SFCov.QGood`) and at the bonds of the layers (`SFCov.QGood1`) are small. For `u` with values in
`G` see `GsD_gauge_loc_of_mem_carrier`. -/
theorem GsD_gauge_loc_of_mem_lieCStabilizer (aa : ℝ) (D : Set (Site (SequenceAverages.N0 S)))
    (ha : ((a0 S : ℝ) : ℂ) ≠ 0) (A : Form1 N (SequenceAverages.N0 S)) :
    GsD S hG (fun _ ↦ True) logM (U.gauge u) aa D ha (AdF1 u A) =
      AdF1 u (GsD S hG (fun _ ↦ True) logM U aa D ha A) :=
  GsD_gauge_of S hG huG (SFCov.Qpseq_gauge_loc S U u hu hY)
    (SFCov.Qseq_gauge_of_qGood1 S U u hu hg) aa D ha A

/-- The invertibility of `Δ_{𝖺,D}` on the domain at `U^u` and at `U`, for `u` with values in the
stabiliser of `𝔤^c`, under the hypotheses of
`GsD_gauge_loc_of_mem_lieCStabilizer` (`‖Ad_u X‖ ≤ 2‖X‖` and small exponents at the points of `𝐁`
and the bonds of the layers). -/
theorem isUnit_ckern_DeltaAD_gauge_loc_iff_of_mem_lieCStabilizer (aa : ℝ)
    (D : Set (Site (SequenceAverages.N0 S)))
    (ha : ((a0 S : ℝ) : ℂ) ≠ 0) :
    IsUnit (ckern (piF1 hG D) (DeltaAD S hG (fun _ ↦ True) logM (U.gauge u) aa D ha)) ↔
      IsUnit (ckern (piF1 hG D) (DeltaAD S hG (fun _ ↦ True) logM U aa D ha)) :=
  isUnit_ckern_DeltaAD_gauge_iff S hG huG (SFCov.Qpseq_gauge_loc S U u hu hY)
    (SFCov.Qseq_gauge_of_qGood1 S U u hu hg) aa D ha

end SFBounds

/-! ### Gauge transformations with values in `G` -/

omit huG hu in
/-- **`thm:propagators`(iii) for `G'`**, for `u` with values in `G`, connected or not, where the
exponents of the averages at the points of `𝐁` are small (`SFCov.QGood`). -/
theorem SFCov.Gp_gauge_loc_of_mem_carrier (huG : ∀ x, u x ∈ G.carrier) (aa : ℝ)
    (D : Set (Site (SequenceAverages.N0 S))) (lam : Form0 N (SequenceAverages.N0 S)) :
    Gp S hG (fun _ ↦ True) logM (U.gauge u) aa D (fun z ↦ Ad (u z) (lam z)) =
      fun x ↦ Ad (u x) (Gp S hG (fun _ ↦ True) logM U aa D lam x) :=
  SFCov.Gp_gauge_loc_of_mem_lieCStabilizer S hG U u
    (fun x ↦ GaugeGroup.carrier_le_lieCStabilizer (huG x))
    (fun x X ↦ by linarith [GaugeGroup.opNorm_Ad (huG x) X, norm_nonneg X]) hY aa D lam

omit huG hu in
include hg in
/-- **`thm:propagators`(iii) for `G_D`**, for `u` with values in `G`, connected or not, where the
exponents of the averages at the points of `𝐁` (`SFCov.QGood`) and at the bonds of the layers
(`SFCov.QGood1`) are small. -/
theorem SFBounds.GsD_gauge_loc_of_mem_carrier (huG : ∀ x, u x ∈ G.carrier) (aa : ℝ)
    (D : Set (Site (SequenceAverages.N0 S))) (ha : ((a0 S : ℝ) : ℂ) ≠ 0)
    (A : Form1 N (SequenceAverages.N0 S)) :
    GsD S hG (fun _ ↦ True) logM (U.gauge u) aa D ha (AdF1 u A) =
      AdF1 u (GsD S hG (fun _ ↦ True) logM U aa D ha A) :=
  SFBounds.GsD_gauge_loc_of_mem_lieCStabilizer S hG U u
    (fun x ↦ GaugeGroup.carrier_le_lieCStabilizer (huG x))
    (fun x X ↦ by linarith [GaugeGroup.opNorm_Ad (huG x) X, norm_nonneg X]) hg hY aa D ha A

end CoreLean
