module

public import CoreLean.WilsonLoop.Core.FormDefect
public import CoreLean.WilsonLoop.Core.OneRunScalar
import CoreLean.WilsonLoop.Core.GaugeIdentityComponent
import CoreLean.WilsonLoop.Core.NestedScalarProjection
import CoreLean.WilsonLoop.Core.SmallOnTransports
import CoreLean.WilsonLoop.Core.StabilizerCovariance

/-!
# Independence of the gauge-fixing term from the penalty

## Main statements

* `RsD_eq_of_isUnit` compares two scalar Dirichlet projections.
* `exists_gaugeFixingPart_eq` reduces the gauge-fixing term on local cubes to penalty one.

## Implementation notes and references

In Core `def:operators`(iii) the range of the remainder projection is the image of the
kernel of the block average under the compressed scalar operator. Changing the penalty
does not affect that image. The Supplement uses penalty one in `prop:form-defect`.
-/

public section

open scoped Matrix.Norms.L2Operator

namespace CoreLean

open Lattices SequenceAverages SequenceOperators SequenceIndex CompressedInverse
  PairConcrete SFBounds BlockFormDirichlet SmallFieldBlocks WalkLocal WilsonLoop

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (S : SeqDom)

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "logM" => fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ ↦ LogM (W : Mat)

/-- The compressed data kernel of Core `def:operators`(iii) stays invertible after
changing the scalar operator from `B = A + JWQ` to `A`. Both scalar kernels must be
invertible, and `Q` and `W` must map compressed inputs to compressed data. -/
theorem CompressedInverse.isUnit_ckern_Mop_of_penalty
    {E F : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
    [FiniteDimensional ℂ F] {P A B : Module.End ℂ E} {C : Module.End ℂ F}
    {Q : E →ₗ[ℂ] F} {J : F →ₗ[ℂ] E} (W : Module.End ℂ F)
    (hP : ∀ x, P (P x) = P x) (hC : ∀ y, C (C y) = C y)
    (hQ : ∀ x, P x = x → C (Q x) = Q x) (hW : ∀ y, C y = y → C (W y) = W y)
    (hAB : ∀ x, B x = A x + J (W (Q x)))
    (ha : IsUnit (ckern P A)) (hb : IsUnit (ckern P B))
    (hK : IsUnit (ckern C (Mop (cinv P B) Q J))) :
    IsUnit (ckern C (Mop (cinv P A) Q J)) := by
  -- Move a solution at A to B by changing its datum.
  have move (x : E) :
      cinv P B (x + J (W (Q (cinv P A x)))) = cinv P A x := by
    have e := cinv_T_P hP hb (cinv P A x)
    rw [P_cinv hP, hAB, ← cinv_P hP, map_add, P_T_cinv hP ha,
      ← map_add P, cinv_P hP] at e
    exact e
  have inj (y : F) (hy : C y = y) (hz : Q (cinv P B (cinv P B (J y))) = 0) : y = 0 := by
    have e : Mop (cinv P B) Q J y = 0 := hz
    have h := cinv_T_P hC hK y
    rw [hy, e, map_zero] at h
    exact h.symm
  refine isUnit_ckern_of_forall hC fun y hy hz ↦ ?_
  let f := cinv P A (J y)
  have hf : P f = f := P_cinv hP _
  change C (Q (cinv P A f)) = 0 at hz
  rw [hQ _ (P_cinv hP _)] at hz
  -- The second solve has zero average, so its datum f needs no correction.
  -- Thus the corrected first datum belongs to the kernel of the data operator at B.
  have eg := move f
  rw [hz, map_zero, map_zero, add_zero] at eg
  have ez : y + W (Q f) = 0 := by
    apply inj _ (by rw [map_add, hy, hW _ (hQ _ hf)])
    rw [map_add, move, eg, hz]
  have ef : f = 0 := by
    have h := move (J y)
    change cinv P B (J y + J (W (Q f))) = f at h
    rw [← map_add, ez, map_zero, map_zero] at h
    exact h.symm
  rwa [ef, map_zero, map_zero, add_zero] at ez

/-- In Core `def:operators`(iii) the Dirichlet projection is independent of the penalty
when both scalar kernels are units, the data kernel is a unit at the second penalty
and averaging respects the two compressions. -/
theorem RsD_eq_of_isUnit (hG : G.LieInput) (V : Config N (SequenceAverages.N0 S))
    (D : Set (Site (SequenceAverages.N0 S))) {a b : ℝ}
    (hmap : ∀ f, piF0 hG D f = f → piB S hG D (Qpseq S (fun _ ↦ True) logM V f) =
      Qpseq S (fun _ ↦ True) logM V f)
    (ha : IsUnit (CompressedInverse.ckern (piF0 hG D) (DeltaP S (fun _ ↦ True) logM V a)))
    (hb : IsUnit (CompressedInverse.ckern (piF0 hG D) (DeltaP S (fun _ ↦ True) logM V b)))
    (hK : IsUnit (CompressedInverse.ckern (piB S hG D)
      (CompressedInverse.Mop (Gp S hG (fun _ ↦ True) logM V b D)
        (Qpseq S (fun _ ↦ True) logM V) (QpseqStar S (fun _ ↦ True) logM V)))) :
    RsD S hG (fun _ ↦ True) logM V a D = RsD S hG (fun _ ↦ True) logM V b D := by
  let d (t : ℝ) : Data S N := ⟨fun _ ↦ True, logM, V, 0, t, D⟩
  let W (t : ℝ) := ConcretePairing.mulW (N := N) fun y : BPt S ↦
    (aseq t S.L y.1.1 : ℂ) * ((y.ay : ℂ) ^ 2)⁻¹
  have hw (t : ℝ) (y : BPt S → Mat) (hy : piB S hG D y = y) :
      piB S hG D (W t y) = W t y := by
    conv_rhs => rw [← hy]
    funext z
    simp only [W, ConcretePairing.mulW, LinearMap.coe_mk, AddHom.coe_mk, piB_apply]
    split <;> simp [proj_smul]
  have hKa : UnitMD S hG (d a) := by
    refine isUnit_ckern_Mop_of_penalty (W b - W a) (piF0_idem hG D) (piB_idem S hG D)
      hmap (fun y hy ↦ ?_) (fun x ↦ ?_) ha hb hK
    · rw [LinearMap.sub_apply, map_sub, hw b y hy, hw a y hy]
    · simp only [DeltaP, constraintOp0, LinearMap.add_apply, LinearMap.comp_apply,
        LinearMap.sub_apply, map_sub]
      exact (add_add_sub_cancel _ _ _).symm
  have e (f : Form0 N (SequenceAverages.N0 S)) (hf : Qpseq S (fun _ ↦ True) logM V f = 0) :
      DeltaP S (fun _ ↦ True) logM V a f = DeltaP S (fun _ ↦ True) logM V b f := by
    simp only [DeltaP, constraintOp0, LinearMap.add_apply, LinearMap.comp_apply, hf, map_zero]
  refine LinearMap.BilinForm.eq_of_isIdempotentElem_of_range_eq
    (pairForm0_nondegenerate (a0_pos S)).1
    (LinearMap.ext (dirichlet_Rs_idem S hG (d a) hKa))
    (LinearMap.ext (dirichlet_Rs_idem S hG (d b) hK))
    (RsD_symm S hG (d a) ha hKa) (RsD_symm S hG (d b) hb hK) ?_
  refine (scalar_dirichlet_projection_range S hG (d a) ha hKa hmap).trans
    (Eq.trans (Set.ext fun w ↦ exists_congr fun f ↦ ?_)
      (scalar_dirichlet_projection_range S hG (d b) hb hK hmap).symm)
  exact and_congr_right fun _ ↦ and_congr_right fun hf ↦
    iff_of_eq (congrArg (fun x ↦ piF0 hG D x = w) (e f hf))

open ConcretePairing SequenceSymmetry SmallFieldDecay
open scoped ComplexOrder

/-- In Core `def:operators`(iii), invertibility at penalty one suffices for all
positive penalties when links and averaging transports ending in the domain are
unitary. On a proper domain `unitG'_of_unitary_near` supplies the unit at one if
all links meeting the domain are unitary. -/
theorem BlockFormDirichlet.unitG'_of_unitary_near_of_isUnit (hG : G.LieInput)
    {V : Config N (SequenceAverages.N0 S)} {D : Set (Site (SequenceAverages.N0 S))}
    (hU : ∀ μ x, x + unit _ μ ∈ D → (V μ x : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hW : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y, x ∈ D →
      (Wf S V y x : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (h₁ : IsUnit (ckern (piF0 hG D) (DeltaP S (fun _ ↦ True) logM V 1)))
    {a : ℝ} (ha : 0 < a) :
    IsUnit (ckern (piF0 hG D) (DeltaP S (fun _ ↦ True) logM V a)) := by
  refine isUnit_ckern_of_star (pairForm0 (aC S)) (piF0_idem hG D) (piF0_symm hG D _)
    (piF0_star hG D) fun f hf h ↦ ?_
  have hoff (x) (hx : x ∉ D) : f x = 0 := by
    rw [← hf]
    exact Set.indicator_of_notMem hx fun y ↦ piProj hG (f y)
  -- Only links and transports ending in the support of f need to be unitary.
  have hD : D0L (aC S) V (star f) = star (D0L (aC S) V f) := by
    funext μ x
    change Dfw (aC S) V μ (star f) x = (Dfw (aC S) V μ f x).conjTranspose
    by_cases hx : x + unit _ μ ∈ D
    · simp [Dfw, Matrix.star_eq_conjTranspose, Ad_conjTranspose (hU μ x hx), aC]
    · simp [Dfw, hoff _ hx, Ad, Matrix.star_eq_conjTranspose, aC]
  have hQ : Qpseq S (fun _ ↦ True) logM V (star f) =
      star (Qpseq S (fun _ ↦ True) logM V f) := by
    funext b
    have hy := (ptOfBP_spec S b).1
    rw [Pi.star_apply, Matrix.star_eq_conjTranspose, Qpseq_eq, Qpseq_eq,
      avgW_blk _ _ hy, avgW_blk _ _ hy]
    simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_sum, Complex.star_def,
      map_inv₀, Complex.conj_ofReal]
    congr 1
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    by_cases hd : x ∈ D
    · exact (Ad_conjTranspose (hW _ hy x hx hd) _).symm
    · simp [hoff _ hd, Ad]
  let w (y : BPt S) := (aseq a S.L y.1.1 : ℂ) * ((y.ay : ℂ) ^ 2)⁻¹
  have hw (y : BPt S) : (0 : ℂ) < ((y.ay ^ 4 : ℝ) : ℂ) * w y := by
    have := BPt.ay_pos y
    have := aseq_pos ha S.L y.1.1
    unfold w
    exact_mod_cast (by positivity : (0 : ℝ) < y.ay ^ 4 * (aseq a S.L y.1.1 * (y.ay ^ 2)⁻¹))
  let q := Qpseq S (fun _ ↦ True) logM V f
  have hc : pairForm0 (aC S) (star f) (constraintOp0 S (fun _ ↦ True) logM V a f) =
      wpair (fun y : BPt S ↦ ((y.ay ^ 4 : ℝ) : ℂ) * w y) (star q) q := by
    rw [wpair_symm, constraintOp0, LinearMap.comp_apply, QpseqStar_spec, hQ, wpair_symm]
    simp only [q, w, wpair_apply, LinearMap.comp_apply, mulW,
      LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_smul, ntr_smul, mul_assoc]
  rw [DeltaP, LinearMap.add_apply, map_add, hc, LinearMap.comp_apply, ← D0L_transpose, hD] at h
  obtain ⟨hd, hq⟩ := (add_eq_zero_iff_of_nonneg (pairForm1_star_self_nonneg _ _)
    (wpair_star_self_nonneg (fun y ↦ (hw y).le) _)).1 h
  have hd := (pairForm1_star_self_eq_zero_iff (a0_pos S)).1 hd
  have hz := (wpair_star_self_eq_zero_iff hw).1 hq
  have hzero : DeltaP S (fun _ ↦ True) logM V 1 f = 0 := by
    unfold q at hz
    simp only [DeltaP, constraintOp0, LinearMap.add_apply, LinearMap.comp_apply,
      hd, hz, map_zero, add_zero]
  have he := cinv_T_P (piF0_idem hG D) h₁ f
  rw [hf, hzero, map_zero] at he
  exact he.symm

open SFBox

/-- Transport the range condition for Core `def:operators`(iii) by a gauge in the
full group. The block transports of the original configuration are assumed to lie
in the complexification. -/
private theorem scalar_average_retained_gauge (hG : G.LieInput)
    {D : Set (Site (SequenceAverages.N0 S))} (hD : ∀ x, S.ef x ∈ S.Ω 1 → x ∈ D)
    {V : Config N (SequenceAverages.N0 S)} {u : Site (SequenceAverages.N0 S) → Matˣ}
    (hu : ∀ x, u x ∈ G.carrier)
    (hy : ∀ y : BPt S, SFCov.QGood (hS S) S.mT S.k V y.1.1 (crd S y.1.1 y.1.2))
    (hW : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y,
      Wf S V y x ∈ G.complexified)
    (f : Form0 N (SequenceAverages.N0 S)) (hf : piF0 hG D f = f) :
    piB S hG D (Qpseq S (fun _ ↦ True) logM (V.gauge u) f) =
      Qpseq S (fun _ ↦ True) logM (V.gauge u) f := by
  let v := fun x ↦ (u x)⁻¹
  let g := SFCov.AdL0 S v f
  have hg : piF0 hG D g = g := by
    have he := LinearMap.congr_fun (SFCov.piF0_AdL0 S hG (u := v)
      (fun x ↦ GaugeGroup.carrier_le_lieCStabilizer (G.carrier.inv_mem (hu x))) D) f
    rw [mul_apply_eq_comp, mul_apply_eq_comp, hf] at he
    exact he
  have hnorm (x) (X : Mat) : ‖Ad (u x) X‖ ≤ 2 * ‖X‖ := by
    rw [GaugeGroup.opNorm_Ad (hu x), two_mul]
    exact le_add_of_nonneg_right (norm_nonneg _)
  have hq : Qpseq S (fun _ ↦ True) logM (V.gauge u) f =
      SFCov.AdLB S u (Qpseq S (fun _ ↦ True) logM V g) := by
    have he : f = SFCov.AdL0 S u g :=
      (LinearMap.congr_fun (SFCov.AdL0_mul_inv S u) f).symm
    rw [he]
    exact funext (SFCov.Qpseq_gauge_loc S V u hnorm hy g)
  have hc := piB_AdLB_of_mem_lieCStabilizer S hG
    (fun x ↦ GaugeGroup.carrier_le_lieCStabilizer (hu x)) D
  rw [hq, ← mul_apply_eq_comp, hc, mul_apply_eq_comp, scalar_average_retained S hG V D hD hW g hg]

variable [CompactSpace G.carrier] (hG : G.LieInput) (L : ℕ)

/-- In a wide domain with a small field nearby, the scalar block average maps
compressed functions to compressed data (Core `def:operators`(iii), Supplement
`prop:form-defect`). No connectedness of the gauge group is needed. -/
theorem exists_piB_Qpseq_eq_of_isSmallNear (hL : 3 ≤ L) :
    ∃ α : ℝ, 0 < α ∧ ∀ T : SeqDom, T.L = L → 2 ≤ T.mM → ∀ Ω V, IsSmallNear T G V Ω α →
      ∀ f, piF0 hG (T.ef ⁻¹' Ω) f = f →
        piB T hG (T.ef ⁻¹' Ω) (Qpseq T (fun _ ↦ True) logM V f) =
          Qpseq T (fun _ ↦ True) logM V f := by
  obtain ⟨c, hc, hgood⟩ := QGood_torus ((L - 1) / 2) (by omega) G G.isClosed_mats (NeZero.pos N)
  obtain ⟨d, hd, hmem⟩ := Wf_mem_Gc ((L - 1) / 2) (by omega)
    G.identityComponent G.identityComponent.isClosed_mats
  have hLpos : (0 : ℝ) < L := by positivity
  let α := min (1 / 32) (min c (d / 2) / L / (18 * (L : ℝ) ^ 2))
  have hα : 0 < α := by unfold α; positivity
  refine ⟨α, hα, ?_⟩
  intro T hTL hm Ω V hV
  let D := T.ef ⁻¹' Ω
  have hD (x) (hx : T.ef x ∈ T.Ω 1) : x ∈ D := (hV.wide.hwide x hx).1
  have hRM : 2 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) := by
    have h₂ : 2 * T.L ≤ T.L ^ 2 := by have := T.three_le_L; nlinarith
    exact_mod_cast (h₂.trans (Nat.pow_le_pow_right T.Lpos hm)).trans
      (Nat.le_mul_of_pos_left _ T.one_le_R)
  have hn := hn_of_mM T hm
  have hh : hS T = (L - 1) / 2 := by rw [hS, hTL]
  obtain ⟨B, u, hu, hB, he, -, htr⟩ := hV.exists_regular_gauge hG hα.le (min_le_left _ _)
  have hpos : 0 ≤ 18 * (T.L : ℝ) ^ 2 * α := by positivity
  have hsmall : 18 * (T.L : ℝ) ^ 2 * α * T.L ≤ min c (d / 2) := by
    rw [hTL, ← le_div_iff₀ hLpos, mul_comm, ← le_div_iff₀ (by positivity)]
    exact min_le_right _ _
  have hy := hgood T hh hRM hn htr hpos (hsmall.trans (min_le_left _ _))
  -- The regular field takes values in the common complexified Lie algebra.
  have hW := hmem T hh hRM hn G.identityComponent.carrier_le_complexified htr hpos
    (fun μ x ↦ by rw [G.lieC_identityComponent]; exact SFBounds.truncD_lieC hB μ x)
    ((hsmall.trans (min_le_right _ _)).trans_lt (half_lt_self hd))
  rw [G.complexified_identityComponent] at hW
  have hq := Qpseq_local' (S := T) (U := V) (U' := (cfgX (truncD T D B)).gauge u)
    hRM hn hD hV.wide (fun μ x hx _ ↦ he μ x (mem_nearD_of_mem hx))
  rw [hq]
  exact scalar_average_retained_gauge T hG hD hu hy hW

/-- The scalar remainder of one run on a wide domain is independent of the positive
penalty, with uniform thresholds (Supplement `prop:form-defect`). -/
theorem exists_RsD_eq_of_isSmallNear (hodd : Odd L) (hL : 28 ≤ L) :
    ∃ (m₀ : ℕ) (α : ℝ), 0 < α ∧ ∀ a : ℝ, 0 < a → ∀ T : SeqDom, T.L = L → m₀ ≤ T.mM →
      ∀ Ω V, IsSmallNear T G V Ω α →
        RsD T hG (fun _ ↦ True) logM V a (T.ef ⁻¹' Ω) =
          RsD T hG (fun _ ↦ True) logM V 1 (T.ef ⁻¹' Ω) := by
  obtain ⟨m, a₁, r, C, h₁, -, -, hrun⟩ := exists_hasScalarRunBounds hG L hodd hL
  obtain ⟨a₂, h₂, hmap⟩ := exists_piB_Qpseq_eq_of_isSmallNear hG L (by omega)
  obtain ⟨a₃, h₃, hW⟩ := exists_Wf_mem_unitary_of_smallOn N ((L - 1) / 2) (by omega)
  let α := min a₁ (min a₂ a₃)
  have hα : 0 < α := lt_min h₁ (lt_min h₂ h₃)
  refine ⟨max m 2, α, hα, ?_⟩
  intro a ha T hTL hm Ω V hV
  obtain ⟨hm, hm₂⟩ := max_le_iff.mp hm
  have h := hrun T hTL hm Ω V (hV.mono (min_le_left _ _))
  refine RsD_eq_of_isUnit T hG V _
    (hmap T hTL hm₂ Ω V (hV.mono ((min_le_right _ _).trans (min_le_left _ _))))
    (unitG'_of_unitary_near_of_isUnit T hG ?_ ?_ h.unit ha) h.unit h.dataUnit
  · obtain ⟨j, Q, hs, -, hQ⟩ := hV.small
    intro μ x hx
    have hx' : x ∈ nearD T (T.ef ⁻¹' Ω) :=
      ⟨_, hx, by rw [Blocks.dinf_comm]; exact dinf_add_unit x μ⟩
    have hp := Lattices.sp_pos (k := T.k) T.Lpos (j + 1)
    refine G.unitary _ (hs.mem_carrier (hQ x hx' x (by rw [dist_self]; positivity))
      (hQ x hx' _ ?_))
    have hdist := dist_ef_le_of_dinf_le (S := T) (dinf_add_unit x μ)
    rw [Nat.cast_one, one_mul] at hdist
    exact hdist.trans ((T.sp_mono (Nat.zero_le _)).trans (le_mul_of_one_le_left hp.le one_le_two))
  · obtain ⟨j, Q, hs, hj, hQ⟩ := hV.small
    intro y hy x _ _
    refine hW T (by rw [hS, hTL]) (hn_of_mM T hm₂) G j Q V α hα.le
      ((min_le_right _ _).trans (min_le_right _ _)) hs y hy (hj y) (fun hp z hz ↦ ?_) x
    have hyD := (hV.wide.hwide y (T.Ω_anti hp (detB_facts T hy).2.2.2.1)).1
    exact hQ y (mem_nearD_of_mem hyD) z
      (hz.trans (mul_le_mul_of_nonneg_left (T.sp_mono (hj y)) zero_le_two))

/-- On the two local sequences of Supplement `prop:form-defect`, the gauge-fixing
part at any positive penalty agrees with that at penalty one. -/
theorem exists_gaugeFixingPart_eq (hodd : Odd L) (hL : 28 ≤ L) :
    ∃ (m₀ e₀ d₀ : ℕ) (α : ℝ), 0 < α ∧ ∀ aa δ : ℝ, 0 < aa → 0 < δ →
      OnLocalCubes G L (m₀ + 1) e₀ d₀ α δ fun b t U D ↦ b ≤ 4 →
        t.gaugeFixingPart U D hG aa = t.gaugeFixingPart U D hG 1 := by
  obtain ⟨m₀, α, hα, h⟩ := exists_RsD_eq_of_isSmallNear hG L hodd hL
  refine ⟨m₀, 2, 0, α, hα, ?_⟩
  intro a δ ha _ S hSL s e m b hme heM j hj hj₀ c U hm he hd ht hw hl hu hv _
  let T := (cubeSpec S e m b hme heM j hj c).toSeqDom
  let t := s.cubeShift b hme heM hj c hj₀
  obtain ⟨⟨Ω, hΩ, hf⟩, hE, hc⟩ := onLocalCubes_isSmallNear G L (by omega) α δ
    S hSL s e m b hme heM j hj hj₀ c U (Nat.zero_le _) he hd ht hw hl hu hv
  have hA := h a ha T hSL (Nat.le_of_succ_le hm) t.E _ hc
  have hB := h a ha t.fine hSL (Nat.le_of_succ_le hm) Ω U hf
  rw [hE] at hA
  rw [← hΩ] at hB
  funext F A
  unfold SeqDom.IsLocalShift.gaugeFixingPart
  rw [hA, hB]

end CoreLean
