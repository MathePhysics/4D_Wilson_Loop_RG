import CoreLean.BlockFormDirichletProjection
import CoreLean.BlockFormDirichletStar

/-! Scalar invertibility on an arbitrary retained subdomain of the torus. -/

namespace CoreLean.BlockFormDirichlet

open Lattices SeqDom SequenceAverages SequenceOperators SequenceSymmetry SFBounds
  CompressedInverse PairConcrete SmallFieldBlocks SmallFieldDecay SequenceIndex ConcretePairing

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The squared norm in the physical scalar pairing is nonnegative and
vanishes only on the zero form. -/
theorem scalar_pair_star_nonneg_and_null (S : SeqDom)
    (v : Site (SequenceAverages.N0 S) → Mat) :
    let E := (pairForm0 (aC S) (cstar v) v).re
    0 ≤ E ∧ (E = 0 → v = 0) := by
  have hWeight : 0 < a0 S ^ 4 := pow_pos (a0_pos S) _
  have hE : (pairForm0 (aC S) (cstar v) v).re =
      ∑ z, a0 S ^ 4 * hs2 (v z) := by
    change (∑ z, aC S ^ 4 * ntr ((v z).conjTranspose * v z)).re = _
    simp only [Complex.re_sum, aC, ← Complex.ofReal_pow, Complex.re_ofReal_mul, hs2]
  have hterm (z : Site (SequenceAverages.N0 S)) : 0 ≤ a0 S ^ 4 * hs2 (v z) :=
    mul_nonneg hWeight.le (hs2_nonneg _)
  dsimp only
  rw [hE]
  refine ⟨Finset.sum_nonneg fun z _ => hterm z, fun hsum => ?_⟩
  funext z
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => hterm y)).mp hsum z (Finset.mem_univ z)
  have hh := (mul_eq_zero.mp hz).resolve_left hWeight.ne'
  exact eq_zero_of_hs (by simp [hs, hh])

set_option maxHeartbeats 3000000 in
-- The scalar energy splits into the two weighted sums of squares.
/-- The real scalar energy is nonnegative, and zero energy forces
the scalar operator to vanish on the form. -/
theorem scalar_energy_nonneg_and_null (S : SeqDom)
    (U : Config N (SequenceAverages.N0 S)) (hU : U.IsGaugeField)
    (hW : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y,
      (Wf S U y x : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (v : Site (SequenceAverages.N0 S) → Mat) :
    let A := DeltaP S (fun _ => True) (fun W => LogM (W : Mat)) U 1
    let E := (pairForm0 (aC S) (A v) (cstar v)).re
    0 ≤ E ∧ (E = 0 → A v = 0) := by
  classical
  intro A E
  let Q := Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) U
  let a := aC S
  have hAvg (y : Site (SequenceAverages.N0 S)) (hy : y ∈ detB S.toDomSeq) :
      avgW S.toDomSeq (Wf S U) y (cstar v) =
        (avgW S.toDomSeq (Wf S U) y v).conjTranspose := by
    rw [avgW_blk S.toDomSeq _ hy, avgW_blk S.toDomSeq _ hy]
    simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_sum, cstar]
    have hSum : (∑ z ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y,
        Ad (Wf S U y z) (v z).conjTranspose) =
        ∑ z ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y,
          (Ad (Wf S U y z) (v z)).conjTranspose :=
      Finset.sum_congr rfl fun z hz => (Ad_conjTranspose (hW y hy z hz) (v z)).symm
    rw [hSum]
    congr 1
    simp
  have hNor (Z : Mat) : (ntr (Z * Z.conjTranspose)).re = hs2 Z := by
    rw [ntr_mul_comm, hs2]
  let weight (y : Site (SequenceAverages.N0 S)) :=
    aseq 1 S.L (S.toDomSeq.sc y) * (S.L : ℝ) ^ (2 * S.toDomSeq.sc y)
  have hweight (y : Site (SequenceAverages.N0 S)) : 0 < weight y :=
    mul_pos (aseq_pos one_pos S.L _) (pow_pos (by exact_mod_cast S.Lpos) _)
  have hPhi :
      (Phi S.toDomSeq U (Wf S U) v (cstar v)).re =
        (∑ z, ∑ μ : Fin 4, hs2 (DU U v μ z)) +
          ∑ y ∈ detB S.toDomSeq, weight y * hs2 (avgW S.toDomSeq (Wf S U) y v) := by
    rw [Phi, Complex.add_re]
    simp only [Complex.re_sum, DU_cstar U hU, hNor]
    congr 1
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [hAvg y hy, Complex.re_ofReal_mul, hNor]
    rfl
  have hE : E = a0 S ^ 2 * ((∑ z, ∑ μ : Fin 4, hs2 (DU U v μ z)) +
      ∑ y ∈ detB S.toDomSeq, weight y * hs2 (avgW S.toDomSeq (Wf S U) y v)) := by
    change (pairForm0 (aC S) (A v) (cstar v)).re = _
    rw [pairForm0_DeltaP S U v (cstar v)]
    simp only [aC, ← Complex.ofReal_pow, Complex.re_ofReal_mul, hPhi]
  have hnon₀ : 0 ≤ ∑ z, ∑ μ : Fin 4, hs2 (DU U v μ z) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hs2_nonneg _
  have hnon₁ : 0 ≤ ∑ y ∈ detB S.toDomSeq, weight y * hs2 (avgW S.toDomSeq (Wf S U) y v) :=
    Finset.sum_nonneg fun y _ => mul_nonneg (hweight y).le (hs2_nonneg _)
  refine ⟨?_, fun hz => ?_⟩
  · rw [hE]
    exact mul_nonneg (sq_nonneg _) (add_nonneg hnon₀ hnon₁)
  have hEnergy :
      (∑ z, ∑ μ : Fin 4, hs2 (DU U v μ z)) +
        (∑ y ∈ detB S.toDomSeq, weight y * hs2 (avgW S.toDomSeq (Wf S U) y v)) = 0 :=
    (mul_eq_zero.mp (hE.symm.trans hz)).resolve_left (pow_ne_zero _ (a0_pos S).ne')
  have hNull : A v = 0 := by
    have hgrad (μ : Fin 4) (z : Site (SequenceAverages.N0 S)) : DU U v μ z = 0 := by
      have hh : (∑ z, ∑ μ : Fin 4, hs2 (DU U v μ z)) = 0 := by
        linarith only [hEnergy, hnon₀, hnon₁]
      have hj := (Finset.sum_eq_zero_iff_of_nonneg
        (fun z _ => Finset.sum_nonneg fun μ _ => hs2_nonneg (DU U v μ z))).mp hh z (Finset.mem_univ z)
      have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun μ _ => hs2_nonneg (DU U v μ z))).mp hj μ
        (Finset.mem_univ μ)
      exact eq_zero_of_hs (by simp [hs, hz])
    have hq : Q v = 0 := by
      funext b
      obtain ⟨hy, -⟩ := ptOfBP_spec S b
      have hh : (∑ y ∈ detB S.toDomSeq, weight y * hs2 (avgW S.toDomSeq (Wf S U) y v)) = 0 := by
        linarith only [hEnergy, hnon₀, hnon₁]
      have hz := (Finset.sum_eq_zero_iff_of_nonneg
        (fun y _ => mul_nonneg (hweight y).le (hs2_nonneg (avgW S.toDomSeq (Wf S U) y v)))).mp hh _ hy
      have hhs := (mul_eq_zero.mp hz).resolve_left (hweight _).ne'
      change Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) U v b = (0 : Mat)
      rw [Qpseq_eq]
      exact eq_zero_of_hs (by simp [hs, hhs])
    have hD0 : D0L a U v = 0 := by
      funext μ z
      rw [D0L_eq S, hgrad, smul_zero]
      rfl
    have hConstraint : constraintOp0 S (fun _ => True) (fun W => LogM (W : Mat)) U 1 v = 0 := by
      have hq' : Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) U v = 0 := hq
      simp only [constraintOp0, LinearMap.comp_apply, hq', map_zero]
    have hAz : A v = 0 := by
      change Ds1L a U (D0L a U v) +
        constraintOp0 S (fun _ => True) (fun W => LogM (W : Mat)) U 1 v = 0
      rw [hD0, hConstraint, map_zero, add_zero]
    exact hAz
  exact hNull

set_option maxHeartbeats 2700000 in
-- The scalar energy is evaluated in the weighted pairing of the physical lattice.
/-- At unitary transports, a scalar compression of an invertible torus
operator is invertible. The scalar energy of a zero compression forces
both the covariant gradient and the average to vanish. -/
theorem scalar_dirichlet_unit_of_torus (S : SeqDom) {G : GaugeGroup N} (hG : G.LieInput)
    (U : Config N (SequenceAverages.N0 S))
    (D : Set (Site (SequenceAverages.N0 S)))
    (hU : U.IsGaugeField)
    (hW : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y,
      (Wf S U y x : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ) :
    let d : Data S N := ⟨fun _ => True, fun W => LogM (W : Mat), U, 0, 1, D⟩
    UnitG' S hG { d with ΩD := Set.univ } → UnitG' S hG d := by
  classical
  let a := aC S
  let P := piF0 hG D
  let I := piF0 (n := SequenceAverages.N0 S) hG Set.univ
  let A := DeltaP S (fun _ => True) (fun W => LogM (W : Mat)) U 1
  change IsUnit (ckern I A) → IsUnit (ckern P A)
  intro hKT
  have hP := piF0_idem hG D
  have hI := piF0_idem hG (Set.univ : Set (Site (SequenceAverages.N0 S)))
  have hi : Function.Injective (ckern P A) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    let v := P x
    have hv : P v = v := hP x
    rw [ckern_apply] at hx
    change P (A v) + (x - v) = 0 at hx
    have h0 := congrArg P hx
    rw [map_add, map_sub, hP, show P x = v from rfl, hv, sub_self, add_zero, map_zero] at h0
    have hxv : x = v := by rwa [h0, zero_add, sub_eq_zero] at hx
    have hpstar : P (cstar v) = cstar v := by
      funext z
      have he := congrFun hv z
      by_cases hz : z ∈ D
      · change D.indicator (fun w => piProj hG (v w)) z = v z at he
        rw [Set.indicator_of_mem hz] at he
        change D.indicator (fun w => piProj hG (cstar v w)) z = cstar v z
        rw [Set.indicator_of_mem hz]
        exact (proj_conjTranspose hG (v z)).trans (congrArg Matrix.conjTranspose he)
      · simpa [P, piF0, Set.indicator_apply, hz, cstar] using congrArg Matrix.conjTranspose he
    have hPair : pairForm0 a (A v) (cstar v) = 0 := by
      have he := piF0_symm hG D a (A v) (cstar v)
      change pairForm0 a (P (A v)) (cstar v) = pairForm0 a (A v) (P (cstar v)) at he
      rw [h0, hpstar, map_zero, LinearMap.zero_apply] at he
      exact he.symm
    have hAz : A v = 0 := (scalar_energy_nonneg_and_null S U hU hW v).2 (by rw [hPair, Complex.zero_re])
    have hIv : I v = v := by
      funext z
      have he := congrFun hv z
      change D.indicator (fun w => piProj hG (v w)) z = v z at he
      change Set.univ.indicator (fun w => piProj hG (v w)) z = v z
      rw [Set.indicator_of_mem (Set.mem_univ z)]
      by_cases hz : z ∈ D
      · rwa [Set.indicator_of_mem hz] at he
      · rw [Set.indicator_of_notMem hz] at he
        simp [← he, piProj]
    have h := cinv_T_P hI hKT v
    rw [hIv, hAz, map_zero] at h
    exact hxv.trans h.symm
  exact (Module.End.isUnit_iff _).mpr ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩

set_option maxHeartbeats 1900000 in
-- Move one scalar inverse and the scalar average through the weighted pairings.
/-- The compressed block form evaluated against adjoint data is the
scalar energy of the inverse applied to the transposed average. -/
theorem block_pair_eq_scalar_energy (S : SeqDom) {G : GaugeGroup N} (hG : G.LieInput)
    (U : Config N (SequenceAverages.N0 S)) (D : Set (Site (SequenceAverages.N0 S)))
    (hU : U.IsGaugeField)
    (hW : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y,
      (Wf S U y x : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ) :
    let d : Data S N := ⟨fun _ => True, fun W => LogM (W : Mat), U, 0, 1, D⟩
    let F := Gp S hG d.inN d.log U 1 D
    let Q := Qpseq S d.inN d.log U
    let Qs := QpseqStar S d.inN d.log U
    UnitG' S hG d → ∀ μ : BPt S → Mat,
      let v := F (Qs μ)
      pairB S N (Mop F Q Qs μ) (fun b => (μ b).conjTranspose) = pairForm0 (aC S) (cstar v) v := by
  intro d F Q Qs hK μ v
  let starB (ν : BPt S → Mat) : BPt S → Mat := fun b => (ν b).conjTranspose
  have hQ := Qpseq_commutes_of_unitary_transports S d rfl rfl hW
  have hQs := QpseqStar_commutes_of_unitary_transports S d rfl rfl hW
  have hF (f : Site (SequenceAverages.N0 S) → Mat) : F (cstar f) = cstar (F f) :=
    GpD_cstar_of_scalar_averages S hG d hU hK hQ hQs f
  symm
  change pairForm0 (aC S) (cstar v) v = pairB S N (Mop F Q Qs μ) (starB μ)
  calc
    _ = pairForm0 (aC S) (F (Qs (starB μ))) (F (Qs μ)) := by
      have he : Qs (starB μ) = cstar (Qs μ) := hQs μ
      rw [he, hF]
    _ = pairForm0 (aC S) (Qs (starB μ)) (F (F (Qs μ))) := Gp_symm S hG d hK _ _
    _ = pairB S N (starB μ) (Mop F Q Qs μ) := QpseqStar_spec S _ _ _ _ _
    _ = _ := wpair_symm _ _ _

set_option maxHeartbeats 3600000 in
-- The data pairing and the scalar pairing carry different physical weights.
/-- Once the scalar inverse exists, the compressed data inverse
exists for unitary averaging transports. The quadratic form is the
squared norm of the scalar inverse applied to the transposed average. -/
theorem block_dirichlet_unit_of_scalar (S : SeqDom) {G : GaugeGroup N} (hG : G.LieInput)
    (U : Config N (SequenceAverages.N0 S))
    (D : Set (Site (SequenceAverages.N0 S)))
    (hU : U.IsGaugeField)
    (hW : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y,
      (Wf S U y x : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hWc : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y,
      Wf S U y x ∈ G.complexified) :
    let d : Data S N := ⟨fun _ => True, fun W => LogM (W : Mat), U, 0, 1, D⟩
    UnitG' S hG d → UnitMD S hG d := by
  classical
  let d : Data S N := ⟨fun _ => True, fun W => LogM (W : Mat), U, 0, 1, D⟩
  let P := piF0 hG D
  let C := piB S hG D
  let F := Gp S hG d.inN d.log U 1 D
  let Q := Qpseq S d.inN d.log U
  let Qs := QpseqStar S d.inN d.log U
  let A := DeltaP S d.inN d.log U 1
  let M := Mop F Q Qs
  let a := aC S
  let starB (μ : BPt S → Mat) : BPt S → Mat := fun b => (μ b).conjTranspose
  change UnitG' S hG d → UnitMD S hG d
  intro hK
  have hC := piB_idem S hG D
  have hi : Function.Injective (ckern C M) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    let μ := C x
    have hμ : C μ = μ := hC x
    rw [ckern_apply] at hx
    change C (M μ) + (x - μ) = 0 at hx
    have h0 := congrArg C hx
    rw [map_add, map_sub, hC, show C x = μ from rfl, hμ, sub_self, add_zero, map_zero] at h0
    have hxμ : x = μ := by rwa [h0, zero_add, sub_eq_zero] at hx
    have hcstar : C (starB μ) = starB μ := by
      have h (v : BPt S → Mat) : C (starB v) = starB (C v) := by
        funext b
        by_cases hb : ptOfBP S b ∈ BD S D <;> simp [C, starB, piB_apply, hb, proj_conjTranspose]
      rw [h, hμ]
    have hPair : pairB S N (M μ) (starB μ) = 0 := by
      have hs := piB_symm S hG d (M μ) (starB μ)
      change pairB S N (C (M μ)) (starB μ) = pairB S N (M μ) (C (starB μ)) at hs
      rw [h0, hcstar, map_zero, LinearMap.zero_apply] at hs
      exact hs.symm
    let v := F (Qs μ)
    have hE : pairForm0 a (cstar v) v = 0 :=
      (block_pair_eq_scalar_energy S hG U D hU hW hK μ).symm.trans hPair
    have hv0 : v = 0 := (scalar_pair_star_nonneg_and_null S v).2
      (congrArg Complex.re hE)
    have hP : P (Qs μ) = 0 := by
      have he := P_T_cinv (T := A) (piF0_idem hG D) hK (Qs μ)
      change P (A v) = P (Qs μ) at he
      rw [hv0, map_zero, map_zero] at he
      exact he.symm
    suffices hμ0 : μ = 0 from hxμ.trans hμ0
    by_contra hn
    obtain ⟨b, hb⟩ : ∃ b, μ b ≠ 0 := by
      by_contra! hn'
      exact hn (funext hn')
    let y := ptOfBP S b
    obtain ⟨hy, hyb⟩ := ptOfBP_spec S b
    have hbc := bc_of_detB S hy
    have hyB : y ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y := by
      have h := mem_blk_bc S y
      rwa [hbc] at h
    have hyBD : y ∈ BD S D := by
      by_contra hNot
      exact hb (by rw [← hμ, piB_apply, ite_eq_right hNot])
    have hyD : y ∈ D := ((mem_BD S).mp hyBD).2 y hyB
    have hμb : piProj hG (μ b) = μ b := by
      have h := congrFun hμ b
      rwa [piB_apply, ite_eq_left hyBD] at h
    have hval := congrFun hP y
    have hQe : Qs μ = QpStar S (Wf S U) (extB S μ) := QpseqStar_eq S U μ
    rw [hQe] at hval
    simp only [P, piF0, LinearMap.coe_mk, AddHom.coe_mk, Set.indicator_of_mem hyD,
      QpStar, Pi.zero_apply] at hval
    have hbc' : bc S.toDomSeq y = y := hbc
    have hy' : y ∈ detB S.toDomSeq := hy
    have hyb' : toBP S y hy' = b := hyb
    rw [hbc', extB, dite_eq_left hy', hyb'] at hval
    rw [proj_Ad hG (G.complexified.inv_mem (hWc y hy y hyB)), hμb] at hval
    have he := Ad_inv_Ad (Wf S U y y)⁻¹ (μ b)
    rw [inv_inv, hval] at he
    exact hb (he.symm.trans (by simp [Ad]))
  exact (Module.End.isUnit_iff _).mpr ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩

end CoreLean.BlockFormDirichlet
