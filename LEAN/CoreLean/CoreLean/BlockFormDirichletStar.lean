import CoreLean.BlockFormDirichletReal

/-! Reality of the scalar Dirichlet projection from the scalar average. -/

namespace CoreLean
namespace CompressedInverse

section

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- A function that commutes with the compression and the operator also
commutes with the compressed inverse. -/
theorem cinv_commutes (P T : Module.End ℂ V) (σ : V → V)
    (hP : ∀ v, P (P v) = P v) (hK : IsUnit (ckern P T))
    (hσP : ∀ v, P (σ v) = σ (P v)) (hσT : ∀ v, T (σ v) = σ (T v))
    (v : V) : cinv P T (σ v) = σ (cinv P T v) := by
  let w := σ (cinv P T v)
  have hw : P w = w := by dsimp [w]; rw [hσP, P_cinv hP]
  have hTw : P (T w) = P (σ v) := by
    dsimp [w]
    rw [hσT, hσP (T (cinv P T v)), P_T_cinv hP hK, hσP v]
  calc
    _ = cinv P T (P (σ v)) := (cinv_P hP _).symm
    _ = cinv P T (P (T w)) := by rw [hTw]
    _ = cinv P T (T (P w)) := by rw [cinv_P hP, hw]
    _ = _ := by rw [cinv_T_P hP hK, hw]

end

end CompressedInverse

namespace BlockFormDirichlet

open Lattices SequenceIndex SequenceAverages SequenceOperators ConcretePairing SFBounds
  CompressedInverse PairConcrete SequenceSymmetry SmallFieldDecay RelativeAverage

variable (S : SeqDom) {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)

private def starValues {ι : Type*} (f : ι → Mat) : ι → Mat := fun i => (f i).conjTranspose

variable [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (d : Data S N)

local notation "P₀" => piF0 hG d.ΩD
local notation "PB" => piB S hG d.ΩD
local notation "T₀" => DeltaP S d.inN d.log d.U d.aa
local notation "GpD" => Gp S hG d.inN d.log d.U d.aa d.ΩD
local notation "Qp" => Qpseq S d.inN d.log d.U
local notation "Qps" => QpseqStar S d.inN d.log d.U

set_option maxHeartbeats 1900000 in
-- The scalar constraint and its transpose use different dependent index types.
/-- The compressed scalar inverse commutes with conjugate transposition
at a real gauge field with conjugation-preserving averages. -/
theorem GpD_cstar_of_scalar_averages
    (hU : d.U.IsGaugeField) (hK0 : UnitG' S hG d)
    (hQ : ∀ f : Form0 N (SequenceAverages.N0 S),
      Qpseq S d.inN d.log d.U (fun x => (f x).conjTranspose) =
        fun y => (Qpseq S d.inN d.log d.U f y).conjTranspose)
    (hQs₀ : ∀ μ : BPt S → Mat,
      QpseqStar S d.inN d.log d.U (fun y => (μ y).conjTranspose) =
        fun x => (QpseqStar S d.inN d.log d.U μ x).conjTranspose)
    (v : Form0 N (SequenceAverages.N0 S)) :
    GpD (fun x => (v x).conjTranspose) = fun x => (GpD v x).conjTranspose := by
  classical
  have hQc : ∀ f : Fine → Mat, Qp (starValues f) = starValues (Qp f) := hQ
  have hQs : ∀ μ : BPt S → Mat, Qps (starValues μ) = starValues (Qps μ) := hQs₀
  have hP₀ (f : Fine → Mat) : P₀ (starValues f) = starValues (P₀ f) := by
    funext x
    by_cases hx : x ∈ d.ΩD <;>
      simp [piF0, starValues, hx, proj_conjTranspose]
  have hforward (i : Fin 4) (f : Fine → Mat) (x : Fine) :
      Dfw (aC S) d.U i (starValues f) x = (Dfw (aC S) d.U i f x).conjTranspose := by
    simp [Dfw, starValues, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      Ad_conjTranspose (hU i x), aC, Complex.conj_ofReal]
  have hback (i : Fin 4) (f : Fine → Mat) (x : Fine) :
      Dbw (aC S) d.U i (starValues f) x = (Dbw (aC S) d.U i f x).conjTranspose := by
    have hu := SupportCont.unitary_inv (hU i (x - unit _ i))
    simp [Dbw, Config.val, starValues, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      Ad_conjTranspose hu, aC, Complex.conj_ofReal]
  have hLap (f : Fine → Mat) :
      (Ds1L (aC S) d.U ∘ₗ D0L (aC S) d.U) (starValues f) =
        starValues ((Ds1L (aC S) d.U ∘ₗ D0L (aC S) d.U) f) := by
    funext x
    simp only [LinearMap.comp_apply, Ds1L_apply, D0L_apply, Ds1, D0, starValues,
      Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hback]
    congr 1
    funext z
    exact hforward i f z
  let weight (y : BPt S) : ℂ := ((aseq d.aa S.L y.1.1 : ℝ) : ℂ) * (((y.ay : ℝ) : ℂ) ^ 2)⁻¹
  have hmul (f : BPt S → Mat) : mulW weight (starValues f) = starValues (mulW weight f) := by
    funext y
    change weight y • (f y).conjTranspose = (weight y • f y).conjTranspose
    rw [Matrix.conjTranspose_smul]
    simp [weight, Complex.conj_ofReal]
  have hT₀ (f : Fine → Mat) : T₀ (starValues f) = starValues (T₀ f) := by
    let Lp := Ds1L (aC S) d.U ∘ₗ D0L (aC S) d.U
    change Lp (starValues f) + Qps (mulW weight (Qp (starValues f))) =
      starValues (Lp f + Qps (mulW weight (Qp f)))
    rw [show Lp (starValues f) = starValues (Lp f) from hLap f, hQc f, hmul, hQs]
    funext x
    exact (Matrix.conjTranspose_add _ _).symm
  exact cinv_commutes P₀ T₀ starValues (piF0_idem hG d.ΩD) hK0 hP₀ hT₀ v

set_option maxHeartbeats 2500000 in
-- The scalar constraint, compression and transpose use different dependent index types.
/-- The compressed scalar projection preserves Hermitian fields if the
scalar average and its transpose commute with conjugate transposition. -/
theorem RsD_hermitian_of_scalar_averages
    (hU : d.U.IsGaugeField) (hK0 : UnitG' S hG d) (hKM : UnitMD S hG d)
    (hQ : ∀ f : Form0 N (SequenceAverages.N0 S),
      Qpseq S d.inN d.log d.U (fun x => (f x).conjTranspose) =
        fun y => (Qpseq S d.inN d.log d.U f y).conjTranspose)
    (hQs₀ : ∀ μ : BPt S → Mat,
      QpseqStar S d.inN d.log d.U (fun y => (μ y).conjTranspose) =
        fun x => (QpseqStar S d.inN d.log d.U μ x).conjTranspose)
    (v : Form0 N (SequenceAverages.N0 S)) (hv : ∀ x, (v x).conjTranspose = v x) :
    ∀ x, (RsD S hG d.inN d.log d.U d.aa d.ΩD v x).conjTranspose =
      RsD S hG d.inN d.log d.U d.aa d.ΩD v x := by
  classical
  have hQc : ∀ f : Fine → Mat, Qp (starValues f) = starValues (Qp f) := hQ
  have hQs : ∀ μ : BPt S → Mat, Qps (starValues μ) = starValues (Qps μ) := hQs₀
  have hP₀ (f : Fine → Mat) : P₀ (starValues f) = starValues (P₀ f) := by
    funext x
    by_cases hx : x ∈ d.ΩD <;>
      simp [piF0, starValues, hx, proj_conjTranspose]
  have hPB (f : BPt S → Mat) : PB (starValues f) = starValues (PB f) := by
    funext y
    by_cases hy : ptOfBP S y ∈ BD S d.ΩD <;>
      simp [piB, starValues, hy, proj_conjTranspose]
  have hGp (f : Fine → Mat) : GpD (starValues f) = starValues (GpD f) :=
    GpD_cstar_of_scalar_averages S hG d hU hK0 hQ hQs₀ f
  have hM (μ : BPt S → Mat) : Mop GpD Qp Qps (starValues μ) = starValues (Mop GpD Qp Qps μ) := by
    simp only [Mop, LinearMap.comp_apply, hQs, hGp]
    exact hQc _
  have hM' := cinv_commutes PB (Mop GpD Qp Qps) starValues
    (piB_idem S hG d.ΩD) hKM hPB hM
  have hR (f : Fine → Mat) :
      RsD S hG d.inN d.log d.U d.aa d.ΩD (starValues f) =
        starValues (RsD S hG d.inN d.log d.U d.aa d.ΩD f) := by
    simp only [RsD, Rop, LinearMap.sub_apply, hP₀, Xop_apply, hGp, hQc, hM', hQs]
    funext x
    exact (Matrix.conjTranspose_sub _ _).symm
  have hstar : starValues v = v := funext hv
  have hr := hR v
  rw [hstar] at hr
  exact fun x => (congrFun hr x).symm

open SmallFieldBlocks in
/-- The scalar average commutes with pointwise conjugate transposition when
the transports used by its blocks are unitary. -/
theorem Qpseq_commutes_of_unitary_transports
    (hi : d.inN = fun _ => True) (hl : d.log = fun (W : Matˣ) => LogM (W : Mat))
    (hW : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y,
      (Wf S d.U y x : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (v : Form0 N (SequenceAverages.N0 S)) :
    Qpseq S d.inN d.log d.U (fun x => (v x).conjTranspose) =
      fun y => (Qpseq S d.inN d.log d.U v y).conjTranspose := by
  funext b
  rw [hi, hl, Qpseq_eq, Qpseq_eq]
  let y := ptOfBP S b
  have hy := (ptOfBP_spec S b).choose
  have hyM : y ∈ detB S.toDomSeq := hy
  let j := (S.toDomSeq).sc y
  have hj : j ≤ S.k := (S.toDomSeq).sc_le y
  have hlat := (S.mem_detB_iff_inLat y).mp hyM
  simp only [avgW, Matrix.conjTranspose_smul, Matrix.conjTranspose_sum,
    Complex.star_def, map_inv₀, Complex.conj_ofReal]
  congr 1
  refine Finset.sum_congr rfl fun o ho => ?_
  have hx := phi_mem (S := S.toDomSeq) j hj hlat ho
  exact (Ad_conjTranspose (hW y hyM _ hx) _).symm

open SmallFieldBlocks in
/-- The transpose of the scalar average has the same conjugate-transposition
property under the unitary block transport hypothesis. -/
theorem QpseqStar_commutes_of_unitary_transports
    (hi : d.inN = fun _ => True) (hl : d.log = fun (W : Matˣ) => LogM (W : Mat))
    (hW : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y,
      (Wf S d.U y x : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ) (v : BPt S → Mat) :
    QpseqStar S d.inN d.log d.U (fun y => (v y).conjTranspose) =
      fun x => (QpseqStar S d.inN d.log d.U v x).conjTranspose := by
  classical
  rw [hi, hl, QpseqStar_eq]
  funext x
  rw [QpseqStar_eq]
  let y := bc S.toDomSeq x
  have hy : y ∈ detB S.toDomSeq := bc_mem_detB S x
  have hx : x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [show (S.toDomSeq).sc y = (S.toDomSeq).sc x from sc_bc _ _]
    rfl
  have hu := SupportCont.unitary_inv (hW y hy x hx)
  change Ad (Wf S d.U y x)⁻¹ (extB S (fun b => (v b).conjTranspose) y) =
    (Ad (Wf S d.U y x)⁻¹ (extB S v y)).conjTranspose
  simp [extB, hy, Ad_conjTranspose hu]

end BlockFormDirichlet
end CoreLean
