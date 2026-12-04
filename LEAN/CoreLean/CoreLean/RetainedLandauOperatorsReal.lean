import CoreLean.RetainedLandauOperatorsPolarised
import CoreLean.BlockFormDirichletStar

/-! Reality of the first Landau correction at a gauge field. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceOperators
  ConcretePairing PairConcrete SFBounds SmallFieldBlocks BlockFormDirichlet SequenceSymmetry
  SmallFieldDecay CompressedInverse
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Scalars" => Form0 N (SequenceAverages.N0 S)
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
set_option quotPrecheck false in
local notation "data[" V "," J "," ΩD "]" =>
  (⟨fun _ => True, logM, V, J, 1, S.ef ⁻¹' ΩD⟩ : Data S N)

lemma retained_pair_hermitian_im (X Y : Forms)
    (hX : ∀ i x, (X i x).conjTranspose = X i x)
    (hY : ∀ i x, (Y i x).conjTranspose = Y i x) :
    (pairForm1 (aC S) X Y).im = 0 := by
  rw [pairForm1_eq_pair1]
  have ha : (aC S)^4 = ((a0 S ^ 4 : ℝ) : ℂ) := by unfold aC; push_cast; rfl
  rw [ha, Complex.im_ofReal_mul]
  unfold pair1 pair0
  simp only [one_pow, one_mul, Complex.im_sum]
  rw [show (∑ i : Fin 4, ∑ x : Fine, (ntr (X i x * Y i x)).im) = 0 by
    exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun x _ => ntr_herm_im (hX i x) (hY i x),
    mul_zero]

private lemma retained_hermitian_i_brk (X Y : Mat)
    (hX : X.conjTranspose = X) (hY : Y.conjTranspose = Y) :
    (Complex.I • brk X Y).conjTranspose = Complex.I • brk X Y := by
  simp only [brk, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
    hX, hY, Complex.star_def, Complex.conj_I, neg_smul, ← smul_neg, neg_sub]

private lemma retained_divergence_hermitian (V : Config N (SequenceAverages.N0 S)) (hV : V.IsGaugeField)
    (A : Forms) (hA : ∀ i x, (A i x).conjTranspose = A i x) (x : Fine) :
    (Ds1L (aC S) V A x).conjTranspose = Ds1L (aC S) V A x := by
  simp only [Ds1L_apply, Ds1, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hUi := SupportCont.unitary_inv (hV i (x - unit _ i))
  simp [Dbw, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
    Ad_conjTranspose hUi, hA, Config.val, aC, Complex.conj_ofReal]

lemma retained_scalar_gradient_hermitian (V : Config N (SequenceAverages.N0 S))
    (hV : V.IsGaugeField) (u : Scalars) (hu : ∀ x, (u x).conjTranspose = u x)
    (i : Fin 4) (x : Fine) : (D0L (aC S) V u i x).conjTranspose = D0L (aC S) V u i x := by
  simp [D0L_apply, D0, Dfw, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
    Ad_conjTranspose (hV i x), hu, aC, Complex.conj_ofReal]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
-- Both supported scalar inverses are taken in their real Hermitian spaces.
/-- The supported gauge potential is Hermitian on Hermitian fine fields. -/
theorem retained_landau_gaugeFunction_hermitian {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (V : Config N (SequenceAverages.N0 S)) (J : Forms)
    (hV : V.IsGaugeField)
    (hW : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y,
      (Wf S V y x : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hK0 : UnitG' S hG data[V,J,ΩD]) (hKD : UnitMD S hG data[V,J,ΩD])
    (A : Forms) (hA : ∀ i x, (A i x).conjTranspose = A i x) :
    ∀ x, (dirichletGaugeFunction S hG data[V,J,ΩD] A x).conjTranspose =
      dirichletGaugeFunction S hG data[V,J,ΩD] A x := by
  let d := data[V,J,ΩD]
  let z := Ds1L (aC S) V A
  let R := RsD S hG d.inN d.log V 1 d.ΩD
  let F := Gp S hG d.inN d.log V 1 d.ΩD
  have hQ := Qpseq_commutes_of_unitary_transports S d rfl rfl hW
  have hQs := QpseqStar_commutes_of_unitary_transports S d rfl rfl hW
  have hR : ∀ x, (R z x).conjTranspose = R z x :=
    RsD_hermitian_of_scalar_averages S hG d hV hK0 hKD hQ hQs z
      (retained_divergence_hermitian V hV A hA)
  have hF := GpD_cstar_of_scalar_averages S hG d hV hK0 hQ hQs (R z)
  change F (fun x => (R z x).conjTranspose) = fun x => (F (R z) x).conjTranspose at hF
  rw [show (fun x => (R z x).conjTranspose) = R z from funext hR] at hF
  exact fun x => (congrFun hF x).symm

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2600000 in
-- Test the polarised first correction against Hermitian probes.
/-- The compressed first-order Landau correction preserves real
Lie-algebra forms at a gauge field with unitary scalar transports. -/
theorem retained_landau_deltaPi_mem_lie {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (V : Config N (SequenceAverages.N0 S)) (J : Forms)
    (hV : V.IsGaugeField)
    (hW : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y,
      (Wf S V y x : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hK0 : UnitG' S hG data[V,J,ΩD]) (hKD : UnitMD S hG data[V,J,ΩD])
    (hJ : ∀ i x, (J i x).conjTranspose = J i x)
    (A : Forms) (hA : ∀ i x, (A i x).conjTranspose = A i x) :
    ∀ i x, piF1 hG (S.ef ⁻¹' ΩD) (dirichletDeltaPi S hG data[V,J,ΩD] A) i x ∈ G.lie := by
  let D := S.ef ⁻¹' ΩD
  let d := data[V,J,ΩD]
  let Λ := dirichletGaugeFunction S hG d
  let C := dirichletDeltaPi S hG d
  let B := pairForm1 (aC S) (N := N) (n := SequenceAverages.N0 S)
  have hΛ (E : Forms) (hE : ∀ i x, (E i x).conjTranspose = E i x) :
      ∀ x, (Λ E x).conjTranspose = Λ E x :=
    retained_landau_gaugeFunction_hermitian hG ΩD V J hV hW hK0 hKD E hE
  have hDef (E F : Forms) (hE : ∀ i x, (E i x).conjTranspose = E i x)
      (hF : ∀ i x, (F i x).conjTranspose = F i x) (i : Fin 4) (x : Fine) :
      ((defect1 V (Λ E) F + defect3 (aC S) V (Λ E) (Λ F)) i x).conjTranspose =
        (defect1 V (Λ E) F + defect3 (aC S) V (Λ E) (Λ F)) i x := by
    have hR : (Ad (V i x) (Λ E (x + unit _ i))).conjTranspose = Ad (V i x) (Λ E (x + unit _ i)) := by
      rw [Ad_conjTranspose (hV i x), hΛ E hE]
    change (Complex.I • brk (Λ E x) (F i x) -
        Complex.I • brk (F i x) (Ad (V i x) (Λ E (x + unit _ i))) +
        -(Complex.I • brk (Λ E x) (D0L (aC S) V (Λ F) i x))).conjTranspose = _
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_sub, Matrix.conjTranspose_neg,
      retained_hermitian_i_brk _ _ (hΛ E hE x) (hF i x),
      retained_hermitian_i_brk _ _ (hF i x) hR,
      retained_hermitian_i_brk _ _ (hΛ E hE x)
        (retained_scalar_gradient_hermitian V hV (Λ F) (hΛ F hF) i x)]
    rfl
  apply lie_of_pair_real S hG (QLieC.piF1_mem hG D (C A))
  intro E hE
  let E' := piF1 hG D E
  have hE' (i : Fin 4) (x : Fine) : (E' i x).conjTranspose = E' i x := by
    by_cases hx : x ∈ bondsOf D i
    · simp only [E', piF1, LinearMap.coe_mk, AddHom.coe_mk, Set.indicator_of_mem hx]
      rw [← proj_conjTranspose, (hE i x).1]
    · simp only [E', piF1, LinearMap.coe_mk, AddHom.coe_mk, Set.indicator_of_notMem hx,
        Matrix.conjTranspose_zero]
  change (B (piF1 hG D (C A)) E).im = 0
  rw [CriticalSequence.piF1_symm hG D]
  change (pairForm1 (aC S) (deltaPiFor S d Λ A) E').im = 0
  rw [deltaPiFor, symOp_spec]
  change ((2 : ℂ)⁻¹ * (B (defect1 V (Λ A) E' + defect3 (aC S) V (Λ A) (Λ E')) J +
    B (defect1 V (Λ E') A + defect3 (aC S) V (Λ E') (Λ A)) J)).im = 0
  have h₁ := retained_pair_hermitian_im _ J (hDef A E' hA hE') hJ
  have h₂ := retained_pair_hermitian_im _ J (hDef E' A hE' hA) hJ
  rw [Complex.mul_im, Complex.add_im, h₁, h₂, show ((2 : ℂ)⁻¹).im = 0 by norm_num]
  ring

lemma retained_lie_of_hermitian {G : GaugeGroup N} {X : Mat}
    (hX : X ∈ G.lieC) (hHerm : X.conjTranspose = X) : X ∈ G.lie := by
  obtain ⟨A, hA, B, hB, h, _, _⟩ := RelativeAverage.lieC_parts hX
  have hB₀ := herm_decomp_unique hA.1 hB.1 hHerm h.symm
  rw [hB₀, smul_zero, add_zero] at h
  rwa [h]

/-- The supported covariant gradient and divergence preserve the
real Lie spaces at unitary configurations. -/
theorem retained_landau_differentials_real {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (V : Config N (SequenceAverages.N0 S)) (hV : V.IsGaugeField) :
    (∀ u : Scalars, (∀ x, u x ∈ G.lie) → ∀ i x, retainedLandauD hG ΩD V u i x ∈ G.lie) ∧
    (∀ A : Forms, (∀ i x, A i x ∈ G.lie) → ∀ x, retainedLandauDs hG ΩD V A x ∈ G.lie) := by
  let D := S.ef ⁻¹' ΩD
  have hπ₀ (f : Scalars) (hf : ∀ x, (f x).conjTranspose = f x) (x : Fine) :
      (piF0 hG D f x).conjTranspose = piF0 hG D f x := by
    by_cases hx : x ∈ D
    · simp only [piF0, LinearMap.coe_mk, AddHom.coe_mk, Set.indicator_of_mem hx]
      rw [← proj_conjTranspose, hf x]
    · simp [piF0, hx]
  have hπ₁ (F : Forms) (hF : ∀ i x, (F i x).conjTranspose = F i x) (i : Fin 4) (x : Fine) :
      (piF1 hG D F i x).conjTranspose = piF1 hG D F i x := by
    by_cases hx : x ∈ bondsOf D i
    · simp only [piF1, LinearMap.coe_mk, AddHom.coe_mk, Set.indicator_of_mem hx]
      rw [← proj_conjTranspose, hF i x]
    · simp [piF1, Set.indicator_of_notMem hx]
  constructor
  · intro u hu i x
    change piF1 hG D (D0L (aC S) V (piF0 hG D u)) i x ∈ G.lie
    exact retained_lie_of_hermitian (QLieC.piF1_mem hG D _ i x)
      (hπ₁ _ (retained_scalar_gradient_hermitian V hV _ (hπ₀ u fun y => (hu y).1)) i x)
  · intro A hA x
    let f := Ds1L (aC S) V (piF1 hG D A)
    change piF0 hG D f x ∈ G.lie
    have hC : piF0 hG D f x ∈ G.lieC := by
      by_cases hx : x ∈ D
      · simpa [piF0, hx] using proj_mem hG (f x)
      · rw [show piF0 hG D f x = 0 by simp [piF0, hx]]
        exact (GaugeGroup.lieCSubmodule hG).zero_mem
    exact retained_lie_of_hermitian hC
      (hπ₀ f (retained_divergence_hermitian V hV _ (hπ₁ A fun i y => (hA i y).1)) x)

set_option maxRecDepth 4096 in
/-- The supported scalar remainder preserves the real Lie space under
the same unitary scalar transports as the gauge function. -/
theorem retained_landau_RsD_mem_lie {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (V : Config N (SequenceAverages.N0 S))
    (hV : V.IsGaugeField)
    (hW : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y,
      (Wf S V y x : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hK0 : UnitG' S hG data[V,(0 : Forms),ΩD]) (hKD : UnitMD S hG data[V,(0 : Forms),ΩD])
    (u : Scalars) (hu : ∀ x, u x ∈ G.lie) :
    ∀ x, RsD S hG (fun _ => True) logM V 1 (S.ef ⁻¹' ΩD) u x ∈ G.lie := by
  let d := data[V,(0 : Forms),ΩD]
  let D := S.ef ⁻¹' ΩD
  let F := Gp S hG d.inN d.log V 1 D
  let Q := Qpseq S d.inN d.log V
  let Qs := QpseqStar S d.inN d.log V
  let R := RsD S hG d.inN d.log V 1 D
  have hQ := Qpseq_commutes_of_unitary_transports S d rfl rfl hW
  have hQs := QpseqStar_commutes_of_unitary_transports S d rfl rfl hW
  have hR (x : Fine) : (R u x).conjTranspose = R u x :=
    RsD_hermitian_of_scalar_averages S hG d hV hK0 hKD hQ hQs u (fun y => (hu y).1) x
  have hFix : piF0 hG D (R u) = R u := by
    change piF0 hG D (piF0 hG D u - Xop (piB S hG D) F Q Qs u) = _
    rw [map_sub, piF0_idem, Xop_apply, (Gp_supp S hG V 1 D d.inN d.log _).1]
    rfl
  intro x
  have hLieC : R u x ∈ G.lieC := by
    have h := congrFun hFix x
    change D.indicator (fun y => piProj hG (R u y)) x = _ at h
    by_cases hx : x ∈ D
    · rw [Set.indicator_of_mem hx] at h
      rw [← h]
      exact proj_mem hG _
    · rw [Set.indicator_of_notMem hx] at h
      rw [← h]
      exact (GaugeGroup.lieCSubmodule hG).zero_mem
  exact retained_lie_of_hermitian hLieC (hR x)

end

end CoreLean.WalkLocal
