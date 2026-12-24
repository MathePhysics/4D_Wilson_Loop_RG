module

public import CoreLean.BlockFormBumpEnergy
public import CoreLean.BlockFormCurvatureEnergy
public import CoreLean.BlockFormDirichletStar

@[expose] public section

/-! The concrete Dirichlet block bound from the test field and the real
compressed propagator hypotheses. -/

namespace CoreLean
namespace BlockFormDirichlet
namespace LayerBump

open Lattices SequenceIndex SequenceAverages SequenceOperators ConcretePairing SFBounds
  CompressedInverse PairConcrete SequenceSymmetry BlockHolonomies

variable (S : SeqDom) {N : ℕ} [NeZero N] {G : GaugeGroup N}
variable (hG : G.LieInput) (d : Data S N)

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "a" => SequenceAverages.a0 S
local notation "P" => piF1 hG d.ΩD
local notation "B" => pairForm1 (aC S)
local notation "Δ" => DeltaAD S hG d.inN d.log d.U d.aa d.ΩD (aC_ne S)
local notation "Gd" => GsD S hG d.inN d.log d.U d.aa d.ΩD (aC_ne S)
local notation "R" => RsD S hG d.inN d.log d.U d.aa d.ΩD
local notation "Q" => Qseq S d.inN d.log d.U
local notation "Qstar" => QseqStar S d.inN d.log d.U

/-- The real quadratic action Hessian at a gauge field has real trace
pairing in every real Lie direction. -/
theorem retained_hessian_diagonal_real (U : Config N (SequenceAverages.N0 S))
    (hU : LatticeKappa.IsGField G U) (f : Form1 N (SequenceAverages.N0 S))
    (hf : ∀ i x, f i x ∈ G.lie) :
    (B (hessLin (aC S) hG (aC_ne S) U f) f).im = 0 := by
  have hD (i j : Fin 4) (x : Fine) :
      (D1 (aC S) U f i j x).conjTranspose = D1 (aC S) U f i j x := by
    rw [D1_scale (aC S) U f]
    simp only [Pi.smul_apply, Matrix.conjTranspose_smul, aC, ← Complex.ofReal_inv,
      Complex.star_def, Complex.conj_ofReal, D1_herm hU.gauge (fun μ z => (hf μ z).1)]
  have hcurl : (pair2 (aC S) (D1 (aC S) U f) (D1 (aC S) U f)).im = 0 := by
    unfold pair2
    simp only [Complex.im_sum]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    split_ifs
    · unfold pair0
      rw [Complex.im_sum]
      refine Finset.sum_eq_zero fun x _ => ?_
      simp only [aC, ← Complex.ofReal_pow, Complex.mul_im, Complex.ofReal_im, zero_mul,
        ntr_herm_im (hD i j x) (hD i j x), mul_zero, add_zero]
    · exact Complex.zero_im

  rw [pairForm1_symm (aC S), pairForm1_apply]
  change (pair1 (aC S) f (hessOp (aC S) hG U f)).im = 0
  rw [pair1_hessOp_eq (aC S) hG (aC_ne S) U f (fun i z => GaugeGroup.lie_subset_lieC (hf i z)),
    hessBil_scale (aC_ne S), hessBil_self, Complex.add_im, hcurl]
  simp only [aC, ← Complex.ofReal_pow, Complex.mul_im, Complex.ofReal_im, zero_mul,
    hessForm_im hU.gauge (fun i z => (hf i z).1), mul_zero, add_zero]

private lemma energy_diagonal_real (hU : LatticeKappa.IsGField G d.U)
    (f : Form1 N (SequenceAverages.N0 S)) (hf : ∀ i x, f i x ∈ G.lie)
    (hQ : ∀ c, (Q f c).conjTranspose = Q f c)
    (hR : ∀ x, (R (Ds1L (aC S) d.U f) x).conjTranspose = R (Ds1L (aC S) d.U f) x) :
    (B f (Δ f)).im = 0 := by
  have hH := retained_hessian_diagonal_real S hG d.U hU f hf
  let v := Ds1L (aC S) d.U f
  have hv (x : Fine) : (v x).conjTranspose = v x := (divergence_mem_lie S hG d.U hU f hf x).1
  have hrv (x : Fine) : (R v x).conjTranspose = R v x := hR x
  have hdiv : (pairForm0 (aC S) (R v) v).im = 0 := by
    simp only [pairForm0, wpair_apply, Complex.im_sum]
    refine Finset.sum_eq_zero fun x _ => ?_
    simp only [aC, ← Complex.ofReal_pow, Complex.mul_im, Complex.ofReal_im, zero_mul,
      ntr_herm_im (hrv x) (hv x), mul_zero, add_zero]
  have hconstraint : (∑ c : LBond S, (c.ac : ℂ) ^ 2 * ntr (Q f c * Q f c)).im = 0 := by
    rw [Complex.im_sum]
    refine Finset.sum_eq_zero fun c _ => ?_
    simp only [← Complex.ofReal_pow, Complex.mul_im, Complex.ofReal_im, zero_mul,
      ntr_herm_im (hQ c) (hQ c), mul_zero, add_zero]
  rw [lattice_energy_decomposition S hG d, Complex.add_im, Complex.add_im, hH, hdiv]
  simp only [Complex.mul_im, hconstraint, Complex.ofReal_im, mul_zero, zero_mul, add_zero]

/-- The vector energy pairing is real on the retained real forms of
a gauge field whose constraint average preserves the real Lie algebra. -/
theorem retained_vector_energy_real
    (hi : d.inN = fun _ => True) (hl : d.log = fun (W : Matˣ) => LogM (W : Mat))
    (hU : LatticeKappa.IsGField G d.U) (hK0 : UnitG' S hG d) (hKM : UnitMD S hG d)
    (hW : ∀ y ∈ SmallFieldBlocks.detB S.toDomSeq,
      ∀ x ∈ SmallFieldBlocks.Blk S.toDomSeq ((S.toDomSeq).sc y) y,
        (Wf S d.U y x : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hQ : ∀ A : Form1 N (SequenceAverages.N0 S), (∀ i x, A i x ∈ G.lie) →
      ∀ c, Q A c ∈ G.lie) :
    ∀ u w : Form1 N (SequenceAverages.N0 S), P u = u → P w = w →
      (∀ i z, u i z ∈ G.lie) → (∀ i z, w i z ∈ G.lie) → (B u (Δ w)).im = 0 := by
  have hRr (w : Form0 N (SequenceAverages.N0 S)) (hw : ∀ z, w z ∈ G.lie) :
      ∀ z, (R w z).conjTranspose = R w z :=
    RsD_hermitian_of_scalar_averages S hG d hU.gauge hK0 hKM
      (Qpseq_commutes_of_unitary_transports S d hi hl hW)
      (QpseqStar_commutes_of_unitary_transports S d hi hl hW) w (fun z => (hw z).1)
  have him (w : Form1 N (SequenceAverages.N0 S)) (hw : ∀ i z, w i z ∈ G.lie) :
      (B w (Δ w)).im = 0 :=
    energy_diagonal_real S hG d hU w hw (fun c => (hQ w hw c).1)
      (hRr _ (divergence_mem_lie S hG d.U hU w hw))
  have hcross (u w : Form1 N (SequenceAverages.N0 S)) (hu : P u = u) (hw : P w = w)
      (huR : ∀ i z, u i z ∈ G.lie) (hwR : ∀ i z, w i z ∈ G.lie) : (B u (Δ w)).im = 0 := by
    have huwr : ∀ i z, (u + w) i z ∈ G.lie := fun i z => hG.add_mem _ (huR i z) _ (hwR i z)
    have hh := him (u + w) huwr
    have he : B w (Δ u) = B u (Δ w) := by
      rw [pairForm1_symm (aC S) w, DAD_symm S hG d hK0 hKM u w hu hw]
    simp only [map_add, LinearMap.add_apply, he, Complex.add_im, him u huR, him w hwR,
      zero_add, add_zero] at hh
    linarith
  exact hcross

/-- The plaquette threshold for the test-field estimate is independent
of the gauge field, Dirichlet domain, and compressed inverses. -/
noncomputable def blockFormPlaquetteThresholdFor (hGc : IsClosed G.mats) (L : ℕ) (hL : 3 ≤ L) : ℝ :=
  let d₀ := Classical.choose (correctedField_estimates_of_plaquettes_uniform G hGc L hL)
  let dr := Classical.choose (Qseq_mem_lie_of_plaquettes_uniform G hGc hG L hL)
  let Kg := 18 * Real.sqrt N * (L : ℝ) ^ 2
  let Kp := 2 * Real.sqrt N
  let Kc := 252 * (N : ℝ) ^ 2 * (L : ℝ) ^ 4 * (2304 * (1 + (L : ℝ) ^ 4))
  min (min d₀ dr) (1 / (Kg + Kp + Kc + 1))

theorem blockFormPlaquetteThresholdFor_pos (hGc : IsClosed G.mats) (L : ℕ) (hL : 3 ≤ L) :
    0 < blockFormPlaquetteThresholdFor hG hGc L hL := by
  unfold blockFormPlaquetteThresholdFor
  exact lt_min (lt_min (Classical.choose_spec
    (correctedField_estimates_of_plaquettes_uniform G hGc L hL)).1
    (Classical.choose_spec (Qseq_mem_lie_of_plaquettes_uniform G hGc hG L hL)).1) (by positivity)

noncomputable def blockFormPlaquetteThreshold (hGc : IsClosed G.mats) : ℝ :=
  blockFormPlaquetteThresholdFor hG hGc S.L S.three_le_L

theorem blockFormPlaquetteThreshold_pos (hGc : IsClosed G.mats) :
    0 < blockFormPlaquetteThreshold S hG hGc :=
  blockFormPlaquetteThresholdFor_pos hG hGc S.L S.three_le_L

/-- The block-form estimate from the weighted corrected-test estimates at the actual
real Dirichlet operator. The plaquette inputs enter through these test estimates. -/
theorem block_form_dirichlet_of_test_field_bounds
    (hi : d.inN = fun _ => True) (hl : d.log = fun (W : Matˣ) => LogM (W : Mat))
    {ΩD : Set (Tor (ellT S.L S.mT))} (hΩD : d.ΩD = S.ef ⁻¹' ΩD)
    (hD : ∀ z ∈ S.Ω 1, ∀ x, dist x z ≤ 2 * sp S.L S.k 1 → x ∈ ΩD)
    (hRM : 4 * S.L ≤ S.R * S.L ^ S.mM)
    (hU : LatticeKappa.IsGField G d.U) (hα : d.aa ≤ 1)
    (hK0 : UnitG' S hG d) (hKM : UnitMD S hG d) (hKG : IsUnit (ckern P Δ))
    (hpos : ∀ v, P v = v → (∀ i z, v i z ∈ G.lie) → 0 ≤ (B v (Δ v)).re)
    (hW : ∀ y ∈ SmallFieldBlocks.detB S.toDomSeq,
      ∀ x ∈ SmallFieldBlocks.Blk S.toDomSeq ((S.toDomSeq).sc y) y,
        (Wf S d.U y x : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hQr : ∀ A : Form1 N (SequenceAverages.N0 S), (∀ i x, A i x ∈ G.lie) →
      ∀ b, Qseq S (fun _ => True) (fun W => LogM (W : Mat)) d.U A b ∈ G.lie)
    (μ : retainedLayerBonds S ΩD → Mat) (hμ : ∀ c, μ c ∈ G.lie) :
    let v := extendLayerData S μ
    let ν' := (1 - raisingError S d.U) (testInput S v)
    let f := field S d.U ν'
    let m := ∑ c : LBond S, c.ac ^ 6 * hs2 (v c)
    let C := (2 : ℝ) ^ 10 * 1280 ^ 2 * (1 + 4 * Real.sqrt N * 3 * 1280) ^ 2
    m / 2 ≤ (pairLB S N v (Q f)).re →
    layerSq S ν' ≤ (1 + 4 * Real.sqrt N * 3 * 1280) ^ 2 * m →
    (∑ c : LBond S, c.ac ^ 2 * hs2 (Q f c)) ≤ 9 / 4 * m →
    gradientSq S d.U f ≤ 128 * (1280 : ℝ) ^ 2 * layerSq S ν' →
    (∀ u : Form1 N (SequenceAverages.N0 S), P u = u → (∀ i x, u i x ∈ G.lie) →
      |(hessBil (a : ℂ) u u d.U).re| ≤ fineWeightedSq S u) →
    (∑ c : retainedLayerBonds S ΩD, c.val.ac ^ 6 * hs2 (μ c)) / (4 * C) ≤
      (pairLB S N v (Q (Gd (Qstar v)))).re := by
  intro v ν' f m C hpair hcorrected havg hGradient hCurvature
  let C₁ := 4 * Real.sqrt N * 3 * 1280
  have hvr (c : LBond S) : v c ∈ G.lie := extendLayerData_mem_lie S μ hμ c
  have hvs (c : LBond S) (hc : c ∉ retainedLayerBonds S ΩD) : v c = 0 :=
    extendLayerData_zero S μ hc
  have hQ : ∀ A : Form1 N (SequenceAverages.N0 S), (∀ i x, A i x ∈ G.lie) →
      ∀ b, Q A b ∈ G.lie := by
    simpa only [hi, hl] using hQr
  have hRr (w : Form0 N (SequenceAverages.N0 S)) (hw : ∀ z, w z ∈ G.lie) :
      ∀ z, (R w z).conjTranspose = R w z :=
    RsD_hermitian_of_scalar_averages S hG d hU.gauge hK0 hKM
      (Qpseq_commutes_of_unitary_transports S d hi hl hW)
      (QpseqStar_commutes_of_unitary_transports S d hi hl hW) w (fun z => (hw z).1)
  have hcross := retained_vector_energy_real S hG d hi hl hU hK0 hKM hW hQ
  have hGr := GsD_mem_lie_of_pair_real S hG d hKG hcross
  obtain ⟨hfR, hfD⟩ := correctedField_dirichlet S hG (by omega) hD d.U hU hQr v hvr hvs
  have hf : P f = f := by simpa only [hΩD] using hfD
  have hmuPair : m / 2 ≤ (pairLB S N v (Q f)).re := hpair
  have hqSq : (∑ c : LBond S, c.ac ^ 2 * hs2 (Q f c)) ≤ 9 / 4 * m := havg
  have hweight : fineWeightedSq S f ≤ 2 * (1280 : ℝ) ^ 2 * layerSq S ν' := by
    rw [fineWeightedSq_apply]
    exact field_weighted_bound S d.U hU ν'
  have hgrad : gradientSq S d.U f ≤ 128 * (1280 : ℝ) ^ 2 * layerSq S ν' :=
    hGradient
  have hcurl := curl_energy_le_gradient S d.U f
  have hdiv := divergence_energy_le_gradient S d.U hU.gauge f
  have hv : ∀ z, Ds1L (aC S) d.U f z ∈ G.lie := divergence_mem_lie S hG d.U hU f hfR
  have hcurv := hCurvature f hf hfR
  have hm : 0 ≤ m := Finset.sum_nonneg fun c _ =>
    mul_nonneg (pow_nonneg (LBond.ac_pos c).le _) (hs2_nonneg _)
  have hC₁ : 0 ≤ C₁ := by dsimp [C₁]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  have henergy : (B f (Δ f)).re ≤ C * m := lattice_energy_of_test_field_bounds S hG d
    hK0 hKM f hα (fun c => (hQ f hfR c).1) (fun z => (hv z).1) (hRr _ hv)
    (by norm_num : (1 : ℝ) ≤ 1280) hC₁ hm (hessian_energy_split S hG d.U f hfR)
    hcurl hcurv hdiv hqSq hweight hgrad hcorrected
  have hg := block_solution_mem_lie S hG d (fun A _ => hQ A) hGr v hvr
  rw [← extendLayerData_weight S μ]
  exact block_form_dirichlet_lattice S hG d hK0 hKM hKG hpos v hg f hf hfR hC hmuPair henergy

/-- The torus plaquette estimates supply the corrected-test bounds. -/
theorem block_form_dirichlet_from_real_operators_at_threshold (hGc : IsClosed G.mats)
    (hi : d.inN = fun _ => True) (hl : d.log = fun (W : Matˣ) => LogM (W : Mat))
    {ΩD : Set (Tor (ellT S.L S.mT))} (hΩD : d.ΩD = S.ef ⁻¹' ΩD)
    (hD : ∀ z ∈ S.Ω 1, ∀ x, dist x z ≤ 2 * sp S.L S.k 1 → x ∈ ΩD)
    (hRM : 4 * S.L ≤ S.R * S.L ^ S.mM)
    (hn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    (hU : LatticeKappa.IsGField G d.U) (hα : d.aa ≤ 1)
    (hK0 : UnitG' S hG d) (hKM : UnitMD S hG d) (hKG : IsUnit (ckern P Δ))
    (hpos : ∀ v, P v = v → (∀ i z, v i z ∈ G.lie) → 0 ≤ (B v (Δ v)).re)
    (hW : ∀ y ∈ SmallFieldBlocks.detB S.toDomSeq,
      ∀ x ∈ SmallFieldBlocks.Blk S.toDomSeq ((S.toDomSeq).sc y) y,
        (Wf S d.U y x : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ) :
    ∀ {εp : ℝ}, 0 ≤ εp → εp ≤ blockFormPlaquetteThreshold S hG hGc →
      (∀ j ≤ S.k, PlaqBoundHS d.U ((S.toDomSeq).Ω j) (εp * (a / sp S.L S.k j) ^ 2)) →
      ∀ μ : retainedLayerBonds S ΩD → Mat, (∀ c, μ c ∈ G.lie) →
        let v := extendLayerData S μ
        let C := (2 : ℝ) ^ 10 * 1280 ^ 2 * (1 + 4 * Real.sqrt N * 3 * 1280) ^ 2
        (∑ c : retainedLayerBonds S ΩD, c.val.ac ^ 6 * hs2 (μ c)) / (4 * C) ≤
          (pairLB S N v (Q (Gd (Qstar v)))).re := by
  let d₀ := Classical.choose (correctedField_estimates_of_plaquettes_uniform G hGc S.L S.three_le_L)
  let dr := Classical.choose (Qseq_mem_lie_of_plaquettes_uniform G hGc hG S.L S.three_le_L)
  have htests := (Classical.choose_spec
    (correctedField_estimates_of_plaquettes_uniform G hGc S.L S.three_le_L)).2 S rfl
  have hreal := (Classical.choose_spec
    (Qseq_mem_lie_of_plaquettes_uniform G hGc hG S.L S.three_le_L)).2 S rfl
  let Kg := 18 * Real.sqrt N * (S.L : ℝ) ^ 2
  let Kp := 2 * Real.sqrt N
  let Kc := 252 * (N : ℝ) ^ 2 * (S.L : ℝ) ^ 4 * (2304 * (1 + (S.L : ℝ) ^ 4))
  have hKg : 0 ≤ Kg := by dsimp [Kg]; positivity
  have hKp : 0 ≤ Kp := by dsimp [Kp]; positivity
  have hKc : 0 ≤ Kc := by dsimp [Kc]; positivity
  let K := Kg + Kp + Kc + 1
  have hK : 0 < K := by dsimp [K]; positivity
  intro εp hε hδ₀ hP μ hμ
  have hδ : εp ≤ min (min d₀ dr) (1 / K) := hδ₀
  have hδ' : εp ≤ min d₀ dr := hδ.trans (min_le_left _ _)
  have hεK : K * εp ≤ 1 := by
    have hh := (le_div_iff₀ hK).mp (hδ.trans (min_le_right _ _))
    simpa only [mul_comm] using hh
  have hsmallg : Kg * εp ≤ 1 :=
    (mul_le_mul_of_nonneg_right (show Kg ≤ K by dsimp [K]; linarith) hε).trans hεK
  have hsmallp : Real.sqrt N * εp ≤ 1 / 2 := by
    have hh := (mul_le_mul_of_nonneg_right (show Kp ≤ K by dsimp [K]; linarith) hε).trans hεK
    dsimp [Kp] at hh
    linarith
  have hsmallc : (252 * (N : ℝ) ^ 2 * (S.L : ℝ) ^ 4 * εp) *
      (2304 * (1 + (S.L : ℝ) ^ 4)) ≤ 1 := by
    calc
      _ = Kc * εp := by dsimp [Kc]; ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right (show Kc ≤ K by dsimp [K]; linarith) hε).trans hεK
  let v := extendLayerData S μ
  let ν' := (1 - raisingError S d.U) (testInput S v)
  let f := field S d.U ν'
  have hvr (c : LBond S) : v c ∈ G.lie := extendLayerData_mem_lie S μ hμ c
  have hQr := hreal hRM hn d.U hU hε (hδ'.trans (min_le_right _ _)) hP
  obtain ⟨hPair, hCorrected, hAverage⟩ := htests hRM hn d.U hU hε
    (hδ'.trans (min_le_left _ _)) hP v (fun c => (hvr c).1)
  have hGradient : gradientSq S d.U f ≤ 128 * (1280 : ℝ) ^ 2 * layerSq S ν' :=
    field_gradient_bound S hRM d.U hU hε hsmallg hP ν'
  have hRML : (S.L : ℝ) < ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    exact_mod_cast (show S.L < S.R * S.L ^ S.mM by have := S.Lpos; omega)
  refine block_form_dirichlet_of_test_field_bounds S hG d hi hl hΩD hD hRM hU hα
    hK0 hKM hKG hpos hW hQr μ hμ ?_ hCorrected ?_ hGradient ?_
  · simpa only [hi, hl] using hPair
  · simpa only [hi, hl, layerSq] using hAverage
  · intro u _ hu
    exact curvature_energy_le_weighted S hG hRML d.U hU.gauge hε hsmallp hsmallc hP u
      (fun i x => GaugeGroup.lie_subset_lieC (hu i x))

/-- The concrete block form under the retained real operator hypotheses. -/
theorem block_form_dirichlet_from_real_operators (hGc : IsClosed G.mats)
    (hi : d.inN = fun _ => True) (hl : d.log = fun (W : Matˣ) => LogM (W : Mat))
    {ΩD : Set (Tor (ellT S.L S.mT))} (hΩD : d.ΩD = S.ef ⁻¹' ΩD)
    (hD : ∀ z ∈ S.Ω 1, ∀ x, dist x z ≤ 2 * sp S.L S.k 1 → x ∈ ΩD)
    (hRM : 4 * S.L ≤ S.R * S.L ^ S.mM)
    (hn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    (hU : LatticeKappa.IsGField G d.U) (hα : d.aa ≤ 1)
    (hK0 : UnitG' S hG d) (hKM : UnitMD S hG d) (hKG : IsUnit (ckern P Δ))
    (hpos : ∀ v, P v = v → (∀ i z, v i z ∈ G.lie) → 0 ≤ (B v (Δ v)).re)
    (hW : ∀ y ∈ SmallFieldBlocks.detB S.toDomSeq,
      ∀ x ∈ SmallFieldBlocks.Blk S.toDomSeq ((S.toDomSeq).sc y) y,
        (Wf S d.U y x : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {εp : ℝ}, 0 ≤ εp → εp ≤ δ →
      (∀ j ≤ S.k, PlaqBoundHS d.U ((S.toDomSeq).Ω j) (εp * (a / sp S.L S.k j) ^ 2)) →
      ∀ μ : retainedLayerBonds S ΩD → Mat, (∀ c, μ c ∈ G.lie) →
        let v := extendLayerData S μ
        let C := (2 : ℝ) ^ 10 * 1280 ^ 2 * (1 + 4 * Real.sqrt N * 3 * 1280) ^ 2
        (∑ c : retainedLayerBonds S ΩD, c.val.ac ^ 6 * hs2 (μ c)) / (4 * C) ≤
          (pairLB S N v (Q (Gd (Qstar v)))).re := by
  exact ⟨blockFormPlaquetteThreshold S hG hGc, blockFormPlaquetteThreshold_pos S hG hGc,
    block_form_dirichlet_from_real_operators_at_threshold S hG d hGc hi hl hΩD hD
      hRM hn hU hα hK0 hKM hKG hpos hW⟩

end LayerBump
end BlockFormDirichlet
end CoreLean
