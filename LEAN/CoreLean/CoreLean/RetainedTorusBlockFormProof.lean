module

public import CoreLean.RetainedTorusBlockForm
public import CoreLean.RetainedTestFieldProof
public import CoreLean.WideRealBlockTransports

@[expose] public section

/-! The variational lower bound at the physical torus propagator. -/

namespace CoreLean.BlockFormDirichlet

open Lattices SeqDom SequenceIndex SequenceAverages SequenceOperators
  SequenceSymmetry ConcretePairing PairConcrete SmallFieldBlocks SFBounds
  BlockHolonomies WalkBridge WalkLocal LayerBump CompressedInverse
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Form" => Form1 N (SequenceAverages.N0 S)
local notation "logM" => fun W : Matˣ => LogM (W : Mat)

omit [NeZero N] in
private theorem torusBlockForm_corrected_lie (hGc : IsClosed G.mats) (hG : G.LieInput)
    (U : Config N (SequenceAverages.N0 S)) (hU : LatticeKappa.IsGField G U)
    (hQ : ∀ A : Form, (∀ i x, A i x ∈ G.lie) →
      ∀ b, Qseq S (fun _ => True) logM U A b ∈ G.lie)
    (μ : LBond S → Mat) (hμ : ∀ b, μ b ∈ G.lie) (b : LBond S) :
    ((1 - raisingError S U) (testInput S μ)) b ∈ G.lie := by
  classical
  let ν := testInput S μ
  have hν (c : LBond S) : ν c ∈ G.lie := by
    change (c.ac : ℂ)^2 • μ c ∈ G.lie
    rw [← Complex.ofReal_pow]
    exact G.smul_mem_lie (hμ c) _
  have he (c : LBond S) : raisingEntry S U b c (ν c) ∈ G.lie := by
    by_cases hc : c.scale + 1 = b.scale
    · rw [raisingEntry_apply_of_next S U b c hc]
      exact hQ (singleBump S U c (ν c)) (fun i x =>
        G.smul_mem_lie (GaugeGroup.Ad_mem_lie (hU.hol_mem _) (hν c)) _) b
    · simpa only [raisingEntry, ite_eq_right hc, LinearMap.zero_apply] using G.zero_mem_lie
  have hRaise : raisingError S U ν b ∈ G.lie := by
    rw [raisingError_apply]
    exact RelativeAverage.sum_mem_lie G hGc _ _ fun c _ => he c
  change ν b - raisingError S U ν b ∈ G.lie
  rw [sub_eq_add_neg]
  exact hG.add_mem _ (hν b) _ (G.neg_mem_lie hRaise)

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 6000 in
/-- Apply the concrete energy and variational estimates at the same
physical propagator as in the positivity and invertibility hypotheses. -/
theorem retained_torus_block_form_at (hGc : IsClosed G.mats) (hG : G.LieInput)
    (U : Config N (SequenceAverages.N0 S)) (hU : LatticeKappa.IsGField G U)
    (hRM : 4 * S.L ≤ S.R * S.L ^ S.mM)
    (hInv : RetainedPropagatorInvertible hG Set.univ U)
    (hPos : RetainedPropagatorPositivity hG Set.univ U)
    (hW : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y,
      (Wf S U y x : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hQ : ∀ A : Form, (∀ i x, A i x ∈ G.lie) →
      ∀ b, Qseq S (fun _ => True) logM U A b ∈ G.lie)
    {CQ εp : ℝ} (hCQ : 0 ≤ CQ) (hε : 0 ≤ εp)
    (hsmallp : Real.sqrt N * εp ≤ 1 / 2)
    (hsmallc : (252 * (N : ℝ)^2 * (S.L : ℝ)^4 * εp) *
      (2304 * (1 + (S.L : ℝ)^4)) ≤ 1)
    (hP : ∀ j ≤ S.k, PlaqBoundHS U (S.toDomSeq.Ω j) (εp * (a0 S / sp S.L S.k j)^2))
    (hTest : RetainedTestFieldClaims G S U CQ) :
    RetainedTorusBlockFormClaims hG S U (4 * torusBlockEnergyCoefficient N CQ)⁻¹ := by
  classical
  let d : Data S N := ⟨fun _ => True, logM, U, 0, 1, Set.univ⟩
  let Δ := DeltaAD S hG d.inN d.log U 1 d.ΩD (aC_ne S)
  let B := pairForm1 (N := N) (n := SequenceAverages.N0 S) (aC S)
  let P : Module.End ℂ Form := piF1 hG Set.univ
  let Q := Qseq S (fun _ => True) logM U
  let Qstar := QseqStar S (fun _ => True) logM U
  let Gvec := GsD S hG (fun _ => True) logM U 1 Set.univ (aC_ne S)
  have hK : UnitG' S hG d := hInv.1
  have hM : UnitMD S hG d := hInv.2.1
  have hGvec : IsUnit (ckern P Δ) := hInv.2.2
  have hΔpos (v : Form) (hv : P v = v) (hvR : ∀ i x, v i x ∈ G.lie) :
      0 ≤ (B v (Δ v)).re := by
    by_cases hv0 : v = 0
    · simp only [hv0, B, map_zero, Complex.zero_re, le_refl]
    · rw [pairForm1_symm]
      exact ((hPos.2.2.2.2.2 v hv hvR hv0).2).le
  have hR (v : Form0 N (SequenceAverages.N0 S)) (hv : ∀ x, v x ∈ G.lie) :
      ∀ x, (RsD S hG d.inN d.log U 1 Set.univ v x).conjTranspose =
        RsD S hG d.inN d.log U 1 Set.univ v x :=
    RsD_hermitian_of_scalar_averages S hG d hU.gauge hK hM
      (Qpseq_commutes_of_unitary_transports S d rfl rfl hW)
      (QpseqStar_commutes_of_unitary_transports S d rfl rfl hW) v (fun x => (hv x).1)
  have hcross := retained_vector_energy_real S hG d rfl rfl hU hK hM hW hQ
  have hReal := GsD_mem_lie_of_pair_real S hG d hGvec hcross
  have hc1 : 0 ≤ functionFieldC1 N CQ := by unfold functionFieldC1; positivity
  have hC : 0 < torusBlockEnergyCoefficient N CQ := by unfold torusBlockEnergyCoefficient; positivity
  have hRML : (S.L : ℝ) < ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    exact_mod_cast (show S.L < S.R * S.L ^ S.mM from by have := S.Lpos; omega)
  intro μ hμ
  let ν' := (1 - raisingError S U) (testInput S μ)
  let f := field S U ν'
  let m := ∑ c : LBond S, c.ac^6 * hs2 (μ c)
  have hν' : ∀ c, ν' c ∈ G.lie := torusBlockForm_corrected_lie hGc hG U hU hQ μ hμ
  have hfR : ∀ i x, f i x ∈ G.lie :=
    (field_dirichlet S hG Set.univ (Set.subset_univ _) U hU ν'
      (by simp [retainedLayerBonds]) hν').1
  have hf : P f = f := piF1_lie S hG (fun i x => GaugeGroup.lie_subset_lieC (hfR i x))
  obtain ⟨_, _, hPair, hCorrected, hAvg⟩ := hTest.corrected_estimates μ hμ
  change m / 2 ≤ (pairForm1 (a0 S : ℂ) (Qstar μ) f).re at hPair
  rw [QseqStar_spec] at hPair
  obtain ⟨hWeight, hGrad, _⟩ := hTest.field_estimates ν' hν'
  have hweight : fineWeightedSq S f ≤ 2 * (1280 : ℝ)^2 * layerSq S ν' := by
    rw [fineWeightedSq_apply]
    exact hWeight
  have hgrad : gradientSq S U f ≤ 128 * (1280 : ℝ)^2 * layerSq S ν' := hGrad
  have hv := divergence_mem_lie S hG U hU f hfR
  have hm : 0 ≤ m := Finset.sum_nonneg fun c _ =>
    mul_nonneg (pow_nonneg (LBond.ac_pos c).le _) (hs2_nonneg _)
  have henergy : (B f (Δ f)).re ≤ torusBlockEnergyCoefficient N CQ * m :=
    lattice_energy_of_test_field_bounds S hG d hK hM f le_rfl (fun c => (hQ f hfR c).1)
      (fun x => (hv x).1) (hR _ hv) (by norm_num : (1 : ℝ) ≤ 1280) hc1 hm
      (hessian_energy_split S hG U f hfR) (curl_energy_le_gradient S U f)
      (curvature_energy_le_weighted S hG hRML U hU.gauge hε hsmallp hsmallc hP f
        (fun i x => GaugeGroup.lie_subset_lieC (hfR i x)))
      (divergence_energy_le_gradient S U hU.gauge f) hAvg hweight hgrad hCorrected
  have hgReal : ∀ i x, Gvec (Qstar μ) i x ∈ G.lie :=
    block_solution_mem_lie S hG d (fun A _ => hQ A) hReal μ hμ
  have hlower := block_form_dirichlet_lattice S hG d hK hM hGvec hΔpos μ hgReal f hf hfR
    hC hPair henergy
  let q := Q (Gvec (Qstar μ))
  let p := pairLB S N μ q
  have hsum : p = ∑ c, (c.ac : ℂ)^4 * ntr (μ c * q c) := by
    simp only [p, wpair_apply, Complex.ofReal_pow]
  have hpR : p.im = 0 := by
    rw [hsum, Complex.im_sum]
    refine Finset.sum_eq_zero fun c _ => ?_
    have hc : (ntr (μ c * q c)).im = 0 := ntr_herm_im (hμ c).1 (hQ _ hgReal c).1
    simp only [← Complex.ofReal_pow, Complex.mul_im, Complex.ofReal_im, zero_mul, hc,
      mul_zero, add_zero]
  refine ⟨hsum, hpR, ?_⟩
  change (4 * torusBlockEnergyCoefficient N CQ)⁻¹ * m ≤ p.re
  rw [mul_comm, ← div_eq_mul_inv]
  exact hlower

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 6500 in
/-- The block-form proposition on the torus, with the common parameters
of the propagator corollary in both regimes. -/
theorem retained_torus_block_form (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (hG : G.LieInput) (hconn : IsConnected (G.carrier : Set Matˣ)) (L : ℕ) (hL : 3 ≤ L)
    {c4 CQ : ℝ} (hc4 : 0 < c4) (hCQ : 3 ≤ CQ) : RetainedTorusBlockFormTheorem hG L c4 CQ := by
  classical
  obtain ⟨P, hP₁, hPsf, ha, _, _, _, hP⟩ := retained_propagator_corollary G hGc hG hconn L hL hc4
  obtain ⟨_, _, _, _, hProp⟩ := hP 0 1 le_rfl (by norm_num) one_pos le_rfl
  obtain ⟨cf, C3, hcf, hcfCap, hC3, hTest⟩ := retained_test_field G hGc hG L hL hc4 hCQ
  obtain ⟨cr, hcr, hQ⟩ := Qseq_mem_lie_of_plaquettes_uniform_active G hGc hG L hL
  obtain ⟨cw, hcw, hWF⟩ := Wf_mem_G_of_scaled_plaquettes ((L - 1) / 2) (by omega) G hGc
  let C := torusBlockEnergyCoefficient N CQ
  let Gcap := 18 * Real.sqrt N * (L : ℝ)^2
  let Pcap := 2 * Real.sqrt N
  let Kcap := (252 * (N : ℝ)^2 * (L : ℝ)^4) * (2304 * (1 + (L : ℝ)^4))
  let Tcap := 2 * (functionFieldC0 N L C3 * (1 + functionFieldC1 N CQ))
  let k := Gcap + Pcap + Kcap + Tcap + 1
  have hCQ₀ : 0 ≤ CQ := by linarith only [hCQ]
  have hGcap : 0 ≤ Gcap := by dsimp only [Gcap]; positivity
  have hPcap : 0 ≤ Pcap := by dsimp only [Pcap]; positivity
  have hKcap : 0 ≤ Kcap := by dsimp only [Kcap]; positivity
  have hTcap : 0 ≤ Tcap := by
    dsimp only [Tcap, functionFieldC0, functionFieldC1]
    positivity
  have hk : 0 < k := by dsimp only [k]; positivity
  let cb := min (min cf cr) (min (cw / (L : ℝ)^2) (1 / k))
  have hcb : 0 < cb := by
    have hL₀ : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
    exact lt_min (lt_min hcf hcr) (lt_min (div_pos hcw (by positivity)) (by positivity))
  have hC1 : 1 ≤ 1 + functionFieldC1 N CQ := by
    suffices 0 ≤ functionFieldC1 N CQ by linarith only [this]
    unfold functionFieldC1
    positivity
  have hC : 1 ≤ C := one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hC1)
  have hγ : 0 < (4 * C)⁻¹ := inv_pos.mpr (by linarith only [hC])
  have hγ₁ : (4 * C)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith only [hC])
  refine ⟨P, hP₁, hPsf, ha, cf, cb, (4 * C)⁻¹, hcf, hcfCap, hcb,
    (min_le_left _ _).trans (min_le_left _ _), hγ, hγ₁, rfl, ?_⟩
  intro S hSL hR U hU α hα₀ hReg hsmall hRegime εp hε hεcb hPlaq
  have hR' : 21 * S.L ≤ S.R := by
    rw [hSL]
    exact P.size.R_sf_ge.trans hR
  have hRM : 4 * S.L ≤ S.R * S.L ^ S.mM := by
    have h₁ : 4 * S.L ≤ S.R := by omega
    exact h₁.trans (Nat.le_mul_of_pos_right _ (pow_pos S.Lpos _))
  have hm2 : 2 ≤ S.mM := P.size.m_sf_two.trans
    (hRegime.elim (fun h => hPsf.trans h.1) (fun h => h.1))
  have hn := hn_of_mM S hm2
  let Ω : Set (Tor (ellT S.L S.mT)) := Set.univ
  let A : Form1 N (SequenceAverages.N0 S) := 0
  have hWide : WideDom S (S.ef ⁻¹' Ω) := fun _ _ _ _ => Set.mem_univ _
  have hReg' : S.toDomSeq.RegWide G S.mM U α (dirichletRegularSites S Ω) := by
    intro j hj c s hs _
    exact hReg j hj c s hs (fun _ _ => Set.mem_univ _)
  have hA (i : Fin 4) (x : Site (SequenceAverages.N0 S)) (_ : x ∈ nearD S (S.ef ⁻¹' Ω)) :
      A i x ∈ G.lieC := by simpa only [A, Pi.zero_apply] using GaugeGroup.lie_subset_lieC G.zero_mem_lie
  have hAreg : RegCovFieldOn S (nearD S (S.ef ⁻¹' Ω)) U A 0 := by
    constructor <;> intros <;> simp [A, Ad]
  have hRegime' :
      (P.size.m₁ ≤ S.mM ∧ 10 * S.L^S.mM < S.L^S.mT ∧
        ∀ (hM : 12 ≤ S.L ^ S.mM) (hR' : 12 * S.L ≤ S.R), GridDirichlet S hM hR' Ω) ∨
      (P.size.m_sf ≤ S.mM ∧ ∃ u : Site (SequenceAverages.N0 S) → Matˣ,
        (∀ x, u x ∈ G.carrier) ∧ U = (RelativeAverage.oneC (N := N)).gauge u) := by
    rcases hRegime with ⟨hm, hT⟩ | h
    · exact Or.inl ⟨hm, hT, fun _ _ => Or.inl rfl⟩
    · exact Or.inr h
  obtain ⟨hOp, _⟩ := hProp S hSL hR Ω hWide U α hα₀ hU hReg' A hA 0 le_rfl hAreg
    (by rwa [add_zero]) hRegime'
  have hcfg : AverageHolo.moveC U (truncD S (S.ef ⁻¹' Ω) A) = U := by
    funext i x
    simp [AverageHolo.moveC, truncD, A]
  have hI : RetainedPropagatorInvertible hG Set.univ U := by
    simpa only [hcfg, Ω] using hOp.invertible
  have hPos : RetainedPropagatorPositivity hG Set.univ U := hOp.positive
  have hεcf : εp ≤ cf := hεcb.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hεreal : εp ≤ cr := hεcb.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hεw : εp * (S.L : ℝ)^2 ≤ cw := by
    rw [hSL]
    have hLp : (0 : ℝ) < L := by exact_mod_cast (show 0 < L from by omega)
    exact (le_div_iff₀ (pow_pos hLp _)).mp
      (hεcb.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hεk := (le_div_iff₀ hk).mp (hεcb.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hGε : Gcap * εp ≤ 1 :=
    (mul_le_mul_of_nonneg_right (show Gcap ≤ k by dsimp only [k]; linarith) hε).trans
      (by rwa [mul_comm])
  have hPε : Pcap * εp ≤ 1 :=
    (mul_le_mul_of_nonneg_right (show Pcap ≤ k by dsimp only [k]; linarith) hε).trans
      (by rwa [mul_comm])
  have hKε : Kcap * εp ≤ 1 :=
    (mul_le_mul_of_nonneg_right (show Kcap ≤ k by dsimp only [k]; linarith) hε).trans
      (by rwa [mul_comm])
  have hTε : Tcap * εp ≤ 1 :=
    (mul_le_mul_of_nonneg_right (show Tcap ≤ k by dsimp only [k]; linarith) hε).trans
      (by rwa [mul_comm])
  have hsmallp : Real.sqrt N * εp ≤ 1 / 2 := by dsimp only [Pcap] at hPε; linarith only [hPε]
  have hsmallc :
      (252 * (N : ℝ)^2 * (S.L : ℝ)^4 * εp) * (2304 * (1 + (S.L : ℝ)^4)) ≤ 1 := by
    rw [show (252 * (N : ℝ)^2 * (S.L : ℝ)^4 * εp) * (2304 * (1 + (S.L : ℝ)^4)) =
      Kcap * εp by rw [hSL]; dsimp only [Kcap]; ring]
    exact hKε
  have hsmallt : functionFieldC0 N S.L C3 * (1 + functionFieldC1 N CQ) * εp ≤ 1 / 2 := by
    rw [hSL]
    dsimp only [Tcap] at hTε
    linarith only [hTε]
  have hsmallg : 18 * Real.sqrt N * (S.L : ℝ)^2 * εp ≤ 1 := by
    rw [hSL]
    exact hGε
  have hTest' := (hTest S hSL hRM U hU hε hεcf hPlaq hsmallg hsmallt).2
  have hWf := hWF S (by simp only [hS, hSL])
    (by exact_mod_cast (show 2 * S.L ≤ S.R * S.L ^ S.mM by omega))
    hn U hU εp hε hεw hPlaq
  have hW (y) (hy : y ∈ detB S.toDomSeq) (x) (_ : x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y) :
      (Wf S U y x : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ := G.unitary _ (hWf y hy x)
  exact retained_torus_block_form_at hGc hG U hU hRM hI hPos hW
    (hQ S hSL hRM (fun l _ => hn l) U hU hε hεreal hPlaq)
    hCQ₀ hε hsmallp hsmallc hPlaq hTest'

end

end CoreLean.BlockFormDirichlet
