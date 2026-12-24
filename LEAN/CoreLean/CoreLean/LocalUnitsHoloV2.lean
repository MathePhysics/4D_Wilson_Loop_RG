module

public import CoreLean.LocalUnitsHoloV

@[expose] public section

/-! # `lem:local-units`(iii): the holomorphy of `𝒱_□`

* `vcomm_analyticAt`: `K(h_□)(U_p)B` is analytic in `p` where `Q(U_p)` is analytic at the layer bonds whose initial block
  centre lies in `□̃⁴`: at a bond whose stencil misses `{h_□ ≠ 0}` it vanishes for every `p`
  (`retained_vector_commutator_stencil_zero`), at the other bonds it is `h_□(x)Asop B(x, μ) − Asop(h_□B)(x, μ)`, whose
  boxes lie near `□` (`layer_center_near_of_box`, `Asop_coord_analyticAt`);
* `unitV_holo`: `𝒱_□` is analytic along `U_{v'}` where `G_□` and `(DPD^*)_□` are. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SFBounds WalkBridge SequenceOperators WalkLocal PartitionUnity SmallFieldBlocks
  Transports LatticePaths BlockFormDirichlet.LayerBump

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "QQ" => SequenceAverages.Qseq S (fun _ => True) (fun W => LogM (W : Mat))

/-- **`K(h_□)(U_p)B` is analytic** where `Q(U_p)` is analytic at the layer bonds whose initial block centre lies in
`□̃⁴`. -/
theorem vcomm_analyticAt {G : GaugeGroup N} (hG : G.LieInput) {q : Cube S hM hR}
    (hq : (toDomainsDirichlet S hM hR hD).InD q) (hML : 12 * S.L ^ 2 ≤ S.L ^ S.mM)
    (hRMS : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) (hmM : 2 ≤ S.mM)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (Uf : E → Config N (SequenceAverages.N0 S)) {p₀ : E}
    (hU : ∀ μ z, AnalyticAt ℂ (fun p => (Uf p μ z : Mat)) p₀)
    (hQG : ∀ c : SequenceIndex.LBond S, (WalkLocal.layerInitialCenter c).1 ∈ enl q 4 →
      ∀ B : Form1 N (SequenceAverages.N0 S), AnalyticAt ℂ (fun p => QQ (Uf p) B c) p₀)
    (B : Form1 N (SequenceAverages.N0 S)) :
    AnalyticAt ℂ (fun p => retainedVectorCommutator hG (Uf p) (hWDir S hM hR hD q) B) p₀ := by
  have hs := sM_pos (S := S) q.1
  refine analyticAt_pi_iff.2 fun μ => SFBounds.pi_analyticAt fun x => ?_
  by_cases ha : ∃ z ∈ retainedVectorStencil q.1 x, hWDir S hM hR hD q z ≠ 0
  · obtain ⟨z, hz, h0⟩ := ha
    have hxc := stencil_active_near hD hML hz h0 (w := x) (by rw [dinf_self'']; omega)
    have hQ : ∀ c : SequenceIndex.LBond S, (x, μ) ∈ SFBounds.Bq S c.scale (initialFine S c) c.1.2.2 →
        ∀ B' : Form1 N (SequenceAverages.N0 S), AnalyticAt ℂ (fun p => QQ (Uf p) B' c) p₀ := fun c hc =>
      hQG c (layer_center_near_of_box hD hq hRMS hmM c (Finset.mem_filter.1 hc).2.1 (by linarith))
    have h1 := (Asop_coord_analyticAt hG (hn_of_mM S hmM) Uf hU B μ x hQ).fun_const_smul
      (c := ((hWDir S hM hR hD q x : ℝ) : ℂ))
    have h2 := Asop_coord_analyticAt hG (hn_of_mM S hmM) Uf hU (HL (hWDir S hM hR hD q) B) μ x hQ
    exact h1.sub h2
  · have h0 : ∀ z ∈ retainedVectorStencil q.1 x, hWDir S hM hR hD q z = 0 :=
      fun z hz => not_not.mp fun hh => ha ⟨z, hz, hh⟩
    refine (analyticAt_const : AnalyticAt ℂ (fun _ : E => (0 : Mat)) p₀).congr
      (Filter.Eventually.of_forall fun p => ?_)
    beta_reduce
    rw [retained_vector_commutator_stencil_zero hG hM hR hD hq hML hRMS (hn_of_mM S hmM) (Uf p) B μ x h0]

include hme heM in
/-- **(W2), holomorphy of `𝒱_□`**: `v' ↦ 𝒱_□(U_{v'})` is analytic at `v` where `G_□` and `(DPD^*)_□` are analytic
along `U_{v'}` and `Q` is analytic at the layer bonds whose initial block centre lies in `□̃⁴`. -/
theorem unitV_holo {G : GaugeGroup N} (hG : G.LieInput) {q : Cube S hM hR}
    (hq : (toDomainsDirichlet S hM hR hD).InD q) (hML : 12 * S.L ^ 2 ≤ S.L ^ S.mM)
    (hRMS : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) (hmM : 2 ≤ S.mM) (U : Config N (SequenceAverages.N0 S))
    (v : Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) ×
      Form1 N (SequenceAverages.N0 S))
    (hGs : ∀ A : Form1 N (SequenceAverages.N0 S),
      AnalyticAt ℂ (fun v' => vectorCubeGreen hM hR hme heM hD hG (Quad.move U v').U q A) v)
    (hPP : ∀ A : Form1 N (SequenceAverages.N0 S),
      AnalyticAt ℂ (fun v' => vectorCubeProjectionPart hM hR hme heM hD hG (Quad.move U v').U q A) v)
    (hQG : ∀ c : SequenceIndex.LBond S, (WalkLocal.layerInitialCenter c).1 ∈ enl q 4 →
      ∀ B : Form1 N (SequenceAverages.N0 S), AnalyticAt ℂ (fun v' => QQ (Quad.move U v').U B c) v) :
    AnalyticAt ℂ (fun v' => LinearMap.toContinuousLinearMap
      (unitV (hD := hD) hme heM hG q (Quad.move U v').U)) v := by
  have hU := move_val_analyticAt U v
  let H : Form1 N (SequenceAverages.N0 S) →L[ℂ] Form1 N (SequenceAverages.N0 S) :=
    LinearMap.toContinuousLinearMap (HL (hWDir S hM hR hD q))
  let R : Form1 N (SequenceAverages.N0 S) →L[ℂ] Form1 N (SequenceAverages.N0 S) :=
    LinearMap.toContinuousLinearMap (restrictBondsL (S.ef ⁻¹' ΩD))
  -- the operator after `G_□`
  have hM' : AnalyticAt ℂ (fun v' => LinearMap.toContinuousLinearMap
      (restrictBondsL (S.ef ⁻¹' ΩD) ∘ₗ ((HL (hWDir S hM hR hD q) * WalkLocal.Asop S hG (Quad.move U v').U -
        WalkLocal.Asop S hG (Quad.move U v').U * HL (hWDir S hM hR hD q)) -
        HL (hWDir S hM hR hD q) * vectorCubeProjectionPart hM hR hme heM hD hG (Quad.move U v').U q))) v := by
    refine WalkLocal.triple_linear_family_analyticAt fun B => ?_
    have h1 := vcomm_analyticAt hD hG hq hML hRMS hmM (fun v' => (Quad.move U v').U) hU hQG B
    have h2 := (H.analyticAt _).comp (hPP B)
    have h3 := (R.analyticAt _).comp (h1.sub h2)
    refine h3.congr (Filter.Eventually.of_forall fun v' => ?_)
    rfl
  -- the field `v = G_□h_□f_𝔰`
  refine WalkLocal.triple_linear_family_analyticAt fun s => ?_
  obtain ⟨K, ψ, p⟩ := s
  have hJ := current_generic_analyticAt (PairConcrete.aC S) hU K ψ p
  have hf : AnalyticAt ℂ (fun v' => H (Ds2 (PairConcrete.aC S) (Quad.move U v').U K +
      D0L (PairConcrete.aC S) (Quad.move U v').U ψ + p)) v := (H.analyticAt _).comp hJ
  have hw := SFAnalytic.clm_apply_analyticAt (SFAnalytic.eclm_analyticAt hGs) hf
  have h := SFAnalytic.clm_apply_analyticAt hM' hw
  refine h.congr (Filter.Eventually.of_forall fun v' => ?_)
  beta_reduce
  rw [LinearMap.coe_toContinuousLinearMap']
  show _ = restrictBondsL (S.ef ⁻¹' ΩD) ((((HL (hWDir S hM hR hD q) * WalkLocal.Asop S hG (Quad.move U v').U -
      WalkLocal.Asop S hG (Quad.move U v').U * HL (hWDir S hM hR hD q)) -
      HL (hWDir S hM hR hD q) * vectorCubeProjectionPart hM hR hme heM hD hG (Quad.move U v').U q :
        Module.End ℂ (Form1 N (SequenceAverages.N0 S))))
      (vectorCubeGreen hM hR hme heM hD hG (Quad.move U v').U q
        (HL (hWDir S hM hR hD q) (fSource (Quad.move U v').U (K, ψ, p)))))
  rw [fSource_eq]
  rfl

end WalkFamilies
end CoreLean

end
