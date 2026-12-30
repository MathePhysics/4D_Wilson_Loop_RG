module

public import CoreLean.WilsonLoop.Core.CellTermsSum
public import CoreLean.WilsonLoop.Core.TorusMoment
public import CoreLean.WilsonLoop.Core.ZoneTermSymm

/-!
# The total of a family of regular terms and the function of the polarisation

Core (`BALABAN_CORE.tex`), `def:polarisation`: the sum of all terms of a family at the minimal configurations `U_j(e^{iB})` of the torus is the function `Φ` of the polarisation at the real data `B` near `0`. The minimiser is a gauge transform of the configuration of the chart, and the terms are gauge invariant.

* `IsRegular.eventually_torusTotal_eq_polPhi`: the statement.
* `IsRegular.eventually_polPhi_fieldEquiv`: the covariance of the function of the polarisation from that of the total.
-/

@[expose] public section

open Set Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages RetainedSmallField RetainedGauge RetainedVariational _root_.CoreLean.GaugeGroup

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] [ConnectedSpace G.carrier] {C : CubeSystem} {P : PairSpaceParams N C G} {n : ℕ} {hn : n + 1 ≤ C.k}

namespace RegularFamily

variable {P₀ : DerivedConstants P.setting.hG C.L} {E : RegularFamily N (C.pi (n + 1) hn) (C.cells (n + 1) hn)} {α₀ α₁ E₀ κ r : ℝ} {hr : G.IsLogRadius r} {K : MinimiserConstants G r C.L} {e : ℕ} {he : e ≤ C.mT} {R : ℕ} [NeZero R]

omit [CompactSpace G.carrier] [ConnectedSpace G.carrier] in
/-- The sum of all terms of a family at a configuration as a sum over the pairs of a point and a domain. -/
theorem sum_sumIn_univ_eq_sum_allTerms (E : RegularFamily N (C.pi (n + 1) hn) (C.cells (n + 1) hn)) (a : ℂ) (hG : G.LieInput) (U : Config N C.size) :
    ∑ z, E.sumIn a hG Finset.univ U z = ∑ p ∈ CubeGrid.allTerms (C.pi (n + 1) hn) (C.cells (n + 1) hn), E p.2 (PairOn.ofCurrent a hG ((C.pi (n + 1) hn).unionSites p.2) U) p.1 := by
  classical
  rw [CubeGrid.allTerms, Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [sumIn, Finset.sum_filter]
  exact Finset.sum_congr rfl fun X _ ↦ if_congr (and_iff_left (Finset.subset_univ _)) rfl rfl

/-- **The total of a family at the minimal configurations is the function of the polarisation at the real data near `0`** (Core `def:polarisation`). -/
theorem IsRegular.eventually_torusTotal_eq_polPhi (hE : E.IsRegular G (fun X ↦ pairSpace P (n + 1) ((C.pi (n + 1) hn).unionSites X) α₀ α₁ α₀) E₀ κ) (H : K.IsMinimalOrbit hr P.setting.hG) (hK : K.Fits (DomainSeq.torus C.toScales e he R (n + 1) hn)) (hR : 27 ≤ R) (hLe : C.L ≤ C.L ^ e)
    (hP₀ : P₀.Good) (hP : P.setting.consts.SameNumbers P₀) (hL : 28 ≤ C.L) (hα₀ : 0 < α₀) (hα₁ : 0 < α₁) (c : ZoneChart C.seqDom P.setting.pair univ (n + 1) hn) :
    ∀ᶠ B in 𝓝 (0 : Fin 4 × Site (C.cellNum (n + 1)) → LieSpace P.setting.hG),
      E.torusTotal (C.spacing 0 : ℂ) P.setting.hG (torusMovedMinimiser hr P.setting.hG C.toScales e he R K.a₀v K.a₁v n hn) B = polPhi C.seqDom c E.toTermFamily (zoneField _ P.setting.pair hn (C.pairSeq.cellNum_eq_nn hn).symm B) := by
  have h1 := eventually_torusMovedMinimiser_eq_gauge_zoneE (D := C.pairSeq) H hK hR hLe C.seqDom rfl P₀ hP₀ P.setting.pair hP P.setting.layer_ϱb.ge (P.setting.pair.two_mul_mul_pow_mc_le (by rw [C.seqDom_L]; omega)) c
  have h2 : ∀ᶠ B in 𝓝 (0 : Fin 4 × Site (C.cellNum (n + 1)) → LieSpace P.setting.hG), ∀ X : Finset (C.pi (n + 1) hn).Idx, PairOn.ofCurrent (C.spacing 0 : ℂ) P.setting.hG ((C.pi (n + 1) hn).unionSites X) (AverageHolo.act (1 : LatticeSymm C.size)⁻¹.bond (zoneConfig (D := C.pairSeq) c B)) ∈ pairSpace P (n + 1) ((C.pi (n + 1) hn).unionSites X) α₀ α₁ α₀ :=
    eventually_all.2 fun X ↦ eventually_ofCurrent_act_zoneConfig_mem_pairSpace hP₀ hP hL c (g := 1) (fun _ ↦ rfl) hn ((C.pi (n + 1) hn).unionSites X) hα₀ hα₁
  filter_upwards [h1, h2] with B hB hB₂
  obtain ⟨w, hw, hU⟩ := hB
  obtain ⟨v, hv, hU'⟩ := exists_eq_gauge_cast C.pairSeq.size_eq_N0 hw hU
  replace hU' : torusMovedMinimiser hr P.setting.hG C.toScales e he R K.a₀v K.a₁v n hn B = (zoneConfig (D := C.pairSeq) c B).gauge v := hU'
  have e₃ : AverageHolo.act (1 : LatticeSymm C.size)⁻¹.bond (zoneConfig (D := C.pairSeq) c B) = zoneConfig (D := C.pairSeq) c B := by
    rw [inv_one]
    exact LatticeSymm.act_one _
  have hB₃ := fun X ↦ Eq.mp (congrArg (fun U : Config N C.size ↦ PairOn.ofCurrent (C.spacing 0 : ℂ) P.setting.hG ((C.pi (n + 1) hn).unionSites X) U ∈ pairSpace P (n + 1) ((C.pi (n + 1) hn).unionSites X) α₀ α₁ α₀) e₃) (hB₂ X)
  -- the sum over the pairs of a point and a domain
  have h3 : polPhi C.seqDom c E.toTermFamily (zoneField _ P.setting.pair hn (C.pairSeq.cellNum_eq_nn hn).symm B) = ∑ p ∈ CubeGrid.allTerms (C.pi (n + 1) hn) (C.cells (n + 1) hn), nearTerm c E.toTermFamily (C.toTorus ((C.pi (n + 1) hn).unionSites p.2)) (C.emb ((C.cells (n + 1) hn).centre p.1)) (zoneField _ P.setting.pair hn (C.pairSeq.cellNum_eq_nn hn).symm B) := by
    classical
    refine (congrFun (polPhi_eq_sum C.seqDom c E.toTermFamily) _).trans ?_
    rw [← Finset.sum_fiberwise (CubeGrid.allTerms (C.pi (n + 1) hn) (C.cells (n + 1) hn)) Prod.fst]
    refine Fintype.sum_bijective _ (levelCell_bijective (C := C) (hn := hn)) _ _ fun y ↦ ?_
    rw [← pairDomains_allTerms (C := C) (hn := hn) y]
    refine (Finset.sum_image fun p hp q hq hpq ↦ Prod.ext ((Finset.mem_filter.1 hp).2.trans (Finset.mem_filter.1 hq).2.symm) (CubeGrid.unionSites_injective (Scales.toTorus_injective hpq))).trans (Finset.sum_congr rfl fun p hp ↦ ?_)
    rw [← emb_centre_levelCell (hn := hn) y, (Finset.mem_filter.1 hp).2]
  rw [h3, torusTotal, sum_sumIn_univ_eq_sum_allTerms, hU']
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  obtain ⟨hX, hz⟩ := CubeGrid.mem_allTerms.1 hp
  rw [E.nearTerm_toTermFamily c hX p.1 B, PairOn.ofCurrent_gauge_of_mem_carrier _ _ _ hv]
  exact hE.gauge_invariant _ hX p.1 hz _ (hB₃ p.2) v hv

/-- **The covariance of the function of the polarisation at the real data from that of the total** (Core `def:regular-terms`(iv)). -/
theorem IsRegular.eventually_polPhi_fieldEquiv (hE : E.IsRegular G (fun X ↦ pairSpace P (n + 1) ((C.pi (n + 1) hn).unionSites X) α₀ α₁ α₀) E₀ κ) (H : K.IsMinimalOrbit hr P.setting.hG) (hK : K.Fits (DomainSeq.torus C.toScales e he R (n + 1) hn)) (hR : 27 ≤ R) (hLe : C.L ≤ C.L ^ e)
    (hP₀ : P₀.Good) (hP : P.setting.consts.SameNumbers P₀) (hL : 28 ≤ C.L) (hα₀ : 0 < α₀) (hα₁ : 0 < α₁) (c : ZoneChart C.seqDom P.setting.pair univ (n + 1) hn) {h : LatticeSymm (C.cellNum (n + 1))}
    (hcov : E.torusTotal (C.spacing 0 : ℂ) P.setting.hG (torusMovedMinimiser hr P.setting.hG C.toScales e he R K.a₀v K.a₁v n hn) ∘ h.fieldEquiv (LieSpace P.setting.hG) =ᶠ[𝓝 0] E.torusTotal (C.spacing 0 : ℂ) P.setting.hG (torusMovedMinimiser hr P.setting.hG C.toScales e he R K.a₀v K.a₁v n hn)) :
    ∀ᶠ B in 𝓝 (0 : Fin 4 × Site (C.cellNum (n + 1)) → LieSpace P.setting.hG), polPhi C.seqDom c E.toTermFamily (zoneField _ P.setting.pair hn (C.pairSeq.cellNum_eq_nn hn).symm (h.fieldEquiv (LieSpace P.setting.hG) B)) = polPhi C.seqDom c E.toTermFamily (zoneField _ P.setting.pair hn (C.pairSeq.cellNum_eq_nn hn).symm B) := by
  have h1 := hE.eventually_torusTotal_eq_polPhi H hK hR hLe hP₀ hP hL hα₀ hα₁ c
  have h2 : Tendsto (h.fieldEquiv (LieSpace P.setting.hG)) (𝓝 0) (𝓝 0) := by simpa using (h.fieldEquiv (LieSpace P.setting.hG)).continuous.tendsto 0
  filter_upwards [h1, h2.eventually h1, hcov] with B hB hB₂ hB₃
  rw [← hB₂, ← hB]
  exact hB₃

end RegularFamily

end CoreLean.WilsonLoop

end
