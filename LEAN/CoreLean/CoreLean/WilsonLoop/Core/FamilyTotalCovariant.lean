module

public import CoreLean.WilsonLoop.Core.ExplicitConditionsBridge
public import CoreLean.WilsonLoop.Core.FamilyTorusTotal
public import CoreLean.WilsonLoop.Core.LevelMinimalOrbit
public import CoreLean.WilsonLoop.Core.RealPairSpace
public import CoreLean.WilsonLoop.Core.RegularSumCovariant
public import CoreLean.WilsonLoop.Core.SmallMinConst
public import CoreLean.WilsonLoop.Core.TorusIsometryCells
public import CoreLean.WilsonLoop.Core.ZoneChartSymm

/-!
# The total of a covariant family is invariant under the symmetries of the torus

Core (`BALABAN_CORE.tex`), `def:regular-terms`(iv) and `def:polarisation`: the sums of the terms of a family agree at a minimal configuration for small data and at its image under an isometry of the torus. The minimal configurations `U_j(e^{iB})` are such configurations, and the one for the moved data
`hB` is a gauge transform of the image of the one for `B`. So the total `B ↦ ∑_z 𝐄(𝕋, U_j(e^{iB}), z)` is invariant under the symmetries `h` of `T^{(j)}` for `B` near `0`.

* `exists_torusIsometry`: the isometry of the torus of a symmetry of `T^{(j)}`.
* `eventually_isSmallMinimal_torusMovedMinimiser`: the configurations `U_j(e^{iB})` are minimal configurations for small data.
* `RegularFamily.SumCovariant.eventually_torusTotal_fieldEquiv`: the statement.
-/

@[expose] public section

open Set Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages RetainedSmallField RetainedGauge RetainedVariational _root_.CoreLean.GaugeGroup

variable {N : ℕ} {C : CubeSystem}

/-- **Every symmetry of `T^{(j)}` comes from an isometry of the torus** which maps `T^{(j)}` onto itself. -/
theorem exists_torusIsometry {j : ℕ} (hj : j ≤ C.k) (h : LatticeSymm (C.cellNum j)) :
    ∃ r : TorusIsometry C.seqDom j, ∀ U : Config N C.size, isometryConfig C.seqDom r (U.cast C.size_eq_N0) = (AverageHolo.act ((C.cells j hj).liftSymm h)⁻¹.bond U).cast C.size_eq_N0 := by
  have hc : (C.cells j hj).centre ((C.cells j hj).cubeOf ((C.cells j hj).centre (show (C.cells j hj).Idx from h.shift))) = (C.cells j hj).centre (show (C.cells j hj).Idx from h.shift) := congrArg _ (CubeGrid.cubeOf_centre _)
  obtain ⟨x, hx⟩ : ∃ x : Site C.size, x = (C.cells j hj).centre (show (C.cells j hj).Idx from h.shift) := ⟨_, rfl⟩
  rw [← hx] at hc
  have ht : C.pairSeq.toSeqDom.ef (x.cast C.pairSeq.size_eq_N0) ∈ C.pairSeq.toSeqDom.TL j := by
    rw [DomainSeq.ef_eq_emb, Site.cast_symm_cast]
    exact Scales.emb_mem_T_iff.2 (CubeGrid.centre_cubeOf_eq_self_iff.1 hc)
  obtain ⟨ρ, hρ⟩ : ∃ ρ : TorusIsometry C.pairSeq.toSeqDom j, ρ = ⟨⟨h.perm, fun μ => !h.sign μ⟩, x.cast C.pairSeq.size_eq_N0, ht⟩ := ⟨_, rfl⟩
  have h1 : ρ.cellSymm (D := C.pairSeq) hj = h := by
    rw [hρ]
    refine LatticeSymm.ext rfl (funext fun μ => Bool.not_not _) ?_
    refine (congrArg (C.cells j hj).cubeOf (Site.cast_symm_cast C.size_eq_N0 _)).trans ?_
    rw [hx]
    exact CubeGrid.cubeOf_centre _
  exact ⟨ρ, fun U => (TorusIsometry.isometryConfig_cast (D := C.pairSeq) ρ hj U).trans (congrArg (fun k => (AverageHolo.act ((C.cells j hj).liftSymm k)⁻¹.bond U).cast C.size_eq_N0) h1)⟩

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] [ConnectedSpace G.carrier] {P : PairSpaceParams N C G} {n : ℕ} {hn : n + 1 ≤ C.k}
  {P₀ : DerivedConstants P.setting.hG C.L} {r : ℝ} {hr : G.IsLogRadius r} {K : MinimiserConstants G r C.L} {e : ℕ} {he : e ≤ C.mT} {R : ℕ} [NeZero R]

/-- **The configurations `U_{n+1}(e^{iB})` of the torus are minimal configurations for small data** (Core `thm:background-field`(iii), `thm:minimiser`(ii)), for the class of the constant of the setting of the pairs. -/
theorem eventually_isSmallMinimal_torusMovedMinimiser (H : K.IsMinimalOrbit hr P.setting.hG) (hK : K.Fits (DomainSeq.torus C.toScales e he R (n + 1) hn)) (hR : 27 ≤ R) (hLe : C.L ≤ C.L ^ e)
    (hP₀ : P₀.Good) (hP : P.setting.consts.SameNumbers P₀) (hL : 28 ≤ C.L) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ B in 𝓝 (0 : Fin 4 × Site (C.cellNum (n + 1)) → LieSpace P.setting.hG),
      IsSmallMinimal C.seqDom P.setting.hG (n + 1) hn P.setting.pair.P.aV0 ε ((torusMovedMinimiser hr P.setting.hG C.toScales e he R K.a₀v K.a₁v n hn B).cast C.size_eq_N0) := by
  have hM := P.setting.pair.two_mul_mul_pow_mc_le (by rw [C.seqDom_L]; omega)
  obtain ⟨c⟩ := zone_chart_univ P.setting.hG G.isClosed_mats C.seqDom P₀ hP₀ C.seqDom P.setting.pair rfl hP P.setting.layer_ϱb.ge hM (Nat.succ_pos n) hn
  have hComplex := AverageHolo.carrier_le_complexified G G.isClosed_mats G.isConnected_carrier
  have haV0 : 0 ≤ P.setting.pair.P.aV0 := by
    obtain ⟨-, -, -, h, -⟩ := id hP₀
    exact hP.2.2.2.1 ▸ h.le
  filter_upwards [eventually_torusMovedMinimiser_mem_zoneFibre (D := C.pairSeq) H hK hR hLe C.seqDom rfl P₀ hP₀ P.setting.pair hP P.setting.layer_ϱb.ge hM,
    eventually_torusMovedMinimiser_eq_gauge_zoneE (D := C.pairSeq) H hK hR hLe C.seqDom rfl P₀ hP₀ P.setting.pair hP P.setting.layer_ϱb.ge hM c,
    eventually_norm_dataL_zoneField_lt P.setting.pair hn (C.pairSeq.cellNum_eq_nn hn).symm (C_d_mul_cubeEps_pos P.setting.pair),
    eventually_norm_dataL_zoneField_lt P.setting.pair hn (C.pairSeq.cellNum_eq_nn hn).symm hε] with B hX hw' hB hBε
  change _ ∈ DataFibre (zoneT C.seqDom P.setting.pair univ (n + 1) hn) G (retainedBackgroundMovedData (zoneV0 C.seqDom P.setting.pair univ (n + 1) hn)
    (dataL P.setting.hG _ (zoneField C.seqDom P.setting.pair hn (C.pairSeq.cellNum_eq_nn hn).symm B))) ∧ _ at hX
  change ∃ w : Site (SequenceAverages.N0 C.seqDom) → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, w x ∈ G.carrier) ∧ _ = (zoneE c (dataL P.setting.hG _ (zoneField C.seqDom P.setting.pair hn (C.pairSeq.cellNum_eq_nn hn).symm B))).gauge w at hw'
  obtain ⟨w, hw, hU⟩ := hw'
  obtain ⟨ιB, hι⟩ : ∃ ιB, ιB = dataL P.setting.hG _ (zoneField _ P.setting.pair hn (C.pairSeq.cellNum_eq_nn hn).symm B) := ⟨_, rfl⟩
  have hιB : ∀ cb, ιB cb ∈ G.lie := fun _ ↦ hι ▸ GaugeGroup.LieSpace.val_mem _
  rw [← hι] at hX hU hB hBε
  -- the minimal configuration of the chart, a gauge transform of `e^{ia₀ℋ(ιB)}`
  obtain ⟨u, hu, hmin⟩ : ∃ u : Site (SequenceAverages.N0 C.seqDom) → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, u x ∈ G.carrier) ∧
      SupportedMinimalField (zoneT _ P.setting.pair univ (n + 1) hn) P.setting.hG ((zoneT _ P.setting.pair univ (n + 1) hn).ef ⁻¹' univ) P.setting.pair.P.aV0
        (retainedBackgroundMovedData (zoneV0 _ P.setting.pair univ (n + 1) hn) ιB) (restrictSupport (zoneT _ P.setting.pair univ (n + 1) hn) _ ((zoneE c ιB).gauge u)) := by
    obtain ⟨-, -, hAll⟩ := c.move
    obtain ⟨-, -, -, -, -, -, -, -, hreal, -⟩ := hAll ιB hB fun cb ↦ G.lie_subset_lieC (hιB cb)
    obtain ⟨-, hu, -, hm⟩ := hreal hιB
    exact ⟨_, hu, hm⟩
  have h₁ := (minimalField_full_of_zone _ P.setting.pair hn haV0 hmin).gauge hComplex (fun x ↦ w x * (u x)⁻¹) fun x ↦ mul_mem (hw x) (inv_mem (hu x))
  have hgauge : ((zoneE c ιB).gauge u).gauge (fun x ↦ w x * (u x)⁻¹) = (zoneE c ιB).gauge w := by
    rw [RetainedSmallField.gauge_gauge]
    simp
  refine ⟨fun c' => ιB ((zoneFullBond _ P.setting.pair hn).symm c'), fun _ => hιB _, fun c' => (norm_le_pi_norm ιB _).trans hBε.le, ?_⟩
  replace h₁ := Eq.mp (congrArg (fun W => MinimalField (fullSeq C.seqDom (n + 1) hn) P.setting.hG P.setting.pair.P.aV0 _ W) (hgauge.trans hU.symm)) h₁
  refine Eq.mp (congrArg (fun V => MinimalField (fullSeq C.seqDom (n + 1) hn) P.setting.hG P.setting.pair.P.aV0 V _) (h₁.1.2.symm.trans (funext fun c' => ?_))) h₁
  refine (congrFun hX.1.2 ((zoneFullBond _ P.setting.pair hn).symm c')).trans ?_
  exact (congrArg (_ * ·) (congrFun (zoneV0_one _ P.setting.pair univ hn) _)).trans (mul_one _)

/-- **The pairs of a minimal configuration lie in the spaces of the scale** if the constant of its class is small (Core `lem:regular-membership`): for a block size beyond a threshold and any radii `α₀`, `α₁`. -/
theorem exists_mem_pairSpace_of_minimalField {L : ℕ} (hL : 28 ≤ L) {h : ℕ} (hLh : L = 2 * h + 1) (hh : 1 ≤ h) :
    ∃ m₀ : ℕ, ∀ {P₀ : DerivedConstants G.lieInput_of_compactSpace L}, P₀.Good → PairGridGood G G.lieInput_of_compactSpace G.isClosed_mats G.isConnected_carrier h hh P₀ →
      ∀ eM, m₀ ≤ eM → ∀ (Br : ℝ) {α₀ α₁ : ℝ}, 0 < α₀ → 0 < α₁ → ∃ τ : ℝ, 0 < τ ∧ ∀ C : CubeSystem, C.L = L → C.eM = eM → ∀ Pp : PairSpaceParams N C G,
      Pp.setting.consts.SameNumbers P₀ → Pp.Br = Br → ∀ {j : ℕ} (hj : j ≤ C.k) {V : LBond (fullSeq C.seqDom j hj) → (Matrix (Fin N) (Fin N) ℂ)ˣ} {U : Config N C.size},
      MinimalField (fullSeq C.seqDom j hj) Pp.setting.hG τ V (U.cast C.size_eq_N0) → ∀ X : Finset (Site C.size), PairOn.ofCurrent (C.spacing 0 : ℂ) Pp.setting.hG X U ∈ pairSpace Pp j X α₀ α₁ α₀ := by
  obtain ⟨m₀, H⟩ := exists_ofCurrent_mem_pairSpace (G := G) hL hLh hh
  refine ⟨m₀, fun {P₀} hP₀ hpg eM heM Br α₀ α₁ hα₀ hα₁ => ?_⟩
  obtain ⟨τ, hτ, H⟩ := H hP₀ hpg eM heM Br hα₀ hα₁
  refine ⟨τ, hτ, fun C hCL hCe Pp hP hBr j hj V U hU X => ?_⟩
  obtain ⟨hUG, hreg⟩ := hU.2.1
  have hΩ : ∀ x, (fullSeq C.seqDom j hj).ef x ∈ (fullSeq C.seqDom j hj).Ω j := fun x => by
    change _ ∈ if j ≤ j then univ else ∅
    rw [ite_eq_left le_rfl]
    exact mem_univ _
  have e0 : SequenceAverages.a0 (fullSeq C.seqDom j hj) = C.spacing 0 := DomainSeq.a0_toSeqDom (D := C.pairSeq)
  have e1 : Lattices.sp (fullSeq C.seqDom j hj).L (fullSeq C.seqDom j hj).k j = C.spacing j := DomainSeq.sp_toSeqDom (D := C.pairSeq) j
  have hUG' : LatticeKappa.IsGField G U := (LatticeKappa.isGField_cast C.size_eq_N0).1 hUG
  obtain ⟨hp, hc⟩ := hreg j hj
  refine H C hCL hCe Pp hP hBr hj (X := X) (W := Finset.univ) (fun _ _ y _ => Finset.mem_univ y) (U := GField.ofConfig U hUG') (fun p hp' => ?_) fun b _ => ?_
  · have h1 := hp p.2.1 p.2.2 (p.1.cast C.size_eq_N0) (mem_plaquettesIn.1 hp').1.ne ⟨hΩ _, hΩ _, hΩ _, hΩ _⟩
    rw [e0, e1] at h1
    have h2 := plaq_cast C.size_eq_N0 U p.2.1 p.2.2 p.1
    erw [h2] at h1
    exact h1
  · have h1 := hc b.1 (b.2.cast C.size_eq_N0) (hΩ _) (hΩ _)
    rw [e1, show PairConcrete.aC (fullSeq C.seqDom j hj) = (C.spacing 0 : ℂ) from DomainSeq.aC_toSeqDom (D := C.pairSeq)] at h1
    exact (congrArg norm (current_cast C.size_eq_N0 (C.spacing 0 : ℂ) Pp.setting.hG U b.1 b.2)).symm.trans_le h1

/-- **The total of a covariant family is invariant under the symmetries of `T^{(n+1)}`** for real data near `0` (Core `def:regular-terms`(iv)). The class of the minimal configurations in the covariance may have any constant `a > 0`; the pairs of the minimal configurations in a class of a constant `τ > 0` have to lie in the spaces
(`exists_mem_pairSpace_of_minimalField`). -/
theorem RegularFamily.SumCovariant.eventually_torusTotal_fieldEquiv {E : RegularFamily N (C.pi (n + 1) hn) (C.cells (n + 1) hn)} {α₀ α₁ E₀ κ a : ℝ} (ha : 0 < a)
    (hcov : E.SumCovariant P.setting.hG hn a fun X ↦ pairSpace P (n + 1) ((C.pi (n + 1) hn).unionSites X) α₀ α₁ α₀) (hE : E.IsRegular G (fun X ↦ pairSpace P (n + 1) ((C.pi (n + 1) hn).unionSites X) α₀ α₁ α₀) E₀ κ)
    (H : K.IsMinimalOrbit hr P.setting.hG) (hK : K.Fits (DomainSeq.torus C.toScales e he R (n + 1) hn)) (hR : 27 ≤ R) (hLe : C.L ≤ C.L ^ e) (hP₀ : P₀.Good) (hP : P.setting.consts.SameNumbers P₀) (hβd : P.βd ≤ P₀.βb)
    (hL : 28 ≤ C.L) {τ : ℝ} (hτ : 0 < τ)
    (hmem : ∀ {V : LBond (fullSeq C.seqDom (n + 1) hn) → (Matrix (Fin N) (Fin N) ℂ)ˣ} {U : Config N C.size}, MinimalField (fullSeq C.seqDom (n + 1) hn) P.setting.hG τ V (U.cast C.size_eq_N0) → ∀ X : Finset (Site C.size),
      PairOn.ofCurrent (C.spacing 0 : ℂ) P.setting.hG X U ∈ pairSpace P (n + 1) X α₀ α₁ α₀) (h : LatticeSymm (C.cellNum (n + 1))) :
    E.torusTotal (C.spacing 0 : ℂ) P.setting.hG (torusMovedMinimiser hr P.setting.hG C.toScales e he R K.a₀v K.a₁v n hn) ∘ h.fieldEquiv (LieSpace P.setting.hG) =ᶠ[𝓝 0]
      E.torusTotal (C.spacing 0 : ℂ) P.setting.hG (torusMovedMinimiser hr P.setting.hG C.toScales e he R K.a₀v K.a₁v n hn) := by
  have hM := P.setting.pair.two_mul_mul_pow_mc_le (by rw [C.seqDom_L]; omega)
  have haV0 : 0 < P.setting.pair.P.aV0 := by
    obtain ⟨-, -, -, h, -⟩ := id hP₀
    exact hP.2.2.2.1 ▸ h
  have hβ := hβd.trans_eq hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.symm
  obtain ⟨ε₀, hε₀, hchange⟩ := smallMin_change_const G P.setting.hG G.isClosed_mats G.isConnected_carrier C.seqDom P₀ hP₀ C.seqDom P.setting.pair rfl hP P.setting.layer_ϱb.ge hM hβ (Nat.succ_pos n) hn haV0 ha
  obtain ⟨ε₁, hε₁, hchange₁⟩ := smallMin_change_const G P.setting.hG G.isClosed_mats G.isConnected_carrier C.seqDom P₀ hP₀ C.seqDom P.setting.pair rfl hP P.setting.layer_ϱb.ge hM hβ (Nat.succ_pos n) hn haV0 hτ
  obtain ⟨ε, hε, hsum⟩ := hcov
  obtain ⟨ρ, hρ⟩ := exists_torusIsometry (N := N) hn h
  have hcont : Tendsto (h.fieldEquiv (LieSpace P.setting.hG)) (𝓝 0) (𝓝 0) := by simpa using (h.fieldEquiv (LieSpace P.setting.hG)).continuous.tendsto 0
  have hsm := eventually_isSmallMinimal_torusMovedMinimiser H hK hR hLe hP₀ hP hL (lt_min hε (lt_min hε₀ hε₁))
  filter_upwards [hsm, hcont.eventually hsm] with B hB hB'
  obtain ⟨u, -, hu⟩ := torusMovedMinimiser_latticeSymm (Nat.mul_le_mul ((by norm_num : 2 ≤ 27).trans hR) hLe) (H.minimalOrbit_univ hK) K.a₁v_pos.le h B
  obtain ⟨U, hU⟩ : ∃ U, U = torusMovedMinimiser hr P.setting.hG C.toScales e he R K.a₀v K.a₁v n hn B := ⟨_, rfl⟩
  obtain ⟨U', hU'⟩ : ∃ U', U' = AverageHolo.act ((C.cells (n + 1) hn).liftSymm h)⁻¹.bond U := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V, V = torusMovedMinimiser hr P.setting.hG C.toScales e he R K.a₀v K.a₁v n hn (h.fieldEquiv (LieSpace P.setting.hG) B) := ⟨_, rfl⟩
  have hVU : V = U'.gauge fun x ↦ (u x : (Matrix (Fin N) (Fin N) ℂ)ˣ) := by rw [hV, hU', hU]; exact hu
  have hUV : U' = V.gauge fun x ↦ (u x : (Matrix (Fin N) (Fin N) ℂ)ˣ)⁻¹ := by
    rw [hVU, _root_.CoreLean.RelativeAverage.gauge_gauge_inv]
  have hug : ∀ x, (u x : (Matrix (Fin N) (Fin N) ℂ)ˣ)⁻¹ ∈ G.carrier := fun x => G.carrier.inv_mem (u x).2
  rw [← hU] at hB
  rw [← hV] at hB'
  -- the pairs of the minimal configurations lie in the spaces
  obtain ⟨_, _, _, hB₁⟩ := hchange₁ _ ((min_le_right _ _).trans (min_le_right _ _)) _ hB
  obtain ⟨_, _, _, hB₂⟩ := hchange₁ _ ((min_le_right _ _).trans (min_le_right _ _)) _ hB'
  have hB₃ := hB₂.gauge (AverageHolo.carrier_le_complexified G G.isClosed_mats G.isConnected_carrier) (fun x => ((u (x.cast C.size_eq_N0.symm) : (Matrix (Fin N) (Fin N) ℂ)ˣ))⁻¹) fun x => hug _
  replace hB₃ := Eq.mp (congrArg (fun W => MinimalField (fullSeq C.seqDom (n + 1) hn) P.setting.hG τ _ W) ((congrArg (Config.cast C.size_eq_N0) hUV).trans (Config.cast_gauge C.size_eq_N0 V _)).symm) hB₃
  have hq : ∀ X, PairOn.ofCurrent (C.spacing 0 : ℂ) P.setting.hG ((C.pi (n + 1) hn).unionSites X) U' = _ := fun X => (congrArg _ hUV).trans (PairOn.ofCurrent_gauge_of_mem_carrier (C.spacing 0 : ℂ) P.setting.hG V hug)
  have h5 := hsum ρ U U' ((hchange _ ((min_le_right _ _).trans (min_le_left _ _)) _ hB).mono (min_le_left _ _)) (by rw [hρ, hU']) (fun X _ => hmem hB₁ _) fun X _ => hmem hB₃ _
  change ∑ z, E.sumIn (C.spacing 0 : ℂ) P.setting.hG Finset.univ (torusMovedMinimiser hr P.setting.hG C.toScales e he R K.a₀v K.a₁v n hn (h.fieldEquiv (LieSpace P.setting.hG) B)) z =
    ∑ z, E.sumIn (C.spacing 0 : ℂ) P.setting.hG Finset.univ (torusMovedMinimiser hr P.setting.hG C.toScales e he R K.a₀v K.a₁v n hn B) z
  rw [← hV, ← hU, ← h5]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun X hX => ?_
  obtain ⟨hX1, hz, -⟩ := Finset.mem_filter.1 hX
  rw [hq X]
  exact (hE.gauge_invariant X hX1 z hz _ (hmem hB₂ _) _ hug).symm

end CoreLean.WilsonLoop

end
