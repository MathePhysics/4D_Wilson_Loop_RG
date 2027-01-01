module

public import CoreLean.WilsonLoop.Core.EffectiveTerms
public import CoreLean.WilsonLoop.Core.FamilyTotalCovariant

/-!
# The torus total of a family regular along classes of pairs

Core `def:regular-terms`(iv), `eq:regular-covariance`, for the families of `def:derived-terms`,
which are regular along classes `𝒪` of pairs over gauge fields only
(`RegularFamily.IsRegularAlong`). If the sums of such a family are covariant along `𝒪`, its total
at the minimal configurations `U_{n+1}(e^{iB})` of the torus is invariant, for `B` near `0`, under
the symmetries of the lattice `T^{(n+1)}`. For families regular on the spaces of pairs this is
`RegularFamily.SumCovariant.eventually_torusTotal_fieldEquiv`. Along classes the gauge invariance
holds only between real pairs which both lie in the class. So we need in addition that the image of
`U_{n+1}(e^{iB})` under a symmetry is again a minimal configuration for small data.

## Main statements

* `IsSmallMinimal.gauge`: a gauge transformation which is `1` on the determining set maps the
  minimal configurations for small data to such configurations.
* `eventually_isSmallMinimal_act_torusMovedMinimiser`: the image of `U_{n+1}(e^{iB})` under a
  symmetry is a gauge transform of `U_{n+1}(e^{ihB})` and a minimal configuration for small data.
* `RegularFamily.IsRegularAlong.eventually_torusTotal_fieldEquiv`: the invariance of the total.

## References

* Core `def:regular-terms`(iv), `eq:regular-covariance`, `def:derived-terms`, `thm:minimiser`(ii).
-/

public section

open Set Filter Topology
open scoped Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages RetainedSmallField
  RetainedGauge RetainedVariational _root_.CoreLean.GaugeGroup

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

/-- **A gauge transformation with values in `G` which is `1` on the determining set maps minimal
configurations for small real data to minimal configurations for the same data** (Core
`lem:problem-covariance`, on the sequence `Ω_1 = ⋯ = Ω_j = 𝕋`). -/
theorem IsSmallMinimal.gauge {S : SeqDom} {hG : G.LieInput} {j : ℕ} {hj : j ≤ S.k} {a ε : ℝ}
    {U : Config N (SequenceAverages.N0 S)} (hU : IsSmallMinimal S hG j hj a ε U)
    (hComplex : G.carrier ≤ G.complexified)
    {u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ} (hu : ∀ x, u x ∈ G.carrier)
    (hu₁ : RetainedAxialRepresentative.FixesDetermining (fullSeq S j hj) u) :
    IsSmallMinimal S hG j hj a ε (U.gauge u) := by
  obtain ⟨B, hB, hBε, hmin⟩ := hU
  have h := hmin.gauge hComplex u hu
  rw [gaugeLayerData_fullSeq_eq_self _ _ _ hu₁] at h
  exact ⟨B, hB, hBε, h⟩

variable [CompactSpace G.carrier] [ConnectedSpace G.carrier] {C : CubeSystem}
  {P : PairSpaceParams N C G} {n : ℕ} {hn : n + 1 ≤ C.k}
  {P₀ : DerivedConstants P.setting.hG C.L} {r : ℝ} {hr : G.IsLogRadius r}
  {K : MinimiserConstants G r C.L} {e : ℕ} {he : e ≤ C.mT} {R : ℕ} [NeZero R]

/-- **The image of `U_{n+1}(e^{iB})` under a symmetry `h` of `T^{(n+1)}`** (Core
`thm:minimiser`(ii)): for `B` near `0` it is a gauge transform of `U_{n+1}(e^{ihB})` by a
transformation with values in `G`, and a minimal configuration for small real data. The minimality
of the orbit of the minimiser is assumed here (expected from `thm:minimiser`(ii)). -/
theorem eventually_isSmallMinimal_act_torusMovedMinimiser (H : K.IsMinimalOrbit hr P.setting.hG)
    (hK : K.Fits (DomainSeq.torus C.toScales e he R (n + 1) hn)) (hR : 27 ≤ R)
    (hLe : C.L ≤ C.L ^ e) (hP₀ : P₀.Good) (hP : P.setting.consts.SameNumbers P₀) (hL : 28 ≤ C.L)
    {ε : ℝ} (hε : 0 < ε) (h : LatticeSymm (C.cellNum (n + 1))) :
    ∀ᶠ B in 𝓝 (0 : Fin 4 × Site (C.cellNum (n + 1)) → LieSpace P.setting.hG),
      ∃ w : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, w x ∈ G.carrier) ∧
        AverageHolo.act ((C.cells (n + 1) hn).liftSymm h)⁻¹.bond
            (torusMovedMinimiser hr P.setting.hG C.toScales e he R K.a₀v K.a₁v n hn B) =
          (torusMovedMinimiser hr P.setting.hG C.toScales e he R K.a₀v K.a₁v n hn
            (h.fieldEquiv (LieSpace P.setting.hG) B)).gauge w ∧
        IsSmallMinimal C.seqDom P.setting.hG (n + 1) hn P.setting.pair.P.aV0 ε
          ((AverageHolo.act ((C.cells (n + 1) hn).liftSymm h)⁻¹.bond
            (torusMovedMinimiser hr P.setting.hG C.toScales e he R K.a₀v K.a₁v n hn B)).cast
              C.size_eq_N0) := by
  have hcont : Tendsto (h.fieldEquiv (LieSpace P.setting.hG)) (𝓝 0) (𝓝 0) := by
    simpa using (h.fieldEquiv (LieSpace P.setting.hG)).continuous.tendsto 0
  filter_upwards [hcont.eventually
    (eventually_isSmallMinimal_torusMovedMinimiser H hK hR hLe hP₀ hP hL hε)] with B hB
  obtain ⟨u, hu, hU⟩ := torusMovedMinimiser_latticeSymm
    (Nat.mul_le_mul ((by norm_num : 2 ≤ 27).trans hR) hLe) (H.minimalOrbit_univ hK) K.a₁v_pos.le h B
  have hw : ∀ x, (u x : (Matrix (Fin N) (Fin N) ℂ)ˣ)⁻¹ ∈ G.carrier :=
    fun x ↦ G.carrier.inv_mem (u x).2
  have hgauge := congrArg
    (fun V : Config N C.size ↦ V.gauge fun x ↦ (u x : (Matrix (Fin N) (Fin N) ℂ)ˣ)⁻¹) hU
  simp only [_root_.CoreLean.RelativeAverage.gauge_gauge_inv] at hgauge
  refine ⟨_, hw, hgauge.symm, ?_⟩
  rw [← hgauge, Config.cast_gauge]
  refine hB.gauge (AverageHolo.carrier_le_complexified G G.isClosed_mats G.isConnected_carrier)
    (fun x ↦ hw _) ?_
  -- the transformation is `1` at the centres of the cells
  refine (fixesDetermining_fullSeq_iff C.seqDom hn _).2
    ((C.pairSeq.forall_mem_TL_crd_zero_iff hn fun x ↦
      (u (x.cast C.size_eq_N0.symm) : (Matrix (Fin N) (Fin N) ℂ)ˣ)⁻¹ = 1).2 fun c ↦ ?_)
  refine (congrArg (fun x ↦ (u x : (Matrix (Fin N) (Fin N) ℂ)ˣ)⁻¹)
    (Site.cast_symm_cast C.size_eq_N0 _)).trans ?_
  rw [DomainSeq.mem_torus_detGauges_iff.1 hu c, OneMemClass.coe_one, inv_one]

/-- **The torus total of a family regular along classes `𝒪` is invariant under the symmetries of
`T^{(n+1)}`** for real data near `0` (Core `eq:regular-covariance`), if its sums are covariant along
`𝒪` and the pairs of the minimal configurations for small data lie in `𝒪`. The constant `a` of the
class of minimal configurations in the covariance may be any positive number. The minimality of the
orbit of the minimiser is assumed here (expected from `thm:minimiser`(ii)). -/
theorem RegularFamily.IsRegularAlong.eventually_torusTotal_fieldEquiv
    {E : RegularFamily N (C.pi (n + 1) hn) (C.cells (n + 1) hn)}
    {𝒪 : PairSetsOver N (C.pi (n + 1) hn)}
    {E₀ κ a ε : ℝ} (hE : E.IsRegularAlong G 𝒪 E₀ κ) (ha : 0 < a)
    (hcov : E.SumCovariant P.setting.hG hn a (overPairs 𝒪)) (hε : 0 < ε)
    (hmem : ∀ U : Config N C.size,
      IsSmallMinimal C.seqDom P.setting.hG (n + 1) hn P.setting.pair.P.aV0 ε
        (U.cast C.size_eq_N0) →
      ∀ X ∈ Cubes.domains (C.pi (n + 1) hn).num,
        PairOn.ofCurrent (C.spacing 0 : ℂ) P.setting.hG ((C.pi (n + 1) hn).unionSites X) U ∈
          overPairs 𝒪 X)
    (H : K.IsMinimalOrbit hr P.setting.hG)
    (hK : K.Fits (DomainSeq.torus C.toScales e he R (n + 1) hn))
    (hR : 27 ≤ R) (hLe : C.L ≤ C.L ^ e) (hP₀ : P₀.Good) (hP : P.setting.consts.SameNumbers P₀)
    (hβd : P.βd ≤ P₀.βb) (hL : 28 ≤ C.L) (h : LatticeSymm (C.cellNum (n + 1))) :
    E.torusTotal (C.spacing 0 : ℂ) P.setting.hG
        (torusMovedMinimiser hr P.setting.hG C.toScales e he R K.a₀v K.a₁v n hn) ∘
        h.fieldEquiv (LieSpace P.setting.hG) =ᶠ[𝓝 0]
      E.torusTotal (C.spacing 0 : ℂ) P.setting.hG
        (torusMovedMinimiser hr P.setting.hG C.toScales e he R K.a₀v K.a₁v n hn) := by
  have hM := P.setting.pair.two_mul_mul_pow_mc_le (by rw [C.seqDom_L]; omega)
  have haV0 : 0 < P.setting.pair.P.aV0 := by
    obtain ⟨-, -, -, h, -⟩ := id hP₀
    exact hP.2.2.2.1 ▸ h
  have hβ := hβd.trans_eq hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.symm
  obtain ⟨ε₀, hε₀, hchange⟩ := smallMin_change_const G P.setting.hG G.isClosed_mats
    G.isConnected_carrier C.seqDom P₀ hP₀ C.seqDom P.setting.pair rfl hP P.setting.layer_ϱb.ge hM hβ
    (Nat.succ_pos n) hn haV0 ha
  obtain ⟨ε₁, hε₁, hsum⟩ := hcov
  obtain ⟨ρ, hρ⟩ := exists_torusIsometry (N := N) hn h
  have hcont : Tendsto (h.fieldEquiv (LieSpace P.setting.hG)) (𝓝 0) (𝓝 0) := by
    simpa using (h.fieldEquiv (LieSpace P.setting.hG)).continuous.tendsto 0
  have hsm := eventually_isSmallMinimal_torusMovedMinimiser H hK hR hLe hP₀ hP hL
    (lt_min hε (lt_min hε₀ hε₁))
  filter_upwards [hsm, hcont.eventually hsm,
    eventually_isSmallMinimal_act_torusMovedMinimiser H hK hR hLe hP₀ hP hL hε h]
    with B hU hV ⟨w, hw, hgauge, hU'⟩
  -- the covariance of the sums, from `U` to its image `U'`
  have hsumU := hsum ρ _ _
    ((hchange _ ((min_le_right _ _).trans (min_le_left _ _)) _ hU).mono
      ((min_le_right _ _).trans (min_le_right _ _)))
    (hρ _).symm (hmem _ (hU.mono (min_le_left _ _))) (hmem _ hU')
  refine Eq.trans ?_ hsumU
  -- the gauge invariance of the terms, from `V` to `U' = V^w`
  have hVG := (LatticeKappa.isGField_cast C.size_eq_N0).1 hV.choose_spec.2.2.2.1.1
  refine Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun X hX ↦ ?_
  obtain ⟨hX₁, hz, -⟩ := Finset.mem_filter.1 hX
  have hq := hmem _ hU' X hX₁
  rw [hgauge, PairOn.ofCurrent_gauge_of_mem_carrier _ _ _ hw] at hq ⊢
  exact (hE.gauge_invariant X hX₁ z hz _ (hmem _ (hV.mono (min_le_left _ _)) X hX₁)
    (PairOn.isReal_ofCurrent _ (Complex.ofReal_im _) hVG) w hw hq).symm

end CoreLean.WilsonLoop
