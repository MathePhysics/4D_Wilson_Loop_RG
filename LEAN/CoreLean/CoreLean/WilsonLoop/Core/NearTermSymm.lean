module

public import CoreLean.NearDerivIIIComplex
public import CoreLean.WilsonLoop.Core.FamilyNearBounds
public import CoreLean.WilsonLoop.Core.PolarisationDictionary
public import CoreLean.WilsonLoop.Core.ZoneTermSymm

/-!
# The terms at moved complex data

Core (`BALABAN_CORE.tex`), the proof of `lem:cell-energy`, (P) and (Perm): the terms are holomorphic near the trivial data and agree with the moved terms at the real data (`ZoneTermSymm`), so they agree at the data with values in `𝔤^c` near `0`,
and the second derivatives at `0` are moved in the same way.

* `eventuallyEq_of_zoneField`: two functions which are holomorphic at `0` and agree at the real data near `0` agree near `0`.
* `zoneMove`: the permutation of the bonds of the chart by a symmetry of the lattice, and `zoneField_fieldEquiv`: the moved real data.
* `RegularFamily.nearTerm_toTermFamily`: the term at the data `B` is the term of the family at the configuration of the chart.
* `RegularFamily.IsRegular.iteratedFDeriv_nearTerm_translate`, `RegularFamily.IsRegular.iteratedFDeriv_nearTerm_coordPerm`: the second derivatives at `0` of the terms of the moved domain and point.
-/

@[expose] public section

open Set Filter
open scoped Topology Matrix.Norms.L2Operator Pointwise

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages RetainedSmallField _root_.CoreLean.GaugeGroup

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

/-- **Functions of the data which agree at the real data agree** (Core, the proof of `prop:polarisation`): two functions of the data with values in `𝔤^c` which are holomorphic at `0` and agree at the data with values in `𝔤` near `0` agree near `0`. -/
theorem eventuallyEq_of_zoneField [CompactSpace G.carrier] {S : SeqDom} {hG : G.LieInput} {Q : PairSetting hG S} {j : ℕ} {hj : j ≤ S.k} {m : ℕ} [NeZero m] (hm : nn (hS S) S.mT S.k j = m) {f g : (LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG) → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (h : ∀ᶠ B in 𝓝 (0 : Fin 4 × Site m → LieSpace hG), f (zoneField S Q hj hm B) = g (zoneField S Q hj hm B)) : f =ᶠ[𝓝 0] g := by
  -- the real fields as fields of `LieSpace`
  have hfin : FiniteDimensional ℝ (G.lieSubmodule hG) := (LieSpace.equivLieSubmodule (hG := hG)).finiteDimensional
  obtain ⟨T, hT⟩ : ∃ T : (Fin 4 × Site m → G.lieSubmodule hG) →ₗ[ℝ] (Fin 4 × Site m → LieSpace hG), T = LinearMap.pi fun b ↦ ((LieSpace.equivLieSubmodule (hG := hG)).symm : G.lieSubmodule hG →ₗ[ℝ] LieSpace hG) ∘ₗ LinearMap.proj b := ⟨_, rfl⟩
  have hTc : Tendsto T (𝓝 0) (𝓝 0) := by simpa using (LinearMap.continuous_of_finiteDimensional T).tendsto 0
  obtain ⟨ε₁, hε₁, H₁⟩ := Metric.eventually_nhds_iff_ball.1 (hTc.eventually h)
  obtain ⟨ε₂, hε₂, H₂⟩ := Metric.eventually_nhds_iff_ball.1 (hf.eventually_analyticAt.and hg.eventually_analyticAt)
  have hε : 0 < min ε₁ ε₂ := lt_min hε₁ hε₂
  have key : ∀ Z ∈ Metric.ball (0 : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG) (min ε₁ ε₂), f Z - g Z = 0 := by
    refine real_points_lieC G G.isClosed_mats hG (F := fun Z ↦ f Z - g Z) Metric.isOpen_ball (convex_ball _ _) (V := {Z | Z ∈ Metric.ball 0 (min ε₁ ε₂) ∧ ∀ b, (Z b : Matrix (Fin N) (Fin N) ℂ) ∈ G.lie})
      (fun Z hZ ↦ hZ.1) (fun Z hZ ↦ hZ.2) ?_ ⟨0, Metric.mem_ball_self hε, fun _ ↦ G.zero_mem_lie⟩ ?_ ?_
    · intro Z₀ hZ₀
      have h0 := mem_ball_zero_iff.1 hZ₀.1
      refine ⟨min ε₁ ε₂ - ‖Z₀‖, sub_pos.2 h0, fun Z hZr hZn ↦ ⟨mem_ball_zero_iff.2 ?_, hZr⟩⟩
      have h1 := norm_le_insert' Z Z₀
      linarith only [h1, hZn]
    · intro Z hZ
      have h1 := H₂ Z (Metric.ball_subset_ball (min_le_right _ _) hZ)
      exact (h1.1.differentiableAt.sub h1.2.differentiableAt).differentiableWithinAt
    · rintro Z ⟨hZ, hZr⟩
      obtain ⟨A, hA⟩ : ∃ A : Fin 4 × Site m → G.lieSubmodule hG, A = fun b ↦ ⟨(Z (levelBondEquiv S Q hj hm b) : Matrix (Fin N) (Fin N) ℂ), hZr _⟩ := ⟨_, rfl⟩
      have hAn : ‖A‖ ≤ ‖Z‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun b ↦ by
        rw [hA]
        exact norm_le_pi_norm Z _
      have hAZ : zoneField S Q hj hm (T A) = Z := by
        funext b
        refine Subtype.ext ?_
        rw [zoneField_apply, hT, hA]
        change LieSpace.val ((LieSpace.equivLieSubmodule (hG := hG)).symm _) = _
        rw [LieSpace.val_equivLieSubmodule_symm_apply]
        change (Z (levelBondEquiv S Q hj hm ((levelBondEquiv S Q hj hm).symm b)) : Matrix (Fin N) (Fin N) ℂ) = _
        rw [Equiv.apply_symm_apply]
      have h1 := H₁ A (mem_ball_zero_iff.2 (hAn.trans_lt ((mem_ball_zero_iff.1 hZ).trans_le (min_le_left _ _))))
      rw [hAZ] at h1
      exact sub_eq_zero.2 h1
  filter_upwards [Metric.ball_mem_nhds 0 hε] with Z hZ
  exact sub_eq_zero.1 (key Z hZ)

/-- **The permutation of the bonds of the chart by a symmetry `h` of `T^{(j)}`**: the bond of `b` goes to that of `h⁻¹ b`, so that `Z ∘ zoneMove h` is the field `h_* Z` for a symmetry which keeps the orientations. -/
def zoneMove (S : SeqDom) {hG : G.LieInput} (Q : PairSetting hG S) {j : ℕ} (hj : j ≤ S.k) {m : ℕ} (hm : nn (hS S) S.mT S.k j = m) (h : LatticeSymm m) : LBond (zoneT S Q univ j hj) ≃ LBond (zoneT S Q univ j hj) :=
  (levelBondEquiv S Q hj hm).symm.trans (h.bondPerm.symm.trans (levelBondEquiv S Q hj hm))

/-- The moved real data as data of the chart, for a symmetry which keeps the orientations. -/
theorem zoneField_fieldEquiv {S : SeqDom} {hG : G.LieInput} {Q : PairSetting hG S} {j : ℕ} {hj : j ≤ S.k} {m : ℕ} (hm : nn (hS S) S.mT S.k j = m) {h : LatticeSymm m} (hs : ∀ μ, h.sign μ = true) (B : Fin 4 × Site m → LieSpace hG) :
    zoneField S Q hj hm (h.fieldEquiv (LieSpace hG) B) = zoneField S Q hj hm B ∘ zoneMove S Q hj hm h := by
  funext b
  have h1 : (h.bondSign ((levelBondEquiv S Q hj hm).symm b) : ℝ) = 1 := by
    simp [LatticeSymm.bondSign, LatticeSymm.dirSign, LatticeSymm.signUnit, hs]
  rw [Function.comp_apply, zoneField_apply, zoneField_apply, LatticeSymm.fieldEquiv_apply, h1, one_smul]
  simp only [zoneMove, Equiv.trans_apply, Equiv.symm_apply_apply, LatticeSymm.bondPerm_symm_apply]

variable {C : CubeSystem} {P : PairSpaceParams N C G} {n : ℕ} {hn : n + 1 ≤ C.k}

/-- **The term at the real data `B`** is the term of the family at the configuration of the chart. -/
theorem RegularFamily.nearTerm_toTermFamily (E : RegularFamily N (C.pi (n + 1) hn) (C.cells (n + 1) hn)) (c : ZoneChart C.seqDom P.setting.pair univ (n + 1) hn) {F : Finset (C.pi (n + 1) hn).Idx} (hF : F ∈ Cubes.domains (C.pi (n + 1) hn).num)
    (z : (C.cells (n + 1) hn).Idx) (B : Fin 4 × Site (C.cellNum (n + 1)) → LieSpace P.setting.hG) :
    nearTerm c E.toTermFamily (C.toTorus ((C.pi (n + 1) hn).unionSites F)) (C.emb ((C.cells (n + 1) hn).centre z)) (zoneField _ P.setting.pair hn (C.pairSeq.cellNum_eq_nn hn).symm B) =
      E F (PairOn.ofCurrent (C.spacing 0 : ℂ) P.setting.hG ((C.pi (n + 1) hn).unionSites F) (zoneConfig (D := C.pairSeq) c B)) z := by
  refine (E.toTermFamily_apply hF z _).trans (congrArg (fun q ↦ E F q z) ?_)
  have h1 := C.pairOnEquiv_symm_restrictPair P.setting.hG ((C.pi (n + 1) hn).unionSites F) (zoneConfig (D := C.pairSeq) c B)
  have h3 : ∀ {a b : ℕ} (h : a = b) (U : Config N b), (U.cast h.symm).cast h = U := fun h U ↦ by
    subst h
    rfl
  have h2 : (zoneConfig (D := C.pairSeq) c B).cast C.size_eq_N0 = zoneE c (dataL P.setting.hG _ (zoneField _ P.setting.pair hn (C.pairSeq.cellNum_eq_nn hn).symm B)) := h3 C.size_eq_N0 _
  rw [h2] at h1
  exact h1

omit [NeZero N] in
/-- The second derivative at `0` of a function which agrees near `0` with another one after a permutation of the arguments. -/
theorem iteratedFDeriv_two_comp_perm {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] {f g : (ι → V) → ℂ} (τ : ι ≃ ι) (h : (fun Z : ι → V ↦ f (Z ∘ τ)) =ᶠ[𝓝 0] g) (B₁ B₂ : ι → V) :
    iteratedFDeriv ℂ 2 f 0 ![B₁ ∘ τ, B₂ ∘ τ] = iteratedFDeriv ℂ 2 g 0 ![B₁, B₂] := by
  obtain ⟨T, hT⟩ : ∃ T : (ι → V) ≃L[ℂ] (ι → V), ∀ Z, T Z = Z ∘ τ := ⟨(LinearEquiv.funCongrLeft ℂ V τ).toContinuousLinearEquiv, fun _ ↦ rfl⟩
  have h1 : f ∘ T =ᶠ[𝓝 0] g := h.mono fun Z hZ ↦ by rw [Function.comp_apply, hT]; exact hZ
  have h2 := (h1.filter_mono (nhdsWithin_le_nhds (s := univ))).iteratedFDerivWithin_eq (𝕜 := ℂ) h1.eq_of_nhds 2
  have h3 := T.iteratedFDerivWithin_comp_right f uniqueDiffOn_univ (x := 0) (mem_univ _) 2
  rw [preimage_univ, h2, map_zero, iteratedFDerivWithin_univ, iteratedFDerivWithin_univ] at h3
  rw [h3, ContinuousMultilinearMap.compContinuousLinearMap_apply]
  congr 1
  funext i
  fin_cases i
  · exact (hT B₁).symm
  · exact (hT B₂).symm

omit [NeZero N] in
/-- A function which is holomorphic at `0` is so after a permutation of the arguments. -/
theorem analyticAt_comp_perm {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] {f : (ι → V) → ℂ} (τ : ι ≃ ι) (hf : AnalyticAt ℂ f 0) : AnalyticAt ℂ (fun Z : ι → V ↦ f (Z ∘ τ)) 0 := by
  obtain ⟨T, hT⟩ : ∃ T : (ι → V) →L[ℂ] (ι → V), ∀ Z, T Z = Z ∘ τ := ⟨(LinearEquiv.funCongrLeft ℂ V τ).toContinuousLinearEquiv, fun _ ↦ rfl⟩
  have h1 : AnalyticAt ℂ (f ∘ T) 0 := AnalyticAt.comp (by rwa [map_zero]) (T.analyticAt 0)
  exact h1.congr (.of_forall fun Z ↦ by rw [Function.comp_apply, hT])

namespace RegularFamily

variable [CompactSpace G.carrier] [ConnectedSpace G.carrier] {P₀ : DerivedConstants P.setting.hG C.L} {E : RegularFamily N (C.pi (n + 1) hn) (C.cells (n + 1) hn)} {α₀ α₁ E₀ κ r : ℝ} {hr : G.IsLogRadius r} {K : MinimiserConstants G r C.L} {e : ℕ} {he : e ≤ C.mT} {R : ℕ} [NeZero R]

/-- **The second derivative of a translated term** (Core, the proof of `lem:cell-energy`, (P)): the second derivative at `0` of the term of `u + X` and `r_u z` at the translated fields is that of the term of `X` and `z`. -/
theorem IsRegular.iteratedFDeriv_nearTerm_translate (hE : E.IsRegular G (fun X ↦ pairSpace P (n + 1) ((C.pi (n + 1) hn).unionSites X) α₀ α₁ α₀) E₀ κ) (H : K.IsMinimalOrbit hr P.setting.hG) (hK : K.Fits (DomainSeq.torus C.toScales e he R (n + 1) hn)) (hR : 27 ≤ R) (hLe : C.L ≤ C.L ^ e)
    (hP₀ : P₀.Good) (hP : P.setting.consts.SameNumbers P₀) (hL : 28 ≤ C.L) (hα₀ : 0 < α₀) (hα₁ : 0 < α₁) (c : ZoneChart C.seqDom P.setting.pair univ (n + 1) hn) {X : Finset (C.pi (n + 1) hn).Idx} (hX : X ∈ Cubes.domains (C.pi (n + 1) hn).num)
    (hXs : FitsHalfTorus ((C.pi (n + 1) hn).unionSites X)) {u : (C.pi (n + 1) hn).Idx} (hu : (u +ᵥ X : Finset (C.pi (n + 1) hn).Idx) ∈ Cubes.domains (C.pi (n + 1) hn).num) {t : (C.cells (n + 1) hn).Idx} (ht : (C.cells (n + 1) hn).centre t = (C.pi (n + 1) hn).centre u) {z z' : (C.cells (n + 1) hn).Idx}
    (hz : z ∈ (C.cells (n + 1) hn).pointsIn ((C.pi (n + 1) hn).unionSites X)) (hz' : (C.cells (n + 1) hn).centre z' = (C.pi (n + 1) hn).centre u + (C.cells (n + 1) hn).centre z)
    (ha : AnalyticAt ℂ (nearTerm c E.toTermFamily (C.toTorus ((C.pi (n + 1) hn).unionSites X)) (C.emb ((C.cells (n + 1) hn).centre z))) 0) (ha' : AnalyticAt ℂ (nearTerm c E.toTermFamily (C.toTorus ((C.pi (n + 1) hn).unionSites (u +ᵥ X))) (C.emb ((C.cells (n + 1) hn).centre z'))) 0)
    (B₁ B₂ : LBond (zoneT C.seqDom P.setting.pair univ (n + 1) hn) → G.lieCSubmodule P.setting.hG) :
    iteratedFDeriv ℂ 2 (nearTerm c E.toTermFamily (C.toTorus ((C.pi (n + 1) hn).unionSites (u +ᵥ X))) (C.emb ((C.cells (n + 1) hn).centre z'))) 0
        ![B₁ ∘ zoneMove _ P.setting.pair hn (C.pairSeq.cellNum_eq_nn hn).symm (LatticeSymm.translation t), B₂ ∘ zoneMove _ P.setting.pair hn (C.pairSeq.cellNum_eq_nn hn).symm (LatticeSymm.translation t)] =
      iteratedFDeriv ℂ 2 (nearTerm c E.toTermFamily (C.toTorus ((C.pi (n + 1) hn).unionSites X)) (C.emb ((C.cells (n + 1) hn).centre z))) 0 ![B₁, B₂] := by
  refine iteratedFDeriv_two_comp_perm _ (eventuallyEq_of_zoneField (C.pairSeq.cellNum_eq_nn hn).symm ?_ ha ?_) B₁ B₂
  · exact analyticAt_comp_perm _ ha'
  · filter_upwards [hE.eventually_zoneConfig_translate H hK hR hLe hP₀ hP hL hα₀ hα₁ c hX hXs ht hz hz'] with B hB
    exact (congrArg (nearTerm c E.toTermFamily (C.toTorus ((C.pi (n + 1) hn).unionSites (u +ᵥ X))) (C.emb ((C.cells (n + 1) hn).centre z'))) (zoneField_fieldEquiv (h := LatticeSymm.translation t) (C.pairSeq.cellNum_eq_nn hn).symm (fun _ ↦ rfl) B).symm).trans <| (E.nearTerm_toTermFamily c hu z' _).trans (hB.trans (E.nearTerm_toTermFamily c hX z B).symm)

/-- **The second derivative of a permuted term** (Core, the proof of `lem:cell-energy`, (Perm)): the second derivative at `0` of the term of `PX` and `Pz` at the permuted fields is that of the term of `X` and `z`. -/
theorem IsRegular.iteratedFDeriv_nearTerm_coordPerm (hE : E.IsRegular G (fun X ↦ pairSpace P (n + 1) ((C.pi (n + 1) hn).unionSites X) α₀ α₁ α₀) E₀ κ) (H : K.IsMinimalOrbit hr P.setting.hG) (hK : K.Fits (DomainSeq.torus C.toScales e he R (n + 1) hn)) (hR : 27 ≤ R) (hLe : C.L ≤ C.L ^ e)
    (hP₀ : P₀.Good) (hP : P.setting.consts.SameNumbers P₀) (hL : 28 ≤ C.L) (hα₀ : 0 < α₀) (hα₁ : 0 < α₁) (c : ZoneChart C.seqDom P.setting.pair univ (n + 1) hn) {X : Finset (C.pi (n + 1) hn).Idx} (hX : X ∈ Cubes.domains (C.pi (n + 1) hn).num) (σ : Equiv.Perm (Fin 4))
    (hσ : X.image (LatticeSymm.coordPerm σ).site ∈ Cubes.domains (C.pi (n + 1) hn).num) {z z' : (C.cells (n + 1) hn).Idx} (hz : z ∈ (C.cells (n + 1) hn).pointsIn ((C.pi (n + 1) hn).unionSites X)) (hz' : (C.cells (n + 1) hn).centre z' = (LatticeSymm.coordPerm σ).site ((C.cells (n + 1) hn).centre z))
    (hz'X : z' ∈ (C.cells (n + 1) hn).pointsIn ((C.pi (n + 1) hn).unionSites (X.image (LatticeSymm.coordPerm σ).site)))
    (ha : AnalyticAt ℂ (nearTerm c E.toTermFamily (C.toTorus ((C.pi (n + 1) hn).unionSites X)) (C.emb ((C.cells (n + 1) hn).centre z))) 0)
    (ha' : AnalyticAt ℂ (nearTerm c E.toTermFamily (C.toTorus ((C.pi (n + 1) hn).unionSites (X.image (LatticeSymm.coordPerm σ).site))) (C.emb ((C.cells (n + 1) hn).centre z'))) 0) (B₁ B₂ : LBond (zoneT C.seqDom P.setting.pair univ (n + 1) hn) → G.lieCSubmodule P.setting.hG) :
    iteratedFDeriv ℂ 2 (nearTerm c E.toTermFamily (C.toTorus ((C.pi (n + 1) hn).unionSites (X.image (LatticeSymm.coordPerm σ).site))) (C.emb ((C.cells (n + 1) hn).centre z'))) 0
        ![B₁ ∘ zoneMove _ P.setting.pair hn (C.pairSeq.cellNum_eq_nn hn).symm (LatticeSymm.coordPerm σ), B₂ ∘ zoneMove _ P.setting.pair hn (C.pairSeq.cellNum_eq_nn hn).symm (LatticeSymm.coordPerm σ)] =
      iteratedFDeriv ℂ 2 (nearTerm c E.toTermFamily (C.toTorus ((C.pi (n + 1) hn).unionSites X)) (C.emb ((C.cells (n + 1) hn).centre z))) 0 ![B₁, B₂] := by
  refine iteratedFDeriv_two_comp_perm _ (eventuallyEq_of_zoneField (C.pairSeq.cellNum_eq_nn hn).symm ?_ ha ?_) B₁ B₂
  · exact analyticAt_comp_perm _ ha'
  · filter_upwards [hE.eventually_zoneConfig_coordPerm H hK hR hLe hP₀ hP hL hα₀ hα₁ c hX σ hz hz' hz'X] with B hB
    exact (congrArg (nearTerm c E.toTermFamily (C.toTorus ((C.pi (n + 1) hn).unionSites (X.image (LatticeSymm.coordPerm σ).site))) (C.emb ((C.cells (n + 1) hn).centre z'))) (zoneField_fieldEquiv (h := LatticeSymm.coordPerm σ) (C.pairSeq.cellNum_eq_nn hn).symm (fun _ ↦ rfl) B).symm).trans <| (E.nearTerm_toTermFamily c hσ z' _).trans (hB.trans (E.nearTerm_toTermFamily c hX z B).symm)

end RegularFamily

end CoreLean.WilsonLoop

end
