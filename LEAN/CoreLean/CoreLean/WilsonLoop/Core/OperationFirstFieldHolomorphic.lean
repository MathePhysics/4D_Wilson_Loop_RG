module

public import CoreLean.WilsonLoop.Core.ChainRowsHolomorphic
public import CoreLean.WilsonLoop.Core.OperationSecondField
public import CoreLean.WilsonLoop.Core.PairFieldHolomorphic

/-!
# The first field of an operation is holomorphic along a family of pairs

Core, `prop:membership-operation`, its first field, with `prop:parameter-field`(iii), (iv): the field `𝐇₃` of the operation is holomorphic in the pair and in the parameters together.

* `CubeSystem.IsCubeParameters.exists_mem_ball`: parameters on the cubes of `B` are those of a point of the ball.
* `OperationSetting.analyticAt_firstFrame`: the forms of the frame of a holomorphic family of pairs.
* `OperationSetting.analyticAt_firstField`: **the first field**.
-/

@[expose] public section

open Finset Filter
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex RetainedSmallField LatticePaths RetainedGauge Label Label.TermPieceChain Cubes PairConcrete Metric

/-- **Parameters on the cubes of `B` are those of a point of the ball** (Core, `def:chain-fields`): outside the centre `A₀` they agree with the restriction to `B` of a function with values in the disc of radius `e^κ`, and the field reads nothing else. -/
theorem CubeSystem.IsCubeParameters.exists_mem_ball {C : CubeSystem} {n : ℕ} {hn : n ≤ C.k} {κ : ℝ} {A₀ B : Finset (C.pi n hn).Idx} {s : (C.pi n hn).Idx → ℂ} (hs : CubeSystem.IsCubeParameters κ A₀ B s) :
    ∃ s' ∈ ball (0 : (C.pi n hn).Idx → ℂ) (Real.exp κ), CubeSystem.parameterCubes A₀ (B.piecewise s' 0) = CubeSystem.parameterCubes A₀ s := by
  refine ⟨A₀.piecewise 0 s, ?_, CubeSystem.parameterCubes_congr fun i hi ↦ ?_⟩
  · rw [mem_ball_zero_iff, pi_norm_lt_iff (Real.exp_pos κ)]
    intro i
    by_cases hi : i ∈ A₀
    · rw [Finset.piecewise_eq_of_mem _ _ _ hi, Pi.zero_apply, norm_zero]
      exact Real.exp_pos κ
    · rw [Finset.piecewise_eq_of_notMem _ _ _ hi]
      exact hs.norm_lt i hi
  · by_cases hB : i ∈ B
    · rw [Finset.piecewise_eq_of_mem _ _ _ hB, Finset.piecewise_eq_of_notMem _ _ _ hi]
    · rw [Finset.piecewise_eq_of_notMem _ _ _ hB, Pi.zero_apply, hs.eq_zero i hB hi]

namespace OperationSetting

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {B : OperationBase G} {K : OperationConstants G B} {T : ThresholdData} {f c ϖ : ℝ} {a : StepNumbers} {C : CubeSystem} {n : ℕ}
  {𝓔 : Type*} [NormedAddCommGroup 𝓔] [NormedSpace ℂ 𝓔]

/-- **The forms of the frame of a holomorphic family of pairs are holomorphic** (Core, `def:chain-entries`), if the forms of the second entry are so where the explicit conditions read them. -/
theorem analyticAt_firstFrame (S : OperationSetting G K T f c ϖ a C n) (Yp : Finset (C.pi n S.t.1.label.ord_le).Idx) {X : Set (Tor (ellT S.Φ.D₀.toSeqDom.L S.Φ.D₀.toSeqDom.mT))} (hX : X = C.toScales.toTorus ((C.pi n S.t.1.label.ord_le).unionSites Yp ∩ (S.t.1.label.support ∪ S.t.1.label.treatedRegion S.ξ.treated)))
    {p : 𝓔 → PairData S.Φ.D₀.toSeqDom N} {F : 𝓔 → BaseForms N S.Φ.D₀.toSeqDom} {e₀ : 𝓔} (hU : ∀ μ x, AnalyticAt ℂ (fun e ↦ ((p e).Ub μ x : Matrix (Fin N) (Fin N) ℂ)) e₀) (hJ : ∀ μ x, AnalyticAt ℂ (fun e ↦ (p e).J μ x) e₀)
    (hK : ∀ μ ν x, μ ≠ ν → PlaqIn (fineSet S.Φ.D₀.toSeqDom X) μ ν x → AnalyticAt ℂ (fun e ↦ (F e).K μ ν x) e₀) (hψ : ∀ x ∈ fineSet S.Φ.D₀.toSeqDom X, AnalyticAt ℂ (fun e ↦ (F e).ψ x) e₀) :
    (∀ μ ν x, AnalyticAt ℂ (fun e ↦ (S.firstFrame Yp (p e) (F e)).K μ ν x) e₀) ∧ (∀ x, AnalyticAt ℂ (fun e ↦ (S.firstFrame Yp (p e) (F e)).ψ x) e₀) ∧ ∀ μ x, AnalyticAt ℂ (fun e ↦ (S.firstFrame Yp (p e) (F e)).p μ x) e₀ := by
  classical
  obtain ⟨W, hW⟩ : ∃ W : Finset (Site C.size), W = (C.pi n S.t.1.label.ord_le).unionSites Yp ∩ (S.t.1.label.support ∪ S.t.1.label.treatedRegion S.ξ.treated) := ⟨_, rfl⟩
  have hXW : fineSet S.Φ.D₀.toSeqDom X = Site.cast S.Φ.D₀.size_eq_N0 '' (W : Set (Site C.size)) := by
    rw [hX, ← hW]
    exact S.Φ.D₀.ef_preimage_toTorus W
  -- the forms on the lattice of the label, cut to the domain
  obtain ⟨Q, hQ⟩ : ∃ Q : 𝓔 → SecondEntryForms N C.size, Q = fun e ↦ (BaseForms.secondForms S.Φ.D₀ (F e)).restrictCells W := ⟨_, rfl⟩
  have hQK (μ ν : Fin 4) (x : Site C.size) : AnalyticAt ℂ (fun e ↦ (Q e).K μ ν x) e₀ := by
    have h₁ (e : 𝓔) : (Q e).K μ ν x = if plaqCorners x μ ν ⊆ W then (if μ = ν then 0 else (F e).K μ ν (x.cast S.Φ.D₀.size_eq_N0)) else 0 := by
      rw [hQ]
      change (if plaqCorners x μ ν ⊆ W then (if μ = ν then 0 else ((⟨(F e).K, (F e).ψ, (F e).p⟩ : SecondEntryForms N (SequenceAverages.N0 S.Φ.D₀.toSeqDom)).cast S.Φ.D₀.size_eq_N0.symm).K μ ν x) else 0) = _
      have h₂ := SecondEntryForms.cast_K_apply_cast S.Φ.D₀.size_eq_N0.symm (⟨(F e).K, (F e).ψ, (F e).p⟩ : SecondEntryForms N (SequenceAverages.N0 S.Φ.D₀.toSeqDom)) μ ν (x.cast S.Φ.D₀.size_eq_N0)
      rw [Site.cast_cast, Site.cast_rfl] at h₂
      rw [h₂]
    simp only [h₁]
    split_ifs with h h'
    · exact analyticAt_const
    · exact hK μ ν _ h' ((plaqIn_fineSet_cast_iff hXW).2 h)
    · exact analyticAt_const
  have hQψ (x : Site C.size) : AnalyticAt ℂ (fun e ↦ (Q e).ψ x) e₀ := by
    have h₁ (e : 𝓔) : (Q e).ψ x = if x ∈ W then (F e).ψ (x.cast S.Φ.D₀.size_eq_N0) else 0 := by
      rw [hQ]
      change (if x ∈ W then ((⟨(F e).K, (F e).ψ, (F e).p⟩ : SecondEntryForms N (SequenceAverages.N0 S.Φ.D₀.toSeqDom)).cast S.Φ.D₀.size_eq_N0.symm).ψ x else 0) = _
      have h₂ := SecondEntryForms.cast_ψ_apply_cast S.Φ.D₀.size_eq_N0.symm (⟨(F e).K, (F e).ψ, (F e).p⟩ : SecondEntryForms N (SequenceAverages.N0 S.Φ.D₀.toSeqDom)) (x.cast S.Φ.D₀.size_eq_N0)
      rw [Site.cast_cast, Site.cast_rfl] at h₂
      rw [h₂]
    simp only [h₁]
    split_ifs with h
    · refine hψ _ ?_
      rw [hXW]
      exact ⟨x, h, rfl⟩
    · exact analyticAt_const
  -- the pair on the bonds of the domain
  obtain ⟨q, hq⟩ : ∃ q : 𝓔 → PairOn N W, q = fun e ↦ PairData.onBonds S.Φ.D₀ (p e) W := ⟨_, rfl⟩
  have hqU (μ : Fin 4) (x : Site C.size) : AnalyticAt ℂ (fun e ↦ ((q e).toConfig μ x : Matrix (Fin N) (Fin N) ℂ)) e₀ := by
    by_cases h : (μ, x) ∈ bondsIn W
    · have h₁ (e : 𝓔) : (q e).toConfig μ x = (p e).Ub μ (x.cast S.Φ.D₀.size_eq_N0) := by
        rw [hq]
        exact PairData.toConfig_onBonds S.Φ.D₀ (p e) h
      simp only [h₁]
      exact hU μ _
    · have h₁ (e : 𝓔) : (q e).toConfig μ x = 1 := dite_eq_right h
      simp only [h₁]
      exact analyticAt_const
  have hqJ (μ : Fin 4) (x : Site C.size) : AnalyticAt ℂ (fun e ↦ (q e).toForm μ x) e₀ := by
    by_cases h : (μ, x) ∈ bondsIn W
    · have h₁ (e : 𝓔) : (q e).toForm μ x = if (μ, x) ∈ innerBondsIn W then (p e).J μ (x.cast S.Φ.D₀.size_eq_N0) else 0 := by
        rw [hq]
        exact (PairData.onBonds S.Φ.D₀ (p e) W).toForm_of_mem h
      simp only [h₁]
      split_ifs with h'
      · exact hJ μ _
      · exact analyticAt_const
    · have h₁ (e : 𝓔) : (q e).toForm μ x = 0 := (q e).toForm_of_notMem h
      simp only [h₁]
      exact analyticAt_const
  have hFr (e : 𝓔) : S.firstFrame Yp (p e) (F e) = (q e).frameOver (C.spacing 0 : ℂ) (BaseForms.secondForms S.Φ.D₀ (F e)) ((C.pi n S.t.1.label.ord_le).unionSites (shrink 1 Yp)) ((p e).Ub.cast S.Φ.D₀.size_eq_N0.symm) := by
    rw [hq, hW]
    rfl
  refine ⟨fun μ ν x ↦ (hQK μ ν x).congr (.of_forall fun e ↦ ?_), fun x ↦ (hQψ x).congr (.of_forall fun e ↦ ?_), fun μ x ↦ ?_⟩
  · beta_reduce
    rw [hFr, hQ]
    rfl
  · beta_reduce
    rw [hFr, hQ]
    rfl
  · have h₁ (e : 𝓔) : (S.firstFrame Yp (p e) (F e)).p μ x = if (μ, x) ∈ innerBondsIn ((C.pi n S.t.1.label.ord_le).unionSites (shrink 1 Yp)) then
        (q e).toForm μ x - Ds2 (C.spacing 0 : ℂ) (q e).toConfig (Q e).K μ x - D0 (C.spacing 0 : ℂ) (q e).toConfig (Q e).ψ μ x else 0 := by
      rw [hFr, hQ]
      rfl
    simp only [h₁]
    split_ifs with h
    · exact ((hqJ μ x).fun_sub (analyticAt_Ds2 (U := fun e ↦ (q e).toConfig) (K := fun e ↦ (Q e).K) hqU hQK μ x)).fun_sub (analyticAt_D0 (U := fun e ↦ (q e).toConfig) (ψ := fun e ↦ (Q e).ψ) (hqU μ x) hQψ)
    · exact analyticAt_const

/-- **The first field is holomorphic along a family of pairs** (Core, `prop:membership-operation`, its first field; `prop:parameter-field`(iii), (iv)): let the pairs be holomorphic at a point, with the forms of their second entries, let the fields of the boxes be defined there, and let the field be defined with small data at all points near it, for all parameters of the pieces. Then `𝐇₃` is holomorphic at the point, in the pair and the parameters together. -/
theorem analyticAt_firstField (S : OperationSetting G K T f c ϖ a C n) {Cb : ℝ} {𝒟 : Set S.t.1.label.ChainDomains} {Yp : Finset (C.pi n S.t.1.label.ord_le).Idx} {fc : Finset (C.pi n S.t.1.label.ord_le).Idx → ComponentFields C n (S.op n).toOperationParams G} (hA : S.IsArgumentChain Cb 𝒟 Yp fc) (hR : 8 ≤ C.R n)
    {X : Set (Tor (ellT S.Φ.D₀.toSeqDom.L S.Φ.D₀.toSeqDom.mT))} (hX : X = C.toScales.toTorus ((C.pi n S.t.1.label.ord_le).unionSites Yp ∩ (S.t.1.label.support ∪ S.t.1.label.treatedRegion S.ξ.treated)))
    {p : 𝓔 → PairData S.Φ.D₀.toSeqDom N} {F : 𝓔 → BaseForms N S.Φ.D₀.toSeqDom} {e₀ : 𝓔} (hUc : ∀ᶠ e in 𝓝 e₀, ∀ μ x, (p e).Ub μ x ∈ G.complexified) (hU : ∀ μ x, AnalyticAt ℂ (fun e ↦ ((p e).Ub μ x : Matrix (Fin N) (Fin N) ℂ)) e₀) (hJ : ∀ μ x, AnalyticAt ℂ (fun e ↦ (p e).J μ x) e₀)
    (hK : ∀ μ ν x, μ ≠ ν → PlaqIn (fineSet S.Φ.D₀.toSeqDom X) μ ν x → AnalyticAt ℂ (fun e ↦ (F e).K μ ν x) e₀) (hψ : ∀ x ∈ fineSet S.Φ.D₀.toSeqDom X, AnalyticAt ℂ (fun e ↦ (F e).ψ x) e₀)
    (hbox : S.t.1.label.AreBoxFieldsDefined (S.op n) S.ξ.treated S.A.𝔫 S.A.R S.A.size Yp S.A.centre.box ((p e₀).Ub.cast S.Φ.D₀.size_eq_N0.symm)) {D : S.t.1.label.ChainDomains} (hD : D ∈ 𝒟)
    (hdef : ∀ᶠ e in 𝓝 e₀, ∀ s ∈ ball (0 : Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) (Real.exp K.κ₁),
      newWalkSeq[S.A.h𝒳, S.A.hL, S.A.E.eW_le_eM].IsCubeFieldDefined S.A.E.new.shrink (S.t.1.label.chainFieldCentre (S.op n).toOperationParams S.ξ.treated D.Y) (pieceParameters D s).s₃ (S.firstFrame Yp (p e) (F e)) (shrink 1 D.Y) ∧
      newWalkSeq[S.A.h𝒳, S.A.hL, S.A.E.eW_le_eM].IsSmallCubeData S.A.E.new (S.t.1.label.chainFieldCentre (S.op n).toOperationParams S.ξ.treated D.Y) (pieceParameters D s).s₃ (S.firstFrame Yp (p e) (F e)) 1 (S.A.h𝒳.firstFieldRows S.A.hL S.A.𝔫 S.A.R S.A.size S.A.centre.box S.A.E.eW_le_eM (S.firstFrame Yp (p e) (F e)).pairConfig))
    {s : 𝓔 → Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ} (hs : s e₀ ∈ ball (0 : Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) (Real.exp K.κ₁)) (hsa : ∀ j i, AnalyticAt ℂ (fun e ↦ s e j i) e₀) (μ : Fin 4) (x : Site C.size) :
    AnalyticAt ℂ (fun e ↦ S.A.h𝒳.domainFirstField S.A.hL S.A.𝔫 S.A.R S.A.size D S.A.centre S.A.E (S.firstFrame Yp (p e) (F e)) (pieceParameters D (s e)) μ x) e₀ := by
  classical
  have hpst : S.A.IsPieceStage D := (hA.stage D hD).1
  have hDY : D.Y = Yp := (hA.stage D hD).2
  obtain ⟨-, -, -, -, -, -, hu⟩ := (S.isPieceGeometry hR).outerStageDomains (D := D) hpst
  subst hDY
  obtain ⟨A₀, hA₀⟩ : ∃ A₀ : Finset (C.pi n S.t.1.label.ord_le).Idx, A₀ = S.t.1.label.chainFieldCentre (S.op n).toOperationParams S.ξ.treated D.Y := ⟨_, rfl⟩
  have hcentre : A₀ ⊆ shrink 1 D.Y := hA₀ ▸ S.A.h𝒳.chainFieldCentre_subset.trans (Label.labelFieldCentre_subset_shrink hu)
  have hAB : (C.pi n S.t.1.label.ord_le).unionSites (A₀ ∪ shrink 1 D.Y) ⊆ (C.pi n S.t.1.label.ord_le).unionSites D.Y := CubeGrid.unionSites_mono (union_subset (hcentre.trans (Cubes.shrink_subset 1 D.Y)) (Cubes.shrink_subset 1 D.Y))
  rw [← hA₀] at hdef
  obtain ⟨V, hV⟩ : ∃ V : 𝓔 → Config N C.size, V = fun e ↦ (p e).Ub.cast S.Φ.D₀.size_eq_N0.symm := ⟨_, rfl⟩
  have hVa (ν : Fin 4) (y : Site C.size) : AnalyticAt ℂ (fun e ↦ (V e ν y : Matrix (Fin N) (Fin N) ℂ)) e₀ := by
    rw [hV]
    simp only [Config.cast_apply_eq]
    exact hU ν _
  have hpc (e : 𝓔) : (S.firstFrame D.Y (p e) (F e)).pairConfig = V e := by
    rw [hV]
    exact PairOn.pairConfig_frameOver _ _ _ _ _
  simp only [hpc] at hdef
  obtain ⟨hFK, hFψ, hFp⟩ := S.analyticAt_firstFrame D.Y hX hU hJ hK hψ
  -- the parameters
  have hsc : ContinuousAt s e₀ := continuousAt_pi.2 fun j ↦ continuousAt_pi.2 fun i ↦ (hsa j i).continuousAt
  have hsb : ∀ᶠ e in 𝓝 e₀, s e ∈ ball (0 : Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) (Real.exp K.κ₁) := hsc.eventually (isOpen_ball.mem_nhds hs)
  have hpar : ∀ᶠ e in 𝓝 e₀, CubeSystem.IsCubeParameters S.A.κ A₀ (shrink 1 D.Y) (pieceParameters D (s e)).s₃ := by
    filter_upwards [hsb] with e he
    refine ⟨fun i hi _ ↦ Finset.piecewise_eq_of_notMem _ _ _ hi, fun i _ ↦ ?_⟩
    rw [S.hκ]
    by_cases hi : i ∈ shrink 1 D.Y
    · rw [show (pieceParameters D (s e)).s₃ i = s e 2 i from Finset.piecewise_eq_of_mem _ _ _ hi]
      exact ((norm_le_pi_norm (s e 2) i).trans (norm_le_pi_norm (s e) 2)).trans_lt (mem_ball_zero_iff.1 he)
    · rw [show (pieceParameters D (s e)).s₃ i = 0 from Finset.piecewise_eq_of_notMem _ _ _ hi, norm_zero]
      exact Real.exp_pos _
  have hpara : ∀ i ∈ shrink 1 D.Y, AnalyticAt ℂ (fun e ↦ (pieceParameters D (s e)).s₃ i) e₀ := fun i hi ↦ (hsa 2 i).congr (.of_forall fun e ↦ (Finset.piecewise_eq_of_mem _ _ _ hi).symm)
  -- the field at all parameters on the cubes
  have hall : ∀ᶠ e in 𝓝 e₀, ∀ s' : (C.pi n S.t.1.label.ord_le).Idx → ℂ, CubeSystem.IsCubeParameters S.A.κ A₀ (shrink 1 D.Y) s' →
      newWalkSeq[S.A.h𝒳, S.A.hL, S.A.E.eW_le_eM].IsCubeFieldDefined S.A.E.new A₀ s' (S.firstFrame D.Y (p e) (F e)) (shrink 1 D.Y) ∧
      newWalkSeq[S.A.h𝒳, S.A.hL, S.A.E.eW_le_eM].IsSmallCubeData S.A.E.new A₀ s' (S.firstFrame D.Y (p e) (F e)) 1 (S.A.h𝒳.firstFieldRows S.A.hL S.A.𝔫 S.A.R S.A.size S.A.centre.box S.A.E.eW_le_eM (V e)) := by
    filter_upwards [hdef] with e he s' hs'
    obtain ⟨s₁, hs₁, hs₂⟩ := hs'.exists_mem_ball
    rw [S.hκ] at hs₁
    obtain ⟨h₁, h₂⟩ := he (fun _ ↦ s₁) (by
      rw [mem_ball_zero_iff] at hs₁ ⊢
      exact (pi_norm_lt_iff (Real.exp_pos _)).2 fun _ ↦ hs₁)
    have h₃ : CubeSystem.parameterCubes A₀ (pieceParameters D fun _ ↦ s₁).s₃ = CubeSystem.parameterCubes A₀ s' := hs₂
    refine ⟨(h₁.of_fieldCubes hs' ?_).of_shrink, ?_⟩
    · rw [CubeSystem.fieldCubes, CubeSystem.fieldCubes, h₃]
    · rw [DomainSeq.IsSmallCubeData, h₃] at h₂
      exact h₂
  have H := DomainSeq.analyticAt_paramCubeField_of_eventually (D := newWalkSeq[S.A.h𝒳, S.A.hL, S.A.E.eW_le_eM]) (E := S.A.E.new) (A₀ := A₀) (B := shrink 1 D.Y) (s := fun e ↦ (pieceParameters D (s e)).s₃) (F := fun e ↦ S.firstFrame D.Y (p e) (F e))
    (𝔟 := fun e ↦ S.A.h𝒳.firstFieldRows S.A.hL S.A.𝔫 S.A.R S.A.size S.A.centre.box S.A.E.eW_le_eM (V e)) (e₀ := e₀) hpar hpara (hall.mono fun e he s' hs' ↦ (he s' hs').1) (fun s' hs' ↦ hall.mono fun e he ↦ (he s' hs').2)
    (hUc.mono fun e he ν y _ ↦ ?_) (fun ν y _ _ ↦ ?_) (fun ν ρ y _ _ _ _ ↦ hFK ν ρ y) (fun y _ ↦ hFψ y) (fun ν y _ _ ↦ hFp ν y) (fun y _ ↦ analyticAt_const) (fun c hc ↦ ?_) μ x
  · refine H.congr (.of_forall fun e ↦ ?_)
    change _ = newWalkSeq[S.A.h𝒳, S.A.hL, S.A.E.eW_le_eM].paramCubeField S.A.E.new (S.t.1.label.chainFieldCentre (S.op n).toOperationParams S.ξ.treated D.Y) (pieceParameters D (s e)).s₃ (S.firstFrame D.Y (p e) (F e))
      (S.A.h𝒳.firstFieldRows S.A.hL S.A.𝔫 S.A.R S.A.size S.A.centre.box S.A.E.eW_le_eM (S.firstFrame D.Y (p e) (F e)).pairConfig) μ x
    rw [hpc, hA₀]
  · change (p e).Ub.cast S.Φ.D₀.size_eq_N0.symm ν y ∈ G.complexified
    rw [Config.cast_apply_eq]
    exact he ν _
  · exact (hVa ν y).congr (.of_forall fun e ↦ by rw [hV]; rfl)
  · exact AreBoxFieldsDefined.analyticAt_firstFieldRows (U := V) (by rw [hV]; exact hbox) (fun b _ ↦ hVa b.1 b.2) S.A.h𝒳 hu S.A.hL c (hAB hc)

end OperationSetting

end CoreLean.WilsonLoop

end
