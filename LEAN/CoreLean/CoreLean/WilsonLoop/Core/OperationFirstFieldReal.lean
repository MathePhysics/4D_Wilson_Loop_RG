module

public import CoreLean.WilsonLoop.Core.OperationFirstFieldHolomorphic
public import CoreLean.WilsonLoop.Core.ParameterFieldReal

/-!
# The first field of an operation is real at a real pair

Core, `prop:membership-operation`, "at real points the links are real", with `prop:parameter-field`(i): at a pair with values in `G` and `𝔤`, with forms with values in `𝔤`, and at real parameters the field `𝐇₃` of the operation has values in `𝔤`.

* `Label.AreBoxFieldsDefined.firstFieldRows_conjTranspose`: the constraint field of `𝐇₃` is hermitian at a gauge field.
* `OperationSetting.isRealPairOn_firstFrame`: the pair of the frame of a real pair is real.
* `OperationSetting.firstField_mem_lie`: **the first field is real**.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex RetainedSmallField LatticePaths RetainedGauge Label Label.TermPieceChain Cubes PairConcrete

/-- **The constraint field `𝖻(𝖥^Λ[𝐔], 𝖵_𝐔)` of the first field is hermitian at a gauge field** (Core, `def:chain-fields`), on the bonds of the layers which begin in the domain: it is the logarithm of a quotient of two elements of `G` near `1`. -/
theorem Label.AreBoxFieldsDefined.firstFieldRows_conjTranspose {N : ℕ} [NeZero N] {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {G : GaugeGroup N} [CompactSpace G.carrier]
    {U : Config N C.size} {𝔫 : StageNumbers C G} {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ} {Y : Finset (C.pi n ℓ.ord_le).Idx} {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G}
    (H : ℓ.AreBoxFieldsDefined P 𝒳 𝔫 R s Y z U) (hU : ∀ b ∈ bondsIn ((C.pi n ℓ.ord_le).unionSites Y ∩ (ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳)), U b.1 b.2 ∈ G.carrier)
    (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳) (hY : ∀ X ∈ 𝒳, (X ∩ Y).Nonempty → X ⊆ Y) (hL : 28 ≤ C.L) {eW : ℕ} {hw : eW ≤ C.eM} (c : LBond newWalkSeq[h𝒳, hL, hw].toSeqDom)
    (hcY : (C.cells c.scale c.2.1).centre (newWalkSeq[h𝒳, hL, hw].lbondSite c) ∈ (C.pi n ℓ.ord_le).unionSites Y) :
    (h𝒳.firstFieldRows hL 𝔫 R s z hw U c).conjTranspose = h𝒳.firstFieldRows hL 𝔫 R s z hw U c := by
  by_cases h : (c.1.2.2, newWalkSeq[h𝒳, hL, hw].lbondSite c) ∈ C.bondsMeeting c.scale c.2.1 (ℓ.treatedBoxRegion P.toOperationParams 𝒳)
  swap
  · rw [AreSmallOld.firstFieldRows_eq_zero h, Matrix.conjTranspose_zero]
  have hin : c.scale ≤ n := DomainSeq.le_of_mem_layerBonds (D := newWalkSeq[h𝒳, hL, hw]) (AreSmallOld.chainNewSeq_Ω_succ (h𝒳 := h𝒳) (hL := hL)) (newWalkSeq[h𝒳, hL, hw].mem_layerBonds_lbondSite c)
  obtain ⟨X, hX, hXY, hbX, -⟩ := h𝒳.exists_mem_bondsWithin hY hin h hcY
  rw [AreSmallOld.firstFieldRows_apply]
  -- the quotient, for a bond of any scale
  have key {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)} (hbX : b ∈ C.bondsMeeting i hi (ℓ.treatedBox P.toOperationParams X)) :
      ((ℓ.matchedBoxData P 𝒳 𝔫 R s z U i b.1 b.2 * (C.complexAverages U i b.1 b.2)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) ∈ Matrix.unitaryGroup (Fin N) ℂ ∧
        ‖((ℓ.matchedBoxData P 𝒳 𝔫 R s z U i b.1 b.2 * (C.complexAverages U i b.1 b.2)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ < 1 := by
    by_cases hi' : i = n
    · subst hi'
      refine ⟨G.unitary _ (G.carrier.mul_mem ?_ (G.carrier.inv_mem ?_)), H.norm_sub_one_lt X hX hXY b hbX⟩
      · rw [h𝒳.matchedBoxData_apply_of_mem hX hbX]
        exact (H.isBoxFieldDefined X hX hXY).boxPairMatchedField_mem (fun _ hc ↦ H.complexAverages_mem hU hX hXY hc) ((h𝒳 X hX).treatedBoxBonds_subset_bondsWithin hbX)
      · exact H.complexAverages_mem hU hX hXY ((h𝒳 X hX).treatedBoxBonds_subset_bondsWithin hbX)
    · rw [matchedBoxData_apply_of_ne hi' b hi, mul_inv_cancel]
      refine ⟨G.unitary _ G.carrier.one_mem, ?_⟩
      rw [Units.val_one, sub_self, norm_zero]
      exact one_pos
  obtain ⟨h₁, h₂⟩ := key hbX
  obtain ⟨W, hW⟩ : ∃ W : Matrix (Fin N) (Fin N) ℂ, W = (((ℓ.matchedBoxData P 𝒳 𝔫 R s z U).toLayer newWalkSeq[h𝒳, hL, hw] c * (ComplexData.toLayer newWalkSeq[h𝒳, hL, hw] (C.complexAverages U) c)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) := ⟨_, rfl⟩
  have hWu : W ∈ Matrix.unitaryGroup (Fin N) ℂ := by rw [hW]; exact h₁
  have hWn : ‖W - 1‖ < 1 := by rw [hW]; exact h₂
  rw [← hW, Logarithm.principalLog_eq_LogM hWn]
  have hs : (Complex.I * (c.ac : ℂ))⁻¹ • LogM W = ((c.ac⁻¹ : ℝ) : ℂ) • ((-Complex.I) • LogM W) := by
    rw [smul_smul, mul_inv, Complex.inv_I, Complex.ofReal_inv, mul_comm]
  have hL' : ((-Complex.I) • LogM W).conjTranspose = (-Complex.I) • LogM W := isSelfAdjoint_neg_I_smul_logM hWu hWn
  rw [hs, Matrix.conjTranspose_smul, hL', Complex.star_def, Complex.conj_ofReal]

/-- At a real spacing the divergence of a `2`-form with values in `𝔤` at a gauge field has values in `𝔤`. -/
private theorem Ds2_real_mem_lie {N m : ℕ} [NeZero m] {G : GaugeGroup N} (hG : G.LieInput) {a : ℝ} {U : Config N m} (hU : LatticeKappa.IsGField G U) {K : Form2 N m} (hK : ∀ μ ν x, K μ ν x ∈ G.lie) (μ : Fin 4) (x : Site m) : Ds2 (a : ℂ) U K μ x ∈ G.lie := by
  unfold Ds2
  refine Finset.sum_induction _ (· ∈ G.lie) (fun A A' hA hA' ↦ hG.add_mem A hA A' hA') G.zero_mem_lie fun ν _ ↦ ?_
  split_ifs
  · exact Dbw_mem_lie hG a hU ν (hK ν μ) x
  · exact G.zero_mem_lie

namespace OperationSetting

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] [ConnectedSpace G.carrier] {B : OperationBase G} {K : OperationConstants G B} {T : ThresholdData} {f c ϖ : ℝ} {a : StepNumbers} {C : CubeSystem} {n : ℕ}

omit [ConnectedSpace G.carrier] in
/-- **The pair of the frame of a real pair is real on every set** (Core, `def:chain-entries`), if the forms of the second entry are real where the explicit conditions read them. Outside of the support the second entry of the frame is not that of the pair, but the frame has real forms everywhere. -/
theorem isRealPairOn_firstFrame (S : OperationSetting G K T f c ϖ a C n) (Yp : Finset (C.pi n S.t.1.label.ord_le).Idx) {X : Set (Tor (ellT S.Φ.D₀.toSeqDom.L S.Φ.D₀.toSeqDom.mT))}
    (hX : X = C.toScales.toTorus ((C.pi n S.t.1.label.ord_le).unionSites Yp ∩ (S.t.1.label.support ∪ S.t.1.label.treatedRegion S.ξ.treated))) {p : PairData S.Φ.D₀.toSeqDom N} {F : BaseForms N S.Φ.D₀.toSeqDom} (hp : p.IsReal G) (hF : FormsReal G X F)
    (Z : Finset (Site C.size)) : (S.firstFrame Yp p F).IsRealPairOn G (C.spacing 0 : ℂ) Z := by
  classical
  have hG := B.hG
  obtain ⟨W, hW⟩ : ∃ W : Finset (Site C.size), W = (C.pi n S.t.1.label.ord_le).unionSites Yp ∩ (S.t.1.label.support ∪ S.t.1.label.treatedRegion S.ξ.treated) := ⟨_, rfl⟩
  have hXW : fineSet S.Φ.D₀.toSeqDom X = Site.cast S.Φ.D₀.size_eq_N0 '' (W : Set (Site C.size)) := by
    rw [hX, ← hW]
    exact S.Φ.D₀.ef_preimage_toTorus W
  -- the forms on the lattice of the label, cut to the domain
  obtain ⟨Q, hQ⟩ : ∃ Q : SecondEntryForms N C.size, Q = (BaseForms.secondForms S.Φ.D₀ F).restrictCells W := ⟨_, rfl⟩
  have hQK (μ ν : Fin 4) (x : Site C.size) : Q.K μ ν x ∈ G.lie := by
    have h₁ : Q.K μ ν x = if plaqCorners x μ ν ⊆ W then (if μ = ν then 0 else F.K μ ν (x.cast S.Φ.D₀.size_eq_N0)) else 0 := by
      rw [hQ]
      change (if plaqCorners x μ ν ⊆ W then (if μ = ν then 0 else ((⟨F.K, F.ψ, F.p⟩ : SecondEntryForms N (SequenceAverages.N0 S.Φ.D₀.toSeqDom)).cast S.Φ.D₀.size_eq_N0.symm).K μ ν x) else 0) = _
      have h₂ := SecondEntryForms.cast_K_apply_cast S.Φ.D₀.size_eq_N0.symm (⟨F.K, F.ψ, F.p⟩ : SecondEntryForms N (SequenceAverages.N0 S.Φ.D₀.toSeqDom)) μ ν (x.cast S.Φ.D₀.size_eq_N0)
      rw [Site.cast_cast, Site.cast_rfl] at h₂
      rw [h₂]
    rw [h₁]
    split_ifs with h h'
    · exact G.zero_mem_lie
    · exact hF.K μ ν _ h' ((plaqIn_fineSet_cast_iff hXW).2 h)
    · exact G.zero_mem_lie
  have hQψ (x : Site C.size) : Q.ψ x ∈ G.lie := by
    have h₁ : Q.ψ x = if x ∈ W then F.ψ (x.cast S.Φ.D₀.size_eq_N0) else 0 := by
      rw [hQ]
      change (if x ∈ W then ((⟨F.K, F.ψ, F.p⟩ : SecondEntryForms N (SequenceAverages.N0 S.Φ.D₀.toSeqDom)).cast S.Φ.D₀.size_eq_N0.symm).ψ x else 0) = _
      have h₂ := SecondEntryForms.cast_ψ_apply_cast S.Φ.D₀.size_eq_N0.symm (⟨F.K, F.ψ, F.p⟩ : SecondEntryForms N (SequenceAverages.N0 S.Φ.D₀.toSeqDom)) (x.cast S.Φ.D₀.size_eq_N0)
      rw [Site.cast_cast, Site.cast_rfl] at h₂
      rw [h₂]
    rw [h₁]
    split_ifs with h
    · refine hF.ψ _ ?_
      rw [hXW]
      exact ⟨x, h, rfl⟩
    · exact G.zero_mem_lie
  -- the pair on the bonds of the domain
  obtain ⟨q, hq⟩ : ∃ q : PairOn N W, q = PairData.onBonds S.Φ.D₀ p W := ⟨_, rfl⟩
  have hqU (μ : Fin 4) (x : Site C.size) : q.toConfig μ x ∈ G.carrier := by
    by_cases h : (μ, x) ∈ bondsIn W
    · rw [hq, PairData.toConfig_onBonds S.Φ.D₀ p h]
      exact (hp μ _).1
    · rw [show q.toConfig μ x = 1 from dite_eq_right h]
      exact G.carrier.one_mem
  have hqJ (μ : Fin 4) (x : Site C.size) : q.toForm μ x ∈ G.lie := by
    by_cases h : (μ, x) ∈ bondsIn W
    · have h₁ : q.toForm μ x = if (μ, x) ∈ innerBondsIn W then p.J μ (x.cast S.Φ.D₀.size_eq_N0) else 0 := by
        rw [hq]
        exact (PairData.onBonds S.Φ.D₀ p W).toForm_of_mem h
      rw [h₁]
      split_ifs
      · exact (hp μ _).2
      · exact G.zero_mem_lie
    · rw [q.toForm_of_notMem h]
      exact G.zero_mem_lie
  have hsub {A A' : Matrix (Fin N) (Fin N) ℂ} (h : A ∈ G.lie) (h' : A' ∈ G.lie) : A - A' ∈ G.lie := hG.sub_mem h h'
  have hFr : S.firstFrame Yp p F = q.frameOver (C.spacing 0 : ℂ) (BaseForms.secondForms S.Φ.D₀ F) ((C.pi n S.t.1.label.ord_le).unionSites (shrink 1 Yp)) (p.Ub.cast S.Φ.D₀.size_eq_N0.symm) := by
    rw [hq, hW]
    rfl
  have hUG : LatticeKappa.IsGField G (S.firstFrame Yp p F).config := fun μ x ↦ by
    rw [hFr]
    change p.Ub.cast S.Φ.D₀.size_eq_N0.symm μ x ∈ G.carrier
    rw [Config.cast_apply_eq]
    exact (hp μ _).1
  have hK : ∀ μ ν x, (S.firstFrame Yp p F).K μ ν x ∈ G.lie := fun μ ν x ↦ by
    have h₁ : (S.firstFrame Yp p F).K μ ν x = Q.K μ ν x := by rw [hFr, hQ]; rfl
    rw [h₁]
    exact hQK μ ν x
  have hψ : ∀ x, (S.firstFrame Yp p F).ψ x ∈ G.lie := fun x ↦ by
    have h₁ : (S.firstFrame Yp p F).ψ x = Q.ψ x := by rw [hFr, hQ]; rfl
    rw [h₁]
    exact hQψ x
  have hpf : ∀ μ x, (S.firstFrame Yp p F).p μ x ∈ G.lie := fun μ x ↦ by
    have h₁ : (S.firstFrame Yp p F).p μ x = if (μ, x) ∈ innerBondsIn ((C.pi n S.t.1.label.ord_le).unionSites (shrink 1 Yp)) then
        q.toForm μ x - Ds2 (C.spacing 0 : ℂ) q.toConfig Q.K μ x - D0 (C.spacing 0 : ℂ) q.toConfig Q.ψ μ x else 0 := by
      rw [hFr, hQ]
      rfl
    rw [h₁]
    split_ifs
    · exact hsub (hsub (hqJ μ x) (Ds2_real_mem_lie hG hqU hQK μ x)) (LatticeKappa.IsGField.D0_mem_lie (U := q.toConfig) hqU hG (C.spacing 0) hQψ μ x)
    · exact G.zero_mem_lie
  have hg : (S.firstFrame Yp p F).gauge = 1 := rfl
  refine ⟨fun μ x _ _ ↦ hUG μ x, fun b _ ↦ ?_, fun x _ ↦ G.carrier.one_mem⟩
  have h₁ : (S.firstFrame Yp p F).pairEntry (C.spacing 0 : ℂ) b.1 b.2 = Ds2 (C.spacing 0 : ℂ) (S.firstFrame Yp p F).config (S.firstFrame Yp p F).K b.1 b.2 + D0 (C.spacing 0 : ℂ) (S.firstFrame Yp p F).config (S.firstFrame Yp p F).ψ b.1 b.2 + (S.firstFrame Yp p F).p b.1 b.2 := by
    rw [PairFrame.pairEntry, hg]
    change Ad 1 _ = _
    rw [Ad_one]
    rfl
  rw [h₁]
  exact (hG.add_mem _ (hG.add_mem _ (Ds2_real_mem_lie (a := C.spacing 0) hG hUG hK b.1 b.2) _ (hUG.D0_mem_lie hG (C.spacing 0) hψ b.1 b.2)) _ (hpf b.1 b.2)).1

/-- **The first field is real at a real pair and real parameters** (Core, `prop:membership-operation`, `prop:parameter-field`(i)), where the field is defined and its data are small. -/
theorem firstField_mem_lie (S : OperationSetting G K T f c ϖ a C n) {Cb : ℝ} {𝒟 : Set S.t.1.label.ChainDomains} {Yp : Finset (C.pi n S.t.1.label.ord_le).Idx} {fc : Finset (C.pi n S.t.1.label.ord_le).Idx → ComponentFields C n (S.op n).toOperationParams G}
    (hA : S.IsArgumentChain Cb 𝒟 Yp fc) (hR : 8 ≤ C.R n) {X : Set (Tor (ellT S.Φ.D₀.toSeqDom.L S.Φ.D₀.toSeqDom.mT))}
    (hX : X = C.toScales.toTorus ((C.pi n S.t.1.label.ord_le).unionSites Yp ∩ (S.t.1.label.support ∪ S.t.1.label.treatedRegion S.ξ.treated))) {p : PairData S.Φ.D₀.toSeqDom N} {F : BaseForms N S.Φ.D₀.toSeqDom} (hp : p.IsReal G) (hF : FormsReal G X F)
    (hbox : S.t.1.label.AreBoxFieldsDefined (S.op n) S.ξ.treated S.A.𝔫 S.A.R S.A.size Yp S.A.centre.box (p.Ub.cast S.Φ.D₀.size_eq_N0.symm)) {D : S.t.1.label.ChainDomains} (hD : D ∈ 𝒟) {s : Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ} (hs : ∀ j i, (s j i).im = 0)
    (hdef : newWalkSeq[S.A.h𝒳, S.A.hL, S.A.E.eW_le_eM].IsCubeFieldDefined S.A.E.new (S.t.1.label.chainFieldCentre (S.op n).toOperationParams S.ξ.treated D.Y) (pieceParameters D s).s₃ (S.firstFrame Yp p F) (shrink 1 D.Y))
    (hsm : newWalkSeq[S.A.h𝒳, S.A.hL, S.A.E.eW_le_eM].IsSmallCubeData S.A.E.new (S.t.1.label.chainFieldCentre (S.op n).toOperationParams S.ξ.treated D.Y) (pieceParameters D s).s₃ (S.firstFrame Yp p F) 1
      (S.A.h𝒳.firstFieldRows S.A.hL S.A.𝔫 S.A.R S.A.size S.A.centre.box S.A.E.eW_le_eM (S.firstFrame Yp p F).pairConfig)) (μ : Fin 4) (x : Site C.size) :
    S.A.h𝒳.domainFirstField S.A.hL S.A.𝔫 S.A.R S.A.size D S.A.centre S.A.E (S.firstFrame Yp p F) (pieceParameters D s) μ x ∈ G.lie := by
  classical
  have hDY : D.Y = Yp := (hA.stage D hD).2
  obtain ⟨-, -, -, -, -, -, hu⟩ := (S.isPieceGeometry hR).outerStageDomains (D := D) (hA.stage D hD).1
  have hpc : (S.firstFrame Yp p F).pairConfig = p.Ub.cast S.Φ.D₀.size_eq_N0.symm := PairOn.pairConfig_frameOver _ _ _ _ _
  have hcentre : S.t.1.label.chainFieldCentre (S.op n).toOperationParams S.ξ.treated D.Y ⊆ shrink 1 D.Y := S.A.h𝒳.chainFieldCentre_subset.trans (Label.labelFieldCentre_subset_shrink hu)
  have hAB : (C.pi n S.t.1.label.ord_le).unionSites (CubeSystem.fieldCubes (S.t.1.label.chainFieldCentre (S.op n).toOperationParams S.ξ.treated D.Y) (pieceParameters D s).s₃) ⊆ (C.pi n S.t.1.label.ord_le).unionSites Yp :=
    hDY ▸ CubeGrid.unionSites_mono (hdef.parameters.fieldCubes_subset.trans (union_subset (hcentre.trans (Cubes.shrink_subset 1 D.Y)) (Cubes.shrink_subset 1 D.Y)))
  refine DomainSeq.paramCubeField_mem_lie (D := newWalkSeq[S.A.h𝒳, S.A.hL, S.A.E.eW_le_eM]) S.hE.new.isReal hA.pairFunction.new hdef (S.isRealPairOn_firstFrame Yp hX hp hF _) (fun i _ ↦ ?_) hsm (fun c hc ↦ ?_) μ x
  · by_cases hi : i ∈ shrink 1 D.Y
    · rw [show (pieceParameters D s).s₃ i = s 2 i from Finset.piecewise_eq_of_mem _ _ _ hi]
      exact hs 2 i
    · rw [show (pieceParameters D s).s₃ i = 0 from Finset.piecewise_eq_of_notMem _ _ _ hi]
      exact Complex.zero_im
  · rw [hpc]
    refine AreBoxFieldsDefined.firstFieldRows_conjTranspose hbox (fun b _ ↦ ?_) S.A.h𝒳 (hDY ▸ hu) S.A.hL c (hAB hc)
    rw [Config.cast_apply_eq]
    exact (hp b.1 _).1

end OperationSetting

end CoreLean.WilsonLoop

end

end
