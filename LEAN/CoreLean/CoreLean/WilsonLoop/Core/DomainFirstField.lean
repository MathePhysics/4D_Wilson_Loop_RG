module

public import CoreLean.WilsonLoop.Core.BodyFirstField
public import CoreLean.WilsonLoop.Core.ChainFirstFieldAtBackground
public import CoreLean.WilsonLoop.Core.ChainFirstSetting

/-!
# The first field of a chain on a general domain

Core, `prop:membership-operation` (its first field), `lem:boundary-field-first`, `lem:argument-admissible`(ii): the field `𝐇₃` on a union `Y` of cubes which contains every component it meets. The case of a body is `MinimiserConstants.IsBodyFirstBound`.

* `MinimiserConstants.IsFreeDataConstants.exists_domainFirstField`: at a pair with the explicit conditions on `Y`, over a regular gauge field, the field `𝐇₃` is defined in the frame of the pair, and its constraint field is small.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open AverageHolo Blocks Transports WalkLocal

open scoped Label

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] [ConnectedSpace G.carrier] {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ} {c₉ B₈ : ℝ}

/-- **The frame of a pair with a configuration given on the whole lattice** (Core, `def:chain-entries`): the forms are those of `PairOn.frame`, and the configuration is `V`, which in the uses is that of the pair on the bonds of its domain. -/
def PairOn.frameOver {m : ℕ} [NeZero m] {W : Finset (Site m)} (q : PairOn N W) (a : ℂ) (F : SecondEntryForms N m) (X : Finset (Site m)) (V : Config N m) : PairFrame N m :=
  { q.frame a F X with config := V }

/-- The configuration of the frame is the given one. -/
theorem PairOn.pairConfig_frameOver {m : ℕ} [NeZero m] {W : Finset (Site m)} (q : PairOn N W) (a : ℂ) (F : SecondEntryForms N m) (X : Finset (Site m)) (V : Config N m) : (q.frameOver a F X V).pairConfig = V :=
  PairFrame.pairConfig_of_gauge_eq_one rfl

/-- **The second entry of the frame is that of the pair at the interior bonds of `X' ⊆ X`**, if the configuration is that of the pair on the bonds of `X'`. -/
theorem PairOn.pairEntry_frameOver {m : ℕ} [NeZero m] {W : Finset (Site m)} (q : PairOn N W) (a : ℂ) (F : SecondEntryForms N m) {X X' : Finset (Site m)} (hX : X' ⊆ X) {V : Config N m} (hV : EqOnBondsIn X' V q.toConfig) {b : Fin 4 × Site m} (hb' : b ∈ innerBondsIn X') :
    (q.frameOver a F X V).pairEntry a b.1 b.2 = q.toForm b.1 b.2 := by
  have hb : b ∈ innerBondsIn X := innerBondsIn_mono hX hb'
  have h₁ : q.toForm b.1 b.2 = ((F.restrictCells W).withConfig a q.toConfig X fun b ↦ q.toForm b.1.1 b.1.2).secondEntry a q.toConfig b.1 b.2 :=
    SecondEntryForms.apply_eq_secondEntry_withConfig (F := F.restrictCells W) (a := a) (U := q.toConfig) (J := fun b : bondsIn X ↦ q.toForm b.1.1 b.1.2) hb
  have h₂ : (q.frameOver a F X V).pairEntry a b.1 b.2 = ((F.restrictCells W).withConfig a q.toConfig X fun b ↦ q.toForm b.1.1 b.1.2).secondEntry a V b.1 b.2 := by
    change Ad (1 : (Matrix (Fin N) (Fin N) ℂ)ˣ) (((F.restrictCells W).withConfig a q.toConfig X fun b ↦ q.toForm b.1.1 b.1.2).secondEntry a V b.1 b.2) = _
    simp only [Ad, Units.val_one, inv_one, one_mul, mul_one]
  rw [h₁, h₂]
  simp only [SecondEntryForms.secondEntry, Pi.add_apply]
  rw [Ds2_congr a hV _ hb', D0_congr a hV _ (innerBondsIn_subset_bondsIn X' hb')]

section WalkCubes

open Lattices SeqDom WalkBridge RetainedUnit

/-- **The cubes of the walks lie in the support** (Core, `def:support`), for the walks of the sequence itself, if there is no domain above the order `n`: they are then those of the old sequence of the order `n`
(`WalkFamilies.IsWalkSupport.near_enl`). -/
theorem _root_.CoreLean.WalkFamilies.IsWalkSupport.mem_of_mem_enl {S : SeqDom} {n mw RW : ℕ} (hmw : mw ≤ S.mM) (hΩ : ∀ j, n < j → S.Ω j = ∅)
    {hM : 12 ≤ (retainedBaseReblock S mw hmw (retained_base_cells hmw)).L ^ (retainedBaseReblock S mw hmw (retained_base_cells hmw)).mM}
    {hR : 12 * (retainedBaseReblock S mw hmw (retained_base_cells hmw)).L ≤ (retainedBaseReblock S mw hmw (retained_base_cells hmw)).R}
    {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet (retainedBaseReblock S mw hmw (retained_base_cells hmw)) hM hR ΩD) {W : Set (Site (SequenceAverages.N0 S))}
    (hW : WalkFamilies.IsWalkSupport S n mw RW ΩD W) {q : WalkFamilies.Cube (retainedBaseReblock S mw hmw (retained_base_cells hmw)) hM hR}
    (hq : (toDomainsDirichlet _ hM hR hD).InD q) {r : ℕ} (hr : r ≤ RW) {y : Site (SequenceAverages.N0 S)} (hy : y ∈ WalkFamilies.enl q (r + 9)) : y ∈ W := by
  obtain ⟨L, hodd, h3, k, mT, h1, mM, hmM, R, hR1, Ω, h0, hs, ht, hc, hsep⟩ := S
  have e : (fun j ↦ if j ≤ n then Ω j else ∅) = Ω := by
    funext j
    split_ifs with hj
    · rfl
    · exact (hΩ j (by omega)).symm
  have key : ∀ (Ω' : ℕ → Set (Tor (ellT L mT))) (_ : (fun j ↦ if j ≤ n then Ω j else ∅) = Ω') h0' hs' ht' hc' hsep' hC hM' hR'
      (hD' : GridDirichlet (retainedBaseReblock ⟨L, hodd, h3, k, mT, h1, mM, hmM, R, hR1, Ω', h0', hs', ht', hc', hsep'⟩ mw hmw hC) hM' hR' ΩD)
      (q' : WalkFamilies.Cube (retainedBaseReblock ⟨L, hodd, h3, k, mT, h1, mM, hmM, R, hR1, Ω', h0', hs', ht', hc', hsep'⟩ mw hmw hC) hM' hR'),
      (toDomainsDirichlet _ hM' hR' hD').InD q' → y ∈ WalkFamilies.enl q' (r + 9) → y ∈ W := by
    intro Ω' hΩ'
    subst hΩ'
    intro _ _ _ _ _ hC hM' hR' hD' q' hq' hy'
    exact hW.near_enl hq' hr hy' y (by
      rw [dist_self]
      exact (SequenceAverages.a0_pos _).le)
  exact key Ω e h0 hs ht hc hsep _ hM hR hD q hq hy

end WalkCubes

/-- **The conditions of `prop:parameter-field` at a frame which is that of a regular pair where the walks read it** (Core, `lem:argument-admissible`(ii), `lem:first-frame-admissible`(iii), `def:support`): the pair is regular in the units of a sequence `D`, and the families belong to a sequence `D'` with smaller domains, whose walks stay in a
support `W₀`. The frame has the configuration and the forms of the pair, formed on a union `X` of cubes of the side `M_c a_n`, at the sites of the cubes `B` of the field in `W₀`; elsewhere it is any frame with values in `𝔤^c`. -/
theorem ArgumentNumbers.Supplies.isCubeFieldDefined_of_eqOn {A : ArgumentNumbers} {C : CubeSystem} {e : ℕ} {he : e ≤ C.mT} {R R' : ℕ} [NeZero R] [NeZero R'] {D : DomainSeq C.toScales e he R} {D' : DomainSeq C.toScales e he R'}
    {n w : ℕ} {hn : n ≤ C.k} (hK : A.Supplies hG C.L) (heM : e ≤ C.eM) (hDn : D.Ω (n + 1) = ∅) (hDD : ∀ i, D'.Ω i ⊆ D.Ω i) {κ : ℝ} {hw : w ≤ e} {E : ParameterFamilies (D'.reblock w hw).toSeqDom hG C.eM n κ}
    {βd t α γ₀ : ℝ} (hE : A.AdmitsArguments D' E βd t α γ₀) {A₀ B : Finset (C.pi n hn).Idx} {s : (C.pi n hn).Idx → ℂ} (hs : CubeSystem.IsCubeParameters κ A₀ B s) (hA₀ : A₀ ⊆ B)
    {X W W₀ : Finset (Site C.size)} (hX : (C.grid (e + n) (CubeSystem.le_of_le_k hn heM)).IsUnion X) (hBX : (C.pi n hn).unionSites B ⊆ X) (hW₀ : WalkFamilies.IsWalkSupport D'.toSeqDom n w E.RW E.ΩD {x | x.cast D'.size_eq_N0.symm ∈ W₀})
    (hXW : (C.grid (e + n) (CubeSystem.le_of_le_k hn heM)).enlargeSites 1 X ∩ W₀ ⊆ W) {q : PairOn N W} {U : SupportField G W} {A' : Form1 N C.size} {F : SecondEntryForms N C.size} (h : D.IsRegularArgument hG n βd t α γ₀ X q U A' F)
    {P : PairFrame N C.size} (hKm : ∀ μ ν x, P.K μ ν x ∈ G.lieC) (hψm : ∀ x, P.ψ x ∈ G.lieC) (hpm : ∀ μ x, P.p μ x ∈ G.lieC) (hsk : ∀ μ ν x, P.K μ ν x = -P.K ν μ x)
    (heq : (P.toQuad (D'.reblock w hw)).EqOn ((q.frame (C.spacing 0) F X).toQuad (D'.reblock w hw)) {x | x.cast D'.size_eq_N0.symm ∈ (C.pi n hn).unionSites B ∩ W₀}) :
    (D'.reblock w hw).IsCubeFieldDefined E A₀ s P B := by
  have hempty : ∀ j, n < j → D'.toSeqDom.Ω j = ∅ := fun j hj ↦ by
    have h₀ : D'.Ω j = ∅ := subset_empty.1 ((D'.Ω_anti (Nat.succ_le_of_lt hj)).trans hE.isWalkFor.Ω_succ.le)
    change C.toTorus (D'.Ω j) = ∅
    rw [h₀, Scales.toTorus_empty]
  have hc := min_le_left E.cE (1 / 48)
  have hbase := (hK D D' hDn hDD hE.isWalkFor (RX := E.RX) rfl E.hM E.hR E.hD E.isWide (lt_min hE.cE_pos (by norm_num)) le_rfl le_rfl le_rfl (min_le_right _ _) hE.γ_pos hE.β_pos
    hE.β_le hE.βd_lt_one hE.t_nonneg hE.γ₀_nonneg hE.isSmall (CubeSystem.le_of_le_k hn heM) (W₀ := W₀) hX hW₀ hXW h).1
  have hadm : WalkFamilies.Admissible E.hD E.RW (WalkFamilies.QXT (hM := E.hM) (hR := E.hR) G E.ccube E.cE E.RX E.γ E.β)
      {x | x.cast D'.size_eq_N0.symm ∈ X} ((q.frame (C.spacing 0) F X).toQuad (D'.reblock w hw)) :=
    WalkFamilies.admissible_mono_dom (RX := E.RX) (hc.trans hE.cE_le) hc (RetainedUnit.admissible_QXT_of_QGamXT G le_rfl le_rfl hbase)
  have hadmB : WalkFamilies.Admissible E.hD E.RW (WalkFamilies.QXT (hM := E.hM) (hR := E.hR) G E.ccube E.cE E.RX E.γ E.β)
      {x | x.cast D'.size_eq_N0.symm ∈ (C.pi n hn).unionSites B} ((q.frame (C.spacing 0) F X).toQuad (D'.reblock w hw)) := GridMaps.admissible_mono hadm fun _ hx ↦ hBX hx
  have hsub : (C.pi n hn).unionSites (CubeSystem.fieldCubes A₀ s) ⊆ (C.pi n hn).unionSites B := CubeGrid.unionSites_mono (hs.fieldCubes_subset.trans (union_subset hA₀ subset_rfl))
  have hcubes : ∀ q' r, (WalkBridge.toDomainsDirichlet (D'.reblock w hw).toSeqDom E.hM E.hR E.hD).InD q' → r ≤ E.RW →
      WalkFamilies.enl q' (r + 9) ⊆ {x | x.cast D'.size_eq_N0.symm ∈ (C.pi n hn).unionSites B} → WalkFamilies.enl q' (r + 9) ⊆ {x | x.cast D'.size_eq_N0.symm ∈ (C.pi n hn).unionSites B ∩ W₀} := fun q' r hq hr hcub y hy ↦
    mem_inter.2 ⟨hcub hy, hW₀.mem_of_mem_enl hE.isWalkFor.w_le hempty E.hD hq hr hy⟩
  have hadm' := WalkFamilies.admissible_QXT_eqOn_cubes G E.ccube E.cE E.RX E.γ E.β hadmB heq hcubes
  exact ⟨hs, hKm, hψm, hpm, hsk, GridMaps.admissible_mono hadm' fun x hx ↦ hsub hx⟩

/-- **The conditions of `prop:parameter-field` at a pair, for walks on a second sequence** (Core, `lem:argument-admissible`(ii), `lem:first-frame-admissible`(iii), `def:support`): the pair is regular in the units of a sequence `D`, and the families belong to a sequence `D'` with smaller domains, such as the cut sequence. The walks read the pair only on a
support `W₀`, so that the pair is needed on the cubes of `D'` about those of the field within `W₀` only. The configuration of the frame is any one which is that of the pair on its domain. -/
theorem ArgumentNumbers.Supplies.isCubeFieldDefined_frameOver_of_subset {A : ArgumentNumbers} {C : CubeSystem} {e : ℕ} {he : e ≤ C.mT} {R R' : ℕ} [NeZero R] [NeZero R'] {D : DomainSeq C.toScales e he R} {D' : DomainSeq C.toScales e he R'}
    {n w : ℕ} {hn : n ≤ C.k} (hK : A.Supplies hG C.L) (heM : e ≤ C.eM) (hDn : D.Ω (n + 1) = ∅) (hDD : ∀ i, D'.Ω i ⊆ D.Ω i) {κ : ℝ} {hw : w ≤ e} {E : ParameterFamilies (D'.reblock w hw).toSeqDom hG C.eM n κ}
    {βd t α γ₀ : ℝ} (hE : A.AdmitsArguments D' E βd t α γ₀) {A₀ B : Finset (C.pi n hn).Idx} {s : (C.pi n hn).Idx → ℂ} (hs : CubeSystem.IsCubeParameters κ A₀ B s) (hA₀ : A₀ ⊆ B)
    {W W₀ : Finset (Site C.size)} (hW₀ : WalkFamilies.IsWalkSupport D'.toSeqDom n w E.RW E.ΩD {x | x.cast D'.size_eq_N0.symm ∈ W₀}) (hBW : (C.grid (e + n) (CubeSystem.le_of_le_k hn heM)).enlargeSites 1 ((C.pi n hn).unionSites B) ∩ W₀ ⊆ W)
    {q : PairOn N W} {U : SupportField G W} {A' : Form1 N C.size} {F : SecondEntryForms N C.size} (h : D.IsRegularArgument hG n βd t α γ₀ ((C.pi n hn).unionSites B) q U A' F)
    {V : Config N C.size} (hV : EqOnBondsIn W V q.toConfig) :
    (D'.reblock w hw).IsCubeFieldDefined E A₀ s (q.frameOver (C.spacing 0) F ((C.pi n hn).unionSites B) V) B := by
  have hdvd : (C.grid (e + n) (CubeSystem.le_of_le_k hn heM)).side ∣ (C.pi n hn).side := pow_dvd_pow C.L (Nat.add_le_add_right heM n)
  refine hK.isCubeFieldDefined_of_eqOn heM hDn hDD hE hs hA₀ ((CubeGrid.isUnion_unionSites B).of_dvd hdvd) subset_rfl hW₀ hBW h (P := q.frameOver (C.spacing 0) F ((C.pi n hn).unionSites B) V) (h.forms.restrictCells_K_mem hG) (h.forms.restrictCells_ψ_mem hG) (h.frame_p_mem _) h.forms.restrictCells_K_antisymm ?_
  -- the two frames have the same quadruple on the domain of the pair
  refine ⟨fun _ _ ↦ rfl, fun μ x hx hx' ↦ ⟨?_, rfl⟩, fun _ _ _ _ _ _ _ ↦ rfl⟩
  have hin {y : Site C.size} (hy : y ∈ (C.pi n hn).unionSites B ∩ W₀) : y ∈ W := hBW (mem_inter.2 ⟨CubeGrid.subset_enlargeSites _ 1 _ (mem_inter.1 hy).1, (mem_inter.1 hy).2⟩)
  have h₁ : x.cast (D'.reblock w hw).size_eq_N0.symm ∈ W := hin hx
  have h₂ : (x + unit _ μ).cast (D'.reblock w hw).size_eq_N0.symm ∈ W := hin hx'
  rw [Site.cast_add_unit] at h₂
  change V.cast (D'.reblock w hw).size_eq_N0 μ x = q.toConfig.cast (D'.reblock w hw).size_eq_N0 μ x
  rw [Config.cast_apply_eq, Config.cast_apply_eq]
  exact hV (μ, _) (mem_bondsIn.2 ⟨h₁, h₂⟩)

/-- **The conditions of `prop:parameter-field` at a pair on the support of the walks** (Core, `lem:argument-admissible`(ii), `def:support`): the walks of the families read the pair only on a support `W₀`, so that the pair is
needed on the cubes about those of the field within `W₀` only. The configuration of the frame is any one which is that of the pair on its domain. -/
theorem ArgumentNumbers.Supplies.isCubeFieldDefined_frameOver {A : ArgumentNumbers} {C : CubeSystem} {e : ℕ} {he : e ≤ C.mT} {R : ℕ} [NeZero R] {D : DomainSeq C.toScales e he R}
    {n w : ℕ} {hn : n ≤ C.k} (hK : A.Supplies hG C.L) (heM : e ≤ C.eM) {κ : ℝ} {hw : w ≤ e} {E : ParameterFamilies (D.reblock w hw).toSeqDom hG C.eM n κ}
    {βd t α γ₀ : ℝ} (hE : A.AdmitsArguments D E βd t α γ₀) {A₀ B : Finset (C.pi n hn).Idx} {s : (C.pi n hn).Idx → ℂ} (hs : CubeSystem.IsCubeParameters κ A₀ B s) (hA₀ : A₀ ⊆ B)
    {W W₀ : Finset (Site C.size)} (hW₀ : WalkFamilies.IsWalkSupport D.toSeqDom n w E.RW E.ΩD {x | x.cast D.size_eq_N0.symm ∈ W₀}) (hBW : (C.pi n hn).unionSites (Cubes.enlargeIter 1 B) ∩ W₀ ⊆ W)
    {q : PairOn N W} {U : SupportField G W} {A' : Form1 N C.size} {F : SecondEntryForms N C.size} (h : D.IsRegularArgument hG n βd t α γ₀ ((C.pi n hn).unionSites B) q U A' F)
    {V : Config N C.size} (hV : EqOnBondsIn W V q.toConfig) :
    (D.reblock w hw).IsCubeFieldDefined E A₀ s (q.frameOver (C.spacing 0) F ((C.pi n hn).unionSites B) V) B := by
  have hdvd : (C.grid (e + n) (CubeSystem.le_of_le_k hn heM)).side ∣ (C.pi n hn).side := pow_dvd_pow C.L (Nat.add_le_add_right heM n)
  have hZW : (C.grid (e + n) (CubeSystem.le_of_le_k hn heM)).enlargeSites 1 ((C.pi n hn).unionSites B) ⊆ (C.pi n hn).unionSites (Cubes.enlargeIter 1 B) := by
    rw [← CubeGrid.enlargeSites_unionSites]
    exact CubeGrid.enlargeSites_subset_of_dvd hdvd le_rfl _
  exact hK.isCubeFieldDefined_frameOver_of_subset heM hE.isWalkFor.Ω_succ (fun _ ↦ subset_rfl) hE hs hA₀ hW₀ ((inter_subset_inter_right hZW).trans hBW) h hV

/-- **A pair on `Y ∩ (W ∪ 𝒵)`, continued by its gauge field, satisfies the hypotheses of `lem:boundary-field-first`** (Core, `def:label`): the form is continued by `0`. Next to the boundary of `W ∪ 𝒵` the sites are in the layer
`0`, so that the differences of the form continued there have twice the bound of the form. -/
theorem DomainSeq.IsRegularArgument.isArgumentOver_of_support {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P 𝒳} {hL : 28 ≤ C.L} {eMc : ℕ}
    (heMc : eMc + 2 ≤ C.eM) (hn : n ≠ 0) {Y₃ Y : Finset (C.pi n ℓ.ord_le).Idx} (hY : (C.pi n ℓ.ord_le).enlargeSites 1 ((C.pi n ℓ.ord_le).unionSites Y₃) ⊆ (C.pi n ℓ.ord_le).unionSites Y)
    {βd t α γ₀ : ℝ} (hα : 0 ≤ α) {T : Finset (Site C.size)} (hT : T = (C.pi n ℓ.ord_le).unionSites Y ∩ (ℓ.support ∪ ℓ.treatedRegion 𝒳)) {q : PairOn N T} {U₀ : GField G C.size} {A' : Form1 N C.size} {F : SecondEntryForms N C.size}
    (h : (h𝒳.chainNewSeq hL).IsRegularArgument hG n βd t α γ₀ univ q (SupportField.restrict T U₀) A' F) (X : Finset (Site C.size)) {V : Config N C.size} (hV : EqOnBondsIn T V q.toConfig)
    (hVU : ∀ b ∈ bondsIn ((C.pi n ℓ.ord_le).unionSites Y), b ∉ bondsIn T → V b.1 b.2 = U₀.toConfig b.1 b.2) :
    h𝒳.IsArgumentOver hL hG eMc Y₃ Y U₀ t (2 * α) (Form1.restrictOn (· ∈ T) A') (q.frameOver (C.spacing 0) F X V) := by
  have ha₀ : 0 < C.spacing 0 := C.spacing_pos 0
  have hval {μ : Fin 4} {x : Site C.size} (hb : (μ, x) ∈ bondsIn T) : Form1.restrictOn (· ∈ T) A' μ x = A' μ x := Form1.restrictOn_apply_of_mem _ (mem_bondsIn.1 hb)
  have hval₀ {μ : Fin 4} {x : Site C.size} (hb : (μ, x) ∉ bondsIn T) : Form1.restrictOn (· ∈ T) A' μ x = 0 := Form1.restrictOn_apply_of_notMem _ fun hb' ↦ hb (mem_bondsIn.2 hb')
  have hle (μ : Fin 4) (x : Site C.size) : (h𝒳.chainNewSeq hL).spacingAt x * ‖Form1.restrictOn (· ∈ T) A' μ x‖ ≤ α := by
    by_cases hb : (μ, x) ∈ bondsIn T
    · rw [hval hb]
      exact h.form_le x (mem_univ x) μ hb
    · rw [hval₀ hb, norm_zero, mul_zero]
      exact hα
  have hle₀ (μ : Fin 4) (x : Site C.size) : C.spacing 0 * ‖Form1.restrictOn (· ∈ T) A' μ x‖ ≤ α :=
    (mul_le_mul_of_nonneg_right (C.toScales.spacing_monotone (Nat.zero_le _)) (norm_nonneg _)).trans (hle μ x)
  refine
    { regular := hT ▸ h.regular
      mem_lieC := fun b _ ↦ ?_
      norm_le := fun x _ μ ↦ (hle μ x).trans (by linarith only [hα])
      norm_gradU_le := fun x hx i ↦ ?_
      gauge_eq := rfl
      config_eq := fun b hb ↦ ?_ }
  · by_cases hb : (b.1, b.2) ∈ bondsIn T
    · rw [hval hb]
      exact h.form_mem b hb
    · rw [hval₀ hb]
      exact (G.lieCSubmodule hG).zero_mem
  · by_cases hc : plaqCorners x i.1 i.2 ⊆ T
    · have hx₀ : x ∈ T := hc (by simp [plaqCorners])
      have hx₁ : x + unit C.size i.1 ∈ T := hc (by simp [plaqCorners])
      have hx₂ : x + unit C.size i.2 ∈ T := hc (by simp [plaqCorners])
      have hx₃ : x + unit C.size i.1 + unit C.size i.2 ∈ T := hc (by simp [plaqCorners])
      have hU : EqOnBondsIn T U₀.toConfig ((SupportField.restrict T U₀).extend 1).toConfig := fun b hb ↦ by
        simp [GField.toConfig, SupportField.extend_of_mem 1 _ hb, SupportField.restrict]
      have e : gradU (C.spacing 0 : ℂ) U₀.toConfig (Form1.restrictOn (· ∈ T) A') i x = Dfw (C.spacing 0 : ℂ) ((SupportField.restrict T U₀).extend 1).toConfig i.1 (A' i.2) x := by
        rw [gradU, Dfw_congr _ hU _ _ hx₀ hx₁]
        simp only [Dfw]
        rw [hval (mem_bondsIn.2 ⟨hx₁, hx₃⟩), hval (mem_bondsIn.2 ⟨hx₀, hx₂⟩)]
      rw [e]
      exact (h.grad_le x (mem_univ x) i.1 i.2 hc).trans (by linarith only [hα])
    · -- the site is in the layer `0`
      have hs : (h𝒳.chainNewSeq hL).toDomSeq.sc x = 0 := by
        by_contra hs
        refine hc fun z hz ↦ ?_
        obtain ⟨y, hy, hxy⟩ := mem_siteNbhd.1 hx
        have hd (y : Site C.size) (ν : Fin 4) : Blocks.dinf (y + unit C.size ν) y ≤ 1 := dinf_add_unit y ν
        have hzx : Blocks.dinf z x ≤ 2 := by
          have h₁ := hd x i.1
          have h₂ := hd x i.2
          have h₃ := (dinf_triangle _ (x + unit C.size i.1) x).trans (Nat.add_le_add (hd (x + unit C.size i.1) i.2) h₁)
          have h₀ : Blocks.dinf x x = 0 := dinf_self x
          simp only [plaqCorners, mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl | rfl | rfl <;> omega
        have hzY : z ∈ (C.pi n ℓ.ord_le).unionSites Y := by
          have hside := C.nine_mul_add_two_le_pi_side hL heMc ℓ.ord_le
          have h₄ := dinf_triangle z x y
          exact hY ((C.pi n ℓ.ord_le).siteNbhd_subset_enlargeSites 1 _ (mem_siteNbhd.2 ⟨y, hy, by omega⟩))
        have hxΩ : x ∈ (h𝒳.chainNewSeq hL).Ω 1 := (h𝒳.chainNewSeq hL).Ω_anti (Nat.one_le_iff_ne_zero.2 hs) ((DomainSeq.mem_toDomSeq_Ω (h𝒳.chainNewSeq hL)).1 ((h𝒳.chainNewSeq hL).toDomSeq.mem_sc x))
        have hzx' : Blocks.dinf z x ≤ C.L ^ C.eM * C.L := hzx.trans ((by omega : 2 ≤ C.L).trans (Nat.le_mul_of_pos_left _ (pow_pos C.L_pos _)))
        have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.2 hn
        rw [hT]
        refine mem_inter.2 ⟨hzY, ?_⟩
        rcases mem_union.1 (h𝒳.chainNewSeq_Ω_one_subset hL hxΩ) with h' | h'
        · exact mem_union_left _ (ℓ.mem_support_of_dinf_le hn1 h' hzx')
        · rcases h𝒳.mem_treatedRegion_or_mem_Λ_of_le h' hzx' with h'' | h''
          · exact mem_union_right _ h''
          · exact mem_union_left _ (ℓ.Ω_one_subset_support hn1 (ℓ.toDomainSeq.Ω_anti hn1 (ℓ.Λ_subset_Ω n h'')))
      have hD := U₀.isGField_toConfig.norm_mul_norm_Dfw_le (a := (C.spacing 0 : ℂ)) (Complex.ofReal_ne_zero.2 ha₀.ne') i.1 (Form1.restrictOn (· ∈ T) A' i.2) x
      rw [Complex.norm_real, Real.norm_of_nonneg ha₀.le] at hD
      rw [DomainSeq.spacingAt, hs, sq, mul_assoc]
      refine (mul_le_mul_of_nonneg_left hD ha₀.le).trans ?_
      rw [mul_add]
      linarith only [hle₀ i.2 (x + unit C.size i.1), hle₀ i.2 x]
  · change V b.1 b.2 = _
    by_cases hb' : b ∈ bondsIn T
    · rw [hV b hb', PairOn.toConfig_of_mem q hb', h.eq ⟨b, hb'⟩]
      simp only [moveC, Pi.smul_apply, hval (μ := b.1) (x := b.2) hb']
      simp [SupportField.restrict, GField.toConfig, mul_smul]
    · rw [hVU b hb hb']
      simp [moveC, hval₀ (μ := b.1) (x := b.2) hb', expU]

/-- **The field `𝐇₃` of a chain on a domain `Y` is defined, with small data** (Core, `prop:membership-operation`, its first field): `Y` and `Y₃` with `Y₃^∼ ⊆ Y` contain every component of `𝒳` which they meet, the pair `q` on `Y` has the representative `(U₀, A', F)` on the layers of the
new sequence on the part `T = Y ∩ (W ∪ 𝒵)`, where a pair of the label is given (Core, `def:label`), with the bounds `α` of the form and `γ₀` of the second entry, `U₀` is regular on `T` with the constant `t`, and the boxes in `Y` are those at `U₀` and `ε`. Then in the frame of the pair, with any configuration `V` which is that of the pair on the bonds of `Y`, the field is defined for all parameters on the cubes of `Y⁻`, and `a e^{112κ}‖𝔟‖ ≤ c₁₂`. Within the distance `7M_ca_n` of the boundary of `Y₃` the field is at most `C₃₆e^{112κ - δ₅M}M^7ε4^{-(n-m)}` (Core, `eq:boundary-field-first`), where `C₃₆` depends on the numbers of the operators and not on the block size. -/
theorem MinimiserConstants.IsFreeDataConstants.exists_domainFirstField (hc : K.IsFreeDataConstants hr hG eMc c₉ B₈) {A : ArgumentNumbers} (hA : A.Supplies hG L) :
    ∃ c > (0 : ℝ), ∃ C₃ ≥ (1 : ℝ), ∃ C₃₆ : ℝ → ℝ → ℝ, (∀ x y : ℝ, 0 ≤ x → 0 ≤ C₃₆ x y) ∧ ∀ {C : CubeSystem} {𝔫 : StageNumbers C G}, 𝔫.UsesMinimiserConstants K hr hG eMc → eMc ≤ C.eM₂ →
      ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L} {Y₃ Y : Finset (C.pi n ℓ.ord_le).Idx},
      Cubes.IsUnionOfComponents 𝒳 Y₃ → Cubes.IsUnionOfComponents 𝒳 Y → (C.pi n ℓ.ord_le).enlargeSites 1 ((C.pi n ℓ.ord_le).unionSites Y₃) ⊆ (C.pi n ℓ.ord_le).unionSites Y →
      ∀ {κ : ℝ} {E : Label.ChainFamilies h𝒳 hL 𝔫.toBoundaryParams κ} {βd Br t α γ₀ : ℝ}, A.AdmitsArguments (h𝒳.chainNewSeq hL) E.new βd t α γ₀ → t ≤ c → 0 ≤ α → 2 * α ≤ 1 → 0 ≤ E.new.C₁₉ → 2 ≤ E.new.θ / 2 * C.M →
      ∀ {ε : ℝ}, 0 < ε → (C.M : ℝ) ^ 16 * ε ≤ c → (C.M : ℝ) ^ 5 * C.R n * ε ≤ c →
      n ≠ 0 → E.new.ΩD = (h𝒳.chainNewSeq hL).toSeqDom.collarDomain → (24 + 2 * E.new.RW) * C.L ^ E.eW * C.L ≤ C.L ^ C.eM →
      ∀ {T : Finset (Site C.size)}, T = (C.pi n ℓ.ord_le).unionSites Y ∩ (ℓ.support ∪ ℓ.treatedRegion 𝒳) →
      ∀ {bd : LayerBounds} {q : PairOn N T} {U₀ : GField G C.size} {A' : Form1 N C.size} {F : SecondEntryForms N C.size},
      IsLayerPairRep C G βd Br (h𝒳.chainNewSeq hL).Ω n bd q (SupportField.restrict T U₀) A' F → (∀ i ≤ n, bd.form i ≤ α) → (∀ i ≤ n, bd.size i ≤ γ₀) →
      SupportField.restrict T U₀ ∈ regularFields (h𝒳.chainNewSeq hL) T hG t →
      ∀ {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {ρ B₆ : ℝ} {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G}, ℓ.IsBoxArgument P 𝒳 𝔫 R hr c₉ B₈ ρ B₆ C₃ ε Y U₀ A' z →
      ∀ {a : ℝ}, 1 ≤ a → a * Real.exp (112 * κ) * (6400 * B₈ * (C.M : ℝ) ^ 7 * ε) ≤ E.new.c₁₂ →
      ∀ {s₃ : (C.pi n ℓ.ord_le).Idx → ℂ}, CubeSystem.IsCubeParameters κ (ℓ.chainFieldCentre P.toOperationParams 𝒳 Y) (Cubes.shrink 1 Y) s₃ → ∀ {V : Config N C.size}, EqOnBondsIn T V q.toConfig → (∀ b ∈ bondsIn ((C.pi n ℓ.ord_le).unionSites Y), b ∉ bondsIn T → V b.1 b.2 = U₀.toConfig b.1 b.2) →
        newWalkSeq[h𝒳, hL, E.eW_le_eM].IsCubeFieldDefined E.new (ℓ.chainFieldCentre P.toOperationParams 𝒳 Y) s₃ (q.frameOver (C.spacing 0) F ((C.pi n ℓ.ord_le).unionSites (Cubes.shrink 1 Y)) V) (Cubes.shrink 1 Y) ∧
        newWalkSeq[h𝒳, hL, E.eW_le_eM].IsSmallCubeData E.new (ℓ.chainFieldCentre P.toOperationParams 𝒳 Y) s₃ (q.frameOver (C.spacing 0) F ((C.pi n ℓ.ord_le).unionSites (Cubes.shrink 1 Y)) V) a
          (h𝒳.firstFieldRows hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) z E.eW_le_eM (q.frameOver (C.spacing 0) F ((C.pi n ℓ.ord_le).unionSites (Cubes.shrink 1 Y)) V).pairConfig) ∧
        (h𝒳.firstSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₃)).DecaysNearBoundary E.new.β U₀.toConfig (h𝒳.firstField hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) z Y s₃ E.new (q.frameOver (C.spacing 0) F ((C.pi n ℓ.ord_le).unionSites (Cubes.shrink 1 Y)) V))
          ((C.pi n ℓ.ord_le).unionSites Y₃) (7 * (C.L ^ eMc * C.L ^ n)) n (C₃₆ E.new.C₁₉ E.new.θ * Real.exp (112 * κ - E.new.θ / 2 * C.M) * (C.M : ℝ) ^ 7 * ε) := by
  obtain ⟨c, hc₀, C₃, hC₃, H⟩ := hc.exists_firstField_boundary
  choose! C₃₆ hC₃₆ H using H
  refine ⟨c, hc₀, C₃, hC₃, C₃₆, hC₃₆, ?_⟩
  intro C 𝔫 h𝔫 hM₂ n ℓ P 𝒳 h𝒳 hL Y₃ Y hY₃ hY hY₃Y κ E βd Br t α γ₀ hE htc hα0 hα1 hC₁₉ hθ ε hε h16 h5 hn0 hΩD hroom T hT bd q U₀ A' F hrep hform hsize hreg R ρ B₆ z hbox a ha hc₁₂ s₃ hs V hV hVU
  obtain rfl := h𝔫.L_eq
  have heMc : eMc + 2 ≤ C.eM := (Nat.add_le_add_right hM₂ 2).trans C.eM₂_add_two_le
  have hUW : SupportField.restrict T ((SupportField.restrict T U₀).extend 1) = SupportField.restrict T U₀ := by
    funext b
    simp [SupportField.restrict, SupportField.extend_of_mem 1 _ b.2]
  -- the pair is a regular argument
  have harg (Z : Finset (Site C.size)) : (h𝒳.chainNewSeq hL).IsRegularArgument hG n βd t α γ₀ Z q (SupportField.restrict T U₀) A' F := by
    have h := hrep.isRegularArgument (hG := hG) (Z := Z) (t := t) (α := α) (γ₀ := γ₀) (subset_refl T) ℓ.ord_le
      Label.AreSmallOld.chainNewSeq_Ω_succ (by rwa [hUW]) hform hsize
    rw [hUW] at h
    exact h
  -- the walks read the pair in `W ∪ 𝒵` only
  have hW₀ : WalkFamilies.IsWalkSupport (h𝒳.chainNewSeq hL).toSeqDom n E.eW E.new.RW E.new.ΩD
      {x | x.cast (DomainSeq.size_eq_N0 (h𝒳.chainNewSeq hL)).symm ∈ ℓ.support ∪ ℓ.treatedRegion 𝒳} := by
    have h := h𝒳.isWalkSupport_chainNewSeq hL hn0 (mw := E.eW) (RW := E.new.RW) hroom
    have hset : (Site.cast (DomainSeq.size_eq_N0 (h𝒳.chainNewSeq hL)) '' (↑(ℓ.support ∪ ℓ.treatedRegion 𝒳) : Set (Site C.size))) =
        {x | x.cast (DomainSeq.size_eq_N0 (h𝒳.chainNewSeq hL)).symm ∈ ℓ.support ∪ ℓ.treatedRegion 𝒳} := Set.ext fun x ↦ Site.mem_image_cast
    rw [DomainSeq.ef_preimage_toTorus, hset] at h
    rw [hΩD]
    exact h
  have hdef : newWalkSeq[h𝒳, hL, E.eW_le_eM].IsCubeFieldDefined E.new (ℓ.chainFieldCentre P.toOperationParams 𝒳 Y) s₃ (q.frameOver (C.spacing 0) F ((C.pi n ℓ.ord_le).unionSites (Cubes.shrink 1 Y)) V) (Cubes.shrink 1 Y) :=
    hA.isCubeFieldDefined_frameOver le_rfl hE hs (h𝒳.chainFieldCentre_subset.trans (Label.labelFieldCentre_subset_shrink hY)) (W₀ := ℓ.support ∪ ℓ.treatedRegion 𝒳) hW₀
      (hT ▸ inter_subset_inter_right (CubeGrid.unionSites_mono (Cubes.enlargeIter_shrink_subset 1 _))) (harg ((C.pi n ℓ.ord_le).unionSites (Cubes.shrink 1 Y))) hV
  refine ⟨hdef, ?_⟩
  have hover := (harg univ).isArgumentOver_of_support (hL := hL) heMc hn0 hY₃Y hα0 hT ((C.pi n ℓ.ord_le).unionSites (Cubes.shrink 1 Y)) hV hVU
  -- the form at the boxes is that of the pair
  have hbox' : ℓ.IsBoxArgument P 𝒳 𝔫 R hr c₉ B₈ ρ B₆ C₃ ε Y U₀ (Form1.restrictOn (· ∈ T) A') z := hbox.of_form (fun _ _ h ↦ h) fun X hX hXY b hb ↦ by
    have hsub : (C.pi n ℓ.ord_le).unionSites X ⊆ T := by
      rw [hT]
      exact subset_inter (CubeGrid.unionSites_mono hXY) fun x hx ↦ mem_union_right _ (Label.mem_treatedRegion.2 ⟨X, hX, hx⟩)
    have hb' := mem_bondsIn.1 (bondsIn_mono hsub hb)
    rw [show Form1.restrictOn (· ∈ T) A' b.1 b.2 = A' b.1 b.2 from Form1.restrictOn_apply_of_mem _ hb']
    exact hbox.norm_le X hX hXY b hb
  have hfin := H E.new.C₁₉ E.new.θ hC₁₉ C 𝔫 h𝔫 hM₂ n ℓ P 𝒳 h𝒳 hL Y₃ Y hY₃ hY hY₃Y _ _ κ E.new rfl rfl (hE.β_le.trans hE.βd_lt_one.le) hθ ε hε h16 h5 U₀ t (2 * α) (Form1.restrictOn (· ∈ T) A') _ hover hE.t_nonneg htc hα1 _
    hdef R ρ B₆ z hbox' 7 (by norm_num) (fun h ↦ absurd h (by norm_num)) a ha hc₁₂
  -- the setting of the link has the domains of the sequence of the walks
  refine ⟨hfin.1, ?_⟩
  exact (hfin.2 _ _ _ (LocalisedSetting.mk (D := newWalkSeq[h𝒳, hL, E.eW_le_eM]) (D' := (h𝒳.firstSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₃)).D') (Y := (h𝒳.firstSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₃)).Y)
    (X := (h𝒳.firstSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₃)).X) (Ω_subset := (h𝒳.firstSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₃)).Ω_subset) (unitCube_subset := (h𝒳.firstSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₃)).unitCube_subset)) rfl).1

end CoreLean.WilsonLoop

end
