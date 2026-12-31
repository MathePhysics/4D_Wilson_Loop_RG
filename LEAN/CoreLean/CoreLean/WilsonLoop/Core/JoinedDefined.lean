module

public import CoreLean.WilsonLoop.Core.JoinedStepFamily
public import CoreLean.WilsonLoop.Core.JoinedTransport

@[expose] public section

/-!
# The new `𝐑`-terms are defined at the joined pairs

Core (`BALABAN_CORE.tex`), `prop:chain-membership`(ii), with `thm:step-density`(iii): the domains of the family `𝐑^{(n+1)}` which a step creates contain the pairs of
`𝔈_{n+1}(X; θρ)` on interior domains which are joined to real pairs, with their transports along the isometries of the grids. This is the property of the old terms
which the step uses, `RTermFamily.IsDefinedOnJoined`, at the next scale.

* `JoinedToReal.large`: the pairs of `𝔈_j(X; θρ)` are pairs of `𝔈_j(X; ρ)`.
* `RTermFamily.orbitMem_castGrid`: the orbit condition for a family on a lattice of the same size, written differently.
* `FluctStepRead.isDefinedOnJoined_created`: the new terms.
-/

open Set
open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Lattices Blocks SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages RetainedGauge RetainedUnit
  RetainedVariational RetainedSmallField GaugeGroup GaugeGroup.LieSpace WalkFamilies Cubes CubeGrid DomainSeq
open WalkFamilies.ActStep GridMaps

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

/-- **The pairs of `𝔈_j(X; θρ)` are pairs of `𝔈_j(X; ρ)`**, with the same family; for the pairs of `𝔈_j(X; ρ)` there is nothing to prove. -/
theorem JoinedToReal.large {S : SeqDom} {hG : G.LieInput} {Q : PairSetting hG S} {ρ : StepRadii} (hρ : ρ.IsValid N S.L) {𝓡 : Set (Root S N)}
    {s : PairSize} {p : PairData S N × BaseForms N S} (hsep : p.1.IsSeparated) (h : JoinedToReal G (formedSet Q ρ 𝓡 s) p) : JoinedToReal G (formedSet Q ρ 𝓡 .large) p := by
  cases s with
  | large => exact h
  | strict =>
    refine h.restrict (j := p.1.j) (Ω := p.1.Ω) (X := p.1.X) subset_rfl fun p' hp' e1 e2 e3 _ => ?_
    obtain ⟨⟨r, tw, R, hF, hB⟩, hE⟩ := hp'
    have e : p'.1.restrict p.1.j p.1.Ω p.1.X = p'.1 := by rw [← e1, ← e2, ← e3]; rfl
    have h0 : p'.1.Ω 0 = Set.univ := e2 ▸ hsep.zero
    have hanti : ∀ i < p'.1.j, p'.1.Ω (i + 1) ⊆ p'.1.Ω i := by rw [e1, e2]; exact hsep.anti
    have hm : ∀ i ≤ p'.1.j, ρ.factor .strict p'.1.j i ≤ ρ.factor .large p'.1.j i := fun i _ => hρ.le_large .strict p'.1.j i
    have hCJ : 0 ≤ ρ.CJ := by linarith only [hρ.one_le_CJ]
    obtain ⟨K, ψ, q, hq⟩ := hF.base
    rw [e]
    exact ⟨⟨r, tw, R, ⟨hF.formed, hF.explicit.mono hρ (.inr rfl) h0 hanti, K, ψ, q, hq.mono Q.βd_pos.le h0 hanti hm hρ.ρ₀_nonneg hρ.ρ₁_nonneg hCJ⟩, hB.large Q.βd_pos.le hρ h0 hanti⟩,
      hE.mono Q.βd_pos.le h0 hanti hm hρ.ρ₀_nonneg hρ.ρ₁_nonneg hCJ⟩

/-- **A family which is defined at the joined pairs of `𝔈_j(X; ρ)` is defined at those of `𝔈_j(X; θρ)`.** -/
theorem RTermFamily.IsDefinedOnJoined.of_large {S : SeqDom} {hG : G.LieInput} {j : ℕ} {hj : j ≤ S.k} {R : RTermFamily N (stepGrid S hj)} {r : CubeGrid (SequenceAverages.N0 S)}
    {Q : PairSetting hG S} {ρ : StepRadii} {𝓡 : Set (Root S N)} (hρ : ρ.IsValid N S.L) (h : R.IsDefinedOnJoined (hj := hj) r Q ρ 𝓡 .large) (s : PairSize) :
    R.IsDefinedOnJoined (hj := hj) r Q ρ 𝓡 s :=
  fun X hX P F hP hi hs hPj hPX => h X hX P F (hP.large hρ hs) hi hs hPj hPX

omit [NeZero N] in
/-- The width of a transported family. -/
theorem RTermFamily.castGrid_width {n n' : ℕ} [NeZero n] [NeZero n'] {π : CubeGrid n} (R : RTermFamily N π) (e : n = n') (π' : CubeGrid n') (hs : π'.side = π.side) :
    (R.castGrid e π' hs).width = R.width := by
  subst e
  obtain rfl := CubeGrid.eq_of_side hs
  rfl

omit [NeZero N] in
/-- **The orbit condition for a transported family**, read at the pair on the first lattice. -/
theorem RTermFamily.orbitMem_castGrid {S : SeqDom} {n : ℕ} [NeZero n] {π r : CubeGrid n} (R : RTermFamily N π) (e : n = SequenceAverages.N0 S)
    (π' : CubeGrid (SequenceAverages.N0 S)) (hs : π'.side = π.side) {r' : CubeGrid (SequenceAverages.N0 S)} (hr : r'.side = r.side) {X : Finset π.Idx}
    {X' : Finset π'.Idx} (hX : HEq X X') (q : Config N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S))
    (H : ∀ h ∈ π.gridSymms r, h.shift = 0 ∨ FitsHalfTorus (R.sites X) → ∀ (Y : Finset π.Idx) (_ : Y = X.image h.site)
      (e' : R.sites Y = (R.sites X).image (π.liftSymm h).site),
        (pairRestrict (R.sites X) (fun μ x => q.1 μ (x.cast e), fun μ x => q.2 μ (x.cast e))).transport (π.liftSymm h) e' ∈ R.domain Y) :
    (R.castGrid e π' hs).OrbitMem r' X' q := by
  subst e
  obtain rfl := CubeGrid.eq_of_side hs
  obtain rfl := CubeGrid.eq_of_side hr
  obtain rfl := eq_of_heq hX
  exact H

variable {C : CubeSystem} {R : ℕ} [NeZero R]

variable [CompactSpace G.carrier] {hG : G.LieInput} {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L}
  {D : DomainSeq C.toScales C.eM C.eM_le_mT R} {r : ℝ} {hr : G.IsLogRadius r} {eM₁ R₂ : ℕ} {heM₁ : eM₁ ≤ C.mT + C.k} {W : D.Support eM₁ heM₁ R₂}
  {ν : SettingNumbers} {κ mm a₀v a₁v B₃ εBF cloc ε₁ : ℝ} {V : Data G C.toScales} {n : ℕ} {ΩD : Set (Tor (ellT C.L C.mT))}
  {hst : W.IsStepSupport hr hG a₀v a₁v B₃ εBF cloc V ε₁ n ν.mc ν.mw ν.RW ΩD} {hL : C.L = R₀.L} {Q : PairSetting hG D.toSeqDom} {hQ : Q.HasNumbers P₀ ν κ}
  {OD : OldTermData D.toSeqDom n} {hNt : IsLeast {m : ℕ | ((C.L : ℝ) ^ m)⁻¹ ≤ mm} OD.Nt} {ρ : RefNumbers} {α₀ α₁ E₀ : ℝ} {𝔫 : FluctNums}
  {𝒞 : StepCouplings ρ (hst.toStepGeometry hL Q hQ OD hNt) α₀ α₁ E₀} (X : FluctStep 𝔫 (hst.toStepGeometry hL Q hQ OD hNt) 𝒞)
  (𝒱 : LAPots 𝔫 hG R₀ P₀ ν κ mm a₀v a₁v B₃ εBF cloc C.k n C.eM ρ α₀ α₁ E₀) (hk : n + 1 ≤ C.k)

namespace FluctStepRead

variable {X hk} {Λ ts : ℝ} {ϱ : Fin (n + 1) → ℝ}
  {P : OldRTerms hG (hst.toStepGeometry hL Q hQ OD hNt).S (hst.toStepGeometry hL Q hQ OD hNt).step.lt_k.le (hst.toStepGeometry hL Q hQ OD hNt).Q.βd κ Λ ϱ}
  {rg : Fin (n + 1) → CubeGrid (SequenceAverages.N0 D.toSeqDom)} {Br : ℝ} {hBr : 1 ≤ Br} {a₀ a₁ : ℝ} {F : WalkNums} {γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇ : ℝ}
  {O : StepObjs hG 𝔫.rM F (hst.toStepGeometry hL Q hQ OD hNt).step.lt_k X.hmw X.hC (hst.toStepGeometry hL Q hQ OD hNt).ΩD
    (hst.toStepGeometry hL Q hQ OD hNt).Q (hst.toStepGeometry hL Q hQ OD hNt).D.U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇} {I : X.CreatedInput O}
  {Bd : ℝ} {hBd : 1 ≤ Bd} {c₀ c₁ : ℝ}

/-- **The new terms are defined at the joined pairs of `𝔈_{n+1}(X; ρ)`** (`prop:chain-membership`(ii)). -/
theorem isDefinedOnJoined_created {ρ₁ : CubeGrid C.size} {ρ₂ : CubeGrid (SequenceAverages.N0 D.toSeqDom)} (hρ : ρ₂.side = ρ₁.side)
    {𝔘 : (Z : Finset (C.pi (n + 1) hk).Idx) → Set (PairOn N (termSites (C.pi (n + 1) hk) 0 Z))} {ϱ' κ' : ℝ}
    (hB : (RTermFamily.ofRead ρ₁ G 0 (createdDat X hk I hBd c₀ c₁) (createdVal X 𝒱 hk I)).IsBounded G 𝔘 ρ₁ ϱ' κ')
    -- the transports, `HasFamily.transport`
    (htr : ∀ {Z : Finset (C.pi (n + 1) hk).Idx} {q : PairOn N (termSites (C.pi (n + 1) hk) 0 Z)}, HasFamily X hk P rg ts hBr a₀ a₁ Z q →
      ∀ {h : LatticeSymm (C.pi (n + 1) hk).num}, h ∈ (C.pi (n + 1) hk).gridSymms ρ₁ → h.shift = 0 ∨ FitsHalfTorus (termSites (C.pi (n + 1) hk) 0 Z) →
      ∀ {Y : Finset (C.pi (n + 1) hk).Idx} (_ : Y = Z.image h.site)
        (e : termSites (C.pi (n + 1) hk) 0 Y = (termSites (C.pi (n + 1) hk) 0 Z).image ((C.pi (n + 1) hk).liftSymm h).site),
        HasFamily X hk P rg ts hBr a₀ a₁ Y (q.transport ((C.pi (n + 1) hk).liftSymm h) e))
    -- the pairs of the families lie in the domain, `PairFam.IsFormed.movesOver`, `exists_localDom`
    (hmem : ∀ (Z : Finset (scaleGrid D.toSeqDom (n + 1)).Idx) (f : X.PairFam Z), f.IsFormed P rg ts hBr a₀ a₁ →
      ∀ w : Site (SequenceAverages.N0 D.toSeqDom) → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, w x ∈ G.carrier) →
        gaugePair D.toSeqDom w (f.q Complex.I) ∈ FluctStep.localDom I hBd c₀ c₁ Z)
    {ρs : StepRadii} (hρs : ρs.IsValid N D.toSeqDom.L) {𝓡 : Set (Root D.toSeqDom N)}
    -- the families of the joined pairs, `exists_joined_family`
    (hfam : ∀ (Z : Finset (scaleGrid D.toSeqDom (n + 1)).Idx) (p : PairData D.toSeqDom N × BaseForms N D.toSeqDom), JoinedToReal G (formedSet Q ρs 𝓡 .large) p →
      p.1.IsInterior → p.1.IsSeparated → p.1.j = n + 1 → p.1.X = X.gs Z →
        ∃ f : X.PairFam Z, f.IsFormed P rg ts hBr a₀ a₁ ∧ f.q Complex.I = innerPair (restrictPair D.toSeqDom (X.gs Z) p.1.Ub p.1.J)) :
    ((RTermFamily.ofRead ρ₁ G 0 (createdDat X hk I hBd c₀ c₁) (createdVal X 𝒱 hk I)).castGrid D.size_eq_N0 (stepGrid D.toSeqDom hk) rfl).IsDefinedOnJoined ρ₂ Q ρs 𝓡 .large := by
  intro Z hZ P' F' hJ hint hsep hj hX
  have hX' : P'.X = X.gs Z := hX.trans (congrArg (fun w => gset D.toSeqDom (n + 1) (enlargeIter w Z))
    ((RTermFamily.ofRead ρ₁ G 0 (createdDat X hk I hBd c₀ c₁) (createdVal X 𝒱 hk I)).castGrid_width D.size_eq_N0 (stepGrid D.toSeqDom hk) rfl))
  obtain ⟨f, hf, hfq⟩ := hfam Z (P', F') (hJ.large hρs hsep) hint hsep hj hX'
  refine RTermFamily.orbitMem_castGrid (r := ρ₁) (RTermFamily.ofRead ρ₁ G 0 (createdDat X hk I hBd c₀ c₁) (createdVal X 𝒱 hk I)) D.size_eq_N0 (stepGrid D.toSeqDom hk) rfl hρ
    (X := Z) HEq.rfl _ fun h hh hc Y hY e => ?_
  have hs : ∀ μ, ((C.pi (n + 1) hk).liftSymm h).sign μ = true := (CubeGrid.mem_gridSymms.1 hh).1
  have hYd : Y ∈ Cubes.domains (C.pi (n + 1) hk).num := Cubes.mem_domains.2 (hY ▸ (h.cubeMap.isConn_image (Finset.subset_univ Z)).2 hZ)
  -- the member of the family on the lattice of the density
  obtain ⟨q₀, hq₀⟩ : ∃ q₀ : PairOn N (termSites (C.pi (n + 1) hk) 0 Z), q₀ = (pairOnEquiv (fineSet_gset_cast D hk Z)).symm (f.q Complex.I) := ⟨_, rfl⟩
  have h0 : HasFamily X hk P rg ts hBr a₀ a₁ Z q₀ := ⟨f, hf, by
    rw [hq₀]; exact ((pairOnEquiv (fineSet_gset_cast D hk Z)).apply_symm_apply _).symm⟩
  have he : q₀.EqInner (pairRestrict (termSites (C.pi (n + 1) hk) 0 Z) (fun μ x => P'.Ub μ (x.cast D.size_eq_N0), fun μ x => P'.J μ (x.cast D.size_eq_N0))) := by
    rw [hq₀, hfq]
    exact ⟨rfl, fun b hb => ite_eq_left (isInteriorBond_fineSet_cast (fineSet_gset_cast D hk Z) hb)⟩
  exact (hB.interior_local Y hYd _ _ (he.transport (hY := e) hs)).1.1 (HasFamily.mem_coreDomain htr hmem (htr h0 hh hc hY e))

end FluctStepRead

end WilsonLoop

end CoreLean

end
