module

public import CoreLean.WilsonLoop.Core.CreatedFamily
public import CoreLean.WilsonLoop.Core.JoinedFamily

@[expose] public section

/-!
# The domain of the new `𝐑`-terms contains the joined pairs and their transports

Core (`BALABAN_CORE.tex`), `prop:chain-membership`(ii), `thm:step-density`(iii): a pair of the step which is a member of a family as in `PairFam.IsFormed` lies in
the domain `coreDomain` of the family `𝐑^{(n+1)}` of the density, that is, all its transforms by gauge transformations with values in `G` and all its transports
along the isometries of the grids are pairs at which the new term is formed. The transports of the pair are defined in the sense of `RTermFamily.OrbitMem`, so
that the property is available in the next step.

* `HasFamily`: the pair is the member `z = i` of such a family; `HasFamily.transport`: the transports have this property.
* `HasFamily.mem_coreDomain`: the pair lies in the domain of the new terms.
-/

open Set
open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Lattices Blocks SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages RetainedGauge RetainedUnit
  RetainedVariational RetainedSmallField GaugeGroup GaugeGroup.LieSpace WalkFamilies Cubes CubeGrid DomainSeq
open WalkFamilies.ActStep GridMaps

variable {C : CubeSystem} {R : ℕ} [NeZero R]

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {hG : G.LieInput} {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L}
  {D : DomainSeq C.toScales C.eM C.eM_le_mT R} {r : ℝ} {hr : G.IsLogRadius r} {eM₁ R₂ : ℕ} {heM₁ : eM₁ ≤ C.mT + C.k} {W : D.Support eM₁ heM₁ R₂}
  {ν : SettingNumbers} {κ mm a₀v a₁v B₃ εBF cloc ε₁ : ℝ} {V : Data G C.toScales} {n : ℕ} {ΩD : Set (Tor (ellT C.L C.mT))}
  {hst : W.IsStepSupport hr hG a₀v a₁v B₃ εBF cloc V ε₁ n ν.mc ν.mw ν.RW ΩD} {hL : C.L = R₀.L} {Q : PairSetting hG D.toSeqDom} {hQ : Q.HasNumbers P₀ ν κ}
  {OD : OldTermData D.toSeqDom n} {hNt : IsLeast {m : ℕ | ((C.L : ℝ) ^ m)⁻¹ ≤ mm} OD.Nt} {ρ : RefNumbers} {α₀ α₁ E₀ : ℝ} {𝔫 : FluctNums}
  {𝒞 : StepCouplings ρ (hst.toStepGeometry hL Q hQ OD hNt) α₀ α₁ E₀} (X : FluctStep 𝔫 (hst.toStepGeometry hL Q hQ OD hNt) 𝒞)
  (𝒱 : LAPots 𝔫 hG R₀ P₀ ν κ mm a₀v a₁v B₃ εBF cloc C.k n C.eM ρ α₀ α₁ E₀) (hk : n + 1 ≤ C.k)

namespace FluctStepRead

variable {Λ ts : ℝ} {ϱ : Fin (n + 1) → ℝ}

/-- **The pair is the member `z = i` of a family of pairs** with one gauge field, joined to real pairs, whose moved pairs and their transports lie in the domains
of the old terms. -/
def HasFamily (P : OldRTerms hG (hst.toStepGeometry hL Q hQ OD hNt).S (hst.toStepGeometry hL Q hQ OD hNt).step.lt_k.le (hst.toStepGeometry hL Q hQ OD hNt).Q.βd κ Λ ϱ)
    (rg : Fin (n + 1) → CubeGrid (SequenceAverages.N0 D.toSeqDom)) (ts : ℝ) {Br : ℝ} (hBr : 1 ≤ Br) (a₀ a₁ : ℝ) (Z : Finset (C.pi (n + 1) hk).Idx)
    (q : PairOn N (termSites (C.pi (n + 1) hk) 0 Z)) : Prop :=
  ∃ f : X.PairFam Z, f.IsFormed P rg ts hBr a₀ a₁ ∧ f.q Complex.I = readPair X hk Z q

variable {X hk}
  {P : OldRTerms hG (hst.toStepGeometry hL Q hQ OD hNt).S (hst.toStepGeometry hL Q hQ OD hNt).step.lt_k.le (hst.toStepGeometry hL Q hQ OD hNt).Q.βd κ Λ ϱ}
  {rg : Fin (n + 1) → CubeGrid (SequenceAverages.N0 D.toSeqDom)} {Br : ℝ} {hBr : 1 ≤ Br} {a₀ a₁ : ℝ}
  {F : WalkNums} {γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇ : ℝ}

/-- **The transports of a member of a family are members of families.** -/
theorem HasFamily.transport (hsub : ∀ c, c ∈ X.ΛF) (hR : X.Radii Br a₀ a₁) {hGc : IsClosed G.mats} {hP₀ : P₀.Good}
    (H : StepMap.GridNums X F γ C₁₉ hGc hP₀) (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ))
    (hh : 1 ≤ hS R₀) (hPG : GridGood G hG hGc hconn (hS R₀) hh P₀)
    (hT : ∀ i ∈ P.T, ∀ Y, Cubes.IsConn Y → (⟨i.1, Y⟩ : FinerIdx (hst.toStepGeometry hL Q hQ OD hNt).step.lt_k.le) ∈ P.T)
    {ρ₁ : CubeGrid C.size} (hside : ∀ j, (rg j).side ∣ ρ₁.side)
    (hsymm : ∀ ρ' : CubeGrid (SequenceAverages.N0 D.toSeqDom), ρ'.side = ρ₁.side → X.ArgsSymmetric 𝒱 ρ')
    -- the maps of the step, `exists_symmStepMap`
    (hmap : ∀ ρ' : CubeGrid (SequenceAverages.N0 D.toSeqDom), ρ'.side = ρ₁.side → ∀ {h : LatticeSymm (stepGrid D.toSeqDom hk).num}, h ∈ (stepGrid D.toSeqDom hk).gridSymms ρ' → ∀ {Z : Finset (scaleGrid D.toSeqDom (n + 1)).Idx}, Z ⊆ X.ΛF →
      h.perm = 1 ∧ FitsHalfTorus ((stepGrid D.toSeqDom hk).unionSites Z) ∨ h.shift = 0 ∧ h.perm ≠ 1 →
      ∃ (m : StepMap X X 𝒱 Z) (g : LatSym D.toSeqDom), m.τ.σ = h.perm ∧ (∀ x, m.τ.map x = ((stepGrid D.toSeqDom hk).liftSymm h).site x) ∧
        g.σ = h.perm ∧ ∀ x, g.e x = ((stepGrid D.toSeqDom hk).liftSymm h).site x)
    {Z : Finset (C.pi (n + 1) hk).Idx} {q : PairOn N (termSites (C.pi (n + 1) hk) 0 Z)} (hq : HasFamily X hk P rg ts hBr a₀ a₁ Z q)
    {h : LatticeSymm (C.pi (n + 1) hk).num} (hh' : h ∈ (C.pi (n + 1) hk).gridSymms ρ₁)
    (hc : h.shift = 0 ∨ FitsHalfTorus (termSites (C.pi (n + 1) hk) 0 Z)) {Y : Finset (C.pi (n + 1) hk).Idx} (hY : Y = Z.image h.site)
    (e : termSites (C.pi (n + 1) hk) 0 Y = (termSites (C.pi (n + 1) hk) 0 Z).image ((C.pi (n + 1) hk).liftSymm h).site) :
    HasFamily X hk P rg ts hBr a₀ a₁ Y (q.transport ((C.pi (n + 1) hk).liftSymm h) e) := by
  obtain ⟨ρ₂, hρ⟩ := CubeGrid.exists_cast D.size_eq_N0 ρ₁
  -- the translations and the permutations
  have hgen : ∀ {Z : Finset (C.pi (n + 1) hk).Idx} {q : PairOn N (termSites (C.pi (n + 1) hk) 0 Z)}, HasFamily X hk P rg ts hBr a₀ a₁ Z q →
      ∀ {h : LatticeSymm (C.pi (n + 1) hk).num}, h ∈ (C.pi (n + 1) hk).gridSymms ρ₁ →
      h.perm = 1 ∧ FitsHalfTorus (termSites (C.pi (n + 1) hk) 0 Z) ∨ h.shift = 0 → ∀ {Y : Finset (C.pi (n + 1) hk).Idx} (_ : Y = Z.image h.site)
        (e : termSites (C.pi (n + 1) hk) 0 Y = (termSites (C.pi (n + 1) hk) 0 Z).image ((C.pi (n + 1) hk).liftSymm h).site),
        HasFamily X hk P rg ts hBr a₀ a₁ Y (q.transport ((C.pi (n + 1) hk).liftSymm h) e) := by
    intro Z q hq h hh' hc Y hY e
    have hs := (CubeGrid.mem_gridSymms.1 hh').1
    by_cases h1 : h = 1
    · subst h1
      obtain rfl : Y = Z := hY.trans (by rw [show (1 : LatticeSymm (C.pi (n + 1) hk).num).site = id from funext LatticeSymm.one_site, Finset.image_id])
      rw [PairOn.transport_eq_self (C.pi (n + 1) hk).liftSymm_one e q]
      exact hq
    obtain ⟨c1, c2, c3⟩ := CubeGrid.cast_symms D.size_eq_N0 (π := C.pi (n + 1) hk) (π' := stepGrid D.toSeqDom hk) (ρ := ρ₁) (ρ' := ρ₂) rfl hρ
      (h := h) (h' := h) HEq.rfl
    obtain ⟨m, g, hσ, hτ, hσ', hτ'⟩ := hmap ρ₂ hρ (c1 hh') (Z := Z) (fun c _ => hsub c) (hc.imp (fun hf => ⟨hf.1, c3 Z Z HEq.rfl hf.2⟩) fun h0 =>
      ⟨h0, fun hp => h1 (LatticeSymm.ext hp (funext hs) h0)⟩)
    obtain rfl : Y = m.im Z := hY.trans (Finset.image_congr fun c hc' => (cubeφ_eq_site m.τ hk le_rfl hk hτ
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, (refSite_mem_gfine D.toSeqDom hk Z c).2 hc'⟩)).symm)
    obtain ⟨f, hf, hfq⟩ := hq
    refine ⟨f.push m (Finset.Subset.refl Z), hf.push m (Finset.Subset.refl Z) g (hσ.trans hσ'.symm) (fun x => (hτ x).trans (hτ' x).symm) hR H hconn hh hPG hT
      (fun j => (hside j).trans (dvd_of_eq hρ.symm)) (c1 hh') (hsymm ρ₂ hρ) hσ' hτ' (hc.symm.imp_right fun hf => c3 Z Z HEq.rfl hf.2), ?_⟩
    rw [readPair_transport X 𝒱 hk m hs hσ (fun x => (hτ _).trans (c2 x)) e q, ← hfq]
    rfl
  rcases hc with h0 | hf
  · exact hgen hq hh' (.inr h0) hY e
  -- the composition of a permutation and a translation
  obtain ⟨p, hp⟩ : ∃ p : LatticeSymm (C.pi (n + 1) hk).num, p = ⟨h.perm, h.sign, 0⟩ := ⟨_, rfl⟩
  have hp0 : p.shift = 0 := by rw [hp]
  have hps : ∀ μ, p.sign μ = true := fun μ => by rw [hp]; exact hh'.1 μ
  have hpm : p ∈ (C.pi (n + 1) hk).gridSymms ρ₁ := CubeGrid.mem_gridSymms.2 ⟨hps, by
    rw [hp0]
    exact ⟨0, (funext fun _ => blockCtr_zero : ρ₁.centre 0 = 0).trans (funext fun _ => blockCtr_zero : (C.pi (n + 1) hk).centre 0 = 0).symm⟩⟩
  have htm : LatticeSymm.translation h.shift ∈ (C.pi (n + 1) hk).gridSymms ρ₁ :=
    CubeGrid.mem_gridSymms.2 ⟨fun _ => rfl, (CubeGrid.mem_gridSymms.1 hh').2⟩
  have eh : h = LatticeSymm.translation h.shift * p := by
    refine LatticeSymm.ext ?_ (funext fun μ => ?_) ?_
    · rw [hp]; rfl
    · rw [LatticeSymm.sign_mul, hps, hh'.1]; rfl
    · rw [LatticeSymm.shift_mul, hp0, LatticeSymm.site_zero]; rfl
  have eW := termSites_image (π := C.pi (n + 1) hk) 0 p Z
  have hY' : Y = (Z.image p.site).image (LatticeSymm.translation h.shift).site := by
    rw [hY, Finset.image_image]
    refine Finset.image_congr fun x _ => ?_
    conv_lhs => rw [eh]
    exact LatticeSymm.mul_site _ _ x
  have e' : termSites (C.pi (n + 1) hk) 0 Y = (termSites (C.pi (n + 1) hk) 0 (Z.image p.site)).image
      ((C.pi (n + 1) hk).liftSymm (LatticeSymm.translation h.shift)).site := by
    conv_lhs => rw [hY']
    exact termSites_image 0 _ _
  have hf' : FitsHalfTorus (termSites (C.pi (n + 1) hk) 0 (Z.image p.site)) := by
    rw [eW]
    exact hf.image_site hps
  have eq := PairOn.transport_transport (h := (C.pi (n + 1) hk).liftSymm (LatticeSymm.translation h.shift)) (k := (C.pi (n + 1) hk).liftSymm p)
    (l := (C.pi (n + 1) hk).liftSymm h) ((congrArg (C.pi (n + 1) hk).liftSymm eh).trans ((C.pi (n + 1) hk).liftSymm_mul _ _)) (fun _ => rfl) hps eW e' e q
  rw [← eq]
  exact hgen (hgen hq hpm (.inr hp0) rfl eW) htm (.inl ⟨rfl, hf'⟩) hY' e'

variable {O : StepObjs hG 𝔫.rM F (hst.toStepGeometry hL Q hQ OD hNt).step.lt_k X.hmw X.hC (hst.toStepGeometry hL Q hQ OD hNt).ΩD
    (hst.toStepGeometry hL Q hQ OD hNt).Q (hst.toStepGeometry hL Q hQ OD hNt).D.U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇} {I : X.CreatedInput O}
  {Bd : ℝ} {hBd : 1 ≤ Bd} {c₀ c₁ : ℝ}

/-- **The members of the families lie in the domain of the new terms**, with all their transports: the pairs of the constructions of the next step
(`prop:chain-membership`(ii)). -/
theorem HasFamily.mem_coreDomain {ρ₁ : CubeGrid C.size}
    (htr : ∀ {Z : Finset (C.pi (n + 1) hk).Idx} {q : PairOn N (termSites (C.pi (n + 1) hk) 0 Z)}, HasFamily X hk P rg ts hBr a₀ a₁ Z q →
      ∀ {h : LatticeSymm (C.pi (n + 1) hk).num}, h ∈ (C.pi (n + 1) hk).gridSymms ρ₁ → h.shift = 0 ∨ FitsHalfTorus (termSites (C.pi (n + 1) hk) 0 Z) →
      ∀ {Y : Finset (C.pi (n + 1) hk).Idx} (_ : Y = Z.image h.site)
        (e : termSites (C.pi (n + 1) hk) 0 Y = (termSites (C.pi (n + 1) hk) 0 Z).image ((C.pi (n + 1) hk).liftSymm h).site),
        HasFamily X hk P rg ts hBr a₀ a₁ Y (q.transport ((C.pi (n + 1) hk).liftSymm h) e))
    -- the pairs of the families lie in the domain, `PairFam.IsFormed.movesOver`, `exists_localDom`
    (hmem : ∀ (Z : Finset (scaleGrid D.toSeqDom (n + 1)).Idx) (f : X.PairFam Z), f.IsFormed P rg ts hBr a₀ a₁ →
      ∀ w : Site (SequenceAverages.N0 D.toSeqDom) → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, w x ∈ G.carrier) →
        gaugePair D.toSeqDom w (f.q Complex.I) ∈ FluctStep.localDom I hBd c₀ c₁ Z)
    {Z : Finset (C.pi (n + 1) hk).Idx} {q : PairOn N (termSites (C.pi (n + 1) hk) 0 Z)} (hq : HasFamily X hk P rg ts hBr a₀ a₁ Z q) :
    q ∈ RTermFamily.coreDomain ρ₁ G 0 (createdDat X hk I hBd c₀ c₁) Z := by
  have key : ∀ {Z : Finset (C.pi (n + 1) hk).Idx} {q : PairOn N (termSites (C.pi (n + 1) hk) 0 Z)}, HasFamily X hk P rg ts hBr a₀ a₁ Z q →
      ∀ u : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, u x ∈ G.carrier) → q.gauge u ∈ createdDat X hk I hBd c₀ c₁ Z := by
    rintro Z q ⟨f, hf, hfq⟩ u hu
    show readPair X hk Z (q.gauge u) ∈ FluctStep.localDom I hBd c₀ c₁ Z
    rw [readPair_ofGauge, ← hfq]
    exact hmem Z f hf _ fun x => hu _
  refine ⟨key hq, fun h hh hc Y hY e u hu => ?_⟩
  rw [PairOn.transport_gauge]
  refine key (htr hq hh ?_ hY e) _ fun x => hu _
  rcases hc with ⟨-, h1⟩ | ⟨-, h1 | h1⟩
  · exact .inr h1
  · exact .inr h1
  · exact .inl h1

end FluctStepRead

end WilsonLoop

end CoreLean

end
