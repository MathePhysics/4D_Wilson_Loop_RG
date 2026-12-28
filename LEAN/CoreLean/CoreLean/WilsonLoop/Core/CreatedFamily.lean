module

public import CoreLean.WilsonLoop.Core.CreatedSymm
public import CoreLean.WilsonLoop.Core.CreatedLocal
public import CoreLean.WilsonLoop.Core.StepFamilies
public import CoreLean.WilsonLoop.Core.DomainTerms

@[expose] public section

/-!
# The new `𝐑`-terms of a step as a family of a density

Core (`BALABAN_CORE.tex`), `thm:step-density`(iii): the functions `𝐑^{(n+1)}(X, ·)`, `X ∈ 𝐃_{n+1}`, formed at the pairs of the step on the torus, have the
properties of `def:other-terms`(i) of the functions which a construction forms (`IsReadTerm`).

* `CubeGrid.cast_symms`: the symmetries of the grids of the lattice of the density and of the lattice of the sequence of domains.
* `FluctStep.readPair`: a pair of the density as a pair of the step.
* `FluctStep.createdDat`, `FluctStep.createdVal`: the sets of the pairs, and the functions.
* `FluctStep.isReadTerm_created`: the properties.
-/

open Set
open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Lattices Blocks SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages RetainedGauge RetainedUnit
  RetainedVariational RetainedSmallField GaugeGroup GaugeGroup.LieSpace WalkFamilies Cubes CubeGrid DomainSeq
open WalkFamilies.ActStep GridMaps

/-- **The symmetries of two grids of the same side** on lattices of the same size. -/
theorem CubeGrid.cast_symms {n n' : ℕ} [NeZero n] [NeZero n'] (e : n = n') {π ρ : CubeGrid n} {π' ρ' : CubeGrid n'} (hπ : π'.side = π.side)
    (hρ : ρ'.side = ρ.side) {h : LatticeSymm π.num} {h' : LatticeSymm π'.num} (hh : HEq h h') :
    (h ∈ π.gridSymms ρ → h' ∈ π'.gridSymms ρ') ∧ (∀ x : Site n, (π'.liftSymm h').site (x.cast e) = ((π.liftSymm h).site x).cast e) ∧
      ∀ (X : Finset π.Idx) (X' : Finset π'.Idx), HEq X X' → FitsHalfTorus (π.unionSites X) → FitsHalfTorus (π'.unionSites X') := by
  subst e
  obtain rfl := CubeGrid.eq_of_side hπ
  obtain rfl := CubeGrid.eq_of_side hρ
  obtain rfl := eq_of_heq hh
  exact ⟨id, fun _ => rfl, fun _ _ hX => by obtain rfl := eq_of_heq hX; exact id⟩

/-- A grid on a lattice of the same size with the same side. -/
theorem CubeGrid.exists_cast {n n' : ℕ} (e : n = n') (ρ : CubeGrid n) : ∃ ρ' : CubeGrid n', ρ'.side = ρ.side := by
  subst e
  exact ⟨ρ, rfl⟩

variable {C : CubeSystem} {R : ℕ} [NeZero R]

/-- The sites of a union of cubes of `π_{n+1}` in the two descriptions. -/
theorem fineSet_gset_cast (D : DomainSeq C.toScales C.eM C.eM_le_mT R) {n : ℕ} (hk : n + 1 ≤ C.k) (Z : Finset (C.pi (n + 1) hk).Idx) :
    RetainedSmallField.fineSet D.toSeqDom (gset D.toSeqDom (n + 1) Z) =
      Site.cast D.size_eq_N0 '' ((termSites (C.pi (n + 1) hk) 0 Z : Finset (Site C.size)) : Set (Site C.size)) :=
  (congrArg (RetainedSmallField.fineSet D.toSeqDom) (gset_eq_toTorus D hk Z)).trans (D.ef_preimage_toTorus _)

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {hG : G.LieInput} {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L}
  {D : DomainSeq C.toScales C.eM C.eM_le_mT R} {r : ℝ} {hr : G.IsLogRadius r} {eM₁ R₂ : ℕ} {heM₁ : eM₁ ≤ C.mT + C.k} {W : D.Support eM₁ heM₁ R₂}
  {ν : SettingNumbers} {κ mm a₀v a₁v B₃ εBF cloc ε₁ : ℝ} {V : Data G C.toScales} {n : ℕ} {ΩD : Set (Tor (ellT C.L C.mT))}
  {hst : W.IsStepSupport hr hG a₀v a₁v B₃ εBF cloc V ε₁ n ν.mc ν.mw ν.RW ΩD} {hL : C.L = R₀.L} {Q : PairSetting hG D.toSeqDom} {hQ : Q.HasNumbers P₀ ν κ}
  {OD : OldTermData D.toSeqDom n} {hNt : IsLeast {m : ℕ | ((C.L : ℝ) ^ m)⁻¹ ≤ mm} OD.Nt} {ρ : RefNumbers} {α₀ α₁ E₀ : ℝ} {𝔫 : FluctNums}
  {𝒞 : StepCouplings ρ (hst.toStepGeometry hL Q hQ OD hNt) α₀ α₁ E₀} (X : FluctStep 𝔫 (hst.toStepGeometry hL Q hQ OD hNt) 𝒞)
  (𝒱 : LAPots 𝔫 hG R₀ P₀ ν κ mm a₀v a₁v B₃ εBF cloc C.k n C.eM ρ α₀ α₁ E₀) (hk : n + 1 ≤ C.k)

namespace FluctStepRead

/-- **A pair of the density as a pair of the step.** -/
def readPair (Z : Finset (C.pi (n + 1) hk).Idx) (q : PairOn N (termSites (C.pi (n + 1) hk) 0 Z)) :
    RetainedSmallField.PairOn (N := N) (hst.toStepGeometry hL Q hQ OD hNt).S (X.gs Z) := pairOnEquiv (fineSet_gset_cast D hk Z) q

theorem readPair_ofGauge (Z : Finset (C.pi (n + 1) hk).Idx) (q : PairOn N (termSites (C.pi (n + 1) hk) 0 Z))
    (u : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) :
    readPair X hk Z (q.gauge u) = gaugePair D.toSeqDom (fun x => u (x.cast D.size_eq_N0.symm)) (readPair X hk Z q) := by
  refine ((Equiv.symm_apply_eq _).1 ((pairOnEquiv_symm_gaugePair (fineSet_gset_cast D hk Z) _ (pairOnEquiv (fineSet_gset_cast D hk Z) q)).trans ?_)).symm
  rw [Equiv.symm_apply_apply]
  exact congrArg (fun v => q.gauge v) (funext fun x => congrArg u (Site.cast_symm_cast D.size_eq_N0 x))

theorem readPair_trivial (Z : Finset (C.pi (n + 1) hk).Idx) :
    readPair X hk Z (PairOn.trivial : PairOn N (termSites (C.pi (n + 1) hk) 0 Z)) = restrictPair D.toSeqDom (X.gs Z) 1 0 := rfl

theorem innerPair_readPair {Z : Finset (C.pi (n + 1) hk).Idx} {q q' : PairOn N (termSites (C.pi (n + 1) hk) 0 Z)} (h : q.EqInner q') :
    innerPair (readPair X hk Z q) = innerPair (readPair X hk Z q') :=
  innerPair_congr (funext fun b => congrFun h.1 _) fun b hb => h.2 _ ((isInteriorBond_fineSet_cast_iff (fineSet_gset_cast D hk Z)).1
    ((iff_of_eq (congrArg (fun y => IsInteriorBond D.toSeqDom (RetainedSmallField.fineSet D.toSeqDom (gset D.toSeqDom (n + 1) Z)) b.1.1 y)
      (Site.cast_cast_symm D.size_eq_N0 b.1.2))).2 hb))

/-- **The transport of a pair is the push-forward along the map of the step.** -/
theorem readPair_transport {Z : Finset (C.pi (n + 1) hk).Idx} (m : StepMap X X 𝒱 Z) {h : LatticeSymm (C.pi (n + 1) hk).num} (hs : ∀ μ, h.sign μ = true)
    (hσ : m.τ.σ = h.perm) (hτ : ∀ x : Site C.size, m.τ.map (x.cast D.size_eq_N0) = (((C.pi (n + 1) hk).liftSymm h).site x).cast D.size_eq_N0)
    (e : termSites (C.pi (n + 1) hk) 0 (m.im Z) = (termSites (C.pi (n + 1) hk) 0 Z).image ((C.pi (n + 1) hk).liftSymm h).site)
    (q : PairOn N (termSites (C.pi (n + 1) hk) 0 Z)) :
    readPair X hk (m.im Z) (q.transport ((C.pi (n + 1) hk).liftSymm h) e) = m.push (Finset.Subset.refl Z) (readPair X hk Z q) := by
  refine m.eq_push (Finset.Subset.refl Z) fun μ y hb hb' => ?_
  obtain ⟨x, rfl⟩ : ∃ x : Site C.size, x.cast D.size_eq_N0 = y := ⟨y.cast D.size_eq_N0.symm, Site.cast_cast_symm _ y⟩
  have hs' : ∀ μ, ((C.pi (n + 1) hk).liftSymm h).sign μ = true := hs
  have h1 : PairOn.preBondIn ((C.pi (n + 1) hk).liftSymm h) e ((bondsInEquivOfEq (fineSet_gset_cast D hk (m.im Z))).symm ⟨(m.τ.σ μ, m.τ.map (x.cast D.size_eq_N0)), hb'⟩) =
      (bondsInEquivOfEq (fineSet_gset_cast D hk Z)).symm ⟨(μ, x.cast D.size_eq_N0), hb⟩ := by
    refine Subtype.ext ((ite_eq_left (hs' _)).trans (Prod.ext ?_ ?_))
    · show h.perm.symm (m.τ.σ μ) = μ
      rw [hσ, Equiv.symm_apply_apply]
    · show ((C.pi (n + 1) hk).liftSymm h).invSite ((m.τ.map (x.cast D.size_eq_N0)).cast D.size_eq_N0.symm) = (x.cast D.size_eq_N0).cast D.size_eq_N0.symm
      rw [hτ, Site.cast_symm_cast, Site.cast_symm_cast, LatticeSymm.invSite_site]
  refine ⟨?_, ?_⟩
  · show (q.transport ((C.pi (n + 1) hk).liftSymm h) e).U _ = q.U _
    rw [PairOn.transport_U, ite_eq_left (hs' _)]
    exact congrArg q.U h1
  · show (q.transport ((C.pi (n + 1) hk).liftSymm h) e).J _ = q.J _
    rw [PairOn.transport_J, ite_eq_left (hs' _)]
    exact congrArg q.J h1

variable {F : WalkNums} {γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇ : ℝ}
  {O : StepObjs hG 𝔫.rM F (hst.toStepGeometry hL Q hQ OD hNt).step.lt_k X.hmw X.hC (hst.toStepGeometry hL Q hQ OD hNt).ΩD
    (hst.toStepGeometry hL Q hQ OD hNt).Q (hst.toStepGeometry hL Q hQ OD hNt).D.U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇} (I : X.CreatedInput O)

/-- **The pairs at which the new terms are formed**, given by conditions on the pair alone (`FluctStep.localDom`). -/
def createdDat {Bd : ℝ} (hBd : 1 ≤ Bd) (c₀ c₁ : ℝ) (Z : Finset (C.pi (n + 1) hk).Idx) : Set (PairOn N (termSites (C.pi (n + 1) hk) 0 Z)) :=
  {q | readPair X hk Z q ∈ FluctStep.localDom I hBd c₀ c₁ Z}

/-- **The new terms `𝐑^{(n+1)}(Z, ·)`** at the pairs of the density. -/
def createdVal (Z : Finset (C.pi (n + 1) hk).Idx) (q : PairOn N (termSites (C.pi (n + 1) hk) 0 Z)) : ℂ :=
  if h : Z ⊆ X.ΛF ∧ (scaleGrid (hst.toStepGeometry hL Q hQ OD hNt).S (n + 1)).Conn Z then FluctStep.createdR 𝒱 I h.1 h.2 (readPair X hk Z q) else 0

variable {X 𝒱 I} {Bd : ℝ} {hBd : 1 ≤ Bd} {c₀ c₁ : ℝ}

/-- **The sets of the pairs are open** in the set of the complex pairs. -/
theorem isRelOpen_createdDat (Z : Finset (C.pi (n + 1) hk).Idx)
    -- `exists_localDom`
    (hopen : ∀ q ∈ FluctStep.localDom I hBd c₀ c₁ Z, ∀ᶠ a in 𝓝 (pairCoords D.toSeqDom q), ∀ q' : RetainedSmallField.PairOn (N := N) D.toSeqDom (X.gs Z), pairCoords D.toSeqDom q' = a →
      q' ∈ PairManifold D.toSeqDom G (X.gs Z) → q' ∈ FluctStep.localDom I hBd c₀ c₁ Z) : PairOn.IsRelOpen G (createdDat X hk I hBd c₀ c₁ Z) :=
  PairOn.isRelOpen_of_nhds (S' := (hst.toStepGeometry hL Q hQ OD hNt).S) (X' := X.gs Z) (fineSet_gset_cast D hk Z) (D := FluctStep.localDom I hBd c₀ c₁ Z)
    hopen

/-- The pairs of the domain with second entries in `𝔤^c` are pairs of the space with the largest radii. -/
theorem readPair_mem_pairSpace {Z : Finset (C.pi (n + 1) hk).Idx} {q : PairOn N (termSites (C.pi (n + 1) hk) 0 Z)} (hq : readPair X hk Z q ∈ FluctStep.createdDom I Z)
    (hJ : ∀ b, q.J b ∈ G.lieC) : readPair X hk Z q ∈ RetainedSmallField.pairSpace Q (n + 1) (X.gs Z) I.b₀ I.b₁ I.b₀ := by
  obtain ⟨c⟩ := hq
  have h := (c.f.rep c.z₀ c.mem).rep
  rw [c.at_eq] at h
  have h1 : PairSpaceRep Q (n + 1) (X.gs Z) I.b₀ I.b₁ I.b₀ (innerPair (readPair X hk Z q)) _ _ :=
    h.withBr_mono (Br' := Q.Br) (hBr' := Q.one_le_Br) c.a₀_le c.a₁_le c.a₀_le
      (mul_le_mul c.f.le_Br c.a₀_le c.f.radii.pos₀.le (zero_le_one.trans Q.one_le_Br))
  exact ⟨_, _, h1.congr_interior rfl (fun b hb => (ite_eq_left (c := InnerBond b) hb).symm) fun b => hJ _⟩

/-- **The new terms have the properties of a function which a construction forms** (Core, `thm:step-density`(iii)). -/
theorem isReadTerm_created (hGc : IsClosed G.mats) (hΛ : ∀ c, c ∈ X.ΛF)
    -- `exists_localDom`
    (hdom : ∀ Z, ∀ q ∈ FluctStep.localDom I hBd c₀ c₁ Z, q ∈ FluctStep.createdDom I Z)
    {𝔘 : (Z : Finset (C.pi (n + 1) hk).Idx) → Set (PairOn N (termSites (C.pi (n + 1) hk) 0 Z))}
    (h𝔘 : ∀ Z, ∀ q : PairOn N (termSites (C.pi (n + 1) hk) 0 Z), readPair X hk Z q ∈ RetainedSmallField.pairSpace Q (n + 1) (X.gs Z) I.b₀ I.b₁ I.b₀ → q ∈ 𝔘 Z)
    {ρ₁ : CubeGrid C.size} {ρ₂ : CubeGrid (SequenceAverages.N0 D.toSeqDom)} (hρ : ρ₂.side = ρ₁.side) {ϱ' κ' : ℝ} (hκ : κ' ≤ I.κr - PolymerGrid.kappa2)
    (hϱ : 2 ^ 13 * PolymerGrid.C7 * epsHm 𝔫.cA E₀ I.εV' κ D.toSeqDom.L ((D.toSeqDom.L : ℝ) ^ D.toSeqDom.mM) I.t 0 * (I.εW / I.εV') ≤ ϱ') (hϱ0 : 0 ≤ ϱ')
    -- `cor:step-r-invariance`(ii), `exists_createdR_symm`
    (hcov : ∀ {h : LatticeSymm (stepGrid D.toSeqDom hk).num}, h ∈ (stepGrid D.toSeqDom hk).gridSymms ρ₂ →
      ∀ {Z : Finset (scaleGrid D.toSeqDom (n + 1)).Idx} (hZ : Z ⊆ X.ΛF) (hZc : (scaleGrid D.toSeqDom (n + 1)).Conn Z),
      h.perm = 1 ∧ FitsHalfTorus ((stepGrid D.toSeqDom hk).unionSites Z) ∨ h.shift = 0 ∧ h.perm ≠ 1 →
      ∃ (m : StepMap X X 𝒱 Z), m.τ.σ = h.perm ∧ (∀ x, m.τ.map x = ((stepGrid D.toSeqDom hk).liftSymm h).site x) ∧
        ∀ q ∈ FluctStep.createdDom I Z, h.perm = 1 ∨ (hst.toStepGeometry hL Q hQ OD hNt).PairReal q →
          m.push (Finset.Subset.refl Z) q ∈ FluctStep.createdDom I (m.im Z) →
            FluctStep.createdR 𝒱 I (m.im_sub (Finset.Subset.refl Z)) ((m.im_conn (Finset.Subset.refl Z)).2 hZc) (m.push (Finset.Subset.refl Z) q) =
              FluctStep.createdR 𝒱 I hZ hZc q)
    -- the orbit of the trivial pair, `trivial_mem_of_families`
    (htriv : ∀ (Z : Finset (scaleGrid D.toSeqDom (n + 1)).Idx) (w : Site (SequenceAverages.N0 D.toSeqDom) → (Matrix (Fin N) (Fin N) ℂ)ˣ), (∀ x, w x ∈ G.carrier) →
      gaugePair D.toSeqDom w (restrictPair D.toSeqDom (X.gs Z) 1 0) ∈ FluctStep.localDom I hBd c₀ c₁ Z) :
    IsReadTerm G 0 (createdDat X hk I hBd c₀ c₁) (createdVal X 𝒱 hk I) 𝔘 ρ₁ ϱ' κ' := by
  have hsub : ∀ Z : Finset (C.pi (n + 1) hk).Idx, Z ⊆ X.ΛF := fun Z c _ => hΛ c
  have hval : ∀ (Z : Finset (C.pi (n + 1) hk).Idx) (hZ : IsConn Z) q, createdVal X 𝒱 hk I Z q = FluctStep.createdR 𝒱 I (hsub Z) hZ (readPair X hk Z q) :=
    fun Z hZ q => dite_eq_left (c := Z ⊆ X.ΛF ∧ (scaleGrid D.toSeqDom (n + 1)).Conn Z) ⟨hsub Z, hZ⟩
  refine
    { width_eq := .inl rfl
      subset := fun Z _ q hq hJ => h𝔘 Z q (readPair_mem_pairSpace hk (hdom Z _ hq) hJ)
      interior := fun Z q hq q' he => ⟨(FluctStep.mem_localDom_congr (innerPair_readPair X hk he)).1 hq, ?_⟩
      norm_le := fun Z hZ q hq => ?_
      holo := fun Z hZ φ _ hφ hm => ?_
      gauge := fun Z hZ q hq hr u hu hqu => ?_
      transport := fun Z hZ h hh q hq hc hq' => ?_
      trivial := fun Z _ h _ q hq => ?_ }
  · by_cases hZ : IsConn Z
    · rw [hval Z hZ, hval Z hZ]
      exact FluctStep.createdR_congr 𝒱 _ _ (innerPair_readPair X hk he).symm
    · have h0 : ∀ q, createdVal X 𝒱 hk I Z q = 0 := fun q =>
        dite_eq_right (c := Z ⊆ X.ΛF ∧ (scaleGrid D.toSeqDom (n + 1)).Conn Z) fun h => hZ h.2
      rw [h0, h0]
  · have hZc := mem_domains.1 hZ
    have h1 : (C.pi (n + 1) hk).linSize Z = (scaleGrid D.toSeqDom (n + 1)).d Z ∅ := by
      rw [← WalkFamilies.linearSize_gset (S := D.toSeqDom) hk Z, gset_eq_toTorus D hk Z]
      exact (D.linearSize_toTorus_unionSites hk (Or.inr hZc)).symm
    have h2 : 0 ≤ (C.pi (n + 1) hk).linSize Z := (C.pi (n + 1) hk).linSize_nonneg Z
    rw [hval Z hZc, h1]
    rw [h1] at h2
    refine (FluctStep.createdR_le (I := I) (Z := Z) 𝒱 (hsub Z) hZc _ (hdom Z _ hq)).trans (mul_le_mul hϱ (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le hϱ0)
    exact (neg_le_neg (mul_le_mul_of_nonneg_right hκ h2)).trans_eq (neg_mul _ _).symm
  · have hZc := mem_domains.1 hZ
    have hco : ∀ p : PairOn N (termSites (C.pi (n + 1) hk) 0 Z),
        pairCoords (X := gset D.toSeqDom (n + 1) Z) D.toSeqDom (readPair X hk Z p) =
          (pairCoordsEquivAmbient (X' := gset D.toSeqDom (n + 1) Z) (fineSet_gset_cast D hk Z)).symm p.toAmbient := fun p => by
      refine ((ContinuousLinearEquiv.symm_apply_eq _).2 ((congrArg PairOn.toAmbient
        ((pairOnEquiv (fineSet_gset_cast D hk Z)).symm_apply_apply p)).symm.trans ?_)).symm
      exact (pairCoordsEquivAmbient_pairCoords (fineSet_gset_cast D hk Z) (pairOnEquiv (fineSet_gset_cast D hk Z) p)).symm
    have h1 : DifferentiableOn ℂ (fun v => pairCoords (X := gset D.toSeqDom (n + 1) Z) D.toSeqDom (readPair X hk Z (φ.toFun v))) φ.domain := by
      have h2 : DifferentiableOn ℂ ((pairCoordsEquivAmbient (N := N) (fineSet_gset_cast D hk Z)).symm ∘ (PairOn.toAmbient ∘ φ.toFun)) φ.domain :=
        (pairCoordsEquivAmbient (N := N) (fineSet_gset_cast D hk Z)).symm.differentiable.comp_differentiableOn hφ
      exact h2.congr fun v _ => hco _
    refine (FluctStep.createdR_differentiableOn (I := I) (Z := Z) 𝒱 (hsub Z) hZc hGc φ.isOpen_domain h1 fun v hv => ⟨hdom Z _ (hm hv).1, ?_⟩).congr fun v _ => hval Z hZc _
    refine (mem_pairManifold_iff (fineSet_gset_cast D hk Z)).2 ?_
    exact ((pairOnEquiv (fineSet_gset_cast D hk Z)).symm_apply_apply (φ.toFun v)).symm ▸ (hm hv).2
  · have hZc := mem_domains.1 hZ
    have hqu' : gaugePair D.toSeqDom (fun x => u (x.cast D.size_eq_N0.symm)) (readPair X hk Z q) ∈ FluctStep.createdDom I Z := by
      have h1 := hdom Z _ hqu
      rwa [readPair_ofGauge] at h1
    rw [hval Z hZc, hval Z hZc, readPair_ofGauge]
    refine FluctStep.createdR_gauge (I := I) (Z := Z) 𝒱 (hsub Z) hZc (hdom Z _ hq) ⟨fun b => (hr _).1, fun b => ?_⟩ (fun x => hu _) hqu'
    show (if InnerBond b then (readPair X hk Z q).2 b else 0) ∈ G.lie
    by_cases hb : InnerBond b
    · rw [ite_eq_left hb]; exact (hr _).2
    · rw [ite_eq_right hb]; exact G.zero_mem_lie
  · have hZc := mem_domains.1 hZ
    have hs := (CubeGrid.mem_gridSymms.1 hh).1
    by_cases h1 : h = 1
    · subst h1
      have key : ∀ (Z' : Finset (C.pi (n + 1) hk).Idx) (_ : Z' = Z) (e : termSites (C.pi (n + 1) hk) 0 Z' = (termSites (C.pi (n + 1) hk) 0 Z).image
          ((C.pi (n + 1) hk).liftSymm 1).site), createdVal X 𝒱 hk I Z' (q.transport ((C.pi (n + 1) hk).liftSymm 1) e) = createdVal X 𝒱 hk I Z q := by
        rintro _ rfl e
        rw [PairOn.transport_eq_self (C.pi (n + 1) hk).liftSymm_one e q]
      exact key _ (by rw [show (1 : LatticeSymm (C.pi (n + 1) hk).num).site = id from funext LatticeSymm.one_site, Finset.image_id]) _
    obtain ⟨c1, c2, c3⟩ := CubeGrid.cast_symms D.size_eq_N0 (π := C.pi (n + 1) hk) (π' := stepGrid D.toSeqDom hk) (ρ := ρ₁) (ρ' := ρ₂) rfl hρ
      (h := h) (h' := h) HEq.rfl
    obtain ⟨m, hσ, hτ, H⟩ := hcov (c1 hh) (hsub Z) hZc (hc.imp (fun hf => ⟨hf.1, c3 Z Z HEq.rfl hf.2⟩) fun h0 =>
      ⟨h0.1, fun hp => h1 (LatticeSymm.ext hp (funext hs) h0.1)⟩)
    have him : Z.image h.site = m.im Z := Finset.image_congr fun c hc' => (cubeφ_eq_site m.τ hk le_rfl hk hτ
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, (refSite_mem_gfine D.toSeqDom hk Z c).2 hc'⟩)).symm
    have key : ∀ (Z' : Finset (C.pi (n + 1) hk).Idx) (_ : Z' = m.im Z) (e : termSites (C.pi (n + 1) hk) 0 Z' = (termSites (C.pi (n + 1) hk) 0 Z).image
        ((C.pi (n + 1) hk).liftSymm h).site), q.transport ((C.pi (n + 1) hk).liftSymm h) e ∈ createdDat X hk I hBd c₀ c₁ Z' →
          createdVal X 𝒱 hk I Z' (q.transport ((C.pi (n + 1) hk).liftSymm h) e) = createdVal X 𝒱 hk I Z q := by
      rintro _ rfl e he
      have h2 := readPair_transport X 𝒱 hk m hs hσ (fun x => (hτ _).trans (c2 x)) e q
      have h3 : m.push (Finset.Subset.refl Z) (readPair X hk Z q) ∈ FluctStep.createdDom I (m.im Z) := by
        have h1 := hdom (m.im Z) _ he
        rwa [h2] at h1
      rw [hval (m.im Z) ((m.im_conn (Finset.Subset.refl Z)).2 hZc), hval Z hZc, h2]
      exact H _ (hdom Z _ hq) (hc.imp And.left fun h0 => ⟨fun b => (h0.2 _).1, fun b => (h0.2 _).2⟩) h3
    exact key _ him _ hq'
  · obtain ⟨w, hw, rfl⟩ := hq
    have h1 := htriv (Z.image h.site) (fun x => w (x.cast D.size_eq_N0.symm)) fun x => hw _
    exact (iff_of_eq (congrArg (fun q => q ∈ FluctStep.localDom I hBd c₀ c₁ (Z.image h.site)) (readPair_ofGauge X hk (Z.image h.site) PairOn.trivial w))).2 h1

end FluctStepRead

end WilsonLoop

end CoreLean

end
