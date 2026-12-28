module

public import CoreLean.WilsonLoop.Core.RegionGeometry

@[expose] public section

/-!
# The Objects of a Step in a Region Exist

The geometry of the step for every field, the couplings with the old regular terms, carried from the reference sequence of the torus to the sequence of the region, and the operators of the walks
(`RegionObjs.exists_ofNums`).
-/

open Set Filter MeasureTheory

open scoped Classical Matrix Matrix.Norms.L2Operator Topology ENNReal NNReal

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedUnit Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage WalkLocal PairConcrete WalkFamilies WalkBridge RetainedSmallField SequenceOperators BlockFormDirichlet BlockFormDirichlet.LayerBump
open Cubes CubeGrid Blocks
open DensityTerm.ComponentForm HistoryTests CoreTerm

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem}

/-- **Two settings on one support differ only in their background**: the setting of the data `V'` is the setting of the data `V` with another background. -/
theorem DomainSeq.Support.IsStepSupport.exists_withBg {S : Scales} {e : ℕ} {he : e ≤ S.mT} {D : DomainSeq S e he 27} {eM₁ : ℕ} {heM₁ : eM₁ ≤ S.mT + S.k} {R₂ : ℕ} {W : D.Support eM₁ heM₁ R₂} {r : ℝ}
    {hr : G.IsLogRadius r} {hG : G.LieInput} {a₀v a₁v B₃ εBF cloc : ℝ} {V V' : Data G S} {ε₁ ε₁' : ℝ} {n : ℕ} {ΩD : Set (Tor (ellT S.L S.mT))} {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L} {ν : SettingNumbers} {κ mm : ℝ}
    (h : W.IsStepSupport hr hG a₀v a₁v B₃ εBF cloc V ε₁ n ν.mc ν.mw ν.RW ΩD) (h' : W.IsStepSupport hr hG a₀v a₁v B₃ εBF cloc V' ε₁' n ν.mc ν.mw ν.RW ΩD) (hL : S.L = R₀.L) (Q : PairSetting hG D.toSeqDom)
    (hQ : Q.HasNumbers P₀ ν κ) (OD : OldTermData D.toSeqDom n) (hNt : IsLeast {m : ℕ | ((S.L : ℝ) ^ m)⁻¹ ≤ mm} OD.Nt) :
    ∃ (Dd : StepData hG D.toSeqDom a₀v a₁v B₃ εBF (h.toStepGeometry hL Q hQ OD hNt).W) (hs : B₃ * Dd.ε₁ ≤ cloc),
      Dd.U = (h'.toStepGeometry hL Q hQ OD hNt).D.U ∧ h'.toStepGeometry hL Q hQ OD hNt = (h.toStepGeometry hL Q hQ OD hNt).withBg Dd hs :=
  ⟨(h'.toStepGeometry hL Q hQ OD hNt).D, (h'.toStepGeometry hL Q hQ OD hNt).small, rfl, rfl⟩

section Notation

set_option quotPrecheck false in
set_option hygiene false in
local notation "S₀" => refStep T Ω R Λ
set_option quotPrecheck false in
set_option hygiene false in
local notation "ℓn" => stepLabel T Ω R Λ
set_option quotPrecheck false in
set_option hygiene false in
local notation "eN" => (stepLabel T Ω R Λ).toDomainSeq.size_eq_N0

variable {Φ : StepFrame C G} {𝒲 : StepWorld Φ} {n : ℕ} {hk : n < C.k} {Rf : ∀ j (hj : j ≤ C.k), RTermFamily N (C.pi j hj)} {D : DensityCouplings N C} {t : CoreTerm C G n} {f : t.ComponentForm}
  {T : Φ.c.historyTests.StepIdentitySetting 𝒲.O Φ.c.minimiser Φ.c.hr Φ.c.hG Φ.c.eMc t.label hk}
  {t' : ℝ≥0∞} {Ω : t.label.newRegions hk} {R : Finset (C.s (n + 1) hk).Idx} {Λ : Finset (C.r (n + 1) hk).Idx} {hn₀ : n ≤ Φ.D₀.toSeqDom.k}

variable (T Ω R Λ) in
/-- The pair setting of the density over the sequence of the region. -/
def regionPair : PairSetting Φ.c.hG (S₀).seqDom :=
  PairSetting.changeDomains (S := Φ.D₀.toSeqDom) (S₀).seqDom.R (S₀).seqDom.one_le_R (S₀).seqDom.Ω (S₀).seqDom.Ω_zero (S₀).seqDom.Ω_succ (S₀).seqDom.Ω_top (S₀).seqDom.cubes (S₀).seqDom.sep Φ.Q₀

/-- **The old regular terms of the step on the torus over the sequence of the region**: the same terms with the same arguments, and the same reference coefficients. -/
theorem TorusStep.exists_regionTerms (𝒯 : TorusStep 𝒲 hk Rf D) (hon : RegionObjsNums 𝒲) (hE : 0 ≤ 𝒲.E₁) :
    ∃ T' : ∀ j : ℕ, OldFamily (S := (S₀).seqDom) (regionPair T Ω R Λ) j Φ.c.ᾱ₀ Φ.c.ᾱ₁ 𝒲.E₁ Φ.c.κ, ∀ j, 1 ≤ j → j ≤ n → (T' j).E = (𝒯.𝒞₁.T j).E ∧
      ((fun X => (T' j).dom.arg X) = fun X => (𝒯.𝒞₁.T j).dom.arg X) ∧ ∀ hj : j ≤ (S₀).seqDom.k, ∃ c : ZoneChart (S₀).seqDom (regionPair T Ω R Λ) univ j hj,
        Cover.IsRefCoefficient Φ.ref.a₆ Φ.ref.C₂₀ Φ.ref.δ₆ Φ.ref.Ct Φ.ref.Cs (S₀).seqDom (regionPair T Ω R Λ) hj c (T' j) (𝒯.𝒞₁.β j / N) 𝒯.𝒞₁.ℓr := by
  have H : ∀ j : ℕ, ∃ T' : OldFamily (S := (S₀).seqDom) (regionPair T Ω R Λ) j Φ.c.ᾱ₀ Φ.c.ᾱ₁ 𝒲.E₁ Φ.c.κ, 1 ≤ j → j ≤ n → T'.E = (𝒯.𝒞₁.T j).E ∧
      ((fun X => T'.dom.arg X) = fun X => (𝒯.𝒞₁.T j).dom.arg X) ∧ ∀ hj : j ≤ (S₀).seqDom.k, ∃ c : ZoneChart (S₀).seqDom (regionPair T Ω R Λ) univ j hj,
        Cover.IsRefCoefficient Φ.ref.a₆ Φ.ref.C₂₀ Φ.ref.δ₆ Φ.ref.Ct Φ.ref.Cs (S₀).seqDom (regionPair T Ω R Λ) hj c T' (𝒯.𝒞₁.β j / N) 𝒯.𝒞₁.ℓr := by
    intro j
    by_cases hj : j ≤ C.k
    · refine ⟨OldFamily.changeDomains (𝒯.𝒞₁.T j) (hon.agree (ℓn).toDomainSeq j hj) 𝒲.ᾱ₀_pos.le 𝒲.ᾱ₁_pos, fun h1 h2 => ⟨rfl, rfl, fun hj' => ?_⟩⟩
      obtain ⟨c, hc⟩ := 𝒯.𝒞₁.ref j h1 h2 hj
      exact ⟨ZoneChart.changeDomains c, isRefCoefficient_changeDomains hc (hon.agree (ℓn).toDomainSeq j hj) 𝒲.ᾱ₀_pos.le 𝒲.ᾱ₁_pos⟩
    · exact ⟨(zeroTermsOf (regionPair T Ω R Λ) j _ _ _ hE).toOldFamily, fun _ h2 => absurd (h2.trans hk.le) hj⟩
  choose T' hT' using H
  exact ⟨T', hT'⟩

variable [ConnectedSpace G.carrier] [Fact ((refStep T Ω R Λ).seqDom.IsWide (refStep T Ω R Λ).seqDom.collarDomain)] {b : ℝ} {u : RegionNums}
  {Q : Set (t.stepTermField Φ.c f T Ω R Λ)}

/-- **The objects of a step in a region exist** for the base of the region. -/
theorem RegionObjs.exists_ofNums (h : IsRegionStep 𝒲 D f T t' Ω R Λ) (ht : Φ.IsStepTerm hn₀ Rf D t) (hu : u.IsGood 𝒲 hk b) (hon : RegionObjsNums 𝒲)
    (hRf : ∀ j (hj : j ≤ C.k), 1 ≤ j → j ≤ n → Φ.IsRFamily hj (Rf j hj)) (𝒯 : TorusStep 𝒲 hk Rf D) (hQ : ∀ y ∈ Q, ∀ᵐ Ain, (y, Ain) ∉ badInner f h.split.reference Ω R Λ)
    (ω₀ : goodFields f h.split.reference Ω R Λ t' Q) {Nt : ℕ} (hNt : IsLeast {m : ℕ | ((C.L : ℝ) ^ m)⁻¹ ≤ Φ.c.ᾱ₀} Nt)
    (lam : FinerIdx (S := (S₀).seqDom) (show n ≤ (S₀).seqDom.k from hk.le) ⊕ {r // r ∈ t.label.relics} → ℝ) :
    Nonempty (RegionObjs (RegionBase.ofNums h ht hu Nt lam) h.split.reference t' Q ω₀) := by
  have hst := fun y : goodFields f h.split.reference Ω R Λ t' Q => h.isStepSupport hon (h.hasOldField hQ y).1
  have hQp : (regionPair T Ω R Λ).HasNumbers 𝒲.P₀ 𝒲.ν Φ.c.κ := ⟨𝒲.numbers.P_eq, 𝒲.numbers.βd_eq, 𝒲.numbers.layer_eq, 𝒲.numbers.block_eq, 𝒲.numbers.mc_eq, 𝒲.numbers.κ₁_eq⟩
  obtain ⟨T', hT'⟩ := 𝒯.exists_regionTerms (T := T) (Ω := Ω) (R := R) (Λ := Λ) hon (zero_le_one.trans hu.E₁_ge)
  let OD : OldTermData (S₀).seqDom n := t.label.oldTermData ht.nested (.ofCascade Ω R Λ) T.hLR ht.isTerm.cutoff Nt
  let 𝒞 : StepCouplings Φ.ref ((hst ω₀).toStepGeometry 𝒲.L_eq (regionPair T Ω R Λ) hQp OD hNt) Φ.c.ᾱ₀ Φ.c.ᾱ₁ 𝒲.E₁ :=
    ⟨𝒯.𝒞₁.g, 𝒯.𝒞₁.g_pos, T', 𝒯.𝒞₁.β, 𝒯.𝒞₁.ℓr, 𝒯.𝒞₁.ℓr_ge, fun j h1 h2 hj => (hT' j h1 h2).2.2 hj⟩
  have harg : ∀ j, 1 ≤ j → j ≤ n → (fun X => (T' j).dom.arg X) = moveArgs Φ.Q₀ j (min Φ.c.ᾱ₀ Φ.c.ᾱ₁) (pairClass Φ.Q₀ (min Φ.c.ᾱ₀ Φ.c.ᾱ₁) (Φ.collected Rf) j) := fun j h1 h2 =>
    (hT' j h1 h2).2.1.trans (𝒯.args₁ j h1 h2)
  have hargs : ∀ y : goodFields f h.split.reference Ω R Λ t' Q, BgArgs OD T' (Config.cast eN (fieldStep h.split.reference y.1).supportBackground.toConfig) := fun y => by
    rintro j X' z ⟨hj1, hjn, -, hloc, -, hX'Λ⟩
    obtain ⟨A, rfl⟩ : ∃ A : Finset (Site C.size), X' = C.toScales.toTorus A := by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hj1
      obtain ⟨F', -, e⟩ := ((ℓn).toDomainSeq.isLocDomain_iff (hjn.trans hk.le)).1 hloc
      exact ⟨_, e⟩
    have hAΛ : A ⊆ t.label.Λ j := fun x hx => Scales.emb_mem_toTorus.1 (hX'Λ (Scales.emb_mem_toTorus.2 hx))
    exact (congrFun (harg j hj1 hjn) _).ge (h.background_mem_moveArgs hQ y ht hRf hj1 hjn hAΛ)
  have hWp : IsWalkSupport (S₀).seqDom n 𝒲.𝔫.mw 𝒲.F.RW (S₀).seqDom.collarDomain (ℓn).toDomainSeq.toSeqDom.pairSupport := DomainSeq.Support.isWalkSupport_pairSupport (D := (ℓn).toDomainSeq) hk.le hu.block_walk
  have hWs : IsWalkSupport (S₀).seqDom n 𝒲.𝔫.mw 𝒲.F.RW (S₀).seqDom.collarDomain (Site.cast eN '' ((fieldStep h.split.reference ω₀.1).W.sites : Set (Site C.size))) :=
    ⟨fun x v hv hx => DomainSeq.Support.pairSupport_subset (hst ω₀).near (hWp.near_domain x v hv hx), fun j h1 h2 x v hv hx => DomainSeq.Support.pairSupport_subset (hst ω₀).near (hWp.near_layer j h1 h2 x v hv hx)⟩
  obtain ⟨O⟩ := hu.exists_objs hon ((hst ω₀).toStepGeometry 𝒲.L_eq (regionPair T Ω R Λ) hQp OD hNt) rfl rfl hk hu.mw_lt.le (retained_base_cells (S := oldSeq (S₀).seqDom n) hu.mw_lt.le) (collarDomain_grid (S₀).seqDom n 𝒲.𝔫.mw hu.mw_lt.le _) hWs
  choose Dy hsm hDy using fun y : goodFields f h.split.reference Ω R Λ t' Q => (hst ω₀).exists_withBg (hst y) 𝒲.L_eq (regionPair T Ω R Λ) hQp OD hNt
  have hDU : ∀ y, (Dy y).U = Config.cast eN (fieldStep h.split.reference y.1).supportBackground.toConfig := fun y =>
    (hDy y).1.trans ((fieldStep h.split.reference y.1).toStepGeometry_U 𝒲.mean (hst y) 𝒲.L_eq (regionPair T Ω R Λ) hQp OD hNt)
  exact ⟨{
    hst := hst
    Qp := regionPair T Ω R Λ
    Qp_βd := rfl
    Qp_Br := rfl
    hQp := hQp
    OD := OD
    hNt := hNt
    OD_eq := rfl
    𝒞 := 𝒞
    𝒞_g := 𝒯.g₁
    𝒞_β := 𝒯.β₁
    𝒞_T := fun j h1 h2 => (hT' j h1 h2).1.trans ((𝒯.T₁ j h1 h2).trans (by cases j <;> rfl))
    𝒞_arg := fun j h1 h2 => (harg j h1 h2).trans (Eq.symm (((congrArg (fun 𝒪 : RealPairSets Φ.D₀.toSeqDom N => (moveArgs (S := (S₀).seqDom) (regionPair T Ω R Λ) j (min Φ.c.ᾱ₀ Φ.c.ᾱ₁) 𝒪 : RealPairSets Φ.D₀.toSeqDom N))
        (pairClass_setDomains (S := Φ.D₀.toSeqDom) (R' := (S₀).seqDom.R) (hR' := (S₀).seqDom.one_le_R) (Ω' := (S₀).seqDom.Ω) (h0 := (S₀).seqDom.Ω_zero) (h1 := (S₀).seqDom.Ω_succ) (h2 := (S₀).seqDom.Ω_top)
          (h3 := (S₀).seqDom.cubes) (h4 := (S₀).seqDom.sep) Φ.Q₀ (regionPair T Ω R Λ) rfl (min Φ.c.ᾱ₀ Φ.c.ᾱ₁) (Φ.collected Rf) j)).trans
        (moveArgs_setDomains (S := Φ.D₀.toSeqDom) (R' := (S₀).seqDom.R) (hR' := (S₀).seqDom.one_le_R) (Ω' := (S₀).seqDom.Ω) (h0 := (S₀).seqDom.Ω_zero) (h1 := (S₀).seqDom.Ω_succ) (h2 := (S₀).seqDom.Ω_top)
          (h3 := (S₀).seqDom.cubes) (h4 := (S₀).seqDom.sep) Φ.Q₀ (regionPair T Ω R Λ) rfl j (min Φ.c.ᾱ₀ Φ.c.ᾱ₁) _))))
    Dy := Dy
    Dy_U := hDU
    small := hsm
    geo_eq := fun y => (hDy y).2
    args := fun y => (hDU y).symm ▸ hargs y
    reads := fun X Y hY => (HistoryTests.BoundaryChangeStep.readsClass_classArgs (hst ω₀) 𝒲.L_eq (regionPair T Ω R Λ) hQp hNt (𝒞 := 𝒞) (fun j h1 h2 X' => (congrFun (harg j h1 h2) X').ge) X Y hY).mono inter_subset_left
    O := O }⟩

end Notation

end CoreLean.WilsonLoop

end
