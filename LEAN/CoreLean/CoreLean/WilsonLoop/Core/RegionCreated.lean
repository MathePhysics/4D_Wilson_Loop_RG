module

public import CoreLean.WilsonLoop.Core.NewRBackground
public import CoreLean.WilsonLoop.Core.RegionClass
public import CoreLean.WilsonLoop.Core.RegionArgs
public import CoreLean.WilsonLoop.Core.DomainChangeClasses
public import CoreLean.WilsonLoop.Core.NewRFamily

@[expose] public section

open Finset
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Lattices Blocks SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages RetainedGauge RetainedUnit
  RetainedVariational RetainedSmallField GaugeGroup GaugeGroup.LieSpace WalkFamilies Cubes CubeGrid DomainSeq
open WalkFamilies.ActStep GridMaps FluctStepRead

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {hG : G.LieInput} {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L}
  {C : CubeSystem} {R R' : ℕ} [NeZero R] [NeZero R']
  {D : DomainSeq C.toScales C.eM C.eM_le_mT R} {D' : DomainSeq C.toScales C.eM C.eM_le_mT R'} {r : ℝ} {hr : G.IsLogRadius r}
  {eM₁ R₂ : ℕ} {heM₁ : eM₁ ≤ C.mT + C.k} {W : D.Support eM₁ heM₁ R₂} {W' : D'.Support eM₁ heM₁ R₂} {ν : SettingNumbers}
  {κ mm a₀v a₁v B₃ εBF cloc ε₁ ε₁' : ℝ} {V V' : Data G C.toScales} {n : ℕ} {ΩD ΩD' : Set (Tor (ellT C.L C.mT))}
  {hst : W.IsStepSupport hr hG a₀v a₁v B₃ εBF cloc V ε₁ n ν.mc ν.mw ν.RW ΩD} {hst' : W'.IsStepSupport hr hG a₀v a₁v B₃ εBF cloc V' ε₁' n ν.mc ν.mw ν.RW ΩD'}
  {hL : C.L = R₀.L} {Q : PairSetting hG D.toSeqDom} {hQ : Q.HasNumbers P₀ ν κ} {Q' : PairSetting hG D'.toSeqDom} {hQ' : Q'.HasNumbers P₀ ν κ}
  {OD : OldTermData D.toSeqDom n} {hNt : IsLeast {m : ℕ | ((C.L : ℝ) ^ m)⁻¹ ≤ mm} OD.Nt} {OD' : OldTermData D'.toSeqDom n}
  {hNt' : IsLeast {m : ℕ | ((C.L : ℝ) ^ m)⁻¹ ≤ mm} OD'.Nt} {ρ : RefNumbers} {α₀ α₁ E₀ : ℝ} {𝔫 : FluctNums} {Λ : Set (Tor (ellT C.L C.mT))}
  {hin : IsInner D.toSeqDom n Λ} {𝒞 : StepCouplings ρ ((hst.toStepGeometry hL Q hQ OD hNt).onRegion Λ hin) α₀ α₁ E₀}
  {𝒞' : StepCouplings ρ (hst'.toStepGeometry hL Q' hQ' OD' hNt') α₀ α₁ E₀} (X : FluctStep 𝔫 ((hst.toStepGeometry hL Q hQ OD hNt).onRegion Λ hin) 𝒞)
  (X' : FluctStep 𝔫 (hst'.toStepGeometry hL Q' hQ' OD' hNt') 𝒞') (𝒱 : LAPots 𝔫 hG R₀ P₀ ν κ mm a₀v a₁v B₃ εBF cloc C.k n C.eM ρ α₀ α₁ E₀)

variable {F : WalkNums} {γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇ : ℝ} {mv : MoveNums} {Bb cΓ Bb' cΓ' t : ℝ} {ϱ : Fin (n + 1) → ℝ}
  {O : StepObjs hG 𝔫.rM F ((hst.toStepGeometry hL Q hQ OD hNt).onRegion Λ hin).step.lt_k X.hmw X.hC ((hst.toStepGeometry hL Q hQ OD hNt).onRegion Λ hin).ΩD
    ((hst.toStepGeometry hL Q hQ OD hNt).onRegion Λ hin).Q ((hst.toStepGeometry hL Q hQ OD hNt).onRegion Λ hin).D.U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇}
  {O' : StepObjs hG 𝔫.rM F (hst'.toStepGeometry hL Q' hQ' OD' hNt').step.lt_k X'.hmw X'.hC (hst'.toStepGeometry hL Q' hQ' OD' hNt').ΩD
    (hst'.toStepGeometry hL Q' hQ' OD' hNt').Q (hst'.toStepGeometry hL Q' hQ' OD' hNt').D.U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇}
  {I : X.CreatedInput O} {I' : X'.CreatedInput O'}


/-- **The old `𝐑`-terms of a step on one sequence of domains** as those of a step on another one: the lattices and the grids are the same. -/
def _root_.CoreLean.WalkFamilies.OldRTerms.region {β κ Λ : ℝ} {n : ℕ} {ϱ : Fin (n + 1) → ℝ} {hn : n ≤ C.k} (P : OldRTerms hG D'.toSeqDom hn β κ Λ ϱ) : OldRTerms hG D.toSeqDom hn β κ Λ ϱ where
  T := P.T
  R := P.R
  side := P.side
  mem := P.mem
  bounded := P.bounded
  isOpen := P.isOpen
  triv i hi hlt := by
    obtain ⟨w, hw, h⟩ := P.triv i hi hlt
    exact ⟨w, hw, h.mem, h.holo, h.bound, h.gauge⟩

/-- **The numbers of the new terms of a step on one sequence of domains** as those of a step on another one with the same coupling and cut-offs. The decay `ω_M` from layer to layer depends on the separation of the sequence, so that its smallness is a hypothesis. -/
def createdNumsRegion {T : Finset (FinerIdx (S := D'.toSeqDom) (hst'.toStepGeometry hL Q' hQ' OD'
                         hNt').step.lt_k.le)} (hω : (C.L : ℝ) ^ 4 * layerOmega D.toSeqDom F ≤ 1 / 2)
                         (hg : 𝒞'.g = 𝒞.g) (hχ : ∀ b b',
                         X'.cut.χ b' = X.cut.χ b) (hQβ : Q.βd = Q'.βd)
    (ν₂ : X'.CreatedNums F κp c₁₂ C₁₉ T mv Bb t ϱ) : X.CreatedNums F κp c₁₂ C₁₉ T mv Bb t ϱ where
  α := ν₂.α
  b₀ := ν₂.b₀
  b₁ := ν₂.b₁
  η := ν₂.η
  cζ := ν₂.cζ
  εW := ν₂.εW
  εV' := ν₂.εV'
  κr := ν₂.κr
  t_pos := ν₂.t_pos
  t_eq := hg ▸ ν₂.t_eq
  cut b s hs := by rw [← hg, ← hχ b b]; exact ν₂.cut b s hs
  cond := ⟨ν₂.cond.L49, ν₂.cond.κ10, ν₂.cond.κM, ν₂.cond.exp, ν₂.cond.εV0, ν₂.cond.t0, ν₂.cond.εA⟩
  shift_le := ν₂.shift_le
  shift_const := ν₂.shift_const
  κr_ge := ν₂.κr_ge
  κr_le := ν₂.κr_le
  small := ν₂.small
  κ_ge := ν₂.κ_ge
  κp_ge := ν₂.κp_ge
  η_le := ν₂.η_le
  εW_pos := ν₂.εW_pos
  εW_le := ν₂.εW_le
  εW_ge := ν₂.εW_ge
  βd_eq := hQβ.trans ν₂.βd_eq
  Lω := hω
  α_nonneg := ν₂.α_nonneg
  α_le := ν₂.α_le
  good := ν₂.good
  ϱ_nonneg := ν₂.ϱ_nonneg
  η_pos := ν₂.η_pos
  η₀_le := ν₂.η₀_le
  cζ_nonneg := ν₂.cζ_nonneg
  zeta k W := ⟨(ν₂.zeta k W).range, (ν₂.zeta k W).lip, (ν₂.zeta k W).dlip, (ν₂.zeta k W).dsup⟩
  rows_small := ν₂.rows_small

section Args

variable {E₀' κ' : ℝ} {T : ∀ j : ℕ, OldFamily (S := D.toSeqDom) Q j α₀ α₁ E₀' κ'} {T' : ∀ j : ℕ, OldFamily (S := D'.toSeqDom) Q' j α₀ α₁ E₀' κ'}

omit [CompactSpace G.carrier] in
/-- **The arguments of the old terms on the torus are arguments of those in a region**, if the classes are the same. -/
theorem pairArgs_of_torus (hOD : OD'.IsTorus) (hT : ∀ j, 1 ≤ j → j ≤ n → ∀ (X : Set (Tor (ellT C.L C.mT))) p, p ∈ (T' j).dom.arg X → p ∈ (T j).dom.arg X) {Y Z : Set (Tor (ellT C.L C.mT))}
    {q : RetainedSmallField.PairOn (N := N) D.toSeqDom Z} {U : SupportedConfig D.toSeqDom (RetainedSmallField.fineSet D.toSeqDom Z) N} (h : PairArgs (S := D'.toSeqDom) OD' T' Y q U) :
    PairArgs (S := D.toSeqDom) OD T Y q U := fun j X z hm hX =>
  hT j hm.1 hm.2.1 X _ (h j X z ⟨hm.1, hm.2.1, (hOD.Zs j hm.1 hm.2.1).superset (OD.Zs_sub j hm.2.2.1).1, hm.2.2.2.1, hm.2.2.2.2.1, (hOD.Λ j hm.1 hm.2.1).superset.trans' (Set.subset_univ _)⟩ hX)

end Args

section Domain

variable {F : WalkNums} {γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇ : ℝ} {mv : MoveNums} {Bb cΓ t : ℝ} {ϱ : Fin (n + 1) → ℝ}
  {O : StepObjs hG 𝔫.rM F ((hst.toStepGeometry hL Q hQ OD hNt).onRegion Λ hin).step.lt_k X.hmw X.hC ((hst.toStepGeometry hL Q hQ OD hNt).onRegion Λ hin).ΩD
    ((hst.toStepGeometry hL Q hQ OD hNt).onRegion Λ hin).Q ((hst.toStepGeometry hL Q hQ OD hNt).onRegion Λ hin).D.U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇} {α : ℕ → ℝ}

omit [CompactSpace G.carrier] in
/-- **The critical configurations over the sequence of a region have the margins of those on the torus.** -/
theorem hasRegularRoots_region {𝔅 : RootBases (Tor (ellT D'.toSeqDom.L D'.toSeqDom.mT)) (Site (SequenceAverages.N0 D'.toSeqDom)) (Config N (SequenceAverages.N0 D'.toSeqDom))} {d τ : ℕ → ℝ} (h : HasRegularRoots hG (stepRoots hG D'.toSeqDom α 𝔅 : Set (Root D'.toSeqDom N)) d τ) :
    HasRegularRoots hG (stepRoots hG D.toSeqDom α 𝔅 : Set (Root D.toSeqDom N)) d τ := fun r hr {j Ω Y} hj hb hi => by
  have h1 := changeDomains_mem_stepRoots (S := D.toSeqDom) (R' := D'.toSeqDom.R) (hR' := D'.toSeqDom.one_le_R) (Ω' := D'.toSeqDom.Ω) (h0 := D'.toSeqDom.Ω_zero) (h1 := D'.toSeqDom.Ω_succ) (h2 := D'.toSeqDom.Ω_top)
    (h3 := D'.toSeqDom.cubes) (h4 := D'.toSeqDom.sep) 𝔅 r hr
  exact h _ h1 hj ⟨hb.scale, hb.zero, hb.anti, hb.seq, hb.set⟩ hi

omit [CompactSpace G.carrier] in
/-- **A joined pair over the sequence of the torus is one over the sequence of a region.** -/
theorem joinedToReal_region {𝔅 : RootBases (Tor (ellT D'.toSeqDom.L D'.toSeqDom.mT)) (Site (SequenceAverages.N0 D'.toSeqDom)) (Config N (SequenceAverages.N0 D'.toSeqDom))} (hβ : Q.βd = Q'.βd) (hB : Q.Br = Q'.Br) {ρs : StepRadii} {s : PairSize} {P : PairData D'.toSeqDom N} {F₀ : BaseForms N D'.toSeqDom}
    (h : JoinedToReal G (formedSet Q' ρs (stepRoots hG D'.toSeqDom α 𝔅) s) (P, F₀)) :
    JoinedToReal (S := D.toSeqDom) G (formedSet Q ρs (stepRoots hG D.toSeqDom α 𝔅) s) (⟨P.j, P.Ω, P.X, P.Ub, P.J, P.U⟩, ⟨F₀.A, F₀.K, F₀.ψ, F₀.p, F₀.base⟩) :=
  JoinedToReal.changeDomains (S := D'.toSeqDom) (R' := D.toSeqDom.R) (hR' := D.toSeqDom.one_le_R) (Ω' := D.toSeqDom.Ω) (h0 := D.toSeqDom.Ω_zero) (h1 := D.toSeqDom.Ω_succ) (h2 := D.toSeqDom.Ω_top)
    (h3 := D.toSeqDom.cubes) (h4 := D.toSeqDom.sep) (𝔓' := formedSet Q ρs (stepRoots hG D.toSeqDom α 𝔅) s)
    (mem_formedSet_changeDomains (S := D'.toSeqDom) (Q := Q') (Q' := Q) (𝓡 := stepRoots hG D'.toSeqDom α 𝔅) hβ hB fun r hr => changeDomains_mem_stepRoots 𝔅 r hr) h

/-- **The restriction of a joined pair to a set of cubes in the region of the step lies in the domain of the new `𝐑`-terms of the step in the region** (`thm:step-density`(iii)). -/
theorem mem_createdDom_region {𝔅 : RootBases (Tor (ellT D'.toSeqDom.L D'.toSeqDom.mT)) (Site (SequenceAverages.N0 D'.toSeqDom)) (Config N (SequenceAverages.N0 D'.toSeqDom))} {m₁ R₁ : ℕ} {r₀ γ₀ c₅ cdl Crm : ℝ} (HJ : FluctStepRead.HasJoinedDomains hG R₀ P₀ m₁ R₁ r₀ γ₀ c₅ cdl Crm)
    (P : OldRTerms hG D'.toSeqDom ((hst.toStepGeometry hL Q hQ OD hNt).onRegion Λ hin).step.lt_k.le F.β κ mv.Λ ϱ)
    (hs : X.StepSource O t Bb cΓ) (ν' : X.CreatedNums F κp c₁₂ C₁₉ (OldRTerms.region (D := D) P).T mv Bb t ϱ) (hγ : 𝔫.γ ≤ γ₀) (hϱ : Q.P.ϱ ≤ Q.layer.ϱb)
    (hM : 2 * (27 + C.L) * C.L ^ Q.mc ≤ C.L ^ C.eM) (hcl : ∀ j, 1 ≤ j → j ≤ n → IsPairClass G fun X => (𝒞.T j).dom.arg X) (hβ : Q.βd = Q'.βd) (hB : Q.Br = Q'.Br)
    {rg : Fin (n + 1) → CubeGrid (SequenceAverages.N0 D.toSeqDom)} {ρs : StepRadii} {τ : ℕ → ℝ}
    (hdef : ∀ i ∈ P.T, (P.R i.1).IsDefinedOnJoined (S := D'.toSeqDom) (hj := (Nat.lt_succ_iff.1 i.1.2).trans ((hst.toStepGeometry hL Q hQ OD hNt).onRegion Λ hin).step.lt_k.le) (rg i.1) Q' ρs (stepRoots hG D'.toSeqDom α 𝔅))
    (hreg : HasRegularRoots hG (stepRoots hG D'.toSeqDom α 𝔅 : Set (Root D'.toSeqDom N)) (fun j => (R₁ * C.L ^ m₁ : ℕ) * sp C.L C.k j) τ)
    {Br a₀ a₁ c₀ c₁ : ℝ} (hBr : 1 ≤ Br) (hBQ : Br ≤ Q.Br) (hR : X.SpaceRadii Br c₀ c₁) (har : 0 < a₀ ∧ 0 < a₁ ∧ a₀ < c₀ ∧ a₁ < c₁) (hset : SetsInSpaces N D'.toSeqDom n m₁ R₁ c₅ cdl Crm ρs τ a₀ a₁ mv.ts)
    (hle : (FluctStep.createdInput (OldRTerms.region (D := D) P) hs ν').RadiiLe Br (2 * c₀) (2 * c₁)) (hA : Real.exp mv.tA - 1 ≤ r₀) (hJ : 4 * max c₁ c₀ < C.L * mv.tJ)
    {Z : Finset (scaleGrid D.toSeqDom (n + 1)).Idx} (hZ : Z ⊆ X.ΛF) {P₁ : PairData D'.toSeqDom N} {F₀ : BaseForms N D'.toSeqDom}
    (h : JoinedToReal G (formedSet Q' ρs (stepRoots hG D'.toSeqDom α 𝔅) .large) (P₁, F₀)) (hint : P₁.IsInterior) (hsep : P₁.IsSeparated) (hj : P₁.j = n + 1)
    (hPX : P₁.X = gset D.toSeqDom (n + 1) Z)
    (harg : PairArgs (S := D.toSeqDom) OD 𝒞.T (gset D.toSeqDom (n + 1) Z) (restrictPair D.toSeqDom (gset D.toSeqDom (n + 1) Z) P₁.Ub P₁.J)
      (restrictSupport D.toSeqDom (RetainedSmallField.fineSet D.toSeqDom (gset D.toSeqDom (n + 1) Z)) P₁.U)) :
    restrictPair D.toSeqDom (X.gs Z) P₁.Ub P₁.J ∈ FluctStep.createdDom (FluctStep.createdInput (OldRTerms.region (D := D) P) hs ν') Z := by
  refine HJ X (OldRTerms.region (D := D) P) hs ν' hγ hϱ hM hcl (rg := rg) (ρs := ρs) (t := τ) (𝓡 := stepRoots hG D.toSeqDom α 𝔅) (fun i hi Y hY P₂ F₂ hP h1 h2 h3 h4 => ?_) (hasRegularRoots_region (D := D) (D' := D') hreg) hBr hBQ hR har
    ⟨hset.valid, hset.one_le, hset.m₁_le, hset.box, hset.t_pos, hset.ρ₁_pos, hset.layer, hset.derived, hset.t_le, hset.ρ₁_le, hset.a₀_ge, hset.a₁_ge, hset.second, hset.ts_le⟩ hle hA hJ hZ
    (joinedToReal_region (D := D) (D' := D') hβ hB h) hint ⟨hsep.zero, hsep.sep⟩ hj hPX harg
  exact hdef i hi Y hY _ _ (joinedToReal_region (D := D') (D' := D) hβ.symm hB.symm hP) h1 ⟨h2.zero, h2.sep⟩ h3 h4

end Domain

end WilsonLoop

end CoreLean

end
