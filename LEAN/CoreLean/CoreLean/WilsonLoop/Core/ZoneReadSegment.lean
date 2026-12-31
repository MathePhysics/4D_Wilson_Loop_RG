module

public import CoreLean.WilsonLoop.Core.EvalPairAgree
public import CoreLean.WilsonLoop.Core.ThirdPairFamilySegment
public import CoreLean.WilsonLoop.Core.ZoneReadHolder
public import CoreLean.WilsonLoop.Core.ZoneSmooth

/-!
# The smoothed segment on the bonds of a reading

Core `prop:membership-chain`. Use the same two charts with the wider
gauge cut-off and change the field outside the reading set.
-/

@[expose] public section

open Filter
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages Transports LatticePaths LatticeKappa Blocks
  WalkLocal PairConcrete RetainedSmallField RetainedVariational RetainedGauge PairTerms

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

namespace ZoneSetup

variable {C : CubeSystem} {he : C.eM ≤ C.mT} {R : ℕ} [NeZero R]
  {D : DomainSeq C.toScales C.eM he R} {P : ZoneSetup D G} {V : ℂ → Values N C.size}
  {n w h : ℕ} {ρ : StepRadii} {θb K b q s β : ℝ} {Λ : ℕ → Finset (Site C.size)}
  {W X Y : Finset (Site C.size)} {U U' : Config N C.size}

omit [NeZero N] in
/-- The estimates and the two chart identities do not involve the
cut-off of their transition. -/
theorem SmoothBand.inputs (B : P.SmoothBand) {v : Values N C.size} (h : P.Inputs v) :
    B.setup.Inputs v :=
  ⟨h.outer,h.inner,h.outerZ,h.innerZ,h.gauge,h.close,h.bounds⟩

omit [NeZero N] in
/-- The continuation changes no transport used in a Hölder quotient. -/
theorem zoneReadCongr {S : SeqDom} {j : ℕ}
    {Ω : ℕ → Set (Tor (ellT S.L S.mT))} {J : Set (Tor (ellT S.L S.mT))}
    {A : Form1 N (SequenceAverages.N0 S)} {r : ℕ → ℝ}
    {U V : Config N (SequenceAverages.N0 S)}
    (h : HasHolderBound S β Ω j J r U A)
    (heq : EqOnBondsOf (RetainedSmallField.fineSet S J) U V) :
    HasHolderBound S β Ω j J r V A := by
  intro i x hi μ ν z γ hp hne hd hγ
  have mem (y) (hy : d1 x y ≤ d1 x z) : y ∈ RetainedSmallField.fineSet S J :=
    (hp y hy μ ν).1
  have hol : U.hol γ = V.hol γ := by
    refine StraightExtension.hol_congr_of γ fun d hd' ↦ ?_
    let hb := between_of_shortest hγ d hd'
    exact Config.val_eq_of_forall_pos (U := U) (U' := V) (b := d)
      (P := (· ∈ RetainedSmallField.fineSet S J))
      (mem _ ((Nat.le_add_right _ _).trans_eq hb.1))
      (mem _ ((Nat.le_add_right _ _).trans_eq hb.2)) fun a b h₁ h₂ ↦ heq a b ⟨h₁,h₂⟩
  have grad (y) (hy : d1 x y ≤ d1 x z) :
      gradU (aC S) V A (μ,ν) y = gradU (aC S) U A (μ,ν) y := by
    rw [gradU,gradU,Dfw,Dfw,heq μ y ⟨mem y hy,(hp y hy μ ν).2.1⟩]
  rw [← hol,grad z le_rfl,grad x (by simp [d1_self])]
  exact h i x hi μ ν z γ hp hne hd hγ

omit [NeZero N] in
/-- Agreement on the reading bonds in the reference sequence. -/
theorem zoneReadCastBonds (D : DomainSeq C.toScales C.eM he R)
    {J : Set (Tor (ellT D.toSeqDom.L D.toSeqDom.mT))}
    (hJ : J = C.toScales.toTorus X) (h : EqOnBondsIn X U U') :
    EqOnBondsOf (RetainedSmallField.fineSet D.toSeqDom J)
      (U.cast D.size_eq_N0) (U'.cast D.size_eq_N0) := by
  rw [hJ]
  intro μ x hx
  obtain ⟨y,rfl⟩ : ∃ y : Site C.size, y.cast D.size_eq_N0 = x := Site.cast_surjective D.size_eq_N0 x
  rw [Config.cast_apply_cast,Config.cast_apply_cast]
  exact h (μ,y) ((cast_mem_bondsOf_fineSet_iff (D.ef_preimage_toTorus X)).1 hx)

omit [NeZero N] in
private theorem zoneReadFlux {m n : ℕ} (e : m = n) {A B : SecondEntryForms N m}
    (hk : A.K = B.K) (hψ : A.ψ = B.ψ) :
    (A.cast e).K = (B.cast e).K ∧ (A.cast e).ψ = (B.cast e).ψ := by
  subst e
  exact ⟨hk,hψ⟩

/-- The analytic and real clauses and the explicit conditions of the
smoothed family, with the field continued off the reading set. -/
theorem IsThirdZone.zoneReadSegment
    (H : P.IsThirdZone W X Y w n n h ρ θb K b q s β Λ U) (B : P.SmoothBand)
    (hv : ρ.IsValid N D.toSeqDom.L) (hN : 4 * D.toSeqDom.L ^ n < SequenceAverages.N0 D.toSeqDom)
    {Ω : ℕ → Set (Tor (ellT D.toSeqDom.L D.toSeqDom.mT))}
    {J : Set (Tor (ellT D.toSeqDom.L D.toSeqDom.mT))}
    (hΩ : ∀ i, Ω i = C.toScales.toTorus (Λ i)) (hJ : J = C.toScales.toTorus X)
    (hU : IsGField G U') (hUU : EqOnBondsIn X U U')
    (hi : ∀ y ∈ Set.Icc (-1 : ℝ) 1, P.Inputs (V (y * Complex.I)))
    (ha : ∀ y ∈ Set.Icc (-1 : ℝ) 1, P.AnalyticInputs V (y * Complex.I))
    (hc : ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ μ x,
      AnalyticAt ℂ (fun z ↦ ((V z).Wo μ x : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I) ∧
      AnalyticAt ℂ (fun z ↦ ((V z).Wi μ x : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I))
    (hr : ∀ᶠ x : ℝ in 𝓝 0, IsGField G (V x).Wo ∧ IsGField G (V x).Wi ∧ P.RealInputs (V x)) :
    let A := fun z ↦ (B.setup.joined (V z)).cast D.size_eq_N0
    let F := fun z ↦ B.setup.joinedBaseForms (V z)
    (∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ μ x,
      AnalyticAt ℂ (fun z ↦ (A z μ x : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I)) ∧
    (∀ y ∈ Set.Icc (-1 : ℝ) 1, FormsAnalyticAt (S := D.toSeqDom) J F (y * Complex.I)) ∧
    (∀ᶠ x : ℝ in 𝓝 0, (∀ μ y, A x μ y ∈ G.carrier) ∧ FormsReal (S := D.toSeqDom) G J (F x)) ∧
    ∀ y ∈ Set.Icc (-1 : ℝ) 1, let z := (y : ℂ) * Complex.I
      ExplicitConditions D.toSeqDom G β Ω n J (ρ.factor .large n) ρ.ρ₀ ρ.ρ₁ ρ.CJ
        (A z) (current (aC D.toSeqDom) P.lie (A z)) (U'.cast D.size_eq_N0)
        (F z).A (F z).K (F z).ψ (F z).p := by
  intro A F
  let Q := B.setup
  let family := Q.gluedSegment (V := V) (fun y hy ↦ B.inputs (hi y hy))
    (fun y hy ↦ ⟨(ha y hy).v,fun μ x ↦ (hc y hy μ x).1,fun μ x ↦ (hc y hy μ x).2,
      (ha y hy).Ao,(ha y hy).Ai,(ha y hy).Fo.K,(ha y hy).Fo.ψ,(ha y hy).Fi.K,(ha y hy).Fi.ψ⟩)
    (hr.mono fun _ hx ↦ ⟨hx.1,hx.2.1,hx.2.2.v,hx.2.2.Ao,hx.2.2.Ai,
      hx.2.2.Fo.K,hx.2.2.Fo.ψ,hx.2.2.Fi.K,hx.2.2.Fi.ψ⟩)
  have hX : J = C.toTorus Q.X := hJ.trans (congrArg C.toScales.toTorus H.domain.symm)
  refine ⟨family.1, hX.symm ▸ family.2.1, hX.symm ▸ family.2.2.1, ?_⟩
  intro y hy z
  let v := V z
  let L := (Q.joinedSecond v).cast D.size_eq_N0
  have flux : L.K = (F z).K ∧ L.ψ = (F z).ψ :=
    zoneReadFlux D.size_eq_N0 (A := Q.joinedSecond v) (B := Q.joinedFlux v) rfl rfl
  have entry : Form1.cast D.size_eq_N0 (P.entry (Q.joined v)) =
      current (aC D.toSeqDom) P.lie (A z) := by
    rw [ZoneSetup.entry,Form1.cast_current,D.aC_toSeqDom]
  have hd : ExplicitConditions D.toSeqDom G β Ω n J (ρ.factor .large n) ρ.ρ₀ ρ.ρ₁ ρ.CJ
      (A z) (current (aC D.toSeqDom) P.lie (A z)) (U.cast D.size_eq_N0)
      (F z).A (F z).K (F z).ψ L.p := by
    rw [← flux.1, ← flux.2, ← entry, hJ, funext hΩ]
    let e := (H.readFactors (V := Q.joined v) (A := Q.joinedFirst v) (F := Q.joinedSecond v)
      hv le_rfl (B.inputs (hi y hy)).joined_explicit).1
    rw [ite_eq_right (lt_irrefl n)] at e
    exact e
  have hsecond (μ x) : current (aC D.toSeqDom) P.lie (A z) μ x =
      Ds2 (aC D.toSeqDom) (U.cast D.size_eq_N0) (F z).K μ x +
        D0 (aC D.toSeqDom) (U.cast D.size_eq_N0) (F z).ψ μ x + (F z).p μ x := by
    rw [← H.centre]
    exact family.2.2.2 z μ x
  have ep (μ x) (hx : IsInteriorBond D.toSeqDom (RetainedSmallField.fineSet D.toSeqDom J) μ x) :
      (F z).p μ x = L.p μ x :=
    add_left_cancel ((hsecond μ x).symm.trans (hd.second μ x hx))
  have h : ExplicitConditions D.toSeqDom G β Ω n J (ρ.factor .large n) ρ.ρ₀ ρ.ρ₁ ρ.CJ
      (A z) (current (aC D.toSeqDom) P.lie (A z)) (U.cast D.size_eq_N0)
      (F z).A (F z).K (F z).ψ (F z).p :=
    { hd with
      second := fun μ x _ ↦ hsecond μ x
      p_mem := fun μ x hx ↦ by rw [ep μ x hx]; exact hd.p_mem μ x hx
      p_sup := fun i x hx μ hμ ↦ by rw [ep μ x hμ]; exact hd.p_sup i x hx μ hμ }
  exact h.congr (U' := U'.cast D.size_eq_N0) (Ub' := A z)
    (J' := current (aC D.toSeqDom) P.lie (A z)) hN (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
    (zoneReadCastBonds (X := X) D hJ hUU) ((isGField_cast _).2 hU) h.pair_mem

end ZoneSetup

end CoreLean.WilsonLoop
