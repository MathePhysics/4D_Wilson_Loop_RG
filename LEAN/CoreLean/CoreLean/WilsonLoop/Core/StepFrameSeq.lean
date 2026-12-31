module

public import CoreLean.WilsonLoop.Core.StepDensityTerms
public import CoreLean.WilsonLoop.Core.DomainChangeFamily
public import CoreLean.WilsonLoop.Core.SequenceTruncate

/-!
# The reference sequence of a step

Core, `def:step-setting`, `thm:step-density`: the pairs of the constructions are formed over a reference sequence of domains. The step of the order `n` on the torus has the sequence with
`Ω_j = 𝕋` for `j ≤ n + 1` and `Ω_j = ∅` for `j > n + 1` (`DomainSeq.torus`), so that every step has a sequence of its own. The class of the densities reads the lattices and the grids of the reference sequence,
not its domains, and is the same for all of them.

## Main definitions

* `StepFrame.withSeq`: the frame of the construction with another reference sequence.

## Main statements

* `StepFrame.isCoefficient_withSeq`, `StepFrame.isStepDensity_withSeq`: the reference coefficients and the class of the densities do not depend on the domains of the reference sequence.
* `StepFrame.StepHoldsWith.of_withSeq`: the conclusion of the step does not depend on them.

## References

* Core, `def:sequence`, `def:step-setting`, `def:pair-space`, `thm:step-density`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational RetainedSmallField

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem}

section Pairs

variable {R : ℕ} [NeZero R] (D₀ D : DomainSeq C.toScales C.eM C.eM_le_mT R)

/-- A pair over the sequence `D₀` as a pair over `D`. -/
def PairData.toSeq (P : PairData D₀.toSeqDom N) : PairData D.toSeqDom N :=
  PairData.changeDomains (S := D₀.toSeqDom) D.toSeqDom.R D.toSeqDom.one_le_R D.toSeqDom.Ω D.toSeqDom.Ω_zero D.toSeqDom.Ω_succ D.toSeqDom.Ω_top D.toSeqDom.cubes D.toSeqDom.sep P

/-- A root over the sequence `D₀` as a root over `D`. -/
def Root.toSeq (r : Root D₀.toSeqDom N) : Root D.toSeqDom N :=
  Root.changeDomains (S := D₀.toSeqDom) D.toSeqDom.R D.toSeqDom.one_le_R D.toSeqDom.Ω D.toSeqDom.Ω_zero D.toSeqDom.Ω_succ D.toSeqDom.Ω_top D.toSeqDom.cubes D.toSeqDom.sep r

end Pairs

namespace StepFrame

/-- **The frame of the construction with another reference sequence.** -/
def withSeq (Φ : StepFrame C G) (D : DomainSeq C.toScales C.eM C.eM_le_mT Φ.R₁) : StepFrame C G := { Φ with D₀ := D }

variable {Φ : StepFrame C G} {D : DomainSeq C.toScales C.eM C.eM_le_mT Φ.R₁} {n : ℕ} {Rf : ∀ j (hj : j ≤ C.k), RTermFamily N (C.pi j hj)}

theorem withSeq_withSeq (Φ : StepFrame C G) (D : DomainSeq C.toScales C.eM C.eM_le_mT Φ.R₁) : (Φ.withSeq D).withSeq Φ.D₀ = Φ := rfl

/-- **The spaces of pairs of the second family do not depend on the domains of the reference sequence**: this holds for small radii (`exists_agreeAt`). -/
structure SeqAgree (Φ : StepFrame C G) (D : DomainSeq C.toScales C.eM C.eM_le_mT Φ.R₁) : Prop where
  pos₀ : 0 < Φ.c.ᾱ₀
  pos₁ : 0 < Φ.c.ᾱ₁
  agree : ∀ j ≤ C.k, PairsAgreeAt Φ.Q₀ D.toSeqDom.R D.toSeqDom.one_le_R D.toSeqDom.Ω D.toSeqDom.Ω_zero D.toSeqDom.Ω_succ D.toSeqDom.Ω_top D.toSeqDom.cubes D.toSeqDom.sep
    j Φ.c.ᾱ₀ Φ.c.ᾱ₁

theorem SeqAgree.symm (h : Φ.SeqAgree D) : (Φ.withSeq D).SeqAgree Φ.D₀ :=
  ⟨h.pos₀, h.pos₁, fun j hj _ _ _ p0 p1 l0 l1 X q U A' => (h.agree j hj p0 p1 l0 l1 X q U A').symm⟩

/-- **The reference coefficients do not depend on the domains of the reference sequence.** -/
theorem IsCoefficient.withSeq {E : (j : ℕ) → (hj : j ≤ C.k) → RegularFamily N (C.pi j hj) (C.cells j hj)} {E₀ β : ℝ} {j : ℕ} {hj : j ≤ C.k}
    (h : Φ.IsCoefficient E E₀ β j hj) (hD : Φ.SeqAgree D) : (Φ.withSeq D).IsCoefficient E E₀ β j hj := by
  obtain ⟨T, hT, ch, hc⟩ := h
  refine ⟨OldFamily.changeDomains (S := Φ.D₀.toSeqDom) (Q := Φ.Q₀) (Ω' := D.toSeqDom.Ω) (h0 := D.toSeqDom.Ω_zero) (h1 := D.toSeqDom.Ω_succ) (h2 := D.toSeqDom.Ω_top) (h3 := D.toSeqDom.cubes) (h4 := D.toSeqDom.sep) T (hD.agree j hj)
    hD.pos₀.le hD.pos₁, ?_, ZoneChart.changeDomains (S := Φ.D₀.toSeqDom) (Q := Φ.Q₀) (Ω' := D.toSeqDom.Ω) (h0 := D.toSeqDom.Ω_zero) (h1 := D.toSeqDom.Ω_succ) (h2 := D.toSeqDom.Ω_top) (h3 := D.toSeqDom.cubes) (h4 := D.toSeqDom.sep) ch,
    isRefCoefficient_changeDomains (S := Φ.D₀.toSeqDom) (Q := Φ.Q₀) (Ω' := D.toSeqDom.Ω) (h0 := D.toSeqDom.Ω_zero) (h1 := D.toSeqDom.Ω_succ) (h2 := D.toSeqDom.Ω_top) (h3 := D.toSeqDom.cubes) (h4 := D.toSeqDom.sep) hc (hD.agree j hj) hD.pos₀.le hD.pos₁⟩
  refine hT.trans ?_
  cases j <;> rfl

/-- The roots over the two reference sequences correspond. -/
theorem toSeq_mem_roots (Φ : StepFrame C G) (D : DomainSeq C.toScales C.eM C.eM_le_mT Φ.R₁) : ∀ r ∈ Φ.roots, Root.toSeq Φ.D₀ D r ∈ (Φ.withSeq D).roots := fun r hr =>
  changeDomains_mem_stepRoots (S := Φ.D₀.toSeqDom) (R' := D.toSeqDom.R) (hR' := D.toSeqDom.one_le_R) (Ω' := D.toSeqDom.Ω) (h0 := D.toSeqDom.Ω_zero) (h1 := D.toSeqDom.Ω_succ) (h2 := D.toSeqDom.Ω_top) (h3 := D.toSeqDom.cubes) (h4 := D.toSeqDom.sep) (rootBases Φ.c.minimiser Φ.c.hr Φ.c.hG Φ.nb Φ.ρ.Kreg Φ.ρ.reg Φ.D₀) r hr

/-- **The open classes of the second family do not depend on the domains of the reference sequence.** -/
theorem openOver_withSeq (hD : Φ.SeqAgree D) {m : ℕ} (hm : m ≤ C.k) : ((Φ.withSeq D).openOver Rf m : RealPairSets Φ.D₀.toSeqDom N) = Φ.openOver Rf m := by
  funext X
  ext p
  refine and_congr (iff_of_eq (congrArg (fun 𝒪 : RealPairSets Φ.D₀.toSeqDom N => p ∈ 𝒪 X)
    (pairClass_setDomains (S := Φ.D₀.toSeqDom) (R' := D.toSeqDom.R) (hR' := D.toSeqDom.one_le_R) (Ω' := D.toSeqDom.Ω) (h0 := D.toSeqDom.Ω_zero) (h1 := D.toSeqDom.Ω_succ) (h2 := D.toSeqDom.Ω_top) (h3 := D.toSeqDom.cubes) (h4 := D.toSeqDom.sep) Φ.Q₀ (Φ.withSeq D).Q₀ rfl
      (min Φ.c.ᾱ₀ Φ.c.ᾱ₁) (Φ.collected Rf) m))) (exists_congr fun A' => (hD.agree m hm hD.pos₀.le hD.pos₁ le_rfl le_rfl X p.1 p.2 A').symm)

/-- **The families of `𝐑`-terms of the construction are the same.** -/
theorem IsRFamily.withSeq {j : ℕ} {hj : j ≤ C.k} {R : RTermFamily N (C.pi j hj)} (h : Φ.IsRFamily hj R) (D : DomainSeq C.toScales C.eM C.eM_le_mT Φ.R₁) :
    (Φ.withSeq D).IsRFamily hj R :=
  ⟨h.bounded, h.openDomains, h.conj_mem, h.real,
    RTermFamily.IsDefinedOnJoined.changeDomains (S := Φ.D₀.toSeqDom) (R' := D.toSeqDom.R) (hR' := D.toSeqDom.one_le_R) (Ω' := D.toSeqDom.Ω) (h0 := D.toSeqDom.Ω_zero) (h1 := D.toSeqDom.Ω_succ) (h2 := D.toSeqDom.Ω_top) (h3 := D.toSeqDom.cubes) (h4 := D.toSeqDom.sep) (Q := Φ.Q₀) (𝓡 := Φ.roots) (𝓡' := (Φ.withSeq D).roots) (toSeq_mem_roots (Φ.withSeq D) Φ.D₀) h.defined⟩

/-- **The terms of a density are defined at the moved pairs over the other reference sequence.** -/
theorem isDefinedOnMoves_withSeq {t : CoreTerm C G n} {hn : n ≤ C.k} {𝔉 : Set (ScaleForms N (SequenceAverages.N0 Φ.D₀.toSeqDom))}
    (h : t.IsDefinedOnMoves Φ.c Φ.D₀ hn Φ.Q₀ Φ.ρ Φ.roots Φ.Da Φ.θmv Φ.τr 𝔉) :
    t.IsDefinedOnMoves Φ.c D hn (Φ.withSeq D).Q₀ Φ.ρ (Φ.withSeq D).roots Φ.Da Φ.θmv Φ.τr 𝔉 := fun i hi => by
  obtain ⟨lam, hlam, h1⟩ := h i hi
  have h2 : t.IsDefinedAt Φ.c D hn Φ.Q₀ Φ.ρ Φ.roots Φ.Da Φ.θmv Φ.τr 𝔉 i lam := h1.of_seq
  refine ⟨lam, hlam, h2.1, fun fl hfl hl p n' hn' P Ω hΩ 𝔄 hJ hR hA hreg => ?_⟩
  exact h2.2 fl hfl hl p n' hn'
    (P.toSeq D Φ.D₀) Ω hΩ 𝔄
    (PairData.IsJoined.changeDomains (S := D.toSeqDom) (R' := Φ.D₀.toSeqDom.R) (hR' := Φ.D₀.toSeqDom.one_le_R) (Ω' := Φ.D₀.toSeqDom.Ω) (h0 := Φ.D₀.toSeqDom.Ω_zero) (h1 := Φ.D₀.toSeqDom.Ω_succ) (h2 := Φ.D₀.toSeqDom.Ω_top) (h3 := Φ.D₀.toSeqDom.cubes) (h4 := Φ.D₀.toSeqDom.sep) (Q := (Φ.withSeq D).Q₀) (Q' := Φ.Q₀) (𝓡 := (Φ.withSeq D).roots) (𝓡' := Φ.roots) rfl rfl
      (toSeq_mem_roots (Φ.withSeq D) Φ.D₀) hJ)
    (PairData.HasRoom.changeDomains (S := D.toSeqDom) (R' := Φ.D₀.toSeqDom.R) (hR' := Φ.D₀.toSeqDom.one_le_R) (Ω' := Φ.D₀.toSeqDom.Ω) (h0 := Φ.D₀.toSeqDom.Ω_zero) (h1 := Φ.D₀.toSeqDom.Ω_succ) (h2 := Φ.D₀.toSeqDom.Ω_top) (h3 := Φ.D₀.toSeqDom.cubes) (h4 := Φ.D₀.toSeqDom.sep) (Q := (Φ.withSeq D).Q₀) (Q' := Φ.Q₀) rfl hR)
    (fun q hq => ⟨(hA q hq).bond, (hA q hq).plaq⟩) ⟨hreg.plaq, hreg.current⟩

/-- **The boundary terms of the last scale are defined at the pairs of the larger set over the other reference sequence.** -/
theorem isDefinedLast_withSeq {t : CoreTerm C G (n + 1)} {hn : n + 1 ≤ C.k} {𝔉 : Set (ScaleForms N (SequenceAverages.N0 Φ.D₀.toSeqDom))}
    (h : t.IsDefinedLast Φ.c Φ.D₀ hn Φ.Q₀ Φ.ρ Φ.roots Φ.τr 𝔉) : t.IsDefinedLast Φ.c D hn (Φ.withSeq D).Q₀ Φ.ρ (Φ.withSeq D).roots Φ.τr 𝔉 := fun X hX =>
  ⟨(h X hX).1, fun fl hfl hl p P hj hΩ hPX hJ hreg => (h X hX).2 fl hfl hl p (P.toSeq D Φ.D₀) hj hΩ hPX
    (PairData.IsJoined.changeDomains (S := D.toSeqDom) (R' := Φ.D₀.toSeqDom.R) (hR' := Φ.D₀.toSeqDom.one_le_R) (Ω' := Φ.D₀.toSeqDom.Ω) (h0 := Φ.D₀.toSeqDom.Ω_zero) (h1 := Φ.D₀.toSeqDom.Ω_succ) (h2 := Φ.D₀.toSeqDom.Ω_top) (h3 := Φ.D₀.toSeqDom.cubes) (h4 := Φ.D₀.toSeqDom.sep) (Q := (Φ.withSeq D).Q₀) (Q' := Φ.Q₀) (𝓡 := (Φ.withSeq D).roots) (𝓡' := Φ.roots) rfl rfl
      (toSeq_mem_roots (Φ.withSeq D) Φ.D₀) hJ) ⟨hreg.plaq, hreg.current⟩⟩

/-- **The properties of a fresh density do not depend on the domains of the reference sequence.** -/
theorem IsFresh.withSeq {hk : n < C.k} {ϱ : Density C G (n + 1)} (h : Φ.IsFresh hk Rf ϱ) (D : DomainSeq C.toScales C.eM C.eM_le_mT Φ.R₁) : (Φ.withSeq D).IsFresh hk Rf ϱ :=
  { h with
    rTerm_defined := h.rTerm_defined.imp fun _ hr =>
      RTermFamily.IsDefinedOnJoined.changeDomains (S := Φ.D₀.toSeqDom) (R' := D.toSeqDom.R) (hR' := D.toSeqDom.one_le_R) (Ω' := D.toSeqDom.Ω) (h0 := D.toSeqDom.Ω_zero) (h1 := D.toSeqDom.Ω_succ) (h2 := D.toSeqDom.Ω_top) (h3 := D.toSeqDom.cubes) (h4 := D.toSeqDom.sep) (Q := Φ.Q₀) (𝓡 := Φ.roots) (𝓡' := (Φ.withSeq D).roots) (toSeq_mem_roots (Φ.withSeq D) Φ.D₀) hr
    defined := fun ℓ => isDefinedLast_withSeq (Φ := Φ) (D := D) (h.defined ℓ) }

/-- **The class of the densities does not depend on the domains of the reference sequence.** -/
theorem IsStepDensity.withSeq {ϱ : Density C G n} (h : Φ.IsStepDensity Rf ϱ) (hD : Φ.SeqAgree D) : (Φ.withSeq D).IsStepDensity Rf ϱ where
  le_k := h.le_k
  isDensity := h.isDensity
  coupling_eq := h.coupling_eq
  coefficient j hj h1 := (h.coefficient j hj h1).withSeq hD
  coefficientC j hj h1 := (h.coefficientC j hj h1).withSeq hD
  rTerms_eq := h.rTerms_eq
  rFamilies j hj h1 h2 := (h.rFamilies j hj h1 h2).withSeq D
  second j hj h1 h2 := by
    have e : torusOver D hj ((Φ.withSeq D).openOver Rf j) = torusOver Φ.D₀ hj (Φ.openOver Rf j) :=
      congrArg (fun 𝒪 : RealPairSets Φ.D₀.toSeqDom N => torusOver Φ.D₀ hj 𝒪) (openOver_withSeq hD hj)
    exact e ▸ h.second j hj h1 h2
  second_sum j hj h1 := by
    have e : torusOver D hj ((Φ.withSeq D).openOver Rf (j + 1)) = torusOver Φ.D₀ hj (Φ.openOver Rf (j + 1)) :=
      congrArg (fun 𝒪 : RealPairSets Φ.D₀.toSeqDom N => torusOver Φ.D₀ hj 𝒪) (openOver_withSeq hD hj)
    exact e ▸ h.second_sum j hj h1
  stateLocal := h.stateLocal
  integrable := h.integrable
  weight_one := h.weight_one
  countable := h.countable
  confined := h.confined
  nested := h.nested
  axial := h.axial
  regularLayers := h.regularLayers
  fluct_mem := h.fluct_mem
  rTerms_defined ℓ i hi := (h.rTerms_defined ℓ i hi).imp fun _ hr =>
    RTermFamily.IsDefinedOnJoined.changeDomains (S := Φ.D₀.toSeqDom) (R' := D.toSeqDom.R) (hR' := D.toSeqDom.one_le_R) (Ω' := D.toSeqDom.Ω) (h0 := D.toSeqDom.Ω_zero) (h1 := D.toSeqDom.Ω_succ) (h2 := D.toSeqDom.Ω_top) (h3 := D.toSeqDom.cubes) (h4 := D.toSeqDom.sep) (Q := Φ.Q₀) (𝓡 := Φ.roots) (𝓡' := (Φ.withSeq D).roots) (toSeq_mem_roots (Φ.withSeq D) Φ.D₀) hr
  defined ℓ := isDefinedOnMoves_withSeq (Φ := Φ) (D := D) (h.defined ℓ)
  evalFamilies ℓ _ _ D' hn hΩ lam Ωb r fl p φ hφ := h.evalFamilies ℓ D' hn hΩ lam Ωb r fl p φ
    (EvalFamilyIn.changeDomains (S := D.toSeqDom) (R' := Φ.D₀.toSeqDom.R) (hR' := Φ.D₀.toSeqDom.one_le_R) (Ω' := Φ.D₀.toSeqDom.Ω) (h0 := Φ.D₀.toSeqDom.Ω_zero) (h1 := Φ.D₀.toSeqDom.Ω_succ) (h2 := Φ.D₀.toSeqDom.Ω_top) (h3 := Φ.D₀.toSeqDom.cubes) (h4 := Φ.D₀.toSeqDom.sep) (Q := (Φ.withSeq D).Q₀) (𝓡 := (Φ.withSeq D).roots) (𝓡' := Φ.roots) (toSeq_mem_roots (Φ.withSeq D) Φ.D₀) hφ)

/-- **The conclusion of the step does not depend on the domains of the reference sequence.** -/
theorem StepHoldsWith.of_withSeq {hk : n < C.k} {ϱ : Density C G n} (hD : Φ.SeqAgree D) {E Ec : (hj : n + 1 ≤ C.k) → RegularFamily N (C.pi (n + 1) hj) (C.cells (n + 1) hj)}
    {Rf' : ∀ j (hj : j ≤ C.k), RTermFamily N (C.pi j hj)} (h : (Φ.withSeq D).StepHoldsWith hk Rf ϱ E Ec Rf') : Φ.StepHoldsWith hk Rf ϱ E Ec Rf' := by
  obtain ⟨hk₀, h1, ⟨β, hβ⟩, ⟨βc, hβc⟩, H⟩ := h
  refine ⟨hk₀, h1, ⟨β, hβ.withSeq hD.symm⟩, ⟨βc, hβc.withSeq hD.symm⟩, fun β βc hb hbc => ?_⟩
  obtain ⟨ϱ', h2, h3, h4, h5, h6⟩ := H β βc (hb.withSeq hD) (hbc.withSeq hD)
  exact ⟨ϱ', h2, h3.withSeq hD.symm, h4.withSeq Φ.D₀, h5, h6⟩

end StepFrame

end CoreLean.WilsonLoop

end
