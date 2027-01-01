module

public import CoreLean.WilsonLoop.Core.StepDensityGaps
public import CoreLean.WilsonLoop.Core.StepSymmetric
public import CoreLean.WilsonLoop.Proof.CoreRunStepExports
public import CoreLean.WilsonLoop.Proof.FrameFirstFamily
public import CoreLean.WilsonLoop.Proof.RegularAlongTorusTotal

/-!
# The covariance of the second family of a step

Core `thm:collected-step`(i) gives the second family `𝐄^{(n+1)}_c` of a step as a family regular
along the open classes, with sums covariant along them (`def:derived-terms`(iv)). Here we bring this
into the form `DensityConstants.IsCovariantFamily`, which the sums over the cells use (Core
`lem:cell-energy`, Supplement `lem:cell-identity`): the total of the family at the minimal
configurations of the torus is invariant under the symmetries of the lattice, near `0`. For the
first family this is `StepFrame.exists_isCovariantFamily`.

## Main statements

* `StepFrame.isCovariantFamily_of_isRegularAlong`: a family regular along classes, with sums
  covariant along them, is a covariant family of the frame, if the classes contain the pairs of the
  minimal configurations for small data.
* `DerivedConstants.Good.exists_sameNumbers_of_eq`: good numbers read at an equal blocking factor.
* `StepWorld.exists_good_sameNumbers`: the numbers of a frame with a world are good.
* `TorusStep.smallMinimal_mem_overPairs`: the open classes of the new scale contain them.
* `TorusStep.isCovariantFamily_of_sumCovariant`: a family regular along the open classes of a torus
  step, with sums covariant along them, is covariant.
* `TorusStep.isCovariantFamily_Ec`, `StepFrame.IsStepFamilies.isCovariantFamily_Ec`: the second
  family of a step is covariant, if the sums of the collected `𝐑`-terms are.
* `StepFrame.IsStepFamilies.isCovariantFamily_Ec_of_isSymmetric`: it is covariant for a step of a
  symmetric density of the class.

## Implementation notes

For a bare frame the minimality of the orbit of the minimiser (`IsMinimalOrbit`) and the match of
its numbers with good numbers (`SameNumbers`, `βd ≤ βb`) are hypotheses, as for the first family.
Both hold for a frame with a world (`StepWorld.setting`, `StepWorld.exists_good_sameNumbers`), so
the statements on the steps do not assume them.

## References

* Core `def:regular-terms`(iv), `eq:regular-covariance`, `def:derived-terms`(iv),
  `lem:minimal-sums`(i), `thm:collected-step`(i), `thm:step-density`(ii).
* Supplement `lem:cell-identity`.
-/

public section

open Set Filter Topology
open scoped Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages RetainedSmallField RetainedVariational

/-- **Good numbers read at an equal blocking factor**: numbers which are those of good numbers at
the blocking factor `L' = L` are those of good numbers at `L`, with the same `βb`. -/
theorem _root_.CoreLean.RetainedSmallField.DerivedConstants.Good.exists_sameNumbers_of_eq {N : ℕ}
    [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {L L' : ℕ} {P₀ : DerivedConstants hG L'}
    (hP₀ : P₀.Good)
    (hL : L = L') {Q : DerivedConstants hG L} (hQ : Q.SameNumbers P₀) :
    ∃ P₁ : DerivedConstants hG L, P₁.Good ∧ Q.SameNumbers P₁ ∧ P₁.βb = P₀.βb := by
  subst hL
  exact ⟨P₀, hP₀, hQ, rfl⟩

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] [ConnectedSpace G.carrier]
  {C : CubeSystem}

/-- **A family regular along classes `𝒪` with covariant sums is a covariant family of the frame**
(Core `def:regular-terms`(iv), `eq:regular-covariance`), if the pairs of the minimal configurations
for small data lie in `𝒪`. The minimality of the orbit of the minimiser (expected from
`thm:minimiser`(ii)) and the match with the good numbers `P₀` (expected from the choice of the
constants in `thm:step-density`) are assumed here. -/
theorem StepFrame.isCovariantFamily_of_isRegularAlong (Φ : StepFrame C G)
    {P₀ : DerivedConstants Φ.Pd.setting.hG C.L} (hP₀ : P₀.Good)
    (hP : Φ.Pd.setting.consts.SameNumbers P₀) (hβd : Φ.Pd.βd ≤ P₀.βb) (hL : 28 ≤ C.L)
    (hK : Φ.c.minimiser.IsMinimalOrbit Φ.c.hr Φ.c.hG) {j : ℕ} {hj : j + 1 ≤ C.k}
    {E : RegularFamily N (C.pi (j + 1) hj) (C.cells (j + 1) hj)}
    {𝒪 : PairSetsOver N (C.pi (j + 1) hj)} {E₀ κ : ℝ} (hE : E.IsRegularAlong G 𝒪 E₀ κ)
    (hcov : E.SumCovariant Φ.c.hG hj Φ.c.a₀v (overPairs 𝒪))
    (hmem : ∃ ε > 0, ∀ U : Config N C.size,
      IsSmallMinimal C.seqDom Φ.c.hG (j + 1) hj Φ.Pd.setting.pair.P.aV0 ε
        (U.cast C.size_eq_N0) →
      ∀ X ∈ Cubes.domains (C.pi (j + 1) hj).num,
        PairOn.ofCurrent (C.spacing 0 : ℂ) Φ.c.hG ((C.pi (j + 1) hj).unionSites X) U ∈
          overPairs 𝒪 X) :
    Φ.c.IsCovariantFamily hj E := by
  intro h
  have : NeZero Φ.c.minimiser.R₂ := ⟨Φ.c.minimiser.R₂_pos.ne'⟩
  obtain ⟨ε, hε, hmem⟩ := hmem
  exact hE.eventually_torusTotal_fieldEquiv (P := Φ.Pd) Φ.c.minimiser.a₀v_pos hcov hε hmem hK
    (Φ.c.fits_torus hj) Φ.c.twentySeven_le_R₂ Φ.c.L_le_pow_eMc hP₀ hP hβd hL h

variable {Φ : StepFrame C G} {𝒲 : StepWorld Φ} {n : ℕ} {hk : n < C.k}
  {Rf : ∀ j (hj : j ≤ C.k), RTermFamily N (C.pi j hj)} {Dc : DensityCouplings N C}

omit [ConnectedSpace G.carrier] in
/-- **The numbers of the setting of the pairs of a world are good** (Core `thm:step-density`, the
choice of the constants): they are those of the good numbers of the world, read at the blocking
factor of the cube system. -/
theorem StepWorld.exists_good_sameNumbers (𝒲 : StepWorld Φ) :
    ∃ P₀ : DerivedConstants Φ.Pd.setting.hG C.L, P₀.Good ∧
      Φ.Pd.setting.consts.SameNumbers P₀ ∧ Φ.Pd.βd ≤ P₀.βb := by
  obtain ⟨P₀, hP₀, hP, hβ⟩ := DerivedConstants.Good.exists_sameNumbers_of_eq 𝒲.good 𝒲.L_eq
    (Q := Φ.Pd.setting.consts) 𝒲.numbers.P_eq
  exact ⟨P₀, hP₀, hP, (𝒲.numbers.βd_eq.trans_le 𝒲.βd_le).trans_eq hβ.symm⟩

namespace TorusStep

omit [ConnectedSpace G.carrier] in
/-- **The pairs of the minimal configurations for small data lie in the open classes** of the new
scale (Core `lem:minimal-sums`(i)): `TorusStep.smallMin_mem_openOver` in the coordinates of the cube
system. -/
theorem smallMinimal_mem_overPairs (𝒯 : TorusStep 𝒲 hk Rf Dc)
    (hRf : ∀ j (hj : j ≤ C.k), 1 ≤ j → j ≤ n → Φ.IsRFamily hj (Rf j hj)) :
    ∃ ε > 0, ∀ U : Config N C.size,
      IsSmallMinimal C.seqDom Φ.c.hG (n + 1) hk Φ.Pd.setting.pair.P.aV0 ε
        (U.cast C.size_eq_N0) →
      ∀ X ∈ Cubes.domains (C.pi (n + 1) hk).num,
        PairOn.ofCurrent (C.spacing 0 : ℂ) Φ.c.hG ((C.pi (n + 1) hk).unionSites X) U ∈
          overPairs (torusOver Φ.D₀ hk (Φ.openOver Rf (n + 1))) X := by
  obtain ⟨ε, hε, H⟩ := 𝒯.smallMin_mem_openOver hRf
  refine ⟨ε, hε, fun U hU X hX ↦ ?_⟩
  have hfine := Φ.D₀.ef_preimage_toTorus ((C.pi (n + 1) hk).unionSites X)
  have hpair := pairOnEquiv_symm_currentPair Φ.D₀ Φ.c.hG hfine U
  rw [show PairConcrete.aC Φ.D₀.toSeqDom = ((C.spacing 0 : ℝ) : ℂ) from
    congrArg _ Φ.D₀.a0_toSeqDom] at hpair
  have hX' := H (U.cast Φ.D₀.size_eq_N0) hU _ (isLocDomain_toTorus Φ.D₀ hk hX)
  obtain ⟨V, hV⟩ := exists_config_of_supported hfine
    (restrictSupport Φ.D₀.toSeqDom (fineSet Φ.D₀.toSeqDom _) (U.cast Φ.D₀.size_eq_N0))
  exact ⟨V, hpair ▸ (mem_torusOver_iff rfl hfine hV).2 hX'⟩

/-- **A family regular along the open classes of a torus step, with sums covariant along them, is
covariant** (Core `eq:regular-covariance`), if the earlier `𝐑`-families are families of the
frame. -/
theorem isCovariantFamily_of_sumCovariant (𝒯 : TorusStep 𝒲 hk Rf Dc)
    (hRf : ∀ j (hj : j ≤ C.k), 1 ≤ j → j ≤ n → Φ.IsRFamily hj (Rf j hj))
    {E : RegularFamily N (C.pi (n + 1) hk) (C.cells (n + 1) hk)} {E₀ κ : ℝ}
    (hE : E.IsRegularAlong G (torusOver Φ.D₀ hk (Φ.openOver Rf (n + 1))) E₀ κ)
    (hcov : E.SumCovariant Φ.c.hG hk Φ.c.a₀v
      (overPairs (torusOver Φ.D₀ hk (Φ.openOver Rf (n + 1))))) :
    Φ.c.IsCovariantFamily hk E := by
  obtain ⟨P₀, hP₀, hP, hβd⟩ := 𝒲.exists_good_sameNumbers
  exact Φ.isCovariantFamily_of_isRegularAlong hP₀ hP hβd 𝒲.classes.le_L
    𝒲.setting.isMinimalOrbit hE hcov (𝒯.smallMinimal_mem_overPairs hRf)

/-- **The second family of a torus step is covariant** (Core `thm:collected-step`(i), property (iv)
of `def:derived-terms`), if the earlier `𝐑`-families are families of the frame and the sums
of their collected terms are covariant. -/
theorem isCovariantFamily_Ec (𝒯 : TorusStep 𝒲 hk Rf Dc)
    (hRf : ∀ j (hj : j ≤ C.k), 1 ≤ j → j ≤ n → Φ.IsRFamily hj (Rf j hj))
    (hcol : Φ.CollectedCovariant hk Rf) :
    Φ.c.IsCovariantFamily hk 𝒯.Ec :=
  𝒯.isCovariantFamily_of_sumCovariant hRf (𝒯.Ec_isRegularAlong hRf)
    (𝒯.Ec_sumCovariant hRf hcol)

end TorusStep

/-- **The second of the families of a step is covariant** (Core `thm:step-density`(ii),
`thm:collected-step`(i), property (iv) of `def:derived-terms`), if the earlier `𝐑`-families are
families of the frame and the sums of their collected terms are covariant, over the torus sequence
of the step. -/
theorem StepFrame.IsStepFamilies.isCovariantFamily_Ec {K : StepConsts G}
    {Rf' : ∀ j (hj : j ≤ C.k), RTermFamily N (C.pi j hj)}
    {E Ec : (hj : n + 1 ≤ C.k) → RegularFamily N (C.pi (n + 1) hj) (C.cells (n + 1) hj)}
    (h : Φ.IsStepFamilies hk Rf K Dc E Ec Rf')
    (hRf : ∀ j (hj : j ≤ C.k), 1 ≤ j → j ≤ n → Φ.IsRFamily hj (Rf j hj))
    (hcol : (Φ.torusFrame hk).CollectedCovariant hk Rf) :
    Φ.c.IsCovariantFamily hk (Ec hk) := by
  obtain ⟨𝒲, -, 𝒯, -, hEc, -⟩ := h
  rw [hEc hk]
  exact 𝒯.isCovariantFamily_Ec (fun j hj h₁ h₂ ↦ (hRf j hj h₁ h₂).withSeq _) hcol

/-- **The second of the families of a step of a symmetric density is covariant** (Core
`thm:step-density`(ii), `thm:collected-step`(i), property (iv) of `def:derived-terms`): for a
density of the class which is symmetric (`StepFrame.IsSymmetric`), both over the torus sequence of
the step, the sums of the collected `𝐑`-terms are covariant (Core `lem:collected-terms`(iii)). -/
theorem StepFrame.IsStepFamilies.isCovariantFamily_Ec_of_isSymmetric {K : StepConsts G}
    {ϱ : Density C G n} {Rf' : ∀ j (hj : j ≤ C.k), RTermFamily N (C.pi j hj)}
    {E Ec : (hj : n + 1 ≤ C.k) → RegularFamily N (C.pi (n + 1) hj) (C.cells (n + 1) hj)}
    (h : Φ.IsStepFamilies hk Rf K ϱ.couplings E Ec Rf')
    (hϱ : (Φ.torusFrame hk).IsStepDensity Rf ϱ) (hs : (Φ.torusFrame hk).IsSymmetric Rf ϱ) :
    Φ.c.IsCovariantFamily hk (Ec hk) := by
  obtain ⟨𝒲, -, 𝒯, -, hEc, -⟩ := h
  rw [hEc hk]
  exact 𝒯.isCovariantFamily_Ec hϱ.rFamilies (hs.collectedCovariant 𝒲 hϱ)

end CoreLean.WilsonLoop
