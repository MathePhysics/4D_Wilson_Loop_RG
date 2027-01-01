module

public import CoreLean.WilsonLoop.Core.ClassAgreement
public import CoreLean.WilsonLoop.Core.CoverGridMap
public import CoreLean.WilsonLoop.Proof.DomainSeqCover
public import CoreLean.WilsonLoop.Proof.HistoryRunAgreement

/-!
# Agreement of regular terms on small domains of a cover

## Main statements

* `RegularFamily.Agrees.eq_of_smallIn` compares the terms on a small domain and its
  projection, at pairs in the two specified sets.
* `StepFrame.FamiliesAgree.agreeOnSmallDomains` gives the first family's agreement at
  common radii. The classes can be given on the reference sequences of the steps.
* `StepFrame.FamiliesAgree.regularC_eq_of_smallIn` compares the second family on the
  open classes on both tori; `StepFrame.FamiliesAgree.agreeOnClasses` is this comparison as
  `Cover.AgreeOnClasses`.
* `HistoryRun.MatchingStep.agreeOnSmallDomains_of_lt` applies this to fresh entries of runs
  on two ordered covers. `HistoryRun.MatchingStep.agreeOnSmallDomains` is the consecutive case.
* `HistoryRun.agreeOnSmallDomains_fresh` needs only the choices at the steps up to that order.

## Implementation notes

The covering goes from the larger torus to the smaller. To use the forward comparison
of the step families, lift the projected fine sites back into the given domain using
the integer box of the covering grid map. The shift vector is zero, so every grid
divisibility condition holds.

## References

[WL] `lem:infinite-volume`(ii), Core `def:grid-maps`(i), `eq:small-domain-agreement`,
`thm:step-density`(iii), Supplement `lem:cell-identity`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.Cover

open Lattices SeqDom

/-- The covering map sends each site of the scale-`j` lattice to a site of the same scale
on the base torus (Core `eq:small-domain-agreement`). -/
theorem torCovT_mem_TL {S S' : SeqDom} {d j : ℕ} (hc : IsCover S S' d)
    {z : Tor (ellT S'.L S'.mT)} (hz : z ∈ S'.TL j) :
    torCovT (coverMul hc) z ∈ S.TL j := by
  have hsp : sp S'.L S'.k j = sp S.L S.k j := by rw [hc.hL, hc.hk]
  intro μ
  obtain ⟨r, hr⟩ := hz μ
  rw [hsp] at hr
  exact ⟨r, congrArg (torCov (coverMul hc)) hr⟩

end CoreLean.Cover

namespace CoreLean.WilsonLoop

open Set Lattices SeqDom RetainedSmallField RetainedVariational Cover GridMaps

variable {N : ℕ} [NeZero N] {d j : ℕ}

section Covering

variable {S S' : SeqDom} {X' : Set (Tor (ellT S'.L S'.mT))}

/-- On a small union of cubes the covering has a section into the given lift.
For a proper cover the section is a shift of the projected fine sites
for any grid spacing (Core `def:grid-maps`(i), `eq:small-domain-agreement`). -/
theorem exists_localShift_of_smallIn (hc : IsCover S S' d) (hd : 0 < d)
    (hX' : IsCubeUnion S' (gridSide S' (S'.L ^ S'.mM) j) X')
    (hsm : SmallIn (ellT S'.L S'.mT) (ellT S.L S.mT) X')
    {n n' : ℕ} (e : n = SequenceAverages.N0 S) (e' : n' = SequenceAverages.N0 S')
    (a : ℕ) :
    ∃ τ : LocalShift n n' a (Site.cast e.symm '' fineSet S (torCovT (coverMul hc) '' X')),
      ∀ x ∈ fineSet S' X',
        (τ.map ((criticalRegularPeriodReduction (coverDvd hc 0) x).cast e.symm)).cast e' = x := by
  subst n n'
  obtain ⟨g, -, hg⟩ := hc.exists_gridMap (n := j) hX' hsm
  have hne : SequenceAverages.N0 S < SequenceAverages.N0 S' := by
    rw [SequenceAverages.N0_eq, SequenceAverages.N0_eq, hc.hL, hc.hk, hc.hmT]
    exact Nat.mul_lt_mul_of_pos_left
      (Nat.pow_lt_pow_right (lt_of_lt_of_le (by decide) S.three_le_L) (by omega)) (by decide)
  have hgid : g.isId = false := Bool.eq_false_iff.2 fun h ↦ hne.ne (g.id_spec h).1.symm
  let p := criticalRegularPeriodReduction (coverDvd hc 0)
  have hinj := g.injOn
  rw [hg] at hinj
  let f := Function.invFunOn p (fineSet S' X')
  have hf : LeftInvOn f p (fineSet S' X') :=
    hinj.leftInvOn_invFunOn
  rw [← fineSet_cover hc]
  refine ⟨{
    lift := fun y ↦ g.lift (f y)
    v := 0
    corner := g.corner
    side := g.side
    lift_spec := ?_
    lift_box := ?_
    side_lt := (g.side_lt hgid).symm
    dvd := fun _ ↦ dvd_zero _
  }, ?_⟩
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩ μ
    change (g.lift (f (p x)) μ : ZMod _) = p x μ
    rw [hf hx]
    change _ = ZMod.castHom (coverDvd hc 0) _ (x μ)
    rw [← g.lift_spec hgid x hx μ, map_intCast]
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩ μ
    exact g.lift_box hgid _ (Function.invFunOn_apply_mem hx) μ
  · intro x hx
    funext μ
    change ((g.lift (f (p x)) μ + 0 : ℤ) : ZMod _) = x μ
    rw [hf hx, add_zero, g.lift_spec hgid x hx μ]

omit [NeZero N] in
/-- Correspondence of a pair and its pull-back along a section of the covering
(Core `eq:small-domain-agreement`). -/
private theorem pairCorrOn_pullPair (hc : IsCover S S' d)
    (τ : GridMap S S' j (fineSet S (torCovT (coverMul hc) '' X'))) (hσ : τ.σ = 1)
    (hτ : ∀ x ∈ fineSet S' X', τ.map (criticalRegularPeriodReduction (coverDvd hc 0) x) = x)
    (q : RetainedSmallField.PairOn (N := N) S (torCovT (coverMul hc) '' X')) :
    PairCorrOn τ q (pullPair hc X' q) := by
  intro μ x h h'
  obtain ⟨y, hy, rfl⟩ := (fineSet_cover hc X').ge h.1
  have H := hτ y hy
  revert h'
  rw [hσ, Equiv.Perm.one_apply, H]
  intro h'
  exact ⟨configValue_on S q.1 h, formValue_on S q.2 h⟩

end Covering

section Pairs

variable {C : CubeSystem} {r : ℕ} [NeZero r] {B : DomainSeq C.toScales C.eM C.eM_le_mT r}
  {hj : j + 1 ≤ C.k} {X : Set (Tor (ellT C.L C.mT))}
  {q : RetainedSmallField.PairOn (N := N) B.toSeqDom X}

omit [NeZero N] in
/-- Read a pair of a domain on any presentation by its cubes (Core `def:localisation`,
`def:regular-terms`). The fine sites determine the set of cubes. -/
theorem CubeSystem.mem_of_mem_domainPairs {𝒮 : PairSets N (C.pi (j + 1) hj)}
    (hq : q ∈ C.domainPairs B hj 𝒮 X) (hX : IsLocDomain B.toSeqDom (j + 1) X)
    (F : Finset (C.pi (j + 1) hj).Idx) (hF : fineSet B.toSeqDom X =
      Site.cast B.size_eq_N0 '' ((C.pi (j + 1) hj).unionSites F : Set (Site C.size))) :
    (pairOnEquiv hF).symm q ∈ 𝒮 F := by
  have hi : Function.Injective (Site.cast B.size_eq_N0) := fun _ _ h ↦ (Site.cast_inj _).1 h
  have h : F = B.domainCubes hj X := by
    apply CubeGrid.unionSites_injective
    apply Finset.coe_injective
    apply Set.image_injective.2 hi
    exact hF.symm.trans (fineSet_eq_cast_unionSites_domainCubes hX)
  subst F
  exact hq hX

omit [NeZero N] in
/-- A pair over a supported configuration belongs to the corresponding lattice class
(Core `def:derived-terms`). -/
theorem CubeSystem.mem_domainPairs_torusOver {𝔒 : RealPairSets B.toSeqDom N}
    (hq : q ∈ pairsOver (S := B.toSeqDom) 𝔒 X) :
    q ∈ C.domainPairs B hj (overPairs (torusOver B hj 𝔒)) X := by
  intro hX
  obtain ⟨U, hU⟩ := hq
  have he := fineSet_eq_cast_unionSites_domainCubes (hn := hj) hX
  obtain ⟨V, hV⟩ := exists_config_of_supported he U
  exact ⟨V, (mem_torusOver_iff (B.toTorus_unionSites_domainCubes hj hX).symm he hV).2 hU⟩

end Pairs

/-- The equality of Core `eq:small-domain-agreement` at a pair and its pull-back
in the sets compared by `RegularFamily.Agrees`. These sets can depend on the domain. -/
theorem RegularFamily.Agrees.eq_of_smallIn {C C' : CubeSystem} {r r' : ℕ} [NeZero r] [NeZero r']
    {B : DomainSeq C.toScales C.eM C.eM_le_mT r}
    {B' : DomainSeq C'.toScales C'.eM C'.eM_le_mT r'}
    {hj : j + 1 ≤ C.k} {hj' : j + 1 ≤ C'.k}
    {E : ∀ i, ∀ hi : i ≤ C.k, RegularFamily N (C.pi i hi) (C.cells i hi)}
    {E' : ∀ i, ∀ hi : i ≤ C'.k, RegularFamily N (C'.pi i hi) (C'.cells i hi)}
    {𝒮 : PairSets N (C.pi (j + 1) hj)} {𝒮' : PairSets N (C'.pi (j + 1) hj')} {a : ℕ}
    (ha : (E (j + 1) hj).Agrees (E' (j + 1) hj') 𝒮 𝒮' a)
    (hc : IsCover B.toSeqDom B'.toSeqDom d) (hd : 0 < d)
    {X' : Set (Tor (ellT C'.L C'.mT))} (hX' : IsLocDomain B'.toSeqDom (j + 1) X')
    (hsm : SmallIn (ellT C'.L C'.mT) (ellT C.L C.mT) X')
    {z' : Tor (ellT C'.L C'.mT)} (hz' : z' ∈ B'.toSeqDom.TL (j + 1) ∩ X')
    {q : RetainedSmallField.PairOn (N := N) B.toSeqDom (torCovT (coverMul hc) '' X')}
    (hq : q ∈ C.domainPairs B hj 𝒮 (torCovT (coverMul hc) '' X'))
    (hq' : pullPair hc X' q ∈ C'.domainPairs B' hj' 𝒮' X') :
    regularTermFamily B' E' (j + 1) X' (pullPair hc X' q) z' =
      regularTermFamily B E (j + 1) (torCovT (coverMul hc) '' X') q
        (torCovT (coverMul hc) z') := by
  obtain ⟨τ, hτ⟩ := exists_localShift_of_smallIn hc hd hX'.isCubeUnion hsm
    B.size_eq_N0 B'.size_eq_N0 0
  have hsub : fineSet B.toSeqDom (torCovT (coverMul hc) '' X') ⊆
      Site.cast B.size_eq_N0 '' (Site.cast B.size_eq_N0.symm ''
        fineSet B.toSeqDom (torCovT (coverMul hc) '' X')) :=
    fun x hx ↦ ⟨_, ⟨x, hx, rfl⟩, Site.cast_cast_symm _ x⟩
  let g := τ.toGridMap B B' j (dvd_zero _) hsub
  have hinv : LeftInvOn g.map (criticalRegularPeriodReduction (coverDvd hc 0))
      (fineSet B'.toSeqDom X') := fun x hx ↦ hτ x hx
  have himg : g.map '' fineSet B.toSeqDom (torCovT (coverMul hc) '' X') =
      fineSet B'.toSeqDom X' :=
    (congrArg (Set.image g.map) (fineSet_cover hc X').symm).trans hinv.image_image
  have hz₀ := SignedPerm.TL_anti B'.toSeqDom (Nat.zero_le _) hz'.1
  obtain ⟨x, rfl⟩ := (show z' ∈ range B'.toSeqDom.ef from
    (range_emb B'.toSeqDom.Lpos (SequenceAverages.N0_eq B'.toSeqDom)).symm ▸ hz₀)
  have hx : x ∈ fineSet B'.toSeqDom X' := hz'.2
  have hp := torCovT_mem_TL hc hz'.1
  rw [ef_cover hc] at hp ⊢
  have H := regularTermFamily_shift (D₁ := B) (D₂ := B') (E₁ := E) (E₂ := E')
    (n := j) (hd := dvd_zero _) (h₀ := hsub) τ hc.hL le_rfl hj hj' (dvd_zero _) ha
    (hc.isLocDomain_image hX') hsub hX' himg (red_mem_fineSet hc hx) hp
    (pairCorrOn_pullPair hc g rfl (fun _ hy ↦ hinv hy) q)
    (CubeSystem.mem_of_mem_domainPairs hq (hc.isLocDomain_image hX'))
    (CubeSystem.mem_of_mem_domainPairs hq' hX')
  rw [show g.map (criticalRegularPeriodReduction (coverDvd hc 0) x) = x from hinv hx] at H
  exact H

variable {G : GaugeGroup N} [CompactSpace G.carrier]

namespace StepFrame

/-- Membership in the first family's space on the original frame, using the classes
on the step sequence (Core `thm:step-density`(iii)). -/
theorem SeqAgree.mem_regularPairs {C : CubeSystem} {Φ : StepFrame C G}
    {B : DomainSeq C.toScales C.eM C.eM_le_mT Φ.R₁}
    (hs : Φ.SeqAgree B) (hB : (Φ.withSeq B).HasClass) {hj : j ≤ C.k}
    {X : Set (Tor (ellT C.L C.mT))} (hX : IsLocDomain Φ.D₀.toSeqDom j X)
    {F : Finset (C.pi j hj).Idx} (hF : fineSet Φ.D₀.toSeqDom X =
      Site.cast Φ.D₀.size_eq_N0 '' ((C.pi j hj).unionSites F : Set (Site C.size)))
    {q : RetainedSmallField.PairOn (N := N) Φ.D₀.toSeqDom X}
    (hq : q ∈ pairSpace₂ Φ.Q₀ j X Φ.c.ᾱ₀ Φ.c.ᾱ₁) :
    (pairOnEquiv hF).symm q ∈ Φ.Sp.regularPairs Φ.c j hj F := by
  obtain ⟨U, A, hq⟩ := hq
  have hrep := (hs.agree j hj hs.pos₀.le hs.pos₁ le_rfl le_rfl X q U A).1 hq
  exact (hB.mem_regularPairs (hj := hj) (F := F) (q := q) hX hF ⟨U, A, hrep⟩).1

variable {C : CubeSystem} {m m' : ℕ} {h : C.mT ≤ m} {h' : C.mT ≤ m'}
  {Φ : StepFrame (C.onTorus m h) G} {Φ' : StepFrame (C.onTorus m' h') G}
  {R : ∀ i (hi : i ≤ C.k), RTermFamily N ((C.onTorus m h).pi i hi)}
  {R' : ∀ i (hi : i ≤ C.k), RTermFamily N ((C.onTorus m' h').pi i hi)}
  {D : DensityCouplings N (C.onTorus m h)} {D' : DensityCouplings N (C.onTorus m' h')}

/-- The first family in [WL] `lem:infinite-volume`(ii), assuming the comparison
of Core `thm:step-density`(iii). Sequence agreement and the classes on each step
sequence are assumed here (expected from `thm:step-density`).
This gives Core `eq:small-domain-agreement` for any common radii up to those of both frames. -/
theorem FamiliesAgree.agreeOnSmallDomains {n : ℕ} (ha : Φ.FamiliesAgree Φ' n R R' D D')
    (hj : j + 1 ≤ C.k) (hjn : j + 1 ≤ n)
    (hc : IsCover Φ.D₀.toSeqDom Φ'.D₀.toSeqDom d) (hd : 0 < d)
    (hs : Φ.SeqAgree (Φ.atStep hj).D₀) (hs' : Φ'.SeqAgree (Φ'.atStep hj).D₀)
    (hb : (Φ.atStep hj).HasClass) (hb' : (Φ'.atStep hj).HasClass)
    {α₀ α₁ : ℝ} (h₀ : α₀ ≤ Φ.c.ᾱ₀) (h₁ : α₁ ≤ Φ.c.ᾱ₁)
    (h₀' : α₀ ≤ Φ'.c.ᾱ₀) (h₁' : α₁ ≤ Φ'.c.ᾱ₁) :
    AgreeOnSmallDomains hc Φ.Q₀ Φ'.Q₀ (j + 1) α₀ α₁
      (regularTermFamily Φ.D₀ D.E (j + 1)) (regularTermFamily Φ'.D₀ D'.E (j + 1)) := by
  intro X' hX' hsm
  have hX := hc.isLocDomain_image hX'
  refine ⟨hX, fun z' hz' q hq hq' ↦ ?_⟩
  exact (ha.regular _ hj (Nat.succ_pos j) hjn).eq_of_smallIn
    (B := Φ.D₀) (B' := Φ'.D₀) (E := D.E) (E' := D'.E) hc hd hX' hsm hz'
    (fun hY ↦ hs.mem_regularPairs hb hY (CubeSystem.fineSet_eq_cast_unionSites_domainCubes hY)
      (RetainedSmallField.pairSpace_mono h₀ h₁ hq))
    (fun hY ↦ hs'.mem_regularPairs hb' hY (CubeSystem.fineSet_eq_cast_unionSites_domainCubes hY)
      (RetainedSmallField.pairSpace_mono h₀' h₁' hq'))

/-- Core `eq:small-domain-agreement` for the second family on the open classes
of Core `def:derived-terms`. The comparison `regularC` in Core `thm:step-density`(iii)
requires membership in these classes on both tori. Membership in `pairSpace₂` alone
does not supply the lower-scale conditions of `pairClass`. -/
theorem FamiliesAgree.regularC_eq_of_smallIn {n : ℕ} (ha : Φ.FamiliesAgree Φ' n R R' D D')
    (hj : j + 1 ≤ C.k) (hjn : j + 1 ≤ n)
    (hc : IsCover Φ.D₀.toSeqDom Φ'.D₀.toSeqDom d) (hd : 0 < d)
    {X' : Set (Tor (ellT C.L m'))} (hX' : IsLocDomain Φ'.D₀.toSeqDom (j + 1) X')
    (hsm : SmallIn (ellT C.L m') (ellT C.L m) X')
    {z' : Tor (ellT C.L m')} (hz' : z' ∈ Φ'.D₀.toSeqDom.TL (j + 1) ∩ X')
    {q : RetainedSmallField.PairOn (N := N) Φ.D₀.toSeqDom (torCovT (coverMul hc) '' X')}
    (hq : q ∈ pairsOver (S := Φ.D₀.toSeqDom) (Φ.openOver R (j + 1)) (torCovT (coverMul hc) '' X'))
    (hq' : pullPair hc X' q ∈ pairsOver (S := Φ'.D₀.toSeqDom) (Φ'.openOver R' (j + 1)) X') :
    regularTermFamily Φ'.D₀ D'.Ec (j + 1) X' (pullPair hc X' q) z' =
      regularTermFamily Φ.D₀ D.Ec (j + 1) (torCovT (coverMul hc) '' X') q
        (torCovT (coverMul hc) z') := by
  exact (ha.regularC _ hj (Nat.succ_pos j) hjn).eq_of_smallIn
    (B := Φ.D₀) (B' := Φ'.D₀) (E := D.Ec) (E' := D'.Ec) hc hd hX' hsm hz'
    (CubeSystem.mem_domainPairs_torusOver hq) (CubeSystem.mem_domainPairs_torusOver hq')

/-- **The second family agrees on the small domains at the pairs of the open classes** ([WL]
`lem:infinite-volume`(ii) for the second family, in the sense of Core `eq:small-domain-agreement`),
assuming the comparison of Core `thm:step-density`(iii). It is the agreement which the cell identity
in infinite volume asks for, Supplement `lem:cell-identity`(iii). -/
theorem FamiliesAgree.agreeOnClasses {n : ℕ} (ha : Φ.FamiliesAgree Φ' n R R' D D')
    (hj : j + 1 ≤ C.k) (hjn : j + 1 ≤ n)
    (hc : IsCover Φ.D₀.toSeqDom Φ'.D₀.toSeqDom d) (hd : 0 < d) :
    AgreeOnClasses hc (j + 1) (pairsOver (S := Φ.D₀.toSeqDom) (Φ.openOver R (j + 1)))
      (pairsOver (S := Φ'.D₀.toSeqDom) (Φ'.openOver R' (j + 1)))
      (regularTermFamily Φ.D₀ D.Ec (j + 1)) (regularTermFamily Φ'.D₀ D'.Ec (j + 1)) :=
  fun _ hX' hsm ↦ ⟨hc.isLocDomain_image hX',
    fun _ hz' _ hq hq' ↦ ha.regularC_eq_of_smallIn hj hjn hc hd hX' hsm hz' hq hq'⟩

end StepFrame

namespace ParameterConstants.TubeSetting.HistoryRun

section OrderedCovers

variable {L : ℕ} {PC : ParameterConstants L} {S : PC.TubeSetting} {a b : ℕ}
  {R : (S.cover a).HistoryRun G} {R' : (S.cover b).HistoryRun G} {hj : j < S.k}

/-- The reference sequence of a run on a larger cover covers that on a smaller one: the
periods of the tori of [WL] `lem:infinite-volume` differ by the factor `L ^ (b - a)`. -/
theorem isCover_of_le (R : (S.cover a).HistoryRun G) (R' : (S.cover b).HistoryRun G)
    (hab : a ≤ b) : IsCover R.Φ.D₀.toSeqDom R'.Φ.D₀.toSeqDom (b - a) :=
  S.cubeSystem.isCover_onTorus (a := a) (b := b) R.Φ.D₀ R'.Φ.D₀ hab

/-- Core `eq:small-domain-agreement` for the fresh first families on any two ordered covers
at the common radii ([WL] `lem:infinite-volume`(ii)). Matching steps and agreement at
the preceding order are assumed here (expected from Core `thm:step-density`(iii) and
[WL] `lem:infinite-volume`(ii), respectively). -/
theorem MatchingStep.agreeOnSmallDomains_of_lt
    (w : R.MatchingStep R' hj) (ha : R.Agree R' j hj.le) (hab : a < b)
    (hc : IsCover R.Φ.D₀.toSeqDom R'.Φ.D₀.toSeqDom (b - a)) :
    AgreeOnSmallDomains hc R.Φ.Q₀ R'.Φ.Q₀ (j + 1) R.Φ.c.ᾱ₀ R.Φ.c.ᾱ₁
      (regularTermFamily R.Φ.D₀ (R.run.fresh j hj).density.couplings.E (j + 1))
      (regularTermFamily R'.Φ.D₀ (R'.run.fresh j hj).density.couplings.E (j + 1)) := by
  have hf := freshAgree ha w.consts_eq w.left_matches w.right_matches
  exact hf.1.agreeOnSmallDomains hj le_rfl hc (Nat.sub_pos_of_lt hab)
    w.left.seqAgree w.right.seqAgree w.left.world.classes w.right.world.classes le_rfl le_rfl
    (congrArg StepConsts.ᾱ₀ w.consts_eq).ge (congrArg StepConsts.ᾱ₁ w.consts_eq).ge

/-- The first family in [WL] `lem:infinite-volume`(ii) at order `j + 1` on any two ordered
covers, in the sense of Core `eq:small-domain-agreement`. Matching steps through `j` and
compatible operations before `j` are assumed here (expected from Core `thm:step-density`
and `thm:r-operation`(iii)). -/
theorem agreeOnSmallDomains_fresh
    (R : (S.cover a).HistoryRun G) (R' : (S.cover b).HistoryRun G)
    (hab : a < b) (hm : ∀ i (hi : i ≤ j), R.HasMatchingStep R' (hi.trans_lt hj))
    (hop : ∀ i (hi : i < j), R.OperationAgrees R' (hi.trans hj)) :
    AgreeOnSmallDomains (isCover_of_le R R' hab.le) R.Φ.Q₀ R'.Φ.Q₀ (j + 1)
      R.Φ.c.ᾱ₀ R.Φ.c.ᾱ₁
      (regularTermFamily R.Φ.D₀ (R.run.fresh j hj).density.couplings.E (j + 1))
      (regularTermFamily R'.Φ.D₀ (R'.run.fresh j hj).density.couplings.E (j + 1)) := by
  obtain ⟨w⟩ := hm j le_rfl
  exact w.agreeOnSmallDomains_of_lt
    (R.agree_of_steps R' hj.le (fun i hi ↦ hm i hi.le) hop) hab _

end OrderedCovers

/-- Core `eq:small-domain-agreement` for the fresh first families on consecutive covers
at the common radii (Supplement `lem:cell-identity`). Matching steps and agreement at
the preceding order are assumed here (expected from Core `thm:step-density`(iii) and
[WL] `lem:infinite-volume`(ii), respectively). -/
theorem MatchingStep.agreeOnSmallDomains {L : ℕ} {PC : ParameterConstants L}
    {S : PC.TubeSetting} {m : ℕ} {R : (S.cover m).HistoryRun G}
    {R' : (S.cover (m + 1)).HistoryRun G} {hj : j < S.k}
    (w : R.MatchingStep R' hj) (ha : R.Agree R' j hj.le) :
    AgreeOnSmallDomains (S := R.Φ.D₀.toSeqDom) (S' := R'.Φ.D₀.toSeqDom) (d := 1)
      (S.cubeSystem.isCover_onTorus_succ (a := m) R.Φ.D₀ R'.Φ.D₀)
      R.Φ.Q₀ R'.Φ.Q₀ (j + 1) R.Φ.c.ᾱ₀ R.Φ.c.ᾱ₁
      (regularTermFamily R.Φ.D₀ (R.run.fresh j hj).density.couplings.E (j + 1))
      (regularTermFamily R'.Φ.D₀ (R'.run.fresh j hj).density.couplings.E (j + 1)) := by
  simpa only [Nat.add_sub_cancel_left] using
    w.agreeOnSmallDomains_of_lt ha m.lt_succ_self (isCover_of_le R R' m.le_succ)

end ParameterConstants.TubeSetting.HistoryRun

end CoreLean.WilsonLoop

end
