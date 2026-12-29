module

public import CoreLean.SS4g
public import CoreLean.WilsonLoop.Core.MinimiserPairs
public import CoreLean.WilsonLoop.Core.MovedPairForms
public import CoreLean.WilsonLoop.Core.PairQuadAdmissible
public import CoreLean.WilsonLoop.Core.SequenceOperatorsCast
public import CoreLean.WilsonLoop.Lattice.ConfigCastGroup

/-!
# Our pairs as upstream's pairs, for the estimates of `prop:space-stability`(i)

Upstream proves the bounds of the second entry of the moved pair (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`, `prop:space-stability`(i):
`RetainedSmallField.Kprime_sup`, `Kprime_holder`, `pprime_sup`) for its pairs, which satisfy
`RetainedSmallField.PairConditions` on a set of the torus.  Upstream's conditions and ours
bound the plaquettes of both orientations, as the Core's `S_p`, so a representative of our
`def:pair-space` with the constants `(α₀, α₁, γ₀)` is, on the closed union of the cells of `X`, a
pair of upstream's with the same constants (`IsPairSpaceRep.pairConditions`), and upstream's
estimates apply.  This file provides the bridge and the passage of their conclusions back to our
lattice.

## Main statements

* `CoreLean.WilsonLoop.DomainSeq.pairBox_subset_toTorus`: upstream's box of a pair of sites lies
  in the closed union of the cells of `X` when the sites of our box hull lie in `X`.
* `CoreLean.WilsonLoop.holderBoundOn_D1_of_holder2On_le`: upstream's Hölder number of `D_U 𝐀`
  is a Hölder bound of ours.
* `CoreLean.WilsonLoop.norm_le_of_supInteriorOn_le`: upstream's supremum over the interior bonds
  bounds the form at our interior bonds.
* `CoreLean.WilsonLoop.IsPairSpaceRep.pairConditions`: our representatives are upstream's, with
  the same constants.
* `CoreLean.WilsonLoop.IsShiftOfSize.upstream_le`: the five numbers of `eq:shift-domain` as
  upstream's; `SecondEntryForms.IsOfSizeOn.upstream_supInteriorOn_le`, the bound of `p` as
  upstream's.
* `CoreLean.WilsonLoop.pMoved_cast_apply_cast`: upstream's form `p'` of the moved second entry is
  ours (`SecondEntryForms.move`).
* The transports of `D_U𝐀`, `D^*_U D_V 𝐀`, `D_U ψ` and of the remainder `𝐅(𝐔, 𝐀)`
  (`D1_cast_apply_cast`, `Ds2_D1_cast_apply_cast`, `D0_castₗ_apply_cast`,
  `currentRemainder_cast_apply_cast`).

## Implementation notes

* The transport lemmas of the differences belong in `Lattice/ConfigCast.lean`, next to `plaq_cast`
  (as `Dfw_cast` does); they are here because that module has about 545 downstream modules.

## References

* Core `prop:space-stability`(i), `def:pair-space`, `def:local-divergence-form`, `eq:holder`,
  `lem:current-expansion`.
-/

@[expose] public section

open Set Complex

open scoped Matrix.Norms.L2Operator Pointwise

noncomputable section

namespace CoreLean

variable {N n n' : ℕ}

namespace WilsonLoop

open Lattices LatticePaths SupportCont SequenceOperators RetainedGauge RetainedVariational
  RetainedSmallField

/-! ### Transports of the differences and of the remainder -/

section Cast

variable [NeZero n'] (h : n = n') (a : ℂ)

/-- `D_U 𝐀` of transported fields at a transported site is transported. -/
theorem D1_cast_apply_cast (U : Config N n) (A : Form1 N n) (μ ν : Fin 4) (x : Site n) :
    D1 a (U.cast h) (Form1.cast h A) μ ν (x.cast h) = D1 a U A μ ν x := by
  subst h
  rfl

/-- `D^*_U (D_V 𝐀)` of transported fields at a transported site is transported. -/
theorem Ds2_D1_cast_apply_cast (U V : Config N n) (A : Form1 N n) (μ : Fin 4) (x : Site n) :
    Ds2 a (U.cast h) (D1 a (V.cast h) (Form1.cast h A)) μ (x.cast h) = Ds2 a U (D1 a V A) μ x := by
  subst h
  rfl

/-- The remainder `𝐅(𝐔, 𝐀)` of `eq:current-expansion` of transported fields at a transported
site is transported. -/
theorem currentRemainder_cast_apply_cast {G : GaugeGroup N} (hG : G.LieInput) (U : Config N n)
    (A : Form1 N n) (μ : Fin 4) (x : Site n) :
    currentRemainder a hG (U.cast h) (Form1.cast h A) μ (x.cast h) =
      currentRemainder a hG U A μ x := by
  subst h
  rfl

/-- `D_U ψ` of transported fields at a transported site is transported. -/
theorem D0_castₗ_apply_cast (U : Config N n) (ψ : Form0 N n) (μ : Fin 4) (x : Site n) :
    D0 a (U.cast h) (Form0.castₗ h ψ) μ (x.cast h) = D0 a U ψ μ x := by
  subst h
  rfl

omit [NeZero n'] in
/-- The `0`-form of transported forms is the transported `0`-form. -/
theorem SecondEntryForms.cast_ψ_eq (F : SecondEntryForms N n) :
    (F.cast h).ψ = Form0.castₗ h F.ψ := by
  subst h
  rfl

end Cast

/-- **Upstream's form `p'` of the moved second entry is ours** (Core, the proof of
`prop:space-stability`(i)): upstream's `pMoved` of transported fields, read at a transported site,
is the form `p'` of `SecondEntryForms.move` at the spacing `a₀` of the sequence. -/
theorem pMoved_cast_apply_cast [NeZero N] [NeZero n] {S' : SeqDom}
    (h : n = SequenceAverages.N0 S') {G : GaugeGroup N} (hG : G.LieInput) (V W : Config N n)
    (F : SecondEntryForms N n) (A : Form1 N n) (ψ : Form0 N n) (μ : Fin 4) (x : Site n) :
    RetainedSmallField.pMoved S' hG (W.cast h) (V.cast h) (F.cast h).p (Form1.cast h A)
        (Form0.castₗ h ψ) μ (x.cast h) =
      (F.move (PairConcrete.aC S') hG V W A ψ).p μ x := by
  simp only [RetainedSmallField.pMoved, RetainedSmallField.Fcur_eq_currentRemainder]
  rw [SecondEntryForms.cast_p_apply_cast, Ds2_D1_cast_apply_cast, Ds2_D1_cast_apply_cast,
    D0_castₗ_apply_cast, D0_castₗ_apply_cast, currentRemainder_cast_apply_cast]
  rfl

/-! ### Upstream's numbers back on our lattice -/

section ReadBack

variable [NeZero n] {S' : SeqDom} {h : n = SequenceAverages.N0 S'} {X : Finset (Site n)}
  {X' : Set (Tor (ellT S'.L S'.mT))} (hX : fineSet S' X' = Site.cast h '' (X : Set (Site n)))

include hX in
/-- **Upstream's supremum over the interior bonds of `X'` bounds a form at the transported
interior bonds of `X`.** -/
theorem norm_le_of_supInteriorOn_le {p : Form1 N (SequenceAverages.N0 S')} {c : ℝ}
    (hp : supInteriorOn S' X' p ≤ c) {b : Fin 4 × Site n} (hb : b ∈ innerBondsIn X) :
    ‖p b.1 (b.2.cast h)‖ ≤ c :=
  (le_supOn (P := fun q : Fin 4 × Site (SequenceAverages.N0 S') ↦
      IsInteriorBond S' (fineSet S' X') q.1 q.2) (f := fun q ↦ ‖p q.1 q.2‖)
    (a := (b.1, b.2.cast h)) ((isInteriorBond_fineSet_cast_iff hX).2 hb)).trans hp

/-- **Upstream's Hölder number of `D_U 𝐀` is a Hölder bound of ours**: if upstream's Hölder
number (`holder2On`) on `X'` of the transported `D_U 𝐀`, along the transported configuration
`V`, is at most `c ≥ 0`, and upstream's box of every pair of sites whose box hull lies in `X` lies
in `X'`, then `c` is a Hölder bound of `D_U 𝐀` on `X` (`HolderBoundOn` with the cells `plaqCell`).
The components `μ = ν`, which upstream's number omits, vanish. -/
theorem holderBoundOn_D1_of_holder2On_le {a : ℂ} {U V : Config N n} {A : Form1 N n} {j : ℕ}
    {β c : ℝ} (hc : 0 ≤ c)
    (hgeo : ∀ μ ν x x', (∀ z ∈ boxHull (((squareOffsets μ ν : Finset (Fin 4 → ℤ)) : Set _) ∪
      (displacement x x' +ᵥ ((squareOffsets μ ν : Finset (Fin 4 → ℤ)) : Set _))), ofs x z ∈ X) →
      pairBox S' (squareOffsets μ ν) (squareOffsets_nonempty _ _) (x.cast h) (x'.cast h) ⊆ X')
    (hK : holder2On S' X' j (V.cast h) β (D1 a (U.cast h) (Form1.cast h A)) ≤ c) :
    HolderBoundOn V X X (S'.L ^ j) (fun i : Fin 4 × Fin 4 ↦ plaqCell i.1 i.2)
      (fun i ↦ D1 a U A i.1 i.2) c β := by
  subst h
  simp only [Site.cast_rfl] at hgeo
  rw [Config.cast_rfl, Form1.cast_rfl] at hK
  rw [plaqCell_eq_squareOffsets]
  refine HolderBoundOn.of_holderNormOn_le S'.Lpos hc hK fun i x x' hf _ hhull ↦
    ⟨fun hii ↦ hf ?_, hgeo i.1 i.2 x x' hhull⟩
  funext y
  simp [D1, hii]

end ReadBack

/-- **Upstream's box of a pair of sites lies over the cells of `X`** when the sites of our box
hull of the cells `O` at `x` and at `x'` lie in `X`: a point of the real box is within `a₀/2` of
an integer point of the box in every coordinate, which is a site of the hull. -/
theorem DomainSeq.pairBox_subset_toTorus {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R]
    (D : DomainSeq S e he R) {X : Finset (Site S.size)} {O : Finset (Fin 4 → ℤ)}
    (hO : O.Nonempty) {x x' : Site S.size}
    (hX : ∀ z ∈ boxHull ((O : Set (Fin 4 → ℤ)) ∪ (displacement x x' +ᵥ (O : Set (Fin 4 → ℤ)))),
      ofs x z ∈ X) :
    pairBox D.toSeqDom O hO (x.cast D.size_eq_N0) (x'.cast D.size_eq_N0) ⊆ S.toTorus X := by
  rintro w ⟨t, ht, rfl⟩
  set h := D.size_eq_N0
  have ha : 0 < SequenceAverages.a0 D.toSeqDom := SequenceAverages.a0_pos _
  set lo : Fin 4 → ℤ := fun ν ↦ min 0 (displacement x x' ν) + O.inf' hO (fun o ↦ o ν)
  set hi : Fin 4 → ℤ := fun ν ↦ max 0 (displacement x x' ν) + O.sup' hO (fun o ↦ o ν)
  have hd (ν : Fin 4) : ((x'.cast h) ν - (x.cast h) ν).valMinAbs = displacement x x' ν := by
    rw [← Pi.sub_apply, ← Site.cast_sub, Site.valMinAbs_cast_apply]
    rfl
  -- a point of the real box is within `a₀/2` of an integer point of the box
  have key (ν : Fin 4) : ∃ m : ℤ, (x ν).val + lo ν ≤ m ∧ m ≤ (x ν).val + hi ν ∧
      |t ν / SequenceAverages.a0 D.toSeqDom - m| ≤ 1 / 2 := by
    obtain ⟨h₁, h₂⟩ := ht ν
    simp only [hd, Site.val_cast_apply] at h₁ h₂
    obtain ⟨o, ho⟩ := hO
    have hlo : lo ν ≤ hi ν :=
      add_le_add min_le_max ((O.inf'_le (fun o ↦ o ν) ho).trans (O.le_sup' (fun o ↦ o ν) ho))
    refine exists_int_mem_Icc_abs_sub_le_half (by omega) ?_ ?_
    · rw [le_div_iff₀ ha]
      push_cast
      nlinarith
    · rw [div_le_iff₀ ha]
      push_cast
      nlinarith
  choose m hm using key
  set z : Fin 4 → ℤ := fun ν ↦ m ν - (x ν).val
  have hz : z ∈ boxHull ((O : Set (Fin 4 → ℤ)) ∪ (displacement x x' +ᵥ (O : Set (Fin 4 → ℤ)))) := by
    refine mem_boxHull_union_vadd_of_forall_mem_Icc hO fun ν ↦ ⟨?_, ?_⟩
    · have := (hm ν).1
      simp only [z, lo] at this ⊢
      omega
    · have := (hm ν).2.1
      simp only [z, hi] at this ⊢
      omega
  have hofs : ofs 0 m = ofs x z := by
    funext ν
    simp only [ofs, z, Pi.add_apply, Pi.zero_apply, zero_add]
    push_cast
    rw [ZMod.natCast_zmod_val]
    ring
  refine S.coe_mem_toTorus_of_abs_sub_le (y := m) (hofs ▸ hX z hz) fun ν ↦ ?_
  have hη : SequenceAverages.a0 D.toSeqDom = eta S.L S.k := by
    rw [D.a0_toSeqDom, S.eta_eq_spacing_zero]
  have e : t ν - eta S.L S.k * m ν =
      SequenceAverages.a0 D.toSeqDom * (t ν / SequenceAverages.a0 D.toSeqDom - m ν) := by
    rw [hη, mul_sub, mul_div_cancel₀ _ (hη ▸ ha).ne']
  rw [e, abs_mul, abs_of_pos ha, ← hη]
  linarith [mul_le_mul_of_nonneg_left (hm ν).2.2 ha.le]

/-! ### Our representatives as upstream's pairs -/

section Bridge

variable [NeZero N] {C : CubeSystem} {he : C.eM ≤ C.mT} {R : ℕ} [NeZero R]
  (D : DomainSeq C.toScales C.eM he R) {G : GaugeGroup N} {hG : G.LieInput}
  {Q : PairSetting hG D.toSeqDom} {j : ℕ} {X : Finset (Site C.size)} {α₀ α₁ γ₀ : ℝ}
  {q : PairOn N X} {U : SupportField G X} {A' : Form1 N C.size}

/-- **Our representatives are upstream's pairs** (Core, `def:pair-space`): on the closed union
of the cells of `X`, a representative of `def:pair-space` with the constants `α₁, γ₀ ≥ 0`
satisfies upstream's conditions (i)–(iii) (`PairConditions`) with the same constants
`(α₀, α₁, γ₀)`.  The plaquettes of both, as the Core's `S_p`, carry both orientations. -/
theorem IsPairSpaceRep.pairConditions (hq : IsPairSpaceRep C G Q.βd Q.Br j α₀ α₁ γ₀ q U A')
    (hα₁ : 0 ≤ α₁) (hγ₀ : 0 ≤ γ₀) :
    PairConditions Q j (C.toTorus X) α₀ α₁ γ₀ (pairOnEquiv (D.ef_preimage_toTorus X) q)
      (U.toSupportedOfEq (D.ef_preimage_toTorus X))
      (restrictForm D.toSeqDom (C.toTorus X) (Form1.cast D.size_eq_N0 A')) := by
  have hX := D.ef_preimage_toTorus X
  have hcast (y : Site (SequenceAverages.N0 D.toSeqDom)) :
      ∃ x : Site C.size, x.cast D.size_eq_N0 = y :=
    ⟨y.cast D.size_eq_N0.symm, Site.cast_cast_symm _ y⟩
  obtain ⟨F, hF, hs⟩ := hq.size
  refine ⟨fun b ↦ hq.J_mem _, hq.upstream_eq D, U.toSupportedOfEq_mem hX, ?_, ?_,
    hq.upstream_form_mem D, hq.upstream_sup1On_le D hα₁, ?_, ?_, ?_⟩
  · -- (i) the plaquettes of the real part, of both orientations
    intro μ ν y hne hP
    obtain ⟨x, rfl⟩ := hcast y
    rw [SupportField.supportedConfigValue_toSupportedOfEq hX, plaq_cast, D.a0_toSeqDom,
      D.sp_toSeqDom]
    have := hq.plaq_le x μ ν hne ((plaqIn_fineSet_cast_iff hX).1 hP)
    rwa [coe_plaqDev] at this
  · -- (i) the gauges on the boxes
    intro B hB
    obtain ⟨v, A, h₁, -, h₃, h₄, h₅⟩ := hq.boxGaugeG D hB
    rw [SupportField.supportedConfigValue_toSupportedOfEq hX]
    exact ⟨v, A, h₁, h₃, h₄, h₅⟩
  · -- (ii) the gradient of the form
    have := hq.upstream_supGradOn_le D hα₁
    rwa [← SupportField.supportedConfigValue_toSupportedOfEq hX] at this
  · -- (iii) the plaquettes of the pair, of both orientations
    intro μ ν y hne hP
    obtain ⟨x, rfl⟩ := hcast y
    rw [pairConfig_eq_cast hX, Equiv.symm_apply_apply, plaq_cast, D.a0_toSeqDom, D.sp_toSeqDom]
    exact hq.plaq_pair_le x μ ν hne ((plaqIn_fineSet_cast_iff hX).1 hP)
  · -- (iii) the second entry
    rw [SupportField.supportedConfigValue_toSupportedOfEq hX]
    exact ⟨hγ₀, _, _, _, hF.divergenceFormsOn D hG hs hγ₀⟩

variable {β ρ : ℝ} {A : Form1 N C.size} {ψ : Form0 N C.size}

omit [NeZero N] in
/-- **The five numbers of `eq:shift-domain` as upstream's** (Core, `prop:space-stability`): on the
closed union of the cells of `X`, a shift of the size `ρ ≥ 0` on `X` with respect to the real
part `U` has upstream's five numbers (`sup1On`, `supGradOn`, `holderGradOn`, `sup0On`,
`holder0On`) at most `ρ`, for the transported field and function and upstream's real part. -/
theorem IsShiftOfSize.upstream_le
    (hs : IsShiftOfSize C.toScales (U.extend 1).toConfig X j β ρ A ψ) (hρ₀ : 0 ≤ ρ) :
    sp D.toSeqDom.L D.toSeqDom.k j *
        sup1On D.toSeqDom (C.toTorus X) (Form1.cast D.size_eq_N0 A) ≤ ρ ∧
      sp D.toSeqDom.L D.toSeqDom.k j ^ 2 * supGradOn D.toSeqDom (C.toTorus X)
        (supportedConfigValue D.toSeqDom (fineSet D.toSeqDom (C.toTorus X))
          (U.toSupportedOfEq (D.ef_preimage_toTorus X))) (Form1.cast D.size_eq_N0 A) ≤ ρ ∧
      sp D.toSeqDom.L D.toSeqDom.k j ^ 2 * holderGradOn D.toSeqDom (C.toTorus X) j
        (supportedConfigValue D.toSeqDom (fineSet D.toSeqDom (C.toTorus X))
          (U.toSupportedOfEq (D.ef_preimage_toTorus X))) β (Form1.cast D.size_eq_N0 A) ≤ ρ ∧
      sp D.toSeqDom.L D.toSeqDom.k j ^ 2 *
        sup0On D.toSeqDom (C.toTorus X) (Form0.castₗ D.size_eq_N0 ψ) ≤ ρ ∧
      sp D.toSeqDom.L D.toSeqDom.k j ^ 2 * holder0On D.toSeqDom (C.toTorus X) j
        (supportedConfigValue D.toSeqDom (fineSet D.toSeqDom (C.toTorus X))
          (U.toSupportedOfEq (D.ef_preimage_toTorus X))) β (Form0.castₗ D.size_eq_N0 ψ) ≤ ρ := by
  have hXD := D.ef_preimage_toTorus X
  have hj := C.spacing_pos j
  have hj2 := pow_pos hj 2
  have haC : PairConcrete.aC D.toSeqDom = (C.spacing 0 : ℂ) := by
    rw [PairConcrete.aC, D.a0_toSeqDom]
  set Fs := SecondEntryForms.gradForms (C.spacing 0 : ℂ) (U.extend 1).toConfig A ψ
  have hψ : Form0.castₗ D.size_eq_N0 ψ = (Fs.cast D.size_eq_N0).ψ :=
    (SecondEntryForms.cast_ψ_eq _ Fs).symm
  rw [SupportField.supportedConfigValue_toSupportedOfEq hXD U, D.sp_toSeqDom, hψ]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← le_div_iff₀' hj]
    refine sup1On_cast_le hXD A (div_nonneg hρ₀ hj.le) fun b hb ↦ ?_
    rw [le_div_iff₀' hj]
    exact hs.A_le b hb
  · rw [← le_div_iff₀' hj2]
    refine supGradOn_cast_le hXD _ A (div_nonneg hρ₀ hj2.le) fun x μ ν hp ↦ ?_
    rw [haC, le_div_iff₀' hj2]
    exact hs.forms.K_le x (hp (mem_plaqCorners_self x μ ν)) μ ν hp
  · rw [← le_div_iff₀' hj2]
    refine holderGradOn_cast_le hXD (div_nonneg hρ₀ hj2.le) ?_
    rw [haC]
    exact hs.forms.K_holder
  · rw [← le_div_iff₀' hj2]
    refine sup0On_cast_le hXD (div_nonneg hρ₀ hj2.le) fun x hx ↦ ?_
    rw [le_div_iff₀' hj2]
    exact hs.forms.ψ_le x hx hx
  · rw [← le_div_iff₀' hj2]
    exact holder0On_cast_le hXD (div_nonneg hρ₀ hj2.le) hs.forms.ψ_holder

omit [NeZero N] in
/-- **`a_j³ ‖p‖_∞ ≤ γ` as upstream's** (Core, `def:local-divergence-form`): forms of the size
`γ ≥ 0` on `X` have, transported, upstream's supremum of `p` over the interior bonds of the closed
union of the cells of `X` at most `γ`. -/
theorem SecondEntryForms.IsOfSizeOn.upstream_supInteriorOn_le {F : SecondEntryForms N C.size}
    {V : Config N C.size} {γ : ℝ} (hF : F.IsOfSizeOn V X X j β γ) (hγ : 0 ≤ γ) :
    sp D.toSeqDom.L D.toSeqDom.k j ^ 3 *
      supInteriorOn D.toSeqDom (C.toTorus X) (F.cast D.size_eq_N0).p ≤ γ := by
  have hj3 := pow_pos (C.spacing_pos j) 3
  rw [D.sp_toSeqDom, ← le_div_iff₀' hj3]
  refine supInteriorOn_cast_le (D.ef_preimage_toTorus X) (div_nonneg hγ hj3.le) fun b hb ↦ ?_
  rw [le_div_iff₀' hj3]
  exact hF.p_le b hb (mem_bondsIn.1 (innerBondsIn_subset_bondsIn X hb)).1

end Bridge

end WilsonLoop

end CoreLean
