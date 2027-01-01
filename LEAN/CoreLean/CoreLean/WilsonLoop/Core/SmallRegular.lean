module

public import CoreLean.WilsonLoop.Core.FamilyNearBounds
public import CoreLean.WilsonLoop.Core.InvariantFamily

/-!
# Families of terms which are regular at the small fields — Core `lem:cell-energy`

Core `lem:cell-energy` (`Continuum Limit Drafts/BALABAN_CORE.tex`) is a statement on the second
derivatives of the terms of a family at the trivial field, and is used for both kinds of families,
those of `def:regular-terms` and those of `def:derived-terms`.  Its proof reads the terms at the
pairs of small fields `e^{i a₀ 𝐀}` and at the gauge transforms of such pairs with values in `G`
only.  This file isolates the properties of a family at these pairs (`RegularFamily.IsSmallRegular`)
on which the proof rests:

* the terms are holomorphic, bounded and gauge invariant at the fields with `‖𝐀‖_X ≤ ρ`
  (`HasRealFieldBounds`);
* on a family `𝔘` of sets of pairs which contains the pairs of the small fields with values in `𝔤`,
  the terms are invariant under the gauge transformations with values in `G` and covariant under the
  translations of the grid and the permutations of the coordinates
  (`RegularFamily.IsInvariant`, `HasSmallFields`).

A family of regular terms has them (`exists_isSmallRegular`).  The families of the second kind have
them by `Proof/SmallRegularSecond.lean`.

## Main definitions

* `HasSmallFields hG a 𝔘`: the sets `𝔘 X` contain the pairs of the small fields with values in `𝔤`.
* `RegularFamily.IsSmallRegular P E ρ E₀ κ`: the family is regular at the small fields.

## Main statements

* `exists_isSmallRegular`: a family of regular terms is regular at the small fields, with a radius
  which depends on `α₀`, `α₁` and the numbers of the derived configurations only.
* `exists_hasNearBounds_of_isSmallRegular`: the facts of Core `prop:near-derivatives`.
* `RegularFamily.IsSmallRegular.add`, `RegularFamily.IsSmallRegular.smul`: sums and multiples.
* `HasSmallFields.eventually_act_zoneE_mem`: the images of the minimal configurations of a chart
  under the symmetries of the lattice lie in such sets near the trivial data.

## References

* Core `lem:cell-energy`, `prop:near-derivatives`, `def:regular-terms`, `def:derived-terms`.
-/

@[expose] public section

open Set Filter
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean

namespace WilsonLoop

open RetainedSmallField Lattices SequenceAverages SequenceIndex RetainedGauge MultiscaleAverages

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-! ### Sums and multiples of terms at the small fields -/

namespace HasRealFieldBounds

variable {S : SeqDom} {hG : G.LieInput} {Q : PairSetting hG S} {j : ℕ} {hj : j ≤ S.k}
  {E E' : TermFamily (N := N) S} {ρ ρ' E₀ E₀' κ : ℝ}

/-- The bounds at the fields of the size `ρ` hold for a smaller `ρ` and a larger `E₀`. -/
theorem mono (h : HasRealFieldBounds Q hj E ρ E₀ κ) (hρ : ρ' ≤ ρ) (hE₀ : E₀ ≤ E₀') :
    HasRealFieldBounds Q hj E ρ' E₀' κ where
  analyticAt y X hX A hA := h.analyticAt y X hX A (hA.trans hρ)
  norm_le y X hX A hA := (h.norm_le y X hX A (hA.trans hρ)).trans
    (mul_le_mul_of_nonneg_right hE₀ (Real.exp_pos _).le)
  gauge_eq y X hX A A' hAl hA hA' := h.gauge_eq y X hX A A' hAl (hA.trans hρ) (hA'.trans hρ)

/-- The sum of two families which are regular at the small fields. -/
theorem add (h : HasRealFieldBounds Q hj E ρ E₀ κ) (h' : HasRealFieldBounds Q hj E' ρ E₀' κ) :
    HasRealFieldBounds Q hj (E + E') ρ (E₀ + E₀') κ where
  analyticAt y X hX A hA := (h.analyticAt y X hX A hA).add (h'.analyticAt y X hX A hA)
  norm_le y X hX A hA := (norm_add_le _ _).trans <|
    (add_le_add (h.norm_le y X hX A hA) (h'.norm_le y X hX A hA)).trans_eq (add_mul _ _ _).symm
  gauge_eq y X hX A A' hAl hA hA' w hw hp := congrArg₂ (· + ·)
    (h.gauge_eq y X hX A A' hAl hA hA' w hw hp) (h'.gauge_eq y X hX A A' hAl hA hA' w hw hp)

/-- A multiple of a family which is regular at the small fields. -/
theorem smul (h : HasRealFieldBounds Q hj E ρ E₀ κ) (r : ℂ) :
    HasRealFieldBounds Q hj (r • E) ρ (‖r‖ * E₀) κ where
  analyticAt y X hX A hA := analyticAt_const.mul (h.analyticAt y X hX A hA)
  norm_le y X hX A hA := by
    refine (norm_mul_le r _).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.norm_le y X hX A hA) (norm_nonneg r)
  gauge_eq y X hX A A' hAl hA hA' w hw hp :=
    congrArg (r * ·) (h.gauge_eq y X hX A A' hAl hA hA' w hw hp)

end HasRealFieldBounds

namespace RegularFamily

section ToTermFamily

variable {C : CubeSystem} {j : ℕ} {hj : j + 1 ≤ C.k}

omit [NeZero N] in
/-- Upstream's term of a family at a domain. -/
theorem toTermFamily_of_isLocDomain
    (E : RegularFamily N (C.pi (j + 1) hj) (C.cells (j + 1) hj))
    {X : Set (Tor (ellT C.L C.mT))} (h : IsLocDomain C.seqDom (j + 1) X)
    (q : RetainedSmallField.PairOn (N := N) C.seqDom X) (z : Tor (ellT C.L C.mT)) :
    E.toTermFamily X q z =
      E ((DomainSeq.torus C.toScales C.eM C.eM_le_mT 1 0 (Nat.zero_le _)).domainCubes hj X)
        ((pairOnEquiv (CubeSystem.fineSet_eq_cast_unionSites_domainCubes
          (D := DomainSeq.torus C.toScales C.eM C.eM_le_mT 1 0 (Nat.zero_le _)) h)).symm q)
        (C.siteAt hj z) :=
  CubeSystem.domainTerm_of_isLocDomain h q z

omit [NeZero N] in
/-- Upstream's term of a family at a set which is not a domain is `0`. -/
theorem toTermFamily_of_not_isLocDomain
    (E : RegularFamily N (C.pi (j + 1) hj) (C.cells (j + 1) hj))
    {X : Set (Tor (ellT C.L C.mT))} (h : ¬IsLocDomain C.seqDom (j + 1) X)
    (q : RetainedSmallField.PairOn (N := N) C.seqDom X) (z : Tor (ellT C.L C.mT)) :
    E.toTermFamily X q z = 0 :=
  CubeSystem.domainTerm_of_not_isLocDomain h q z

omit [NeZero N] in
/-- Upstream's terms of a sum of two families. -/
theorem toTermFamily_add (E E' : RegularFamily N (C.pi (j + 1) hj) (C.cells (j + 1) hj)) :
    (E + E').toTermFamily = E.toTermFamily + E'.toTermFamily := by
  funext X q z
  by_cases h : IsLocDomain C.seqDom (j + 1) X
  · exact ((E + E').toTermFamily_of_isLocDomain h q z).trans <| congrArg₂ (· + ·)
      (E.toTermFamily_of_isLocDomain h q z).symm (E'.toTermFamily_of_isLocDomain h q z).symm
  · exact ((E + E').toTermFamily_of_not_isLocDomain h q z).trans <|
      (add_zero (0 : ℂ)).symm.trans <| congrArg₂ (· + ·)
        (E.toTermFamily_of_not_isLocDomain h q z).symm
        (E'.toTermFamily_of_not_isLocDomain h q z).symm

omit [NeZero N] in
/-- Upstream's terms of a multiple of a family. -/
theorem toTermFamily_smul (r : ℂ) (E : RegularFamily N (C.pi (j + 1) hj) (C.cells (j + 1) hj)) :
    (r • E).toTermFamily = r • E.toTermFamily := by
  funext X q z
  by_cases h : IsLocDomain C.seqDom (j + 1) X
  · exact ((r • E).toTermFamily_of_isLocDomain h q z).trans <|
      congrArg (r * ·) (E.toTermFamily_of_isLocDomain h q z).symm
  · exact ((r • E).toTermFamily_of_not_isLocDomain h q z).trans <|
      (mul_zero r).symm.trans <|
        congrArg (r * ·) (E.toTermFamily_of_not_isLocDomain h q z).symm

end ToTermFamily

end RegularFamily

/-! ### Sets of pairs which contain the small fields -/

/-- **The sets `𝔘 X` contain the pairs `(e^{i a A}, J(e^{i a A}))` of the small fields `A` with
values in `𝔤`** (Core `lem:cell-energy`): those of a neighbourhood of `0`. -/
def HasSmallFields {n : ℕ} [NeZero n] {π : CubeGrid n} (hG : G.LieInput) (a : ℂ)
    (𝔘 : PairSets N π) : Prop :=
  ∀ᶠ A in 𝓝 (0 : Form1 N n), (∀ μ x, A μ x ∈ G.lie) →
    ∀ X, PairOn.ofCurrent a hG (π.unionSites X) (expMul a A 1) ∈ 𝔘 X

namespace HasSmallFields

omit [NeZero N] in
/-- The intersections of two families of sets which contain the small fields contain them. -/
theorem inter {n : ℕ} [NeZero n] {π : CubeGrid n} {hG : G.LieInput} {a : ℂ} {𝔘 𝔘' : PairSets N π}
    (h : HasSmallFields hG a 𝔘) (h' : HasSmallFields hG a 𝔘') :
    HasSmallFields hG a fun X ↦ 𝔘 X ∩ 𝔘' X := by
  filter_upwards [h, h'] with A hA hA' hAl X using ⟨hA hAl X, hA' hAl X⟩

variable {C : CubeSystem} {P : PairSpaceParams N C G}

/-- The field of a chart has values in `𝔤` at the real data (`zoneHK_mem_lie`). -/
private theorem zoneForm_mem_lie {Z : Set (Tor (ellT C.seqDom.L C.seqDom.mT))} {m : ℕ}
    {hm : m ≤ C.seqDom.k} (c : ZoneChart C.seqDom P.setting.pair Z m hm)
    {B : LBond (zoneT C.seqDom P.setting.pair Z m hm) → G.lieCSubmodule P.setting.hG}
    (hB : ‖B‖ < P.setting.consts.C_d * cubeEps C.seqDom P.setting.pair)
    (hBl : ∀ b, (B b : Mat) ∈ G.lie) (μ : Fin 4) (x : Site C.size) :
    zoneForm c (dataL P.setting.hG _ B) μ x ∈ G.lie := by
  rw [zoneForm, Form1.cast_apply_eq, ← zoneHK_lift c hB]
  exact zoneHK_mem_lie c hB hBl μ _

/-- **The images of the minimal configurations under the symmetries of the lattice lie in the sets
near the trivial data** (Core `lem:cell-energy`, "The kernel of the cell"): for a chart of the
minimal configurations of a sequence, a symmetry `h` of the lattice and real data `B` near `0`, the
pairs of `h⁻¹ U_j(e^{iB})` lie in the sets `𝔘 X` if these contain the small fields. -/
theorem eventually_act_zoneE_mem {π : CubeGrid C.size} {𝔘 : PairSets N π}
    (h𝔘 : HasSmallFields P.setting.hG (C.spacing 0 : ℂ) 𝔘)
    {Z : Set (Tor (ellT C.seqDom.L C.seqDom.mT))} {m : ℕ} {hm : m ≤ C.seqDom.k}
    (c : ZoneChart C.seqDom P.setting.pair Z m hm) (h : LatticeSymm C.size) :
    ∀ᶠ B in 𝓝 (0 : LBond (zoneT C.seqDom P.setting.pair Z m hm) → G.lieCSubmodule P.setting.hG),
      (∀ b, (B b : Mat) ∈ G.lie) →
      ∀ X, PairOn.ofCurrent (C.spacing 0 : ℂ) P.setting.hG (π.unionSites X)
        (AverageHolo.act h⁻¹.bond
          ((zoneE c (dataL P.setting.hG _ B)).cast C.size_eq_N0.symm)) ∈ 𝔘 X := by
  filter_upwards [(tendsto_fieldEquiv_zoneForm c h).eventually h𝔘,
    Metric.ball_mem_nhds 0 P.zoneRadius_pos] with B hB hBr hBl
  rw [cast_zoneE_eq_expMul, h.act_inv_expMul_one]
  refine hB fun μ x ↦ ?_
  simp only [LatticeSymm.fieldEquiv_apply]
  exact (GaugeGroup.lieSubmodule P.setting.hG).smul_of_tower_mem _
    (zoneForm_mem_lie c (by simpa using hBr) hBl _ _)

end HasSmallFields

/-! ### Families which are regular at the small fields -/

section SmallRegular

variable {C : CubeSystem} {j : ℕ} {hj : j + 1 ≤ C.k}

/-- **A family of terms of the scale `j + 1` is regular at the small fields**, with the constants
`(ρ, E₀, κ)` (Core `lem:cell-energy`, `prop:near-derivatives`): its terms are holomorphic, bounded
by `E₀ e^{−κ d(X)}` and gauge invariant at the pairs of the fields with `‖𝐀‖_X ≤ ρ`, and they are
invariant (`RegularFamily.IsInvariant`) on sets of pairs which contain the small fields with values
in `𝔤`.  Both kinds of families of the Core, `def:regular-terms` and `def:derived-terms`, have
these properties; no size is asked of the fields in the second clause, which is used for germs at
`0` only. -/
structure RegularFamily.IsSmallRegular (P : PairSpaceParams N C G)
    (E : RegularFamily N (C.pi (j + 1) hj) (C.cells (j + 1) hj)) (ρ E₀ κ : ℝ) : Prop where
  /-- The terms are regular at the fields of the size `ρ`. -/
  hasRealFieldBounds : HasRealFieldBounds P.setting.pair hj E.toTermFamily ρ E₀ κ
  /-- The terms are invariant on sets which contain the small fields with values in `𝔤`. -/
  exists_isInvariant : ∃ 𝔘 : PairSets N (C.pi (j + 1) hj), E.IsInvariant G 𝔘 ∧
    HasSmallFields P.setting.hG (C.spacing 0 : ℂ) 𝔘

namespace RegularFamily.IsSmallRegular

variable {P : PairSpaceParams N C G}
  {E E' : RegularFamily N (C.pi (j + 1) hj) (C.cells (j + 1) hj)} {ρ ρ' E₀ E₀' κ : ℝ}

/-- The constants can be replaced by a smaller `ρ` and a larger `E₀`. -/
theorem mono (h : E.IsSmallRegular P ρ E₀ κ) (hρ : ρ' ≤ ρ) (hE₀ : E₀ ≤ E₀') :
    E.IsSmallRegular P ρ' E₀' κ :=
  ⟨h.1.mono hρ hE₀, h.2⟩

/-- The sum of two families which are regular at the small fields. -/
theorem add (h : E.IsSmallRegular P ρ E₀ κ) (h' : E'.IsSmallRegular P ρ E₀' κ) :
    (E + E').IsSmallRegular P ρ (E₀ + E₀') κ := by
  obtain ⟨𝔘, hE, h𝔘⟩ := h.2
  obtain ⟨𝔘', hE', h𝔘'⟩ := h'.2
  refine ⟨?_, _, (hE.mono fun _ ↦ inter_subset_left).add (hE'.mono fun _ ↦ inter_subset_right),
    h𝔘.inter h𝔘'⟩
  rw [toTermFamily_add]
  exact h.1.add h'.1

/-- A multiple of a family which is regular at the small fields. -/
theorem smul (h : E.IsSmallRegular P ρ E₀ κ) (r : ℂ) :
    (r • E).IsSmallRegular P ρ (‖r‖ * E₀) κ := by
  obtain ⟨𝔘, hE, h𝔘⟩ := h.2
  refine ⟨?_, 𝔘, hE.smul r, h𝔘⟩
  rw [toTermFamily_smul]
  exact h.1.smul r

/-- The bound `E₀` of a family which is regular at the small fields is nonnegative. -/
theorem nonneg (h : E.IsSmallRegular P ρ E₀ κ) (hρ : 0 ≤ ρ) : 0 ≤ E₀ := by
  obtain ⟨z, hz⟩ := C.exists_mem_pointsIn_singleton hj 0
  have hX := C.toTorus_unionSites_mem_polDomains (y := (C.levelCellEquiv hj).symm z)
    (Cubes.mem_domains.2 (Cubes.isConn_singleton 0)) (by rwa [Equiv.apply_symm_apply])
  exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans
    (h.1.norm_le _ _ hX 0 ((xNorm_isSupOf _ _ _ _).zero_le.trans hρ))) (Real.exp_pos _)

end RegularFamily.IsSmallRegular

variable [CompactSpace G.carrier] [ConnectedSpace G.carrier]

/-- The spaces of pairs contain the small fields (`eventually_ofCurrent_expMul_mem_pairSpace`). -/
theorem hasSmallFields_pairSpace {P : PairSpaceParams N C G}
    {P₀ : DerivedConstants P.setting.hG C.L} (hP₀ : P₀.Good)
    (hP : P.setting.consts.SameNumbers P₀) (hL : 28 ≤ C.L) {j : ℕ} (hj : j ≤ C.k) {α₀ α₁ : ℝ}
    (hα₀ : 0 < α₀) (hα₁ : 0 < α₁) :
    HasSmallFields P.setting.hG (C.spacing 0 : ℂ)
      fun X ↦ pairSpace P j ((C.pi j hj).unionSites X) α₀ α₁ α₀ := by
  filter_upwards [eventually_all.2 fun X ↦ eventually_ofCurrent_expMul_mem_pairSpace hP₀ hP hL hj
    ((C.pi j hj).unionSites X) hα₀ hα₁] with A hA hAl X
  exact hA X fun μ x ↦ GaugeGroup.lie_subset_lieC (hAl μ x)

/-- **A family of regular terms is regular at the small fields** (Core `prop:near-derivatives`,
`prop:space-stability`(ii)): there are numbers `a, c > 0`, which depend on `P₀` only, such that a
family with any constants `α₀, α₁ > 0` and `E₀, κ` has the radius `c min{α₀, α₁, a}`. -/
theorem exists_isSmallRegular (hG : G.LieInput) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L)
    (hP₀ : P₀.Good) :
    ∃ a c : ℝ, 0 < a ∧ 0 < c ∧ ∀ {C : CubeSystem} (P : PairSpaceParams N C G), C.L = R₀.L →
      P.setting.consts.SameNumbers P₀ → 28 ≤ C.L →
    ∀ {j : ℕ} {hj : j + 1 ≤ C.k} {E : RegularFamily N (C.pi (j + 1) hj) (C.cells (j + 1) hj)}
      {α₀ α₁ E₀ κ : ℝ}, 0 < α₀ → 0 < α₁ →
      E.IsRegular G (fun X ↦ pairSpace P (j + 1) ((C.pi (j + 1) hj).unionSites X) α₀ α₁ α₀) E₀ κ →
      E.IsSmallRegular P (c * min (min α₀ α₁) a) E₀ κ := by
  obtain ⟨a, c, ha, hc, H⟩ := exists_hasFieldBounds_toTermFamily (G := G) hG R₀ P₀ hP₀
  refine ⟨a, c, ha, hc, fun {C} P hCL hP h28 j hj E α₀ α₁ E₀ κ hα₀ hα₁ hE ↦ ⟨?_, _,
    hE.isInvariant, ?_⟩⟩
  · have hm : 0 < min (min α₀ α₁) a := lt_min (lt_min hα₀ hα₁) ha
    have h₀ : min (min α₀ α₁) a ≤ α₀ := (min_le_left _ _).trans (min_le_left _ _)
    have h₁ : min (min α₀ α₁) a ≤ α₁ := (min_le_left _ _).trans (min_le_right _ _)
    have h := H P hCL hP h28 hj E hm hm (min_le_right _ _) (min_le_right _ _)
      (hE.mono fun X ↦ pairSpace_mono h₀ h₁ h₀)
    rw [min_self] at h
    exact h.hasRealFieldBounds
  · have key : ∀ {L₀ : ℕ} {P₁ : DerivedConstants hG L₀}, C.L = L₀ → P₁.Good →
        P.setting.consts.SameNumbers P₁ → _ := fun {L₀ P₁} hL h₁ h₂ ↦ by
      subst hL
      exact hasSmallFields_pairSpace h₁ h₂ h28 hj hα₀ hα₁
    exact key hCL hP₀ hP

/-- **Core `prop:near-derivatives` for a family which is regular at the small fields**, of the scale
`j + 1`, at the minimal configurations of the sequence with `Ω₁ = ⋯ = Ω_{j+1} = 𝕋`: there are
numbers `a, c₀, C₀ > 0`, which depend on `P₀` only, such that a family with any constants `ρ > 0`
and `E₀, κ` has the facts `HasNearBounds` with the radius `c₀ m` and the constant `(C₀ / m)² E₀`,
`m = min{ρ, a}`, and the rate `½ δ`, `δ` the rate of `P₀`.  For a family of regular terms see
`exists_hasNearBounds_toTermFamily`. -/
theorem exists_hasNearBounds_of_isSmallRegular (hG : G.LieInput) (R₀ : SeqDom)
    (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ a c₀ C₀ : ℝ, 0 < a ∧ 0 < c₀ ∧ 0 < C₀ ∧
    ∀ {C : CubeSystem} (P : PairSpaceParams N C G), C.L = R₀.L →
      P.setting.consts.SameNumbers P₀ → 28 ≤ C.L → P.βd ≤ P₀.βb →
    ∀ {j : ℕ} {hj : j + 1 ≤ C.k} (c : ZoneChart C.seqDom P.setting.pair univ (j + 1) hj)
      {E : RegularFamily N (C.pi (j + 1) hj) (C.cells (j + 1) hj)} {ρ E₀ κ : ℝ},
      0 < ρ → E.IsSmallRegular P ρ E₀ κ →
      HasNearBounds c E.toTermFamily (c₀ * min ρ a) ((C₀ / min ρ a) ^ 2 * E₀) κ (P₀.δ / 2) := by
  obtain ⟨a, c₀, C₀, ha, -, hc₀, hC₀, H⟩ := exists_hasNearBounds_of_hasRealFieldBounds hG
    G.isClosed_mats G.isConnected_carrier R₀ P₀ hP₀ one_pos one_pos
  refine ⟨a, c₀, C₀, ha, hc₀, hC₀, fun {C} P hCL hP h28 hβ j hj c E ρ E₀ κ hρ hE ↦ ?_⟩
  exact H C.seqDom P.setting.pair hCL hP P.setting.layer_ϱb.ge
    (P.setting.pair.two_mul_mul_pow_mc_le (by rw [C.seqDom_L]; omega))
    (hβ.trans_eq hP.βb_eq.symm) (Nat.succ_pos j) hj c (lt_min hρ ha) (min_le_right _ _)
    (hE.nonneg hρ.le) _ (hE.1.mono ((one_mul _).trans_le (min_le_left _ _)) le_rfl)

end SmallRegular

end WilsonLoop

end CoreLean
