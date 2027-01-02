module

public import CoreLean.WilsonLoop.Proof.BackgroundAveragesRun
public import CoreLean.WilsonLoop.Proof.FullyDressed
import CoreLean.WilsonLoop.Proof.RunInsertionDeviation

/-!
# One flat term below all later flat fields — [WL] `lem:background-averages`

By [WL] (`WILSON_LOOPS_CONTINUUM_LIMIT.tex`) `lem:background-averages` the background of a field of
the term without large-field regions of `ϱ_n` is the background of a field of the term without
large-field regions of every earlier order `k`.  A density of a run may have several terms without
large-field regions, and a dressed loop is given term by term, so the estimates for the carried
groups (`prop:carried-real`) need one term of the order `k` which serves all later fields.  This
file proves that there is one.  Its real configurations contain those of all later flat terms, so
these are real configurations of every step `j ≤ k` for every form of the strong class on it, as
the domains of `eq:production-space` require.

## Main definitions

* `ParameterConstants.ChainRunSetting.IsCommonFlatTerm`: a term of the order `k` without
  large-field regions whose support has a field with the background of every later flat field.

## Main statements

* `ChainRunSetting.TestedField.toBlock_eq_averages_iff`: a field of the support of a flat term has
  the background `U_n` of a later flat field exactly when its block field is `M^k(U_n)`.
* `ChainRunSetting.IsPositiveAtFlatAverages.isCommonFlatTerm`: a flat term positive at the averages
  of all later flat backgrounds is a common flat term.
* `ChainRunSetting.exists_isCommonFlatTerm`: a common flat term exists at every order `1 ≤ k`,
  if the numbers of the run satisfy the hypotheses of Core `lem:old-tests`.
* `PreCouplingConstants.eventually_exists_isCommonFlatTerm`: so it does for small `γ`.
* `ChainRunSetting.IsCommonFlatTerm.realPoints_subset`: it has the real configurations of every
  later flat term.
* `ChainRunSetting.IsCommonFlatTerm.realPoints_subset_realConf`: these are real configurations of
  the steps `j ≤ k` for every form of the strong class on the common term.
* `PreCouplingConstants.eventually_exists_common_flat_term`: the two conclusions for the fields of
  the order `k + 1`.

## Implementation notes

The name refers to the fields only.  It is not asserted here that a later term was formed from the
common term by the steps of the run, nor that the common term is unique.  The terms of origin are in
`Proof/FlatTermOrigin.lean`.  The order `0` is excluded, as `TestedField` and `TermField` have
orders at least `1`.

## References

* [WL], `lem:background-averages`, `def:dressed-loop`(iii), `eq:production-space`,
  `prop:carried-real`.
-/

@[expose] public section

open Filter

open scoped ComplexOrder Topology Matrix.Norms.L2Operator TensorProduct ENNReal

noncomputable section

namespace CoreLean.WilsonLoop

variable {N L : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

namespace ParameterConstants.ChainRunSetting

variable {P : ZeroCouplingSetting G L} {PC : ParameterConstants L} {eMc : ℕ}
  {O : OldTestsConstants} {Hc : HistoryPlaquetteConstants} {Z : PC.ChainRunSetting G P eMc O Hc}

/-- **A common flat term** ([WL] `lem:background-averages`): a term of `ϱ^h_k` without large-field
regions such that, for every field of a term without large-field regions of an order `n ≥ k`, with
the background `U_n`, the average `M^k(U_n)` is the block field of a field of the support of this
one term, with the background `U_n` and without outer variables.  Of the later field only `χ_n ≠ 0`
is asked. -/
structure IsCommonFlatTerm {k : ℕ} (hk : k ≤ Z.k) (i : (Z.density k hk).Index) : Prop where
  /-- The term has no large-field regions. -/
  noLargeFields : ((Z.density k hk).term i).label.NoLargeFields
  /-- Every later flat field has its background at a field of the support of the term. -/
  exists_field : ∀ z : Z.TestedField, k ≤ z.n → z.term.label.NoLargeFields →
    ∃ y, ((Z.density k hk).term i).integrand y ≠ 0 ∧
      ((Z.density k hk).term i).toBlock y =
        Data.averages Z.runData.c.hr (z.term.backgroundField z.y) k ∧
      ((Z.density k hk).term i).backgroundField y = z.term.backgroundField z.y ∧
      ((Z.density k hk).term i).outerVariables y = 0

/-- **A field of a flat term has the background of a later flat field exactly when its block field
is the average of that background** ([WL] `lem:background-averages`): for a field of the support of
a term of the order `1 ≤ k ≤ n` without large-field regions, its block field is `M^k(U_n)` iff its
background is `U_n`. -/
theorem TestedField.toBlock_eq_averages_iff [ConnectedSpace G.carrier] (z : Z.TestedField)
    (hz : z.term.label.NoLargeFields) {k : ℕ} (h1 : 1 ≤ k) (hk : k ≤ Z.k) (hkz : k ≤ z.n)
    {i : (Z.density k hk).Index} (hi : ((Z.density k hk).term i).label.NoLargeFields)
    {y : ((Z.density k hk).term i).Field} (hy : ((Z.density k hk).term i).integrand y ≠ 0) :
    ((Z.density k hk).term i).toBlock y =
        Data.averages Z.runData.c.hr (z.term.backgroundField z.y) k ↔
      ((Z.density k hk).term i).backgroundField y = z.term.backgroundField z.y := by
  let w : Z.TermField := ⟨k, hk, h1, i, y, hy⟩
  refine ⟨fun h ↦ w.backgroundField_eq.trans <|
    z.backgroundField_averages_eq hz hkz hi (w.toTestedField.data_self.trans h), fun h ↦ ?_⟩
  exact h ▸ (w.toTestedField.averages_backgroundField_self hi).symm

/-- **A flat term positive at the averages of all later flat backgrounds is a common flat term**
([WL] `lem:background-averages`), if the numbers `ε̂_i` of the run satisfy the hypotheses of Core
`lem:old-tests`. -/
theorem IsPositiveAtFlatAverages.isCommonFlatTerm [ConnectedSpace G.carrier]
    (hε : ∀ i < Z.k, PC.flatDataFactor P.K.B₃ * (Z.runData.c.ε i).toReal ≤ Z.runData.O.c₈ ∧
      ENNReal.ofReal (Z.runData.O.tailBound Z.setting.cubeSystem (i + 1) *
        (PC.flatDataFactor P.K.B₃ * (Z.runData.c.ε i).toReal)) ≤ Z.runData.c.ϑ i)
    {k : ℕ} (h1 : 1 ≤ k) {hk : k ≤ Z.k} {i : (Z.density k hk).Index}
    (h : IsPositiveAtFlatAverages hk i) : IsCommonFlatTerm hk i := by
  have hℓ := Density.IsCommonPositiveTopAt.noLargeFields h
  obtain ⟨hi, hf, -, hpos⟩ := h
  refine ⟨hℓ, fun z hkz hz ↦ ?_⟩
  have hy := (hpos _ ⟨z.n, z.n_le, _, _, hkz,
    z.isFlatBackground hz fun j hj ↦ hε j (hj.trans_le z.n_le),
    z.regionTest_averages_ne_zero hz, rfl⟩).ne'
  have hw := DensityTerm.toBlock_blockEquiv_symm (Label.Z_eq_empty_of_eq_top hi) hf
    (Data.averages Z.runData.c.hr (z.term.backgroundField z.y) k)
  exact ⟨_, hy, hw, (z.toBlock_eq_averages_iff hz h1 hk hkz hℓ hy).1 hw,
    TermField.outerVariables_eq_zero (Z := Z) ⟨k, hk, h1, i, _, hy⟩ hℓ _⟩

/-- **A common flat term exists** ([WL] `lem:background-averages`) at every order `1 ≤ k` of a run
whose numbers `ε̂_i` satisfy the hypotheses of Core `lem:old-tests`.  The term is that of
`hasCommonPositiveTop_flatAverages`, chosen before the later field. -/
theorem exists_isCommonFlatTerm [ConnectedSpace G.carrier] (Z : PC.ChainRunSetting G P eMc O Hc)
    (hε : ∀ i < Z.k, PC.flatDataFactor P.K.B₃ * (Z.runData.c.ε i).toReal ≤ Z.runData.O.c₈ ∧
      ENNReal.ofReal (Z.runData.O.tailBound Z.setting.cubeSystem (i + 1) *
        (PC.flatDataFactor P.K.B₃ * (Z.runData.c.ε i).toReal)) ≤ Z.runData.c.ϑ i)
    {k : ℕ} (h1 : 1 ≤ k) (hk : k ≤ Z.k) : ∃ i, IsCommonFlatTerm hk i :=
  (Z.hasCommonPositiveTop_flatAverages k hk).imp fun _ hi ↦
    IsPositiveAtFlatAverages.isCommonFlatTerm hε h1 hi

namespace IsCommonFlatTerm

variable {k n : ℕ} {hk : k ≤ Z.k} {i : (Z.density k hk).Index} (h : IsCommonFlatTerm hk i)
  (h1 : 1 ≤ k) (hkn : k ≤ n) (hn : n ≤ Z.k) {j : (Z.density n hn).Index}
  (hj : ((Z.density n hn).term j).label.NoLargeFields)
include h h1 hkn hj

/-- **The fields of a later flat term lift to the common term** ([WL] `lem:background-averages`,
`prop:carried-real`(i)): every field of the support of a term without large-field regions of an
order `n ≥ k` has the background and the outer variables of a field of the support of the common
term. -/
theorem exists_backgroundField_eq (x : ((Z.density n hn).term j).Field)
    (hx : ((Z.density n hn).term j).integrand x ≠ 0) :
    ∃ y, ((Z.density k hk).term i).integrand y ≠ 0 ∧
      ((Z.density k hk).term i).backgroundField y = ((Z.density n hn).term j).backgroundField x ∧
      ((Z.density k hk).term i).outerVariables y = ((Z.density n hn).term j).outerVariables x := by
  let z : Z.TermField := ⟨n, hn, h1.trans hkn, j, x, hx⟩
  obtain ⟨y, hy, -, hU, ho⟩ := h.exists_field z.toTestedField hkn hj
  exact ⟨y, hy, hU, ho.trans (z.outerVariables_eq_zero hj x).symm⟩

/-- **The real configurations of a later flat term are real configurations of the common
term** ([WL] `def:dressed-loop`(iii), `lem:background-averages`), with their outer variables. -/
theorem realPoints_subset :
    ((Z.density n hn).term j).realPoints ⊆ ((Z.density k hk).term i).realPoints := by
  rintro _ ⟨v, rfl | ⟨x, hx, rfl⟩⟩
  · exact ⟨v, .inl rfl⟩
  · obtain ⟨y, hy, hU, ho⟩ := h.exists_backgroundField_eq h1 hkn hn hj x hx
    exact ⟨v, .inr ⟨y, hy, by rw [hU, ho]⟩⟩

variable {κ : Type*} [DecidableEq κ] [Fintype κ] {d : κ → ℕ} {π : ∀ a, UnitaryRep G (d a)} {Λ : ℝ}
  {c : DressedLoopConstants Λ} {bs : ℕ → DressedLoopBounds} {a : ℂ} {hG : G.LieInput}
  {γ : κ → List (Bond Z.scales.size)}
  {F : FullDressedLoopForm ((Z.density k hk).term i) γ (d := d)}

/-- **The real configurations of a later flat term are real configurations of every step `m ≤ k`**
for a form of the strong class on the common term ([WL] `eq:production-space`,
`lem:background-averages`).  For a group `W` of the form and the step `m = j(W)` at which it was
made, these are among the configurations `U` over which the union `𝒟_W` is taken. -/
theorem realPoints_subset_realConf (hF : F.IsFullyDressed π c bs a hG) {m : ℕ} (hm : m ≤ k) :
    ((Z.density n hn).term j).realPoints ⊆ F.realConf m :=
  (h.realPoints_subset h1 hkn hn hj).trans (hF.realPoints_subset_realConf h.noLargeFields hm)

end IsCommonFlatTerm

end ParameterConstants.ChainRunSetting

namespace PreCouplingConstants

open ParameterConstants ParameterConstants.ChainRunSetting

variable [ConnectedSpace G.carrier] (C : PreCouplingConstants L) (P : ZeroCouplingSetting G L)
  (eMc : ℕ) (O : OldTestsConstants) (Hc : HistoryPlaquetteConstants)

/-- **A common flat term exists for small `γ`** ([WL] `lem:background-averages`) at every order
`1 ≤ k` of every chain run. -/
theorem eventually_exists_isCommonFlatTerm :
    ∀ᶠ g in 𝓝[>] (0 : ℝ), ∀ (hg : C.IsSmallCoupling g)
      (Z : (C.toParameterConstants g hg).ChainRunSetting G P eMc O Hc) (k : ℕ) (hk : k ≤ Z.k),
      1 ≤ k → ∃ i, IsCommonFlatTerm hk i := by
  filter_upwards [C.eventually_flatData_le P eMc O Hc] with g h hg Z k hk h1
  exact Z.exists_isCommonFlatTerm (h hg Z) h1 hk

/-- **One flat term below all flat fields of the next order** ([WL] `lem:background-averages`,
`prop:carried-real`(i), `eq:production-space`): for small `γ` and `1 ≤ k < k + 1 ≤ Z.k` there is a
term of `ϱ^h_k` without large-field regions, chosen before the field `z` of the support of a term
without large-field regions of `ϱ^h_{k+1}`, whose support has a field with the background of `z` and
without outer variables.  This background, with the outer variables `0`, is a real configuration of
the step `k` for every form of the strong class on that term.  It is not asserted that the term of
`z` was formed from it. -/
theorem eventually_exists_common_flat_term :
    ∀ᶠ g in 𝓝[>] (0 : ℝ), ∀ (hg : C.IsSmallCoupling g)
      (Z : (C.toParameterConstants g hg).ChainRunSetting G P eMc O Hc)
      (k : ℕ) (hk : k + 1 ≤ Z.k), 1 ≤ k →
      ∃ i : (Z.density k (Nat.le_of_succ_le hk)).Index,
        ((Z.density k (Nat.le_of_succ_le hk)).term i).label.NoLargeFields ∧
        ∀ z : Z.TermField, z.n = k + 1 → z.term.label.NoLargeFields →
        (∃ y, ((Z.density k (Nat.le_of_succ_le hk)).term i).integrand y ≠ 0 ∧
          ((Z.density k (Nat.le_of_succ_le hk)).term i).backgroundField y =
            z.term.backgroundField z.y ∧
          ((Z.density k (Nat.le_of_succ_le hk)).term i).outerVariables y = 0) ∧
        ∀ {κ : Type*} [DecidableEq κ] [Fintype κ] {d : κ → ℕ} (π : ∀ a, UnitaryRep G (d a))
          {Λ : ℝ} (c : DressedLoopConstants Λ) (bs : ℕ → DressedLoopBounds)
          (a : ℂ) (hG : G.LieInput) (γ : κ → List (Bond Z.scales.size))
          (F : FullDressedLoopForm ((Z.density k (Nat.le_of_succ_le hk)).term i) γ (d := d)),
          F.IsFullyDressed π c bs a hG → (z.term.backgroundField z.y, 0) ∈ F.realConf k := by
  filter_upwards [C.eventually_exists_isCommonFlatTerm P eMc O Hc] with g h hg Z k hk h1
  obtain ⟨i, hi⟩ := h hg Z k (Nat.le_of_succ_le hk) h1
  refine ⟨i, hi.noLargeFields, fun z hn hz ↦ ?_⟩
  obtain ⟨y, hy, -, hU, ho⟩ := hi.exists_field z.toTestedField ((Nat.le_succ k).trans hn.ge) hz
  refine ⟨⟨y, hy, hU, ho⟩, fun π _ c bs a hG γ F hF ↦ ?_⟩
  have hmem := hF.mem_realConf_of_integrand_ne_zero hi.noLargeFields le_rfl hy
  rwa [hU, ho] at hmem

end PreCouplingConstants

end CoreLean.WilsonLoop
