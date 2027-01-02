module

public import CoreLean.WilsonLoop.Core.AttachedNumbers
public import CoreLean.WilsonLoop.Core.StepRelativeCosts
public import CoreLean.WilsonLoop.Proof.ConstructionGenealogy
public import CoreLean.WilsonLoop.Proof.HistoryTermMajorant
public import CoreLean.WilsonLoop.Proof.HistoryWeight
public import CoreLean.WilsonLoop.Proof.TrivialValueBounds

/-!
# The difference of the constants in the common normalisation

The normalisation in the proof of [WL] `prop:large-field-weight` compares the real constants
of two terms using the numbers `Ẽ` of Core `def:local-density`.

## Main definitions

* `CoreTerm.signedNumbersSum` sums the differences in Core `def:relative-factor` over the
  slots meeting the large-field region of their order.
* `Density.HasNumbersForm` identifies the real part of `Ẽ` with the sum of the local
  numbers up to a common constant. `Density.HasSignedNumbers` gives the resulting signed
  difference from the term of small fields.
* `Label.regularTrivialValue` and `TermAction.rTrivialValue` split the correction `Ẽ - E`
  into the values of the two regular families and of the uncollected 𝐑-terms.
* `Density.HasTrivialValueBounds` bounds the change in the regular values at each order
  and in the total 𝐑-value. `StepFrame.HasTrivialPairData` records the frame bounds and
  membership of the trivial pair used for these estimates.
* `StepFrame.Run.HasTrivialPairEstimates` combines the signed identity and the estimates
  for all the large-field terms of the last density.
* `CoreTerm.expNegConst` is the factor `e^{-E}` of the constant of a term.

## Main statements

* `CoreTerm.abs_sum_le_sum_numbersCost` bounds the signed sum by the costs of the final
  components. Their sets of slots can overlap.
* `CoreTerm.abs_const_sub_le_numbersCost_add` compares arbitrary terms given a bound on
  the change in the entire correction.
* `StepFrame.Run.exists_hasTrivialValueBounds` provides constants uniform in the
  torus, order and run under `StepFrame.HasTrivialPairData`.
* `StepFrame.Run.HasTrivialPairEstimates.hasConstantComparison` gives the common
  normalisation of [WL] `eq:constant-difference` for `eq:term-majorant`.
* `StepFrame.Run.exists_hasTermMajorants_of_hasNumbersForm` gives the term majorants of a run,
  normalised by the term of small fields, with `C_V` chosen before the run.

## Implementation notes

The regular estimate is per order. Collection at a later order can affect which 𝐑-domains
survive, so the estimate for these domains is on the total difference. Both estimates use
the label volume, which is at most the volume by descent through the second class.

## References

* [WL] `prop:large-field-weight`, `eq:constant-difference`, `eq:history-quantities`.
* Core `def:relative-factor`, `def:local-density`, `lem:numbers-form`, `def:collection`.
-/

@[expose] public section

noncomputable section

open Finset

open scoped NNReal

namespace CoreLean.WilsonLoop

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} {n : ℕ}

namespace CoreTerm

variable [CompactSpace G.carrier] [NeZero N] (t : CoreTerm C G n)
  (c : DensityConstants C G) (g : ℕ → ℝ) (op : ℕ → ROperationParams) (γr : ℝ)

open Classical in
/-- The signed sum `∑_{i,□} (e(i,□;t) − ε_i(□;𝕋,𝕋))` over cubes of `𝗌_i` whose enlargement
meets `Z_i`, with the numbers of `𝖪_n` (Core `def:relative-factor`, [WL] `eq:constant-difference`).
-/
def signedNumbersSum : ℝ :=
  ∑ j : Fin n, ∑ q : (C.s (j + 1) (t.label.succ_le_k j)).Idx with
      ¬ Disjoint ((C.s (j + 1) (t.label.succ_le_k j)).unionSites (Cubes.enlarge {q}))
        (t.label.Z (j + 1)),
    (t.constantAt c g op γr j q - stepNumber c g γr (t.label.succ_le_k j) q univ univ)

/-- **The costs of the final components cover the signed sum** ([WL] `eq:constant-difference`).
A site of the meeting belongs to a final component by monotonicity of the regions. More
than one component can pay for the same slot. -/
theorem abs_sum_le_sum_numbersCost :
    |t.signedNumbersSum c g op γr| ≤
      ∑ X : t.label.largeComponents,
        t.numbersCost c g op γr ((C.pi n t.label.ord_le).unionSites X.val) := by
  classical
  unfold signedNumbersSum numbersCost
  rw [sum_comm]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ ↦ ?_)
  refine (abs_sum_le_sum_abs _ _).trans
    (sum_le_sum_sum_of_cover (fun _ ↦ abs_nonneg _) fun q hq ↦ ?_)
  obtain ⟨x, hx, hxZ⟩ := not_disjoint_iff.1 (mem_filter.1 hq).2
  have hxFinal := t.label.Z_mono j.isLt hxZ
  refine ⟨⟨t.label.compAt x, Label.compAt_mem_largeComponents hxFinal⟩, mem_univ _,
    mem_filter.2 ⟨mem_univ _, not_disjoint_iff.2 ⟨x, hx, ?_⟩⟩⟩
  exact mem_inter.2 ⟨hxZ, Label.mem_unionSites_compAt hxFinal⟩

/-- **The signed sum as a difference of two complete sums** (Core `lem:numbers-form`).
The reference term has the top label. Outside the filter the two numbers coincide. -/
theorem signedNumbersSum_eq_sub (t₀ : CoreTerm C G n)
    (htop : t₀.label = Label.top C n t₀.label.ord_le) :
    t.signedNumbersSum c g op γr =
      (∑ j : Fin n, ∑ q, t.constantAt c g op γr j q) -
        ∑ j : Fin n, ∑ q, t₀.constantAt c g op γr j q := by
  classical
  rw [signedNumbersSum, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [sum_filter_of_ne, ← sum_sub_distrib]
  · refine sum_congr rfl fun q _ ↦ ?_
    rw [t₀.constantAt_eq_of_disjoint_Z c g op γr j q]
    rw [htop, Label.top_Z j.isLt]
    exact disjoint_empty_right _
  · intro q _ hne hd
    exact hne (sub_eq_zero.mpr (t.constantAt_eq_of_disjoint_Z c g op γr j q hd))

end CoreTerm

namespace Label

variable (ℓ : Label C n)

/-- The two regular families at the trivial pair at order `j + 1`, evaluated on `Λ` and
summed over its inner region (Core `def:local-density`, [WL] `eq:constant-difference`). -/
def regularTrivialValue (D : DensityCouplings N C) (a : ℂ) (hG : G.LieInput) (j : Fin n) : ℂ :=
  ∑ z ∈ (C.cells (j + 1) (ℓ.succ_le_k j)).pointsIn (ℓ.innerΛ (j + 1) (ℓ.succ_le_k j)),
    ((D.E (j + 1) (ℓ.succ_le_k j)).sumIn a hG (ℓ.Λ (j + 1)) 1 z +
      (D.Ec (j + 1) (ℓ.succ_le_k j)).sumIn a hG (ℓ.Λ (j + 1)) 1 z)

end Label

namespace TermAction

variable {P P₀ : Type*} (T : TermAction N C P) (D : DensityCouplings N C) (ℓ : Label C n)
  (a : ℂ) (hG : G.LieInput)

/-- The 𝐑-terms at the trivial pair, summed over the domains in the inner region which
have escaped collection (Core `def:local-density`, `def:collection`). -/
def rTrivialValue : ℂ :=
  ∑ j : Fin n, ∑ X ∈ T.rDomains ℓ j,
    T.R (j + 1) (ℓ.succ_le_k j) X (PairOn.ofCurrent a hG _ 1)

/-- The correction `Ẽ − E` at the trivial pair (Core `def:local-density`). -/
def trivialCorrection : ℂ := T.tildeConst D ℓ a hG - T.const

/-- The two contributions to `Ẽ - E` in Core `def:local-density`. -/
theorem tildeConst_sub_const :
    T.trivialCorrection D ℓ a hG =
      (∑ j, ℓ.regularTrivialValue D a hG j) + T.rTrivialValue ℓ a hG := by
  simp only [trivialCorrection, tildeConst, Label.regularTrivialValue, rTrivialValue, add_assoc,
    add_sub_cancel_left]

variable (T₀ : TermAction N C P₀) (ℓ₀ : Label C n)

/-- **The change in the values at the trivial pair** ([WL] `eq:constant-difference`).
The 𝐑 estimate can charge a change due to collection to the volume at the collection order. -/
theorem norm_tildeConst_sub_const_sub_le {Creg Cr : ℝ}
    (hreg : ∀ j : Fin n,
      ‖ℓ.regularTrivialValue D a hG j - ℓ₀.regularTrivialValue D a hG j‖ ≤
        Creg * (C.L : ℝ) ^ 4 * C.pointCount (j + 1) (ℓ.Z (j + 1)))
    (hr : ‖T.rTrivialValue ℓ a hG - T₀.rTrivialValue ℓ₀ a hG‖ ≤ Cr * ℓ.historyVolume univ) :
    ‖T.trivialCorrection D ℓ a hG - T₀.trivialCorrection D ℓ₀ a hG‖ ≤
      (Creg + Cr) * ℓ.historyVolume univ := by
  rw [tildeConst_sub_const, tildeConst_sub_const, add_sub_add_comm, ← sum_sub_distrib, add_mul]
  exact (norm_add_le _ _).trans (add_le_add (ℓ.norm_sum_le_mul_historyVolume hreg) hr)

/-- **Removing the values at the trivial pair** ([WL] `eq:constant-difference`).
Only the real part of the difference of the local numbers is needed. -/
theorem abs_const_sub_le :
    |T₀.const - T.const| ≤ |(T.tildeConst D ℓ a hG - T₀.tildeConst D ℓ₀ a hG).re| +
      ‖T.trivialCorrection D ℓ a hG - T₀.trivialCorrection D ℓ₀ a hG‖ := by
  have he : T.const - T₀.const = (T.tildeConst D ℓ a hG - T₀.tildeConst D ℓ₀ a hG).re -
      ((T.tildeConst D ℓ a hG - T.const) - (T₀.tildeConst D ℓ₀ a hG - T₀.const)).re := by
    rw [sub_sub_sub_comm, ← Complex.sub_re, sub_sub_cancel, Complex.sub_re,
      Complex.ofReal_re, Complex.ofReal_re]
  rw [abs_sub_comm, he]
  exact (abs_sub _ _).trans (add_le_add le_rfl (Complex.abs_re_le_norm _))

end TermAction

namespace CoreTerm

variable [NeZero N] [CompactSpace G.carrier] (t t₀ : CoreTerm C G n)

/-- **Comparing the constants of two terms** ([WL] `eq:constant-difference`).
Any bound on the change in the entire correction suffices. -/
theorem abs_const_sub_le_numbersCost_add (D : DensityCouplings N C) (c : DensityConstants C G)
    (g : ℕ → ℝ) (op : ℕ → ROperationParams) (γr : ℝ) {CV : ℝ}
    (hslots : (t.action.tildeConst D t.label (C.spacing 0) c.hG -
      t₀.action.tildeConst D t₀.label (C.spacing 0) c.hG).re = t.signedNumbersSum c g op γr)
    (hV : ‖t.action.trivialCorrection D t.label (C.spacing 0) c.hG -
      t₀.action.trivialCorrection D t₀.label (C.spacing 0) c.hG‖ ≤
        CV * t.label.historyVolume univ) :
    |t₀.action.const - t.action.const| ≤
      (∑ X : t.label.largeComponents, t.numbersCost c g op γr (t.componentSites X)) +
        CV * t.label.historyVolume univ := by
  refine (t.action.abs_const_sub_le D t.label (C.spacing 0) c.hG t₀.action t₀.label).trans ?_
  rw [hslots]
  exact add_le_add (t.abs_sum_le_sum_numbersCost c g op γr) hV

end CoreTerm

namespace Density

variable (ϱ : Density C G n)

/-- The number `Ẽ` of a term in the density (Core `def:local-density`). -/
def tildeConst (hG : G.LieInput) (i : ϱ.Index) : ℂ :=
  (ϱ.term i).action.tildeConst ϱ.couplings (ϱ.term i).label (C.spacing 0) hG

variable [NeZero N] [CompactSpace G.carrier] (c : DensityConstants C G) (g : ℕ → ℝ)
  (op : ℕ → ROperationParams) (γr : ℝ)

/-- The action identification needed from Core `lem:numbers-form` for [WL]
`eq:constant-difference`. The numbers here are those of `def:relative-factor`, up to a
single additive constant common to all terms. -/
def HasNumbersForm : Prop :=
  ∃ A : ℝ, ∀ i : ϱ.Index, (ϱ.tildeConst c.hG i).re =
    A + ∑ j : Fin n, ∑ q, (ϱ.term i).constantAt c g op γr j q

/-- The signed difference of the numbers from the term of small fields, on every term
with large fields (Core `lem:numbers-form`, [WL] `eq:constant-difference`). -/
def HasSignedNumbers (i₀ : ϱ.Index) : Prop :=
  ∀ i : ϱ.Index, (ϱ.term i).label.Z n ≠ ∅ →
    (ϱ.tildeConst c.hG i - ϱ.tildeConst c.hG i₀).re =
      (ϱ.term i).signedNumbersSum c g op γr

/-- The initial density has the numbers form (Core `lem:numbers-form`, the start of the induction):
it has one term, and there are no pairs of an order and a cube. -/
theorem hasNumbersForm_initial (g₀ : ℕ → ℝ) :
    (initial (C := C) (G := G) g₀).HasNumbersForm c g op γr :=
  ⟨_, fun i ↦ by rw [Finset.univ_eq_empty, Finset.sum_empty, add_zero, Subsingleton.elim i default]⟩

variable {ϱ c g op γr}

/-- Core `lem:numbers-form` with the actual numbers gives the filtered identity used in
[WL] `eq:constant-difference`. The common additive constant cancels. -/
theorem HasNumbersForm.hasSignedNumbers (h : ϱ.HasNumbersForm c g op γr) {i₀ : ϱ.Index}
    (htop : (ϱ.term i₀).label = Label.top C n (ϱ.term i₀).label.ord_le) :
    ϱ.HasSignedNumbers c g op γr i₀ := by
  obtain ⟨A, hA⟩ := h
  intro i _
  rw [Complex.sub_re, hA, hA, add_sub_add_left_eq_sub,
    (ϱ.term i).signedNumbersSum_eq_sub c g op γr (ϱ.term i₀) htop]

variable (ϱ) in
/-- **Values at the trivial pair** ([WL] `eq:constant-difference`, Core `lem:cube-count`,
`eq:domain-sum`, `def:collection`). The constants are common to the large-field terms.
Collection can charge a domain to a later order, so the 𝐑 estimate concerns the total. -/
structure HasTrivialValueBounds (hG : G.LieInput) (i₀ : ϱ.Index) (Creg Cr : ℝ) : Prop where
  /-- Both regular families, order by order. -/
  regular : ∀ i : ϱ.Index, (ϱ.term i).label.Z n ≠ ∅ → ∀ j : Fin n,
    ‖(ϱ.term i).label.regularTrivialValue ϱ.couplings (C.spacing 0) hG j -
      (ϱ.term i₀).label.regularTrivialValue ϱ.couplings (C.spacing 0) hG j‖ ≤
      Creg * (C.L : ℝ) ^ 4 * C.pointCount (j + 1) ((ϱ.term i).label.Z (j + 1))
  /-- The uncollected 𝐑-domains, summed over all orders. -/
  remainder : ∀ i : ϱ.Index, (ϱ.term i).label.Z n ≠ ∅ →
    ‖(ϱ.term i).action.rTrivialValue (ϱ.term i).label (C.spacing 0) hG -
      (ϱ.term i₀).action.rTrivialValue (ϱ.term i₀).label (C.spacing 0) hG‖ ≤
      Cr * (ϱ.term i).label.historyVolume univ

end Density

/-- **Frame bounds used at the trivial pair** ([WL] `eq:constant-difference`).
For the 𝐑-terms one point at the collection order covers at most `L^{4D_j}` points
at order `j`. With `ϱ_j = ĝ_j^{κ₀}` and `L^{D_j} ≤ C_D / ĝ_j`, the sum is bounded
by `C_D^4` times the sum of `ĝ_j^{κ₀-4}` (Core `lem:collection-depth`,
`StepNumbers.IsAdmissible.sum_rpow_le`). -/
structure StepFrame.HasTrivialPairData [CompactSpace G.carrier] [NeZero N] (Φ : StepFrame C G)
    (n : ℕ) (hn : n ≤ C.k) (E B : ℝ) : Prop where
  /-- Rate for summing over domains, including the count of points in a domain. -/
  rate : kappaC + 1 ≤ Φ.c.κ
  /-- The two regular bounds are uniform in the order. -/
  regular : ∀ j : Fin n, |Φ.c.E₀| + |Φ.c.Ec (j + 1)| ≤ E
  /-- The pair at which the two regular families are evaluated belongs to their sets. -/
  trivial_mem : ∀ j : Fin n, ∀ X ∈ Cubes.domains (C.pi (j + 1) (j.isLt.trans_le hn)).num,
    PairOn.trivial ∈ Φ.Sp.regularPairs Φ.c (j + 1) (j.isLt.trans_le hn) X ∧
      PairOn.trivial ∈ Φ.Sp.derived (j + 1) (j.isLt.trans_le hn) X
  /-- The bounds of the 𝐑 families, allowing for the change of scale at collection. -/
  collection : (∑ j : Fin n,
    (C.L : ℝ) ^ (4 * Φ.c.collection.depth C (j + 1)) * |Φ.c.ϱ (j + 1)|) ≤ B

namespace StepFrame.IsStepDensity

variable [NeZero N] [CompactSpace G.carrier] {Φ : StepFrame C G}
  {Rf : ∀ j (hj : j ≤ C.k), RTermFamily N (C.pi j hj)} {ϱ : Density C G n}
  {hn : n ≤ C.k} {E B : ℝ} {i₀ : ϱ.Index}

/-- Both regular families at one order of [WL] `eq:constant-difference`. The missing
points and the missing domains are covered by the same enlarged large-field region. -/
theorem norm_regularTrivialValue_sub_le (h : Φ.IsStepDensity Rf ϱ)
    (hd : Φ.HasTrivialPairData n hn E B) (htop : (ϱ.term i₀).label.NoLargeFields)
    (i : ϱ.Index) (j : Fin n) :
    ‖(ϱ.term i).label.regularTrivialValue ϱ.couplings (C.spacing 0) Φ.c.hG j -
      (ϱ.term i₀).label.regularTrivialValue ϱ.couplings (C.spacing 0) Φ.c.hG j‖ ≤
      2 ^ 9 * PolymerGrid.D7 * 81 * |E| * (C.L : ℝ) ^ 4 *
        C.pointCount (j + 1) ((ϱ.term i).label.Z (j + 1)) := by
  let ℓ := (ϱ.term i).label
  have hj := j.isLt.trans_le hn
  have h1 := Nat.succ_pos (j : ℕ)
  have hi : (C.pi (j + 1) hj).IsUnion (ℓ.innerΛ (j + 1) hj) :=
    (CubeGrid.isUnion_shrinkSites _ _).of_dvd (C.pi_side_dvd_r hj)
  have hiΛ : ℓ.innerΛ (j + 1) hj ⊆ ℓ.Λ (j + 1) := CubeGrid.shrinkSites_subset _ _
  have he := h.isDensity.regular _ hj h1 j.isLt
  have hec := h.isDensity.regularC _ hj h1 j.isLt
  rw [Label.regularTrivialValue, Label.regularTrivialValue, htop.innerΛ_eq_univ j.isLt,
    htop.Λ_eq_univ j.isLt, sum_add_distrib, sum_add_distrib, add_sub_add_comm]
  refine (norm_add_le _ _).trans ((add_le_add
    (RegularFamily.norm_sum_sumIn_sub_le _ _ _ _ (C.cells_side_dvd_pi hj) hi hiΛ hd.rate
      (abs_nonneg Φ.c.E₀) ?_)
    (RegularFamily.norm_sum_sumIn_sub_le _ _ _ _ (C.cells_side_dvd_pi hj) hi hiΛ hd.rate
      (abs_nonneg (Φ.c.Ec (j + 1))) ?_)).trans ?_)
  · intro X hX z hz
    rw [PairOn.ofCurrent_one]
    exact (he.norm_le X hX z hz _ (hd.trivial_mem j X hX).1).trans
      (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le)
  · intro X hX z hz
    rw [PairOn.ofCurrent_one]
    exact (hec.norm_le X hX z hz _ (hd.trivial_mem j X hX).2).trans
      (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le)
  · have hD := PolymerGrid.D7_pos
    have hL : (1 : ℝ) ≤ C.L := by exact_mod_cast C.L_pos
    have hZ := (h.confined i).pointCount_enlargedZ_le j.isLt h1
    rw [← add_mul, ← mul_add, Label.compl_innerΛ, ← Scales.pointCount_of_le hj]
    refine (mul_le_mul (mul_le_mul_of_nonneg_left ((hd.regular j).trans (le_abs_self E))
      (by positivity)) (Nat.cast_le.2 hZ) (by positivity) (by positivity)).trans ?_
    rw [Nat.cast_mul, Nat.cast_ofNat]
    calc
      _ = 2 ^ 9 * PolymerGrid.D7 * 81 * |E| *
          C.pointCount (j + 1) (ℓ.Z (j + 1)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hL)) (by positivity)

/-- The total change of the uncollected 𝐑-terms ([WL] `eq:constant-difference`,
Core `def:collection`). Each order uses the entire history volume, so orders with
the same collection scale incur their own coefficients. -/
theorem norm_rTrivialValue_sub_le (h : Φ.IsStepDensity Rf ϱ)
    (hd : Φ.HasTrivialPairData n hn E B) (htop : (ϱ.term i₀).label.NoLargeFields)
    (i : ϱ.Index) :
    ‖(ϱ.term i).action.rTrivialValue (ϱ.term i).label (C.spacing 0) Φ.c.hG -
      (ϱ.term i₀).action.rTrivialValue (ϱ.term i₀).label (C.spacing 0) Φ.c.hG‖ ≤
      2 ^ 9 * PolymerGrid.D7 * 81 * |B| * (ϱ.term i).label.historyVolume univ := by
  have hD := PolymerGrid.D7_pos
  rw [TermAction.rTrivialValue, TermAction.rTrivialValue, ← sum_sub_distrib]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hd.collection.trans (le_abs_self B))
      (by positivity : 0 ≤ 2 ^ 9 * PolymerGrid.D7 * 81)) (by positivity))
  rw [mul_sum, sum_mul]
  refine norm_sum_le_of_le _ fun j _ ↦ ?_
  have hj := j.isLt.trans_le hn
  have h1 := Nat.succ_pos (j : ℕ)
  rw [h.rTerms_eq i _ hj h1 j.isLt, h.rTerms_eq i₀ _ hj h1 j.isLt]
  refine TermAction.norm_sum_rDomains_sub_le (h.isDensity.term i).collection
    (h.isDensity.term i₀).collection htop (h.confined i) j hd.rate (abs_nonneg _)
    (fun X ↦ Rf (j + 1) hj X (PairOn.ofCurrent (C.spacing 0) Φ.c.hG _ 1)) ?_
  intro X hX
  rw [PairOn.ofCurrent_one]
  have hb := (h.rFamilies _ hj h1 j.isLt).bounded
  exact (hb.norm_le X hX _ (hb.trivial_mem X hX)).trans
    (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le)

end StepFrame.IsStepDensity

namespace StepFrame.Run

variable [NeZero N] [CompactSpace G.carrier] {Φ : StepFrame C G}
  {op : ℕ → ROperationParams} {hL : 28 ≤ C.L} {s₀ : LumpedNumbers} {K : StepConsts G} {hn : n ≤ C.k}
  (𝓡 : Φ.Run op hL s₀ K n hn)

/-- The total volume read from the label is covered by the component histories of the
last density, continuing through the second class ([WL] `eq:history-quantities`). -/
theorem historyVolume_univ_le_sum_historyVolume (i : 𝓡.last.density.Index) :
    (𝓡.last.density.term i).label.historyVolume univ ≤
      ∑ X : (𝓡.last.density.term i).label.largeComponents, 𝓡.historyVolume i X.val := by
  let ℓ := (𝓡.last.density.term i).label
  rw [← ℓ.historyVolume_Z, ← ℓ.sum_historyVolume_largeComponents,
    ← sum_coe_sort ℓ.largeComponents (fun X ↦ ℓ.historyVolume ((C.pi n hn).unionSites X))]
  exact sum_le_sum fun X _ ↦ 𝓡.historyVolume_label_le_historyVolume i X.property

/-- **The difference of the constants** on the last density ([WL] `eq:constant-difference`).
Nonnegativity of the total coefficient permits passage to the continued history volume. -/
theorem abs_const_sub_le_historyVolume (i₀ i : 𝓡.last.density.Index) {CV : ℝ} (hCV : 0 ≤ CV)
    (hslots : (𝓡.last.density.tildeConst Φ.c.hG i - 𝓡.last.density.tildeConst Φ.c.hG i₀).re =
      (𝓡.last.density.term i).signedNumbersSum Φ.c Φ.s.g op K.𝔫.F.γr)
    (hV : ‖(𝓡.last.density.term i).action.trivialCorrection 𝓡.last.density.couplings
        (𝓡.last.density.term i).label (C.spacing 0) Φ.c.hG -
      (𝓡.last.density.term i₀).action.trivialCorrection 𝓡.last.density.couplings
        (𝓡.last.density.term i₀).label (C.spacing 0) Φ.c.hG‖ ≤
      CV * (𝓡.last.density.term i).label.historyVolume univ) :
    |(𝓡.last.density.term i₀).action.const - (𝓡.last.density.term i).action.const| ≤
      ∑ X : (𝓡.last.density.term i).label.largeComponents,
        ((𝓡.last.density.term i).numbersCost Φ.c Φ.s.g op K.𝔫.F.γr
          ((𝓡.last.density.term i).componentSites X) + CV * (𝓡.historyVolume i X.val : ℝ)) := by
  refine ((𝓡.last.density.term i).abs_const_sub_le_numbersCost_add (𝓡.last.density.term i₀)
    𝓡.last.density.couplings Φ.c Φ.s.g op K.𝔫.F.γr hslots hV).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← Nat.cast_sum]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (Nat.cast_le.2 (𝓡.historyVolume_univ_le_sum_historyVolume i)) hCV)

/-- **Inputs to the common normalisation** ([WL] `eq:constant-difference`). The actual
numbers of Core `lem:numbers-form` and the estimates at the trivial pair must hold on
the same density, relative to the same term. -/
structure HasTrivialPairEstimates (i₀ : 𝓡.last.density.Index) (Creg Cr : ℝ) : Prop where
  /-- The coefficient of the history volume. -/
  nonneg : 0 ≤ Creg + Cr
  /-- The contributions of the slots meeting the large-field region. -/
  numbers : 𝓡.last.density.HasSignedNumbers Φ.c Φ.s.g op K.𝔫.F.γr i₀
  /-- The contributions of the regular and 𝐑 families. -/
  values : 𝓡.last.density.HasTrivialValueBounds Φ.c.hG i₀ Creg Cr

/-- **Bounds for the change of the values at the trivial pair** ([WL]
`eq:constant-difference`, Core `lem:cube-count`, `eq:domain-sum`, `def:collection`).
The constants depend on the frame bounds, uniformly in the torus, order and run.

Both estimates hold for any step density. Each 𝐑-domain is charged either to the
collar at its own order or to the large-field region at the collection order. -/
theorem exists_hasTrivialValueBounds (G : GaugeGroup N) [CompactSpace G.carrier] (E B : ℝ) :
  ∃ Creg Cr : ℝ, 0 ≤ Creg + Cr ∧
    ∀ {C : CubeSystem} {Φ : StepFrame C G} {op : ℕ → ROperationParams} {hL : 28 ≤ C.L}
      {s₀ : LumpedNumbers} {K : StepConsts G} {n : ℕ} {hn : n ≤ C.k} (𝓡 : Φ.Run op hL s₀ K n hn),
      Φ.HasTrivialPairData n hn E B → ∀ i₀ : 𝓡.last.density.Index,
      (𝓡.last.density.term i₀).label = Label.top C n hn →
        𝓡.last.density.HasTrivialValueBounds Φ.c.hG i₀ Creg Cr := by
  have hD := PolymerGrid.D7_pos
  refine ⟨2 ^ 9 * PolymerGrid.D7 * 81 * |E|, 2 ^ 9 * PolymerGrid.D7 * 81 * |B|,
    by positivity, ?_⟩
  intro C Φ op hL s₀ K n hn 𝓡 hd i₀ htop
  have h := (𝓡.after_isConstructed n le_rfl).isStepDensity
  have h₀ := Label.noLargeFields_iff_eq_top.2 htop
  exact ⟨fun i _ ↦ h.norm_regularTrivialValue_sub_le hd h₀ i,
    fun i _ ↦ h.norm_rTrivialValue_sub_le hd h₀ i⟩

variable {𝓡} {i₀ : 𝓡.last.density.Index} {Creg Cr : ℝ}

/-- **Inputs for the selected run** ([WL] `eq:constant-difference`). The choice of the
actions must identify the numbers. `HistoryIndexing.SatisfiesL` supplies only some local
numbers, so does not by itself give `Density.HasNumbersForm`. -/
theorem hasTrivialPairEstimates (hCV : 0 ≤ Creg + Cr)
    (htop : (𝓡.last.density.term i₀).label = Label.top C n hn)
    (hform : 𝓡.last.density.HasNumbersForm Φ.c Φ.s.g op K.𝔫.F.γr)
    (hvalues : 𝓡.last.density.HasTrivialValueBounds Φ.c.hG i₀ Creg Cr) :
    𝓡.HasTrivialPairEstimates i₀ Creg Cr :=
  ⟨hCV, hform.hasSignedNumbers htop, hvalues⟩

/-- **The common normalisation for the term majorants** ([WL] `eq:constant-difference`,
`eq:term-majorant`), with `E₀ = E^{ℓ₀}` and `C_V = Creg + Cr`. -/
theorem HasTrivialPairEstimates.hasConstantComparison
    (h : 𝓡.HasTrivialPairEstimates i₀ Creg Cr) :
    𝓡.HasConstantComparison (𝓡.last.density.term i₀).action.const (Creg + Cr) := by
  intro i hi
  exact 𝓡.abs_const_sub_le_historyVolume i₀ i h.nonneg (h.numbers i hi)
    ((𝓡.last.density.term i).action.norm_tildeConst_sub_const_sub_le _ _ _ _ _ _
      (h.values.regular i hi) (h.values.remainder i hi))

end StepFrame.Run

/-! ### The normalisation by the term of small fields -/

namespace CoreTerm

variable (t : CoreTerm C G n)

/-- **The factor `e^{-E}` of the constant `E` of a term** (Core `eq:density`; [WL] the proof of
`prop:large-field-weight`, "The normalisation": the terms are divided by `e^{-E^{ℓ₀}}`, the factor
of the term of small fields). -/
def expNegConst : ℝ≥0 :=
  ⟨Real.exp (-t.action.const), (Real.exp_pos _).le⟩

@[simp]
theorem coe_expNegConst : (t.expNegConst : ℝ) = Real.exp (-t.action.const) :=
  rfl

theorem expNegConst_ne_zero : t.expNegConst ≠ 0 :=
  ne_of_gt (Real.exp_pos _)

end CoreTerm

/-- **The common normalisation of the term majorants on the selected run**
([WL] `eq:constant-difference`, `eq:term-majorant`). Given uniform frame bounds, choose
`C_V` before the run. Use the same action identification and the same term of small
fields for all the large-field terms. The identification for the selected actions and
the pointwise estimate on the support remain inputs from the construction. -/
theorem StepFrame.Run.exists_hasTermMajorants_of_hasNumbersForm (G : GaugeGroup N)
    [NeZero N] [CompactSpace G.carrier] (E B : ℝ) :
    ∃ CV : ℝ, 0 ≤ CV ∧
      ∀ {C : CubeSystem} {Φ : StepFrame C G} {op : ℕ → ROperationParams} {hL : 28 ≤ C.L}
        {s₀ : LumpedNumbers} {K : StepConsts G} {n : ℕ} {hn : n ≤ C.k} (𝓡 : Φ.Run op hL s₀ K n hn),
        Φ.HasTrivialPairData n hn E B → ∀ i₀ : 𝓡.last.density.Index,
        (𝓡.last.density.term i₀).label = Label.top C n hn →
        𝓡.last.density.HasNumbersForm Φ.c Φ.s.g op K.𝔫.F.γr →
        ∀ (heM₁ : Φ.c.minimiser.eM₁ ≤ C.mT + C.k) (E₁ β' A : ℝ),
          (∀ i : 𝓡.last.density.Index, (𝓡.last.density.term i).label.Z n ≠ ∅ →
            Φ.HasPointwiseMajorant op heM₁ E₁ β' A (𝓡.last.density.term i) (𝓡.last.form i)) →
          𝓡.HasTermMajorants heM₁ E₁ β' A CV (𝓡.last.density.term i₀).expNegConst := by
  obtain ⟨Creg, Cr, hCV, hbounds⟩ := StepFrame.Run.exists_hasTrivialValueBounds G E B
  refine ⟨Creg + Cr, hCV, ?_⟩
  intro C Φ op hL s₀ K n hn 𝓡 hdata i₀ htop hform heM₁ E₁ β' A hpoint
  have h := 𝓡.hasTrivialPairEstimates hCV htop hform (hbounds 𝓡 hdata i₀ htop)
  exact 𝓡.hasTermMajorants_of_hasPointwiseMajorant hpoint h.hasConstantComparison

end CoreLean.WilsonLoop
