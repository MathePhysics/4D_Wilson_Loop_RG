module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.SpecialFunctions.ExpScaleSum
public import CoreLean.WilsonLoop.Proof.FullyDressed
public import CoreLean.WilsonLoop.Proof.GroupSum
public import CoreLean.WilsonLoop.Proof.RootedSums

/-!
# The cross and the wrapping species

## Main definitions

* `FullDressedLoopForm.ControlsProductionSize` asks that each recorded size bound the size
  on the space of the current step ([WL] `def:dressed-loop`(vii), `lem:cross-wrapping`(ii)).

## Main statements

* `TermGroup.one_le_expDecay_mul_exp_of_isCross` and `one_le_exp_mul_exp_of_not_embeds` compare
  a reserve `a σ(W)` with the separation of the loops and with the period, when the domain
  has at most `u σ(W)` cubes.
* `DressedLoopForm.crossProduction_le` and `wrapProduction_le` spend the extra exponential
  of [WL] `cor:production-bound` on the distance between loops and the period respectively.
* `DressedLoopForm.HasWeightedSpeciesProduction.tsum_species_le` counts earlier traversals inside
  one traversal. `tsum_species_le_of_decay` sums the resulting geometric majorant.
* `DressedLoopForm.IsDressed.oldSum_le` collects the three species. The companion
  `tsum_crossGroups_le` counts the cross groups of one generation over the whole perimeter.

## Implementation notes

The distance in (i) is in fine bonds. In (ii) we use the distance in any fixed units, with
the conversion at the current step included in the rate. The value `⊤` covers a single loop.
`FullDressedLoopForm.IsFullyDressed.hasWeightedSpeciesProduction` retains the interaction
weight fixed at production when comparing sizes. Dropping it by `θ(W) ≥ 0` also gives
`HasSpeciesProduction`, sufficient for the old sum at the smaller size rate.

## References

[WL] `lem:cross-wrapping`, `eq:species-production`, `eq:species-sums`, `eq:old-sum`.
-/

@[expose] public section

open Finset
open scoped ENNReal

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Cubes CubeGrid

/-- **The recorded sizes bound the sizes on the space of the step** ([WL]
`def:dressed-loop`(vii)): `‖Y_W‖_{(n)} + |c_W| ≤ S_W` for every group `W` of the form, with the
supremum over the space of the current step `n` and the recorded size `S_W`. -/
def FullDressedLoopForm.ControlsProductionSize {N : ℕ} {G : GaugeGroup N} {C : CubeSystem}
    {κ : Type*} [DecidableEq κ] {γ : κ → List (Bond C.size)} {d : κ → ℕ}
    {n : ℕ} {v : CoreTerm C G n} (H : FullDressedLoopForm v γ (d := d)) : Prop :=
  ∀ V ∈ H.groups, H.productionSize V ≤ H.madeSize V

variable {C : CubeSystem} {κ : Type*} [DecidableEq κ] {γ : κ → List (Bond C.size)}
  {k : ℕ}

namespace TermGroup

variable {hk : k ≤ C.k} (W : TermGroup C γ hk)

/-- A fine bond of an interval starts in the domain ([WL] `lem:cross-wrapping`(i)). -/
theorem site_mem_unionSites_domain {q : Σ i, Fin (γ i).length} (hq : q ∈ W.2.places) :
    ((γ q.1).get q.2).site ∈ (C.groupGrid hk W.1).unionSites W.2.domain :=
  mem_unionSites.2 (W.2.bondCubes_subset_domain hq (cubeOf_site_mem_bondCubes _))

/-- A connected cross group spans the separation of the loops, in fine bonds
([WL] `lem:cross-wrapping`(i)). -/
theorem le_card_domain_mul_side_of_isCross (hX : IsTouchConn W.2.domain)
    (hc : W.2.IsCross) {D : ℕ∞}
    (hD : ∀ i i', i ≠ i' → ∀ p p', D ≤ dinf ((γ i).get p).site ((γ i').get p').site) :
    D ≤ (↑(#W.2.domain * (C.groupGrid hk W.1).side) : ℕ∞) := by
  have pick (i) (hi : i ∈ W.2.loops) : ∃ p : Fin (γ i).length,
      ((γ i).get p).site ∈ (C.groupGrid hk W.1).unionSites W.2.domain := by
    obtain ⟨a, ha⟩ := W.2.mem_loops.1 hi
    obtain ⟨p, hp⟩ := CyclicArc.positions_nonempty.2 (W.2.len_pos _ ha)
    exact ⟨p, W.site_mem_unionSites_domain (q := ⟨i, p⟩)
      (W.2.places_subset_of_mem ha (CyclicArc.mem_places_mk.2 hp))⟩
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.1 hc
  obtain ⟨q, hq⟩ := pick i hi
  obtain ⟨q', hq'⟩ := pick j hj
  refine (hD i j hij q q').trans ?_
  exact_mod_cast (dinf_le_dinfDiam hq hq').trans (W.dinfDiam_unionSites_domain_le hX)

/-- A traversal meeting a connected group sees the whole domain by index `#X_W`
([WL] `lem:cross-wrapping`(i)). -/
theorem reachIndex_le_card_domain (hX : IsTouchConn W.2.domain)
    {𝔪 : κ × ℕ} (hm : 𝔪 ∈ W.2.traversals C.M) :
    W.2.reachIndex C.M (boxConstant * C.M) 𝔪 ≤ #W.2.domain := by
  obtain ⟨q, hq, rfl⟩ := mem_image.1 hm
  refine Nat.sInf_le ⟨W.2.domain_nonempty.card_pos, ?_⟩
  intro x hx
  refine mem_siteNbhd.2 ⟨((γ q.1).get q.2).site, ?_, ?_⟩
  · exact mem_biUnion.2 ⟨q.2, mem_filter.2 ⟨mem_univ _, rfl⟩, mem_insert_self ..⟩
  · refine (dinf_le_dinfDiam hx (W.site_mem_unionSites_domain hq)).trans
      ((W.dinfDiam_unionSites_domain_le hX).trans ?_)
    have hM : 0 < C.M := pow_pos C.L_pos _
    rw [CubeSystem.pi_side, Nat.mul_div_cancel_left _ hM, ← mul_assoc, mul_comm #W.2.domain]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul
      (Nat.le_mul_of_pos_left _ (by norm_num [boxConstant])) (Nat.le_succ _))

/-- A non-cross group which fails to embed spans at least `N_min / (7 C_box M)` cubes
([WL] `lem:cross-wrapping`(i)). -/
theorem cellNum_le_of_not_embeds (hX : IsTouchConn W.2.domain) (hc : ¬W.2.IsCross)
    (he : ¬W.Embeds) :
    C.cellNum (W.1 + 1) ≤ 7 * boxConstant * C.M * #W.2.domain := by
  by_contra! h
  apply he
  refine ⟨hc, fun m hm ↦ lt_of_le_of_lt ?_ h⟩
  have ht := W.reachIndex_le_card_domain hX hm
  have hn := W.2.domain_nonempty.card_pos
  have hM : 0 < C.M := pow_pos C.L_pos _
  have hB : 0 < boxConstant * C.M := Nat.mul_pos (by norm_num [boxConstant]) hM
  calc
    _ ≤ 2 * (boxConstant * C.M * (3 * #W.2.domain)) + boxConstant * C.M * #W.2.domain := by
      exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega)))
        (Nat.mul_pos hB hn)
    _ = _ := by ring

variable {P : Set (TermGroup C γ hk)} {f g : TermGroup C γ hk → ℝ≥0∞} {B : ℝ≥0∞} {j : ℕ}

/-- Count arbitrary weights over a finite traversal cover ([WL] `lem:cross-wrapping`(iii)). -/
theorem tsum_made_le (hj : j ≤ k)
    (h : ∀ 𝔪 : κ × ℕ, ∑' W, {W | W ∈ P ∧ W.IsMadeAtStep j (hj.trans hk) (.inl 𝔪)}.indicator
      g W ≤ B) {A : Set (TermGroup C γ hk)} (hfg : ∀ W ∈ A, f W ≤ g W) (V : Finset (κ × ℕ))
    (hA : ∀ W ∈ A, W ∈ P ∧ (W.1 : ℕ) + 1 = j ∧ ∃ m ∈ V, m ∈ W.2.traversalsAt (C.L ^ j)) :
    ∑' W, A.indicator f W ≤ #V * B := by
  rw [← nsmul_eq_mul, ← sum_const]
  refine le_trans ?_ (sum_le_sum (s := V) fun m _ ↦ h m)
  refine ENNReal.tsum_indicator_le_sum_tsum_indicator fun W hW ↦ ?_
  obtain ⟨hP, he, m, hm, hm'⟩ := hA W hW
  exact ⟨m, hm, ⟨hP, he, hm'⟩, hfg W hW⟩

/-- Cover a traversal by its `L^(k-j)` earlier traversals in [WL] `eq:generation-production`
and `eq:species-sums`, allowing different current and production weights. -/
theorem tsum_generation_le (hjk : j ≤ k)
    (h : ∀ 𝔪 : κ × ℕ, ∑' W, {W | W ∈ P ∧ W.IsMadeAtStep j (hjk.trans hk) (.inl 𝔪)}.indicator
      g W ≤ B) (𝔫 : κ × ℕ)
    (hfg : ∀ W ∈ P, (W.1 : ℕ) + 1 = j → 𝔫 ∈ W.2.traversalsAt (C.L ^ k) → f W ≤ g W) :
    ∑' W, {W | W ∈ P ∧ (W.1 : ℕ) + 1 = j ∧ 𝔫 ∈ W.2.traversalsAt (C.L ^ k)}.indicator f W ≤
      (C.L : ℝ≥0∞) ^ (k - j) * B := by
  let r := C.L ^ (k - j)
  let I := Ico (𝔫.2 * r) (𝔫.2 * r + r)
  refine (tsum_made_le hjk h ?_ (I.image (Prod.mk 𝔫.1)) ?_).trans ?_
  · exact fun W hW ↦ hfg W hW.1 hW.2.1 hW.2.2
  · rintro W ⟨hP, he, hn⟩
    obtain ⟨m, hm, hm'⟩ := W.2.exists_mem_traversalsAt_liesIn (pow_pos C.L_pos j)
      (pow_dvd_pow C.L hjk) hn
    have hdiv : m.2 / r = 𝔫.2 := by
      have heq : C.L ^ k = r * C.L ^ j := by rw [← pow_add, Nat.sub_add_cancel hjk]
      simpa only [heq, Nat.mul_div_mul_right _ _ (pow_pos C.L_pos j)] using hm'.2
    refine ⟨hP, he, m, mem_image.2 ⟨m.2, ?_, Prod.ext hm'.1.symm rfl⟩, hm⟩
    rw [mem_Ico, ← hdiv]
    exact ⟨Nat.div_mul_le_self _ _, Nat.lt_div_mul_add (pow_pos C.L_pos _)⟩
  · refine mul_le_mul' ?_ le_rfl
    rw [← Nat.cast_pow]
    exact Nat.cast_le.2 (card_image_le.trans (by simp [I, r]))

end TermGroup

namespace TermGroup

/-! ### Paying for the separation and the period -/

variable {D : ℕ∞} {νx : ℝ} {hk : k ≤ C.k} (W : TermGroup C γ hk) {a u : ℝ}

/-- The size comparison in [WL] `lem:cross-wrapping`(i). If each cube accounts for at
most `z` units of length of side `s`, the reserve `a σ` pays for rate `a / (z u)`. -/
private theorem one_le_exp_mul_exp_of_le_card_domain_mul {n : ℕ} {s z r : ℝ}
    (ha : 0 ≤ a) (hu : 0 < u) (hs : 0 < s) (hz : 0 < z)
    (hσ : (#W.2.domain : ℝ) ≤ u * W.2.size)
    (hn : (n : ℝ) ≤ z * s * #W.2.domain) (hr : r ≤ a / (z * u)) :
    1 ≤ Real.exp (-(r * n / s)) * Real.exp (a * W.2.size) := by
  rw [← Real.exp_add, Real.one_le_exp_iff, add_comm, ← sub_eq_add_neg, sub_nonneg,
    div_le_iff₀ hs]
  calc
    _ ≤ a / (z * u) * (z * s * (u * W.2.size)) :=
      mul_le_mul hr (hn.trans (mul_le_mul_of_nonneg_left hσ (by positivity)))
        (by positivity) (by positivity)
    _ = _ := by field_simp

/-- A connected cross group made at `p` pays for separation in fine bonds in
[WL] `lem:cross-wrapping`(i). Its existence forces the separation to be finite. -/
theorem one_le_expDecay_mul_exp_of_isCross {p : (κ × ℕ) ⊕ (C.pi k hk).Idx}
    (hp : W.IsMadeAt p) (hX : IsTouchConn W.2.domain) (hx : W.2.IsCross)
    (hD : ∀ i i', i ≠ i' → ∀ q q', D ≤ dinf ((γ i).get q).site ((γ i').get q').site)
    (ha : 0 ≤ a) (hu : 0 < u) (hσ : (#W.2.domain : ℝ) ≤ u * W.2.size)
    (hν : νx ≤ a / u) :
    1 ≤ expDecay (νx / (C.M * (C.L : ℝ) ^ k)) D * Real.exp (a * W.2.size) := by
  have hd := W.le_card_domain_mul_side_of_isCross hX hx hD
  obtain ⟨m, rfl⟩ := ENat.ne_top_iff_exists.1
    (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hd)
  rw [CubeSystem.pi_side, hp.1] at hd
  have hM : 0 < C.M := pow_pos C.L_pos _
  have hL := C.L_pos
  rw [expDecay_natCast, div_mul_eq_mul_div]
  refine W.one_le_exp_mul_exp_of_le_card_domain_mul ha hu (by positivity) one_pos hσ ?_ ?_
  · rw [one_mul, mul_comm]
    exact_mod_cast hd
  · rwa [one_mul]

/-- A connected non-cross group made at `p` which fails to embed pays for the shortest
period in [WL] `lem:cross-wrapping`(i), with the factor `7 C_box` in the rate. -/
theorem one_le_exp_mul_exp_of_not_embeds {p : (κ × ℕ) ⊕ (C.pi k hk).Idx} {r : ℝ}
    (hp : W.IsMadeAt p) (hX : IsTouchConn W.2.domain) (hx : ¬W.2.IsCross) (he : ¬W.Embeds)
    (ha : 0 ≤ a) (hu : 0 < u) (hσ : (#W.2.domain : ℝ) ≤ u * W.2.size)
    (hr : r ≤ a / (7 * boxConstant * u)) :
    1 ≤ Real.exp (-(r * C.cellNum k / C.M)) * Real.exp (a * W.2.size) := by
  have hn := W.cellNum_le_of_not_embeds hX hx he
  rw [hp.1] at hn
  have hM : 0 < C.M := pow_pos C.L_pos _
  exact W.one_le_exp_mul_exp_of_le_card_domain_mul ha hu (by positivity)
    (by norm_num [boxConstant]) hσ (by exact_mod_cast hn) hr

end TermGroup

variable {N : ℕ} {G : GaugeGroup N} {t : CoreTerm C G k} {d : κ → ℕ} {Λ : ℝ}
  {c : DressedLoopConstants Λ} {F : DressedLoopForm t γ (d := d)}

namespace DressedLoopForm

/-! ### Production at a place -/

variable (F c) in
/-- The last estimate of [WL] `cor:production-bound` at a traversal or cube, with the
connectedness of the new groups and `ℓ_W ≤ σ(W)` of `lem:group-covering`. -/
def HasEnhancedProduction (p : (κ × ℕ) ⊕ (C.pi k t.label.ord_le).Idx) (B : ℝ) : Prop :=
  (∀ W ∈ F.groups, W.IsMadeAt p → IsTouchConn W.2.domain ∧ (#W.2.domain : ℝ) ≤ W.2.size) ∧
    ∑' W, {W | W ∈ F.groups ∧ W.IsMadeAt p}.indicator
      (fun W ↦ ENNReal.ofReal (Real.exp (7 / 16 * c.ν * W.2.size)) * F.productionWeight c W) W ≤
        ENNReal.ofReal B

variable {p : (κ × ℕ) ⊕ (C.pi k t.label.ord_le).Idx} {B : ℝ}

/-- Spend the reserve of [WL] `cor:production-bound` on any subfamily with sufficient size
([WL] `lem:cross-wrapping`(i)). -/
theorem HasEnhancedProduction.tsum_le (h : F.HasEnhancedProduction c p B)
    {P : Set (TermGroup C γ t.label.ord_le)} {r : ℝ} (hr : 0 ≤ r)
    (hP : ∀ W ∈ P, W ∈ F.groups)
    (hle : ∀ W ∈ P, W.IsMadeAt p → IsTouchConn W.2.domain → (#W.2.domain : ℝ) ≤ W.2.size →
      1 ≤ r * Real.exp (7 / 16 * c.ν * W.2.size)) :
    ∑' W, {W | W ∈ P ∧ W.IsMadeAt p}.indicator (F.productionWeight c) W ≤
      ENNReal.ofReal (B * r) := by
  rw [mul_comm B, ENNReal.ofReal_mul hr]
  refine le_trans ?_ (mul_le_mul' (le_refl (ENNReal.ofReal r)) h.2)
  rw [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun W ↦ ?_
  by_cases hW : W ∈ P ∧ W.IsMadeAt p
  · have hg := hP W hW.1
    obtain ⟨hX, hσ⟩ := h.1 W hg hW.2
    rw [Set.indicator_of_mem hW, Set.indicator_of_mem (show W ∈ F.groups ∧ W.IsMadeAt p from
      ⟨hg, hW.2⟩), ← mul_assoc, ← ENNReal.ofReal_mul hr]
    exact le_mul_of_one_le_left' (ENNReal.one_le_ofReal.2 (hle W hW.1 hW.2 hX hσ))
  · rw [Set.indicator_of_notMem hW]
    exact zero_le

/-- [WL] `lem:cross-wrapping`(i), first line of `eq:species-production`. The separation
`D` is measured on the fine lattice, so the divisor is the fine side of a cube of step `k`. -/
theorem crossProduction_le (h : F.HasEnhancedProduction c p B) {D : ℕ∞}
    (hD : ∀ i i', i ≠ i' → ∀ q q', D ≤ dinf ((γ i).get q).site ((γ i').get q').site)
    {νx : ℝ} (hν : νx ≤ 7 / 16 * c.ν) :
    ∑' W, {W | F.IsCrossSpecies W ∧ W.IsMadeAt p}.indicator (F.productionWeight c) W ≤
      ENNReal.ofReal (B * expDecay (νx / (C.M * (C.L : ℝ) ^ k)) D) := by
  refine h.tsum_le (P := {W | F.IsCrossSpecies W}) (expDecay_nonneg _ _)
    (fun _ hW ↦ hW.1) fun W hW hp hX hσ ↦ ?_
  have := c.ν_pos
  exact W.one_le_expDecay_mul_exp_of_isCross hp hX hW.2.2 hD (by positivity) one_pos
    (by rwa [one_mul]) (by rwa [div_one])

/-- [WL] `lem:cross-wrapping`(i), second line of `eq:species-production`. -/
theorem wrapProduction_le (h : F.HasEnhancedProduction c p B)
    (hc : c.catt ≤ c.ν / (16 * boxConstant)) :
    ∑' W, {W | F.IsWrappingSpecies W ∧ W.IsMadeAt p}.indicator (F.productionWeight c) W ≤
      ENNReal.ofReal (B * Real.exp (-(c.catt * C.cellNum k / C.M))) := by
  refine h.tsum_le (P := {W | F.IsWrappingSpecies W}) (Real.exp_pos _).le
    (fun _ hW ↦ hW.1) fun W hW hp hX hσ ↦ ?_
  have := c.ν_pos
  refine W.one_le_exp_mul_exp_of_not_embeds hp hX hW.2.2.1 hW.2.2.2 (by positivity)
    one_pos (by rwa [one_mul]) ?_
  exact hc.trans_eq (by ring)

/-! ### Production at earlier steps -/

variable (F c) in
/-- [WL] `eq:species-production` on the traversals of each step, read with the current
supremum for the groups that were carried. -/
def HasWeightedSpeciesProduction (P : Set (TermGroup C γ t.label.ord_le)) (b : ℕ → ℝ) : Prop :=
  ∀ j (hj : j ≤ k) (𝔪 : κ × ℕ),
    ∑' W, {W | W ∈ P ∧ W.IsMadeAtStep j (hj.trans t.label.ord_le) (.inl 𝔪)}.indicator
      (F.productionWeight c) W ≤ ENNReal.ofReal (b j)

/-- Evaluate the step and production weights without the interaction exponent. -/
def withoutTheta (F : DressedLoopForm t γ (d := d)) : DressedLoopForm t γ (d := d) :=
  { F with θ := 0 }

variable (F c) in
/-- The θ-free species clause of [WL] `lem:cross-wrapping`(ii), with the current supremum. -/
abbrev HasSpeciesProduction (P : Set (TermGroup C γ t.label.ord_le)) (b : ℕ → ℝ) : Prop :=
  F.withoutTheta.HasWeightedSpeciesProduction c P b

end DressedLoopForm

/-- The supremum over the space of the step is at most the supremum over the production domain
([WL] `eq:production-space`), if the pairs of the space of the step restrict into that domain. The
form is not assumed to lie in any class. -/
theorem FullDressedLoopForm.stepNorm_le_productionSup
    (H : FullDressedLoopForm t γ (d := d)) (bs : ℕ → DressedLoopBounds)
    {W : TermGroup C γ t.label.ord_le}
    (hinc : ∀ q ∈ H.stepSpace,
      (q.1.restrict (subset_univ _), q.2) ∈ H.productionSpace c bs W) :
    H.stepNorm W ≤ H.productionSup c bs W :=
  H.toDressedLoopForm.insertionSup_le fun q hq ↦
    H.enorm_insertion_le_productionSup c bs (p := (q.1.restrict (subset_univ _), q.2)) (hinc q hq)

/-- The size read on the space of the step is at most the supremum over the production domain
plus `|c_W|` ([WL] `eq:production-space`, `def:dressed-loop`(vii)), if the pairs of the space of
the step restrict into that domain. The form is not assumed to lie in any class. -/
theorem FullDressedLoopForm.productionSize_le_productionSup_add
    (H : FullDressedLoopForm t γ (d := d)) (bs : ℕ → DressedLoopBounds)
    {W : TermGroup C γ t.label.ord_le}
    (hinc : ∀ q ∈ H.stepSpace,
      (q.1.restrict (subset_univ _), q.2) ∈ H.productionSpace c bs W) :
    H.productionSize W ≤ H.productionSup c bs W + ‖H.subtracted W‖ₑ := by
  rw [DressedLoopForm.productionSize_eq]
  exact add_le_add (H.stepNorm_le_productionSup bs hinc) le_rfl

/-- A sufficient condition for the size comparison in [WL] `lem:cross-wrapping`(ii).
It suffices that the current points restrict into `eq:production-space`. -/
theorem FullDressedLoopForm.IsFullyDressed.productionSize_le_madeSize [Fintype κ]
    {π : ∀ i, UnitaryRep G (d i)} {H : FullDressedLoopForm t γ (d := d)}
    {bs : ℕ → DressedLoopBounds} {a : ℂ} {hG : G.LieInput}
    (h : H.IsFullyDressed π c bs a hG) {W : TermGroup C γ t.label.ord_le} (hW : W ∈ H.groups)
    (hinc : ∀ q ∈ H.stepSpace,
      (q.1.restrict (subset_univ _), q.2) ∈ H.productionSpace c bs W) :
    H.productionSize W ≤ H.madeSize W :=
  (H.productionSize_le_productionSup_add bs hinc).trans (h.productionSup_add_le W hW)

/-- [WL] `lem:cross-wrapping`(ii), second inequality of `eq:species-sums`.
Use `r D = ν_× d_k / M` or `c_att N_min / M`. The ratio condition is the iterated
`eq:rho-ratio` with `(1 + β₀)^6 ≤ 3`. -/
theorem sum_pow_mul_ofReal_expDecay_le {L : ℕ} {CS : ℝ} (hCS : 0 ≤ CS) {ρ : ℕ → ℝ} (hρ : 0 ≤ ρ k)
    (hratio : ∀ j ∈ Icc 1 k, ρ j ≤ 3 ^ (k - j) * ρ k) (hL : 3 ≤ L)
    {r : ℝ} {D : ℕ∞} (hx : ∀ m : ℕ, D = m → 2 ≤ r * m) :
    ∑ j ∈ Icc 1 k, (L : ℝ≥0∞) ^ (k - j) *
        ENNReal.ofReal (2 * CS * ρ j * expDecay (r * (L : ℝ) ^ (k - j)) D) ≤
      ENNReal.ofReal (4 * CS * ρ k * expDecay r D) := by
  by_cases htop : D = ⊤
  · simp [htop]
  obtain ⟨m, rfl⟩ := ENat.ne_top_iff_exists.1 htop
  have hx' := hx m rfl
  have hL' : 3 ≤ (L : ℝ) := by exact_mod_cast hL
  let f (i : ℕ) := (3 * (L : ℝ)) ^ i * Real.exp (-(r * m * (L : ℝ) ^ i))
  have hf (i : ℕ) : 0 ≤ f i := by unfold f; positivity
  have hinj : Set.InjOn (fun j ↦ k - j) ↑(Icc 1 k) := by
    intro j hj j' hj' he
    have := (mem_Icc.1 hj).2
    have := (mem_Icc.1 hj').2
    dsimp only at he
    omega
  have hsum : ∑ j ∈ Icc 1 k, f (k - j) ≤ 2 * Real.exp (-(r * m)) := by
    rw [← sum_image hinj]
    exact ((Real.summable_three_mul_pow_mul_exp_neg_mul_pow hx' hL').sum_le_tsum _
      fun i _ ↦ hf i).trans (Real.tsum_three_mul_pow_mul_exp_neg_mul_pow_le hx' hL')
  simp only [expDecay_natCast]
  calc
    _ ≤ ∑ j ∈ Icc 1 k, ENNReal.ofReal (2 * CS * ρ k * f (k - j)) := by
      refine sum_le_sum fun j hj ↦ ?_
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (Nat.cast_nonneg _),
        ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      rw [mul_right_comm r, show 2 * CS * ρ k * f (k - j) =
          (L : ℝ) ^ (k - j) * (2 * CS * (3 ^ (k - j) * ρ k) *
            Real.exp (-(r * m * (L : ℝ) ^ (k - j)))) by
        unfold f
        rw [mul_pow]
        ring]
      gcongr
      exact hratio j hj
    _ ≤ _ := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ mul_nonneg (by positivity) (hf _)),
        ← mul_sum]
      apply ENNReal.ofReal_le_ofReal
      exact (mul_le_mul_of_nonneg_left hsum (show 0 ≤ 2 * CS * ρ k by positivity)).trans
        (le_of_eq (by ring))

namespace DressedLoopForm

variable {P : Set (TermGroup C γ t.label.ord_le)} {b : ℕ → ℝ}

namespace HasWeightedSpeciesProduction

/-- Transfer a bound at each traversal of the production step along a pointwise comparison
of weights ([WL] `lem:cross-wrapping`(ii)). -/
private theorem of_le {w : TermGroup C γ t.label.ord_le → ℝ≥0∞}
    (hle : ∀ W ∈ P, F.productionWeight c W ≤ w W)
    (hprod : ∀ j (hj : j ≤ k) (𝔪 : κ × ℕ),
      ∑' W, {W | W ∈ P ∧ W.IsMadeAtStep j (hj.trans t.label.ord_le) (.inl 𝔪)}.indicator
        w W ≤ ENNReal.ofReal (b j)) :
    F.HasWeightedSpeciesProduction c P b := by
  intro j hj m
  refine le_trans ?_ (hprod j hj m)
  exact tsum_le_tsum fun W ↦ Set.indicator_le_indicator' fun hW ↦ hle W hW.1

/-- [WL] `lem:cross-wrapping`(ii) from the comparison of sizes by `lem:space-inclusion`
and `eq:species-production` with the interaction weight. -/
theorem of_madeWeight {H : FullDressedLoopForm t γ (d := d)}
    (hsize : ∀ W ∈ P, H.productionSize W ≤ H.madeSize W)
    (hprod : ∀ j (hj : j ≤ k) (𝔪 : κ × ℕ),
      ∑' W, {W | W ∈ P ∧ W.IsMadeAtStep j (hj.trans t.label.ord_le) (.inl 𝔪)}.indicator
        (H.productionMadeWeight c) W ≤ ENNReal.ofReal (b j)) :
    H.toDressedLoopForm.HasWeightedSpeciesProduction c P b := by
  refine of_le ?_ hprod
  intro W hW
  rw [FullDressedLoopForm.productionMadeWeight_eq]
  exact mul_le_mul' le_rfl (hsize W hW)

/-- Forget the interaction weight in [WL] `eq:species-production` when `θ` is nonnegative
on the species. -/
theorem hasSpeciesProduction (h : F.HasWeightedSpeciesProduction c P b)
    (hθ : ∀ W ∈ P, 0 ≤ F.θ W) : F.HasSpeciesProduction c P b := by
  refine of_le (F := F.withoutTheta) (w := F.productionWeight c) ?_ h
  intro W hW
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (add_le_add (hθ W hW) le_rfl))
    (Nat.cast_nonneg _)

/-- Count a generation over any finite covering set of traversals of its step
([WL] `lem:cross-wrapping`(ii), (iii)). -/
theorem tsum_species_made_le (h : F.HasWeightedSpeciesProduction c P b) {j : ℕ} (hj : j ≤ k)
    {A : Set (TermGroup C γ t.label.ord_le)} (V : Finset (κ × ℕ))
    (hA : ∀ W ∈ A, W ∈ P ∧ (W.1 : ℕ) + 1 = j ∧ ∃ m ∈ V, m ∈ W.2.traversalsAt (C.L ^ j)) :
    ∑' W, A.indicator (F.stepWeight c) W ≤ #V * ENNReal.ofReal (b j) := by
  exact TermGroup.tsum_made_le hj (h j hj) (fun W _ ↦ F.stepNorm_le_productionWeight c W) V hA

/-- [WL] `lem:cross-wrapping`(ii), the first inequality of both lines of `eq:species-sums`. -/
theorem tsum_species_le (h : F.HasWeightedSpeciesProduction c P b) (𝔫 : κ × ℕ) :
    ∑' W, {W | W ∈ P ∧ 𝔫 ∈ W.2.traversalsAt (C.L ^ k)}.indicator (F.stepWeight c) W ≤
      ∑ j ∈ Icc 1 k, (C.L : ℝ≥0∞) ^ (k - j) * ENNReal.ofReal (b j) := by
  let A (j : ℕ) : Set (TermGroup C γ t.label.ord_le) :=
    {W | W ∈ P ∧ (W.1 : ℕ) + 1 = j ∧ 𝔫 ∈ W.2.traversalsAt (C.L ^ k)}
  refine le_trans (ENNReal.tsum_indicator_le_sum_tsum_indicator (u := A)
    (g := fun _ ↦ F.stepWeight c) (s := Icc 1 k) ?_) (sum_le_sum ?_)
  · exact fun W hW ↦ ⟨_, mem_Icc.2 ⟨Nat.le_add_left 1 W.1.val, W.1.isLt⟩,
      ⟨hW.1, rfl, hW.2⟩, le_rfl⟩
  intro j hj
  have hjk := (mem_Icc.1 hj).2
  exact TermGroup.tsum_generation_le hjk (h j hjk) 𝔫
    (fun W _ _ _ ↦ F.stepNorm_le_productionWeight c W)

/-- Both inequalities of [WL] `eq:species-sums` together, including infinite separation. -/
theorem tsum_species_le_of_decay {CS : ℝ} (hCS : 0 ≤ CS) {ρ : ℕ → ℝ} (hρ : 0 ≤ ρ k)
    (hratio : ∀ j ∈ Icc 1 k, ρ j ≤ 3 ^ (k - j) * ρ k) (hL : 3 ≤ C.L)
    {r : ℝ} {D : ℕ∞} (hx : ∀ m : ℕ, D = m → 2 ≤ r * m)
    (h : F.HasWeightedSpeciesProduction c P
      (fun j ↦ 2 * CS * ρ j * expDecay (r * (C.L : ℝ) ^ (k - j)) D)) (𝔫 : κ × ℕ) :
    ∑' W, {W | W ∈ P ∧ 𝔫 ∈ W.2.traversalsAt (C.L ^ k)}.indicator (F.stepWeight c) W ≤
      ENNReal.ofReal (4 * CS * ρ k * expDecay r D) :=
  (h.tsum_species_le 𝔫).trans (sum_pow_mul_ofReal_expDecay_le hCS hρ hratio hL hx)

/-- [WL] `lem:cross-wrapping`(iii), last assertion. Count over the `P_j` traversals
of the loops at the step of production. The extent weight can even be retained. -/
theorem tsum_crossGroups_le [Fintype κ]
    (h : F.HasWeightedSpeciesProduction c {W | F.IsCrossSpecies W} b)
    {j : ℕ} (hj : j ≤ k) :
    ∑' W, (F.crossGroups j).indicator (F.stepWeight c) W ≤
      #(loopTraversals γ (C.L ^ j)) * ENNReal.ofReal (b j) := by
  refine h.tsum_species_made_le hj _ fun W hW ↦ ?_
  obtain ⟨m, hm⟩ := W.2.traversalsAt_nonempty (C.L ^ j)
  exact ⟨hW.1, hW.2, m, W.2.traversalsAt_subset_loopTraversals _ hm, hm⟩

end HasWeightedSpeciesProduction

/-- The size comparison of [WL] `lem:cross-wrapping`(ii) for bounds given without `e^{θ(W)}`. -/
theorem HasSpeciesProduction.of_madeWeight {H : FullDressedLoopForm t γ (d := d)}
    (hsize : ∀ W ∈ P, H.productionSize W ≤ H.madeSize W)
    (hprod : ∀ j (hj : j ≤ k) (𝔪 : κ × ℕ),
      ∑' W, {W | W ∈ P ∧ W.IsMadeAtStep j (hj.trans t.label.ord_le) (.inl 𝔪)}.indicator
        (H.madeWeight c) W ≤ ENNReal.ofReal (b j)) :
    H.toDressedLoopForm.HasSpeciesProduction c P b := by
  refine HasWeightedSpeciesProduction.of_le (F := H.withoutTheta) ?_ hprod
  intro W hW
  refine mul_le_mul' (le_of_eq ?_) (hsize W hW)
  rw [show H.withoutTheta.θ W = 0 from rfl, zero_add]

/-- Absorb θ into the spare size exponent of [WL] `eq:old-sum`. -/
theorem IsDressed.supWeight_le_stepWeight [Fintype κ] {π : ∀ i, UnitaryRep G (d i)}
    {u : DressedLoopBounds} {a : ℂ} {hG : G.LieInput}
    (h : F.IsDressed π c u a hG) {W : TermGroup C γ t.label.ord_le} (hW : W ∈ F.groups) :
    F.supWeight c W ≤ F.withoutTheta.stepWeight c W := by
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)) le_rfl
  simp only [withoutTheta, Pi.zero_apply, zero_add, TermGroup.sizeWeight, supSizeRate]
  linarith [h.θ_le W hW, mul_nonneg c.ν_pos.le W.2.size_nonneg]

/-- [WL] `lem:cross-wrapping`(iii), the old sum `eq:old-sum` from `eq:sup-clause` and the
two bounds of `eq:species-sums` after dropping their decay factors. -/
theorem IsDressed.oldSum_le [Fintype κ] {π : ∀ i, UnitaryRep G (d i)}
    {u : DressedLoopBounds} {a : ℂ} {hG : G.LieInput}
    (h : F.IsDressed π c u a hG) (hZ : t.label.NoLargeFields)
    {Cc CS ρ : ℝ} (hb : u.supBound ≤ Cc * ρ) (hCc : 0 ≤ Cc) (hCS : 0 ≤ CS) (hρ : 0 ≤ ρ)
    (hx : ∀ 𝔫, ∑' W, {W | F.IsCrossSpecies W ∧ 𝔫 ∈ W.2.traversalsAt (C.L ^ k)}.indicator
      (F.withoutTheta.stepWeight c) W ≤ ENNReal.ofReal (4 * CS * ρ))
    (hw : ∀ 𝔫, ∑' W, (F.wrappingGroups 𝔫).indicator (F.withoutTheta.stepWeight c) W ≤
      ENNReal.ofReal (4 * CS * ρ)) :
    F.oldSum c ≤ ENNReal.ofReal ((Cc + 8 * CS) * ρ) := by
  refine iSup_le fun 𝔫 ↦ ?_
  have hd : ∑' W, (F.deviationGroups 𝔫).indicator (F.supWeight c) W ≤
      ENNReal.ofReal (Cc * ρ) :=
    (h.tsum_stepNorm_le hZ 𝔫).trans (ENNReal.ofReal_le_ofReal hb)
  let X := {W | F.IsCrossSpecies W ∧ 𝔫 ∈ W.2.traversalsAt (C.L ^ k)}
  calc
    _ ≤ ∑' W, ((F.deviationGroups 𝔫).indicator (F.supWeight c) W +
        X.indicator (F.withoutTheta.stepWeight c) W +
        (F.wrappingGroups 𝔫).indicator (F.withoutTheta.stepWeight c) W) := by
      refine tsum_le_tsum fun W ↦ ?_
      by_cases hW : W ∈ F.groupsAt 𝔫
      · rw [Set.indicator_of_mem hW]
        have ha : W ∉ F.attached := by rw [h.attached_eq_empty hZ]; simp
        by_cases hc : W.2.IsCross
        · have hxW : W ∈ X := ⟨⟨hW.1, ha, hc⟩, hW.2⟩
          rw [Set.indicator_of_mem hxW]
          exact (h.supWeight_le_stepWeight hW.1).trans (le_add_self.trans le_self_add)
        rcases F.isDeviationSpecies_or_isWrappingSpecies hW.1 ha hc with hw' | hw'
        · have hm : W ∈ F.deviationGroups 𝔫 := ⟨hw', hW.2⟩
          rw [Set.indicator_of_mem hm]
          exact le_self_add.trans le_self_add
        · have hm : W ∈ F.wrappingGroups 𝔫 := ⟨hw', hW.2⟩
          rw [Set.indicator_of_mem hm]
          exact (h.supWeight_le_stepWeight hW.1).trans le_add_self
      · rw [Set.indicator_of_notMem hW]
        exact zero_le
    _ ≤ _ := by
      rw [tsum_add, tsum_add]
      refine (add_le_add (add_le_add hd (hx 𝔫)) (hw 𝔫)).trans ?_
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

end DressedLoopForm

open DressedLoopForm in
/-- The strong class supplies both weighted species estimates once the production sizes
dominate the current sizes ([WL] `lem:space-inclusion`, `lem:cross-wrapping`(ii)). -/
theorem FullDressedLoopForm.IsFullyDressed.hasWeightedSpeciesProduction [Fintype κ]
    {π : ∀ i, UnitaryRep G (d i)} {H : FullDressedLoopForm t γ (d := d)}
    {bs : ℕ → DressedLoopBounds} {a : ℂ} {hG : G.LieInput}
    (h : H.IsFullyDressed π c bs a hG) (hZ : t.label.NoLargeFields)
    (hsize : H.ControlsProductionSize) :
    H.toDressedLoopForm.HasWeightedSpeciesProduction c {W | H.IsCrossSpecies W}
      (fun j ↦ (bs j).crossProductionBound) ∧
    H.toDressedLoopForm.HasWeightedSpeciesProduction c {W | H.IsWrappingSpecies W}
      (fun j ↦ (bs j).wrapProductionBound) := by
  constructor
  · exact HasWeightedSpeciesProduction.of_madeWeight (fun W hW ↦ hsize W hW.1)
      fun j hj m ↦ h.tsum_madeWeight_cross_le hZ j hj (.inl m)
  · exact HasWeightedSpeciesProduction.of_madeWeight (fun W hW ↦ hsize W hW.1)
      fun j hj m ↦ h.tsum_madeWeight_wrapping_le hZ j hj (.inl m)

open DressedLoopForm in
/-- The strong class supplies both θ-free species estimates once the production sizes
dominate the current sizes ([WL] `lem:space-inclusion`, `lem:cross-wrapping`(ii)). -/
theorem FullDressedLoopForm.IsFullyDressed.hasSpeciesProduction [Fintype κ]
    {π : ∀ i, UnitaryRep G (d i)} {H : FullDressedLoopForm t γ (d := d)}
    {bs : ℕ → DressedLoopBounds} {a : ℂ} {hG : G.LieInput}
    (h : H.IsFullyDressed π c bs a hG) (hZ : t.label.NoLargeFields)
    (hsize : H.ControlsProductionSize) :
    H.toDressedLoopForm.HasSpeciesProduction c {W | H.IsCrossSpecies W}
      (fun j ↦ (bs j).crossProductionBound) ∧
    H.toDressedLoopForm.HasSpeciesProduction c {W | H.IsWrappingSpecies W}
      (fun j ↦ (bs j).wrapProductionBound) := by
  obtain ⟨hx, hw⟩ := h.hasWeightedSpeciesProduction hZ hsize
  exact ⟨hx.hasSpeciesProduction fun W hW ↦ h.θ_nonneg W hW.1,
    hw.hasSpeciesProduction fun W hW ↦ h.θ_nonneg W hW.1⟩

end CoreLean.WilsonLoop
