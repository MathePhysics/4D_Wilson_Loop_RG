module

public import CoreLean.WilsonLoop.Core.DensityDefined
public import CoreLean.WilsonLoop.Core.LayerGaugeCondition
public import CoreLean.WilsonLoop.Core.SupportRestriction

@[expose] public section

/-!
# The gauges over the boundary and relic terms of a density

Core, `lem:layer-gauge-condition`, for the label of a term of a density: a gauge field which is regular on the margin of the support of an old term (`CoreTerm.marginZone`) satisfies the
condition (E2) for the domains `Ω_l`, `l ≤ j`, of the label and the support of the term. The cubes of the index `i` which meet the support, and the neighbourhood of the distance `Ma_i`, lie
within the distance `21Ma_j` of the support, and in the set `W⁺` of the label.

* `Label.mem_supportPlus_of_mem_support`: `W⁺` contains the sites within one side of a cube of `π₁` of the support `W`.
* `Label.mem_Ω_of_dinf_le`: `Ω_i` contains the sites within the distance `27Ma_i` of `Ω_{i+1}`.
* `Label.exists_layerGauges_of_margin`: the condition (E2) over a set of sites, from the regularity of the gauge field on a margin of the set.
* `CoreTerm.exists_layerGauges_marginZone`: the condition (E2) over the support of an old term.
-/

open Set Filter
open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedUnit Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage WalkLocal PairConcrete WalkFamilies WalkBridge RetainedSmallField SequenceOperators BlockFormDirichlet BlockFormDirichlet.LayerBump
open Cubes CubeGrid Blocks

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {C : CubeSystem} {n : ℕ}

/-- The set `W⁺` contains the sites within one side of a cube of `π₁` of the support `W`. -/
theorem Label.mem_supportPlus_of_mem_support (ℓ : Label C n) {x y : Site C.size} (hy : y ∈ ℓ.support) (h : dinf x y ≤ C.M * C.L) : x ∈ ℓ.supportPlus := by
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · rw [ℓ.supportPlus_of_ord_eq_zero h0]
    exact Finset.mem_univ x
  replace hn : 1 ≤ n := hn
  rw [ℓ.support_of_one_le hn, CubeGrid.mem_unionSites, Cubes.mem_enlarge] at hy
  obtain ⟨c, hc, ht⟩ := hy
  rw [ℓ.supportPlus_of_one_le hn, CubeGrid.mem_unionSites, Cubes.enlargeIter_succ, Cubes.mem_enlarge]
  refine ⟨_, by rw [Cubes.enlargeIter_one]; exact Cubes.mem_enlarge.2 ⟨c, hc, ht⟩, ?_⟩
  exact CubeGrid.near_of_dinf_le_mul_side (r := 1) (by rw [C.pi_side, pow_one, one_mul, dinf_comm]; exact h)

/-- **The domain `Ω_i` contains the sites within the distance `27Ma_i` of `Ω_{i+1}`**, for `i + 1` at most the order of the label. -/
theorem Label.mem_Ω_of_dinf_le (ℓ : Label C n) {i : ℕ} (hi : i + 1 ≤ n) {x y : Site C.size} (hy : y ∈ ℓ.Ω (i + 1)) (h : dinf x y ≤ 27 * C.M * C.L ^ i) : x ∈ ℓ.Ω i := by
  rcases Nat.eq_zero_or_pos i with rfl | h0
  · exact (Finset.ext_iff.1 ℓ.toDomainSeq.Ω_zero x).2 (Finset.mem_univ x)
  by_contra hx
  have h1 := ℓ.sep i h0 (Nat.lt_of_succ_le hi) x (Finset.mem_compl.2 hx) y hy
  omega

section Set

variable [CompactSpace G.carrier] {R₀ : ℕ} [NeZero R₀]

/-- **The condition (E2) over a set of sites of a label**: let `A` be a set of sites and `j ≤ n`. A gauge field which is regular, with small constants, at the points of `W⁺` within the distance
`24Ma_j` of `A` has the gauges on the cubes of the classes of the domains `Ω_l`, `l ≤ j`, of the label which meet `A ∩ W`. -/
theorem Label.exists_layerGauges_of_margin (hG : G.LieInput) {L m₁ R₁ : ℕ} (hL28 : 28 ≤ L) (hOdd : Odd L) (hSize : 2 ≤ R₁ * L ^ m₁) (hBox : RetainedBoxGaugeTheorem hG L m₁ R₁) :
    ∃ c₀ Cg : ℝ, 0 < c₀ ∧ 0 ≤ Cg ∧ ∀ {C : CubeSystem} {n : ℕ} (ℓ : Label C n) (D : DomainSeq C.toScales C.eM C.eM_le_mT R₀), C.L = L → m₁ ≤ C.eM →
      C.L * (R₁ * C.L ^ m₁) ≤ C.L ^ C.eM → 1 ≤ C.k → ∀ {j : ℕ}, j ≤ n → j ≤ D.toSeqDom.k → ∀ (A : Finset (Site C.size)) {Ω : ℕ → Set (Tor (ellT D.toSeqDom.L D.toSeqDom.mT))}
      {U : Config N (SequenceAverages.N0 D.toSeqDom)} {τ r : ℕ → ℝ} {Br : ℝ}, (∀ l ≤ j, Ω l = C.toScales.toTorus (ℓ.Ω l)) → (∀ μ x, U μ x ∈ G.carrier) →
      IsRegularIn hG D.toSeqDom τ j Ω (extSet D.toSeqDom (C.toScales.toTorus A) (24 * ((D.toSeqDom.L : ℝ) ^ D.toSeqDom.mM * sp D.toSeqDom.L D.toSeqDom.k j)) ∩
        WalkFamilies.latSupport D.toSeqDom (Site.cast D.size_eq_N0 '' (ℓ.supportPlus : Set (Site C.size)))) U →
      (∀ l ≤ j, 0 ≤ τ l) → (∀ l ≤ j, (C.L : ℝ) ^ C.eM * τ (l - 1) ≤ c₀) → (∀ l ≤ j, Cg * τ (l - 1) ≤ Br * r l) →
      LayerGauges D.toSeqDom G Br Ω j (C.toScales.toTorus (A ∩ ℓ.support)) r U := by
  obtain ⟨c₀, Cg, hc₀, hCg, H⟩ := exists_layerGauges_of_regular (N := N) hG (show 3 ≤ L by omega) hOdd hSize hBox
  refine ⟨c₀, Cg, hc₀, hCg, ?_⟩
  intro C n ℓ D hCL hm hRM hk j hjn hjk A Ω U τ r Br hΩ hU hreg hτ hbud hr
  have ha := SequenceAverages.a0_pos D.toSeqDom
  have h28 : 28 ≤ C.L := hCL ▸ hL28
  -- the distances in numbers of sites
  have hdist : ∀ (b l : ℕ) (x y : Site C.size), dist (D.toSeqDom.ef (x.cast D.size_eq_N0)) (D.toSeqDom.ef (y.cast D.size_eq_N0)) ≤
      b * ((D.toSeqDom.L : ℝ) ^ D.toSeqDom.mM * sp D.toSeqDom.L D.toSeqDom.k l) → dinf x y ≤ b * (C.M * C.L ^ l) := fun b l x y h => by
    rw [dist_ef_eq, dinf_cast] at h
    have e : (b : ℝ) * ((D.toSeqDom.L : ℝ) ^ D.toSeqDom.mM * sp D.toSeqDom.L D.toSeqDom.k l) = ((b * (C.M * C.L ^ l) : ℕ) : ℝ) * SequenceAverages.a0 D.toSeqDom := by
      show (b : ℝ) * ((C.L : ℝ) ^ C.eM * ((C.L : ℝ) ^ l * eta C.L C.k)) = ((b * (C.L ^ C.eM * C.L ^ l) : ℕ) : ℝ) * eta C.L C.k
      push_cast
      ring
    rw [e] at h
    exact_mod_cast le_of_mul_le_mul_right h ha
  have hmem : ∀ l ≤ j, ∀ x : Site C.size, D.toSeqDom.ef (x.cast D.size_eq_N0) ∈ Ω l ↔ x ∈ ℓ.Ω l := fun l hl x => by
    rw [hΩ l hl, DomainSeq.ef_cast_eq_emb D x]
    exact Scales.emb_mem_toTorus
  have hM1 : 1 ≤ C.M := Nat.one_le_pow _ _ C.L_pos
  refine H D.toSeqDom hCL hm hRM hk hjk hU hreg hτ ?_ ?_ ?_ hbud hr
  · exact (hΩ 0 (Nat.zero_le _)).trans ((congrArg C.toScales.toTorus ℓ.toDomainSeq.Ω_zero).trans C.toScales.toTorus_univ)
  · intro l hl x y hx hd
    obtain ⟨x, rfl⟩ := Site.cast_surjective D.size_eq_N0 x
    obtain ⟨y, rfl⟩ := Site.cast_surjective D.size_eq_N0 y
    have h1 := hdist 2 l y x (by exact_mod_cast hd)
    refine (hmem l hl.le y).2 (ℓ.mem_Ω_of_dinf_le (by omega) ((hmem (l + 1) hl x).1 hx) (h1.trans ?_))
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by norm_num))
  · intro l hl w q y hq hwq hy hwy hwΩ
    obtain ⟨w, rfl⟩ := Site.cast_surjective D.size_eq_N0 w
    obtain ⟨q, rfl⟩ := Site.cast_surjective D.size_eq_N0 q
    obtain ⟨y, rfl⟩ := Site.cast_surjective D.size_eq_N0 y
    have hq' : q ∈ A ∩ ℓ.support := by
      rw [DomainSeq.ef_cast_eq_emb D q] at hq
      exact Scales.emb_mem_toTorus.1 hq
    have h1 := hdist 21 l w q (by exact_mod_cast hwq)
    have h2 := hdist 1 l w y (by rw [Nat.cast_one, one_mul]; exact hwy)
    have hy' := (hmem l hl y).1 hy
    refine ⟨⟨_, ?_, hwq.trans ?_⟩, ef_mem_latSupport.2 ⟨w, ?_, rfl⟩⟩
    · rw [DomainSeq.ef_cast_eq_emb D q]
      exact Scales.emb_mem_toTorus.2 (Finset.mem_inter.1 hq').1
    · exact mul_le_mul (by norm_num) (mul_le_mul_of_nonneg_left (sp_mono (S := D.toSeqDom) hl) (by positivity))
        (mul_nonneg (by positivity) (Lattices.sp_pos (k := D.toSeqDom.k) D.toSeqDom.Lpos l).le) (by norm_num)
    · rcases l with _ | l
      · refine ℓ.mem_supportPlus_of_mem_support (Finset.mem_inter.1 hq').2 (h1.trans ?_)
        rw [pow_zero, mul_one, mul_comm]
        exact Nat.mul_le_mul_left _ (by omega)
      · rcases l with _ | l
        · refine ℓ.mem_supportPlus_of_dinf_le hy' (h2.trans ?_)
          rw [zero_add, pow_one]
          exact Nat.mul_le_mul_right _ (by norm_num)
        · have h3 : w ∈ ℓ.Ω (l + 1) := (hmem (l + 1) (Nat.le_of_succ_le hl) w).1 hwΩ
          refine ℓ.mem_supportPlus_of_dinf_le (ℓ.toDomainSeq.Ω_anti (Nat.le_add_left 1 l) h3) ?_
          rw [dinf_self]
          exact Nat.zero_le _

end Set

namespace CoreTerm

variable [CompactSpace G.carrier] {R₀ : ℕ} [NeZero R₀]

/-- **The condition (E2) over an old term**: a gauge field which is regular on the margin of the support of the term of the index `i`, with small constants, has the gauges on the cubes of the
classes of the domains `Ω_l`, `l ≤ j`, of the label which meet the support of the term in `W`. -/
theorem exists_layerGauges_marginZone (hG : G.LieInput) {L m₁ R₁ : ℕ} (hL28 : 28 ≤ L) (hOdd : Odd L) (hSize : 2 ≤ R₁ * L ^ m₁) (hBox : RetainedBoxGaugeTheorem hG L m₁ R₁) :
    ∃ c₀ Cg : ℝ, 0 < c₀ ∧ 0 ≤ Cg ∧ ∀ {C : CubeSystem} {n : ℕ} (t : CoreTerm C G n) (D : DomainSeq C.toScales C.eM C.eM_le_mT R₀) (hn : n ≤ D.toSeqDom.k), C.L = L → m₁ ≤ C.eM →
      C.L * (R₁ * C.L ^ m₁) ≤ C.L ^ C.eM → 1 ≤ C.k → ∀ (i : FinerIdx (S := D.toSeqDom) hn ⊕ {r // r ∈ t.label.relics}) {Ω : ℕ → Set (Tor (ellT D.toSeqDom.L D.toSeqDom.mT))}
      {U : Config N (SequenceAverages.N0 D.toSeqDom)} {τ r : ℕ → ℝ} {Br : ℝ}, (∀ l ≤ ((t.action.bdIdx t.label D hn i).1 : ℕ), Ω l = C.toScales.toTorus (t.label.Ω l)) →
      (∀ μ x, U μ x ∈ G.carrier) → IsRegularIn hG D.toSeqDom τ (t.action.bdIdx t.label D hn i).1 Ω (t.marginZone D hn i) U →
      (∀ l ≤ ((t.action.bdIdx t.label D hn i).1 : ℕ), 0 ≤ τ l) → (∀ l ≤ ((t.action.bdIdx t.label D hn i).1 : ℕ), (C.L : ℝ) ^ C.eM * τ (l - 1) ≤ c₀) →
      (∀ l ≤ ((t.action.bdIdx t.label D hn i).1 : ℕ), Cg * τ (l - 1) ≤ Br * r l) →
      LayerGauges D.toSeqDom G Br Ω (t.action.bdIdx t.label D hn i).1 (C.toScales.toTorus (t.oldSupport D hn i ∩ t.label.support)) r U := by
  obtain ⟨c₀, Cg, hc₀, hCg, H⟩ := Label.exists_layerGauges_of_margin (R₀ := R₀) (N := N) hG hL28 hOdd hSize hBox
  exact ⟨c₀, Cg, hc₀, hCg, fun t D hn hCL hm hRM hk i _ _ _ _ _ hΩ hU hreg hτ hbud hr => H t.label D hCL hm hRM hk (Nat.lt_succ_iff.1 (t.action.bdIdx t.label D hn i).1.2)
    ((Nat.lt_succ_iff.1 (t.action.bdIdx t.label D hn i).1.2).trans hn) (t.oldSupport D hn i) hΩ hU hreg hτ hbud hr⟩

end CoreTerm

end CoreLean.WilsonLoop

end
