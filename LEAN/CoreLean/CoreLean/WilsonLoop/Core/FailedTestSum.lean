module

public import CoreLean.WilsonLoop.Core.FailedDeviationTest
public import CoreLean.WilsonLoop.Core.StepComponentCubes
public import CoreLean.WilsonLoop.Core.ZetaComponents
public import CoreLean.WilsonLoop.Core.ZetaProduct

/-!
# The action of a component at all its failed tests

The cubes of `𝗋_{n+1}` which contain a cube of a pair `(𝖯, 𝖰)` have a subfamily of the proportion `9⁻⁴`
whose neighbourhoods are disjoint.  So the lower bounds of the action at the single failed tests
add up over a component (Core, the proof of `lem:step-component-factor`, "the failed tests of the
plaquettes and of the deviation").

## Main statements

* `CoreLean.WilsonLoop.exists_separated_subset`: the separated subfamily.
* `CoreLean.WilsonLoop.Label.exists_gaugePoints_mul_card_le`: the bound of a component.

## References

* Core, `lem:step-component-factor`, `eq:step-component-action`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator ENNReal

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Cubes CubeGrid HistoryTests

/-- **A family of cubes has a subfamily of the proportion `(2k + 1)⁻⁴`** at mutual distances of more
than `k` cubes. -/
theorem exists_separated_subset {m : ℕ} [NeZero m] (k : ℕ) (F : Finset (Fin 4 → ZMod m)) :
    ∃ S ⊆ F, (∀ q ∈ S, ∀ q' ∈ S, q ≠ q' → ¬ Near k q q') ∧ #F ≤ (2 * k + 1) ^ 4 * #S := by
  classical
  suffices h : ∃ S ⊆ F, (∀ q ∈ S, ∀ q' ∈ S, q ≠ q' → ¬ Near k q q') ∧ F ⊆ enlargeIter k S by
    obtain ⟨S, h1, h2, h3⟩ := h
    exact ⟨S, h1, h2, (card_le_card h3).trans (card_enlargeIter_le_two_mul_add_one k S)⟩
  induction F using Finset.induction_on with
  | empty => exact ⟨∅, subset_rfl, by simp, empty_subset _⟩
  | insert a F _ ih =>
    obtain ⟨S, h1, h2, h3⟩ := ih
    by_cases ha : a ∈ enlargeIter k S
    · exact ⟨S, h1.trans (subset_insert _ _), h2, insert_subset ha h3⟩
    · have ha' : ∀ q ∈ S, ¬ Near k q a := fun q hq h ↦ ha (mem_enlargeIter.2 ⟨q, hq, h⟩)
      refine ⟨insert a S, insert_subset_insert a h1, fun q hq q' hq' hne ↦ ?_, insert_subset
        (subset_enlargeIter k _ (mem_insert_self a S))
        (h3.trans (enlargeIter_mono (subset_insert a S) k))⟩
      rcases mem_insert.1 hq with h₁ | h₁ <;> rcases mem_insert.1 hq' with h₂ | h₂
      exacts [absurd (h₁.trans h₂.symm) hne, fun h ↦ ha' _ h₂ (h₁ ▸ h.symm), h₂ ▸ ha' _ h₁,
        h2 _ h₁ _ h₂ hne]

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {C : CubeSystem} {n : ℕ} {hk : n < C.k}

theorem failedTestNbhd_subset_enlarge (c : (C.s (n + 1) hk).Idx) :
    failedTestNbhd hk c ⊆ (C.r (n + 1) hk).unionSites (enlarge {Label.sCube hk c}) := by
  have h1 := four_mul_failedTestRadius_le (C := C) (n := n)
  refine siteNbhd_unionSites_subset_enlarge (C.r (n + 1) hk) (ρ := failedTestRadius C n) ?_ |>.trans'
    (siteNbhd_mono (fun x hx ↦ ?_) le_rfl)
  · rw [C.r_side]; omega
  · rw [mem_unionSites, mem_singleton] at hx ⊢
    rw [← hx]
    exact (parent_cubeOf (C.s_side_dvd_r hk) x).symm

namespace Label

variable {ℓ : Label C n} {P Q : Finset (C.s (n + 1) hk).Idx}

/-- The points of the gauge fixing near `□'` are at most `(3MR_{n+1})⁴`. -/
theorem card_gaugePointsIn_failedTestNbhd_le (c : (C.s (n + 1) hk).Idx) :
    #(gaugePointsIn ℓ hk P Q (failedTestNbhd hk c)) ≤ (3 * (C.M * C.R (n + 1))) ^ 4 := by
  have h1 : gaugePointsIn ℓ hk P Q (failedTestNbhd hk c) ⊆ (C.cells (n + 1) hk).pointsIn
      ((C.r (n + 1) hk).unionSites (enlargeIter 1 {sCube hk c})) := fun y hy ↦
    mem_pointsIn.2 (failedTestNbhd_subset_enlarge c (mem_filter.1 hy).2)
  refine (card_le_card h1).trans ?_
  have h2 : (C.r (n + 1) hk).side / (C.cells (n + 1) hk).side = C.M * C.R (n + 1) := by
    rw [C.r_side, Scales.cells_side, Nat.mul_div_cancel _ (Nat.pow_pos C.L_pos)]
  rw [card_pointsIn_unionSites (C.cells_side_dvd_r hk), h2, mul_pow 3]
  refine Nat.mul_le_mul_right _ ?_
  simpa using card_enlargeIter_le_two_mul_add_one 1 ({sCube hk c} : Finset (C.r (n + 1) hk).Idx)

/-- A constant coupling function is a factor of the action. -/
theorem mul_regionAction_one {m : ℕ} [NeZero m] {N : ℕ} (κ : ℝ) (S : Finset (Site m × Fin 4 × Fin 4))
    (U : Config N m) : κ * regionAction (fun _ ↦ 1) S U = regionAction (fun _ ↦ κ) S U := by
  rw [regionAction, regionAction, ← Complex.re_ofReal_mul]
  refine congrArg Complex.re ?_
  simp only [plaquetteAction, mul_sum]
  refine sum_congr rfl fun x _ ↦ sum_congr rfl fun μ _ ↦ sum_congr rfl fun ν _ ↦ ?_
  split_ifs <;> simp

variable [CompactSpace G.carrier] {σ : ℓ.StepChoice hk} {hLR : 27 < 8 * C.L * C.R (n + 1)}
  {X : Finset (C.pi (n + 1) hk).Idx}

open Classical in
/-- **The action of a component at its failed tests** (Core, the proof of
`lem:step-component-factor`): for a pair `(𝖯, 𝖰)` of a component `X` of the region `Z_{n+1}` of a
step there is a set `𝖯₀` of points of the gauge fixing in `X`, at most `(3MR_{n+1})⁴` for each cube of
`𝗋_{n+1}` which contains a cube of `𝖯` or `𝖰`, with the following property. Let `𝒦` be a set of
configurations, `V` a field, and `m` a number such that each `U ∈ 𝒦` has at each cube of `𝖯` or `𝖰`,
with the summands of the gauge fixing at `V` near the cube, an action of at least `m`, and let `w ≥ 0`
be a coupling function with the value `κ` near these cubes. Then each `U ∈ 𝒦` has, with the summands
of `𝖯₀`, an action of at least `9⁻⁴ κ m` for each of the cubes of `𝗋_{n+1}`, on the plaquettes of `X`
which are plaquettes of no component of `Z_n`. -/
theorem exists_gaugePoints_mul_card_le (hX : X ∈ (ℓ.step σ hLR).largeComponents)
    (hpair : (P, Q) ∈ ℓ.zetaPairs hk σ.region (compCubes σ hLR X)) :
    ∃ P₀ ⊆ (ℓ.gaugePointsOff hk P σ.region).filter (cellCube hk · ∈ compCubes σ hLR X),
      #P₀ ≤ (3 * (C.M * C.R (n + 1))) ^ 4 * #((P ∪ Q).image (sCube hk)) ∧
      ∀ (𝔱 : TransportRule G C.toScales) (V : GField G (C.cellNum n)) {𝒦 : Set (GField G C.size)} {m : ℝ}
        (_ : ∀ c ∈ P ∪ Q, ∀ U ∈ 𝒦, m ≤
          regionAction (fun _ ↦ 1) (plaquettesBasedIn (failedTestNbhd hk c)) U.toConfig +
            𝔱.gaugeFixingFunction n hk (gaugePointsIn ℓ hk P Q (failedTestNbhd hk c)) V) (_ : 0 ≤ m)
        {w : Site C.size → ℝ} {κ : ℝ} (_ : 0 ≤ κ) (_ : ∀ c ∈ P ∪ Q, ∀ x ∈ failedTestNbhd hk c, w x = κ)
        (_ : ∀ x ∈ (C.pi (n + 1) hk).unionSites X, 0 ≤ w x)
        (Zs : Finset (Finset (C.pi n ℓ.ord_le).Idx)) (_ : ∀ Z ∈ Zs, Z ∈ ℓ.largeComponents),
        ∀ U ∈ 𝒦, κ * (m / 9 ^ 4 * #((P ∪ Q).image (sCube hk))) ≤
          regionAction w (plaquettesIn ((C.pi (n + 1) hk).unionSites X) \
            Zs.biUnion fun Z ↦ plaquettesIn ((C.pi n ℓ.ord_le).unionSites Z)) U.toConfig +
            κ * 𝔱.gaugeFixingFunction n hk P₀ V := by
  obtain ⟨hPX, hQX, hP4, hQ2, hΩ⟩ := mem_zetaPairs.1 hpair
  have hPD : P ⊆ refine (C.s (n + 1) hk) (C.r (n + 1) hk) (ℓ.D₁ hk) := fun c hc ↦
    mem_refine.2 (hPX c hc).2
  have hQD : Q ⊆ refine (C.s (n + 1) hk) (C.r (n + 1) hk) (ℓ.D₃ hk P) := fun c hc ↦
    mem_refine.2 (hQX c hc).2
  have hsites := unionSites_compCubes hX
  -- the points near the tests lie in the component
  have hHX : ∀ c ∈ P ∪ Q, deviationHull hk c ⊆ (C.r (n + 1) hk).unionSites (compCubes σ hLR X) :=
    fun c hc ↦ (deviationHull_subset_enlargeIter c).trans (unionSites_mono fun q hq ↦ by
      obtain ⟨q₀, hq₀, hqq⟩ := mem_enlargeIter.1 hq
      obtain rfl := mem_singleton.1 hq₀
      rcases mem_union.1 hc with h1 | h1
      · exact hP4 (enlargeIter_mono_left (by omega : 2 ≤ 4) _
          (mem_enlargeIter.2 ⟨_, mem_meet.2 ⟨c, rfl, c, h1, near_refl 1 c⟩, hqq⟩))
      · exact hQ2 (mem_enlargeIter.2 ⟨_, mem_meet.2 ⟨c, rfl, c, h1, near_refl 1 c⟩, hqq⟩))
  obtain ⟨S, hSF, hSsep, hScard⟩ := exists_separated_subset 4 ((P ∪ Q).image (sCube hk))
  have hch : ∀ q : S, ∃ c ∈ P ∪ Q, sCube hk c = q.1 := fun q ↦ mem_image.1 (hSF q.2)
  choose e he heq using hch
  -- the neighbourhoods of the chosen cubes are disjoint
  have hdisj : ∀ q q' : S, q ≠ q' → Disjoint (failedTestNbhd hk (e q)) (failedTestNbhd hk (e q')) :=
    fun q q' hne ↦ disjoint_left.2 fun x hx hx' ↦ by
      obtain ⟨a, ha, hax⟩ := mem_enlarge.1 (mem_unionSites.1 (failedTestNbhd_subset_enlarge _ hx))
      obtain ⟨b, hb, hbx⟩ := mem_enlarge.1 (mem_unionSites.1 (failedTestNbhd_subset_enlarge _ hx'))
      rw [mem_singleton, heq] at ha hb
      subst ha hb
      exact hSsep _ q.2 _ q'.2 (fun h1 ↦ hne (Subtype.ext h1))
        ((Near.trans hax (Near.symm hbx)).mono (by norm_num))
  set P₀ : Finset (C.cells (n + 1) hk).Idx :=
    univ.biUnion fun q : S ↦ gaugePointsIn ℓ hk P Q (failedTestNbhd hk (e q)) with hP₀
  have hdG : ((univ : Finset S) : Set S).PairwiseDisjoint
      fun q ↦ gaugePointsIn ℓ hk P Q (failedTestNbhd hk (e q)) := fun q _ q' _ hne ↦
    disjoint_left.2 fun y hy hy' ↦
      disjoint_left.1 (hdisj q q' hne) (mem_filter.1 hy).2 (mem_filter.1 hy').2
  have hdA : ((univ : Finset S) : Set S).PairwiseDisjoint
      fun q ↦ plaquettesBasedIn (failedTestNbhd hk (e q)) := fun q _ q' _ hne ↦
    disjoint_left.2 fun p hp hp' ↦
      disjoint_left.1 (hdisj q q' hne) (mem_filter.1 hp).2 (mem_filter.1 hp').2
  have hSle : #S ≤ #((P ∪ Q).image (sCube hk)) := card_le_card hSF
  refine ⟨P₀, fun y hy ↦ ?_, ?_, fun 𝔱 V 𝒦 m h hm w κ hκ hw hw₀ Zs hZs U hU ↦ ?_⟩
  · obtain ⟨q, -, hq⟩ := mem_biUnion.1 hy
    obtain ⟨h1, h2⟩ := mem_filter.1 hq
    obtain ⟨h3, h4⟩ := mem_filter.1 h1
    have h5 := mem_unionSites.1 (hHX _ (he q) (failedTestNbhd_subset_deviationHull hk _ h2))
    exact mem_filter.2 ⟨mem_filter.2 ⟨h3, fun h6 ↦ h4 (mem_unionSites.2
      ((hΩ _ h5).2 (mem_unionSites.1 h6)))⟩, h5⟩
  · refine card_biUnion_le.trans ((sum_le_sum fun q _ ↦
      card_gaugePointsIn_failedTestNbhd_le (e q)).trans ?_)
    rw [sum_const, card_univ, Fintype.card_coe, smul_eq_mul, mul_comm]
    exact Nat.mul_le_mul_left _ hSle
  -- the sum of the bounds of the chosen cubes
  have hG : ∑ q : S, 𝔱.gaugeFixingFunction n hk (gaugePointsIn ℓ hk P Q (failedTestNbhd hk (e q))) V =
      𝔱.gaugeFixingFunction n hk P₀ V := by
    rw [𝔱.gaugeFixingFunction_eq_sum P₀, hP₀, sum_biUnion hdG]
    exact sum_congr rfl fun q _ ↦ 𝔱.gaugeFixingFunction_eq_sum _ V
  have hA : ∑ q : S, κ * regionAction (fun _ ↦ 1) (plaquettesBasedIn (failedTestNbhd hk (e q)))
      U.toConfig ≤ regionAction w (plaquettesIn ((C.pi (n + 1) hk).unionSites X) \
          Zs.biUnion fun Z ↦ plaquettesIn ((C.pi n ℓ.ord_le).unionSites Z)) U.toConfig := by
    have h0 : ∀ q : S, κ * regionAction (fun _ ↦ 1) (plaquettesBasedIn (failedTestNbhd hk (e q)))
        U.toConfig = regionAction w (plaquettesBasedIn (failedTestNbhd hk (e q))) U.toConfig :=
      fun q ↦ by
        rw [mul_regionAction_one]
        exact regionAction_congr fun p hp ↦ (hw _ (he q) _ (mem_filter.1 hp).2).symm
    simp only [h0]
    rw [← regionAction_biUnion univ _ hdA]
    refine regionAction_le_of_subset (fun p hp ↦ ?_) (fun p hp ↦ hw₀ _ ((mem_plaquettesIn.1
      (mem_sdiff.1 (mem_sdiff.1 hp).1).1).2 (mem_plaqCorners_self p.1 p.2.1 p.2.2)))
      U.isGaugeField_toConfig
    obtain ⟨q, -, hq⟩ := mem_biUnion.1 hp
    obtain ⟨h1, h2⟩ := mem_filter.1 hq
    refine mem_sdiff.2 ⟨mem_plaquettesIn.2 ⟨(mem_plaquettesIn.1 h1).1, fun w hw ↦ ?_⟩, fun h3 ↦ ?_⟩
    · -- the corners lie in `H`
      obtain ⟨y, hy, hxy⟩ := mem_siteNbhd.1 h2
      have h4 := hsites ▸ hHX _ (he q)
      refine h4 (mem_siteNbhd.2 ⟨y, hy, ?_⟩)
      have h5 := dinf_le_two_of_mem_plaqCorners hw
      have h6 := dinf_triangle w p.1 y
      have h7 := four_mul_failedTestRadius_le (C := C) (n := n)
      have h8 : 9 ≤ C.R (n + 1) * (C.M * C.L ^ (n + 1)) := by
        have h11 : 3 ^ 2 ≤ C.M := (Nat.pow_le_pow_left C.three_le_L 2).trans
          (Nat.pow_le_pow_right C.L_pos (by have := C.eM₂_add_two_le; omega))
        have h12 : 1 ≤ C.R (n + 1) * C.L ^ (n + 1) :=
          Nat.mul_pos (Nat.pow_pos C.L_pos) (Nat.pow_pos C.L_pos)
        calc 9 = 3 ^ 2 * 1 := by norm_num
          _ ≤ C.M * (C.R (n + 1) * C.L ^ (n + 1)) := Nat.mul_le_mul h11 h12
          _ = _ := by ring
      have e1 : 2 * C.M * C.R (n + 1) * C.L ^ (n + 1) = 2 * (C.R (n + 1) * (C.M * C.L ^ (n + 1))) := by
        ring
      have e2 : C.M * C.R (n + 1) * C.L ^ (n + 1) = C.R (n + 1) * (C.M * C.L ^ (n + 1)) := by ring
      rw [e2] at h7
      rw [e1]
      omega
    · -- and the base point in `Λ_n`
      obtain ⟨Z, hZ, h4⟩ := mem_biUnion.1 h3
      have h5 := unionSites_subset_Z_of_mem_largeComponents (hZs Z hZ)
        ((mem_plaquettesIn.1 h4).2 (mem_plaqCorners_self p.1 p.2.1 p.2.2))
      exact mem_compl.1 h5 (deviationHull_subset_Λ hPD hQD (he q)
        (failedTestNbhd_subset_deviationHull hk _ h2))
  have hsum := card_nsmul_le_sum (univ : Finset S) _ m fun q _ ↦ h _ (he q) U hU
  rw [sum_add_distrib, hG, card_univ, Fintype.card_coe, nsmul_eq_mul] at hsum
  have h1 : (#((P ∪ Q).image (sCube hk)) : ℝ) ≤ 9 ^ 4 * #S := by exact_mod_cast hScard
  have h2 := mul_le_mul_of_nonneg_left h1 hm
  have h3 : m / 9 ^ 4 * #((P ∪ Q).image (sCube hk)) ≤ #S * m := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by norm_num)]
    linarith only [h2]
  have h4 := mul_le_mul_of_nonneg_left (h3.trans hsum) hκ
  rw [mul_add, mul_sum] at h4
  linarith only [h4, hA]

end Label

end CoreLean.WilsonLoop

end

end
