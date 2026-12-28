module

public import CoreLean.WilsonLoop.Core.StepFamilyInner
public import CoreLean.WilsonLoop.Core.StepCounts
public import CoreLean.StepNewTerms

@[expose] public section

/-!
# The bounds of the terms of `P(X)` in the linear size of `X`

Core, the proof of `thm:step-density` ("The bounds on the new terms"): the bounds of the parts of the numbers `P(X)` and of the subtracted terms are at most a number times
`e^{-κd_{n+1}(X)}`. For the terms of the determinants, the terms `𝖹(X)`, and the regular terms the number depends on the constants chosen before `B₀`; for the others it is
small with the couplings.

* `PairTerms.DetData.bound_le`, `sum_const_Xc_le`, `const_le_exp_of_le_fifteen`: the terms of the determinants, and the terms `𝖹(X)`, which are zero unless `d_{n+1}(X) ≤ 15`.
* `sum_activityCentre_le`: the sums over the domains `Y` which are collected into `X`.
* `BoundaryChangeStep.card_jacobianBonds_le`, `BoundaryChangeStep.linSize_eq_zero_of_mem_jacobianBonds`: the terms `𝖩(X)`, which belong to single cubes.
* `card_pointsIn_mul_exp_le`: the regular terms, summed over the points of `X`.
-/

open Finset

open scoped Classical Matrix Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedUnit RetainedSmallField PairTerms WalkFamilies WalkBridge PartitionUnity
open CoreLean.WilsonLoop CoreLean.WilsonLoop.Cubes CoreLean.WilsonLoop.CubeGrid

/-- **The bound of a term of the determinants** in the linear size of its domain. -/
theorem PairTerms.DetData.bound_le {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {P : PairTerms.Setting} (D : PairTerms.DetData P G)
    {X : Set (Tor (ellT P.S.L P.S.mT))} (hXd : IsLocDomain P.S (P.n + 1) X) (hne : X.Nonempty) :
    D.Cdet hG * (P.cen X).card * Real.exp (-(D.κ₁ - 1) * (P.cen X).card) ≤ D.Cdet hG * Real.exp (-(D.κ₁ - 2) * linearSize P.S (P.n + 1) X) := by
  have hZc : IsCubeUnion P.S (gridSide P.S (P.S.L ^ P.S.mM) (P.n + 1)) X := hXd.isCubeUnion
  have hd : linearSize P.S (P.n + 1) X ≤ ((P.cen X).card : ℝ) - 1 := by
    refine linearSize_le_card (by have := P.hn; omega) hXd hne (fun c hc => ?_) (Set.ext fun y => ?_)
    · rw [← P.side_eq]; exact (P.mem_cen.1 hc).1
    · rw [← P.side_eq]; exact (P.mem_cen_union hZc).symm
  obtain ⟨k, hk⟩ : ∃ k : ℝ, k = ((P.cen X).card : ℝ) := ⟨_, rfl⟩
  rw [← hk] at hd ⊢
  have hB := majorant_nonneg D.hK
  have hC0 : 0 ≤ D.Cdet hG := by unfold DetData.Cdet countND; positivity
  have hkexp : k * Real.exp (-k) ≤ 1 := by
    have := Real.add_one_le_exp k
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos k)]
    linarith only [this]
  have he : k * Real.exp (-(D.κ₁ - 1) * k) = (k * Real.exp (-k)) * Real.exp (-(D.κ₁ - 2) * k) := by
    rw [mul_assoc, ← Real.exp_add]; ring_nf
  have hdk : -(D.κ₁ - 2) * k ≤ -(D.κ₁ - 2) * linearSize P.S (P.n + 1) X := by
    have h2 : 0 ≤ D.κ₁ - 2 := by linarith only [D.hκ₁]
    have h3 := mul_le_mul_of_nonneg_left (show linearSize P.S (P.n + 1) X ≤ k by linarith only [hd]) h2
    linarith only [h3]
  rw [mul_assoc, he]
  exact mul_le_mul_of_nonneg_left ((mul_le_mul hkexp (Real.exp_le_exp.2 hdk) (Real.exp_pos _).le zero_le_one).trans_eq (one_mul _)) hC0

namespace WilsonLoop

/-- A constant is at most `e^{15κ}` times itself times `e^{-κd}`, for `d ≤ 15`. -/
theorem const_le_exp_of_le_fifteen {κ d a : ℝ} (hκ : 0 ≤ κ) (hd : d ≤ 15) (ha : 0 ≤ a) : a ≤ a * Real.exp (15 * κ) * Real.exp (-(κ * d)) := by
  rw [mul_assoc, ← Real.exp_add]
  refine le_mul_of_one_le_right ha (Real.one_le_exp ?_)
  have := mul_le_mul_of_nonneg_left hd hκ
  linarith only [this]

/-- **The sum of a constant over the bonds `c` with `X_c = X`**: there are at most `64M⁴`, and none unless `d_{n+1}(X) ≤ 15`. -/
theorem sum_const_Xc_le (P : PairTerms.Setting) {X : Set (Tor (ellT P.S.L P.S.mT))} {p : Bd P.S (P.n + 1) → Prop} {κ a : ℝ} (hκ : 0 ≤ κ) (ha : 0 ≤ a) :
    ∑ _c ∈ univ.filter (fun c : Bd P.S (P.n + 1) => p c ∧ PairTerms.Xc P.S P.n (levelPoint P.S (P.n + 1) c.2) = X), a ≤
      64 * ((P.S.L : ℝ) ^ P.S.mM) ^ 4 * a * Real.exp (15 * κ) * Real.exp (-(κ * linearSize P.S (P.n + 1) X)) := by
  rw [sum_const, nsmul_eq_mul]
  have h64 : 0 ≤ 64 * ((P.S.L : ℝ) ^ P.S.mM) ^ 4 * a := by positivity
  rcases (univ.filter (fun c : Bd P.S (P.n + 1) => p c ∧ PairTerms.Xc P.S P.n (levelPoint P.S (P.n + 1) c.2) = X)).eq_empty_or_nonempty with h0 | ⟨c, hc⟩
  · rw [h0, card_empty, Nat.cast_zero, zero_mul]
    positivity
  · have h15 : linearSize P.S (P.n + 1) X ≤ 15 := by
      rw [← (mem_filter.1 hc).2.2]
      exact Xc_linearSize (by have := P.hL; omega) (by have := P.hn; omega) _
    have h1 : (univ.filter (fun c : Bd P.S (P.n + 1) => p c ∧ PairTerms.Xc P.S P.n (levelPoint P.S (P.n + 1) c.2) = X)).card ≤ 64 * (P.S.L ^ P.S.mM) ^ 4 :=
      (card_le_card (fun c hc => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hc).2.2⟩)).trans (card_bonds_le P X)
    have h2 : ((univ.filter (fun c : Bd P.S (P.n + 1) => p c ∧ PairTerms.Xc P.S P.n (levelPoint P.S (P.n + 1) c.2) = X)).card : ℝ) ≤ 64 * ((P.S.L : ℝ) ^ P.S.mM) ^ 4 := by
      exact_mod_cast h1
    exact (mul_le_mul_of_nonneg_right h2 ha).trans (const_le_exp_of_le_fifteen hκ h15 h64)

/-- The factor of the sums over the domains which are collected into a domain of the next scale, for the ratio `t` of the sides. -/
def activitySumConst (κ : ℝ) (t : ℕ) : ℝ := 2 ^ 9 * (2 ^ (6 * 2 ^ 10) + 1) * (t : ℝ) ^ 4 * Real.exp (20 * (4 / 5 * κ - kappaC))

theorem activitySumConst_nonneg (κ : ℝ) (t : ℕ) : 0 ≤ activitySumConst κ t := by unfold activitySumConst; positivity

/-- **The sum of the bounds of the potentials which are collected into `X`** (Core, `lem:potential-collection`), at the rate `23κ/20`. -/
theorem sum_activityCentre_le {m : ℕ} [NeZero m] {g H : CubeGrid m} (h : g.side ∣ H.side) (hL : 49 ≤ H.side / g.side) {κ ε : ℝ} (hκ : 5 * (kappaC + 1) ≤ κ) (hε : 0 ≤ ε)
    {b : Finset g.Idx → ℝ} (hb₀ : ∀ Y ∈ domains g.num, 0 ≤ b Y) (hb : ∀ Y ∈ domains g.num, b Y ≤ ε * Real.exp (-(4 / 5 * κ * g.linSize Y))) {X : Finset H.Idx} (hX : IsConn X) :
    ∑ Y ∈ (domains g.num).filter (fun Y => CubeGrid.activityCentre g H Y = X), b Y ≤
      activitySumConst κ (H.side / g.side) * ε * Real.exp (-(23 / 20 * κ * H.linSize X)) := by
  have h1 := norm_collectedPotential_le (E := ℝ) h hL (𝒴 := domains g.num) (fun Y hY => mem_domains.1 hY) (v := b) (κa := 4 / 5 * κ) (ε := ε)
    (by linarith only [hκ, kappaC_pos]) hε (fun Y hY => by
      rw [Real.norm_of_nonneg (hb₀ Y hY), neg_mul]
      exact hb Y hY) hX
  refine (le_abs_self _).trans (h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (mul_nonneg (activitySumConst_nonneg _ _) hε)))
  have h2 := mul_le_mul_of_nonneg_right (rate_le_collectedRate hκ) (H.linSize_nonneg X)
  linarith only [h2]

/-- **The sum of the bounds of the regular terms over the points of `X`**: `#(X ∩ T^{(j)})E₀e^{-κ_E d(X)} ≤ 2⁹t⁴E₀e^{-(κ_E - 1)d(X)}` for the ratio `t` of the sides. -/
theorem card_pointsIn_mul_exp_le {m : ℕ} [NeZero m] {c H : CubeGrid m} (h : c.side ∣ H.side) {X : Finset H.Idx} (hX : IsConn X) {S' : Finset (Site m)} {E₀ κE : ℝ} (hE : 0 ≤ E₀) :
    ((c.pointsIn (H.unionSites X ∩ S')).card : ℝ) * (E₀ * Real.exp (-κE * H.linSize X)) ≤
      2 ^ 9 * ((H.side / c.side : ℕ) : ℝ) ^ 4 * E₀ * Real.exp (-((κE - 1) * H.linSize X)) := by
  have h1 : (c.pointsIn (H.unionSites X ∩ S')).card ≤ X.card * (H.side / c.side) ^ 4 :=
    (card_le_card fun z hz => mem_pointsIn.2 (mem_inter.1 (mem_pointsIn.1 hz)).1).trans_eq (card_pointsIn_unionSites h X)
  have h2 : ((c.pointsIn (H.unionSites X ∩ S')).card : ℝ) ≤ 2 ^ 9 * Real.exp (H.linSize X) * ((H.side / c.side : ℕ) : ℝ) ^ 4 :=
    (Nat.cast_le.2 h1).trans (by
      rw [Nat.cast_mul, Nat.cast_pow]
      exact mul_le_mul_of_nonneg_right (WilsonLoop.CubeGrid.card_le_exp_linSize hX) (by positivity))
  refine (mul_le_mul_of_nonneg_right h2 (mul_nonneg hE (Real.exp_pos _).le)).trans_eq ?_
  have e : Real.exp (-((κE - 1) * H.linSize X)) = Real.exp (H.linSize X) * Real.exp (-κE * H.linSize X) := by
    rw [← Real.exp_add]; ring_nf
  rw [e]; ring

namespace HistoryTests.BoundaryChangeStep

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {H : HistoryTests C G} {n : ℕ} {hk : n < C.k} {eM₁ R₂ : ℕ}
  {ℓ : Label C n} {σ : ℓ.StepChoice hk} (S : H.BoundaryChangeStep eM₁ R₂ σ)

omit [NeZero N] [CompactSpace G.carrier] in
/-- The linear size of a domain of the cube system is that of the domain of the sequence of the step. -/
theorem linSize_eq_d {X : Finset (C.pi (n + 1) hk).Idx} (hX : IsConn X) : (C.pi (n + 1) hk).linSize X = (scaleGrid S.seqDom (n + 1)).d X ∅ := by
  rw [← WalkFamilies.linearSize_gset (S := S.seqDom) hk X, gset_eq_toTorus (ℓ.step σ S.hLR).toDomainSeq hk X]
  exact ((ℓ.step σ S.hLR).toDomainSeq.linearSize_toTorus_unionSites hk (Or.inr hX)).symm

variable {S}

omit [NeZero N] [CompactSpace G.carrier] in
/-- A set with a bond of `𝖩(X)` is a single cube, of the linear size zero. -/
theorem linSize_eq_zero_of_mem_jacobianBonds {X : Finset (C.pi (n + 1) hk).Idx} {u : S.unitBonds} (hu : u ∈ S.jacobianBonds X) : (C.pi (n + 1) hk).linSize X = 0 := by
  have h1 := (mem_filter.1 hu).2.2
  have hc : IsConn X := h1 ▸ isConn_singleton _
  have h2 := CubeGrid.linSize_le_card_sub_one hc
  rw [← h1, card_singleton, Nat.cast_one, sub_self, h1] at h2
  exact le_antisymm h2 ((C.pi (n + 1) hk).linSize_nonneg X)

omit [NeZero N] [CompactSpace G.carrier] in
/-- **At most `8(LM)⁴` bonds belong to `𝖩(X)`** (Core, the proof of `thm:step-density`). -/
theorem card_jacobianBonds_le (X : Finset (C.pi (n + 1) hk).Idx) : (S.jacobianBonds X).card ≤ 8 * (C.L ^ (C.eM + 1)) ^ 4 := by
  rcases (S.jacobianBonds X).eq_empty_or_nonempty with h0 | ⟨u₀, hu₀⟩
  · rw [h0, card_empty]; exact Nat.zero_le _
  have hX := (mem_filter.1 hu₀).2.2
  have hdv : (C.cells n hk.le).side ∣ (C.pi (n + 1) hk).side := pow_dvd_pow _ (by omega)
  have hq : (C.pi (n + 1) hk).side / (C.cells n hk.le).side = C.L ^ (C.eM + 1) := by
    change C.L ^ (C.eM + (n + 1)) / C.L ^ n = _
    rw [show C.eM + (n + 1) = C.eM + 1 + n by omega, pow_add, Nat.mul_div_cancel _ (pow_pos C.L_pos _)]
  obtain ⟨P, hP⟩ : ∃ P : Finset (Site (C.cellNum n)), P = (C.cells n hk.le).pointsIn ((C.pi (n + 1) hk).unionSites X) := ⟨_, rfl⟩
  have hPc : P.card = (C.L ^ (C.eM + 1)) ^ 4 := by
    have h1 : P.card = X.card * ((C.pi (n + 1) hk).side / (C.cells n hk.le).side) ^ 4 := (congrArg Finset.card hP).trans (card_pointsIn_unionSites hdv X)
    rw [h1, hq, ← hX, card_singleton, one_mul]
  have hsub : (S.jacobianBonds X).image (C.bondOfUnitBond n hk S.unitBonds) ⊆
      ((univ : Finset (Fin 4)) ×ˢ P) ∪ ((univ : Finset (Fin 4)) ×ˢ P).image (fun b : Fin 4 × Site (C.cellNum n) => (b.1, b.2 - unit _ b.1)) := by
    intro b hb
    obtain ⟨u, hu, rfl⟩ := mem_image.1 hb
    have h2 : bondSite (σ := σ) (C.bondOfUnitBond n hk S.unitBonds u) ∈ (C.pi (n + 1) hk).unionSites X :=
      mem_unionSites.2 ((mem_filter.1 hu).2.2 ▸ mem_singleton_self _)
    unfold bondSite at h2
    split_ifs at h2 with h3
    · exact mem_union_left _ (mem_product.2 ⟨mem_univ _, hP ▸ mem_pointsIn.2 h2⟩)
    · exact mem_union_right _ (mem_image.2 ⟨((C.bondOfUnitBond n hk S.unitBonds u).1, (C.bondOfUnitBond n hk S.unitBonds u).2 + unit _ (C.bondOfUnitBond n hk S.unitBonds u).1),
        mem_product.2 ⟨mem_univ _, hP ▸ mem_pointsIn.2 h2⟩, Prod.ext rfl (add_sub_cancel_right _ _)⟩)
  calc (S.jacobianBonds X).card = ((S.jacobianBonds X).image (C.bondOfUnitBond n hk S.unitBonds)).card := (card_image_of_injective _ Scales.bondOfUnitBond_injective).symm
    _ ≤ 4 * P.card + 4 * P.card := (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add (by rw [card_product, card_univ, Fintype.card_fin])
        (card_image_le.trans (by rw [card_product, card_univ, Fintype.card_fin]))))
    _ = 8 * (C.L ^ (C.eM + 1)) ^ 4 := by rw [hPc]; ring

end HistoryTests.BoundaryChangeStep

end WilsonLoop

end CoreLean

end
