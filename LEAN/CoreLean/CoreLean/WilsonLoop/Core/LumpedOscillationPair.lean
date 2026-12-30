module

public import CoreLean.WilsonLoop.Core.CollectionDepths
public import CoreLean.WilsonLoop.Core.StepRelativeRate
public import CoreLean.WilsonLoop.Core.ThirdPairRead
public import CoreLean.WilsonLoop.Core.DomainSum
public import CoreLean.WilsonLoop.Core.DensityStepFamily
public import CoreLean.WilsonLoop.Core.JoinedUsers

/-!
# The uncollected terms at the pair

Core (`BALABAN_CORE.tex`), `lem:lumped-oscillation`, part (3). On a set in the last layer, a domain
of an uncollected term has age less than the collection depth. The loss of four
powers of the reference coupling is summable by `def:admissible`(v).
-/

@[expose] public section

open Finset Filter
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Cubes CubeGrid Label

namespace LumpedOscillation

/-- Sum over connected domains contained in a set of sites, counting each
domain at one of its cubes (`eq:domain-sum`). -/
theorem norm_sum_domains_in_le {m : ℕ} [NeZero m] {g : CubeGrid m}
    {Y : Finset (Site m)} {S : Finset (Finset g.Idx)} {κ B : ℝ}
    (hκ : kappaC ≤ κ) (hB : 0 ≤ B)
    (hs : ∀ X ∈ S, X ∈ Cubes.domains g.num ∧ g.unionSites X ⊆ Y)
    (v : Finset g.Idx → ℂ)
    (hv : ∀ X ∈ S, ‖v X‖ ≤ B * Real.exp (-κ * g.linSize X)) :
    ‖∑ X ∈ S, v X‖ ≤ #(g.inner Y) * (B * PolymerGrid.D7) := by
  have hex : ∀ X : Finset g.Idx, ∃ b, X ∈ S → b ∈ X := by
    intro X
    by_cases hX : X ∈ S
    · obtain ⟨b, hb⟩ := (Cubes.mem_domains.1 (hs X hX).1).nonempty
      exact ⟨b, fun _ ↦ hb⟩
    · exact ⟨0, fun h ↦ (hX h).elim⟩
  choose b hb using hex
  have hm : ∀ X ∈ S, b X ∈ g.inner Y := fun X hX ↦ mem_inner.2 fun x hx ↦
    (hs X hX).2 (mem_unionSites.2 (by rw [mem_sites.1 hx]; exact hb X hX))
  rw [← sum_fiberwise_of_maps_to hm, ← nsmul_eq_mul, ← sum_const]
  refine (norm_sum_le ..).trans (sum_le_sum fun q _ ↦ ?_)
  refine (norm_sum_le ..).trans ((sum_le_sum (fun X hX ↦ hv X (mem_filter.1 hX).1)).trans ?_)
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (g.sum_exp_neg_linSize_le_D7 hκ q)) hB
  simp only [neg_mul]
  refine sum_le_sum_of_subset_of_nonneg (fun X hX ↦ ?_) (fun _ _ _ ↦ Real.exp_nonneg _)
  obtain ⟨h, rfl⟩ := mem_filter.1 hX
  exact mem_filter.2 ⟨(hs X h).1, hb X h⟩

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {Y : Finset (Site C.size)}

/-- A domain in the last layer meets the collecting region as soon as its
collection scale is reached (`def:collection`). -/
theorem lt_depth_of_mem_rDomains {N : ℕ} {Q : Type*} {T : TermAction N C Q}
    {R : CollectionRadii} (hc : T.IsCollection ℓ R) (hY : Y ⊆ ℓ.Ω n)
    {j : Fin n} {X : Finset (C.pi (j + 1) (ℓ.succ_le_k j)).Idx}
    (hx : X ∈ T.rDomains ℓ j) (hy : X ∈ ℓ.domainsIn Y j) :
    n - ((j : ℕ) + 1) < R.depth C (j + 1) := by
  rw [TermAction.rDomains_eq hc] at hx
  obtain ⟨hd, _, hnc⟩ := mem_filter.1 hx
  obtain ⟨b, hb⟩ := (Cubes.mem_domains.1 hd).nonempty
  by_contra! h
  have hm : R.collectScale C (j + 1) ≤ n := by unfold CollectionRadii.collectScale; omega
  have hmem : (C.pi (j + 1) (ℓ.succ_le_k j)).centre b ∈
      (C.pi (j + 1) (ℓ.succ_le_k j)).unionSites X := mem_unionSites.2 (by rwa [cubeOf_centre])
  apply hnc
  refine ⟨hm, not_disjoint_iff.2 ⟨_, CubeSystem.unionSites_subset_contractTo
    (R.self_le_collectScale C _) (hm.trans ℓ.ord_le) X hmem, ?_⟩⟩
  exact ℓ.toDomainSeq.Ω_anti hm (hY (Label.unionSites_subset_of_mem_domainsIn hy hmem))

private theorem card_innerCubes_le {K j : ℕ} (hj : j ≤ n) (hn : n ≤ C.k)
    (hY : #Y ≤ (K * C.L ^ n) ^ 4) :
    (#((C.pi j (hj.trans hn)).inner Y) : ℝ) ≤ (K : ℝ) ^ 4 * ((C.L : ℝ) ^ (n - j)) ^ 4 := by
  let g := C.pi j (hj.trans hn)
  have hv := (card_le_card (g.unionSites_inner_subset Y)).trans hY
  rw [card_unionSites] at hv
  have hside : C.L ^ j ≤ g.side := by
    rw [show g.side = C.M * C.L ^ j from C.pi_side _]
    exact Nat.le_mul_of_pos_left _ (pow_pos C.L_pos _)
  have h : #(g.inner Y) ≤ K ^ 4 * (C.L ^ (n - j)) ^ 4 := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < (C.L ^ j) ^ 4 by have := C.L_pos; positivity)
    refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hside 4)).trans (hv.trans_eq ?_)
    rw [mul_pow, mul_assoc, ← mul_pow (C.L ^ (n - j)), ← pow_add, Nat.sub_add_cancel hj]
  exact_mod_cast h

/-- The difference of the `𝐑`-parts at two configurations, on any set in the
last layer. The constant `D₇ D_c⁴` comes from `eq:domain-sum` and `lem:collection-depth`.
The hypotheses on the families and their domains are those of `IsRFamily`
and `IsReadPair.mem_rTerm`. -/
theorem norm_rPartIn_sub_le {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
    {Φ : StepFrame C G} {s : StepNumbers} {D : ThresholdData} {κ κ₀ E cθ ch f c : ℝ}
    (hs : s.IsAdmissible D C) (hγ : D.γ ≤ Real.exp (-(1 / 2))) (hq₀ : 0 ≤ D.q₀)
    (hq₁ : 0 ≤ D.q₁) (hf : 0 < f) (hc : 0 < c) (hκ₀ : 6 < κ₀) (hκ : kappaC ≤ κ)
    (hΦ : Φ.IsFor s κ κ₀ E cθ ch)
    (hρ : ∀ j ≤ n, Φ.c.collection.ρ₀ j = s.α₀ j / f ∧ Φ.c.collection.ρ₁ j = s.α₁ j / f ∧
      Φ.c.collection.ρ₂ j = c * Φ.c.collection.ρ₀ j)
    {Q : Type*} {T : TermAction N C Q} (hT : T.IsCollection ℓ Φ.c.collection)
    (hR : ∀ j : Fin n, Φ.IsRFamily (ℓ.succ_le_k j) (T.R (j + 1) (ℓ.succ_le_k j)))
    {K : ℕ} (hY : Y ⊆ ℓ.Ω n) (hcard : #Y ≤ (K * C.L ^ n) ^ 4)
    {U V : Config N C.size} (hu : ∀ j : Fin n, ∀ X ∈ T.rDomains ℓ j, X ∈ ℓ.domainsIn Y j →
      ∀ W ∈ ({U, V} : Set (Config N C.size)), PairOn.ofCurrent (C.spacing 0) Φ.c.hG _ W ∈
        (T.R (j + 1) (ℓ.succ_le_k j)).domain X) :
    ‖T.rPartIn ℓ (C.spacing 0) Φ.c.hG Y U - T.rPartIn ℓ (C.spacing 0) Φ.c.hG Y V‖ ≤
      (K : ℝ) ^ 4 * (Φ.c.collection.depthConstant D C f c) ^ 4 *
        (2 * PolymerGrid.D7) * scaleSum D.cg (κ₀ - 4) := by
  let A := Φ.c.collection.depthConstant D C f c
  have h₇ := PolymerGrid.D7_pos
  have hγ' := hγ.trans (Real.exp_le_one_iff.2 (by norm_num))
  have hp := hs.sum_rpow_le hγ' (p := κ₀ - 4) (by linarith only [hκ₀]) ℓ.ord_le
  rw [TermAction.rPartIn, TermAction.rPartIn, ← sum_sub_distrib]
  refine (norm_sum_le ..).trans (le_trans ?_ (mul_le_mul_of_nonneg_left hp (by positivity)))
  rw [mul_sum]
  refine sum_le_sum_of_injOn (fun j : Fin n ↦ j.val + 1)
    (fun j _ k _ he ↦ Fin.ext (Nat.add_right_cancel he))
    ?_ ?_ ?_
  · intro j hj
    obtain ⟨k, _, rfl⟩ := mem_image.1 hj
    exact mem_Icc.2 ⟨Nat.succ_pos _, k.isLt⟩
  · intro j _
    let g := C.pi (j + 1) (ℓ.succ_le_k j)
    let S := (T.rDomains ℓ j).filter (· ∈ ℓ.domainsIn Y j)
    have hg := hs.ĝ_pos _ (ℓ.succ_le_k j)
    rw [← sum_sub_distrib]
    by_cases hS : S.Nonempty
    · obtain ⟨X, hX⟩ := hS
      obtain ⟨h₁,h₂⟩ := mem_filter.1 hX
      have hd := lt_depth_of_mem_rDomains hT hY h₁ h₂
      have hL : (1 : ℝ) ≤ C.L := Nat.one_le_cast.2 C.L_pos
      obtain ⟨r₀,r₁,r₂⟩ := hρ _ j.isLt
      have hb := (pow_le_pow_right₀ hL hd.le).trans
        (CollectionRadii.pow_depth_le hs hγ hq₀ hq₁ hf hc (ℓ.succ_le_k j) r₀ r₁ r₂)
      have hcount := card_innerCubes_le j.isLt ℓ.ord_le hcard
      refine (norm_sum_domains_in_le (g := g) (Y := Y) (B := 2 * s.ĝ (j + 1) ^ κ₀)
        hκ (by positivity) (fun X h ↦ ⟨(Label.mem_domainsIn.1 (mem_filter.1 h).2).1,
          Label.unionSites_subset_of_mem_domainsIn (mem_filter.1 h).2⟩) _ ?_).trans ?_
      · intro X h
        obtain ⟨h₁,h₂⟩ := mem_filter.1 h
        rw [sub_sub_sub_cancel_right]
        have hR' := (hR j).bounded.norm_le X (Label.mem_domainsIn.1 h₂).1
        rw [hΦ.ϱ_eq _ (ℓ.succ_le_k j), hΦ.κ_eq] at hR'
        rw [mul_assoc, two_mul]
        exact (norm_sub_le ..).trans (add_le_add (hR' _ (hu j X h₁ h₂ U (by simp)))
          (hR' _ (hu j X h₁ h₂ V (by simp))))
      · calc
          _ ≤ (K : ℝ) ^ 4 * (A / s.ĝ (j + 1)) ^ 4 *
              (2 * s.ĝ (j + 1) ^ κ₀ * PolymerGrid.D7) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact hcount.trans (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (by positivity) hb _) (by positivity))
          _ = _ := by
            rw [Real.rpow_sub hg, Real.rpow_ofNat]
            unfold A
            ring
    · rw [show (T.rDomains ℓ j).filter (· ∈ ℓ.domainsIn Y j) = ∅ from not_nonempty_iff_eq_empty.1 hS,
        sum_empty, norm_zero]
      positivity
  · intro j hj _
    have := hs.ĝ_pos _ ((mem_Icc.1 hj).2.trans ℓ.ord_le)
    positivity

/-- For the large domains below the last scale only the two readings are
needed. The exponential in the minimum linear size `a` is kept outside the
domain sum, as in part (6) of `lem:lumped-oscillation`. -/
theorem norm_sum_far_rTerms {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
    {Φ : StepFrame C G} {t : CoreTerm C G n} {hn : n ≤ Φ.D₀.toSeqDom.k}
    (hR24 : ∀ i ≤ n, 24 ≤ C.R i) (hRM : 3 * (C.L : ℝ) ≤ ((27 * C.L ^ C.eM : ℕ) : ℝ))
    {U V : Config N C.size} (hu : Φ.ReadsOldTerms t hn Y U) (hv : Φ.ReadsOldTerms t hn Y V)
    (j : Fin n) (hj : j.val + 1 < n)
    (hR : Φ.IsRFamily (t.label.succ_le_k j) (t.action.R (j + 1) (t.label.succ_le_k j)))
    (hκ : kappaC + 1 ≤ Φ.c.κ) (hϱ : 0 ≤ Φ.c.ϱ (j + 1))
    {a : ℝ} (S : Finset (Finset (C.pi (j + 1) (t.label.succ_le_k j)).Idx))
    (hs : S ⊆ t.action.rDomains t.label j)
    (hY : ∀ X ∈ S, (t.action.R (j + 1) (t.label.succ_le_k j)).sites X ⊆ Y)
    (ha : ∀ X ∈ S, a ≤ (C.pi (j + 1) (t.label.succ_le_k j)).linSize X) :
    let R := t.action.R (j + 1) (t.label.succ_le_k j)
    ‖∑ X ∈ S, (R X (PairOn.ofCurrent (C.spacing 0) Φ.c.hG _ U) -
      R X (PairOn.ofCurrent (C.spacing 0) Φ.c.hG _ V))‖ ≤
      #((C.pi (j + 1) (t.label.succ_le_k j)).inner Y) *
        (2 * Φ.c.ϱ (j + 1) * Real.exp (-a) * PolymerGrid.D7) := by
  intro R
  have h : ∀ X ∈ S, X ∈ Cubes.domains (C.pi (j + 1) (t.label.succ_le_k j)).num ∧
      (C.pi (j + 1) (t.label.succ_le_k j)).unionSites X ⊆ Y := fun X hX ↦
    ⟨(TermAction.mem_rDomains.1 (hs hX)).1,
      (CubeGrid.unionSites_mono (Cubes.subset_enlargeIter R.width X)).trans (hY X hX)⟩
  refine norm_sum_domains_in_le (le_sub_iff_add_le.2 hκ) (by positivity) h _ ?_
  intro X hX
  obtain ⟨hd,hi,hc⟩ := TermAction.mem_rDomains.1 (hs hX)
  have hconn := Cubes.mem_domains.1 hd
  have hw : R.width ≤ 3 := by rcases hR.bounded.width_eq with h|h <;> exact h.le.trans (by decide)
  have hΛ : R.sites X ⊆ t.label.Λ (j + 1) :=
    t.label.unionSites_enlargeIter_subset_Λ _ (hR24 _ j.isLt) hi hw
  have hW := hΛ.trans (t.label.Λ_subset_support (Nat.succ_pos _) j.isLt)
  have hm (W : Config N C.size) (hread : Φ.ReadsOldTerms t hn Y W) :
      PairOn.ofCurrent (C.spacing 0) Φ.c.hG _ W ∈ R.domain X := by
    have hr := hread.rTerm ⟨j.succ, X⟩
      ((t.action.mem_rIdx t.label Φ.D₀ hn).2 ⟨hconn, Nat.succ_pos _, hi, hc⟩) (hY X hX)
    rw [StepFrame.readSize, ite_eq_left (show j.succ.val < n from hj)] at hr
    exact hr.mem_rTerm t.formation hR24 hRM j.isLt hR.bounded
      (RTermFamily.IsDefinedOnJoined.deep Φ.D₀ (t.label.succ_le_k j) hR.defined) hconn hΛ hW
  have hbd := hR.bounded.norm_le X hd
  refine (norm_sub_le ..).trans ((add_le_add (hbd _ (hm U hu)) (hbd _ (hm V hv))).trans ?_)
  rw [← two_mul, ← mul_assoc, mul_assoc (2 * Φ.c.ϱ _), ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Real.exp_le_exp.2 (by linarith only [ha X hX])

end LumpedOscillation

end CoreLean.WilsonLoop

end
