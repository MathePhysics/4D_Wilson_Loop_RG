module

public import CoreLean.CoverFibre

@[expose] public section

/-! # The sums over the small domains of the two tori

BALABAN_CORE.tex (`7b1bc7ee4571`), proof of `lem:polarisation-covering`, "The sums": "`Φ'(B) − Φ'_l(B) = N⁴(Φ(B) − Φ_l(B))`".

For a site `y'` of the level `j` of `𝕋'` over the site `y` of `𝕋`, the covering map `X' ↦ p(X')` is a bijection of the
small domains of `𝐃_j` on `𝕋'` containing `y'` onto the small domains on `𝕋` containing `y` (`small_domains_bij`): it is
injective by `smallIn_unique`, with the common point `y'`, and onto by `exists_lift_through`. Every site of `𝕋` has as
many preimages as the kernel of the reduction (`card_fiber_red`). Hence the sum over the small domains of `𝕋'` and
their points of a function of the images is the number `D` of the deck translations times the sum over the small
domains of `𝕋` (`sum_small_cover`).
* `card_fiber_red`, `gridSide_cover`, `small_domains_bij`, `sum_small_cover`. -/

open Set

noncomputable section

namespace CoreLean
namespace Cover

open Lattices DomainGrid SeqDom SequenceAverages SequenceIndex RetainedGauge MultiscaleAverages RetainedVariational
  RetainedSmallField

/-- **The fibres of a reduction of the sites all have the cardinality of its kernel.** -/
lemma card_fiber_red {n n' : ℕ} [NeZero n] [NeZero n'] (hd : n ∣ n') (y : Site n) :
    (Finset.univ.filter fun y' : Site n' => criticalRegularPeriodReduction hd y' = y).card =
      (Finset.univ.filter fun y' : Site n' => criticalRegularPeriodReduction hd y' = 0).card := by
  classical
  obtain ⟨y₀, hy₀⟩ : ∃ y₀ : Site n', criticalRegularPeriodReduction hd y₀ = y :=
    ⟨fun μ => Classical.choose (ZMod.castHom_surjective hd (y μ)),
      funext fun μ => Classical.choose_spec (ZMod.castHom_surjective hd (y μ))⟩
  refine Finset.card_bij' (fun y' _ => y' - y₀) (fun k _ => k + y₀) (fun y' hy' => ?_) (fun k hk => ?_)
    (fun y' _ => sub_add_cancel y' y₀) (fun k _ => add_sub_cancel_right k y₀)
  · rw [Finset.mem_filter] at hy' ⊢
    rw [red_sub, hy'.2, hy₀, sub_self]; exact ⟨Finset.mem_univ _, rfl⟩
  · rw [Finset.mem_filter] at hk ⊢
    rw [red_add, hk.2, hy₀, zero_add]; exact ⟨Finset.mem_univ _, rfl⟩

variable {S S' : SeqDom} {d : ℕ}

lemma gridSide_cover (hc : IsCover S S' d) (j : ℕ) :
    gridSide S' (S'.L ^ S'.mM) j = gridSide S (S.L ^ S.mM) j := by
  unfold gridSide sp eta; rw [hc.hL, hc.hk, hc.hmM]

lemma ellT_cover (hc : IsCover S S' d) : ellT S'.L S'.mT = ((S.L ^ d : ℕ) : ℝ) * ellT S.L S.mT := by
  unfold ellT; rw [hc.hL, hc.hmT]; push_cast; ring

open Classical in
/-- **The sum over the small domains of `𝕋'` is `D` times the sum over the small domains of `𝕋`**, for a function of
the images, `D` the number of the deck translations. -/
theorem sum_small_cover (hc : IsCover S S' d) {j : ℕ} (hj : j ≤ S.k) (hj' : j ≤ S'.k)
    (hss : gridSide S (S.L ^ S.mM) j < ellT S.L S.mT / 2)
    (hdom : ∀ X' : Set (Tor (ellT S'.L S'.mT)), IsLocDomain S' j X' →
      SmallIn (ellT S'.L S'.mT) (ellT S.L S.mT) X' → IsLocDomain S j (torCovT (coverMul hc) '' X'))
    (F : Set (Tor (ellT S.L S.mT)) → Tor (ellT S.L S.mT) → ℂ) :
    ∑ y' : Site (nn (hS S') S'.mT S'.k j), ∑ X' ∈ (polDomains S' hj' (levelPoint S' j y')).filter
      (SmallIn (ellT S'.L S'.mT) (ellT S.L S.mT)), F (torCovT (coverMul hc) '' X') (torCovT (coverMul hc)
        (levelPoint S' j y')) =
      ((Finset.univ.filter fun y' : Site (nn (hS S') S'.mT S'.k j) =>
        criticalRegularPeriodReduction (coverDvd hc j) y' = 0).card : ℂ) *
      ∑ y : Site (nn (hS S) S.mT S.k j), ∑ X ∈ (polDomains S hj (levelPoint S j y)).filter (SmallLift S),
        F X (levelPoint S j y) := by
  classical
  set p := torCovT (coverMul hc) with hpd
  set red := criticalRegularPeriodReduction (coverDvd hc j) with hred
  have hℓ : 0 < ellT S.L S.mT := by unfold ellT; have := S.Lpos; positivity
  have hs : 0 < gridSide S (S.L ^ S.mM) j := gridSide_pos S S.mM j
  have hpm : ellT S.L S.mT = (scaleCells S j : ℝ) * gridSide S (S.L ^ S.mM) j := by
    rw [← scale_period S hj]; ring
  set G : Site (nn (hS S) S.mT S.k j) → ℂ := fun y =>
    ∑ X ∈ (polDomains S hj (levelPoint S j y)).filter (SmallLift S), F X (levelPoint S j y) with hGd
  -- the inner sums
  have hinner : ∀ y', ∑ X' ∈ (polDomains S' hj' (levelPoint S' j y')).filter
      (SmallIn (ellT S'.L S'.mT) (ellT S.L S.mT)), F (p '' X') (p (levelPoint S' j y')) = G (red y') := by
    intro y'
    have hlp : p (levelPoint S' j y') = levelPoint S j (red y') := levelPoint_cover hc y'
    rw [hlp]
    refine Finset.sum_nbij (fun X' => p '' X') (fun X' hX' => ?_) (fun X₁ h₁ X₂ h₂ he => ?_) (fun X hX => ?_)
      (fun _ _ => rfl)
    · rw [Finset.mem_filter, mem_polDomains] at hX' ⊢
      obtain ⟨⟨hXl, hyX⟩, hsm⟩ := hX'
      refine ⟨⟨hdom X' hXl hsm, hlp ▸ ⟨_, hyX, rfl⟩⟩, ?_⟩
      obtain ⟨c, s₀, hs₀, hK⟩ := hsm
      refine ⟨c, s₀, hs₀, ?_⟩
      rintro _ ⟨x', hx', rfl⟩
      obtain ⟨x, hx, rfl⟩ := hK hx'
      exact ⟨x, hx, rfl⟩
    · rw [Finset.coe_filter, Set.mem_ofPred_eq, mem_polDomains] at h₁ h₂
      exact smallIn_unique hℓ (coverMul hc) h₁.2 h₂.2 he h₁.1.2 h₂.1.2
    · rw [Finset.coe_filter, Set.mem_ofPred_eq, mem_polDomains] at hX
      obtain ⟨⟨hXl, hyX⟩, hsm⟩ := hX
      obtain ⟨X', hX'g, hX's, hX'i, hX'w⟩ := exists_lift_through hℓ hs hpm (ellT_cover hc) (coverMul hc) hss
        ((isLocDomain_iff_gdom S j X).1 hXl) hsm hyX hlp
      refine ⟨X', ?_, hX'i⟩
      rw [Finset.coe_filter, Set.mem_ofPred_eq, mem_polDomains]
      refine ⟨⟨?_, hX'w⟩, hX's⟩
      rw [isLocDomain_iff_gdom, gridSide_cover hc]
      exact hX'g
  simp only [hinner]
  rw [← Finset.sum_fiberwise Finset.univ red (fun y' => G (red y')), Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_congr rfl fun y' hy' => by rw [(Finset.mem_filter.1 hy').2], Finset.sum_const, card_fiber_red,
    nsmul_eq_mul]

end Cover
end CoreLean

end
