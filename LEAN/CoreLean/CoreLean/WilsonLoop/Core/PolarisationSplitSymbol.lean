module

public import CoreLean.WilsonLoop.Core.CurrentTermSplit
public import CoreLean.WilsonLoop.Core.FibreSymbolUnique
public import CoreLean.WilsonLoop.Core.InfiniteVolumeIntegrand
public import CoreLean.WilsonLoop.Core.TorusSymbol

/-!
# Singularities of a split polarisation

## Main statements

* `IsTorusSymbolAlong.polarisationSplitForm` combines periodic fibre symbols along a leg
  depending on the external momentum.
* `IsInfiniteVolumeIntegrand.polarisationSplitForm` preserves the singular set and degree.

## Implementation notes

The leg is bounded on each compact set of regular external momenta by continuity. No bound
on its derivative and no separation of the internal singularities are required.

## References

Supplement `S-eq:current-polarisation-split`, `S-sec:symbols`, `S-lem:infinite-volume`.
-/

@[expose] public section

open Filter Function
open scoped Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop

variable {ι m n : Type*} [Fintype ι] [Fintype m] {S : Finset ℤ}
  {Δ : EuclideanSpace ℝ ι → Matrix m n ℂ}
  {τ τ' : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → Matrix m n ℂ}
  {ρ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → Matrix m m ℂ}

/-- The split is jointly continuous off the prescribed singular set (`S-lem:infinite-volume`). -/
theorem _root_.ContinuousOn.polarisationSplitForm
    (hc : ContinuousOn Δ {p | 0 < momentumDist p})
    (ht : ContinuousOn (uncurry τ) (torusSymbolRegularSet S))
    (ht' : ContinuousOn (uncurry τ') (torusSymbolRegularSet S))
    (hr : ContinuousOn (uncurry ρ) (torusSymbolRegularSet S)) :
    ContinuousOn (uncurry fun q p ↦ WilsonLoop.polarisationSplitForm (Δ p) (τ q p)
      (τ' q p) (ρ q p)) (torusSymbolRegularSet S) := by
  have hΔ : ContinuousOn (Δ ∘ Prod.snd) (torusSymbolRegularSet S) :=
    hc.comp continuous_snd.continuousOn fun _ hx ↦ hx.1
  exact fun x hx ↦ (hΔ x hx).tendsto.polarisationSplitForm (ht x hx) (ht' x hx) (hr x hx)

/-- The symbol of the split is the split of the symbols (Supplement `S-sec:symbols`,
`S-eq:current-polarisation-split`). The external leg is read directly at the momentum
of the label. -/
theorem IsTorusSymbolAlong.polarisationSplitForm {α : Type*} {l : Filter α} {K : α → ℕ}
    {t t' : ∀ a, (ι → ZMod (K a)) → (ι → ZMod (K a)) → Matrix m n ℂ}
    {r : ∀ a, (ι → ZMod (K a)) → (ι → ZMod (K a)) → Matrix m m ℂ}
    (ht : IsTorusSymbolAlong l K S t τ) (ht' : IsTorusSymbolAlong l K S t' τ')
    (hr : IsTorusSymbolAlong l K S r ρ)
    (hc : ContinuousOn Δ {p | 0 < momentumDist p}) (hp : MomentumPeriodic Δ) :
    IsTorusSymbolAlong l K S
      (fun a q' q ↦ WilsonLoop.polarisationSplitForm (Δ (torusMomentum q))
        (t a q' q) (t' a q' q) (r a q' q))
      (fun q p ↦ WilsonLoop.polarisationSplitForm (Δ p) (τ q p) (τ' q p) (ρ q p)) where
  periodic_left ℓ hℓ q p := by
    rw [ht.periodic_left ℓ hℓ, ht'.periodic_left ℓ hℓ, hr.periodic_left ℓ hℓ]
  periodic_right ℓ hℓ q p := by
    rw [hp.apply_add hℓ, ht.periodic_right ℓ hℓ, ht'.periodic_right ℓ hℓ, hr.periodic_right ℓ hℓ]
  continuousOn :=
    hc.polarisationSplitForm ht.continuousOn ht'.continuousOn hr.continuousOn
  eventually_apply_torusMomentum := by
    filter_upwards [ht.eventually_apply_torusMomentum, ht'.eventually_apply_torusMomentum,
      hr.eventually_apply_torusMomentum] with a ha ha' hb q q' hq
    rw [ha q q' hq, ha' q q' hq, hb q q' hq]

/-- A continuous external leg does not raise the degree of the internal singularities in the
split (Supplement `S-eq:current-polarisation-split`, `S-lem:infinite-volume`). -/
theorem IsInfiniteVolumeIntegrand.polarisationSplitForm [DecidableEq m] [Fintype n]
    [DecidableEq n] {s : ℝ} (ht : IsInfiniteVolumeIntegrand S s τ)
    (ht' : IsInfiniteVolumeIntegrand S s τ') (hr : IsInfiniteVolumeIntegrand S s ρ)
    (hc : ContinuousOn Δ {p | 0 < momentumDist p}) :
    IsInfiniteVolumeIntegrand S s
      (fun q p ↦ WilsonLoop.polarisationSplitForm (Δ p) (τ q p) (τ' q p) (ρ q p)) where
  continuousOn :=
    hc.polarisationSplitForm ht.continuousOn ht'.continuousOn hr.continuousOn
  exists_norm_le L hL hL₀ := by
    obtain ⟨B, hB⟩ := hL.exists_bound_of_continuousOn (hc.mono fun p hp ↦ hL₀ p hp)
    obtain ⟨C, hC⟩ := ht.exists_norm_le L hL hL₀
    obtain ⟨C', hC'⟩ := ht'.exists_norm_le L hL hL₀
    obtain ⟨R, hR⟩ := hr.exists_norm_le L hL hL₀
    refine ⟨B * C + C' * B + B * R * B, fun p hp q hq hreg ↦ ?_⟩
    have hΔ := hB p hp
    have h₁ := hC p hp q hq hreg
    have h₂ := hC' p hp q hq hreg
    have h₃ := hR p hp q hq hreg
    have hB₀ := (norm_nonneg _).trans hΔ
    have hC₀ := (norm_nonneg _).trans h₂
    have hR₀ := (norm_nonneg _).trans h₃
    refine (norm_polarisationSplitForm_le _ _ _ _).trans ?_
    rw [add_mul, add_mul, mul_assoc B C, mul_right_comm C' B, mul_right_comm (B * R) B,
      mul_assoc B R]
    gcongr

end CoreLean.WilsonLoop
