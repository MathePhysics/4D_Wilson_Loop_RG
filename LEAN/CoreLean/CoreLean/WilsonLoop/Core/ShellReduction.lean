module

public import CoreLean.WilsonLoop.Core.ShellWeight
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.SesquilinearForm.Galerkin
public import Mathlib.Analysis.Normed.Group.Basic

/-!
# Shell reduction for the Galerkin defect of two runs

## Main definitions

* `HasBlockKernelBound` tests an operator on sources supported in a single block.
  The two lattices, block families and fibres may differ.
* `weightedShellNorm` takes the supremum of the local shell norms with exponential
  decay and the ratio of the two shell spacings.

## Main statements

* `HasBlockKernelBound.of_lift_neighbors` and `.of_lift_tails` estimate the leg
  from a defect source to the evaluation point, using the lift on propagator rows.
* `weightedShellNorm_le` gives the weighted extension for the other leg.
* `shell_reduction` combines the three sources using [WL] `lem:galerkin` and
  `lem:shell-reduction`. It takes the source estimates as inputs so that Supplement
  `prop:data-operators`(i) can use it before `prop:form-galerkin`.

## Implementation notes

The block index set can include the extra shell, with empty output blocks there.
We use arbitrary nonnegative upper bounds for sup norms, including on empty blocks.

## References

* [WL] `lem:galerkin`, `lem:shell-reduction`, `eq:defect-sources`, `eq:leg-one`,
  `eq:leg-two`, `eq:lift-tails`, `eq:weighted-shell-norm`, `eq:shell-reduction`,
  `eq:shell-reduction-general`.
* Supplement `prop:data-operators`(i) and `prop:form-galerkin`.
-/

public section

namespace CoreLean.WilsonLoop

open Real

variable {ι κ ν X Y Z E F G R : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedAddCommGroup G] {a : ι → Set X} {b : κ → Set Y} {k : ι → κ → ℝ}
  [Semiring R] [Module R E] [Module R F]

/-- The block test of [WL] `eq:leg-one`. A source supported in `b w`, of sup norm at
most `M`, has image of size at most `k y w * M` on `a y`. -/
@[expose] def HasBlockKernelBound (a : ι → Set X) (b : κ → Set Y)
    (T : (Y → F) → (X → E)) (k : ι → κ → ℝ) : Prop :=
  ∀ ⦃y w x⦄, x ∈ a y → ∀ ⦃f : Y → F⦄, Function.support f ⊆ b w →
    ∀ ⦃M : ℝ⦄, 0 ≤ M → (∀ z ∈ b w, ‖f z‖ ≤ M) → ‖T f x‖ ≤ k y w * M

namespace HasBlockKernelBound

/-- Enlarge the kernel in the block test of [WL] `eq:leg-one`. -/
theorem mono {T : (Y → F) → X → E} {l : ι → κ → ℝ} (h : HasBlockKernelBound a b T k)
    (hle : ∀ y w, k y w ≤ l y w) : HasBlockKernelBound a b T l := by
  intro y w x hx f hf M hM hfM
  exact (h hx hf hM hfM).trans (mul_le_mul_of_nonneg_right (hle y w) hM)

/-- A bound on each point entry and a sum over each source block give the block
test. In [WL] `eq:leg-one`, the entry bound comes from pairing a point source
against the lifted row of the symmetric propagator, including the volume factor. -/
theorem of_row_sum [Fintype Y] [DecidableEq Y] [∀ w, DecidablePred (· ∈ b w)]
    {T : (Y → F) →ₗ[R] (X → E)} {row : X → Y → ℝ}
    (hr : ∀ x z, 0 ≤ row x z)
    (he : ∀ x z u, ‖T (Pi.single z u) x‖ ≤ row x z * ‖u‖)
    (hs : ∀ y w x, x ∈ a y → ∑ z ∈ (b w).toFinset, row x z ≤ k y w) :
    HasBlockKernelBound a b T k := by
  intro y w x hx f hf M hM hfM
  have heq : ∑ z ∈ (b w).toFinset, Pi.single z (f z) = f := by
    refine (Finset.sum_subset (Finset.subset_univ _) ?_).trans (Finset.univ_sum_single f)
    intro z _ hz
    have hz₀ : f z = 0 := by
      by_contra h
      exact hz (Set.mem_toFinset.mpr (hf h))
    simp [hz₀]
  rw [← heq, map_sum, Finset.sum_apply]
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right (hs y w x hx) hM))
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun z hz ↦ (he x z _).trans
    (mul_le_mul_of_nonneg_left (hfM z (Set.mem_toFinset.mp hz)) (hr x z))

variable [Fintype κ] {T : (Y → F) →ₗ[R] (X → E)}

/-- Split the sources in [WL] `lem:shell-reduction`. Any finite cover suffices, since
one can assign each point to a single block containing it. -/
theorem norm_le_sum_of_cover (h : HasBlockKernelBound a b T k) (hb : ∀ z, ∃ w, z ∈ b w)
    {f : Y → F} {M : κ → ℝ} (hM : ∀ w, 0 ≤ M w) (hf : ∀ w z, z ∈ b w → ‖f z‖ ≤ M w)
    {x y} (hx : x ∈ a y) : ‖T f x‖ ≤ ∑ w, k y w * M w := by
  classical
  choose i hi using hb
  let piece (w : κ) (z : Y) := if i z = w then f z else 0
  have heq : f = ∑ w, piece w := by
    funext z
    simp [Finset.sum_apply, piece]
  rw [heq, map_sum, Finset.sum_apply]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun w _ ↦ h hx ?_ (hM w) ?_)
  · intro z hz
    by_cases he : i z = w
    · exact he ▸ hi z
    · exact False.elim (hz (ite_eq_right he))
  · intro z hz
    by_cases he : i z = w
    · simpa [piece, he] using hf w z hz
    · simpa [piece, he] using hM w

/-- Block composition through a finite cover, as in [WL] `lem:shell-reduction`. -/
theorem comp {u : ν → Set Z} {S : (Z → G) → Y → F} {l : κ → ν → ℝ}
    (h : HasBlockKernelBound a b T k) (hb : ∀ z, ∃ w, z ∈ b w)
    (hS : HasBlockKernelBound b u S l) (hl : ∀ w z, 0 ≤ l w z) :
    HasBlockKernelBound a u (T ∘ S) (fun y z ↦ ∑ w, k y w * l w z) := by
  intro y z x hx f hf M hM hfM
  refine (h.norm_le_sum_of_cover hb (M := fun w ↦ l w z * M)
    (fun w ↦ mul_nonneg (hl w z) hM) (fun _ _ hw ↦ hS hw hf hM hfM) hx).trans_eq ?_
  simp only [Finset.sum_mul, mul_assoc]

end HasBlockKernelBound

variable {d dB : ι → ι → ℝ} {m : ι → ℤ} {W δ δ₀ r ρ c C A B L η β K p : ℝ}
  {ℓ : ι → ℝ} {y y' : ι}

section Lift

variable {b : ι → Set Y} {T : (Y → F) → X → E} {mass shape : ι → ι → ℝ}
  {row : ι → ι → ι → ℝ}

/-- [WL] `eq:leg-one` for the finite-range lift. By transpose duality the lifted row
mass bounds the kernel of `Gᴬ 𝓛ᵀ Rᵢ`. The lift controls that mass by the row sums of
`Gᴬ` on the neighbours. Take `n = 3 ^ 4` and `D = 2` for the paper. -/
theorem HasBlockKernelBound.of_lift_neighbors (hT : HasBlockKernelBound a b T mass)
    (hd : IsShellDist d m W) {N : ι → Finset ι} {n : ℕ} {D : ℝ}
    (hn : ∀ w, (N w).card ≤ n) (hD : ∀ w v, v ∈ N w → d v w ≤ D)
    (hC : 0 ≤ C) (hA : 0 ≤ A) (hδ : 0 ≤ δ₀) (hs : ∀ y w, 0 ≤ shape y w)
    (hlift : ∀ y w, mass y w ≤ C * ∑ v ∈ N w, row y w v)
    (hG : ∀ y w v, row y w v ≤ A * shape y w * exp (-(δ₀ * d y v))) :
    HasBlockKernelBound a b T
      (fun y w ↦ (C * A * (n * exp (δ₀ * D))) * shape y w * exp (-(δ₀ * d y w))) := by
  refine hT.mono fun y w ↦ (hlift y w).trans ?_
  have hs₀ := hs y w
  calc
    _ ≤ C * ∑ _v ∈ N w, A * shape y w * (exp (δ₀ * D) * exp (-(δ₀ * d y w))) := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v hv ↦
        (hG y w v).trans ?_) hC
      rw [← exp_add]
      gcongr
      linarith [mul_le_mul_of_nonneg_left
        ((hd.triangle y v w).trans (add_le_add_right (hD w v hv) _)) hδ]
    _ ≤ C * (n * (A * shape y w * (exp (δ₀ * D) * exp (-(δ₀ * d y w))))) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      gcongr
      exact hn w
    _ = _ := by ring

/-- [WL] `eq:lift-tails` gives `eq:leg-one` at half the lift rate. The row in the
lift hypothesis includes the scale of the source block `w`, even at a distant `v`.
We write the lift distance as `d v w` so only the directed triangle inequality is needed. -/
theorem HasBlockKernelBound.of_lift_tails (hT : HasBlockKernelBound a b T mass)
    (hd : IsShellDist d m W) {t : Finset ι} (hδ : 0 ≤ δ) (hδ₀ : δ ≤ δ₀)
    (hC : 0 ≤ C) (hA : 0 ≤ A) (hs : ∀ y w, 0 ≤ shape y w)
    (hlift : ∀ y w, mass y w ≤ C * ∑ v ∈ t, exp (-(δ * d v w)) * row y w v)
    (hG : ∀ y w v, row y w v ≤ A * shape y w * exp (-(δ₀ * d y v)))
    (hsum : ∀ w, ∑ v ∈ t, exp (-(δ / 2 * d v w)) ≤ c) :
    HasBlockKernelBound a b T
      (fun y w ↦ (C * A * c) * shape y w * exp (-(δ / 2 * d y w))) := by
  refine hT.mono fun y w ↦ (hlift y w).trans ?_
  have hs₀ := hs y w
  calc
    _ ≤ C * (A * shape y w * exp (-(δ / 2 * d y w)) *
        ∑ v ∈ t, exp (-(δ / 2 * d v w))) := by
      rw [Finset.mul_sum _ _ (A * shape y w * _)]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v _ ↦
        (mul_le_mul_of_nonneg_left (hG y w v) (exp_pos _).le).trans ?_) hC
      rw [← mul_assoc, mul_comm (exp _), mul_assoc, ← exp_add,
        mul_assoc (A * shape y w) (exp _), ← exp_add]
      gcongr _ * exp ?_
      linarith [mul_le_mul_of_nonneg_left (hd.triangle y v w) hδ,
        mul_le_mul_of_nonneg_right hδ₀ (hd.nonneg y v), mul_nonneg hδ (hd.nonneg y v)]
    _ ≤ C * (A * shape y w * exp (-(δ / 2 * d y w)) * c) := by
      gcongr
      exact hsum w
    _ = _ := by ring

/-- The value-only bound of [WL] `eq:leg-one` implies the combined bound used for
`s₀` below. The latter also follows from `eq:lift-tails` by multiplying the whole
gradient-plus-value estimate by the spacing of the source block. -/
theorem HasBlockKernelBound.of_value_bound
    (h : HasBlockKernelBound a b T (fun z w ↦ A * ℓ z ^ 2 * exp (-(ρ * d z w))))
    (hA : 0 ≤ A) (hℓ : ∀ w, 0 < ℓ w) :
    HasBlockKernelBound a b T
      (fun z w ↦ A * ((ℓ z + ℓ z ^ 2 / ℓ w) * ℓ w) * exp (-(ρ * d z w))) := by
  refine h.mono fun z w ↦ ?_
  rw [add_mul, div_mul_cancel₀ _ (hℓ w).ne']
  gcongr
  exact le_add_of_nonneg_left (mul_nonneg (hℓ z).le (hℓ w).le)

end Lift

/-- [WL] `eq:weighted-shell-norm` of a field with local shell norms `u v`.
For the finite family of blocks of a local sequence, this is a maximum. For an infinite
family unbounded above, the real supremum in Lean is zero. -/
@[expose] noncomputable def weightedShellNorm (d : ι → ι → ℝ) (ℓ : ι → ℝ)
    (δ : ℝ) (u : ι → ℝ) (w : ι) : ℝ :=
  ⨆ v, exp (-(δ * d w v)) * (ℓ w / ℓ v) * u v

/-- Each term in [WL] `eq:weighted-shell-norm` is bounded by the weighted norm
on a finite family of blocks. -/
theorem le_weightedShellNorm [Finite ι] (d : ι → ι → ℝ) (ℓ : ι → ℝ) (δ : ℝ)
    (u : ι → ℝ) (w v : ι) :
    exp (-(δ * d w v)) * (ℓ w / ℓ v) * u v ≤ weightedShellNorm d ℓ δ u w :=
  le_ciSup (Set.finite_range fun i ↦ exp (-(δ * d w i)) * (ℓ w / ℓ i) * u i).bddAbove v

/-- The weighted extension of [WL] `lem:shell-reduction`, with the local bound of
`Gᴮ g` in the possibly larger distance of run B. -/
theorem weightedShellNorm_le (hd : IsShellDist d m W) (hdB : ∀ w v, d w v ≤ dB w v)
    (hℓ : ∀ w, 0 < ℓ w) (hC : 0 ≤ C) (hδ : 0 ≤ δ) (hδ₀ : δ ≤ δ₀)
    {u : ι → ℝ} (hu : ∀ v, u v ≤ C * ℓ v * exp (-(δ₀ * dB v y'))) (w : ι) :
    weightedShellNorm d ℓ δ u w ≤ C * ℓ w * exp (-(δ * d w y')) := by
  have : Nonempty ι := ⟨w⟩
  refine ciSup_le fun v ↦ ?_
  have hv := hℓ v
  have hw := hℓ w
  calc
    _ ≤ exp (-(δ * d w v)) * (ℓ w / ℓ v) * (C * ℓ v * exp (-(δ₀ * dB v y'))) :=
      mul_le_mul_of_nonneg_left (hu v) (by positivity)
    _ = C * ℓ w * (exp (-(δ * d w v)) * exp (-(δ₀ * dB v y'))) := by field_simp
    _ ≤ _ := by
      rw [← exp_add]
      gcongr
      linarith [mul_le_mul_of_nonneg_left (hd.triangle w v y') hδ,
        mul_le_mul hδ₀ (hdB v y') (hd.nonneg v y') (hδ.trans hδ₀)]

variable [Fintype ι]

/-- One component of [WL] `eq:defect-sources` after the block split. The size factor
`q` is the spacing for the two derivative sources and one for the zeroth order source. -/
theorem HasBlockKernelBound.norm_le_of_defect {b : ι → Set Y} {T : (Y → F) →ₗ[R] (X → E)}
    {t : ι → ι → ℝ} {q : ι → ℝ} {s : Y → F}
    (hT : HasBlockKernelBound a b T (fun z w ↦ A * t z w * exp (-(ρ * d z w))))
    (hb : ∀ z, ∃ w, z ∈ b w) (hd : IsShellDist d m W) (hdB : ∀ w v, d w v ≤ dB w v)
    (hr : 0 ≤ r) (hρ : r ≤ ρ) (hδ : r ≤ δ) (hL : 1 ≤ L) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hq : ∀ w, 0 ≤ q w) (ht : ∀ w, 0 ≤ t y w)
    (hscale : ∀ w, t y w * q w ≤ (ℓ y + ℓ y ^ 2 / ℓ w) * ℓ w)
    (hs : ∀ w z, z ∈ b w →
      ‖s z‖ ≤ B * shellWeight L β (m w) * q w * exp (-(δ * dB w y')))
    {x : X} (hx : x ∈ a y) :
    ‖T s x‖ ≤ ∑ w, A * (ℓ y + ℓ y ^ 2 / ℓ w) * exp (-(r * d y w)) *
      (B * shellWeight L β (m w) * ℓ w * exp (-(r * d w y'))) := by
  have hw (w : ι) : 0 ≤ shellWeight L β (m w) := shellWeight_nonneg (zero_le_one.trans hL)
  refine (hT.norm_le_sum_of_cover hb (fun w ↦ ?_) hs hx).trans (Finset.sum_le_sum fun w _ ↦ ?_)
  · have := hw w
    have := hq w
    positivity
  have hw₀ := hw w
  have ht₀ := ht w
  have hq₀ := hq w
  calc
    _ ≤ A * t y w * exp (-(r * d y w)) *
        (B * shellWeight L β (m w) * q w * exp (-(r * d w y'))) := by
      gcongr
      · exact hd.nonneg y w
      · exact hd.nonneg w y'
      · exact hr.trans hδ
      · exact hdB w y'
    _ = A * B * shellWeight L β (m w) * (t y w * q w) *
        (exp (-(r * d y w)) * exp (-(r * d w y'))) := by ring
    _ ≤ A * B * shellWeight L β (m w) * ((ℓ y + ℓ y ^ 2 / ℓ w) * ℓ w) *
        (exp (-(r * d y w)) * exp (-(r * d w y'))) := by
      gcongr _ * ?_ * _
      exact hscale w
    _ = _ := by ring

/-- **[WL] `lem:shell-reduction`, both forms and both extensions.** For a source `g`
on `y'`, use `eq:leg-two` at rate `δ`, or `weightedShellNorm_le` at the weighted rate.
For `ρ` use `δ₀` from `of_lift_neighbors` or half the lift rate from `of_lift_tails`.
Take `r = min ρ δ`. Use `IsShellExponent.bounded` for `eq:shell-reduction` and
`.general` for `eq:shell-reduction-general`. The estimates on the sources are for
this particular `g`, so no separate support hypothesis is needed. The zeroth order
term accepts the combined lift bound or the sharper one via `of_value_bound`. -/
theorem shell_reduction {U V H J : Type*} [NormedAddCommGroup H] [Module R H]
    [NormedAddCommGroup J] [Module R J] [Module R G] {P Lt : G →ₗ[R] (X → E)}
    {Pt : (X → E) →ₗ[R] G} {OA GA : Module.End R (X → E)} {OB GB : Module.End R G}
    (hLt : Lt ∘ₗ Pt = .id) (hGA : GA ∘ₗ OA = .id) (hGB : OB ∘ₗ GB = .id)
    {R₂ : (Y → F) →ₗ[R] G} {R₁ : (U → H) →ₗ[R] G} {R₀ : (V → J) →ₗ[R] G}
    {g : G} {s₂ : Y → F} {s₁ : U → H} {s₀ : V → J}
    (hdef : LinearMap.galerkinDefect P Pt OA OB (GB g) = R₂ s₂ + R₁ s₁ + R₀ s₀)
    {b₂ : ι → Set Y} {b₁ : ι → Set U} {b₀ : ι → Set V}
    (hb₂ : ∀ z, ∃ w, z ∈ b₂ w) (hb₁ : ∀ z, ∃ w, z ∈ b₁ w) (hb₀ : ∀ z, ∃ w, z ∈ b₀ w)
    (hd : IsShellDist d m W) (hdB : ∀ w v, d w v ≤ dB w v)
    (hp : IsShellExponent m Finset.univ y L β p K) (hL : 1 ≤ L) (hβ : 0 ≤ β) (hβ' : β ≤ 1)
    (hη : 0 < η) (hℓ : ∀ w, ℓ w = L ^ (m w : ℝ) * η)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hr : 0 < r) (hρ : r ≤ ρ) (hδ : r ≤ δ)
    (hW : p * log L ≤ 1 / 3 * r * W) (hsum : ∑ w, exp (-(1 / 3 * r * d y w)) ≤ c)
    (h₂ : HasBlockKernelBound a b₂ (GA ∘ₗ Lt ∘ₗ R₂)
      (fun z w ↦ A * (ℓ z + ℓ z ^ 2 / ℓ w) * exp (-(ρ * d z w))))
    (h₁ : HasBlockKernelBound a b₁ (GA ∘ₗ Lt ∘ₗ R₁)
      (fun z w ↦ A * (ℓ z + ℓ z ^ 2 / ℓ w) * exp (-(ρ * d z w))))
    (h₀ : HasBlockKernelBound a b₀ (GA ∘ₗ Lt ∘ₗ R₀)
      (fun z w ↦ A * ((ℓ z + ℓ z ^ 2 / ℓ w) * ℓ w) * exp (-(ρ * d z w))))
    (hs₂ : ∀ w z, z ∈ b₂ w →
      ‖s₂ z‖ ≤ B * ‖g‖ * shellWeight L β (m w) * ℓ w * exp (-(δ * dB w y')))
    (hs₁ : ∀ w z, z ∈ b₁ w →
      ‖s₁ z‖ ≤ B * ‖g‖ * shellWeight L β (m w) * ℓ w * exp (-(δ * dB w y')))
    (hs₀ : ∀ w z, z ∈ b₀ w →
      ‖s₀ z‖ ≤ B * ‖g‖ * shellWeight L β (m w) * exp (-(δ * dB w y')))
    {x : X} (hx : x ∈ a y) :
    ‖(P (GB g) - GA (Lt g)) x‖ ≤
      3 * L ^ p * c * A * B * (1 + K) * L ^ (-β * m y) * ℓ y ^ 2 *
        exp (-(1 / 3 * r * d y y')) * ‖g‖ := by
  have hpos (w : ι) : 0 < ℓ w := by rw [hℓ]; positivity
  have ht (w : ι) : 0 ≤ ℓ y + ℓ y ^ 2 / ℓ w :=
    add_nonneg (hpos y).le (div_nonneg (sq_nonneg _) (hpos w).le)
  have hg := mul_nonneg hB (norm_nonneg g)
  have h := IsShellDist.sum_mul_defect_le hd hp hL hβ hβ' hη hℓ hA hg hr hW hsum y'
  have e₂ := (h₂.norm_le_of_defect hb₂ hd hdB hr.le hρ hδ hL hA hg
    (fun w ↦ (hpos w).le) ht (fun _ ↦ le_rfl) hs₂ hx).trans h
  have e₁ := (h₁.norm_le_of_defect hb₁ hd hdB hr.le hρ hδ hL hA hg
    (fun w ↦ (hpos w).le) ht (fun _ ↦ le_rfl) hs₁ hx).trans h
  have e₀ := (h₀.norm_le_of_defect (s := s₀) (y' := y') (q := fun _ ↦ 1) hb₀ hd hdB
    hr.le hρ hδ hL hA hg (fun _ ↦ zero_le_one) (fun w ↦ mul_nonneg (ht w) (hpos w).le)
    (fun _ ↦ (mul_one _).le)
    (by simpa only [mul_one] using hs₀) hx).trans h
  have heq : P (GB g) - GA (Lt g) =
      GA (Lt (LinearMap.galerkinDefect P Pt OA OB (GB g))) :=
    LinearMap.congr_fun (LinearMap.galerkin_coarse (P := P) hLt hGA hGB) g
  rw [heq, hdef, map_add, map_add, map_add, map_add, Pi.add_apply, Pi.add_apply]
  exact ((norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add e₂ e₁)) e₀)).trans_eq (by ring)

end CoreLean.WilsonLoop
