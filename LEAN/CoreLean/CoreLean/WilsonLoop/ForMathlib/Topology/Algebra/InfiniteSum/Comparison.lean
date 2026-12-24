module

public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Order.Filter.AtTopBot.Finset

@[expose] public section

/-!
# Comparison of series of nonnegative reals

* **Fatou's lemma for series** (`summable_and_tsum_le_of_tendsto`): if nonnegative functions `f a`
  converge pointwise to `g` along a nontrivial filter, and their sums are eventually bounded by
  `C`, then `g` is summable and `Σ g ≤ C`. This is Fatou's lemma for the counting measure, in the
  form used to pass bounds on sums over clusters to a limit of weights.
* **Domination through a reindexing** (`summable_and_tsum_le_of_le_comp`): a nonnegative series
  `t` with `t ≤ F ∘ f`, where `f` is injective on the support of `t` and `F ≥ 0` is summable, is
  summable with `Σ t ≤ Σ F`. Compare `Summable.tsum_le_tsum_of_inj`, which asks `f` to be injective.

Mathlib candidates, for `Mathlib/Topology/Algebra/InfiniteSum/Real.lean`.
-/

open Filter Topology

section Reindex

variable {β γ : Type*} {t : β → ℝ} {F : γ → ℝ}

/-- **Domination through a map injective on the support**: if `t ≤ F ∘ f`, `f` is injective on the
support of `t`, and `F ≥ 0` is summable, then the finite sums of `t` are at most `Σ F`. -/
theorem Finset.sum_le_tsum_of_le_comp (f : β → γ) (hF : 0 ≤ F)
    (hle : ∀ x, t x ≤ F (f x)) (hinj : Set.InjOn f (Function.support t)) (hs : Summable F)
    (s : Finset β) : ∑ x ∈ s, t x ≤ ∑' y, F y := by
  classical
  calc ∑ x ∈ s, t x = ∑ x ∈ s.filter (t · ≠ 0), t x :=
        (Finset.sum_filter_ne_zero s).symm
    _ ≤ ∑ x ∈ s.filter (t · ≠ 0), F (f x) := Finset.sum_le_sum fun x _ => hle x
    _ = ∑ y ∈ (s.filter (t · ≠ 0)).image f, F y :=
        (Finset.sum_image fun x hx y hy hxy =>
          hinj (by simp_all) (by simp_all) hxy).symm
    _ ≤ ∑' y, F y := hs.sum_le_tsum _ fun y _ => hF y

/-- **Domination through a map injective on the support**: if `0 ≤ t ≤ F ∘ f`, `f` is injective on
the support of `t`, and `F ≥ 0` is summable, then `t` is summable and `Σ t ≤ Σ F`. -/
theorem summable_and_tsum_le_of_le_comp (f : β → γ) (ht : 0 ≤ t) (hF : 0 ≤ F)
    (hle : ∀ x, t x ≤ F (f x)) (hinj : Set.InjOn f (Function.support t)) (hs : Summable F) :
    Summable t ∧ ∑' x, t x ≤ ∑' y, F y :=
  have h := Finset.sum_le_tsum_of_le_comp f hF hle hinj hs
  ⟨summable_of_sum_le ht h, (summable_of_sum_le ht h).tsum_le_of_sum_le h⟩

end Reindex

variable {α β : Type*} {l : Filter α} {f : α → β → ℝ} {g : β → ℝ} {C : ℝ}

/-- A bound on the finite sums of `f a`, eventually in `a`, passes to the pointwise limit `g`. -/
theorem Finset.sum_le_of_tendsto_of_sum_le [l.NeBot] (hfg : ∀ b, Tendsto (f · b) l (𝓝 (g b)))
    (hC : ∀ᶠ a in l, ∀ s : Finset β, ∑ b ∈ s, f a b ≤ C) (s : Finset β) : ∑ b ∈ s, g b ≤ C :=
  le_of_tendsto (tendsto_finsetSum s fun b _ => hfg b) (hC.mono fun _ h => h s)

/-- **Fatou's lemma for series**: if `f a → g` pointwise along a nontrivial filter, `g ≥ 0`, and the
finite sums of `f a` are eventually at most `C`, then `g` is summable. -/
theorem summable_of_tendsto_of_sum_le [l.NeBot] (hg : 0 ≤ g)
    (hfg : ∀ b, Tendsto (f · b) l (𝓝 (g b))) (hC : ∀ᶠ a in l, ∀ s : Finset β, ∑ b ∈ s, f a b ≤ C) :
    Summable g :=
  summable_of_sum_le hg (Finset.sum_le_of_tendsto_of_sum_le hfg hC)

/-- **Fatou's lemma for series**: if `f a → g` pointwise along a nontrivial filter, `g ≥ 0`, and the
finite sums of `f a` are eventually at most `C`, then `Σ g ≤ C`. -/
theorem tsum_le_of_tendsto_of_sum_le [l.NeBot] (hg : 0 ≤ g)
    (hfg : ∀ b, Tendsto (f · b) l (𝓝 (g b))) (hC : ∀ᶠ a in l, ∀ s : Finset β, ∑ b ∈ s, f a b ≤ C) :
    ∑' b, g b ≤ C :=
  (summable_of_tendsto_of_sum_le hg hfg hC).tsum_le_of_sum_le
    (Finset.sum_le_of_tendsto_of_sum_le hfg hC)

/-- **Fatou's lemma for series**, with bounds on the series: if `f a ≥ 0` are summable with
`Σ f a ≤ C` eventually, and `f a → g` pointwise along a nontrivial filter, then `g` is summable and
`Σ g ≤ C`. -/
theorem summable_and_tsum_le_of_tendsto [l.NeBot] (hf : ∀ a, 0 ≤ f a)
    (hfg : ∀ b, Tendsto (f · b) l (𝓝 (g b)))
    (hC : ∀ᶠ a in l, Summable (f a) ∧ ∑' b, f a b ≤ C) :
    Summable g ∧ ∑' b, g b ≤ C := by
  have hg : 0 ≤ g := fun b => ge_of_tendsto (hfg b) (Eventually.of_forall fun a => hf a b)
  have hC' : ∀ᶠ a in l, ∀ s : Finset β, ∑ b ∈ s, f a b ≤ C :=
    hC.mono fun a h s => (h.1.sum_le_tsum s fun b _ => hf a b).trans h.2
  exact ⟨summable_of_tendsto_of_sum_le hg hfg hC', tsum_le_of_tendsto_of_sum_le hg hfg hC'⟩
