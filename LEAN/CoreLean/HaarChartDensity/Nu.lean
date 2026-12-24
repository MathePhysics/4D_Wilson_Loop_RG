module

public import HaarChartDensity.Basic
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Group.Integral

@[expose] public section

/-!
# The image of the Haar measure under an exponential chart, and its invariance

For an exponential chart `c` of a compact group `K` and a Haar measure `μ` of `K`, `c.nuL μ` is the measure on `E`
carried by the ball `B` with `ν(A) = μ(φ(A))`; `integral_haar_chart` computes the integrals of the functions on `K`
which vanish off `φ(B)`. `nu_invariant`: right translation by `φ(Y)`, `Y` small, reads in the chart as
`X ↦ Ψ(X, Y)` and leaves `ν` invariant on the functions supported away from the boundary of the ball.
-/

open MeasureTheory Metric Set Filter Topology

noncomputable section

namespace HaarChartDensity

namespace ExpChart

variable {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K] [T2Space K]
  [MeasurableSpace K] [BorelSpace K]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (c : ExpChart K E)

instance polishE : PolishSpace E := by
  have := FiniteDimensional.complete ℝ E
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  infer_instance

/-- The ball `B` as a type. -/
abbrev Ball := ↥(ball (0 : E) c.R)

/-- The chart on the ball. -/
def chartS (s : c.Ball) : K := c.φ s.1

lemma chartS_injective : Function.Injective c.chartS := fun s t h => Subtype.ext (c.injOn s.2 t.2 h)

lemma chartS_me : MeasurableEmbedding c.chartS := by
  have := (isOpen_ball (x := (0 : E)) (ε := c.R)).polishSpace
  exact (c.continuous_φ.comp continuous_subtype_val).measurableEmbedding c.chartS_injective

lemma subtype_me : MeasurableEmbedding (Subtype.val : c.Ball → E) :=
  MeasurableEmbedding.subtype_coe isOpen_ball.measurableSet

variable (μ : Measure K)

/-- `ν` on the ball: the Haar measure pulled back by the chart. -/
def nuS : Measure c.Ball := Measure.comap c.chartS μ

/-- `ν` on `E`, carried by the ball. -/
def nuL : Measure E := (c.nuS μ).map Subtype.val

instance [IsFiniteMeasure μ] : IsFiniteMeasure (c.nuS μ) := by unfold nuS; infer_instance

instance [IsFiniteMeasure μ] : IsFiniteMeasure (c.nuL μ) := by unfold nuL; infer_instance

/-- A function on `K` which vanishes off the image of the chart integrates against `ν`. -/
lemma integral_haar_chart (F : K → ℝ) (hF : ∀ V, V ∉ Set.range c.chartS → F V = 0) :
    ∫ V, F V ∂μ = ∫ s, F (c.chartS s) ∂(c.nuS μ) := by
  have h1 : ∫ V in Set.range c.chartS, F V ∂μ = ∫ V, F V ∂μ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun V hV => hF V hV
  rw [← h1, ← c.chartS_me.map_comap, c.chartS_me.integral_map]
  rfl

lemma integral_nuL (g : E → ℝ) : ∫ X, g X ∂(c.nuL μ) = ∫ s, g s.1 ∂(c.nuS μ) :=
  c.subtype_me.integral_map g

/-- Translating back: `φ(u) = V φ(Y)` with `‖u‖ ≤ R - η`, `‖Y‖ ≤ δ` gives `V = φ(Ψ(u, -Y))` with
`‖Ψ(u, -Y)‖ < ‖u‖ + η/2`. -/
lemma back_translate {η δ : ℝ}
    (hA : ∀ Z W : E, ‖Z‖ ≤ c.R - η → ‖W‖ ≤ δ → (Z, W) ∈ c.O ∧ ‖c.Ψ Z W - Z‖ < η / 2)
    {u Y : E} (hu : ‖u‖ ≤ c.R - η) (hY : ‖Y‖ ≤ δ) {V : K} (hV : c.φ u = V * c.φ Y) :
    V = c.φ (c.Ψ u (-Y)) ∧ ‖c.Ψ u (-Y)‖ < ‖u‖ + η / 2 := by
  obtain ⟨hO, hlt⟩ := hA u (-Y) hu (by rwa [norm_neg])
  refine ⟨?_, ?_⟩
  · rw [(c.Ψ_spec hO).2, hV, c.φ_neg, mul_inv_cancel_right]
  · have := norm_add_le u (c.Ψ u (-Y) - u)
    rw [add_sub_cancel] at this
    linarith

/-- **Invariance of `ν`**: for `f` vanishing outside `‖X‖ ≤ R - η` and `‖Y‖ ≤ δ`,
`∫ f dν = ∫ 1{‖X‖ < R - η/2} f(Ψ(X, Y)) dν(X)`, by the right invariance of the Haar measure. -/
theorem nu_invariant [μ.IsHaarMeasure] {η δ : ℝ} (hη : 0 < η)
    (hA : ∀ Z W : E, ‖Z‖ ≤ c.R - η → ‖W‖ ≤ δ → (Z, W) ∈ c.O ∧ ‖c.Ψ Z W - Z‖ < η / 2)
    (hB : ∀ X W : E, ‖X‖ ≤ c.R - η / 2 → ‖W‖ ≤ δ → (X, W) ∈ c.O)
    (f : E → ℝ) (hf : ∀ X, f X ≠ 0 → ‖X‖ ≤ c.R - η) {Y : E} (hY : ‖Y‖ ≤ δ) :
    ∫ X, f X ∂(c.nuL μ) = ∫ X, (if ‖X‖ < c.R - η / 2 then f (c.Ψ X Y) else 0) ∂(c.nuL μ) := by
  classical
  haveI := isMulRightInvariant_of_compactSpace μ
  set F : K → ℝ := fun V => if h : ∃ s, c.chartS s = V then f h.choose.1 else 0 with hFdef
  have hFc : ∀ s, F (c.chartS s) = f s.1 := fun s => by
    have h : ∃ t, c.chartS t = c.chartS s := ⟨s, rfl⟩
    simp only [hFdef, dif_pos h]
    rw [c.chartS_injective h.choose_spec]
  have hF0 : ∀ V, V ∉ Set.range c.chartS → F V = 0 := fun V hV => by
    simp only [hFdef]; exact dif_neg hV
  have hFsupp : ∀ V, F V ≠ 0 → ∃ u : c.Ball, c.chartS u = V ∧ f u.1 ≠ 0 := fun V hV => by
    by_cases h : ∃ s, c.chartS s = V
    · refine ⟨h.choose, h.choose_spec, ?_⟩
      simp only [hFdef, dif_pos h] at hV; exact hV
    · simp only [hFdef, dif_neg h] at hV; exact absurd rfl hV
  set g := c.φ Y
  -- the translated function vanishes off the image of the chart
  have hFg0 : ∀ V, V ∉ Set.range c.chartS → F (V * g) = 0 := fun V hV => by
    by_contra hne
    obtain ⟨u, hu, hfu⟩ := hFsupp _ hne
    obtain ⟨h1, h2⟩ := c.back_translate hA (hf _ hfu) hY hu
    have hb : c.Ψ u.1 (-Y) ∈ ball (0 : E) c.R := by
      rw [mem_ball, dist_zero_right]; linarith [hf _ hfu]
    exact hV ⟨⟨_, hb⟩, h1.symm⟩
  -- the value at a translated point of the chart
  have hval : ∀ s : c.Ball, F (c.chartS s * g) = if ‖s.1‖ < c.R - η / 2 then f (c.Ψ s.1 Y) else 0 :=
    fun s => by
    by_cases hs : ‖s.1‖ < c.R - η / 2
    · rw [if_pos hs]
      have hO := hB s.1 Y hs.le hY
      have hb : c.Ψ s.1 Y ∈ ball (0 : E) c.R := by rw [mem_ball, dist_zero_right]; exact (c.Ψ_spec hO).1
      have hm : c.chartS s * g = c.chartS ⟨_, hb⟩ := (c.Ψ_spec hO).2.symm
      rw [hm, hFc]
    · rw [if_neg hs]
      by_contra hne
      obtain ⟨u, hu, hfu⟩ := hFsupp _ hne
      obtain ⟨h1, h2⟩ := c.back_translate hA (hf _ hfu) hY hu
      have hb : c.Ψ u.1 (-Y) ∈ ball (0 : E) c.R := by
        rw [mem_ball, dist_zero_right]; linarith [hf _ hfu]
      have hsu : s = ⟨_, hb⟩ := c.chartS_injective h1
      apply hs
      rw [hsu]
      show ‖c.Ψ u.1 (-Y)‖ < c.R - η / 2
      linarith [hf _ hfu]
  calc ∫ X, f X ∂(c.nuL μ) = ∫ s, F (c.chartS s) ∂(c.nuS μ) := by
        rw [integral_nuL]; exact integral_congr_ae (Eventually.of_forall fun s => (hFc s).symm)
    _ = ∫ V, F V ∂μ := (c.integral_haar_chart μ F hF0).symm
    _ = ∫ V, F (V * g) ∂μ := (integral_mul_right_eq_self F g).symm
    _ = ∫ s, F (c.chartS s * g) ∂(c.nuS μ) := c.integral_haar_chart μ (fun V => F (V * g)) hFg0
    _ = _ := by
        rw [integral_nuL]; exact integral_congr_ae (Eventually.of_forall fun s => hval s)

end ExpChart

end HaarChartDensity

end
