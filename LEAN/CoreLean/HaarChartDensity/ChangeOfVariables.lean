module

public import HaarChartDensity.Charts
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Prod

@[expose] public section

/-!
# A change of variables on `K^ι` in exponential charts

For a finite type `ι`, the chart of `K^ι` at `a` is `T_a(X) = (φ(Xᵢ)aᵢ)ᵢ` on `B^ι`, with the inverse
`L_a(V) = (log(Vᵢaᵢ⁻¹))ᵢ` on `U_a = T_a(B^ι)`.

`lintegral_image_chart`: let `κ : K^ι → K^ι` be continuous at the points of a Borel set `S` and injective on `S`, and for `z ∈ S` let
`D z` be the derivative at `0` of the chart expression `X ↦ L_{κ z}(κ(T_z X))` of `κ` between the charts centred at
`z` and at `κ z`. Then `∫⁻_{κ(S)} g dμ^ι = ∫⁻_S |det D z| g(κ z) dμ^ι` for measurable `g ≥ 0`, with `|det D z|`
given by a measurable function `J`. In charts centred at the points themselves the density of the Haar measure is
`σ(0)` on both sides, so that `|det D z|` is the Jacobian of `κ` with respect to the Haar measure.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal

noncomputable section

namespace HaarChartDensity

namespace ExpChart

variable {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K] [T2Space K]
  [MeasurableSpace K] [BorelSpace K]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (c : ExpChart K E) {ι : Type*} [Fintype ι]

/-! ### The product charts -/

/-- The chart of `K^ι` at `a`. -/
def T (a : ι → K) (X : ι → E) : ι → K := fun i => c.φ (X i) * a i

/-- Its inverse. -/
def Lg (a : ι → K) (V : ι → K) : ι → E := fun i => c.log (V i * (a i)⁻¹)

/-- The product of the balls. -/
def Bι : Set (ι → E) := Set.univ.pi fun _ : ι => ball (0 : E) c.R

/-- The image of the chart at `a`. -/
def Uι (a : ι → K) : Set (ι → K) := Set.univ.pi fun i => (fun X => c.φ X * a i) '' ball 0 c.R

/-- The group law, componentwise. -/
def Ψι (U V : ι → E) : ι → E := fun i => c.Ψ (U i) (V i)

lemma continuous_T (a : ι → K) : Continuous (c.T a) :=
  continuous_pi fun i => (c.continuous_φ.comp (continuous_apply i)).mul continuous_const

lemma mem_Uι_iff {a V : ι → K} : V ∈ c.Uι a ↔ ∀ i, V i * (a i)⁻¹ ∈ c.U := by
  simp only [Uι, Set.mem_pi, mem_univ, true_implies]
  refine forall_congr' fun i => ⟨?_, fun h => ?_⟩
  · rintro ⟨X, hX, hV⟩
    rw [← hV, mul_inv_cancel_right]; exact ⟨X, hX, rfl⟩
  · obtain ⟨X, hX, hV⟩ := h
    exact ⟨X, hX, by simp only; rw [hV, inv_mul_cancel_right]⟩

lemma isOpen_Uι (a : ι → K) : IsOpen (c.Uι a) := by
  have h : c.Uι a = ⋂ i, (fun V : ι → K => V i * (a i)⁻¹) ⁻¹' c.U := by
    ext V; simp only [c.mem_Uι_iff, mem_iInter, mem_preimage]
  rw [h]
  exact isOpen_iInter_of_finite fun i =>
    c.isOpen_image.preimage ((continuous_apply i).mul continuous_const)

lemma self_mem_Uι (a : ι → K) : a ∈ c.Uι a := c.mem_Uι_iff.2 fun i => by rw [mul_inv_cancel]; exact c.one_mem_U

lemma T_Lg {a V : ι → K} (hV : V ∈ c.Uι a) : c.Lg a V ∈ c.Bι ∧ c.T a (c.Lg a V) = V := by
  have h := c.mem_Uι_iff.1 hV
  refine ⟨fun i _ => mem_ball_zero_iff.2 (c.φ_log (h i)).2, funext fun i => ?_⟩
  simp only [T, Lg]
  rw [(c.φ_log (h i)).1, inv_mul_cancel_right]

lemma Lg_T {a : ι → K} {X : ι → E} (hX : X ∈ c.Bι) : c.Lg a (c.T a X) = X := funext fun i => by
  simp only [T, Lg, mul_inv_cancel_right]
  exact c.log_φ _ (mem_ball_zero_iff.1 (hX i (mem_univ i)))

lemma T_mem_Uι {a : ι → K} {X : ι → E} (hX : X ∈ c.Bι) : c.T a X ∈ c.Uι a :=
  fun i _ => ⟨X i, hX i (mem_univ i), rfl⟩

lemma T_injOn (a : ι → K) : InjOn (c.T a) c.Bι := fun X hX Y hY h => by
  rw [← c.Lg_T hX (a := a), ← c.Lg_T hY (a := a), h]

lemma T_image_Bι (a : ι → K) : c.T a '' c.Bι = c.Uι a := by
  ext V; constructor
  · rintro ⟨X, hX, rfl⟩; exact c.T_mem_Uι hX
  · intro hV; exact ⟨_, (c.T_Lg hV).1, (c.T_Lg hV).2⟩

lemma T_zero (a : ι → K) : c.T a 0 = a := funext fun i => by simp [T, c.φ_zero]

lemma Lg_self (a : ι → K) : c.Lg a a = 0 := funext fun i => by
  simp only [Lg, mul_inv_cancel, Pi.zero_apply]
  rw [← c.φ_zero]; exact c.log_φ 0 (by rw [norm_zero]; exact c.R_pos)

/-! ### The derivative of the componentwise group law in its left variable -/

/-- `∂_UΨι(U, V)`, the block-diagonal map with the blocks `D(-Vᵢ, -Uᵢ)`. -/
def DL (V U : ι → E) : (ι → E) →L[ℝ] (ι → E) :=
  ContinuousLinearMap.pi fun i => (c.D (-(V i)) (-(U i))).comp (ContinuousLinearMap.proj i)

lemma hasFDerivAt_Ψι_left {U V : ι → E} (h : ∀ i, (U i, V i) ∈ c.O) :
    HasFDerivAt (fun U' => c.Ψι U' V) (c.DL V U) U := by
  rw [hasFDerivAt_pi']
  intro i
  have e : (ContinuousLinearMap.proj i).comp (c.DL V U) = (c.D (-(V i)) (-(U i))).comp (ContinuousLinearMap.proj i) := by
    ext1 W; simp [DL]
  rw [e]
  exact HasFDerivAt.comp (g := fun u => c.Ψ u (V i)) (f := fun U' : ι → E => U' i) U (c.hasFDerivAt_left (h i))
    (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : ι => E) i U)

lemma det_DL (V U : ι → E) : (c.DL V U).det = ∏ i, (c.D (-(V i)) (-(U i))).det := by
  unfold DL; exact ContinuousLinearMap.det_pi _

lemma mem_O_neg {X : E} (hX : ‖X‖ < c.R) : (X, -X) ∈ c.O := by
  refine ⟨hX, by rw [norm_neg]; exact hX, ?_⟩
  show c.φ X * c.φ (-X) ∈ c.U
  rw [c.φ_neg, mul_inv_cancel]; exact c.one_mem_U

lemma Ψ_self_neg {X : E} (hX : ‖X‖ < c.R) : c.Ψ X (-X) = 0 := by
  unfold Ψ
  rw [c.φ_neg, mul_inv_cancel, ← c.φ_zero]; exact c.log_φ 0 (by rw [norm_zero]; exact c.R_pos)

lemma norm_lt_of_Bι {X : ι → E} (hX : X ∈ c.Bι) (i : ι) : ‖X i‖ < c.R := mem_ball_zero_iff.1 (hX i (mem_univ i))

lemma Ψι_self_neg {X : ι → E} (hX : X ∈ c.Bι) : c.Ψι X (-X) = 0 :=
  funext fun i => c.Ψ_self_neg (c.norm_lt_of_Bι hX i)

/-- `∂_UΨι(0, X) ∘ ∂_UΨι(X, -X) = I`: `Ψι(Ψι(Y, -X), X) = Y` near `X`. -/
lemma DL_comp_DL {X : ι → E} (hX : X ∈ c.Bι) : (c.DL X 0).comp (c.DL (-X) X) = ContinuousLinearMap.id ℝ (ι → E) := by
  have hO : ∀ i, (X i, (-X) i) ∈ c.O := fun i => c.mem_O_neg (c.norm_lt_of_Bι hX i)
  have h1 := c.hasFDerivAt_Ψι_left hO
  have h0 : ∀ i, ((c.Ψι X (-X)) i, X i) ∈ c.O := fun i => by
    rw [c.Ψι_self_neg hX]; exact (c.Ψ_zero_left (c.norm_lt_of_Bι hX i)).1
  have h2 := c.hasFDerivAt_Ψι_left h0
  have h3 := h2.comp X h1
  rw [c.Ψι_self_neg hX] at h3
  have hev : ∀ᶠ Y in 𝓝 X, ∀ i, (Y i, (-X) i) ∈ c.O := by
    refine Filter.eventually_all.2 fun i => ?_
    exact (c.isOpen_O.preimage ((continuous_apply i).prodMk continuous_const)).mem_nhds (hO i)
  have hcomp : (fun Y => c.Ψι (c.Ψι Y (-X)) X) =ᶠ[𝓝 X] id := by
    filter_upwards [hev] with Y hY
    funext i
    have := (c.Ψ_Ψ_neg (hY i)).2
    rw [Pi.neg_apply, neg_neg] at this
    exact this
  have h4 : HasFDerivAt id ((c.DL X 0).comp (c.DL (-X) X)) X := h3.congr_of_eventuallyEq hcomp.symm
  exact h4.unique (hasFDerivAt_id X)

/-! ### The chart expression of `κ` in a patch -/

variable (κ : (ι → K) → (ι → K))

/-- `κ` read in the charts at `a` and at `b`. -/
def chartMap (a b : ι → K) (Y : ι → E) : ι → E := c.Lg b (κ (c.T a Y))

/-- **The derivative of the chart expression** at a point `X` of the patch: with `z = T_a X`,
`f'(X) = ∂_UΨι(0, f(X)) ∘ D z ∘ ∂_UΨι(X, -X)`, where `D z` is the derivative of `κ` in the charts centred at `z`
and at `κ z`. -/
theorem hasFDerivAt_chartMap {a b : ι → K} {X : ι → E} (hκ : ContinuousAt κ (c.T a X)) (hX : X ∈ c.Bι)
    (hb : κ (c.T a X) ∈ c.Uι b) {Dz : (ι → E) →L[ℝ] (ι → E)}
    (hD : HasFDerivAt (fun X' => c.Lg (κ (c.T a X)) (κ (c.T (c.T a X) X'))) Dz 0) :
    HasFDerivAt (c.chartMap κ a b) ((c.DL (c.chartMap κ a b X) 0).comp (Dz.comp (c.DL (-X) X))) X := by
  set z := c.T a X with hz
  set gz : (ι → E) → (ι → E) := fun X' => c.Lg (κ z) (κ (c.T z X')) with hgz
  set fX := c.chartMap κ a b X with hfX
  have hO : ∀ i, (X i, (-X) i) ∈ c.O := fun i => c.mem_O_neg (c.norm_lt_of_Bι hX i)
  have h1 := c.hasFDerivAt_Ψι_left hO
  have hD' : HasFDerivAt gz Dz (c.Ψι X (-X)) := by rw [c.Ψι_self_neg hX]; exact hD
  have hg0 : gz (c.Ψι X (-X)) = 0 := by
    rw [c.Ψι_self_neg hX]; simp only [gz, c.T_zero, c.Lg_self]
  have hTL := c.T_Lg hb
  have h0O : ∀ i, ((gz (c.Ψι X (-X))) i, fX i) ∈ c.O := fun i => by
    rw [hg0]; exact (c.Ψ_zero_left (c.norm_lt_of_Bι hTL.1 i)).1
  have h2 := c.hasFDerivAt_Ψι_left h0O
  have h3 := h2.comp X (hD'.comp X h1)
  rw [hg0] at h3
  refine h3.congr_of_eventuallyEq ?_
  have hev1 : ∀ᶠ Y in 𝓝 X, ∀ i, (Y i, (-X) i) ∈ c.O := Filter.eventually_all.2 fun i =>
    (c.isOpen_O.preimage ((continuous_apply i).prodMk continuous_const)).mem_nhds (hO i)
  have hpt : c.T z (c.Ψι X (-X)) = z := by rw [c.Ψι_self_neg hX, c.T_zero]
  have hκz : ContinuousAt (fun W => κ (c.T z W)) (c.Ψι X (-X)) :=
    ContinuousAt.comp (g := κ) (f := c.T z) (x := c.Ψι X (-X)) (by rw [hpt]; exact hκ)
      (c.continuous_T z).continuousAt
  have hcont : ContinuousAt (fun Y => κ (c.T z (c.Ψι Y (-X)))) X :=
    ContinuousAt.comp (g := fun W => κ (c.T z W)) (f := fun Y => c.Ψι Y (-X)) (x := X) hκz h1.continuousAt
  have hval : κ (c.T z (c.Ψι X (-X))) = κ z := by rw [c.Ψι_self_neg hX, c.T_zero]
  have hev2 : ∀ᶠ Y in 𝓝 X, κ (c.T z (c.Ψι Y (-X))) ∈ c.Uι (κ z) :=
    hcont.eventually_mem (by rw [hval]; exact (c.isOpen_Uι _).mem_nhds (c.self_mem_Uι _))
  filter_upwards [hev1, hev2] with Y hY1 hY2
  have hA : c.T a Y = c.T z (c.Ψι Y (-X)) := funext fun i => by
    simp only [T, Ψι, hz]
    rw [(c.Ψ_spec (hY1 i)).2, Pi.neg_apply, c.φ_neg, mul_assoc, ← mul_assoc (c.φ (X i))⁻¹,
      inv_mul_cancel, one_mul]
  have hB : κ (c.T z (c.Ψι Y (-X))) = c.T (κ z) (gz (c.Ψι Y (-X))) := (c.T_Lg hY2).2.symm
  have hfi : ∀ i, κ z i * (b i)⁻¹ = c.φ (fX i) := fun i => by
    have := congrFun hTL.2 i
    simp only [T] at this
    rw [hfX]; unfold chartMap; rw [← hz, ← this, mul_inv_cancel_right]
  show c.Lg b (κ (c.T a Y)) = c.Ψι (gz (c.Ψι Y (-X))) fX
  rw [hA, hB]
  funext i
  simp only [Lg, T, Ψι, Ψ]
  rw [mul_assoc, hfi i]

/-! ### The Jacobian identity -/

section Jacobian

variable (μ : Measure K) [μ.IsHaarMeasure] (vol : Measure E) [vol.IsAddHaarMeasure]

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Fintype ι] in
lemma det_comp_clm (A B : (ι → E) →L[ℝ] (ι → E)) : (A.comp B).det = A.det * B.det := by
  show LinearMap.det ((A : (ι → E) →ₗ[ℝ] (ι → E)) ∘ₗ (B : (ι → E) →ₗ[ℝ] (ι → E))) = _
  rw [LinearMap.det_comp]

lemma prod_density_mul_det {Y : ι → E} (hY : Y ∈ c.Bι) :
    (∏ i, c.density μ vol (Y i)) * |(c.DL Y 0).det| = ∏ _i : ι, c.density μ vol 0 := by
  rw [c.det_DL, Finset.abs_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [Pi.zero_apply, neg_zero]
  exact c.density_mul_det_neg μ vol (c.norm_lt_of_Bι hY i)

/-- **The Jacobian identity**: `|det f'(X)| ∏σ(f(X)ᵢ) = ∏σ(Xᵢ) |det D z|` for
`f'(X) = ∂_UΨι(0, Y) ∘ D z ∘ ∂_UΨι(X, -X)`, `Y = f(X)`. -/
theorem jacobian_identity {X Y : ι → E} (hX : X ∈ c.Bι) (hY : Y ∈ c.Bι) (Dz : (ι → E) →L[ℝ] (ι → E)) :
    ENNReal.ofReal |((c.DL Y 0).comp (Dz.comp (c.DL (-X) X))).det| * ∏ i, c.dens μ vol (Y i) =
      (∏ i, c.dens μ vol (X i)) * ENNReal.ofReal |Dz.det| := by
  have hY0 := c.prod_density_mul_det μ vol hY
  have hX0 := c.prod_density_mul_det μ vol hX
  have hXX : |(c.DL X 0).det| * |(c.DL (-X) X).det| = 1 := by
    rw [← abs_mul, ← det_comp_clm, c.DL_comp_DL hX]
    show |LinearMap.det (LinearMap.id : (ι → E) →ₗ[ℝ] (ι → E))| = 1
    rw [LinearMap.det_id, abs_one]
  have hreal : |((c.DL Y 0).comp (Dz.comp (c.DL (-X) X))).det| * ∏ i, c.density μ vol (Y i) =
      (∏ i, c.density μ vol (X i)) * |Dz.det| := by
    rw [det_comp_clm, det_comp_clm, abs_mul, abs_mul]
    linear_combination (|Dz.det| * |(c.DL (-X) X).det|) * hY0 - (|Dz.det| * |(c.DL (-X) X).det|) * hX0 +
      (|Dz.det| * ∏ i, c.density μ vol (X i)) * hXX
  have hnn : ∀ Z : ι → E, ∀ i ∈ Finset.univ, 0 ≤ c.density μ vol (Z i) := fun Z i _ => c.density_nonneg μ vol _
  simp only [dens]
  rw [← ENNReal.ofReal_prod_of_nonneg (hnn Y), ← ENNReal.ofReal_prod_of_nonneg (hnn X),
    ← ENNReal.ofReal_mul (abs_nonneg _), ← ENNReal.ofReal_mul (Finset.prod_nonneg (hnn X)), hreal]

/-! ### The change of variables in one patch -/

variable [SecondCountableTopology K]

lemma measurableSet_Bι : MeasurableSet (c.Bι (ι := ι)) :=
  MeasurableSet.univ_pi fun _ => isOpen_ball.measurableSet

/-- **The change of variables in a patch** `U_a ∩ κ⁻¹(U_b)`. -/
theorem lintegral_image_patch {a b : ι → K}
    {S' : Set (ι → K)} (hS' : MeasurableSet S') (hκ : ∀ z ∈ S', ContinuousAt κ z) (hS'P : S' ⊆ c.Uι a ∩ κ ⁻¹' c.Uι b) (hinj : InjOn κ S') (D : (ι → K) → ((ι → E) →L[ℝ] (ι → E)))
    (hD : ∀ z ∈ S', HasFDerivAt (fun X => c.Lg (κ z) (κ (c.T z X))) (D z) 0)
    (J : (ι → K) → ℝ≥0∞) (hJ : Measurable J) (hJD : ∀ z ∈ S', J z = ENNReal.ofReal |(D z).det|)
    (g : (ι → K) → ℝ≥0∞) (hg : Measurable g) :
    MeasurableSet (κ '' S') ∧
      ∫⁻ W in κ '' S', g W ∂(Measure.pi fun _ : ι => μ) = ∫⁻ z in S', J z * g (κ z) ∂(Measure.pi fun _ : ι => μ) := by
  obtain ⟨vol, _⟩ : ∃ vol : Measure E, vol.IsAddHaarMeasure := ⟨Measure.addHaar, inferInstance⟩
  set s : Set (ι → E) := c.Bι ∩ c.T a ⁻¹' S' with hs_def
  have hs : MeasurableSet s := c.measurableSet_Bι.inter ((c.continuous_T a).measurable hS')
  set f := c.chartMap κ a b with hf_def
  have hb : ∀ X ∈ s, κ (c.T a X) ∈ c.Uι b := fun X hX => (hS'P hX.2).2
  set f' : (ι → E) → ((ι → E) →L[ℝ] (ι → E)) := fun X =>
    (c.DL (f X) 0).comp ((D (c.T a X)).comp (c.DL (-X) X)) with hf'_def
  have hf' : ∀ X ∈ s, HasFDerivWithinAt f (f' X) s X := fun X hX =>
    (c.hasFDerivAt_chartMap κ (hκ _ hX.2) hX.1 (hb X hX)
      (hD _ hX.2)).hasFDerivWithinAt
  have hfB : ∀ X ∈ s, f X ∈ c.Bι := fun X hX => (c.T_Lg (hb X hX)).1
  have hTf : ∀ X ∈ s, c.T b (f X) = κ (c.T a X) := fun X hX => (c.T_Lg (hb X hX)).2
  have hfinj : InjOn f s := fun X hX X' hX' h => by
    have h1 : κ (c.T a X) = κ (c.T a X') := by rw [← hTf X hX, ← hTf X' hX', h]
    exact c.T_injOn a hX.1 hX'.1 (hinj hX.2 hX'.2 h1)
  have himage : κ '' S' = c.T b '' (f '' s) := by
    ext W; constructor
    · rintro ⟨z, hz, rfl⟩
      have hzU := (hS'P hz).1
      obtain ⟨hL, hTL⟩ := c.T_Lg hzU
      have hXs : c.Lg a z ∈ s := ⟨hL, by simp only [mem_preimage]; rw [hTL]; exact hz⟩
      exact ⟨f (c.Lg a z), ⟨_, hXs, rfl⟩, by rw [hTf _ hXs, hTL]⟩
    · rintro ⟨_, ⟨X, hX, rfl⟩, rfl⟩
      exact ⟨c.T a X, hX.2, (hTf X hX).symm⟩
  have hfsm : MeasurableSet (f '' s) := measurable_image_of_fderivWithin hs hf' hfinj
  have hfsB : f '' s ⊆ c.Bι := by rintro _ ⟨X, hX, rfl⟩; exact hfB X hX
  have hAm : MeasurableSet (κ '' S') := by
    rw [himage]
    exact hfsm.image_of_continuousOn_injOn (c.continuous_T b).continuousOn ((c.T_injOn b).mono hfsB)
  refine ⟨hAm, ?_⟩
  -- the left side in the chart at `b`
  have hAU : κ '' S' ⊆ c.Uι b := by rintro _ ⟨z, hz, rfl⟩; exact (hS'P hz).2
  have hL1 : ∫⁻ W in κ '' S', g W ∂(Measure.pi fun _ : ι => μ) =
      ∫⁻ W in c.Uι b, (κ '' S').indicator g W ∂(Measure.pi fun _ : ι => μ) := by
    rw [setLIntegral_indicator hAm, inter_eq_left.2 hAU]
  have hL2 : ∫⁻ W in c.Uι b, (κ '' S').indicator g W ∂(Measure.pi fun _ : ι => μ) =
      ∫⁻ Y in c.Bι, (∏ i, c.dens μ vol (Y i)) * (κ '' S').indicator g (c.T b Y) ∂(Measure.pi fun _ : ι => vol) :=
    c.lintegral_chartPi μ vol b ((κ '' S').indicator g) (hg.indicator hAm)
  have hL3 : ∫⁻ Y in c.Bι, (∏ i, c.dens μ vol (Y i)) * (κ '' S').indicator g (c.T b Y)
        ∂(Measure.pi fun _ : ι => vol) =
      ∫⁻ Y in f '' s, (∏ i, c.dens μ vol (Y i)) * g (c.T b Y) ∂(Measure.pi fun _ : ι => vol) := by
    rw [← inter_eq_left.2 hfsB, ← setLIntegral_indicator hfsm]
    refine setLIntegral_congr_fun c.measurableSet_Bι fun Y hY => ?_
    by_cases hYf : Y ∈ f '' s
    · have hT : c.T b Y ∈ κ '' S' := by rw [himage]; exact ⟨Y, hYf, rfl⟩
      simp only [Set.indicator_of_mem hT, Set.indicator_of_mem hYf]
    · have hT : c.T b Y ∉ κ '' S' := by
        rw [himage]; rintro ⟨Y', hY', hYY'⟩
        exact hYf (by rw [← c.T_injOn b (hfsB hY') hY hYY']; exact hY')
      simp only [Set.indicator_of_notMem hT, Set.indicator_of_notMem hYf, mul_zero]
  have hL4 := lintegral_image_eq_lintegral_abs_det_fderiv_mul (Measure.pi fun _ : ι => vol) hs hf' hfinj
    (fun Y => (∏ i, c.dens μ vol (Y i)) * g (c.T b Y))
  -- the right side in the chart at `a`
  have hmeasR : Measurable (S'.indicator fun z => J z * g (κ z)) := by
    classical
    have hκ'm : Measurable (S'.piecewise κ fun _ => (1 : ι → K)) :=
      ContinuousOn.measurable_piecewise (fun z hz => (hκ z hz).continuousWithinAt) continuousOn_const hS'
    have e : (S'.indicator fun z => J z * g (κ z)) =
        S'.indicator fun z => J z * g (S'.piecewise κ (fun _ => (1 : ι → K)) z) := funext fun z => by
      by_cases hz : z ∈ S'
      · simp only [Set.indicator_of_mem hz, Set.piecewise_eq_of_mem _ _ _ hz]
      · simp only [Set.indicator_of_notMem hz]
    rw [e]; exact (hJ.mul (hg.comp hκ'm)).indicator hS'
  have hR1 : ∫⁻ z in S', J z * g (κ z) ∂(Measure.pi fun _ : ι => μ) =
      ∫⁻ z in c.Uι a, S'.indicator (fun z => J z * g (κ z)) z ∂(Measure.pi fun _ : ι => μ) := by
    rw [setLIntegral_indicator hS', inter_eq_left.2 fun z hz => (hS'P hz).1]
  have hR2 : ∫⁻ z in c.Uι a, S'.indicator (fun z => J z * g (κ z)) z ∂(Measure.pi fun _ : ι => μ) =
      ∫⁻ X in c.Bι, (∏ i, c.dens μ vol (X i)) * S'.indicator (fun z => J z * g (κ z)) (c.T a X)
        ∂(Measure.pi fun _ : ι => vol) :=
    c.lintegral_chartPi μ vol a (S'.indicator fun z => J z * g (κ z)) hmeasR
  have hR3 : ∫⁻ X in c.Bι, (∏ i, c.dens μ vol (X i)) * S'.indicator (fun z => J z * g (κ z)) (c.T a X)
        ∂(Measure.pi fun _ : ι => vol) =
      ∫⁻ X in s, (∏ i, c.dens μ vol (X i)) * (J (c.T a X) * g (κ (c.T a X)))
        ∂(Measure.pi fun _ : ι => vol) := by
    rw [hs_def, inter_comm, ← setLIntegral_indicator ((c.continuous_T a).measurable hS')]
    refine setLIntegral_congr_fun c.measurableSet_Bι fun X _ => ?_
    by_cases hXS : c.T a X ∈ S'
    · simp only [Set.indicator_of_mem hXS, Set.indicator_of_mem (show X ∈ c.T a ⁻¹' S' from hXS)]
    · simp only [Set.indicator_of_notMem hXS, Set.indicator_of_notMem (show X ∉ c.T a ⁻¹' S' from hXS),
        mul_zero]
  rw [hL1, hL2, hL3, hL4, hR1, hR2, hR3]
  refine setLIntegral_congr_fun hs fun X hX => ?_
  show ENNReal.ofReal |(f' X).det| * ((∏ i, c.dens μ vol (f X i)) * g (c.T b (f X))) =
    (∏ i, c.dens μ vol (X i)) * (J (c.T a X) * g (κ (c.T a X)))
  rw [hTf X hX, hJD _ hX.2, ← mul_assoc, ← mul_assoc]
  congr 1
  exact c.jacobian_identity μ vol hX.1 (hfB X hX) (D (c.T a X))

/-- **The change of variables on `K^ι` in exponential charts.** Let `κ` be continuous at the points of the Borel set
`S` and injective on `S`, let `D z` be the derivative at `0` of `X ↦ L_{κ z}(κ(T_z X))` for `z ∈ S`, and let `J` be a measurable function
with `J z = |det D z|` on `S`. Then `κ(S)` is Borel and `∫⁻_{κ(S)} g dμ^ι = ∫⁻_S J(z) g(κ z) dμ^ι` for measurable
`g ≥ 0`. -/
theorem lintegral_image_chart {S : Set (ι → K)}
    (hS : MeasurableSet S) (hκ : ∀ z ∈ S, ContinuousAt κ z) (hinj : InjOn κ S) (D : (ι → K) → ((ι → E) →L[ℝ] (ι → E)))
    (hD : ∀ z ∈ S, HasFDerivAt (fun X => c.Lg (κ z) (κ (c.T z X))) (D z) 0)
    (J : (ι → K) → ℝ≥0∞) (hJ : Measurable J) (hJD : ∀ z ∈ S, J z = ENNReal.ofReal |(D z).det|)
    (g : (ι → K) → ℝ≥0∞) (hg : Measurable g) :
    MeasurableSet (κ '' S) ∧
      ∫⁻ W in κ '' S, g W ∂(Measure.pi fun _ : ι => μ) = ∫⁻ z in S, J z * g (κ z) ∂(Measure.pi fun _ : ι => μ) := by
  set P : (ι → K) → Set (ι → K) := fun z => c.Uι z ∩ interior (κ ⁻¹' c.Uι (κ z)) with hP
  have hPo : ∀ z, IsOpen (P z) := fun z => (c.isOpen_Uι z).inter isOpen_interior
  have hPz : ∀ z ∈ S, z ∈ P z := fun z hz => ⟨c.self_mem_Uι z,
    mem_interior_iff_mem_nhds.2 ((hκ z hz).preimage_mem_nhds ((c.isOpen_Uι _).mem_nhds (c.self_mem_Uι _)))⟩
  obtain ⟨T, hTc, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable P hPo
  rcases T.eq_empty_or_nonempty with hTe | hTne
  · -- then `O`, and so `S`, is empty
    have hSe : S = ∅ := by
      refine eq_empty_of_forall_notMem fun z hz => ?_
      have hzU : z ∈ ⋃ i, P i := mem_iUnion.2 ⟨z, hPz z hz⟩
      rw [← hTU, hTe] at hzU
      simp at hzU
    subst hSe
    simp
  obtain ⟨zs, hzs⟩ := hTc.exists_eq_range hTne
  set Q : ℕ → Set (ι → K) := fun n => P (zs n) with hQ
  have hQm : ∀ n, MeasurableSet (Q n) := fun n => (hPo _).measurableSet
  set A : ℕ → Set (ι → K) := disjointed Q with hA
  have hAm : ∀ n, MeasurableSet (A n) := MeasurableSet.disjointed hQm
  have hAd : Pairwise (Function.onFun Disjoint A) := disjoint_disjointed Q
  have hAQ : ∀ n, A n ⊆ Q n := disjointed_subset Q
  have hSA : S ⊆ ⋃ n, A n := by
    rw [hA, iUnion_disjointed]
    intro x hx
    have hxU : x ∈ ⋃ i, P i := mem_iUnion.2 ⟨x, hPz x hx⟩
    rw [← hTU] at hxU
    obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.1 hxU
    rw [hzs] at hz
    obtain ⟨n, rfl⟩ := hz
    exact mem_iUnion.2 ⟨n, hxz⟩
  set Sn : ℕ → Set (ι → K) := fun n => S ∩ A n with hSn
  have hSnm : ∀ n, MeasurableSet (Sn n) := fun n => hS.inter (hAm n)
  have hSU : S = ⋃ n, Sn n := by
    rw [hSn, ← inter_iUnion]; exact (inter_eq_left.2 hSA).symm
  have hpatch : ∀ n, MeasurableSet (κ '' Sn n) ∧
      ∫⁻ W in κ '' Sn n, g W ∂(Measure.pi fun _ : ι => μ) =
        ∫⁻ z in Sn n, J z * g (κ z) ∂(Measure.pi fun _ : ι => μ) := fun n =>
    c.lintegral_image_patch κ μ (hSnm n) (fun z hz => hκ z hz.1)
      (fun z hz => ⟨(hAQ n hz.2).1, interior_subset (hAQ n hz.2).2⟩) (hinj.mono inter_subset_left) D
      (fun z hz => hD z hz.1) J hJ (fun z hz => hJD z hz.1) g hg
  have hSnd : Pairwise (Function.onFun Disjoint Sn) := fun n m hnm =>
    (hAd hnm).mono inter_subset_right inter_subset_right
  have himd : Pairwise (Function.onFun Disjoint fun n => κ '' Sn n) := fun n m hnm => by
    rw [Function.onFun, Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    have := hinj hy.1 hx.1 hxy
    subst this
    exact Set.disjoint_left.1 (hAd hnm) hx.2 hy.2
  have himU : κ '' S = ⋃ n, κ '' Sn n := by rw [hSU, image_iUnion]
  refine ⟨by rw [himU]; exact MeasurableSet.iUnion fun n => (hpatch n).1, ?_⟩
  rw [himU, lintegral_iUnion (fun n => (hpatch n).1) himd, hSU, lintegral_iUnion hSnm hSnd]
  exact tsum_congr fun n => (hpatch n).2

end Jacobian

end ExpChart

end HaarChartDensity
