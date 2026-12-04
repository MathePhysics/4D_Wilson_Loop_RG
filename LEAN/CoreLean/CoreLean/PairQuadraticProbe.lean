import CoreLean.ConcreteAverageWeighted
import CoreLean.RelativeAverageQuadratic
import CoreLean.RemainderLink

/-! Local quadratic probes for the concrete layer average. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages
  RelativeAverage RegularAverages AxialStraightLattice SFBounds
  BlockFormDirichlet.LayerBump ConcretePairing PairConcrete
open Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] (S : SeqDom)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Layer" => LBond S
local notation "logM" => fun W : Matˣ => LogM (W : Mat)

private theorem second_deriv_line {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {f : E → F} (hf : ContDiffAt ℂ 2 f 0) (A : E) :
    deriv (deriv fun z : ℂ => f (z • A)) 0 = fderiv ℂ (fderiv ℂ f) 0 A A := by
  have hLine (z : ℂ) : HasDerivAt (fun t : ℂ => t • A) A z := by
    simpa only [id_eq, one_smul] using (hasDerivAt_id z).smul_const A
  have he : (deriv fun z : ℂ => f (z • A)) =ᶠ[𝓝 (0 : ℂ)]
      fun z => fderiv ℂ f (z • A) A := by
    have hNear : ∀ᶠ x in 𝓝 (0 : E), DifferentiableAt ℂ f x :=
      (hf.eventually (by simp)).mono fun x hx => hx.differentiableAt (by simp)
    have hL : Tendsto (fun z : ℂ => z • A) (𝓝 0) (𝓝 (0 : E)) := by
      simpa only [ContinuousAt, zero_smul] using (hLine 0).continuousAt
    filter_upwards [hL.eventually hNear] with z hz
    exact (hz.hasFDerivAt.comp_hasDerivAt z (hLine z)).deriv
  have hd : HasDerivAt (fun z : ℂ => fderiv ℂ f (z • A)) (fderiv ℂ (fderiv ℂ f) 0 A) 0 := by
    have h := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt_one.hasFDerivAt
    simpa only [Function.comp_def, zero_smul] using (show HasFDerivAt (fderiv ℂ f) _ ((0 : ℂ) • A) by
      simpa only [zero_smul] using h).comp_hasDerivAt 0 (hLine 0)
  rw [he.deriv_eq]
  exact ((ContinuousLinearMap.apply ℂ F A).hasFDerivAt.comp_hasDerivAt 0 hd).deriv

/-- The physical quadratic coefficient is the difference of the two
second derivatives from the levelwise polarisation, divided by eight
times the layer spacing. -/
theorem C2_eq_polar_line (U : Config N (SequenceAverages.N0 S)) (c : Layer)
    (h2 : ContDiffAt ℂ 2 (remMap S (fun _ => True) logM U c) 0) (A B : Forms) :
    C2 S (fun _ => True) logM U A B c = ((c.ac : ℝ) : ℂ)⁻¹ • ((1 / 8 : ℂ) •
      (deriv (deriv fun z : ℂ => remMap S (fun _ => True) logM U c (z • (A + B))) 0 -
        deriv (deriv fun z : ℂ => remMap S (fun _ => True) logM U c (z • (A - B))) 0)) := by
  let f := remMap S (fun _ => True) logM U c
  let D := fderiv ℂ (fderiv ℂ f) 0
  have hSym : D B A = D A B := (h2.isSymmSndFDerivAt (by simp)) B A
  rw [second_deriv_line h2, second_deriv_line h2]
  change (((2 * c.ac : ℝ) : ℂ))⁻¹ • D A B =
    ((c.ac : ℝ) : ℂ)⁻¹ • ((1 / 8 : ℂ) • (D (A + B) (A + B) - D (A - B) (A - B)))
  simp only [map_add, map_sub, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply, hSym]
  push_cast
  rw [mul_inv, mul_smul]
  module

/-- A fine bond in a layer chart belongs to the physical support box. -/
theorem layer_chart_bond_mem (c : Layer) (x : Fin 4 → ℤ) (ν : Fin 4)
    (hx : RB (hS S) c.scale c.1.2.2 0 x ν) :
    (initialFine S c + fun σ => (x σ : ZMod (SequenceAverages.N0 S)), ν) ∈
      layerAverageSupport S c := by
  classical
  have hq := rowIndex_mem S c
  change (c.scale, initialFine S c, c.1.2.2) ∈ QB S at hq
  simp only [layerAverageSupport, Bq, Finset.mem_filter, Finset.mem_product,
    Finset.mem_univ, true_and]
  refine ⟨region_Xc S hq _ hx.2.1, ?_⟩
  have h := region_Xc S hq _ hx.2.2
  convert h using 1
  funext σ
  simp only [Pi.add_apply, pow_zero, one_smul, CoreLean.unit]
  by_cases hσ : σ = ν
  · subst hσ; simp; ring
  · simp [Pi.single_eq_of_ne hσ]

set_option maxHeartbeats 1800000 in
-- Identify the physical initial site with the origin of the level chart.
/-- The layer remainder reads the field only on the corresponding fine
support box. -/
theorem layer_remMap_congr_support (U : Config N (SequenceAverages.N0 S)) (c : Layer)
    (hn : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) (A B : Forms)
    (hAB : ∀ b ∈ layerAverageSupport S c, A b.2 b.1 = B b.2 b.1) :
    remMap S (fun _ => True) logM U c A = remMap S (fun _ => True) logM U c B := by
  let h := hS S
  let j := c.scale
  let μ := c.1.2.2
  have hj : j ≤ S.k := c.property.1
  have hl := initialFine_inLat S c
  let base := LevelsBridge.baseOf h S.mT S.k (c0Of S hl) j
  let V (l : ℕ) := Mpow h S.mT S.k (fun _ => True) logM U l
  let P (D : Forms) := Bseq h S.mT S.k (fun _ => True) logM U (aC S • D)
  have hRec (D : Forms) (l : ℕ) (hlj : l < j) (ρ : Fin 4) (x : Fin 4 → ℤ)
      (hx : BoxGeometry.Lat (Lz h) (l + 1) x) :
      P D (l + 1) ρ (img h (base (l + 1)) (l + 1) x) =
        relLog (V l) (P D l) (img h (base l) l x) ρ h := by
    have hup := LevelsBridge.up_img h S.mT S.k base l (hlj.trans_le hj)
      (LevelsBridge.base_up h S.mT S.k (c0Of S hl) j l hlj (hlj.trans_le hj)) x hx
    simp only [P, Bseq, V, hup]
  have hLoc := forms_local h j μ _ hn base V (P A) (P B)
    (fun l hlj ρ x hx _ _ => ⟨hRec A l hlj ρ x hx, hRec B l hlj ρ x hx⟩)
    j le_rfl μ 0 (RB_top S j μ).1 (RB_top S j μ).2.1 (RB_top S j μ).2.2
  have hab (ν : Fin 4) (x : Fin 4 → ℤ) (hx : BoxGeometry.Lat (Lz h) 0 x)
      (h₁ : InR h j μ μ 0 (x - 0)) (h₂ : InR h j μ μ 0 (x + Pi.single ν 1 - 0)) :
      P A 0 ν (img h (base 0) 0 x) = P B 0 ν (img h (base 0) 0 x) := by
    have hSite : img h (base 0) 0 x = initialFine S c +
        fun σ => (x σ : ZMod (SequenceAverages.N0 S)) := by
      rw [img_zero, show base 0 = initialFine S c from baseOf_zero S hl]
    have hb := layer_chart_bond_mem S c x ν ⟨hx, by simpa only [sub_zero] using h₁,
      by simpa only [sub_zero, pow_zero, one_smul] using h₂⟩
    have eq := hAB _ hb
    simp only [P, Bseq, Pi.smul_apply, hSite]
    rw [eq]
  have htop := hLoc hab
  rw [img_top] at htop
  have hc := crd_ef S (j := c.scale) hj hl
  rw [ef_initialFine] at hc
  change crd S c.scale c.1.2.1 = base j at hc
  change P A j μ (crd S c.scale c.1.2.1) = P B j μ (crd S c.scale c.1.2.1)
  rw [hc]
  exact htop

/-- The quadratic coefficient depends only on the physical support box
of its layer bond, in either argument. -/
theorem C2_congr_support (U : Config N (SequenceAverages.N0 S)) (c : Layer)
    (hn : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l)
    (h2 : ContDiffAt ℂ 2 (remMap S (fun _ => True) logM U c) 0)
    (A B A' B' : Forms)
    (hA : ∀ b ∈ layerAverageSupport S c, A b.2 b.1 = A' b.2 b.1)
    (hB : ∀ b ∈ layerAverageSupport S c, B b.2 b.1 = B' b.2 b.1) :
    C2 S (fun _ => True) logM U A B c = C2 S (fun _ => True) logM U A' B' c := by
  have hp : (fun z : ℂ => remMap S (fun _ => True) logM U c (z • (A + B))) =
      fun z : ℂ => remMap S (fun _ => True) logM U c (z • (A' + B')) := by
    funext z
    apply layer_remMap_congr_support S U c hn
    intro b hb
    simp only [Pi.smul_apply, Pi.add_apply, hA b hb, hB b hb]
  have hm : (fun z : ℂ => remMap S (fun _ => True) logM U c (z • (A - B))) =
      fun z : ℂ => remMap S (fun _ => True) logM U c (z • (A' - B')) := by
    funext z
    apply layer_remMap_congr_support S U c hn
    intro b hb
    simp only [Pi.smul_apply, Pi.sub_apply, hA b hb, hB b hb]
  rw [C2_eq_polar_line S U c h2, C2_eq_polar_line S U c h2, hp, hm]

/-- A single-bond quadratic probe outside the physical support is zero. -/
theorem C2_single_eq_zero_off_support (U : Config N (SequenceAverages.N0 S)) (c : Layer)
    (hn : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l)
    (h2 : ContDiffAt ℂ 2 (remMap S (fun _ => True) logM U c) 0)
    (i : Fin 4) (x : Fine) (Z : Mat) (A : Forms)
    (hx : (x, i) ∉ layerAverageSupport S c) :
    C2 S (fun _ => True) logM U (sgl S i x Z) A c = 0 := by
  have h : ∀ b ∈ layerAverageSupport S c, sgl S i x Z b.2 b.1 = (0 : Forms) b.2 b.1 := by
    rintro ⟨z,j⟩ hb
    by_cases hj : j = i <;> by_cases hz : z = x
    all_goals simp_all [sgl]
  rw [C2_congr_support S U c hn h2 (sgl S i x Z) A 0 A h (fun _ _ => rfl)]
  simp

/-- The chart of a layer bond, based at its initial fine site. -/
def layerChartBase (c : Layer) (l : ℕ) : Site (nn (hS S) S.mT S.k l) :=
  LevelsBridge.baseOf (hS S) S.mT S.k (c0Of S (initialFine_inLat S c)) c.scale l

/-- Second derivative of the dimensionless forms along a physical line. -/
def layerLineSecond (U : Config N (SequenceAverages.N0 S)) (A : Forms)
    (l : ℕ) (i : Fin 4) (x : Site (nn (hS S) S.mT S.k l)) : Mat :=
  deriv (deriv fun s : ℂ => Bseq (hS S) S.mT S.k (fun _ => True) logM U
    (aC S • (s • A)) l i x) 0

set_option maxHeartbeats 2200000 in
-- The top chart point is the actual coarse initial site of the layer bond.
/-- Transfer the region's quadratic kernel estimate to the physical
single-bond probe with the fine-to-layer volume ratio. -/
theorem C2_single_le_of_level_kernel (U : Config N (SequenceAverages.N0 S)) (c : Layer)
    (hn : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l)
    (h2 : ContDiffAt ℂ 2 (remMap S (fun _ => True) logM U c) 0)
    (A : Forms) (i : Fin 4) (x : Fine) (Z : Mat) {K m : ℝ}
    (hK : 0 ≤ K) (hm : 0 ≤ m) :
    let h := hS S
    let j := c.scale
    let μ := c.1.2.2
    let base := layerChartBase S c
    let F := sgl S i x Z
    let p := layerLineSecond S U (F + A)
    let q := layerLineSecond S U (F - A)
    ell1 h j μ j (fun y ν => ‖(1 / 8 : ℂ) •
      (p j ν (img h (base j) j y) - q j ν (img h (base j) j y))‖) ≤
      K * (((S.L : ℝ) ^ j) ^ 2)⁻¹ * (a0 S * m) *
        ell1 h j μ 0 (fun y ν => ‖(aC S • F) ν (img h (base 0) 0 y)‖) →
    ‖C2 S (fun _ => True) logM U F A c‖ ≤
      if (x, i) ∈ layerAverageSupport S c
      then K * c.ac * ((a0 S)^4 / c.ac^4) * ‖Z‖ * m else 0 := by
  classical
  intro h j μ base F p q hKernel
  by_cases hx : (x, i) ∈ layerAverageSupport S c
  · rw [if_pos hx]
    let y₀ := initialFine S c
    have hj : j ≤ S.k := c.property.1
    have hl := initialFine_inLat S c
    have hq := rowIndex_mem S c
    change (j, y₀, μ) ∈ QB S at hq
    have hBase₀ : base 0 = y₀ := baseOf_zero S hl
    have hBasej : crd S j c.1.2.1 = base j := by
      have H := crd_ef S hj hl
      rwa [ef_initialFine] at H
    have hTop := le_ell1 (f := fun y ν => ‖(1 / 8 : ℂ) •
      (p j ν (img h (base j) j y) - q j ν (img h (base j) j y))‖)
      (fun _ _ => norm_nonneg _) (RB_top S j μ)
    rw [img_top] at hTop
    have hInput : ell1 h j μ 0 (fun y ν => ‖(aC S • F) ν (img h (base 0) 0 y)‖) ≤
        a0 S * ‖Z‖ := by
      have hSum := ell1_le_Bq S hq (fun ν z => ‖(aC S • F) ν z‖)
        (fun _ _ => norm_nonneg _)
      have hF (b : Fine × Fin 4) : ‖(aC S • F) b.2 b.1‖ =
          if b = (x, i) then a0 S * ‖Z‖ else 0 := by
        obtain ⟨z, k⟩ := b
        by_cases hk : k = i <;> by_cases hz : z = x <;>
          simp [F, sgl, hk, hz, norm_smul, aC, Complex.norm_real, abs_of_pos (a0_pos S)]
      change (x,i) ∈ Bq S j y₀ μ at hx
      have hs : (∑ b ∈ Bq S j y₀ μ, ‖(aC S • F) b.2 b.1‖) = a0 S * ‖Z‖ := by
        rw [Finset.sum_congr rfl (fun b _ => hF b), Finset.sum_ite_eq', if_pos hx]
      have hImg (y : Fin 4 → ℤ) : img h (base 0) 0 y = y₀ +
          fun σ => (y σ : ZMod (SequenceAverages.N0 S)) := by rw [hBase₀, img_zero]
      simp only [hImg]
      exact hSum.trans_eq hs
    have he : C2 S (fun _ => True) logM U F A c = ((c.ac : ℝ) : ℂ)⁻¹ •
        ((1 / 8 : ℂ) • (p j μ (base j) - q j μ (base j))) := by
      have hLine (B : Forms) : (fun s : ℂ => remMap S (fun _ => True) logM U c (s • B)) =
          fun s : ℂ => Bseq h S.mT S.k (fun _ => True) logM U (aC S • (s • B))
            j μ (base j) := by
        funext s
        change Bseq h S.mT S.k (fun _ => True) logM U (aC S • (s • B))
          j μ (crd S j c.1.2.1) = _
        rw [hBasej]
      rw [C2_eq_polar_line S U c h2, hLine (F + A), hLine (F - A)]
      rfl
    have hAc : c.ac = a0 S * (S.L : ℝ)^j := by
      change c.ac = a0 S * (S.L : ℝ)^c.scale
      unfold LBond.ac LBond.scale sp
      ring
    have hPow : 0 < (S.L : ℝ) ^ j := pow_pos (Nat.cast_pos.mpr S.Lpos) _
    rw [he, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg c.ac_pos.le]
    calc
      _ ≤ c.ac⁻¹ * (K * (((S.L : ℝ) ^ j) ^ 2)⁻¹ * (a0 S * m) * (a0 S * ‖Z‖)) :=
        mul_le_mul_of_nonneg_left (hTop.trans (hKernel.trans
          (mul_le_mul_of_nonneg_left hInput (mul_nonneg (mul_nonneg hK (by positivity))
            (mul_nonneg (a0_pos S).le hm))))) (inv_nonneg.mpr c.ac_pos.le)
      _ = _ := by
        rw [hAc]
        field_simp [hPow.ne', (a0_pos S).ne']
  · rw [if_neg hx, C2_single_eq_zero_off_support S U c hn h2 i x Z A hx, norm_zero]

end

end CoreLean.WalkLocal
