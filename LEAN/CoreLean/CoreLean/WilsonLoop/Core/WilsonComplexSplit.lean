module

public import CoreLean.WilsonLoop.Core.HolomorphicRemainder
public import CoreLean.WilsonLoop.Core.LumpedActionWeights

/-!
# The parts of the local Wilson part at a complex pair — `prop:wilson-local-complex`

Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, the proof of `prop:wilson-local-complex`.  The
change of the local Wilson part of a small and old component `X` between the averages `V` and
`e^{i𝔠}V` is split into the terms which the steps of the proof estimate.  Nothing is estimated here.

The action with the weight `g_n⁻²χ_X + eχ_in`, `e = g''(·)⁻² - g_n⁻²`, is that of the plaquettes in
`Y_h = W_h^{∼3}` with the weight `g''(·)⁻²` (Step A), that of the other plaquettes with the weight
`g''(·)⁻²χ'_hχ_in` (Step B), and that of the outer collar with the weight `g_n⁻²(1 - χ_in)`.  The
second is expanded in the fields `x = (B', (g_jB_j)_j)` to the first order.  The first order is
estimated for `B' = B'_1 + B'_2`, with `B'_1` near `W_h^{∼2}` and `B'_2` away from it.

## Main statements

* `CoreLean.WilsonLoop.plaquetteActionOn_eq_add_of_subset`: the action of the plaquettes in a
  subset and that of the others.
* `CoreLean.WilsonLoop.Label.IsSmallOld.localWilsonPartInner_eq`: the parts of the local Wilson
  part.
* `CoreLean.WilsonLoop.Label.IsSmallOld.norm_localWilsonPartInner_sub_le`: its change by the terms
  of the Steps A and B.
* `CoreLean.WilsonLoop.Label.IsSmallOld.BoxCoordinates.exists_add_eq_of_pred`: the splitting of a
  field `B'` of the box by a property of the bonds.
* `CoreLean.WilsonLoop.Label.IsSmallOld.BoxCoordinates.exists_add_eq`: the splitting of `B'` at the
  distance `½σ` from `W_h^{∼2}`.

## References

* Core, `prop:wilson-local-complex` (Step A and Step B), `sec:component-complex`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks _root_.CoreLean.GaugeGroup

/-- **The weighted action as the sum of that of the plaquettes in a subset and that of the
others.** -/
theorem plaquetteActionOn_eq_add_of_subset {N m : ℕ} [NeZero m] {Y W : Finset (Site m)} (h : Y ⊆ W)
    (ζ : Site m × Fin 4 × Fin 4 → ℝ) (U : Config N m) :
    plaquetteActionOn W ζ U = plaquetteActionOn Y ζ U +
      plaquetteActionOn W (fun p ↦ if p ∈ plaquettesIn Y then 0 else ζ p) U := by
  have hYW : plaquettesIn Y ⊆ plaquettesIn W := fun p hp ↦
    mem_plaquettesIn.2 ⟨(mem_plaquettesIn.1 hp).1, (mem_plaquettesIn.1 hp).2.trans h⟩
  simp only [plaquetteActionOn]
  rw [← sum_sdiff hYW, add_comm]
  congr 1
  rw [← sum_sdiff hYW, sum_eq_zero (s := plaquettesIn Y) fun p hp ↦ by simp [hp], add_zero]
  exact sum_congr rfl fun p hp ↦ by rw [ite_eq_right (mem_sdiff.1 hp).2]

namespace Label.IsSmallOld

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {C : CubeSystem} {n : ℕ} {ℓ : Label C n}

section Parts

variable {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}

/-- `χ_in = 1` on the plaquettes of `Y_h = W_h^{∼3} ⊂ X^{∼-1}`. -/
theorem wilsonInnerWeight_eq_one_of_mem_plaquettesIn (hX : ℓ.IsSmallOld P X)
    {p : Site C.size × Fin 4 × Fin 4} (h : p ∈ plaquettesIn (ℓ.oldNbhd X (P.oldOrder n) 3)) :
    ℓ.wilsonInnerWeight X p = 1 :=
  ite_eq_left fun _ hz ↦ (mem_wilsonInnerSites.1 (componentInterior_subset_wilsonInnerSites
    (hX.oldNbhd_oldOrder_three_subset_componentInterior ((mem_plaquettesIn.1 h).2 hz)))).2

omit [NeZero N] in
/-- **The parts of the local Wilson part** (Core, `prop:wilson-local-complex`, Step A and Step B):
with `Y_h = W_h^{∼3}` and `χ'_h` the indicator of the plaquettes of `X` which are not in `Y_h`,
`W^loc_X(c₀, U₀)` is the sum of

* `-A_{Y_h}(g''(·)⁻², c₀) + g_n⁻²A_{Y_h}(1, U₀)`;
* `-A_X(g''(·)⁻²χ'_hχ_in, c₀) - A_X(g_n⁻²(1 - χ_in), c₀) + g_n⁻²A_X(χ'_h, U₀)`. -/
theorem localWilsonPartInner_eq (hX : ℓ.IsSmallOld P X) (g : ℕ → ℝ) (φ : ℕ → Site C.size → ℝ)
    (c₀ U₀ : Config N C.size) :
    ℓ.localWilsonPartInner X g φ c₀ U₀ =
      -plaquetteActionOn (ℓ.oldNbhd X (P.oldOrder n) 3) (fun p ↦ invCouplingSq g φ n p.1) c₀ +
        ((g n ^ 2)⁻¹ : ℝ) * plaquetteActionOn (ℓ.oldNbhd X (P.oldOrder n) 3) 1 U₀ +
      (-plaquetteActionOn ((C.pi n ℓ.ord_le).unionSites X)
          (ℓ.farWeight P X (invCouplingSq g φ n) * ℓ.wilsonInnerWeight X) c₀ -
        plaquetteActionOn ((C.pi n ℓ.ord_le).unionSites X)
          (fun p ↦ (g n ^ 2)⁻¹ * (1 - ℓ.wilsonInnerWeight X p)) c₀ +
        ((g n ^ 2)⁻¹ : ℝ) *
          plaquetteActionOn ((C.pi n ℓ.ord_le).unionSites X) (ℓ.farWeight P X 1) U₀) := by
  have hY : ℓ.oldNbhd X (P.oldOrder n) 3 ⊆ (C.pi n ℓ.ord_le).unionSites X :=
    hX.oldNbhd_subset_unionSites le_rfl hX.oldOrder_lt (by norm_num)
  have h₁ : plaquetteActionOn (ℓ.oldNbhd X (P.oldOrder n) 3) (fun p ↦ (g n ^ 2)⁻¹ +
      (invCouplingSq g φ n p.1 - (g n ^ 2)⁻¹) * ℓ.wilsonInnerWeight X p) c₀ =
      plaquetteActionOn (ℓ.oldNbhd X (P.oldOrder n) 3) (fun p ↦ invCouplingSq g φ n p.1) c₀ := by
    refine sum_congr rfl fun p hp ↦ ?_
    beta_reduce
    rw [hX.wilsonInnerWeight_eq_one_of_mem_plaquettesIn hp, mul_one, add_sub_cancel]
  have h₂ : (fun p ↦ if p ∈ plaquettesIn (ℓ.oldNbhd X (P.oldOrder n) 3) then 0 else
      (g n ^ 2)⁻¹ + (invCouplingSq g φ n p.1 - (g n ^ 2)⁻¹) * ℓ.wilsonInnerWeight X p) =
      ℓ.farWeight P X (invCouplingSq g φ n) * ℓ.wilsonInnerWeight X +
        fun p ↦ (g n ^ 2)⁻¹ * (1 - ℓ.wilsonInnerWeight X p) := by
    funext p
    simp only [Label.farWeight, Pi.add_apply, Pi.mul_apply]
    split_ifs with h
    · rw [hX.wilsonInnerWeight_eq_one_of_mem_plaquettesIn h]
      ring
    · ring
  have h₃ : (fun p ↦ if p ∈ plaquettesIn (ℓ.oldNbhd X (P.oldOrder n) 3) then 0 else
      (1 : Site C.size × Fin 4 × Fin 4 → ℝ) p) = ℓ.farWeight P X 1 := rfl
  rw [localWilsonPartInner, plaquetteActionOn_eq_add_of_subset hY, h₁, h₂,
    plaquetteActionOn_add_weight, plaquetteActionOn_eq_add_of_subset hY 1, h₃]
  ring

variable [CompactSpace G.carrier] {hG : G.LieInput}

/-- **The change of the local Wilson part by the terms of the proof** (Core,
`prop:wilson-local-complex`).  Let `c(𝔠, x)` be the configuration `c^{(0)}_X[e^{i𝔠}V; x]` and `U(𝔠)`
that of the box.  With `g = g_n`, `γ = g''(·)⁻²`, `e = γ - g⁻²`, `χ'_h` the indicator of the
plaquettes of `X` not in `Y_h = W_h^{∼3}`, and `Φ(w; 𝔠, x) = A_X(w, c(𝔠, x))`, the change of
`W^loc_X` from `(0, x)` to `(𝔠, x)` is at most the sum of

* Step A: the changes of `A_{Y_h}(γ, c(·, x))` and of `g⁻²A_{Y_h}(1, U)`;
* (B2): the change of the part of `Φ(γχ'_hχ_in; ·, x)` of order at least two in `x`;
* (B1): its parts of the first order at `𝔠` and at `0`;
* (B0): `g⁻²(Φ(χ'_h; ·, 0) - A_X(χ'_h, U))` at `𝔠` and at `0`, and the change of
  `Φ(eχ'_hχ_in; ·, 0)`;
* the outer collar: `Φ(g⁻²(1 - χ_in); ·, x) - Φ(g⁻²(1 - χ_in); ·, 0)` at `𝔠` and at `0`. -/
theorem norm_localWilsonPartInner_sub_le (hX : ℓ.IsSmallOld P X) (hL : 28 ≤ C.L)
    (𝔫 : StageNumbers C G) (Z : ℓ.RealCentre P X 𝔫.cubeTest.hG) (V : GField G (C.cellNum n))
    (V₀ : Config N (C.cellNum n) → ComplexData N C.toScales) (F : ComplexData N C.toScales)
    (g : ℕ → ℝ) (φ : ℕ → Site C.size → ℝ) (U : ℓ.OuterCoordinates P X hG → Config N C.size)
    (𝔠 : ℓ.OuterCoordinates P X hG) (x : hX.OrderCoordinates hL hG) :
    ‖ℓ.localWilsonPartInner X g φ (hX.labelConfigFamily hL 𝔫 Z V V₀ F 0 (𝔠, x)) (U 𝔠) -
        ℓ.localWilsonPartInner X g φ (hX.labelConfigFamily hL 𝔫 Z V V₀ F 0 (0, x)) (U 0)‖ ≤
      ‖plaquetteActionOn (ℓ.oldNbhd X (P.oldOrder n) 3) (fun p ↦ invCouplingSq g φ n p.1)
            (hX.labelConfigFamily hL 𝔫 Z V V₀ F 0 (𝔠, x)) -
          plaquetteActionOn (ℓ.oldNbhd X (P.oldOrder n) 3) (fun p ↦ invCouplingSq g φ n p.1)
            (hX.labelConfigFamily hL 𝔫 Z V V₀ F 0 (0, x))‖ +
        (g n ^ 2)⁻¹ * ‖plaquetteActionOn (ℓ.oldNbhd X (P.oldOrder n) 3) 1 (U 𝔠) -
          plaquetteActionOn (ℓ.oldNbhd X (P.oldOrder n) 3) 1 (U 0)‖ +
      ‖quadraticTail (hX.lumpedAction (hG := hG) hL 𝔫 Z V V₀ F
            (ℓ.farWeight P X (invCouplingSq g φ n) * ℓ.wilsonInnerWeight X)) 𝔠 x -
          quadraticTail (hX.lumpedAction (hG := hG) hL 𝔫 Z V V₀ F
            (ℓ.farWeight P X (invCouplingSq g φ n) * ℓ.wilsonInnerWeight X)) 0 x‖ +
      (‖fderiv ℂ (fun y ↦ hX.lumpedAction (hG := hG) hL 𝔫 Z V V₀ F
            (ℓ.farWeight P X (invCouplingSq g φ n) * ℓ.wilsonInnerWeight X) (𝔠, y)) 0 x‖ +
        ‖fderiv ℂ (fun y ↦ hX.lumpedAction (hG := hG) hL 𝔫 Z V V₀ F
            (ℓ.farWeight P X (invCouplingSq g φ n) * ℓ.wilsonInnerWeight X) (0, y)) 0 x‖) +
      ((g n ^ 2)⁻¹ * (‖hX.lumpedAction (hG := hG) hL 𝔫 Z V V₀ F (ℓ.farWeight P X 1) (𝔠, 0) -
            plaquetteActionOn ((C.pi n ℓ.ord_le).unionSites X) (ℓ.farWeight P X 1) (U 𝔠)‖ +
          ‖hX.lumpedAction (hG := hG) hL 𝔫 Z V V₀ F (ℓ.farWeight P X 1) (0, 0) -
            plaquetteActionOn ((C.pi n ℓ.ord_le).unionSites X) (ℓ.farWeight P X 1) (U 0)‖) +
        ‖hX.lumpedAction (hG := hG) hL 𝔫 Z V V₀ F
              (ℓ.farWeight P X (fun z ↦ invCouplingSq g φ n z - (g n ^ 2)⁻¹) *
                ℓ.wilsonInnerWeight X) (𝔠, 0) -
            hX.lumpedAction (hG := hG) hL 𝔫 Z V V₀ F
              (ℓ.farWeight P X (fun z ↦ invCouplingSq g φ n z - (g n ^ 2)⁻¹) *
                ℓ.wilsonInnerWeight X) (0, 0)‖) +
      (‖hX.lumpedAction (hG := hG) hL 𝔫 Z V V₀ F
            (fun p ↦ (g n ^ 2)⁻¹ * (1 - ℓ.wilsonInnerWeight X p)) (𝔠, x) -
          hX.lumpedAction (hG := hG) hL 𝔫 Z V V₀ F
            (fun p ↦ (g n ^ 2)⁻¹ * (1 - ℓ.wilsonInnerWeight X p)) (𝔠, 0)‖ +
        ‖hX.lumpedAction (hG := hG) hL 𝔫 Z V V₀ F
            (fun p ↦ (g n ^ 2)⁻¹ * (1 - ℓ.wilsonInnerWeight X p)) (0, x) -
          hX.lumpedAction (hG := hG) hL 𝔫 Z V V₀ F
            (fun p ↦ (g n ^ 2)⁻¹ * (1 - ℓ.wilsonInnerWeight X p)) (0, 0)‖) := by
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : (Site C.size × Fin 4 × Fin 4 → ℝ) →
      ℓ.OuterCoordinates P X hG × hX.OrderCoordinates hL hG → ℂ,
    Φ = fun w ↦ hX.lumpedAction hL 𝔫 Z V V₀ F w := ⟨_, rfl⟩
  have hact (w) (p) : plaquetteActionOn ((C.pi n ℓ.ord_le).unionSites X) w
      (hX.labelConfigFamily hL 𝔫 Z V V₀ F 0 p) = Φ w p := by rw [hΦ]; rfl
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = invCouplingSq g φ n := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = (g n ^ 2)⁻¹ := ⟨_, rfl⟩
  have hc₀ : 0 ≤ c := hc ▸ by positivity
  -- at vanishing fields the weights `γχ'_hχ_in` and `g⁻²(1 - χ_in)` add up to `g⁻²χ'_h + eχ'_hχ_in`
  have hzero (q) : Φ (ℓ.farWeight P X γ * ℓ.wilsonInnerWeight X) q +
      Φ (fun p ↦ c * (1 - ℓ.wilsonInnerWeight X p)) q = c * Φ (ℓ.farWeight P X 1) q +
        Φ (ℓ.farWeight P X (fun z ↦ γ z - c) * ℓ.wilsonInnerWeight X) q := by
    rw [hΦ]
    simp only [lumpedAction]
    rw [← plaquetteActionOn_smul_weight, ← plaquetteActionOn_add_weight,
      ← plaquetteActionOn_add_weight]
    congr 1
    funext p
    simp only [Label.farWeight, Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul,
      Pi.one_apply]
    split_ifs with h
    · rw [hX.wilsonInnerWeight_eq_one_of_mem_plaquettesIn h]
      ring
    · ring
  rw [hX.localWilsonPartInner_eq, hX.localWilsonPartInner_eq]
  simp only [hact, ← hγ, ← hc]
  rw [show hX.lumpedAction (hG := hG) hL 𝔫 Z V V₀ F = Φ from hΦ.symm]
  have h𝔠 := hzero (𝔠, 0)
  have h₀ := hzero (0, 0)
  refine le_of_eq_of_le (congrArg norm (?_ : _ =
    -(plaquetteActionOn (ℓ.oldNbhd X (P.oldOrder n) 3) (fun p ↦ γ p.1)
          (hX.labelConfigFamily hL 𝔫 Z V V₀ F 0 (𝔠, x)) -
        plaquetteActionOn (ℓ.oldNbhd X (P.oldOrder n) 3) (fun p ↦ γ p.1)
          (hX.labelConfigFamily hL 𝔫 Z V V₀ F 0 (0, x))) +
      c * (plaquetteActionOn (ℓ.oldNbhd X (P.oldOrder n) 3) 1 (U 𝔠) -
        plaquetteActionOn (ℓ.oldNbhd X (P.oldOrder n) 3) 1 (U 0)) -
      (quadraticTail (Φ (ℓ.farWeight P X γ * ℓ.wilsonInnerWeight X)) 𝔠 x -
        quadraticTail (Φ (ℓ.farWeight P X γ * ℓ.wilsonInnerWeight X)) 0 x) -
      (fderiv ℂ (fun y ↦ Φ (ℓ.farWeight P X γ * ℓ.wilsonInnerWeight X) (𝔠, y)) 0 x -
        fderiv ℂ (fun y ↦ Φ (ℓ.farWeight P X γ * ℓ.wilsonInnerWeight X) (0, y)) 0 x) -
      (c * ((Φ (ℓ.farWeight P X 1) (𝔠, 0) - plaquetteActionOn ((C.pi n ℓ.ord_le).unionSites X)
            (ℓ.farWeight P X 1) (U 𝔠)) -
          (Φ (ℓ.farWeight P X 1) (0, 0) - plaquetteActionOn ((C.pi n ℓ.ord_le).unionSites X)
            (ℓ.farWeight P X 1) (U 0))) +
        (Φ (ℓ.farWeight P X (fun z ↦ γ z - c) * ℓ.wilsonInnerWeight X) (𝔠, 0) -
          Φ (ℓ.farWeight P X (fun z ↦ γ z - c) * ℓ.wilsonInnerWeight X) (0, 0))) -
      ((Φ (fun p ↦ c * (1 - ℓ.wilsonInnerWeight X p)) (𝔠, x) -
          Φ (fun p ↦ c * (1 - ℓ.wilsonInnerWeight X p)) (𝔠, 0)) -
        (Φ (fun p ↦ c * (1 - ℓ.wilsonInnerWeight X p)) (0, x) -
          Φ (fun p ↦ c * (1 - ℓ.wilsonInnerWeight X p)) (0, 0))))) ?_
  · simp only [quadraticTail]
    linear_combination -h𝔠 + h₀
  · have hcn (z : ℂ) : ‖(c : ℂ) * z‖ = c * ‖z‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc₀]
    refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add
      ((norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add (norm_neg _).le (hcn _).le)) le_rfl))
        (norm_sub_le _ _))) ((norm_add_le _ _).trans (add_le_add ?_ le_rfl))))
      (norm_sub_le _ _))
    rw [hcn]
    exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) hc₀

end Parts

section Box

variable {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} {hX : ℓ.IsSmallOld P X}
  {hL : 28 ≤ C.L} {hG : G.LieInput}

omit [NeZero N] in
/-- **A field of the box is the sum of its parts on the bonds with a property and without it**, and
both are at most as large in the sup norm. -/
theorem BoxCoordinates.exists_add_eq_of_pred (B' : hX.BoxCoordinates hL hG)
    (q : ∀ i, Fin 4 × Site (C.cellNum i) → Prop) :
    ∃ B₁ B₂ : hX.BoxCoordinates hL hG, B₁ + B₂ = B' ∧ ‖B₁‖ ≤ ‖B'‖ ∧ ‖B₂‖ ≤ ‖B'‖ ∧
      (∀ i, i ≤ C.k → ∀ b, B₁.toField i b ≠ 0 → q i b) ∧
      ∀ i, i ≤ C.k → ∀ b, B₂.toField i b ≠ 0 → ¬q i b := by
  classical
  have key (q : ∀ i, Fin 4 × Site (C.cellNum i) → Prop) : ∃ B₁ : hX.BoxCoordinates hL hG,
      (∀ i b, B₁ i b = if q i b then B' i b else 0) ∧ ‖B₁‖ ≤ ‖B'‖ ∧
        ∀ i, i ≤ C.k → ∀ b, B₁.toField i b ≠ 0 → q i b := by
    refine ⟨fun i b ↦ if q i b then B' i b else 0, fun _ _ ↦ rfl, ?_, fun i hi b h ↦ ?_⟩
    · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i ↦
        (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun b ↦ ?_
      split_ifs
      · exact (norm_le_pi_norm (B' i) b).trans (norm_le_pi_norm B' i)
      · rw [norm_zero]
        exact norm_nonneg _
    · by_contra hq
      refine h ?_
      rw [BoxCoordinates.toField, dite_eq_left hi]
      by_cases hb : b ∈ hX.boxBonds hL i hi
      · rw [extendLieC_apply_of_mem _ hb]
        rw [ite_eq_right hq]
        rfl
      · exact extendLieC_apply_of_notMem _ hb
  obtain ⟨B₁, h₁, hn₁, hs₁⟩ := key q
  obtain ⟨B₂, h₂, hn₂, hs₂⟩ := key fun i b ↦ ¬q i b
  refine ⟨B₁, B₂, ?_, hn₁, hn₂, hs₁, hs₂⟩
  funext i b
  rw [Pi.add_apply, Pi.add_apply, h₁, h₂]
  by_cases h : q i b <;> simp [h]

omit [NeZero N] in
/-- **The splitting `B' = B'_1 + B'_2` of the field of the box** (Core,
`prop:wilson-local-complex`, Step B, (B1)): `B'_1` vanishes at the bonds of `𝐁_0` at a distance of
more than `½σ` from `W_h^{∼2}`, `σ` the side of the cubes of `𝗋_{h+1}`, `B'_2` at those within less
than `½σ`, and both are at most `‖B'‖_∞`.

The bonds of `B'_1` and the plaquettes near them need no test of `F`: the first order of the action
in `B'_1` is estimated on the plaquettes which are not in `W_h^{∼3}`
(`HasSupportMovedMinimiser.exists_norm_fderiv_lumpedAction_weight_le`, the first part), and the
size of the plaquettes enters in the directions `B'_2` only. -/
theorem BoxCoordinates.exists_add_eq (B' : hX.BoxCoordinates hL hG) :
    ∃ B₁ B₂ : hX.BoxCoordinates hL hG, B₁ + B₂ = B' ∧ ‖B₁‖ ≤ ‖B'‖ ∧ ‖B₂‖ ≤ ‖B'‖ ∧
      (∀ i (hi : i ≤ C.k), ∀ b ∈ hX.boxBonds hL i hi, B₁.toField i b ≠ 0 →
        ∃ x ∈ ℓ.oldNbhd X (P.oldOrder n) 2, 2 * dinf x ((C.cells i hi).centre b.2) ≤
          C.M * C.R (P.oldOrder n + 1) * C.L ^ (P.oldOrder n + 1)) ∧
      ∀ i (hi : i ≤ C.k), ∀ b ∈ hX.boxBonds hL i hi, B₂.toField i b ≠ 0 →
        ∀ x ∈ ℓ.oldNbhd X (P.oldOrder n) 2, C.M * C.R (P.oldOrder n + 1) *
          C.L ^ (P.oldOrder n + 1) ≤ 2 * dinf x ((C.cells i hi).centre b.2) := by
  obtain ⟨B₁, B₂, h, hn₁, hn₂, h₁, h₂⟩ := B'.exists_add_eq_of_pred fun i b ↦
    ∃ hi : i ≤ C.k, ∃ x ∈ ℓ.oldNbhd X (P.oldOrder n) 2, 2 * dinf x ((C.cells i hi).centre b.2) ≤
      C.M * C.R (P.oldOrder n + 1) * C.L ^ (P.oldOrder n + 1)
  exact ⟨B₁, B₂, h, hn₁, hn₂, fun i hi b _ hb ↦ (h₁ i hi b hb).2,
    fun i hi b _ hb x hx ↦ (not_le.1 fun hle ↦ h₂ i hi b hb ⟨hi, x, hx, hle⟩).le⟩

end Box

end Label.IsSmallOld

end CoreLean.WilsonLoop
