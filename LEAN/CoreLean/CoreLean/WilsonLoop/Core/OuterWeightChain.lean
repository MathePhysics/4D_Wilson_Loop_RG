module

public import CoreLean.WilsonLoop.Core.ChainPointwise
public import CoreLean.WilsonLoop.Core.StepWeightRegular

/-!
# The weights of the outer variables of a component at a gauge field

Core (`BALABAN_CORE.tex`), `def:left-behind`(K5) and the proof of `prop:lumped-real`: the weights `-½ ∑_j ⟨A'_j, 𝔨_{Z_{j+1} ∩ X}(V) A'_j⟩` of the outer variables of a small and old component `X`, over the steps between the orders `h` and `n`,
with the kernels at a gauge field `V` in the place of the backgrounds of the steps. In the lumped term `V` is the third configuration of the body. The kernels are those of the steps by which the term is formed, so the sum is defined along these steps.

* `StepFrame.StepTermData.outerFormAt`: the form of one step.
* `StepFrame.OuterWeightChain`: the sum of the forms along the steps and operations.
* `StepFrame.StepTermData.exp_outerFormAt_le`: the weight of one step.
* `StepFrame.UntreatedChain.exists_outerWeightChain`: the sum exists for a component which the operations do not treat.
* `StepFrame.OuterWeightChain.exp_le_outerGauss`: if every form is at least `½γ₀ ∑_b |A'_j(b)|²`, the exponential is at most a Gaussian weight of the outer variables.
-/

@[expose] public section

open Finset

open scoped Classical ENNReal

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Cubes CubeGrid Label CoreTerm DensityTerm.ComponentForm

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem}

namespace StepFrame

variable {Φ : StepFrame C G} {K : StepConsts G}

/-- The form `⟨A'_j, 𝔨_Y(V) A'_j⟩` of a component `Y` of the new term of a step at the gauge field `V` and at the outer variable of the field `y` (Core, `def:component-weight`(v), `def:left-behind`(K5)). -/
def StepTermData.outerFormAt {j : ℕ} {t : FormedTerm C G j} {hk : j < C.k} {Dc : DensityCouplings N C} {p : t.1.label.StepTermIndex hk} (d : Φ.StepTermData hk K Dc t p)
    (Y : Finset (C.pi (j + 1) (stepLabel d.T p.region p.R p.newΛ).ord_le).Idx) (V : GField G C.size) (y : t.1.stepTermField Φ.c t.2 d.T p.region p.R p.newΛ) : ℝ :=
  haveI := d.isWide
  compWeightFormAt d.A₀ d.γr_nonneg d.innerSet_subset d.m Y V (stepTermAout y)

/-- **The sum `∑_j ⟨A'_j, 𝔨_{Z_{j+1} ∩ X}(V) A'_j⟩` along the steps** (Core, `def:left-behind`(K5)): `q V y` is the sum over the steps by which `t` is formed from `t₀`, at the gauge field `V` and the outer variables of the field `y` of `t`, for the component `X` of a
later label `ℓ`. The operations between do not meet `X`. -/
inductive OuterWeightChain (Φ : StepFrame C G) (hL : 28 ≤ C.L) (K : StepConsts G) {n : ℕ} (ℓ : Label C n) (X : Finset (C.pi n ℓ.ord_le).Idx) {h : ℕ} (t₀ : FormedTerm C G h) :
    ∀ {j : ℕ} (t : FormedTerm C G j), (GField G C.size → t.1.Field → ℝ) → Prop
  | refl : OuterWeightChain Φ hL K ℓ X t₀ t₀ fun _ _ ↦ 0
  | step {j : ℕ} {t : FormedTerm C G j} {q : GField G C.size → t.1.Field → ℝ} (hk : j < C.k) {Dc : DensityCouplings N C} {p : t.1.label.StepTermIndex hk} (d : Φ.StepTermData hk K Dc t p) (a : ℝ) (Y : (d.formed a).1.label.largeComponents)
      (hY : (C.pi (j + 1) (d.formed a).1.label.ord_le).unionSites Y.1 = ℓ.Z (j + 1) ∩ (C.pi n ℓ.ord_le).unionSites X) (hc : OuterWeightChain Φ hL K ℓ X t₀ t q) :
      OuterWeightChain Φ hL K ℓ X t₀ (d.formed a) fun V (y : t.1.stepTermField Φ.c t.2 d.T p.region p.R p.newΛ) ↦ q V (oldPoint t.2 p.region (stepTermFibre y) (stepTermVout y)) + d.outerFormAt Y.1 V y
  | operation {j : ℕ} {t : FormedTerm C G j} {q : GField G C.size → t.1.Field → ℝ} {P : ROperationParams} (D : t.2.ROperationData P) {r : Finset (C.pi j t.1.label.ord_le).Idx → SignedPerm (Fin 4)} {ρ : t.1.label.RChoice}
      {w : t.2.RWeights P ρ} {F : t.2.RSpace P hL ρ → ℂ} (hF : Measurable F) {𝒜 : TermAction N C (ROperationData.RPending t.2 P ρ)} {Q : Set (t.2.RSpace P hL ρ)} (hQ : MeasurableSet Q)
      (hS : Disjoint ((C.pi n ℓ.ord_le).unionSites X) ρ.region) (hc : OuterWeightChain Φ hL K ℓ X t₀ t q) :
      OuterWeightChain Φ hL K ℓ X t₀ ⟨D.rNewTerm hL r Φ.c w F hF 𝒜 Q hQ, D.rNewForm hL r Φ.c w F hF 𝒜 Q hQ⟩ fun V (y : t.2.RSpace P hL ρ) ↦ q V (D.basePoint y)

variable {hL : 28 ≤ C.L} {h : ℕ} {t₀ : FormedTerm C G h} {j : ℕ} {t : FormedTerm C G j}

/-- **The sum of the forms exists** for a component on which the operations between the orders `h` and `n` do not act. -/
theorem UntreatedChain.exists_outerWeightChain {S : Finset (Site C.size)} {b : t.1.Field → t₀.1.Field} (hc : Φ.UntreatedChain hL K S t₀ t b) {n : ℕ} {ℓ : Label C n} {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P X)
    (hSX : S = (C.pi n ℓ.ord_le).unionSites X) (hh : P.oldOrder n ≤ h) (hjn : j ≤ n) (hext : ℓ.ExtendsIn t.1.label ((C.pi n ℓ.ord_le).unionSites X)) (Y : t.1.label.largeComponents)
    (hY : (C.pi j t.1.label.ord_le).unionSites Y.1 = ℓ.Z j ∩ (C.pi n ℓ.ord_le).unionSites X) : ∃ q, Φ.OuterWeightChain hL K ℓ X t₀ t q := by
  subst hSX
  induction hc with
  | refl => exact ⟨_, .refl⟩
  | @step j t b hk Dc p d a ht hc ih =>
    have hjn' : j < n := hjn
    obtain ⟨Z, hZ, -, -, -, -⟩ := hX.exists_oldIn (T := d.T) d.isRegionStep.newΛ_eq (hh.trans hc.le) hjn' hext Y hY
    obtain ⟨q, hq⟩ := ih hjn'.le (Label.ExtendsIn.of_step (hLR := d.T.hLR) hext) Z.1 hZ
    exact ⟨_, .step hk d a Y hY hq⟩
  | @operation j t b Dc P' s D r ρ w F hF 𝒜 S' hS' ht hrel hρ hS h8 hw hkept hc ih =>
    have hYm : Y.1 ∈ t.1.label.largeComponents := ((Label.mem_largeComponents_rLabel (ρ := ρ) (hLR := C.lt_L_mul_R_of_le_L hL j)).1 Y.2).1
    obtain ⟨q, hq⟩ := ih hjn (Label.ExtendsIn.of_rLabel (hLR := C.lt_L_mul_R_of_le_L hL j) hext hS) ⟨Y.1, hYm⟩ hY
    exact ⟨_, .operation D hF hS' hS hq⟩

theorem OuterWeightChain.le {n : ℕ} {ℓ : Label C n} {X : Finset (C.pi n ℓ.ord_le).Idx} {q : GField G C.size → t.1.Field → ℝ} (hc : Φ.OuterWeightChain hL K ℓ X t₀ t q) : h ≤ j := by
  induction hc with
  | refl => exact le_rfl
  | step _ _ _ _ _ _ ih => exact ih.trans (Nat.le_succ _)
  | operation _ _ _ _ _ ih => exact ih

/-- **The weight of one step at a gauge field**: if its form is at least `½γ₀ ∑_b |A'_j(b)|²`, the weight is at most `exp(-(γ/8) ∑_b tr A'_j(b)²)` for every `0 ≤ γ ≤ 2γ₀`, the sum over the bonds `𝖡^out_X` of the step for the component `X` of a later label. -/
theorem StepTermData.exp_outerFormAt_le {hk : j < C.k} {Dc : DensityCouplings N C} {p : t.1.label.StepTermIndex hk} (d : Φ.StepTermData hk K Dc t p) (a : ℝ) {n : ℕ} {ℓ : Label C n} {X : Finset (C.pi n ℓ.ord_le).Idx} (hjn : j < n)
    (Y : (d.formed a).1.label.largeComponents) (hY : (C.pi (j + 1) (d.formed a).1.label.ord_le).unionSites Y.1 = ℓ.Z (j + 1) ∩ (C.pi n ℓ.ord_le).unionSites X) {γ γ₀ : ℝ} (hγ : 0 ≤ γ) (hγγ : γ ≤ 2 * γ₀) {V : GField G C.size}
    (y : t.1.stepTermField Φ.c t.2 d.T p.region p.R p.newΛ) (hV : 1 / 2 * γ₀ * outerMass d.T p.region p.R p.newΛ Y.1 (stepTermAout y) ≤ d.outerFormAt Y.1 V y) :
    ENNReal.ofReal (Real.exp (-(1 / 2) * d.outerFormAt Y.1 V y)) ≤ ENNReal.ofReal (Real.exp (-(γ / 8) * ℓ.outerSquareSum X j hjn ((d.formed a).1.fluct y))) := by
  have := d.isWide
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  have h3 : outerMass d.T p.region p.R p.newΛ Y.1 (stepTermAout y) = ∑ u : OuterIn d.T p.region p.R p.newΛ Y.1, ‖stepTermAout y u.1‖ ^ 2 :=
    Finset.sum_subtype (p := fun u ↦ stepComp d.T p.region p.R p.newΛ (.inr (.inr u)) = Y.1) _ (fun u ↦ by simp) _
  have h4 : 0 ≤ outerMass d.T p.region p.R p.newΛ Y.1 (stepTermAout y) := sum_nonneg fun _ _ ↦ sq_nonneg _
  have h5 := (outerSquareSum_le (T := d.T) (R := p.R) d.isRegionStep.newΛ_eq hjn Y hY y).trans_eq h3.symm
  have h6 := mul_le_mul_of_nonneg_left h5 (by linarith only [hγ] : 0 ≤ γ / 8)
  have h7 := mul_le_mul_of_nonneg_right (by linarith only [hγγ] : γ / 8 ≤ 1 / 4 * γ₀) h4
  have h8 : γ / 8 * ℓ.outerSquareSum X j hjn ((d.formed a).1.fluct y) ≤ 1 / 4 * γ₀ * outerMass d.T p.region p.R p.newΛ Y.1 (stepTermAout y) := h6.trans h7
  linarith only [hV, h8]

/-- **The weights of the outer variables at a gauge field are at most a Gaussian weight** (Core, the proof of `prop:lumped-real`, the kernels (K5)): if the form of every step is at least `½γ₀ ∑_b |A'_j(b)|²` at `V`, then `e^{-½ ∑_j ⟨A'_j, 𝔨(V) A'_j⟩}` is at most
`exp(-(γ/8) ∑_j ∑_b tr A'_j(b)²)` for every `0 ≤ γ ≤ 2γ₀`. -/
theorem OuterWeightChain.exp_le_outerGauss {n : ℕ} {ℓ : Label C n} {X : Finset (C.pi n ℓ.ord_le).Idx} {q : GField G C.size → t.1.Field → ℝ} (hc : Φ.OuterWeightChain hL K ℓ X t₀ t q) (hjn : j ≤ n)
    (hext : ℓ.ExtendsIn t.1.label ((C.pi n ℓ.ord_le).unionSites X)) {γ γ₀ : ℝ} (hγ : 0 ≤ γ) (hγγ : γ ≤ 2 * γ₀) {V : GField G C.size}
    (hV : ∀ {i : ℕ} {u : FormedTerm C G i} {hk : i < C.k} {Dc : DensityCouplings N C} {p : u.1.label.StepTermIndex hk} (d : Φ.StepTermData hk K Dc u p) (Y : (stepLabel d.T p.region p.R p.newΛ).largeComponents), h ≤ i → i < j →
      ℓ.ExtendsIn (stepLabel d.T p.region p.R p.newΛ) ((C.pi n ℓ.ord_le).unionSites X) → (C.pi (i + 1) (stepLabel d.T p.region p.R p.newΛ).ord_le).unionSites Y.1 = ℓ.Z (i + 1) ∩ (C.pi n ℓ.ord_le).unionSites X →
      ∀ y, 1 / 2 * γ₀ * outerMass d.T p.region p.R p.newΛ Y.1 (stepTermAout y) ≤ d.outerFormAt Y.1 V y) (y : t.1.Field) :
    ENNReal.ofReal (Real.exp (-(1 / 2) * q V y)) ≤ ℓ.outerGauss X γ h j (t.1.fluct y) := by
  induction hc with
  | refl => rw [Label.outerGauss_self, mul_zero, Real.exp_zero, ENNReal.ofReal_one]
  | @step j t q hk Dc p d a Y hY hc ih =>
    have hjn' : j < n := hjn
    revert y
    intro (y : t.1.stepTermField Φ.c t.2 d.T p.region p.R p.newΛ)
    have h1 := ih hjn'.le (Label.ExtendsIn.of_step (hLR := d.T.hLR) hext) (fun d' Y' hhi hij ↦ hV d' Y' hhi (hij.trans j.lt_succ_self)) (oldPoint t.2 p.region (stepTermFibre y) (stepTermVout y))
    rw [UntreatedChain.outerGauss_oldPoint d a y] at h1
    rw [Label.outerGauss_succ hc.le hjn', mul_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
    exact mul_le_mul' h1 (d.exp_outerFormAt_le a hjn' Y hY hγ hγγ y (hV d Y hc.le j.lt_succ_self hext hY y))
  | @operation j t q P D r ρ w F hF 𝒜 Q hQ hS hc ih =>
    refine (ih hjn (Label.ExtendsIn.of_rLabel (hLR := C.lt_L_mul_R_of_le_L hL j) hext hS) hV (D.basePoint y)).trans (le_of_eq ?_)
    exact Label.outerGauss_congr fun m hm ↦ (congrFun (D.fluct_rNewTerm hL r Φ.c w F hF 𝒜 Q hQ y) (m + 1)).symm

end StepFrame

end CoreLean.WilsonLoop

end
