module

public import CoreLean.WilsonLoop.Core.LieCForm
public import CoreLean.WilsonLoop.Core.LocalisationLocality
public import CoreLean.WilsonLoop.Core.ParameterCoefficientSchwarz
public import CoreLean.WilsonLoop.Proof.StepLoops

/-!
# Tensors of a group in the localisation expansion — [WL] §4

## Main statements

* `IsStepLoops.arcLength_le` counts the fine bonds in the components, in step units.
* `LocalisationField.hasTensorBound` bounds the coefficient of the ordered products of
  transports of a group without members. `HasTensorBound.norm_le_mul_div` gains the
  factor `|B'|_Y / ε_H` of [WL] `lem:tensor-size`.

## Implementation notes

A group without members has a single component. Its field variable is the restriction to
the bonds of that component, extended by zero by `lieCForm`. The ordered products may be
any multilinear contraction of the bond transports, including the projective tensor product
followed by multiplication along the pieces. The coefficient is `ParamExp.coeff`, as in
`ParamExp.groupTensor`. We keep the bound before Schwarz for [WL] `lem:tensor-parity`.

## References

[WL] `sec:localisation-expansion`, `lem:word-expansion`, `lem:tensor-size`, `eq:epsilon-h`.
-/

@[expose] public section

noncomputable section

open Finset Metric
open scoped Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop

open ParamExp

/-- **Length of the arc set** in [WL] `lem:tensor-size`. More generally, count any set of
places whose bonds meet the cubes `σ`, including just the transports in `lem:tensor-members`.
The convention of `lem:word-expansion` uses `CubeGrid.cubeOf_posCoord_mem_bondCubes`. -/
theorem IsStepLoops.arcLength_le {n m s M a : ℕ} [NeZero m] {κ : Type*}
    [Finite κ] [Nonempty κ] {γ : κ → List (Bond n)}
    {h : s * m = n} {ℓ : κ → Loop m} {Λ : ℝ} (hγ : IsStepLoops γ s m h ℓ Λ a)
    {g : CubeGrid n} (hg : g.side = M * s) (hM : 1 ≤ M) (hMa : M + 2 ≤ a)
    {σ : Finset g.Idx} {I : Finset (Σ c, Fin (γ c).length)}
    (hI : ∀ p ∈ I, ∃ Δ ∈ σ, Δ ∈ g.bondCubes ((γ p.1).get p.2)) :
    (#I : ℝ) / s ≤ 4 * Λ * M * #σ := by
  classical
  let := Fintype.ofFinite κ
  have hs : 0 < s := Nat.pos_of_ne_zero fun he ↦ by
    have := g.odd_side
    simp [hg, he] at this
  have hsub : placeTraversals γ s I ⊆ σ.biUnion (traversalsMeeting g γ s) := by
    intro t ht
    obtain ⟨p, hp, rfl⟩ := mem_image.1 ht
    obtain ⟨Δ, hΔ, hb⟩ := hI p hp
    exact mem_biUnion.2 ⟨Δ, hΔ, mem_image_of_mem _ (mem_filter.2 ⟨mem_univ _, hb⟩)⟩
  calc
    (#I : ℝ) / s ≤ #(placeTraversals γ s I) := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < s), mul_comm]
      exact_mod_cast card_le_mul_card_placeTraversals hs I
    _ ≤ #(σ.biUnion (traversalsMeeting g γ s)) := by exact_mod_cast card_le_card hsub
    _ ≤ ∑ Δ ∈ σ, (#(traversalsMeeting g γ s Δ) : ℝ) := by exact_mod_cast card_biUnion_le
    _ ≤ ∑ _Δ ∈ σ, 4 * Λ * M := sum_le_sum fun Δ _ ↦ hγ.card_traversalsMeeting_le g hg hM hMa Δ
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_comm]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- The estimates before applying Schwarz in [WL] `lem:tensor-size` and `lem:tensor-parity`.
Here `S` is the full weight `S_Y`, including the background and the decay. -/
structure HasTensorBound (Y : X → E) (ε S : ℝ) : Prop where
  radius_pos : 0 < ε
  differentiableOn : DifferentiableOn ℂ Y (ball 0 ε)
  zero : Y 0 = 0
  norm_le : ∀ x, ‖x‖ ≤ ε → ‖Y x‖ ≤ S

theorem HasTensorBound.nonneg {Y : X → E} {ε S : ℝ} (h : HasTensorBound Y ε S) : 0 ≤ S :=
  (norm_nonneg _).trans (h.norm_le 0 (by simpa using h.radius_pos.le))

/-- **[WL] `lem:tensor-size`** for the single component of a group without members,
including the zero field and the sphere of radius `ε_H`. -/
theorem HasTensorBound.norm_le_mul_div {Y : X → E} {ε S : ℝ}
    (h : HasTensorBound Y ε S) {x : X} (hx : ‖x‖ ≤ ε) :
    ‖Y x‖ ≤ S * (‖x‖ / ε) := by
  have hb (w) (hw : w ∈ ball (0 : X) ε) : ‖Y w - Y 0‖ ≤ S := by
    rw [h.zero, sub_zero]
    exact h.norm_le w (mem_ball_zero_iff.1 hw).le
  have he : ‖Y x - Y 0‖ ≤ S := by simpa [h.zero] using h.norm_le x hx
  have hs := Complex.norm_sub_le_div_mul_norm_sub_of_mapsTo_ball_of_mem_closedBall
    h.differentiableOn hb (mem_closedBall_zero_iff.2 hx) he
  rwa [h.zero, sub_zero, sub_zero, div_mul_eq_mul_div, mul_div_assoc] at hs

section Transports

variable {N n : ℕ} {G : GaugeGroup N} {J : Type*} [Fintype J] {d : J → ℕ}
  (hG : G.LieInput) (U : GField G n) (π : ∀ j, UnitaryRep G (d j)) (b : J → Bond n)
  (K : ContinuousMultilinearMap ℂ (fun j ↦ Matrix (Fin (d j)) (Fin (d j)) ℂ) E)
  (η : ℂ) (a : Form1 N n)

/-- The ordered products on the pieces of a group without members, before taking the
coefficient ([WL] `lem:tensor-size`). The move `W` is applied over `exp(iηa)U`. -/
def transportProduct (W : Form1 N n) : E :=
  K fun j ↦ (π j).bondTransportC hG U [η • W, η • a] (b j)

omit [Fintype J] in
/-- The transports of [WL] `lem:tensor-size` are entire in the move. -/
theorem analyticAt_transportProduct [NeZero n] [Finite J] (W : Form1 N n) :
    AnalyticAt ℂ (transportProduct hG U π b K η a) W := by
  classical
  let := Fintype.ofFinite J
  refine (K.analyticOnNhd _ (Set.mem_univ _)).comp (AnalyticAt.pi fun j ↦ ?_)
  exact (π j).analyticAt_bondTransportC_comp hG U (b j)
    (Bs := [fun w ↦ η • w, fun _ ↦ η • a]) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro _ (rfl | rfl)
      · exact (analyticAt_const (v := η)).smul (analyticAt_id (𝕜 := ℂ))
      · exact analyticAt_const)

/-- **Transport cost** of [WL] `lem:tensor-size`. Only the background on the bonds
of the group enters. The matrix norm here is the operator norm. -/
theorem norm_transportProduct_le [NeZero n] {c A : ℝ} (hK : ‖K‖ ≤ 1)
    (hπ : ∀ j, 2 * (π j).repConst ≤ c) (ha : ∀ j, a (b j).posCoord.1 (b j).posCoord.2 ∈ G.lieC)
    (hA : ∀ j, ‖a (b j).posCoord.1 (b j).posCoord.2‖ ≤ A)
    {W : Form1 N n} (hW : ∀ μ x, W μ x ∈ G.lieC) :
    ‖transportProduct hG U π b K η a W‖ ≤
      Real.exp (c * (‖W‖ + A) * (‖η‖ * Fintype.card J)) := by
  unfold transportProduct
  refine (K.le_of_opNorm_le hK _).trans ?_
  rw [one_mul, show c * (‖W‖ + A) * (‖η‖ * Fintype.card J) =
    Fintype.card J * (c * (‖η‖ * ‖W‖ + ‖η‖ * A)) by ring, Real.exp_nat_mul,
    ← card_univ, ← prod_const]
  refine prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j _ ↦ ?_
  refine ((π j).norm_bondTransportC_le hG U ?_).trans (Real.exp_le_exp.2 ?_)
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl)
    · exact (G.lieCSubmodule hG).smul_mem η (hW _ _)
    · exact (G.lieCSubmodule hG).smul_mem η (ha j)
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      Pi.smul_apply, norm_smul]
    have hc := (mul_nonneg zero_le_two (π j).repConst_nonneg).trans (hπ j)
    gcongr
    · exact hπ j
    · exact Form1.norm_apply_le _ _ _
    · exact hA j

end Transports

section Coefficients

variable {ι : Type*} [DecidableEq ι] [Fintype ι] [CompleteSpace E]

/-- Cauchy in the cube parameters, before Schwarz in the field ([WL] `lem:tensor-size`).
The product costs at most `exp #σ` in addition to the cost `D` of the background. Only the
parameter estimate is needed at the field boundary. -/
theorem HasTensorBound.of_coeff {σ : Finset ι} (hσ : σ.Nonempty) {κ ε D : ℝ}
    (hκ : 1 ≤ κ) (hε : 0 < ε) {Φ : X → (ι → ℂ) → E}
    (hp : ∀ x, ‖x‖ ≤ ε → AnalyticOnNhd ℂ (Φ x) (ball 0 (Real.exp κ)))
    (hx : ∀ p ∈ unitBox σ 0, DifferentiableOn ℂ (fun x ↦ Φ x p) (ball 0 ε))
    (h0 : ∀ p ∈ unitBox σ 0, Φ 0 p = Φ 0 0)
    (hb : ∀ x, ‖x‖ ≤ ε → ∀ p ∈ ball (0 : ι → ℂ) (Real.exp κ), ‖Φ x p‖ ≤ D * Real.exp #σ) :
    HasTensorBound (fun x ↦ coeff σ (Φ x) 0) ε (D * Real.exp (-(κ - 2) * #σ)) := by
  have he : 1 < Real.exp κ := Real.one_lt_exp_iff.2 (by linarith)
  have hbox := unitBox_subset_ball (σ := σ) he (mem_ball_self (Real.exp_pos κ))
  refine ⟨hε, differentiableOn_coeff (fun x h ↦
    (hp x (mem_ball_zero_iff.1 h).le).mono hbox) hx, ?_, fun x h ↦ ?_⟩
  · obtain ⟨Δ, hΔ⟩ := hσ
    rw [coeff_congr_of_eqOn ((hp 0 (by simpa using hε.le)).mono hbox)
      (f := Φ 0) (g := fun _ ↦ Φ 0 0) (fun _ _ ↦ analyticAt_const) (fun p h ↦ h0 p h)]
    exact coeff_eq_zero_of_update hΔ (fun _ _ ↦ analyticAt_const) fun _ _ ↦ rfl
  · refine (norm_coeff_le_of_ball σ hκ (hp x h) (hb x h)
      (mem_ball_self (Real.exp_pos κ))).trans_eq ?_
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring

namespace LocalisationField

variable {N n m : ℕ} [NeZero n] [NeZero m] {G : GaugeGroup N}
  (H : LocalisationField G n m ι) (hG : G.LieInput) (T : Finset (Fin 4 × Site m))

omit [DecidableEq ι] in
/-- The part of [WL] `sec:localisation-expansion` (c) needed on the **closed** field
ball of `eq:epsilon-h`. Inside the open domain of `H` it holds by `isTensorRadius_of_lt`.
At the endpoint the structure `LocalisationField` alone leaves the field unconstrained. -/
structure IsTensorRadius (κ ε : ℝ) : Prop where
  pos : 0 < ε
  param_le : Real.exp κ ≤ H.paramRadius
  field_le : ε ≤ H.fieldRadius
  analytic : ∀ B : Form1 N m, ‖B‖ ≤ ε → (∀ μ x, B μ x ∈ G.lieC) →
    AnalyticOnNhd ℂ (H · B) (ball 0 (Real.exp κ))
  norm_le : ∀ p ∈ ball (0 : ι → ℂ) (Real.exp κ), ∀ B : Form1 N m, ‖B‖ ≤ ε →
    (∀ μ x, B μ x ∈ G.lieC) → ‖H p B‖ ≤ H.normConst * ‖B‖
  mem_lieC : ∀ p ∈ ball (0 : ι → ℂ) (Real.exp κ), ∀ B : Form1 N m, ‖B‖ ≤ ε →
    (∀ μ x, B μ x ∈ G.lieC) → ∀ μ x, H p B μ x ∈ G.lieC

omit [DecidableEq ι] in
/-- Every smaller positive field radius suffices in (c) of [WL] `lem:tensor-size`. -/
theorem isTensorRadius_of_lt {κ ε : ℝ} (hp : Real.exp κ ≤ H.paramRadius)
    (hε : 0 < ε) (hR : ε < H.fieldRadius) : H.IsTensorRadius κ ε where
  pos := hε
  param_le := hp
  field_le := hR.le
  analytic _ h _ _ hs := H.analyticAt_left ((mem_ball_zero_iff.1 hs).trans_le hp) (h.trans_lt hR)
  norm_le p hs B h _ := H.norm_le p B ((mem_ball_zero_iff.1 hs).trans_le hp) (h.trans_lt hR)
  mem_lieC p hs B h := H.mem_lieC p B ((mem_ball_zero_iff.1 hs).trans_le hp) (h.trans_lt hR)

/-- **The tensor of a group without members** ([WL] `lem:tensor-size`), on the bonds `T`
of its one component `σ`, with `P` the ordered products evaluated at the move. -/
def groupTensor (σ : Finset ι) (P : Form1 N n → E) (x : T → G.lieCSubmodule hG) : E :=
  coeff σ (fun p ↦ P (H p (lieCForm hG T x))) 0

/-- **Locality of the tensor** ([WL] `lem:word-expansion`, `lem:tensor-parity`).
The coefficient of the product at the full field is the tensor at its restriction to the
component. The product can in particular be `transportProduct`. -/
theorem IsLocal.coeff_eq_groupTensor {Γ : SimpleGraph ι} {Δ : Fin 4 → Site n → ι}
    {Δ' : Fin 4 → Site m → ι} (hH : H.IsLocal Γ Δ Δ') (σ : Finset ι)
    {P : Form1 N n → E} (hP : ∀ w, AnalyticAt ℂ P w)
    {B : Form1 N m} (hB : ‖B‖ < H.fieldRadius) {x : T → G.lieCSubmodule hG}
    (hx : ‖x‖ < H.fieldRadius)
    (heq : ∀ μ y, Δ' μ y ∈ σ → B μ y = lieCForm hG T x μ y) :
    coeff σ (fun p ↦ P (H p B)) 0 = H.groupTensor hG T σ P x := by
  have hbox {p} (hp : p ∈ unitBox σ 0) : ‖p‖ < H.paramRadius :=
    mem_ball_zero_iff.1 (unitBox_subset_ball H.one_lt_paramRadius
      (mem_ball_self (zero_lt_one.trans H.one_lt_paramRadius)) hp)
  have hr := (norm_lieCForm x).trans_lt hx
  refine coeff_congr_of_eqOn (fun p hp ↦ (hP _).comp (H.analyticAt_left (hbox hp) hB))
    (fun p hp ↦ (hP _).comp (H.analyticAt_left (hbox hp) hr)) fun p hp ↦ ?_
  exact congrArg P (hH.toFun_congr_right (H.mem_domain.2 ⟨hbox hp, hB⟩)
    (H.mem_domain.2 ⟨hbox hp, hr⟩) hp.2 heq)

/-- **[WL] `lem:tensor-size` before Schwarz** for the localisation field at a
radius satisfying (c), including the boundary in the field variable. The last inequality is
`eq:epsilon-h` multiplied by the number of cubes, using `IsStepLoops.arcLength_le`. -/
theorem hasTensorBound {σ : Finset ι} (hσ : σ.Nonempty) {κ ε : ℝ} (hκ : 1 ≤ κ)
    (hR : H.IsTensorRadius κ ε)
    {J : Type*} [Fintype J] {d : J → ℕ} (U : GField G n) (π : ∀ j, UnitaryRep G (d j))
    (b : J → Bond n)
    (K : ContinuousMultilinearMap ℂ (fun j ↦ Matrix (Fin (d j)) (Fin (d j)) ℂ) E)
    (η : ℂ) (a : Form1 N n) {c A : ℝ} (hK : ‖K‖ ≤ 1) (hc : 0 ≤ c)
    (hπ : ∀ j, 2 * (π j).repConst ≤ c) (ha : ∀ j, a (b j).posCoord.1 (b j).posCoord.2 ∈ G.lieC)
    (hA : ∀ j, ‖a (b j).posCoord.1 (b j).posCoord.2‖ ≤ A)
    (hcost : c * (H.normConst * ε) * (‖η‖ * Fintype.card J) ≤ #σ) :
    HasTensorBound (H.groupTensor hG T σ (transportProduct hG U π b K η a)) ε
      (Real.exp (c * A * (‖η‖ * Fintype.card J)) * Real.exp (-(κ - 2) * #σ)) := by
  have he : 1 < Real.exp κ := Real.one_lt_exp_iff.2 (by linarith)
  have hbox := unitBox_subset_ball (σ := σ) he (mem_ball_self (Real.exp_pos κ))
  have hfield (x : T → G.lieCSubmodule hG) (h : ‖x‖ ≤ ε) :
      ‖lieCForm hG T x‖ ≤ ε := by simpa using h
  refine HasTensorBound.of_coeff hσ hκ hR.pos
    (Φ := fun x p ↦ transportProduct hG U π b K η a (H p (lieCForm hG T x)))
    (fun x h p h' ↦ ?_) (fun p h x h' ↦ ?_) (fun p h ↦ ?_) (fun x h p h' ↦ ?_)
  · exact (analyticAt_transportProduct hG U π b K η a _).comp
      (hR.analytic _ (hfield x h) (lieCForm_apply_mem_lieC x) p h')
  · have hd : (p, lieCForm hG T x) ∈ H.domain := H.mem_domain.2
      ⟨(mem_ball_zero_iff.1 (hbox h)).trans_le hR.param_le,
        (norm_lieCForm x).trans_lt ((mem_ball_zero_iff.1 h').trans_le hR.field_le)⟩
    exact ((analyticAt_transportProduct hG U π b K η a _).comp
      ((H.analyticOnNhd _ hd).comp_of_eq
        ((analyticAt_const (v := p)).prod ((lieCForm hG T).analyticAt x)) rfl)).differentiableAt
      |>.differentiableWithinAt
  · have h0 : H p 0 = 0 := by
      apply norm_le_zero_iff.mp
      simpa using H.norm_le p 0 ((mem_ball_zero_iff.1 (hbox h)).trans_le hR.param_le)
        (by simpa using H.fieldRadius_pos)
    rw [map_zero, h0, H.toFun_zero_left 0 (by simpa using H.fieldRadius_pos)]
  · refine (norm_transportProduct_le hG U π b K η a hK hπ ha hA
      (hR.mem_lieC _ h' _ (hfield x h) (lieCForm_apply_mem_lieC x))).trans ?_
    rw [← Real.exp_add, Real.exp_le_exp, mul_add, add_mul, add_comm]
    refine add_le_add le_rfl (le_trans ?_ hcost)
    gcongr
    exact (hR.norm_le _ h' _ (hfield x h) (lieCForm_apply_mem_lieC x)).trans
      (mul_le_mul_of_nonneg_left (hfield x h) H.normConst_nonneg)

end LocalisationField

end Coefficients

end CoreLean.WilsonLoop
