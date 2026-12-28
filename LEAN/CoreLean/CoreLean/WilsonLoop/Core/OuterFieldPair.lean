module

public import CoreLean.WilsonLoop.Core.ChartPart
public import CoreLean.WilsonLoop.Core.ReadJacobian

@[expose] public section

/-!
# The outer field of a boundary term at a rotation and a boundary field

Core, the proof of `thm:step-density` ("The rotations and the boundary fields"): the outer variable `A'` enters a new boundary term through the outer field
`σ(g, h) = Ad_g Ψ_{n+1}(A'; Ad_g^{-1} h_{n+1})` and through `δ = σ(g, h) - Ad_g A'`.

* `complexChange`: the map `ψ_b(X; h)` at a complex boundary field, with its values in `𝔤^c`, its covariance, its holomorphy, and its value at real fields.
* `RepArgs.outerAt`, `RepArgs.deltaAt`: the fields `σ(g, h)` and `δ` at a bond, for arguments given by parameters: `mem_lieC`, `analytic`, and the covariance
  `RepArgs.Rel.outerAt`.
-/

open Finset

open scoped Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open GaugeGroup GaugeGroup.LieSpace

universe v

variable {N n j : ℕ} [NeZero n] {G : GaugeGroup N} {β : Type v}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

section Change

variable {hG : G.LieInput} {g ϑ : ℝ} {Sb Tb : Set β} {b : β} {X : LieSpace hG}

open Classical in
variable (g ϑ Sb Tb b X) in
/-- **The map `ψ_b(X; h)` at a complex boundary field `h`**, and the identity at the bonds off `𝖲`. -/
def complexChange (h : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  if b ∈ Sb then g⁻¹ • CoreLean.psi (g • val X) (-(boundaryWeight g ϑ Tb b X • h)) else val X

theorem complexChange_mem (hG' : G.LieInput) (hg : 0 < g) (hX : g * ‖val X‖ < 1 / 64) {h : Matrix (Fin N) (Fin N) ℂ} (hh : ‖h‖ < 1 / 32) (hh' : h ∈ G.lieC) :
    complexChange g ϑ Sb Tb b X h ∈ G.lieC := by
  unfold complexChange
  split_ifs
  · refine (lieCReal hG').smul_mem _ (psi_mem hG' ((lieCReal hG').smul_mem _ (lie_subset_lieC (LieSpace.val_mem X)))
      ((lieCReal hG').neg_mem ((lieCReal hG').smul_mem _ hh')) ?_)
    have h1 := norm_smul_val_lt hg hX
    have h2 := (norm_weight_smul_le (g := g) (ϑ := ϑ) (Tb := Tb) (b := b) (X := X) (h := h)).trans_lt hh
    linarith only [h1, h2]
  · exact lie_subset_lieC (LieSpace.val_mem X)

/-- At a boundary field with values in `𝔤` the map is the real one. -/
theorem complexChange_val (hg : 0 < g) (hX : g * ‖val X‖ < 1 / 64) (H : β → LieSpace hG) (hH : ‖val (H b)‖ < 1 / 32) : complexChange g ϑ Sb Tb b X (val (H b)) = val (boundaryBondMap g ϑ Sb Tb H b X) := by
  unfold complexChange
  split_ifs with h
  · rw [boundaryBondMap_of_mem h, boundaryShift, map_smul]
    have e1 : val (g • X) = g • val X := map_smul _ _ _
    have e2 : val (-(boundaryWeight g ϑ Tb b X • H b)) = -(boundaryWeight g ϑ Tb b X • val (H b)) := by rw [map_neg, map_smul]
    have h1 := norm_smul_val_lt hg hX
    have h2 := (norm_weight_smul_le (g := g) (ϑ := ϑ) (Tb := Tb) (b := b) (X := X) (h := val (H b))).trans_lt hH
    rw [LieSpace.val_psi (by rw [e1, e2]; linarith only [h1, h2]), e1, e2]
  · rw [boundaryBondMap_of_notMem h]

/-- **The covariance** of `ψ_b` under the elements of `G` which keep the variable. -/
theorem complexChange_Ad {w : GLN} (hX : Ad w (val X) = val X) (h : Matrix (Fin N) (Fin N) ℂ) :
    complexChange g ϑ Sb Tb b X (Ad w h) = Ad w (complexChange g ϑ Sb Tb b X h) := by
  have e : ∀ (c : ℝ) (Z : Mat), Ad w (c • Z) = c • Ad w Z := fun c Z => by simp [Ad]
  unfold complexChange
  split_ifs
  · rw [e, Ad_psi, e, hX]
    congr 2
    simp [Ad]
  · exact hX.symm

/-- **The holomorphy** of `ψ_b` in the boundary field. -/
theorem analyticAt_complexChange {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {h : V → Matrix (Fin N) (Fin N) ℂ} {v₀ : V} (hh : AnalyticAt ℂ h v₀)
    (hg : 0 < g) (hX : g * ‖val X‖ < 1 / 64) (hs : ‖h v₀‖ < 1 / 32) : AnalyticAt ℂ (fun v => complexChange g ϑ Sb Tb b X (h v)) v₀ := by
  by_cases hb : b ∈ Sb
  · obtain ⟨c, hc⟩ : ∃ c : ℝ, c = boundaryWeight g ϑ Tb b X := ⟨_, rfl⟩
    obtain ⟨p, hp⟩ : ∃ p : Matrix (Fin N) (Fin N) ℂ, p = g • val X := ⟨_, rfl⟩
    have h1 : AnalyticAt ℂ psiPair (p, (-(c : ℂ)) • h v₀) := by
      refine analyticAt_psiPair (hp ▸ (norm_smul_val_lt hg hX).trans (by norm_num)) ?_
      have h2 := (norm_weight_smul_le (g := g) (ϑ := ϑ) (Tb := Tb) (b := b) (X := X) (h := h v₀)).trans_lt hs
      rwa [neg_smul, Complex.coe_smul, hc]
    have h2 : AnalyticAt ℂ (fun v => (p, (-(c : ℂ)) • h v)) v₀ := analyticAt_const.prod (analyticAt_const.fun_smul hh)
    have h3 : AnalyticAt ℂ (fun v => ((g⁻¹ : ℝ) : ℂ) • psiPair (p, (-(c : ℂ)) • h v)) v₀ :=
      analyticAt_const.fun_smul (AnalyticAt.comp_of_eq (g := psiPair) (f := fun v => (p, (-(c : ℂ)) • h v)) h1 h2 rfl)
    refine h3.congr (Filter.Eventually.of_forall fun v => ?_)
    show ((g⁻¹ : ℝ) : ℂ) • psiPair (p, (-(c : ℂ)) • h v) = complexChange g ϑ Sb Tb b X (h v)
    rw [complexChange, ite_eq_left hb, Complex.coe_smul, neg_smul, Complex.coe_smul, hc, hp]
    rfl
  · refine (analyticAt_const (v := val X)).congr (Filter.Eventually.of_forall fun v => ?_)
    show _ = complexChange g ϑ Sb Tb b X (h v)
    rw [complexChange, ite_eq_right hb]

end Change

namespace RepArgs

variable (hG : G.LieInput) (g ϑ : ℝ) (Sb Tb : Set β) (i : Fin j) (F : ScaleForms N n) (b : β) (e : Fin 4 × Site n)

/-- The boundary field `Ad_{r(b_-)}^{-1} h(b)` of the arguments. -/
def field (x : RepArgs N n j) : Matrix (Fin N) (Fin N) ℂ := Ad (x.r e.2)⁻¹ (x.h i e.1 e.2)

/-- **The outer field `σ(r, h) = Ad_r Ψ_{n+1}(A'; Ad_r^{-1} h)`** at the bond `e` with the label `b`. -/
def outerAt (x : RepArgs N n j) : Matrix (Fin N) (Fin N) ℂ :=
  Ad (x.r e.2) (complexChange g ϑ Sb Tb b (lieOf hG (F (i + 1) e.1 e.2)) (x.field i e))

/-- **The field `δ = σ(r, h) - Ad_r A'`.** -/
def deltaAt (x : RepArgs N n j) : Matrix (Fin N) (Fin N) ℂ := x.outerAt hG g ϑ Sb Tb i F b e - Ad (x.r e.2) (F (i + 1) e.1 e.2)

variable {hG g ϑ Sb Tb i F b e}

/-- The outer variable and the boundary field at a bond are small. -/
structure SmallAt (hG : G.LieInput) (g : ℝ) (i : Fin j) (F : ScaleForms N n) (e : Fin 4 × Site n) (x : RepArgs N n j) : Prop where
  F_mem : F (i + 1) e.1 e.2 ∈ G.lie
  F_le : g * ‖F (i + 1) e.1 e.2‖ < 1 / 64
  h_le : ‖x.field i e‖ < 1 / 32

omit [NeZero n] in
theorem SmallAt.X_le {x : RepArgs N n j} (h : x.SmallAt hG g i F e) : g * ‖val (lieOf hG (F (i + 1) e.1 e.2))‖ < 1 / 64 := by
  rw [val_lieOf hG h.F_mem]
  exact h.F_le

theorem field_mem {x : RepArgs N n j} (hr : x.r e.2 ∈ G.complexified) (hh : x.h i e.1 e.2 ∈ G.lieC) (hG : G.LieInput) : x.field i e ∈ G.lieC :=
  Ad_mem_lieC hG (G.complexified.inv_mem hr) hh

theorem outerAt_mem {x : RepArgs N n j} (hg : 0 < g) (h : x.SmallAt hG g i F e) (hr : x.r e.2 ∈ G.complexified) (hh : x.h i e.1 e.2 ∈ G.lieC) :
    x.outerAt hG g ϑ Sb Tb i F b e ∈ G.lieC :=
  Ad_mem_lieC hG hr (complexChange_mem hG hg h.X_le h.h_le (field_mem hr hh hG))

theorem deltaAt_mem {x : RepArgs N n j} (hg : 0 < g) (h : x.SmallAt hG g i F e) (hr : x.r e.2 ∈ G.complexified) (hh : x.h i e.1 e.2 ∈ G.lieC) :
    x.deltaAt hG g ϑ Sb Tb i F b e ∈ G.lieC :=
  (G.lieCSubmodule hG).sub_mem (outerAt_mem hg h hr hh) (Ad_mem_lieC hG hr (lie_subset_lieC h.F_mem))

section Coords

variable {x₀ : RepArgs N n j}

theorem analyticAt_r (z₀ : RepCoords hG n j) (y : Site n) : AnalyticAt ℂ (fun z : RepCoords hG n j => ((x₀.ofCoords z).r y : Mat)) z₀ ∧
    AnalyticAt ℂ (fun z : RepCoords hG n j => ((((x₀.ofCoords z).r y)⁻¹ : GLN) : Mat)) z₀ := by
  let L : RepCoords hG n j →L[ℂ] Mat := (G.lieCSubmodule hG).subtypeL.comp ((ContinuousLinearMap.proj y).comp
    ((ContinuousLinearMap.fst ℂ _ _).comp ((ContinuousLinearMap.snd ℂ _ _).comp (ContinuousLinearMap.snd ℂ _ _))))
  constructor
  · have h1 : AnalyticAt ℂ (fun z : RepCoords hG n j => NormedSpace.exp (L z)) z₀ := (NormedSpace.exp_analytic (𝕂 := ℂ) _).comp (L.analyticAt z₀)
    exact h1.mul analyticAt_const
  · have h1 : AnalyticAt ℂ (fun z : RepCoords hG n j => NormedSpace.exp (-L z)) z₀ := (NormedSpace.exp_analytic (𝕂 := ℂ) _).comp (L.analyticAt z₀).neg
    refine ((analyticAt_const (v := (((x₀.r y)⁻¹ : GLN) : Mat))).mul h1).congr (Filter.Eventually.of_forall fun z => ?_)
    show (((x₀.r y)⁻¹ : GLN) : Mat) * NormedSpace.exp (-L z) = (((expU (z.2.2.1 y : Mat) * x₀.r y)⁻¹ : GLN) : Mat)
    rw [mul_inv_rev, expU_inv, Units.val_mul, expU_val]
    rfl

theorem analyticAt_field (z₀ : RepCoords hG n j) : AnalyticAt ℂ (fun z : RepCoords hG n j => (x₀.ofCoords z).field i e) z₀ := by
  have h3 : AnalyticAt ℂ (fun z : RepCoords hG n j => z.2.2.2) z₀ := analyticAt_snd.comp (analyticAt_snd.comp analyticAt_snd)
  have h4 : AnalyticAt ℂ (fun z : RepCoords hG n j => z.2.2.2 i e.1 e.2) z₀ := analyticAt_pi_iff.1 (analyticAt_pi_iff.1 (analyticAt_pi_iff.1 h3 i) e.1) e.2
  have h5 : AnalyticAt ℂ (fun z : RepCoords hG n j => ((z.2.2.2 i e.1 e.2 : G.lieCSubmodule hG) : Mat)) z₀ := ((G.lieCSubmodule hG).subtypeL.analyticAt _).comp h4
  obtain ⟨h1, h2⟩ := analyticAt_r (x₀ := x₀) z₀ e.2
  refine ((h2.mul h5).mul h1).congr (Filter.Eventually.of_forall fun z => ?_)
  show _ = Ad _ _
  unfold Ad
  rw [inv_inv]
  rfl

theorem analyticAt_outerAt (hg : 0 < g) {z₀ : RepCoords hG n j} (h : (x₀.ofCoords z₀).SmallAt hG g i F e) :
    AnalyticAt ℂ (fun z : RepCoords hG n j => (x₀.ofCoords z).outerAt hG g ϑ Sb Tb i F b e) z₀ := by
  obtain ⟨h1, h2⟩ := analyticAt_r (x₀ := x₀) z₀ e.2
  exact (h1.mul (analyticAt_complexChange (analyticAt_field z₀) hg h.X_le h.h_le)).mul h2

theorem analyticAt_deltaAt (hg : 0 < g) {z₀ : RepCoords hG n j} (h : (x₀.ofCoords z₀).SmallAt hG g i F e) :
    AnalyticAt ℂ (fun z : RepCoords hG n j => (x₀.ofCoords z).deltaAt hG g ϑ Sb Tb i F b e) z₀ := by
  obtain ⟨h1, h2⟩ := analyticAt_r (x₀ := x₀) z₀ e.2
  exact (analyticAt_outerAt hg h).sub ((h1.mul analyticAt_const).mul h2)

end Coords

/-! ### The covariance -/

variable {a : ℂ} {Y D : Finset (Site n)} {Rb : Fin j → Set (Fin 4 × Site n)} {u s : Site n → (Matrix (Fin N) (Fin N) ℂ)ˣ} {x x' : RepArgs N n j}

theorem Rel.field (h : x.Rel a Y D Rb u s x') (hY : e.2 ∈ Y) (hR : e ∈ Rb i) : x'.field i e = Ad (s e.2)⁻¹ (x.field i e) := by
  show Ad (x'.r e.2)⁻¹ (x'.h i e.1 e.2) = _
  rw [h.r _ hY, h.h i e.1 e.2 hR, ← Ad_mul]
  refine Eq.trans ?_ (Ad_mul _ _ _)
  refine congrArg (fun w => Ad w (x.h i e.1 e.2)) ?_
  rw [mul_inv_rev, mul_inv_rev, mul_assoc, mul_assoc, inv_mul_cancel, mul_one]

omit [NeZero n] in
/-- The outer field off `𝖲` does not read the boundary field. -/
theorem outerAt_of_notMem (hF : F (i + 1) e.1 e.2 ∈ G.lie) (hb : b ∉ Sb) (x : RepArgs N n j) :
    x.outerAt hG g ϑ Sb Tb i F b e = Ad (x.r e.2) (F (i + 1) e.1 e.2) := by
  unfold outerAt complexChange
  rw [ite_eq_right hb, val_lieOf hG hF]

/-- **The outer field is transformed by `Ad_u`** if the pair is, and it does not change with the rotations which keep the outer variable. -/
theorem Rel.outerAt (h : x.Rel a Y D Rb u s x') (hs : s e.2 ∈ G.carrier) (hF : F (i + 1) e.1 e.2 ∈ G.lie) (hsF : Ad (s e.2) (F (i + 1) e.1 e.2) = F (i + 1) e.1 e.2)
    (hY : e.2 ∈ Y) (hR : b ∈ Sb → e ∈ Rb i) : x'.outerAt hG g ϑ Sb Tb i F b e = Ad (u e.2) (x.outerAt hG g ϑ Sb Tb i F b e) := by
  have hX : Ad (s e.2)⁻¹ (val (lieOf hG (F (i + 1) e.1 e.2))) = val (lieOf hG (F (i + 1) e.1 e.2)) := by
    rw [val_lieOf hG hF]
    conv_lhs => rw [← hsF]
    rw [← Ad_mul, inv_mul_cancel, Ad_one]
  by_cases hb : b ∈ Sb
  · show Ad (x'.r e.2) (complexChange g ϑ Sb Tb b _ (x'.field i e)) = Ad (u e.2) (Ad (x.r e.2) (complexChange g ϑ Sb Tb b _ (x.field i e)))
    rw [h.field hY (hR hb), complexChange_Ad hX, h.r _ hY, ← Ad_mul, ← Ad_mul]
    refine congrArg (fun w => Ad w _) ?_
    rw [mul_inv_cancel_right]
  · rw [outerAt_of_notMem hF hb, outerAt_of_notMem hF hb, h.r _ hY, Ad_mul, Ad_mul, hsF]

/-- **The field `δ` is transformed by `Ad_u`.** -/
theorem Rel.deltaAt (h : x.Rel a Y D Rb u s x') (hs : s e.2 ∈ G.carrier) (hF : F (i + 1) e.1 e.2 ∈ G.lie) (hsF : Ad (s e.2) (F (i + 1) e.1 e.2) = F (i + 1) e.1 e.2)
    (hY : e.2 ∈ Y) (hR : b ∈ Sb → e ∈ Rb i) : x'.deltaAt hG g ϑ Sb Tb i F b e = Ad (u e.2) (x.deltaAt hG g ϑ Sb Tb i F b e) := by
  show x'.outerAt hG g ϑ Sb Tb i F b e - _ = Ad (u e.2) (x.outerAt hG g ϑ Sb Tb i F b e - _)
  rw [h.outerAt hs hF hsF hY hR, h.r _ hY, Ad_mul, Ad_mul, hsF, Ad_sub]

end RepArgs

end CoreLean.WilsonLoop

end
